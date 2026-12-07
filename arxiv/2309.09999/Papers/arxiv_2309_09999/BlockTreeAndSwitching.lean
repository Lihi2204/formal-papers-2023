module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.BlockTree

import Papers.arxiv_2309_09999.Exactness
import Papers.arxiv_2309_09999.CycleSeparation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Degree-`5` Kempe-Chain Tangling (`RGB2_nolineno.tex:117-206`)

Formalizes Kempe's degree-`5` setup of Section 9 and `def:dualKempeChains`, `def:TanglingProperty`,
`def:Edge-CS`, and Subsection 10.1 (`RGB2_nolineno.tex:117-206`) of `arXiv:2309.09999v1` on top of
`Papers.«arxiv-2309.09999».BlockTree`:

* `deleteVertexOuterDart`, `isSemiMPG_deleteVertex`, `isSemiMPG_deleteVertex_of_ep`:
  deleting a degree-`5` vertex `v₀` from `EP` produces a `5`-semi-MPG (`RGB2_nolineno.tex:161`).
* `deg5OuterVert`, `Deg5StandardColoring`, `deg5_neighbors_surjective_of_ep`,
  `exists_cyclic_perm_deg5_colors_of_ep`, `exists_deg5StandardColoring_of_ep`:
  every `4`-coloring of `EP - {v₀}` uses all `4` colors on `N(v₀)` and normalizes to
  `(1, 2, 3, 4, 2)`.
* `deg5_outer_edge_colors`, `not_deg5_outer_colors_rbbbg_of_ep`:
  mandatory `[blue, green, blue, red, blue]` outer coloring and impossibility of
  `[red, blue, blue, blue, green]` (`RGB2_nolineno.tex:178`).
* `reachable_red_v1_v3`, `not_reachable_red_v2_v4`, `reachable_green_v1_v4`,
  `not_reachable_green_v3_v5`: mandatory dual Kempe chains `(K_r|_{v₁}^{v₃}, K_g|_{v₁}^{v₄})` and
  forbidden chains (`def:dualKempeChains`, `RGB2_nolineno.tex:133-162`).
* `TanglingProperty`, `deg5_tanglingProperty_of_ep`, `deg5_dual_kempe_chains_intersect`:
  the tangling property (`def:TanglingProperty`, `RGB2_nolineno.tex:164-166`) and interior
  intersection of any red `v₁-v₃` and green `v₁-v₄` Kempe walks (`thm:deg5tangling`,
  `RGB2_nolineno.tex:198-203`).

## Formalization Notes

* In `arXiv:2309.09999v1`, Definition 10.2 (`def:TanglingProperty`, `RGB2_nolineno.tex:165`)
  contains a chain-endpoint typo writing `$K_g|_{v_2}^{v_3}$` instead of `$K_g|_{v_3}^{v_5}$` (cf.
  `RGB2_nolineno.tex:150`). `TanglingProperty` and `deg5_tanglingProperty_of_ep` formalize the
  repaired statement (`K_g|_{v₃}^{v₅}`); `not_reachable_green_v2_v3_after_vcs_v2` in
  `KempeOrbitsAndExtensions.lean` and `m1_not_reachable_green_v2_v3_after_vcs_v2` in
  `FalseConjecture.lean` prove unconditionally that `v₂` and `v₃` are never green-reachable
  after VCS on `rC(v₂)`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Degree-`5` Vertex Deletion, Mandatory Boundary Pattern, and Kempe-Chain Tangling -/

section DegreeFiveTangling

variable {V : Type*}

private lemma klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 :=
  Prod.ext (CharTwo.add_self_eq_zero x.1) (CharTwo.add_self_eq_zero x.2)

private lemma klein_neg_eq (x : ZMod 2 × ZMod 2) : -x = x :=
  Prod.ext (CharTwo.neg_eq x.1) (CharTwo.neg_eq x.2)

private lemma klein_sub_eq_add (x y : ZMod 2 × ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg, klein_neg_eq]

/-- Canonical outer-face dart on `M.deleteVertex hM.2.1 d₁.fst` obtained by lifting `M.facePerm d₁`
across vertex deletion at `d₁.fst`. -/
noncomputable def deleteVertexOuterDart [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) :
    (G.induce ({d₁.fst}ᶜ : Set V)).Dart :=
  let hdisj := M.facePerm_disjoint_of_fst_eq hM.2.1 (rfl : d₁.fst = d₁.fst)
  dartLiftCompl d₁.fst (M.facePerm d₁) hdisj.1 hdisj.2

private lemma rotInv_pow_fst {G : SimpleGraph V} (M : PlanarMap G) (d₁ : G.Dart) (i : ℕ) :
    ((M.rot⁻¹ ^ i) d₁).fst = d₁.fst := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    have h := M.rot_fst (M.rot⁻¹ ((M.rot⁻¹ ^ i) d₁))
    have h' : (M.rot (M.rot⁻¹ ((M.rot⁻¹ ^ i) d₁))).fst = ((M.rot⁻¹ ^ i) d₁).fst := by
      simp only [Perm.inv_def, Equiv.apply_symm_apply]
    exact (h'.symm.trans h).symm.trans ih

private lemma minimalPeriod_rotInv {G : SimpleGraph V}
    (M : PlanarMap G) (d₁ : G.Dart) :
    Function.minimalPeriod (M.rot⁻¹ : Perm G.Dart) d₁ = Function.minimalPeriod M.rot d₁ := by
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro m
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
  exact ⟨fun h ↦ by
      have h' := congrArg (M.rot ^ m) h
      rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply] at h'; exact h'.symm,
    fun h ↦ by
      have h' := congrArg ((M.rot⁻¹ : Perm G.Dart) ^ m) h
      rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at h'; exact h'.symm⟩

private lemma deleteVertex_facePerm_pow_outer [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (i : ℕ) :
    dartInclCompl d₁.fst
        (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i) (deleteVertexOuterDart hM d₁)) =
      M.facePerm ((M.rot⁻¹ ^ i) d₁) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ', Perm.mul_apply]
    have htri : (M.facePerm ^ 3) ((M.rot⁻¹ ^ i) d₁) = (M.rot⁻¹ ^ i) d₁ := by
      have h : (M.facePerm ^ Function.minimalPeriod M.facePerm ((M.rot⁻¹ ^ i) d₁))
          ((M.rot⁻¹ ^ i) d₁) = (M.rot⁻¹ ^ i) d₁ := by
        simpa only [Perm.coe_pow] using
          Function.iterate_minimalPeriod (f := M.facePerm) (x := (M.rot⁻¹ ^ i) d₁)
      rwa [hM.2.2 _] at h
    have hfp2 : M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) d₁)) =
        (M.rot⁻¹ ((M.rot⁻¹ ^ i) d₁)).symm := by
      apply M.facePerm.injective
      have h1 : M.facePerm (M.facePerm (M.facePerm ((M.rot⁻¹ ^ i) d₁))) = (M.rot⁻¹ ^ i) d₁ := by
        simpa [show 3 = 2 + 1 by rfl, pow_succ', pow_two, Perm.mul_apply] using htri
      rw [h1, M.facePerm_apply, Dart.symm_symm]
      simp only [Perm.inv_def, Equiv.apply_symm_apply]
    have hsnd : (M.facePerm (dartInclCompl d₁.fst
        (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i) (deleteVertexOuterDart hM d₁)))).snd =
        d₁.fst := by
      rw [ih, hfp2]
      change (M.rot⁻¹ ((M.rot⁻¹ ^ i) d₁)).fst = d₁.fst
      rw [← Perm.mul_apply, ← pow_succ']
      exact rotInv_pow_fst M d₁ (i + 1)
    rw [M.deleteVertex_facePerm_of_snd_eq hM.2.1 hsnd, ih, hfp2, Dart.symm_symm,
      pow_succ', Perm.mul_apply]

/-- Deleting any vertex `d₁.fst` from a finite MPG `M` on `≥ 4` vertices produces a
`(Function.minimalPeriod M.rot d₁)`-semi-MPG (`IsSemiMPG`). -/
theorem isSemiMPG_deleteVertex [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart) :
    IsSemiMPG (M.deleteVertex hM.2.1 d₁.fst) (deleteVertexOuterDart hM d₁)
      (Function.minimalPeriod M.rot d₁) := by
  let _ := Fintype.ofFinite V
  classical
  let v₀ := d₁.fst
  let Mdel := M.deleteVertex hM.2.1 v₀
  let d_out := deleteVertexOuterDart hM d₁
  have hcard_compl : 3 ≤ Nat.card ({v₀}ᶜ : Set V) := by
    have hsum : Fintype.card ({v₀} : Set V) + Fintype.card ({v₀}ᶜ : Set V) = Fintype.card V := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (Equiv.sumCompl (· ∈ ({v₀} : Set V)))
    have h1 : Fintype.card ({v₀} : Set V) = 1 := Fintype.card_unique
    rw [Nat.card_eq_fintype_card] at hcard4 ⊢
    omega
  have h3 := isVertexConnected_three_of_isMPG hM hcard4
  have h2_del := h3.induce_compl_singleton_of_three v₀
  have hper_out : Function.minimalPeriod Mdel.facePerm d_out = Function.minimalPeriod M.rot d₁ := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro m
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    constructor
    · intro hm
      have hinc := congrArg (dartInclCompl v₀) hm
      rw [deleteVertex_facePerm_pow_outer hM d₁ m] at hinc
      have hsnd : ((M.rot⁻¹ ^ m) d₁).snd = d₁.snd := by
        have hf := congrArg (fun x : G.Dart ↦ x.fst) hinc
        change (M.facePerm ((M.rot⁻¹ ^ m) d₁)).fst = (M.facePerm d₁).fst at hf
        rwa [M.facePerm_fst, M.facePerm_fst] at hf
      have hinv_eq : (M.rot⁻¹ ^ m) d₁ = d₁ :=
        Dart.ext _ _ (Prod.ext (rotInv_pow_fst M d₁ m) hsnd)
      have h' := congrArg (M.rot ^ m) hinv_eq
      rw [← Perm.mul_apply, inv_pow, mul_inv_cancel, Perm.one_apply] at h'
      exact h'.symm
    · intro hm
      have hinv_eq : ((M.rot⁻¹ : Perm G.Dart) ^ m) d₁ = d₁ := by
        have h' := congrArg ((M.rot⁻¹ : Perm G.Dart) ^ m) hm
        rw [← Perm.mul_apply, inv_pow, inv_mul_cancel, Perm.one_apply] at h'
        exact h'.symm
      apply dartInclCompl_injective v₀
      rw [deleteVertex_facePerm_pow_outer hM d₁ m, hinv_eq]
      rfl
  refine ⟨hcard_compl, h2_del, hper_out, fun d hd ↦ ?_⟩
  have hnonV : ∀ e' : G.Dart, M.SameFace (dartInclCompl v₀ d) e' → e'.fst ≠ v₀ := by
    intro e' hsf hfst
    exact hd ((M.deleteVertex_mem_merged_iff hM.2.1 (rfl : d₁.fst = v₀) d).mpr
      ⟨e', hfst, hsf⟩).symm
  have hper_eq : Function.minimalPeriod Mdel.facePerm d =
      Function.minimalPeriod M.facePerm (dartInclCompl v₀ d) := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro m
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
    exact ⟨fun hm ↦ by
        rw [← M.deleteVertex_pow_facePerm_of_not_incident hM.2.1 hnonV m, hm],
      fun hm ↦ dartInclCompl_injective v₀
        (by rw [M.deleteVertex_pow_facePerm_of_not_incident hM.2.1 hnonV m, hm])⟩
  rw [hper_eq, hM.2.2 _]

theorem minimalPeriod_rot_eq_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : PlanarMap G) (d : G.Dart) :
    Function.minimalPeriod M.rot d = G.degree d.fst := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite G.Dart
  classical
  let m := Function.minimalPeriod M.rot d
  let S : Finset G.Dart := Finset.univ.filter (fun x : G.Dart ↦ x.fst = d.fst)
  have hS_card : S.card = G.degree d.fst := by
    rw [← G.card_neighborSet_eq_degree, ← Fintype.card_congr (G.dartFstEquivNeighborSet d.fst),
      Fintype.card_subtype]
  let g : Fin m → G.Dart := fun i ↦ (M.rot ^ i.1) d
  have hg_inj : Function.Injective g := fun i j hij ↦ Fin.ext <|
    Function.iterate_injOn_Iio_minimalPeriod i.2 j.2 (by simpa only [g, Perm.coe_pow] using hij)
  have himg : Finset.univ.image g = S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_filter]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ rot_pow_fst M d i.1, fun hfst ↦ ?_⟩
    obtain ⟨n, hn⟩ := (M.sameCycle_of_fst_eq d x hfst.symm).exists_nat_pow_eq
    have hpos : 0 < m :=
      Function.minimalPeriod_pos_of_mem_periodicPts (M.rot.injective.mem_periodicPts d)
    refine ⟨⟨n % m, Nat.mod_lt n hpos⟩, ?_⟩
    change (M.rot ^ (n % m)) d = x
    rw [Perm.coe_pow, Function.iterate_mod_minimalPeriod_eq (f := M.rot) (x := d) (n := n),
      ← Perm.coe_pow, hn]
  rw [← hS_card, ← himg, Finset.card_image_of_injective _ hg_inj, Finset.card_fin]

/-- Deleting a degree-`5` vertex `d₁.fst` from an extremum non-`4`-colorable MPG `EP` yields a
`5`-semi-MPG (`RGB2_nolineno.tex:161`). -/
theorem isSemiMPG_deleteVertex_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) :
    IsSemiMPG (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁) 5 := by
  have hcard6 := six_le_card_of_ep hEP
  have h := isSemiMPG_deleteVertex hEP.isMPG (by omega) d₁
  rwa [minimalPeriod_rot_eq_degree M d₁, hdeg5] at h

/-- The `5` outer-face boundary vertices `v₁, v₂, v₃, v₄, v₅` (indexed by `i : Fin 5`) of
`M.deleteVertex hM.2.1 d₁.fst` around a degree-`5` vertex `d₁.fst`. -/
noncomputable def deg5OuterVert [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (i : Fin 5) : ({d₁.fst}ᶜ : Set V) :=
  (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i.1) (deleteVertexOuterDart hM d₁)).fst

theorem deg5OuterVert_val [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (i : Fin 5) :
    (deg5OuterVert hM d₁ i).1 = ((M.rot⁻¹ ^ i.1) d₁).snd := by
  have h := congrArg (fun x : G.Dart ↦ x.fst) (deleteVertex_facePerm_pow_outer hM d₁ i.1)
  simpa only [deg5OuterVert, dartInclCompl_fst, M.facePerm_fst] using h

theorem adj_fst_deg5OuterVert [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart) (i : Fin 5) :
    G.Adj d₁.fst (deg5OuterVert hM d₁ i).1 := by
  rw [deg5OuterVert_val, ← rotInv_pow_fst M d₁ i.1]
  exact ((M.rot⁻¹ ^ i.1) d₁).adj

theorem deg5OuterVert_injective [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5) :
    Function.Injective (deg5OuterVert hM d₁) := by
  have hmin : Function.minimalPeriod (M.rot⁻¹ : Perm G.Dart) d₁ = 5 := by
    rw [minimalPeriod_rotInv, minimalPeriod_rot_eq_degree M d₁, hdeg5]
  intro i j hij
  have hsnd : ((M.rot⁻¹ ^ i.1) d₁).snd = ((M.rot⁻¹ ^ j.1) d₁).snd := by
    have h := congrArg Subtype.val hij
    rwa [deg5OuterVert_val, deg5OuterVert_val] at h
  have hdart : (M.rot⁻¹ ^ i.1) d₁ = (M.rot⁻¹ ^ j.1) d₁ :=
    Dart.ext _ _ (Prod.ext ((rotInv_pow_fst M d₁ i.1).trans (rotInv_pow_fst M d₁ j.1).symm) hsnd)
  exact Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := (M.rot⁻¹ : Perm G.Dart)) (x := d₁)
    (by rw [hmin]; exact i.2) (by rw [hmin]; exact j.2) (by simpa only [Perm.coe_pow] using hdart))

theorem exists_deg5OuterVert_of_adj [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (d₁ : G.Dart) (hdeg5 : G.degree d₁.fst = 5)
    {u : ({d₁.fst}ᶜ : Set V)} (hu : G.Adj d₁.fst u.1) :
    ∃ i : Fin 5, deg5OuterVert hM d₁ i = u := by
  classical
  let Nfin : Finset ({d₁.fst}ᶜ : Set V) :=
    Finset.univ.filter (fun w : ({d₁.fst}ᶜ : Set V) ↦ G.Adj d₁.fst w.1)
  have hN_card : Nfin.card = 5 := by
    have himg : Nfin.image Subtype.val = G.neighborFinset d₁.fst := by
      ext x
      simp only [Nfin, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_neighborFinset, Subtype.exists]
      exact ⟨fun ⟨a, _, ha, heq⟩ ↦ heq ▸ ha, fun hx ↦ ⟨x, hx.ne', hx, rfl⟩⟩
    rw [← Finset.card_image_of_injective Nfin Subtype.val_injective, himg,
      G.card_neighborFinset_eq_degree, hdeg5]
  have hsub : Finset.univ.image (deg5OuterVert hM d₁) ⊆ Nfin := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_fst_deg5OuterVert hM d₁ i⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [Finset.card_image_of_injective _ (deg5OuterVert_injective hM d₁ hdeg5),
      Finset.card_fin, hN_card])
  have hu_mem : u ∈ Finset.univ.image (deg5OuterVert hM d₁) :=
    heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  rcases Finset.mem_image.mp hu_mem with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

theorem deg5OuterDart_snd [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (i : Fin 5) :
    (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i.1) (deleteVertexOuterDart hM d₁)).snd =
      deg5OuterVert hM d₁ (i + 1) := by
  let Mdel := M.deleteVertex hM.2.1 d₁.fst
  let d_out := deleteVertexOuterDart hM d₁
  have hSemi := isSemiMPG_deleteVertex hM hcard4 d₁
  rw [minimalPeriod_rot_eq_degree M d₁, hdeg5] at hSemi
  have h5 : (Mdel.facePerm ^ 5) d_out = d_out := by
    have h : (Mdel.facePerm ^ Function.minimalPeriod Mdel.facePerm d_out) d_out = d_out := by
      simpa only [Perm.coe_pow] using
        Function.iterate_minimalPeriod (f := Mdel.facePerm) (x := d_out)
    rwa [hSemi.2.2.1] at h
  rw [← Mdel.facePerm_fst, ← Perm.mul_apply, ← pow_succ']
  fin_cases i
  · rfl
  · rfl
  · rfl
  · rfl
  · change ((Mdel.facePerm ^ 5) d_out).fst = d_out.fst
    rw [h5]

theorem adj_deg5OuterVert_succ [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5) (i : Fin 5) :
    (G.induce ({d₁.fst}ᶜ : Set V)).Adj (deg5OuterVert hM d₁ i) (deg5OuterVert hM d₁ (i + 1)) := by
  rw [← deg5OuterDart_snd hM hcard4 d₁ hdeg5 i]
  exact (((M.deleteVertex hM.2.1 d₁.fst).facePerm ^ i.1) (deleteVertexOuterDart hM d₁)).adj

/-- Canonical vertex colors `1, 2, 3, 4` in `Fin 4` corresponding to `0`, `blue`, `red`, `green`
in `ZMod 2 × ZMod 2` (`1-3` and `2-4` are `red`, `1-4` and `2-3` are `green`, `1-2` and `3-4` are
`blue`). -/
def kleinColor1 : Fin 4 := fin4EquivKlein.symm 0
/-- Canonical vertex color `2` (`blue.toKlein`). -/
def kleinColor2 : Fin 4 := fin4EquivKlein.symm EdgeColor.blue.toKlein
/-- Canonical vertex color `3` (`red.toKlein`). -/
def kleinColor3 : Fin 4 := fin4EquivKlein.symm EdgeColor.red.toKlein
/-- Canonical vertex color `4` (`green.toKlein`). -/
def kleinColor4 : Fin 4 := fin4EquivKlein.symm EdgeColor.green.toKlein

@[simp] theorem fin4EquivKlein_kleinColor1 : fin4EquivKlein kleinColor1 = 0 :=
  fin4EquivKlein.apply_symm_apply _
@[simp] theorem fin4EquivKlein_kleinColor2 : fin4EquivKlein kleinColor2 = EdgeColor.blue.toKlein :=
  fin4EquivKlein.apply_symm_apply _
@[simp] theorem fin4EquivKlein_kleinColor3 : fin4EquivKlein kleinColor3 = EdgeColor.red.toKlein :=
  fin4EquivKlein.apply_symm_apply _
@[simp] theorem fin4EquivKlein_kleinColor4 : fin4EquivKlein kleinColor4 = EdgeColor.green.toKlein :=
  fin4EquivKlein.apply_symm_apply _

private lemma klein_blue_add_red :
    EdgeColor.blue.toKlein + EdgeColor.red.toKlein = EdgeColor.green.toKlein := by
  rw [← EdgeColor.otherSwap_red_blue, EdgeColor.otherSwap_toKlein_of_ne (by decide)]

private lemma klein_red_add_green :
    EdgeColor.red.toKlein + EdgeColor.green.toKlein = EdgeColor.blue.toKlein := by
  rw [← EdgeColor.otherSwap_green_red, EdgeColor.otherSwap_toKlein_of_ne (by decide)]

private lemma klein_green_add_blue :
    EdgeColor.green.toKlein + EdgeColor.blue.toKlein = EdgeColor.red.toKlein := by
  rw [← EdgeColor.otherSwap_blue_green, EdgeColor.otherSwap_toKlein_of_ne (by decide)]

private lemma kleinColors_pairwise_ne :
    kleinColor1 ≠ kleinColor2 ∧ kleinColor1 ≠ kleinColor3 ∧ kleinColor1 ≠ kleinColor4 ∧
    kleinColor2 ≠ kleinColor3 ∧ kleinColor2 ≠ kleinColor4 ∧ kleinColor3 ≠ kleinColor4 := by
  refine ⟨fun h ↦ EdgeColor.toKlein_ne_zero .blue ?_,
    fun h ↦ EdgeColor.toKlein_ne_zero .red ?_,
    fun h ↦ EdgeColor.toKlein_ne_zero .green ?_,
    fun h ↦ absurd (EdgeColor.toKlein_injective (by
      have := congrArg fin4EquivKlein h; simpa using this :
        EdgeColor.blue.toKlein = EdgeColor.red.toKlein)) (by decide),
    fun h ↦ absurd (EdgeColor.toKlein_injective (by
      have := congrArg fin4EquivKlein h; simpa using this :
        EdgeColor.blue.toKlein = EdgeColor.green.toKlein)) (by decide),
    fun h ↦ absurd (EdgeColor.toKlein_injective (by
      have := congrArg fin4EquivKlein h; simpa using this :
        EdgeColor.red.toKlein = EdgeColor.green.toKlein)) (by decide)⟩
  · have := congrArg fin4EquivKlein h; simpa using this.symm
  · have := congrArg fin4EquivKlein h; simpa using this.symm
  · have := congrArg fin4EquivKlein h; simpa using this.symm

/-- **Standard Mandatory Degree-`5` Neighbor Coloring (`RGB2_nolineno.tex:122, 177`)**: assigns
`(v₁, v₂, v₃, v₄, v₅) ↦ (1, 2, 3, 4, 2)` around `d₁.fst`. -/
def Deg5StandardColoring [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) : Prop :=
  C (deg5OuterVert hM d₁ 0) = kleinColor1 ∧
  C (deg5OuterVert hM d₁ 1) = kleinColor2 ∧
  C (deg5OuterVert hM d₁ 2) = kleinColor3 ∧
  C (deg5OuterVert hM d₁ 3) = kleinColor4 ∧
  C (deg5OuterVert hM d₁ 4) = kleinColor2

theorem deg5StandardColoring_iff [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₁ : G.Dart)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    Deg5StandardColoring hM d₁ C ↔
      C (deg5OuterVert hM d₁ 0) = kleinColor1 ∧
      C (deg5OuterVert hM d₁ 1) = kleinColor2 ∧
      C (deg5OuterVert hM d₁ 2) = kleinColor3 ∧
      C (deg5OuterVert hM d₁ 3) = kleinColor4 ∧
      C (deg5OuterVert hM d₁ 4) = kleinColor2 := Iff.rfl

private lemma false_of_ep_missing_neighbor_color {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) (v₀ : V)
    (C : (G.induce ({v₀}ᶜ : Set V)).Coloring (Fin 4)) (k : Fin 4)
    (hmiss : ∀ u : ({v₀}ᶜ : Set V), G.Adj v₀ u.1 → C u ≠ k) : False := by
  classical
  apply hEP.not_colorable_four
  refine ⟨Coloring.mk (fun x ↦ if hx : x = v₀ then k else C ⟨x, hx⟩) fun {x y} hxy ↦ ?_⟩
  by_cases hx : x = v₀
  · subst hx; have hy : y ≠ x := hxy.ne'
    simp only [↓reduceDIte, hy]; exact (hmiss ⟨y, hy⟩ hxy).symm
  · by_cases hy : y = v₀
    · subst hy; simp only [hx, ↓reduceDIte]; exact hmiss ⟨x, hx⟩ hxy.symm
    · simp only [hx, hy, ↓reduceDIte]; exact C.valid hxy

/-- **Mandatory `4`-Color Usage on Degree-`5` Neighbors (`RGB2_nolineno.tex:177`)**: every proper
`4`-coloring of `EP - {v₀}` uses all `4` colors on the `5` neighbors of `v₀`. -/
theorem deg5_neighbors_surjective_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    Function.Surjective (fun i : Fin 5 ↦ C (deg5OuterVert hEP.isMPG d₁ i)) := by
  intro k
  by_contra hnone
  push Not at hnone
  exact false_of_ep_missing_neighbor_color hEP d₁.fst C k fun u hu ↦ by
    obtain ⟨i, rfl⟩ := exists_deg5OuterVert_of_adj hEP.isMPG d₁ hdeg5 hu
    exact hnone i

/-- **Mandatory Neighbor Normalization (`RGB2_nolineno.tex:174-177`)**: for every `4`-coloring `C`
of `EP - {v₀}` around a degree-`5` vertex `v₀ = d₁.fst`, there exist a cyclic rotation `k : Fin 5`
and a vertex-color permutation `π : Perm (Fin 4)` normalizing `C` on `(w (k+0), ..., w (k+4))` to
`(kleinColor1, kleinColor2, kleinColor3, kleinColor4, kleinColor2)`. -/
theorem exists_cyclic_perm_deg5_colors_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    ∃ (k : Fin 5) (π : Perm (Fin 4)),
      π (C (deg5OuterVert hEP.isMPG d₁ (k + 0))) = kleinColor1 ∧
      π (C (deg5OuterVert hEP.isMPG d₁ (k + 1))) = kleinColor2 ∧
      π (C (deg5OuterVert hEP.isMPG d₁ (k + 2))) = kleinColor3 ∧
      π (C (deg5OuterVert hEP.isMPG d₁ (k + 3))) = kleinColor4 ∧
      π (C (deg5OuterVert hEP.isMPG d₁ (k + 4))) = kleinColor2 := by
  have hcard6 := six_le_card_of_ep hEP
  let w := deg5OuterVert hEP.isMPG d₁
  let f : Fin 5 → Fin 4 := fun i ↦ C (w i)
  have hsurj := deg5_neighbors_surjective_of_ep hEP d₁ hdeg5 C
  have hadj_ne : ∀ i : Fin 5, f i ≠ f (i + 1) :=
    fun i ↦ C.valid (adj_deg5OuterVert_succ hEP.isMPG (by omega) d₁ hdeg5 i)
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have hk_ex : ∃ k : Fin 5, f (k + 1) = f (k + 4) := by
    revert hab hfab
    fin_cases a <;> fin_cases b <;>
      first
      | (intro h; exact (h rfl).elim)
      | (intro _ h; exact ⟨0, h⟩) | (intro _ h; exact ⟨0, h.symm⟩)
      | (intro _ h; exact ⟨1, h⟩) | (intro _ h; exact ⟨1, h.symm⟩)
      | (intro _ h; exact ⟨2, h⟩) | (intro _ h; exact ⟨2, h.symm⟩)
      | (intro _ h; exact ⟨3, h⟩) | (intro _ h; exact ⟨3, h.symm⟩)
      | (intro _ h; exact ⟨4, h⟩) | (intro _ h; exact ⟨4, h.symm⟩)
      | (intro _ h; exact (hadj_ne 0 h).elim) | (intro _ h; exact (hadj_ne 0 h.symm).elim)
      | (intro _ h; exact (hadj_ne 1 h).elim) | (intro _ h; exact (hadj_ne 1 h.symm).elim)
      | (intro _ h; exact (hadj_ne 2 h).elim) | (intro _ h; exact (hadj_ne 2 h.symm).elim)
      | (intro _ h; exact (hadj_ne 3 h).elim) | (intro _ h; exact (hadj_ne 3 h.symm).elim)
      | (intro _ h; exact (hadj_ne 4 h).elim) | (intro _ h; exact (hadj_ne 4 h.symm).elim)
  obtain ⟨k, hfk⟩ := hk_ex
  let g : Fin 4 → Fin 4
    | ⟨0, _⟩ => f (k + 0)
    | ⟨1, _⟩ => f (k + 1)
    | ⟨2, _⟩ => f (k + 2)
    | ⟨3, _⟩ => f (k + 3)
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨i, rfl⟩ := hsurj y
    have hi : i = k + 0 ∨ i = k + 1 ∨ i = k + 2 ∨ i = k + 3 ∨ i = k + 4 := by
      fin_cases k <;> fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨1, hfk⟩
  let eg : Perm (Fin 4) :=
    Equiv.ofBijective g ⟨Finite.injective_iff_surjective.mpr hg_surj, hg_surj⟩
  let t : Fin 4 → Fin 4
    | ⟨0, _⟩ => kleinColor1
    | ⟨1, _⟩ => kleinColor2
    | ⟨2, _⟩ => kleinColor3
    | ⟨3, _⟩ => kleinColor4
  obtain ⟨h12, h13, h14, h23, h24, h34⟩ := kleinColors_pairwise_ne
  have ht_inj : Function.Injective t := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> first | rfl | exact False.elim (by
      dsimp only [t] at hxy
      first | exact h12 hxy | exact h13 hxy | exact h14 hxy | exact h23 hxy | exact h24 hxy
            | exact h34 hxy | exact h12 hxy.symm | exact h13 hxy.symm | exact h14 hxy.symm
            | exact h23 hxy.symm | exact h24 hxy.symm | exact h34 hxy.symm)
  let et : Perm (Fin 4) :=
    Equiv.ofBijective t ⟨ht_inj, Finite.injective_iff_surjective.mp ht_inj⟩
  let π : Perm (Fin 4) := eg.symm.trans et
  have hπ : ∀ j : Fin 4, π (g j) = t j := fun j ↦ by
    change et (eg.symm (eg j)) = t j
    rw [eg.symm_apply_apply]; rfl
  refine ⟨k, π, hπ 0, hπ 1, hπ 2, hπ 3, ?_⟩
  change π (f (k + 4)) = kleinColor2
  rw [← hfk]; exact hπ 1

/-- Every degree-`5` vertex `v₀` in `EP` admits an incident dart `d₁` (`d₁.fst = v₀`) and a proper
`4`-coloring `C` of `EP - {v₀}` satisfying `Deg5StandardColoring hEP.isMPG d₁ C`. -/
theorem exists_deg5StandardColoring_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) {v₀ : V} (hdeg5 : G.degree v₀ = 5) :
    ∃ (d₁ : G.Dart) (_ : d₁.fst = v₀)
      (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)),
      Deg5StandardColoring hEP.isMPG d₁ C := by
  have hpos : 0 < (G.neighborFinset v₀).card := by rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hpos
  let e₀ : G.Dart := ⟨(v₀, u₀), (mem_neighborFinset G v₀ u₀).mp hu₀⟩
  obtain ⟨C₀⟩ := colorable_four_deleteVertex_of_ep hEP e₀.fst
  obtain ⟨k, π, hk0, hk1, hk2, hk3, hk4⟩ :=
    exists_cyclic_perm_deg5_colors_of_ep hEP e₀ hdeg5 C₀
  let d₁ : G.Dart := (M.rot⁻¹ ^ k.1) e₀
  have hd₁_fst : d₁.fst = e₀.fst := rotInv_pow_fst M e₀ k.1
  have hmin : Function.minimalPeriod (M.rot⁻¹ : Perm G.Dart) e₀ = 5 := by
    rw [minimalPeriod_rotInv, minimalPeriod_rot_eq_degree M e₀]
    exact hdeg5
  have hrot5 : ((M.rot⁻¹ : Perm G.Dart) ^ 5) e₀ = e₀ := by
    simpa only [Perm.coe_pow, ← hmin] using
      Function.iterate_minimalPeriod (f := (M.rot⁻¹ : Perm G.Dart)) (x := e₀)
  let castV : G.induce ({d₁.fst}ᶜ : Set V) ≃g G.induce ({e₀.fst}ᶜ : Set V) :=
    { toFun := fun x ↦ ⟨x.1, hd₁_fst ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, hd₁_fst.symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  let C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4) :=
    Coloring.mk (fun x ↦ π (C₀ (castV x))) fun {x y} hxy heq ↦
      C₀.valid ((castV.map_rel_iff).mpr hxy) (π.injective heq)
  have hw_eq : ∀ i : Fin 5, castV (deg5OuterVert hEP.isMPG d₁ i) =
      deg5OuterVert hEP.isMPG e₀ (k + i) := by
    intro i
    apply Subtype.ext
    change (deg5OuterVert hEP.isMPG d₁ i).1 = (deg5OuterVert hEP.isMPG e₀ (k + i)).1
    rw [deg5OuterVert_val, deg5OuterVert_val]
    change ((M.rot⁻¹ ^ i.1) ((M.rot⁻¹ ^ k.1) e₀)).snd = ((M.rot⁻¹ ^ (k + i).1) e₀).snd
    rw [← Perm.mul_apply, ← pow_add]
    have hpow_mod : ∀ m : ℕ, (M.rot⁻¹ ^ m) e₀ = (M.rot⁻¹ ^ (m % 5)) e₀ := by
      intro m
      rw [Perm.coe_pow, Perm.coe_pow, ← hmin]
      exact (Function.iterate_mod_minimalPeriod_eq (f := (M.rot⁻¹ : Perm G.Dart))
        (x := e₀) (n := m)).symm
    rw [hpow_mod (i.1 + k.1), hpow_mod (k + i).1]
    have hmod : (i.1 + k.1) % 5 = (k + i).1 % 5 := by
      rw [Fin.val_add, Nat.add_comm i.1 k.1, Nat.mod_mod]
    rw [hmod]
  refine ⟨d₁, hd₁_fst, C, ?_, ?_, ?_, ?_, ?_⟩
  · change π (C₀ (castV _)) = _; rw [hw_eq 0]; exact hk0
  · change π (C₀ (castV _)) = _; rw [hw_eq 1]; exact hk1
  · change π (C₀ (castV _)) = _; rw [hw_eq 2]; exact hk2
  · change π (C₀ (castV _)) = _; rw [hw_eq 3]; exact hk3
  · change π (C₀ (castV _)) = _; rw [hw_eq 4]; exact hk4

/-- **Mandatory Outer Pentagon Edge Colors (`RGB2_nolineno.tex:178`)**: under
`Deg5StandardColoring`, the 5 outer boundary edges `(e₀, e₁, e₂, e₃, e₄)` receive colors
`(.blue, .green, .blue, .red, .blue)` (in cyclic order starting from `e₃`:
`[red, blue, blue, green, blue]`). -/
theorem deg5_outer_edge_colors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hM d₁ C) :
    let hSemi := isSemiMPG_deleteVertex hM hcard4 d₁
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let w := deg5OuterVert hM d₁
    T_rgb.color s(w 0, w 1) = .blue ∧
    T_rgb.color s(w 1, w 2) = .green ∧
    T_rgb.color s(w 2, w 3) = .blue ∧
    T_rgb.color s(w 3, w 4) = .red ∧
    T_rgb.color s(w 4, w 0) = .blue := by
  intro hSemi T_rgb w
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hC
  have hadj := adj_deg5OuterVert_succ hM hcard4 d₁ hdeg5
  have h1 := hadj 0; have h2 := hadj 1; have h3 := hadj 2; have h4 := hadj 3; have h5 := hadj 4
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 0) (w 1) at h1
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 1) (w 2) at h2
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 2) (w 3) at h3
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 3) (w 4) at h4
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 4) (w 0) at h5
  refine ⟨EdgeColor.toKlein_injective ?_, EdgeColor.toKlein_injective ?_,
    EdgeColor.toKlein_injective ?_, EdgeColor.toKlein_injective ?_,
    EdgeColor.toKlein_injective ?_⟩
  · have h := hSemi.rgbTilingOfColoringFour_toKlein C h1
    change (T_rgb.color s(w 0, w 1)).toKlein = _ at h
    rw [h, hc0, hc1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, sub_zero]
  · have h := hSemi.rgbTilingOfColoringFour_toKlein C h2
    change (T_rgb.color s(w 1, w 2)).toKlein = _ at h
    rw [h, hc1, hc2, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor3, klein_sub_eq_add,
      add_comm, klein_blue_add_red]
  · have h := hSemi.rgbTilingOfColoringFour_toKlein C h3
    change (T_rgb.color s(w 2, w 3)).toKlein = _ at h
    rw [h, hc2, hc3, fin4EquivKlein_kleinColor3, fin4EquivKlein_kleinColor4, klein_sub_eq_add,
      add_comm, klein_red_add_green]
  · have h := hSemi.rgbTilingOfColoringFour_toKlein C h4
    change (T_rgb.color s(w 3, w 4)).toKlein = _ at h
    rw [h, hc3, hc4, fin4EquivKlein_kleinColor4, fin4EquivKlein_kleinColor2, klein_sub_eq_add,
      add_comm, klein_green_add_blue]
  · have h := hSemi.rgbTilingOfColoringFour_toKlein C h5
    change (T_rgb.color s(w 4, w 0)).toKlein = _ at h
    rw [h, hc4, hc0, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor1, klein_sub_eq_add,
      zero_add]

/-- **Impossibility of `[red, blue, blue, blue, green]` on `Ω` (`RGB2_nolineno.tex:178`)**: no
`RGBTiling` on `EP - {v₀}` (`deg(v₀) = 5`) can assign `(.red, .blue, .blue, .blue, .green)` around
the outer pentagon `Ω`, as doing so uses only `3` vertex colors on `N(v₀)` and makes `EP`
`4`-colorable. -/
theorem not_deg5_outer_colors_rbbbg_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    (T_rgb : RGBTiling (M.deleteVertex hEP.isMPG.2.1 d₁.fst)
      (deleteVertexOuterDart hEP.isMPG d₁)) :
    let w := deg5OuterVert hEP.isMPG d₁
    ¬ (T_rgb.color s(w 0, w 1) = .red ∧
       T_rgb.color s(w 1, w 2) = .blue ∧
       T_rgb.color s(w 2, w 3) = .blue ∧
       T_rgb.color s(w 3, w 4) = .blue ∧
       T_rgb.color s(w 4, w 0) = .green) := by
  intro w ⟨he0, he1, he2, he3, _⟩
  have hcard6 := six_le_card_of_ep hEP
  have hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  obtain ⟨φ, hφ⟩ := hSemi.exists_klein_coloring_of_rgbTiling T_rgb
  let C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4) :=
    Coloring.mk (fun x ↦ fin4EquivKlein.symm (φ x - φ (w 0))) fun {x y} hxy heq ↦ by
      have hsub : φ x - φ (w 0) = φ y - φ (w 0) := fin4EquivKlein.symm.injective heq
      have hxy_eq : φ y = φ x := (sub_left_inj.mp hsub).symm
      have hd := hφ hxy
      rw [hxy_eq, sub_self] at hd
      exact EdgeColor.toKlein_ne_zero _ hd.symm
  have hadj := adj_deg5OuterVert_succ hEP.isMPG (by omega) d₁ hdeg5
  have h01 := hadj 0; have h12 := hadj 1; have h23 := hadj 2; have h34 := hadj 3
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 0) (w 1) at h01
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 1) (w 2) at h12
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 2) (w 3) at h23
  change (G.induce ({d₁.fst}ᶜ : Set V)).Adj (w 3) (w 4) at h34
  have hstep : ∀ {a b}, (G.induce ({d₁.fst}ᶜ : Set V)).Adj a b →
      φ b - φ (w 0) = (φ a - φ (w 0)) + (T_rgb.color s(a, b)).toKlein := fun hab ↦ by
    rw [klein_sub_eq_add, klein_sub_eq_add, ← hφ hab, klein_sub_eq_add]
    abel_nf
    rw [CharTwo.two_zsmul, add_zero]
  have hw0 : φ (w 0) - φ (w 0) = 0 := sub_self _
  have hw1 : φ (w 1) - φ (w 0) = EdgeColor.red.toKlein := by
    rw [hstep h01, hw0, he0, zero_add]
  have hw2 : φ (w 2) - φ (w 0) = EdgeColor.green.toKlein := by
    rw [hstep h12, hw1, he1, add_comm, klein_blue_add_red]
  have hw3 : φ (w 3) - φ (w 0) = EdgeColor.red.toKlein := by
    rw [hstep h23, hw2, he2, klein_green_add_blue]
  have hw4 : φ (w 4) - φ (w 0) = EdgeColor.green.toKlein := by
    rw [hstep h34, hw3, he3, add_comm, klein_blue_add_red]
  obtain ⟨i, hi⟩ := deg5_neighbors_surjective_of_ep hEP d₁ hdeg5 C kleinColor2
  have hik : φ (w i) - φ (w 0) = EdgeColor.blue.toKlein := by
    have h := congrArg fin4EquivKlein hi
    change fin4EquivKlein (fin4EquivKlein.symm (φ (w i) - φ (w 0))) = _ at h
    simpa [fin4EquivKlein.apply_symm_apply] using h
  fin_cases i
  · exact EdgeColor.toKlein_ne_zero .blue (hik.symm.trans hw0)
  · exact absurd (EdgeColor.toKlein_injective (hw1.symm.trans hik)) (by decide)
  · exact absurd (EdgeColor.toKlein_injective (hw2.symm.trans hik)) (by decide)
  · exact absurd (EdgeColor.toKlein_injective (hw3.symm.trans hik)) (by decide)
  · exact absurd (EdgeColor.toKlein_injective (hw4.symm.trans hik)) (by decide)

private lemma klein_eq_or_add_of_colorGraph_walk {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : H.Coloring (Fin 4)) (c : EdgeColor) {u v : U}
    (p : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk u v)
    {x : U} (hx : x ∈ p.support) :
    fin4EquivKlein (C x) = fin4EquivKlein (C u) ∨
      fin4EquivKlein (C x) = fin4EquivKlein (C u) + c.toKlein := by
  induction p with
  | nil =>
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact Or.inl (congrArg (fun z ↦ fin4EquivKlein (C z)) hx)
  | @cons a b _ hab q ih =>
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact Or.inl rfl
    · rw [RGBTiling.colorGraph_adj] at hab
      have htk := hM₀.rgbTilingOfColoringFour_toKlein C hab.1
      rw [hab.2, klein_sub_eq_add] at htk
      have hb : fin4EquivKlein (C b) = fin4EquivKlein (C a) + c.toKlein := by
        calc fin4EquivKlein (C b)
            = (fin4EquivKlein (C b) + fin4EquivKlein (C a)) + fin4EquivKlein (C a) := by
                rw [add_assoc, klein_add_self, add_zero]
          _ = fin4EquivKlein (C a) + c.toKlein := by rw [htk, add_comm]
      rcases ih hxq with h1 | h2
      · exact Or.inr (h1.trans hb)
      · refine Or.inl ?_
        rw [h2, hb, add_assoc, klein_add_self, add_zero]

private def liftColorGraphWalk {U : Type*} {H : SimpleGraph U} {M₀ : PlanarMap H}
    {d₀ : H.Dart} (T : RGBTiling M₀ d₀) (c : EdgeColor) :
    (T.colorGraph c) →g H :=
  ⟨id, fun h ↦ (T.colorGraph_adj c _ _).mp h |>.1⟩

private def colorGraphToEdgeSubgraph {U : Type*} {H : SimpleGraph U} {M₀ : PlanarMap H}
    {d₀ : H.Dart} (T : RGBTiling M₀ d₀) (c : EdgeColor) :
    T.colorGraph c →g edgeSubgraph H (T.colorSet c) :=
  ⟨id, fun h ↦ by
    have h' := (T.colorGraph_adj c _ _).mp h
    exact edgeSubgraph_adj.mpr ⟨h'.1, (T.mem_colorSet c _).mpr h'⟩⟩

private def edgeSubgraphToColorGraph {U : Type*} {H : SimpleGraph U} {M₀ : PlanarMap H}
    {d₀ : H.Dart} (T : RGBTiling M₀ d₀) (c : EdgeColor) :
    edgeSubgraph H (T.colorSet c) →g T.colorGraph c :=
  ⟨id, fun h ↦ by
    have h' := edgeSubgraph_adj.mp h
    exact (T.colorGraph_adj c _ _).mpr ⟨h'.1, ((T.mem_colorSet c _).mp h'.2).2⟩⟩

private lemma edgeSubgraph_connectedComponentMk_eq_iff {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} (T : RGBTiling M₀ d₀) (c : EdgeColor) {u v : U} :
    (edgeSubgraph H (T.colorSet c)).connectedComponentMk u =
      (edgeSubgraph H (T.colorSet c)).connectedComponentMk v ↔
      (T.colorGraph c).Reachable u v := by
  rw [ConnectedComponent.eq]
  constructor
  · rintro ⟨p⟩; exact ⟨p.map (edgeSubgraphToColorGraph T c)⟩
  · rintro ⟨p⟩; exact ⟨p.map (colorGraphToEdgeSubgraph T c)⟩

private lemma non_alternating_walk_disjoint {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : H.Coloring (Fin 4)) (c : EdgeColor) {u₁ v₁ u₂ v₂ : U}
    (P : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk u₁ v₁)
    (Q : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk u₂ v₂)
    (hdiff : fin4EquivKlein (C u₁) ≠ fin4EquivKlein (C u₂) ∧
             fin4EquivKlein (C u₁) ≠ fin4EquivKlein (C u₂) + c.toKlein) :
    let T_rgb := hM₀.rgbTilingOfColoringFour C
    let PH := P.map (liftColorGraphWalk T_rgb c)
    let QH := Q.map (liftColorGraphWalk T_rgb c)
    Disjoint (Set.range fun x : {u // u ∈ PH.support} ↦ x.1)
      (Set.range fun y : {u // u ∈ QH.support} ↦ y.1) := by
  intro T_rgb PH QH
  rw [Set.disjoint_left]
  rintro z ⟨⟨x₁, hxP⟩, hx_eq⟩ ⟨⟨y₁, hyQ⟩, hy_eq⟩
  have hx0 : z ∈ PH.support := by rw [← hx_eq]; exact hxP
  have hy0 : z ∈ QH.support := by rw [← hy_eq]; exact hyQ
  have hx' : z ∈ P.support := by
    rw [Walk.support_map] at hx0
    rcases List.mem_map.mp hx0 with ⟨a, ha, ha_eq⟩
    exact ha_eq ▸ ha
  have hy' : z ∈ Q.support := by
    rw [Walk.support_map] at hy0
    rcases List.mem_map.mp hy0 with ⟨b, hb, hb_eq⟩
    exact hb_eq ▸ hb
  rcases klein_eq_or_add_of_colorGraph_walk hM₀ C c P hx' with h1 | h1 <;>
    rcases klein_eq_or_add_of_colorGraph_walk hM₀ C c Q hy' with h2 | h2
  · exact hdiff.1 (h1.symm.trans h2)
  · exact hdiff.2 (h1.symm.trans h2)
  · exact hdiff.2 (by
      have h := congrArg (· + c.toKlein) (h1.symm.trans h2)
      rwa [add_assoc, klein_add_self, add_zero] at h)
  · exact hdiff.1 (add_right_cancel (h1.symm.trans h2))

private lemma not_mem_singleton_component_of_color_diff {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : H.Coloring (Fin 4)) (c : EdgeColor) {u z : U}
    (hne1 : fin4EquivKlein (C u) ≠ fin4EquivKlein (C z))
    (hne2 : fin4EquivKlein (C u) + c.toKlein ≠ fin4EquivKlein (C z)) :
    (edgeSubgraph H ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk z ≠
      (edgeSubgraph H ((hM₀.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk u := by
  intro hm
  obtain ⟨p⟩ := (edgeSubgraph_connectedComponentMk_eq_iff (hM₀.rgbTilingOfColoringFour C) c).mp
    hm.symm
  rcases klein_eq_or_add_of_colorGraph_walk hM₀ C c p p.end_mem_support with hk | hk
  · exact hne1 hk.symm
  · exact hne2 hk.symm

private lemma not_reachable_of_four_verts {U : Type*} [Finite U] {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n)
    (C : H.Coloring (Fin 4)) (c : EdgeColor) {k₀ k₁ k₂ k₃ : ℕ}
    (hk01 : k₀ < k₁) (hk12 : k₁ < k₂) (hk23 : k₂ < k₃) (hk3n : k₃ < n)
    (hdiff : fin4EquivKlein (C ((M₀.facePerm ^ k₀) d₀).fst) ≠
        fin4EquivKlein (C ((M₀.facePerm ^ k₁) d₀).fst) ∧
      fin4EquivKlein (C ((M₀.facePerm ^ k₀) d₀).fst) ≠
        fin4EquivKlein (C ((M₀.facePerm ^ k₁) d₀).fst) + c.toKlein)
    (P : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk
      ((M₀.facePerm ^ k₀) d₀).fst ((M₀.facePerm ^ k₂) d₀).fst)
    (Q : ((hM₀.rgbTilingOfColoringFour C).colorGraph c).Walk
      ((M₀.facePerm ^ k₁) d₀).fst ((M₀.facePerm ^ k₃) d₀).fst) : False :=
  not_disjoint_alternating_face_quad hM₀.2.1 M₀ d₀ hk01 hk12 hk23
    (by rw [hM₀.2.2.1]; exact hk3n)
    (P.map (liftColorGraphWalk _ c)) (Q.map (liftColorGraphWalk _ c))
    (non_alternating_walk_disjoint hM₀ C c P Q hdiff)

private lemma reachable_of_unique_pair_colors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) (c : EdgeColor)
    {i₀ i₁ : Fin 5} (hne_idx : i₀ ≠ i₁) (k₀ : Fin 4)
    (hi₀ : C (deg5OuterVert hEP.isMPG d₁ i₀) = k₀)
    (hi₁ : fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ i₁)) =
      fin4EquivKlein k₀ + c.toKlein)
    (hother : ∀ j : Fin 5, j ≠ i₀ → j ≠ i₁ →
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ j)) ≠ fin4EquivKlein k₀ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ j)) ≠ fin4EquivKlein k₀ + c.toKlein) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    (T_rgb.colorGraph c).Reachable
      (deg5OuterVert hEP.isMPG d₁ i₀) (deg5OuterVert hEP.isMPG d₁ i₁) := by
  intro hSemi T_rgb
  let Gdel := G.induce ({d₁.fst}ᶜ : Set V)
  let w := deg5OuterVert hEP.isMPG d₁
  by_contra hnot
  let K₀ := (edgeSubgraph Gdel (T_rgb.colorSet c)).connectedComponentMk (w i₀)
  let C' := vcsColoring hSemi C c K₀
  refine false_of_ep_missing_neighbor_color hEP d₁.fst C' k₀ fun u hu heq ↦ ?_
  obtain ⟨j, rfl⟩ := exists_deg5OuterVert_of_adj hEP.isMPG d₁ hdeg5 hu
  by_cases hj0 : j = i₀
  · subst hj0
    have hk := vcsColoring_toKlein_of_mem hSemi C c K₀ rfl
    change fin4EquivKlein (C' (w j)) = _ at hk
    rw [heq, hi₀] at hk
    have h0 : (0 : ZMod 2 × ZMod 2) = c.toKlein := by
      have h' := congrArg (fun x ↦ fin4EquivKlein k₀ + x) hk
      simpa [← add_assoc, klein_add_self] using h'
    exact EdgeColor.toKlein_ne_zero c h0.symm
  · by_cases hj1 : j = i₁
    · subst hj1
      have hnj1 : (edgeSubgraph Gdel (T_rgb.colorSet c)).connectedComponentMk (w j) ≠ K₀ :=
        fun hm ↦ hnot ((edgeSubgraph_connectedComponentMk_eq_iff T_rgb c).mp hm.symm)
      have hC'j : C' (w j) = C (w j) := vcsColoring_apply_of_notMem hSemi C c K₀ hnj1
      have hk := congrArg fin4EquivKlein (hC'j.symm.trans heq)
      rw [hi₁] at hk
      have h0 : c.toKlein = 0 := by
        have h' := congrArg (fun x ↦ fin4EquivKlein k₀ + x) hk
        simp [← add_assoc, klein_add_self] at h'
      exact EdgeColor.toKlein_ne_zero c h0
    · obtain ⟨hn1, hn2⟩ := hother j hj0 hj1
      have hnj : (edgeSubgraph Gdel (T_rgb.colorSet c)).connectedComponentMk (w j) ≠ K₀ :=
        not_mem_singleton_component_of_color_diff hSemi C c
          (by rw [hi₀]; exact hn1.symm) (by rw [hi₀]; exact hn2.symm)
      have hC'j : C' (w j) = C (w j) := vcsColoring_apply_of_notMem hSemi C c K₀ hnj
      exact hn1 (congrArg fin4EquivKlein (hC'j.symm.trans heq))

/-- **Mandatory Red Kempe Chain $K_r|_{v_1}^{v_3}$ (`RGB2_nolineno.tex:161, 179`)**: under
`Deg5StandardColoring` on `EP - {v₀}`, `v₁` (`w 0`) and `v₃` (`w 2`) are `.red`-reachable. -/
theorem reachable_red_v1_v3 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    (T_rgb.colorGraph .red).Reachable
      (deg5OuterVert hEP.isMPG d₁ 0) (deg5OuterVert hEP.isMPG d₁ 2) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hC
  refine reachable_of_unique_pair_colors hEP d₁ hdeg5 C .red (by decide) kleinColor1 hc0
    (by rw [hc2, fin4EquivKlein_kleinColor3, fin4EquivKlein_kleinColor1, zero_add]) fun j h0 h2 ↦ ?_
  fin_cases j
  · exact (h0 rfl).elim
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) ≠ _
    rw [hc1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .blue,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
  · exact (h2 rfl).elim
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 3)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 3)) ≠ _
    rw [hc3, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor4, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .green,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 4)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 4)) ≠ _
    rw [hc4, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .blue,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩

/-- **Forbidden Red Kempe Chain $v_2 \not\sim_r v_4$ (`RGB2_nolineno.tex:140, 195`)**: under
`Deg5StandardColoring` on `EP - {v₀}`, `v₂` (`w 1`) and `v₄` (`w 3`) are NOT `.red`-reachable. -/
theorem not_reachable_red_v2_v4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    ¬ (T_rgb.colorGraph .red).Reachable
      (deg5OuterVert hEP.isMPG d₁ 1) (deg5OuterVert hEP.isMPG d₁ 3) := by
  intro hSemi T_rgb hreach24
  obtain ⟨P⟩ := reachable_red_v1_v3 hEP d₁ hdeg5 hC
  obtain ⟨Q⟩ := hreach24
  have hdiff : fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 0)) ≠
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 0)) ≠
        fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) + EdgeColor.red.toKlein := by
    rw [hC.1, hC.2.1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, klein_blue_add_red]
    exact ⟨(EdgeColor.toKlein_ne_zero .blue).symm, (EdgeColor.toKlein_ne_zero .green).symm⟩
  exact not_reachable_of_four_verts hSemi C .red (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
    (by decide) (by decide) (by decide) (by decide) hdiff P Q

/-- **Mandatory Green Kempe Chain $K_g|_{v_1}^{v_4}$ (`RGB2_nolineno.tex:161, 179`)**: under
`Deg5StandardColoring` on `EP - {v₀}`, `v₁` (`w 0`) and `v₄` (`w 3`) are `.green`-reachable. -/
theorem reachable_green_v1_v4 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    (T_rgb.colorGraph .green).Reachable
      (deg5OuterVert hEP.isMPG d₁ 0) (deg5OuterVert hEP.isMPG d₁ 3) := by
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hC
  refine reachable_of_unique_pair_colors hEP d₁ hdeg5 C .green (by decide) kleinColor1 hc0
    (by rw [hc3, fin4EquivKlein_kleinColor4, fin4EquivKlein_kleinColor1, zero_add]) fun j h0 h3 ↦ ?_
  fin_cases j
  · exact (h0 rfl).elim
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 1)) ≠ _
    rw [hc1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .blue,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 2)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 2)) ≠ _
    rw [hc2, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor3, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .red,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
  · exact (h3 rfl).elim
  · change fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 4)) ≠ _ ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 4)) ≠ _
    rw [hc4, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, zero_add]
    exact ⟨EdgeColor.toKlein_ne_zero .blue,
      fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩

/-- **Forbidden Green Kempe Chain $v_3 \not\sim_g v_5$ (`RGB2_nolineno.tex:141`)**: under
`Deg5StandardColoring` on `EP - {v₀}`, `v₃` (`w 2`) and `v₅` (`w 4`) are NOT `.green`-reachable. -/
theorem not_reachable_green_v3_v5 [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    ¬ (T_rgb.colorGraph .green).Reachable
      (deg5OuterVert hEP.isMPG d₁ 2) (deg5OuterVert hEP.isMPG d₁ 4) := by
  intro hSemi T_rgb hreach35
  obtain ⟨P⟩ := reachable_green_v1_v4 hEP d₁ hdeg5 hC
  obtain ⟨Q⟩ := hreach35
  have hdiff : fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 0)) ≠
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 2)) ∧
      fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 0)) ≠
        fin4EquivKlein (C (deg5OuterVert hEP.isMPG d₁ 2)) + EdgeColor.green.toKlein := by
    rw [hC.1, hC.2.2.1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor3, klein_red_add_green]
    exact ⟨(EdgeColor.toKlein_ne_zero .red).symm, (EdgeColor.toKlein_ne_zero .blue).symm⟩
  exact not_reachable_of_four_verts hSemi C .green (k₀ := 0) (k₁ := 2) (k₂ := 3) (k₃ := 4)
    (by decide) (by decide) (by decide) (by decide) hdiff P Q

/-- **Definition `def:TanglingProperty` (`RGB2_nolineno.tex:164-166`)**: VCS on `rC(v₂)` destroys
`K_g|_{v₁}^{v₄}` and creates `K_g|_{v₃}^{v₅}` while preserving `K_r|_{v₁}^{v₃}`; symmetrically,
VCS on `gC(v₅)` destroys `K_r|_{v₁}^{v₃}` and creates `K_r|_{v₂}^{v₄}` while preserving
`K_g|_{v₁}^{v₄}`. -/
def TanglingProperty [Fintype V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) : Prop :=
  let hSemi := isSemiMPG_deleteVertex hM hcard4 d₁
  let T_rgb := hSemi.rgbTilingOfColoringFour C
  let w := deg5OuterVert hM d₁
  let T_after_v2 := hSemi.rgbTilingOfColoringFour
    (vcsColoring hSemi C .red ((edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 1)))
  let T_after_v5 := hSemi.rgbTilingOfColoringFour
    (vcsColoring hSemi C .green
      ((edgeSubgraph _ (T_rgb.colorSet .green)).connectedComponentMk (w 4)))
  ((T_after_v2.colorGraph .red).Reachable (w 0) (w 2) ∧
   ¬ (T_after_v2.colorGraph .green).Reachable (w 0) (w 3) ∧
   (T_after_v2.colorGraph .green).Reachable (w 2) (w 4)) ∧
  ((T_after_v5.colorGraph .green).Reachable (w 0) (w 3) ∧
   ¬ (T_after_v5.colorGraph .red).Reachable (w 0) (w 2) ∧
   (T_after_v5.colorGraph .red).Reachable (w 1) (w 3))

theorem tanglingProperty_iff [Fintype V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₁ : G.Dart)
    (C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)) :
    TanglingProperty hM hcard4 d₁ C ↔
      let hSemi := isSemiMPG_deleteVertex hM hcard4 d₁
      let T_rgb := hSemi.rgbTilingOfColoringFour C
      let w := deg5OuterVert hM d₁
      let T_after_v2 := hSemi.rgbTilingOfColoringFour
        (vcsColoring hSemi C .red
          ((edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 1)))
      let T_after_v5 := hSemi.rgbTilingOfColoringFour
        (vcsColoring hSemi C .green
          ((edgeSubgraph _ (T_rgb.colorSet .green)).connectedComponentMk (w 4)))
      ((T_after_v2.colorGraph .red).Reachable (w 0) (w 2) ∧
       ¬ (T_after_v2.colorGraph .green).Reachable (w 0) (w 3) ∧
       (T_after_v2.colorGraph .green).Reachable (w 2) (w 4)) ∧
      ((T_after_v5.colorGraph .green).Reachable (w 0) (w 3) ∧
       ¬ (T_after_v5.colorGraph .red).Reachable (w 0) (w 2) ∧
       (T_after_v5.colorGraph .red).Reachable (w 1) (w 3)) := Iff.rfl

private lemma rgbTilingOfColoringFour_congr_n {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (h₁ : IsSemiMPG M₀ d₀ n₁) (h₂ : IsSemiMPG M₀ d₀ n₂) (C : H.Coloring (Fin 4)) :
    h₁.rgbTilingOfColoringFour C = h₂.rgbTilingOfColoringFour C := by
  subst hn; rfl

private lemma vcsColoring_congr_n {U : Type*} {H : SimpleGraph U}
    {M₀ : PlanarMap H} {d₀ : H.Dart} {n₁ n₂ : ℕ} (hn : n₁ = n₂)
    (h₁ : IsSemiMPG M₀ d₀ n₁) (h₂ : IsSemiMPG M₀ d₀ n₂) (C : H.Coloring (Fin 4))
    (c : EdgeColor) (v : U) :
    vcsColoring h₁ C c
        ((edgeSubgraph H ((h₁.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v) =
      vcsColoring h₂ C c
        ((edgeSubgraph H ((h₂.rgbTilingOfColoringFour C).colorSet c)).connectedComponentMk v) := by
  subst hn; rfl

private lemma vcs_red_v2_outer_colors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let w := deg5OuterVert hEP.isMPG d₁
    let K₂ := (edgeSubgraph _ (T_rgb.colorSet .red)).connectedComponentMk (w 1)
    let C' := vcsColoring hSemi C .red K₂
    C' (w 0) = kleinColor1 ∧ C' (w 1) = kleinColor4 ∧ C' (w 2) = kleinColor3 ∧
      C' (w 3) = kleinColor4 ∧ C' (w 4) = kleinColor2 := by
  intro hSemi T_rgb w K₂ C'
  let Gdel := G.induce ({d₁.fst}ᶜ : Set V)
  have hcard6 := six_le_card_of_ep hEP
  have hcard4 : 4 ≤ Nat.card V := by omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hC
  have hnot_r24 := not_reachable_red_v2_v4 hEP d₁ hdeg5 ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hcol_34 : T_rgb.color s(w 3, w 4) = .red := by
    have h := (deg5_outer_edge_colors hEP.isMPG hcard4 d₁ hdeg5 ⟨hc0, hc1, hc2, hc3, hc4⟩).2.2.2.1
    change ((isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁).rgbTilingOfColoringFour C).color
      s(w 3, w 4) = .red at h
    rwa [rgbTilingOfColoringFour_congr_n (by rw [minimalPeriod_rot_eq_degree M d₁, hdeg5])
      (isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁) hSemi C] at h
  have hadj_34 := adj_deg5OuterVert_succ hEP.isMPG hcard4 d₁ hdeg5 3
  change Gdel.Adj (w 3) (w 4) at hadj_34
  have hn0 : (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 0) ≠ K₂ :=
    not_mem_singleton_component_of_color_diff hSemi C .red
      (by rw [hc1, hc0, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor1]
          exact EdgeColor.toKlein_ne_zero .blue)
      (by rw [hc1, hc0, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor1, klein_blue_add_red]
          exact EdgeColor.toKlein_ne_zero .green)
  have hn2 : (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 2) ≠ K₂ :=
    not_mem_singleton_component_of_color_diff hSemi C .red
      (by rw [hc1, hc2, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor3]
          exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide))
      (by rw [hc1, hc2, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor3, klein_blue_add_red]
          exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide))
  have hn3 : (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 3) ≠ K₂ := fun hm ↦
    hnot_r24 ((edgeSubgraph_connectedComponentMk_eq_iff T_rgb .red).mp hm.symm)
  have hn4 : (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 4) ≠ K₂ := fun hm ↦
    hn3 ((ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr
      ⟨hadj_34, (T_rgb.mem_colorSet .red _).mpr ⟨hadj_34, hcol_34⟩⟩))).trans hm)
  refine ⟨(vcsColoring_apply_of_notMem hSemi C .red K₂ hn0).trans hc0,
    fin4EquivKlein.injective ?_,
    (vcsColoring_apply_of_notMem hSemi C .red K₂ hn2).trans hc2,
    (vcsColoring_apply_of_notMem hSemi C .red K₂ hn3).trans hc3,
    (vcsColoring_apply_of_notMem hSemi C .red K₂ hn4).trans hc4⟩
  rw [vcsColoring_toKlein_of_mem hSemi C .red K₂ rfl, hc1, fin4EquivKlein_kleinColor2,
    klein_blue_add_red, fin4EquivKlein_kleinColor4]

private lemma vcs_green_v5_outer_colors [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
    let T_rgb := hSemi.rgbTilingOfColoringFour C
    let w := deg5OuterVert hEP.isMPG d₁
    let Kg5 := (edgeSubgraph _ (T_rgb.colorSet .green)).connectedComponentMk (w 4)
    let C' := vcsColoring hSemi C .green Kg5
    C' (w 0) = kleinColor1 ∧ C' (w 1) = kleinColor2 ∧ C' (w 2) = kleinColor3 ∧
      C' (w 3) = kleinColor4 ∧ C' (w 4) = kleinColor3 := by
  intro hSemi T_rgb w Kg5 C'
  let Gdel := G.induce ({d₁.fst}ᶜ : Set V)
  have hcard4 : 4 ≤ Nat.card V := by have := six_le_card_of_ep hEP; omega
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := hC
  have hnot_g35 := not_reachable_green_v3_v5 hEP d₁ hdeg5 ⟨hc0, hc1, hc2, hc3, hc4⟩
  have hcol_12 : T_rgb.color s(w 1, w 2) = .green := by
    have h := (deg5_outer_edge_colors hEP.isMPG hcard4 d₁ hdeg5 ⟨hc0, hc1, hc2, hc3, hc4⟩).2.1
    change ((isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁).rgbTilingOfColoringFour C).color
      s(w 1, w 2) = .green at h
    rwa [rgbTilingOfColoringFour_congr_n (by rw [minimalPeriod_rot_eq_degree M d₁, hdeg5])
      (isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁) hSemi C] at h
  have hadj_12 := adj_deg5OuterVert_succ hEP.isMPG hcard4 d₁ hdeg5 1
  change Gdel.Adj (w 1) (w 2) at hadj_12
  have hng0 : (edgeSubgraph Gdel (T_rgb.colorSet .green)).connectedComponentMk (w 0) ≠ Kg5 :=
    not_mem_singleton_component_of_color_diff hSemi C .green
      (by rw [hc4, hc0, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor1]
          exact EdgeColor.toKlein_ne_zero .blue)
      (by rw [hc4, hc0, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor1, add_comm,
            klein_green_add_blue]
          exact EdgeColor.toKlein_ne_zero .red)
  have hng2 : (edgeSubgraph Gdel (T_rgb.colorSet .green)).connectedComponentMk (w 2) ≠ Kg5 :=
    fun hm ↦ hnot_g35 ((edgeSubgraph_connectedComponentMk_eq_iff T_rgb .green).mp hm)
  have hng1 : (edgeSubgraph Gdel (T_rgb.colorSet .green)).connectedComponentMk (w 1) ≠ Kg5 :=
    fun hm ↦ hng2 ((ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr
      ⟨hadj_12, (T_rgb.mem_colorSet .green _).mpr ⟨hadj_12, hcol_12⟩⟩))).symm.trans hm)
  have hng3 : (edgeSubgraph Gdel (T_rgb.colorSet .green)).connectedComponentMk (w 3) ≠ Kg5 :=
    not_mem_singleton_component_of_color_diff hSemi C .green
      (by rw [hc4, hc3, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor4]
          exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide))
      (by rw [hc4, hc3, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor4, add_comm,
            klein_green_add_blue]
          exact fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide))
  refine ⟨(vcsColoring_apply_of_notMem hSemi C .green Kg5 hng0).trans hc0,
    (vcsColoring_apply_of_notMem hSemi C .green Kg5 hng1).trans hc1,
    (vcsColoring_apply_of_notMem hSemi C .green Kg5 hng2).trans hc2,
    (vcsColoring_apply_of_notMem hSemi C .green Kg5 hng3).trans hc3,
    fin4EquivKlein.injective ?_⟩
  rw [vcsColoring_toKlein_of_mem hSemi C .green Kg5 rfl, hc4, fin4EquivKlein_kleinColor2,
    add_comm, klein_green_add_blue, fin4EquivKlein_kleinColor3]

private lemma colorGraph_vcs_self {U : Type*} {H : SimpleGraph U} {M₀ : PlanarMap H}
    {d₀ : H.Dart} {n : ℕ} (hM₀ : IsSemiMPG M₀ d₀ n) (C : H.Coloring (Fin 4))
    (c : EdgeColor)
    (K : (edgeSubgraph H ((hM₀.rgbTilingOfColoringFour C).colorSet c)).ConnectedComponent) :
    (hM₀.rgbTilingOfColoringFour (vcsColoring hM₀ C c K)).colorGraph c =
      (hM₀.rgbTilingOfColoringFour C).colorGraph c := by
  ext u v
  simp only [RGBTiling.colorGraph_adj, and_congr_right_iff]
  intro huv
  let T := hM₀.rgbTilingOfColoringFour C
  let T' := hM₀.rgbTilingOfColoringFour (vcsColoring hM₀ C c K)
  have hkt' := hM₀.rgbTilingOfColoringFour_toKlein (vcsColoring hM₀ C c K) huv
  have hkt := hM₀.rgbTilingOfColoringFour_toKlein C huv
  change (T'.color s(u, v)).toKlein = _ at hkt'
  change (T.color s(u, v)).toKlein = _ at hkt
  by_cases hu : (edgeSubgraph H (T.colorSet c)).connectedComponentMk u = K <;>
    by_cases hv : (edgeSubgraph H (T.colorSet c)).connectedComponentMk v = K
  · have hdiff : fin4EquivKlein (vcsColoring hM₀ C c K v) -
        fin4EquivKlein (vcsColoring hM₀ C c K u) = fin4EquivKlein (C v) - fin4EquivKlein (C u) := by
      rw [vcsColoring_toKlein_of_mem hM₀ C c K hu, vcsColoring_toKlein_of_mem hM₀ C c K hv,
        add_sub_add_right_eq_sub]
    rw [hdiff, ← hkt] at hkt'
    rw [EdgeColor.toKlein_injective hkt']
  · have hne : T.color s(u, v) ≠ c := fun hc ↦
      hv ((ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr
        ⟨huv, (T.mem_colorSet c _).mpr ⟨huv, hc⟩⟩))).symm.trans hu)
    have hne' : T'.color s(u, v) ≠ c := fun hc ↦ by
      rw [vcsColoring_toKlein_of_mem hM₀ C c K hu,
        vcsColoring_apply_of_notMem hM₀ C c K hv, hc] at hkt'
      have heq : fin4EquivKlein (C v) - fin4EquivKlein (C u) = 0 := by
        calc fin4EquivKlein (C v) - fin4EquivKlein (C u)
            = (fin4EquivKlein (C v) - (fin4EquivKlein (C u) + c.toKlein)) + c.toKlein := by
                rw [klein_sub_eq_add, klein_sub_eq_add]; abel_nf; rw [CharTwo.two_zsmul, add_zero]
          _ = 0 := by rw [← hkt', klein_add_self]
      exact C.valid huv (fin4EquivKlein.injective (sub_eq_zero.mp heq).symm)
    exact iff_of_false hne' hne
  · have hne : T.color s(u, v) ≠ c := fun hc ↦
      hu ((ConnectedComponent.sound (Adj.reachable (edgeSubgraph_adj.mpr
        ⟨huv, (T.mem_colorSet c _).mpr ⟨huv, hc⟩⟩))).trans hv)
    have hne' : T'.color s(u, v) ≠ c := fun hc ↦ by
      rw [vcsColoring_toKlein_of_mem hM₀ C c K hv,
        vcsColoring_apply_of_notMem hM₀ C c K hu, hc] at hkt'
      have heq : fin4EquivKlein (C v) - fin4EquivKlein (C u) = 0 := by
        calc fin4EquivKlein (C v) - fin4EquivKlein (C u)
            = ((fin4EquivKlein (C v) + c.toKlein) - fin4EquivKlein (C u)) + c.toKlein := by
                rw [klein_sub_eq_add, klein_sub_eq_add]; abel_nf; rw [CharTwo.two_zsmul, add_zero]
          _ = 0 := by rw [← hkt', klein_add_self]
      exact C.valid huv (fin4EquivKlein.injective (sub_eq_zero.mp heq).symm)
    exact iff_of_false hne' hne
  · have hdiff : fin4EquivKlein (vcsColoring hM₀ C c K v) -
        fin4EquivKlein (vcsColoring hM₀ C c K u) = fin4EquivKlein (C v) - fin4EquivKlein (C u) := by
      rw [vcsColoring_apply_of_notMem hM₀ C c K hu, vcsColoring_apply_of_notMem hM₀ C c K hv]
    rw [hdiff, ← hkt] at hkt'
    rw [EdgeColor.toKlein_injective hkt']

/-- **The Tangling Property Holds in $EP$ (`RGB2_nolineno.tex:165, 180`)**: every standard
`4`-coloring around a degree-`5` vertex in `EP` satisfies `TanglingProperty`. -/
theorem deg5_tanglingProperty_of_ep [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C) :
    TanglingProperty hEP.isMPG (by have := six_le_card_of_ep hEP; omega) d₁ C := by
  let Gdel := G.induce ({d₁.fst}ᶜ : Set V)
  have hcard4 : 4 ≤ Nat.card V := by have := six_le_card_of_ep hEP; omega
  have hn_eq : Function.minimalPeriod M.rot d₁ = 5 := by
    rw [minimalPeriod_rot_eq_degree M d₁, hdeg5]
  let hSemi₀ := isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁
  let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let T_rgb := hSemi.rgbTilingOfColoringFour C
  let w := deg5OuterVert hEP.isMPG d₁
  let K₂ := (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 1)
  let C_r := vcsColoring hSemi C .red K₂
  let T_r' := hSemi.rgbTilingOfColoringFour C_r
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := vcs_red_v2_outer_colors hEP d₁ hdeg5 hC
  have hr_v13 : (T_r'.colorGraph .red).Reachable (w 0) (w 2) := by
    dsimp only [T_r', C_r]; rw [colorGraph_vcs_self]
    exact reachable_red_v1_v3 hEP d₁ hdeg5 hC
  have hg'_v35 : (T_r'.colorGraph .green).Reachable (w 2) (w 4) := by
    refine reachable_of_unique_pair_colors hEP d₁ hdeg5 C_r .green (by decide) kleinColor3 hr2
      (by rw [hr4, fin4EquivKlein_kleinColor2, fin4EquivKlein_kleinColor3, klein_red_add_green]) ?_
    intro j h2 h4
    fin_cases j
    · change fin4EquivKlein (C_r (w 0)) ≠ _ ∧ fin4EquivKlein (C_r (w 0)) ≠ _
      rw [hr0, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor3, klein_red_add_green]
      exact ⟨(EdgeColor.toKlein_ne_zero .red).symm, (EdgeColor.toKlein_ne_zero .blue).symm⟩
    · change fin4EquivKlein (C_r (w 1)) ≠ _ ∧ fin4EquivKlein (C_r (w 1)) ≠ _
      rw [hr1, fin4EquivKlein_kleinColor4, fin4EquivKlein_kleinColor3, klein_red_add_green]
      exact ⟨fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide),
        fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
    · exact (h2 rfl).elim
    · change fin4EquivKlein (C_r (w 3)) ≠ _ ∧ fin4EquivKlein (C_r (w 3)) ≠ _
      rw [hr3, fin4EquivKlein_kleinColor4, fin4EquivKlein_kleinColor3, klein_red_add_green]
      exact ⟨fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide),
        fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
    · exact (h4 rfl).elim
  have hng'_v14 : ¬ (T_r'.colorGraph .green).Reachable (w 0) (w 3) := by
    rintro ⟨P⟩
    obtain ⟨Q⟩ := hg'_v35
    have hdiff : fin4EquivKlein (C_r (w 0)) ≠ fin4EquivKlein (C_r (w 2)) ∧
        fin4EquivKlein (C_r (w 0)) ≠ fin4EquivKlein (C_r (w 2)) + EdgeColor.green.toKlein := by
      rw [hr0, hr2, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor3, klein_red_add_green]
      exact ⟨(EdgeColor.toKlein_ne_zero .red).symm, (EdgeColor.toKlein_ne_zero .blue).symm⟩
    exact not_reachable_of_four_verts hSemi C_r .green (k₀ := 0) (k₁ := 2) (k₂ := 3) (k₃ := 4)
      (by decide) (by decide) (by decide) (by decide) hdiff P Q
  let Kg5 := (edgeSubgraph Gdel (T_rgb.colorSet .green)).connectedComponentMk (w 4)
  let C_g := vcsColoring hSemi C .green Kg5
  let T_g' := hSemi.rgbTilingOfColoringFour C_g
  obtain ⟨hg0, hg1, hg2, hg3, hg4⟩ := vcs_green_v5_outer_colors hEP d₁ hdeg5 hC
  have hg_v14 : (T_g'.colorGraph .green).Reachable (w 0) (w 3) := by
    dsimp only [T_g', C_g]; rw [colorGraph_vcs_self]
    exact reachable_green_v1_v4 hEP d₁ hdeg5 hC
  have hr'_v24 : (T_g'.colorGraph .red).Reachable (w 1) (w 3) := by
    refine reachable_of_unique_pair_colors hEP d₁ hdeg5 C_g .red (by decide) kleinColor2 hg1
      (by rw [hg3, fin4EquivKlein_kleinColor4, fin4EquivKlein_kleinColor2, klein_blue_add_red]) ?_
    intro j h1 h3
    fin_cases j
    · change fin4EquivKlein (C_g (w 0)) ≠ _ ∧ fin4EquivKlein (C_g (w 0)) ≠ _
      rw [hg0, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, klein_blue_add_red]
      exact ⟨(EdgeColor.toKlein_ne_zero .blue).symm, (EdgeColor.toKlein_ne_zero .green).symm⟩
    · exact (h1 rfl).elim
    · change fin4EquivKlein (C_g (w 2)) ≠ _ ∧ fin4EquivKlein (C_g (w 2)) ≠ _
      rw [hg2, fin4EquivKlein_kleinColor3, fin4EquivKlein_kleinColor2, klein_blue_add_red]
      exact ⟨fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide),
        fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
    · exact (h3 rfl).elim
    · change fin4EquivKlein (C_g (w 4)) ≠ _ ∧ fin4EquivKlein (C_g (w 4)) ≠ _
      rw [hg4, fin4EquivKlein_kleinColor3, fin4EquivKlein_kleinColor2, klein_blue_add_red]
      exact ⟨fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide),
        fun h ↦ absurd (EdgeColor.toKlein_injective h) (by decide)⟩
  have hnr'_v13 : ¬ (T_g'.colorGraph .red).Reachable (w 0) (w 2) := by
    rintro ⟨P⟩
    obtain ⟨Q⟩ := hr'_v24
    have hdiff : fin4EquivKlein (C_g (w 0)) ≠ fin4EquivKlein (C_g (w 1)) ∧
        fin4EquivKlein (C_g (w 0)) ≠ fin4EquivKlein (C_g (w 1)) + EdgeColor.red.toKlein := by
      rw [hg0, hg1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2, klein_blue_add_red]
      exact ⟨(EdgeColor.toKlein_ne_zero .blue).symm, (EdgeColor.toKlein_ne_zero .green).symm⟩
    exact not_reachable_of_four_verts hSemi C_g .red (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
      (by decide) (by decide) (by decide) (by decide) hdiff P Q
  dsimp only [TanglingProperty]
  rw [vcsColoring_congr_n hn_eq hSemi₀ hSemi C .red (w 1),
    vcsColoring_congr_n hn_eq hSemi₀ hSemi C .green (w 4),
    rgbTilingOfColoringFour_congr_n hn_eq hSemi₀ hSemi C_r,
    rgbTilingOfColoringFour_congr_n hn_eq hSemi₀ hSemi C_g]
  exact ⟨⟨hr_v13, hng'_v14, hg'_v35⟩, ⟨hg_v14, hnr'_v13, hr'_v24⟩⟩

private lemma walk_mem_support_append {U : Type*} {H : SimpleGraph U} {a b c : U}
    (p : H.Walk a b) (q : H.Walk b c) {v : U} (hv : v ∈ (p.append q).support) :
    v ∈ p.support ∨ v ∈ q.support := by
  induction p with
  | nil => exact Or.inr hv
  | @cons x y z hxy rest ih =>
    rcases List.mem_cons.mp hv with rfl | hrest
    · exact Or.inl (Walk.start_mem_support _)
    · exact (ih q hrest).elim (fun hp ↦ Or.inl (Walk.support_subset_support_cons rest hxy hp))
        Or.inr

/-- **Lemma `thm:deg5tangling` (`RGB2_nolineno.tex:198-203`)**: around any degree-`5` vertex `v₀`
in `EP` with `Deg5StandardColoring`, **every** red Kempe walk `P_r` from `v₁` (`w 0`) to `v₃`
(`w 2`) and **every** green Kempe walk `P_g` from `v₁` (`w 0`) to `v₄` (`w 3`) must intersect at a
vertex strictly other than their common endpoint `v₁`. -/
theorem deg5_dual_kempe_chains_intersect [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : PlanarMap G} (hEP : IsExtremumNon4ColorableMPG M) (d₁ : G.Dart)
    (hdeg5 : G.degree d₁.fst = 5)
    {C : (G.induce ({d₁.fst}ᶜ : Set V)).Coloring (Fin 4)}
    (hC : Deg5StandardColoring hEP.isMPG d₁ C)
    (P_r : ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C |>.colorGraph
      .red).Walk (deg5OuterVert hEP.isMPG d₁ 0) (deg5OuterVert hEP.isMPG d₁ 2))
    (P_g : ((isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5).rgbTilingOfColoringFour C |>.colorGraph
      .green).Walk (deg5OuterVert hEP.isMPG d₁ 0) (deg5OuterVert hEP.isMPG d₁ 3)) :
    ∃ x ∈ P_r.support, x ∈ P_g.support ∧ x ≠ deg5OuterVert hEP.isMPG d₁ 0 := by
  classical
  by_contra honly
  push Not at honly
  let Gdel := G.induce ({d₁.fst}ᶜ : Set V)
  have hcard4 : 4 ≤ Nat.card V := by have := six_le_card_of_ep hEP; omega
  have hn_eq : Function.minimalPeriod M.rot d₁ = 5 := by
    rw [minimalPeriod_rot_eq_degree M d₁, hdeg5]
  let hSemi₀ := isSemiMPG_deleteVertex hEP.isMPG hcard4 d₁
  let hSemi := isSemiMPG_deleteVertex_of_ep hEP d₁ hdeg5
  let T_rgb := hSemi.rgbTilingOfColoringFour C
  let w := deg5OuterVert hEP.isMPG d₁
  let Kg := P_g.toPath
  have hKg_sub : ∀ x ∈ Kg.val.support, x ∈ P_g.support :=
    fun x hx ↦ Walk.support_toPath_subset_support P_g hx
  let K₂ := (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk (w 1)
  have hKg_disj_rC2 : ∀ z ∈ Kg.val.support,
      (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk z ≠ K₂ := by
    intro z hz hm
    obtain ⟨q_r⟩ := (edgeSubgraph_connectedComponentMk_eq_iff T_rgb .red).mp hm.symm
    have hz_ne_w0 : z ≠ w 0 := by
      intro heq; subst heq
      rcases klein_eq_or_add_of_colorGraph_walk hSemi C .red q_r q_r.end_mem_support with hk | hk
      · rw [hC.1, hC.2.1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2] at hk
        exact EdgeColor.toKlein_ne_zero .blue hk.symm
      · rw [hC.1, hC.2.1, fin4EquivKlein_kleinColor1, fin4EquivKlein_kleinColor2,
          klein_blue_add_red] at hk
        exact EdgeColor.toKlein_ne_zero .green hk.symm
    let kg_suf := Kg.val.dropUntil z hz
    have hw0_notin_suf : w 0 ∉ kg_suf.support := by
      rcases Kg with ⟨kg_w, hkg_path⟩
      have hdrop : ∀ {b : _} (w' : (T_rgb.colorGraph .green).Walk (w 0) b) (hp : w'.IsPath)
          (hwz : z ∈ w'.support), z ≠ w 0 → w 0 ∉ (w'.dropUntil z hwz).support := by
        intro b w' hp hwz hne
        cases w' with
        | nil => rw [Walk.support_nil, List.mem_singleton] at hwz; exact (hne hwz).elim
        | @cons _ b' _ hab rest =>
          obtain ⟨_, hw0_notin_rest⟩ := (Walk.cons_isPath_iff hab rest).mp hp
          have hz_rest : z ∈ rest.support :=
            (List.mem_cons.mp hwz).resolve_left fun h ↦ hne h
          have hsuf_eq : (Walk.cons hab rest).dropUntil z hwz = rest.dropUntil z hz_rest := by
            dsimp only [Walk.dropUntil]; simp [hne.symm]
          rw [hsuf_eq]
          exact fun hm' ↦ hw0_notin_rest (Walk.support_dropUntil_subset_support rest hz_rest hm')
      exact hdrop kg_w hkg_path hz hz_ne_w0
    let W_13 := (q_r.map (liftColorGraphWalk T_rgb .red)).append
      (kg_suf.map (liftColorGraphWalk T_rgb .green))
    let PH := P_r.map (liftColorGraphWalk T_rgb .red)
    have hdisj : Disjoint (Set.range fun x : {u // u ∈ PH.support} ↦ x.1)
        (Set.range fun y : {u // u ∈ W_13.support} ↦ y.1) := by
      rw [Set.disjoint_left]
      rintro x₀ ⟨⟨u₁, hxP⟩, hx_eq⟩ ⟨⟨u₂, hyW⟩, hy_eq⟩
      have hx0 : x₀ ∈ PH.support := by rw [← hx_eq]; exact hxP
      have hy0 : x₀ ∈ W_13.support := by rw [← hy_eq]; exact hyW
      have hx_Pr : x₀ ∈ P_r.support := by
        rw [Walk.support_map] at hx0
        rcases List.mem_map.mp hx0 with ⟨a, ha, ha_eq⟩; exact ha_eq ▸ ha
      have hy0' : x₀ ∈ (q_r.map (liftColorGraphWalk T_rgb .red)).support ∨
          x₀ ∈ (kg_suf.map (liftColorGraphWalk T_rgb .green)).support :=
        walk_mem_support_append (q_r.map (liftColorGraphWalk T_rgb .red))
          (kg_suf.map (liftColorGraphWalk T_rgb .green)) hy0
      rcases hy0' with hxq | hxs
      · have hxq' : x₀ ∈ q_r.support := by
          rw [Walk.support_map] at hxq
          rcases List.mem_map.mp hxq with ⟨a, ha, ha_eq⟩; exact ha_eq ▸ ha
        rcases klein_eq_or_add_of_colorGraph_walk hSemi C .red P_r hx_Pr with h1 | h1 <;>
          rcases klein_eq_or_add_of_colorGraph_walk hSemi C .red q_r hxq' with h2 | h2 <;>
          rw [hC.1, fin4EquivKlein_kleinColor1] at h1 <;>
          rw [hC.2.1, fin4EquivKlein_kleinColor2] at h2
        · exact EdgeColor.toKlein_ne_zero .blue (h1.symm.trans h2).symm
        · rw [klein_blue_add_red] at h2
          exact EdgeColor.toKlein_ne_zero .green (h1.symm.trans h2).symm
        · rw [zero_add] at h1
          exact absurd (EdgeColor.toKlein_injective (h1.symm.trans h2)) (by decide)
        · rw [zero_add] at h1; rw [klein_blue_add_red] at h2
          exact absurd (EdgeColor.toKlein_injective (h1.symm.trans h2)) (by decide)
      · have hxs' : x₀ ∈ kg_suf.support := by
          rw [Walk.support_map] at hxs
          rcases List.mem_map.mp hxs with ⟨a, ha, hax⟩
          exact hax ▸ ha
        have hx_Pg : x₀ ∈ P_g.support :=
          hKg_sub x₀ (Walk.support_dropUntil_subset_support Kg.val hz hxs')
        have hx_eq : x₀ = w 0 := honly x₀ hx_Pr hx_Pg
        rw [hx_eq] at hxs'
        exact hw0_notin_suf hxs'
    exact not_disjoint_alternating_face_quad hSemi.2.1
      (M.deleteVertex hEP.isMPG.2.1 d₁.fst) (deleteVertexOuterDart hEP.isMPG d₁)
      (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
      (by decide) (by decide) (by decide) (by rw [hSemi.2.2.1]; decide) PH W_13 hdisj
  let C_r := vcsColoring hSemi C .red K₂
  let T_r' := hSemi.rgbTilingOfColoringFour C_r
  have hlift_Kg : ∀ {a b} (q : (T_rgb.colorGraph .green).Walk a b),
      (∀ z ∈ q.support, (edgeSubgraph Gdel (T_rgb.colorSet .red)).connectedComponentMk z ≠ K₂) →
      (T_r'.colorGraph .green).Reachable a b := by
    intro a b q hsub
    induction q with
    | nil => exact .refl _
    | @cons x y _ hxy rest ih =>
      have hx_not := hsub x (Walk.start_mem_support _)
      have hy_not := hsub y (Walk.support_subset_support_cons rest hxy (Walk.start_mem_support _))
      have hxy' : Gdel.Adj x y ∧
          T_rgb.color s(x, y) = .green := (RGBTiling.colorGraph_adj _ _ _ _).mp hxy
      have hadj' : (T_r'.colorGraph .green).Adj x y := by
        rw [RGBTiling.colorGraph_adj]
        refine ⟨hxy'.1, EdgeColor.toKlein_injective ?_⟩
        have h1 := vcsColoring_apply_of_notMem hSemi C .red K₂ hx_not
        have h2 := vcsColoring_apply_of_notMem hSemi C .red K₂ hy_not
        have hk' := hSemi.rgbTilingOfColoringFour_toKlein C_r hxy'.1
        have hk := hSemi.rgbTilingOfColoringFour_toKlein C hxy'.1
        change (T_r'.color s(x, y)).toKlein = _ at hk'
        change (T_rgb.color s(x, y)).toKlein = _ at hk
        rw [hk', h1, h2, ← hk]
        exact congrArg EdgeColor.toKlein hxy'.2
      exact hadj'.reachable.trans (ih fun z hz ↦
        hsub z (Walk.support_subset_support_cons rest hxy hz))
  have htang := deg5_tanglingProperty_of_ep hEP d₁ hdeg5 hC
  dsimp only [TanglingProperty] at htang
  rw [vcsColoring_congr_n hn_eq hSemi₀ hSemi C .red (w 1),
    rgbTilingOfColoringFour_congr_n hn_eq hSemi₀ hSemi C_r] at htang
  exact htang.1.2.1 (hlift_Kg Kg.val hKg_disj_rC2)

end DegreeFiveTangling

end Papers.arxiv_2309_09999
