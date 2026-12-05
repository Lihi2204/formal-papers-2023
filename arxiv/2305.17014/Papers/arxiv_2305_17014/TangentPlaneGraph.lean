module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Porupsánszki, "On edge-girth-regular
   graphs: lower bounds and new families", arXiv:2305.17014, https://arxiv.org/abs/2305.17014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17014.EllipticQuadrics
public import Papers.arxiv_2305_17014.EvenLowerBounds
public import Papers.arxiv_2305_17014.SpectralGirthFour
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tangent-Plane Bipartite EGR Graphs, Extremality, and Exact Spectrum

Using the elliptic quadric pencil covering $\mathrm{PG}(3, F)$ from `EllipticQuadrics`, this
module proves the point--tangent-plane bijection of $\mathrm{PG}(3, F)$, constructs the bipartite
point--tangent-plane incidence graph on two copies of $\mathrm{PG}(3, F)$ as a bipartite
$\mathrm{egr}(2(q^3 + q^2 + q + 1), q^2 + q + 1, 4, q^3 + q^2)$ graph, compares its order with
the DFJR lower bound $4 q^2 + 2 q + 2$, and establishes its bipartite extremality and exact
four-eigenvalue adjacency spectrum under standard Lean axioms.

## Main declarations

- Point--plane bijection: `ncard_inter_plane_le`, `ncard_points_in_plane`, `natCard_pgThree`,
  `ncard_inter_tangentSubspace_of_ne`, `tangentSubspace_injective`, `tangentPlaneEquiv`,
  `existsUnique_tangentSubspace_eq`.
- Tangent-plane EGR family: `tangentPlaneGraph`, `isBipartite_tangentPlaneGraph`,
  `isRegularOfDegree_tangentPlaneGraph`, `edgeCycleCount_tangentPlaneGraph`,
  `isBipartiteEGR_tangentPlaneGraph`, `exists_bipartiteEGR_tangentPlane`.
- DFJR lower bound comparison: `dfjr_bipartite_tangentPlane_eq`,
  `dfjr_bipartite_tangentPlane_le_extremalBipartiteOrder`.
- Extremality and exact spectrum: `isExtremalBipartiteEGR_tangentPlaneGraph`,
  `exists_extremalBipartiteEGR_tangentPlane`, `extremalBipartiteOrder_tangentPlane`,
  `spectrumMultiset_tangentPlaneGraph`, `tangentPlaneGraph_zmod_three_witness`.

## Source correspondence

Corresponds to `main.tex`:
- Theorem 2.11 (`\label{new}`, lines 137–149): `ncard_inter_plane_le`,
  `ncard_inter_tangentSubspace_of_ne`, `tangentPlaneEquiv`, `tangentPlaneGraph`,
  `isBipartiteEGR_tangentPlaneGraph`, `exists_bipartiteEGR_tangentPlane`.
- Remark 2.12 (lines 150–154): `dfjr_bipartite_tangentPlane_eq`,
  `dfjr_bipartite_tangentPlane_le_extremalBipartiteOrder`.
- Theorem 3.7 (lines 213–219) and Corollary 3.9 (lines 233–236):
  `isExtremalBipartiteEGR_tangentPlaneGraph`, `exists_extremalBipartiteEGR_tangentPlane`,
  `extremalBipartiteOrder_tangentPlane`, `spectrumMultiset_tangentPlaneGraph`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Finset LinearAlgebra.Projectivization
open Function SimpleGraph

namespace Papers.arxiv_2305_17014

/-! ### 3. Point--Plane Bijection and the Tangent-Plane Bipartite EGR Family -/

section TangentPlaneGraph

private lemma mem_sub_iff_rep {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {p : ℙ F V} {W : Submodule F V} : p.submodule ≤ W ↔ p.rep ∈ W := by
  rw [p.submodule_eq, Submodule.span_singleton_le_iff_mem]

/-- Any $3$-dimensional subspace $H \le F^4$ intersects each elliptic quadric of the pencil in at
most $q + 1$ projective points. -/
theorem ncard_inter_plane_le {F : Type*} [Field F] [Fintype F]
    (u : ℙ F (F × F)) {H : Submodule F (Fin 4 → F)} (hH : Module.finrank F H = 3) :
    (ellipticPencilQuadric F u ∩ {r : ℙ F (Fin 4 → F) | r.submodule ≤ H}).ncard ≤
      Fintype.card F + 1 := by
  classical
  set S : Set (ℙ F (Fin 4 → F)) :=
    ellipticPencilQuadric F u ∩ {r : ℙ F (Fin 4 → F) | r.submodule ≤ H}
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx_quad, hx_H⟩
  · rw [hS, Set.ncard_empty]; exact Nat.zero_le _
  · obtain rfl := mem_ellipticPencilQuadric_iff_pencilIndex.mp hx_quad
    by_cases hle : H ≤ tangentSubspace F x
    · refine (Set.ncard_le_ncard (fun r hr ↦ ?_) (Set.finite_singleton x)).trans
        (by rw [Set.ncard_singleton]; omega)
      have hm : r ∈ {r' ∈ ellipticPencilQuadric F (pencilIndex F x) |
          r'.submodule ≤ tangentSubspace F x} := ⟨hr.1, (hr.2 : r.submodule ≤ H).trans hle⟩
      rwa [inter_tangentSubspace_eq_singleton hx_quad, Set.mem_singleton_iff] at hm
    · have _ : FiniteDimensional F H := Module.finite_of_finrank_pos (by omega)
      set L₀ : Submodule F (Fin 4 → F) := H ⊓ tangentSubspace F x
      have hsup_dim :
          Module.finrank F (H ⊔ tangentSubspace F x : Submodule F (Fin 4 → F)) = 4 := by
        have hle4 : Module.finrank F (H ⊔ tangentSubspace F x : Submodule F (Fin 4 → F)) ≤ 4 := by
          simpa [Module.finrank_fin_fun] using Submodule.finrank_le (H ⊔ tangentSubspace F x)
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne le_sup_right fun h ↦ hle (le_sup_left.trans h.symm.le))
        have h3 := finrank_tangentSubspace x; omega
      have hL₀_dim : Module.finrank F L₀ = 2 := by
        have hm := Submodule.finrank_sup_add_finrank_inf_eq H (tangentSubspace F x)
        rw [hsup_dim, hH, finrank_tangentSubspace x] at hm; dsimp only [L₀]; omega
      have hnot_le : ¬ L₀ ≤ x.submodule := fun h ↦ by
        have hm := Submodule.finrank_mono h; rw [hL₀_dim, x.finrank_submodule] at hm; omega
      obtain ⟨w₀, hw₀L₀, hw₀_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      have hxH_mem : x.rep ∈ H := mem_sub_iff_rep.mp hx_H
      let x₀' : H := ⟨x.rep, hxH_mem⟩; let U : Submodule F H := F ∙ x₀'
      have hx₀'_ne : x₀' ≠ 0 := fun hh ↦ x.rep_ne_zero (congrArg Subtype.val hh)
      have hQ_dim : Module.finrank F (H ⧸ U) = 2 := by
        have h := Submodule.finrank_quotient_add_finrank U
        rw [finrank_span_singleton hx₀'_ne, hH] at h; omega
      have hw₀'_nz : U.mkQ ⟨w₀, hw₀L₀.1⟩ ≠ 0 := fun h ↦ hw₀_not <| by
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
        exact x.submodule_eq ▸ Submodule.mem_span_singleton.mpr ⟨b, congrArg Subtype.val hb⟩
      have hw₀_x_span : Submodule.span F ({x.rep, w₀} : Set (Fin 4 → F)) = L₀ :=
        Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun z hz ↦ by
          rcases hz with rfl | rfl
          · exact ⟨hxH_mem, mem_sub_iff_rep.mp (self_le_tangentSubspace x)⟩
          · exact hw₀L₀)
          ((finrank_span_pair_of_linearIndependent <|
            (LinearIndependent.pair_iff' x.rep_ne_zero).mpr fun a ha ↦
              hw₀_not <| x.submodule_eq ▸ Submodule.mem_span_singleton.mpr ⟨a, ha⟩).trans
            hL₀_dim.symm)
      have hmkQ_eq : ∀ (r₁ r₂ : H) (h₁ : U.mkQ r₁ ≠ 0) (h₂ : U.mkQ r₂ ≠ 0),
          Projectivization.mk F (U.mkQ r₁) h₁ = Projectivization.mk F (U.mkQ r₂) h₂ →
          ∃ b a : F, (r₁ : Fin 4 → F) = b • x.rep + a • (r₂ : Fin 4 → F) := by
        intro r₁ r₂ h₁ h₂ heq
        obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' F _ _ h₁ h₂).mp heq
        obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero U).mp
          (by change U.mkQ (r₁ - a • r₂) = 0; rw [map_sub, map_smul, ha, sub_self]))
        exact ⟨b, a, eq_add_of_sub_eq (congrArg Subtype.val hb).symm⟩
      let q₀ : ℙ F (H ⧸ U) := Projectivization.mk F _ hw₀'_nz
      let φ : {r : ℙ F (Fin 4 → F) // r ∈ S ∧ r ≠ x} → {q : ℙ F (H ⧸ U) // q ≠ q₀} :=
        fun ⟨r, hr⟩ ↦
        let r' : H := ⟨r.rep, mem_sub_iff_rep.mp hr.1.2⟩
        have hr'_nz : U.mkQ r' ≠ 0 := fun h ↦ hr.2 <| by
          obtain ⟨b, hb⟩ :=
            Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero _).mp h)
          rw [← x.mk_rep, ← r.mk_rep]
          exact (Projectivization.mk_eq_mk_iff' F _ _ r.rep_ne_zero x.rep_ne_zero).mpr
            ⟨b, congrArg Subtype.val hb⟩
        ⟨Projectivization.mk F (U.mkQ r') hr'_nz, fun heq ↦ hr.2 <| by
          obtain ⟨b, a, hba⟩ := hmkQ_eq r' ⟨w₀, hw₀L₀.1⟩ hr'_nz hw₀'_nz heq
          have hr_L₀ : r.rep ∈ L₀ := by
            rw [← hw₀_x_span, Submodule.mem_span_pair]; exact ⟨b, a, hba.symm⟩
          have hm : r ∈ {r'' ∈ ellipticPencilQuadric F (pencilIndex F x) |
              r''.submodule ≤ tangentSubspace F x} := ⟨hr.1.1, mem_sub_iff_rep.mpr hr_L₀.2⟩
          rwa [inter_tangentSubspace_eq_singleton hx_quad, Set.mem_singleton_iff] at hm⟩
      have hφ_inj : Function.Injective φ := by
        rintro ⟨r₁, ⟨hr₁_q, hr₁_H⟩, hr₁_ne⟩ ⟨r₂, ⟨hr₂_q, hr₂_H⟩, hr₂_ne⟩ heq; by_contra hne
        obtain ⟨b, a, hba⟩ := hmkQ_eq ⟨r₁.rep, mem_sub_iff_rep.mp hr₁_H⟩
          ⟨r₂.rep, mem_sub_iff_rep.mp hr₂_H⟩ _ _ (congrArg Subtype.val heq)
        exact no_three_collinear_ellipticPencilQuadric hx_quad hr₁_q hr₂_q
          (finrank_span_pair_of_linearIndependent
            (Projectivization.linearIndependent_pair_iff_ne.mpr hr₂_ne.symm))
          (mem_sub_iff_rep.mpr (Submodule.subset_span (Set.mem_insert _ _)))
          (mem_sub_iff_rep.mpr (by rw [Submodule.mem_span_pair]; exact ⟨b, a, hba.symm⟩))
          (mem_sub_iff_rep.mpr (Submodule.subset_span (by simp)))
          ⟨hr₁_ne.symm, hr₂_ne.symm, fun h12 ↦ hne (Subtype.ext h12)⟩
      have hdiff_le : (S \ {x}).ncard ≤ Fintype.card F := by
        let _ := Fintype.ofFinite (ℙ F (H ⧸ U))
        rw [← Nat.card_coe_set_eq, Nat.card_congr (⟨fun ⟨r, hr⟩ ↦ ⟨r, hr.1, hr.2⟩,
            fun ⟨r, hr⟩ ↦ ⟨r, hr.1, hr.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
            ↑(S \ {x}) ≃ {r : ℙ F (Fin 4 → F) // r ∈ S ∧ r ≠ x})]
        refine (Nat.card_le_card_of_injective φ hφ_inj).trans (le_of_eq ?_)
        rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (Finset.univ.erase q₀) (by simp),
          Finset.card_erase_of_mem (Finset.mem_univ q₀), Finset.card_univ,
          ← Nat.card_eq_fintype_card, Projectivization.card_of_finrank_two F _ hQ_dim,
          Nat.card_eq_fintype_card]; omega
      have hxS : x ∈ S := ⟨hx_quad, hx_H⟩
      rw [← Set.insert_sdiff_self_of_mem hxS, Set.ncard_insert_of_notMem
        (fun hx ↦ (Set.mem_sdiff_singleton.mp hx).2 rfl) (Set.toFinite _)]; omega

/-- Number of projective points of $\mathrm{PG}(3, F)$ lying on a $3$-dimensional subspace `H` is
$q^2 + q + 1$. -/
lemma ncard_points_in_plane {F : Type*} [Field F] [Fintype F]
    {H : Submodule F (Fin 4 → F)} (hH : Module.finrank F H = 3) :
    {r : ℙ F (Fin 4 → F) | r.submodule ≤ H}.ncard = Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [← Nat.card_coe_set_eq]; change Nat.card {r : ℙ F (Fin 4 → F) // r.submodule ≤ H} = _
  rw [Nat.card_congr (pointsInSubmoduleEquiv H), Projectivization.card_of_finrank F H hH,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card]; ring

/-- Total number of projective points of $\mathrm{PG}(3, F)$ is $q^3 + q^2 + q + 1$. -/
theorem natCard_pgThree (F : Type*) [Field F] [Fintype F] :
    Nat.card (ℙ F (Fin 4 → F)) =
      Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [Projectivization.card_of_finrank F (Fin 4 → F) (Module.finrank_fin_fun F),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one, Nat.card_eq_fintype_card]; ring

/-- Every ovoid $\mathcal{E}_u$ other than the one through $p$ intersects the tangent plane $S_p$
in **exact** cardinality $q + 1$ ($1 + q(q + 1) = q^2 + q + 1$). -/
theorem ncard_inter_tangentSubspace_of_ne {F : Type*} [Field F] [Fintype F]
    {p : ℙ F (Fin 4 → F)} {u : ℙ F (F × F)} (hne : u ≠ pencilIndex F p) :
    (ellipticPencilQuadric F u ∩
      {r : ℙ F (Fin 4 → F) | r.submodule ≤ tangentSubspace F p}).ncard = Fintype.card F + 1 := by
  classical
  let _ := Fintype.ofFinite (ℙ F (F × F)); let _ := Fintype.ofFinite (ℙ F (Fin 4 → F))
  set q := Fintype.card F; set u₀ := pencilIndex F p
  set P_tan : Set (ℙ F (Fin 4 → F)) := {r | r.submodule ≤ tangentSubspace F p}
  let A : ℙ F (F × F) → Finset (ℙ F (Fin 4 → F)) :=
    fun v ↦ (ellipticPencilQuadric F v ∩ P_tan).toFinset
  have hsum_all : ∑ v : ℙ F (F × F), (A v).card = q ^ 2 + q + 1 := by
    rw [← Finset.card_biUnion (fun v₁ _ v₂ _ hv_ne ↦ Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦
        Set.disjoint_left.mp (pairwise_disjoint_ellipticPencilQuadric F hv_ne)
          ((Set.mem_toFinset.mp hr₁) : r ∈ ellipticPencilQuadric F v₁ ∩ P_tan).1
          ((Set.mem_toFinset.mp hr₂) : r ∈ ellipticPencilQuadric F v₂ ∩ P_tan).1),
      show Finset.univ.biUnion A = P_tan.toFinset from by
        ext r; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, A, Set.mem_toFinset,
          Set.mem_inter_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr,
          fun hr ↦ ⟨pencilIndex F r, mem_ellipticPencilQuadric_pencilIndex r, hr⟩⟩,
      ← Set.ncard_eq_toFinset_card']
    exact ncard_points_in_plane (finrank_tangentSubspace p)
  have hcard_u₀ : (A u₀).card = 1 := by
    rw [← Set.ncard_eq_toFinset_card', show ellipticPencilQuadric F u₀ ∩ P_tan =
        {r ∈ ellipticPencilQuadric F u₀ | r.submodule ≤ tangentSubspace F p} from rfl,
      inter_tangentSubspace_eq_singleton (mem_ellipticPencilQuadric_pencilIndex p),
      Set.ncard_singleton]
  have hsum_erase : ∑ v ∈ Finset.univ.erase u₀, (A v).card = q * (q + 1) := by
    have hadd := Finset.add_sum_erase Finset.univ (fun v ↦ (A v).card) (Finset.mem_univ u₀)
    rw [hcard_u₀, hsum_all] at hadd; nlinarith
  have hle_each : ∀ v ∈ Finset.univ.erase u₀, (A v).card ≤ q + 1 := fun v _ ↦ by
    rw [← Set.ncard_eq_toFinset_card']; exact ncard_inter_plane_le v (finrank_tangentSubspace p)
  have hu_mem : u ∈ Finset.univ.erase u₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ u⟩
  rw [Set.ncard_eq_toFinset_card']; by_contra hne_card
  have hlt := Finset.sum_lt_sum hle_each ⟨u, hu_mem, lt_of_le_of_ne (hle_each u hu_mem) hne_card⟩
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ,
    card_pencilParam, show q + 1 - 1 = q by omega, smul_eq_mul, hsum_erase] at hlt
  exact lt_irrefl _ hlt

/-- Injectivity of the point-to-tangent-plane map `p ↦ tangentSubspace F p`. -/
theorem tangentSubspace_injective (F : Type*) [Field F] [Finite F] :
    Function.Injective (tangentSubspace F) := by
  let _ := Fintype.ofFinite F; intro p₁ p₂ hS
  by_cases hu : pencilIndex F p₂ = pencilIndex F p₁
  · exact Set.singleton_eq_singleton_iff.mp <|
      (inter_tangentSubspace_eq_singleton (mem_ellipticPencilQuadric_pencilIndex p₁)).symm.trans
        (by rw [hS, inter_tangentSubspace_eq_singleton
          (mem_ellipticPencilQuadric_iff_pencilIndex.mpr hu.symm)])
  · exfalso; have hcard_q1 := ncard_inter_tangentSubspace_of_ne hu
    rw [hS, show ellipticPencilQuadric F (pencilIndex F p₂) ∩
        {r : ℙ F (Fin 4 → F) | r.submodule ≤ tangentSubspace F p₂} = {p₂} from
      inter_tangentSubspace_eq_singleton (mem_ellipticPencilQuadric_pencilIndex p₂),
      Set.ncard_singleton] at hcard_q1
    have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card; omega

private noncomputable def dualEquivFun {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] {d : ℕ} (hM : Module.finrank F M = d) :
    (M →ₗ[F] F) ≃ₗ[F] (Fin d → F) :=
  let b := Module.finBasisOfFinrankEq F M hM
  { toFun := fun f i ↦ f (b i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := b.constr F, left_inv := fun _ ↦ b.ext fun _ ↦ by simp,
    right_inv := fun _ ↦ funext fun _ ↦ by simp }

private lemma finrank_dual_eq {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [FiniteDimensional F M] : Module.finrank F (M →ₗ[F] F) = Module.finrank F M :=
  (dualEquivFun (rfl : Module.finrank F M = _)).finrank_eq.trans (Module.finrank_fin_fun F)

private noncomputable def planeFunctional {F : Type*} [Field F]
    (H : Submodule F (Fin 4 → F)) (hH : Module.finrank F H = 3) :
    {f : (Fin 4 → F) →ₗ[F] F // LinearMap.ker f = H ∧ f ≠ 0} :=
  have hQ_dim : Module.finrank F ((Fin 4 → F) ⧸ H) = 1 := by
    have h := Submodule.finrank_quotient_add_finrank H
    rw [hH, Module.finrank_fin_fun] at h; omega
  let bQ := Module.finBasisOfFinrankEq F ((Fin 4 → F) ⧸ H) hQ_dim
  let f : (Fin 4 → F) →ₗ[F] F := (bQ.coord ⟨0, by omega⟩).comp H.mkQ
  have hf_ker : LinearMap.ker f = H := by
    ext x; simp only [f, LinearMap.mem_ker, LinearMap.comp_apply]
    refine ⟨fun hx0 ↦ (Submodule.Quotient.mk_eq_zero H).mp (bQ.repr.injective
      ((Finsupp.ext fun i ↦ by
        obtain ⟨k, hk⟩ := i; obtain rfl : k = 0 := by omega
        simpa [Module.Basis.coord_apply] using hx0).trans (map_zero _).symm)),
      fun hxH ↦ by change (bQ.coord ⟨0, by omega⟩) (Submodule.Quotient.mk x) = 0
                   rw [(Submodule.Quotient.mk_eq_zero H).mpr hxH, map_zero]⟩
  ⟨f, hf_ker, fun hf0 ↦ by
    have hd : Module.finrank F H = Module.finrank F (⊤ : Submodule F (Fin 4 → F)) := by
      rw [hf_ker.symm.trans (hf0 ▸ LinearMap.ker_zero)]
    rw [hH, finrank_top, Module.finrank_fin_fun] at hd; omega⟩

private noncomputable def planeDualEquiv (F : Type*) [Field F] :
    ℙ F ((Fin 4 → F) →ₗ[F] F) ≃ {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3} :=
  ⟨fun q ↦ ⟨LinearMap.ker q.rep, by
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 4 → F, q.rep v₀ ≠ 0 := by
        by_contra h; push Not at h; exact q.rep_ne_zero (LinearMap.ext h)
      have hk := finrank_ker_linearFunctional hv₀; rw [Module.finrank_fin_fun] at hk; omega⟩,
    fun H ↦ Projectivization.mk F (planeFunctional H.1 H.2).1 (planeFunctional H.1 H.2).2.2,
    fun q ↦ by
      obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin 4 → F, q.rep v₀ ≠ 0 := by
        by_contra h; push Not at h; exact q.rep_ne_zero (LinearMap.ext h)
      set pf := planeFunctional (LinearMap.ker q.rep) (by
        have hk := finrank_ker_linearFunctional hv₀; rw [Module.finrank_fin_fun] at hk; omega)
      conv_rhs => rw [← q.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' F pf.1 q.rep pf.2.2 q.rep_ne_zero).mpr
        ⟨pf.1 v₀ * (q.rep v₀)⁻¹, (eq_smul_of_ker_le (g := pf.1) hv₀ (le_of_eq pf.2.1.symm)).symm⟩,
    fun H ↦ Subtype.ext <| by
      set pf := planeFunctional H.1 H.2
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F pf.1 pf.2.2
      change LinearMap.ker (Projectivization.mk F pf.1 pf.2.2).rep = H.1
      rw [← ha]; ext x; simp only [LinearMap.mem_ker, Units.smul_def, LinearMap.smul_apply,
        smul_eq_mul, mul_eq_zero, a.ne_zero, false_or]; exact SetLike.ext_iff.mp pf.2.1 x⟩

private lemma natCard_planes (F : Type*) [Field F] [Fintype F] :
    Nat.card {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3} =
      Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1 := by
  rw [← Nat.card_congr (planeDualEquiv F), Projectivization.card_of_finrank F _
    (finrank_dual_eq.trans (Module.finrank_fin_fun F)), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
    Nat.card_eq_fintype_card]; ring

private def annihilatorSubmodule {F : Type*} [Field F] (W : Submodule F (Fin 4 → F)) :
    Submodule F ((Fin 4 → F) →ₗ[F] F) where
  carrier := {f | W ≤ LinearMap.ker f}
  add_mem' := fun {a b} ha hb _ hw ↦ by
    change a _ + b _ = 0
    rw [LinearMap.mem_ker.mp (ha hw), LinearMap.mem_ker.mp (hb hw), add_zero]
  zero_mem' := fun _ _ ↦ rfl
  smul_mem' := fun c {a} ha _ hw ↦ by
    change c * a _ = 0; rw [LinearMap.mem_ker.mp (ha hw), mul_zero]

private noncomputable def annihilatorQuotEquiv {F : Type*} [Field F]
    (W : Submodule F (Fin 4 → F)) :
    (((Fin 4 → F) ⧸ W) →ₗ[F] F) ≃ₗ[F] annihilatorSubmodule W where
  toFun g := ⟨g.comp W.mkQ, fun _ hw ↦ by
    simp [LinearMap.mem_ker, (Submodule.Quotient.mk_eq_zero W).mpr hw]⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; invFun f := W.liftQ f.1 f.2
  left_inv _ := LinearMap.ext fun q ↦ by obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective W q; rfl
  right_inv _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

private lemma natCard_planes_containing {F : Type*} [Field F] [Fintype F]
    (W : Submodule F (Fin 4 → F)) :
    Nat.card {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3 ∧ W ≤ H} =
      ∑ i ∈ Finset.range (4 - Module.finrank F W), Fintype.card F ^ i := by
  have hann_dim : Module.finrank F (annihilatorSubmodule W) = 4 - Module.finrank F W := by
    rw [← (annihilatorQuotEquiv W).finrank_eq, finrank_dual_eq]
    have h := Submodule.finrank_quotient_add_finrank W; rw [Module.finrank_fin_fun] at h; omega
  let e₁ : {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3 ∧ W ≤ H} ≃
      {q : ℙ F ((Fin 4 → F) →ₗ[F] F) // q.submodule ≤ annihilatorSubmodule W} :=
    ⟨fun ⟨H, hH, hWH⟩ ↦ ⟨(planeDualEquiv F).symm ⟨H, hH⟩, mem_sub_iff_rep.mpr <| by
        change W ≤ (planeDualEquiv F ((planeDualEquiv F).symm ⟨H, hH⟩)).1
        rw [(planeDualEquiv F).apply_symm_apply]; exact hWH⟩,
      fun ⟨q, hq⟩ ↦ ⟨(planeDualEquiv F q).1, (planeDualEquiv F q).2, mem_sub_iff_rep.mp hq⟩,
      fun ⟨_, _, _⟩ ↦ Subtype.ext <| by simp,
      fun ⟨q, _⟩ ↦ Subtype.ext ((planeDualEquiv F).symm_apply_apply q)⟩
  rw [Nat.card_congr (e₁.trans (pointsInSubmoduleEquiv (annihilatorSubmodule W))),
    Projectivization.card_of_finrank F _ hann_dim, Nat.card_eq_fintype_card]

private lemma tangentPlaneMap_bijective (F : Type*) [Field F] [Finite F] :
    Function.Bijective (fun p : ℙ F (Fin 4 → F) ↦
      (⟨tangentSubspace F p, finrank_tangentSubspace p⟩ :
        {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3})) := by
  classical
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite (ℙ F (Fin 4 → F))
  have _ : Finite ((Fin 4 → F) →ₗ[F] F) := Finite.of_equiv _ (dualEquivFun rfl).symm.toEquiv
  have _ : Finite {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3} :=
    Finite.of_equiv _ (planeDualEquiv F)
  let _ := Fintype.ofFinite {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3}
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h ↦
    tangentSubspace_injective F (congrArg Subtype.val h), ?_⟩
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_pgThree, natCard_planes]

/-- **Bijection between points and tangent planes**: over any finite field $F$, the map
`p ↦ ⟨tangentSubspace F p, finrank_tangentSubspace p⟩` is a bijection from $\mathrm{PG}(3, F)$
onto the set of all projective planes ($3$-dimensional subspaces) of $F^4$. -/
noncomputable def tangentPlaneEquiv (F : Type*) [Field F] [Finite F] :
    ℙ F (Fin 4 → F) ≃ {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3} :=
  Equiv.ofBijective
    (fun p ↦ ⟨tangentSubspace F p, finrank_tangentSubspace p⟩) (tangentPlaneMap_bijective F)

/-- Evaluation of `tangentPlaneEquiv F` as a subtype element. -/
lemma tangentPlaneEquiv_apply {F : Type*} [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    tangentPlaneEquiv F p = ⟨tangentSubspace F p, finrank_tangentSubspace p⟩ :=
  Equiv.ofBijective_apply _ _ p

/-- Underlying subspace of `tangentPlaneEquiv F p`. -/
@[simp, grind =]
lemma coe_tangentPlaneEquiv {F : Type*} [Field F] [Finite F] (p : ℙ F (Fin 4 → F)) :
    (tangentPlaneEquiv F p : Submodule F (Fin 4 → F)) = tangentSubspace F p :=
  congrArg Subtype.val (tangentPlaneEquiv_apply p)

/-- Every projective plane ($3$-dimensional subspace) in $\mathrm{PG}(3, F)$ is the tangent plane
`tangentSubspace F p` for a unique point `p`. -/
theorem existsUnique_tangentSubspace_eq {F : Type*} [Field F] [Finite F]
    {H : Submodule F (Fin 4 → F)} (hH : Module.finrank F H = 3) :
    ∃! p : ℙ F (Fin 4 → F), tangentSubspace F p = H := by
  refine ⟨(tangentPlaneEquiv F).symm ⟨H, hH⟩,
    congrArg Subtype.val ((tangentPlaneEquiv F).apply_symm_apply ⟨H, hH⟩), fun p hp ↦ ?_⟩
  apply (tangentPlaneEquiv F).injective
  rw [tangentPlaneEquiv_apply, (tangentPlaneEquiv F).apply_symm_apply]; exact Subtype.ext hp

/-- Bipartite incidence graph on two copies $\mathcal{P} \oplus \mathcal{P}'$ of
$\mathrm{PG}(3, F)$ in which $\mathrm{inl}(p)$ and $\mathrm{inr}(r)$ are adjacent if and only if
$r \in S_p$ (`r.submodule ≤ tangentSubspace F p`). -/
def tangentPlaneGraph (F : Type*) [Field F] [Finite F] :
    SimpleGraph (ℙ F (Fin 4 → F) ⊕ ℙ F (Fin 4 → F)) where
  Adj x y := match x, y with
    | .inl p, .inr r => r.submodule ≤ tangentSubspace F p
    | .inr r, .inl p => r.submodule ≤ tangentSubspace F p
    | _, _ => False
  symm := ⟨fun {x y} h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

/-- Definitional characterization of `tangentPlaneGraph` adjacency. -/
lemma tangentPlaneGraph_adj_def {F : Type*} [Field F] [Finite F]
    (x y : ℙ F (Fin 4 → F) ⊕ ℙ F (Fin 4 → F)) :
    (tangentPlaneGraph F).Adj x y = match x, y with
      | .inl p, .inr r => r.submodule ≤ tangentSubspace F p
      | .inr r, .inl p => r.submodule ≤ tangentSubspace F p
      | _, _ => False := by
  unfold tangentPlaneGraph; rfl

/-- Adjacency between left and right vertices in `tangentPlaneGraph F`. -/
@[simp, grind =]
lemma tangentPlaneGraph_adj_inl_inr {F : Type*} [Field F] [Finite F] (p r : ℙ F (Fin 4 → F)) :
    (tangentPlaneGraph F).Adj (.inl p) (.inr r) ↔ r.submodule ≤ tangentSubspace F p := by
  unfold tangentPlaneGraph; rfl

/-- Adjacency between right and left vertices in `tangentPlaneGraph F`. -/
@[simp, grind =]
lemma tangentPlaneGraph_adj_inr_inl {F : Type*} [Field F] [Finite F] (r p : ℙ F (Fin 4 → F)) :
    (tangentPlaneGraph F).Adj (.inr r) (.inl p) ↔ r.submodule ≤ tangentSubspace F p := by
  unfold tangentPlaneGraph; rfl

/-- Left vertices are pairwise non-adjacent in `tangentPlaneGraph F`. -/
@[simp]
lemma tangentPlaneGraph_adj_inl_inl {F : Type*} [Field F] [Finite F]
    (p₁ p₂ : ℙ F (Fin 4 → F)) : ¬ (tangentPlaneGraph F).Adj (.inl p₁) (.inl p₂) := by
  unfold tangentPlaneGraph; exact id

/-- Right vertices are pairwise non-adjacent in `tangentPlaneGraph F`. -/
@[simp]
lemma tangentPlaneGraph_adj_inr_inr {F : Type*} [Field F] [Finite F]
    (r₁ r₂ : ℙ F (Fin 4 → F)) : ¬ (tangentPlaneGraph F).Adj (.inr r₁) (.inr r₂) := by
  unfold tangentPlaneGraph; exact id

/-- `tangentPlaneGraph F` is bipartite. -/
theorem isBipartite_tangentPlaneGraph (F : Type*) [Field F] [Finite F] :
    (tangentPlaneGraph F).IsBipartite :=
  ⟨Coloring.mk (fun v ↦ match v with | .inl _ => 0 | .inr _ => 1)
    fun {x y} hxy ↦ by cases x <;> cases y <;> simp at hxy ⊢⟩

/-- `tangentPlaneGraph F` is regular of degree $q^2 + q + 1$. -/
theorem isRegularOfDegree_tangentPlaneGraph (F : Type*) [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 4 → F))] [DecidableRel (tangentPlaneGraph F).Adj] :
    (tangentPlaneGraph F).IsRegularOfDegree (Fintype.card F ^ 2 + Fintype.card F + 1) := by
  rintro (p | r) <;> rw [← card_neighborFinset_eq_degree, ← Nat.card_eq_finsetCard]
  · let eL : ↥((tangentPlaneGraph F).neighborFinset (.inl p)) ≃
        {r : ℙ F (Fin 4 → F) // r.submodule ≤ tangentSubspace F p} :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inl a, hx => False.elim
              ((tangentPlaneGraph_adj_inl_inl p a) ((mem_neighborFinset _ _ _).mp hx))
          | .inr r, hx => ⟨r, (tangentPlaneGraph_adj_inl_inr p r).mp
              ((mem_neighborFinset _ _ _).mp hx)⟩
        invFun := fun ⟨r, hr⟩ ↦ ⟨.inr r, (mem_neighborFinset _ _ _).mpr hr⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with a | r
          · exact False.elim
              ((tangentPlaneGraph_adj_inl_inl p a) ((mem_neighborFinset _ _ _).mp hx))
          · rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eL]
    change Nat.card ↑{r : ℙ F (Fin 4 → F) | r.submodule ≤ tangentSubspace F p} = _
    rw [Nat.card_coe_set_eq]; exact ncard_points_in_plane (finrank_tangentSubspace p)
  · let eR : ↥((tangentPlaneGraph F).neighborFinset (.inr r)) ≃
        {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3 ∧ r.submodule ≤ H} :=
      { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
          | .inl p, hx => ⟨tangentSubspace F p, finrank_tangentSubspace p,
              (tangentPlaneGraph_adj_inr_inl r p).mp ((mem_neighborFinset _ _ _).mp hx)⟩
          | .inr b, hx => False.elim
              ((tangentPlaneGraph_adj_inr_inr r b) ((mem_neighborFinset _ _ _).mp hx))
        invFun := fun ⟨H, hH, hrH⟩ ↦ ⟨.inl ((tangentPlaneEquiv F).symm ⟨H, hH⟩),
          (mem_neighborFinset _ _ _).mpr <| by
            rw [tangentPlaneGraph_adj_inr_inl, ← coe_tangentPlaneEquiv,
              (tangentPlaneEquiv F).apply_symm_apply]; exact hrH⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with p | b
          · exact Subtype.ext <| by
              dsimp; rw [← tangentPlaneEquiv_apply, (tangentPlaneEquiv F).symm_apply_apply]
          · exact False.elim
              ((tangentPlaneGraph_adj_inr_inr r b) ((mem_neighborFinset _ _ _).mp hx))
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| by
          dsimp; rw [← coe_tangentPlaneEquiv, (tangentPlaneEquiv F).apply_symm_apply] }
    rw [Nat.card_congr eR, natCard_planes_containing r.submodule, r.finrank_submodule,
      show 4 - 1 = 3 by rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      pow_zero, pow_one]; ring

private lemma isCycle_eq_of_ofWalk_eq_of_snd_eq_four {V : Type*}
    {G : SimpleGraph V} {u : V} {c₁ c₂ : G.Walk u u} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hsnd : c₁.snd = c₂.snd) (hof : SimpleCycle.ofWalk c₁ hc₁ = SimpleCycle.ofWalk c₂ hc₂) :
    c₁ = c₂ := by
  classical
  obtain ⟨hw, hc₂_eq⟩ := (SimpleCycle.ofWalk_eq_ofWalk_iff c₁ hc₁ c₂ hc₂).mp hof
  rw [show c₁.rotate u hw = c₁ from by cases c₁ <;> simp [Walk.rotate]] at hc₂_eq
  rcases hc₂_eq with rfl | rfl
  · rfl
  · exfalso; exact hc₁.snd_ne_penultimate <| hsnd.trans <| by
      cases c₁ with | nil => exact (hc₁.ne_nil rfl).elim | cons _ _ => exact Walk.snd_reverse _

private lemma walk_length_four_eq {V : Type*} {G : SimpleGraph V} {u : V} (w : G.Walk u u)
    (hw : w.length = 4) : ∃ v₁ v₂ v₃ : V, ∃ (h₁ : G.Adj u v₁) (h₂ : G.Adj v₁ v₂)
      (h₃ : G.Adj v₂ v₃) (h₄ : G.Adj v₃ u),
      w = Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ (Walk.cons h₄ .nil))) := by
  cases w with | nil => simp at hw | @cons _ v₁ _ h₁ r₁ =>
  cases r₁ with | nil => simp at hw | @cons _ v₂ _ h₂ r₂ =>
  cases r₂ with | nil => simp at hw | @cons _ v₃ _ h₃ r₃ =>
  cases r₃ with | nil => simp at hw | @cons _ v₄ _ h₄ r₄ =>
  cases r₄ with | nil => exact ⟨v₁, v₂, v₃, h₁, h₂, h₃, h₄, rfl⟩ | cons _ _ => simp at hw

private lemma edgeCycleCount_four_sumBipartite {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph (α ⊕ β)) [DecidableRel G.Adj]
    (h_inl : ∀ a₁ a₂, ¬ G.Adj (.inl a₁) (.inl a₂)) (h_inr : ∀ b₁ b₂, ¬ G.Adj (.inr b₁) (.inr b₂))
    {p₁ : α} {p₂ : β} (hadj : G.Adj (.inl p₁) (.inr p₂)) :
    edgeCycleCount G 4 s(.inl p₁, .inr p₂) = (Finset.univ.filter fun t : β × α ↦
      G.Adj (.inl p₁) (.inr t.1) ∧ t.1 ≠ p₂ ∧
      G.Adj (.inl t.2) (.inr p₂) ∧ G.Adj (.inl t.2) (.inr t.1) ∧ t.2 ≠ p₁).card := by
  classical
  rw [edgeCycleCount_eq_card_filter]
  set S : Finset (β × α) := Finset.univ.filter fun t : β × α ↦
    G.Adj (.inl p₁) (.inr t.1) ∧ t.1 ≠ p₂ ∧
    G.Adj (.inl t.2) (.inr p₂) ∧ G.Adj (.inl t.2) (.inr t.1) ∧ t.2 ≠ p₁
  let mkWalk : ∀ t ∈ S, G.Walk (.inl p₁) (.inl p₁) := fun t ht ↦
    let hm := (Finset.mem_filter.mp ht).2
    Walk.cons hadj (Walk.cons hm.2.2.1.symm (Walk.cons hm.2.2.2.1 (Walk.cons hm.1.symm .nil)))
  have hmk_cyc : ∀ t (ht : t ∈ S), (mkWalk t ht).IsCycle := fun t ht ↦ by
    have hm := (Finset.mem_filter.mp ht).2; dsimp only [mkWalk]; rw [Walk.cons_isCycle_iff]
    exact ⟨Walk.IsPath.mk' (by simp [hm.2.1.symm, hm.2.2.2.2]),
      by simp [Walk.edges_cons, hm.2.1.symm, hm.2.2.2.2.symm]⟩
  symm; refine Finset.card_bij (fun t ht ↦ SimpleCycle.ofWalk (mkWalk t ht) (hmk_cyc t ht))
    (fun t ht ↦ by rw [Finset.mem_filter, mem_cyclesOfLength, SimpleCycle.length_ofWalk,
      SimpleCycle.mem_edges_ofWalk_iff]; exact ⟨by simp [mkWalk], by simp [mkWalk]⟩)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hw := isCycle_eq_of_ofWalk_eq_of_snd_eq_four (hmk_cyc t₁ ht₁) (hmk_cyc t₂ ht₂) rfl heq
      exact Prod.ext (Sum.inr.inj (α := α)
          (by simpa [mkWalk] using congrArg (fun w : G.Walk _ _ ↦ w.getVert 3) hw))
        (Sum.inl.inj (β := β)
          (by simpa [mkWalk] using congrArg (fun w : G.Walk _ _ ↦ w.getVert 2) hw))) ?_
  intro γ hγ; simp only [Finset.mem_filter, mem_cyclesOfLength] at hγ
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := γ.exists_ofWalk_eq; rw [SimpleCycle.length_ofWalk] at hγ
  have hp₁_mem : Sum.inl p₁ ∈ c₀.support := c₀.mem_support_of_mem_edges
    ((SimpleCycle.mem_edges_ofWalk_iff c₀ hc₀ s(.inl p₁, .inr p₂)).mp hγ.2) (Sym2.mem_mk_left _ _)
  let c₁ := c₀.rotate (.inl p₁) hp₁_mem; have hc₁ : c₁.IsCycle := hc₀.rotate hp₁_mem
  have hc₁l : c₁.length = 4 := (c₀.length_rotate (.inl p₁) hp₁_mem).trans hγ.1
  have hc₁_snd : c₁.snd = .inr p₂ ∨ c₁.penultimate = .inr p₂ := by
    cases hc₁_eq : c₁ with
    | nil => exfalso; rw [hc₁_eq] at hc₁l; simp at hc₁l
    | @cons _ w _ hadj' rest =>
      have hmem' : s(.inl p₁, .inr p₂) ∈ (Walk.cons hadj' rest).edges := by
        rw [← hc₁_eq, ← SimpleCycle.mem_edges_ofWalk_iff c₁ hc₁,
          SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem]; exact hγ.2
      rcases List.mem_cons.mp (Walk.edges_cons _ _ ▸ hmem') with he0 | herest
      · left; simp only [Walk.snd_cons]
        rcases Sym2.eq_iff.mp he0 with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h2.symm
        · exact absurd h1 hadj'.ne
      · right; exact (Walk.penultimate_cons_of_not_nil hadj' rest
          (fun hn ↦ by cases hn; simp at herest)).trans
          ((by have := hc₁.isPath_tail; rw [hc₁_eq] at this; simpa using this :
            rest.IsPath).eq_penultimate_of_mem_edges herest).symm
  let c := if c₁.snd = .inr p₂ then c₁ else c₁.reverse
  have hc : c.IsCycle := by dsimp only [c]; split_ifs <;> [exact hc₁; exact hc₁.reverse]
  have hc_snd : c.snd = .inr p₂ := by
    dsimp only [c]; split_ifs with h1
    · exact h1
    · rw [show c₁.reverse.snd = c₁.penultimate from by
        cases hc₁_eq : c₁ with
        | nil => simp [hc₁_eq] at hc₁l | cons _ _ => exact Walk.snd_reverse _]
      exact hc₁_snd.resolve_left h1
  have hof : SimpleCycle.ofWalk c hc = SimpleCycle.ofWalk c₀ hc₀ := by
    dsimp only [c]; split_ifs
    · exact SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem
    · rw [SimpleCycle.ofWalk_reverse]; exact SimpleCycle.ofWalk_rotate c₀ hc₀ hp₁_mem
  obtain ⟨w₁, w₂, w₃, hw₁, hw₂, hw₃, hw₄, hc_eq⟩ := walk_length_four_eq c
    (by dsimp only [c]; split_ifs <;> simp [hc₁l])
  have hw₁_eq : w₁ = .inr p₂ := by rw [hc_eq, Walk.snd_cons] at hc_snd; exact hc_snd
  subst hw₁_eq; rcases w₂ with p₃ | b'
  · rcases w₃ with a' | p₄
    · exact False.elim (h_inl p₃ a' hw₃)
    · have hnd := hc.support_nodup; rw [hc_eq] at hnd
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      refine ⟨(p₄, p₃), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₄.symm,
        fun h ↦ hnd.1.2.1 (congrArg Sum.inr h.symm), hw₂.symm, hw₃,
        fun h ↦ hnd.2.1.2 (congrArg Sum.inl h)⟩, ?_⟩
      rw [← hof]; apply SimpleCycle.ext; ext e'
      simp [mkWalk, SimpleCycle.mem_edges_ofWalk_iff, hc_eq]
  · exact False.elim (h_inr p₂ b' hw₂)

/-- Every edge of `tangentPlaneGraph F` is contained in exactly $q^3 + q^2$ distinct unoriented
$4$-cycles. -/
theorem edgeCycleCount_tangentPlaneGraph {F : Type*} [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 4 → F))] {e : Sym2 (ℙ F (Fin 4 → F) ⊕ ℙ F (Fin 4 → F))}
    (he : e ∈ (tangentPlaneGraph F).edgeSet) :
    edgeCycleCount (tangentPlaneGraph F) 4 e = Fintype.card F ^ 3 + Fintype.card F ^ 2 := by
  classical
  set q := Fintype.card F
  obtain ⟨p₁, p₂, hp₁₂, rfl⟩ : ∃ p₁ p₂ : ℙ F (Fin 4 → F),
      p₂.submodule ≤ tangentSubspace F p₁ ∧ e = s(.inl p₁, .inr p₂) := by
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeSet] at he; rcases x with a | b <;> rcases y with c | d
    · exact False.elim ((tangentPlaneGraph_adj_inl_inl a c) he)
    · exact ⟨a, d, (tangentPlaneGraph_adj_inl_inr a d).mp he, rfl⟩
    · exact ⟨c, b, (tangentPlaneGraph_adj_inr_inl b c).mp he, Sym2.eq_swap⟩
    · exact False.elim ((tangentPlaneGraph_adj_inr_inr b d) he)
  rw [edgeCycleCount_four_sumBipartite (tangentPlaneGraph F) tangentPlaneGraph_adj_inl_inl
    tangentPlaneGraph_adj_inr_inr ((tangentPlaneGraph_adj_inl_inr p₁ p₂).mpr hp₁₂)]
  let A₁ := Finset.univ.filter fun p₄ : ℙ F (Fin 4 → F) ↦ p₄.submodule ≤ tangentSubspace F p₁
  let P₄ := A₁.erase p₂
  let P₃ : ℙ F (Fin 4 → F) → Finset (ℙ F (Fin 4 → F)) := fun p₄ ↦ Finset.univ.filter fun p₃ ↦
    p₂.submodule ≤ tangentSubspace F p₃ ∧ p₄.submodule ≤ tangentSubspace F p₃ ∧ p₃ ≠ p₁
  rw [show (Finset.univ.filter fun t : ℙ F (Fin 4 → F) × ℙ F (Fin 4 → F) ↦
        (tangentPlaneGraph F).Adj (.inl p₁) (.inr t.1) ∧ t.1 ≠ p₂ ∧
        (tangentPlaneGraph F).Adj (.inl t.2) (.inr p₂) ∧
        (tangentPlaneGraph F).Adj (.inl t.2) (.inr t.1) ∧ t.2 ≠ p₁) =
      P₄.biUnion fun p₄ ↦ (P₃ p₄).map ⟨fun p₃ ↦ (p₄, p₃), fun _ _ h ↦ (Prod.mk.inj h).2⟩ from by
      ext ⟨p₄, p₃⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_erase, tangentPlaneGraph_adj_inl_inr, P₄, A₁, P₃]
      exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨p₄, ⟨h2, h1⟩, p₃, ⟨h3, h4, h5⟩, rfl⟩,
        by rintro ⟨_, ⟨h2, h1⟩, _, hp₃, heq⟩; cases heq; exact ⟨h1, h2, hp₃.1, hp₃.2.1, hp₃.2.2⟩⟩,
    Finset.card_biUnion]
  · have hA₁ : A₁.card = q ^ 2 + q + 1 := by
      rw [← Set.ncard_coe_finset, show (A₁ : Set (ℙ F (Fin 4 → F))) =
          {r : ℙ F (Fin 4 → F) | r.submodule ≤ tangentSubspace F p₁} from by ext r; simp [A₁]]
      exact ncard_points_in_plane (finrank_tangentSubspace p₁)
    have hP₄_card : P₄.card = q ^ 2 + q := by
      have hp₂_mem : p₂ ∈ A₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁₂⟩
      rw [show P₄ = A₁.erase p₂ from rfl, Finset.card_erase_of_mem hp₂_mem, hA₁]; omega
    have hP₃_card : ∀ p₄ ∈ P₄,
        ((P₃ p₄).map ⟨fun p₃ ↦ (p₄, p₃), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = q := by
      intro p₄ hp₄; rw [Finset.card_map]; obtain ⟨hp₄_ne, hp₄_S₁⟩ := Finset.mem_erase.mp hp₄
      replace hp₄_S₁ : p₄.submodule ≤ tangentSubspace F p₁ := (Finset.mem_filter.mp hp₄_S₁).2
      let L : Submodule F (Fin 4 → F) := Submodule.span F ({p₂.rep, p₄.rep} : Set (Fin 4 → F))
      have hL_dim : Module.finrank F L = 2 := finrank_span_pair_of_linearIndependent
        (Projectivization.linearIndependent_pair_iff_ne.mpr hp₄_ne.symm)
      have hL_iff : ∀ H : Submodule F (Fin 4 → F), p₂.submodule ≤ H ∧ p₄.submodule ≤ H ↔ L ≤ H :=
        fun H ↦ by rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
          mem_sub_iff_rep, mem_sub_iff_rep]; exact Iff.rfl
      let allP₃ := Finset.univ.filter fun p₃ ↦ L ≤ tangentSubspace F p₃
      have hallP₃_card : allP₃.card = q + 1 := by
        rw [← Nat.card_eq_finsetCard, Nat.card_congr (⟨fun ⟨p₃, hp₃⟩ ↦
              ⟨tangentSubspace F p₃, finrank_tangentSubspace p₃, (Finset.mem_filter.mp hp₃).2⟩,
            fun ⟨H, hH, hLH⟩ ↦ ⟨(tangentPlaneEquiv F).symm ⟨H, hH⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                rw [← coe_tangentPlaneEquiv, (tangentPlaneEquiv F).apply_symm_apply]; exact hLH⟩⟩,
            fun ⟨_, _⟩ ↦ Subtype.ext <| by
              dsimp; rw [← tangentPlaneEquiv_apply, (tangentPlaneEquiv F).symm_apply_apply],
            fun ⟨_, _, _⟩ ↦ Subtype.ext <| by
              dsimp; rw [← coe_tangentPlaneEquiv, (tangentPlaneEquiv F).apply_symm_apply]⟩ :
            allP₃ ≃ {H : Submodule F (Fin 4 → F) // Module.finrank F H = 3 ∧ L ≤ H}),
          natCard_planes_containing L, hL_dim, show 4 - 2 = 2 by rfl,
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]; omega
      have herase : P₃ p₄ = allP₃.erase p₁ := by
        ext p₃; simp only [P₃, allP₃, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, ← hL_iff (tangentSubspace F p₃)]; tauto
      have hp₁_mem : p₁ ∈ allP₃ := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hL_iff _).mp ⟨hp₁₂, hp₄_S₁⟩⟩
      rw [herase, Finset.card_erase_of_mem hp₁_mem, hallP₃_card]; omega
    rw [Finset.sum_congr rfl hP₃_card, Finset.sum_const, hP₄_card, smul_eq_mul]; ring
  · intro p₄ _ p₄' _ hne; change Disjoint (Finset.map _ (P₃ p₄)) (Finset.map _ (P₃ p₄'))
    rw [Finset.disjoint_left]; intro x hx₁ hx₂; simp only [Finset.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, h2⟩; exact hne (Prod.mk.inj h2).1.symm

/-- For every finite field $F$ (`q = Fintype.card F`), `tangentPlaneGraph F` is a bipartite
$\mathrm{egr}(2(q^3 + q^2 + q + 1), q^2 + q + 1, 4, q^3 + q^2)$ graph. -/
theorem isBipartiteEGR_tangentPlaneGraph (F : Type*) [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 4 → F))] [DecidableRel (tangentPlaneGraph F).Adj] :
    IsBipartiteEGR (tangentPlaneGraph F)
      (2 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1))
      (Fintype.card F ^ 2 + Fintype.card F + 1) 4 (Fintype.card F ^ 3 + Fintype.card F ^ 2) := by
  classical
  have hbip := isBipartite_tangentPlaneGraph F
  let p₀ : ℙ F (Fin 4 → F) :=
    Projectivization.mk F ![1, 0, 0, 0] (fun h ↦ by simpa using congrFun h 0)
  have hcnt₀ := edgeCycleCount_tangentPlaneGraph ((tangentPlaneGraph F).mem_edgeSet.mpr
    ((tangentPlaneGraph_adj_inl_inr p₀ p₀).mpr (self_le_tangentSubspace p₀)))
  have hpos : 0 < ((tangentPlaneGraph F).cyclesOfLength 4).card := by
    have hle : edgeCycleCount (tangentPlaneGraph F) 4 s(.inl p₀, .inr p₀) ≤
        ((tangentPlaneGraph F).cyclesOfLength 4).card := by
      rw [edgeCycleCount_eq_card_filter]; exact Finset.card_filter_le _ _
    have hq_pos : 0 < Fintype.card F ^ 3 + Fintype.card F ^ 2 := by
      have := Fintype.one_lt_card (α := F); positivity
    omega
  obtain ⟨γ₀, hγ₀⟩ := Finset.card_pos.mp hpos; obtain ⟨u₀, c₀, hc₀, hof₀⟩ := γ₀.exists_ofWalk_eq
  have hlen₀ : c₀.length = 4 := by
    rw [← SimpleCycle.length_ofWalk c₀ hc₀, hof₀]; exact (mem_cyclesOfLength _ 4 _).mp hγ₀
  have heg4 : (tangentPlaneGraph F).egirth = 4 := le_antisymm
    (hc₀.egirth_le_length.trans (by simp [hlen₀])) (le_egirth.mpr fun a w hw ↦ by
      have h3 : 3 ≤ w.length := hw.three_le_length
      obtain ⟨r, hr⟩ := isBipartite_iff_forall_walk_even.mp hbip a w
      exact_mod_cast (by omega : 4 ≤ w.length))
  refine ⟨hbip, ?_, isRegularOfDegree_tangentPlaneGraph F, fun hacyc ↦ hacyc c₀ hc₀,
    by rw [girth, heg4]; rfl, fun _ he ↦ edgeCycleCount_tangentPlaneGraph he⟩
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, natCard_pgThree]; ring

/-- For every prime power $q$, there exists a bipartite
$\mathrm{egr}(2(q^3 + q^2 + q + 1), q^2 + q + 1, 4, q^3 + q^2)$ graph. -/
theorem exists_bipartiteEGR_tangentPlane {q : ℕ} (hq : IsPrimePow q) :
    ExistsBipartiteEGR (2 * (q ^ 3 + q ^ 2 + q + 1)) (q ^ 2 + q + 1) 4 (q ^ 3 + q ^ 2) := by
  classical
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff q).mp hq; have _ : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p r
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite (ℙ F (Fin 4 → F))
  let _ : DecidableRel (tangentPlaneGraph F).Adj := Classical.decRel _
  have hG := isBipartiteEGR_tangentPlaneGraph F
  rw [Nat.card_eq_fintype_card.symm.trans (GaloisField.card p r hr.ne')] at hG
  exact hG.existsBipartiteEGR

end TangentPlaneGraph

/-! ### 4. Extremality and Exact Adjacency Spectrum of the Tangent-Plane EGR Family -/

section ExtremalityAndSpectrum

private lemma order_eq_spectral_tangentPlane {q : ℕ} (hq : 1 ≤ q) :
    ((2 * (q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℝ) =
      2 * (((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 3 - 2 * ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 2 +
          2 * ((q ^ 2 + q + 1 : ℕ) : ℝ) - 1 + ((q ^ 3 + q ^ 2 : ℕ) : ℝ)) /
        (((q ^ 3 + q ^ 2 : ℕ) : ℝ) + ((q ^ 2 + q + 1 : ℕ) : ℝ) - 1) := by
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast; rw [eq_div_iff (by nlinarith : (q : ℝ) ^ 3 + q ^ 2 + (q ^ 2 + q + 1) - 1 ≠ 0)]; ring

/-- Over every finite field $F$ (`q = Fintype.card F`), `tangentPlaneGraph F` is an **extremal**
bipartite $\mathrm{egr}(2(q^3 + q^2 + q + 1), q^2 + q + 1, 4, q^3 + q^2)$ graph. -/
theorem isExtremalBipartiteEGR_tangentPlaneGraph (F : Type*) [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 4 → F))] [DecidableRel (tangentPlaneGraph F).Adj] :
    IsExtremalBipartiteEGR (tangentPlaneGraph F)
      (2 * (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F + 1))
      (Fintype.card F ^ 2 + Fintype.card F + 1) 4 (Fintype.card F ^ 3 + Fintype.card F ^ 2) :=
  (isBipartiteEGR_tangentPlaneGraph F).isExtremalBipartiteEGR_of_order_eq
    (order_eq_spectral_tangentPlane Fintype.one_lt_card.le)

/-- For every prime power $q$, there exists an extremal bipartite
$\mathrm{egr}(2(q^3 + q^2 + q + 1), q^2 + q + 1, 4, q^3 + q^2)$ graph on
`Fin (2 * (q ^ 3 + q ^ 2 + q + 1))`. -/
theorem exists_extremalBipartiteEGR_tangentPlane {q : ℕ} (hq : IsPrimePow q) :
    ∃ (G : SimpleGraph (Fin (2 * (q ^ 3 + q ^ 2 + q + 1)))) (_ : DecidableRel G.Adj),
      IsExtremalBipartiteEGR G
        (2 * (q ^ 3 + q ^ 2 + q + 1)) (q ^ 2 + q + 1) 4 (q ^ 3 + q ^ 2) := by
  obtain ⟨G, d, hG⟩ := exists_bipartiteEGR_tangentPlane hq
  exact ⟨G, d,
    hG.isExtremalBipartiteEGR_of_order_eq (order_eq_spectral_tangentPlane hq.one_lt.le)⟩

/-- Exact extremal bipartite order
$n_2(q^2 + q + 1, 4, q^3 + q^2) = 2(q^3 + q^2 + q + 1)$ for every prime power $q$. -/
theorem extremalBipartiteOrder_tangentPlane {q : ℕ} (hq : IsPrimePow q) :
    extremalBipartiteOrder (q ^ 2 + q + 1) 4 (q ^ 3 + q ^ 2) =
      2 * (q ^ 3 + q ^ 2 + q + 1) := by
  obtain ⟨G, _, hG⟩ := exists_extremalBipartiteEGR_tangentPlane hq
  exact hG.extremalBipartiteOrder_eq

/-- Exact real adjacency spectrum multiset of `tangentPlaneGraph F` (`q = Fintype.card F`), namely
$\{-(q^2 + q + 1)^{(1)},\; -q^{(q^3 + q^2 + q)},\; q^{(q^3 + q^2 + q)},\;
(q^2 + q + 1)^{(1)}\}$. -/
theorem spectrumMultiset_tangentPlaneGraph (F : Type*) [Field F] [Fintype F]
    [Fintype (ℙ F (Fin 4 → F))] [DecidableEq (ℙ F (Fin 4 → F))]
    [DecidableRel (tangentPlaneGraph F).Adj] :
    (tangentPlaneGraph F).spectrumMultiset =
      ({-((Fintype.card F : ℝ) ^ 2 + Fintype.card F + 1)} : Multiset ℝ) +
        Multiset.replicate (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F)
          (-(Fintype.card F : ℝ)) +
        Multiset.replicate (Fintype.card F ^ 3 + Fintype.card F ^ 2 + Fintype.card F)
          (Fintype.card F : ℝ) +
        ({((Fintype.card F : ℝ) ^ 2 + Fintype.card F + 1)} : Multiset ℝ) := by
  set q := Fintype.card F; have hq1 : 1 ≤ q := Fintype.one_lt_card.le
  have hspec := (isBipartiteEGR_tangentPlaneGraph F).spectrumMultiset_of_order_eq
    (order_eq_spectral_tangentPlane hq1)
  dsimp only at hspec
  have hμ : Real.sqrt
      ((((2 * (q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℝ) * ((q ^ 2 + q + 1 : ℕ) : ℝ) -
          2 * ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 2) /
        (((2 * (q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℝ) - 2)) = (q : ℝ) := by
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    rw [show (((2 * (q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℝ) * ((q ^ 2 + q + 1 : ℕ) : ℝ) -
          2 * ((q ^ 2 + q + 1 : ℕ) : ℝ) ^ 2) /
          (((2 * (q ^ 3 + q ^ 2 + q + 1) : ℕ) : ℝ) - 2) = (q : ℝ) ^ 2 from by
        push_cast; rw [div_eq_iff (by nlinarith :
          2 * ((q : ℝ) ^ 3 + q ^ 2 + q + 1) - 2 ≠ 0)]; ring,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ q)]
  rwa [show (2 * (q ^ 3 + q ^ 2 + q + 1) - 2) / 2 = q ^ 3 + q ^ 2 + q by omega, hμ,
    show ((q ^ 2 + q + 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 + q + 1 from by push_cast; ring] at hspec

/-- Concrete non-degenerate witness at $q = 3$ (`ZMod 3`): `tangentPlaneGraph (ZMod 3)` realizes
an extremal bipartite $\mathrm{egr}(80, 13, 4, 36)$ graph with $n_2(13, 4, 36) = 80$. -/
theorem tangentPlaneGraph_zmod_three_witness :
    extremalBipartiteOrder 13 4 36 = 80 ∧
      ∃ (G : SimpleGraph (Fin 80)) (_ : DecidableRel G.Adj),
        IsExtremalBipartiteEGR G 80 13 4 36 := by
  have h3 : IsPrimePow 3 := Nat.Prime.isPrimePow (by decide)
  exact ⟨by simpa using extremalBipartiteOrder_tangentPlane h3,
    by simpa using exists_extremalBipartiteEGR_tangentPlane h3⟩

/-- For every `q ≥ 1`, the DFJR bipartite lower bound expression for parameters
`(q ^ 2 + q + 1, 4, q ^ 3 + q ^ 2)` simplifies to `4 * q ^ 2 + 2 * q + 2`. -/
theorem dfjr_bipartite_tangentPlane_eq {q : ℕ} (hq : 1 ≤ q) :
    mooreOrderBound (q ^ 2 + q + 1) 4 +
        2 * (((q ^ 2 + q + 1 - 1) ^ (4 / 2) - (q ^ 3 + q ^ 2)) ⌈/⌉ (q ^ 2 + q + 1)) =
      4 * q ^ 2 + 2 * q + 2 := by
  have hmoore : mooreOrderBound (q ^ 2 + q + 1) 4 = 2 * (q ^ 2 + q + 1) := by
    rw [mooreOrderBound_of_even (by decide : Even 4), show 4 / 2 = 2 by rfl,
      SimpleGraph.mooreBoundEven_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero,
      pow_one]
    omega
  have hnum : (q ^ 2 + q + 1 - 1) ^ (4 / 2) - (q ^ 3 + q ^ 2) = q ^ 4 + q ^ 3 := by
    rw [show 4 / 2 = 2 by rfl, show q ^ 2 + q + 1 - 1 = q ^ 2 + q by omega]
    have hle : q ^ 3 + q ^ 2 ≤ (q ^ 2 + q) ^ 2 := by nlinarith
    zify [hle]; ring
  have hceil : (q ^ 4 + q ^ 3) ⌈/⌉ (q ^ 2 + q + 1) = q ^ 2 := by
    have hk_pos : 0 < q ^ 2 + q + 1 := by positivity
    refine le_antisymm ((ceilDiv_le_iff_le_mul hk_pos).mpr (by nlinarith)) ?_
    by_contra hlt
    have hle_pred : (q ^ 4 + q ^ 3) ⌈/⌉ (q ^ 2 + q + 1) ≤ q ^ 2 - 1 := by omega
    have hmul := (ceilDiv_le_iff_le_mul hk_pos).mp hle_pred
    have h1 : 1 ≤ q ^ 2 := by nlinarith
    zify [h1] at hmul; nlinarith
  rw [hmoore, hnum, hceil]; ring

/-- For every `q ≥ 1`, whenever a bipartite
$\mathrm{egr}(\cdot, q^2 + q + 1, 4, q^3 + q^2)$ graph exists, the DFJR bipartite lower bound
gives $4 q^2 + 2 q + 2 \le n_2(q^2 + q + 1, 4, q^3 + q^2)$. -/
theorem dfjr_bipartite_tangentPlane_le_extremalBipartiteOrder {q : ℕ} (hq : 1 ≤ q)
    (hex : ∃ n, ExistsBipartiteEGR n (q ^ 2 + q + 1) 4 (q ^ 3 + q ^ 2)) :
    4 * q ^ 2 + 2 * q + 2 ≤ extremalBipartiteOrder (q ^ 2 + q + 1) 4 (q ^ 3 + q ^ 2) := by
  rw [← dfjr_bipartite_tangentPlane_eq hq]
  exact dfjr_bipartite_le_extremalBipartiteOrder hex

end ExtremalityAndSpectrum

end Papers.arxiv_2305_17014

end
