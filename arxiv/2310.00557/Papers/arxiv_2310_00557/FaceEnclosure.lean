module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Guilherme Zeus Dantas e Moura,
   Runtian Zhou, "Outerplanar Tur\'an number of a cycle", arXiv:2310.00557,
   https://arxiv.org/abs/2310.00557v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00557.Defs
public import Papers.arxiv_2310_00557.InnerFacesEuler

import PaperLib.Topology.Path.Arc
import PaperLib.Topology.Path.ArcConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Papers.arxiv_2310_00557.FaceBoundary
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.JordanCurve.Path

/-!
# Jordan Enclosure of Innerfaces in Outerplanar Drawings

This module proves `innerFaceSet_subset_jordanInside_of_cycle`: if a simple cycle `c` of a finite
outerplanar plane drawing has all its edges on the frontier of an innerface `f`, then `f` cannot
lie in the Jordan exterior of `c`'s curve (contradicting the Jordan theta-triad crosscut
trichotomy).

## Main declarations

- `Papers.arxiv_2310_00557.innerFaceSet_subset_jordanInside_of_cycle`

## Source correspondence

- `outerplanarck.tex`, lines 66–76.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_00557

open Bornology Complex Function Metric Set SimpleGraph Topology
open scoped unitInterval

/-! ### 1. Innerface enclosure inside its boundary cycle -/

section InnerFaceCycleInside

variable {V : Type*}

/-- In any finite outerplanar plane drawing `(ν, γ)` of `G`, if a simple cycle `c` of `G` has all
its edges incident to an innerface `f`, then `innerFaceSet f` lies inside the Jordan curve of `c`.
-/
theorem innerFaceSet_subset_jordanInside_of_cycle [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hO : IsOuterplanarDrawing G ν γ) (f : InnerFace G ν γ)
    {v : V} {c : G.Walk v v}
    (hc_edges_sub : {e | e ∈ c.edges} ⊆ innerFaceEdges f)
    (hC_simp : ChenYuPlanar.IsSimpleCycle G c.support.dropLast)
    (hC_len : c.support.dropLast.length = c.length)
    (hC_edges : ChenYuPlanar.cycleEdgeSet c.support.dropLast = {e | e ∈ c.edges}) :
    innerFaceSet f ⊆ TauCeti.jordanInside (ChenYuPlanar.cycleCurve ν γ c.support.dropLast) := by
  classical
  have hD := hO.isPlanarDrawing
  let C := c.support.dropLast
  let J := ChenYuPlanar.cycleCurve ν γ C
  have hJC : TauCeti.IsJordanCurve J :=
    ChenYuPlanar.IsPlanarDrawing.isJordanCurve_cycleCurve hD hC_simp
  have hJ_sub_D : J ⊆ planarDrawingSet G ν γ := by
    intro z hz
    rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
    obtain ⟨a, b, hab, _, hzab⟩ := hz
    exact mem_planarDrawingSet_iff.mpr (Or.inr ⟨a, b, hab, hzab⟩)
  have hf_disj_J : Disjoint (innerFaceSet f) J :=
    (disjoint_innerFaceSet_planarDrawingSet f).mono_right hJ_sub_D
  have hf_conn : IsConnected (innerFaceSet f) := by
    obtain ⟨x, hx, -, hEq⟩ := exists_faceSet_eq_connectedComponentIn f.1
    rw [innerFaceSet_def, hEq]
    exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
  rcases hJC.subset_jordanInside_or_jordanOutside hf_conn.isPreconnected hf_disj_J with
    hin | hout
  · exact hin
  · exfalso
    have hC_len3 : 3 ≤ C.length := hC_simp.2.1
    have hC_len' : C.length = c.length := hC_len
    have hu01_ne : C[0]'(by omega) ≠ C[1]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hC_simp.1).mp h; omega
    have hu12_ne : C[1]'(by omega) ≠ C[2]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hC_simp.1).mp h; omega
    have hu02_ne : C[0]'(by omega) ≠ C[2]'(by omega) := fun h ↦ by
      have := (List.Nodup.getElem_inj_iff hC_simp.1).mp h; omega
    let x₀ := C[0]'(by omega)
    let x₁ := C[1]'(by omega)
    let x₂ := C[2]'(by omega)
    have hx₀₁ : G.Adj x₀ x₁ := by
      convert hC_simp.2.2 0 (by omega)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have hx₁₂ : G.Adj x₁ x₂ := by
      convert hC_simp.2.2 1 (by omega)
      exact (Nat.mod_eq_of_lt (by omega)).symm
    have he₀₁_C : s(x₀, x₁) ∈ ChenYuPlanar.cycleEdgeSet C :=
      ⟨0, by omega, by simp [x₀, x₁, Nat.mod_eq_of_lt (by omega : 1 < C.length)]⟩
    have he₁₂_C : s(x₁, x₂) ∈ ChenYuPlanar.cycleEdgeSet C :=
      ⟨1, by omega, by simp [x₁, x₂, Nat.mod_eq_of_lt (by omega : 2 < C.length)]⟩
    have he₀₁_f : s(x₀, x₁) ∈ innerFaceEdges f := hc_edges_sub (hC_edges ▸ he₀₁_C)
    have he₁₂_f : s(x₁, x₂) ∈ innerFaceEdges f := hc_edges_sub (hC_edges ▸ he₁₂_C)
    obtain ⟨p₁, hp₁_e, hp₁_fr⟩ := he₀₁_f.2
    obtain ⟨p₂, hp₂_e, hp₂_fr⟩ := he₁₂_f.2
    rw [hD.edgeInterior_mk hx₀₁] at hp₁_e
    rw [hD.edgeInterior_mk hx₁₂] at hp₂_e
    obtain ⟨s₁, hs₁, rfl⟩ := hp₁_e
    obtain ⟨s₂, hs₂, rfl⟩ := hp₂_e
    have hp₁_ne_p₂ : γ hx₀₁ s₁ ≠ γ hx₁₂ s₂ := by
      intro hEq
      have hsne : s(x₀, x₁) ≠ s(x₁, x₂) := fun h ↦ by
        rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hu01_ne h1
        · exact hu02_ne h1
      exact Set.disjoint_left.mp (hD.disjoint_image_Ioo hx₀₁ hx₁₂ hsne)
        ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hEq.symm⟩
    obtain ⟨Φ, hΦS, hΦB, hΦCB⟩ := hJC.exists_homeomorph_image_sphere
    let w₁ := Φ.symm (γ hx₀₁ s₁)
    let w₂ := Φ.symm (γ hx₁₂ s₂)
    have hw₁_sph : w₁ ∈ Metric.sphere (0 : ℂ) 1 := by
      have hp₁J : γ hx₀₁ s₁ ∈ J :=
        ChenYuPlanar.edge_range_subset_cycleCurve hx₀₁ he₀₁_C (mem_range_self s₁)
      rw [← hΦS] at hp₁J; obtain ⟨w, hw, hwEq⟩ := hp₁J
      change Φ.symm (γ hx₀₁ s₁) ∈ _; rw [← hwEq, Φ.symm_apply_apply]; exact hw
    have hw₂_sph : w₂ ∈ Metric.sphere (0 : ℂ) 1 := by
      have hp₂J : γ hx₁₂ s₂ ∈ J :=
        ChenYuPlanar.edge_range_subset_cycleCurve hx₁₂ he₁₂_C (mem_range_self s₂)
      rw [← hΦS] at hp₂J; obtain ⟨w, hw, hwEq⟩ := hp₂J
      change Φ.symm (γ hx₁₂ s₂) ∈ _; rw [← hwEq, Φ.symm_apply_apply]; exact hw
    have hw₁_ne_w₂ : w₁ ≠ w₂ := fun h ↦ hp₁_ne_p₂ (Φ.symm.injective h)
    let D_G := planarDrawingSet G ν γ
    let H₁ := G.deleteEdges {s(x₀, x₁)}
    let γ₁ : ∀ ⦃a b : V⦄, H₁.Adj a b → _root_.Path (ν a) (ν b) :=
      fun _ _ h' ↦ γ (deleteEdges_le _ h')
    let D₁ := planarDrawingSet H₁ ν γ₁
    let H₂ := G.deleteEdges {s(x₁, x₂)}
    let γ₂ : ∀ ⦃a b : V⦄, H₂.Adj a b → _root_.Path (ν a) (ν b) :=
      fun _ _ h' ↦ γ (deleteEdges_le _ h')
    let D₂ := planarDrawingSet H₂ ν γ₂
    have hp₁_not_D₁ : γ hx₀₁ s₁ ∉ D₁ := by
      intro hz
      rw [mem_planarDrawingSet_iff] at hz
      rcases hz with ⟨u, hu⟩ | ⟨a, b, hab, hz⟩
      · exact hD.vertex_notMem_image_Ioo hx₀₁ u ⟨s₁, hs₁, hu.symm⟩
      · have hne : s(x₀, x₁) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
        exact Set.disjoint_left.mp
          (hD.disjoint_image_Ioo_range_of_ne hx₀₁ (deleteEdges_le _ hab) hne)
          ⟨s₁, hs₁, rfl⟩ hz
    have hp₂_not_D₂ : γ hx₁₂ s₂ ∉ D₂ := by
      intro hz
      rw [mem_planarDrawingSet_iff] at hz
      rcases hz with ⟨u, hu⟩ | ⟨a, b, hab, hz⟩
      · exact hD.vertex_notMem_image_Ioo hx₁₂ u ⟨s₂, hs₂, hu.symm⟩
      · have hne : s(x₁, x₂) ≠ s(a, b) := Ne.symm (deleteEdges_adj.mp hab).2
        exact Set.disjoint_left.mp
          (hD.disjoint_image_Ioo_range_of_ne hx₁₂ (deleteEdges_le _ hab) hne)
          ⟨s₂, hs₂, rfl⟩ hz
    have hD₁'_open : IsOpen (Φ.symm '' D₁)ᶜ :=
      (isCompact_planarDrawingSet.image Φ.symm.continuous).isClosed.isOpen_compl
    have hD₂'_open : IsOpen (Φ.symm '' D₂)ᶜ :=
      (isCompact_planarDrawingSet.image Φ.symm.continuous).isClosed.isOpen_compl
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hD₁'_open w₁
      (fun ⟨z, hz, hzEq⟩ ↦ hp₁_not_D₁ ((Φ.symm.injective hzEq) ▸ hz))
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hD₂'_open w₂
      (fun ⟨z, hz, hzEq⟩ ↦ hp₂_not_D₂ ((Φ.symm.injective hzEq) ▸ hz))
    let ρ : ℝ := min (min r₁ r₂ / 2) (min (‖w₁ - w₂‖ / 3) (1 / 2))
    have hρ_pos : 0 < ρ :=
      lt_min (half_pos (lt_min hr₁_pos hr₂_pos))
        (lt_min (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw₁_ne_w₂)) (by norm_num))
          (by norm_num))
    have hball₁_in_f : Metric.ball w₁ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
        Φ.symm '' innerFaceSet f := by
      have hsub_compl : Metric.ball w₁ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
          (Φ.symm '' D_G)ᶜ := by
        intro y ⟨hyB, hyOut⟩ ⟨z, hzG, hzEq⟩
        rw [mem_planarDrawingSet_iff] at hzG
        rcases hzG with ⟨u, rfl⟩ | ⟨a, b, hab, hz_ab⟩
        · exact hr₁_sub (Metric.ball_subset_ball
            ((min_le_left _ _).trans ((half_le_self (lt_min hr₁_pos hr₂_pos).le).trans
              (min_le_left _ _))) hyB)
            ⟨ν u, mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩), hzEq⟩
        · by_cases heq : s(a, b) = s(x₀, x₁)
          · have hz_J : z ∈ J := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ChenYuPlanar.edge_range_subset_cycleCurve hab he₀₁_C hz_ab
              · exact ChenYuPlanar.edge_range_subset_cycleCurve hab.symm he₀₁_C
                  ((hD.range_symm hab) ▸ hz_ab)
            rw [← hΦS] at hz_J
            obtain ⟨w, hw, rfl⟩ := hz_J
            rw [Φ.symm_apply_apply] at hzEq
            exact hyOut (hzEq ▸ Metric.sphere_subset_closedBall hw)
          · exact hr₁_sub (Metric.ball_subset_ball
              ((min_le_left _ _).trans ((half_le_self (lt_min hr₁_pos hr₂_pos).le).trans
                (min_le_left _ _))) hyB)
              ⟨z, mem_planarDrawingSet_iff.mpr
                (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz_ab⟩), hzEq⟩
      obtain ⟨hne₁, hpre₁⟩ := isPreconnected_ball_inter_compl_closedBall
        (mem_sphere_zero_iff_norm.mp hw₁_sph) hρ_pos
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
      have hw₁_cl : w₁ ∈ closure (Φ.symm '' innerFaceSet f) := by
        rw [← Φ.symm.image_closure]; exact mem_image_of_mem Φ.symm hp₁_fr.1
      obtain ⟨y₀, hy₀_B, y₀', hy₀'_f, hy₀_eq⟩ :=
        _root_.mem_closure_iff.mp hw₁_cl (Metric.ball w₁ ρ) Metric.isOpen_ball
          (Metric.mem_ball_self hρ_pos)
      have hy₀_out : y₀ ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
        have hy₀'_out : y₀' ∈ TauCeti.jordanOutside J := hout hy₀'_f
        rw [TauCeti.jordanOutside_def, ← hΦCB, ← Set.image_compl_eq Φ.bijective] at hy₀'_out
        obtain ⟨u, hu, huEq⟩ := hy₀'_out
        have : u = y₀ := by rw [← hy₀_eq, ← huEq, Φ.symm_apply_apply]
        exact this ▸ hu
      have hsub_comp : Metric.ball w₁ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
          connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ :=
        hpre₁.subset_connectedComponentIn ⟨hy₀_B, hy₀_out⟩ hsub_compl
      intro y hy
      have hy_comp : y ∈ connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ := hsub_comp hy
      have hcomp_eq : Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ = innerFaceSet f := by
        obtain ⟨xf, hxf, -, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
        have hcomp_f : connectedComponentIn D_Gᶜ y₀' = innerFaceSet f := by
          rw [innerFaceSet_def, hfeq]; exact (connectedComponentIn_eq (hfeq ▸ hy₀'_f)).symm
        have hsym : Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ (Φ.symm y₀') =
            connectedComponentIn D_Gᶜ y₀' := by
          have hD' : (Φ.symm '' D_G)ᶜ = Φ.symm '' D_Gᶜ :=
            (Set.image_compl_eq Φ.symm.bijective).symm
          have hy₀'_c : Φ.symm y₀' ∈ (Φ.symm '' D_G)ᶜ := by
            rw [hD']; exact mem_image_of_mem Φ.symm (faceSet_subset_compl f.1 hy₀'_f)
          have himg := Φ.image_connectedComponentIn hy₀'_c
          rw [hD'] at himg ⊢
          rw [himg]
          have hpre : Φ '' (Φ.symm '' D_Gᶜ) = D_Gᶜ := by
            ext z; simp [Set.mem_image]
          rw [hpre, Φ.apply_symm_apply]
        rw [← hy₀_eq, hsym, hcomp_f]
      have hy_img : Φ y ∈ Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ :=
        mem_image_of_mem Φ hy_comp
      rw [hcomp_eq] at hy_img
      exact ⟨Φ y, hy_img, Φ.symm_apply_apply y⟩
    have hball₂_in_f : Metric.ball w₂ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
        Φ.symm '' innerFaceSet f := by
      have hsub_compl : Metric.ball w₂ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
          (Φ.symm '' D_G)ᶜ := by
        intro y ⟨hyB, hyOut⟩ ⟨z, hzG, hzEq⟩
        rw [mem_planarDrawingSet_iff] at hzG
        rcases hzG with ⟨u, rfl⟩ | ⟨a, b, hab, hz_ab⟩
        · exact hr₂_sub (Metric.ball_subset_ball
            ((min_le_left _ _).trans ((half_le_self (lt_min hr₁_pos hr₂_pos).le).trans
              (min_le_right _ _))) hyB)
            ⟨ν u, mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩), hzEq⟩
        · by_cases heq : s(a, b) = s(x₁, x₂)
          · have hz_J : z ∈ J := by
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ChenYuPlanar.edge_range_subset_cycleCurve hab he₁₂_C hz_ab
              · exact ChenYuPlanar.edge_range_subset_cycleCurve hab.symm he₁₂_C
                  ((hD.range_symm hab) ▸ hz_ab)
            rw [← hΦS] at hz_J
            obtain ⟨w, hw, rfl⟩ := hz_J
            rw [Φ.symm_apply_apply] at hzEq
            exact hyOut (hzEq ▸ Metric.sphere_subset_closedBall hw)
          · exact hr₂_sub (Metric.ball_subset_ball
              ((min_le_left _ _).trans ((half_le_self (lt_min hr₁_pos hr₂_pos).le).trans
                (min_le_right _ _))) hyB)
              ⟨z, mem_planarDrawingSet_iff.mpr
                (Or.inr ⟨a, b, deleteEdges_adj.mpr ⟨hab, heq⟩, hz_ab⟩), hzEq⟩
      obtain ⟨hne₂, hpre₂⟩ := isPreconnected_ball_inter_compl_closedBall
        (mem_sphere_zero_iff_norm.mp hw₂_sph) hρ_pos
        (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num))
      have hw₂_cl : w₂ ∈ closure (Φ.symm '' innerFaceSet f) := by
        rw [← Φ.symm.image_closure]; exact mem_image_of_mem Φ.symm hp₂_fr.1
      obtain ⟨y₀, hy₀_B, y₀', hy₀'_f, hy₀_eq⟩ :=
        _root_.mem_closure_iff.mp hw₂_cl (Metric.ball w₂ ρ) Metric.isOpen_ball
          (Metric.mem_ball_self hρ_pos)
      have hy₀_out : y₀ ∈ (Metric.closedBall (0 : ℂ) 1)ᶜ := by
        have hy₀'_out : y₀' ∈ TauCeti.jordanOutside J := hout hy₀'_f
        rw [TauCeti.jordanOutside_def, ← hΦCB, ← Set.image_compl_eq Φ.bijective] at hy₀'_out
        obtain ⟨u, hu, huEq⟩ := hy₀'_out
        have : u = y₀ := by rw [← hy₀_eq, ← huEq, Φ.symm_apply_apply]
        exact this ▸ hu
      have hsub_comp : Metric.ball w₂ ρ ∩ (Metric.closedBall (0 : ℂ) 1)ᶜ ⊆
          connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ :=
        hpre₂.subset_connectedComponentIn ⟨hy₀_B, hy₀_out⟩ hsub_compl
      intro y hy
      have hy_comp : y ∈ connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ := hsub_comp hy
      have hcomp_eq : Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ = innerFaceSet f := by
        obtain ⟨xf, hxf, -, hfeq⟩ := exists_faceSet_eq_connectedComponentIn f.1
        have hcomp_f : connectedComponentIn D_Gᶜ y₀' = innerFaceSet f := by
          rw [innerFaceSet_def, hfeq]; exact (connectedComponentIn_eq (hfeq ▸ hy₀'_f)).symm
        have hsym : Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ (Φ.symm y₀') =
            connectedComponentIn D_Gᶜ y₀' := by
          have hD' : (Φ.symm '' D_G)ᶜ = Φ.symm '' D_Gᶜ :=
            (Set.image_compl_eq Φ.symm.bijective).symm
          have hy₀'_c : Φ.symm y₀' ∈ (Φ.symm '' D_G)ᶜ := by
            rw [hD']; exact mem_image_of_mem Φ.symm (faceSet_subset_compl f.1 hy₀'_f)
          have himg := Φ.image_connectedComponentIn hy₀'_c
          rw [hD'] at himg ⊢
          rw [himg]
          have hpre : Φ '' (Φ.symm '' D_Gᶜ) = D_Gᶜ := by
            ext z; simp [Set.mem_image]
          rw [hpre, Φ.apply_symm_apply]
        rw [← hy₀_eq, hsym, hcomp_f]
      have hy_img : Φ y ∈ Φ '' connectedComponentIn (Φ.symm '' D_G)ᶜ y₀ :=
        mem_image_of_mem Φ hy_comp
      rw [hcomp_eq] at hy_img
      exact ⟨Φ y, hy_img, Φ.symm_apply_apply y⟩
    let V' := Φ.symm '' innerFaceSet f
    have hV'_open : IsOpen V' := Φ.symm.isOpenMap _ (isOpen_innerFaceSet f)
    have hV'_conn : IsConnected V' := hf_conn.image Φ.symm Φ.symm.continuous.continuousOn
    let q₁ : ℂ := ((1 + ρ / 2 : ℝ) : ℂ) * w₁
    let q₂ : ℂ := ((1 + ρ / 2 : ℝ) : ℂ) * w₂
    let ρ₁ : _root_.Path w₁ q₁ :=
      { toFun := fun t ↦ ((1 + (t : ℝ) * (ρ / 2) : ℝ) : ℂ) * w₁
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp [q₁] }
    let ρ₂ : _root_.Path q₂ w₂ :=
      { toFun := fun t ↦ ((1 + (1 - (t : ℝ)) * (ρ / 2) : ℝ) : ℂ) * w₂
        continuous_toFun := by fun_prop
        source' := by simp [q₂]
        target' := by simp }
    have hw₁_norm : ‖w₁‖ = 1 := mem_sphere_zero_iff_norm.mp hw₁_sph
    have hw₂_norm : ‖w₂‖ = 1 := mem_sphere_zero_iff_norm.mp hw₂_sph
    have hρ₁_inj : Injective ρ₁ := fun a b hEq ↦ by
      have h1 := congrArg norm hEq
      dsimp [ρ₁] at h1
      have ha_pos : 0 < 1 + (a : ℝ) * (ρ / 2) := by
        have := mul_nonneg a.2.1 (half_pos hρ_pos).le; linarith
      have hb_pos : 0 < 1 + (b : ℝ) * (ρ / 2) := by
        have := mul_nonneg b.2.1 (half_pos hρ_pos).le; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos, hw₁_norm, mul_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos, hw₁_norm, mul_one]
        at h1
      exact Subtype.ext (by nlinarith)
    have hρ₂_inj : Injective ρ₂ := fun a b hEq ↦ by
      have h1 := congrArg norm hEq
      dsimp [ρ₂] at h1
      have ha_pos : 0 < 1 + (1 - (a : ℝ)) * (ρ / 2) := by
        have := mul_nonneg (sub_nonneg.mpr a.2.2) (half_pos hρ_pos).le; linarith
      have hb_pos : 0 < 1 + (1 - (b : ℝ)) * (ρ / 2) := by
        have := mul_nonneg (sub_nonneg.mpr b.2.2) (half_pos hρ_pos).le; linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha_pos, hw₂_norm, mul_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos, hw₂_norm, mul_one]
        at h1
      exact Subtype.ext (by nlinarith)
    have hρ₁_V' : ρ₁ '' Ioc (0 : unitInterval) 1 ⊆ V' := by
      rintro _ ⟨t, ht, rfl⟩
      apply hball₁_in_f
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : ρ₁ t - w₁ = (((t : ℝ) * (ρ / 2) : ℝ) : ℂ) * w₁ := by
          dsimp [ρ₁]; push_cast; ring
        have ht0 : (0 : ℝ) < t := Subtype.mk_lt_mk.mp ht.1
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos ht0 (half_pos hρ_pos)), hw₁_norm, mul_one]
        nlinarith [t.2.2]
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        dsimp [ρ₁]
        have ht0 : (0 : ℝ) < t := Subtype.mk_lt_mk.mp ht.1
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by nlinarith), hw₁_norm, mul_one]
        nlinarith
    have hρ₂_V' : ρ₂ '' Ico (0 : unitInterval) 1 ⊆ V' := by
      rintro _ ⟨t, ht, rfl⟩
      apply hball₂_in_f
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm]
        have : ρ₂ t - w₂ = (((1 - (t : ℝ)) * (ρ / 2) : ℝ) : ℂ) * w₂ := by
          dsimp [ρ₂]; push_cast; ring
        have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (mul_pos (by linarith) (half_pos hρ_pos)), hw₂_norm, mul_one]
        nlinarith [t.2.1]
      · rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        dsimp [ρ₂]
        have ht1 : (t : ℝ) < 1 := Subtype.mk_lt_mk.mp ht.2
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by nlinarith), hw₂_norm, mul_one]
        nlinarith
    have hw₁_notV' : w₁ ∉ V' := fun ⟨z, hz, hzEq⟩ ↦
      disjoint_innerFaceSet_planarDrawingSet f |>.notMem_of_mem_left hz
        (hJ_sub_D (by
          have : z = γ hx₀₁ s₁ := Φ.symm.injective hzEq
          rw [this]
          exact ChenYuPlanar.edge_range_subset_cycleCurve hx₀₁ he₀₁_C (mem_range_self s₁)))
    have hw₂_notV' : w₂ ∉ V' := fun ⟨z, hz, hzEq⟩ ↦
      disjoint_innerFaceSet_planarDrawingSet f |>.notMem_of_mem_left hz
        (hJ_sub_D (by
          have : z = γ hx₁₂ s₂ := Φ.symm.injective hzEq
          rw [this]
          exact ChenYuPlanar.edge_range_subset_cycleCurve hx₁₂ he₁₂_C (mem_range_self s₂)))
    have hdisj_ρ : Disjoint (range ρ₁) (range ρ₂) := by
      refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ ↦ ?_
      have hzw₁ : ‖z - w₁‖ < ρ := by
        rw [← ht₁]
        have : ρ₁ t₁ - w₁ = (((t₁ : ℝ) * (ρ / 2) : ℝ) : ℂ) * w₁ := by
          dsimp [ρ₁]; push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg t₁.2.1 (half_pos hρ_pos).le), hw₁_norm, mul_one]
        nlinarith [t₁.2.2]
      have hzw₂ : ‖z - w₂‖ < ρ := by
        rw [← ht₂]
        have : ρ₂ t₂ - w₂ = (((1 - (t₂ : ℝ)) * (ρ / 2) : ℝ) : ℂ) * w₂ := by
          dsimp [ρ₂]; push_cast; ring
        rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (by linarith [t₂.2.2]) (half_pos hρ_pos).le),
          hw₂_norm, mul_one]
        nlinarith [t₂.2.1]
      have htri : ‖w₁ - w₂‖ ≤ ‖z - w₁‖ + ‖z - w₂‖ := by
        calc ‖w₁ - w₂‖ = ‖(z - w₂) - (z - w₁)‖ := by congr 1; ring
          _ ≤ ‖z - w₂‖ + ‖z - w₁‖ := norm_sub_le _ _
          _ = ‖z - w₁‖ + ‖z - w₂‖ := add_comm _ _
      have hρ_le : ρ ≤ ‖w₁ - w₂‖ / 3 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hq₁V' : q₁ ∈ V' := hρ₁_V' ⟨1, ⟨zero_lt_one, le_rfl⟩, ρ₁.target⟩
    have hq₂V' : q₂ ∈ V' := hρ₂_V' ⟨0, ⟨le_rfl, zero_lt_one⟩, ρ₂.source⟩
    have hq₁_ne_q₂ : q₁ ≠ q₂ := fun h ↦ by
      have hmem : q₁ ∈ range ρ₂ := by rw [h]; exact ρ₂.source_mem_range
      exact Set.disjoint_left.mp hdisj_ρ ρ₁.target_mem_range hmem
    obtain ⟨γ₀, hγ₀_inj, hγ₀_V'⟩ :=
      (hV'_open.isConnected_iff_isPathConnected.mp hV'_conn).exists_injective_path
        hq₁V' hq₂V' hq₁_ne_q₂
    let A₁ : Set unitInterval := {t : unitInterval | γ₀ t ∈ range ρ₁}
    have hA₁_cl : IsClosed A₁ := (isCompact_range ρ₁.continuous).isClosed.preimage γ₀.continuous
    have hA₁_ne : A₁.Nonempty :=
      ⟨0, by rw [Set.mem_ofPred_eq, γ₀.source]; exact ρ₁.target_mem_range⟩
    obtain ⟨t₁, ht₁A, ht₁_max⟩ := hA₁_cl.isCompact.exists_isMaxOn hA₁_ne continuousOn_id
    obtain ⟨u₁, hu₁⟩ := ht₁A
    have hu₁_pos : (0 : unitInterval) < u₁ :=
      lt_of_le_of_ne (show (0 : unitInterval) ≤ u₁ from u₁.2.1) fun h0 ↦
        hw₁_notV' (hγ₀_V' ⟨t₁, hu₁.symm.trans (h0 ▸ ρ₁.source)⟩)
    let A₂ : Set unitInterval := {t : unitInterval | t₁ ≤ t ∧ γ₀ t ∈ range ρ₂}
    have hA₂_cl : IsClosed A₂ :=
      isClosed_Ici.inter ((isCompact_range ρ₂.continuous).isClosed.preimage γ₀.continuous)
    have hA₂_ne : A₂.Nonempty :=
      ⟨1, show t₁ ≤ (1 : unitInterval) from t₁.2.2,
        by rw [γ₀.target]; exact ρ₂.source_mem_range⟩
    obtain ⟨t₂, ht₂A, ht₂_min⟩ := hA₂_cl.isCompact.exists_isMinOn hA₂_ne continuousOn_id
    obtain ⟨u₂, hu₂⟩ := ht₂A.2
    have ht₁₂ : t₁ < t₂ := lt_of_le_of_ne ht₂A.1 fun h ↦
      Set.disjoint_left.mp hdisj_ρ ⟨u₁, hu₁⟩ ⟨u₂, hu₂.trans (congrArg γ₀ h.symm)⟩
    have hu₂_lt1 : u₂ < (1 : unitInterval) :=
      lt_of_le_of_ne (show u₂ ≤ (1 : unitInterval) from u₂.2.2) fun h1 ↦
        hw₂_notV' (hγ₀_V' ⟨t₂, hu₂.symm.trans (h1 ▸ ρ₂.target)⟩)
    let α₁ : _root_.Path w₁ (γ₀ t₁) := (ρ₁.subpath 0 u₁).cast ρ₁.source.symm hu₁.symm
    let α₂ : _root_.Path (γ₀ t₁) (γ₀ t₂) := γ₀.subpath t₁ t₂
    let α₃ : _root_.Path (γ₀ t₂) w₂ := (ρ₂.subpath u₂ 1).cast hu₂.symm ρ₂.target.symm
    have hα₁_inj : Injective α₁ := (_root_.Path.injective_subpath_iff hρ₁_inj 0 u₁).mpr hu₁_pos.ne
    have hα₂_inj : Injective α₂ := (_root_.Path.injective_subpath_iff hγ₀_inj t₁ t₂).mpr ht₁₂.ne
    have hα₃_inj : Injective α₃ := (_root_.Path.injective_subpath_iff hρ₂_inj u₂ 1).mpr hu₂_lt1.ne
    have htrans_inj : ∀ {x y z : ℂ} {p : _root_.Path x y} {q : _root_.Path y z},
        Injective p → Injective q → range p ∩ range q ⊆ {y} → Injective (p.trans q) := by
      intro x y z p q hp hq hinter a b hab
      rw [_root_.Path.trans_apply, _root_.Path.trans_apply] at hab
      split_ifs at hab with ha hb hb
      · have heq := hp hab
        exact Subtype.ext (by have := congrArg Subtype.val heq; dsimp at this; linarith)
      · have hmem : p ⟨2 * (a : ℝ), by constructor <;> linarith [a.2.1]⟩ ∈ range p ∩ range q :=
          ⟨mem_range_self _, by rw [hab]; exact mem_range_self _⟩
        have heq_y : p ⟨2 * (a : ℝ), by constructor <;> linarith [a.2.1]⟩ = y := hinter hmem
        have ha_half : (a : ℝ) = 1 / 2 := by
          have := hp (heq_y.trans p.target.symm)
          have := congrArg Subtype.val this; dsimp at this; linarith
        have hb_half : (b : ℝ) = 1 / 2 := by
          have := hq (hab.symm.trans (heq_y.trans q.source.symm))
          have := congrArg Subtype.val this; dsimp at this; linarith
        exact Subtype.ext (ha_half.trans hb_half.symm)
      · have hmem : p ⟨2 * (b : ℝ), by constructor <;> linarith [b.2.1]⟩ ∈ range p ∩ range q :=
          ⟨mem_range_self _, by rw [← hab]; exact mem_range_self _⟩
        have heq_y : p ⟨2 * (b : ℝ), by constructor <;> linarith [b.2.1]⟩ = y := hinter hmem
        have hb_half : (b : ℝ) = 1 / 2 := by
          have := hp (heq_y.trans p.target.symm)
          have := congrArg Subtype.val this; dsimp at this; linarith
        have ha_half : (a : ℝ) = 1 / 2 := by
          have := hq (hab.trans (heq_y.trans q.source.symm))
          have := congrArg Subtype.val this; dsimp at this; linarith
        exact Subtype.ext (ha_half.trans hb_half.symm)
      · have heq := hq hab
        exact Subtype.ext (by have := congrArg Subtype.val heq; dsimp at this; linarith)
    have hmeet₁₂ : range α₁ ∩ range α₂ ⊆ {γ₀ t₁} := by
      rintro z ⟨hz₁, hz₂⟩
      have hzρ₁ : z ∈ range ρ₁ := by
        rw [_root_.Path.cast_coe, _root_.Path.range_subpath] at hz₁
        exact image_subset_range _ _ hz₁
      rw [_root_.Path.range_subpath, uIcc_of_le ht₁₂.le] at hz₂
      obtain ⟨t, htIcc, rfl⟩ := hz₂
      have ht_le : t ≤ t₁ := ht₁_max hzρ₁
      have ht_ge : t₁ ≤ t := htIcc.1
      rw [le_antisymm ht_le ht_ge]; rfl
    let α₁₂ := α₁.trans α₂
    have hα₁₂_inj : Injective α₁₂ := htrans_inj hα₁_inj hα₂_inj hmeet₁₂
    have hmeet₁₂₃ : range α₁₂ ∩ range α₃ ⊆ {γ₀ t₂} := by
      rintro z ⟨hz₁₂, hz₃⟩
      have hzρ₂ : z ∈ range ρ₂ := by
        rw [_root_.Path.cast_coe, _root_.Path.range_subpath] at hz₃
        exact image_subset_range _ _ hz₃
      rw [_root_.Path.trans_range] at hz₁₂
      rcases hz₁₂ with hz₁ | hz₂
      · have hzρ₁ : z ∈ range ρ₁ := by
          rw [_root_.Path.cast_coe, _root_.Path.range_subpath] at hz₁
          exact image_subset_range _ _ hz₁
        exact (Set.disjoint_left.mp hdisj_ρ hzρ₁ hzρ₂).elim
      · rw [_root_.Path.range_subpath, uIcc_of_le ht₁₂.le] at hz₂
        obtain ⟨t, htIcc, rfl⟩ := hz₂
        have ht_le : t ≤ t₂ := htIcc.2
        have ht_ge : t₂ ≤ t := ht₂_min ⟨htIcc.1, hzρ₂⟩
        rw [le_antisymm ht_le ht_ge]; rfl
    let α' : _root_.Path w₁ w₂ := α₁₂.trans α₃
    have hα'_inj : Injective α' := htrans_inj hα₁₂_inj hα₃_inj hmeet₁₂₃
    have hα'_V' : α' '' Ioo (0 : unitInterval) 1 ⊆ V' := by
      rintro _ ⟨s, hs, rfl⟩
      change (α₁₂.trans α₃) s ∈ V'
      rw [_root_.Path.trans_apply]
      split_ifs with hs₁'
      · rw [_root_.Path.trans_apply]
        split_ifs with hs₂'
        · refine hρ₁_V' ⟨Icc.convexComb 0 u₁
            ⟨2 * (2 * (s : ℝ)), ⟨by linarith [s.2.1], by linarith⟩⟩,
            ⟨?_, (Icc.convexComb 0 u₁ _).2.2⟩, rfl⟩
          change (0 : ℝ) < (1 - (2 * (2 * (s : ℝ)))) * (0 : ℝ) +
            (2 * (2 * (s : ℝ))) * (u₁ : ℝ)
          have hs0 : (0 : ℝ) < s := hs.1
          have hu10 : (0 : ℝ) < u₁ := hu₁_pos
          nlinarith
        · exact hγ₀_V' (mem_range_self _)
      · refine hρ₂_V' ⟨Icc.convexComb u₂ 1
          ⟨2 * (s : ℝ) - 1, ⟨by linarith, by linarith [s.2.2]⟩⟩,
          ⟨(Icc.convexComb u₂ 1 _).2.1, ?_⟩, rfl⟩
        change (1 - (2 * (s : ℝ) - 1)) * (u₂ : ℝ) + (2 * (s : ℝ) - 1) * (1 : ℝ) < 1
        have hs1'' : (s : ℝ) < 1 := hs.2
        have hu2' : (u₂ : ℝ) < 1 := hu₂_lt1
        nlinarith
    let α_f : _root_.Path (γ hx₀₁ s₁) (γ hx₁₂ s₂) :=
      (α'.map Φ.continuous).cast (Φ.apply_symm_apply (γ hx₀₁ s₁)).symm
        (Φ.apply_symm_apply (γ hx₁₂ s₂)).symm
    have hα_f_inj : Injective α_f :=
      _root_.Path.injective_map_of_injective hα'_inj Φ.continuous Φ.injective
    have hα_f_in_f : α_f '' Ioo (0 : unitInterval) 1 ⊆ innerFaceSet f := by
      rintro _ ⟨t, ht, rfl⟩
      have hmem : α' t ∈ V' := hα'_V' ⟨t, ht, rfl⟩
      obtain ⟨z, hz, hzEq⟩ := hmem
      have : Φ (α' t) = z := by rw [← hzEq, Φ.apply_symm_apply]
      exact this ▸ hz
    obtain ⟨R₁, R₂, hR₁, hR₂, hR₁_supp, hR₂_supp, hR_disjV, hR_covV, hR_covE, hR_disjE⟩ :=
      hC_simp.split_at_zero_k (k := 2) (by omega) (by omega)
    have hR₁_eq : R₁ = Walk.cons hx₀₁ (Walk.cons hx₁₂ .nil) := by
      have hlen₁ : R₁.length = 2 := by
        have := R₁.length_support
        rw [hR₁_supp, List.length_take_of_le (by omega)] at this
        omega
      have hsupp := hR₁_supp
      have htake : C.take 3 = [x₀, x₁, x₂] := by
        refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
        have hi3 : i < 3 := by simpa using hi₂
        interval_cases i <;> simp [x₀, x₁, x₂]
      rw [htake] at hsupp
      have hR₁_v : ∀ (a' b' : V) (p : G.Walk a' b'), p.support = [x₀, x₁, x₂] →
          ∃ (h1' : G.Adj x₀ x₁) (h2' : G.Adj x₁ x₂),
            a' = x₀ ∧ b' = x₂ ∧
            HEq p (Walk.cons h1' (Walk.cons h2' .nil)) := by
        intro a' b' p hp
        cases p with
        | nil => simp at hp
        | @cons _ w _ h1 q =>
          cases q with
          | nil => simp at hp
          | @cons _ u _ h2 q2 =>
            cases q2 with
            | cons _ _ => simp at hp
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq, and_true] at hp
              rcases hp with ⟨rfl, rfl, rfl⟩
              exact ⟨h1, h2, rfl, rfl, HEq.rfl⟩
      obtain ⟨h1', h2', _, _, hheq⟩ := hR₁_v _ _ R₁ hsupp
      exact eq_of_heq hheq
    let β₁ : _root_.Path (γ hx₀₁ s₁) (γ hx₁₂ s₂) :=
      ((γ hx₀₁).subpath s₁ 1).cast rfl (γ hx₀₁).target.symm |>.trans
        (((γ hx₁₂).subpath 0 s₂).cast (γ hx₁₂).source.symm rfl)
    let β₂ : _root_.Path (γ hx₀₁ s₁) (γ hx₁₂ s₂) :=
      (((γ hx₀₁).subpath s₁ 0).cast rfl (γ hx₀₁).source.symm).trans
        ((walkPath γ R₂).trans (((γ hx₁₂).subpath 1 s₂).cast (γ hx₁₂).target.symm rfl))
    have hs₁_lt1 : s₁ < 1 := hs₁.2
    have hs₁_gt0 : 0 < s₁ := hs₁.1
    have hs₂_gt0 : 0 < s₂ := hs₂.1
    have hs₂_lt1 : s₂ < 1 := hs₂.2
    have hβ₁_inj : Injective β₁ := by
      refine htrans_inj
        ((_root_.Path.injective_subpath_iff (hD.injective_arc hx₀₁) s₁ 1).mpr hs₁_lt1.ne)
        ((_root_.Path.injective_subpath_iff (hD.injective_arc hx₁₂) 0 s₂).mpr hs₂_gt0.ne) ?_
      rintro z ⟨hz1, hz2⟩
      rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
        show uIcc (s₁ : unitInterval) 1 = Icc s₁ 1 from uIcc_of_le s₁.2.2] at hz1
      rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
        show uIcc (0 : unitInterval) s₂ = Icc 0 s₂ from uIcc_of_le s₂.2.1] at hz2
      obtain ⟨t₁, ht₁, rfl⟩ := hz1
      obtain ⟨t₂, ht₂, hEq⟩ := hz2
      by_cases ht1_1 : t₁ = 1
      · simp [ht1_1, (γ hx₀₁).target]
      · by_cases ht2_0 : t₂ = 0
        · simp [ht2_0, (γ hx₁₂).source] at hEq; simp [hEq]
        · have ht₁' : t₁ ∈ Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_lt_of_le hs₁_gt0 ht₁.1, lt_of_le_of_ne ht₁.2 ht1_1⟩
          have ht₂' : t₂ ∈ Ioo (0 : unitInterval) 1 :=
            ⟨lt_of_le_of_ne ht₂.1 (Ne.symm ht2_0), lt_of_le_of_lt ht₂.2 hs₂_lt1⟩
          have hne : s(x₀, x₁) ≠ s(x₁, x₂) := fun h ↦ by
            rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact hu01_ne h1
            · exact hu02_ne h1
          exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo hx₀₁ hx₁₂ hne)
            ⟨t₁, ht₁', rfl⟩ ⟨t₂, ht₂', hEq⟩).elim
    have hR₂_not_e01 : s(x₀, x₁) ∉ R₂.edges := fun hmem ↦
      hR_disjE s(x₀, x₁) (by rw [hR₁_eq, Walk.edges_cons]; exact List.mem_cons_self) hmem
    have hR₂_not_e12 : s(x₁, x₂) ∉ R₂.edges := fun hmem ↦
      hR_disjE s(x₁, x₂) (by
        rw [hR₁_eq, Walk.edges_cons, Walk.edges_cons]
        exact List.mem_cons_of_mem _ List.mem_cons_self) hmem
    have hx₁_not_R₂ : x₁ ∉ R₂.support := fun hx₁ ↦ by
      have hx₁_mem : x₁ ∈ R₁.support := by
        rw [hR₁_eq, Walk.support_cons, Walk.support_cons]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      rcases hR_disjV x₁ hx₁_mem hx₁ with h | h
      · exact hu01_ne h.symm
      · exact hu12_ne h
    have hsub_R₂_meet : ∀ {u v : V} (huv : G.Adj u v) (_ : s(u, v) ∉ R₂.edges),
        Disjoint (γ huv '' Ioo (0 : unitInterval) 1) (range (walkPath γ R₂)) := by
      intro u v huv hne
      refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz2
      rcases hz2 with rfl | ⟨a, b, hab, heR₂, hz_ab⟩
      · exact hD.vertex_notMem_image_Ioo huv x₀ hz1
      · exact Set.disjoint_left.mp
          (hD.disjoint_image_Ioo_range_of_ne huv hab (fun heq ↦ hne (heq ▸ heR₂))) hz1 hz_ab
    have hβ₂_part1_inj : Injective
        ((walkPath γ R₂).trans
          (((γ hx₁₂).subpath 1 s₂).cast (γ hx₁₂).target.symm rfl)) := by
      refine htrans_inj (hD.injective_walkPath hR₂ hu02_ne)
        ((_root_.Path.injective_subpath_iff (hD.injective_arc hx₁₂) 1 s₂).mpr hs₂_lt1.ne') ?_
      rintro z ⟨hzR₂, hz2⟩
      rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
        show uIcc (1 : unitInterval) s₂ = Icc s₂ 1 from uIcc_of_ge s₂.2.2] at hz2
      obtain ⟨t, ht, rfl⟩ := hz2
      by_cases ht1 : t = 1
      · simp [ht1, (γ hx₁₂).target, C, x₂]
      · exact (Set.disjoint_right.mp (hsub_R₂_meet hx₁₂ hR₂_not_e12) hzR₂
          ⟨t, ⟨lt_of_lt_of_le hs₂_gt0 ht.1, lt_of_le_of_ne ht.2 ht1⟩, rfl⟩).elim
    have hβ₂_inj : Injective β₂ := by
      refine htrans_inj
        ((_root_.Path.injective_subpath_iff (hD.injective_arc hx₀₁) s₁ 0).mpr hs₁_gt0.ne')
        hβ₂_part1_inj ?_
      rintro z ⟨hz1, hzR⟩
      rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
        show uIcc (s₁ : unitInterval) 0 = Icc 0 s₁ from uIcc_of_ge s₁.2.1] at hz1
      obtain ⟨t, ht, rfl⟩ := hz1
      by_cases ht0 : t = 0
      · simp [ht0, (γ hx₀₁).source, x₀]
      · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
          ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hs₁_lt1⟩
        rw [_root_.Path.trans_range] at hzR
        rcases hzR with hzR₂ | hz2
        · exact (Set.disjoint_right.mp (hsub_R₂_meet hx₀₁ hR₂_not_e01) hzR₂
            ⟨t, ht_ioo, rfl⟩).elim
        · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
            show uIcc (1 : unitInterval) s₂ = Icc s₂ 1 from uIcc_of_ge s₂.2.2] at hz2
          obtain ⟨t', ht', hEq⟩ := hz2
          by_cases ht'1 : t' = 1
          · rw [ht'1, (γ hx₁₂).target] at hEq
            exact (hD.vertex_notMem_image_Ioo hx₀₁ x₂ ⟨t, ht_ioo, hEq.symm⟩).elim
          · have ht'_ioo : t' ∈ Ioo (0 : unitInterval) 1 :=
              ⟨lt_of_lt_of_le hs₂_gt0 ht'.1, lt_of_le_of_ne ht'.2 ht'1⟩
            have hne : s(x₀, x₁) ≠ s(x₁, x₂) := fun h ↦ by
              rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hu01_ne h1
              · exact hu02_ne h1
            exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo hx₀₁ hx₁₂ hne)
              ⟨t, ht_ioo, rfl⟩ ⟨t', ht'_ioo, hEq⟩).elim
    have hβ₁_sub_J : range β₁ ⊆ J := by
      dsimp [β₁]
      rw [_root_.Path.trans_range]
      refine union_subset ?_ ?_
      · rw [_root_.Path.cast_coe, _root_.Path.range_subpath]
        exact (image_subset_range _ _).trans
          (ChenYuPlanar.edge_range_subset_cycleCurve hx₀₁ he₀₁_C)
      · rw [_root_.Path.cast_coe, _root_.Path.range_subpath]
        exact (image_subset_range _ _).trans
          (ChenYuPlanar.edge_range_subset_cycleCurve hx₁₂ he₁₂_C)
    have hβ₂_sub_J : range β₂ ⊆ J := by
      dsimp [β₂]
      rw [_root_.Path.trans_range, _root_.Path.trans_range]
      refine union_subset ?_ (union_subset ?_ ?_)
      · rw [_root_.Path.cast_coe, _root_.Path.range_subpath]
        exact (image_subset_range _ _).trans
          (ChenYuPlanar.edge_range_subset_cycleCurve hx₀₁ he₀₁_C)
      · intro z hz
        rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz
        rcases hz with rfl | ⟨a, b, hab, heR₂, hzab⟩
        · exact hC_simp.vertex_mem_cycleCurve (List.getElem_mem _)
        · exact ChenYuPlanar.edge_range_subset_cycleCurve hab
            ((hR_covE s(a, b)).mpr (Or.inr heR₂)) hzab
      · rw [_root_.Path.cast_coe, _root_.Path.range_subpath]
        exact (image_subset_range _ _).trans
          (ChenYuPlanar.edge_range_subset_cycleCurve hx₁₂ he₁₂_C)
    have hJ_cov : range β₁ ∪ range β₂ = J := by
      refine Subset.antisymm (union_subset hβ₁_sub_J hβ₂_sub_J) fun z hz ↦ ?_
      rw [ChenYuPlanar.mem_cycleCurve_iff] at hz
      obtain ⟨a, b, hab, heC, hzab⟩ := hz
      rcases (hR_covE s(a, b)).mp heC with he1 | he2
      · rw [hR₁_eq] at he1
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
          or_false] at he1
        rcases he1 with heq | heq
        · have hz_arc : z ∈ range (γ hx₀₁) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzab
            · rwa [← hD.range_symm hx₀₁]
          obtain ⟨t, rfl⟩ := hz_arc
          by_cases hle : s₁ ≤ t
          · left
            dsimp [β₁]; rw [_root_.Path.trans_range]; left
            rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (s₁ : unitInterval) 1 = Icc s₁ 1 from uIcc_of_le s₁.2.2]
            exact ⟨t, ⟨hle, t.2.2⟩, rfl⟩
          · right
            dsimp [β₂]; rw [_root_.Path.trans_range]; left
            rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (s₁ : unitInterval) 0 = Icc 0 s₁ from uIcc_of_ge s₁.2.1]
            exact ⟨t, ⟨t.2.1, le_of_not_ge hle⟩, rfl⟩
        · have hz_arc : z ∈ range (γ hx₁₂) := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hzab
            · rwa [← hD.range_symm hx₁₂]
          obtain ⟨t, rfl⟩ := hz_arc
          by_cases hle : t ≤ s₂
          · left
            dsimp [β₁]; rw [_root_.Path.trans_range]; right
            rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (0 : unitInterval) s₂ = Icc 0 s₂ from uIcc_of_le s₂.2.1]
            exact ⟨t, ⟨t.2.1, hle⟩, rfl⟩
          · right
            dsimp [β₂]; rw [_root_.Path.trans_range, _root_.Path.trans_range]; right; right
            rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (1 : unitInterval) s₂ = Icc s₂ 1 from uIcc_of_ge s₂.2.2]
            exact ⟨t, ⟨le_of_not_ge hle, t.2.2⟩, rfl⟩
      · right
        dsimp [β₂]; rw [_root_.Path.trans_range, _root_.Path.trans_range]; right; left
        rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD]
        exact Or.inr ⟨a, b, hab, he2, hzab⟩
    have hβ₁₂_inter : range β₁ ∩ range β₂ = {γ hx₀₁ s₁, γ hx₁₂ s₂} := by
      refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
      · dsimp [β₁] at hz1; rw [_root_.Path.trans_range] at hz1
        dsimp [β₂] at hz2; rw [_root_.Path.trans_range, _root_.Path.trans_range] at hz2
        rcases hz1 with hz1 | hz1
        · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
            show uIcc (s₁ : unitInterval) 1 = Icc s₁ 1 from uIcc_of_le s₁.2.2] at hz1
          obtain ⟨t, ht, rfl⟩ := hz1
          rcases hz2 with hz2 | hz2 | hz2
          · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (s₁ : unitInterval) 0 = Icc 0 s₁ from uIcc_of_ge s₁.2.1] at hz2
            obtain ⟨t', ht', hEq⟩ := hz2
            have hteq : t = t' := (hD.injective_arc hx₀₁) hEq.symm
            have hts₁ : t = s₁ := le_antisymm (hteq ▸ ht'.2) ht.1
            exact Or.inl (by simp [hts₁])
          · by_cases ht1 : t = 1
            · rw [ht1, (γ hx₀₁).target] at hz2
              rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz2
              rcases hz2 with hEq | ⟨a, b, hab, heR₂, hzab⟩
              · exact (hu01_ne (hD.injective_vertex hEq).symm).elim
              · have hx₁_mem : x₁ = a ∨ x₁ = b := by
                  by_contra hnot; push Not at hnot
                  exact (hD.vertex_notMem_range hab hnot.1 hnot.2 hzab).elim
                rcases hx₁_mem with rfl | rfl
                · exact (hx₁_not_R₂ (R₂.fst_mem_support_of_mem_edges heR₂)).elim
                · exact (hx₁_not_R₂ (R₂.snd_mem_support_of_mem_edges heR₂)).elim
            · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
                ⟨lt_of_lt_of_le hs₁_gt0 ht.1, lt_of_le_of_ne ht.2 ht1⟩
              exact (Set.disjoint_right.mp (hsub_R₂_meet hx₀₁ hR₂_not_e01) hz2
                ⟨t, ht_ioo, rfl⟩).elim
          · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (1 : unitInterval) s₂ = Icc s₂ 1 from uIcc_of_ge s₂.2.2] at hz2
            obtain ⟨t', ht', hEq⟩ := hz2
            by_cases ht1 : t = 1
            · by_cases ht'1 : t' = 1
              · rw [ht1, (γ hx₀₁).target, ht'1, (γ hx₁₂).target] at hEq
                exact (hu12_ne (hD.injective_vertex hEq.symm)).elim
              · exact (hD.vertex_notMem_image_Ioo hx₁₂ x₁
                  ⟨t', ⟨lt_of_lt_of_le hs₂_gt0 ht'.1, lt_of_le_of_ne ht'.2 ht'1⟩,
                    by rw [hEq, ht1, (γ hx₀₁).target]⟩).elim
            · by_cases ht'1 : t' = 1
              · exact (hD.vertex_notMem_image_Ioo hx₀₁ x₂
                  ⟨t, ⟨lt_of_lt_of_le hs₁_gt0 ht.1, lt_of_le_of_ne ht.2 ht1⟩,
                    by rw [← hEq, ht'1, (γ hx₁₂).target]⟩).elim
              · have hne : s(x₀, x₁) ≠ s(x₁, x₂) := fun h ↦ by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hu01_ne h1
                  · exact hu02_ne h1
                exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo hx₀₁ hx₁₂ hne)
                  ⟨t, ⟨lt_of_lt_of_le hs₁_gt0 ht.1, lt_of_le_of_ne ht.2 ht1⟩, rfl⟩
                  ⟨t', ⟨lt_of_lt_of_le hs₂_gt0 ht'.1, lt_of_le_of_ne ht'.2 ht'1⟩, hEq⟩).elim
        · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
            show uIcc (0 : unitInterval) s₂ = Icc 0 s₂ from uIcc_of_le s₂.2.1] at hz1
          obtain ⟨t, ht, rfl⟩ := hz1
          rcases hz2 with hz2 | hz2 | hz2
          · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (s₁ : unitInterval) 0 = Icc 0 s₁ from uIcc_of_ge s₁.2.1] at hz2
            obtain ⟨t', ht', hEq⟩ := hz2
            by_cases ht0 : t = 0
            · by_cases ht'0 : t' = 0
              · rw [ht0, (γ hx₁₂).source, ht'0, (γ hx₀₁).source] at hEq
                exact (hu01_ne (hD.injective_vertex hEq)).elim
              · exact (hD.vertex_notMem_image_Ioo hx₀₁ x₁
                  ⟨t', ⟨lt_of_le_of_ne ht'.1 (Ne.symm ht'0), lt_of_le_of_lt ht'.2 hs₁_lt1⟩,
                    by rw [hEq, ht0, (γ hx₁₂).source]⟩).elim
            · by_cases ht'0 : t' = 0
              · exact (hD.vertex_notMem_image_Ioo hx₁₂ x₀
                  ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hs₂_lt1⟩,
                    by rw [← hEq, ht'0, (γ hx₀₁).source]⟩).elim
              · have hne : s(x₀, x₁) ≠ s(x₁, x₂) := fun h ↦ by
                  rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
                  · exact hu01_ne h1
                  · exact hu02_ne h1
                exact (Set.disjoint_left.mp (hD.disjoint_image_Ioo hx₀₁ hx₁₂ hne)
                  ⟨t', ⟨lt_of_le_of_ne ht'.1 (Ne.symm ht'0), lt_of_le_of_lt ht'.2 hs₁_lt1⟩, rfl⟩
                  ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hs₂_lt1⟩,
                    hEq.symm⟩).elim
          · by_cases ht0 : t = 0
            · rw [ht0, (γ hx₁₂).source] at hz2
              rw [ChenYuPlanar.mem_range_walkPath_iff_edges hD] at hz2
              rcases hz2 with hEq | ⟨a, b, hab, heR₂, hzab⟩
              · exact (hu01_ne (hD.injective_vertex hEq).symm).elim
              · have hx₁_mem : x₁ = a ∨ x₁ = b := by
                  by_contra hnot; push Not at hnot
                  exact (hD.vertex_notMem_range hab hnot.1 hnot.2 hzab).elim
                rcases hx₁_mem with rfl | rfl
                · exact (hx₁_not_R₂ (R₂.fst_mem_support_of_mem_edges heR₂)).elim
                · exact (hx₁_not_R₂ (R₂.snd_mem_support_of_mem_edges heR₂)).elim
            · have ht_ioo : t ∈ Ioo (0 : unitInterval) 1 :=
                ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_lt ht.2 hs₂_lt1⟩
              exact (Set.disjoint_right.mp (hsub_R₂_meet hx₁₂ hR₂_not_e12) hz2
                ⟨t, ht_ioo, rfl⟩).elim
          · rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
              show uIcc (1 : unitInterval) s₂ = Icc s₂ 1 from uIcc_of_ge s₂.2.2] at hz2
            obtain ⟨t', ht', hEq⟩ := hz2
            have hteq : t = t' := (hD.injective_arc hx₁₂) hEq.symm
            have hts₂ : t = s₂ := le_antisymm ht.2 (hteq ▸ ht'.1)
            exact Or.inr (by simp [hts₂])
      · rintro _ (rfl | rfl)
        · exact ⟨β₁.source_mem_range, β₂.source_mem_range⟩
        · exact ⟨β₁.target_mem_range, β₂.target_mem_range⟩
    have hβ₁_inter_α : range β₁ ∩ range α_f = {γ hx₀₁ s₁, γ hx₁₂ s₂} := by
      refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
      · by_cases hzJ : z = γ hx₀₁ s₁
        · exact Or.inl hzJ
        · by_cases hzJ' : z = γ hx₁₂ s₂
          · exact Or.inr hzJ'
          · have hz_ioo : z ∈ α_f '' Ioo (0 : unitInterval) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_f_inj]
              exact ⟨hz2, fun hm ↦ hm.elim hzJ hzJ'⟩
            exact (Set.disjoint_left.mp hf_disj_J (hα_f_in_f hz_ioo) (hβ₁_sub_J hz1)).elim
      · rintro _ (rfl | rfl)
        · exact ⟨β₁.source_mem_range, α_f.source_mem_range⟩
        · exact ⟨β₁.target_mem_range, α_f.target_mem_range⟩
    have hβ₂_inter_α : range β₂ ∩ range α_f = {γ hx₀₁ s₁, γ hx₁₂ s₂} := by
      refine Subset.antisymm (fun z ⟨hz1, hz2⟩ ↦ ?_) ?_
      · by_cases hzJ : z = γ hx₀₁ s₁
        · exact Or.inl hzJ
        · by_cases hzJ' : z = γ hx₁₂ s₂
          · exact Or.inr hzJ'
          · have hz_ioo : z ∈ α_f '' Ioo (0 : unitInterval) 1 := by
              rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_f_inj]
              exact ⟨hz2, fun hm ↦ hm.elim hzJ hzJ'⟩
            exact (Set.disjoint_left.mp hf_disj_J (hα_f_in_f hz_ioo) (hβ₂_sub_J hz1)).elim
      · rintro _ (rfl | rfl)
        · exact ⟨β₂.source_mem_range, α_f.source_mem_range⟩
        · exact ⟨β₂.target_mem_range, α_f.target_mem_range⟩
    have hTheta : TauCeti.IsThetaTriad β₁ β₂ α_f :=
      TauCeti.isThetaTriad_iff.mpr
        ⟨hβ₁_inj, hβ₂_inj, hα_f_inj, hβ₁₂_inter, hβ₂_inter_α, hβ₁_inter_α⟩
    have h_no_vertex_inside : ∀ {C' : Set ℂ}, TauCeti.IsJordanCurve C' →
        C' ⊆ planarDrawingSet G ν γ ∪ innerFaceSet f → ∀ u : V,
        ν u ∉ TauCeti.jordanInside C' := by
      intro C' hJC' hC'_sub u hu_in
      obtain ⟨z, hz_in, hz_out⟩ := _root_.mem_closure_iff.mp
        (hO.vertex_mem_closure_outerFace u) (TauCeti.jordanInside C')
        hJC'.isOpen_jordanInside hu_in
      have hout_conn : IsPreconnected (outerFace G ν γ) := by
        rw [outerFace_def]
        exact (TauCeti.isConnected_compl_filledHull
          (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
          isCompact_planarDrawingSet.isBounded).isPreconnected
      have hout_disj : Disjoint (outerFace G ν γ) C' := by
        refine Set.disjoint_left.mpr fun w hw hwC ↦ ?_
        rcases hC'_sub hwC with hwD | hwf
        · exact (mem_outerFace_iff.mp hw) (TauCeti.subset_filledHull hwD)
        · exact (mem_outerFace_iff.mp hw) (innerFaceSet_subset_filledHull_sdiff f hwf).1
      have hout_sub_in : outerFace G ν γ ⊆ TauCeti.filledHull C' :=
        hout_conn.subset_filledHull hout_disj
          ⟨z, hz_out, (TauCeti.mem_jordanInside_iff.mp hz_in).1⟩
      have hbdd : IsBounded (outerFace G ν γ) :=
        (TauCeti.isBounded_filledHull.mpr hJC'.isCompact.isBounded).subset hout_sub_in
      obtain ⟨R, hR⟩ :=
        (isCompact_planarDrawingSet (G := G) (ν := ν) (γ := γ)).isBounded.subset_closedBall 0
      obtain ⟨R', hR'⟩ := hbdd.subset_closedBall 0
      have hR0 : 0 ≤ R := (norm_nonneg (ν u)).trans
        (mem_closedBall_zero_iff.mp (hR (mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩))))
      have hpos_m : 0 < max R R' + 1 := by linarith [le_max_left R R']
      have hbig : ((max R R' + 1 : ℝ) : ℂ) ∈ outerFace G ν γ := by
        rw [mem_outerFace_iff]
        intro hmem
        have hsub_fh : TauCeti.filledHull (planarDrawingSet G ν γ) ⊆
            Metric.closedBall (0 : ℂ) (max R R') :=
          (TauCeti.filledHull_subset_closedConvexHull
            ⟨ν u, mem_planarDrawingSet_iff.mpr (Or.inl ⟨u, rfl⟩)⟩).trans
            (closedConvexHull_min
              (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R R')))
              (convex_closedBall (0 : ℂ) _) Metric.isClosed_closedBall)
        have hle := mem_closedBall_zero_iff.mp (hsub_fh hmem)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_m] at hle
        linarith [le_max_left R R']
      have hle' := mem_closedBall_zero_iff.mp (hR' hbig)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos_m] at hle'
      linarith [le_max_right R R']
    have hα_f_sub_uf : range α_f ⊆ planarDrawingSet G ν γ ∪ innerFaceSet f := by
      intro z hz
      by_cases h0 : z = γ hx₀₁ s₁
      · exact Or.inl (h0 ▸ hJ_sub_D
          (ChenYuPlanar.edge_range_subset_cycleCurve hx₀₁ he₀₁_C (mem_range_self s₁)))
      · by_cases h1 : z = γ hx₁₂ s₂
        · exact Or.inl (h1 ▸ hJ_sub_D
            (ChenYuPlanar.edge_range_subset_cycleCurve hx₁₂ he₁₂_C (mem_range_self s₂)))
        · right; apply hα_f_in_f
          rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hα_f_inj]
          exact ⟨hz, fun hm ↦ hm.elim h0 h1⟩
    rcases hTheta.crosscut_trichotomy with hc₂ | hc₃ | hc₁
    · have hx₀_mem : ν x₀ ∈ β₂ '' Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hβ₂_inj]
        refine ⟨?_, ?_⟩
        · dsimp [β₂]; rw [_root_.Path.trans_range]; left
          rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
            show uIcc (s₁ : unitInterval) 0 = Icc 0 s₁ from uIcc_of_ge s₁.2.1]
          exact ⟨0, ⟨le_rfl, s₁.2.1⟩, (γ hx₀₁).source⟩
        · rintro (hEq | hEq)
          · exact hD.vertex_notMem_image_Ioo hx₀₁ x₀ ⟨s₁, hs₁, hEq.symm⟩
          · exact hD.vertex_notMem_image_Ioo hx₁₂ x₀ ⟨s₂, hs₂, hEq.symm⟩
      exact h_no_vertex_inside hTheta.isJordanCurve_union_right
        (union_subset (hβ₁_sub_J.trans hJ_sub_D |>.trans subset_union_left) hα_f_sub_uf)
        x₀ (TauCeti.jordanInside_def _ ▸ hc₂ hx₀_mem)
    · rw [hJ_cov, ← TauCeti.jordanInside_def] at hc₃
      have hmid : α_f ⟨1 / 2, by norm_num, by norm_num⟩ ∈ innerFaceSet f :=
        hα_f_in_f ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
      have hmid_in : α_f ⟨1 / 2, by norm_num, by norm_num⟩ ∈ TauCeti.jordanInside J :=
        hc₃ ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨Subtype.mk_lt_mk.mpr (by norm_num), Subtype.mk_lt_mk.mpr (by norm_num)⟩, rfl⟩
      exact Set.disjoint_left.mp
        (TauCeti.disjoint_jordanInside_jordanOutside J) hmid_in (hout hmid)
    · have hx₁_mem : ν x₁ ∈ β₁ '' Ioo (0 : unitInterval) 1 := by
        rw [← _root_.Path.range_sdiff_endpoints_eq_image_Ioo hβ₁_inj]
        refine ⟨?_, ?_⟩
        · dsimp [β₁]; rw [_root_.Path.trans_range]; left
          rw [_root_.Path.cast_coe, _root_.Path.range_subpath,
            show uIcc (s₁ : unitInterval) 1 = Icc s₁ 1 from uIcc_of_le s₁.2.2]
          exact ⟨1, ⟨s₁.2.2, le_rfl⟩, (γ hx₀₁).target⟩
        · rintro (hEq | hEq)
          · exact hD.vertex_notMem_image_Ioo hx₀₁ x₁ ⟨s₁, hs₁, hEq.symm⟩
          · exact hD.vertex_notMem_image_Ioo hx₁₂ x₁ ⟨s₂, hs₂, hEq.symm⟩
      exact h_no_vertex_inside hTheta.isJordanCurve_union_mid
        (union_subset (hβ₂_sub_J.trans hJ_sub_D |>.trans subset_union_left) hα_f_sub_uf)
        x₁ (TauCeti.jordanInside_def _ ▸ hc₁ hx₁_mem)


end InnerFaceCycleInside

end Papers.arxiv_2310_00557
