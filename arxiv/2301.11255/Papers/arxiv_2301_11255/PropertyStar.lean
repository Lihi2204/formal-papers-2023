module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_11255.Defs

import Papers.arxiv_2301_11255.PeriodicDecomp
import Papers.arxiv_2301_11255.PolynomialWeyl
import Papers.arxiv_2301_11255.WeylAction

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Property $(\star)$ and Piecewise $(d - 1)$-Periodicity

Formalizes Section 5 (Theorem 1.6) of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
*Periodicity of joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis
2024:13) under standard Lean axioms.

## Main declarations

- **Theorem 1.6**: `property_star_implies_piecewise_periodic` — every
  joint co-tile for a $(d - 1)$-tuple of finite tiles in $\mathbb{Z}^d$ ($d \ge 2$) with
  property $(\star)$ is piecewise $(d - 1)$-periodic.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- Section 1 (Theorem 1.6, `main.tex:313-316`);
- Section 5 (proof of Theorem 1.6, `main.tex:1019-1065`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Property `(⋆)` implies piecewise `(d - 1)`-periodicity -/

section PropertyStarPiecewise

private theorem rank_addSubgroupOf_eq_rank_inf {G : Type*} [AddCommGroup G]
    (H Γ : AddSubgroup G) :
    Module.rank ℤ (H.addSubgroupOf Γ) = Module.rank ℤ (H ⊓ Γ : AddSubgroup G) :=
  ({ toFun := fun x ↦ ⟨x.1.1, x.2, x.1.2⟩, invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2.1⟩,
     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (H.addSubgroupOf Γ).toIntSubmodule ≃ₗ[ℤ] (H ⊓ Γ : AddSubgroup G).toIntSubmodule).rank_eq

private theorem rank_map_subtype_eq {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} (K : AddSubgroup Γ) :
    Module.rank ℤ (K.map Γ.subtype) = Module.rank ℤ K := by
  let f : K.toIntSubmodule →ₗ[ℤ] (K.map Γ.subtype).toIntSubmodule :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hf : Function.Bijective f :=
    ⟨fun x y h ↦ Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val h)),
     fun ⟨_, ⟨x, hx, rfl⟩⟩ ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  exact (LinearEquiv.ofBijective f hf).rank_eq.symm

private def realCastHom (d : ℕ) : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℝ) where
  toFun v i := (v i : ℝ)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp

private def spanOfTuple {d m : ℕ} (v : Fin m → Fin d → ℤ) : Submodule ℝ (Fin d → ℝ) :=
  Submodule.span ℝ (Set.range fun t : Fin m ↦ realCastHom d (v t))

private def latticeInSubspace {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) :
    AddSubgroup (Fin d → ℤ) where
  carrier := {x : Fin d → ℤ | realCastHom d x ∈ V}
  zero_mem' := by change realCastHom d 0 ∈ V; rw [map_zero]; exact V.zero_mem
  add_mem' ha hb := by change realCastHom d (_ + _) ∈ V; rw [map_add]; exact V.add_mem ha hb
  neg_mem' ha := by change realCastHom d (-_) ∈ V; rw [map_neg]; exact V.neg_mem ha

private theorem rank_latticeInSubspace_le {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) :
    Module.rank ℤ (latticeInSubspace V) ≤ (Module.finrank ℝ V : Cardinal) := by
  rw [Module.rank_def]; refine ciSup_le' ?_; rintro ⟨s, hs⟩
  have hli_int : LinearIndependent ℤ (fun x : s ↦ x.1.1) := by
    have hs' : LinearIndependent ℤ (Subtype.val : s → latticeInSubspace V) := hs
    rw [linearIndependent_iff'] at hs' ⊢
    exact fun t c hc i hi ↦ hs' t c (Subtype.ext (by simpa using hc)) i hi
  have hli_r := (linearIndependent_int_iff_real (fun x : s ↦ x.1.1)).mp hli_int
  have hli_V : LinearIndependent ℝ (fun x : s ↦ (⟨realCastHom d x.1.1, x.1.2⟩ : V)) := by
    rw [linearIndependent_iff'] at hli_r ⊢; intro t c hc i hi
    have hsub := congrArg V.subtype hc; rw [map_sum, map_zero] at hsub
    exact hli_r t c ((Finset.sum_congr rfl fun _ _ ↦ rfl).trans hsub) i hi
  simpa [Module.finrank_eq_rank ℝ V] using hli_V.cardinal_le_rank

private theorem realSpan_eq_of_le_latticeInSubspace_rank_eq {d : ℕ}
    {V : Submodule ℝ (Fin d → ℝ)} {L : AddSubgroup (Fin d → ℤ)}
    (hLV : L ≤ latticeInSubspace V)
    (hrank : (Module.finrank ℝ V : Cardinal) ≤ Module.rank ℤ L) :
    Submodule.span ℝ (realCastHom d '' (L : Set (Fin d → ℤ))) = V := by
  have hsub : Submodule.span ℝ (realCastHom d '' (L : Set (Fin d → ℤ))) ≤ V := by
    rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩; exact hLV hx
  refine Submodule.eq_of_le_of_finrank_eq hsub (le_antisymm (Submodule.finrank_mono hsub) ?_)
  let W := Submodule.span ℝ (realCastHom d '' (L : Set (Fin d → ℤ)))
  have hLW : L ≤ latticeInSubspace W := fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
  exact Nat.cast_le.mp <| hrank.trans <| (Submodule.rank_mono
    (show L.toIntSubmodule ≤ (latticeInSubspace W).toIntSubmodule from hLW)).trans
    (rank_latticeInSubspace_le W)

private theorem finiteIndex_sup_of_realSpan_eq_top {d : ℕ} {L₁ L₂ : AddSubgroup (Fin d → ℤ)}
    (hspan : Submodule.span ℝ (realCastHom d '' (L₁ : Set (Fin d → ℤ))) ⊔
      Submodule.span ℝ (realCastHom d '' (L₂ : Set (Fin d → ℤ))) = ⊤) :
    (L₁ ⊔ L₂ : AddSubgroup (Fin d → ℤ)).FiniteIndex := by
  rw [finiteIndex_iff_le_rank]
  let S : Set (Fin d → ℝ) :=
    realCastHom d '' ((L₁ ⊔ L₂ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))
  have hspan_sup : Submodule.span ℝ S = ⊤ := eq_top_iff.mpr <| hspan ▸ sup_le
    (Submodule.span_mono (Set.image_mono fun _ hx ↦ AddSubgroup.mem_sup_left hx))
    (Submodule.span_mono (Set.image_mono fun _ hx ↦ AddSubgroup.mem_sup_right hx))
  obtain ⟨I, hI_sub, hI_span_eq, hI_li⟩ := exists_linearIndependent ℝ S
  have hcard : #I = (d : Cardinal) := by
    have h2 : Module.rank ℝ (Submodule.span ℝ (Set.range ((↑) : I → Fin d → ℝ))) =
        (d : Cardinal) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hI_span_eq.trans hspan_sup, rank_top,
        ← Module.finrank_eq_rank, Module.finrank_fin_fun]
    simpa [h2] using (Module.Basis.span hI_li).mk_eq_rank
  have hchoose : ∀ x : I, ∃ y : (L₁ ⊔ L₂ : AddSubgroup (Fin d → ℤ)), realCastHom d y.1 = x.1 :=
    fun x ↦ let ⟨y, hy, hyx⟩ := hI_sub x.2; ⟨⟨y, hy⟩, hyx⟩
  let g : I → (L₁ ⊔ L₂ : AddSubgroup (Fin d → ℤ)) := fun x ↦ (hchoose x).choose
  have hli_int : LinearIndependent ℤ g := linearIndependent_iff'.mpr fun s c hc i hi ↦ by
    have hc_val : ∑ j ∈ s, c j • (g j).1 = 0 := by simpa using congrArg Subtype.val hc
    have hmap := congrArg (realCastHom d) hc_val; rw [map_sum, map_zero] at hmap
    have hc_real : ∑ j ∈ s, (c j : ℝ) • (j : Fin d → ℝ) = 0 :=
      (Finset.sum_congr rfl fun j _ ↦ by
        rw [map_zsmul, (hchoose j).choose_spec, ← Int.cast_smul_eq_zsmul ℝ]).trans hmap
    exact Int.cast_eq_zero.mp
      ((linearIndependent_iff'.mp hI_li) s (fun j ↦ (c j : ℝ)) hc_real i hi)
  exact hcard ▸ hli_int.cardinal_le_rank

private theorem isKPeriodicOnCoset_one_sub_iff {k : ℕ} {G : Type*} [AddCommGroup G]
    {Γ : AddSubgroup G} {u : G} {f : G → ℝ} :
    IsKPeriodicOnCoset k Γ u (fun w ↦ 1 - f w) ↔ IsKPeriodicOnCoset k Γ u f := by
  simp only [isKPeriodicOnCoset_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun _ ↦ imp_congr_right fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private theorem isAnyPolyMapRel_modOne_neg {G : Type*} [AddCommGroup G] {Γ₀ : AddSubgroup G}
    {f : G → ℝ} (h : IsAnyPolyMapRel Γ₀ (fun x ↦ ((1 - f x : ℝ) : UnitAddCircle))) :
    IsAnyPolyMapRel Γ₀ (fun x ↦ (f x : UnitAddCircle)) := by
  obtain ⟨r, hr⟩ := isAnyPolyMapRel_iff.mp h
  refine isAnyPolyMapRel_iff.mpr ⟨r, ?_⟩
  have heq : (fun x ↦ (f x : UnitAddCircle)) = -(fun x ↦ ((1 - f x : ℝ) : UnitAddCircle)) := by
    ext x; simp only [Pi.neg_apply, ← QuotientAddGroup.mk_neg]
    exact QuotientAddGroup.eq.mpr <| AddSubgroup.mem_zmultiples_iff.mpr
      ⟨-1, by rw [neg_one_zsmul]; ring⟩
  rw [heq]; exact hr.neg

private theorem isAnyPolyMapRel_modOne_sum {ι G : Type*} [AddCommGroup G] (s : Finset ι)
    {Γ : ι → AddSubgroup G} (hΓ_fin : ∀ i ∈ s, (Γ i).FiniteIndex) {f : ι → G → ℝ}
    (hf : ∀ i ∈ s, IsAnyPolyMapRel (Γ i) (fun x ↦ (f i x : UnitAddCircle))) :
    ∃ Γ₀ : AddSubgroup G, Γ₀.FiniteIndex ∧
      IsAnyPolyMapRel Γ₀ (fun x ↦ ((∑ i ∈ s, f i x : ℝ) : UnitAddCircle)) := by
  classical
  let Γ₀ : AddSubgroup G := ⨅ i : s, Γ i.1
  have hΓ₀_fin : Γ₀.FiniteIndex := AddSubgroup.finiteIndex_iInf fun i ↦ hΓ_fin i.1 i.2
  have hdeg : ∀ i : s, ∃ r : ℕ, IsPolyMapRel Γ₀ r (fun x ↦ (f i.1 x : UnitAddCircle)) := fun i ↦
    let ⟨r, hr⟩ := isAnyPolyMapRel_iff.mp (hf i.1 i.2)
    ⟨r, hr.anti_subgroup (iInf_le (fun j : s ↦ Γ j.1) i)⟩
  refine ⟨Γ₀, hΓ₀_fin, isAnyPolyMapRel_iff.mpr ⟨Finset.univ.sup fun i : s ↦ (hdeg i).choose, ?_⟩⟩
  have heq : (fun x ↦ ((∑ i ∈ s, f i x : ℝ) : UnitAddCircle)) =
      ∑ i ∈ s.attach, fun x ↦ (f i.1 x : UnitAddCircle) := by
    ext x; rw [Finset.sum_apply, ← Finset.sum_attach s (fun i ↦ f i x)]
    exact map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (fun i : s ↦ f i.1 x) s.attach
  rw [heq]
  exact isPolyMapRel_sum s.attach fun i _ ↦
    (hdeg i).choose_spec.mono_deg (Finset.le_sup (f := fun j : s ↦ (hdeg j).choose)
      (Finset.mem_univ i))

private theorem exists_sum_nonneg_kPeriodic_finset_sum {k : ℕ} {G ι : Type*} [AddCommGroup G]
    (s : Finset ι) {f : ι → G → ℝ}
    (hf : ∀ i ∈ s, ∃ (m : ℕ) (gs : Fin m → G → ℝ),
      (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc k (gs j)) ∧ f i = ∑ j, gs j) :
    ∃ (m : ℕ) (gs : Fin m → G → ℝ),
      (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc k (gs j)) ∧ (∑ i ∈ s, f i) = ∑ j, gs j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨m₁, g₁, h1n, h1p, h1e⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨m₂, g₂, h2n, h2p, h2e⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨m₁ + m₂, Fin.append g₁ g₂,
      fun j x ↦ Fin.addCases (fun i ↦ by simpa using h1n i x) (fun i ↦ by simpa using h2n i x) j,
      fun j ↦ Fin.addCases (fun i ↦ by simpa using h1p i) (fun i ↦ by simpa using h2p i) j, ?_⟩
    rw [Finset.sum_insert ha, h1e, h2e, Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp

private theorem good_step_from_one_sub {d : ℕ} {h : (Fin d → ℤ) → ℝ}
    (h01 : ∀ x, 0 ≤ h x ∧ h x ≤ 1) {Γ₀ : AddSubgroup (Fin d → ℤ)} (hΓ₀_fi : Γ₀.FiniteIndex)
    (hpoly : IsAnyPolyMapRel Γ₀ (fun x ↦ ((1 - h x : ℝ) : UnitAddCircle)))
    (hsum : ∃ (m : ℕ) (gs : Fin m → (Fin d → ℤ) → ℝ),
      (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc (d - 1) (gs j)) ∧
      (fun x ↦ 1 - h x) = ∑ j, gs j) :
    (∃ Γ₁ : AddSubgroup (Fin d → ℤ), Γ₁.FiniteIndex ∧
      IsAnyPolyMapRel Γ₁ (fun x ↦ (h x : UnitAddCircle))) ∧
    (∃ (m : ℕ) (gs : Fin m → (Fin d → ℤ) → ℝ),
      (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc (d - 1) (gs j)) ∧ h = ∑ j, gs j) := by
  obtain ⟨Γ, hΓ_fi, hΓ_coset⟩ := weyl_in_action (d := d) (g := fun x ↦ 1 - h x)
    (fun x ↦ ⟨by linarith [(h01 x).2], by linarith [(h01 x).1]⟩) ⟨Γ₀, hΓ₀_fi, hpoly⟩ hsum
  exact ⟨⟨Γ₀, hΓ₀_fi, isAnyPolyMapRel_modOne_neg hpoly⟩,
    exists_sum_nonneg_kPeriodic_of_isKPeriodicOnCoset hΓ_fi (fun x ↦ (h01 x).1)
      (fun a ↦ isKPeriodicOnCoset_one_sub_iff.mp (hΓ_coset a))⟩

private theorem property_star_last_level_props {m q : ℕ} (hq : q ≠ 0)
    {F : Fin (m + 1) → Finset (Fin (m + 2) → ℤ)} (hstar : HasPropertyStar (d := m + 2) F)
    (φL : (Fin (m + 1) → Fin (m + 2) → ℤ) → (Fin (m + 2) → ℤ) → ℝ)
    (hφ_nonneg : ∀ v w, 0 ≤ φL v w)
    (hφ_sum_int : ∀ x : Fin (m + 2) → ℤ,
      ∃ c : ℤ, (∑ v ∈ tupleFinset F ⟨m, Nat.lt_succ_self m⟩, φL v x) = c)
    (hφ_stab : ∀ v ∈ tupleFinset F ⟨m, Nat.lt_succ_self m⟩,
      AddSubgroup.closure (Set.range fun t : Fin (m + 1) ↦ (q : ℤ) • v t) ≤
        funcStabilizer (φL v)) :
    let H := (tupleFinset F ⟨m, Nat.lt_succ_self m⟩).image spanOfTuple
    let ψ : Submodule ℝ (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℤ) → ℝ := fun V ↦
      ∑ v ∈ (tupleFinset F ⟨m, Nat.lt_succ_self m⟩).filter (fun v ↦ spanOfTuple v = V), φL v
    ∃ Γtop : AddSubgroup (Fin (m + 2) → ℤ), Γtop.FiniteIndex ∧
      (∀ V ∈ H, (∀ x, 0 ≤ ψ V x) ∧ IsKPeriodicFunc (m + 1) (ψ V) ∧
        IsAnyPolyMapRel Γtop (fun x ↦ (ψ V x : UnitAddCircle))) ∧
      (∑ V ∈ H, ψ V) = ∑ v ∈ tupleFinset F ⟨m, Nat.lt_succ_self m⟩, φL v := by
  classical
  let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let H := (tupleFinset F iLast).image spanOfTuple
  let ψ : Submodule ℝ (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℤ) → ℝ := fun V ↦
    ∑ v ∈ (tupleFinset F iLast).filter (fun v ↦ spanOfTuple v = V), φL v
  have hv_indep : ∀ v ∈ tupleFinset F iLast, LinearIndependent ℤ v := fun v hv ↦
    hstar.1.2 v fun t ↦ mem_tupleFinset_iff.mp hv t
  have hV_props : ∀ V ∈ H, IsKPeriodicFunc (m + 1) (ψ V) ∧
      V ≤ Submodule.span ℝ (realCastHom (m + 2) '' (funcStabilizer (ψ V) : Set _)) := by
    intro V hVH; obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hVH
    let V := spanOfTuple v₀; let LV := latticeInSubspace V
    have hdimV : Module.finrank ℝ V = m + 1 := by
      have hli : LinearIndependent ℝ (fun t ↦ realCastHom (m + 2) (v₀ t)) :=
        (linearIndependent_int_iff_real v₀).mp (hv_indep v₀ hv₀)
      rw [show V = spanOfTuple v₀ from rfl, spanOfTuple, finrank_span_eq_card hli,
        Fintype.card_fin]
    have _ : Module.Finite ℤ (Fin (m + 2) → ℤ) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    have _ : AddGroup.FG LV :=
      Module.Finite.iff_addGroup_fg.mp (show Module.Finite ℤ LV.toIntSubmodule from inferInstance)
    have hclo_le : ∀ v ∈ tupleFinset F iLast, spanOfTuple v = V →
        AddSubgroup.closure (Set.range fun t : Fin (m + 1) ↦ (q : ℤ) • v t) ≤ LV :=
      fun v _ hvV ↦ (AddSubgroup.closure_le LV).mpr fun _ ⟨t, ht⟩ ↦ by
        rw [← ht]; change realCastHom (m + 2) ((q : ℤ) • v t) ∈ V
        rw [← hvV, map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        exact (spanOfTuple v).smul_mem (q : ℝ) (Submodule.subset_span ⟨t, rfl⟩)
    have hLV_rank : Module.rank ℤ LV = ((Module.finrank ℝ V : ℕ) : Cardinal) :=
      le_antisymm (rank_latticeInSubspace_le V) <| by
        rw [hdimV, ← rank_closure_smul_eq_of_linearIndependent hq (hv_indep v₀ hv₀)]
        exact Submodule.rank_mono (show (AddSubgroup.closure _).toIntSubmodule ≤ LV.toIntSubmodule
          from hclo_le v₀ hv₀ rfl)
    let fiber := (tupleFinset F iLast).filter (fun v ↦ spanOfTuple v = V)
    let subInLV : (Fin (m + 1) → Fin (m + 2) → ℤ) → AddSubgroup LV := fun v ↦
      (AddSubgroup.closure (Set.range fun t : Fin (m + 1) ↦ (q : ℤ) • v t)).addSubgroupOf LV
    have hsub_fi : ∀ v : fiber, (subInLV v.1).FiniteIndex := fun v ↦ by
      obtain ⟨hv_mem, hv_span⟩ := Finset.mem_filter.mp v.2
      refine (finiteIndex_iff_le_rank_of_fg hLV_rank (subInLV v.1)).mpr ?_
      rw [rank_addSubgroupOf_eq_rank_inf, inf_eq_left.mpr (hclo_le v.1 hv_mem hv_span),
        rank_closure_smul_eq_of_linearIndependent hq (hv_indep v.1 hv_mem), hdimV]
    let KLV : AddSubgroup LV := ⨅ v : fiber, subInLV v.1
    have hKLV_fi : KLV.FiniteIndex := AddSubgroup.finiteIndex_iInf hsub_fi
    let K : AddSubgroup (Fin (m + 2) → ℤ) := KLV.map LV.subtype
    have hK_rank : Module.rank ℤ K = ((m + 1 : ℕ) : Cardinal) := by
      rw [rank_map_subtype_eq, (finiteIndex_iff_rank_eq_of_fg hLV_rank KLV).mp hKLV_fi, hdimV]
    have hK_le_stab : K ≤ funcStabilizer (ψ V) := by
      rintro _ ⟨x, hxK, rfl⟩; refine mem_funcStabilizer_iff.mpr fun w ↦ ?_
      simp only [ψ, Finset.sum_apply]
      exact Finset.sum_congr rfl fun v hv ↦
        mem_funcStabilizer_iff.mp (hφ_stab v (Finset.mem_filter.mp hv).1
          (AddSubgroup.mem_iInf.mp hxK ⟨v, hv⟩)) w
    have hK_le_LV : K ≤ LV := by rintro _ ⟨x, _, rfl⟩; exact x.2
    have hspanK := realSpan_eq_of_le_latticeInSubspace_rank_eq hK_le_LV (by rw [hK_rank, hdimV])
    exact ⟨isKPeriodicFunc_iff_exists_subgroup.mpr ⟨K, by rw [hK_rank], hK_le_stab⟩,
      hspanK.symm.le.trans <| Submodule.span_mono (Set.image_mono
        (SetLike.coe_subset_coe.mpr hK_le_stab))⟩
  have hH_pw : ∀ V₁ ∈ H, ∀ V₂ ∈ H, V₁ ≠ V₂ →
      (funcStabilizer (ψ V₁) ⊔ funcStabilizer (ψ V₂)).FiniteIndex := fun V₁ hV₁ V₂ hV₂ hne ↦ by
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hV₁
    obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hV₂
    have hli1 : LinearIndependent ℝ (fun t ↦ realCastHom (m + 2) (v₁ t)) :=
      (linearIndependent_int_iff_real v₁).mp (hv_indep v₁ hv₁)
    have hli2 : LinearIndependent ℝ (fun t ↦ realCastHom (m + 2) (v₂ t)) :=
      (linearIndependent_int_iff_real v₂).mp (hv_indep v₂ hv₂)
    have hd1 : Module.finrank ℝ (spanOfTuple v₁) = m + 1 := by
      rw [spanOfTuple, finrank_span_eq_card hli1, Fintype.card_fin]
    have hd2 : Module.finrank ℝ (spanOfTuple v₂) = m + 1 := by
      rw [spanOfTuple, finrank_span_eq_card hli2, Fintype.card_fin]
    have hspan_top : spanOfTuple v₁ ⊔ spanOfTuple v₂ = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have hlt : spanOfTuple v₁ < spanOfTuple v₁ ⊔ spanOfTuple v₂ :=
        lt_of_le_of_ne le_sup_left fun heq ↦
          hne (Submodule.eq_of_le_of_finrank_eq (le_sup_right.trans heq.symm.le) (by omega)).symm
      have := Submodule.finrank_lt_finrank_of_lt hlt
      have hle : Module.finrank ℝ (spanOfTuple v₁ ⊔ spanOfTuple v₂ : Submodule ℝ _) ≤ m + 2 := by
        simpa [Module.finrank_fin_fun] using
          Submodule.finrank_le (spanOfTuple v₁ ⊔ spanOfTuple v₂)
      rw [Module.finrank_fin_fun]; omega
    exact finiteIndex_sup_of_realSpan_eq_top <| eq_top_iff.mpr <| hspan_top ▸
      sup_le ((hV_props _ hV₁).2.trans le_sup_left) ((hV_props _ hV₂).2.trans le_sup_right)
  let eH := H.equivFin.symm
  let ψMod : Fin H.card → (Fin (m + 2) → ℤ) → UnitAddCircle :=
    fun j x ↦ (ψ (eH j).1 x : UnitAddCircle)
  have hψ_sum_all : (∑ V ∈ H, ψ V) = ∑ v ∈ tupleFinset F iLast, φL v := by
    simpa [ψ] using Finset.sum_fiberwise_of_maps_to (s := tupleFinset F iLast) (t := H)
      (g := spanOfTuple) (fun v hv ↦ Finset.mem_image_of_mem spanOfTuple hv) φL
  have hψMod_sum : ∑ j : Fin H.card, ψMod j = 0 := by
    ext x; obtain ⟨c, hc⟩ := hφ_sum_int x
    rw [Finset.sum_apply, Pi.zero_apply]
    have hre : (∑ j : Fin H.card, ψMod j x) = ((∑ V ∈ H, ψ V x : ℝ) : UnitAddCircle) := by
      have hmap := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
        (fun V ↦ ψ V x) H
      change ((∑ V ∈ H, ψ V x : ℝ) : UnitAddCircle) = ∑ V ∈ H, (ψ V x : UnitAddCircle) at hmap
      rw [hmap, ← Finset.sum_attach H (fun V ↦ (ψ V x : UnitAddCircle))]
      exact Fintype.sum_equiv eH _ _ fun _ ↦ rfl
    have hsumx : ∑ V ∈ H, ψ V x = (c : ℝ) := by
      have h1 := congrFun hψ_sum_all x
      simp only [Finset.sum_apply] at h1
      exact h1.trans hc
    rw [hre, hsumx]
    exact (QuotientAddGroup.eq_zero_iff (c : ℝ)).mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨c, by simp⟩)
  obtain ⟨hΓtop_fi, hψMod_poly⟩ := stabilizers_polynomials_finiteIndex hψMod_sum
    (isAnyPolyMapRel_iff.mpr ⟨0, isPolyMapRel_zero_func ⊤ 0⟩) inferInstance fun i j hij ↦ by
      have hle : ∀ t : Fin H.card, funcStabilizer (ψ (eH t).1) ≤ funcStabilizer (ψMod t) :=
        fun t v hv ↦ mem_funcStabilizer_iff.mpr fun x ↦
          congrArg (fun r : ℝ ↦ (r : UnitAddCircle)) (mem_funcStabilizer_iff.mp hv x)
      have _ := hH_pw (eH i).1 (eH i).2 (eH j).1 (eH j).2 fun h ↦
        hij.ne (eH.injective (Subtype.ext h))
      exact AddSubgroup.finiteIndex_of_le (sup_le_sup (hle i) (hle j))
  refine ⟨stabilizerPairwiseInf ψMod ⊤, hΓtop_fi, fun V hV ↦ ⟨fun x ↦ ?_, (hV_props V hV).1, ?_⟩,
    hψ_sum_all⟩
  · dsimp only [ψ]; rw [Finset.sum_apply]; exact Finset.sum_nonneg fun v _ ↦ hφ_nonneg v x
  · have h := hψMod_poly (eH.symm ⟨V, hV⟩)
    simpa only [ψMod, Equiv.apply_symm_apply] using h

private theorem sum_filter_spanOfTuple_snoc {k : ℕ}
    {F : Fin (k + 2) → Finset (Fin (k + 3) → ℤ)} (hstar : HasPropertyStar (d := k + 3) F)
    (φL : (Fin (k + 2) → Fin (k + 3) → ℤ) → (Fin (k + 3) → ℤ) → ℝ)
    {u : Fin (k + 1) → Fin (k + 3) → ℤ} (hu : u ∈ tupleFinset F ⟨k, by omega⟩) :
    let H := (tupleFinset F ⟨k + 1, Nat.lt_succ_self _⟩).image spanOfTuple
    let Hu := (puncturedTile (F ⟨k + 1, Nat.lt_succ_self _⟩)).image
      fun w ↦ spanOfTuple (Fin.snoc u w)
    Hu ⊆ H ∧
    ∑ V ∈ Hu, ∑ v ∈ (tupleFinset F ⟨k + 1, Nat.lt_succ_self _⟩).filter
      (fun v ↦ spanOfTuple v = V), φL v =
      ∑ w ∈ puncturedTile (F ⟨k + 1, Nat.lt_succ_self _⟩), φL (Fin.snoc u w) := by
  classical
  let iLast : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self _⟩
  let H := (tupleFinset F iLast).image spanOfTuple
  let Hu := (puncturedTile (F iLast)).image fun w ↦ spanOfTuple (Fin.snoc u w)
  have hsnoc_mem : ∀ w ∈ puncturedTile (F iLast), Fin.snoc u w ∈ tupleFinset F iLast :=
    fun w hw ↦ mem_tupleFinset_iff.mpr fun t ↦ Fin.lastCases
      (by simpa [Fin.snoc_last, iLast] using hw)
      (fun r ↦ by simpa [Fin.snoc_castSucc] using mem_tupleFinset_iff.mp hu r) t
  refine ⟨fun V hV ↦ let ⟨w, hw, hwV⟩ := Finset.mem_image.mp hV
    Finset.mem_image.mpr ⟨Fin.snoc u w, hsnoc_mem w hw, hwV⟩, ?_⟩
  rw [← Finset.sum_fiberwise_of_maps_to (s := puncturedTile (F iLast)) (t := Hu)
    (g := fun w ↦ spanOfTuple (Fin.snoc u w)) (fun w hw ↦ Finset.mem_image_of_mem _ hw)
    (fun w ↦ φL (Fin.snoc u w))]
  refine Finset.sum_congr rfl fun V hV ↦ (Finset.sum_bij (fun w _ ↦ Fin.snoc u w)
    (fun w hw ↦ let ⟨hm, hs⟩ := Finset.mem_filter.mp hw
      Finset.mem_filter.mpr ⟨hsnoc_mem w hm, hs⟩)
    (fun _ _ _ _ h ↦ by simpa [Fin.snoc_last] using congrFun h (Fin.last (k + 1)))
    (fun v hv ↦ by
      obtain ⟨hv_mem, hv_span⟩ := Finset.mem_filter.mp hv
      obtain ⟨w₀, hw₀, hw₀_span⟩ := Finset.mem_image.mp hV
      let w := v (Fin.last (k + 1))
      have hw_mem : w ∈ puncturedTile (F iLast) := by
        simpa [w, iLast] using mem_tupleFinset_iff.mp hv_mem (Fin.last (k + 1))
      have hstar_eq := hstar.2 v (Fin.snoc u w₀) (fun t ↦ mem_tupleFinset_iff.mp hv_mem t)
        (fun t ↦ mem_tupleFinset_iff.mp (hsnoc_mem w₀ hw₀) t)
        (by change spanOfTuple v = spanOfTuple (Fin.snoc u w₀); exact hv_span.trans hw₀_span.symm)
      have hv_eq : Fin.snoc u w = v := funext fun t ↦ Fin.lastCases (by simp [w])
        (fun r ↦ by
          have hr := hstar_eq r.castSucc (by have := r.isLt; simp; omega)
          simpa [Fin.snoc_castSucc] using hr.symm) t
      exact ⟨w, Finset.mem_filter.mpr ⟨hw_mem, hv_eq.symm ▸ hv_span⟩, hv_eq⟩)
    (fun _ _ ↦ rfl)).symm

/-- If `2 ≤ d` and `F : Fin (d - 1) → Finset (Fin d → ℤ)` is a `(d - 1)`-tuple of finite tiles
with property `(⋆)`, then every joint co-tile `A ⊆ ℤ^d` for `F` is piecewise `(d - 1)`-periodic. -/
theorem property_star_implies_piecewise_periodic {d : ℕ} (hd : 2 ≤ d)
    {F : Fin (d - 1) → Finset (Fin d → ℤ)} (hstar : HasPropertyStar F)
    {A : Set (Fin d → ℤ)} (hA : IsJointCoTile (fun j ↦ (F j : Set (Fin d → ℤ))) A) :
    IsPiecewiseKPeriodic (d - 1) A := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  by_cases hemp : ∃ j : Fin (m + 1), puncturedTile (F j) = ∅
  · obtain ⟨j₀, hj₀⟩ := hemp
    have hF0 : F j₀ = {0} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx ↦ by_contra fun hx0 ↦
        Finset.notMem_empty x (hj₀ ▸ mem_puncturedTile_iff.mpr ⟨hx, hx0⟩),
        fun hx ↦ hx ▸ hstar.1.1 j₀⟩
    have hAuniv : A = Set.univ := by
      ext x; simp only [Set.mem_univ, iff_true]
      have hconv := congrFun ((isCoTile_coe_iff_finsetIndConv_int_eq_one (F j₀) A).mp (hA j₀)) x
      rw [hF0, finsetIndConv_apply, Finset.sum_singleton, sub_zero, Pi.one_apply] at hconv
      by_contra hxA; rw [Set.indicator_of_notMem hxA] at hconv; norm_num at hconv
    refine isPiecewiseKPeriodic_iff.mpr
      ⟨1, fun _ ↦ A, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, Set.iUnion_const A,
        fun _ ↦ isKPeriodicSet_iff.mpr ⟨⊤, ?_, by rw [hAuniv]; ext x; simp⟩⟩
    rw [(finiteIndex_iff_rank_eq (⊤ : AddSubgroup (Fin (m + 2) → ℤ))).mp inferInstance]
    exact Nat.cast_le.mpr (by omega)
  let f : (Fin (m + 2) → ℤ) → ℤ := Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℤ)
  have hbdd : Bornology.IsBounded (Set.range f) := isBounded_range_indicator_int A
  obtain ⟨_, φ, hrange, hrec, hdec, hstab, _⟩ := periodic_decomposition_theorem hstar.1.1 hbdd
    fun j ↦ (isCoTile_coe_iff_finsetIndConv_int_eq_one (F j) A).mp (hA j)
  let S : ℕ := Finset.univ.sup fun j : Fin (m + 1) ↦ (F j).card
  have hφ01 : ∀ i v w, 0 ≤ φ i v w ∧ φ i v w ≤ 1 := fun i v w ↦
    ⟨(show (0 : ℝ) ≤ intRangeMin f hbdd by
        exact_mod_cast le_intRangeMin_of_forall_le (a := 0) hbdd fun x ↦ by
          by_cases hx : x ∈ A <;> simp [f, hx]).trans (hrange i v w).1,
     (hrange i v w).2.trans (show (intRangeMax f hbdd : ℝ) ≤ 1 by
        exact_mod_cast intRangeMax_le_of_forall_le (b := 1) hbdd fun x ↦ by
          by_cases hx : x ∈ A <;> simp [f, hx])⟩
  let iLast : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hsum_int : ∀ x : Fin (m + 2) → ℤ,
      ∃ c : ℤ, (∑ v ∈ tupleFinset F iLast, φ iLast v x) = c := fun x ↦ by
    have hdec_x := congrFun (hdec iLast) x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hdec_x
    let C : ℤ := ∑ j : Fin (m + 1), (-((S : ℤ) - 1)) ^ j.1
    have hC : (∑ j : Fin (m + 1), (-((S : ℝ) - 1)) ^ j.1) = (C : ℝ) := by
      dsimp only [C]; push_cast; rfl
    change (f x : ℝ) = (-1 : ℝ) ^ (iLast.1 + 1) * ∑ v ∈ tupleFinset F iLast, φ iLast v x +
      ∑ j : Fin (m + 1), (-((S : ℝ) - 1)) ^ j.1 at hdec_x
    rw [hC] at hdec_x
    rcases Nat.even_or_odd (m + 1) with hev | hodd
    · refine ⟨f x - C, ?_⟩
      have hpow : (-1 : ℝ) ^ (iLast.1 + 1) = 1 := hev.neg_one_pow
      rw [hpow, one_mul] at hdec_x; push_cast; linarith
    · refine ⟨C - f x, ?_⟩
      have hpow : (-1 : ℝ) ^ (iLast.1 + 1) = -1 := hodd.neg_one_pow
      rw [hpow] at hdec_x; push_cast; linarith
  let H := (tupleFinset F iLast).image spanOfTuple
  let ψ : Submodule ℝ (Fin (m + 2) → ℝ) → (Fin (m + 2) → ℤ) → ℝ := fun V ↦
    ∑ v ∈ (tupleFinset F iLast).filter (fun v ↦ spanOfTuple v = V), φ iLast v
  obtain ⟨Γtop, hΓtop_fi, hψ_props, hψ_sum_all⟩ := property_star_last_level_props (m := m)
    (primeProdLe_ne_zero _) hstar (φ iLast) (fun v w ↦ (hφ01 iLast v w).1)
    hsum_int (fun v _ ↦ hstab iLast v)
  have hfinish : (∃ (n : ℕ) (gs : Fin n → (Fin (m + 2) → ℤ) → ℝ), (∀ j x, 0 ≤ gs j x) ∧
      (∀ j, IsKPeriodicFunc (m + 1) (gs j)) ∧
      (fun w ↦ (1 : ℝ) - Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℝ) w) = ∑ j, gs j) →
      IsPiecewiseKPeriodic (m + 1) A := fun hsum ↦ by
    have h1sub_zero : (fun x ↦
        ((1 - Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℝ) x : ℝ) : UnitAddCircle)) = 0 := by
      ext x; by_cases hx : x ∈ A
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx, sub_zero, Pi.zero_apply]
        exact (QuotientAddGroup.eq_zero_iff (1 : ℝ)).mpr
          (AddSubgroup.mem_zmultiples_iff.mpr ⟨1, by simp⟩)
    obtain ⟨Γ, hΓ_fi, hΓ_coset⟩ := weyl_in_action (d := m + 2)
      (g := fun w ↦ (1 : ℝ) - Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℝ) w)
      (fun w ↦ by by_cases hw : w ∈ A <;> simp [hw])
      ⟨⊤, inferInstance, isAnyPolyMapRel_iff.mpr ⟨0, h1sub_zero ▸ isPolyMapRel_zero_func ⊤ 0⟩⟩
      hsum
    exact isPiecewiseKPeriodic_of_indicator_isKPeriodicOnCoset hΓ_fi fun u ↦
      isKPeriodicOnCoset_one_sub_iff.mp (hΓ_coset u)
  have h1sub_eq_zero : (fun w ↦ (1 : ℝ) - Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℝ) w) =
      ∑ v ∈ tupleFinset F ⟨0, Nat.zero_lt_succ m⟩, φ ⟨0, Nat.zero_lt_succ m⟩ v := by
    ext w; have hdec_w := congrFun (hdec ⟨0, Nat.zero_lt_succ m⟩) w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_add, pow_one, neg_one_mul] at hdec_w
    change (f w : ℝ) =
      -(∑ v ∈ tupleFinset F ⟨0, Nat.zero_lt_succ m⟩, φ ⟨0, Nat.zero_lt_succ m⟩ v) w +
      ∑ x : Fin 1, (-((S : ℝ) - 1)) ^ x.1 at hdec_w
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero] at hdec_w
    have hf_eq : (f w : ℝ) = Set.indicator A (1 : (Fin (m + 2) → ℤ) → ℝ) w := by
      by_cases hw : w ∈ A <;> simp [f, hw]
    linarith
  have hψ_finset_sum : ∀ s : Finset (Submodule ℝ (Fin (m + 2) → ℝ)), s ⊆ H →
      ∃ (n : ℕ) (gs : Fin n → (Fin (m + 2) → ℤ) → ℝ),
        (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc (m + 1) (gs j)) ∧
        (∑ V ∈ s, ψ V) = ∑ j, gs j :=
    fun s hs ↦ ⟨s.card, fun j ↦ ψ (s.equivFin.symm j).1,
      fun j x ↦ (hψ_props _ (hs (s.equivFin.symm j).2)).1 x,
      fun j ↦ (hψ_props _ (hs (s.equivFin.symm j).2)).2.1, by
        ext x; rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_attach s (fun V ↦ ψ V x)]
        exact (Fintype.sum_equiv s.equivFin.symm _ _ fun _ ↦ rfl).symm⟩
  rcases m with _ | k
  · exact hfinish <| (h1sub_eq_zero.trans hψ_sum_all.symm) ▸ hψ_finset_sum H Finset.Subset.rfl
  let Good : ∀ i : Fin (k + 2), (Fin (i.1 + 1) → Fin (k + 3) → ℤ) → Prop := fun i u ↦
    (∃ Γ₀ : AddSubgroup (Fin (k + 3) → ℤ), Γ₀.FiniteIndex ∧
      IsAnyPolyMapRel Γ₀ (fun x ↦ (φ i u x : UnitAddCircle))) ∧
    (∃ (n : ℕ) (gs : Fin n → (Fin (k + 3) → ℤ) → ℝ),
      (∀ j x, 0 ≤ gs j x) ∧ (∀ j, IsKPeriodicFunc (k + 2) (gs j)) ∧ φ i u = ∑ j, gs j)
  have hGood_base : ∀ (u : Fin (k + 1) → Fin (k + 3) → ℤ),
      u ∈ tupleFinset F (⟨k, by omega⟩ : Fin (k + 2)) →
      Good (⟨k, by omega⟩ : Fin (k + 2)) u := fun u hu ↦ by
    let ik : Fin (k + 2) := ⟨k, by omega⟩
    let Hu := (puncturedTile (F iLast)).image fun w ↦ spanOfTuple (Fin.snoc u w)
    have ⟨hHu_sub, hsum_eq⟩ := sum_filter_spanOfTuple_snoc hstar (φ iLast) hu
    have hrec_u : (fun x ↦ 1 - φ ik u x) = ∑ V ∈ Hu, ψ V := by
      rw [hsum_eq]; ext x; rw [Finset.sum_apply]
      have hx := congrFun (hrec ik (by simp [ik]) u) x; dsimp only at hx; linarith
    obtain ⟨Γ₀, hΓ₀_fi, hΓ₀_poly⟩ := isAnyPolyMapRel_modOne_sum Hu
      (Γ := fun _ ↦ Γtop) (fun _ _ ↦ hΓtop_fi) (f := ψ)
      (fun V hV ↦ (hψ_props V (hHu_sub hV)).2.2)
    have hpoly_1sub :
        IsAnyPolyMapRel Γ₀ (fun x ↦ ((1 - φ ik u x : ℝ) : UnitAddCircle)) := by
      rwa [show (fun x ↦ ((1 - φ ik u x : ℝ) : UnitAddCircle)) =
        (fun x ↦ ((∑ V ∈ Hu, ψ V x : ℝ) : UnitAddCircle)) from
          funext fun x ↦ by have := congrFun hrec_u x; rw [Finset.sum_apply] at this; rw [this]]
    exact good_step_from_one_sub (hφ01 ik u) hΓ₀_fi hpoly_1sub
      (hrec_u ▸ hψ_finset_sum Hu hHu_sub)
  have htr : ∀ (j₁ j₂ : Fin (k + 2)), j₁ = j₂ →
      (∀ v, v ∈ tupleFinset F j₂ → Good j₂ v) → ∀ v, v ∈ tupleFinset F j₁ → Good j₁ v := by
    rintro j₁ _ rfl hall; exact hall
  have hGood_down : ∀ t : ℕ, t ≤ k → ∀ (u : Fin (k - t + 1) → Fin (k + 3) → ℤ),
      u ∈ tupleFinset F (⟨k - t, by omega⟩ : Fin (k + 2)) →
      Good (⟨k - t, by omega⟩ : Fin (k + 2)) u := fun t ↦ by
    induction t with
    | zero => intro _ u hu; simpa using hGood_base u hu
    | succ t ih =>
      intro ht u hu
      let iCur : Fin (k + 2) := ⟨k - (t + 1), by omega⟩
      let iNext : Fin (k + 2) := ⟨iCur.1 + 1, by dsimp only [iCur]; omega⟩
      have hgood_next : ∀ w ∈ puncturedTile (F iNext), Good iNext (Fin.snoc u w) := fun w hw ↦
        htr iNext ⟨k - t, by omega⟩ (Fin.ext (by dsimp only [iNext, iCur]; omega)) (ih (by omega))
          (Fin.snoc u w) (mem_tupleFinset_iff.mpr fun s ↦ Fin.lastCases
            (by simpa [Fin.snoc_last, iNext] using hw)
            (fun r ↦ by simpa [Fin.snoc_castSucc] using mem_tupleFinset_iff.mp hu r) s)
      have hrec_u : (fun x ↦ 1 - φ iCur u x) =
          ∑ w ∈ puncturedTile (F iNext), φ iNext (Fin.snoc u w) := by
        ext x; rw [Finset.sum_apply]
        have hx := congrFun (hrec iCur (by dsimp only [iCur]; omega) u) x
        dsimp only at hx; linarith
      choose Γw hΓw_fi hΓw_poly using fun (w : puncturedTile (F iNext)) ↦ (hgood_next w.1 w.2).1
      obtain ⟨Γ₀, hΓ₀_fi, hΓ₀_poly⟩ := isAnyPolyMapRel_modOne_sum (puncturedTile (F iNext)).attach
        (Γ := Γw) (fun w _ ↦ hΓw_fi w) (f := fun w ↦ φ iNext (Fin.snoc u w.1))
        (fun w _ ↦ hΓw_poly w)
      have hpoly_1sub : IsAnyPolyMapRel Γ₀ (fun x ↦ ((1 - φ iCur u x : ℝ) : UnitAddCircle)) := by
        rwa [show (fun x ↦ ((1 - φ iCur u x : ℝ) : UnitAddCircle)) =
          (fun x ↦ ((∑ w ∈ (puncturedTile (F iNext)).attach,
            φ iNext (Fin.snoc u w.1) x : ℝ) : UnitAddCircle)) from funext fun x ↦ by
            have h1 := congrFun hrec_u x
            rw [Finset.sum_apply, ← Finset.sum_attach (puncturedTile (F iNext))
              (fun w ↦ φ iNext (Fin.snoc u w) x)] at h1; rw [h1]]
      exact good_step_from_one_sub (hφ01 iCur u) hΓ₀_fi hpoly_1sub
        (hrec_u ▸ exists_sum_nonneg_kPeriodic_finset_sum (puncturedTile (F iNext))
          fun w hw ↦ (hgood_next w hw).2)
  have hGood_zero := htr ⟨0, Nat.zero_lt_succ _⟩ ⟨k - k, by omega⟩ (Fin.ext (by simp))
    (hGood_down k le_rfl)
  exact hfinish (h1sub_eq_zero ▸ exists_sum_nonneg_kPeriodic_finset_sum
    (tupleFinset F ⟨0, Nat.zero_lt_succ _⟩) fun v hv ↦ (hGood_zero v hv).2)

end PropertyStarPiecewise

end Papers.arxiv_2301_11255
