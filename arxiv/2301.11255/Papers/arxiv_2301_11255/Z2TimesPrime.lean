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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_11255.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Papers.arxiv_2301_11255.CountableAbelian
import Papers.arxiv_2301_11255.Dilation
import Papers.arxiv_2301_11255.PeriodicDecomp
import Papers.arxiv_2301_11255.PiecewisePeriodicity
import Papers.arxiv_2301_11255.PolynomialWeyl
import Papers.arxiv_2301_11255.TorsionLift
import Papers.arxiv_2301_11255.WeylAction

/-!
# Piecewise $1$-Periodicity and Periodic Tiling in $\mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$

Formalizes Section 8.4 of Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon, *Periodicity of
joint co-tiles in $\mathbb{Z}^d$* (`arXiv:2301.11255v4`, Discrete Analysis 2024:13) under standard
Lean axioms:
- the intermediate rank-$2$ theorem showing that `F^Tor ⊕ A` is piecewise $1$-periodic whenever
  $F \oplus A = \Gamma$ in a rank-$2$ finitely generated abelian group $\Gamma$;
- Theorem 8.3, establishing the dichotomy for finite tiles
  $F \Subset \mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$ ($p$ prime) between piecewise
  $1$-periodicity of every co-tile and fiber saturation
  $F = \tilde{F} \times (\mathbb{Z}/p\mathbb{Z})$;
- Corollary 8.4, proving that every finite tile of
  $\mathbb{Z}^2 \times (\mathbb{Z}/p\mathbb{Z})$ ($p$ prime) tiles periodically.

## Main declarations

- `torsionPart_add_coTile_isPiecewiseKPeriodic`: piecewise `1`-periodicity of
  `(torsionPart F : Set Γ) + A` for any co-tile `A` of a finite tile `F` in a finitely generated
  abelian group `Γ` of `ℤ`-rank `2`.
- `tiling_z2_times_zmod_prime`: dichotomy for finite tiles in `(Fin 2 → ℤ) × ZMod p` ($p$ prime).
- `tilesPeriodically_z2_times_zmod_prime`: every finite tile of `(Fin 2 → ℤ) × ZMod p` ($p$ prime)
  tiles `2`-periodically.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 8.4** (`main.tex:1397-1416`): Theorem 8.3 (`main.tex:1400-1407`), intermediate
  rank-$2$ deduction (`main.tex:1410`), and Corollary 8.4 (`main.tex:1412-1414`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Algebraic and transport helpers -/

section Helpers

private theorem rank_pi_int_prod_finite (r : ℕ) (T : Type) [AddCommGroup T] [Finite T] :
    Module.rank ℤ ((Fin r → ℤ) × T) = (r : Cardinal) := by
  let f : ((Fin r → ℤ) × T) →ₗ[ℤ] (Fin r → ℤ) := LinearMap.fst ℤ (Fin r → ℤ) T
  have hT0 : Module.rank ℤ T = 0 :=
    Module.rank_eq_zero_iff_isTorsion.mpr
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hker : Module.rank ℤ (LinearMap.ker f) = 0 := by
    let eKer : LinearMap.ker f ≃ₗ[ℤ] T :=
      { toFun := fun x ↦ x.1.2, invFun := fun t ↦ ⟨(0, t), rfl⟩
        left_inv := fun ⟨⟨x, t⟩, hx⟩ ↦ by
          have hx0 : x = 0 := hx; subst hx0; rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [eKer.rank_eq, hT0]
  have hrange : Module.rank ℤ (LinearMap.range f) = (r : Cardinal) := by
    have htop : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.mpr fun x ↦ ⟨(x, 0), rfl⟩
    rw [htop, rank_top, rank_int_pi_fin r]
  have h := LinearMap.rank_range_add_rank_ker f
  rw [hrange, hker, add_zero] at h
  exact h.symm

private theorem fg_rank_two_equiv_z2_prod_finite (Γ : Type*) [AddCommGroup Γ] [AddGroup.FG Γ]
    (hΓ : Module.rank ℤ Γ = (2 : Cardinal)) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Fintype T),
      Nonempty ((Fin 2 → ℤ) × T ≃+ Γ) := by
  classical
  obtain ⟨r, ι, _, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := Γ)
  have _ : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦ ⟨(pow_pos (hp i).pos (e i)).ne'⟩
  let β : ι → Type := fun i ↦ ZMod (p i ^ e i)
  let eFree : (Fin r → ℤ) ≃+ (Fin r →₀ ℤ) :=
    { toEquiv := Finsupp.equivFunOnFinite.symm
      map_add' := fun _ _ ↦ by ext i; simp [Finsupp.equivFunOnFinite] }
  let eTor : (∀ i : ι, β i) ≃+ DirectSum ι β :=
    { toFun := fun f ↦ ∑ i : ι, DirectSum.of β i (f i), invFun := fun d i ↦ d i
      left_inv := fun _ ↦ by ext i; simp [DirectSum.of_apply]
      right_inv := fun _ ↦ by ext i; simp [DirectSum.of_apply]
      map_add' := fun _ _ ↦ by ext i; simp [DirectSum.of_apply, Finset.sum_add_distrib] }
  let ψ : (Fin r → ℤ) × (∀ i : ι, β i) ≃+ Γ := (eFree.prodCongr eTor).trans φ.symm
  have hr_eq : r = 2 := by
    have hr := ψ.toIntLinearEquiv.lift_rank_eq
    rw [rank_pi_int_prod_finite r (∀ i : ι, β i), hΓ] at hr
    simp only [Cardinal.lift_natCast, Cardinal.lift_ofNat] at hr
    exact_mod_cast hr
  subst hr_eq
  exact ⟨∀ i : ι, β i, inferInstance, inferInstance, ⟨ψ⟩⟩

private theorem isOfFinAddOrder_pi_int_prod_finite_iff {d : ℕ} {T : Type*} [AddCommGroup T]
    [Finite T] (x : (Fin d → ℤ) × T) : IsOfFinAddOrder x ↔ x.1 = 0 := by
  let _ : Fintype T := Fintype.ofFinite T
  refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
  · obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
    have h1 : (n : ℤ) • x.1 = 0 := by
      simpa [natCast_zsmul] using congrArg Prod.fst hnx
    exact (smul_eq_zero.mp h1).resolve_left (Int.natCast_ne_zero.mpr hn.ne')
  · refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨Fintype.card T, Fintype.card_pos, ?_⟩
    ext i
    · simp [hx0]
    · exact card_nsmul_eq_zero

private theorem isCoTile_image_sub {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ] {F : Finset Γ}
    {A : Set Γ} (hA : IsCoTile (F : Set Γ) A) (c : Γ) :
    IsCoTile ((F.image (· - c) : Finset Γ) : Set Γ) A := by
  rw [isCoTile_coe_iff_existsUnique_mem] at hA ⊢
  intro x
  obtain ⟨y, ⟨hyF, hxyA⟩, huniq⟩ := hA (x + c)
  refine ⟨y - c, ⟨Finset.mem_image.mpr ⟨y, hyF, rfl⟩, ?_⟩, ?_⟩
  · simpa [sub_sub_eq_add_sub, add_comm] using hxyA
  · rintro z ⟨hz, hxzA⟩
    obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hz
    have hwc : w = y := huniq w ⟨hwF, by simpa [sub_sub_eq_add_sub, add_comm] using hxzA⟩
    rw [hwc]

private theorem isCoTile_image_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    [DecidableEq Γ₂] (e : Γ₁ ≃+ Γ₂) {F : Finset Γ₁} {A : Set Γ₁} (hA : IsCoTile (F : Set Γ₁) A) :
    IsCoTile ((F.image e : Finset Γ₂) : Set Γ₂) (e '' A) := by
  rw [isCoTile_coe_iff_existsUnique_mem] at hA ⊢
  intro x
  obtain ⟨y, ⟨hyF, hxyA⟩, huniq⟩ := hA (e.symm x)
  refine ⟨e y, ⟨Finset.mem_image.mpr ⟨y, hyF, rfl⟩,
    ⟨e.symm x - y, hxyA, by rw [map_sub, e.apply_symm_apply]⟩⟩, ?_⟩
  rintro z ⟨hz, ⟨a, haA, ha_eq⟩⟩
  obtain ⟨w, hwF, rfl⟩ := Finset.mem_image.mp hz
  have hsub : e.symm x - w = a := e.injective (by rw [map_sub, e.apply_symm_apply, ha_eq])
  rw [huniq w ⟨hwF, hsub.symm ▸ haA⟩]

private theorem torsionPart_image_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁] [AddCommGroup Γ₂]
    [DecidableEq Γ₂] (e : Γ₁ ≃+ Γ₂) (F : Finset Γ₁) :
    torsionPart (F.image e) = (torsionPart F).image e := by
  ext y
  simp only [mem_torsionPart_iff, Finset.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hxF, rfl⟩, htor⟩
    refine ⟨x, ⟨hxF, ?_⟩, rfl⟩
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, e.injective (by rw [map_nsmul, map_zero, hnx])⟩
  · rintro ⟨x, ⟨hxF, htor⟩, rfl⟩
    refine ⟨⟨x, hxF, rfl⟩, ?_⟩
    obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp htor
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩

private theorem isKPeriodicSet_image_addEquiv.{u, v} {Γ₁ : Type u} {Γ₂ : Type v} [AddCommGroup Γ₁]
    [AddCommGroup Γ₂] (e : Γ₁ ≃+ Γ₂) {k : ℕ} {S : Set Γ₁} (hS : IsKPeriodicSet k S) :
    IsKPeriodicSet k (e '' S) := by
  obtain ⟨L, hLrank, hLper⟩ := isKPeriodicSet_iff.mp hS
  let L' : AddSubgroup Γ₂ := L.map e.toAddMonoidHom
  have hrank' : (k : Cardinal.{v}) ≤ Module.rank ℤ L' := by
    let eL : L ≃ₗ[ℤ] L' :=
      { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun y ↦ ⟨e.symm y.1, by
          obtain ⟨x, hx, hxy⟩ := y.2; simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
        map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
        map_smul' := fun n x ↦ Subtype.ext (map_zsmul e n x.1) }
    have hle : Cardinal.lift.{v} (k : Cardinal.{u}) ≤ Cardinal.lift.{v} (Module.rank ℤ L) :=
      Cardinal.lift_le.mpr hLrank
    rw [eL.lift_rank_eq, Cardinal.lift_natCast] at hle
    exact Cardinal.lift_le.{u, v}.mp (by rwa [Cardinal.lift_natCast])
  refine isKPeriodicSet_iff.mpr ⟨L', hrank', add_coe_eq_self_iff.mpr fun c l hl ↦ ?_⟩
  obtain ⟨u, huL, rfl⟩ := hl
  have hmem : ∀ z : Γ₁, e z ∈ e '' S ↔ z ∈ S := fun z ↦
    ⟨fun ⟨w, hw, hwz⟩ ↦ (e.injective hwz) ▸ hw, fun hz ↦ ⟨z, hz, rfl⟩⟩
  change c + e u ∈ e '' S ↔ c ∈ e '' S
  rw [show c = e (e.symm c) from (e.apply_symm_apply c).symm, ← map_add, hmem, hmem]
  exact add_coe_eq_self_iff.mp hLper (e.symm c) u huL

private theorem isPiecewiseKPeriodic_image_addEquiv {Γ₁ Γ₂ : Type*} [AddCommGroup Γ₁]
    [AddCommGroup Γ₂] (e : Γ₁ ≃+ Γ₂) {k : ℕ} {A : Set Γ₁} (hA : IsPiecewiseKPeriodic k A) :
    IsPiecewiseKPeriodic k (e '' A) := by
  obtain ⟨r, B, hdisj, hU, hper⟩ := isPiecewiseKPeriodic_iff.mp hA
  refine isPiecewiseKPeriodic_iff.mpr ⟨r, fun j ↦ e '' B j,
    fun i j hij ↦ Set.disjoint_image_of_injective e.injective (hdisj hij), ?_,
    fun j ↦ isKPeriodicSet_image_addEquiv e (hper j)⟩
  rw [← Set.image_iUnion, hU]

private theorem finsetIndConv_subset_eq_indicator_add {Γ : Type*} [AddCommGroup Γ]
    {F S : Finset Γ} (hSF : S ⊆ F) {A : Set Γ} (hA : IsCoTile (F : Set Γ) A) :
    finsetIndConv S (Set.indicator A (1 : Γ → ℤ)) =
      Set.indicator ((S : Set Γ) + A) (1 : Γ → ℤ) := by
  have hconv := (isCoTile_coe_iff_finsetIndConv_int_eq_one F A).mp hA
  have hnn : ∀ z : Γ, 0 ≤ Set.indicator A (1 : Γ → ℤ) z := fun z ↦ by
    by_cases hz : z ∈ A <;> simp [hz]
  ext x
  have hle1 : finsetIndConv S (Set.indicator A (1 : Γ → ℤ)) x ≤ 1 := by
    have h1 := congrFun hconv x
    rw [finsetIndConv_apply, Pi.one_apply] at h1
    rw [finsetIndConv_apply, ← h1]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSF fun y _ _ ↦ hnn (x - y)
  by_cases hx : x ∈ (S : Set Γ) + A
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    obtain ⟨s, hs, a, ha, hsa⟩ := Set.mem_add.mp hx
    have hge1 : 1 ≤ finsetIndConv S (Set.indicator A (1 : Γ → ℤ)) x := by
      rw [finsetIndConv_apply]
      have hterm : Set.indicator A (1 : Γ → ℤ) (x - s) = 1 := by
        rw [Set.indicator_of_mem (show x - s ∈ A by rw [← hsa, add_sub_cancel_left]; exact ha),
          Pi.one_apply]
      exact hterm ▸ Finset.single_le_sum (fun y _ ↦ hnn (x - y)) (Finset.mem_coe.mp hs)
    omega
  · rw [Set.indicator_of_notMem hx, finsetIndConv_apply]
    refine Finset.sum_eq_zero fun y hy ↦ Set.indicator_of_notMem (f := (1 : Γ → ℤ)) fun hxy ↦
      hx (Set.mem_add.mpr ⟨y, Finset.mem_coe.mpr hy, x - y, hxy, add_sub_cancel y x⟩)

private theorem isKPeriodicOnCoset_anti_subgroup {k : ℕ} {G α : Type*} [AddCommGroup G]
    {Γ₁ Γ₂ : AddSubgroup G} (hle : Γ₁ ≤ Γ₂) (hΓ₁ : Γ₁.FiniteIndex) {u : G} {g : G → α}
    (hper : IsKPeriodicOnCoset k Γ₂ u g) : IsKPeriodicOnCoset k Γ₁ u g := by
  obtain ⟨L, _, hLrank, hLper⟩ := isKPeriodicOnCoset_iff.mp hper
  refine isKPeriodicOnCoset_iff.mpr ⟨L ⊓ Γ₁, inf_le_right, ?_, fun w hw l hl ↦
    hLper w (hle hw) l hl.1⟩
  rw [rank_inf_finiteIndex L hΓ₁]
  exact hLrank

end Helpers

/-! ### 2. Shared rank-2 fiberwise coset-periodicity core -/

section RankTwoCore

private theorem exists_finiteIndex_torsionConv_isKPeriodicOnCoset {T : Type*} [AddCommGroup T]
    [Finite T] {F : Finset ((Fin 2 → ℤ) × T)} (h0 : (0 : (Fin 2 → ℤ) × T) ∈ F)
    {A : Set ((Fin 2 → ℤ) × T)} (hA : IsCoTile (F : Set ((Fin 2 → ℤ) × T)) A) :
    ∃ Λ : AddSubgroup (Fin 2 → ℤ), Λ.FiniteIndex ∧
      ∀ (t : T) (u : Fin 2 → ℤ), IsKPeriodicOnCoset 1 Λ u
        (fun x ↦ finsetIndConv (torsionPart F)
          (Set.indicator A (1 : ((Fin 2 → ℤ) × T) → ℤ)) (x, t)) := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let f : (Fin 2 → ℤ) × T → ℤ := Set.indicator A (1 : ((Fin 2 → ℤ) × T) → ℤ)
  let h : (Fin 2 → ℤ) × T → ℤ := finsetIndConv (torsionPart F) f
  have hbdd : Bornology.IsBounded (Set.range f) := isBounded_range_indicator_int A
  have hconv : finsetIndConv F f = 1 :=
    (isCoTile_coe_iff_finsetIndConv_int_eq_one F A).mp hA
  have hsub : torsionPart F ⊆ F := fun _ hx ↦ (mem_torsionPart_iff.mp hx).1
  have hh_ind : h = Set.indicator ((torsionPart F : Set ((Fin 2 → ℤ) × T)) + A)
      (1 : ((Fin 2 → ℤ) × T) → ℤ) :=
    finsetIndConv_subset_eq_indicator_add hsub hA
  have hh01 : ∀ w : (Fin 2 → ℤ) × T, h w = 0 ∨ h w = 1 := fun w ↦ by
    rw [hh_ind]; by_cases hw : w ∈ (torsionPart F : Set _) + A <;> simp [hw]
  obtain ⟨φ, hφ_range, hφ_dec, hφ_stab, _⟩ :=
    structure_theorem_countable_abelian_single h0 hbdd hconv
  let q : ℕ := primeProdLe (intRangeDiam f hbdd * F.card) * torsionOrderProd F
  have hq_ne : q ≠ 0 := Nat.mul_ne_zero (primeProdLe_ne_zero _) (torsionOrderProd_ne_zero F)
  have hφ_nonneg : ∀ u w, 0 ≤ φ u w := fun u w ↦ by
    obtain ⟨w₀, hw₀⟩ := intRangeMin_mem_range hbdd
    have hf_nn : (0 : ℤ) ≤ f w₀ := by dsimp only [f]; by_cases h' : w₀ ∈ A <;> simp [h']
    have hmin_nn : (0 : ℝ) ≤ (intRangeMin f hbdd : ℝ) := by exact_mod_cast (hw₀ ▸ hf_nn)
    exact hmin_nn.trans (hφ_range u w).1
  let M : ℕ := Fintype.card T
  have hM_ne : M ≠ 0 := Fintype.card_ne_zero
  have hstep : ∀ t : T, ∃ Λt : AddSubgroup (Fin 2 → ℤ), Λt.FiniteIndex ∧
      ∀ u : Fin 2 → ℤ, IsKPeriodicOnCoset 1 Λt u (fun x ↦ h (x, t)) := by
    intro t
    let g_t : (Fin 2 → ℤ) → ℝ := fun x ↦ (1 : ℝ) - (h (x, t) : ℝ)
    have hg01 : ∀ x : Fin 2 → ℤ, 0 ≤ g_t x ∧ g_t x ≤ 1 := fun x ↦ by
      rcases hh01 (x, t) with h0' | h1'
      · simp [g_t, h0']
      · simp [g_t, h1']
    have hpoly : ∃ Γ₀ : AddSubgroup (Fin 2 → ℤ),
        Γ₀.FiniteIndex ∧ IsAnyPolyMapRel Γ₀ (fun x ↦ (g_t x : UnitAddCircle)) := by
      refine ⟨⊤, inferInstance, isAnyPolyMapRel_iff.mpr ⟨0, ?_⟩⟩
      have hzero : (fun x : Fin 2 → ℤ ↦ (g_t x : UnitAddCircle)) = 0 := funext fun x ↦ by
        rcases hh01 (x, t) with h0' | h1'
        · simp [g_t, h0']
        · simp [g_t, h1']
      rw [hzero]; exact isPolyMapRel_zero_func ⊤ 0
    let eNT : Fin (nonTorsionPart F).card ≃ nonTorsionPart F :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (nonTorsionPart F))).symm
    let gs : Fin (nonTorsionPart F).card → (Fin 2 → ℤ) → ℝ := fun i x ↦ φ (eNT i).1 (x, t)
    have hsum : ∃ (m : ℕ) (gs' : Fin m → (Fin 2 → ℤ) → ℝ),
        (∀ i x, 0 ≤ gs' i x) ∧ (∀ i, IsKPeriodicFunc (2 - 1) (gs' i)) ∧ g_t = ∑ i, gs' i := by
      refine ⟨(nonTorsionPart F).card, gs, fun i x ↦ hφ_nonneg (eNT i).1 (x, t), fun i ↦ ?_, ?_⟩
      · let u := (eNT i).1
        have hu_nt : u ∈ nonTorsionPart F := (eNT i).2
        have hu1_ne : u.1 ≠ 0 := fun hu0 ↦
          (mem_nonTorsionPart_iff.mp hu_nt).2
            ((isOfFinAddOrder_pi_int_prod_finite_iff u).mpr hu0)
        let v : Fin 2 → ℤ := ((M * q : ℕ) : ℤ) • u.1
        have hv_ne : v ≠ 0 := fun hv0 ↦
          hu1_ne ((smul_eq_zero.mp hv0).resolve_left
            (Int.natCast_ne_zero.mpr (Nat.mul_ne_zero hM_ne hq_ne)))
        have hv_stab : v ∈ funcStabilizer (gs i) := by
          have hpair : (v, (0 : T)) = (M : ℤ) • ((q : ℤ) • u) := Prod.ext
            (by dsimp [v]; rw [Nat.cast_mul, mul_smul])
            (by
              change (0 : T) = (M : ℤ) • ((q : ℤ) • u.2)
              rw [smul_comm, show (M : ℤ) • u.2 = M • u.2 from natCast_zsmul u.2 M,
                card_nsmul_eq_zero, smul_zero])
          have hmem : (v, (0 : T)) ∈ funcStabilizer (φ u) := hpair ▸ zsmul_mem (hφ_stab u) (M : ℤ)
          refine mem_funcStabilizer_iff.mpr fun x ↦ ?_
          simpa [gs, u] using mem_funcStabilizer_iff.mp hmem (x, t)
        rw [isKPeriodicFunc_iff_exists_subgroup]
        let L : AddSubgroup (Fin 2 → ℤ) :=
          AddSubgroup.closure (Set.range fun _ : Fin 1 ↦ ((1 : ℕ) : ℤ) • v)
        have hlin : LinearIndependent ℤ (fun _ : Fin 1 ↦ v) :=
          Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
            fin_cases j; rw [Fin.sum_univ_one] at hc
            exact (smul_eq_zero.mp hc).resolve_right hv_ne
        refine ⟨L, ?_, (AddSubgroup.closure_le _).mpr ?_⟩
        · rw [rank_closure_smul_eq_of_linearIndependent Nat.one_ne_zero hlin]
        · rintro _ ⟨_, rfl⟩; simpa using hv_stab
      · ext x
        have hdec_x := congrFun hφ_dec (x, t)
        have hcast_h : (h (x, t) : ℝ) =
            finsetIndConv (torsionPart F) (fun w ↦ (f w : ℝ)) (x, t) := by
          simp [h, finsetIndConv_apply]
        rw [Finset.sum_apply, show (∑ i : Fin (nonTorsionPart F).card, gs i x) =
            ∑ u ∈ nonTorsionPart F, φ u (x, t) by
          rw [← Finset.sum_attach (nonTorsionPart F) (fun u ↦ φ u (x, t))]
          exact Fintype.sum_equiv eNT _ _ fun _ ↦ rfl]
        dsimp only [g_t]; rw [hcast_h, hdec_x]; ring
    obtain ⟨Λt, hΛt_fin, hΛt_per⟩ := weyl_in_action (d := 2) hg01 hpoly hsum
    refine ⟨Λt, hΛt_fin, fun u ↦ ?_⟩
    obtain ⟨L, hLΛ, hLrank, hLper⟩ := isKPeriodicOnCoset_iff.mp (hΛt_per u)
    refine isKPeriodicOnCoset_iff.mpr ⟨L, hLΛ, hLrank, fun w hw l hl ↦ ?_⟩
    have heq := hLper w hw l hl
    dsimp only [g_t] at heq
    exact Int.cast_injective (α := ℝ) (by linarith)
  choose Λt hΛt_fin hΛt_per using hstep
  let Λ : AddSubgroup (Fin 2 → ℤ) := ⨅ t : T, Λt t
  have hΛ_fin : Λ.FiniteIndex := AddSubgroup.finiteIndex_iInf hΛt_fin
  exact ⟨Λ, hΛ_fin, fun t u ↦
    isKPeriodicOnCoset_anti_subgroup (iInf_le Λt t) hΛ_fin (hΛt_per t u)⟩

end RankTwoCore

/-! ### 3. Main results -/

section MainResults

private theorem torsionPart_add_coTile_isPiecewiseKPeriodic_of_zero_mem {Γ : Type*}
    [AddCommGroup Γ] [AddGroup.FG Γ] (hΓ : Module.rank ℤ Γ = (2 : Cardinal))
    {F : Finset Γ} (h0 : (0 : Γ) ∈ F) {A : Set Γ} (hA : IsCoTile (F : Set Γ) A) :
    IsPiecewiseKPeriodic 1 ((torsionPart F : Set Γ) + A) := by
  classical
  obtain ⟨T, _, _, ⟨e⟩⟩ := fg_rank_two_equiv_z2_prod_finite Γ hΓ
  let F' : Finset ((Fin 2 → ℤ) × T) := F.image e.symm
  let A' : Set ((Fin 2 → ℤ) × T) := e.symm '' A
  have h0' : (0 : (Fin 2 → ℤ) × T) ∈ F' :=
    Finset.mem_image.mpr ⟨0, h0, map_zero e.symm⟩
  have hA' : IsCoTile (F' : Set ((Fin 2 → ℤ) × T)) A' := isCoTile_image_addEquiv e.symm hA
  obtain ⟨Λ, hΛ_fin, hΛ_per⟩ := exists_finiteIndex_torsionConv_isKPeriodicOnCoset h0' hA'
  let S' : Set ((Fin 2 → ℤ) × T) := (torsionPart F' : Set ((Fin 2 → ℤ) × T)) + A'
  have hconv_eq : finsetIndConv (torsionPart F')
      (Set.indicator A' (1 : ((Fin 2 → ℤ) × T) → ℤ)) =
      Set.indicator S' (1 : ((Fin 2 → ℤ) × T) → ℤ) :=
    finsetIndConv_subset_eq_indicator_add (fun _ hx ↦ (mem_torsionPart_iff.mp hx).1) hA'
  let Λ_prod : AddSubgroup ((Fin 2 → ℤ) × T) := Λ.prod ⊥
  have hΛ_prod_fin : Λ_prod.FiniteIndex := by
    have _ : Finite ((Fin 2 → ℤ) ⧸ Λ) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hΛ_fin
    let φ : ((Fin 2 → ℤ) ⧸ Λ) × T → ((Fin 2 → ℤ) × T) ⧸ Λ_prod :=
      fun q ↦ QuotientAddGroup.mk (Quotient.out q.1, q.2)
    refine AddSubgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective φ fun q ↦ ?_)
    obtain ⟨⟨x, s⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨(QuotientAddGroup.mk x, s), QuotientAddGroup.eq_iff_sub_mem.mpr
      ⟨QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _), by simp⟩⟩
  have hS'_pw : IsPiecewiseKPeriodic 1 S' := by
    refine isPiecewiseKPeriodic_of_indicator_isKPeriodicOnCoset hΛ_prod_fin fun ⟨u, s⟩ ↦ ?_
    obtain ⟨L, hLΛ, hLrank, hLper⟩ := isKPeriodicOnCoset_iff.mp (hΛ_per s u)
    let L_prod : AddSubgroup ((Fin 2 → ℤ) × T) := L.prod ⊥
    have hL_prod_rank : ((1 : ℕ) : Cardinal) ≤ Module.rank ℤ L_prod := by
      let eL : L ≃ₗ[ℤ] L_prod :=
        { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.2, rfl⟩⟩, invFun := fun y ↦ ⟨y.1.1, y.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨_, t⟩, _, ht⟩ ↦ by have ht0 : t = 0 := ht; subst ht0; rfl
          map_add' := fun _ _ ↦ by ext <;> simp
          map_smul' := fun _ _ ↦ by ext <;> simp }
      rw [← eL.rank_eq]; exact hLrank
    refine isKPeriodicOnCoset_iff.mpr
      ⟨L_prod, fun _ ⟨hx, ht⟩ ↦ ⟨hLΛ hx, ht⟩, hL_prod_rank, fun ⟨x, t⟩ hxt ⟨l, r⟩ hlr ↦ ?_⟩
    have ht_eq : t = s := sub_eq_zero.mp hxt.2
    have hr_eq : r = 0 := hlr.2
    subst ht_eq hr_eq
    have hcast : ∀ y : (Fin 2 → ℤ) × T,
        Set.indicator S' (1 : ((Fin 2 → ℤ) × T) → ℝ) y =
        ((Set.indicator S' (1 : ((Fin 2 → ℤ) × T) → ℤ) y : ℤ) : ℝ) := fun y ↦ by
      by_cases hy : y ∈ S' <;> simp [hy]
    change Set.indicator S' (1 : ((Fin 2 → ℤ) × T) → ℝ) (x + l, t + 0) = _
    rw [add_zero, hcast, hcast]
    have hstep := hLper x hxt.1 l hlr.1
    rw [hconv_eq] at hstep
    exact_mod_cast hstep
  have himg : e '' S' = (torsionPart F : Set Γ) + A := by
    ext z
    simp only [S', Set.mem_image, Set.mem_add]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨y, hy, a, ha, rfl⟩, rfl⟩
      rw [torsionPart_image_addEquiv] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      obtain ⟨a₀, ha₀, rfl⟩ := ha
      exact ⟨y₀, Finset.mem_coe.mpr hy₀, a₀, ha₀, by simp⟩
    · rintro ⟨y₀, hy₀, a₀, ha₀, rfl⟩
      refine ⟨e.symm y₀ + e.symm a₀, ⟨e.symm y₀, ?_, e.symm a₀, ⟨a₀, ha₀, rfl⟩, rfl⟩, by simp⟩
      rw [torsionPart_image_addEquiv]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y₀, Finset.mem_coe.mp hy₀, rfl⟩)
  rw [← himg]
  exact isPiecewiseKPeriodic_image_addEquiv e hS'_pw

/-- For any finitely generated abelian group `Γ` of `ℤ`-rank `2`, any finite subset `F ⊆ Γ`,
and any co-tile `A` of `F`, the sumset `F^Tor + A` is piecewise `1`-periodic. -/
theorem torsionPart_add_coTile_isPiecewiseKPeriodic {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]
    (hΓ : Module.rank ℤ Γ = (2 : Cardinal)) {F : Finset Γ} {A : Set Γ}
    (hA : IsCoTile (F : Set Γ) A) :
    IsPiecewiseKPeriodic 1 ((torsionPart F : Set Γ) + A) := by
  classical
  by_cases hne : (torsionPart F).Nonempty
  · obtain ⟨t₀, ht₀⟩ := hne
    obtain ⟨ht₀F, ht₀_tor⟩ := mem_torsionPart_iff.mp ht₀
    let F' : Finset Γ := F.image (· - t₀)
    let A' : Set Γ := (· + t₀) '' A
    have h0' : (0 : Γ) ∈ F' := Finset.mem_image.mpr ⟨t₀, ht₀F, sub_self t₀⟩
    have hA' : IsCoTile (F' : Set Γ) A' := by
      have hF'eq : (F' : Set Γ) = (· - t₀) '' (F : Set Γ) := by simp [F']
      rw [hF'eq, isCoTile_iff_existsUnique]
      intro x
      obtain ⟨⟨⟨f, hf⟩, ⟨a, ha⟩⟩, hfa, huniq⟩ := isCoTile_iff_existsUnique.mp hA x
      refine ⟨⟨⟨f - t₀, f, hf, rfl⟩, ⟨a + t₀, a, ha, rfl⟩⟩, by dsimp; abel_nf; exact hfa, ?_⟩
      rintro ⟨⟨_, f₁, hf₁, rfl⟩, ⟨_, a₁, ha₁, rfl⟩⟩ h1
      dsimp only at h1
      have hpair : (⟨⟨f₁, hf₁⟩, ⟨a₁, ha₁⟩⟩ : ↥(F : Set Γ) × ↥A) = ⟨⟨f, hf⟩, ⟨a, ha⟩⟩ :=
        huniq ⟨⟨f₁, hf₁⟩, ⟨a₁, ha₁⟩⟩ (by
          calc f₁ + a₁ = f₁ - t₀ + (a₁ + t₀) := by abel
            _ = x := h1)
      have hf1 : f₁ = f := congrArg (fun p ↦ p.1.1) hpair
      have ha1 : a₁ = a := congrArg (fun p ↦ p.2.1) hpair
      subst hf1 ha1; rfl
    have hsum_eq : (torsionPart F' : Set Γ) + A' = (torsionPart F : Set Γ) + A := by
      ext z
      simp only [Set.mem_add, Finset.mem_coe, mem_torsionPart_iff, F', A', Finset.mem_image,
        Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨⟨f, hfF, rfl⟩, hftor⟩, _, ⟨a, haA, rfl⟩, rfl⟩
        have hfor : IsOfFinAddOrder f := by
          have hmem : (f - t₀) + t₀ ∈ AddCommGroup.torsion Γ :=
            (AddCommGroup.torsion Γ).add_mem hftor ht₀_tor
          rw [sub_add_cancel] at hmem
          exact hmem
        exact ⟨f, ⟨hfF, hfor⟩, a, haA, by abel⟩
      · rintro ⟨f, ⟨hfF, hfor⟩, a, haA, rfl⟩
        have hftor : IsOfFinAddOrder (f - t₀) :=
          (AddCommGroup.torsion Γ).sub_mem hfor ht₀_tor
        exact ⟨f - t₀, ⟨⟨f, hfF, rfl⟩, hftor⟩, a + t₀, ⟨a, haA, rfl⟩, by abel⟩
    rw [← hsum_eq]
    exact torsionPart_add_coTile_isPiecewiseKPeriodic_of_zero_mem hΓ h0' hA'
  · have hemp : torsionPart F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.coe_empty, Set.empty_add]
    exact isPiecewiseKPeriodic_iff.mpr
      ⟨0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩

/-- **Dichotomy for finite tiles in `ℤ² × (ℤ/pℤ)`**: for a prime `p` and any finite subset
`F ⊆ (Fin 2 → ℤ) × ZMod p`, either every co-tile of `F` is piecewise `1`-periodic, or `F` is a
product `F_tilde ×ˢ Finset.univ` for some finite subset `F_tilde ⊆ Fin 2 → ℤ`. -/
theorem tiling_z2_times_zmod_prime {p : ℕ} [Fact p.Prime]
    (F : Finset ((Fin 2 → ℤ) × ZMod p)) :
    (∀ A : Set ((Fin 2 → ℤ) × ZMod p),
      IsCoTile (F : Set ((Fin 2 → ℤ) × ZMod p)) A → IsPiecewiseKPeriodic 1 A) ∨
    ∃ F_tilde : Finset (Fin 2 → ℤ), F = F_tilde ×ˢ Finset.univ := by
  classical
  by_cases hprod : ∃ F_tilde : Finset (Fin 2 → ℤ), F = F_tilde ×ˢ Finset.univ
  · exact Or.inr hprod
  · refine Or.inl fun A hA ↦ ?_
    have hne_prod : F ≠ (F.image Prod.fst) ×ˢ (Finset.univ : Finset (ZMod p)) :=
      fun heq ↦ hprod ⟨F.image Prod.fst, heq⟩
    have hsub_prod : F ⊆ (F.image Prod.fst) ×ˢ (Finset.univ : Finset (ZMod p)) := fun x hx ↦
      Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_univ x.2⟩
    have hssub : F ⊂ (F.image Prod.fst) ×ˢ (Finset.univ : Finset (ZMod p)) :=
      lt_of_le_of_ne hsub_prod hne_prod
    obtain ⟨⟨x₀, t₀⟩, hxt₀_in, hxt₀_not⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨f₀, hf₀F, hf₀_fst⟩ := Finset.mem_image.mp (Finset.mem_product.mp hxt₀_in).1
    let F' : Finset ((Fin 2 → ℤ) × ZMod p) := F.image (· - f₀)
    have h0' : (0 : (Fin 2 → ℤ) × ZMod p) ∈ F' :=
      Finset.mem_image.mpr ⟨f₀, hf₀F, sub_self f₀⟩
    have hA' : IsCoTile (F' : Set ((Fin 2 → ℤ) × ZMod p)) A := isCoTile_image_sub hA f₀
    let F₀ : Finset (ZMod p) := (torsionPart F').image Prod.snd
    have htor_eq : torsionPart F' = ({0} : Finset (Fin 2 → ℤ)) ×ˢ F₀ := by
      ext ⟨x, s⟩
      simp only [mem_torsionPart_iff, isOfFinAddOrder_pi_int_prod_finite_iff, Finset.mem_product,
        Finset.mem_singleton, F₀, Finset.mem_image]
      refine ⟨fun ⟨hmem, hx0⟩ ↦ ⟨hx0, ⟨(x, s), ⟨hmem, hx0⟩, rfl⟩⟩, ?_⟩
      rintro ⟨rfl, ⟨⟨y, s'⟩, ⟨hmem, hy0⟩, hs'⟩⟩
      dsimp only at hy0 hs'
      subst hy0 hs'
      exact ⟨hmem, rfl⟩
    have hF₀_ne : F₀.Nonempty :=
      ⟨0, Finset.mem_image.mpr ⟨0, mem_torsionPart_iff.mpr ⟨h0', IsOfFinAddOrder.zero⟩, rfl⟩⟩
    have hF₀_proper : F₀ ≠ Finset.univ := fun huniv ↦ hxt₀_not <| by
      have hmem : t₀ - f₀.2 ∈ F₀ := huniv ▸ Finset.mem_univ _
      obtain ⟨y, hy_tor, hy_snd⟩ := Finset.mem_image.mp hmem
      obtain ⟨hyF', hy_fst⟩ := (mem_torsionPart_iff.mp hy_tor).1,
        (isOfFinAddOrder_pi_int_prod_finite_iff y).mp (mem_torsionPart_iff.mp hy_tor).2
      obtain ⟨z, hzF, hzf₀⟩ := Finset.mem_image.mp hyF'
      have hz1 : z.1 = x₀ := by
        have h1 : z.1 - f₀.1 = 0 := by rw [← Prod.fst_sub, hzf₀, hy_fst]
        dsimp only at hf₀_fst
        rw [← hf₀_fst]; exact sub_eq_zero.mp h1
      have hz2 : z.2 = t₀ := by
        have h2 : z.2 - f₀.2 = t₀ - f₀.2 := by rw [← Prod.snd_sub, hzf₀]; exact hy_snd
        exact sub_left_inj.mp h2
      have hz_eq : z = (x₀, t₀) := Prod.ext hz1 hz2
      exact hz_eq ▸ hzF
    have hconv_eq : ∀ (x : Fin 2 → ℤ) (t : ZMod p),
        finsetIndConv (torsionPart F') (Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ)) (x, t) =
        ∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f) := fun x t ↦ by
      rw [htor_eq, finsetIndConv_apply, Finset.sum_product, Finset.sum_singleton]
      exact Finset.sum_congr rfl fun s _ ↦ by congr 1; ext <;> simp
    have hh01 : ∀ (x : Fin 2 → ℤ) (t : ZMod p),
        (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 0 ∨
        (∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) = 1 := fun x t ↦ by
      rw [← hconv_eq x t,
        finsetIndConv_subset_eq_indicator_add (fun _ hx ↦ (mem_torsionPart_iff.mp hx).1) hA']
      by_cases hx : (x, t) ∈ (torsionPart F' : Set _) + A <;> simp [hx]
    obtain ⟨Λ, hΛ_fin, hΛ_per⟩ := exists_finiteIndex_torsionConv_isKPeriodicOnCoset h0' hA'
    have hΛ_conv : ∃ Λ : AddSubgroup (Fin 2 → ℤ), Λ.FiniteIndex ∧
        ∀ (t : ZMod p) (u : Fin 2 → ℤ), IsKPeriodicOnCoset 1 Λ u
          (fun x ↦ ∑ f ∈ F₀, Set.indicator A (1 : ((Fin 2 → ℤ) × ZMod p) → ℤ) (x, t - f)) :=
      ⟨Λ, hΛ_fin, fun t u ↦ by
        simpa only [← hconv_eq _ t] using hΛ_per t u⟩
    exact piecewise_periodic_of_conv_zmod_prime hF₀_ne hF₀_proper hh01 hΛ_conv

/-- Every finite subset of `(Fin 2 → ℤ) × ZMod p` (`p` prime) that tiles `(Fin 2 → ℤ) × ZMod p`
admits a `2`-periodic co-tile. -/
theorem tilesPeriodically_z2_times_zmod_prime {p : ℕ} [Fact p.Prime]
    (F : Finset ((Fin 2 → ℤ) × ZMod p))
    (htile : Tiles (F : Set ((Fin 2 → ℤ) × ZMod p))) :
    TilesPeriodically 2 (F : Set ((Fin 2 → ℤ) × ZMod p)) := by
  classical
  obtain ⟨A, hA⟩ := tiles_iff.mp htile
  rcases tiling_z2_times_zmod_prime F with hpw | ⟨F_tilde, hF_eq⟩
  · have _ : Module.Finite ℤ ((Fin 2 → ℤ) × ZMod p) := inferInstance
    have _ : AddGroup.FG ((Fin 2 → ℤ) × ZMod p) := Module.Finite.iff_addGroup_fg.mp inferInstance
    have hrank : Module.rank ℤ ((Fin 2 → ℤ) × ZMod p) = (2 : Cardinal) :=
      rank_pi_int_prod_finite 2 (ZMod p)
    obtain ⟨A', hA'_co, hA'_per, _⟩ :=
      from_piecewise_periodic_to_periodic_fg hrank (fun _ : Fin 1 ↦ F)
        ⟨A, isJointCoTile_iff.mpr fun _ ↦ hA, hpw A hA⟩
    exact tilesPeriodically_iff.mpr ⟨A', isJointCoTile_iff.mp hA'_co 0, hA'_per⟩
  · let A_tilde : Set (Fin 2 → ℤ) := Prod.fst '' A
    have hAt : IsCoTile (F_tilde : Set (Fin 2 → ℤ)) A_tilde := by
      rw [isCoTile_coe_iff_existsUnique_mem]; intro m
      obtain ⟨⟨k, y⟩, ⟨hkyF, hmem⟩, huniq⟩ :=
        (isCoTile_coe_iff_existsUnique_mem.mp (hF_eq ▸ hA)) (m, (0 : ZMod p))
      refine ⟨k, ⟨(Finset.mem_product.mp hkyF).1, ⟨(m - k, -y), by simpa using hmem, rfl⟩⟩, ?_⟩
      rintro k' ⟨hk', ⟨⟨x, b'⟩, hb', hxk'⟩⟩
      dsimp only at hxk'
      have huniq' := huniq (k', -b')
        ⟨Finset.mem_product.mpr ⟨hk', Finset.mem_univ _⟩, by simpa [← hxk'] using hb'⟩
      exact congrArg Prod.fst huniq'
    obtain ⟨x₀, ⟨hx₀, _⟩, _⟩ := isCoTile_coe_iff_existsUnique_mem.mp hAt 0
    let F_tilde' : Finset (Fin 2 → ℤ) := F_tilde.image (· - x₀)
    have h0_ft : (0 : Fin 2 → ℤ) ∈ F_tilde' :=
      Finset.mem_image.mpr ⟨x₀, hx₀, sub_self x₀⟩
    have hAt' : IsCoTile (F_tilde' : Set (Fin 2 → ℤ)) A_tilde := isCoTile_image_sub hAt x₀
    have hstar : HasPropertyStar (d := 2) (fun _ : Fin 1 ↦ F_tilde') := by
      refine hasPropertyStar_iff.mpr ⟨isIndependentTileTuple_iff.mpr ⟨fun _ ↦ h0_ft, fun v hv ↦ ?_⟩,
        fun _ _ _ _ _ i hi ↦ by omega⟩
      exact Fintype.linearIndependent_iff.mpr fun c hc j ↦ by
        fin_cases j; rw [Fin.sum_univ_one] at hc
        exact (smul_eq_zero.mp hc).resolve_right (mem_puncturedTile_iff.mp (hv 0)).2
    obtain ⟨A_tilde', hAt'_co, hAt'_per⟩ :=
      property_star_admits_periodic_jointCoTile (d := 2) le_rfl hstar
        ⟨A_tilde, isJointCoTile_iff.mpr fun _ ↦ hAt'⟩
    have hAt_final : IsCoTile (F_tilde : Set (Fin 2 → ℤ)) A_tilde' := by
      have heq : F_tilde'.image (· - (-x₀)) = F_tilde := by
        ext x; simp only [F_tilde', Finset.mem_image, sub_neg_eq_add]
        exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
          fun hx ↦ ⟨x - x₀, ⟨x, hx, rfl⟩, sub_add_cancel x x₀⟩⟩
      have hco := isCoTile_image_sub (isJointCoTile_iff.mp hAt'_co 0) (-x₀)
      rwa [heq] at hco
    let A_prod : Set ((Fin 2 → ℤ) × ZMod p) := A_tilde' ×ˢ {(0 : ZMod p)}
    refine tilesPeriodically_iff.mpr ⟨A_prod, ?_, ?_⟩
    · rw [hF_eq, isCoTile_coe_iff_existsUnique_mem]
      intro ⟨m, z⟩
      obtain ⟨k, ⟨hk, hmk⟩, huniq⟩ := isCoTile_coe_iff_existsUnique_mem.mp hAt_final m
      refine ⟨(k, z), ⟨Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, ⟨hmk, by simp⟩⟩, ?_⟩
      rintro ⟨k', y'⟩ ⟨hk'F, hmk', hy'⟩
      have hk_eq : k' = k := huniq k' ⟨(Finset.mem_product.mp hk'F).1, hmk'⟩
      have hy_eq : y' = z := (sub_eq_zero.mp (Set.mem_singleton_iff.mp hy')).symm
      exact Prod.ext hk_eq hy_eq
    · obtain ⟨L, hLrank, hLper⟩ := isKPeriodicSet_iff.mp hAt'_per
      let L_prod : AddSubgroup ((Fin 2 → ℤ) × ZMod p) := L.prod ⊥
      have hL_prod_rank : ((2 : ℕ) : Cardinal) ≤ Module.rank ℤ L_prod := by
        let eL : L ≃ₗ[ℤ] L_prod :=
          { toFun := fun x ↦ ⟨(x.1, 0), ⟨x.2, rfl⟩⟩, invFun := fun y ↦ ⟨y.1.1, y.2.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun ⟨⟨_, t⟩, _, ht⟩ ↦ by have ht0 : t = 0 := ht; subst ht0; rfl
            map_add' := fun _ _ ↦ by ext <;> simp
            map_smul' := fun _ _ ↦ by ext <;> simp }
        rw [← eL.rank_eq]; exact hLrank
      refine isKPeriodicSet_iff.mpr ⟨L_prod, hL_prod_rank, add_coe_eq_self_iff.mpr ?_⟩
      rintro ⟨x, t⟩ ⟨l, r⟩ ⟨hl, hr⟩
      have hr0 : r = 0 := hr; subst hr0
      simp only [A_prod, Set.mem_prod, Set.mem_singleton_iff, Prod.mk_add_mk, add_zero]
      exact and_congr_left fun _ ↦ add_coe_eq_self_iff.mp hLper x l hl

end MainResults

end Papers.arxiv_2301_11255
