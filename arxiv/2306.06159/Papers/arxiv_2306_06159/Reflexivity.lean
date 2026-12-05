module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.Defs

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Exposed

/-!
# Valid Primitive Hyperplanes and the Reflexivity Characterization

Formalizes the reflexive polytope hyperplane uniqueness and existence theorems together with the
lattice-distance characterization of reflexivity from Section 2.1 and Appendix A of
Berglund–He–Heyes–Hirst–Jejjala–Lukas, *New Calabi--Yau Manifolds from Genetic Algorithms*
(`arXiv:2306.06159v1`), under standard Lean axioms:

* `affineDim_eq_of_zero_int`, `zero_notMem_extremePoints_of_mem_interior`,
  `extremePoint_dualPolar_yields_facet`: interior-origin full dimensionality and dual-polar
  extreme-point facet correspondence.
* `isValidPrimitiveHyperplane_unique`, `facetDistance_eq_of_isValidPrimitiveHyperplane`,
  `exists_validPrimitiveHyperplane_of_facet`: uniqueness and positive-integer existence of valid
  primitive supporting hyperplanes for facets of lattice polytopes with `0` in their interior.
* `isReflexivePolytope_iff_hasIP_and_facetDistance_one`: a lattice polytope is reflexive iff it
  satisfies the IP property and every facet has lattice distance `1` from the origin.
-/

public section

open Set Toric.Duality Toric.Examples
open TauCeti.Toric hiding IsExposed.eq_latticePolytope_filter
  affineDim_add_affineDim_dualFace_add_one dualFace finite_isExposed_latticePolytope
  isExposed_dualFace isIntegralLattice_stdIncl mem_primalFace primalFace primalFace_dualFace
  stdIncl stdIncl_apply
open scoped Pointwise

namespace Papers.arxiv_2306_06159

section ReflexiveHyperplanes

/-- If `0` lies in the interior of `Δ : Set (StrongDual ℝ (Fin n → ℝ))`, then `Δ` is
full-dimensional (`affineDim Δ = n`). -/
theorem affineDim_eq_of_zero_int {n : ℕ} {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (h0 : (0 : StrongDual ℝ (Fin n → ℝ)) ∈ interior Δ) : affineDim Δ = n := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have htop : affineSpan ℝ Δ = ⊤ := by
    rw [eq_top_iff]; intro x _
    by_cases hx : x = 0
    · subst hx; exact subset_affineSpan ℝ Δ (interior_subset h0)
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let t : ℝ := (r / 2) / ‖x‖
      have ht : 0 < t := by positivity
      have htx : t • x ∈ Δ := hball (by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_cancel₀ _ hp.ne']; linarith)
      have hsub := vsub_mem_vectorSpan ℝ htx (interior_subset h0)
      rw [vsub_eq_sub, sub_zero] at hsub
      have hdir : x ∈ (affineSpan ℝ Δ).direction := by
        rw [direction_affineSpan]
        simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ Δ).smul_mem t⁻¹ hsub
      simpa [vadd_eq_add] using
        AffineSubspace.vadd_mem_of_mem_direction hdir (subset_affineSpan ℝ Δ (interior_subset h0))
  let hi := isIntegralLattice_stdIncl n
  have heq := affineDim_eq_latticeRank_of_affineSpan_eq_top
    (isIntegralLattice_dualCharacter hi) htop
  rw [heq, latticeRank_dualCharacter hi, latticeRank_def, hi.finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private noncomputable def facetRes (n : ℕ) (F : Set (StrongDual ℝ (Fin n → ℝ))) :
    (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (vectorSpan ℝ F) where
  toFun v := { toFun := fun x ↦ x.1 v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  map_add' _ _ := by ext ⟨_, _⟩; simp
  map_smul' _ _ := by ext ⟨_, _⟩; simp

private theorem mem_facetAnnihilator_of_const {n : ℕ} {F : Set (StrongDual ℝ (Fin n → ℝ))}
    {v : Fin n → ℝ} {c : ℝ} (hF : ∀ x ∈ F, x v = c) : v ∈ LinearMap.ker (facetRes n F) := by
  rw [LinearMap.mem_ker]; ext ⟨w, hw⟩; change w v = 0
  have hle : vectorSpan ℝ F ≤ LinearMap.ker (evalStrongDual (Fin n → ℝ) v).toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [evalStrongDual_apply, hF a ha, hF b hb]
  exact hle hw

private theorem exists_smul_of_facetAnnihilator {n : ℕ} {F : Set (StrongDual ℝ (Fin n → ℝ))}
    (hdim : affineDim F + 1 = n) {v₁ v₂ : Fin n → ℝ}
    (hv₁ : v₁ ∈ LinearMap.ker (facetRes n F)) (hne₁ : v₁ ≠ 0)
    (hv₂ : v₂ ∈ LinearMap.ker (facetRes n F)) : ∃ α : ℝ, v₂ = α • v₁ := by
  have hrange : LinearMap.range (facetRes n F) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro f
    obtain ⟨W', hW'⟩ := Submodule.exists_isCompl (vectorSpan ℝ F)
    let p := (vectorSpan ℝ F).projectionOnto W' hW'
    refine ⟨(evalStrongDual (Fin n → ℝ)).symm (f.comp p).toContinuousLinearMap, ?_⟩
    ext ⟨x, hx⟩
    change x ((evalStrongDual (Fin n → ℝ)).symm (f.comp p).toContinuousLinearMap) = f ⟨x, hx⟩
    rw [apply_evalStrongDual_symm]
    change f (p (⟨x, hx⟩ : vectorSpan ℝ F)) = f ⟨x, hx⟩
    rw [Submodule.projectionOnto_apply_left]
  have hrk := LinearMap.finrank_range_add_finrank_ker (facetRes n F)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq, ← affineDim_def,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
  obtain ⟨α, hα⟩ := _root_.exists_smul_eq_of_finrank_eq_one (by omega :
      Module.finrank ℝ (LinearMap.ker (facetRes n F)) = 1)
    (show (⟨v₁, hv₁⟩ : LinearMap.ker (facetRes n F)) ≠ 0 from
      fun h ↦ hne₁ (congrArg Subtype.val h)) ⟨v₂, hv₂⟩
  exact ⟨α, (congrArg Subtype.val hα).symm⟩

private theorem primitive_eq_of_smul_pos {n : ℕ} {u₁ u₂ : Fin n → ℤ}
    (hu₁ : TauCeti.IsPrimitive u₁) (hu₂ : TauCeti.IsPrimitive u₂) {α : ℝ} (hα : 0 < α)
    (h : stdIncl n u₂ = α • stdIncl n u₁) : u₁ = u₂ := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, u₁ j₀ ≠ 0 := Function.ne_iff.mp hu₁.ne_zero
  let b : ℤ := |u₁ j₀|; let a : ℤ := |u₂ j₀|; have hb_pos : 0 < b := abs_pos.mpr hj₀
  have hba : (a : ℝ) = α * (b : ℝ) := by
    have h0 := congrFun h j₀; simp only [Pi.smul_apply, smul_eq_mul, stdIncl_apply] at h0
    have ha : (a : ℝ) = |α * (u₁ j₀ : ℝ)| := by push_cast [a]; rw [← h0]
    rw [ha, abs_mul, abs_of_pos hα]; push_cast [b]; rfl
  have ha_pos : 0 < a := by
    exact_mod_cast (by rw [hba]; exact mul_pos hα (by exact_mod_cast hb_pos) : (0 : ℝ) < a)
  have hvec : b • u₂ = a • u₁ := by
    ext k; refine Int.cast_injective (α := ℝ) ?_
    have h0 := congrFun h k
    simp only [Pi.smul_apply, smul_eq_mul, stdIncl_apply, Int.cast_mul] at h0 ⊢
    rw [hba]; linear_combination (b : ℝ) * h0
  obtain ⟨f, hf⟩ := TauCeti.isPrimitive_def.mp hu₁
  obtain ⟨g, hg⟩ := TauCeti.isPrimitive_def.mp hu₂
  have hbdvd : b ∣ a := ⟨f u₂, by
    have h1 := (congrArg f hvec).symm
    rw [map_zsmul, map_zsmul, hf, zsmul_eq_mul, zsmul_eq_mul, mul_one] at h1; exact h1⟩
  have hadvd : a ∣ b := ⟨g u₁, by
    have h1 := congrArg g hvec
    rw [map_zsmul, map_zsmul, hg, zsmul_eq_mul, zsmul_eq_mul, mul_one] at h1; exact h1⟩
  rw [Int.dvd_antisymm ha_pos.le hb_pos.le hadvd hbdvd] at hvec
  ext k; exact (mul_left_cancel₀ hb_pos.ne' (congrFun hvec k)).symm

/-- Uniqueness of the valid primitive hyperplane `(u, d)` for a facet `F ∈ facetsOf Δ`. -/
theorem isValidPrimitiveHyperplane_unique {n : ℕ}
    {Δ F : Set (StrongDual ℝ (Fin n → ℝ))} (hF : F ∈ facetsOf Δ)
    {u₁ u₂ : Fin n → ℤ} {d₁ d₂ : ℝ}
    (h₁ : IsValidPrimitiveHyperplane Δ F u₁ d₁)
    (h₂ : IsValidPrimitiveHyperplane Δ F u₂ d₂) :
    u₁ = u₂ ∧ d₁ = d₂ := by
  rw [mem_facetsOf] at hF; obtain ⟨_, ⟨xF, hxF⟩, hdim⟩ := hF
  rw [isValidPrimitiveHyperplane_def] at h₁ h₂
  obtain ⟨hu₁, hle₁, hF₁, _⟩ := h₁; obtain ⟨hu₂, _, hF₂, x₀₂, hx₀₂, hlt₂⟩ := h₂
  have hker : ∀ u d, F = {x ∈ Δ | x (stdIncl n u) = d} →
      stdIncl n u ∈ LinearMap.ker (facetRes n F) :=
    fun u d hFu ↦ mem_facetAnnihilator_of_const fun x hx ↦ (hFu ▸ hx).2
  have hne₁ : stdIncl n u₁ ≠ 0 := fun h0 ↦
    hu₁.ne_zero ((isIntegralLattice_stdIncl n).injective (by simpa using h0))
  obtain ⟨α, hα_eq⟩ := exists_smul_of_facetAnnihilator hdim (hker u₁ d₁ hF₁) hne₁ (hker u₂ d₂ hF₂)
  have hxF₁ := (hF₁ ▸ hxF).2; have hxF₂ := (hF₂ ▸ hxF).2
  have hprod : 0 < α * (d₁ - x₀₂ (stdIncl n u₁)) := by
    have h1 := congrArg (xF ·) hα_eq; have h2 := congrArg (x₀₂ ·) hα_eq
    simp only [map_smul, smul_eq_mul] at h1 h2; rw [hxF₂, hxF₁] at h1; linarith
  have hu_eq : u₁ = u₂ :=
    primitive_eq_of_smul_pos hu₁ hu₂ (by nlinarith [sub_nonneg.mpr (hle₁ x₀₂ hx₀₂)]) hα_eq
  exact ⟨hu_eq, by rw [← hxF₁, ← hxF₂, hu_eq]⟩

/-- For a facet `F ∈ facetsOf Δ` admitting a valid primitive hyperplane `(u, d)`, `facetDistance`
equals `d`. -/
theorem facetDistance_eq_of_isValidPrimitiveHyperplane {n : ℕ}
    {Δ F : Set (StrongDual ℝ (Fin n → ℝ))} (hF : F ∈ facetsOf Δ)
    {u : Fin n → ℤ} {d : ℝ} (h : IsValidPrimitiveHyperplane Δ F u d) :
    facetDistance Δ F = d := by
  rw [facetDistance_def]; split_ifs with hex
  · exact (isValidPrimitiveHyperplane_unique hF hex.choose_spec.choose_spec h).2
  · exact absurd ⟨u, d, h⟩ hex

/-- Every facet of a lattice polytope `Δ` with `0 ∈ interior Δ` has a valid primitive supporting
hyperplane `(u, d)` with `d` a positive integer. -/
theorem exists_validPrimitiveHyperplane_of_facet {n : ℕ}
    {Δ F : Set (StrongDual ℝ (Fin n → ℝ))}
    (hΔ : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ)
    (h0 : (0 : StrongDual ℝ (Fin n → ℝ)) ∈ interior Δ) (hF : F ∈ facetsOf Δ) :
    ∃ (u : Fin n → ℤ) (d : ℝ),
      IsValidPrimitiveHyperplane Δ F u d ∧ 0 < d ∧ ∃ k : ℕ, 0 < k ∧ d = (k : ℝ) := by
  classical
  let hi := isIntegralLattice_stdIncl n
  rw [mem_facetsOf] at hF; obtain ⟨hF_exp, hF_ne, hdim⟩ := hF; obtain ⟨T, hT⟩ := hΔ
  let T_F := T.filter (fun m ↦ dualCharacter hi m ∈ F)
  have hF_eq : F = latticePolytope (dualCharacter hi) T_F :=
    IsExposed.eq_latticePolytope_filter (dualCharacter hi) T (hT ▸ hF_exp)
  have hTF_ne : T_F.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, latticePolytope_empty] at hF_eq; exact Set.not_nonempty_iff_eq_empty.mpr hF_eq hF_ne
  obtain ⟨m₀, hm₀⟩ := hTF_ne
  let W := vectorSpan ℝ F
  let S_diff : Set (StrongDual ℝ (Fin n → ℝ)) := (fun m ↦ dualCharacter hi (m - m₀)) '' T_F
  have hW_span : Submodule.span ℝ S_diff = W := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨m, hm, rfl⟩
      have hs := vsub_mem_vectorSpan ℝ
        (hF_eq ▸ mem_latticePolytope_of_mem hm) (hF_eq ▸ mem_latticePolytope_of_mem hm₀)
      rwa [vsub_eq_sub, ← map_sub] at hs
    · dsimp only [W]; rw [← direction_affineSpan, hF_eq, latticePolytope_def,
        affineSpan_convexHull, direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨m₁, hm₁, rfl⟩, _, ⟨m₂, hm₂, rfl⟩, rfl⟩
      dsimp only; rw [vsub_eq_sub, show dualCharacter hi m₁ - dualCharacter hi m₂ =
        dualCharacter hi (m₁ - m₀) - dualCharacter hi (m₂ - m₀) by simp [map_sub]]
      exact Submodule.sub_mem _
        (Submodule.subset_span ⟨m₁, hm₁, rfl⟩) (Submodule.subset_span ⟨m₂, hm₂, rfl⟩)
  let S_W : Set W := {w : W | w.1 ∈ S_diff}
  have hSW_top : ⊤ ≤ Submodule.span ℝ S_W := fun ⟨w, hw⟩ _ ↦ by
    have hmap : (Submodule.span ℝ S_W).map W.subtype = Submodule.span ℝ S_diff := by
      rw [Submodule.map_span]; congr 1; ext y
      simp only [mem_image, Submodule.coe_subtype, mem_ofPred_eq, S_W]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz,
        fun hy ↦ ⟨⟨y, hW_span ▸ Submodule.subset_span hy⟩, hy, rfl⟩⟩
    obtain ⟨w', hw', hw'_eq⟩ := Submodule.mem_map.mp (hmap ▸ hW_span ▸ hw)
    rwa [← (Subtype.ext hw'_eq : w' = ⟨w, hw⟩)]
  let b := Module.Basis.ofSpan hSW_top
  have hfin_b := b.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 ℝ W)
  let _ := @Fintype.ofFinite _ hfin_b
  have hcard_b := (Module.finrank_eq_card_basis b).symm
  have hb_diff : ∀ k, (b k).1 ∈ S_diff := fun k ↦ Module.Basis.ofSpan_subset hSW_top ⟨k, rfl⟩
  let w_k := fun k ↦ (stdDotCharEquiv n).symm ((hb_diff k).choose - m₀)
  have hw_k_eq : ∀ k, dualCharacter hi (stdDotChar (w_k k)) = (b k).1 := fun k ↦ by
    rw [← stdDotCharEquiv_apply n (w_k k)]; dsimp only [w_k]
    rw [(stdDotCharEquiv n).apply_symm_apply]; exact (hb_diff k).choose_spec.2
  let L_Q : (Fin n → ℚ) →ₗ[ℚ] (_ → ℚ) :=
    { toFun := fun q k ↦ ∑ j : Fin n, (w_k k j : ℚ) * q j
      map_add' := fun _ _ ↦ by ext k; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r q ↦ by
        ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker_ne : LinearMap.ker L_Q ≠ ⊥ := fun hbot ↦ by
    have hrk := LinearMap.finrank_range_add_finrank_ker L_Q
    rw [hbot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrk
    have hle : Module.finrank ℚ (LinearMap.range L_Q) ≤ n - 1 := by
      have h1 := Submodule.finrank_le (LinearMap.range L_Q)
      rw [Module.finrank_fintype_fun_eq_card, hcard_b, ← affineDim_def] at h1; omega
    omega
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let D : ℕ := ∏ j : Fin n, (q j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ ↦ (q j).pos
  let z : Fin n → ℤ := fun j ↦ (q j).num * ((D / (q j).den : ℕ) : ℤ)
  have hz_rat : ∀ j : Fin n, (z j : ℚ) = (D : ℚ) * q j := fun j ↦ by
    have hdvd : (q j).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hden_ne : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).den_nz
    simp only [z, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden_ne, ← Rat.mul_den_eq_num]; field_simp
  have hz_ne : z ≠ 0 := fun hz0 ↦ hq_ne (by
    ext j; have h0 := hz_rat j; rw [hz0, Pi.zero_apply, Int.cast_zero, eq_comm] at h0
    exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  obtain ⟨d₀, u₀, hd₀_pos, hu₀_prim, hzu₀⟩ := TauCeti.exists_eq_zsmul_isPrimitive hz_ne
  have hu₀_ann : ∀ k, stdDotChar (w_k k) u₀ = 0 := fun k ↦ by
    have hz_ann : ∑ j : Fin n, w_k k j * z j = 0 := by
      have hQ : ((∑ j : Fin n, w_k k j * z j : ℤ) : ℚ) = 0 := by
        push_cast
        have hq0 := congrFun (LinearMap.mem_ker.mp hq_ker) k
        simp only [L_Q, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hq0
        simp_rw [hz_rat, ← mul_assoc, mul_comm _ (D : ℚ), mul_assoc, ← Finset.mul_sum, hq0,
          mul_zero]
      exact_mod_cast hQ
    have hz_eq : ∑ j : Fin n, w_k k j * z j = d₀ * stdDotChar (w_k k) u₀ := by
      simp only [hzu₀, Pi.smul_apply, smul_eq_mul, stdDotChar_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hz_eq] at hz_ann
    exact (mul_eq_zero.mp hz_ann).resolve_left hd₀_pos.ne'
  have hu₀_ker : stdIncl n u₀ ∈ LinearMap.ker (facetRes n F) := by
    rw [LinearMap.mem_ker]; ext ⟨w, hw⟩; change w (stdIncl n u₀) = 0
    have hw_span : (⟨w, hw⟩ : W) ∈ Submodule.span ℝ (Set.range b) := by
      rw [b.span_eq]; exact Submodule.mem_top
    refine Submodule.span_induction (p := fun y _ ↦ y.1 (stdIncl n u₀) = 0) ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by simp [h1, h2]) (fun _ _ _ h ↦ by simp [h]) hw_span
    rintro _ ⟨k, rfl⟩; rw [← hw_k_eq k, dualCharacter_apply_lattice, hu₀_ann k, Int.cast_zero]
  obtain ⟨l, hl⟩ := hF_exp hF_ne; let v := (evalStrongDual (Fin n → ℝ)).symm l
  have hv_ker : v ∈ LinearMap.ker (facetRes n F) := by
    obtain ⟨xF, hxF⟩ := hF_ne
    exact mem_facetAnnihilator_of_const fun x hx ↦ by
      rw [apply_evalStrongDual_symm l x]
      exact le_antisymm ((hl ▸ hxF).2 x (hF_exp.subset hx))
        ((hl ▸ hx).2 xF (hF_exp.subset hxF))
  have h0_not_F : (0 : StrongDual ℝ (Fin n → ℝ)) ∉ F := fun h0F ↦ by
    have htop :=
      IsExposed.eq_of_mem_intrinsicInterior hF_exp h0F (interior_subset_intrinsicInterior h0)
    rw [htop, affineDim_eq_of_zero_int h0] at hdim; omega
  obtain ⟨xF, hxF⟩ := hF_ne; let c := l xF
  have hc_pos : 0 < c := by
    have hle : l 0 ≤ l xF := (hl ▸ hxF).2 0 (interior_subset h0)
    have hne : l 0 ≠ l xF := fun heq ↦ h0_not_F
      (hl ▸ ⟨interior_subset h0, fun y hy ↦ ((hl ▸ hxF).2 y hy).trans heq.symm.le⟩)
    simpa using lt_of_le_of_ne hle hne
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : xF v = 0 := by rw [hv0]; simp
    rw [apply_evalStrongDual_symm l xF] at h1; linarith
  obtain ⟨α₀, hα₀⟩ := exists_smul_of_facetAnnihilator hdim hv_ker hv_ne hu₀_ker
  have hα₀_ne : α₀ ≠ 0 := fun h0' ↦ by
    rw [h0', zero_smul] at hα₀; exact hu₀_prim.ne_zero (hi.injective (by simpa using hα₀))
  obtain ⟨u, α, hu_prim, hα_pos, hα_eq⟩ :
      ∃ (u : Fin n → ℤ) (α : ℝ), TauCeti.IsPrimitive u ∧ 0 < α ∧ stdIncl n u = α • v := by
    rcases lt_or_gt_of_ne hα₀_ne with hneg | hpos
    · exact ⟨-u₀, -α₀, hu₀_prim.neg, by linarith, by rw [map_neg, hα₀, neg_smul]⟩
    · exact ⟨u₀, α₀, hu₀_prim, hpos, hα₀⟩
  have hmF : dualCharacter hi m₀ ∈ F := hF_eq ▸ mem_latticePolytope_of_mem hm₀
  have hmu_eq : (dualCharacter hi m₀) (stdIncl n u) = α * c := by
    have h1 := congrArg ((dualCharacter hi m₀) ·) hα_eq
    have h2 : (dualCharacter hi m₀) v = c := by
      rw [apply_evalStrongDual_symm l (dualCharacter hi m₀)]
      exact le_antisymm ((hl ▸ hxF).2 _ (hF_exp.subset hmF))
        ((hl ▸ hmF).2 _ (hF_exp.subset hxF))
    simp only [map_smul, smul_eq_mul, h2] at h1; exact h1
  rw [dualCharacter_apply_lattice] at hmu_eq
  have hmu_pos : 0 < m₀ u := by
    exact_mod_cast (by rw [hmu_eq]; positivity : (0 : ℝ) < (m₀ u : ℝ))
  refine ⟨u, α * c, ?_, by positivity, (m₀ u).toNat, by omega, ?_⟩
  · rw [isValidPrimitiveHyperplane_def]
    refine ⟨hu_prim, fun x hx ↦ ?_, ?_, 0, interior_subset h0,
      by simp only [zero_apply]; positivity⟩
    · have h1 := (hl ▸ hxF).2 x hx; rw [← apply_evalStrongDual_symm l x] at h1
      have h2 := congrArg (x ·) hα_eq; simp only [map_smul, smul_eq_mul] at h2; nlinarith
    · ext x; simp only [mem_ofPred_eq]
      have h2 := congrArg (x ·) hα_eq; simp only [map_smul, smul_eq_mul] at h2
      refine ⟨fun hx ↦ ⟨hF_exp.subset hx, ?_⟩, fun ⟨hxΔ, hxeq⟩ ↦ ?_⟩
      · have h1 := le_antisymm ((hl ▸ hxF).2 x (hF_exp.subset hx))
          ((hl ▸ hx).2 xF (hF_exp.subset hxF))
        rw [← apply_evalStrongDual_symm l x] at h1; rw [h2, h1]
      · rw [hl]; refine ⟨hxΔ, fun y hy ↦ ?_⟩
        have hxv : l x = c := by
          rw [← apply_evalStrongDual_symm l x]; change x v = c; nlinarith
        exact ((hl ▸ hxF).2 y hy).trans hxv.symm.le
  · rw [← hmu_eq]; exact_mod_cast (Int.toNat_of_nonneg hmu_pos.le).symm

/-- If `0` lies in the interior of `P` in a nontrivial normed real vector space, then `0` is not
an extreme point of `P`. -/
theorem zero_notMem_extremePoints_of_mem_interior {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [Nontrivial W] {P : Set W} (h0 : (0 : W) ∈ interior P) :
    (0 : W) ∉ P.extremePoints ℝ := by
  intro h0_ext
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let t : ℝ := (r / 2) / ‖v‖; have ht : 0 < t := by positivity
  have hpm : ∀ s : ℝ, |s| = 1 → (s * t) • v ∈ P := fun s hs ↦ hball (by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
      abs_of_pos ht]
    dsimp [t]; rw [div_mul_cancel₀ _ hp.ne']; linarith)
  have hseg : (0 : W) ∈ openSegment ℝ ((1 * t) • v) (((-1) * t) • v) :=
    ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), by norm_num, by norm_num, by norm_num, by
      simp only [one_mul, neg_mul, neg_smul, smul_neg]; exact add_neg_cancel _⟩
  exact hv
    ((smul_eq_zero.mp (h0_ext.2 (hpm 1 (by simp)) (hpm (-1) (by simp)) hseg)).resolve_left
      (by simp [ht.ne']))

/-- Every extreme point `y` of the polar dual `dualPolar Δ` of a lattice polytope `Δ` defines a
facet `primalFace Δ {y}` of `Δ`. -/
theorem extremePoint_dualPolar_yields_facet {n : ℕ} [NeZero n]
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))} {T : Finset ((Fin n → ℤ) →+ ℤ)}
    (hΔ_eq : Δ = latticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) T)
    {y : Fin n → ℝ} (hy : y ∈ (dualPolar Δ).extremePoints ℝ) :
    primalFace Δ {y} ∈ facetsOf Δ := by
  classical
  let hi := isIntegralLattice_stdIncl n
  have hlat : IsLatticePolytope (dualCharacter hi) Δ := ⟨T, hΔ_eq⟩
  have hy_pol : y ∈ dualPolar Δ := extremePoints_subset hy
  have hy_ne : y ≠ 0 := by
    rintro rfl
    exact zero_notMem_extremePoints_of_mem_interior
      (zero_mem_interior_dualPolar_of_isBounded hlat.isBounded) hy
  let T_y := T.filter (fun m ↦ dualCharacter hi m y = -1)
  have hspan_top : Submodule.span ℝ (dualCharacter hi '' (T_y : Set _)) = ⊤ := by
    by_contra hne_top
    let S := Submodule.span ℝ (dualCharacter hi '' (T_y : Set _))
    obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
      by_contra h; push Not at h; exact hne_top (eq_top_iff.mpr fun x _ ↦ h x)
    let q := S.mkQ
    have hqz : q z ≠ 0 := by rwa [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    let bq := Module.Basis.ofVectorSpace ℝ (StrongDual ℝ (Fin n → ℝ) ⧸ S)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, bq.repr (q z) i₀ ≠ 0 := by
      by_contra h; push Not at h
      exact hqz (bq.repr.injective (Finsupp.ext fun i ↦ by simp [h i]))
    let f : StrongDual ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ := (bq.coord i₀).comp q
    have hne_f : f ≠ 0 := fun hf0 ↦ hi₀ (by simpa [f] using LinearMap.congr_fun hf0 z)
    let fC := f.toContinuousLinearMap; let w := (evalStrongDual (Fin n → ℝ)).symm fC
    have hw_ne : w ≠ 0 := fun hw0 ↦ hne_f (by
      ext x; change fC x = 0
      rw [← apply_evalStrongDual_symm fC x,
        show (evalStrongDual (Fin n → ℝ)).symm fC = w from rfl, hw0, map_zero])
    have hw_ann : ∀ m ∈ T_y, dualCharacter hi m w = 0 := fun m hm ↦ by
      rw [apply_evalStrongDual_symm fC]
      have hqm : q (dualCharacter hi m) = 0 :=
        LinearMap.mem_ker.mp (S.ker_mkQ.symm ▸ Submodule.subset_span ⟨m, hm, rfl⟩)
      change (bq.coord i₀) (q (dualCharacter hi m)) = 0; rw [hqm, map_zero]
    let T_out := T.filter (fun m ↦ dualCharacter hi m y ≠ -1)
    let K : ℕ := T_out.sup (fun m ↦ ⌈|dualCharacter hi m w| / (dualCharacter hi m y + 1)⌉₊)
    let M : ℝ := 1 + (K : ℝ)
    have hM_pos : 0 < M := by positivity
    let ε : ℝ := M⁻¹
    have hboth : ∀ s : ℝ, s = 1 ∨ s = -1 → y + (s * ε) • w ∈ dualPolar Δ := fun s hs ↦ by
      rw [hΔ_eq, latticePolytope_def, dualPolar_convexHull, mem_dualPolar]
      rintro _ ⟨m, hm, rfl⟩
      by_cases hm_y : dualCharacter hi m y = -1
      · rw [map_add, map_smul, smul_eq_mul, hm_y, hw_ann m (Finset.mem_filter.mpr ⟨hm, hm_y⟩),
          mul_zero, add_zero]
      · have hden : 0 < dualCharacter hi m y + 1 := by
          have hge := hy_pol _ (hΔ_eq ▸ mem_latticePolytope_of_mem hm)
          linarith [lt_of_le_of_ne hge (Ne.symm hm_y)]
        have hm_out : m ∈ T_out := Finset.mem_filter.mpr ⟨hm, hm_y⟩
        have hle_M : |dualCharacter hi m w| / (dualCharacter hi m y + 1) ≤ M := by
          have h1 := Nat.le_ceil (|dualCharacter hi m w| / (dualCharacter hi m y + 1))
          have h2 :
              (⌈|dualCharacter hi m w| / (dualCharacter hi m y + 1)⌉₊ : ℝ) ≤ (K : ℝ) := by
            exact_mod_cast Finset.le_sup (f := fun m ↦
              ⌈|dualCharacter hi m w| / (dualCharacter hi m y + 1)⌉₊) hm_out
          exact h1.trans (h2.trans (by dsimp [M]; linarith))
        rw [div_le_iff₀ hden] at hle_M
        have hmul : ε * |dualCharacter hi m w| ≤ dualCharacter hi m y + 1 := by
          dsimp [ε]; rw [inv_mul_le_iff₀ hM_pos]; exact hle_M
        have hε0 : 0 ≤ ε := inv_nonneg.mpr hM_pos.le
        have habs := abs_le.mp (le_refl |dualCharacter hi m w|)
        have h1 := mul_le_mul_of_nonneg_left habs.1 hε0
        have h2 := mul_le_mul_of_nonneg_left habs.2 hε0
        rw [map_add, map_smul, smul_eq_mul]
        rcases hs with rfl | rfl <;> linarith
    have hseg : y ∈ openSegment ℝ (y + (1 * ε) • w) (y + ((-1) * ε) • w) :=
      ⟨(2⁻¹ : ℝ), (2⁻¹ : ℝ), by norm_num, by norm_num, by norm_num, by
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
    have heq := hy.2 (hboth 1 (Or.inl rfl)) (hboth (-1) (Or.inr rfl)) hseg
    have h1 := congrArg (· - y) heq
    simp only [add_sub_cancel_left, sub_self, one_mul] at h1
    exact hw_ne ((smul_eq_zero.mp h1).resolve_left (inv_pos.mpr hM_pos).ne')
  have hTy_ne : T_y.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.coe_empty, image_empty, Submodule.span_empty] at hspan_top
    have : Nontrivial (StrongDual ℝ (Fin n → ℝ)) := inferInstance; exact bot_ne_top hspan_top
  obtain ⟨m₀, hm₀⟩ := hTy_ne; let F := primalFace Δ {y}
  have hx₀_F : dualCharacter hi m₀ ∈ F := ⟨hΔ_eq ▸ mem_latticePolytope_of_mem
    (Finset.mem_filter.mp hm₀).1, fun z hz ↦ by
      rw [mem_singleton_iff.mp hz]; exact (Finset.mem_filter.mp hm₀).2⟩
  have hF_exp : IsExposed ℝ Δ F := fun _ ↦ ⟨-evalStrongDual (Fin n → ℝ) y, by
    ext x; simp only [F, mem_primalFace, mem_singleton_iff, forall_eq, mem_ofPred_eq]
    refine ⟨fun ⟨hxΔ, hxy⟩ ↦ ⟨hxΔ, fun z hz ↦ ?_⟩, fun ⟨hxΔ, hmin⟩ ↦ ⟨hxΔ, ?_⟩⟩
    · change -z y ≤ -x y; linarith [hy_pol z hz]
    · have hle : -((dualCharacter hi m₀) y) ≤ -(x y) := hmin _ hx₀_F.1
      have hm₀y : (dualCharacter hi m₀) y = -1 := hx₀_F.2 y rfl
      linarith [hy_pol x hxΔ]⟩
  have hF_eq : F = latticePolytope (dualCharacter hi) T_y := by
    rw [IsExposed.eq_latticePolytope_filter (dualCharacter hi) T (F := F) (hΔ_eq ▸ hF_exp)]
    congr 1; ext m; simp only [T_y, Finset.mem_filter]
    exact and_congr_right fun hmT ↦ by
      dsimp only [F]; simp only [mem_primalFace, mem_singleton_iff, forall_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΔ_eq ▸ mem_latticePolytope_of_mem hmT, h⟩⟩
  rw [mem_facetsOf]; refine ⟨hF_exp, ⟨dualCharacter hi m₀, hx₀_F⟩, ?_⟩
  let φ : StrongDual ℝ (Fin n → ℝ) →ₗ[ℝ] ℝ := (evalStrongDual (Fin n → ℝ) y).toLinearMap
  have hφ_range : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]; intro r
    obtain ⟨f, hf⟩ := exists_dual_vector ℝ y (norm_ne_zero_iff.mpr hy_ne)
    refine ⟨(r / ‖y‖) • f, ?_⟩
    simp only [φ, ContinuousLinearMap.coe_coe, evalStrongDual_apply, map_smul, smul_eq_mul]
    rw [show f y = ‖y‖ from hf.2, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hy_ne)]
  have hdim_dual : Module.finrank ℝ (StrongDual ℝ (Fin n → ℝ)) = n := by
    rw [← (isIntegralLattice_dualCharacter hi).finrank_eq, ← latticeRank_def (dualCharacter hi),
      latticeRank_dualCharacter hi, latticeRank_def, hi.finrank_eq,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hker_dim : Module.finrank ℝ (LinearMap.ker φ) = n - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_range, finrank_top, Module.finrank_self, hdim_dual] at hrk; omega
  have hle_ker : vectorSpan ℝ F ≤ LinearMap.ker φ := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [φ, ha.2 y rfl, hb.2 y rfl]
  have htop : Submodule.span ℝ {dualCharacter hi m₀} ⊔ vectorSpan ℝ F = ⊤ :=
    eq_top_iff.mpr (by
      rw [← hspan_top, Submodule.span_le]; rintro _ ⟨m, hm, rfl⟩
      have hmF : dualCharacter hi m ∈ F := hF_eq ▸ mem_latticePolytope_of_mem hm
      rw [show dualCharacter hi m =
        dualCharacter hi m₀ + (dualCharacter hi m - dualCharacter hi m₀) by abel]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span rfl))
        (Submodule.mem_sup_right (vsub_mem_vectorSpan ℝ hmF hx₀_F)))
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span ℝ {dualCharacter hi m₀}) (vectorSpan ℝ F)
  rw [htop, finrank_top, hdim_dual] at hsup_dim
  have hspan_le_one : Module.finrank ℝ (Submodule.span ℝ {dualCharacter hi m₀}) ≤ 1 :=
    (finrank_span_le_card ({dualCharacter hi m₀} : Set _)).trans_eq (by simp)
  have hdim_le : affineDim F ≤ n - 1 := by
    rw [affineDim_def, ← hker_dim]; exact Submodule.finrank_mono hle_ker
  have hdim_ge : n - 1 ≤ affineDim F := by rw [affineDim_def]; omega
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  change affineDim F + 1 = n; omega

/-- Appendix A characterization: a lattice polytope `Δ` is reflexive iff it satisfies the IP
property and every facet has lattice distance `1` from the origin. -/
theorem isReflexivePolytope_iff_hasIP_and_facetDistance_one {n : ℕ}
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hΔ : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ) :
    IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ ↔
      HasIP (isIntegralLattice_stdIncl n) Δ ∧ ∀ F ∈ facetsOf Δ, facetDistance Δ F = 1 := by
  classical
  let hi := isIntegralLattice_stdIncl n
  refine ⟨fun href ↦ ?_, fun ⟨hIP, hdist⟩ ↦ ?_⟩
  · refine ⟨?_, fun F hF ↦ ?_⟩
    · rw [hasIP_def]
      exact ⟨href.zero_mem_interior, fun _ hm ↦ href.dualCharacter_mem_interior_iff.mp hm⟩
    have hF' := hF; rw [mem_facetsOf] at hF; obtain ⟨hF_exp, hF_ne, hdim⟩ := hF
    have hn_pos : 1 ≤ n := by omega
    have _ : NeZero n := ⟨by omega⟩
    have hF_prop : F ≠ Δ := fun heq ↦ by
      have hdim_Δ := href.affineDim_eq
      rw [latticeRank_def, hi.finrank_eq, Module.finrank_fintype_fun_eq_card,
        Fintype.card_fin] at hdim_Δ
      rw [heq, hdim_Δ] at hdim; omega
    obtain ⟨⟨y, hy⟩, _, hdim_dual⟩ :=
      affineDim_add_affineDim_dualFace_add_one href hF_exp hF_ne hF_prop
    rw [latticeRank_def, hi.finrank_eq, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin] at hdim_dual
    have hG_exp := isExposed_dualFace href hF_exp
    obtain ⟨S, hS⟩ := href.isLatticePolytope_dualPolar
    have hG_eq := IsExposed.eq_latticePolytope_filter (stdIncl n) S (hS ▸ hG_exp)
    rw [← hS] at hG_eq
    have hG_sing : dualFace (dualPolar Δ) F = {y} := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hy⟩
      have hsub := vsub_mem_vectorSpan ℝ hz hy
      have hbot : vectorSpan ℝ (dualFace (dualPolar Δ) F) = ⊥ :=
        Submodule.finrank_eq_zero.mp (by rw [← affineDim_def]; omega)
      rwa [hbot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hsub
    have hS_G_ne : (S.filter (fun u ↦ stdIncl n u ∈ dualFace (dualPolar Δ) F)).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, latticePolytope_empty] at hG_eq
      exact Set.singleton_ne_empty y (hG_eq.symm.trans hG_sing).symm
    obtain ⟨v, hv⟩ := hS_G_ne
    have hv_eq : stdIncl n v = y := by
      have hm := (Finset.mem_filter.mp hv).2; rwa [hG_sing, mem_singleton_iff] at hm
    have hv_prim : TauCeti.IsPrimitive v := href.isPrimitive_of_mem_extremePoints_dualPolar
      (hv_eq ▸ exposedPoints_subset_extremePoints
        (mem_exposedPoints_iff_exposed_singleton.mpr (hG_sing ▸ hG_exp)))
    have hval : IsValidPrimitiveHyperplane Δ F (-v) 1 := by
      rw [isValidPrimitiveHyperplane_def]
      refine ⟨hv_prim.neg, fun x hx ↦ ?_, ?_, 0, href.zero_mem, by simp⟩
      · have h1 : -1 ≤ x y := hy.1 x hx; rw [map_neg, map_neg, hv_eq]; linarith
      · have hbip := primalFace_dualFace href hF_exp
        change primalFace Δ (dualFace (dualPolar Δ) F) = F at hbip
        rw [← hbip, hG_sing, ← hv_eq]
        ext x; simp only [mem_primalFace, mem_singleton_iff, forall_eq, mem_ofPred_eq, map_neg]
        exact and_congr_right fun _ ↦ by constructor <;> intro h <;> linarith
    exact facetDistance_eq_of_isValidPrimitiveHyperplane hF' hval
  · rw [hasIP_def] at hIP; have h0 := hIP.1
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine (isReflexivePolytope_iff_exists_facetPolyhedron hi hΔ h0).mpr ⟨∅, ?_⟩
      ext x; have hx0 : x = 0 := Subsingleton.elim _ _; subst hx0
      simp only [mem_facetPolyhedron, IsEmpty.forall_iff, iff_true]; exact interior_subset h0
    · have _ : NeZero n := ⟨hn_pos.ne'⟩; have hlat := hΔ; obtain ⟨T, hT⟩ := hΔ
      have hfin_facets : (facetsOf Δ).Finite :=
        (hT ▸ finite_isExposed_latticePolytope (dualCharacter hi) T).subset
          fun _ h ↦ (mem_facetsOf.mp h).1
      have hchoose : ∀ F ∈ hfin_facets.toFinset,
          ∃ u : Fin n → ℤ, IsValidPrimitiveHyperplane Δ F u 1 := fun F hF ↦ by
        have hF_fac := hfin_facets.mem_toFinset.mp hF
        obtain ⟨u, d, hvalid, _, _⟩ := exists_validPrimitiveHyperplane_of_facet hlat h0 hF_fac
        have hd1 : d = 1 :=
          (facetDistance_eq_of_isValidPrimitiveHyperplane hF_fac hvalid).symm.trans
            (hdist F hF_fac)
        exact ⟨u, hd1 ▸ hvalid⟩
      let S : Finset (Fin n → ℤ) :=
        hfin_facets.toFinset.attach.image fun F ↦ -(hchoose F.1 F.2).choose
      refine (isReflexivePolytope_iff_exists_facetPolyhedron hi hlat h0).mpr ⟨S, ?_⟩
      refine Subset.antisymm (fun x hx ↦ ?_) (fun x₀ hx₀ ↦ ?_)
      · rw [mem_facetPolyhedron]; rintro ⟨w, hw⟩
        simp only [S, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
        obtain ⟨F, hF_mem, rfl⟩ := hw; have hvalid := (hchoose F hF_mem).choose_spec
        rw [isValidPrimitiveHyperplane_def] at hvalid; rw [map_neg, map_neg]
        linarith [hvalid.2.1 x hx]
      · by_contra hx₀_not
        rw [← primalPolar_dualPolar hlat.isClosed hlat.convex (interior_subset h0),
          mem_primalPolar] at hx₀_not
        push Not at hx₀_not; obtain ⟨y₁, hy₁_pol, hy₁_lt⟩ := hx₀_not
        have hpol_comp : IsCompact (dualPolar Δ) :=
          Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_dualPolar Δ,
            isBounded_of_zero_mem_interior_primalPolar
              (by rwa [primalPolar_dualPolar hlat.isClosed hlat.convex (interior_subset h0)])⟩
        have hkm := closure_convexHull_extremePoints hpol_comp (convex_dualPolar Δ)
        rw [← hkm] at hy₁_pol
        obtain ⟨y₂, hy₂_lt, hy₂_conv⟩ := mem_closure_iff.mp hy₁_pol
          {y : Fin n → ℝ | x₀ y < -1} (isOpen_lt x₀.continuous continuous_const) hy₁_lt
        have hex_ext : ∃ y ∈ (dualPolar Δ).extremePoints ℝ, x₀ y < -1 := by
          by_contra hall; push Not at hall
          have hconv : Convex ℝ {y : Fin n → ℝ | -1 ≤ x₀ y} := fun a ha b hb s t hs ht _ ↦ by
            rw [mem_ofPred_eq] at ha hb ⊢
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; nlinarith
          have hy₂_ge : -1 ≤ x₀ y₂ := by
            simpa using convexHull_min (fun y hy ↦ hall y hy) hconv hy₂_conv
          have hy₂_lt' : x₀ y₂ < -1 := by simpa using hy₂_lt
          exact not_le_of_gt hy₂_lt' hy₂_ge
        obtain ⟨y, hy_ext, hy_lt⟩ := hex_ext
        have hF_fac := extremePoint_dualPolar_yields_facet hT hy_ext
        have hF_mem := hfin_facets.mem_toFinset.mpr hF_fac
        let u := (hchoose (primalFace Δ {y}) hF_mem).choose
        have hvalid := (hchoose (primalFace Δ {y}) hF_mem).choose_spec
        rw [isValidPrimitiveHyperplane_def] at hvalid; obtain ⟨hu_prim, _, hF_eq_u, _⟩ := hvalid
        have hF_fac' := hF_fac; rw [mem_facetsOf] at hF_fac'
        obtain ⟨_, ⟨xF, hxF⟩, hdim⟩ := hF_fac'
        have hy_ker := mem_facetAnnihilator_of_const (F := primalFace Δ {y}) (v := -y) (c := 1)
          fun x hx ↦ by simp [map_neg, (mem_primalFace.mp hx).2 y rfl]
        have hu_ker := mem_facetAnnihilator_of_const (F := primalFace Δ {y})
          (v := stdIncl n u) (c := 1) fun x hx ↦ (hF_eq_u ▸ hx).2
        have hu_ne : stdIncl n u ≠ 0 := fun h0' ↦
          hu_prim.ne_zero (hi.injective (by simpa using h0'))
        obtain ⟨α, hα⟩ := exists_smul_of_facetAnnihilator hdim hu_ker hu_ne hy_ker
        have hxF_u : xF (stdIncl n u) = 1 := (hF_eq_u ▸ hxF).2
        have hα1 : α = 1 := by
          have h1 := congrArg (xF ·) hα
          simp only [map_smul, smul_eq_mul, hxF_u,
            show xF (-y) = 1 by simp [map_neg, hxF.2 y rfl], mul_one] at h1
          exact h1.symm
        have hy_eq : y = stdIncl n (-u) := by
          rw [hα1, one_smul] at hα; rw [map_neg, ← hα, neg_neg]
        have hmem_S : -u ∈ S := Finset.mem_image.mpr
          ⟨⟨primalFace Δ {y}, hF_mem⟩, Finset.mem_attach _ _, rfl⟩
        rw [mem_facetPolyhedron] at hx₀; have hge := hx₀ ⟨-u, hmem_S⟩
        rw [Subtype.coe_mk, ← hy_eq] at hge; linarith

end ReflexiveHyperplanes

end Papers.arxiv_2306_06159

end
