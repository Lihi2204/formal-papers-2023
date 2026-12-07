module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v2), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.FiveDimSlices
public import Papers.arxiv_2306_06159.Reflexivity

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Exposed

/-!
# Five-Dimensional Polyhedral Hodge Numbers and Duality (`arXiv:2306.06159v2`)

General intrinsic-interior vanishing lemmas, polar face-to-singleton uniqueness, polyhedral
relative-interior characterizations, active-determinant exposed singletons, codimension-1 facet
Hodge sum formulas, Calabi--Yau four-fold relations (Footnote 8), and Conjecture 4.1 for
Berglund--He--Heyes--Hirst--Jejjala--Lukas (`arXiv:2306.06159v2`) under standard Lean axioms.

In `PaperLib.Geometry.Toric.ReflexivePolytope.BatyrevHodge`, `batyrevH11`, `batyrevHDual1`,
and `batyrevH12Fourfold` are defined combinatorially via Batyrev--Dais face-sum lattice-point
formulas, whereas `batyrevH22Fourfold` and `batyrevEulerFourfold` are defined directly by the
Footnote 8 (`appendices.tex:234-237`) closed-form linear combinations
`44 + 4 h^{1,1} - 2 h^{1,2} + 4 h^{3,1}` and `48 + 6 h^{1,1} - 6 h^{1,2} + 6 h^{3,1}`
(`batyrevH22Fourfold_def`, `batyrevEulerFourfold_def`) rather than via an independent smooth
crepant resolution or stringy $E$-polynomial construction. Consequently, in
`footnote8_fourfold_relations`, conjuncts 1--2 hold directly by definition (without `hΔ` or `hd`),
conjuncts 3--5 are genuine theorems proved from the combinatorial face-sum formulas and polar
duality (requiring `hΔ` and, for `h^{1,2}`, `hd`), and conjuncts 6--7 follow from conjuncts 1--5.
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding BerglundHeH11OneConjecture ReflexivePolytopeClass
  affineDim_add_affineDim_dualFace_add_one batyrevEulerFourfold batyrevEulerFourfold_def
  batyrevEulerFourfold_polar batyrevH11 batyrevH11Class batyrevH11_polar batyrevH12Fourfold
  batyrevH12Fourfold_polar batyrevH22Fourfold batyrevH22Fourfold_def batyrevH22Fourfold_polar
  batyrevHDual1 batyrevHDual1Class batyrevHDual1_polar berglundHeH11OneConjecture_iff dualFace
  dualFace_antitone dualFace_empty dualFace_primalFace interiorLatticePointCount
  interiorLatticePointCount_congr interiorLatticePointCount_def isExposed_dualFace
  isExposed_primalFace isIntegralLattice_stdIncl latticePointCount_def mem_primalFace primalFace
  primalFace_antitone primalFace_dualFace stdIncl stdIncl_apply subset_dualFace_primalFace
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-- The lattice rank of the standard coordinate lattice `stdIncl n` equals `n`. -/
@[simp]
theorem latticeRank_stdIncl (n : ℕ) : latticeRank (stdIncl n) = n := by
  rw [latticeRank_def, (isIntegralLattice_stdIncl n).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ### 1. Intrinsic-Interior, Extreme-Point, and Proper-Face Vanishing Lemmas -/

/-- From any intrinsic interior point `x` of `S` and any point `y ∈ S`, moving slightly past `x`
along the ray from `y` stays inside `S`. -/
theorem exists_pos_smul_sub_mem_of_mem_intrinsicInterior
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set W} {x y : W} (hx : x ∈ intrinsicInterior ℝ S) (hy : y ∈ S) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ S := by
  have hv : x - y ∈ (affineSpan ℝ S).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx) hy
  obtain ⟨t, hmem, ht⟩ :=
    ((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ))) |>.exists
  exact ⟨t, mem_Ioi.mp ht, hmem⟩

/-- An extreme point of a set `S` of affine dimension at least `1` cannot lie in its intrinsic
interior. -/
theorem extremePoint_notMem_intrinsicInterior_of_one_le_affineDim
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S : Set W} (hdim : 1 ≤ affineDim S) {x : W} (hx : x ∈ S.extremePoints ℝ) :
    x ∉ intrinsicInterior ℝ S := by
  intro hx_int
  obtain ⟨y, hyS, hy_ne⟩ : ∃ y ∈ S, y ≠ x := by
    by_contra hall; push Not at hall
    rw [Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr (hall y hy))
      (singleton_subset_iff.mpr hx.1), affineDim_singleton] at hdim; omega
  obtain ⟨t, ht, hzS⟩ := exists_pos_smul_sub_mem_of_mem_intrinsicInterior hx_int hyS
  refine hy_ne (hx.2 hyS hzS ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity,
    by field_simp; ring, ?_⟩)
  rw [smul_add, smul_smul, show (1 / (1 + t)) * t = t / (1 + t) by ring, smul_sub]
  have h1 : (t / (1 + t) + 1 / (1 + t) : ℝ) = 1 := by field_simp; ring
  calc (t / (1 + t)) • y + ((1 / (1 + t)) • x + ((t / (1 + t)) • x - (t / (1 + t)) • y))
      = (1 / (1 + t) + t / (1 + t)) • x := by rw [add_smul]; abel
    _ = x := by rw [add_comm, h1, one_smul]

/-- No proper exposed face of a set `S` containing `0` in its interior can contain `0`. -/
theorem zero_notMem_proper_exposed {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S F : Set W} (h0 : (0 : W) ∈ interior S) (hF : IsExposed ℝ S F) (hFS : F ≠ S) :
    (0 : W) ∉ F :=
  fun h0F ↦ hFS (hF.eq_of_mem_intrinsicInterior h0F (interior_subset_intrinsicInterior h0))

/-- If every lattice point of `S` is either `0` or an extreme point of `S`, and `0 ∈ interior S`,
then every proper exposed face `F` of dimension at least `1` has zero interior lattice points. -/
theorem interiorLatticePointCount_eq_zero_of_only_zero_or_extreme
    {N W : Type*} [AddZeroClass N] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : N →+ W} {S F : Set W} (h0 : (0 : W) ∈ interior S) (hF : IsExposed ℝ S F)
    (hFS : F ≠ S) (hdim : 1 ≤ affineDim F)
    (honly : ∀ n : N, i n ∈ S → n = 0 ∨ i n ∈ S.extremePoints ℝ) :
    interiorLatticePointCount i F = 0 := by
  rw [interiorLatticePointCount_def, latticePointCount_def]
  have hemp : {n : N | i n ∈ intrinsicInterior ℝ F} = ∅ := by
    ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hn
    have hnF : i n ∈ F := intrinsicInterior_subset hn
    rcases honly n (hF.subset hnF) with rfl | hext
    · rw [map_zero] at hnF; exact zero_notMem_proper_exposed h0 hF hFS hnF
    · exact extremePoint_notMem_intrinsicInterior_of_one_le_affineDim hdim
        ⟨hnF, fun _ hx₁ _ hx₂ hseg ↦ hext.2 (hF.subset hx₁) (hF.subset hx₂) hseg⟩ hn
  rw [hemp, Set.ncard_empty]

/-- A real linear functional bounded between `a` and `b` on `F` that takes values strictly below
`b` and strictly above `a` on `F` satisfies `a < φ x < b` on `intrinsicInterior ℝ F`. -/
theorem strict_ineq_of_mem_intrinsicInterior {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : Set W} (φ : W →ₗ[ℝ] ℝ) {a b : ℝ}
    (hbounds : ∀ y ∈ F, a ≤ φ y ∧ φ y ≤ b)
    (hx₁ : ∃ x₁ ∈ F, φ x₁ < b) (hx₂ : ∃ x₂ ∈ F, a < φ x₂)
    {x : W} (hx : x ∈ intrinsicInterior ℝ F) : a < φ x ∧ φ x < b := by
  have hxF := hbounds x (intrinsicInterior_subset hx)
  refine ⟨lt_of_le_of_ne hxF.1 fun heq ↦ ?_, lt_of_le_of_ne hxF.2 fun heq ↦ ?_⟩
  · obtain ⟨x₂, hx₂F, hx₂_lt⟩ := hx₂
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := φ.toAffineMap - AffineMap.const ℝ W a)
      (fun y hy ↦ by simp [(hbounds y hy).1]) hx (by simp [← heq]) hx₂F
    change φ x₂ - a = 0 at h0; linarith
  · obtain ⟨x₁, hx₁F, hx₁_lt⟩ := hx₁
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := AffineMap.const ℝ W b - φ.toAffineMap)
      (fun y hy ↦ by simp [(hbounds y hy).2]) hx (by simp [heq]) hx₁F
    change b - φ x₁ = 0 at h0; linarith

/-- If an integer-valued functional on `i` takes values in `[a, a + 1]` on `F` and achieves
neither constant `a` nor `a + 1`, then `F` has no interior lattice points. -/
theorem interiorLatticePointCount_eq_zero_of_int_bounds
    {N W : Type*} [AddZeroClass N] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : N →+ W} {F : Set W} (φ : W →ₗ[ℝ] ℝ) (a : ℤ)
    (hbounds : ∀ y ∈ F, (a : ℝ) ≤ φ y ∧ φ y ≤ (a : ℝ) + 1)
    (hx₁ : ∃ x₁ ∈ F, φ x₁ < (a : ℝ) + 1) (hx₂ : ∃ x₂ ∈ F, (a : ℝ) < φ x₂)
    (hint : ∀ n : N, ∃ k : ℤ, φ (i n) = (k : ℝ)) :
    interiorLatticePointCount i F = 0 := by
  rw [interiorLatticePointCount_def, latticePointCount_def]
  have hemp : {n : N | i n ∈ intrinsicInterior ℝ F} = ∅ := by
    ext n; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]; intro hn
    obtain ⟨h1, h2⟩ := strict_ineq_of_mem_intrinsicInterior φ hbounds hx₁ hx₂ hn
    obtain ⟨k, hk⟩ := hint n
    have h1' : a < k := by exact_mod_cast hk ▸ h1
    have h2' : k < a + 1 := by exact_mod_cast hk ▸ h2
    omega
  rw [hemp, Set.ncard_empty]

private theorem latticePolytope_bounds {N W : Type*} [AddZeroClass N]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {i : N →+ W} {T : Finset N} (φ : W →ₗ[ℝ] ℝ)
    {a b : ℝ} (hbounds : ∀ t ∈ T, a ≤ φ (i t) ∧ φ (i t) ≤ b) {y : W}
    (hy : y ∈ latticePolytope i T) : a ≤ φ y ∧ φ y ≤ b := by
  rw [latticePolytope_def] at hy
  exact ⟨TauCeti.le_of_forall_le_of_mem_convexHull (a := AffineMap.const ℝ W a)
      (b := φ.toAffineMap) (by rintro _ ⟨t, ht, rfl⟩; exact (hbounds t ht).1) hy,
    TauCeti.le_of_forall_le_of_mem_convexHull (a := φ.toAffineMap)
      (b := AffineMap.const ℝ W b) (by rintro _ ⟨t, ht, rfl⟩; exact (hbounds t ht).2) hy⟩

/-- Strict open bounds on a real linear functional over
`intrinsicInterior ℝ (latticePolytope i T)` deduced from vertex bounds and strict witnesses in
`T`. -/
theorem strict_ineq_of_mem_intrinsicInterior_latticePolytope
    {N W : Type*} [AddZeroClass N] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : N →+ W} {T : Finset N} (φ : W →ₗ[ℝ] ℝ) {a b : ℤ}
    (hbounds : ∀ t ∈ T, (a : ℝ) ≤ φ (i t) ∧ φ (i t) ≤ (b : ℝ))
    (ht₁ : ∃ t₁ ∈ T, φ (i t₁) < (b : ℝ)) (ht₂ : ∃ t₂ ∈ T, (a : ℝ) < φ (i t₂))
    {x : W} (hx : x ∈ intrinsicInterior ℝ (latticePolytope i T)) :
    (a : ℝ) < φ x ∧ φ x < (b : ℝ) := by
  obtain ⟨t₁, ht₁T, ht₁_lt⟩ := ht₁; obtain ⟨t₂, ht₂T, ht₂_lt⟩ := ht₂
  exact strict_ineq_of_mem_intrinsicInterior φ (fun _ hy ↦ latticePolytope_bounds φ hbounds hy)
    ⟨i t₁, mem_latticePolytope_of_mem ht₁T, ht₁_lt⟩
    ⟨i t₂, mem_latticePolytope_of_mem ht₂T, ht₂_lt⟩ hx

/-- A lattice polytope trapped between consecutive integer values `a` and `b = a + 1` of an
integral linear functional has zero interior lattice points whenever neither bound is constant on
its generators. -/
theorem interiorLatticePointCount_eq_zero_of_two_int_bounds
    {N W : Type*} [AddZeroClass N] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {i : N →+ W} {T : Finset N} (φ : W →ₗ[ℝ] ℝ) {a b : ℤ} (hb : b = a + 1)
    (hbounds : ∀ t ∈ T, (a : ℝ) ≤ φ (i t) ∧ φ (i t) ≤ (b : ℝ))
    (ht₁ : ∃ t₁ ∈ T, φ (i t₁) < (b : ℝ)) (ht₂ : ∃ t₂ ∈ T, (a : ℝ) < φ (i t₂))
    (hint : ∀ n : N, ∃ k : ℤ, φ (i n) = (k : ℝ)) :
    interiorLatticePointCount i (latticePolytope i T) = 0 := by
  subst hb; push_cast at hbounds ht₁ ht₂
  obtain ⟨t₁, ht₁T, ht₁_lt⟩ := ht₁; obtain ⟨t₂, ht₂T, ht₂_lt⟩ := ht₂
  exact interiorLatticePointCount_eq_zero_of_int_bounds φ a
    (fun _ hy ↦ latticePolytope_bounds φ hbounds hy)
    ⟨i t₁, mem_latticePolytope_of_mem ht₁T, ht₁_lt⟩
    ⟨i t₂, mem_latticePolytope_of_mem ht₂T, ht₂_lt⟩ hint

/-! ### 2. Face-to-Singleton Uniqueness and Polyhedral Relative Interiors -/

/-- An exposed face `E` of a reflexive polytope `Δ` is uniquely determined by any point
`x ∈ intrinsicInterior ℝ E` via `dualFace (dualPolar Δ) E = dualFace (dualPolar Δ) {x}` and
`E = primalFace Δ (dualFace (dualPolar Δ) {x})`. -/
theorem eq_primalFace_dualFace_singleton_of_mem_intrinsicInterior
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : N →+ V} {hi : IsIntegralLattice i}
    {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ)
    {E : Set (StrongDual ℝ V)} (hE : IsExposed ℝ Δ E)
    {x : StrongDual ℝ V} (hxE : x ∈ intrinsicInterior ℝ E) :
    dualFace (dualPolar Δ) E = dualFace (dualPolar Δ) {x} ∧
      E = primalFace Δ (dualFace (dualPolar Δ) {x}) := by
  have hdual : dualFace (dualPolar Δ) E = dualFace (dualPolar Δ) {x} := by
    refine Subset.antisymm (dualFace_antitone (dualPolar Δ)
      (singleton_subset_iff.mpr (intrinsicInterior_subset hxE))) fun y ⟨hy_pol, hyx⟩ ↦
      ⟨hy_pol, fun z hzE ↦ ?_⟩
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := (ContinuousLinearMap.apply ℝ ℝ y).toLinearMap.toAffineMap +
        AffineMap.const ℝ (StrongDual ℝ V) 1)
      (fun w hwE ↦ show (0 : ℝ) ≤ w y + 1 by linarith [hy_pol w (hE.subset hwE)])
      hxE (show x y + 1 = 0 by rw [hyx x rfl]; ring) hzE
    change z y + 1 = 0 at h0; linarith
  exact ⟨hdual, by rw [← hdual, primalFace_dualFace hΔ hE]⟩

/-- Dual face-to-singleton uniqueness: an exposed face `G` of `dualPolar Δ` is uniquely
determined by any point `y ∈ intrinsicInterior ℝ G`. -/
theorem eq_dualFace_primalFace_singleton_of_mem_intrinsicInterior
    {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {i : N →+ V} {hi : IsIntegralLattice i}
    {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ)
    {G : Set V} (hG : IsExposed ℝ (dualPolar Δ) G)
    {y : V} (hyG : y ∈ intrinsicInterior ℝ G) :
    primalFace Δ G = primalFace Δ {y} ∧
      G = dualFace (dualPolar Δ) (primalFace Δ {y}) := by
  have hpri : primalFace Δ G = primalFace Δ {y} := by
    refine Subset.antisymm (primalFace_antitone Δ
      (singleton_subset_iff.mpr (intrinsicInterior_subset hyG))) fun x ⟨hxΔ, hxy⟩ ↦
      ⟨hxΔ, fun z hzG ↦ ?_⟩
    have h0 := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
      (g := x.toLinearMap.toAffineMap + AffineMap.const ℝ V 1)
      (fun w hwG ↦ show (0 : ℝ) ≤ x w + 1 by linarith [hG.subset hwG x hxΔ])
      hyG (show x y + 1 = 0 by rw [hxy y rfl]; ring) hzG
    change x z + 1 = 0 at h0; linarith
  exact ⟨hpri, by rw [← hpri, dualFace_primalFace hΔ hG]⟩

/-- A point `w` of a polyhedral face `F = {u | (∀ k, -1 ≤ φ k u) ∧ ∀ k ∈ B, φ k u = -1}` whose
strictly non-active inequalities satisfy `-1 < φ k w` for all `k ∉ B` belongs to the intrinsic
interior `intrinsicInterior ℝ F`. -/
theorem mem_intrinsicInterior_polyhedronFace_of_strict
    {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Finite I]
    (φ : I → W →L[ℝ] ℝ) (B : Finset I) {w : W}
    (hw : w ∈ {u : W | (∀ k, -1 ≤ φ k u) ∧ ∀ k ∈ B, φ k u = -1})
    (hstrict : ∀ k ∉ B, -1 < φ k w) :
    w ∈ intrinsicInterior ℝ {u : W | (∀ k, -1 ≤ φ k u) ∧ ∀ k ∈ B, φ k u = -1} := by
  let F : Set W := {u : W | (∀ k, -1 ≤ φ k u) ∧ ∀ k ∈ B, φ k u = -1}
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ F hw, Filter.mem_of_superset ((isOpen_iInter_of_finite
    fun k : {k : I // k ∉ B} ↦ isOpen_lt continuous_const (φ k.1).continuous).mem_nhds
      (mem_iInter.mpr fun k ↦ hstrict k.1 k.2)) fun u huU hu_span ↦ ?_⟩
  have hu_B (k : I) (hkB : k ∈ B) : φ k u = -1 := by
    have hle : vectorSpan ℝ F ≤ LinearMap.ker (φ k).toLinearMap := by
      rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
      simp [ha.2 k hkB, hb.2 k hkB]
    have hker : φ k (u - w) = 0 := hle (by
      rw [← direction_affineSpan]
      exact AffineSubspace.vsub_mem_direction hu_span (subset_affineSpan ℝ F hw))
    rw [map_sub] at hker; linarith [hw.2 k hkB]
  refine ⟨fun k ↦ ?_, hu_B⟩
  by_cases hkB : k ∈ B
  · exact (hu_B k hkB).symm.le
  · exact le_of_lt (mem_iInter.mp huU ⟨k, hkB⟩)

/-- Five linearly independent active facets of `TauCeti.polyhedron (evalDotLin A) (fun _ ↦ -1)` at
an integer point `v` expose `{stdIncl 5 v}` in that polyhedron. -/
theorem exposed_singleton_of_active_det5_polyhedron {p : ℕ}
    (A : Matrix (Fin 5) (Fin p) ℤ) (v : Fin 5 → ℤ)
    (hmem : ∀ b : Fin p, -1 ≤ ∑ j : Fin 5, A j b * v j)
    (comb : Fin 5 → Fin p)
    (hact : ∀ k : Fin 5, ∑ j : Fin 5, A j (comb k) * v j = -1)
    (hdet : (Matrix.of fun k j ↦ A j (comb k)).det ≠ 0) :
    IsExposed ℝ (TauCeti.polyhedron (evalDotLin A) (fun _ ↦ -1)) {stdIncl 5 v} := by
  intro _
  let l : StrongDual ℝ (Fin 5 → ℝ) :=
    -∑ k : Fin 5, stdDotEquiv 5 (stdIncl 5 (columnVec A (comb k)))
  have hl_apply (w : Fin 5 → ℝ) : l w = -∑ k : Fin 5, evalDotLin A (comb k) w := by
    simp only [l, neg_apply, FunLike.coe_sum, Finset.sum_apply, stdDotEquiv_apply, stdIncl_apply,
      columnVec_apply, evalDotLin_apply]
  have hv_act (k : Fin 5) : evalDotLin A (comb k) (stdIncl 5 v) = -1 := by
    rw [evalDotLin_apply]; simpa [stdIncl_apply] using (by exact_mod_cast hact k : (_ : ℝ) = -1)
  have hv_P : stdIncl 5 v ∈ TauCeti.polyhedron (evalDotLin A) (fun _ ↦ -1) :=
    TauCeti.mem_polyhedron.mpr fun b ↦ by
      rw [evalDotLin_apply]; simpa [stdIncl_apply] using (by exact_mod_cast hmem b : (-1 : ℝ) ≤ _)
  have hl_v : l (stdIncl 5 v) = 5 := by simp [hl_apply, hv_act]
  refine ⟨l, Subset.antisymm (fun _ hw ↦ hw ▸ ⟨hv_P, fun w hwP ↦ by
    rw [hl_v, hl_apply]
    linarith [show (-5 : ℝ) ≤ ∑ k : Fin 5, evalDotLin A (comb k) w from by
      simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦
        TauCeti.mem_polyhedron.mp hwP (comb k)]⟩) ?_⟩
  rintro w ⟨hwP, hmax⟩; rw [mem_singleton_iff]
  have hnonneg (k : Fin 5) : 0 ≤ evalDotLin A (comb k) w + 1 := by
    linarith [TauCeti.mem_polyhedron.mp hwP (comb k)]
  have hsum0 : ∑ k : Fin 5, (evalDotLin A (comb k) w + 1) = 0 := by
    have hge : 5 ≤ l w := hl_v ▸ hmax (stdIncl 5 v) hv_P
    have h1 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) ↦ hnonneg k
    rw [hl_apply] at hge
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h1 ⊢; linarith
  have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hnonneg k).mp hsum0
  let M : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun k j ↦ A j (comb k)
  let MR : Matrix (Fin 5) (Fin 5) ℝ := M.map Int.cast
  have hdetR : MR.det ≠ 0 := by
    have hd : MR.det = (M.det : ℝ) := by
      simpa [MR] using (RingHom.map_det (Int.castRingHom ℝ) M).symm
    rw [hd]; exact_mod_cast hdet
  have hmul0 : MR.mulVec (w - stdIncl 5 v) = 0 := by
    ext k; have hk := hall0 k (Finset.mem_univ k)
    simpa [MR, M, Matrix.mulVec, dotProduct, evalDotLin_apply, mul_sub,
      Finset.sum_sub_distrib] using show evalDotLin A (comb k) w -
        evalDotLin A (comb k) (stdIncl 5 v) = 0 by linarith [hv_act k]
  have hdw := congrArg (fun N : Matrix (Fin 5) (Fin 5) ℝ ↦ N.mulVec (w - stdIncl 5 v))
    (Matrix.adjugate_mul MR)
  rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at hdw
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdw.symm).resolve_left hdetR)

/-- Active-determinant certification exposes `{stdIncl 5 q}` in
`dualPolar (polytopeOfMatrix V)`. -/
theorem exposed_singleton_of_active_det5_primal {m : ℕ}
    (V : Matrix (Fin 5) (Fin m) ℤ) (q : Fin 5 → ℤ)
    (hmem : ∀ a : Fin m, -1 ≤ ∑ j : Fin 5, V j a * q j)
    (comb : Fin 5 → Fin m)
    (hact : ∀ k : Fin 5, ∑ j : Fin 5, V j (comb k) * q j = -1)
    (hdet : (Matrix.of fun k j ↦ V j (comb k)).det ≠ 0) :
    IsExposed ℝ (dualPolar (polytopeOfMatrix V)) {stdIncl 5 q} := by
  rw [dualPolar_polytopeOfMatrix_eq_polyhedron]
  exact exposed_singleton_of_active_det5_polyhedron V q hmem comb hact hdet

/-- Active-determinant certification exposes `{dualCharacter _ (stdDotChar v)}` in
`polytopeOfMatrix V`. -/
theorem exposed_singleton_of_active_det5_dual {m r : ℕ}
    {V : Matrix (Fin 5) (Fin m) ℤ} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) (polytopeOfMatrix V))
    (hpol : dualPolar (polytopeOfMatrix V) = primalPolytopeOfMatrix Q)
    (v : Fin 5 → ℤ)
    (hmem : ∀ b : Fin r, -1 ≤ ∑ j : Fin 5, Q j b * v j)
    (comb : Fin 5 → Fin r)
    (hact : ∀ k : Fin 5, ∑ j : Fin 5, Q j (comb k) * v j = -1)
    (hdet : (Matrix.of fun k j ↦ Q j (comb k)).det ≠ 0) :
    IsExposed ℝ (polytopeOfMatrix V)
      {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar v)} := by
  let eA : (Fin 5 → ℝ) ≃ᴬ[ℝ] StrongDual ℝ (Fin 5 → ℝ) :=
    { (stdDotEquiv 5).toLinearEquiv.toAffineEquiv with
      continuous_toFun := (stdDotEquiv 5).continuous
      continuous_invFun := (stdDotEquiv 5).symm.continuous }
  have himg : {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar v)} =
      eA '' {stdIncl 5 v} := by
    rw [Set.image_singleton]; change _ = {stdDotEquiv 5 (stdIncl 5 v)}; rw [stdDotEquiv_stdIncl]
  rw [polytopeOfMatrix_eq_image_polyhedron hΔ hpol, himg]
  exact (exposed_singleton_of_active_det5_polyhedron Q v hmem comb hact
    hdet).image_continuousAffineEquiv eA

/-! ### 3. Codimension-1 Facet Sums for `batyrevHDual1` and `batyrevH11` -/

private theorem eq_singleton_of_affineDim_zero {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] {G : Set W} {y : W}
    (hy : y ∈ G) (hdim : affineDim G = 0) : G = {y} := by
  ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ hy⟩
  have hsub := vsub_mem_vectorSpan ℝ hz hy
  have hbot : vectorSpan ℝ G = ⊥ := Submodule.finrank_eq_zero.mp (by rw [← affineDim_def]; omega)
  rwa [hbot, Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hsub

private theorem isExposed_singleton_of_mem_extremePoints_dualPolar {n : ℕ} [NeZero n]
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ)
    {y : Fin n → ℝ} (hy : y ∈ (dualPolar Δ).extremePoints ℝ) :
    IsExposed ℝ (dualPolar Δ) {y} := by
  obtain ⟨T, hT⟩ := hΔ.isLatticePolytope
  have hF := extremePoint_dualPolar_yields_facet hT hy
  rw [mem_facetsOf] at hF; obtain ⟨hF_exp, hF_ne, hF_dim⟩ := hF
  have hF_prop : primalFace Δ {y} ≠ Δ := fun h ↦ by
    have hdim := hΔ.affineDim_eq; rw [latticeRank_stdIncl n] at hdim
    rw [h, hdim] at hF_dim; omega
  obtain ⟨_, _, hG_dim⟩ := affineDim_add_affineDim_dualFace_add_one hΔ hF_exp hF_ne hF_prop
  rw [latticeRank_stdIncl n] at hG_dim
  have hy_G : y ∈ dualFace (dualPolar Δ) (primalFace Δ {y}) :=
    subset_dualFace_primalFace Δ (dualPolar Δ) {y} ⟨rfl, extremePoints_subset hy⟩
  exact (eq_singleton_of_affineDim_zero hy_G (by omega)) ▸ isExposed_dualFace hΔ hF_exp

/-- Expresses the codimension-1 primal facet sum in `batyrevHDual1` in rank `5` as the explicit
sum over columns of `Q` of `Set.ncard {z | IsFacetIntLat Q b z}`. -/
theorem sum_codim1_primal_eq_sum_isFacetIntLat {r : ℕ}
    {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))} {Q : Matrix (Fin 5) (Fin r) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) Δ)
    (hpol : dualPolar Δ = primalPolytopeOfMatrix Q)
    (hextQ : (dualPolar Δ).extremePoints ℝ = stdIncl 5 '' (columnFinset Q : Set (Fin 5 → ℤ)))
    (hinjQ : Function.Injective (columnVec Q)) :
    ∑' F : {F : Set (StrongDual ℝ (Fin 5 → ℝ)) //
        IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank (stdIncl 5)},
      (interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F.1 : ℤ) =
      ∑ b : Fin r, (Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat Q b z} : ℤ) := by
  let hi := isIntegralLattice_stdIncl 5
  let yQ : Fin r → (Fin 5 → ℝ) := fun b ↦ stdIncl 5 (columnVec Q b)
  have hyQ_inj : Function.Injective yQ := fun _ _ h ↦ hinjQ (hi.injective h)
  have hyQ_ext (b : Fin r) : yQ b ∈ (dualPolar Δ).extremePoints ℝ := by
    rw [hextQ]; exact ⟨columnVec Q b, Finset.mem_coe.mpr (mem_columnFinset.mpr ⟨b, rfl⟩), rfl⟩
  have hyQ_exp (b : Fin r) : IsExposed ℝ (dualPolar Δ) {yQ b} :=
    isExposed_singleton_of_mem_extremePoints_dualPolar hΔ (hyQ_ext b)
  let FacetΔ := {F : Set (StrongDual ℝ (Fin 5 → ℝ)) //
    IsExposed ℝ Δ F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank (stdIncl 5)}
  have hface_valid (b : Fin r) :
      IsExposed ℝ Δ (primalFace Δ {yQ b}) ∧ (primalFace Δ {yQ b}).Nonempty ∧
        affineDim (primalFace Δ {yQ b}) + 1 = latticeRank (stdIncl 5) := by
    have hF_exp := isExposed_primalFace hΔ (hyQ_exp b)
    have hbip : dualFace (dualPolar Δ) (primalFace Δ {yQ b}) = {yQ b} :=
      dualFace_primalFace hΔ (hyQ_exp b)
    have hF_ne : (primalFace Δ {yQ b}).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, dualFace_empty] at hbip
      exact zero_notMem_extremePoints_of_mem_interior hΔ.zero_mem_interior_dualPolar
        ((mem_singleton_iff.mp (hbip ▸ hΔ.zero_mem_dualPolar)).symm ▸ hyQ_ext b)
    have hF_prop : primalFace Δ {yQ b} ≠ Δ := fun hEq ↦ by
      have h0 := (show yQ b ∈ dualFace (dualPolar Δ) (primalFace Δ {yQ b}) from by
        simp [hbip]).2 0 (by rw [hEq]; exact hΔ.zero_mem)
      simp at h0
    have hdim := (affineDim_add_affineDim_dualFace_add_one hΔ hF_exp hF_ne hF_prop).2.2
    rw [hbip, affineDim_singleton, add_zero] at hdim; exact ⟨hF_exp, hF_ne, hdim⟩
  have hsurj : Function.Surjective
      (fun b : Fin r ↦ (⟨primalFace Δ {yQ b}, hface_valid b⟩ : FacetΔ)) := by
    rintro ⟨F, hF_exp, hF_ne, hF_dim⟩
    have hF_prop : F ≠ Δ := fun hEq ↦ by
      have := hΔ.affineDim_eq; rw [hEq, this] at hF_dim; omega
    obtain ⟨⟨y, hy⟩, _, hdim⟩ := affineDim_add_affineDim_dualFace_add_one hΔ hF_exp hF_ne hF_prop
    have hG_eq : dualFace (dualPolar Δ) F = {y} := eq_singleton_of_affineDim_zero hy (by omega)
    have hy_ext : y ∈ (dualPolar Δ).extremePoints ℝ := exposedPoints_subset_extremePoints
      (mem_exposedPoints_iff_exposed_singleton.mpr (hG_eq ▸ isExposed_dualFace hΔ hF_exp))
    rw [hextQ] at hy_ext; obtain ⟨_, hv, rfl⟩ := hy_ext
    obtain ⟨b, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    exact ⟨b, Subtype.ext (show primalFace Δ {yQ b} = F from by
      rw [← hG_eq, primalFace_dualFace hΔ hF_exp])⟩
  have hinj_map : Function.Injective
      (fun b : Fin r ↦ (⟨primalFace Δ {yQ b}, hface_valid b⟩ : FacetΔ)) := fun b₁ b₂ h ↦ by
    have h1 := congrArg (fun X : FacetΔ ↦ dualFace (dualPolar Δ) X.1) h
    rw [dualFace_primalFace hΔ (hyQ_exp b₁), dualFace_primalFace hΔ (hyQ_exp b₂)] at h1
    exact hyQ_inj (singleton_eq_singleton_iff.mp h1)
  rw [← (Equiv.ofBijective _ ⟨hinj_map, hsurj⟩).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun b _ ↦ ?_; congr 1
  change interiorLatticePointCount (dualCharacter hi) (primalFace Δ {yQ b}) =
    Set.ncard {z : Fin 5 → ℤ | IsFacetIntLat Q b z}
  let φ : Fin r → StrongDual ℝ (Fin 5 → ℝ) →L[ℝ] ℝ :=
    fun b' ↦ ContinuousLinearMap.apply ℝ ℝ (yQ b')
  have hΔ_eq : Δ = {x : StrongDual ℝ (Fin 5 → ℝ) | ∀ b' : Fin r, -1 ≤ φ b' x} := by
    rw [← hΔ.primalPolar_dualPolar, hpol, primalPolytopeOfMatrix_def, latticePolytope_def,
      primalPolar_convexHull]
    ext x; simp only [mem_primalPolar, mem_image, Finset.mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_ofPred_eq, φ, ContinuousLinearMap.apply_apply, yQ]
    exact ⟨fun h b' ↦ h _ (mem_columnFinset.mpr ⟨b', rfl⟩), fun h v hv ↦ by
      obtain ⟨b', rfl⟩ := mem_columnFinset.mp hv; exact h b'⟩
  have hF_eq : primalFace Δ {yQ b} =
      {x | (∀ b', -1 ≤ φ b' x) ∧ ∀ b' ∈ ({b} : Finset (Fin r)), φ b' x = -1} := by
    ext x; simp only [mem_primalFace, hΔ_eq, mem_singleton_iff, forall_eq, mem_ofPred_eq,
      Finset.mem_singleton]; rfl
  have hint_iff (x : StrongDual ℝ (Fin 5 → ℝ)) :
      x ∈ intrinsicInterior ℝ (primalFace Δ {yQ b}) ↔
        (∀ b' : Fin r, -1 ≤ φ b' x) ∧ φ b x = -1 ∧ ∀ b' ≠ b, -1 < φ b' x := by
    refine ⟨fun hx ↦ ?_, fun ⟨hle, heq, hstrict⟩ ↦ hF_eq ▸
        mem_intrinsicInterior_polyhedronFace_of_strict φ {b}
          ⟨hle, by simpa using heq⟩ (fun k hk ↦ hstrict k (by simpa using hk))⟩
    have hxF := hF_eq ▸ intrinsicInterior_subset hx
    refine ⟨hxF.1, hxF.2 b (Finset.mem_singleton_self b), fun b' hne ↦
      lt_of_le_of_ne (hxF.1 b') fun hneg ↦ hne (hyQ_inj ?_)⟩
    have h0 (w) (hw : w ∈ primalFace Δ {yQ b}) : φ b' w = -1 := by
      have hgw := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior
        (g := (φ b').toLinearMap.toAffineMap + AffineMap.const ℝ (StrongDual ℝ (Fin 5 → ℝ)) 1)
        (fun u hu ↦ show 0 ≤ φ b' u + 1 by linarith [(hF_eq ▸ hu).1 b'])
        hx (show φ b' x + 1 = 0 by linarith [hneg]) hw
      change φ b' w + 1 = 0 at hgw; linarith
    have hy_in : yQ b' ∈ dualFace (dualPolar Δ) (primalFace Δ {yQ b}) :=
      ⟨extremePoints_subset (hyQ_ext b'), h0⟩
    rwa [dualFace_primalFace hΔ (hyQ_exp b), mem_singleton_iff] at hy_in
  rw [interiorLatticePointCount_def, latticePointCount_def]
  let e := stdDotCharEquiv 5
  have himg : {m' : (Fin 5 → ℤ) →+ ℤ |
      dualCharacter hi m' ∈ intrinsicInterior ℝ (primalFace Δ {yQ b})} =
      e '' {z : Fin 5 → ℤ | IsFacetIntLat Q b z} := by
    ext m'; obtain ⟨z, rfl⟩ := e.surjective m'
    simp only [mem_ofPred_eq, mem_image, e.injective.eq_iff, exists_eq_right, hint_iff]
    have hval (b' : Fin r) : φ b' (dualCharacter hi (e z)) =
        ((∑ j : Fin 5, Q j b' * z j : ℤ) : ℝ) := by
      simp only [φ, ContinuousLinearMap.apply_apply, yQ, dualCharacter_apply_lattice,
        e, stdDotCharEquiv_apply, stdDotChar_apply, columnVec_apply, Int.cast_sum, Int.cast_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    simp_rw [hval, isFacetIntLat_def]
    refine ⟨fun ⟨_, heq, hgt⟩ ↦ ⟨by exact_mod_cast heq, fun b' hne ↦ by
        have : (-1 : ℤ) < ∑ j : Fin 5, Q j b' * z j := by exact_mod_cast hgt b' hne
        omega⟩, fun ⟨heq, hge⟩ ↦ ⟨fun b' ↦ ?_, by exact_mod_cast heq, fun b' hne ↦
        by exact_mod_cast (by linarith [hge b' hne] : (-1 : ℤ) < ∑ j : Fin 5, Q j b' * z j)⟩⟩
    by_cases hb' : b' = b <;> [exact_mod_cast (by rw [hb', heq] : (-1 : ℤ) ≤ _);
      exact_mod_cast (by linarith [hge b' hb'] : (-1 : ℤ) ≤ _)]
  rw [himg, Set.ncard_image_of_injective _ e.injective]

/-- Expresses the codimension-1 dual facet sum in `batyrevH11` in rank `5` as the explicit sum
over columns of `V` of `Set.ncard {y | IsFacetIntLat V a y}`. -/
theorem sum_codim1_dual_eq_sum_isFacetIntLat {m : ℕ}
    {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))} {V : Matrix (Fin 5) (Fin m) ℤ}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl 5) Δ)
    (hΔ_eq : Δ = polytopeOfMatrix V)
    (hextV : Δ.extremePoints ℝ =
      dualCharacter (isIntegralLattice_stdIncl 5) ''
        (stdDotChar '' (columnFinset V : Set (Fin 5 → ℤ))))
    (hinjV : Function.Injective (columnVec V)) :
    ∑' Γ : {G : Set (Fin 5 → ℝ) //
        IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank (stdIncl 5)},
      (interiorLatticePointCount (stdIncl 5) Γ.1 : ℤ) =
      ∑ a : Fin m, (Set.ncard {y : Fin 5 → ℤ | IsFacetIntLat V a y} : ℤ) := by
  classical
  let hi := isIntegralLattice_stdIncl 5; let e := stdDotEquiv 5
  let Δ' : Set (StrongDual ℝ (Fin 5 → ℝ)) := e '' dualPolar Δ
  have hpol'_symm : dualPolar Δ' = e.symm '' Δ := by
    ext y; simp only [Δ', mem_dualPolar, mem_image]
    have hpair (z : Fin 5 → ℝ) : e z y = e y z := by simp [e, stdDotEquiv_apply, mul_comm]
    have heq : (∀ z ∈ dualPolar Δ, -1 ≤ e y z) ↔ e y ∈ Δ := by
      rw [← mem_primalPolar, hΔ.primalPolar_dualPolar]
    refine ⟨fun hy ↦ ⟨e y, heq.mp fun z hz ↦ (hy _ ⟨z, hz, rfl⟩).trans_eq (hpair z),
      e.symm_apply_apply y⟩, ?_⟩
    rintro ⟨x, hx, rfl⟩ _ ⟨z, hz, rfl⟩; rw [hpair, e.apply_symm_apply]; exact hz x hx
  have hpol' : dualPolar Δ' = primalPolytopeOfMatrix V := by
    rw [hpol'_symm, hΔ_eq, polytopeOfMatrix_def]; ext y; simp [e]
  have hΔ'_ref : IsReflexivePolytope hi Δ' := by
    obtain ⟨S, hS⟩ := hΔ.isLatticePolytope_dualPolar
    refine ⟨⟨S.image stdDotChar, ?_⟩, ?_,
      by rw [hpol', primalPolytopeOfMatrix_def]; exact isLatticePolytope_latticePolytope _ _⟩
    · rw [show Δ' = e '' dualPolar Δ from rfl, hS, latticePolytope_def, latticePolytope_def]
      change e.toLinearEquiv.toLinearMap '' convexHull ℝ (stdIncl 5 '' ↑S) = _
      rw [e.toLinearEquiv.toLinearMap.image_convexHull, Finset.coe_image, Set.image_image,
        Set.image_image]
      congr 1; exact Set.image_congr fun w _ ↦ stdDotEquiv_stdIncl 5 w
    · rw [show (0 : StrongDual ℝ (Fin 5 → ℝ)) = e.toHomeomorph 0 by simp,
        show Δ' = e.toHomeomorph '' dualPolar Δ from rfl, ← e.toHomeomorph.image_interior]
      exact ⟨0, hΔ.zero_mem_interior_dualPolar, rfl⟩
  have hextV' : (dualPolar Δ').extremePoints ℝ =
      stdIncl 5 '' (columnFinset V : Set (Fin 5 → ℤ)) := by
    rw [hpol'_symm]; change (e.symm.toLinearEquiv '' Δ).extremePoints ℝ = _
    rw [← image_extremePoints e.symm.toLinearEquiv, hextV, Set.image_image, Set.image_image]
    exact Set.image_congr fun v _ ↦ e.injective (by
      change e (e.symm (dualCharacter hi (stdDotChar v))) = e (stdIncl 5 v)
      rw [e.apply_symm_apply, stdDotEquiv_stdIncl])
  let eA : (Fin 5 → ℝ) ≃ᴬ[ℝ] StrongDual ℝ (Fin 5 → ℝ) :=
    { e.toLinearEquiv.toAffineEquiv with
      continuous_toFun := e.continuous, continuous_invFun := e.symm.continuous }
  have hdim_eq (G : Set (Fin 5 → ℝ)) : affineDim (e '' G) = affineDim G := by
    have hvec : vectorSpan ℝ (e '' G) = (vectorSpan ℝ G).map e.toLinearMap := by
      rw [vectorSpan_def, vectorSpan_def, Submodule.map_span]; congr 1; ext v
      simp only [mem_image, Set.mem_vsub]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
                exact ⟨x - y, ⟨x, hx, y, hy, rfl⟩, map_sub e x y⟩,
        by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
           exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (map_sub e x y).symm⟩⟩
    rw [affineDim_def, affineDim_def, hvec,
      (e.toLinearEquiv.submoduleMap (vectorSpan ℝ G)).finrank_eq]
  let faceEquiv :
      {G : Set (Fin 5 → ℝ) //
          IsExposed ℝ (dualPolar Δ) G ∧ G.Nonempty ∧ affineDim G + 1 = latticeRank (stdIncl 5)} ≃
        {F : Set (StrongDual ℝ (Fin 5 → ℝ)) //
          IsExposed ℝ Δ' F ∧ F.Nonempty ∧ affineDim F + 1 = latticeRank (stdIncl 5)} :=
    { toFun := fun G ↦ ⟨e '' G.1, G.2.1.image_continuousAffineEquiv eA, G.2.2.1.image _,
        by rw [hdim_eq G.1]; exact G.2.2.2⟩
      invFun := fun F ↦ ⟨e.symm '' F.1, by
        have hP : eA.symm '' Δ' = dualPolar Δ := by
          ext y; simp only [Δ', eA, mem_image]
          exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; change e.symm (e z) ∈ _; simpa [e],
            fun hy ↦ ⟨e y, ⟨y, hy, rfl⟩, by change e.symm (e y) = y; simp [e]⟩⟩
        rw [← hP]; exact F.2.1.image_continuousAffineEquiv eA.symm, F.2.2.1.image _, by
        rw [← hdim_eq (e.symm '' F.1), Set.image_image]
        simpa [e] using F.2.2.2⟩
      left_inv := fun G ↦ Subtype.ext (by ext y; simp)
      right_inv := fun F ↦ Subtype.ext (by ext z; simp) }
  rw [← sum_codim1_primal_eq_sum_isFacetIntLat hΔ'_ref hpol' hextV' hinjV, ← faceEquiv.tsum_eq]
  refine tsum_congr fun Γ ↦ congrArg Nat.cast ?_
  exact (interiorLatticePointCount_congr hi (isIntegralLattice_dualCharacter hi)
    (stdDotCharEquiv 5) e.toLinearEquiv (fun z ↦ by
      change e (stdIncl 5 z) = dualCharacter hi (stdDotCharEquiv 5 z)
      rw [stdDotCharEquiv_apply]; exact stdDotEquiv_stdIncl 5 z) Γ.1).symm

/-! ### 4. Footnote 8 Four-Fold Relations and Conjecture 4.1 -/

/-- **Footnote 8 (`appendices.tex:234-237`)**: for any rank-`5` reflexive polytope `Δ`, the
Batyrev--Dais invariants satisfy `h^{2,2} = 44 + 4 h^{1,1} - 2 h^{1,2} + 4 h^{3,1}` and
`χ = 48 + 6 h^{1,1} - 6 h^{1,2} + 6 h^{3,1}`, while polar mirror symmetry
`Δ ↦ evalStrongDual V '' dualPolar Δ` exchanges `h^{1,1}` and `h^{3,1}` and leaves `h^{1,2}`,
`h^{2,2}`, and `χ` fixed.

In `PaperLib.Geometry.Toric.ReflexivePolytope.BatyrevHodge`, `batyrevH11`, `batyrevHDual1`,
and `batyrevH12Fourfold` are defined combinatorially via Batyrev--Dais face-sum lattice-point
formulas, whereas `batyrevH22Fourfold` and `batyrevEulerFourfold` are defined directly by the
closed-form linear combinations `44 + 4 h^{1,1} - 2 h^{1,2} + 4 h^{3,1}` and
`48 + 6 h^{1,1} - 6 h^{1,2} + 6 h^{3,1}` (`batyrevH22Fourfold_def`, `batyrevEulerFourfold_def`)
rather than via an independent smooth crepant resolution or stringy $E$-polynomial construction.
Consequently, conjuncts 1--2 hold directly by definition (without using `hΔ` or `hd`), while
conjuncts 3--5 (`batyrevH11 ↔ batyrevHDual1` and `batyrevH12Fourfold` invariance under polar
duality `Δ ↦ evalStrongDual V '' dualPolar Δ`) are genuine theorems proved from the
combinatorial face-sum formulas and polar duality (requiring `hΔ` and, for `h^{1,2}`, `hd`),
and conjuncts 6--7 follow from conjuncts 1--5. -/
theorem footnote8_fourfold_relations {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {i : N →+ V} (hi : IsIntegralLattice i)
    {Δ : Set (StrongDual ℝ V)} (hΔ : IsReflexivePolytope hi Δ) (hd : latticeRank i = 5) :
    let _ := hi.finiteDimensional
    let Δ' := evalStrongDual V '' dualPolar Δ
    let hi' := isIntegralLattice_dualCharacter hi
    batyrevH22Fourfold hi Δ =
        44 + 4 * batyrevH11 hi Δ - 2 * batyrevH12Fourfold hi Δ + 4 * batyrevHDual1 hi Δ ∧
      batyrevEulerFourfold hi Δ =
        48 + 6 * batyrevH11 hi Δ - 6 * batyrevH12Fourfold hi Δ + 6 * batyrevHDual1 hi Δ ∧
      batyrevH11 hi' Δ' = batyrevHDual1 hi Δ ∧
      batyrevHDual1 hi' Δ' = batyrevH11 hi Δ ∧
      batyrevH12Fourfold hi' Δ' = batyrevH12Fourfold hi Δ ∧
      batyrevH22Fourfold hi' Δ' = batyrevH22Fourfold hi Δ ∧
      batyrevEulerFourfold hi' Δ' = batyrevEulerFourfold hi Δ :=
  ⟨batyrevH22Fourfold_def hi Δ, batyrevEulerFourfold_def hi Δ,
    batyrevH11_polar hi hΔ, batyrevHDual1_polar hi hΔ,
    batyrevH12Fourfold_polar hi hΔ hd, batyrevH22Fourfold_polar hi hΔ hd,
    batyrevEulerFourfold_polar hi hΔ hd⟩

/-- **Conjecture 4.1 (`main.tex:376-378`)**: under `BerglundHeH11OneConjecture`, in the standard
rank-`5` lattice `stdIncl 5` there are finitely many, and precisely `15`, unimodular equivalence
classes of reflexive polytopes with `h^{1,1} = 1` and likewise `15` classes with `h^{3,1} = 1`. -/
theorem conjecture41_berglund_he (hConj : BerglundHeH11OneConjecture) :
    ({c : ReflexivePolytopeClass (isIntegralLattice_stdIncl 5) |
        batyrevH11Class (isIntegralLattice_stdIncl 5) c = 1}.Finite ∧
      Set.ncard {c : ReflexivePolytopeClass (isIntegralLattice_stdIncl 5) |
        batyrevH11Class (isIntegralLattice_stdIncl 5) c = 1} = 15) ∧
    ({c : ReflexivePolytopeClass (isIntegralLattice_stdIncl 5) |
        batyrevHDual1Class (isIntegralLattice_stdIncl 5) c = 1}.Finite ∧
      Set.ncard {c : ReflexivePolytopeClass (isIntegralLattice_stdIncl 5) |
        batyrevHDual1Class (isIntegralLattice_stdIncl 5) c = 1} = 15) :=
  ⟨(berglundHeH11OneConjecture_iff.mp hConj) (isIntegralLattice_stdIncl 5)
      (latticeRank_stdIncl 5),
    hConj.ncard_batyrevHDual1Class_eq_fifteen (isIntegralLattice_stdIncl 5)
      (latticeRank_stdIncl 5)⟩

end Papers.arxiv_2306_06159

end
