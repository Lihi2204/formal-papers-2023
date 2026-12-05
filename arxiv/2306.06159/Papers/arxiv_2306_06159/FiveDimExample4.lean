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

public import Papers.arxiv_2306_06159.FiveDimExample4Certs
public import Papers.arxiv_2306_06159.FiveDimHodge
public import Papers.arxiv_2306_06159.FitnessAndGA

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Convex.Exposed

/-!
# Appendix D Example 4 (`h^{1,1}=331, h^{1,2}=9, h^{1,3}=6`) for `arXiv:2306.06159v1`

Formalizes the third 5D reflexive polytope example from Appendix D (`ex4V`, `5 × 8`) of
Berglund--He--Heyes--Hirst--Jejjala--Lukas (`arXiv:2306.06159v1`), proving reflexivity, polar
duality, lattice counts (`12`, `364`, `27` dual facet-interior), Batyrev--Dais invariants
`(331, 9, 6, 1374, 2016)`, and `24, 224, 504 ∣ 2016` (`fluxFitness w₁ w₂ w₅ ex4Δ = 0`) under
standard Lean axioms (`appendices.tex:254-266`, `main.tex:380-393`).
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding affineDim_add_affineDim_dualFace_add_one batyrevEulerFourfold
  batyrevH11 batyrevH11_eq_sum batyrevH12Fourfold batyrevH12Fourfold_eq_sum batyrevH22Fourfold
  batyrevHDual1 batyrevHDual1_eq_sum dualFace dualFace_empty dualFace_primalFace
  interiorLatticePointCount interiorLatticePointCount_def isExposed_primalFace
  isIntegralLattice_stdIncl latticePointCount latticePointCount_def mem_dualFace primalFace
  stdIncl stdIncl_apply
open scoped Pointwise

namespace Papers.arxiv_2306_06159

/-! ### 2. Face Structure, Hodge Numbers, Euler Characteristic, and Flux Fitness -/

section Example4Hodge

private lemma dualChar_std (z : Fin 5 → ℤ) (y : Fin 5 → ℝ) :
    dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z) y = ∑ j : Fin 5, (z j : ℝ) * y j :=
  by rw [← stdDotEquiv_stdIncl, stdDotEquiv_apply]; simp [stdIncl_apply]
private lemma dualChar_stdIncl (z q : Fin 5 → ℤ) : dualCharacter (isIntegralLattice_stdIncl 5)
    (stdDotChar z) (stdIncl 5 q) = ((∑ j : Fin 5, z j * q j : ℤ) : ℝ) := by
  rw [dualChar_std]; simp [stdIncl_apply]
private lemma mem_ex4Q_iff {y : Fin 5 → ℝ} : y ∈ ex4Q ↔
    ∀ a : Fin 8, -1 ≤ ∑ j : Fin 5, (columnVec ex4V a j : ℝ) * y j := by
  rw [← dualPolar_ex4Δ, ex4Δ_def, dualPolar_polytopeOfMatrix_eq_polyhedron, TauCeti.mem_polyhedron]
  exact forall_congr' fun a ↦ by simp [evalDotLin_apply, columnVec_apply]
private lemma mem_ex4Δ_iff {x : StrongDual ℝ (Fin 5 → ℝ)} :
    x ∈ ex4Δ ↔ ∀ b : Fin 14, -1 ≤ x (stdIncl 5 (columnVec ex4QVerts b)) := by
  obtain ⟨w, rfl⟩ := (stdDotEquiv 5).surjective x
  rw [ex4Δ_def, polytopeOfMatrix_eq_image_polyhedron (ex4Δ_def ▸ isReflexivePolytope_ex4Δ)
    (ex4Δ_def ▸ ex4Q_def ▸ dualPolar_ex4Δ), (stdDotEquiv 5).injective.mem_set_image,
    TauCeti.mem_polyhedron]
  exact forall_congr' fun b ↦ by simp [evalDotLin_apply, stdDotEquiv_apply, stdIncl_apply, mul_comm]
private lemma col_ex4Q_mem (b : Fin 14) : stdIncl 5 (columnVec ex4QVerts b) ∈ ex4Q :=
  (ex4Q_def ▸ primalPolytopeOfMatrix_def ex4QVerts) ▸ mem_latticePolytope_of_mem
    (mem_columnFinset.mpr ⟨b, rfl⟩)
private lemma col_ex4Q_mem_dualFace {p : Fin 5 → ℤ} {b : Fin 14}
    (h : ∑ j : Fin 5, p j * ex4QVerts j b = -1) : stdIncl 5 (columnVec ex4QVerts b) ∈
      dualFace ex4Q {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar p)} :=
  ⟨col_ex4Q_mem b, fun _ heq ↦ by
    rw [heq, dualChar_stdIncl]; simp_rw [columnVec_apply]; exact_mod_cast h⟩
private lemma ex4_p2_mem : dualCharacter (isIntegralLattice_stdIncl 5)
    (stdDotChar ![1, 1, 1, 0, 0]) ∈ ex4Δ := mem_ex4Δ_iff.mpr fun b ↦ by
  rw [dualChar_stdIncl]; simp_rw [columnVec_apply]; exact_mod_cast
    (by decide : ∀ b : Fin 14, -1 ≤ ∑ j : Fin 5, (![1, 1, 1, 0, 0] : Fin 5 → ℤ) j * ex4QVerts j b) b

private lemma ex4_dualFace_p1_p3_int_zero {p : Fin 5 → ℤ}
    (hp : p = ![0, 0, 1, 0, 0] ∨ p = ![1, 1, 2, 0, 0]) : interiorLatticePointCount (stdIncl 5)
      (dualFace ex4Q {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar p)}) = 0 := by
  have hbounds (y : Fin 5 → ℝ) (hy : y ∈ dualFace ex4Q
      {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar p)}) :
      ((-1 : ℤ) : ℝ) ≤ LinearMap.proj (R := ℝ) (4 : Fin 5) y ∧
        LinearMap.proj (R := ℝ) (4 : Fin 5) y ≤ ((-1 : ℤ) : ℝ) + 1 := by
    have hm := mem_ex4Q_iff.mp hy.1; have hxy := hy.2 _ rfl; rw [dualChar_std] at hxy
    rcases ex4_face_witnesses.1 with ⟨v0, v1, _, _, v4, v5, _, v7⟩
    have h0 := v0 ▸ hm 0; have h1 := v1 ▸ hm 1; have h4 := v4 ▸ hm 4; have h5 := v5 ▸ hm 5
    have h7 := v7 ▸ hm 7; rcases hp with rfl | rfl
    all_goals simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg, Int.cast_one, Int.cast_zero,
      Int.cast_ofNat, LinearMap.proj_apply] at h0 h1 h4 h5 h7 hxy ⊢
    all_goals exact ⟨by linarith, by linarith⟩
  rcases ex4_face_witnesses.2.1 with ⟨_, _, _, _, hq6, hq7, _⟩
  exact interiorLatticePointCount_eq_zero_of_int_bounds (LinearMap.proj 4) (-1) hbounds
    ⟨_, col_ex4Q_mem_dualFace (b := 6) (by rcases hp with rfl | rfl <;> decide), by simp [hq6]⟩
    ⟨_, col_ex4Q_mem_dualFace (b := 7) (by rcases hp with rfl | rfl <;> decide), by simp [hq7]⟩
    fun n ↦ ⟨n 4, by simp⟩

private lemma affineDim_le_of_ker_surj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (hW : Module.finrank ℝ W = 5) {S : Set W} {k : ℕ}
    (L : W →ₗ[ℝ] (Fin k → ℝ)) (hsurj : Function.Surjective L)
    (hconst : ∀ x ∈ S, ∀ y ∈ S, L x = L y) : affineDim S ≤ 5 - k := by
  have hle : vectorSpan ℝ S ≤ LinearMap.ker L := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    simp [SetLike.mem_coe, LinearMap.mem_ker, hconst x hx y hy]
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin, hW] at hrk; rw [affineDim_def]; exact (Submodule.finrank_mono hle).trans
    (by omega)

private lemma primalFace_props_of_dualFace {Θ : Set (Fin 5 → ℝ)}
    (hΘ : IsExposed ℝ (dualPolar ex4Δ) Θ) (hne : Θ.Nonempty) (hdim_lt : affineDim Θ < 5) :
    let E := primalFace ex4Δ Θ
    IsExposed ℝ ex4Δ E ∧ E.Nonempty ∧ E ≠ ex4Δ ∧ affineDim E + affineDim Θ + 1 = 5 := by
  have hE_exp := isExposed_primalFace isReflexivePolytope_ex4Δ hΘ
  have hbip := dualFace_primalFace isReflexivePolytope_ex4Δ hΘ
  have hE_ne : (primalFace ex4Δ Θ).Nonempty := by_contra fun hemp ↦ by
    rw [not_nonempty_iff_eq_empty] at hemp; change dualFace (dualPolar ex4Δ) _ = Θ at hbip
    rw [hemp, dualFace_empty] at hbip; have := isReflexivePolytope_ex4Δ.polar.affineDim_eq
    rw [hbip, latticeRank_stdIncl 5] at this; omega
  have hE_prop : primalFace ex4Δ Θ ≠ ex4Δ := fun hEq ↦ by
    obtain ⟨y, hy⟩ := hne; have := (show y ∈ dualFace (dualPolar ex4Δ) (primalFace ex4Δ Θ) from by
      rw [hbip]; exact hy).2 0 (hEq.symm ▸ isReflexivePolytope_ex4Δ.zero_mem); simp at this
  have hsum := (affineDim_add_affineDim_dualFace_add_one isReflexivePolytope_ex4Δ
    hE_exp hE_ne hE_prop).2.2; rw [hbip, latticeRank_stdIncl 5] at hsum
  exact ⟨hE_exp, hE_ne, hE_prop, hsum⟩

private lemma ex4_primalFace_lattice_cases {F : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hF : IsExposed ℝ ex4Δ F) (hF_prop : F ≠ ex4Δ) (hdim1 : 1 ≤ affineDim F) {z : Fin 5 → ℤ}
    (hz : dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z) ∈ intrinsicInterior ℝ F) :
    (z = ![0, 0, 1, 0, 0] ∨ z = ![1, 1, 1, 0, 0] ∨ z = ![1, 1, 2, 0, 0]) ∧
      (dualFace ex4Q F = dualFace ex4Q {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z)}
        ∧ F = primalFace ex4Δ
          (dualFace ex4Q {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z)})) := by
  have heq := dualPolar_ex4Δ ▸
    eq_primalFace_dualFace_singleton_of_mem_intrinsicInterior isReflexivePolytope_ex4Δ hF hz
  rcases ex4P_lattice_trichotomy z (hF.subset (intrinsicInterior_subset hz)) with
    rfl | hv | rfl | rfl | rfl
  · exact absurd (by simpa [← stdDotCharEquiv_apply] using intrinsicInterior_subset hz)
      (zero_notMem_proper_exposed isReflexivePolytope_ex4Δ.zero_mem_interior hF hF_prop)
  · have hext : dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar z) ∈ ex4Δ.extremePoints ℝ :=
      by rw [extremePoints_ex4Δ]; exact ⟨stdDotChar z, ⟨z, Finset.mem_coe.mpr hv, rfl⟩, rfl⟩
    exact absurd hz (extremePoint_notMem_intrinsicInterior_of_one_le_affineDim hdim1
      ⟨intrinsicInterior_subset hz, fun _ hx₁ _ hx₂ hseg ↦
        hext.2 (hF.subset hx₁) (hF.subset hx₂) hseg⟩)
  exacts [⟨Or.inl rfl, heq⟩, ⟨Or.inr (Or.inl rfl), heq⟩, ⟨Or.inr (Or.inr rfl), heq⟩]

private lemma ex4_theta2_props :
    let x₂ := dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar ![1, 1, 1, 0, 0])
    let Θ₂ := dualFace ex4Q {x₂}
    (IsExposed ℝ ex4Q Θ₂ ∧ Θ₂.Nonempty ∧ affineDim Θ₂ = 2) ∧
      interiorLatticePointCount (stdIncl 5) Θ₂ = 9 ∧
      interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5))
        (primalFace ex4Δ Θ₂) = 1 ∧ affineDim (primalFace ex4Δ Θ₂) = 2 := by
  let hi := isIntegralLattice_stdIncl 5; let x₂ := dualCharacter hi (stdDotChar ![1, 1, 1, 0, 0])
  let Θ₂ := dualFace ex4Q {x₂}; let E₂ := primalFace ex4Δ Θ₂
  let q (b : Fin 14) := stdIncl 5 (columnVec ex4QVerts b)
  rcases ex4_face_witnesses.2.1 with ⟨hq0w, hq1w, _, hq5w, _⟩
  have hq_mem {b : Fin 14} (hb : b ∈ ({0, 1, 4, 5} : Finset (Fin 14))) : q b ∈ Θ₂ :=
    col_ex4Q_mem_dualFace (by revert b hb; decide)
  have hq0 := hq_mem (b := 0) (by simp); have hq1 := hq_mem (b := 1) (by simp)
  have hq5 := hq_mem (b := 5) (by simp)
  have hΘ_exp : IsExposed ℝ ex4Q Θ₂ := fun _ ↦ ⟨-x₂, by
    ext y; simp only [Θ₂, mem_dualFace, mem_singleton_iff, forall_eq, mem_ofPred_eq]
    refine ⟨fun ⟨hyQ, _⟩ ↦ ⟨hyQ, fun z hzQ ↦ ?_⟩, fun ⟨hyQ, hmax⟩ ↦ ⟨hyQ, ?_⟩⟩
    · change -x₂ z ≤ -x₂ y; linarith [(dualPolar_ex4Δ.symm ▸ hzQ) x₂ ex4_p2_mem]
    · have hle := hmax _ (col_ex4Q_mem 0); have hq0v := hq0.2 _ rfl
      have hge := (dualPolar_ex4Δ.symm ▸ hyQ) x₂ ex4_p2_mem; change -x₂ _ ≤ -x₂ y at hle; linarith⟩
  have hΘ_eqs {y : Fin 5 → ℝ} (hy : y ∈ Θ₂) : y 2 = 1 ∧ y 3 = 3 ∧ y 0 + y 1 = -2 ∧
      ((-3 : ℤ) : ℝ) ≤ y 0 ∧ y 0 ≤ ((1 : ℤ) : ℝ) ∧ ((-3 : ℤ) : ℝ) ≤ y 0 + y 4 ∧
      y 0 + y 4 ≤ ((1 : ℤ) : ℝ) := by
    have hm := mem_ex4Q_iff.mp hy.1; have hxy := hy.2 _ rfl; rw [dualChar_std] at hxy
    rcases ex4_face_witnesses.1 with ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩
    have h0 := v0 ▸ hm 0; have h1 := v1 ▸ hm 1; have h2 := v2 ▸ hm 2; have h3 := v3 ▸ hm 3
    have h4 := v4 ▸ hm 4; have h5 := v5 ▸ hm 5; have h6 := v6 ▸ hm 6; have h7 := v7 ▸ hm 7
    simp only [Fin.sum_univ_five, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
      at h0 h1 h2 h3 h4 h5 h6 h7 hxy
    norm_num; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith, by linarith⟩
  have hΘ_dim_ge : 2 ≤ affineDim Θ₂ := by
    have hli : LinearIndependent ℝ ![q 1 - q 0, q 5 - q 0] := Fintype.linearIndependent_iff.mpr
      fun f hf k ↦ by have h4 := congrFun hf 4; have h0 := congrFun hf 0; simp only
        [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, q, stdIncl_apply, hq0w, hq1w, hq5w,
          Pi.sub_apply] at h4 h0; norm_num at h4 h0; fin_cases k <;> dsimp <;> linarith
    rw [affineDim_def, ← (finrank_span_eq_card hli).trans (Fintype.card_fin 2)]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ by
      fin_cases k <;> [exact vsub_mem_vectorSpan ℝ hq1 hq0; exact vsub_mem_vectorSpan ℝ hq5 hq0])
  let LΘ : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := ⟨⟨fun y k ↦ match k with
    | 0 => y 2 | 1 => y 3 | 2 => y 0 + y 1, fun _ _ ↦ by ext k; fin_cases k <;> simp
      [add_add_add_comm]⟩, fun _ _ ↦ by ext k; fin_cases k <;> simp [mul_add]⟩
  have hΘ_dim_le : affineDim Θ₂ ≤ 2 := affineDim_le_of_ker_surj (by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]) LΘ (fun c ↦ ⟨![c 2, 0, c 0, c 1, 0],
      by ext k; fin_cases k <;> simp [LΘ]⟩) fun x hx y hy ↦ by
    have hx' := hΘ_eqs hx; have hy' := hΘ_eqs hy; ext k; fin_cases k <;>
      simp [LΘ, hx'.1, hy'.1, hx'.2.1, hy'.2.1, hx'.2.2.1, hy'.2.2.1]
  have hΘ_dim : affineDim Θ₂ = 2 := by omega
  obtain ⟨hE_exp, _, hE_prop, hE_sum⟩ := primalFace_props_of_dualFace
    (dualPolar_ex4Δ ▸ hΘ_exp) ⟨_, hq0⟩ (by omega)
  have hE_dim : affineDim E₂ = 2 := by change affineDim E₂ + affineDim Θ₂ + 1 = 5 at hE_sum; omega
  have hΘ_int : interiorLatticePointCount (stdIncl 5) Θ₂ = 9 := by
    let φ : Fin 8 → (Fin 5 → ℝ) →L[ℝ] ℝ := fun a ↦ stdDotEquiv 5 (stdIncl 5 (columnVec ex4V a))
    have hφZ (a : Fin 8) (v : Fin 5 → ℤ) : φ a (stdIncl 5 v) =
        ((∑ j : Fin 5, ex4V j a * v j : ℤ) : ℝ) := by
      simp [φ, stdDotEquiv_apply, stdIncl_apply, columnVec_apply]
    have hΘ_poly : Θ₂ = {u : Fin 5 → ℝ | (∀ a : Fin 8, -1 ≤ φ a u) ∧
        ∀ a ∈ ({2, 3, 4, 6} : Finset (Fin 8)), φ a u = -1} := by
      have hsum (u : Fin 5 → ℝ) : φ 2 u + φ 3 u + φ 4 u + φ 6 u = 4 * x₂ u := by
        rcases ex4_face_witnesses.1 with ⟨_, _, v2, v3, v4, _, v6, _⟩; dsimp only [x₂]
        rw [dualChar_std]; simp [φ, stdDotEquiv_apply, stdIncl_apply, v2, v3, v4, v6,
          Fin.sum_univ_five]; ring
      ext u; simp only [Θ₂, mem_dualFace, mem_singleton_iff, forall_eq, mem_ofPred_eq, mem_ex4Q_iff]
      simp_rw [show ∀ a, ∑ j : Fin 5, (columnVec ex4V a j : ℝ) * u j = φ a u from
        fun a ↦ by simp [φ, stdDotEquiv_apply, stdIncl_apply]]
      refine ⟨fun ⟨hle, _⟩ ↦ ⟨hle, fun a ha ↦ ?_⟩, fun ⟨hle, hB⟩ ↦ ⟨hle, ?_⟩⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> linarith [hsum u, hle 2, hle 3, hle 4, hle 6]
      · linarith [hsum u, hB 2 (by simp), hB 3 (by simp), hB 4 (by simp), hB 6 (by simp)]
    let S : Finset (ℤ × ℤ) := ({-2, -1, 0} : Finset ℤ) ×ˢ ({-2, -1, 0} : Finset ℤ)
    let f : ℤ × ℤ → (Fin 5 → ℤ) := fun p ↦ ![p.1, -2 - p.1, 1, 3, p.2 - p.1]
    have hf_inj : Function.Injective f := fun p q h ↦ Prod.ext (congrFun h 0)
      (by have h0 := congrFun h 0; have h4 := congrFun h 4; dsimp [f] at h0 h4; omega)
    have hS_ok : ∀ p ∈ S, (∀ a : Fin 8, -1 ≤ ∑ j : Fin 5, ex4V j a * f p j) ∧
        (∀ a ∈ ({2, 3, 4, 6} : Finset (Fin 8)), ∑ j : Fin 5, ex4V j a * f p j = -1) ∧
        (∀ a ∉ ({2, 3, 4, 6} : Finset (Fin 8)), -1 < ∑ j : Fin 5, ex4V j a * f p j) := by decide
    have himg : {y : Fin 5 → ℤ | stdIncl 5 y ∈ intrinsicInterior ℝ Θ₂} =
        (S.image f : Set (Fin 5 → ℤ)) := by
      ext y; simp only [mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
      refine ⟨fun hy ↦ ?_, fun ⟨p, hp, hpy⟩ ↦ hpy ▸ ?_⟩
      · obtain ⟨hy2, hy3, hy01, _⟩ := hΘ_eqs (intrinsicInterior_subset hy)
        have hs0 := strict_ineq_of_mem_intrinsicInterior (LinearMap.proj 0)
          (fun u hu ↦ ⟨(hΘ_eqs hu).2.2.2.1, (hΘ_eqs hu).2.2.2.2.1⟩)
          ⟨_, hq0, by simp [q, hq0w]; norm_num⟩ ⟨_, hq5, by simp [q, hq5w]; norm_num⟩ hy
        let φ04 : (Fin 5 → ℝ) →ₗ[ℝ] ℝ := ⟨⟨fun u ↦ u 0 + u 4, fun _ _ ↦ by
          simp [add_add_add_comm]⟩, fun _ _ ↦ by simp [mul_add]⟩
        have hs1 := strict_ineq_of_mem_intrinsicInterior φ04 (a := ((-3 : ℤ) : ℝ))
          (b := ((1 : ℤ) : ℝ)) (fun u hu ↦ ⟨(hΘ_eqs hu).2.2.2.2.2.1, (hΘ_eqs hu).2.2.2.2.2.2⟩)
          ⟨_, hq0, by simp [φ04, q, hq0w]; norm_num⟩ ⟨_, hq5, by simp [φ04, q, hq5w]; norm_num⟩ hy
        dsimp only [φ04, LinearMap.coe_mk, AddHom.coe_mk] at hs1
        simp only [LinearMap.proj_apply, stdIncl_apply] at hs0 hs1 hy2 hy3 hy01
        norm_cast at hs0 hs1 hy2 hy3 hy01
        exact ⟨(y 0, y 0 + y 4), Finset.mem_product.mpr ⟨by simp; omega, by simp; omega⟩,
          by ext j; fin_cases j <;> simp [f] <;> omega⟩
      · obtain ⟨h1, h2, h3⟩ := hS_ok p hp; rw [hΘ_poly]
        refine mem_intrinsicInterior_polyhedronFace_of_strict φ {2, 3, 4, 6} ⟨fun a ↦ by
          rw [hφZ]; exact_mod_cast h1 a, fun a ha ↦ by rw [hφZ]; exact_mod_cast h2 a ha⟩
          fun a ha ↦ by rw [hφZ]; exact_mod_cast h3 a ha
    rw [interiorLatticePointCount_def, latticePointCount_def, himg, Set.ncard_coe_finset,
      Finset.card_image_of_injective _ hf_inj]; decide
  have hE_int : interiorLatticePointCount (dualCharacter hi) E₂ = 1 := by
    have hx₂E : x₂ ∈ E₂ := ⟨ex4_p2_mem, fun y hy ↦ hy.2 _ rfl⟩
    let ψ (b : Fin 14) := ContinuousLinearMap.apply ℝ ℝ (q b)
    have hx₂_int : x₂ ∈ intrinsicInterior ℝ E₂ := by
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ E₂ hx₂E, Filter.mem_of_superset ((isOpen_iInter_of_finite fun b :
        {b : Fin 14 // b ∉ ({0, 1, 4, 5} : Finset (Fin 14))} ↦ isOpen_lt (continuous_const :
          Continuous fun _ ↦ (-1 : ℝ)) (ψ b.1).continuous).mem_nhds
        (mem_iInter.mpr fun ⟨b, hb⟩ ↦ by
          simp only [mem_ofPred_eq, ψ, ContinuousLinearMap.apply_apply, q]
          dsimp only [x₂]; rw [dualChar_stdIncl]; simp_rw [columnVec_apply]
          have hnb : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ 4 ∧ b ≠ 5 := by simpa [not_or] using hb
          exact_mod_cast Int.lt_of_lt_of_le (by norm_num : (-1 : ℤ) < 0) (by
            rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
            exact ex4_face_witnesses.2.2.2 b hnb.1 hnb.2.1 hnb.2.2.1 hnb.2.2.2)))
        fun u huU hu_span ↦ ?_⟩
      have hu_face : ∀ y ∈ Θ₂, u y = -1 := fun y hy ↦ by
        have hle : vectorSpan ℝ E₂ ≤ LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ y).toLinearMap :=
          by rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩
             simp [LinearMap.mem_ker, ha.2 y hy, hb.2 y hy]
        have hker : (u - x₂) y = 0 := by simpa using hle (show u - x₂ ∈ vectorSpan ℝ E₂ from by
          rw [← vsub_eq_sub, ← direction_affineSpan]
          exact AffineSubspace.vsub_mem_direction hu_span (subset_affineSpan ℝ E₂ hx₂E))
        linarith [hx₂E.2 y hy, show (u - x₂) y = u y - x₂ y from rfl]
      exact ⟨mem_ex4Δ_iff.mpr fun b ↦ if hb : b ∈ ({0, 1, 4, 5} : Finset (Fin 14))
        then (hu_face _ (hq_mem hb)).symm.le else le_of_lt (mem_iInter.mp huU ⟨b, hb⟩), hu_face⟩
    have himg : {m : (Fin 5 → ℤ) →+ ℤ | dualCharacter hi m ∈ intrinsicInterior ℝ E₂} =
        {stdDotChar ![1, 1, 1, 0, 0]} := by
      ext m; obtain ⟨z, rfl⟩ := (stdDotCharEquiv 5).surjective m
      simp only [mem_ofPred_eq, mem_singleton_iff, stdDotCharEquiv_apply]
      refine ⟨fun hz ↦ ?_, fun h ↦ h ▸ hx₂_int⟩
      have hq := (intrinsicInterior_subset hz).2 _ hq0
      dsimp only [q] at hq; rw [dualChar_stdIncl, hq0w] at hq
      rcases (ex4_primalFace_lattice_cases hE_exp hE_prop (by omega) hz).1 with rfl | rfl | rfl <;>
        first | rfl | norm_cast at hq
    rw [interiorLatticePointCount_def, latticePointCount_def, himg, Set.ncard_singleton]
  exact ⟨⟨hΘ_exp, ⟨_, hq0⟩, hΘ_dim⟩, hΘ_int, hE_int, hE_dim⟩
private lemma ex4_dualFace_prod_eq_zero {Θ : Set (Fin 5 → ℝ)}
    (hΘ : IsExposed ℝ (dualPolar ex4Δ) Θ) (hne : Θ.Nonempty) (hdim : affineDim Θ ≤ 3)
    (hne2 : Θ ≠ dualFace ex4Q
      {dualCharacter (isIntegralLattice_stdIncl 5) (stdDotChar ![1, 1, 1, 0, 0])}) :
    (interiorLatticePointCount (stdIncl 5) Θ : ℤ) * (interiorLatticePointCount
      (dualCharacter (isIntegralLattice_stdIncl 5)) (primalFace ex4Δ Θ) : ℤ) = 0 := by
  let hi := isIntegralLattice_stdIncl 5
  by_cases hE0 : interiorLatticePointCount (dualCharacter hi) (primalFace ex4Δ Θ) = 0
  · simp [hE0]
  · obtain ⟨hE_exp, _, hE_prop, hsum⟩ := primalFace_props_of_dualFace hΘ hne (by omega)
    obtain ⟨m, hm⟩ := show Set.Nonempty {m : (Fin 5 → ℤ) →+ ℤ | dualCharacter hi m ∈
        intrinsicInterior ℝ (primalFace ex4Δ Θ)} from Set.nonempty_of_ncard_ne_zero
      (by rw [← latticePointCount_def, ← interiorLatticePointCount_def]; exact hE0)
    obtain ⟨z, rfl⟩ := (stdDotCharEquiv 5).surjective m; rw [stdDotCharEquiv_apply] at hm
    obtain ⟨hzp, hdual, _⟩ := ex4_primalFace_lattice_cases hE_exp hE_prop (by omega) hm
    rw [← dualPolar_ex4Δ, dualFace_primalFace isReflexivePolytope_ex4Δ hΘ,
      dualPolar_ex4Δ] at hdual
    rcases hzp with rfl | rfl | rfl <;> first | exact absurd hdual hne2 |
      rw [hdual, ex4_dualFace_p1_p3_int_zero (by simp), Nat.cast_zero, zero_mul]
private lemma ex4_primalFace_interior_eq_zero {F : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hF : IsExposed ℝ ex4Δ F) (hdim3 : 3 ≤ affineDim F)
    (hdim_lt : affineDim F < latticeRank (stdIncl 5)) :
    interiorLatticePointCount (dualCharacter (isIntegralLattice_stdIncl 5)) F = 0 := by
  let hi := isIntegralLattice_stdIncl 5
  have h678 {p : Fin 5 → ℤ} (hp : p = ![0, 0, 1, 0, 0] ∨ p = ![1, 1, 2, 0, 0]) :
      affineDim (primalFace ex4Δ (dualFace ex4Q {dualCharacter hi (stdDotChar p)})) ≤ 2 := by
    let _ := (isIntegralLattice_dualCharacter hi).finiteDimensional
    rcases ex4_face_witnesses.2.1 with ⟨_, _, _, _, hq6, hq7, hq8, _⟩
    let app (b : Fin 14) : StrongDual ℝ (Fin 5 → ℝ) →ₗ[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (stdIncl 5 (columnVec ex4QVerts b))).toLinearMap
    exact affineDim_le_of_ker_surj (by rw [(stdDotEquiv 5).symm.toLinearEquiv.finrank_eq,
        Module.finrank_fintype_fun_eq_card, Fintype.card_fin]) (LinearMap.pi ![app 6, app 7, app 8])
      (fun c ↦ ⟨stdDotEquiv 5 ![c 1 + 3 * (c 2 - c 0) / 2, 0, 0, (c 2 - c 0) / 2, c 1 - c 0], by
        ext k; fin_cases k <;> simp [app, stdDotEquiv_apply, stdIncl_apply, hq6, hq7, hq8,
          Fin.sum_univ_five] <;> ring⟩) fun _ hu _ hv ↦ by
        ext k; fin_cases k <;> refine (hu.2 _ (col_ex4Q_mem_dualFace ?_)).trans
          (hv.2 _ (col_ex4Q_mem_dualFace ?_)).symm <;> rcases hp with rfl | rfl <;> decide
  rw [interiorLatticePointCount_def, latticePointCount_def, show {m | dualCharacter hi m ∈
    intrinsicInterior ℝ F} = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
      obtain ⟨z, rfl⟩ := (stdDotCharEquiv 5).surjective m; rw [stdDotCharEquiv_apply] at hm
      have hF_prop : F ≠ ex4Δ := fun hEq ↦ by
        have := isReflexivePolytope_ex4Δ.affineDim_eq; rw [hEq] at hdim_lt; omega
      obtain ⟨hzp, _, hpri⟩ := ex4_primalFace_lattice_cases hF hF_prop (by omega) hm
      have hle : affineDim F ≤ 2 := hpri ▸ by
        rcases hzp with rfl | rfl | rfl
        exacts [h678 (Or.inl rfl), le_of_eq ex4_theta2_props.2.2.2, h678 (Or.inr rfl)]
      omega, Set.ncard_empty]

/-- Batyrev stringy Hodge number `h^{1, 1}(Z_{ex4Δ}) = 331` (`appendices.tex:265`). -/
theorem batyrevH11_ex4Δ : batyrevH11 (isIntegralLattice_stdIncl 5) ex4Δ = 331 := by
  let hi := isIntegralLattice_stdIncl 5
  obtain ⟨facets, codim2, hfacets, _, hbat⟩ := batyrevH11_eq_sum hi isReflexivePolytope_ex4Δ
  have hts := sum_codim1_dual_eq_sum_isFacetIntLat isReflexivePolytope_ex4Δ ex4Δ_def
    extremePoints_ex4Δ ex4V_injective
  rw [tsum_eq_sum (s := facets) (fun Γ hΓ ↦ absurd (hfacets Γ) hΓ),
    ex4_dualFacetInterior_sum] at hts
  rw [hbat, latticePointCount_ex4Q, hts, Finset.sum_eq_zero (fun Θ _ ↦ ex4_dualFace_prod_eq_zero
      Θ.2.1 Θ.2.2.1 (by have := latticeRank_stdIncl 5; have := Θ.2.2.2; omega) fun h ↦ by
        have := latticeRank_stdIncl 5; have := Θ.2.2.2; have := ex4_theta2_props.1.2.2
        rw [← h] at this; omega),
    latticeRank_stdIncl 5]; norm_num

/-- Batyrev--Dais stringy Hodge number `h^{1, 2}(Z_{ex4Δ}) = 9` (`appendices.tex:265`). -/
theorem batyrevH12Fourfold_ex4Δ : batyrevH12Fourfold (isIntegralLattice_stdIncl 5) ex4Δ = 9 := by
  let hi := isIntegralLattice_stdIncl 5
  obtain ⟨codim3, hcodim3, hbat⟩ := batyrevH12Fourfold_eq_sum hi isReflexivePolytope_ex4Δ
  obtain ⟨⟨hΘ_exp, hΘ_ne, hΘ_dim⟩, hΘ_int, hE_int, _⟩ := ex4_theta2_props
  let Θ₂ := dualFace ex4Q {dualCharacter hi (stdDotChar ![1, 1, 1, 0, 0])}
  rw [hbat, Finset.sum_eq_single ⟨Θ₂, dualPolar_ex4Δ ▸ hΘ_exp, hΘ_ne,
      by rw [latticeRank_stdIncl 5, show affineDim Θ₂ = 2 from hΘ_dim]⟩]
  · dsimp only [Θ₂, hi]; rw [hΘ_int, hE_int]; norm_num
  · intro Θ _ hne; have := latticeRank_stdIncl 5; have := Θ.2.2.2
    exact ex4_dualFace_prod_eq_zero Θ.2.1 Θ.2.2.1 (by omega) fun h ↦ hne (Subtype.ext h)
  · intro h; exact absurd (hcodim3 _) h

/-- Batyrev stringy Hodge number `h^{1, 3}(Z_{ex4Δ}) = 6` (`appendices.tex:265`). -/
theorem batyrevHDual1_ex4Δ : batyrevHDual1 (isIntegralLattice_stdIncl 5) ex4Δ = 6 := by
  let hi := isIntegralLattice_stdIncl 5
  obtain ⟨facets, codim2, _, _, hbat⟩ := batyrevHDual1_eq_sum hi isReflexivePolytope_ex4Δ
  rw [hbat, ← numLatticePoints_def, numLatticePoints_ex4Δ, Finset.sum_eq_zero (fun F _ ↦ by
      have := latticeRank_stdIncl 5; have := F.2.2.2
      rw [ex4_primalFace_interior_eq_zero F.2.1 (by omega) (by omega), Nat.cast_zero]),
    Finset.sum_eq_zero (fun E _ ↦ by
      have := latticeRank_stdIncl 5; have := E.2.2.2
      rw [ex4_primalFace_interior_eq_zero E.2.1 (by omega) (by omega), Nat.cast_zero, zero_mul]),
    latticeRank_stdIncl 5]; norm_num

/-- Batyrev--Dais stringy Hodge number `h^{2, 2}(Z_{ex4Δ}) = 1374` (`appendices.tex:265`). -/
theorem batyrevH22Fourfold_ex4Δ : batyrevH22Fourfold (isIntegralLattice_stdIncl 5) ex4Δ = 1374 := by
  simpa [batyrevH11_ex4Δ, batyrevH12Fourfold_ex4Δ, batyrevHDual1_ex4Δ] using
    (footnote8_fourfold_relations _ isReflexivePolytope_ex4Δ (latticeRank_stdIncl 5)).1

/-- Stringy Euler characteristic `χ(Z_{ex4Δ}) = 2016` (`appendices.tex:265`). -/
theorem batyrevEulerFourfold_ex4Δ :
    batyrevEulerFourfold (isIntegralLattice_stdIncl 5) ex4Δ = 2016 := by
  simpa [batyrevH11_ex4Δ, batyrevH12Fourfold_ex4Δ, batyrevHDual1_ex4Δ] using
    (footnote8_fourfold_relations _ isReflexivePolytope_ex4Δ (latticeRank_stdIncl 5)).2.1

/-- Divisibility of `χ(Z_{ex4Δ}) = 2016` by `24`, `224`, and `504` (`main.tex:380-393`) and
vanishing of the flux-targeted GA fitness `fluxFitness w₁ w₂ w₅ ex4Δ` for positive weights. -/
theorem ex4_euler_divisibility_and_fluxFitness :
    (24 : ℤ) ∣ 2016 ∧ (224 : ℤ) ∣ 2016 ∧ (504 : ℤ) ∣ 2016 ∧
      (2016 : ℤ) ∣ batyrevEulerFourfold (isIntegralLattice_stdIncl 5) ex4Δ ∧
      ∀ {w₁ w₂ w₅ : ℝ}, 0 < w₁ → 0 < w₂ → 0 < w₅ → fluxFitness w₁ w₂ w₅ ex4Δ = 0 :=
  ⟨⟨84, by norm_num⟩, ⟨9, by norm_num⟩, ⟨4, by norm_num⟩, by rw [batyrevEulerFourfold_ex4Δ],
    fun hw₁ hw₂ hw₅ ↦ (fluxFitness_eq_zero_iff_dvd_2016 hw₁ hw₂ hw₅
      isReflexivePolytope_ex4Δ.isLatticePolytope).mpr ⟨isReflexivePolytope_ex4Δ,
        by rw [batyrevEulerFourfold_ex4Δ]⟩⟩

end Example4Hodge

end Papers.arxiv_2306_06159

end
