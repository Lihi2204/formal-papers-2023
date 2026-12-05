/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff
public import Papers.arxiv_2310_19569.StratifiedIntro
public import Papers.arxiv_2310_19569.QuasiPolynomialThreshold
public import Papers.arxiv_2310_19569.WakatsukiGraph

import Mathlib.RingTheory.Polynomial.Content

/-!
# Stratified Generating Functions, Main Quasi-Polynomial Thresholds, and BFS Truncation

Formalizes Definition 4.21, Theorem 4.22 (`\label{thm:main}`, lines 2046–2123),
Corollary 4.23 (`\label{cor:main}`, lines 2127–2161), Remark 4.24 (`\label{rmk:NSMN}`, lines
2164–2167), the breadth-first search truncation formula (lines 164–168), and a joint non-vacuity
witness on `wakatsukiGraph` (Example 4.13) of Inoue–Nakamura (`arXiv:2310.19569`; staged
`bound_v12.tex`).
-/

public section
namespace Papers.arxiv_2310_19569
open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal Polynomial

/-! ### 1. Polynomial, Power-Series, and Inclusion-Exclusion Helpers -/

section PolyHelpers
private theorem one_sub_X_ne_zero_int : (1 - Polynomial.X : ℤ[X]) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h; simp at hc
private theorem one_sub_X_pow_ne_zero_int {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : ℤ[X]) ≠ 0 := fun h ↦ by
  have hc := congrArg (fun p : ℤ[X] ↦ p.coeff 0) h; simp [hk.ne] at hc
private theorem natDegree_one_sub_X_pow_int {k : ℕ} (hk : 0 < k) :
    (1 - Polynomial.X ^ k : ℤ[X]).natDegree = k :=
  le_antisymm ((Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_X_pow_le k))) (Polynomial.le_natDegree_of_ne_zero <| by
      rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_pow]; simp [hk.ne'])
private theorem one_sub_X_pow_dvd_of_dvd_int {a b : ℕ} (hab : a ∣ b) :
    (1 - Polynomial.X ^ a : ℤ[X]) ∣ (1 - Polynomial.X ^ b) := by
  rcases hab with ⟨q, rfl⟩; refine ⟨∑ i ∈ Finset.range q, (Polynomial.X ^ a : ℤ[X]) ^ i, ?_⟩
  rw [pow_mul, show (1 : ℤ[X]) - (Polynomial.X ^ a) ^ q = -((Polynomial.X ^ a) ^ q - 1) by ring,
    ← mul_geom_sum]; ring
private theorem poly_ne_zero_of_coeff_zero_eq_one {D Q : ℤ[X]} {F : PowerSeries ℤ}
    (hD : D ≠ 0) (hF0 : PowerSeries.coeff 0 F = 1)
    (hEq : (D : PowerSeries ℤ) * F = (Q : PowerSeries ℤ)) : Q ≠ 0 := fun hQ0 ↦ by
  rw [hQ0, Polynomial.coe_zero] at hEq
  let k := D.natTrailingDegree; have hc := congrArg (PowerSeries.coeff k) hEq
  rw [map_zero, PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)] at hc
  · rw [Polynomial.coeff_coe, hF0, mul_one] at hc; exact Polynomial.trailingCoeff_ne_zero.mpr hD hc
  · rintro ⟨i, j⟩ hij hne; have hij_eq : i + j = k := Finset.mem_antidiagonal.mp hij
    have hj_ne : j ≠ 0 := fun hj0 ↦ hne (Prod.ext (by omega) hj0)
    rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega), zero_mul]
  · intro hnot; exact False.elim (hnot (Finset.mem_antidiagonal.mpr (Nat.add_zero k)))
private theorem mul_poly_clear_denom {D₁ D₂ P₁ : ℤ[X]} {F : PowerSeries ℤ} {β₀ : ℝ}
    (hβ₀ : 0 ≤ β₀) (hdvd : D₁ ∣ D₂) (hD₂ : D₂ ≠ 0)
    (hdeg : (P₁.natDegree : ℝ) ≤ β₀ + (D₁.natDegree : ℝ))
    (hEq : (((1 - Polynomial.X) * D₁ : ℤ[X]) : PowerSeries ℤ) * F = (P₁ : PowerSeries ℤ)) :
    ∃ P₂ : ℤ[X], (P₂.natDegree : ℝ) ≤ β₀ + (D₂.natDegree : ℝ) ∧
      (((1 - Polynomial.X) * D₂ : ℤ[X]) : PowerSeries ℤ) * F = (P₂ : PowerSeries ℤ) ∧
      (P₁ ≠ 0 → P₂ ≠ 0) := by
  rcases hdvd with ⟨C, rfl⟩
  have hD₁ := left_ne_zero_of_mul hD₂; have hC := right_ne_zero_of_mul hD₂
  refine ⟨P₁ * C, ?_, ?_, fun hP₁ ↦ mul_ne_zero hP₁ hC⟩
  · rcases eq_or_ne P₁ 0 with rfl | hP₁
    · simp only [zero_mul, Polynomial.natDegree_zero, Nat.cast_zero]
      linarith [Nat.cast_nonneg (α := ℝ) (D₁ * C).natDegree]
    · rw [Polynomial.natDegree_mul hP₁ hC, Polynomial.natDegree_mul hD₁ hC]; push_cast; linarith
  · rw [show (((1 - Polynomial.X) * (D₁ * C) : ℤ[X]) : PowerSeries ℤ) = (C : PowerSeries ℤ) *
        (((1 - Polynomial.X) * D₁ : ℤ[X]) : PowerSeries ℤ) by
      rw [← Polynomial.coe_mul]; congr 1; ring, mul_assoc, hEq, mul_comm, ← Polynomial.coe_mul]
private theorem natDegree_sum_zsmul_le_real {ι : Type*} (s : Finset ι) (c : ι → ℤ) (Q : ι → ℤ[X])
    {M : ℝ} (hM : 0 ≤ M) (hdeg : ∀ i ∈ s, ((Q i).natDegree : ℝ) ≤ M) :
    ((∑ i ∈ s, c i • Q i).natDegree : ℝ) ≤ M :=
  (Nat.cast_le.mpr (Polynomial.natDegree_sum_le_of_forall_le s _ fun i hi ↦ by
    rw [zsmul_eq_mul, ← Polynomial.C_eq_intCast]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (Nat.le_floor (hdeg i hi)))).trans
    (Nat.floor_le hM)
private theorem coe_sum_zsmul_powerSeries {ι : Type*} (s : Finset ι) (c : ι → ℤ) (Q : ι → ℤ[X]) :
    ((∑ i ∈ s, c i • Q i : ℤ[X]) : PowerSeries ℤ) =
      ∑ i ∈ s, c i • ((Q i : ℤ[X]) : PowerSeries ℤ) := by
  have hcoe (p : ℤ[X]) : (p : PowerSeries ℤ) = Polynomial.coeToPowerSeries.ringHom p := rfl
  simp_rw [hcoe, map_sum, map_zsmul]
private theorem exists_poly_mul_sliceSeries_biUnion_of_inter {ι X : Type*} [DecidableEq ι]
    (S : Finset ι) (B : ι → Set (ℕ × X)) (hfin : ∀ i ∈ S, ∀ d, (degreeSlice (B i) d).Finite)
    (D : ℤ[X]) {M : ℝ} (hM : 0 ≤ M)
    (h_inter : ∀ T ∈ S.powerset.erase ∅, ∃ Q_T : ℤ[X], (Q_T.natDegree : ℝ) ≤ M ∧
      (D : PowerSeries ℤ) * sliceSeries ℤ (⋂ i ∈ T, B i) = (Q_T : PowerSeries ℤ)) :
    ∃ Q : ℤ[X], (Q.natDegree : ℝ) ≤ M ∧
      (D : PowerSeries ℤ) * sliceSeries ℤ (⋃ i ∈ S, B i) = (Q : PowerSeries ℤ) := by
  classical
  let P_set := S.powerset.erase ∅
  choose Q_T hQT_deg hQT_eq using fun p : P_set ↦ h_inter p.1 p.2
  refine ⟨∑ p ∈ P_set.attach, ((-1 : ℤ) ^ (p.1.card + 1)) • Q_T p,
    natDegree_sum_zsmul_le_real P_set.attach _ Q_T hM fun p _ ↦ hQT_deg p, ?_⟩
  rw [sliceSeries_biUnion_eq_alternating_sum S B hfin, ← Finset.sum_attach P_set, Finset.mul_sum,
    coe_sum_zsmul_powerSeries]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_smul_comm, hQT_eq p]
private theorem isFace_inter_of_subset {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {σ Δ τ : Set X} (hΔ : Δ ⊆ σ) (hτ : IsFace σ τ) : IsFace Δ (Δ ∩ τ) := by
  rintro ⟨x₀, hx₀Δ, hx₀τ⟩; obtain ⟨l, rfl⟩ := hτ ⟨x₀, hx₀τ⟩
  exact ⟨l, Set.ext fun y ↦ ⟨fun ⟨hyΔ, _, hmax⟩ ↦ ⟨hyΔ, fun z hzΔ ↦ hmax z (hΔ hzΔ)⟩,
    fun ⟨hyΔ, hmax⟩ ↦ ⟨hyΔ, hΔ hyΔ, fun z hzσ ↦ (hx₀τ.2 z hzσ).trans (hmax x₀ hx₀Δ)⟩⟩⟩
private theorem sliceSeries_biUnion_of_pairwiseDisjoint {ι X : Type*}
    (s : Finset ι) (B : ι → Set (ℕ × X)) (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hfin : ∀ i ∈ s, ∀ d, (degreeSlice (B i) d).Finite) :
    sliceSeries ℤ (⋃ i ∈ s, B i) = ∑ i ∈ s, sliceSeries ℤ (B i) := by
  classical
  induction s using Finset.induction with
  | empty => ext d; simp [sliceCount_def]
  | insert a s has ih =>
    have hfin_s : ∀ i ∈ s, ∀ d, (degreeSlice (B i) d).Finite :=
      fun i hi ↦ hfin i (Finset.mem_insert_of_mem hi)
    have hdisj_a : Disjoint (B a) (⋃ i ∈ s, B i) := Set.disjoint_iUnion₂_right.mpr fun i hi ↦
      hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi) fun hEq ↦ has (hEq ▸ hi)
    have hfin_u (d : ℕ) : (degreeSlice (⋃ i ∈ s, B i) d).Finite := by
      rw [show degreeSlice (⋃ i ∈ s, B i) d = ⋃ i ∈ (s : Set ι), degreeSlice (B i) d by ext; simp]
      exact s.finite_toSet.biUnion fun i hi ↦ hfin_s i hi d
    rw [show (⋃ i ∈ insert a s, B i) = B a ∪ ⋃ i ∈ s, B i by ext; simp,
      sliceSeries_union_of_disjoint ℤ hdisj_a (hfin a (Finset.mem_insert_self a s)) hfin_u,
      ih (hdisj.subset (Finset.subset_insert a s)) hfin_s, Finset.sum_insert has]
private theorem beta_sub_one_lt_int_iff {β : ℝ} (hβ : 0 ≤ β) (d : ℤ) :
    β - 1 < (d : ℝ) ↔ (⌊β⌋₊ : ℤ) ≤ d :=
  ⟨fun h ↦ by have := Int.cast_lt.mp (show (((⌊β⌋₊ : ℤ) - 1 : ℤ) : ℝ) < (d : ℝ) by
      push_cast; linarith [Nat.floor_le hβ]); omega,
   fun h ↦ by have : (⌊β⌋₊ : ℝ) ≤ (d : ℝ) := by exact_mod_cast h
              linarith [Nat.lt_floor_add_one β]⟩
private theorem beta_lt_int_iff {β : ℝ} (hβ : 0 ≤ β) (d : ℤ) :
    β < (d : ℝ) ↔ ((⌊β⌋₊ + 1 : ℕ) : ℤ) ≤ d :=
  ⟨fun h ↦ by have := Int.cast_lt.mp (show ((⌊β⌋₊ : ℤ) : ℝ) < (d : ℝ) by
      push_cast; linarith [Nat.floor_le hβ]); omega,
   fun h ↦ by have : (⌊β⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast h
              linarith [Nat.lt_floor_add_one β]⟩
end PolyHelpers

namespace WeightedDirectedGraph
/-! ### 2. Epigraph Bridges (Definition 4.19, lines 2038–2044) -/
section EpigraphBridges
variable {V E : Type*} (G : WeightedDirectedGraph V E)
/-- Degree-$d$ slice of `G.epigraphSet x₀` equals the radius-$d$ metric ball `G.ball x₀ d`. -/
@[simp] theorem degreeSlice_epigraphSet_eq_ball (x₀ : V) (d : ℕ) :
    degreeSlice (G.epigraphSet x₀) d = G.ball x₀ d := by
  ext y; rw [mem_degreeSlice_iff, G.mem_epigraphSet_iff, G.mem_ball_iff]
/-- Slice count $f_B(d)$ on `G.epigraphSet x₀` equals cumulative growth $b(d)$. -/
@[simp] theorem sliceCount_epigraphSet_eq_cumulativeGrowth (x₀ : V) (d : ℕ) :
    sliceCount (G.epigraphSet x₀) d = G.cumulativeGrowth x₀ d := by
  rw [sliceCount_def, G.degreeSlice_epigraphSet_eq_ball, G.cumulativeGrowth_def]
/-- Generating series $\sum_{d \ge 0} f_B(d) X^d$ equals `G.cumulativeGrowthSeries x₀`. -/
@[simp] theorem sliceSeries_epigraphSet_eq_cumulativeGrowthSeries (x₀ : V) :
    sliceSeries ℤ (G.epigraphSet x₀) = G.cumulativeGrowthSeries x₀ := by
  ext d; rw [coeff_sliceSeries, G.coeff_cumulativeGrowthSeries,
    G.sliceCount_epigraphSet_eq_cumulativeGrowth]
theorem finite_degreeSlice_epigraphCone (L : Type*) [AddCommGroup L] [AddAction L V]
    [AddAction L E] {n : ℕ} [G.IsPeriodicGraph L n] (Φ : V → LatticeReal L) (x₀ : V)
    (F : Set (LatticeReal L)) (d : ℕ) : (degreeSlice (G.epigraphCone L Φ x₀ F) d).Finite :=
  (G.finite_ball L x₀ d).subset fun y hy ↦
    (G.mem_ball_iff x₀ y d).mpr ((G.mem_epigraphCone_iff L).mp hy).1
theorem coeff_zero_sliceSeries_epigraphCone_of_zero_mem (L : Type*) [AddCommGroup L]
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ0 : Φ x₀ = 0) {F : Set (LatticeReal L)} (h0F : 0 ∈ F) :
    PowerSeries.coeff 0 (sliceSeries ℤ (G.epigraphCone L Φ x₀ F)) = 1 := by
  rw [coeff_sliceSeries, sliceCount_def, show degreeSlice (G.epigraphCone L Φ x₀ F) 0 = {x₀} from
    Set.ext fun y ↦ by
      rw [mem_degreeSlice_iff, G.mem_epigraphCone_iff, Nat.cast_zero, nonpos_iff_eq_zero,
        G.edist_eq_zero_iff]
      exact ⟨And.left, fun hy ↦ ⟨hy, hy ▸ hΦ0.symm ▸ h0F⟩⟩, Set.ncard_singleton, Nat.cast_one]
private theorem epigraphCone_biInter (L : Type*) [AddCommGroup L] (Φ : V → LatticeReal L)
    (x₀ : V) {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (C : ι → Set (LatticeReal L)) :
    (⋂ i ∈ s, G.epigraphCone L Φ x₀ (C i)) = G.epigraphCone L Φ x₀ (⋂ i ∈ s, C i) := by
  obtain ⟨i₀, hi₀⟩ := hs; ext ⟨d, y⟩; simp only [Set.mem_iInter, G.mem_epigraphCone_iff]
  exact ⟨fun h ↦ ⟨(h i₀ hi₀).1, fun i hi ↦ (h i hi).2⟩, fun ⟨hd, hy⟩ i hi ↦ ⟨hd, hy i hi⟩⟩
end EpigraphBridges

/-! ### 3. Denominator Polynomial $R(t)$ (`\label{thm:main}`(3), line 2076) -/
section LcmDenominator
variable {V E : Type*} {G : WeightedDirectedGraph V E} {L : Type*}
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
namespace StratifiedInvariants
variable {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)
/-- Product $\prod_{v \in V(S)} (1 - X^{\mathrm{cpx}_\sigma(v)}) \in \mathbb{Z}[X]$ over $V(S)$. -/
noncomputable def faceDenominatorPoly (σ S : Set (LatticeReal L))
    (hfin : (S.extremePoints ℝ).Finite) : ℤ[X] :=
  ∏ v ∈ hfin.toFinset, (1 - Polynomial.X ^ inv.cpx σ v)
theorem faceDenominatorPoly_def (σ S : Set (LatticeReal L)) (hfin : (S.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ S hfin =
      ∏ v ∈ hfin.toFinset, (1 - Polynomial.X ^ inv.cpx σ v) := by rfl
theorem faceDenominatorPoly_congr (σ S : Set (LatticeReal L))
    (hfin₁ hfin₂ : (S.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ S hfin₁ = inv.faceDenominatorPoly σ S hfin₂ := by
  cases Subsingleton.elim hfin₁ hfin₂; rfl
theorem faceDenominatorPoly_eq_fintype_prod (σ S : Set (LatticeReal L))
    [Fintype (S.extremePoints ℝ)] (hfin : (S.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ S hfin =
      ∏ v : S.extremePoints ℝ, (1 - Polynomial.X ^ inv.cpx σ v.1) := by
  rw [faceDenominatorPoly_def]
  exact (Finset.prod_bij (fun (v : S.extremePoints ℝ) _ ↦ v.1) (fun v _ ↦ hfin.mem_toFinset.mpr v.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hfin.mem_toFinset.mp hx⟩, Finset.mem_univ _,
      rfl⟩) (fun _ _ ↦ rfl)).symm
theorem faceDenominatorPoly_ne_zero {σ Δ S : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ)
    (hsub : S.extremePoints ℝ ⊆ Δ.extremePoints ℝ) (hfin : (S.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ S hfin ≠ 0 := by
  rw [faceDenominatorPoly_def]
  exact Finset.prod_ne_zero_iff.mpr fun v hv ↦
    one_sub_X_pow_ne_zero_int (inv.cpx_pos σ hσ hΔ ⟨v, hsub (hfin.mem_toFinset.mp hv)⟩)
theorem natDegree_faceDenominatorPoly {σ Δ S : Set (LatticeReal L)}
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔ : Δ ∈ inv.tri σ hσ)
    (hsub : S.extremePoints ℝ ⊆ Δ.extremePoints ℝ) (hfin : (S.extremePoints ℝ).Finite) :
    (inv.faceDenominatorPoly σ S hfin).natDegree = ∑ v ∈ hfin.toFinset, inv.cpx σ v := by
  rw [faceDenominatorPoly_def, Polynomial.natDegree_prod _ _ fun v hv ↦
    one_sub_X_pow_ne_zero_int (inv.cpx_pos σ hσ hΔ ⟨v, hsub (hfin.mem_toFinset.mp hv)⟩)]
  exact Finset.sum_congr rfl fun v hv ↦
    natDegree_one_sub_X_pow_int (inv.cpx_pos σ hσ hΔ ⟨v, hsub (hfin.mem_toFinset.mp hv)⟩)
theorem faceDenominatorPoly_dvd_of_subset (σ : Set (LatticeReal L))
    {S₁ S₂ : Set (LatticeReal L)} (hsub : S₁.extremePoints ℝ ⊆ S₂.extremePoints ℝ)
    (hfin₁ : (S₁.extremePoints ℝ).Finite) (hfin₂ : (S₂.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ S₁ hfin₁ ∣ inv.faceDenominatorPoly σ S₂ hfin₂ := by
  classical
  exact ⟨∏ v ∈ hfin₂.toFinset \ hfin₁.toFinset, (1 - Polynomial.X ^ inv.cpx σ v), by
    rw [faceDenominatorPoly_def, faceDenominatorPoly_def, mul_comm]
    exact (Finset.prod_sdiff fun v hv ↦
      hfin₂.mem_toFinset.mpr (hsub (hfin₁.mem_toFinset.mp hv))).symm⟩
/-- Least common multiple in $\mathbb{Z}[X]$ of the facet-simplex denominator products
$\prod_{v \in V(\Delta)} (1 - X^{\mathrm{cpx}_\sigma(v)})$ across all $(\sigma, \Delta) \in
\mathrm{inv.facetSimplexFinset}$. -/
noncomputable def lcmDenominatorPoly : ℤ[X] := by
  classical
  exact inv.facetSimplexFinset.attach.lcm fun p ↦
    let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
    inv.faceDenominatorPoly p.1.1 p.1.2
      ((inv.rational_tri p.1.1 hmem.choose).isPolytopeTriangulation
        |>.isAffineSimplexOfDim hmem.choose_spec).extremePoints_finite
/-- `inv.lcmDenominatorPoly` is nonzero in `ℤ[X]`. -/
theorem lcmDenominatorPoly_ne_zero : inv.lcmDenominatorPoly ≠ 0 := by
  classical
  dsimp only [lcmDenominatorPoly]; intro h0; obtain ⟨p, _, hp0⟩ := Finset.lcm_eq_zero_iff.mp h0
  let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
  exact inv.faceDenominatorPoly_ne_zero hmem.choose hmem.choose_spec Set.Subset.rfl _ hp0
/-- Every facet-simplex product divides `inv.lcmDenominatorPoly`. -/
theorem prod_dvd_lcmDenominatorPoly (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (hfin : (Δ.extremePoints ℝ).Finite) :
    inv.faceDenominatorPoly σ Δ hfin ∣ inv.lcmDenominatorPoly := by
  classical
  have hp : (σ, Δ) ∈ inv.facetSimplexFinset := inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
  have hdvd := Finset.dvd_lcm (s := inv.facetSimplexFinset.attach) (f := fun p ↦
    let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
    inv.faceDenominatorPoly p.1.1 p.1.2
      ((inv.rational_tri p.1.1 hmem.choose).isPolytopeTriangulation
        |>.isAffineSimplexOfDim hmem.choose_spec).extremePoints_finite)
    (Finset.mem_attach _ ⟨(σ, Δ), hp⟩)
  rwa [inv.faceDenominatorPoly_congr σ Δ _ hfin] at hdvd
/-- `inv.lcmDenominatorPoly ∣ P` iff every facet-simplex product divides `P`. -/
theorem lcmDenominatorPoly_dvd_iff (P : ℤ[X]) :
    inv.lcmDenominatorPoly ∣ P ↔
      ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
        {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ),
        inv.faceDenominatorPoly σ Δ ((inv.rational_tri σ hσ).isPolytopeTriangulation
          |>.isAffineSimplexOfDim hΔ).extremePoints_finite ∣ P := by
  classical
  dsimp only [lcmDenominatorPoly]; rw [Finset.lcm_dvd_iff]
  refine ⟨fun h σ hσ Δ hΔ ↦ ?_, fun h p _ ↦ ?_⟩
  · have hp : (σ, Δ) ∈ inv.facetSimplexFinset := inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
    exact (inv.faceDenominatorPoly_congr σ Δ _ _) ▸ h ⟨(σ, Δ), hp⟩ (Finset.mem_attach _ _)
  · let hmem := inv.mem_facetSimplexFinset_iff.mp p.2; exact h p.1.1 hmem.choose hmem.choose_spec
/-- `inv.lcmDenominatorPoly` divides $(1 - X^{\mathrm{cpx}_\Gamma})^n$ in `ℤ[X]`. -/
theorem lcmDenominatorPoly_dvd_pow_cpxTotal (hG : G.IsStronglyConnected) :
    inv.lcmDenominatorPoly ∣ (1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n := by
  have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
  rw [inv.lcmDenominatorPoly_dvd_iff]; intro σ hσ Δ hΔ
  let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let hfin := hΔ_simp.extremePoints_finite
  rw [faceDenominatorPoly_def, show (1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n =
      ∏ _ ∈ hfin.toFinset, (1 - Polynomial.X ^ inv.cpxTotal) by
    rw [Finset.prod_const, ← Set.ncard_coe_finset, hfin.coe_toFinset,
      ncard_extremePoints_of_facet_simplex (G.zero_mem_interior_growthPolytope (L := L) hG)
        hσ hΔ_simp,
      LatticeReal.finrank_eq L, hG_per.finrank_lattice]]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun v hv ↦
    one_sub_X_pow_dvd_of_dvd_int (inv.cpx_dvd_cpxTotal σ hσ hΔ (hfin.mem_toFinset.mp hv))
/-- Degree bound $\deg R \le n \cdot \mathrm{cpx}_\Gamma$. -/
theorem natDegree_lcmDenominatorPoly_le (hG : G.IsStronglyConnected) :
    inv.lcmDenominatorPoly.natDegree ≤ n * inv.cpxTotal :=
  (Polynomial.natDegree_le_of_dvd (inv.lcmDenominatorPoly_dvd_pow_cpxTotal hG)
    (pow_ne_zero n (one_sub_X_pow_ne_zero_int inv.cpxTotal_pos))).trans
    (Polynomial.natDegree_pow_le.trans_eq (by rw [natDegree_one_sub_X_pow_int inv.cpxTotal_pos]))
end StratifiedInvariants
end LcmDenominator

/-! ### 4. Theorem 4.20(1)–(3) (`\label{thm:main}`, lines 2046–2123) -/

section MainTheorem420
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
  {Φ : V → LatticeReal L} {x₀ : V}

/-- For nested simplex faces $\Delta'' \preceq \Delta' \preceq \Delta \in T_\sigma$, the slice
generating series of `G.epigraphCone L Φ x₀ (G.coneStratum ... Δ' Δ'')` clears the denominator
$(1 - X) \prod_{v \in V(\Delta'')} (1 - X^{\mathrm{cpx}_\sigma(v)})$ to a polynomial $Q \in
\mathbb{Z}[X]$ of degree at most $C'_2 + \beta_{\Delta, \Delta'} + \sum_{v \in V(\Delta'')}
\mathrm{cpx}_\sigma(v)$. -/
theorem exists_poly_sliceSeries_epigraphCone_coneStratum (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    {σ Δ Δ' Δ'' : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ') (hΔ'' : IsFace Δ' Δ'') :
    have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
    let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
    let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
    let hfin'' :=
      (hΔ_simp.isPolytope.of_isFace (hΔ_simp.isFace_trans hΔ' hΔ'')).extremePoints_finite
    ∃ Q : ℤ[X],
      (Q.natDegree : ℝ) ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
        ∑ v ∈ hfin''.toFinset, (inv.cpx σ v : ℝ) ∧
      (((1 - Polynomial.X) * inv.faceDenominatorPoly σ Δ'' hfin'' : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphCone L Φ x₀
          (G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ'')) =
        (Q : PowerSeries ℤ) := by
  classical
  intro _ _ _ hΔsub hΔ_simp hfin''
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  let _ : Fintype (Δ''.extremePoints ℝ) := hfin''.fintype
  obtain ⟨Q, hQ_deg, hQ_eq, -⟩ :=
    G.mul_sliceSeries_epigraphCone_coneStratum L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
  have hΔ''_Δ : IsFace Δ Δ'' := hΔ_simp.isFace_trans hΔ' hΔ''
  have hsum_eq : ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
      (fun v ↦ v.1 ∈ Δ''.extremePoints ℝ), (inv.cpx σ v.1 : ℝ) =
      ∑ v ∈ hfin''.toFinset, (inv.cpx σ v : ℝ) :=
    Finset.sum_bij (fun v _ ↦ v.1) (fun _ hv ↦ hfin''.mem_toFinset.mpr (Finset.mem_filter.mp hv).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦
        let hw'' := hfin''.mem_toFinset.mp hw
        ⟨⟨w, mem_extremePoints_of_isFace hΔ''_Δ hw''⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw''⟩, rfl⟩) (fun _ _ ↦ rfl)
  have hM_nn : 0 ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
      ∑ v ∈ hfin''.toFinset, (inv.cpx σ v : ℝ) := by
    rw [inv.betaFace_eq_sum σ hσ hΔ Δ']
    exact add_nonneg (add_nonneg inv.c2Bound_nonneg
      (Finset.sum_nonneg fun v _ ↦ inv.betaVertex_nonneg hG hΦ σ hσ hΔ v))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  exact ⟨Q, (Nat.cast_le.mpr (hsum_eq ▸ hQ_deg)).trans (Nat.floor_le hM_nn),
    by rwa [inv.faceDenominatorPoly_eq_fintype_prod σ Δ'' hfin'']⟩

/-- For any face $\Delta'$ of $\Delta \in T_\sigma$, the slice generating series of
`G.epigraphCone L Φ x₀ (coneOver Δ')` clears $(1 - X) \prod_{v \in V(\Delta')}
(1 - X^{\mathrm{cpx}_\sigma(v)})$ to a nonzero polynomial $Q \in \mathbb{Z}[X]$ of degree at most
$C'_2 + \beta_{\Delta, \Delta'} + \sum_{v \in V(\Delta')} \mathrm{cpx}_\sigma(v)$. -/
theorem exists_poly_sliceSeries_epigraphCone_coneOver (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    {σ Δ Δ' : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ') :
    have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
    let hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
    let hfin' := (hΔ_simp.isPolytope.of_isFace hΔ').extremePoints_finite
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      (Q.natDegree : ℝ) ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
        ∑ v ∈ hfin'.toFinset, (inv.cpx σ v : ℝ) ∧
      (((1 - Polynomial.X) * inv.faceDenominatorPoly σ Δ' hfin' : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphCone L Φ x₀ (coneOver Δ')) = (Q : PowerSeries ℤ) := by
  classical
  intro _ _ _ hΔ_simp hfin'
  let hΔsub := (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ
  let hΔ'_poly := hΔ_simp.isPolytope.of_isFace hΔ'
  let Faces := (finite_faces_of_isModuleTopology hΔ'_poly).toFinset
  let L_str (Δ'' : Set (LatticeReal L)) :=
    G.coneStratum L hG hσ hΔsub hΔ_simp (inv.betaVertex σ hσ hΔ) Δ' Δ''
  have hB_union : G.epigraphCone L Φ x₀ (coneOver Δ') =
      ⋃ Δ'' ∈ Faces, G.epigraphCone L Φ x₀ (L_str Δ'') := by
    ext ⟨d, y⟩; simp only [G.mem_epigraphCone_iff, Set.mem_iUnion, Faces, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, exists_prop]
    rw [G.coneOver_eq_biUnion_coneStratum L hG inv hσ hΔ hΔ', Set.mem_iUnion₂]
    exact ⟨fun ⟨hd, Δ'', hΔ'', hy⟩ ↦ ⟨Δ'', hΔ'', hd, hy⟩,
      fun ⟨Δ'', hΔ'', hd, hy⟩ ↦ ⟨hd, Δ'', ⟨hΔ'', hy⟩⟩⟩
  have hB_disj : (Faces : Set (Set (LatticeReal L))).PairwiseDisjoint
      (fun Δ'' ↦ G.epigraphCone L Φ x₀ (L_str Δ'')) := fun Δ₁ h₁ Δ₂ h₂ hne ↦ by
    have hdisj := G.pairwiseDisjoint_coneStratum L hG inv hσ hΔ hΔ'
      ((finite_faces_of_isModuleTopology hΔ'_poly).mem_toFinset.mp h₁)
      ((finite_faces_of_isModuleTopology hΔ'_poly).mem_toFinset.mp h₂) hne
    rw [Function.onFun, Set.disjoint_left] at hdisj ⊢
    exact fun _ hdy₁ hdy₂ ↦
      hdisj ((G.mem_epigraphCone_iff L).mp hdy₁).2 ((G.mem_epigraphCone_iff L).mp hdy₂).2
  have hslice_sum : sliceSeries ℤ (G.epigraphCone L Φ x₀ (coneOver Δ')) =
      ∑ Δ'' ∈ Faces, sliceSeries ℤ (G.epigraphCone L Φ x₀ (L_str Δ'')) :=
    hB_union ▸ sliceSeries_biUnion_of_pairwiseDisjoint Faces _ hB_disj
      fun Δ'' _ ↦ G.finite_degreeSlice_epigraphCone L Φ x₀ (L_str Δ'')
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  have hβ₀_nn : 0 ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' := by
    rw [inv.betaFace_eq_sum σ hσ hΔ Δ']
    exact add_nonneg inv.c2Bound_nonneg
      (Finset.sum_nonneg fun v _ ↦ inv.betaVertex_nonneg hG hΦ σ hσ hΔ v)
  have hD'_sub : Δ'.extremePoints ℝ ⊆ Δ.extremePoints ℝ := fun _ hx ↦
    mem_extremePoints_of_isFace hΔ' hx
  have hD'_ne := inv.faceDenominatorPoly_ne_zero hσ hΔ hD'_sub hfin'
  have hD'_deg : ((inv.faceDenominatorPoly σ Δ' hfin').natDegree : ℝ) =
      ∑ v ∈ hfin'.toFinset, (inv.cpx σ v : ℝ) := by
    rw [inv.natDegree_faceDenominatorPoly hσ hΔ hD'_sub hfin', Nat.cast_sum]
  have heach : ∀ Δ'' ∈ Faces, ∃ Q_s : ℤ[X],
      (Q_s.natDegree : ℝ) ≤ inv.c2Bound + inv.betaFace σ hσ hΔ Δ' +
        ∑ v ∈ hfin'.toFinset, (inv.cpx σ v : ℝ) ∧
      (((1 - Polynomial.X) * inv.faceDenominatorPoly σ Δ' hfin' : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphCone L Φ x₀ (L_str Δ'')) = (Q_s : PowerSeries ℤ) := by
    intro Δ'' hΔ''m; have hΔ'' := (finite_faces_of_isModuleTopology hΔ'_poly).mem_toFinset.mp hΔ''m
    let hfin'' :=
      (hΔ_simp.isPolytope.of_isFace (hΔ_simp.isFace_trans hΔ' hΔ'')).extremePoints_finite
    obtain ⟨Q₁, hQ₁_deg, hQ₁_eq⟩ :=
      G.exists_poly_sliceSeries_epigraphCone_coneStratum L hG hΦ hΦ0 inv hσ hΔ hΔ' hΔ''
    have hsub'' : Δ''.extremePoints ℝ ⊆ Δ'.extremePoints ℝ := fun _ hx ↦
      mem_extremePoints_of_isFace hΔ'' hx
    rw [← show ((inv.faceDenominatorPoly σ Δ'' hfin'').natDegree : ℝ) =
        ∑ v ∈ hfin''.toFinset, (inv.cpx σ v : ℝ) by
      rw [inv.natDegree_faceDenominatorPoly hσ hΔ (hsub''.trans hD'_sub) hfin'', Nat.cast_sum]]
      at hQ₁_deg
    obtain ⟨Q₂, hQ₂_deg, hQ₂_eq, -⟩ := mul_poly_clear_denom hβ₀_nn
      (inv.faceDenominatorPoly_dvd_of_subset σ hsub'' hfin'' hfin') hD'_ne hQ₁_deg hQ₁_eq
    exact ⟨Q₂, hD'_deg ▸ hQ₂_deg, hQ₂_eq⟩
  choose Q_fn hQ_deg hQ_eq using fun p : Faces ↦ heach p.1 p.2
  let Q : ℤ[X] := ∑ p ∈ Faces.attach, (1 : ℤ) • Q_fn p
  have hQ_ps : (((1 - Polynomial.X) * inv.faceDenominatorPoly σ Δ' hfin' : ℤ[X]) :
      PowerSeries ℤ) * sliceSeries ℤ (G.epigraphCone L Φ x₀ (coneOver Δ')) =
      (Q : PowerSeries ℤ) := by
    rw [hslice_sum, ← Finset.sum_attach Faces, Finset.mul_sum]
    dsimp only [Q]; rw [coe_sum_zsmul_powerSeries]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [one_smul, hQ_eq p]
  exact ⟨Q, poly_ne_zero_of_coeff_zero_eq_one (mul_ne_zero one_sub_X_ne_zero_int hD'_ne)
      (G.coeff_zero_sliceSeries_epigraphCone_of_zero_mem L hΦ0 (zero_mem_coneOver Δ')) hQ_ps,
    natDegree_sum_zsmul_le_real Faces.attach _ Q_fn
      (add_nonneg hβ₀_nn (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) fun p _ ↦ hQ_deg p, hQ_ps⟩

/-- For any face $\tau$ of a facet $\sigma \in \mathrm{Facet}(P_\Gamma)$, the slice generating
series of `G.epigraphCone L Φ x₀ (coneOver τ)` clears $(1 - X) R(X)$ to a polynomial $Q \in
\mathbb{Z}[X]$ of degree at most $\beta + \deg R$. -/
private theorem exists_poly_sliceSeries_epigraphCone_face_of_isFacet (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀)
    {σ τ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) (hτ : IsFace σ τ) :
    ∃ Q : ℤ[X], (Q.natDegree : ℝ) ≤ inv.betaTotal + (inv.lcmDenominatorPoly.natDegree : ℝ) ∧
      (((1 - Polynomial.X) * inv.lcmDenominatorPoly : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphCone L Φ x₀ (coneOver τ)) = (Q : PowerSeries ℤ) := by
  classical
  have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
  let hP := G.isPolytope_growthPolytope (L := L); let hβ_nn := inv.betaTotal_nonneg hG hΦ
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  let hT := (inv.rational_tri σ hσ).isPolytopeTriangulation
  have hface_clear : ∀ {Δ Δ' : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (hΔ' : IsFace Δ Δ'),
      ∃ Q : ℤ[X], (Q.natDegree : ℝ) ≤ inv.betaTotal + (inv.lcmDenominatorPoly.natDegree : ℝ) ∧
        (((1 - Polynomial.X) * inv.lcmDenominatorPoly : ℤ[X]) : PowerSeries ℤ) *
          sliceSeries ℤ (G.epigraphCone L Φ x₀ (coneOver Δ')) = (Q : PowerSeries ℤ) := by
    intro Δ Δ' hΔ hΔ'; let hΔ_simp := hT.isAffineSimplexOfDim hΔ
    let hfin' := (hΔ_simp.isPolytope.of_isFace hΔ').extremePoints_finite
    let hfinΔ := hΔ_simp.extremePoints_finite
    have hsub' : Δ'.extremePoints ℝ ⊆ Δ.extremePoints ℝ := fun _ hx ↦
      mem_extremePoints_of_isFace hΔ' hx
    obtain ⟨Q₁, -, hQ₁_deg, hQ₁_eq⟩ :=
      G.exists_poly_sliceSeries_epigraphCone_coneOver L hG hΦ hΦ0 inv hσ hΔ hΔ'
    have hdeg₁ : (Q₁.natDegree : ℝ) ≤ inv.betaTotal +
        ((inv.faceDenominatorPoly σ Δ' hfin').natDegree : ℝ) := by
      have hD' : ((inv.faceDenominatorPoly σ Δ' hfin').natDegree : ℝ) =
          ∑ v ∈ hfin'.toFinset, (inv.cpx σ v : ℝ) := by
        rw [inv.natDegree_faceDenominatorPoly hσ hΔ hsub' hfin', Nat.cast_sum]
      linarith [hQ₁_deg, hD', inv.c2Bound_add_betaFace_le_betaTotal_of_isFace hG hΦ σ hσ hΔ hΔ']
    obtain ⟨Q₂, hQ₂_deg, hQ₂_eq, -⟩ := mul_poly_clear_denom hβ_nn
      (dvd_trans (inv.faceDenominatorPoly_dvd_of_subset σ hsub' hfin' hfinΔ)
        (inv.prod_dvd_lcmDenominatorPoly σ hσ hΔ hfinΔ)) inv.lcmDenominatorPoly_ne_zero hdeg₁ hQ₁_eq
    exact ⟨Q₂, hQ₂_deg, hQ₂_eq⟩
  rcases τ.eq_empty_or_nonempty with rfl | hτ_ne
  · obtain ⟨x_σ, hx_σ⟩ := hσ.nonempty; rw [hT.eq_biUnion, Set.mem_iUnion₂] at hx_σ
    obtain ⟨Δ₀, hΔ₀, -⟩ := hx_σ; exact hface_clear hΔ₀ (Convex.isFace_empty Δ₀)
  · let T_fin := hT.finite.toFinset
    have hτ_conv : Convex ℝ τ := hτ.convex (hσ.isFace.convex hP.convex)
    have hcone_union : coneOver τ = ⋃ Δ ∈ T_fin, coneOver (Δ ∩ τ) := by
      refine Set.Subset.antisymm ?_
        (Set.iUnion₂_subset fun Δ _ ↦ coneOver_mono Set.inter_subset_right)
      intro z hz; by_cases hz0 : z = 0
      · obtain ⟨x_τ, hx_τ⟩ := hτ_ne; have hx_σ : x_τ ∈ σ := hτ.subset hx_τ
        rw [hT.eq_biUnion, Set.mem_iUnion₂] at hx_σ; obtain ⟨Δ₀, hΔ₀, -⟩ := hx_σ
        exact Set.mem_iUnion₂.mpr ⟨Δ₀, hT.finite.mem_toFinset.mpr hΔ₀, hz0 ▸ zero_mem_coneOver _⟩
      · obtain ⟨t, ht, x, hxτ, rfl⟩ := (mem_coneOver_iff hτ_ne hτ_conv).mp hz
        have hxσ : x ∈ σ := hτ.subset hxτ; rw [hT.eq_biUnion, Set.mem_iUnion₂] at hxσ
        obtain ⟨Δ, hΔ, hxΔ⟩ := hxσ; exact Set.mem_iUnion₂.mpr ⟨Δ, hT.finite.mem_toFinset.mpr hΔ,
          smul_mem_coneOver ht (subset_coneOver _ ⟨hxΔ, hxτ⟩)⟩
    have h_inter : ∀ (U : Finset (Set (LatticeReal L))), U.Nonempty → U ⊆ T_fin →
        (⋂ Δ ∈ U, coneOver (Δ ∩ τ)) = coneOver (⋂ Δ ∈ U, (Δ ∩ τ)) ∧
        ∀ Δ₀ ∈ inv.tri σ hσ, IsFace Δ₀ (Δ₀ ∩ ⋂ Δ ∈ U, (Δ ∩ τ)) := by
      intro U hUne; induction hUne using Finset.Nonempty.cons_induction with
      | singleton Δ =>
        intro hU_sub; have hΔ := hT.finite.mem_toFinset.mp (hU_sub (Finset.mem_singleton_self Δ))
        refine ⟨by simp, fun Δ₀ hΔ₀ ↦ ?_⟩
        rw [show (⋂ Δ' ∈ ({Δ} : Finset _), (Δ' ∩ τ)) = Δ ∩ τ by ext; simp,
          show Δ₀ ∩ (Δ ∩ τ) = (Δ₀ ∩ Δ) ∩ (Δ₀ ∩ τ) by ext; simp; tauto]
        exact (hT.isFace_inter hΔ₀ hΔ).inter (isFace_inter_of_subset (hT.subset hΔ₀) hτ)
      | cons Δ₁ U₁ hnot hU₁ne ih =>
        intro hU_sub; have hU₁_sub : U₁ ⊆ T_fin := (Finset.subset_cons _).trans hU_sub
        have hΔ₁ := hT.finite.mem_toFinset.mp (hU_sub (Finset.mem_cons_self Δ₁ U₁))
        obtain ⟨hcone₁, hface₁⟩ := ih hU₁_sub; refine ⟨?_, fun Δ₀ hΔ₀ ↦ ?_⟩
        · obtain ⟨Δ₂, hΔ₂U⟩ := hU₁ne; have hΔ₂ := hT.finite.mem_toFinset.mp (hU₁_sub hΔ₂U)
          have hsub₁ : Δ₁ ∩ τ ⊆ σ := Set.inter_subset_left.trans (hT.subset hΔ₁)
          have hsub₂ : (⋂ Δ ∈ U₁, (Δ ∩ τ)) ⊆ σ :=
            (Set.biInter_subset_of_mem hΔ₂U).trans (Set.inter_subset_left.trans (hT.subset hΔ₂))
          have hc₁ : Convex ℝ (Δ₁ ∩ τ) := (hT.isAffineSimplexOfDim hΔ₁).convex.inter hτ_conv
          have hc₂ : Convex ℝ (⋂ Δ ∈ U₁, (Δ ∩ τ)) := convex_iInter₂ fun Δ hΔU ↦
            (hT.isAffineSimplexOfDim (hT.finite.mem_toFinset.mp (hU₁_sub hΔU))).convex.inter hτ_conv
          rw [show (⋂ Δ ∈ Finset.cons Δ₁ U₁ hnot, coneOver (Δ ∩ τ)) =
              coneOver (Δ₁ ∩ τ) ∩ ⋂ Δ ∈ U₁, coneOver (Δ ∩ τ) by ext; simp, hcone₁,
            coneOver_inter_coneOver_of_subset_isFacet hP h0 hσ hsub₁ hsub₂ hc₁ hc₂]
          congr 1; ext; simp
        · rw [show Δ₀ ∩ (⋂ Δ ∈ Finset.cons Δ₁ U₁ hnot, (Δ ∩ τ)) =
              ((Δ₀ ∩ Δ₁) ∩ (Δ₀ ∩ τ)) ∩ (Δ₀ ∩ ⋂ Δ ∈ U₁, (Δ ∩ τ)) by ext; simp; tauto]
          exact ((hT.isFace_inter hΔ₀ hΔ₁).inter (isFace_inter_of_subset (hT.subset hΔ₀) hτ)).inter
            (hface₁ Δ₀ hΔ₀)
    rw [show G.epigraphCone L Φ x₀ (coneOver τ) =
        ⋃ Δ ∈ T_fin, G.epigraphCone L Φ x₀ (coneOver (Δ ∩ τ)) by
      ext ⟨d, y⟩; simp only [G.mem_epigraphCone_iff, hcone_union, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨hd, Δ, hΔ, hy⟩ ↦ ⟨Δ, hΔ, hd, hy⟩, fun ⟨Δ, hΔ, hd, hy⟩ ↦ ⟨hd, Δ, hΔ, hy⟩⟩]
    refine exists_poly_mul_sliceSeries_biUnion_of_inter T_fin _
      (fun Δ _ ↦ G.finite_degreeSlice_epigraphCone L Φ x₀ _) _
      (add_nonneg hβ_nn (Nat.cast_nonneg _)) fun U hU ↦ ?_
    have hU_sub : U ⊆ T_fin := Finset.mem_powerset.mp (Finset.mem_erase.mp hU).2
    obtain ⟨Δ₀, hΔ₀U⟩ := Finset.nonempty_of_ne_empty (Finset.mem_erase.mp hU).1
    have hΔ₀ : Δ₀ ∈ inv.tri σ hσ := hT.finite.mem_toFinset.mp (hU_sub hΔ₀U)
    obtain ⟨hcone_U, hface_U⟩ := h_inter U ⟨Δ₀, hΔ₀U⟩ hU_sub
    rw [G.epigraphCone_biInter L Φ x₀ ⟨Δ₀, hΔ₀U⟩, hcone_U, show (⋂ Δ ∈ U, (Δ ∩ τ)) =
        Δ₀ ∩ ⋂ Δ ∈ U, (Δ ∩ τ) from Set.ext fun x ↦ by
      simp only [Set.mem_iInter, Set.mem_inter_iff]; exact ⟨fun h ↦ ⟨(h Δ₀ hΔ₀U).1, h⟩, And.right⟩]
    exact hface_clear hΔ₀ (hface_U Δ₀ hΔ₀)

/-- Over the global least-common-multiple denominator $R(X) := \mathrm{inv.lcmDenominatorPoly}$,
the epigraph slice generating series `sliceSeries ℤ (G.epigraphSet x₀)` satisfies
$(1 - X) R(X) f_B(X) = Q(X)$ for a nonzero polynomial $Q \in \mathbb{Z}[X]$ with
$\deg Q \le \beta + \deg R$. -/
theorem exists_poly_sliceSeries_epigraphSet (hG : G.IsStronglyConnected)
    (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0) (inv : G.StratifiedInvariants L Φ x₀) :
    ∃ Q : ℤ[X], Q ≠ 0 ∧
      (Q.natDegree : ℝ) ≤ inv.betaTotal + (inv.lcmDenominatorPoly.natDegree : ℝ) ∧
      (((1 - Polynomial.X) * inv.lcmDenominatorPoly : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphSet x₀) = (Q : PowerSeries ℤ) := by
  classical
  have : Nonempty V := ⟨x₀⟩; have := hG_per.free_lattice; have := hG_per.finite_lattice
  let P := G.growthPolytope L; let hP := G.isPolytope_growthPolytope (L := L)
  let h0 := G.zero_mem_interior_growthPolytope (L := L) hG
  have hdim : 1 ≤ Module.finrank ℝ (LatticeReal L) := by
    rw [LatticeReal.finrank_eq L, hG_per.finrank_lattice]; exact hG_per.pos_dim
  let hFac_fin := finite_facets_of_isModuleTopology hP; let Facets := hFac_fin.toFinset
  have hfacet_proper : ∀ {σ : Set (LatticeReal L)}, IsFacet P σ → σ ≠ P := fun {σ} hσ hEq ↦
    zero_notMem_affineSpan_of_isFacet hP h0 hσ
      (subset_affineSpan ℝ σ (hEq.symm ▸ interior_subset h0))
  have hB_union : G.epigraphSet x₀ = ⋃ σ ∈ Facets, G.epigraphCone L Φ x₀ (coneOver σ) := by
    have huniv := eq_biUnion_coneOver_facets hP h0 hdim
    ext ⟨d, y⟩; simp only [G.mem_epigraphSet_iff, Set.mem_iUnion, G.mem_epigraphCone_iff,
      exists_prop, Facets, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    refine ⟨fun hd ↦ ?_, fun ⟨_, _, hd, _⟩ ↦ hd⟩
    have hy : Φ y ∈ (Set.univ : Set (LatticeReal L)) := Set.mem_univ _
    rw [huniv, Set.mem_iUnion₂] at hy; obtain ⟨σ, hσ, hyσ⟩ := hy; exact ⟨σ, hσ, hd, hyσ⟩
  have h_inter_faceP : ∀ (S : Finset (Set (LatticeReal L))), S.Nonempty → S ⊆ Facets →
      IsFace P (⋂ σ ∈ S, σ) ∧ (⋂ σ ∈ S, σ) ≠ P ∧ (⋂ σ ∈ S, coneOver σ) = coneOver (⋂ σ ∈ S, σ) := by
    intro S hSne; induction hSne using Finset.Nonempty.cons_induction with
    | singleton σ =>
      intro hS_sub; have hσ := hFac_fin.mem_toFinset.mp (hS_sub (mem_singleton_self σ))
      rw [show (⋂ σ' ∈ ({σ} : Finset _), σ') = σ by ext; simp,
        show (⋂ σ' ∈ ({σ} : Finset _), coneOver σ') = coneOver σ by ext; simp]
      exact ⟨hσ.isFace, hfacet_proper hσ, rfl⟩
    | cons σ₁ S₁ hnot _ ih =>
      intro hS_sub; have hσ₁ := hFac_fin.mem_toFinset.mp (hS_sub (mem_cons_self σ₁ S₁))
      obtain ⟨hface₁, hne₁, hcone₁⟩ := ih ((Finset.subset_cons _).trans hS_sub)
      rw [show (⋂ σ ∈ Finset.cons σ₁ S₁ hnot, σ) = σ₁ ∩ ⋂ σ ∈ S₁, σ by ext; simp,
        show (⋂ σ ∈ Finset.cons σ₁ S₁ hnot, coneOver σ) =
          coneOver σ₁ ∩ ⋂ σ ∈ S₁, coneOver σ by ext; simp, hcone₁]
      exact ⟨hσ₁.isFace.inter hface₁, fun hEq ↦ hfacet_proper hσ₁
        (Set.Subset.antisymm hσ₁.isFace.subset (hEq ▸ Set.inter_subset_left)),
        coneOver_inter_coneOver_of_isFace_ne hP h0 hσ₁.isFace (hfacet_proper hσ₁) hface₁ hne₁⟩
  obtain ⟨Q, hQ_deg, hQ_ps⟩ : ∃ Q : ℤ[X],
      (Q.natDegree : ℝ) ≤ inv.betaTotal + (inv.lcmDenominatorPoly.natDegree : ℝ) ∧
      (((1 - Polynomial.X) * inv.lcmDenominatorPoly : ℤ[X]) : PowerSeries ℤ) *
        sliceSeries ℤ (G.epigraphSet x₀) = (Q : PowerSeries ℤ) := by
    rw [hB_union]
    refine exists_poly_mul_sliceSeries_biUnion_of_inter Facets _
      (fun σ _ ↦ G.finite_degreeSlice_epigraphCone L Φ x₀ _) _
      (add_nonneg (inv.betaTotal_nonneg hG hΦ) (Nat.cast_nonneg _)) fun S hS ↦ ?_
    have hS_sub : S ⊆ Facets := Finset.mem_powerset.mp (Finset.mem_erase.mp hS).2
    obtain ⟨σ₀, hσ₀S⟩ := Finset.nonempty_of_ne_empty (Finset.mem_erase.mp hS).1
    have hσ₀ : IsFacet P σ₀ := hFac_fin.mem_toFinset.mp (hS_sub hσ₀S)
    obtain ⟨hfaceP, -, hcone_eq⟩ := h_inter_faceP S ⟨σ₀, hσ₀S⟩ hS_sub
    rw [G.epigraphCone_biInter L Φ x₀ ⟨σ₀, hσ₀S⟩, hcone_eq]
    exact G.exists_poly_sliceSeries_epigraphCone_face_of_isFacet L hG hΦ hΦ0 inv hσ₀
      (hfaceP.mono hσ₀.isFace.subset (Set.biInter_subset_of_mem hσ₀S))
  have hc0 : PowerSeries.coeff 0 (sliceSeries ℤ (G.epigraphSet x₀)) = 1 := by
    rw [G.sliceSeries_epigraphSet_eq_cumulativeGrowthSeries, G.coeff_cumulativeGrowthSeries,
      G.cumulativeGrowth_zero, Nat.cast_one]
  exact ⟨Q, poly_ne_zero_of_coeff_zero_eq_one
    (mul_ne_zero one_sub_X_ne_zero_int inv.lcmDenominatorPoly_ne_zero) hc0 hQ_ps, hQ_deg, hQ_ps⟩
end MainTheorem420

/-! ### 5. Corollary 4.21, Remark 4.22, and BFS Truncation Formula -/
section MainCorollaries
variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]
/-- The cumulative growth generating series `G.cumulativeGrowthSeries x₀` clears
$(1 - X)(1 - X^{\mathrm{cpx}_\Gamma})^n$ to a nonzero polynomial $Q \in \mathbb{Z}[X]$ of degree at
most $\beta + n \cdot \mathrm{cpx}_\Gamma$, and $d \mapsto b_{\Gamma, x_0, d}$ agrees with a
quasi-polynomial of period $\mathrm{cpx}_\Gamma$ for all integers $d > \beta - 1$. -/
theorem cumulativeGrowthSeries_rational_and_quasiPolynomial (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0)
    (inv : G.StratifiedInvariants L Φ x₀) :
    (∃ Q : ℤ[X], Q ≠ 0 ∧ (Q.natDegree : ℝ) ≤ inv.betaTotal + (n * inv.cpxTotal : ℝ) ∧
      (((1 - Polynomial.X) * (1 - Polynomial.X ^ inv.cpxTotal) ^ n : ℤ[X]) : PowerSeries ℤ) *
        G.cumulativeGrowthSeries x₀ = (Q : PowerSeries ℤ)) ∧
    IsQuasiPolynomialFrom ℚ inv.cpxTotal ⌊inv.betaTotal⌋₊
      (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ)) ∧
    (∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod inv.cpxTotal f ∧
      ∀ d : ℤ, inv.betaTotal - 1 < (d : ℝ) →
        intExtend (fun k ↦ (G.cumulativeGrowth x₀ k : ℂ)) d = f d) := by
  obtain ⟨Q₀, hQ₀_ne, hQ₀_deg, hQ₀_eq⟩ := G.exists_poly_sliceSeries_epigraphSet L hG hΦ hΦ0 inv
  rw [G.sliceSeries_epigraphSet_eq_cumulativeGrowthSeries] at hQ₀_eq
  have hβ_nn : 0 ≤ inv.betaTotal := inv.betaTotal_nonneg hG hΦ
  obtain ⟨Q, hQ_deg₀, hQ_eq, hQ_ne_fn⟩ := mul_poly_clear_denom hβ_nn
    (inv.lcmDenominatorPoly_dvd_pow_cpxTotal hG)
    (pow_ne_zero n (one_sub_X_pow_ne_zero_int inv.cpxTotal_pos)) hQ₀_deg hQ₀_eq
  have hpow_deg : (((1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n).natDegree : ℝ) ≤
      (n * inv.cpxTotal : ℝ) := by
    exact_mod_cast Polynomial.natDegree_pow_le.trans_eq
      (by rw [natDegree_one_sub_X_pow_int inv.cpxTotal_pos])
  have hQ_deg : (Q.natDegree : ℝ) ≤ inv.betaTotal + (n * inv.cpxTotal : ℝ) := by linarith
  have hQ_ps : (1 - (PowerSeries.X : PowerSeries ℤ)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ inv.cpxTotal) ^ n *
      PowerSeries.mk (fun d ↦ (G.cumulativeGrowth x₀ d : ℤ)) = (Q : PowerSeries ℤ) := by
    rw [← G.cumulativeGrowthSeries_def, ← hQ_eq]; simp
  have hqp : IsQuasiPolynomialFrom ℚ inv.cpxTotal ⌊inv.betaTotal⌋₊
      (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ)) := by
    simpa using isQuasiPolynomialFrom_of_one_sub_X_mul_one_sub_X_pow_mul_mk_eq_coe
      inv.cpxTotal_pos hQ_ps fun k hk ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp (lt_of_le_of_lt hQ_deg hk))
  obtain ⟨f, hf, hgf⟩ := (isIntQuasiPolynomialFrom_intExtend_iff inv.cpxTotal ⌊inv.betaTotal⌋₊
    (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ))).mpr hqp
  exact ⟨⟨Q, hQ_ne_fn hQ₀_ne, hQ_deg, hQ_eq⟩, hqp, f, hf, fun d hd ↦ by
    simpa using hgf d ((beta_sub_one_lt_int_iff hβ_nn d).mp hd)⟩
/-- The sphere growth generating series `G.growthSeries x₀` clears
$(1 - X^{\mathrm{cpx}_\Gamma})^n$ to a nonzero polynomial $Q \in \mathbb{Z}[X]$ of degree at most
$\beta + n \cdot \mathrm{cpx}_\Gamma$, and $d \mapsto s_{\Gamma, x_0, d}$ agrees with a
quasi-polynomial of period $\mathrm{cpx}_\Gamma$ for all integers $d > \beta$. -/
theorem growthSeries_rational_and_quasiPolynomial (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0)
    (inv : G.StratifiedInvariants L Φ x₀) :
    (∃ Q : ℤ[X], Q ≠ 0 ∧ (Q.natDegree : ℝ) ≤ inv.betaTotal + (n * inv.cpxTotal : ℝ) ∧
      (((1 - Polynomial.X ^ inv.cpxTotal) ^ n : ℤ[X]) : PowerSeries ℤ) *
        G.growthSeries x₀ = (Q : PowerSeries ℤ)) ∧
    IsQuasiPolynomialFrom ℚ inv.cpxTotal (⌊inv.betaTotal⌋₊ + 1)
      (fun d ↦ (G.growthSeq x₀ d : ℚ)) ∧
    (∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod inv.cpxTotal f ∧
      ∀ d : ℤ, inv.betaTotal < (d : ℝ) →
        intExtend (fun k ↦ (G.growthSeq x₀ k : ℂ)) d = f d) := by
  obtain ⟨⟨Q, hQ_ne, hQ_deg, hQ_cum⟩, -, -⟩ :=
    G.cumulativeGrowthSeries_rational_and_quasiPolynomial L hG hΦ hΦ0 inv
  have hβ_nn : 0 ≤ inv.betaTotal := inv.betaTotal_nonneg hG hΦ
  have hQ_eq : (((1 - Polynomial.X ^ inv.cpxTotal) ^ n : ℤ[X]) : PowerSeries ℤ) *
      G.growthSeries x₀ = (Q : PowerSeries ℤ) := by
    rw [← G.one_sub_X_mul_cumulativeGrowthSeries L x₀, ← hQ_cum, Polynomial.coe_mul,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]; ring
  have hQ_ps : (1 - (PowerSeries.X : PowerSeries ℤ) ^ inv.cpxTotal) ^ n *
      PowerSeries.mk (fun d ↦ (G.growthSeq x₀ d : ℤ)) = (Q : PowerSeries ℤ) := by
    rw [← G.growthSeries_def, ← hQ_eq]; simp
  have hqp : IsQuasiPolynomialFrom ℚ inv.cpxTotal (⌊inv.betaTotal⌋₊ + 1)
      (fun d ↦ (G.growthSeq x₀ d : ℚ)) := by
    simpa using isQuasiPolynomialFrom_of_one_sub_X_pow_mul_mk_eq_coe
      inv.cpxTotal_pos hQ_ps fun k hk ↦
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.cast_lt.mp (lt_of_le_of_lt hQ_deg hk))
  obtain ⟨f, hf, hgf⟩ := (isIntQuasiPolynomialFrom_intExtend_iff inv.cpxTotal (⌊inv.betaTotal⌋₊ + 1)
    (fun d ↦ (G.growthSeq x₀ d : ℚ))).mpr hqp
  exact ⟨⟨Q, hQ_ne, hQ_deg, hQ_eq⟩, hqp, f, hf, fun d hd ↦ by
    simpa using hgf d ((beta_lt_int_iff hβ_nn d).mp hd)⟩
include hG_per in
/-- Realization-free quantitative rationality and quasi-polynomiality for a strongly connected
$n$-dimensional periodic graph: there exist $\beta \ge 0$, period $N > 0$, and $Q \in \mathbb{Z}[X]$
($Q \ne 0$, $\deg Q \le \beta + n N$) clearing $(1 - X)(1 - X^N)^n$ on the cumulative growth series
and $(1 - X^N)^n$ on the growth series, so $b(d)$ is quasi-polynomial of period $N$ for
$d > \beta - 1$ and $s(d)$ is quasi-polynomial of period $N$ for $d > \beta$. -/
theorem exists_growth_quasiPolynomial_bounds (hG : G.IsStronglyConnected) (x₀ : V) :
    ∃ (β : ℝ) (N : ℕ), 0 ≤ β ∧ 0 < N ∧
      (∃ Q : ℤ[X], Q ≠ 0 ∧ (Q.natDegree : ℝ) ≤ β + (n * N : ℝ) ∧
        (((1 - Polynomial.X) * (1 - Polynomial.X ^ N) ^ n : ℤ[X]) : PowerSeries ℤ) *
          G.cumulativeGrowthSeries x₀ = (Q : PowerSeries ℤ) ∧
        (((1 - Polynomial.X ^ N) ^ n : ℤ[X]) : PowerSeries ℤ) *
          G.growthSeries x₀ = (Q : PowerSeries ℤ)) ∧
      IsQuasiPolynomialFrom ℚ N ⌊β⌋₊ (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ)) ∧
      IsQuasiPolynomialFrom ℚ N (⌊β⌋₊ + 1) (fun d ↦ (G.growthSeq x₀ d : ℚ)) ∧
      (∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod N f ∧
        ∀ d : ℤ, β - 1 < (d : ℝ) → intExtend (fun k ↦ (G.cumulativeGrowth x₀ k : ℂ)) d = f d) ∧
      (∃ f : ℤ → ℂ, IsIntQuasiPolynomialOfPeriod N f ∧
        ∀ d : ℤ, β < (d : ℝ) → intExtend (fun k ↦ (G.growthSeq x₀ k : ℂ)) d = f d) := by
  obtain ⟨Φ, hΦ, hΦ0⟩ := G.exists_isPeriodicRealization_eq_zero L x₀
  obtain ⟨inv, -⟩ := G.exists_canonical_stratifiedInvariants L hG Φ hΦ x₀
  obtain ⟨⟨Q, hQ_ne, hQ_deg, hQ_cum⟩, hqp_b, hf_b⟩ :=
    G.cumulativeGrowthSeries_rational_and_quasiPolynomial L hG hΦ hΦ0 inv
  obtain ⟨-, hqp_s, hf_s⟩ := G.growthSeries_rational_and_quasiPolynomial L hG hΦ hΦ0 inv
  exact ⟨inv.betaTotal, inv.cpxTotal, inv.betaTotal_nonneg hG hΦ, inv.cpxTotal_pos,
    ⟨Q, hQ_ne, hQ_deg, hQ_cum, by
      rw [← G.one_sub_X_mul_cumulativeGrowthSeries L x₀, ← hQ_cum, Polynomial.coe_mul,
        Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]; ring⟩, hqp_b, hqp_s, hf_b, hf_s⟩
include hG_per in
/-- On a strongly connected periodic graph, the cumulative growth sequence $d \mapsto b(d)$ is
eventually a quasi-polynomial (both over $\mathbb{Q}$ on $\mathbb{N}$ and as an integer-domain
quasi-polynomial type over $\mathbb{C}$), proved directly via stratified Ehrhart theory. -/
theorem cumulativeGrowth_isOfIntQuasiPolynomialType (hG : G.IsStronglyConnected) (x₀ : V) :
    IsOfIntQuasiPolynomialType (intExtend fun d ↦ (G.cumulativeGrowth x₀ d : ℂ)) ∧
      EventuallyIsQuasiPolynomial ℚ (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ)) := by
  obtain ⟨_, N, _, _, -, hqp_b, -, -, -⟩ := G.exists_growth_quasiPolynomial_bounds L hG x₀
  have hev : EventuallyIsQuasiPolynomial ℚ (fun d ↦ (G.cumulativeGrowth x₀ d : ℚ)) :=
    ⟨N, hqp_b.eventuallyIsQuasiPolynomialOfPeriod⟩
  exact ⟨(isOfIntQuasiPolynomialType_intExtend_iff _).mpr hev, hev⟩
include hG_per in
/-- On a strongly connected periodic graph, the sphere growth sequence $d \mapsto s(d)$ is
eventually a quasi-polynomial (both over $\mathbb{Q}$ on $\mathbb{N}$ and as an integer-domain
quasi-polynomial type over $\mathbb{C}$), proved directly via stratified Ehrhart theory. -/
theorem growthSeq_isOfIntQuasiPolynomialType (hG : G.IsStronglyConnected) (x₀ : V) :
    IsOfIntQuasiPolynomialType (intExtend fun d ↦ (G.growthSeq x₀ d : ℂ)) ∧
      EventuallyIsQuasiPolynomial ℚ (fun d ↦ (G.growthSeq x₀ d : ℚ)) := by
  obtain ⟨_, N, _, _, -, -, hqp_s, -, -⟩ := G.exists_growth_quasiPolynomial_bounds L hG x₀
  have hev : EventuallyIsQuasiPolynomial ℚ (fun d ↦ (G.growthSeq x₀ d : ℚ)) :=
    ⟨N, hqp_s.eventuallyIsQuasiPolynomialOfPeriod⟩
  exact ⟨(isOfIntQuasiPolynomialType_intExtend_iff _).mpr hev, hev⟩
/-- Any numerator polynomial $Q \in \mathbb{Z}[X]$ of degree at most $\beta + n \cdot
\mathrm{cpx}_\Gamma$ satisfying $(1 - X^{\mathrm{cpx}_\Gamma})^n G_{\Gamma, x_0}(X) = Q(X)$ equals
the degree-$\le \gamma$ truncation of $(1 - X^{\mathrm{cpx}_\Gamma})^n \sum_{i=0}^\gamma s_i X^i$
for $\gamma := \lfloor \beta \rfloor + n \cdot \mathrm{cpx}_\Gamma$. -/
theorem eq_bfs_truncation_of_mul_growthSeries
    {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀) {Q : ℤ[X]}
    (hQ_deg : (Q.natDegree : ℝ) ≤ inv.betaTotal + (n * inv.cpxTotal : ℝ))
    (hQ_eq : (((1 - Polynomial.X ^ inv.cpxTotal) ^ n : ℤ[X]) : PowerSeries ℤ) *
      G.growthSeries x₀ = (Q : PowerSeries ℤ)) :
    let γ := ⌊inv.betaTotal⌋₊ + n * inv.cpxTotal
    Q = ∑ k ∈ Finset.range (γ + 1), Polynomial.monomial k
      (((1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n *
        ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i (G.growthSeq x₀ i : ℤ)).coeff k) := by
  intro γ
  have hQ_ps : (1 - (PowerSeries.X : PowerSeries ℤ) ^ inv.cpxTotal) ^ n *
      PowerSeries.mk (fun d ↦ (G.growthSeq x₀ d : ℤ)) = (Q : PowerSeries ℤ) := by
    rw [← G.growthSeries_def, ← hQ_eq]; simp
  have hQ_vanish : ∀ k : ℕ, γ < k → Q.coeff k = 0 := fun k hk ↦ by
    have hlt_r : (Q.natDegree : ℝ) < ((γ + 1 : ℕ) : ℝ) := by
      dsimp only [γ]; push_cast; linarith [Nat.lt_floor_add_one inv.betaTotal]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt_r)) hk)
  rw [eq_sum_monomial_coeff_of_one_sub_X_pow_mul_mk_eq_coe hQ_ps hQ_vanish]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (Polynomial.monomial k) ?_
  rw [show (1 - (PowerSeries.X : PowerSeries ℤ) ^ inv.cpxTotal) ^ n *
      ((∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i (G.growthSeq x₀ i : ℤ) : ℤ[X]) :
        PowerSeries ℤ) =
      (((1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n *
        ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i (G.growthSeq x₀ i : ℤ) : ℤ[X]) :
        PowerSeries ℤ) by simp, Polynomial.coeff_coe]
/-- Finite breadth-first-search determination of the growth generating series: for
$\gamma := \lfloor \beta \rfloor + n \cdot \mathrm{cpx}_\Gamma$, the product
$(1 - X^{\mathrm{cpx}_\Gamma})^n G_{\Gamma, x_0}(X)$ equals the degree-$\le \gamma$ truncation of
$(1 - X^{\mathrm{cpx}_\Gamma})^n \sum_{i=0}^\gamma s_{\Gamma, x_0, i} X^i$. -/
theorem growthSeries_eq_bfs_truncation (hG : G.IsStronglyConnected)
    {Φ : V → LatticeReal L} {x₀ : V} (hΦ : IsPeriodicRealization L Φ) (hΦ0 : Φ x₀ = 0)
    (inv : G.StratifiedInvariants L Φ x₀) :
    let γ := ⌊inv.betaTotal⌋₊ + n * inv.cpxTotal
    (((1 - Polynomial.X ^ inv.cpxTotal) ^ n : ℤ[X]) : PowerSeries ℤ) * G.growthSeries x₀ =
      ((∑ k ∈ Finset.range (γ + 1), Polynomial.monomial k
        (((1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ n *
          ∑ i ∈ Finset.range (γ + 1),
            Polynomial.monomial i (G.growthSeq x₀ i : ℤ)).coeff k) : ℤ[X]) :
        PowerSeries ℤ) := by
  intro γ
  obtain ⟨⟨Q, -, hQ_deg, hQ_eq⟩, -, -⟩ :=
    G.growthSeries_rational_and_quasiPolynomial L hG hΦ hΦ0 inv
  rw [hQ_eq, G.eq_bfs_truncation_of_mul_growthSeries L inv hQ_deg hQ_eq]
end MainCorollaries
end WeightedDirectedGraph

/-! ### 6. Joint Intended-Domain Non-Vacuity Witness on `wakatsukiGraph` (Example 4.11) -/

section WakatsukiWitness
/-- Joint intended-domain non-vacuity witness on the `2`-dimensional `3`-orbit Wakatsuki periodic
graph, simultaneously inhabiting `StratifiedInvariants` on both centered and uncentered realizations
and instantiating the rational generating-function, quasi-polynomial threshold, and finite
truncation identities. -/
theorem wakatsukiGraph_stratified_ehrhart_witness :
    Nonempty (wakatsukiGraph.StratifiedInvariants WakatsukiLattice
      wakatsukiCenteredRealization wakatsukiBasepoint) ∧
    (∃ inv : wakatsukiGraph.StratifiedInvariants WakatsukiLattice
        wakatsukiRealization wakatsukiBasepoint,
      0 ≤ inv.betaTotal ∧ 0 < inv.cpxTotal) ∧
    (∃ inv : wakatsukiGraph.StratifiedInvariants WakatsukiLattice
        wakatsukiCenteredRealization wakatsukiBasepoint,
      let γ := ⌊inv.betaTotal⌋₊ + 2 * inv.cpxTotal
      (∃ Q : ℤ[X], Q ≠ 0 ∧
        (Q.natDegree : ℝ) ≤ inv.betaTotal + (inv.lcmDenominatorPoly.natDegree : ℝ) ∧
        (((1 - Polynomial.X) * inv.lcmDenominatorPoly : ℤ[X]) : PowerSeries ℤ) *
          sliceSeries ℤ (wakatsukiGraph.epigraphSet wakatsukiBasepoint) = (Q : PowerSeries ℤ)) ∧
      IsQuasiPolynomialFrom ℚ inv.cpxTotal ⌊inv.betaTotal⌋₊
        (fun d ↦ (wakatsukiGraph.cumulativeGrowth wakatsukiBasepoint d : ℚ)) ∧
      IsQuasiPolynomialFrom ℚ inv.cpxTotal (⌊inv.betaTotal⌋₊ + 1)
        (fun d ↦ (wakatsukiGraph.growthSeq wakatsukiBasepoint d : ℚ)) ∧
      (((1 - Polynomial.X ^ inv.cpxTotal) ^ 2 : ℤ[X]) : PowerSeries ℤ) *
        wakatsukiGraph.growthSeries wakatsukiBasepoint =
        ((∑ k ∈ Finset.range (γ + 1), Polynomial.monomial k
          (((1 - Polynomial.X ^ inv.cpxTotal : ℤ[X]) ^ 2 *
            ∑ i ∈ Finset.range (γ + 1), Polynomial.monomial i
              (wakatsukiGraph.growthSeq wakatsukiBasepoint i : ℤ)).coeff k) : ℤ[X]) :
          PowerSeries ℤ)) := by
  have hG := wakatsukiGraph_isStronglyConnected
  obtain ⟨hΦ_c, hΦ_c0⟩ := isPeriodicRealization_wakatsukiCenteredRealization
  obtain ⟨inv_u, hβ_u, -, -⟩ := wakatsukiGraph.exists_stratified_ehrhart_module WakatsukiLattice
    hG wakatsukiBasepoint wakatsukiRealization isPeriodicRealization_wakatsukiRealization
  obtain ⟨inv_c, -⟩ := wakatsukiGraph.exists_canonical_stratifiedInvariants WakatsukiLattice
    hG wakatsukiCenteredRealization hΦ_c wakatsukiBasepoint
  obtain ⟨-, hqp_b, -⟩ := wakatsukiGraph.cumulativeGrowthSeries_rational_and_quasiPolynomial
    WakatsukiLattice hG hΦ_c hΦ_c0 inv_c
  obtain ⟨-, hqp_s, -⟩ := wakatsukiGraph.growthSeries_rational_and_quasiPolynomial
    WakatsukiLattice hG hΦ_c hΦ_c0 inv_c
  exact ⟨wakatsukiGraph.nonempty_stratifiedInvariants WakatsukiLattice hG
      wakatsukiCenteredRealization hΦ_c wakatsukiBasepoint,
    ⟨inv_u, hβ_u, inv_u.cpxTotal_pos⟩, ⟨inv_c,
      wakatsukiGraph.exists_poly_sliceSeries_epigraphSet WakatsukiLattice hG hΦ_c hΦ_c0 inv_c,
      hqp_b, hqp_s,
      wakatsukiGraph.growthSeries_eq_bfs_truncation WakatsukiLattice hG hΦ_c hΦ_c0 inv_c⟩⟩
end WakatsukiWitness
end Papers.arxiv_2310_19569
