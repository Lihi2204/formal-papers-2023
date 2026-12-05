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

public import Papers.arxiv_2310_19569.StratifiedDefs

import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.SimplicialComplex.Map
import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision

/-!
# Rational Half-Space Subdivisions and Cycle-Adapted Facet Triangulations

Proves Carathéodory affine-independence reduction, rationality of affine coordinates on
`LatticeReal.ratSpan`, rational half-space representations of rational polytopes, and **Lemma 4.1
(`\label{lem:tri}`)** of Inoue–Nakamura (`arXiv:2310.19569`, Section 4.1.1): every facet
$\sigma \in \mathrm{Facet}(P_\Gamma)$ of the growth polytope of a strongly connected periodic graph
admits a rational, cycle-adapted triangulation $T_\sigma$ satisfying $(\diamondsuit)_1$ and
$(\diamondsuit)_2$ under standard Lean axioms.

## Main declarations

- `caratheodory_affineIndependent_finset`
- `ratSpan_affineIndependent_weights_mem_rat`
- `WeightedDirectedGraph.exists_rational_cycleAdapted_triangulation`

## Source correspondence

- `bound_v12.tex` Section 4.1.1, Lemma 4.1 (`\label{lem:tri}`, lines 793–833):
  `exists_rational_cycleAdapted_triangulation`.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal RealInnerProductSpace

/-! ### 1. Carathéodory Reduction and Rational Coordinates on `ratSpan` -/

/-- Carathéodory reduction on a finite set: any convex combination `v = ∑ u ∈ U, w u • u` reduces
to a strictly positive convex combination supported on an `ℝ`-affinely independent subset
`G ⊆ U`. -/
theorem caratheodory_affineIndependent_finset {E : Type*} [AddCommGroup E] [Module ℝ E]
    (U : Finset E) {w : E → ℝ} {v : E} (hw_nn : ∀ u ∈ U, 0 ≤ w u) (hw_sum : ∑ u ∈ U, w u = 1)
    (hw_comb : ∑ u ∈ U, w u • u = v) :
    ∃ (G : Finset E) (w' : E → ℝ),
      G ⊆ U ∧ G.Nonempty ∧ AffineIndependent ℝ ((↑) : G → E) ∧
      (∀ u ∈ G, 0 < w' u) ∧ ∑ u ∈ G, w' u = 1 ∧ ∑ u ∈ G, w' u • u = v := by
  classical
  suffices h : ∀ (m : ℕ) (S : Finset E) (f : E → ℝ), S.card = m →
      (∀ u ∈ S, 0 ≤ f u) → ∑ u ∈ S, f u = 1 → ∑ u ∈ S, f u • u = v →
      ∃ (G : Finset E) (w' : E → ℝ),
        G ⊆ S ∧ G.Nonempty ∧ AffineIndependent ℝ ((↑) : G → E) ∧
        (∀ u ∈ G, 0 < w' u) ∧ ∑ u ∈ G, w' u = 1 ∧ ∑ u ∈ G, w' u • u = v from
    h U.card U w rfl hw_nn hw_sum hw_comb
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S f hcard hf_nn hf_sum hf_comb
    let S_pos := S.filter fun u ↦ 0 < f u
    have hf_zero : ∀ u ∈ S, u ∉ S_pos → f u = 0 := fun u hu hnot ↦
      le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hu, hpos⟩)) (hf_nn u hu)
    have hS_pos_sum : ∑ u ∈ S_pos, f u = 1 := by
      rw [Finset.sum_subset (Finset.filter_subset _ S) hf_zero, hf_sum]
    have hS_pos_comb : ∑ u ∈ S_pos, f u • u = v := by
      rw [Finset.sum_subset (Finset.filter_subset _ S)
        (fun u hu hnot ↦ by rw [hf_zero u hu hnot, zero_smul]), hf_comb]
    have hS_pos_ne : S_pos.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hS_pos_sum
      exact zero_ne_one hS_pos_sum
    by_cases hind : AffineIndependent ℝ ((↑) : S_pos → E)
    · exact ⟨S_pos, f, Finset.filter_subset _ S, hS_pos_ne, hind,
        fun u hu ↦ (Finset.mem_filter.mp hu).2, hS_pos_sum, hS_pos_comb⟩
    · have hex_dep : ∃ γ : S_pos → ℝ, ∑ u : S_pos, γ u = 0 ∧ ∑ u : S_pos, γ u • u.1 = 0 ∧
          ∃ u₀ : S_pos, 0 < γ u₀ := by
        rw [AffineIndependent] at hind
        push Not at hind
        obtain ⟨s, γ₀, hγ₀_sum, hγ₀_vsub, u₀, hu₀s, hγ₀_ne⟩ := hind
        rw [s.weightedVSub_eq_linear_combination hγ₀_sum] at hγ₀_vsub
        let γ₁ : S_pos → ℝ := fun u ↦ if u ∈ s then γ₀ u else 0
        have h1_sum : ∑ u : S_pos, γ₁ u = 0 := by
          have : ∑ u : S_pos, γ₁ u = ∑ u ∈ s, γ₀ u := by
            rw [← Finset.sum_subset (Finset.subset_univ s) (fun u _ hus ↦ by simp [γ₁, hus])]
            exact Finset.sum_congr rfl fun u hu ↦ by simp [γ₁, hu]
          exact this.trans hγ₀_sum
        have h1_comb : ∑ u : S_pos, γ₁ u • u.1 = 0 := by
          have : ∑ u : S_pos, γ₁ u • u.1 = ∑ u ∈ s, γ₀ u • u.1 := by
            rw [← Finset.sum_subset (Finset.subset_univ s) (fun u _ hus ↦ by simp [γ₁, hus])]
            exact Finset.sum_congr rfl fun u hu ↦ by simp [γ₁, hu]
          exact this.trans hγ₀_vsub
        rcases lt_or_gt_of_ne hγ₀_ne with hneg | hpos
        · refine ⟨fun u ↦ -γ₁ u, by rw [Finset.sum_neg_distrib, h1_sum, neg_zero],
            by simp only [neg_smul, Finset.sum_neg_distrib, h1_comb, neg_zero], u₀, ?_⟩
          simp [γ₁, hu₀s]; linarith
        · refine ⟨γ₁, h1_sum, h1_comb, u₀, ?_⟩
          simpa [γ₁, hu₀s] using hpos
      obtain ⟨γ, hγ_sum, hγ_comb, u₀, hu₀_pos⟩ := hex_dep
      let P_pos : Finset S_pos := Finset.univ.filter fun u ↦ 0 < γ u
      have hP_ne : P_pos.Nonempty := ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hu₀_pos⟩⟩
      obtain ⟨u_min, hu_min_mem, hu_min_le⟩ :=
        Finset.exists_min_image P_pos (fun u : S_pos ↦ f u.1 / γ u) hP_ne
      have hγ_min_pos : 0 < γ u_min := (Finset.mem_filter.mp hu_min_mem).2
      have hf_min_pos : 0 < f u_min.1 := (Finset.mem_filter.mp u_min.2).2
      let t : ℝ := f u_min.1 / γ u_min
      have ht_pos : 0 < t := div_pos hf_min_pos hγ_min_pos
      let f' : E → ℝ := fun x ↦ if hx : x ∈ S_pos then f x - t * γ ⟨x, hx⟩ else 0
      let S' : Finset E := S_pos.erase u_min.1
      have hf'_umin : f' u_min.1 = 0 := by
        simp [f', u_min.2, t, div_mul_cancel₀ _ hγ_min_pos.ne']
      have hf'_nn : ∀ x ∈ S', 0 ≤ f' x := by
        intro x hx
        have hx_pos : x ∈ S_pos := Finset.mem_of_mem_erase hx
        have hfx_pos : 0 < f x := (Finset.mem_filter.mp hx_pos).2
        simp only [f', hx_pos, ↓reduceDIte]
        by_cases hγx : 0 < γ ⟨x, hx_pos⟩
        · have hle := hu_min_le ⟨x, hx_pos⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγx⟩)
          have hmul : t * γ ⟨x, hx_pos⟩ ≤ f x := (le_div_iff₀ hγx).mp hle
          linarith
        · push Not at hγx
          nlinarith [mul_nonpos_of_nonneg_of_nonpos ht_pos.le hγx]
      have hf'_sum_S : ∑ x ∈ S_pos, f' x = 1 := by
        have hrew : ∑ x ∈ S_pos, f' x = ∑ u : S_pos, (f u.1 - t * γ u) := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach S_pos]
          exact Finset.sum_congr rfl fun u _ ↦ by simp [f', u.2]
        have hsum_f : ∑ u : S_pos, f u.1 = 1 := by
          rw [Finset.univ_eq_attach, Finset.sum_attach S_pos f, hS_pos_sum]
        rw [hrew, Finset.sum_sub_distrib, ← Finset.mul_sum, hγ_sum, mul_zero, sub_zero, hsum_f]
      have hf'_comb_S : ∑ x ∈ S_pos, f' x • x = v := by
        have hrew : ∑ x ∈ S_pos, f' x • x = ∑ u : S_pos, (f u.1 • u.1 - t • (γ u • u.1)) := by
          rw [Finset.univ_eq_attach, ← Finset.sum_attach S_pos]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          simp [f', u.2, sub_smul, mul_smul]
        have hcomb_f : ∑ u : S_pos, f u.1 • u.1 = v := by
          rw [Finset.univ_eq_attach, Finset.sum_attach S_pos (fun x ↦ f x • x), hS_pos_comb]
        rw [hrew, Finset.sum_sub_distrib, ← Finset.smul_sum, hγ_comb, smul_zero, sub_zero, hcomb_f]
      have hf'_sum : ∑ x ∈ S', f' x = 1 := by
        rw [← Finset.add_sum_erase S_pos f' u_min.2, hf'_umin, zero_add] at hf'_sum_S
        exact hf'_sum_S
      have hf'_comb : ∑ x ∈ S', f' x • x = v := by
        rw [← Finset.add_sum_erase S_pos (fun x ↦ f' x • x) u_min.2, hf'_umin, zero_smul,
          zero_add] at hf'_comb_S
        exact hf'_comb_S
      have hcard_lt : S'.card < m := by
        rw [← hcard]
        exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem u_min.2)
          (Finset.card_le_card (Finset.filter_subset _ S))
      obtain ⟨G, w', hGS', hGne, hGind, hw'pos, hw'sum, hw'comb⟩ :=
        ih S'.card hcard_lt S' f' rfl hf'_nn hf'_sum hf'_comb
      exact ⟨G, w', hGS'.trans ((Finset.erase_subset _ _).trans (Finset.filter_subset _ S)),
        hGne, hGind, hw'pos, hw'sum, hw'comb⟩

section RationalSubdivisionHelpers

/-- The rational subspace of `EuclideanSpace ℝ (Fin n)`. -/
private def euclidRatSubspace (n : ℕ) : Submodule ℚ (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i : Fin n, ∃ q : ℚ, x i = (q : ℝ)}
  add_mem' hx hy i := by
    obtain ⟨qx, hqx⟩ := hx i; obtain ⟨qy, hqy⟩ := hy i
    exact ⟨qx + qy, by simp [hqx, hqy]⟩
  zero_mem' _ := ⟨0, by simp⟩
  smul_mem' c x hx i := by
    obtain ⟨qx, hqx⟩ := hx i
    refine ⟨c * qx, ?_⟩
    rw [← algebraMap_smul ℝ c x]
    simp [hqx]

/-- Linear functionals on `EuclideanSpace ℝ (Fin n)` taking rational values on
`euclidRatSubspace n`. -/
private def IsEuclidRatFunctional {n : ℕ} (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ euclidRatSubspace n, ∃ q : ℚ, f x = (q : ℝ)

private lemma isEuclidRatFunctional_neg {n : ℕ} {f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ}
    (hf : IsEuclidRatFunctional f) : IsEuclidRatFunctional (-f) := fun x hx ↦ by
  obtain ⟨q, hq⟩ := hf x hx; exact ⟨-q, by simp [hq]⟩

private lemma isEuclidRatFunctional_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hf : ∀ i ∈ s, IsEuclidRatFunctional (f i)) :
    IsEuclidRatFunctional (∑ i ∈ s, f i) := fun x hx ↦ by
  classical
  choose q hq using fun i : s ↦ hf i.1 i.2 x hx
  refine ⟨∑ i : s, q i, ?_⟩
  rw [LinearMap.sum_apply, Finset.univ_eq_attach, ← Finset.sum_attach s, Rat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hq i

/-- Extending any `ℝ`-linearly independent subset `S ⊆ euclidRatSubspace n` to an `ℝ`-basis of
`EuclideanSpace ℝ (Fin n)` inside `euclidRatSubspace n`, and showing its coordinate functionals
are `ℚ`-valued on `euclidRatSubspace n`. -/
private lemma exists_euclidRat_basis_extending {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_rat : S ⊆ (euclidRatSubspace n : Set (EuclideanSpace ℝ (Fin n))))
    (hS_ind : LinearIndepOn ℝ id S) :
    ∃ (B : Set (EuclideanSpace ℝ (Fin n))) (_ : S ⊆ B)
      (_ : B ⊆ (euclidRatSubspace n : Set (EuclideanSpace ℝ (Fin n))))
      (_ : Fintype B) (β : Module.Basis B ℝ (EuclideanSpace ℝ (Fin n))),
      (∀ b : B, β b = b.1) ∧ ∀ b : B, IsEuclidRatFunctional (β.coord b) := by
  classical
  let stdSet : Set (EuclideanSpace ℝ (Fin n)) :=
    Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)
  have hstd_rat : stdSet ⊆ (euclidRatSubspace n : Set _) := by
    rintro _ ⟨i, rfl⟩ j
    by_cases hij : j = i
    · exact ⟨1, by simp [hij]⟩
    · exact ⟨0, by simp [hij]⟩
  have hstd_span : ⊤ ≤ Submodule.span ℝ stdSet := by
    intro x _
    have hx : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let T : Set (EuclideanSpace ℝ (Fin n)) := S ∪ stdSet
  have hST : S ⊆ T := Set.subset_union_left
  have hT_rat : T ⊆ (euclidRatSubspace n : Set _) := Set.union_subset hS_rat hstd_rat
  have hT_top : ⊤ ≤ Submodule.span ℝ T :=
    hstd_span.trans (Submodule.span_mono Set.subset_union_right)
  let B : Set (EuclideanSpace ℝ (Fin n)) := hS_ind.extend hST
  have hSB : S ⊆ B := hS_ind.subset_extend hST
  have hB_rat : B ⊆ (euclidRatSubspace n : Set _) := (hS_ind.extend_subset hST).trans hT_rat
  let β : Module.Basis B ℝ (EuclideanSpace ℝ (Fin n)) := Module.Basis.extendLe hS_ind hST hT_top
  have _ : Finite B := Module.Finite.finite_basis β
  let _ : Fintype B := Fintype.ofFinite B
  have hβ_apply : ∀ b : B, β b = b.1 := fun b ↦ Module.Basis.extendLe_apply_self hS_ind hST hT_top b
  refine ⟨B, hSB, hB_rat, inferInstance, β, hβ_apply, fun b x hx ↦ ?_⟩
  have hcard_B : Fintype.card B = n := by
    have h1 := Module.finrank_eq_card_basis β
    rw [finrank_euclideanSpace_fin] at h1
    exact h1.symm
  let stdQ : Fin n → euclidRatSubspace n := fun i ↦ ⟨EuclideanSpace.single i 1, hstd_rat ⟨i, rfl⟩⟩
  have hstdQ_lin : LinearIndependent ℚ stdQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hci : (∑ j : Fin n, c j • stdQ j).1 i = 0 := by rw [hc]; rfl
    have hsum : (∑ j : Fin n, c j • stdQ j).1 i = (c i : ℝ) := by
      have hval : (∑ j : Fin n, c j • stdQ j).1 =
          ∑ j : Fin n, (c j : ℝ) • EuclideanSpace.single j (1 : ℝ) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Submodule.coe_smul_of_tower]; rfl
      rw [hval]
      simp [Pi.single_apply]
    exact Rat.cast_eq_zero.mp (hsum.symm.trans hci)
  have hstdQ_span : ⊤ ≤ Submodule.span ℚ (Set.range stdQ) := by
    rintro ⟨y, hy⟩ _
    have hy' : ∀ i : Fin n, ∃ q : ℚ, y i = (q : ℝ) := hy
    choose qy hqy using hy'
    have hy_eq : (⟨y, hy⟩ : euclidRatSubspace n) = ∑ i : Fin n, qy i • stdQ i := by
      apply Subtype.ext; ext j
      have hval : (∑ i : Fin n, qy i • stdQ i).1 =
          ∑ i : Fin n, (qy i : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.coe_smul_of_tower]; rfl
      rw [hval, hqy j]; simp [Pi.single_apply]
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bQ_std : Module.Basis (Fin n) ℚ (euclidRatSubspace n) := Module.Basis.mk hstdQ_lin hstdQ_span
  have _ : FiniteDimensional ℚ (euclidRatSubspace n) := Module.Finite.of_basis bQ_std
  have hfinQ : Module.finrank ℚ (euclidRatSubspace n) = n := by
    rw [Module.finrank_eq_card_basis bQ_std, Fintype.card_fin]
  let βQ_vec : B → euclidRatSubspace n := fun u ↦ ⟨u.1, hB_rat u.2⟩
  have hβQ_lin : LinearIndependent ℚ βQ_vec := by
    rw [Fintype.linearIndependent_iff]
    intro c hc u
    have hR : ∑ v : B, (c v : ℝ) • β v = 0 := by
      have h1 : (∑ v : B, c v • βQ_vec v).1 = 0 := congrArg Subtype.val hc
      rw [Submodule.coe_sum] at h1; rw [← h1]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, hβ_apply]; rfl
    exact Rat.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp β.linearIndependent _ hR u)
  let βQ : Module.Basis B ℚ (euclidRatSubspace n) :=
    basisOfLinearIndependentOfCardEqFinrank' βQ_vec hβQ_lin (hcard_B.trans hfinQ.symm)
  let c : B → ℚ := βQ.repr ⟨x, hx⟩
  refine ⟨c b, ?_⟩
  have hxQ := βQ.sum_repr ⟨x, hx⟩
  have hxR : ∑ u : B, (c u : ℝ) • β u = x := by
    have h1 : (∑ u : B, c u • βQ u).1 = x := congrArg Subtype.val hxQ
    rw [Submodule.coe_sum] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, coe_basisOfLinearIndependentOfCardEqFinrank', hβ_apply]; rfl
  rw [← hxR, map_sum]
  simp [Module.Basis.coord_apply, Finsupp.single_apply]

/-- If `v ∈ LatticeReal.ratSpan L` is an `ℝ`-affine combination of an `ℝ`-affinely independent
finite subset `G ⊆ LatticeReal.ratSpan L`, then every weight `w u` (`u ∈ G`) is rational. -/
theorem ratSpan_affineIndependent_weights_mem_rat {L : Type*} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L] {G : Finset (LatticeReal L)}
    (hG_rat : (G : Set (LatticeReal L)) ⊆ (LatticeReal.ratSpan L : Set (LatticeReal L)))
    (hG_ind : AffineIndependent ℝ ((↑) : G → LatticeReal L))
    {w : LatticeReal L → ℝ} {v : LatticeReal L} (hv_rat : v ∈ LatticeReal.ratSpan L)
    (hw_sum : ∑ u ∈ G, w u = 1) (hw_comb : ∑ u ∈ G, w u • u = v) :
    ∀ u ∈ G, ∃ q : ℚ, w u = (q : ℝ) := by
  classical
  rcases G.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · intro _ h; exact False.elim (Finset.notMem_empty _ h)
  let b₀ := Module.Free.chooseBasis ℤ L
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  let n := Fintype.card (Module.Free.ChooseBasisIndex ℤ L)
  let b : Module.Basis (Fin n) ℤ L := b₀.reindex (Fintype.equivFin _)
  let e : LatticeReal L ≃L[ℝ] EuclideanSpace ℝ (Fin n) := LatticeReal.basisCoordCLE b
  let G_er : Finset (LatticeReal L) := G.erase u₀
  let S : Set (EuclideanSpace ℝ (Fin n)) := (fun u ↦ e (u - u₀)) '' (G_er : Set _)
  have hS_rat : S ⊆ (euclidRatSubspace n : Set _) := by
    rintro _ ⟨u, hu, rfl⟩
    exact (LatticeReal.mem_ratSpan_iff_basisCoordCLE b (u - u₀)).mp
      ((LatticeReal.ratSpan L).sub_mem (hG_rat (Finset.mem_of_mem_erase hu)) (hG_rat hu₀))
  have hS_ind : LinearIndepOn ℝ id S := by
    let p_fn : G_er → EuclideanSpace ℝ (Fin n) := fun u ↦ e (u.1 - u₀)
    have hp_lin : LinearIndependent ℝ p_fn := by
      rw [Fintype.linearIndependent_iff]
      intro c hc u
      let c_ext : LatticeReal L → ℝ := fun x ↦ if hx : x ∈ G_er then c ⟨x, hx⟩ else 0
      let wt0 : LatticeReal L → ℝ := fun x ↦ if x = u₀ then -∑ y ∈ G_er, c_ext y else c_ext x
      let wt : G → ℝ := fun x ↦ wt0 x.1
      have hwt_sum : ∑ x : G, wt x = 0 := by
        change ∑ x : G, wt0 x.1 = 0
        rw [Finset.univ_eq_attach, Finset.sum_attach G wt0, ← Finset.add_sum_erase G wt0 hu₀]
        have her : ∑ x ∈ G_er, wt0 x = ∑ x ∈ G_er, c_ext x :=
          Finset.sum_congr rfl fun x hx ↦ by simp [wt0, (Finset.mem_erase.mp hx).1]
        rw [her]; simp [wt0]
      have hwt_vsub : (Finset.univ : Finset G).weightedVSub ((↑) : G → LatticeReal L) wt = 0 := by
        rw [(Finset.univ : Finset G).weightedVSub_eq_linear_combination hwt_sum]
        apply e.injective
        rw [map_zero, map_sum]
        have hsum_G : ∑ x : G, e (wt x • x.1) =
            (-∑ y ∈ G_er, c_ext y) • e u₀ + ∑ y ∈ G_er, c_ext y • e y := by
          simp_rw [map_smul]
          change ∑ x : G, wt0 x.1 • e x.1 = _
          rw [Finset.univ_eq_attach, Finset.sum_attach G (fun x ↦ wt0 x • e x),
            ← Finset.add_sum_erase G (fun x ↦ wt0 x • e x) hu₀]
          congr 1
          · simp [wt0]
          · exact Finset.sum_congr rfl fun x hx ↦ by simp [wt0, (Finset.mem_erase.mp hx).1]
        have hc_er : ∑ y ∈ G_er, c_ext y • e (y - u₀) = 0 := by
          have heq : ∑ y ∈ G_er, c_ext y • e (y - u₀) = ∑ y : G_er, c y • p_fn y := by
            rw [Finset.univ_eq_attach, ← Finset.sum_attach G_er]
            exact Finset.sum_congr rfl fun y _ ↦ by simp [c_ext, y.2, p_fn]
          exact heq.trans hc
        simp_rw [map_sub, smul_sub] at hc_er
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul] at hc_er
        rw [hsum_G, neg_smul, add_comm, ← sub_eq_add_neg, hc_er]
      have hzero := hG_ind Finset.univ wt hwt_sum hwt_vsub
        ⟨u.1, Finset.mem_of_mem_erase u.2⟩ (Finset.mem_univ _)
      have hne : u.1 ≠ u₀ := (Finset.mem_erase.mp u.2).1
      simpa [wt, wt0, c_ext, hne, u.2] using hzero
    refine hp_lin.linearIndepOn_id' ?_
    ext y; simp [S, p_fn]
  obtain ⟨B, hSB, _, _, β, hβ_apply, hβ_rat⟩ := exists_euclidRat_basis_extending hS_rat hS_ind
  have hv_diff : e (v - u₀) = ∑ u ∈ G_er, w u • e (u - u₀) := by
    have h1 : v - u₀ = ∑ u ∈ G_er, w u • (u - u₀) := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul]
      have hw_er : ∑ u ∈ G_er, w u = 1 - w u₀ := by
        have := Finset.add_sum_erase G w hu₀; linarith
      have hc_er : ∑ u ∈ G_er, w u • u = v - w u₀ • u₀ :=
        eq_sub_of_add_eq' ((Finset.add_sum_erase G (fun u ↦ w u • u) hu₀).trans hw_comb)
      rw [hw_er, hc_er, sub_smul, one_smul]; abel
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun u _ ↦ map_smul e _ _
  have hev_rat : e (v - u₀) ∈ euclidRatSubspace n :=
    (LatticeReal.mem_ratSpan_iff_basisCoordCLE b (v - u₀)).mp
      ((LatticeReal.ratSpan L).sub_mem hv_rat (hG_rat hu₀))
  have hw_er_rat : ∀ u ∈ G_er, ∃ q : ℚ, w u = (q : ℝ) := by
    intro u hu
    let b_u : B := ⟨e (u - u₀), hSB ⟨u, hu, rfl⟩⟩
    obtain ⟨q, hq⟩ := hβ_rat b_u (e (v - u₀)) hev_rat
    refine ⟨q, ?_⟩
    rw [hv_diff, map_sum, Finset.sum_eq_single u] at hq
    · rw [map_smul, smul_eq_mul] at hq
      have h1 : β.coord b_u (β b_u) = 1 := by simp
      rw [hβ_apply] at h1
      change β.coord b_u (e (u - u₀)) = 1 at h1
      rwa [h1, mul_one] at hq
    · intro u' hu' hne
      rw [map_smul, smul_eq_mul]
      have hbu_ne : (⟨e (u' - u₀), hSB ⟨u', hu', rfl⟩⟩ : B) ≠ b_u := fun hEq ↦
        hne (sub_left_injective (e.injective (congrArg Subtype.val hEq)))
      have h0 : β.coord b_u (β ⟨e (u' - u₀), hSB ⟨u', hu', rfl⟩⟩) = 0 := by
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [hbu_ne, ↓reduceIte]
      rw [hβ_apply] at h0
      change β.coord b_u (e (u' - u₀)) = 0 at h0
      rw [h0, mul_zero]
    · intro hnot; exact False.elim (hnot hu)
  intro u hu
  by_cases hu0 : u = u₀
  · subst hu0
    choose q_er hq_er using fun x : G_er ↦ hw_er_rat x.1 x.2
    refine ⟨1 - ∑ x : G_er, q_er x, ?_⟩
    have hsum_er : ∑ x ∈ G_er, w x = ∑ x : G_er, (q_er x : ℝ) := by
      rw [Finset.univ_eq_attach, ← Finset.sum_attach G_er]
      exact Finset.sum_congr rfl fun x _ ↦ hq_er x
    have := Finset.add_sum_erase G w hu
    rw [hw_sum, hsum_er] at this
    push_cast; linarith
  · exact hw_er_rat u (Finset.mem_erase.mpr ⟨hu0, hu⟩)

/-! ### 2. Rational Half-Space Cuts and Polytope Half-Space Representations -/

/-- Intersecting the convex hull of a finite rational point set `S ⊆ euclidRatSubspace n` with a
rational closed half-space `{x | f x ≤ c}` yields the convex hull of a finite rational point
set. -/
private lemma exists_finset_euclidRat_inter_halfspace {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _))
    {f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ} (hf : IsEuclidRatFunctional f) (c : ℚ) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _) ∧
      convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin n))) ∩ {x | f x ≤ (c : ℝ)} =
        convexHull ℝ (T : Set (EuclideanSpace ℝ (Fin n))) := by
  classical
  let S_le := S.filter fun s ↦ f s ≤ (c : ℝ)
  let S_lt := S.filter fun s ↦ f s < (c : ℝ)
  let S_eq := S.filter fun s ↦ f s = (c : ℝ)
  let S_gt := S.filter fun s ↦ (c : ℝ) < f s
  let zPt : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ ((f p.2 - (c : ℝ)) / (f p.2 - f p.1)) • p.1 +
      (((c : ℝ) - f p.1) / (f p.2 - f p.1)) • p.2
  let T : Finset (EuclideanSpace ℝ (Fin n)) := S_le ∪ (S_lt ×ˢ S_gt).image zPt
  have hS_part : ∀ {M : Type} [AddCommMonoid M] (g : EuclideanSpace ℝ (Fin n) → M),
      ∑ s ∈ S, g s = (∑ s ∈ S_eq, g s) + (∑ a ∈ S_lt, g a) + ∑ b ∈ S_gt, g b := by
    intro M _ g
    have h1 : ∑ s ∈ S, g s = (∑ s ∈ S_le, g s) + ∑ b ∈ S_gt, g b := by
      dsimp only [S_le, S_gt]
      rw [← Finset.sum_filter_add_sum_filter_not S (fun s ↦ f s ≤ (c : ℝ))]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext s; simp [not_le]
    have h2 : S_le = S_eq ∪ S_lt := by
      ext s; simp only [S_le, S_eq, S_lt, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun ⟨hs, hle⟩ ↦ hle.lt_or_eq.imp_left (fun h ↦ ⟨hs, h⟩) |>.symm.imp_left
          (fun h ↦ ⟨hs, h⟩),
        fun h ↦ h.elim (fun ⟨hs, heq⟩ ↦ ⟨hs, heq.le⟩) (fun ⟨hs, hlt⟩ ↦ ⟨hs, hlt.le⟩)⟩
    have hd : Disjoint S_eq S_lt := Finset.disjoint_left.mpr fun s h1' h2' ↦
      (Finset.mem_filter.mp h2').2.ne (Finset.mem_filter.mp h1').2
    rw [h1, h2, Finset.sum_union hd]
  have hT_rat : (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _) := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx_le | hx_img
    · exact hS (Finset.filter_subset _ S hx_le)
    · obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp hx_img
      obtain ⟨hu_lt, hw_gt⟩ := Finset.mem_product.mp huw
      have hu_rat := hS (Finset.filter_subset _ S hu_lt)
      have hw_rat := hS (Finset.filter_subset _ S hw_gt)
      obtain ⟨qu, hqu⟩ := hf u hu_rat
      obtain ⟨qw, hqw⟩ := hf w hw_rat
      let α : ℚ := (qw - c) / (qw - qu)
      let β : ℚ := (c - qu) / (qw - qu)
      have hz_eq : zPt (u, w) = α • u + β • w := by
        dsimp only [zPt, α, β]
        rw [← algebraMap_smul ℝ α u, ← algebraMap_smul ℝ β w, hqu, hqw]
        change (((qw : ℝ) - (c : ℝ)) / ((qw : ℝ) - (qu : ℝ))) • u +
            (((c : ℝ) - (qu : ℝ)) / ((qw : ℝ) - (qu : ℝ))) • w =
          (((qw - c) / (qw - qu) : ℚ) : ℝ) • u + (((c - qu) / (qw - qu) : ℚ) : ℝ) • w
        push_cast; rfl
      rw [hz_eq]
      exact (euclidRatSubspace n).add_mem ((euclidRatSubspace n).smul_mem α hu_rat)
        ((euclidRatSubspace n).smul_mem β hw_rat)
  refine ⟨T, hT_rat, Set.Subset.antisymm ?_ ?_⟩
  · rintro x ⟨hx_conv, hx_le⟩
    change f x ≤ (c : ℝ) at hx_le
    obtain ⟨w, hw_nn, hw_sum, rfl⟩ := Finset.mem_convexHull'.mp hx_conv
    let P_pos : ℝ := ∑ b ∈ S_gt, w b * (f b - (c : ℝ))
    let P_neg : ℝ := ∑ a ∈ S_lt, w a * ((c : ℝ) - f a)
    have hP_pos_nn : 0 ≤ P_pos := Finset.sum_nonneg fun b hb ↦
      mul_nonneg (hw_nn b (Finset.filter_subset _ S hb))
        (sub_nonneg.mpr (Finset.mem_filter.mp hb).2.le)
    have hP_diff : P_pos - P_neg = f (∑ s ∈ S, w s • s) - (c : ℝ) := by
      have heq0 : ∑ s ∈ S_eq, w s * (f s - (c : ℝ)) = 0 := Finset.sum_eq_zero fun s hs ↦ by
        rw [(Finset.mem_filter.mp hs).2, sub_self, mul_zero]
      have hlt_neg : ∑ a ∈ S_lt, w a * (f a - (c : ℝ)) = -P_neg := by
        dsimp only [P_neg]; rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by ring
      have hlin : f (∑ s ∈ S, w s • s) - (c : ℝ) = ∑ s ∈ S, w s * (f s - (c : ℝ)) := by
        conv_lhs => rw [map_sum, ← mul_one (c : ℝ), ← hw_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul]; ring
      rw [hlin, hS_part fun s ↦ w s * (f s - (c : ℝ)), heq0, hlt_neg]
      dsimp only [P_pos]; ring
    have hP_le : P_pos ≤ P_neg := by linarith
    rcases hP_pos_nn.eq_or_lt with hP0 | hP_pos_gt
    · have hw_gt_zero : ∀ b ∈ S_gt, w b = 0 := fun b hb ↦ by
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun y hy ↦
          mul_nonneg (hw_nn y (Finset.filter_subset _ S hy))
            (sub_nonneg.mpr (Finset.mem_filter.mp hy).2.le)).mp hP0.symm b hb
        rcases mul_eq_zero.mp hterm with hw0 | hsub0
        · exact hw0
        · exfalso; linarith [(Finset.mem_filter.mp hb).2]
      have hnot_le : ∀ s ∈ S, s ∉ S_le → w s = 0 := fun s hs hnot ↦
        hw_gt_zero s (Finset.mem_filter.mpr ⟨hs, not_le.mp fun hle ↦
          hnot (Finset.mem_filter.mpr ⟨hs, hle⟩)⟩)
      have hsum_le : ∑ s ∈ S_le, w s = 1 := by
        rw [Finset.sum_subset (Finset.filter_subset _ S) hnot_le, hw_sum]
      have hcomb_le : ∑ s ∈ S_le, w s • s = ∑ s ∈ S, w s • s :=
        Finset.sum_subset (Finset.filter_subset _ S) fun s hs hnot ↦ by
          rw [hnot_le s hs hnot, zero_smul]
      rw [← hcomb_le]
      have hmem_le : ∑ s ∈ S_le, w s • s ∈ convexHull ℝ (S_le : Set _) :=
        Finset.mem_convexHull'.mpr
          ⟨w, fun s hs ↦ hw_nn s (Finset.filter_subset _ S hs), hsum_le, rfl⟩
      exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left) hmem_le
    · have hP_neg_gt : 0 < P_neg := lt_of_lt_of_le hP_pos_gt hP_le
      let idx := S_eq ⊕ S_lt ⊕ (S_lt ×ˢ S_gt)
      let wt : idx → ℝ := fun
        | Sum.inl s => w s.1
        | Sum.inr (Sum.inl a) => (1 - P_pos / P_neg) * w a.1
        | Sum.inr (Sum.inr p) => w p.1.1 * w p.1.2 * (f p.1.2 - f p.1.1) / P_neg
      let pt : idx → EuclideanSpace ℝ (Fin n) := fun
        | Sum.inl s => s.1
        | Sum.inr (Sum.inl a) => a.1
        | Sum.inr (Sum.inr p) => zPt p.1
      have hpt_mem : ∀ i ∈ (Finset.univ : Finset idx), pt i ∈ convexHull ℝ (T : Set _) := by
        rintro (s | a | p) _
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp s.2).1,
              (Finset.mem_filter.mp s.2).2.le⟩)))
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a.2).1,
              (Finset.mem_filter.mp a.2).2.le⟩)))
        · exact subset_convexHull ℝ _ (Finset.mem_coe.mpr
            (Finset.mem_union_right _ (Finset.mem_image_of_mem zPt p.2)))
      have hwt_nn : ∀ i ∈ (Finset.univ : Finset idx), 0 ≤ wt i := by
        rintro (s | a | ⟨⟨u, b⟩, hub⟩) _
        · exact hw_nn s.1 (Finset.filter_subset _ S s.2)
        · exact mul_nonneg (sub_nonneg.mpr ((div_le_one hP_neg_gt).mpr hP_le))
            (hw_nn a.1 (Finset.filter_subset _ S a.2))
        · obtain ⟨hu_lt, hb_gt⟩ := Finset.mem_product.mp hub
          have hfu : f u < (c : ℝ) := (Finset.mem_filter.mp hu_lt).2
          have hfb : (c : ℝ) < f b := (Finset.mem_filter.mp hb_gt).2
          exact div_nonneg (mul_nonneg (mul_nonneg (hw_nn u (Finset.filter_subset _ S hu_lt))
            (hw_nn b (Finset.filter_subset _ S hb_gt))) (by linarith)) hP_neg_gt.le
      have hprod_wt : ∑ p : S_lt ×ˢ S_gt,
          w p.1.1 * w p.1.2 * (f p.1.2 - f p.1.1) / P_neg =
          (P_pos / P_neg) * (∑ a ∈ S_lt, w a) + ∑ b ∈ S_gt, w b := by
        rw [Finset.univ_eq_attach, Finset.sum_attach (S_lt ×ˢ S_gt)
          (fun p ↦ w p.1 * w p.2 * (f p.2 - f p.1) / P_neg), Finset.sum_product]
        have hinner : ∀ u ∈ S_lt,
            ∑ b ∈ S_gt, w u * w b * (f b - f u) / P_neg =
              (P_pos / P_neg) * w u + (w u * ((c : ℝ) - f u) / P_neg) * ∑ b ∈ S_gt, w b := by
          intro u _
          have hrew : ∑ b ∈ S_gt, w u * w b * (f b - f u) / P_neg =
              (w u / P_neg) * ∑ b ∈ S_gt, w b * (f b - (c : ℝ)) +
              (w u * ((c : ℝ) - f u) / P_neg) * ∑ b ∈ S_gt, w b := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          rw [hrew]; dsimp only [P_pos]; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, ← Finset.sum_div]
        change (P_pos / P_neg) * (∑ a ∈ S_lt, w a) + (P_neg / P_neg) * ∑ b ∈ S_gt, w b = _
        rw [div_self hP_neg_gt.ne', one_mul]
      have hwt_sum : ∑ i : idx, wt i = 1 := by
        simp only [idx, Fintype.sum_sum_type, wt]
        rw [hprod_wt, Finset.univ_eq_attach, Finset.sum_attach S_eq w,
          Finset.univ_eq_attach, ← Finset.mul_sum, Finset.sum_attach S_lt w]
        linarith [hS_part w]
      have hprod_pt : ∑ p : S_lt ×ˢ S_gt, wt (Sum.inr (Sum.inr p)) • zPt p.1 =
          (P_pos / P_neg) • (∑ a ∈ S_lt, w a • a) + ∑ b ∈ S_gt, w b • b := by
        dsimp only [wt]
        rw [Finset.univ_eq_attach, Finset.sum_attach (S_lt ×ˢ S_gt)
          (fun p ↦ (w p.1 * w p.2 * (f p.2 - f p.1) / P_neg) • zPt p), Finset.sum_product]
        have hterm : ∀ u ∈ S_lt, ∀ b ∈ S_gt,
            (w u * w b * (f b - f u) / P_neg) • zPt (u, b) =
              ((w u * w b * (f b - (c : ℝ))) / P_neg) • u +
              ((w u * ((c : ℝ) - f u) * w b) / P_neg) • b := by
          intro u hu b hb
          have hne : f b - f u ≠ 0 := by
            linarith [(Finset.mem_filter.mp hu).2, (Finset.mem_filter.mp hb).2]
          dsimp only [zPt]
          rw [smul_add, smul_smul, smul_smul]
          congr 2 <;> field_simp [hne, hP_neg_gt.ne']
        have hinner : ∀ u ∈ S_lt,
            ∑ b ∈ S_gt, (w u * w b * (f b - f u) / P_neg) • zPt (u, b) =
              ((P_pos / P_neg) * w u) • u +
              (w u * ((c : ℝ) - f u) / P_neg) • ∑ b ∈ S_gt, w b • b := by
          intro u hu
          rw [Finset.sum_congr rfl (fun b hb ↦ hterm u hu b hb), Finset.sum_add_distrib]
          congr 1
          · rw [← Finset.sum_smul]; congr 1
            have : ∑ b ∈ S_gt, w u * w b * (f b - (c : ℝ)) / P_neg =
                (w u / P_neg) * ∑ b ∈ S_gt, w b * (f b - (c : ℝ)) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
            rw [this]; dsimp only [P_pos]; ring
          · rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [smul_smul]; congr 1; ring
        rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ ↦ mul_smul _ _ _
        · rw [← Finset.sum_smul, ← Finset.sum_div]
          change (P_neg / P_neg) • ∑ b ∈ S_gt, w b • b = _
          rw [div_self hP_neg_gt.ne', one_smul]
      have hcomb_eq : ∑ i : idx, wt i • pt i = ∑ s ∈ S, w s • s := by
        simp only [idx, Fintype.sum_sum_type]
        rw [hprod_pt]
        dsimp only [wt, pt]
        rw [Finset.univ_eq_attach, Finset.sum_attach S_eq (fun s ↦ w s • s),
          show ∑ a : S_lt, ((1 - P_pos / P_neg) * w a.1) • a.1 =
              (1 - P_pos / P_neg) • ∑ a ∈ S_lt, w a • a by
            rw [Finset.univ_eq_attach, Finset.smul_sum, ← Finset.sum_attach S_lt]
            exact Finset.sum_congr rfl fun a _ ↦ mul_smul _ _ _]
        rw [hS_part fun s ↦ w s • s, sub_smul, one_smul]; abel
      rw [← hcomb_eq]
      exact (convex_convexHull ℝ (T : Set _)).sum_mem (t := Finset.univ) (w := wt) (z := pt)
        hwt_nn hwt_sum hpt_mem
  · refine convexHull_min (fun x hx ↦ ?_)
      ((convex_convexHull ℝ _).inter (convex_halfSpace_le f.isLinear (c : ℝ)))
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx_le | hx_img
    · exact ⟨subset_convexHull ℝ _ (Finset.filter_subset _ S hx_le),
        (Finset.mem_filter.mp hx_le).2⟩
    · obtain ⟨⟨u, b⟩, hub, rfl⟩ := Finset.mem_image.mp hx_img
      obtain ⟨hu_lt, hb_gt⟩ := Finset.mem_product.mp hub
      have hfu : f u < (c : ℝ) := (Finset.mem_filter.mp hu_lt).2
      have hfb : (c : ℝ) < f b := (Finset.mem_filter.mp hb_gt).2
      have hden : 0 < f b - f u := by linarith
      refine ⟨(convex_convexHull ℝ _)
        (subset_convexHull ℝ _ (Finset.filter_subset _ S hu_lt))
        (subset_convexHull ℝ _ (Finset.filter_subset _ S hb_gt))
        (div_nonneg (by linarith) hden.le) (div_nonneg (by linarith) hden.le)
        (by rw [← add_div, sub_add_sub_cancel, div_self hden.ne']), ?_⟩
      change f (zPt (u, b)) ≤ (c : ℝ)
      dsimp only [zPt]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact (show (f b - (c : ℝ)) / (f b - f u) * f u +
          ((c : ℝ) - f u) / (f b - f u) * f b = (c : ℝ) by field_simp [hden.ne']; ring).le

/-- Iterated rational half-space intersection of `convexHull ℝ S`. -/
private lemma exists_finset_euclidRat_inter_halfspaces {n : ℕ}
    (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hS : (S : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _))
    (L_hs : List ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℚ))
    (hL : ∀ p ∈ L_hs, IsEuclidRatFunctional p.1) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin n)),
      (T : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _) ∧
      (convexHull ℝ (S : Set _) ∩ ⋂ p ∈ L_hs, {x | p.1 x ≤ (p.2 : ℝ)}) =
        convexHull ℝ (T : Set _) := by
  induction L_hs generalizing S with
  | nil => exact ⟨S, hS, by simp⟩
  | cons hd tl ih =>
    obtain ⟨T₁, hT₁_rat, hT₁_eq⟩ := exists_finset_euclidRat_inter_halfspace S hS
      (hL hd List.mem_cons_self) hd.2
    obtain ⟨T₂, hT₂_rat, hT₂_eq⟩ := ih T₁ hT₁_rat fun p hp ↦ hL p (List.mem_cons_of_mem hd hp)
    refine ⟨T₂, hT₂_rat, ?_⟩
    have hi : (⋂ p ∈ hd :: tl, {x : EuclideanSpace ℝ (Fin n) | p.1 x ≤ (p.2 : ℝ)}) =
        {x | hd.1 x ≤ (hd.2 : ℝ)} ∩ ⋂ p ∈ tl, {x | p.1 x ≤ (p.2 : ℝ)} := by ext x; simp
    rw [hi, ← Set.inter_assoc, hT₁_eq, hT₂_eq]

/-- Every nonempty rational polytope `P` (`P.extremePoints ℝ ⊆ euclidRatSubspace n`) has a rational
point in its `intrinsicInterior`. -/
private lemma exists_mem_intrinsicInterior_euclidRat {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : IsPolytope P) (hPne : P.Nonempty)
    (hP_rat : P.extremePoints ℝ ⊆ (euclidRatSubspace n : Set _)) :
    ∃ p ∈ intrinsicInterior ℝ P, p ∈ euclidRatSubspace n := by
  classical
  have hVfin : (P.extremePoints ℝ).Finite := hP.extremePoints_finite
  let V : Set (EuclideanSpace ℝ (Fin n)) := P.extremePoints ℝ
  have hVne : V.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hP_eq := hP.convexHull_extremePoints
    change P = convexHull ℝ V at hP_eq
    rw [hemp, convexHull_empty] at hP_eq
    exact hPne.ne_empty hP_eq
  obtain ⟨B, hBV, hBspan, hBind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin n)) V
  have hBfin : B.Finite := hVfin.subset hBV
  let B_fin : Finset (EuclideanSpace ℝ (Fin n)) := hBfin.toFinset
  have hB_eq : (B_fin : Set (EuclideanSpace ℝ (Fin n))) = B := hBfin.coe_toFinset
  have hBne : B_fin.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hB_empty : B = ∅ := by rw [← hB_eq, hemp, Finset.coe_empty]
    rw [hB_empty] at hBspan
    obtain ⟨v₀, hv₀⟩ := hVne
    have hmem : v₀ ∈ affineSpan ℝ (∅ : Set (EuclideanSpace ℝ (Fin n))) :=
      hBspan ▸ subset_affineSpan ℝ V hv₀
    rw [AffineSubspace.span_empty] at hmem
    exact Set.notMem_empty v₀ hmem
  let pt : EuclideanSpace ℝ (Fin n) := B_fin.centroid ℝ id
  have hpt_int : pt ∈ intrinsicInterior ℝ P := by
    have h1 : pt ∈ intrinsicInterior ℝ (convexHull ℝ B) := by
      let _ : Nonempty B_fin := hBne.to_subtype
      let eqvB : B_fin ≃ B :=
        { toFun := fun x ↦ ⟨x.1, by rw [← hB_eq]; exact x.2⟩
          invFun := fun x ↦ ⟨x.1, by rw [← Finset.mem_coe, hB_eq]; exact x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hBind_fin : AffineIndependent ℝ ((↑) : B_fin → EuclideanSpace ℝ (Fin n)) :=
        hBind.comp_embedding eqvB.toEmbedding
      have hcent := AffineIndependent.centroid_mem_intrinsicInterior_convexHull hBind_fin
      have hrange : Set.range ((↑) : B_fin → EuclideanSpace ℝ (Fin n)) = B := by
        ext x; simp [hB_eq]
      have hcent_eq : (Finset.univ : Finset B_fin).centroid ℝ ((↑) : B_fin → _) = pt := by
        simpa [pt, id] using Finset.centroid_univ ℝ B_fin
      rwa [hrange, hcent_eq] at hcent
    have hsub : convexHull ℝ B ⊆ P := hP.convexHull_extremePoints ▸ convexHull_mono hBV
    have hspan_eq : affineSpan ℝ (convexHull ℝ B) = affineSpan ℝ P := by
      rw [affineSpan_convexHull, hBspan, hP.convexHull_extremePoints, affineSpan_convexHull]
    exact TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub hspan_eq h1
  refine ⟨pt, hpt_int, ?_⟩
  have hsum_w : ∑ _v ∈ B_fin, (B_fin.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hBne.card_pos.ne')]
  have hpt_eq : pt = ((B_fin.card : ℚ)⁻¹ : ℚ) • ∑ v ∈ B_fin, v := by
    dsimp [pt]; rw [Finset.centroid_def]
    change B_fin.affineCombination ℝ id (fun _ ↦ (B_fin.card : ℝ)⁻¹) = _
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum_w, ← algebraMap_smul ℝ]
    simp only [id_eq, Finset.smul_sum, map_inv₀, map_natCast]
  rw [hpt_eq]
  exact (euclidRatSubspace n).smul_mem _ <| (euclidRatSubspace n).sum_mem fun v hv ↦
    hP_rat (hBV (by rw [← hB_eq]; exact hv))

/-- Every nonempty rational polytope `convexHull ℝ F` (`F ⊆ euclidRatSubspace n`) is a finite
intersection of rational closed half-spaces in `EuclideanSpace ℝ (Fin n)`. -/
private lemma exists_euclidRat_halfspaces_convexHull {n : ℕ}
    (F : Finset (EuclideanSpace ℝ (Fin n))) (hFne : F.Nonempty)
    (hF_rat : (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ (euclidRatSubspace n : Set _)) :
    ∃ L_hs : List ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℚ),
      (∀ p ∈ L_hs, IsEuclidRatFunctional p.1) ∧
      convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n))) =
        ⋂ p ∈ L_hs, {x | p.1 x ≤ (p.2 : ℝ)} := by
  classical
  let P : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ (F : Set _)
  have hP_poly : IsPolytope P := ⟨F, rfl⟩
  have hP_ne : P.Nonempty := let ⟨y, hy⟩ := hFne; ⟨y, subset_convexHull ℝ _ hy⟩
  have hP_rat : P.extremePoints ℝ ⊆ (euclidRatSubspace n : Set _) :=
    extremePoints_convexHull_subset.trans hF_rat
  obtain ⟨x₀, hx₀_int, hx₀_rat⟩ := exists_mem_intrinsicInterior_euclidRat hP_poly hP_ne hP_rat
  have hx₀_P : x₀ ∈ P := intrinsicInterior_subset hx₀_int
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := (affineSpan ℝ P).direction
  have hW_aff : ∀ z : EuclideanSpace ℝ (Fin n), z ∈ affineSpan ℝ P ↔ z - x₀ ∈ W := fun z ↦ by
    refine ⟨fun hz ↦ AffineSubspace.vsub_mem_direction hz (subset_affineSpan ℝ P hx₀_P),
      fun hsub ↦ ?_⟩
    simpa [vsub_vadd] using
      AffineSubspace.vadd_mem_of_mem_direction hsub (subset_affineSpan ℝ P hx₀_P)
  let S_dir : Set (EuclideanSpace ℝ (Fin n)) := (fun y ↦ y - x₀) '' (F : Set _)
  have hS_dir_rat : S_dir ⊆ (euclidRatSubspace n : Set _) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (euclidRatSubspace n).sub_mem (hF_rat hy) hx₀_rat
  have hW_eq_span : W = Submodule.span ℝ S_dir := by
    have hP_span : affineSpan ℝ P = affineSpan ℝ (F : Set _) := affineSpan_convexHull _
    refine le_antisymm ?_ ?_
    · change (affineSpan ℝ P).direction ≤ _
      rw [hP_span, direction_affineSpan, vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      have ha' : a - x₀ ∈ Submodule.span ℝ S_dir := Submodule.subset_span ⟨a, ha, rfl⟩
      have hb' : b - x₀ ∈ Submodule.span ℝ S_dir := Submodule.subset_span ⟨b, hb, rfl⟩
      simpa [sub_sub_sub_cancel_right] using Submodule.sub_mem _ ha' hb'
    · rw [Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      change y - x₀ ∈ W
      rw [← hW_aff, hP_span]
      exact subset_affineSpan ℝ (F : Set (EuclideanSpace ℝ (Fin n))) hy
  obtain ⟨B₁, hB₁_sub, hB₁_span, hB₁_ind⟩ := exists_linearIndependent ℝ S_dir
  have hB₁_W : Submodule.span ℝ B₁ = W := hB₁_span.trans hW_eq_span.symm
  obtain ⟨B, hB₁B, _, _, β, hβ_apply, hβ_rat⟩ :=
    exists_euclidRat_basis_extending (hB₁_sub.trans hS_dir_rat) hB₁_ind
  let B_out : Finset B := Finset.univ.filter fun b : B ↦ b.1 ∉ B₁
  choose q_out hq_out using fun b : B_out ↦ hβ_rat b.1 x₀ hx₀_rat
  let L_aff : List ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℚ) :=
    B_out.attach.toList.flatMap fun b ↦
      [(β.coord b.1, q_out b), (-β.coord b.1, -q_out b)]
  have hL_aff_rat : ∀ p ∈ L_aff, IsEuclidRatFunctional p.1 := by
    intro p hp
    simp only [L_aff, List.mem_flatMap, Finset.mem_toList, Finset.mem_attach, true_and,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨b, rfl | rfl⟩
    · exact hβ_rat b.1
    · exact isEuclidRatFunctional_neg (hβ_rat b.1)
  have hL_aff_cut : (⋂ p ∈ L_aff, {z : EuclideanSpace ℝ (Fin n) | p.1 z ≤ (p.2 : ℝ)}) =
      (affineSpan ℝ P : Set _) := by
    ext z
    simp only [L_aff, List.mem_flatMap, Finset.mem_toList, Finset.mem_attach, true_and,
      List.mem_cons, List.not_mem_nil, or_false, Set.mem_iInter, Set.mem_ofPred_eq,
      forall_exists_index]
    rw [SetLike.mem_coe, hW_aff]
    constructor
    · intro hz
      have hzero : ∀ b : B, b.1 ∉ B₁ → β.coord b (z - x₀) = 0 := by
        intro b hb_not
        let b' : B_out := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb_not⟩⟩
        have hle := hz (β.coord b, q_out b') b' (Or.inl rfl)
        have hge := hz (-β.coord b, -q_out b') b' (Or.inr rfl)
        simp only [LinearMap.neg_apply, Rat.cast_neg] at hge
        rw [map_sub, hq_out b']; linarith
      have hrepr : z - x₀ = ∑ b : B, β.coord b (z - x₀) • b.1 := by
        conv_lhs => rw [← β.sum_repr (z - x₀)]
        exact Finset.sum_congr rfl fun b _ ↦ by rw [hβ_apply]; rfl
      rw [hrepr, ← hB₁_W]
      refine Submodule.sum_mem _ fun b _ ↦ ?_
      by_cases hb : b.1 ∈ B₁
      · exact Submodule.smul_mem _ _ (Submodule.subset_span hb)
      · rw [hzero b hb, zero_smul]; exact Submodule.zero_mem _
    · intro hzW p b hp
      have hcoord_W : ∀ w ∈ W, β.coord b.1 w = 0 := by
        rw [← hB₁_W]
        intro w hw
        refine Submodule.span_induction (fun u hu ↦ ?_) (map_zero _)
          (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
          (fun c _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) hw
        have hne : (⟨u, hB₁B hu⟩ : B) ≠ b.1 := fun hEq ↦
          (Finset.mem_filter.mp b.2).2 (hEq ▸ hu)
        have h1 : β.coord b.1 (β ⟨u, hB₁B hu⟩) = 0 := by
          rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
          simp only [hne, ↓reduceIte]
        rwa [hβ_apply] at h1
      have heq : β.coord b.1 z = (q_out b : ℝ) :=
        (sub_eq_zero.mp (by rw [← map_sub]; exact hcoord_W (z - x₀) hzW)).trans (hq_out b)
      rcases hp with rfl | rfl
      · exact heq.le
      · simp [heq]
  let Q₀ : Set W := {w : W | x₀ + (w : EuclideanSpace ℝ (Fin n)) ∈ P}
  let shift : {y // y ∈ F} → W := fun y ↦
    ⟨y.1 - x₀, (hW_aff y.1).mp (subset_affineSpan ℝ P
      (subset_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n))) (Finset.mem_coe.mpr y.2)))⟩
  have hshift_inj : Function.Injective shift := fun y₁ y₂ h ↦
    Subtype.ext (sub_left_injective (congrArg Subtype.val h))
  let F_W : Finset W := F.attach.image shift
  have hQ₀_eq : convexHull ℝ (F_W : Set W) = Q₀ := by
    ext w
    rw [Finset.mem_convexHull']
    constructor
    · rintro ⟨c, hc_nn, hc_sum, rfl⟩
      change x₀ + (∑ u ∈ F_W, c u • u).1 ∈ convexHull ℝ (F : Set _)
      have hx₀_sum : x₀ + (∑ u ∈ F_W, c u • u).1 = ∑ u ∈ F_W, c u • (x₀ + u.1) := by
        rw [Submodule.coe_sum]; simp_rw [smul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_smul, hc_sum, one_smul]; rfl
      rw [hx₀_sum]
      refine (convex_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n)))).sum_mem
        hc_nn hc_sum fun u hu ↦ ?_
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
      simpa [shift] using
        subset_convexHull ℝ (F : Set (EuclideanSpace ℝ (Fin n))) (Finset.mem_coe.mpr y.2)
    · intro hwP
      obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := Finset.mem_convexHull'.mp hwP
      let cW : W → ℝ := fun u ↦
        if h : ∃ y : {y // y ∈ F}, shift y = u then c h.choose.1 else 0
      have hcW_shift : ∀ y : {y // y ∈ F}, cW (shift y) = c y.1 := fun y ↦ by
        have hex : ∃ y' : {y // y ∈ F}, shift y' = shift y := ⟨y, rfl⟩
        simp only [cW, hex, ↓reduceDIte]
        exact congrArg (fun z : {y // y ∈ F} ↦ c z.1) (hshift_inj hex.choose_spec)
      refine ⟨cW, fun u hu ↦ ?_, ?_, ?_⟩
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hu
        rw [hcW_shift y]; exact hc_nn y.1 y.2
      · rw [Finset.sum_image (fun y₁ _ y₂ _ h ↦ hshift_inj h)]
        simp_rw [hcW_shift]
        rw [Finset.sum_attach F, hc_sum]
      · apply Subtype.ext
        rw [Submodule.coe_sum, Finset.sum_image (fun y₁ _ y₂ _ h ↦ hshift_inj h)]
        have h1 : ∑ y ∈ F.attach, (cW (shift y) • shift y).1 = ∑ y ∈ F, c y • (y - x₀) := by
          rw [← Finset.sum_attach F (fun y ↦ c y • (y - x₀))]
          exact Finset.sum_congr rfl fun y _ ↦ by simp [hcW_shift y, shift]
        rw [h1]; simp_rw [smul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hc_sum, one_smul, hc_eq]; abel
  have hQ₀_poly : IsPolytope Q₀ := ⟨F_W, hQ₀_eq⟩
  have h0_Q₀ : (0 : W) ∈ interior Q₀ :=
    mem_interior_iff_mem_nhds.mpr (TauCeti.setOf_add_mem_mem_nhds_of_mem_intrinsicInterior hx₀_int)
  have _ : IsModuleTopology ℝ W := isModuleTopologyOfFiniteDimensional
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ W) with hfin0 | hfin_pos
  · refine ⟨L_aff, hL_aff_rat, Set.Subset.antisymm ?_ ?_⟩
    · rw [hL_aff_cut]; exact subset_affineSpan ℝ P
    · rw [hL_aff_cut]
      intro z hz
      have _ : Subsingleton W := Module.finrank_zero_iff.mp hfin0
      have hw0 : (⟨z - x₀, (hW_aff z).mp hz⟩ : W) = 0 := Subsingleton.elim _ _
      exact (sub_eq_zero.mp (congrArg Subtype.val hw0)) ▸ hx₀_P
  · let Fac_fin := (finite_facets_of_isModuleTopology hQ₀_poly).toFinset
    have hex_fac : ∀ τ : Fac_fin,
        ∃ (ψ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (c : ℚ),
          IsEuclidRatFunctional ψ ∧
          (∀ w : W, ψ w.1 = facetFunctional Q₀ hQ₀_poly h0_Q₀ τ.1
            ((finite_facets_of_isModuleTopology hQ₀_poly).mem_toFinset.mp τ.2) w) ∧
          (c : ℝ) = 1 + ψ x₀ := by
      intro τ
      have hτ : IsFacet Q₀ τ.1 :=
        (finite_facets_of_isModuleTopology hQ₀_poly).mem_toFinset.mp τ.2
      let φ_τ := facetFunctional Q₀ hQ₀_poly h0_Q₀ τ.1 hτ
      have hτ_poly : IsPolytope τ.1 := hQ₀_poly.of_isFace hτ.isFace
      let S_τ : Set (EuclideanSpace ℝ (Fin n)) := Subtype.val '' (τ.1.extremePoints ℝ)
      have hS_τ_rat : S_τ ⊆ (euclidRatSubspace n : Set _) := by
        rintro _ ⟨w, hw, rfl⟩
        have hw_Q₀ : w ∈ Q₀.extremePoints ℝ := by
          rw [hτ.isFace.extremePoints_eq] at hw; exact hw.1
        rw [← hQ₀_eq] at hw_Q₀
        obtain ⟨y, _, hyw⟩ := Finset.mem_image.mp (extremePoints_convexHull_subset hw_Q₀)
        rw [← hyw]; exact (euclidRatSubspace n).sub_mem (hF_rat y.2) hx₀_rat
      have hspan_τ_W : Submodule.span ℝ (τ.1.extremePoints ℝ) = ⊤ := by
        rw [eq_top_iff]; intro w _
        obtain ⟨w₀, hw₀⟩ := hτ.nonempty
        have hw₀_1 : φ_τ w₀ = 1 := facetFunctional_apply_of_mem hQ₀_poly h0_Q₀ hτ hw₀
        let w' : W := w - (φ_τ w - 1) • w₀
        have hw'_aff : w' ∈ affineSpan ℝ τ.1 := by
          change w' ∈ (affineSpan ℝ τ.1 : Set W)
          rw [affineSpan_eq_of_facetFunctional hQ₀_poly h0_Q₀ hτ, Set.mem_ofPred_eq]
          change φ_τ (w - (φ_τ w - 1) • w₀) = 1
          rw [map_sub, map_smul, hw₀_1, smul_eq_mul, mul_one]; ring
        have hτ_eq : τ.1 = convexHull ℝ (τ.1.extremePoints ℝ) :=
          hτ_poly.convexHull_extremePoints
        have haff_le :
            affineSpan ℝ τ.1 ≤ (Submodule.span ℝ (τ.1.extremePoints ℝ)).toAffineSubspace := by
          conv_lhs => rw [hτ_eq]
          rw [affineSpan_convexHull, affineSpan_le]
          exact Submodule.subset_span
        have h_add := Submodule.add_mem _ (haff_le hw'_aff)
          (Submodule.smul_mem _ (φ_τ w - 1) (haff_le (subset_affineSpan ℝ τ.1 hw₀)))
        simpa [w'] using h_add
      have hS_τ_span : Submodule.span ℝ S_τ = W := by
        have hmap := Submodule.map_span W.subtype (τ.1.extremePoints ℝ)
        rw [hspan_τ_W, Submodule.map_top, Submodule.range_subtype] at hmap
        exact hmap.symm
      obtain ⟨B_τ, hB_τ_sub, hB_τ_span, hB_τ_ind⟩ := exists_linearIndependent ℝ S_τ
      have hB_τ_W : Submodule.span ℝ B_τ = W := hB_τ_span.trans hS_τ_span
      obtain ⟨B', hB_τB', _, _, β_τ, hβ_τ_apply, hβ_τ_rat⟩ :=
        exists_euclidRat_basis_extending (hB_τ_sub.trans hS_τ_rat) hB_τ_ind
      let B_in : Finset B' := Finset.univ.filter fun b : B' ↦ b.1 ∈ B_τ
      let ψ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := ∑ b ∈ B_in, β_τ.coord b
      have hψ_rat : IsEuclidRatFunctional ψ :=
        isEuclidRatFunctional_sum B_in _ fun b _ ↦ hβ_τ_rat b
      obtain ⟨q_x₀, hq_x₀⟩ := hψ_rat x₀ hx₀_rat
      refine ⟨ψ, 1 + q_x₀, hψ_rat, fun w ↦ ?_, by simp [hq_x₀]⟩
      let K_eq : Submodule ℝ W := LinearMap.ker (ψ.comp W.subtype - φ_τ)
      have hmap_le : W ≤ Submodule.map W.subtype K_eq := by
        conv_lhs => rw [← hB_τ_W]
        rw [Submodule.span_le]
        intro y hy
        obtain ⟨w_y, hw_y, rfl⟩ := hB_τ_sub hy
        refine ⟨w_y, LinearMap.mem_ker.mpr ?_, rfl⟩
        rw [LinearMap.sub_apply, LinearMap.comp_apply, W.coe_subtype, sub_eq_zero,
          facetFunctional_apply_of_mem hQ₀_poly h0_Q₀ hτ (extremePoints_subset hw_y)]
        dsimp only [ψ]
        rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨w_y.1, hB_τB' hy⟩]
        · have h1 : β_τ.coord ⟨w_y.1, hB_τB' hy⟩ (β_τ ⟨w_y.1, hB_τB' hy⟩) = 1 := by simp
          rwa [hβ_τ_apply] at h1
        · intro b _ hne
          have h1 : β_τ.coord b (β_τ ⟨w_y.1, hB_τB' hy⟩) = 0 := by
            rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
            simp only [hne.symm, ↓reduceIte]
          rwa [hβ_τ_apply] at h1
        · intro hnot
          exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩))
      obtain ⟨vW, hvW_ker, hvW_eq⟩ := hmap_le w.2
      have hvW_w : vW = w := Subtype.ext hvW_eq
      rw [← hvW_w]
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hvW_ker)
    choose ψ_fac c_fac hψ_fac_rat hψ_fac_eq hc_fac_eq using hex_fac
    let L_fac : List ((EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) × ℚ) :=
      Fac_fin.attach.toList.map fun τ ↦ (ψ_fac τ, c_fac τ)
    refine ⟨L_aff ++ L_fac, ?_, Set.Subset.antisymm ?_ ?_⟩
    · intro p hp
      rcases List.mem_append.mp hp with hp_aff | hp_fac
      · exact hL_aff_rat p hp_aff
      · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hp_fac
        exact hψ_fac_rat τ
    · intro z hzP
      have hz_aff : z ∈ (affineSpan ℝ P : Set _) := subset_affineSpan ℝ P hzP
      rw [← hL_aff_cut] at hz_aff
      have hw_Q₀ : (⟨z - x₀, (hW_aff z).mp (subset_affineSpan ℝ P hzP)⟩ : W) ∈ Q₀ := by
        change x₀ + (z - x₀) ∈ P; simpa using hzP
      refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
      rcases List.mem_append.mp hp with hp_aff | hp_fac
      · exact Set.mem_iInter₂.mp hz_aff p hp_aff
      · obtain ⟨τ, _, rfl⟩ := List.mem_map.mp hp_fac
        have hτ : IsFacet Q₀ τ.1 :=
          (finite_facets_of_isModuleTopology hQ₀_poly).mem_toFinset.mp τ.2
        have hle1 : facetFunctional Q₀ hQ₀_poly h0_Q₀ τ.1 hτ
            ⟨z - x₀, (hW_aff z).mp (subset_affineSpan ℝ P hzP)⟩ ≤ 1 :=
          subset_le_one_of_facetFunctional hQ₀_poly h0_Q₀ hτ hw_Q₀
        have hval := hψ_fac_eq τ ⟨z - x₀, (hW_aff z).mp (subset_affineSpan ℝ P hzP)⟩
        change ψ_fac τ z ≤ (c_fac τ : ℝ)
        rw [hc_fac_eq τ]
        change ψ_fac τ (z - x₀) = _ at hval
        rw [map_sub] at hval
        linarith
    · intro z hz
      have hz_aff_cut : z ∈ ⋂ p ∈ L_aff, {x | p.1 x ≤ (p.2 : ℝ)} :=
        Set.mem_iInter₂.mpr fun p hp ↦ Set.mem_iInter₂.mp hz p (List.mem_append_left _ hp)
      rw [hL_aff_cut] at hz_aff_cut
      let w : W := ⟨z - x₀, (hW_aff z).mp hz_aff_cut⟩
      obtain ⟨τ₀, hτ₀, hw_cone⟩ := exists_isFacet_mem_coneOver hQ₀_poly h0_Q₀ hfin_pos w
      obtain ⟨t, ht_nn, u, hu_τ₀, hwt⟩ :=
        (mem_coneOver_iff hτ₀.nonempty (hτ₀.isFace.convex hQ₀_poly.convex)).mp hw_cone
      let τ : Fac_fin := ⟨τ₀, (finite_facets_of_isModuleTopology hQ₀_poly).mem_toFinset.mpr hτ₀⟩
      have hz_τ : ψ_fac τ z ≤ (c_fac τ : ℝ) := Set.mem_iInter₂.mp hz (ψ_fac τ, c_fac τ)
        (List.mem_append_right _
          (List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_attach _ τ))))
      have ht_le : t ≤ 1 := by
        have h1 : facetFunctional Q₀ hQ₀_poly h0_Q₀ τ₀ hτ₀ w = t := by
          rw [hwt, map_smul, smul_eq_mul,
            facetFunctional_apply_of_mem hQ₀_poly h0_Q₀ hτ₀ hu_τ₀, mul_one]
        have hval := hψ_fac_eq τ w
        change ψ_fac τ (z - x₀) = facetFunctional Q₀ hQ₀_poly h0_Q₀ τ₀ hτ₀ w at hval
        rw [map_sub, h1] at hval; rw [hc_fac_eq τ] at hz_τ; linarith
      have hw_Q₀ : w ∈ Q₀ := by
        have h0_mem : (0 : W) ∈ Q₀ := interior_subset h0_Q₀
        have hu_mem : u ∈ Q₀ := hτ₀.isFace.subset hu_τ₀
        simpa [hwt] using hQ₀_poly.convex hu_mem h0_mem ht_nn (sub_nonneg.mpr ht_le) (by ring)
      change x₀ + (z - x₀) ∈ P at hw_Q₀
      simpa using hw_Q₀

/-- If a polytope `Δ` in `EuclideanSpace ℝ (Fin n)` lies on one closed side (`f ≤ c` or `f ≥ c`) of
a linear functional `f`, then `Δ ∩ {x | f x ≤ c}` is a face of `Δ`. -/
private lemma isFace_inter_halfspace_of_side {n : ℕ} {Δ : Set (EuclideanSpace ℝ (Fin n))}
    (hΔ : IsPolytope Δ) (f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (c : ℝ)
    (hside : (∀ x ∈ Δ, f x ≤ c) ∨ (∀ x ∈ Δ, c ≤ f x)) :
    IsFace Δ (Δ ∩ {x | f x ≤ c}) := by
  rcases hside with hle | hge
  · rw [Set.inter_eq_left.mpr fun x hx ↦ hle x hx]; exact isFace_self Δ
  · rw [hΔ.isFace_iff_convex_and_isExtreme]
    refine ⟨hΔ.convex.inter (convex_halfSpace_le f.isLinear c),
      ⟨Set.inter_subset_left, fun x₁ hx₁ x₂ hx₂ y hy hseg ↦ ?_⟩⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hfy : f (a • x₁ + b • x₂) ≤ c := hy.2
    have hfx₂ : c ≤ f x₂ := hge x₂ hx₂
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hfy
    refine ⟨hx₁, ?_⟩
    change f x₁ ≤ c
    by_contra hgt
    push Not at hgt
    have hax : a * c < a * f x₁ := mul_lt_mul_of_pos_left hgt ha
    have hby : b * c ≤ b * f x₂ := mul_le_mul_of_nonneg_left hfx₂ hb.le
    have hsum_gt : c < a * f x₁ + b * f x₂ := by
      calc c = (a + b) * c := by rw [hab, one_mul]
        _ = a * c + b * c := by ring
        _ < a * f x₁ + b * f x₂ := add_lt_add_of_lt_of_le hax hby
    linarith

end RationalSubdivisionHelpers

/-! ### 3. Existence of Rational Cycle-Adapted Facet Triangulations (`\label{lem:tri}`) -/

namespace WeightedDirectedGraph

section CycleAdaptedTriangulation

variable {V E L : Type*} [AddCommGroup L] [AddAction L V] [AddAction L E]
  (G : WeightedDirectedGraph V E) {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- **Lemma 4.1 (`\label{lem:tri}`)** — Every facet $\sigma \in \mathrm{Facet}(P_\Gamma)$ of the
growth polytope of a strongly connected periodic graph admits a polytope triangulation $T_\sigma$
satisfying $(\diamondsuit)_1$ (`IsRationalTriangulation`) and $(\diamondsuit)_2$
(`IsCycleAdaptedTriangulation`). -/
theorem exists_rational_cycleAdapted_triangulation (hG : G.IsStronglyConnected) [Nonempty V]
    {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ) :
    ∃ T : Set (Set (LatticeReal L)),
      IsRationalTriangulation L σ T ∧ G.IsCycleAdaptedTriangulation L σ T := by
  classical
  have _ : Module.Free ℤ L := hG_per.free_lattice
  have _ : Module.Finite ℤ L := hG_per.finite_lattice
  let b₀ := Module.Free.chooseBasis ℤ L
  let _ : Fintype (Module.Free.ChooseBasisIndex ℤ L) :=
    Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = n := by
    rw [← Module.finrank_eq_card_basis b₀, hG_per.finrank_lattice]
  let b : Module.Basis (Fin n) ℤ L := b₀.reindex (Fintype.equivFinOfCardEq hcard)
  let e : LatticeReal L ≃L[ℝ] EuclideanSpace ℝ (Fin n) := LatticeReal.basisCoordCLE b
  let E_n := EuclideanSpace ℝ (Fin n)
  let σ' : Set E_n := (e : _ → _) '' σ
  have hσ_poly : IsPolytope σ := (G.isPolytope_growthPolytope (L := L)).of_isFace hσ.isFace
  have hσ'_poly : IsPolytope σ' := hσ_poly.image_linearMap e.toLinearMap
  have hσ_ext_rat : σ.extremePoints ℝ ⊆ (LatticeReal.ratSpan L : Set (LatticeReal L)) := by
    intro v hv
    rw [hσ.isFace.extremePoints_eq] at hv
    obtain ⟨q, rfl⟩ := G.extremePoints_growthPolytope_subset_range_cycleNormMap hG hv.1
    exact G.cycleNormMap_mem_ratSpan q
  have hσ'_ext_rat : σ'.extremePoints ℝ ⊆ (euclidRatSubspace n : Set E_n) := by
    rw [← continuousLinearEquiv_image_extremePoints e σ]
    rintro _ ⟨v, hv, rfl⟩
    exact (LatticeReal.mem_ratSpan_iff_basisCoordCLE b v).mp (hσ_ext_rat hv)
  let U_fin : Finset E_n :=
    ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).toFinset.image e
  have hU_rat : (U_fin : Set E_n) ⊆ (euclidRatSubspace n : Set E_n) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨⟨q, rfl⟩, _⟩ :=
      ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).mem_toFinset.mp hz
    exact (LatticeReal.mem_ratSpan_iff_basisCoordCLE b _).mp (G.cycleNormMap_mem_ratSpan q)
  let P_subs : Finset (Finset E_n) := U_fin.powerset.filter Finset.Nonempty
  choose L_sub hL_sub_rat hL_sub_eq using fun F' : P_subs ↦
    exists_euclidRat_halfspaces_convexHull F'.1 (Finset.mem_filter.mp F'.2).2
      ((Finset.coe_subset.mpr (Finset.mem_powerset.mp (Finset.mem_filter.mp F'.2).1)).trans hU_rat)
  let L_all : List ((E_n →ₗ[ℝ] ℝ) × ℚ) := P_subs.attach.toList.flatMap L_sub
  let L_sym : List ((E_n →ₗ[ℝ] ℝ) × ℚ) := L_all ++ L_all.map fun p ↦ (-p.1, -p.2)
  have hL_sym_rat : ∀ q ∈ L_sym, IsEuclidRatFunctional q.1 := by
    intro q hq
    rcases List.mem_append.mp hq with hq_all | hq_neg
    · obtain ⟨F', _, hqF'⟩ := List.mem_flatMap.mp hq_all
      exact hL_sub_rat F' q hqF'
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq_neg
      obtain ⟨F', _, hpF'⟩ := List.mem_flatMap.mp hp
      exact isEuclidRatFunctional_neg (hL_sub_rat F' p hpF')
  have hL_sym_neg : ∀ q ∈ L_sym, (-q.1, -q.2) ∈ L_sym := by
    intro q hq
    rcases List.mem_append.mp hq with hq_all | hq_neg
    · exact List.mem_append_right _ (List.mem_map_of_mem hq_all)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq_neg
      have hp_sym : p ∈ L_sym := List.mem_append_left _ hp
      simpa only [neg_neg] using hp_sym
  let activeHs (x : E_n) : List ((E_n →ₗ[ℝ] ℝ) × ℚ) :=
    L_sym.filter fun q ↦ decide (q.1 x ≤ (q.2 : ℝ))
  let cell (x : E_n) : Set E_n :=
    minimalFace σ' x ∩ ⋂ q ∈ activeHs x, {z : E_n | q.1 z ≤ (q.2 : ℝ)}
  have hcell_sub_σ' : ∀ x ∈ σ', cell x ⊆ σ' := fun x hx ↦
    Set.inter_subset_left.trans (minimalFace_subset_self hx)
  have hcell_poly_rat : ∀ x ∈ σ', IsPolytope (cell x) ∧
      (cell x).extremePoints ℝ ⊆ (euclidRatSubspace n : Set E_n) := by
    intro x hx
    have hFx_face : IsFace σ' (minimalFace σ' x) := isFace_minimalFace hσ'_poly hx
    have hFx_poly : IsPolytope (minimalFace σ' x) := hσ'_poly.of_isFace hFx_face
    let S_x : Finset E_n := hFx_poly.extremePoints_finite.toFinset
    have hS_x_eq : convexHull ℝ (S_x : Set E_n) = minimalFace σ' x := by
      rw [Set.Finite.coe_toFinset]; exact hFx_poly.convexHull_extremePoints.symm
    have hS_x_rat : (S_x : Set E_n) ⊆ (euclidRatSubspace n : Set E_n) := by
      rw [Set.Finite.coe_toFinset, hFx_face.extremePoints_eq]
      exact Set.inter_subset_left.trans hσ'_ext_rat
    obtain ⟨T_x, hT_x_rat, hT_x_eq⟩ := exists_finset_euclidRat_inter_halfspaces S_x hS_x_rat
      (activeHs x) fun q hq ↦ hL_sym_rat q (List.mem_filter.mp hq).1
    rw [hS_x_eq] at hT_x_eq
    have hcell_eq : cell x = convexHull ℝ (T_x : Set E_n) := hT_x_eq
    exact ⟨⟨T_x, hcell_eq.symm⟩, hcell_eq ▸ extremePoints_convexHull_subset.trans hT_x_rat⟩
  have hmem_int_cell : ∀ x ∈ σ', x ∈ intrinsicInterior ℝ (cell x) := by
    intro x hx
    have hx_min : x ∈ intrinsicInterior ℝ (minimalFace σ' x) :=
      mem_intrinsicInterior_minimalFace hσ'_poly hx
    have hx_cell : x ∈ cell x := ⟨mem_minimalFace σ' x,
      Set.mem_iInter₂.mpr fun q hq ↦ of_decide_eq_true (List.mem_filter.mp hq).2⟩
    let S_lt : Set ((E_n →ₗ[ℝ] ℝ) × ℚ) :=
      {q | q ∈ L_sym.filter (fun q ↦ decide (q.1 x < (q.2 : ℝ)))}
    let U_lt : Set E_n := ⋂ q ∈ S_lt, {z : E_n | q.1 z < (q.2 : ℝ)}
    have hU_open : IsOpen U_lt :=
      (List.finite_toSet _).isOpen_biInter fun q _ ↦
        isOpen_lt q.1.continuous_of_finiteDimensional continuous_const
    have hx_U : x ∈ U_lt := Set.mem_iInter₂.mpr fun q hq ↦
      of_decide_eq_true (List.mem_filter.mp hq).2
    have hev_min := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hx_min).2
    refine TauCeti.mem_intrinsicInterior_iff_eventually.mpr ⟨subset_affineSpan ℝ _ hx_cell, ?_⟩
    filter_upwards [hev_min, hU_open.mem_nhds hx_U] with y hy_min hy_lt hy_aff
    refine ⟨hy_min (affineSpan_mono ℝ Set.inter_subset_left hy_aff),
      Set.mem_iInter₂.mpr fun q hq ↦ ?_⟩
    obtain ⟨hq_sym, hq_dec⟩ := List.mem_filter.mp hq
    rcases (of_decide_eq_true hq_dec).lt_or_eq with hlt | heq
    · have hy_q : q.1 y < (q.2 : ℝ) :=
        Set.mem_iInter₂.mp hy_lt q (List.mem_filter.mpr ⟨hq_sym, decide_eq_true hlt⟩)
      exact hy_q.le
    · have hneg_act : (-q.1, -q.2) ∈ activeHs x :=
        List.mem_filter.mpr ⟨hL_sym_neg q hq_sym,
          decide_eq_true (by simp [heq])⟩
      have hvspan_le : (affineSpan ℝ (cell x)).direction ≤ LinearMap.ker q.1 := by
        rw [direction_affineSpan, vectorSpan_def, Submodule.span_le]
        rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
        have h1 : q.1 w₁ ≤ (q.2 : ℝ) := Set.mem_iInter₂.mp hw₁.2 q hq
        have h1' : (-q.1) w₁ ≤ ((-q.2 : ℚ) : ℝ) := Set.mem_iInter₂.mp hw₁.2 _ hneg_act
        have h2 : q.1 w₂ ≤ (q.2 : ℝ) := Set.mem_iInter₂.mp hw₂.2 q hq
        have h2' : (-q.1) w₂ ≤ ((-q.2 : ℚ) : ℝ) := Set.mem_iInter₂.mp hw₂.2 _ hneg_act
        simp only [LinearMap.neg_apply, Rat.cast_neg] at h1' h2'
        change q.1 (w₁ - w₂) = 0
        rw [map_sub]; linarith
      have hker : q.1 (y - x) = 0 := hvspan_le
        (AffineSubspace.vsub_mem_direction hy_aff (subset_affineSpan ℝ _ hx_cell))
      rw [map_sub] at hker
      change q.1 y ≤ (q.2 : ℝ); linarith
  have hcell_mono : ∀ {x y : E_n}, x ∈ σ' → y ∈ cell x → cell y ⊆ cell x := by
    intro x y hx hy z hz
    refine ⟨minimalFace_subset (isFace_minimalFace hσ'_poly hx) hy.1 hz.1,
      Set.mem_iInter₂.mpr fun q hq ↦ ?_⟩
    have hy_le : q.1 y ≤ (q.2 : ℝ) := Set.mem_iInter₂.mp hy.2 q hq
    exact Set.mem_iInter₂.mp hz.2 q
      (List.mem_filter.mpr ⟨(List.mem_filter.mp hq).1, decide_eq_true hy_le⟩)
  have hcell_eq_of_int : ∀ {x z : E_n}, x ∈ σ' → z ∈ intrinsicInterior ℝ (cell x) →
      cell z = cell x := by
    intro x z hx hz_int
    have hz_cell : z ∈ cell x := intrinsicInterior_subset hz_int
    have hz_σ' : z ∈ σ' := hcell_sub_σ' x hx hz_cell
    refine Set.Subset.antisymm (hcell_mono hx hz_cell) fun w hw ↦ ⟨?_, ?_⟩
    · have hFz : IsFace σ' (minimalFace σ' z) := isFace_minimalFace hσ'_poly hz_σ'
      have hdir : z - w ∈ (affineSpan ℝ (cell x)).direction := by
        rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hz_cell hw
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz_int hdir).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
      have hε_gt : 0 < ε := hε_pos
      let z' : E_n := z + ε • (z - w)
      have hz'_σ' : z' ∈ σ' := hcell_sub_σ' x hx hε_mem
      have hw_σ' : w ∈ σ' := hcell_sub_σ' x hx hw
      let t : ℝ := ε / (1 + ε)
      have ht : t ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hε_gt (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
      have hcombo : (1 - t) • z' + t • w = z := by
        ext i; dsimp only [t, z']
        change (1 - ε / (1 + ε)) * (z i + ε * (z i - w i)) + (ε / (1 + ε)) * w i = z i
        field_simp; ring
      exact hFz.mem_right_of_open_combo hz'_σ' hw_σ' ht (hcombo.symm ▸ mem_minimalFace σ' z)
    · refine Set.mem_iInter₂.mpr fun q hq ↦ ?_
      obtain ⟨hq_sym, hq_dec⟩ := List.mem_filter.mp hq
      have hqz_le : q.1 z ≤ (q.2 : ℝ) := of_decide_eq_true hq_dec
      by_cases hqx : q.1 x ≤ (q.2 : ℝ)
      · exact Set.mem_iInter₂.mp hw.2 q
          (List.mem_filter.mpr ⟨hq_sym, decide_eq_true hqx⟩)
      · push Not at hqx
        have hneg_act : (-q.1, -q.2) ∈ activeHs x :=
          List.mem_filter.mpr ⟨hL_sym_neg q hq_sym,
            decide_eq_true (by simp only [LinearMap.neg_apply, Rat.cast_neg]; linarith)⟩
        let g : E_n →ᵃ[ℝ] ℝ := q.1.toAffineMap - AffineMap.const ℝ E_n (q.2 : ℝ)
        have hg_nn : ∀ y ∈ cell x, 0 ≤ g y := fun y hy ↦ by
          have hle : (-q.1) y ≤ ((-q.2 : ℚ) : ℝ) := Set.mem_iInter₂.mp hy.2 _ hneg_act
          simp only [LinearMap.neg_apply, Rat.cast_neg] at hle
          change 0 ≤ q.1 y - (q.2 : ℝ); linarith
        have hgz : g z = 0 := by
          have hge := hg_nn z hz_cell
          change 0 ≤ q.1 z - (q.2 : ℝ) at hge
          change q.1 z - (q.2 : ℝ) = 0; linarith
        have hgw := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hz_int hgz hw
        change q.1 w - (q.2 : ℝ) = 0 at hgw
        change q.1 w ≤ (q.2 : ℝ); linarith
  let Cells : Set (Set E_n) := cell '' σ'
  have hCells_fin : Cells.Finite := by
    let code : E_n → Set E_n × (Fin L_sym.length → Bool) := fun x ↦
      (minimalFace σ' x, fun i ↦ decide ((L_sym.get i).1 x ≤ ((L_sym.get i).2 : ℝ)))
    have hcode_fin : (code '' σ').Finite := by
      refine (hσ'_poly.finite_faces.prod Set.finite_univ).subset ?_
      rintro _ ⟨x, hx, rfl⟩; exact ⟨isFace_minimalFace hσ'_poly hx, trivial⟩
    have hcell_det : ∀ x₁ ∈ σ', ∀ x₂ ∈ σ', code x₁ = code x₂ → cell x₁ = cell x₂ := by
      intro x₁ _ x₂ _ hEq
      have hface_eq : minimalFace σ' x₁ = minimalFace σ' x₂ := congrArg Prod.fst hEq
      have hfn_eq := congrArg Prod.snd hEq
      have hact_eq : activeHs x₁ = activeHs x₂ := by
        dsimp only [activeHs]
        refine List.filter_congr fun q hq ↦ ?_
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
        exact congrFun hfn_eq i
      dsimp only [cell]; rw [hface_eq, hact_eq]
    refine (hcode_fin.image fun c : Set E_n × (Fin L_sym.length → Bool) ↦
      if h : ∃ x ∈ σ', code x = c then cell h.choose else ∅).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨code x, ⟨x, hx, rfl⟩, ?_⟩
    have hex : ∃ y ∈ σ', code y = code x := ⟨x, hx, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hcell_det hex.choose hex.choose_spec.1 x hx hex.choose_spec.2
  let J := Cells
  let _ : Finite J := hCells_fin.to_subtype
  let P_cell : J → Set E_n := Subtype.val
  have hPc : ∀ j : J, IsCompact (P_cell j) := fun j ↦ by
    dsimp only [P_cell]; obtain ⟨x, hx, hEq⟩ := j.2
    rw [← hEq]; exact (hcell_poly_rat x hx).1.isCompact
  have hPv : ∀ j : J, Convex ℝ (P_cell j) := fun j ↦ by
    dsimp only [P_cell]; obtain ⟨x, hx, hEq⟩ := j.2
    rw [← hEq]; exact (hcell_poly_rat x hx).1.convex
  have hpt_ex : ∀ j : J, ∃ p ∈ intrinsicInterior ℝ (P_cell j), p ∈ euclidRatSubspace n := by
    intro j; dsimp only [P_cell]; obtain ⟨x, hx, hEq⟩ := j.2; rw [← hEq]
    exact exists_mem_intrinsicInterior_euclidRat (hcell_poly_rat x hx).1
      ⟨x, intrinsicInterior_subset (hmem_int_cell x hx)⟩ (hcell_poly_rat x hx).2
  choose pt hpt hpt_rat using hpt_ex
  have hPlf : LocallyFinite P_cell := locallyFinite_of_finite P_cell
  have hri : Pairwise fun j₁ j₂ : J ↦
      Disjoint (intrinsicInterior ℝ (P_cell j₁)) (intrinsicInterior ℝ (P_cell j₂)) := by
    intro j₁ j₂ hne
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    dsimp only [P_cell] at hz₁ hz₂
    obtain ⟨x₁, hx₁, hEq₁⟩ := j₁.2; obtain ⟨x₂, hx₂, hEq₂⟩ := j₂.2
    rw [← hEq₁] at hz₁; rw [← hEq₂] at hz₂
    exact hne (Subtype.ext (hEq₁.symm.trans
      ((hcell_eq_of_int hx₁ hz₁).symm.trans ((hcell_eq_of_int hx₂ hz₂).trans hEq₂))))
  have hfr : ∀ j : J,
      intrinsicFrontier ℝ (P_cell j) ⊆ ⋃ (k : J) (_ : k ≠ j ∧ P_cell k ⊆ P_cell j), P_cell k := by
    intro j
    refine TauCeti.intrinsicFrontier_subset_iUnion_of_exists_mem_intrinsicInterior j
      (hPc j).isClosed fun y hy ↦ ?_
    obtain ⟨x, hx, hEq⟩ := j.2
    have hy_cell : y ∈ cell x := by dsimp only [P_cell] at hy; rwa [← hEq] at hy
    have hy_σ' : y ∈ σ' := hcell_sub_σ' x hx hy_cell
    refine ⟨⟨cell y, ⟨y, hy_σ', rfl⟩⟩, hmem_int_cell y hy_σ', ?_⟩
    dsimp only [P_cell]; rw [← hEq]; exact hcell_mono hx hy_cell
  obtain ⟨K', hK's, hK'restrict, hK'face, _⟩ :=
    Geometry.SimplicialComplex.exists_subdivision P_cell hPc hPv pt hpt hPlf hri hfr
  have hK'space : K'.space = σ' := by
    rw [hK's]
    refine Set.Subset.antisymm (Set.iUnion_subset fun j ↦ ?_) fun y hy ↦ ?_
    · dsimp only [P_cell]; obtain ⟨x, hx, hEq⟩ := j.2; rw [← hEq]; exact hcell_sub_σ' x hx
    · exact Set.mem_iUnion.mpr ⟨⟨cell y, ⟨y, hy, rfl⟩⟩,
        intrinsicInterior_subset (hmem_int_cell y hy)⟩
  have hK'fin : K'.faces.Finite := by
    refine (Set.finite_iUnion fun j : J ↦ (hK'restrict j).2).subset fun s hs ↦ ?_
    obtain ⟨j, _, hsj⟩ := hK'face s hs
    exact Set.mem_iUnion.mpr ⟨j, Geometry.SimplicialComplex.mem_restrict_faces.mpr ⟨hs, hsj⟩⟩
  have hinj_map : Set.InjOn (e.symm : _ → _) K'.space := e.symm.injective.injOn
  have haff_map : ∀ s ∈ K'.faces,
      ∃ g : E_n →ᵃ[ℝ] LatticeReal L, Set.EqOn (e.symm : _ → _) g (convexHull ℝ (s : Set E_n)) :=
    fun _ _ ↦ ⟨e.symm.toLinearMap.toAffineMap, fun _ _ ↦ rfl⟩
  let K := K'.map (e.symm : _ → _) hinj_map haff_map
  have hK_space : K.space = σ := by
    rw [Geometry.SimplicialComplex.space_map, hK'space]; ext z; simp [σ']
  have hK_fin : K.faces.Finite := K'.finite_faces_map hK'fin
  obtain ⟨hT_poly, hT_ext⟩ := isPolytopeTriangulation_of_simplicialComplex hσ_poly hσ.nonempty K
    hK_fin hK_space
  let T : Set (Set (LatticeReal L)) :=
    {Δ | ∃ s ∈ K.faces, s.card = affineDim σ + 1 ∧ Δ = convexHull ℝ (s : Set (LatticeReal L))}
  refine ⟨T, (isRationalTriangulation_def L σ T).mpr ⟨hT_poly, fun Δ hΔ v hv ↦ ?_⟩,
    (G.isCycleAdaptedTriangulation_def L σ T).mpr fun Δ hΔ F hF_sub ↦ ?_⟩
  · obtain ⟨t, ht, hvt⟩ := Set.mem_iUnion₂.mp (hT_ext Δ hΔ hv)
    obtain ⟨s', hs', hs't⟩ := Geometry.SimplicialComplex.mem_map_faces.mp ht
    rw [← hs't] at hvt
    obtain ⟨w, hws', rfl⟩ := hvt
    have hs'_sing : ({w} : Finset E_n) ∈ K'.faces :=
      K'.down_closed hs' (Finset.singleton_subset_iff.mpr hws') (Finset.singleton_nonempty w)
    obtain ⟨j, hjpt, _⟩ := hK'face {w} hs'_sing
    rw [Finset.mem_singleton] at hjpt
    have hw_rat : w ∈ euclidRatSubspace n := hjpt ▸ hpt_rat j
    refine (LatticeReal.mem_ratSpan_iff_basisCoordCLE b (e.symm w)).mpr fun i ↦ ?_
    simpa [e] using hw_rat i
  · rcases F.eq_empty_or_nonempty with rfl | hFne
    · simp only [convexHull_empty, Set.inter_empty]; exact isFace_empty Δ
    · obtain ⟨s, hs, _, rfl⟩ := hΔ
      obtain ⟨s', hs', hs'_img⟩ := Geometry.SimplicialComplex.mem_map_faces.mp hs
      obtain ⟨j, _, hs'_sub_j⟩ := hK'face s' hs'
      obtain ⟨x, hx, hEq_j⟩ := j.2
      let Δ' : Set E_n := convexHull ℝ (s' : Set E_n)
      have hΔ'_eq : (e : _ → _) '' convexHull ℝ (s : Set (LatticeReal L)) = Δ' := by
        change (e.toLinearMap : _ → _) '' convexHull ℝ (s : Set (LatticeReal L)) = Δ'
        rw [LinearMap.image_convexHull]; congr 1; rw [← hs'_img]; ext y; simp
      have hΔ'_poly : IsPolytope Δ' := ⟨s', rfl⟩
      have hs'_cell : (s' : Set E_n) ⊆ cell x := by
        dsimp only [P_cell] at hs'_sub_j; rwa [← hEq_j] at hs'_sub_j
      have hΔ'_sub_cell : Δ' ⊆ cell x :=
        convexHull_min hs'_cell (hcell_poly_rat x hx).1.convex
      have hF_fin : F.Finite :=
        ((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).subset hF_sub
      let F' : Finset E_n := hF_fin.toFinset.image e
      have hF'_ne : F'.Nonempty := (hF_fin.toFinset_nonempty.mpr hFne).image e
      have hF'_sub : F' ⊆ U_fin := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_image_of_mem e
          (((G.finite_range_cycleNormMap (L := L)).inter_of_left σ).mem_toFinset.mpr
            (hF_sub (hF_fin.mem_toFinset.mp hz)))
      let F'_idx : P_subs := ⟨F', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'_sub, hF'_ne⟩⟩
      have hconv_F' : (e : _ → _) '' convexHull ℝ F = convexHull ℝ (F' : Set E_n) := by
        change (e.toLinearMap : _ → _) '' convexHull ℝ F = convexHull ℝ (F' : Set E_n)
        rw [LinearMap.image_convexHull]; congr 1; ext y; simp [F']
      rw [← isFace_image_continuousLinearEquiv e, Set.image_inter e.injective, hΔ'_eq, hconv_F',
        hL_sub_eq F'_idx]
      have hface_list : ∀ L_cur : List ((E_n →ₗ[ℝ] ℝ) × ℚ),
          (∀ p ∈ L_cur, p ∈ L_all) →
          IsFace Δ' (Δ' ∩ ⋂ p ∈ L_cur, {z : E_n | p.1 z ≤ (p.2 : ℝ)}) := by
        intro L_cur
        induction L_cur with
        | nil =>
          intro _
          have hnil : (⋂ p ∈ ([] : List ((E_n →ₗ[ℝ] ℝ) × ℚ)),
              {z : E_n | p.1 z ≤ (p.2 : ℝ)}) = Set.univ := by ext z; simp
          rw [hnil, Set.inter_univ]
          exact isFace_self Δ'
        | cons p tl ih =>
          intro hsub_all
          have hp_all : p ∈ L_all := hsub_all p List.mem_cons_self
          have hp_sym : p ∈ L_sym := List.mem_append_left _ hp_all
          have hside : (∀ y ∈ Δ', p.1 y ≤ (p.2 : ℝ)) ∨ (∀ y ∈ Δ', (p.2 : ℝ) ≤ p.1 y) := by
            by_cases hle : p.1 x ≤ (p.2 : ℝ)
            · exact Or.inl fun y hy ↦ Set.mem_iInter₂.mp (hΔ'_sub_cell hy).2 p
                (List.mem_filter.mpr ⟨hp_sym, decide_eq_true hle⟩)
            · push Not at hle
              refine Or.inr fun y hy ↦ ?_
              have hneg : (-p.1, -p.2) ∈ activeHs x :=
                List.mem_filter.mpr ⟨hL_sym_neg p hp_sym,
                  decide_eq_true (by simp only [LinearMap.neg_apply, Rat.cast_neg]; linarith)⟩
              have hy_neg : (-p.1) y ≤ ((-p.2 : ℚ) : ℝ) :=
                Set.mem_iInter₂.mp (hΔ'_sub_cell hy).2 _ hneg
              simp only [LinearMap.neg_apply, Rat.cast_neg] at hy_neg
              linarith
          have hface_p := isFace_inter_halfspace_of_side hΔ'_poly p.1 (p.2 : ℝ) hside
          have hface_tl := ih fun q hq ↦ hsub_all q (List.mem_cons_of_mem p hq)
          have hrew : Δ' ∩ (⋂ q ∈ p :: tl, {z : E_n | q.1 z ≤ (q.2 : ℝ)}) =
              (Δ' ∩ {z : E_n | p.1 z ≤ (p.2 : ℝ)}) ∩
                (Δ' ∩ ⋂ q ∈ tl, {z : E_n | q.1 z ≤ (q.2 : ℝ)}) := by
            ext z; simp; tauto
          rw [hrew]
          exact hface_p.inter hface_tl
      exact hface_list (L_sub F'_idx) fun p hp ↦
        List.mem_flatMap.mpr ⟨F'_idx, Finset.mem_toList.mpr (Finset.mem_attach _ _), hp⟩

end CycleAdaptedTriangulation

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
