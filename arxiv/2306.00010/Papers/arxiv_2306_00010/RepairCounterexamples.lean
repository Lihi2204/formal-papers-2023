module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.Counterexamples
public import Papers.arxiv_2306_00010.RepairLemma2Counterexample

import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Unconditional Boundary and Consistency Statements

Formalizes concrete 2D counterexamples demonstrating necessity of the hypotheses used in
Section 3 of Paluzo-Hidalgo, Gutiérrez-Naranjo, and Gonzalez-Diaz
(`arXiv:2306.00010v1`):

- `lemma1_boundary_origin_counterexample`: disproves Lemma 1 (`Continuity`, `main.tex:311,460-471`)
  when `0 ∈ |K|` lies on `frontier |K|` (`|K| ∉ nhds 0`), showing discontinuity at `p = (3/4, 0)`
  along `y k = (3/4, -1/(k + 1))` for both `extBaryCoord`/`smnnPhiU` and the visible-facet cone
  extension.
- `hyperplane_offset_sign_counterexample`: disproves the literal offset sign `c = N · u₁`
  (`main.tex:329`) on `K_ex` at `x = (0, 1/2)`, where `N · u₀ + N · u₁ = 0` for every boundary
  facet whereas the signed offset `c = -N · u₁` detects `{(-1/4, 1/4), (1/4, 1/4)}` in
  `visibleBoundaryFacets K_ex x`.
- `lemma2_non_subcomplex_counterexample`: formalized in `RepairLemma2Counterexample.lean` and
  re-exported here, disproving Lemma 2 (`Consistence`, `main.tex:228,474-478`) when `Del(V)` is
  not a subcomplex of `Del(V ∪ P)` (`¬ (K_V ≤ K_VP)`).

All results are proved under standard Lean axioms with `0 sorry`.

## Main declarations

- `Papers.arxiv_2306_00010.lemma1_boundary_origin_counterexample`
- `Papers.arxiv_2306_00010.hyperplane_offset_sign_counterexample`
- `Papers.arxiv_2306_00010.lemma2_non_subcomplex_counterexample` (re-exported from
  `RepairLemma2Counterexample.lean`)

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`), Section `\ref{sec:unknown}`:
  - Lemma 1 (`Continuity`, lines 311, 460–471): `lemma1_boundary_origin_counterexample`.
  - Visible-facet hyperplane offset (lines 324, 329): `hyperplane_offset_sign_counterexample`.
  - Lemma 2 (`Consistence`, lines 228, 474–478): `lemma2_non_subcomplex_counterexample` (in
    `RepairLemma2Counterexample.lean`).

## Formalization notes

- Each counterexample identifies a missing hypothesis or sign convention handled in
  `BoundaryExtension.lean` and `BoundaryConsistency.lean`.
- `lemma2_non_subcomplex_counterexample` is formalized in `RepairLemma2Counterexample.lean` and
  re-exported here via `public import`.
-/

public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators InnerProductSpace Pointwise

section PrivateGeometryHelpers

private lemma norm_sq_pt2 (a b : ℝ) : ‖pt2 a b‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

private lemma norm_sub_sq_pt2 (a b c d : ℝ) :
    ‖pt2 a b - pt2 c d‖ ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  have hsub : pt2 a b - pt2 c d = pt2 (a - c) (b - d) := by
    ext i; fin_cases i <;> simp
  rw [hsub, norm_sq_pt2]

private lemma inner_pt2 (a b c d : ℝ) : inner ℝ (pt2 a b) (pt2 c d) = a * c + b * d := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two]; ring

private lemma smnnExtFeatureVec_apply {n m : ℕ} (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (ω : Fin m → Euc n) (x : Euc n) (t : Fin m) :
    smnnExtFeatureVec K R ω x t = extBaryCoord K R x (ω t) := rfl

private lemma extScaleFactor_def' {n : ℕ} (K : SimplicialComplex ℝ (Euc n)) (R : ℝ)
    (x : Euc n) : extScaleFactor K R x = (R - ‖x‖) / (R - ‖x‖ / gauge K.space x) := rfl

private lemma dist_lt_iff_sq {n : ℕ} {x c : Euc n} {r : ℝ} (hr : 0 ≤ r) :
    r < dist x c ↔ r ^ 2 < ‖x - c‖ ^ 2 := by
  rw [dist_eq_norm]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]

private lemma dist_eq_iff_sq {n : ℕ} {x c : Euc n} {r : ℝ} (hr : 0 ≤ r) :
    dist x c = r ↔ ‖x - c‖ ^ 2 = r ^ 2 := by
  rw [dist_eq_norm]; constructor <;> intro h <;> nlinarith [norm_nonneg (x - c)]

private lemma isDelaunaySimplex_of_subset_maximal {n : ℕ} {V T s : Finset (Euc n)}
    {c : Euc n} {r2 : ℝ} (hT_sub : T ⊆ V) (hT_ind : AffineIndependent ℝ ((↑) : T → Euc n))
    (hr2 : 0 < r2) (h_on : ∀ v ∈ T, ‖v - c‖ ^ 2 = r2)
    (h_out : ∀ w ∈ V, w ∉ T → r2 < ‖w - c‖ ^ 2)
    (hs_ne : s.Nonempty) (hs_sub : s ⊆ T) : IsDelaunaySimplex V s := by
  classical
  refine ⟨hs_sub.trans hT_sub, hs_ne, hT_ind.mono (Finset.coe_subset.mpr hs_sub), ?_⟩
  by_cases hfull : s = T
  · subst hfull
    exact ⟨c, Real.sqrt r2, Real.sqrt_pos.mpr hr2,
      fun v hv ↦ by rw [dist_eq_iff_sq (Real.sqrt_nonneg _), Real.sq_sqrt hr2.le]; exact h_on v hv,
      fun w hw hwnot ↦ by
        rw [dist_lt_iff_sq (Real.sqrt_nonneg _), Real.sq_sqrt hr2.le]; exact h_out w hw hwnot⟩
  · obtain ⟨q₀, hq₀⟩ := hs_ne
    have hli : LinearIndependent ℝ (fun w : {w : T // w.1 ≠ q₀} ↦ w.1.1 -ᵥ q₀) := by
      let e : {w : T // w.1 ≠ q₀} → {x : T // x ≠ ⟨q₀, hs_sub hq₀⟩} :=
        fun w ↦ ⟨w.1, fun h ↦ w.2 (congr_arg Subtype.val h)⟩
      have he_inj : Function.Injective e := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
      have h1 := (affineIndependent_iff_linearIndependent_vsub ℝ ((↑) : T → Euc n)
        ⟨q₀, hs_sub hq₀⟩).mp hT_ind
      exact h1.comp e he_inj
    let p : Submodule ℝ (Euc n) :=
      Submodule.span ℝ (Set.range fun w : {w : T // w.1 ≠ q₀} ↦ w.1.1 -ᵥ q₀)
    let b : Module.Basis {w : T // w.1 ≠ q₀} ℝ ↥p := Module.Basis.span hli
    let f : ↥p →ₗ[ℝ] ℝ := b.constr ℝ fun w ↦ if w.1.1 ∈ s then (0 : ℝ) else -1
    obtain ⟨g, hg⟩ := LinearMap.exists_extend f
    let b0 := EuclideanSpace.basisFun (Fin n) ℝ
    let u : Euc n := ∑ i : Fin n, g (b0 i) • b0 i
    have hu_eval : ∀ z : Euc n, inner ℝ u z = g z := fun z ↦ by
      dsimp only [u]; rw [sum_inner]; simp_rw [real_inner_smul_left]
      conv_rhs => rw [← b0.sum_repr' z, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    have hu_T : ∀ w ∈ T, inner ℝ u (w - q₀) = if w ∈ s then (0 : ℝ) else -1 := fun w hwT ↦ by
      by_cases hwq : w = q₀
      · subst hwq; simp [hq₀]
      · have hmem : w - q₀ = ((b ⟨⟨w, hwT⟩, hwq⟩ : ↥p) : Euc n) := by
          rw [Module.Basis.span_apply]; rfl
        rw [hu_eval, hmem]
        change (g ∘ₗ p.subtype) (b ⟨⟨w, hwT⟩, hwq⟩) = _
        rw [hg]
        exact b.constr_basis ℝ _ _
    have hcont_r : Continuous (fun t : ℝ ↦ r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2) :=
      by fun_prop
    have hev_r : ∀ᶠ t : ℝ in nhds 0,
        0 < r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2 :=
      hcont_r.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by simpa using hr2))
    have hev_out : ∀ᶠ t : ℝ in nhds 0,
        ∀ w ∈ V \ T, 0 < (‖w - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (w - q₀) := by
      rw [Filter.eventually_all_finset]; intro w hw
      have hcont_w : Continuous (fun t : ℝ ↦ (‖w - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (w - q₀)) :=
        by fun_prop
      exact hcont_w.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by
        simpa using sub_pos.mpr (h_out w (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2)))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp (hev_r.and hev_out)
    let t : ℝ := δ / 2; have ht_pos : 0 < t := half_pos hδ_pos
    obtain ⟨hr'2_pos, hw_out_t⟩ := hδ_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]; exact half_lt_self hδ_pos)
    let c' : Euc n := c + t • u
    let r'2 : ℝ := r2 - 2 * t * inner ℝ u (q₀ - c) + t ^ 2 * ‖u‖ ^ 2
    let r' : ℝ := Real.sqrt r'2
    have hr'_pos : 0 < r' := Real.sqrt_pos.mpr hr'2_pos
    have hdiff_id : ∀ z : Euc n,
        ‖z - c'‖ ^ 2 - r'2 = (‖z - c‖ ^ 2 - r2) - 2 * t * inner ℝ u (z - q₀) := fun z ↦ by
      have hz_sub : z - c' = (z - c) - t • u := by dsimp only [c']; abel
      have hzq : z - c = (z - q₀) + (q₀ - c) := by abel
      have hinn : inner ℝ (z - c) u = inner ℝ u (z - q₀) + inner ℝ u (q₀ - c) := by
        rw [real_inner_comm, hzq, inner_add_right]
      rw [hz_sub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le,
        real_inner_smul_right, hinn]
      dsimp only [r'2]; ring
    refine ⟨c', r', hr'_pos, fun v hv ↦ ?_, fun w hw hwnot ↦ ?_⟩
    · rw [dist_eq_iff_sq hr'_pos.le, Real.sq_sqrt hr'2_pos.le, ← sub_eq_zero, hdiff_id,
        h_on v (hs_sub hv), sub_self, hu_T v (hs_sub hv), ite_eq_left_iff.mpr (fun h ↦ absurd hv h)]
      ring
    · rw [dist_lt_iff_sq hr'_pos.le, Real.sq_sqrt hr'2_pos.le, ← sub_pos, hdiff_id]
      by_cases hwT : w ∈ T
      · rw [h_on w hwT, sub_self, hu_T w hwT, ite_eq_right_iff.mpr (fun h ↦ absurd h hwnot)]
        linarith
      · exact hw_out_t w (Finset.mem_sdiff.mpr ⟨hw, hwT⟩)

end PrivateGeometryHelpers

section Lemma1BoundaryOrigin

private lemma softmax_two_zero_lt_one (a b : ℝ) (hab : a < b) :
    softmax ![a, b] 0 < softmax ![a, b] 1 := by
  have hden : 0 < ∑ l : Fin 2, Real.exp (![a, b] l) :=
    Finset.sum_exp_pos Finset.univ_nonempty ![a, b]
  simp only [softmax_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hab) hden

private lemma softmax_two_half_lt_one (a b : ℝ) (hab : a < b) :
    (1 / 2 : ℝ) < softmax ![a, b] 1 := by
  have hlt := softmax_two_zero_lt_one a b hab
  have hsum := sum_softmax_eq_one ![a, b]; rw [Fin.sum_univ_two] at hsum; linarith

private lemma softmax_two_one_lt_half (a b : ℝ) (hba : b < a) :
    softmax ![a, b] 1 < 1 / 2 := by
  have hden : 0 < ∑ l : Fin 2, Real.exp (![a, b] l) :=
    Finset.sum_exp_pos Finset.univ_nonempty ![a, b]
  have hlt : softmax ![a, b] 1 < softmax ![a, b] 0 := by
    simp only [softmax_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hba) hden
  have hsum := sum_softmax_eq_one ![a, b]; rw [Fin.sum_univ_two] at hsum; linarith

private lemma yk_norm_lt_two (k : ℕ) : ‖pt2 (3 / 4) (-1 / ((k : ℝ) + 1))‖ < 2 := by
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h1sq : (-1 / ((k : ℝ) + 1)) ^ 2 ≤ 1 := by
    rw [neg_div, neg_sq, div_pow, one_pow, div_le_one (by positivity)]; nlinarith
  have hsq : ‖pt2 (3 / 4) (-1 / ((k : ℝ) + 1))‖ ^ 2 < (2 : ℝ) ^ 2 := by rw [norm_sq_pt2]; linarith
  nlinarith [norm_nonneg (pt2 (3 / 4) (-1 / ((k : ℝ) + 1)))]

/-- **Counterexample to unguarded Lemma 1 (`Continuity`, `main.tex:311,460-471`)**:
when `0 ∈ |K|` lies on `frontier |K|` (`|K| ∉ nhds 0`), both the Minkowski-gauge extension
(`extBaryCoord`, `smnnPhiU`) and the visible-facet cone construction fail to be continuous on
`Metric.closedBall 0 2` along `y k = (3/4, -1/(k + 1)) → (3/4, 0) = p`. -/
theorem lemma1_boundary_origin_counterexample :
    let V₁ : Finset (Euc 2) :=
      {pt2 0 0, pt2 1 0, pt2 0 1, pt2 (-61 / 100) (-3 / 10), pt2 (-39 / 100) (-7 / 10)}
    let U₁ : Finset (Euc 2) := {pt2 0 0, pt2 1 0, pt2 0 1}
    let K_U := simplexComplex U₁
      (affineIndependent_tri2 (by simp only [pt2_apply_zero, pt2_apply_one]; norm_num))
    let ω : Fin 3 → Euc 2 := ![pt2 0 0, pt2 1 0, pt2 0 1]
    let M : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 1, 0]]
    let p : Euc 2 := pt2 (3 / 4) 0
    let y : ℕ → Euc 2 := fun k ↦ pt2 (3 / 4) (-1 / ((k : ℝ) + 1))
    centerOfMass V₁ = 0 ∧
    (∀ v ∈ V₁, ‖v‖ < 2) ∧
    U₁ ⊆ V₁ ∧
    IsPureComplex K_U 2 ∧
    (∀ s, s ∈ K_U.faces ↔ IsDelaunaySimplex U₁ s) ∧
    K_U.faces.Finite ∧
    Convex ℝ K_U.space ∧
    K_U.space ⊆ Metric.ball (0 : Euc 2) 2 ∧
    (0 : Euc 2) ∈ K_U.space ∧
    K_U.space ∉ nhds (0 : Euc 2) ∧
    p ∈ K_U.space ∧
    (∀ k : ℕ, y k ∈ Metric.closedBall (0 : Euc 2) 2 \ K_U.space) ∧
    Filter.Tendsto y Filter.atTop (nhds p) ∧
    extBaryCoord K_U 2 p (pt2 1 0) = 3 / 4 ∧
    (smnnPhiU K_U 2 ω M p) 0 < (smnnPhiU K_U 2 ω M p) 1 ∧
    (1 / 2 : ℝ) < (smnnPhiU K_U 2 ω M p) 1 ∧
    (∀ k : ℕ,
      gauge K_U.space (y k) = 0 ∧
      extBaryCoord K_U 2 (y k) (pt2 1 0) = 0 ∧
      smnnPhiU K_U 2 ω M (y k) = softmax ![(2 - ‖y k‖) / 2, 0] ∧
      (smnnPhiU K_U 2 ω M (y k)) 1 < 1 / 2 ∧
      (smnnPhiU K_U 2 ω M (y k)) 1 < (smnnPhiU K_U 2 ω M (y k)) 0) ∧
    ¬ ContinuousOn (fun z ↦ extBaryCoord K_U 2 z (pt2 1 0)) (Metric.closedBall 0 2) ∧
    ¬ ContinuousOn (smnnPhiU K_U 2 ω M) (Metric.closedBall 0 2) ∧
    (∀ k : ℕ,
      ({pt2 0 0, pt2 1 0} : Finset (Euc 2)) ∈ visibleBoundaryFacets K_U (y k) ∧
      let σ_k : Finset (Euc 2) := {sphereProj 2 (y k), pt2 0 0, pt2 1 0}
      ∃ (hind_k : AffineIndependent ℝ (Subtype.val : ↥(σ_k : Set (Euc 2)) → Euc 2))
        (hy_mem : y k ∈ convexHull ℝ (σ_k : Set (Euc 2))),
        baryCoordFace σ_k hind_k hy_mem (pt2 1 0) = 0 ∧
        let ξ_cone : Fin 3 → ℝ := fun t ↦ baryCoordFace σ_k hind_k hy_mem (ω t)
        (softmax (M.mulVec ξ_cone)) 1 < 1 / 2 ∧
        (softmax (M.mulVec ξ_cone)) 1 < (softmax (M.mulVec ξ_cone)) 0) := by
  intro V₁ U₁ K_U ω M p y
  have h01 : pt2 (0 : ℝ) 0 ≠ pt2 1 0 := pt2_ne0 (by norm_num)
  have h02 : pt2 (0 : ℝ) 0 ≠ pt2 0 1 := pt2_ne1 (by norm_num)
  have h12 : pt2 (1 : ℝ) 0 ≠ pt2 0 1 := pt2_ne0 (by norm_num)
  have h03 : pt2 (0 : ℝ) 0 ≠ pt2 (-61 / 100) (-3 / 10) := pt2_ne0 (by norm_num)
  have h04 : pt2 (0 : ℝ) 0 ≠ pt2 (-39 / 100) (-7 / 10) := pt2_ne0 (by norm_num)
  have h13 : pt2 (1 : ℝ) 0 ≠ pt2 (-61 / 100) (-3 / 10) := pt2_ne0 (by norm_num)
  have h14 : pt2 (1 : ℝ) 0 ≠ pt2 (-39 / 100) (-7 / 10) := pt2_ne0 (by norm_num)
  have h23 : pt2 (0 : ℝ) 1 ≠ pt2 (-61 / 100) (-3 / 10) := pt2_ne0 (by norm_num)
  have h24 : pt2 (0 : ℝ) 1 ≠ pt2 (-39 / 100) (-7 / 10) := pt2_ne0 (by norm_num)
  have h34 : pt2 (-61 / 100 : ℝ) (-3 / 10) ≠ pt2 (-39 / 100) (-7 / 10) := pt2_ne0 (by norm_num)
  have hV₁_com : centerOfMass V₁ = 0 := by
    have hcard : V₁.card = 5 := by
      simp [V₁, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    have hsum : ∑ v ∈ V₁, v = 0 := by
      rw [show V₁ = {pt2 0 0, pt2 1 0, pt2 0 1, pt2 (-61 / 100) (-3 / 10),
          pt2 (-39 / 100) (-7 / 10)} from rfl,
        Finset.sum_insert (by simp [h01, h02, h03, h04]),
        Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]),
        Finset.sum_insert (by simp [h34]), Finset.sum_singleton]
      ext i; fin_cases i <;> simp <;> norm_num
    rw [centerOfMass_def ⟨pt2 0 0, by simp [V₁]⟩, hcard, hsum, smul_zero]
  have hV₁_norm : ∀ v ∈ V₁, ‖v‖ < 2 := fun v hv ↦ by
    have hlt : ‖v‖ ^ 2 < (2 : ℝ) ^ 2 := by
      simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl <;> rw [norm_sq_pt2] <;> norm_num
    nlinarith [norm_nonneg v]
  have hUV : U₁ ⊆ V₁ := fun v hv ↦ by
    simp only [U₁, V₁, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have hKU_space : K_U.space = convexHull ℝ (U₁ : Set (Euc 2)) :=
    simplexComplex_space_eq ⟨pt2 0 0, by simp [U₁]⟩ _
  have hKU_pure : IsPureComplex K_U 2 :=
    PreAbstractSimplicialComplex.isPure_iff.mpr fun s hs ↦
      ⟨U₁, mem_simplexComplex_faces.mpr ⟨⟨pt2 0 0, by simp [U₁]⟩, Finset.Subset.rfl⟩,
        (mem_simplexComplex_faces.mp hs).2, by simp [U₁, h01, h02, h12]⟩
  have hKU_del : ∀ s, s ∈ K_U.faces ↔ IsDelaunaySimplex U₁ s := fun s ↦
    ⟨fun hs ↦ isDelaunaySimplex_of_subset_maximal Finset.Subset.rfl
      (affineIndependent_tri2 (by simp only [pt2_apply_zero, pt2_apply_one]; norm_num))
      (c := pt2 (1 / 2) (1 / 2)) (r2 := 1 / 2)
      (by norm_num) (fun v hv ↦ by
        simp only [U₁, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;> rw [norm_sub_sq_pt2] <;> norm_num)
      (fun w hw hwnot ↦ absurd hw hwnot) (K_U.nonempty_of_mem_faces hs)
      (mem_simplexComplex_faces.mp hs).2,
     by rintro ⟨hsU, hsne, -⟩; exact mem_simplexComplex_faces.mpr ⟨hsne, hsU⟩⟩
  have hKU_fin : K_U.faces.Finite := (Finset.finite_toSet U₁.powerset).subset fun _ hs ↦
    Finset.mem_coe.mpr (Finset.mem_powerset.mpr (mem_simplexComplex_faces.mp hs).2)
  have hKU_ball : K_U.space ⊆ Metric.ball (0 : Euc 2) 2 := hKU_space ▸ convexHull_min
    (fun v hv ↦ by rw [Metric.mem_ball, dist_zero_right]; exact hV₁_norm v (hUV hv))
    (convex_ball 0 2)
  have h0_pt : (0 : Euc 2) = pt2 0 0 := by ext i; fin_cases i <;> simp
  have h0_mem : (0 : Euc 2) ∈ K_U.space := by
    rw [hKU_space, h0_pt]; exact subset_convexHull ℝ _ (by simp [U₁])
  have hnonneg_coords : ∀ z ∈ K_U.space, 0 ≤ z 0 ∧ 0 ≤ z 1 := fun z hz ↦ by
    rw [hKU_space, Finset.mem_convexHull'] at hz; obtain ⟨w, hw0, _, rfl⟩ := hz
    have hv01 : ∀ v ∈ U₁, 0 ≤ v 0 ∧ 0 ≤ v 1 := fun v hv ↦ by
      simp only [U₁, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> simp
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    exact ⟨Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw0 v hv) (hv01 v hv).1,
      Finset.sum_nonneg fun v hv ↦ mul_nonneg (hw0 v hv) (hv01 v hv).2⟩
  have h0_not_nhds : K_U.space ∉ nhds (0 : Euc 2) := fun hnhds ↦ by
    obtain ⟨ε, hε_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    have hmem : pt2 (-(ε / 2)) 0 ∈ Metric.ball (0 : Euc 2) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖pt2 (-(ε / 2)) 0‖ ^ 2 < ε ^ 2 := by rw [norm_sq_pt2]; nlinarith
      nlinarith [norm_nonneg (pt2 (-(ε / 2)) 0)]
    have h0le := (hnonneg_coords _ (hball hmem)).1
    simp only [pt2_apply_zero] at h0le; linarith
  have hp_face : U₁ ∈ K_U.faces :=
    mem_simplexComplex_faces.mpr ⟨⟨pt2 0 0, by simp [U₁]⟩, Finset.Subset.rfl⟩
  have hp_combo : (1 / 4 : ℝ) • pt2 0 0 + (3 / 4 : ℝ) • pt2 1 0 + (0 : ℝ) • pt2 0 1 = p := by
    ext i; fin_cases i <;> simp [p]
  have hp_mem : p ∈ K_U.space := K_U.convexHull_subset_space hp_face
    (tri_combo_props h01 h02 h12 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hp_combo).1
  have hy_mem_ball : ∀ k : ℕ, y k ∈ Metric.closedBall (0 : Euc 2) 2 \ K_U.space := fun k ↦
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact (yk_norm_lt_two k).le, fun hyK ↦ by
      have h1 := (hnonneg_coords _ hyK).2
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hneg : y k 1 < 0 := by
        dsimp only [y]; rw [pt2_apply_one]; exact div_neg_of_neg_of_pos (by norm_num) hk_pos
      linarith⟩
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds p) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htend : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (Filter.tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hdist_real := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
      at hdist_real
    rw [dist_eq_norm, show y k - p = pt2 0 (-1 / ((k : ℝ) + 1)) from by
      ext i; fin_cases i <;> simp [y, p]]
    have hsq : ‖pt2 0 (-1 / ((k : ℝ) + 1))‖ ^ 2 = (1 / ((k : ℝ) + 1)) ^ 2 := by
      rw [norm_sq_pt2]; ring
    have hnorm_eq : ‖pt2 0 (-1 / ((k : ℝ) + 1))‖ = 1 / ((k : ℝ) + 1) := by
      nlinarith [norm_nonneg (pt2 0 (-1 / ((k : ℝ) + 1))),
        (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
    linarith
  have hbary_p := baryCoordComplex_tri h01 h02 h12 hp_face
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hp_combo
  have hext_p1 : extBaryCoord K_U 2 p (pt2 1 0) = 3 / 4 := by
    rw [extBaryCoord_eq_of_mem_space K_U 2 hp_mem]; exact hbary_p.2.1
  have hphi_p_eq : smnnPhiU K_U 2 ω M p = softmax ![1 / 4, 3 / 4] := by
    rw [smnnPhiU_def]; congr 1
    have hfeat : smnnExtFeatureVec K_U 2 ω p = ![1 / 4, 3 / 4, 0] := by
      ext t; fin_cases t <;> simp [smnnExtFeatureVec_apply, ω,
        extBaryCoord_eq_of_mem_space K_U 2 hp_mem, hbary_p.1, hbary_p.2.1, hbary_p.2.2.1]
    rw [hfeat]; ext j; fin_cases j <;>
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hy_props : ∀ k : ℕ,
      gauge K_U.space (y k) = 0 ∧
      extBaryCoord K_U 2 (y k) (pt2 1 0) = 0 ∧
      smnnPhiU K_U 2 ω M (y k) = softmax ![(2 - ‖y k‖) / 2, 0] ∧
      (smnnPhiU K_U 2 ω M (y k)) 1 < 1 / 2 ∧
      (smnnPhiU K_U 2 ω M (y k)) 1 < (smnnPhiU K_U 2 ω M (y k)) 0 := fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hgauge0 : gauge K_U.space (y k) = 0 := by
      rw [gauge_def]
      have hemp : {r : ℝ | r ∈ Set.Ioi 0 ∧ y k ∈ r • K_U.space} = ∅ := by
        ext r; simp only [Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_smul_set,
          Set.mem_empty_iff_false, iff_false, not_and, not_exists]
        intro hr z hzK hrz
        have h1 := congr_arg (fun q : Euc 2 ↦ q 1) hrz
        simp only [PiLp.smul_apply, smul_eq_mul, y, pt2_apply_one] at h1
        have hnonneg : 0 ≤ r * z 1 := mul_nonneg hr.le (hnonneg_coords z hzK).2
        have hneg : (-1 : ℝ) / ((k : ℝ) + 1) < 0 := div_neg_of_neg_of_pos (by norm_num) hk_pos
        linarith
      rw [hemp, Real.sInf_empty]
    have h0_face : (pt2 0 0 : Euc 2) ∈ K_U.vertices := by
      rw [SimplicialComplex.mem_vertices]; dsimp only [K_U]
      exact mem_simplexComplex_faces.mpr ⟨Finset.singleton_nonempty _, by simp [U₁]⟩
    have hext_k : ∀ v : Euc 2,
        extBaryCoord K_U 2 (y k) v = if v = pt2 0 0 then (2 - ‖y k‖) / 2 else 0 := fun v ↦ by
      rw [extBaryCoord_eq_of_notMem_space K_U 2 (hy_mem_ball k).2, Pi.smul_apply, smul_eq_mul,
        show extScaleFactor K_U 2 (y k) = (2 - ‖y k‖) / 2 from by
          rw [extScaleFactor_def', hgauge0]; simp,
        hgauge0, inv_zero, zero_smul, h0_pt, baryCoordComplex_vertex h0_face]
      split_ifs <;> ring
    have hphi_k_eq : smnnPhiU K_U 2 ω M (y k) = softmax ![(2 - ‖y k‖) / 2, 0] := by
      rw [smnnPhiU_def]; congr 1
      have hfeat : smnnExtFeatureVec K_U 2 ω (y k) = ![(2 - ‖y k‖) / 2, 0, 0] := by
        ext t; fin_cases t <;> simp [smnnExtFeatureVec_apply, ω, hext_k, h01.symm, h02.symm]
      rw [hfeat]; ext j; fin_cases j <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hlam_pos : 0 < (2 - ‖y k‖) / 2 := by linarith [yk_norm_lt_two k]
    refine ⟨hgauge0, by simp [hext_k, h01.symm], hphi_k_eq,
      hphi_k_eq ▸ softmax_two_one_lt_half ((2 - ‖y k‖) / 2) 0 hlam_pos, ?_⟩
    rw [hphi_k_eq]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlam_pos)
      (Finset.sum_exp_pos Finset.univ_nonempty _)
  have hp_ball : p ∈ Metric.closedBall (0 : Euc 2) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by dsimp only [p]; rw [norm_sq_pt2]; norm_num
    nlinarith [norm_nonneg p]
  have htend_within : Filter.Tendsto y Filter.atTop (nhdsWithin p (Metric.closedBall 0 2)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hy_tend, Filter.Eventually.of_forall fun k ↦ (hy_mem_ball k).1⟩
  have hnot_cont_bary :
      ¬ ContinuousOn (fun z ↦ extBaryCoord K_U 2 z (pt2 1 0)) (Metric.closedBall 0 2) := by
    intro hcont
    have hlim := (hcont p hp_ball).tendsto.comp htend_within
    have hconst : (fun z ↦ extBaryCoord K_U 2 z (pt2 1 0)) ∘ y = fun _ ↦ (0 : ℝ) :=
      funext fun k ↦ (hy_props k).2.1
    rw [hconst, hext_p1] at hlim; norm_num [tendsto_const_nhds_iff] at hlim
  have hnot_cont_phi : ¬ ContinuousOn (smnnPhiU K_U 2 ω M) (Metric.closedBall 0 2) := by
    intro hcont
    have hcomp := ((continuous_apply 1).continuousAt.tendsto.comp
      (hcont p hp_ball).tendsto).comp htend_within
    have hle := le_of_tendsto hcomp (Filter.Eventually.of_forall fun k ↦ (hy_props k).2.2.2.1.le)
    linarith [hphi_p_eq ▸ softmax_two_half_lt_one (1 / 4) (3 / 4) (by norm_num)]
  refine ⟨hV₁_com, hV₁_norm, hUV, hKU_pure, hKU_del, hKU_fin, hKU_space ▸ convex_convexHull ℝ _,
    hKU_ball, h0_mem, h0_not_nhds, hp_mem, hy_mem_ball, hy_tend, hext_p1,
    hphi_p_eq ▸ softmax_two_zero_lt_one (1 / 4) (3 / 4) (by norm_num),
    hphi_p_eq ▸ softmax_two_half_lt_one (1 / 4) (3 / 4) (by norm_num),
    hy_props, hnot_cont_bary, hnot_cont_phi, fun k ↦ ?_⟩
  let μ : Finset (Euc 2) := {pt2 0 0, pt2 1 0}; have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hμ_bnd : μ ∈ boundaryFacets K_U 2 := by
    rw [mem_boundaryFacets_iff_existsUnique]
    refine ⟨mem_simplexComplex_faces.mpr ⟨⟨pt2 0 0, by simp [μ]⟩, by
      intro v hv; simp only [μ, U₁, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto⟩,
      Finset.card_pair h01, U₁, ⟨hp_face, by simp [U₁, h01, h02, h12], by
        intro v hv; simp only [μ, U₁, Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto⟩,
      fun τ ⟨hτ, hτ_card, _⟩ ↦ Finset.eq_of_subset_of_card_le (mem_simplexComplex_faces.mp hτ).2
        (by simp [U₁, h01, h02, h12, hτ_card])⟩
  have hvis : μ ∈ visibleBoundaryFacets K_U (y k) := by
    refine ⟨hμ_bnd, pt2 0 1, pt2 0 0, pt2 0 1, by simp [μ], ?_, ?_, ?_, ?_⟩
    · convert hp_face using 1; ext v; simp [μ, U₁]; tauto
    · simp [μ, h02.symm, h12.symm]
    · intro v hv w hw
      have hv1 : v 1 = 0 := by
        simp only [μ, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp
      have hw1 : w 1 = 0 := by
        simp only [μ, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp
      rw [show v - w = pt2 (v 0 - w 0) 0 from by ext i; fin_cases i <;> simp [hv1, hw1],
        inner_pt2]; ring
    · rw [show pt2 0 1 - pt2 (0 : ℝ) 0 = pt2 0 1 from by ext i; fin_cases i <;> simp,
        show y k - pt2 (0 : ℝ) 0 = pt2 (3 / 4) (-1 / ((k : ℝ) + 1)) from by
          ext i; fin_cases i <;> simp [y],
        inner_pt2, inner_pt2]
      have : (0 * (0 : ℝ) + 1 * 1) * (0 * (3 / 4) + 1 * (-1 / ((k : ℝ) + 1))) =
          -1 / ((k : ℝ) + 1) := by ring
      rw [this]; exact div_neg_of_neg_of_pos (by norm_num) hk_pos
  let w_k := sphereProj 2 (y k); let σ_k : Finset (Euc 2) := {w_k, pt2 0 0, pt2 1 0}
  have hy_norm_pos : 0 < ‖y k‖ := norm_pos_iff.mpr fun h ↦ by
    have h1 := congr_arg (fun q : Euc 2 ↦ q 1) h
    simp only [y, pt2_apply_one, PiLp.zero_apply] at h1
    exact (div_neg_of_neg_of_pos (by norm_num) hk_pos).ne h1
  have hw_coord1 : w_k 1 < 0 := by
    simp only [w_k, sphereProj_def, y, PiLp.smul_apply, smul_eq_mul, pt2_apply_one]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) hy_norm_pos)
      (div_neg_of_neg_of_pos (by norm_num) hk_pos)
  have hw0 : w_k ≠ pt2 0 0 := fun h ↦ hw_coord1.ne (by rw [h]; simp)
  have hw1 : w_k ≠ pt2 1 0 := fun h ↦ hw_coord1.ne (by rw [h]; simp)
  have hind_k : AffineIndependent ℝ (Subtype.val : ↥(σ_k : Set (Euc 2)) → Euc 2) := by
    refine affineIndependent_tri2 ?_
    have hdet : (pt2 0 0 0 - w_k 0) * (pt2 1 0 1 - w_k 1) -
        (pt2 1 0 0 - w_k 0) * (pt2 0 0 1 - w_k 1) = w_k 1 := by simp; ring
    rw [hdet]; exact hw_coord1.ne
  have hcomb_k : (‖y k‖ / 2) • w_k + ((2 - ‖y k‖) / 2) • pt2 0 0 + (0 : ℝ) • pt2 1 0 = y k := by
    dsimp only [w_k, sphereProj_def]
    rw [smul_smul, zero_smul, add_zero, ← h0_pt, smul_zero, add_zero,
      show ‖y k‖ / 2 * (2 / ‖y k‖) = 1 by field_simp [hy_norm_pos.ne'], one_smul]
  obtain ⟨hy_mem, hsum1, hsumx⟩ := tri_combo_props hw0 hw1 h01
    (div_nonneg hy_norm_pos.le (by norm_num)) (by linarith [yk_norm_lt_two k])
    (by norm_num) (by ring) hcomb_k
  have hb_cone0 : baryCoordFace σ_k hind_k hy_mem (pt2 0 0) = (2 - ‖y k‖) / 2 := by
    simpa [hw0.symm] using
      (baryCoordFace_unique hind_k hy_mem hsum1 hsumx (pt2 0 0) (by simp [σ_k])).symm
  have hb_cone1 : baryCoordFace σ_k hind_k hy_mem (pt2 1 0) = 0 := by
    simpa [hw1.symm, h01.symm] using
      (baryCoordFace_unique hind_k hy_mem hsum1 hsumx (pt2 1 0) (by simp [σ_k])).symm
  have hb_cone2 : baryCoordFace σ_k hind_k hy_mem (pt2 0 1) = 0 := by
    refine baryCoordFace_eq_zero_of_notMem hind_k hy_mem fun h ↦ ?_
    simp only [σ_k, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · have h1 := congr_arg (fun q : Euc 2 ↦ q 1) h; simp at h1; linarith [hw_coord1]
    · exact h02.symm h
    · exact h12.symm h
  have hcone_logits : M.mulVec (fun t ↦ baryCoordFace σ_k hind_k hy_mem (ω t)) =
      ![(2 - ‖y k‖) / 2, 0] := by
    ext j; fin_cases j <;>
      simp [M, ω, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hb_cone0, hb_cone1, hb_cone2]
  have hlam_pos : 0 < (2 - ‖y k‖) / 2 := by linarith [yk_norm_lt_two k]
  refine ⟨hvis, hind_k, hy_mem, hb_cone1,
    hcone_logits ▸ softmax_two_one_lt_half ((2 - ‖y k‖) / 2) 0 hlam_pos, ?_⟩
  rw [hcone_logits]
  exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr hlam_pos)
    (Finset.sum_exp_pos Finset.univ_nonempty _)

end Lemma1BoundaryOrigin

section HyperplaneOffsetSign

private lemma boundaryFacet_K_ex_ortho_sum {μ : Finset (Euc 2)}
    (hμ : μ ∈ boundaryFacets K_ex 2) {u₀ u₁ : Euc 2}
    (hins : insert u₀ μ ∈ K_ex.faces) (hu₀_not : u₀ ∉ μ) (hu₁ : u₁ ∈ μ)
    {N : Euc 2} (hN : ∀ v ∈ μ, ∀ w ∈ μ, inner ℝ N (v - w) = 0) :
    inner ℝ N u₀ + inner ℝ N u₁ = 0 := by
  let a := pt2 (-1 / 4) (-1 / 4); let b := pt2 (-1 / 4) (1 / 4)
  let c := pt2 (1 / 4) (-1 / 4); let d := pt2 (1 / 4) (1 / 4)
  have hab : a ≠ b := pt2_ne1 (by norm_num); have hac : a ≠ c := pt2_ne0 (by norm_num)
  have had : a ≠ d := pt2_ne0 (by norm_num); have hbc : b ≠ c := pt2_ne0 (by norm_num)
  have hbd : b ≠ d := pt2_ne0 (by norm_num); have hcd : c ≠ d := pt2_ne1 (by norm_num)
  have hdiag_not_bnd : μ ≠ {b, c} := by
    rintro rfl
    obtain ⟨_, σ, hσ_eq⟩ :=
      PaperLib.Geometry.SimplicialComplex.mem_boundaryFacets_iff_exists_singleton.mp hμ
    have ht1 :
        ({a, b, c} : Finset (Euc 2)) ∈ PaperLib.Geometry.SimplicialComplex.cofaces K_ex 2 {b, c} :=
      PaperLib.Geometry.SimplicialComplex.mem_cofaces_iff.mpr
        ⟨PaperLib.Geometry.SimplicialComplex.mem_topSimplices_iff.mpr
          ⟨mem_K_ex_faces.mpr ⟨Or.inl Finset.Subset.rfl, Finset.insert_nonempty _ _⟩,
            by simp [hab, hac, hbc]⟩,
          fun v hv ↦ by simp at hv ⊢; tauto⟩
    have ht2 :
        ({b, c, d} : Finset (Euc 2)) ∈ PaperLib.Geometry.SimplicialComplex.cofaces K_ex 2 {b, c} :=
      PaperLib.Geometry.SimplicialComplex.mem_cofaces_iff.mpr
        ⟨PaperLib.Geometry.SimplicialComplex.mem_topSimplices_iff.mpr
          ⟨mem_K_ex_faces.mpr ⟨Or.inr Finset.Subset.rfl, Finset.insert_nonempty _ _⟩,
            by simp [hbc, hbd, hcd]⟩,
          fun v hv ↦ by simp at hv ⊢; tauto⟩
    have hσ1 : ({a, b, c} : Finset (Euc 2)) = σ := by simpa [hσ_eq] using ht1
    have hσ2 : ({b, c, d} : Finset (Euc 2)) = σ := by simpa [hσ_eq] using ht2
    have ha_in : a ∈ ({b, c, d} : Finset (Euc 2)) :=
      (hσ1.trans hσ2.symm) ▸ Finset.mem_insert_self a {b, c}
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
    rcases ha_in with h | h | h <;> [exact hab h; exact hac h; exact had h]
  have hμ_card :=
    (PaperLib.Geometry.SimplicialComplex.mem_codimOneFaces_iff.mp
      (PaperLib.Geometry.SimplicialComplex.mem_boundaryFacets_iff.mp hμ).1).2
  have hins_card : (insert u₀ μ).card = 3 := by rw [Finset.card_insert_of_notMem hu₀_not, hμ_card]
  have hμ_eq : μ = (insert u₀ μ).erase u₀ := (Finset.erase_insert hu₀_not).symm
  have hortho : ∀ p q : Euc 2, p ∈ μ → q ∈ μ → (p 0 - q 0) * N 0 + (p 1 - q 1) * N 1 = 0 := by
    intro p q hp hq
    have h0 := hN p hp q hq
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h0
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using h0
  have heval : ∀ x y : Euc 2,
      inner ℝ N x + inner ℝ N y = (x 0 + y 0) * N 0 + (x 1 + y 1) * N 1 := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]; ring
  rcases (mem_K_ex_faces.mp hins).1 with h1 | h2
  · have hins1 : insert u₀ μ = {a, b, c} :=
      Finset.eq_of_subset_of_card_le h1 (by simp [hab, hac, hbc, hins_card])
    have hu₀_mem : u₀ ∈ ({a, b, c} : Finset (Euc 2)) := hins1 ▸ Finset.mem_insert_self u₀ μ
    rw [hins1] at hμ_eq; subst hμ_eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem
    rcases hu₀_mem with rfl | rfl | rfl
    · exact absurd (by rw [Finset.erase_insert (by simp [hab, hac])]) hdiag_not_bnd
    · have hN0 : N 0 = 0 := by
        have := hortho a c (by simp [hab]) (by simp [hbc.symm])
        simp only [a, c, pt2_apply_zero, pt2_apply_one] at this; linarith
      rw [Finset.mem_erase] at hu₁
      rcases (Finset.mem_insert.mp hu₁.2) with rfl | hu₁'
      · rw [heval]; simp only [b, a, pt2_apply_zero, pt2_apply_one, hN0]; ring
      · rcases (Finset.mem_insert.mp hu₁') with rfl | hu₁''
        · exact absurd rfl hu₁.1
        · rw [Finset.mem_singleton.mp hu₁'', heval]
          simp only [b, c, pt2_apply_zero, pt2_apply_one, hN0]; ring
    · have hN1 : N 1 = 0 := by
        have := hortho a b (by simp [hac]) (by simp [hbc])
        simp only [a, b, pt2_apply_zero, pt2_apply_one] at this; linarith
      rw [Finset.mem_erase] at hu₁
      rcases (Finset.mem_insert.mp hu₁.2) with rfl | hu₁'
      · rw [heval]; simp only [c, a, pt2_apply_zero, pt2_apply_one, hN1]; ring
      · rcases (Finset.mem_insert.mp hu₁') with rfl | hu₁''
        · rw [heval]; simp only [c, b, pt2_apply_zero, pt2_apply_one, hN1]; ring
        · exact absurd (Finset.mem_singleton.mp hu₁'') hu₁.1
  · have hins2 : insert u₀ μ = {b, c, d} :=
      Finset.eq_of_subset_of_card_le h2 (by simp [hbc, hbd, hcd, hins_card])
    have hu₀_mem : u₀ ∈ ({b, c, d} : Finset (Euc 2)) := hins2 ▸ Finset.mem_insert_self u₀ μ
    rw [hins2] at hμ_eq; subst hμ_eq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem
    rcases hu₀_mem with rfl | rfl | rfl
    · have hN1 : N 1 = 0 := by
        have := hortho c d (by simp [hbc.symm]) (by simp [hbd.symm])
        simp only [c, d, pt2_apply_zero, pt2_apply_one] at this; linarith
      rw [Finset.mem_erase] at hu₁
      rcases (Finset.mem_insert.mp hu₁.2) with rfl | hu₁'
      · exact absurd rfl hu₁.1
      · rcases (Finset.mem_insert.mp hu₁') with rfl | hu₁''
        · rw [heval]; simp only [b, c, pt2_apply_zero, pt2_apply_one, hN1]; ring
        · rw [Finset.mem_singleton.mp hu₁'', heval]
          simp only [b, d, pt2_apply_zero, pt2_apply_one, hN1]; ring
    · have hN0 : N 0 = 0 := by
        have := hortho b d (by simp [hbc]) (by simp [hcd.symm])
        simp only [b, d, pt2_apply_zero, pt2_apply_one] at this; linarith
      rw [Finset.mem_erase] at hu₁
      rcases (Finset.mem_insert.mp hu₁.2) with rfl | hu₁'
      · rw [heval]; simp only [c, b, pt2_apply_zero, pt2_apply_one, hN0]; ring
      · rcases (Finset.mem_insert.mp hu₁') with rfl | hu₁''
        · exact absurd rfl hu₁.1
        · rw [Finset.mem_singleton.mp hu₁'', heval]
          simp only [c, d, pt2_apply_zero, pt2_apply_one, hN0]; ring
    · exfalso; apply hdiag_not_bnd
      ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hne
      · rintro (rfl | rfl)
        · exact ⟨hbd, Or.inl rfl⟩
        · exact ⟨hcd, Or.inr (Or.inl rfl)⟩

/-- **Counterexample to literal hyperplane offset sign (`main.tex:329`)**: on `K_ex` at
`x = (0, 1/2) ∈ B² \ |K_ex|`, `{(-1/4, 1/4), (1/4, 1/4)}` belongs to `visibleBoundaryFacets K_ex x`
(using the corrected offset `c = -N · u₁`), whereas the literal offset `c = N · u₁` yields
`N · u₀ + N · u₁ = 0` for every boundary facet of `K_ex` and every tangent-orthogonal normal `N`
(in particular `finsetFacetNormal (insert u₀ μ) u₀`). -/
theorem hyperplane_offset_sign_counterexample :
    let x : Euc 2 := pt2 0 (1 / 2)
    x ∈ Metric.closedBall (0 : Euc 2) 1 \ K_ex.space ∧
    ({pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (1 / 4)} : Finset (Euc 2)) ∈
      visibleBoundaryFacets K_ex x ∧
    (∀ μ ∈ boundaryFacets K_ex 2, ∀ u₀ : Euc 2,
      insert u₀ μ ∈ K_ex.faces → u₀ ∉ μ → ∀ u₁ ∈ μ,
        ∀ N : Euc 2, (∀ v ∈ μ, ∀ w ∈ μ, inner ℝ N (v - w) = 0) →
          inner ℝ N u₀ + inner ℝ N u₁ = 0 ∧
          ¬ ((inner ℝ N u₀ + inner ℝ N u₁) * (inner ℝ N x + inner ℝ N u₁) < 0)) ∧
    (∀ μ ∈ boundaryFacets K_ex 2, ∀ u₀ : Euc 2,
      insert u₀ μ ∈ K_ex.faces → u₀ ∉ μ → ∀ u₁ ∈ μ,
        let N := PaperLib.EuclideanGeometry.finsetFacetNormal (insert u₀ μ) u₀
        ¬ ((inner ℝ N u₀ + inner ℝ N u₁) * (inner ℝ N x + inner ℝ N u₁) < 0)) := by
  intro x
  have hx_ball : x ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by dsimp only [x]; rw [norm_sq_pt2]; norm_num
    nlinarith [norm_nonneg x]
  have hx_not : x ∉ K_ex.space := fun hxK ↦ by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hxK
    have hle : ∀ v ∈ s, v 1 ≤ 1 / 4 := fun v hv ↦ by
      rcases (mem_K_ex_faces.mp hs).1 with h1 | h2
      · have hv' := h1 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl <;> (simp only [pt2_apply_one]; norm_num)
      · have hv' := h2 hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl <;> (simp only [pt2_apply_one]; norm_num)
    obtain ⟨w, hw0, hw1, hwx⟩ := Finset.mem_convexHull'.mp hxs
    have hx1 : x 1 ≤ 1 / 4 := by
      rw [← hwx, WithLp.ofLp_sum, Finset.sum_apply]
      simp_rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      calc ∑ v ∈ s, w v * v 1 ≤ ∑ v ∈ s, w v * (1 / 4) :=
            Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hle v hv) (hw0 v hv)
        _ = 1 / 4 := by rw [← Finset.sum_mul, hw1, one_mul]
    dsimp only [x] at hx1; rw [pt2_apply_one] at hx1; norm_num at hx1
  let μ₀ : Finset (Euc 2) := {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (1 / 4)}
  have h12 : pt2 (-1 / 4 : ℝ) (1 / 4) ≠ pt2 (1 / 4) (1 / 4) := pt2_ne0 (by norm_num)
  have h23 : pt2 (-1 / 4 : ℝ) (1 / 4) ≠ pt2 (1 / 4) (-1 / 4) := pt2_ne0 (by norm_num)
  have h13 : pt2 (1 / 4 : ℝ) (1 / 4) ≠ pt2 (1 / 4) (-1 / 4) := pt2_ne1 (by norm_num)
  have ht₂_face : ({pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)} :
      Finset (Euc 2)) ∈ K_ex.faces :=
    mem_K_ex_faces.mpr ⟨Or.inr Finset.Subset.rfl, Finset.insert_nonempty _ _⟩
  have ht₂_card : ({pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)} :
      Finset (Euc 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23, h12⟩),
      Finset.card_pair h13.symm]
  have hμ₀_bnd : μ₀ ∈ boundaryFacets K_ex 2 := by
    rw [mem_boundaryFacets_iff_existsUnique]
    refine ⟨mem_K_ex_faces.mpr ⟨Or.inr (by intro v hv; simp [μ₀] at hv ⊢; tauto),
      Finset.insert_nonempty _ _⟩, Finset.card_pair h12,
      {pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4), pt2 (1 / 4) (1 / 4)},
      ⟨ht₂_face, ht₂_card, by intro v hv; simp [μ₀] at hv ⊢; tauto⟩, ?_⟩
    rintro τ ⟨hτ, hτ_card, hμτ⟩
    rcases (mem_K_ex_faces.mp hτ).1 with h1 | h2
    · exfalso
      have hmem : pt2 (1 / 4 : ℝ) (1 / 4) ∈
          ({pt2 (-1 / 4) (-1 / 4), pt2 (-1 / 4) (1 / 4), pt2 (1 / 4) (-1 / 4)} : Finset (Euc 2)) :=
        h1 (hμτ (by simp [μ₀]))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact (pt2_ne0 (by norm_num) : pt2 (1 / 4) (1 / 4) ≠ pt2 (-1 / 4) (-1 / 4)) h
      · exact h12.symm h
      · exact h13 h
    · exact Finset.eq_of_subset_of_card_le h2 (by rw [ht₂_card, hτ_card])
  have hμ₀_vis : μ₀ ∈ visibleBoundaryFacets K_ex x := by
    refine ⟨hμ₀_bnd, pt2 (1 / 4) (-1 / 4), pt2 (-1 / 4) (1 / 4), pt2 0 1, by simp [μ₀], ?_, ?_,
      ?_, ?_⟩
    · convert ht₂_face using 1; ext v; simp [μ₀]; tauto
    · rw [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h23.symm, h13.symm⟩
    · intro v hv w hw
      have hv1 : v 1 = 1 / 4 := by
        simp only [μ₀, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> simp
      have hw1 : w 1 = 1 / 4 := by
        simp only [μ₀, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> simp
      rw [show v - w = pt2 (v 0 - w 0) 0 from by ext i; fin_cases i <;> simp [hv1, hw1],
        inner_pt2]; ring
    · rw [show pt2 (1 / 4) (-1 / 4) - pt2 (-1 / 4) (1 / 4) = pt2 (1 / 2) (-1 / 2) from by
          ext i; fin_cases i <;> simp <;> norm_num,
        show x - pt2 (-1 / 4) (1 / 4) = pt2 (1 / 4) (1 / 4) from by
          ext i; fin_cases i <;> simp [x] <;> norm_num,
        inner_pt2, inner_pt2]; norm_num
  have hforall_N : ∀ μ ∈ boundaryFacets K_ex 2, ∀ u₀ : Euc 2,
      insert u₀ μ ∈ K_ex.faces → u₀ ∉ μ → ∀ u₁ ∈ μ,
        ∀ N : Euc 2, (∀ v ∈ μ, ∀ w ∈ μ, inner ℝ N (v - w) = 0) →
          inner ℝ N u₀ + inner ℝ N u₁ = 0 ∧
          ¬ ((inner ℝ N u₀ + inner ℝ N u₁) * (inner ℝ N x + inner ℝ N u₁) < 0) :=
    fun μ hμ u₀ hins hu₀ u₁ hu₁ N hN ↦
      let hsum0 := boundaryFacet_K_ex_ortho_sum hμ hins hu₀ hu₁ hN
      ⟨hsum0, by rw [hsum0, zero_mul]; exact lt_irrefl 0⟩
  refine ⟨⟨hx_ball, hx_not⟩, hμ₀_vis, hforall_N, fun μ hμ u₀ hins hu₀ u₁ hu₁ ↦ ?_⟩
  let N := PaperLib.EuclideanGeometry.finsetFacetNormal (insert u₀ μ) u₀
  have hcard : (insert u₀ μ).card = 2 + 1 := by
    rw [Finset.card_insert_of_notMem hu₀,
      (PaperLib.Geometry.SimplicialComplex.mem_codimOneFaces_iff.mp
        (PaperLib.Geometry.SimplicialComplex.mem_boundaryFacets_iff.mp hμ).1).2]
  have herase : (insert u₀ μ).erase u₀ = μ := Finset.erase_insert hu₀
  exact (hforall_N μ hμ u₀ hins hu₀ u₁ hu₁ N fun v hv w hw ↦
    PaperLib.EuclideanGeometry.inner_finsetFacetNormal_sub_of_mem_affineSpan_erase
      (K_ex.indep hins) hcard (Finset.mem_insert_self u₀ μ)
      (herase.symm ▸ subset_affineSpan ℝ _ hw) (herase.symm ▸ subset_affineSpan ℝ _ hv)).2

end HyperplaneOffsetSign

end Papers.arxiv_2306_00010
