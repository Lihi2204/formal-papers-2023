module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02113.InnerAsymptotics
public import Papers.arxiv_2305_02113.PairSpectrum

/-!
# Facet Quadratic Forms and the Inner John Ellipsoid Maximization Problem

This module evaluates the Euclidean facet norms `‖pairOp n α β γ (triVec ...)‖²` and
`‖pairOp n α β γ (single e 1)‖²`, characterizes containment `pairEllipsoid n α β γ δ ⊆
metricPolytope n`, proves the log-determinant optimization characterization of the inner
Löwner–John ellipsoid of `metricPolytope n`, and establishes a geometric disproof of the
unrepaired problem (omitting `0 ≤ δ ≤ 1`) from Raziel Gartsman and Nati Linial, *On the
Löwner-John Ellipsoids of the Metric Polytope* (`arXiv:2305.02113`), under standard Lean axioms.

## Main declarations

- **Facet norms & support function**: `norm_sq_pairOp_triVec`, `norm_sq_pairOp_single`,
  `inner_le_of_mem_pairEllipsoid`, `exists_mem_pairEllipsoid_inner_eq`.
- **Polytope containment & inner John maximization**: `pairEllipsoid_subset_metricPolytope_iff`,
  `isInnerOptFeasible_iff_pairEllipsoid`, `isInnerOptFeasible_three_iff_pairEllipsoid`,
  `isInnerOptFeasible_three_two_mul_iff`, `isJohnEllipsoid_metricPolytope_iff_eq_opt`,
  `inner_john_maximization_problem`, `inner_john_maximization_problem_four_le`,
  `exists_isUnrepairedInnerFeasible_not_subset_metricPolytope`.

## Source correspondence

Source paper: `arXiv:2305.02113` (`templateArxiv.tex`).
- Lemma 3.3 (`\label{th:maximization_problem}`, lines 379–438): `norm_sq_pairOp_triVec`,
  `norm_sq_pairOp_single`, `pairEllipsoid_subset_metricPolytope_iff`,
  `isJohnEllipsoid_metricPolytope_iff_eq_opt`, `inner_john_maximization_problem`,
  `inner_john_maximization_problem_four_le`.

## Formalization Notes

- **Lemma 3.3 (`\label{th:maximization_problem}`, lines 379–388)**: Dropping `0 ≤ δ ≤ 1` when
  squaring the facet-norm bounds admits feasible tuples whose objective exceeds any real bound `B`
  and whose corresponding `pairEllipsoid` is not contained in `metricPolytope n`
  (`exists_isUnrepairedInnerFeasible_not_subset_metricPolytope`).
-/

namespace Convex.IsEllipsoid
export PaperLib.Convex.IsEllipsoid (center center_eq_of_image_closedBall_eq)
end Convex.IsEllipsoid

public section

open Convex InnerProductSpace MeasureTheory Metric Module Set
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_02113

/-! ### Facet Quadratic Forms and the Inner John Maximization Problem -/

section MaximizationProblem

theorem norm_sq_pairOp_triVec {n : ℕ} (α β γ : ℝ) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ‖pairOp n α β γ (triVec hij hjk hik)‖ ^ 2 = triQuadForm n α β γ := by
  have hn3 : 3 ≤ n := by
    have hcard : ({i, j, k} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk]
    exact hcard ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith⟩
  let c₁ : ℝ := -2 / ((n : ℝ) * ((n : ℝ) - 1)); let t₁ : PairSpace n := c₁ • constVec n 1
  let t₂ : PairSpace n := (-2 / ((n : ℝ) - 2)) • (starVec n j - (2 / (n : ℝ)) • constVec n 1)
  let t₃ : PairSpace n := triVec hij hjk hik - t₁ - t₂
  have ht₁ : t₁ ∈ eigenspaceV1 n := mem_eigenspaceV1_iff.2 ⟨c₁, by simp [t₁, constVec_smul]⟩
  have ht₂ : t₂ ∈ eigenspaceV2 n := by
    rw [mem_eigenspaceV2_iff]
    refine ⟨?_, Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
      (eigenspaceV1_le_starSpan n (mem_eigenspaceV1_iff.2 ⟨2 / (n : ℝ), by simp [constVec_smul]⟩)))⟩
    rw [inner_smul_right, inner_sub_right, constVec_inner_starVec, inner_smul_right,
      real_inner_self_eq_norm_sq, norm_sq_constVec, choose_two_cast]; field_simp; ring
  have ht₃ : t₃ ∈ eigenspaceV3 n := by
    rw [mem_eigenspaceV3_iff]; intro r
    have htr : ⟪starVec n r, triVec hij hjk hik⟫_ℝ = if r = j then -2 else 0 := by
      rw [real_inner_comm, triVec_inner, starVec_apply, starVec_apply, starVec_apply]
      by_cases hri : r = i <;> by_cases hrj : r = j <;> by_cases hrk : r = k <;>
        simp [mkPair_val, hri, hrj, hrk, hij, hjk, hik, Ne.symm] <;> norm_num
    have ht1r : ⟪starVec n r, t₁⟫_ℝ = c₁ * ((n : ℝ) - 1) := by
      rw [inner_smul_right, starVec_inner_constVec, one_mul]
    have ht2r : ⟪starVec n r, t₂⟫_ℝ = (-2 / ((n : ℝ) - 2)) *
        ((if r = j then (n : ℝ) - 1 else 1) - (2 / (n : ℝ)) * ((n : ℝ) - 1)) := by
      rw [inner_smul_right, inner_sub_right, starVec_inner, inner_smul_right,
        starVec_inner_constVec, one_mul]
    rw [inner_sub_right, inner_sub_right, htr, ht1r, ht2r]
    by_cases hrj : r = j <;> simp [c₁, hrj] <;> field_simp <;> ring
  have ht_eq : triVec hij hjk hik = t₁ + t₂ + t₃ := by simp only [t₃]; abel
  have hnorm_t1 : ‖t₁‖ ^ 2 = tw1 n := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_constVec, choose_two_cast, tw1_def]
    simp only [c₁]; field_simp
  have hnorm_t2 : ‖t₂‖ ^ 2 = tw2 n := by
    have hsub_sq : ‖starVec n j - (2 / (n : ℝ)) • constVec n 1‖ ^ 2 =
        ((n : ℝ) - 1) * ((n : ℝ) - 2) / (n : ℝ) := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        starVec_inner, inner_smul_right, starVec_inner_constVec, one_mul,
        real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_constVec,
        choose_two_cast]; simp only [↓reduceIte]; field_simp; ring
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsub_sq, tw2_def]; field_simp; ring
  have hnorm_t3 : ‖t₃‖ ^ 2 = tw3 n := by
    have h3 : ‖triVec hij hjk hik‖ ^ 2 = 3 := norm_sq_triVec hij hjk hik
    rw [ht_eq, norm_sq_eq_of_decomp ht₁ ht₂ ht₃, hnorm_t1, hnorm_t2] at h3
    linarith [show 3 - tw1 n - tw2 n = tw3 n by rw [tw1_def, tw2_def, tw3_def]; field_simp; ring]
  conv_lhs => rw [ht_eq]
  rw [norm_sq_pairOp_eq_of_decomp α β γ ht₁ ht₂ ht₃, hnorm_t1, hnorm_t2, hnorm_t3,
    triQuadForm_eq_sum_sq hn3]; ring

theorem norm_sq_pairOp_single {n : ℕ} (α β γ : ℝ) (e : UnorderedPair n) :
    ‖pairOp n α β γ (EuclideanSpace.single e 1)‖ ^ 2 = diamQuadForm n α β γ := by
  obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  have hn2 : 2 ≤ n := (mkPair hij).2 ▸ (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  obtain rfl | hn3 := eq_or_lt_of_le hn2
  · have huniv : (Finset.univ : Finset (UnorderedPair 2)) = {mkPair hij} := by
      ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext ((Finset.eq_univ_of_card f.1 (by simp [f.2])).trans
        (Finset.eq_univ_of_card (mkPair hij).1 (by simp [mkPair_val, Finset.card_pair hij])).symm)
    rw [EuclideanSpace.norm_sq_eq]; simp only [pairOp_single_apply, mul_one]
    rw [huniv, Finset.sum_singleton, pairMatrix_diag, Real.norm_eq_abs, sq_abs, diamQuadForm_def]
    norm_num
  · have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have ⟨h0, h1, h2⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (n : ℝ) - 2 ≠ 0 :=
      ⟨by linarith, by linarith, by linarith⟩
    let c₁ : ℝ := 2 / ((n : ℝ) * ((n : ℝ) - 1))
    let u : PairSpace n := EuclideanSpace.single (mkPair hij) 1
    let u₁ : PairSpace n := c₁ • constVec n 1
    let u₂ : PairSpace n :=
      (1 / ((n : ℝ) - 2)) • (starVec n i + starVec n j - (4 / (n : ℝ)) • constVec n 1)
    let u₃ : PairSpace n := u - u₁ - u₂
    have hu₁ : u₁ ∈ eigenspaceV1 n := mem_eigenspaceV1_iff.2 ⟨c₁, by simp [u₁, constVec_smul]⟩
    have hu₂ : u₂ ∈ eigenspaceV2 n := by
      rw [mem_eigenspaceV2_iff]
      refine ⟨?_, Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _
        (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩))
        (eigenspaceV1_le_starSpan n
          (mem_eigenspaceV1_iff.2 ⟨4 / (n : ℝ), by simp [constVec_smul]⟩)))⟩
      rw [inner_smul_right, inner_sub_right, inner_add_right, constVec_inner_starVec,
        constVec_inner_starVec, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_constVec,
        choose_two_cast]; field_simp; ring
    have hu₃ : u₃ ∈ eigenspaceV3 n := by
      rw [mem_eigenspaceV3_iff]; intro r
      have hur : ⟪starVec n r, u⟫_ℝ = if r = i ∨ r = j then 1 else 0 := by
        rw [EuclideanSpace.inner_single_right, starVec_apply]; simp [mkPair_val]
      have hu1r : ⟪starVec n r, u₁⟫_ℝ = c₁ * ((n : ℝ) - 1) := by
        rw [inner_smul_right, starVec_inner_constVec, one_mul]
      have hu2r : ⟪starVec n r, u₂⟫_ℝ = (1 / ((n : ℝ) - 2)) * ((if r = i then (n : ℝ) - 1 else 1) +
          (if r = j then (n : ℝ) - 1 else 1) - (4 / (n : ℝ)) * ((n : ℝ) - 1)) := by
        rw [inner_smul_right, inner_sub_right, inner_add_right, starVec_inner, starVec_inner,
          inner_smul_right, starVec_inner_constVec, one_mul]
      rw [inner_sub_right, inner_sub_right, hur, hu1r, hu2r]
      by_cases hri : r = i <;> by_cases hrj : r = j
      · exact absurd (hri.symm.trans hrj) hij
      · subst hri; simp [c₁, hij]; field_simp; ring
      · subst hrj; simp [c₁, hij.symm]; field_simp; ring
      · simp [c₁, hri, hrj]; field_simp; ring
    have hu_eq : u = u₁ + u₂ + u₃ := by simp only [u₃]; abel
    have hnorm_u1 : ‖u₁‖ ^ 2 = ew1 n := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_constVec, choose_two_cast, ew1_def]
      simp only [c₁]; field_simp
    have hnorm_u2 : ‖u₂‖ ^ 2 = ew2 n := by
      have hsij_sq : ‖starVec n i + starVec n j‖ ^ 2 = 2 * (n : ℝ) := by
        rw [norm_add_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          starVec_inner, starVec_inner, starVec_inner]; simp [hij]; ring
      have hsij_c : ⟪starVec n i + starVec n j, (4 / (n : ℝ)) • constVec n 1⟫_ℝ =
          8 * ((n : ℝ) - 1) / (n : ℝ) := by
        rw [inner_smul_right, inner_add_left, starVec_inner_constVec, starVec_inner_constVec]
        field_simp; ring
      have hsub_sq : ‖starVec n i + starVec n j - (4 / (n : ℝ)) • constVec n 1‖ ^ 2 =
          2 * ((n : ℝ) - 2) ^ 2 / (n : ℝ) := by
        rw [norm_sub_sq_real, hsij_sq, hsij_c, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          norm_sq_constVec, choose_two_cast]; field_simp; ring
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hsub_sq, ew2_def]; field_simp
    have hnorm_u3 : ‖u₃‖ ^ 2 = ew3 n := by
      have h1u : ‖u‖ ^ 2 = 1 := by simp [u]
      rw [hu_eq, norm_sq_eq_of_decomp hu₁ hu₂ hu₃, hnorm_u1, hnorm_u2] at h1u
      linarith [show 1 - ew1 n - ew2 n = ew3 n by rw [ew1_def, ew2_def, ew3_def]; field_simp; ring]
    conv_lhs => rw [show EuclideanSpace.single (mkPair hij) 1 = u₁ + u₂ + u₃ from hu_eq]
    rw [norm_sq_pairOp_eq_of_decomp α β γ hu₁ hu₂ hu₃, hnorm_u1, hnorm_u2, hnorm_u3,
      diamQuadForm_eq_sum_sq hn3]; ring

theorem inner_le_of_mem_pairEllipsoid (n : ℕ) (α β γ δ : ℝ) (w : PairSpace n)
    {y : PairSpace n} (hy : y ∈ pairEllipsoid n α β γ δ) :
    ⟪w, y⟫_ℝ ≤ ⟪w, constVec n δ⟫_ℝ + ‖pairOp n α β γ w‖ := by
  obtain ⟨x, hx, rfl⟩ := mem_pairEllipsoid_iff.1 hy
  rw [inner_add_right, ← (pairOp_isSymmetric n α β γ) w x]
  linarith [real_inner_le_norm (pairOp n α β γ w) x,
    mul_le_of_le_one_right (norm_nonneg (pairOp n α β γ w)) hx]

theorem exists_mem_pairEllipsoid_inner_eq (n : ℕ) (α β γ δ : ℝ) (w : PairSpace n) :
    ∃ y ∈ pairEllipsoid n α β γ δ, ⟪w, y⟫_ℝ = ⟪w, constVec n δ⟫_ℝ + ‖pairOp n α β γ w‖ := by
  by_cases hw : pairOp n α β γ w = 0
  · refine ⟨constVec n δ, mem_pairEllipsoid_iff.2 ⟨0, by simp⟩, by simp [hw]⟩
  · have hpos : 0 < ‖pairOp n α β γ w‖ := norm_pos_iff.2 hw
    refine ⟨pairOp n α β γ (‖pairOp n α β γ w‖⁻¹ • pairOp n α β γ w) + constVec n δ,
      mem_pairEllipsoid_iff.2 ⟨_, ?_, rfl⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [inner_add_right, ← (pairOp_isSymmetric n α β γ) w _, inner_smul_right,
        real_inner_self_eq_norm_sq, inv_mul_eq_div, sq, mul_div_cancel_right₀ _ hpos.ne']; ring

private theorem forall_mem_pairEllipsoid_inner_le_iff (n : ℕ) (α β γ δ : ℝ) (w : PairSpace n)
    (b : ℝ) : (∀ y ∈ pairEllipsoid n α β γ δ, ⟪w, y⟫_ℝ ≤ b) ↔
      ‖pairOp n α β γ w‖ ≤ b - ⟪w, constVec n δ⟫_ℝ :=
  ⟨fun h ↦ by
      obtain ⟨y, hy, heq⟩ := exists_mem_pairEllipsoid_inner_eq n α β γ δ w; linarith [h y hy],
   fun h y hy ↦ by linarith [inner_le_of_mem_pairEllipsoid n α β γ δ w hy]⟩

/-- Containment `pairEllipsoid n α β γ δ ⊆ metricPolytope n` (`3 ≤ n`) holds iff `0 ≤ δ ≤ 1`,
`triQuadForm n α β γ ≤ δ ^ 2`, and `diamQuadForm n α β γ ≤ (1 - δ) ^ 2`. -/
theorem pairEllipsoid_subset_metricPolytope_iff {n : ℕ} (hn : 3 ≤ n) (α β γ δ : ℝ) :
    pairEllipsoid n α β γ δ ⊆ metricPolytope n ↔
      0 ≤ δ ∧ δ ≤ 1 ∧ triQuadForm n α β γ ≤ δ ^ 2 ∧ diamQuadForm n α β γ ≤ (1 - δ) ^ 2 := by
  have hsub : pairEllipsoid n α β γ δ ⊆ metricPolytope n ↔
      (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        ∀ y ∈ pairEllipsoid n α β γ δ, ⟪triVec hij hjk hik, y⟫_ℝ ≤ 0) ∧
      (∀ e : UnorderedPair n, ∀ y ∈ pairEllipsoid n α β γ δ,
        ⟪EuclideanSpace.single e 1, y⟫_ℝ ≤ 1) :=
    ⟨fun h ↦ ⟨fun i j k hij hjk hik y hy ↦ ((mem_metricPolytope_iff_tri_le_one hn).1 (h hy)).1
        i j k hij hjk hik, fun e y hy ↦ by
        simpa [EuclideanSpace.inner_single_left] using
          ((mem_metricPolytope_iff_tri_le_one hn).1 (h hy)).2 e⟩,
     fun ⟨htri, hdiam⟩ y hy ↦ (mem_metricPolytope_iff_tri_le_one hn).2
        ⟨fun i j k hij hjk hik ↦ htri i j k hij hjk hik y hy,
         fun e ↦ by simpa [EuclideanSpace.inner_single_left] using hdiam e y hy⟩⟩
  rw [hsub]; simp_rw [forall_mem_pairEllipsoid_inner_le_iff]
  simp only [triVec_inner_constVec, sub_neg_eq_add, zero_add,
    EuclideanSpace.inner_single_left, conj_trivial, one_mul, constVec_apply]
  have htri_iff {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      ‖pairOp n α β γ (triVec hij hjk hik)‖ ≤ δ ↔ 0 ≤ δ ∧ triQuadForm n α β γ ≤ δ ^ 2 := by
    rw [← norm_sq_pairOp_triVec α β γ hij hjk hik]
    have hnn := norm_nonneg (pairOp n α β γ (triVec hij hjk hik))
    exact ⟨fun h ↦ ⟨hnn.trans h, by nlinarith⟩, fun ⟨_, _⟩ ↦ by nlinarith⟩
  have hdiam_iff (e : UnorderedPair n) :
      ‖pairOp n α β γ (EuclideanSpace.single e 1)‖ ≤ 1 - δ ↔
        δ ≤ 1 ∧ diamQuadForm n α β γ ≤ (1 - δ) ^ 2 := by
    rw [← norm_sq_pairOp_single α β γ e]
    have hnn := norm_nonneg (pairOp n α β γ (EuclideanSpace.single e 1))
    exact ⟨fun h ↦ ⟨by linarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ by nlinarith⟩
  let p₀ : Fin n := ⟨0, by omega⟩; let p₁ : Fin n := ⟨1, by omega⟩; let p₂ : Fin n := ⟨2, by omega⟩
  have h01 : p₀ ≠ p₁ := by simp [p₀, p₁, Fin.ext_iff]
  have h12 : p₁ ≠ p₂ := by simp [p₁, p₂, Fin.ext_iff]
  have h02 : p₀ ≠ p₂ := by simp [p₀, p₂, Fin.ext_iff]
  exact ⟨fun ⟨htri, hdiam⟩ ↦ ⟨((htri_iff h01 h12 h02).1 (htri p₀ p₁ p₂ h01 h12 h02)).1,
      ((hdiam_iff (mkPair h01)).1 (hdiam (mkPair h01))).1,
      ((htri_iff h01 h12 h02).1 (htri p₀ p₁ p₂ h01 h12 h02)).2,
      ((hdiam_iff (mkPair h01)).1 (hdiam (mkPair h01))).2⟩,
    fun ⟨h0, h1, htsq, hdsq⟩ ↦ ⟨fun _ _ _ hij hjk hik ↦ (htri_iff hij hjk hik).2 ⟨h0, htsq⟩,
      fun e ↦ (hdiam_iff e).2 ⟨h1, hdsq⟩⟩⟩

theorem isInnerOptFeasible_iff_pairEllipsoid {n : ℕ} (hn : 4 ≤ n) (α β γ δ : ℝ) :
    IsInnerOptFeasible n α β γ δ ↔
      (∀ x ≠ 0, 0 < ⟪x, pairOp n α β γ x⟫_ℝ) ∧ pairEllipsoid n α β γ δ ⊆ metricPolytope n := by
  rw [isInnerOptFeasible_iff, isUnrepairedInnerFeasible_iff,
    pairOp_posDef_iff_of_four_le hn, pairEllipsoid_subset_metricPolytope_iff (by omega)]; tauto

theorem isInnerOptFeasible_three_iff_pairEllipsoid (α β γ δ : ℝ) :
    IsInnerOptFeasible 3 α β γ δ ↔
      (∀ x ≠ 0, 0 < ⟪x, pairOp 3 α β γ x⟫_ℝ) ∧ 0 < eigVal3 α β γ ∧
        pairEllipsoid 3 α β γ δ ⊆ metricPolytope 3 := by
  rw [isInnerOptFeasible_iff, isUnrepairedInnerFeasible_iff,
    pairOp_posDef_iff le_rfl, pairEllipsoid_subset_metricPolytope_iff le_rfl]
  exact ⟨fun ⟨h0, h1, he1, he2, he3, ht, hd⟩ ↦
      ⟨⟨he1, he2, fun hn4 ↦ by omega⟩, he3, h0, h1, ht, hd⟩,
    fun ⟨⟨he1, he2, _⟩, he3, h0, h1, ht, hd⟩ ↦ ⟨h0, h1, he1, he2, he3, ht, hd⟩⟩

theorem isInnerOptFeasible_three_two_mul_iff (α β γ δ : ℝ) :
    ((∀ x ≠ 0, 0 < ⟪x, pairOp 3 α β γ x⟫_ℝ) ∧ pairEllipsoid 3 α β γ δ ⊆ metricPolytope 3) ↔
      IsInnerOptFeasible 3 α β (2 * β) δ := by
  rw [pairOp_three_eq α β γ (2 * β), pairEllipsoid_three_eq α β γ (2 * β),
    isInnerOptFeasible_three_iff_pairEllipsoid]
  refine ⟨fun ⟨hpos, hsub⟩ ↦ ⟨hpos, ?_, hsub⟩, fun ⟨hpos, _, hsub⟩ ↦ ⟨hpos, hsub⟩⟩
  obtain ⟨he1, he2, -⟩ := (pairOp_posDef_iff le_rfl α β (2 * β)).1 hpos
  have ha := alpha_eq_eigVal_three α β (2 * β); rw [eigVal3_def]; linarith

/-- **Explicit John ellipsoid characterization for `metricPolytope n`.** -/
theorem isJohnEllipsoid_metricPolytope_iff_eq_opt {n : ℕ} (hn : 3 ≤ n) (E : Set (PairSpace n)) :
    IsJohnEllipsoid (metricPolytope n) E ↔
      E = pairEllipsoid n (optAlpha n) (optBeta n) (optGamma n) (optDelta n) := by
  obtain ⟨h0_opt, h1_opt, hU_opt⟩ := isInnerOptFeasible_iff.1 (isInnerOptFeasible_opt hn)
  obtain ⟨h1_opt_pos, h2_opt_pos, h3_opt_pos, htri_opt, hdiam_opt⟩ :=
    isUnrepairedInnerFeasible_iff.1 hU_opt
  have hopt_ell := isEllipsoid_pairEllipsoid hn (optAlpha n) (optBeta n) (optGamma n) (optDelta n)
    h1_opt_pos.ne' h2_opt_pos.ne' (fun _ ↦ h3_opt_pos.ne')
  have hopt_sub := (pairEllipsoid_subset_metricPolytope_iff hn (optAlpha n) (optBeta n)
    (optGamma n) (optDelta n)).2 ⟨h0_opt, h1_opt, htri_opt, hdiam_opt⟩
  have hopt_vol := volumeReal_pairEllipsoid hn (δ := optDelta n) h1_opt_pos h2_opt_pos
    (fun _ ↦ h3_opt_pos)
  have hball_pos := isEllipsoid_closedBall_one.measureReal_pos (volume : Measure (PairSpace n))
  have hfwd : ∀ S : Set (PairSpace n), IsJohnEllipsoid (metricPolytope n) S →
      S = pairEllipsoid n (optAlpha n) (optBeta n) (optGamma n) (optDelta n) := fun S hS ↦ by
    obtain ⟨α, β, γ, δ, -, hpos, hγ3, rfl⟩ := johnEllipsoid_metricPolytope_form hn hS
    have hfeas : IsInnerOptFeasible n α β γ δ := by
      obtain ⟨he1, he2, he3imp⟩ := (pairOp_posDef_iff hn α β γ).1 hpos
      have he3 : 0 < eigVal3 α β γ := by
        obtain rfl | hn4 := eq_or_lt_of_le hn
        · rw [hγ3 rfl] at he1 he2 ⊢
          rw [eigVal3_def, show α - 2 * β + 2 * β = α by ring, alpha_eq_eigVal_three α β (2 * β)]
          linarith
        · exact he3imp hn4
      obtain ⟨h0, h1, htsq, hdsq⟩ :=
        (pairEllipsoid_subset_metricPolytope_iff hn α β γ δ).1 hS.subset
      exact isInnerOptFeasible_iff.2
        ⟨h0, h1, isUnrepairedInnerFeasible_iff.2 ⟨he1, he2, he3, htsq, hdsq⟩⟩
    obtain ⟨-, -, hU_S⟩ := isInnerOptFeasible_iff.1 hfeas
    obtain ⟨he1_S, he2_S, he3_S, -, -⟩ := isUnrepairedInnerFeasible_iff.1 hU_S
    have hvol_max := (isJohnEllipsoid_iff_maximal_volume volume (metricPolytope n)
      (pairEllipsoid n α β γ δ)).1 hS |>.2.2 _ hopt_ell hopt_sub
    have hvol_S := volumeReal_pairEllipsoid hn (δ := δ) he1_S he2_S (fun _ ↦ he3_S)
    rw [hopt_vol, hvol_S, mul_le_mul_iff_left₀ hball_pos] at hvol_max
    have hdet_eq := le_antisymm (innerDetProd_le_opt hn hfeas) hvol_max
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · have hlog_eq : innerLogDetObj 3 α β γ =
          innerLogDetObj 3 (optAlpha 3) (optBeta 3) (optGamma 3) := by
        rw [innerLogDetObj_def, innerLogDetObj_def, hdet_eq]
      obtain ⟨rfl, rfl, rfl⟩ := eq_opt_three_of_innerLogDetObj_eq hfeas hlog_eq
      exact pairEllipsoid_three_eq _ _ _ _ _
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_opt_of_innerDetProd_eq hn4 hfeas hdet_eq; rfl
  refine ⟨hfwd E, fun hE ↦ ?_⟩
  obtain ⟨E₀, hE₀⟩ := exists_isJohnEllipsoid (isCompact_metricPolytope n)
    (isConvexBody_metricPolytope hn).nonempty_interior
  rw [hE, ← hfwd E₀ hE₀]; exact hE₀

/-- Characterization of the inner John ellipsoid via the repaired log-det optimization problem. -/
theorem inner_john_maximization_problem {n : ℕ} (hn : 3 ≤ n) (E : Set (PairSpace n)) :
    IsJohnEllipsoid (metricPolytope n) E ↔
      ∃ α β γ δ : ℝ, E = pairEllipsoid n α β γ δ ∧ IsInnerOptFeasible n α β γ δ ∧
        ∀ α' β' γ' δ' : ℝ, IsInnerOptFeasible n α' β' γ' δ' →
          innerLogDetObj n α' β' γ' ≤ innerLogDetObj n α β γ := by
  constructor
  · intro hE; rw [isJohnEllipsoid_metricPolytope_iff_eq_opt hn] at hE
    exact ⟨optAlpha n, optBeta n, optGamma n, optDelta n, hE, isInnerOptFeasible_opt hn,
      fun _ _ _ _ hfeas' ↦ innerLogDetObj_le_opt hn hfeas'⟩
  · rintro ⟨α, β, γ, δ, rfl, hfeas, hmax⟩
    have hlog_eq := le_antisymm (innerLogDetObj_le_opt hn hfeas)
      (hmax _ _ _ _ (isInnerOptFeasible_opt hn))
    rw [isJohnEllipsoid_metricPolytope_iff_eq_opt hn]
    obtain rfl | hn4 := eq_or_lt_of_le hn
    · obtain ⟨rfl, rfl, rfl⟩ := eq_opt_three_of_innerLogDetObj_eq hfeas hlog_eq
      exact pairEllipsoid_three_eq _ _ _ _ _
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_opt_of_innerLogDetObj_eq hn4 hfeas hlog_eq; rfl

theorem inner_john_maximization_problem_four_le {n : ℕ} (hn : 4 ≤ n) (α β γ δ : ℝ) :
    (IsJohnEllipsoid (metricPolytope n) (pairEllipsoid n α β γ δ) ∧
        ∀ x ≠ 0, 0 < ⟪x, pairOp n α β γ x⟫_ℝ) ↔
      IsInnerOptFeasible n α β γ δ ∧
        ∀ α' β' γ' δ' : ℝ, IsInnerOptFeasible n α' β' γ' δ' →
          innerLogDetObj n α' β' γ' ≤ innerLogDetObj n α β γ := by
  constructor
  · rintro ⟨hE, hpos⟩
    have hfeas := (isInnerOptFeasible_iff_pairEllipsoid hn α β γ δ).2 ⟨hpos, hE.subset⟩
    have hopt := isInnerOptFeasible_opt (by omega : 3 ≤ n)
    obtain ⟨-, -, hU_f⟩ := isInnerOptFeasible_iff.1 hfeas
    obtain ⟨hf1, hf2, hf3, -, -⟩ := isUnrepairedInnerFeasible_iff.1 hU_f
    obtain ⟨-, -, hU_o⟩ := isInnerOptFeasible_iff.1 hopt
    obtain ⟨ho1, ho2, ho3, -, -⟩ := isUnrepairedInnerFeasible_iff.1 hU_o
    have hvol :=
      congrArg volume.real ((isJohnEllipsoid_metricPolytope_iff_eq_opt (by omega) _).1 hE)
    rw [volumeReal_pairEllipsoid (by omega) hf1 hf2 (fun _ ↦ hf3),
      volumeReal_pairEllipsoid (by omega) ho1 ho2 (fun _ ↦ ho3)] at hvol
    have hball_pos := isEllipsoid_closedBall_one.measureReal_pos (volume : Measure (PairSpace n))
    have hdet_eq := (mul_left_inj' hball_pos.ne').1 hvol
    refine ⟨hfeas, fun α' β' γ' δ' hfeas' ↦ ?_⟩
    conv_rhs => rw [innerLogDetObj_def, hdet_eq, ← innerLogDetObj_def]
    exact innerLogDetObj_le_opt (by omega) hfeas'
  · rintro ⟨hfeas, hmax⟩
    exact ⟨(inner_john_maximization_problem (by omega) _).2 ⟨α, β, γ, δ, rfl, hfeas, hmax⟩,
      ((isInnerOptFeasible_iff_pairEllipsoid hn α β γ δ).1 hfeas).1⟩

/-- **Erratum 2 geometric refutation**: dropping `0 ≤ δ ≤ 1` makes `innerLogDetObj` unbounded,
and sufficiently large objective witnesses fail containment in `metricPolytope n`. -/
theorem exists_isUnrepairedInnerFeasible_not_subset_metricPolytope {n : ℕ} (hn : 3 ≤ n) (B : ℝ) :
    ∃ α β γ δ : ℝ, IsUnrepairedInnerFeasible n α β γ δ ∧ B < innerLogDetObj n α β γ ∧
      ¬ pairEllipsoid n α β γ δ ⊆ metricPolytope n := by
  let B' := max B (innerLogDetObj n (optAlpha n) (optBeta n) (optGamma n))
  obtain ⟨α, β, γ, δ, hfeas, hgt⟩ := unbounded_innerLogDetObj_of_isUnrepairedInnerFeasible hn B'
  refine ⟨α, β, γ, δ, hfeas, lt_of_le_of_lt (le_max_left _ _) hgt, fun hsub ↦ ?_⟩
  obtain ⟨h0, h1, -, -⟩ := (pairEllipsoid_subset_metricPolytope_iff hn α β γ δ).1 hsub
  have hopt_le := innerLogDetObj_le_opt hn (isInnerOptFeasible_iff.2 ⟨h0, h1, hfeas⟩)
  have hge := lt_of_le_of_lt (le_max_right B _) hgt; linarith
end MaximizationProblem

/-! ### Canonical Inner Löwner–John Ellipsoid Objects -/

section CanonicalInnerEllipsoid

/-- Optimal `S_n`-invariant pair matrix `A_n` of the inner Löwner–John ellipsoid of `M_n`. -/
noncomputable def innerMatrix (n : ℕ) : Matrix (UnorderedPair n) (UnorderedPair n) ℝ :=
  pairMatrix n (optAlpha n) (optBeta n) (optGamma n)

/-- Definitional unfolding of `innerMatrix`. -/
theorem innerMatrix_def (n : ℕ) :
    innerMatrix n = pairMatrix n (optAlpha n) (optBeta n) (optGamma n) := by rfl

/-- Optimal symmetric linear operator `A_n` on `PairSpace n` for the inner ellipsoid of `M_n`. -/
noncomputable def innerOp (n : ℕ) : PairSpace n →ₗ[ℝ] PairSpace n :=
  pairOp n (optAlpha n) (optBeta n) (optGamma n)

/-- Definitional unfolding of `innerOp`. -/
theorem innerOp_def (n : ℕ) :
    innerOp n = pairOp n (optAlpha n) (optBeta n) (optGamma n) := by rfl

/-- Optimal constant center vector `c_n = (δ_n, ..., δ_n)` of the inner ellipsoid of `M_n`. -/
noncomputable def innerCenter (n : ℕ) : PairSpace n :=
  constVec n (optDelta n)

/-- Definitional unfolding of `innerCenter`. -/
theorem innerCenter_def (n : ℕ) : innerCenter n = constVec n (optDelta n) := by rfl

/-- Coordinate evaluation of `innerCenter`. -/
@[simp, grind =]
theorem innerCenter_apply (n : ℕ) (e : UnorderedPair n) :
    (innerCenter n).ofLp e = optDelta n := by rw [innerCenter_def, constVec_apply]

/-- The inner Löwner–John ellipsoid `E_n = A_n B + c_n` of `metricPolytope n`. -/
noncomputable def innerEllipsoid (n : ℕ) : Set (PairSpace n) :=
  pairEllipsoid n (optAlpha n) (optBeta n) (optGamma n) (optDelta n)

/-- Definitional unfolding of `innerEllipsoid`. -/
theorem innerEllipsoid_def (n : ℕ) :
    innerEllipsoid n = pairEllipsoid n (optAlpha n) (optBeta n) (optGamma n) (optDelta n) := by
  rfl

/-- Invertible linear equivalence induced by `innerOp n` for `3 ≤ n`. -/
noncomputable def innerOpEquiv {n : ℕ} (hn : 3 ≤ n) : PairSpace n ≃ₗ[ℝ] PairSpace n :=
  pairOpEquiv hn (optAlpha n) (optBeta n) (optGamma n)
    (by rw [eigVal1_opt hn]; exact (optEig1_pos hn).ne')
    (by rw [eigVal2_opt hn]; exact (optEig2_pos hn).ne')
    (fun _ ↦ by rw [eigVal3_opt hn]; exact (optEig3_pos hn).ne')

/-- Application of `innerOpEquiv` agrees with `innerOp`. -/
@[simp]
theorem innerOpEquiv_apply {n : ℕ} (hn : 3 ≤ n) (x : PairSpace n) :
    innerOpEquiv hn x = innerOp n x := by
  dsimp only [innerOpEquiv]
  rw [pairOpEquiv_apply, innerOp_def]

/-- For `3 ≤ n`, `innerEllipsoid n` is the inner Löwner–John ellipsoid of `metricPolytope n`. -/
theorem isJohnEllipsoid_metricPolytope_innerEllipsoid {n : ℕ} (hn : 3 ≤ n) :
    IsJohnEllipsoid (metricPolytope n) (innerEllipsoid n) := by
  rw [innerEllipsoid_def]
  exact (isJohnEllipsoid_metricPolytope_iff_eq_opt hn _).2 rfl

/-- For `3 ≤ n`, `innerEllipsoid n` is an affine ellipsoid. -/
theorem isEllipsoid_innerEllipsoid {n : ℕ} (hn : 3 ≤ n) : IsEllipsoid (innerEllipsoid n) :=
  (isJohnEllipsoid_metricPolytope_innerEllipsoid hn).isEllipsoid

/-- For `3 ≤ n`, `innerEllipsoid n` is contained in `metricPolytope n`. -/
theorem innerEllipsoid_subset_metricPolytope {n : ℕ} (hn : 3 ≤ n) :
    innerEllipsoid n ⊆ metricPolytope n :=
  (isJohnEllipsoid_metricPolytope_innerEllipsoid hn).subset

/-- Image representation of `innerEllipsoid n` via `innerOpEquiv` and `innerCenter`. -/
theorem innerEllipsoid_eq_image_innerOpEquiv {n : ℕ} (hn : 3 ≤ n) :
    innerEllipsoid n =
      (fun x ↦ innerOpEquiv hn x + innerCenter n) '' closedBall (0 : PairSpace n) 1 := by
  simp [innerEllipsoid_def, pairEllipsoid_def, innerOp_def, innerCenter_def]

/-- For `3 ≤ n`, the canonical ellipsoid center of `innerEllipsoid n` is `innerCenter n`. -/
@[simp]
theorem center_innerEllipsoid {n : ℕ} (hn : 3 ≤ n) :
    (isEllipsoid_innerEllipsoid hn).center = innerCenter n := by
  let e : PairSpace n ≃ᵃ[ℝ] PairSpace n :=
    (innerOpEquiv hn).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (PairSpace n) (innerCenter n))
  have he_apply (x : PairSpace n) : e x = innerOpEquiv hn x + innerCenter n := add_comm _ _
  have he_img : e '' closedBall (0 : PairSpace n) 1 = innerEllipsoid n := by
    rw [innerEllipsoid_eq_image_innerOpEquiv hn]; congr 1; exact funext he_apply
  simpa [he_apply] using (isEllipsoid_innerEllipsoid hn).center_eq_of_image_closedBall_eq he_img

end CanonicalInnerEllipsoid

end Papers.arxiv_2305_02113
