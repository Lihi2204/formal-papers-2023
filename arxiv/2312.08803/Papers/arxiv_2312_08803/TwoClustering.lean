module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08803.Prelims
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Number of Separators for $2$-MinSumRadius in $\mathbb{R}^d$ and $\mathbb{R}^2$

This module proves the two-cluster separator theorems of Section 3 of Abrahamsen, de Berg, Meijer,
Nusser, and Theocharous, *"Clustering with Few Disks to Minimize the Sum of Radii"*
(`arXiv:2312.08803`, `main.tex` L249–256, L272–340, L356–405):

* `exists_hyperplane_separates_of_antipodal_mem`: if `q ∈ MEB(A)`, `q* ∈ MEB(B)`, and
  `r(A) + r(B) < R`, then a hyperplane orthogonal to `d(q)` separates `A` and `B`.
* `exists_optimal_twoClustering_separated_Rd`: **Lemma 4** (,
  `main.tex:334–340`, generalized to any defining subset `Q ⊆ P` with `meb Q = meb P`) — there
  exists an optimal 2-MinSumRadius clustering `C` of `P ⊂ ℝ^d` (`d ≥ 1`), a point `q ∈ Q`, and a
  hyperplane `H` orthogonal to `d(q)` separating `C 0` and `C 1`.
* `exists_optimal_twoClustering_separated_plane`: **Lemma 3** (,
  `main.tex:249–256`) — the planar specialization ($d = 2$) for a defining triple `p₁, p₂, p₃ ∈ P`
  (with possibly `p₂ = p₃`).
-/

public section

namespace Papers.arxiv_2312_08803

open scoped RealInnerProductSpace

section TwoClustering

variable {d : ℕ}

/-- Projection separation helper along a diameter `d(q)`: if `q` lies on the sphere `S(c, R)`
(`R > 0`), `q ∈ meb A`, `antipodal c q ∈ meb B`, and `mebRadius A + mebRadius B < R`, then there
is a hyperplane with normal `c - q` (hence orthogonal to `d(q)`) separating `A` and `B`. -/
theorem exists_hyperplane_separates_of_antipodal_mem {c q : Point d} {R : ℝ} (hR : 0 < R)
    (hq_dist : dist q c = R) {A B : Finset (Point d)}
    (hqA : q ∈ meb A) (hqaB : antipodal c q ∈ meb B)
    (hsum : mebRadius A + mebRadius B < R) :
    ∃ H : Hyperplane d, H.normal = c - q ∧ H.OrthogonalToDiameter c q ∧
      H.Separates (A : Set (Point d)) (B : Set (Point d)) := by
  have hA : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hqA
    exact hqA
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hqaB
    exact hqaB
  set v : Point d := c - q
  have hv_norm : ‖v‖ = R := by
    rw [← dist_eq_norm, dist_comm, hq_dist]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    linarith
  have hsep_lt : ∀ a ∈ A, ∀ b ∈ B, ⟪a, v⟫ < ⟪b, v⟫ := by
    intro a ha b hb
    have hda : dist a q ≤ 2 * mebRadius A := by
      have ha' : dist a (mebCenter A hA) ≤ mebRadius A := dist_le_mebRadius hA ha
      have hq' : dist q (mebCenter A hA) ≤ mebRadius A := by
        rw [meb_of_nonempty hA, Metric.mem_closedBall] at hqA
        exact hqA
      calc dist a q ≤ dist a (mebCenter A hA) + dist (mebCenter A hA) q := dist_triangle _ _ _
        _ = dist a (mebCenter A hA) + dist q (mebCenter A hA) := by rw [dist_comm _ q]
        _ ≤ mebRadius A + mebRadius A := add_le_add ha' hq'
        _ = 2 * mebRadius A := by ring
    have hdb : dist (antipodal c q) b ≤ 2 * mebRadius B := by
      have hb' : dist b (mebCenter B hB) ≤ mebRadius B := dist_le_mebRadius hB hb
      have hqa' : dist (antipodal c q) (mebCenter B hB) ≤ mebRadius B := by
        rw [meb_of_nonempty hB, Metric.mem_closedBall] at hqaB
        exact hqaB
      calc dist (antipodal c q) b
          ≤ dist (antipodal c q) (mebCenter B hB) + dist (mebCenter B hB) b := dist_triangle _ _ _
        _ = dist (antipodal c q) (mebCenter B hB) + dist b (mebCenter B hB) := by rw [dist_comm _ b]
        _ ≤ mebRadius B + mebRadius B := add_le_add hqa' hb'
        _ = 2 * mebRadius B := by ring
    have ha_proj : ⟪a - c, v⟫ ≤ 2 * mebRadius A * R - R ^ 2 := by
      have h1 : ⟪a - q, v⟫ ≤ 2 * mebRadius A * R := by
        calc ⟪a - q, v⟫ ≤ ‖a - q‖ * ‖v‖ := real_inner_le_norm _ _
          _ = dist a q * R := by rw [← dist_eq_norm, hv_norm]
          _ ≤ (2 * mebRadius A) * R := mul_le_mul_of_nonneg_right hda hR.le
      have h2 : ⟪q - c, v⟫ = -R ^ 2 := by
        have hqc : q - c = -v := by simp only [v]; abel
        rw [hqc, inner_neg_left, real_inner_self_eq_norm_sq, hv_norm]
      have hsplit : a - c = (a - q) + (q - c) := by abel
      rw [hsplit, inner_add_left]
      linarith
    have hb_proj : R ^ 2 - 2 * mebRadius B * R ≤ ⟪b - c, v⟫ := by
      have h1 : ⟪antipodal c q - b, v⟫ ≤ 2 * mebRadius B * R := by
        calc ⟪antipodal c q - b, v⟫ ≤ ‖antipodal c q - b‖ * ‖v‖ := real_inner_le_norm _ _
          _ = dist (antipodal c q) b * R := by rw [← dist_eq_norm, hv_norm]
          _ ≤ (2 * mebRadius B) * R := mul_le_mul_of_nonneg_right hdb hR.le
      have h2 : ⟪antipodal c q - c, v⟫ = R ^ 2 := by
        have hqac : antipodal c q - c = v := by
          rw [antipodal_sub_center]
          simp only [v]
          abel
        rw [hqac, real_inner_self_eq_norm_sq, hv_norm]
      have hsplit : b - c = (antipodal c q - c) - (antipodal c q - b) := by abel
      rw [hsplit, inner_sub_left]
      linarith
    have hdiff : ⟪a - c, v⟫ < ⟪b - c, v⟫ := by
      have hstrict : 2 * mebRadius A * R - R ^ 2 < R ^ 2 - 2 * mebRadius B * R := by nlinarith
      linarith
    rw [inner_sub_left, inner_sub_left] at hdiff
    linarith
  rcases exists_hyperplane_separates_of_forall_lt hv_ne A B hsep_lt with ⟨H, hnorm, hsep⟩
  exact ⟨H, hnorm, H.orthogonalToDiameter_of_normal_eq hnorm, hsep⟩

/-- Spherical cap characterization: for a point `x` on the sphere `S(c, R)` and a closed ball
`Metric.closedBall c₁ r₁`, `x ∈ Metric.closedBall c₁ r₁` iff
`⟪x - c, c₁ - c⟫ ≥ (R ^ 2 + ‖c₁ - c‖ ^ 2 - r₁ ^ 2) / 2`. -/
theorem mem_closedBall_of_dist_eq_iff {c c₁ x : Point d} {R r₁ : ℝ}
    (hx : dist x c = R) (hr₁ : 0 ≤ r₁) :
    x ∈ Metric.closedBall c₁ r₁ ↔ (R ^ 2 + ‖c₁ - c‖ ^ 2 - r₁ ^ 2) / 2 ≤ ⟪x - c, c₁ - c⟫ := by
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm_sq : ‖x - c₁‖ ^ 2 = R ^ 2 - 2 * ⟪x - c, c₁ - c⟫ + ‖c₁ - c‖ ^ 2 := by
    have hrew : x - c₁ = (x - c) - (c₁ - c) := by abel
    rw [hrew, norm_sub_sq_real, ← dist_eq_norm, hx]
  constructor
  · intro hle
    have hsq : ‖x - c₁‖ ^ 2 ≤ r₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (x - c₁)]) hle
    linarith
  · intro hge
    have hsq : ‖x - c₁‖ ^ 2 ≤ r₁ ^ 2 := by linarith
    nlinarith [norm_nonneg (x - c₁)]

/-- **Lemma 4 (, `main.tex:334–340`)**:
For any nonempty finite point set `P ⊂ ℝ^d` (`d ≥ 1`) and any defining subset `Q ⊆ P` with
`meb Q = meb P`, there exists an optimal 2-MinSumRadius clustering `C` of `P`, a point `q ∈ Q`,
and a hyperplane `H` orthogonal to the diameter `d(q)` of `MEB(P)` such that `H` separates
`C 0` and `C 1`. -/
theorem exists_optimal_twoClustering_separated_Rd [NeZero d] {P Q : Finset (Point d)}
    (hP : P.Nonempty) (hdef : DefinesMEB Q P) :
    ∃ C : Fin 2 → Finset (Point d), IsOptimalClustering P C ∧
      ∃ q ∈ Q, ∃ H : Hyperplane d,
        H.OrthogonalToDiameter (mebCenter P hP) q ∧
        H.Separates (C 0 : Set (Point d)) (C 1 : Set (Point d)) := by
  classical
  have hQ_ne : Q.Nonempty := nonempty_of_meb_eq hP hdef.meb_eq
  set c := mebCenter P hP
  set R := mebRadius P
  rcases exists_optimalClustering P (by norm_num : 0 < 2) with ⟨C, hC_opt⟩
  have hcost_le : clusteringCost C ≤ R := hC_opt.cost_le_mebRadius (by norm_num)
  by_cases hlt : clusteringCost C < R
  · -- Case `clusteringCost C < R`: both clusters must be nonempty and contain boundary points
    have hR_pos : 0 < R := lt_of_le_of_lt (clusteringCost_nonneg C) hlt
    have hsum : mebRadius (C 0) + mebRadius (C 1) < R := by
      simpa [clusteringCost_eq_sum, Fin.sum_univ_two] using hlt
    have hr0_lt : mebRadius (C 0) < R := by linarith [mebRadius_nonneg (C 1)]
    have hr1_lt : mebRadius (C 1) < R := by linarith [mebRadius_nonneg (C 0)]
    have hQ_eq := (meb_eq_iff hQ_ne hP).mp hdef.meb_eq
    -- Restrict `Q` to its boundary contact points `Q' = Q ∩ S(c, R)`
    let Q' : Finset (Point d) := Q.filter fun q ↦ dist q (mebCenter Q hQ_ne) = mebRadius Q
    have hQ'_spec := meb_filter_sphere_eq hQ_ne
    have hQ'_ne : Q'.Nonempty := hQ'_spec.1
    have hQ'_meb : meb Q' = meb P := hQ'_spec.2.trans hdef.meb_eq
    have hQ'_eq := (meb_eq_iff hQ'_ne hP).mp hQ'_meb
    have hQ'_subQ : Q' ⊆ Q := Finset.filter_subset _ _
    have hQ'_sphere : ∀ q ∈ Q', dist q c = R := fun q hq ↦ by
      have hmem := (Finset.mem_filter.mp hq).2
      rwa [hQ_eq.1, hQ_eq.2] at hmem
    have hC0_ne : (C 0).Nonempty := by
      by_contra h0
      have h0' : C 0 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h0
      have hC1_eq : C 1 = P := by
        rw [← hC_opt.isClustering.biUnion_eq]
        ext x
        simp [Fin.exists_fin_two, h0']
      rw [hC1_eq] at hr1_lt
      exact lt_irrefl R hr1_lt
    have hC1_ne : (C 1).Nonempty := by
      by_contra h1
      have h1' : C 1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
      have hC0_eq : C 0 = P := by
        rw [← hC_opt.isClustering.biUnion_eq]
        ext x
        simp [Fin.exists_fin_two, h1']
      rw [hC0_eq] at hr0_lt
      exact lt_irrefl R hr0_lt
    set c₀ := mebCenter (C 0) hC0_ne
    set c₁ := mebCenter (C 1) hC1_ne
    set r₀ := mebRadius (C 0)
    set r₁ := mebRadius (C 1)
    set t₀ : ℝ := (R ^ 2 + ‖c₀ - c‖ ^ 2 - r₀ ^ 2) / 2
    set t₁ : ℝ := (R ^ 2 + ‖c₁ - c‖ ^ 2 - r₁ ^ 2) / 2
    have ht₀_pos : 0 < t₀ := by
      have hsq : r₀ ^ 2 < R ^ 2 := by nlinarith [mebRadius_nonneg (C 0)]
      have hnorm : 0 ≤ ‖c₀ - c‖ ^ 2 := sq_nonneg _
      simp only [t₀]; linarith
    have ht₁_pos : 0 < t₁ := by
      have hsq : r₁ ^ 2 < R ^ 2 := by nlinarith [mebRadius_nonneg (C 1)]
      have hnorm : 0 ≤ ‖c₁ - c‖ ^ 2 := sq_nonneg _
      simp only [t₁]; linarith
    -- Construct the separating direction `u = (1 / t₀) • (c₀ - c) + (1 / t₁) • (c₁ - c)`
    let u : Point d := t₀⁻¹ • (c₀ - c) + t₁⁻¹ • (c₁ - c)
    rcases exists_inner_sub_center_le_zero hQ'_ne u with ⟨q, hq_mem, hqu⟩
    rw [hQ'_eq.1] at hqu
    have hqu_expand : t₀⁻¹ * ⟪q - c, c₀ - c⟫ + t₁⁻¹ * ⟪q - c, c₁ - c⟫ ≤ 0 := by
      simpa [u, inner_add_right, real_inner_smul_right] using hqu
    have hqP : q ∈ P := hdef.subset (hQ'_subQ hq_mem)
    rcases hC_opt.isClustering.exists_mem hqP with ⟨idx, hq_idx⟩
    have hq_dist : dist q c = R := hQ'_sphere q hq_mem
    fin_cases idx
    · -- `q ∈ C 0`: deduce `antipodal c q ∈ meb (C 1)`
      have hq_cap : t₀ ≤ ⟪q - c, c₀ - c⟫ := by
        have hmem : q ∈ Metric.closedBall c₀ r₀ := by
          rw [← meb_of_nonempty hC0_ne]
          exact subset_meb (C 0) hq_idx
        exact (mem_closedBall_of_dist_eq_iff hq_dist (mebRadius_nonneg (C 0))).mp hmem
      have h1 : 1 ≤ t₀⁻¹ * ⟪q - c, c₀ - c⟫ := by
        rw [← inv_mul_cancel₀ ht₀_pos.ne']
        exact mul_le_mul_of_nonneg_left hq_cap (inv_nonneg.mpr ht₀_pos.le)
      have h2 : t₁⁻¹ * ⟪q - c, c₁ - c⟫ ≤ -1 := by linarith
      have h3 : t₁ ≤ ⟪antipodal c q - c, c₁ - c⟫ := by
        rw [antipodal_sub_center, inner_neg_left]
        have hmul := mul_le_mul_of_nonneg_left h2 ht₁_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ ht₁_pos.ne', one_mul] at hmul
        linarith
      have hqa_mem : antipodal c q ∈ meb (C 1) := by
        rw [meb_of_nonempty hC1_ne]
        exact (mem_closedBall_of_dist_eq_iff
          (by rw [dist_antipodal_center, hq_dist]) (mebRadius_nonneg (C 1))).mpr h3
      rcases exists_hyperplane_separates_of_antipodal_mem hR_pos hq_dist
          (subset_meb (C 0) hq_idx) hqa_mem hsum with ⟨H, _, horth, hsep⟩
      exact ⟨C, hC_opt, q, hQ'_subQ hq_mem, H, horth, hsep⟩
    · -- `q ∈ C 1`: deduce `antipodal c q ∈ meb (C 0)`
      have hq_cap : t₁ ≤ ⟪q - c, c₁ - c⟫ := by
        have hmem : q ∈ Metric.closedBall c₁ r₁ := by
          rw [← meb_of_nonempty hC1_ne]
          exact subset_meb (C 1) hq_idx
        exact (mem_closedBall_of_dist_eq_iff hq_dist (mebRadius_nonneg (C 1))).mp hmem
      have h1 : 1 ≤ t₁⁻¹ * ⟪q - c, c₁ - c⟫ := by
        rw [← inv_mul_cancel₀ ht₁_pos.ne']
        exact mul_le_mul_of_nonneg_left hq_cap (inv_nonneg.mpr ht₁_pos.le)
      have h2 : t₀⁻¹ * ⟪q - c, c₀ - c⟫ ≤ -1 := by linarith
      have h3 : t₀ ≤ ⟪antipodal c q - c, c₀ - c⟫ := by
        rw [antipodal_sub_center, inner_neg_left]
        have hmul := mul_le_mul_of_nonneg_left h2 ht₀_pos.le
        rw [← mul_assoc, mul_inv_cancel₀ ht₀_pos.ne', one_mul] at hmul
        linarith
      have hqa_mem : antipodal c q ∈ meb (C 0) := by
        rw [meb_of_nonempty hC0_ne]
        exact (mem_closedBall_of_dist_eq_iff
          (by rw [dist_antipodal_center, hq_dist]) (mebRadius_nonneg (C 0))).mpr h3
      rcases exists_hyperplane_separates_of_antipodal_mem hR_pos hq_dist
          (subset_meb (C 1) hq_idx) hqa_mem (by linarith) with ⟨H, _, horth, hsep⟩
      exact ⟨C, hC_opt, q, hQ'_subQ hq_mem, H, horth, Hyperplane.separates_symm hsep⟩
  · -- Case `clusteringCost C = R`: the trivial clustering `(P, ∅)` is optimal
    have heq : clusteringCost C = R := le_antisymm hcost_le (not_lt.mp hlt)
    let C₀ : Fin 2 → Finset (Point d) := singleCluster P (by norm_num)
    have hC₀_opt : IsOptimalClustering P C₀ := by
      refine isOptimalClustering_iff.mpr ⟨isClustering_singleCluster P (by norm_num), fun D hD ↦ ?_⟩
      rw [clusteringCost_singleCluster]
      change R ≤ clusteringCost D
      rw [← heq]
      exact hC_opt.le_of_isClustering hD
    rcases hQ_ne with ⟨q, hq⟩
    rcases exists_hyperplane_separates_empty P c q with ⟨H, horth, hsep⟩
    refine ⟨C₀, hC₀_opt, q, hq, H, horth, ?_⟩
    have h0 : C₀ 0 = P := singleCluster_zero P (by norm_num)
    have h1 : C₀ 1 = ∅ := singleCluster_of_ne P (by norm_num) (by decide)
    rw [h0, h1]
    simpa using hsep

/-- **Lemma 3 (, `main.tex:249–256`)**:
For a finite point set `P` in the Euclidean plane (`ℝ²`) and three points `p₁, p₂, p₃ ∈ P` (with
potentially `p₂ = p₃`) defining the minimum enclosing disk `MED(P)`, there exists an optimal
2-MinSumRadius clustering `C` of `P`, a point `q ∈ {p₁, p₂, p₃}`, and a line `H` orthogonal to
`d(q)` such that `H` separates `C 0` and `C 1`. -/
theorem exists_optimal_twoClustering_separated_plane {P : Finset (Point 2)}
    {p₁ p₂ p₃ : Point 2} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P)
    (hdef : med ({p₁, p₂, p₃} : Finset (Point 2)) = med P) :
    ∃ C : Fin 2 → Finset (Point 2), IsOptimalClustering P C ∧
      ∃ q ∈ ({p₁, p₂, p₃} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter P ⟨p₁, hp₁⟩) q ∧
        H.Separates (C 0 : Set (Point 2)) (C 1 : Set (Point 2)) := by
  have hsub : ({p₁, p₂, p₃} : Finset (Point 2)) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact exists_optimal_twoClustering_separated_Rd ⟨p₁, hp₁⟩ (definesMEB_iff.mpr ⟨hsub, hdef⟩)

end TwoClustering

end Papers.arxiv_2312_08803
