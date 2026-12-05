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

public import Papers.arxiv_2312_08803.TwoClustering
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Number of Separators for $3$-MinSumRadius in the Plane

This module proves the repaired version of **Lemma 5** (,
`main.tex` L425–431, L465–597) from Abrahamsen, de Berg, Meijer,
Nusser, and Theocharous, *"Clustering with Few Disks to Minimize the Sum of Radii"*
(`arXiv:2312.08803`):

* `threeCluster_case1_antipodal`: **Case 1** (`main.tex:478–492`) — when two antipodal points
  on $\partial D$ lie in distinct clusters, a hyperplane orthogonal to their diameter separates
  one of those two clusters from the union of the remaining two.
* `mem_meb_antipodal_of_convex_combination`: **Case 2 reduction** (`main.tex:493–496`) — when
  $p_1, p_2, p_3 \in \partial D$ satisfy $c \in \mathrm{conv}\{p_1, p_2, p_3\}$ and $p_1, p_2$
  lie in a cluster $A$ with $r(A) < R$, the antipodal point $p_3^*$ belongs to $\mathrm{MEB}(A)$.
* `threeCluster_case3a_contradiction`: **Case 3a** (`main.tex:521–556`) — if one cluster disk
  blocks both other disks, then $r(C_1) + r(C_2) + r(C_3) \ge R$.
* `threeCluster_case3b_contradiction`: **Case 3b** (`main.tex:558–597`) — if the three cluster
  disks block each other cyclically, then $r(C_1) + r(C_2) + r(C_3) \ge R$.
* `exists_optimal_threeClustering_separated_plane`: **Repaired Lemma 5** — for any finite point
  set $P \subset \mathbb{R}^2$ and defining triple $p_1, p_2, p_3 \in P$ of $\mathrm{MED}(P)$
  (allowing $p_2 = p_3$), there exists an optimal 3-MinSumRadius clustering $C$, a point
  $q \in \{p_1, p_2, p_3\}$, a line $H$ orthogonal to $d(q)$, and a cluster index $i$
  such that $H$ separates $C_i$ from $\bigcup_{j \ne i} C_j$.

## Formalization Note

As formally demonstrated in `Counterexample.lean` (`not_k3_separator_literal`), the literal wording
of Lemma 5 in `main.tex:429–430` ("separates the cluster containing $q$ from the other two
clusters") does not hold in Case 2 when the separator orthogonal to $d(p_3)$ isolates the cluster
containing $p_3^*$ rather than the cluster containing $p_3$. The repaired conclusion ("separates
one of the clusters from the other two clusters") holds unconditionally and suffices for the
repaired near-quadratic 3-MinSumRadius algorithm.
-/

public section

namespace Papers.arxiv_2312_08803

open scoped RealInnerProductSpace

section ThreeClusteringHelpers

variable {d : ℕ}

/-- **Case 1 (`main.tex:478–492`)**: if `q` lies on `S(c, R)` (`R > 0`), `q ∈ meb A`,
`antipodal c q ∈ meb B`, and `mebRadius A + mebRadius B + mebRadius E < R`, then a hyperplane
orthogonal to `d(q)` separates either `A` from `B ∪ E` or `B` from `A ∪ E`. -/
theorem threeCluster_case1_antipodal {c q : Point d} {R : ℝ} (hR : 0 < R)
    (hq_dist : dist q c = R) {A B E : Finset (Point d)}
    (hqA : q ∈ meb A) (hqaB : antipodal c q ∈ meb B)
    (hsum : mebRadius A + mebRadius B + mebRadius E < R) :
    ∃ H : Hyperplane d, H.normal = c - q ∧ H.OrthogonalToDiameter c q ∧
      (H.Separates (A : Set (Point d)) (((B ∪ E : Finset (Point d)) : Set (Point d))) ∨
        H.Separates (B : Set (Point d)) (((A ∪ E : Finset (Point d)) : Set (Point d)))) := by
  have hA : A.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hqA
    exact hqA
  have hB : B.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, meb_empty] at hqaB
    exact hqaB
  set v : Point d := c - q
  have hv_norm : ‖v‖ = R := by rw [← dist_eq_norm, dist_comm, hq_dist]
  have hv_ne : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    linarith
  set cA := mebCenter A hA
  set cB := mebCenter B hB
  set rA := mebRadius A
  set rB := mebRadius B
  set rE := mebRadius E
  set b₁ : ℝ := ⟪cA - c, v⟫ + rA * R
  set a₂ : ℝ := ⟪cB - c, v⟫ - rB * R
  have hA_le : ∀ x ∈ A, ⟪x - c, v⟫ ≤ b₁ := fun x hx ↦ by
    have hxA : ‖x - cA‖ ≤ rA := by
      rw [← dist_eq_norm]
      exact dist_le_mebRadius hA hx
    have h1 : ⟪x - cA, v⟫ ≤ rA * R := by
      calc ⟪x - cA, v⟫ ≤ ‖x - cA‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖x - cA‖ * R := by rw [hv_norm]
        _ ≤ rA * R := mul_le_mul_of_nonneg_right hxA hR.le
    have hrew : x - c = (x - cA) + (cA - c) := by abel
    rw [hrew, inner_add_left]
    linarith
  have hB_ge : ∀ y ∈ B, a₂ ≤ ⟪y - c, v⟫ := fun y hy ↦ by
    have hyB : ‖cB - y‖ ≤ rB := by
      rw [← dist_eq_norm, dist_comm]
      exact dist_le_mebRadius hB hy
    have h1 : ⟪cB - y, v⟫ ≤ rB * R := by
      calc ⟪cB - y, v⟫ ≤ ‖cB - y‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖cB - y‖ * R := by rw [hv_norm]
        _ ≤ rB * R := mul_le_mul_of_nonneg_right hyB hR.le
    have hrew : y - c = (cB - c) - (cB - y) := by abel
    rw [hrew, inner_sub_left]
    linarith
  have hb₁_ub : b₁ ≤ 2 * rA * R - R ^ 2 := by
    have hq_distA : ‖cA - q‖ ≤ rA := by
      rw [← dist_eq_norm, dist_comm]
      rw [meb_of_nonempty hA, Metric.mem_closedBall] at hqA
      exact hqA
    have h1 : ⟪cA - q, v⟫ ≤ rA * R := by
      calc ⟪cA - q, v⟫ ≤ ‖cA - q‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖cA - q‖ * R := by rw [hv_norm]
        _ ≤ rA * R := mul_le_mul_of_nonneg_right hq_distA hR.le
    have h2 : ⟪q - c, v⟫ = -R ^ 2 := by
      have hqc : q - c = -v := by simp only [v]; abel
      rw [hqc, inner_neg_left, real_inner_self_eq_norm_sq, hv_norm]
    have hrew : cA - c = (cA - q) + (q - c) := by abel
    rw [show b₁ = ⟪cA - c, v⟫ + rA * R from rfl, hrew, inner_add_left]
    linarith
  have ha₂_lb : R ^ 2 - 2 * rB * R ≤ a₂ := by
    have hqa_distB : ‖antipodal c q - cB‖ ≤ rB := by
      rw [← dist_eq_norm]
      rw [meb_of_nonempty hB, Metric.mem_closedBall] at hqaB
      exact hqaB
    have h1 : ⟪antipodal c q - cB, v⟫ ≤ rB * R := by
      calc ⟪antipodal c q - cB, v⟫ ≤ ‖antipodal c q - cB‖ * ‖v‖ := real_inner_le_norm _ _
        _ = ‖antipodal c q - cB‖ * R := by rw [hv_norm]
        _ ≤ rB * R := mul_le_mul_of_nonneg_right hqa_distB hR.le
    have h2 : ⟪antipodal c q - c, v⟫ = R ^ 2 := by
      have hqac : antipodal c q - c = v := by rw [antipodal_sub_center]; simp only [v]; abel
      rw [hqac, real_inner_self_eq_norm_sq, hv_norm]
    have hrew : cB - c = (antipodal c q - c) - (antipodal c q - cB) := by abel
    rw [show a₂ = ⟪cB - c, v⟫ - rB * R from rfl, hrew, inner_sub_left]
    linarith
  have hb₁_lt_a₂ : b₁ < a₂ := by
    have h1 : 2 * rA * R - R ^ 2 < R ^ 2 - 2 * rB * R := by
      have hrE_nn : 0 ≤ rE := mebRadius_nonneg E
      nlinarith
    linarith
  by_cases hE : E.Nonempty
  · set cE := mebCenter E hE
    set a₃ : ℝ := ⟪cE - c, v⟫ - rE * R
    set b₃ : ℝ := ⟪cE - c, v⟫ + rE * R
    have hE_bounds : ∀ z ∈ E, a₃ ≤ ⟪z - c, v⟫ ∧ ⟪z - c, v⟫ ≤ b₃ := fun z hz ↦ by
      have hzE : ‖z - cE‖ ≤ rE := by rw [← dist_eq_norm]; exact dist_le_mebRadius hE hz
      have h1 : ⟪z - cE, v⟫ ≤ rE * R := by
        calc ⟪z - cE, v⟫ ≤ ‖z - cE‖ * ‖v‖ := real_inner_le_norm _ _
          _ = ‖z - cE‖ * R := by rw [hv_norm]
          _ ≤ rE * R := mul_le_mul_of_nonneg_right hzE hR.le
      have h2 : ⟪cE - z, v⟫ ≤ rE * R := by
        calc ⟪cE - z, v⟫ ≤ ‖cE - z‖ * ‖v‖ := real_inner_le_norm _ _
          _ = ‖z - cE‖ * R := by rw [norm_sub_rev, hv_norm]
          _ ≤ rE * R := mul_le_mul_of_nonneg_right hzE hR.le
      constructor
      · have hrew : z - c = (cE - c) - (cE - z) := by abel
        rw [hrew, inner_sub_left]
        linarith
      · have hrew : z - c = (z - cE) + (cE - c) := by abel
        rw [hrew, inner_add_left]
        linarith
    have hnotboth : ¬ (a₃ ≤ b₁ ∧ a₂ ≤ b₃) := by
      rintro ⟨h31, h23⟩
      have hwidth : b₃ - a₃ = 2 * rE * R := by simp only [a₃, b₃]; ring
      have hge : 2 * R ^ 2 - 2 * (rA + rB) * R ≤ 2 * rE * R := by linarith
      nlinarith
    have hdisj : b₁ < a₃ ∨ b₃ < a₂ := by
      by_contra h
      push Not at h
      exact hnotboth h
    rcases hdisj with h13 | h32
    · -- `A` lies in `{≤ b₁}` and `B ∪ E` lies in `{> b₁}`
      let H : Hyperplane d := ⟨v, hv_ne, ⟪c, v⟫ + b₁⟩
      refine ⟨H, rfl, H.orthogonalToDiameter_of_normal_eq rfl, Or.inl ?_⟩
      refine Hyperplane.separates_of_le_of_lt ?_ ?_
      · intro x hx
        have hle := hA_le x hx
        rw [inner_sub_left] at hle
        change ⟪x, v⟫ ≤ ⟪c, v⟫ + b₁
        linarith
      · intro y hy
        rw [Finset.mem_coe, Finset.mem_union] at hy
        change ⟪c, v⟫ + b₁ < ⟪y, v⟫
        rcases hy with hyB | hyE
        · have hge := hB_ge y hyB
          rw [inner_sub_left] at hge
          linarith
        · have hge := (hE_bounds y hyE).1
          rw [inner_sub_left] at hge
          linarith
    · -- `A ∪ E` lies in `{< a₂}` and `B` lies in `{≥ a₂}`
      let H : Hyperplane d := ⟨v, hv_ne, ⟪c, v⟫ + a₂⟩
      refine ⟨H, rfl, H.orthogonalToDiameter_of_normal_eq rfl, Or.inr ?_⟩
      refine Hyperplane.separates_symm (Hyperplane.separates_of_lt_of_le ?_ ?_)
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_union] at hx
        change ⟪x, v⟫ < ⟪c, v⟫ + a₂
        rcases hx with hxA | hxE
        · have hle := hA_le x hxA
          rw [inner_sub_left] at hle
          linarith
        · have hle := (hE_bounds x hxE).2
          rw [inner_sub_left] at hle
          linarith
      · intro y hy
        have hge := hB_ge y hy
        rw [inner_sub_left] at hge
        change ⟪c, v⟫ + a₂ ≤ ⟪y, v⟫
        linarith
  · -- `E = ∅`: `A` is separated from `B ∪ ∅ = B`
    have hE_eq : E = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    let H : Hyperplane d := ⟨v, hv_ne, ⟪c, v⟫ + b₁⟩
    refine ⟨H, rfl, H.orthogonalToDiameter_of_normal_eq rfl, Or.inl ?_⟩
    rw [hE_eq, Finset.union_empty]
    refine Hyperplane.separates_of_le_of_lt ?_ ?_
    · intro x hx
      have hle := hA_le x hx
      rw [inner_sub_left] at hle
      change ⟪x, v⟫ ≤ ⟪c, v⟫ + b₁
      linarith
    · intro y hy
      have hge := hB_ge y hy
      rw [inner_sub_left] at hge
      change ⟪c, v⟫ + b₁ < ⟪y, v⟫
      linarith

/-- **Case 2 antipodal inclusion (`main.tex:493–496`)**: if `p₁, p₂, p₃ ∈ S(c, R)` (`R > 0`)
contain `c` in their convex hull and `p₁, p₂ ∈ A` with `mebRadius A < R`, then
`antipodal c p₃ ∈ meb A`. -/
theorem mem_meb_antipodal_of_convex_combination {c p₁ p₂ p₃ : Point d} {R : ℝ} (hR : 0 < R)
    (hp₁_dist : dist p₁ c = R) (hp₂_dist : dist p₂ c = R) (hp₃_dist : dist p₃ c = R)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • (p₁ - c) + w₂ • (p₂ - c) + w₃ • (p₃ - c) = 0)
    {A : Finset (Point d)} (hp₁A : p₁ ∈ A) (hp₂A : p₂ ∈ A) (hrA : mebRadius A < R) :
    antipodal c p₃ ∈ meb A := by
  have hA : A.Nonempty := ⟨p₁, hp₁A⟩
  set cA := mebCenter A hA
  set rA := mebRadius A
  set tA : ℝ := (R ^ 2 + ‖cA - c‖ ^ 2 - rA ^ 2) / 2
  have htA_pos : 0 < tA := by
    have hsq : rA ^ 2 < R ^ 2 := by nlinarith [mebRadius_nonneg A]
    have hnorm : 0 ≤ ‖cA - c‖ ^ 2 := sq_nonneg _
    simp only [tA]; linarith
  have h1 : tA ≤ ⟪p₁ - c, cA - c⟫ := by
    have hmem : p₁ ∈ Metric.closedBall cA rA := by
      rw [← meb_of_nonempty hA]; exact subset_meb A hp₁A
    exact (mem_closedBall_of_dist_eq_iff hp₁_dist (mebRadius_nonneg A)).mp hmem
  have h2 : tA ≤ ⟪p₂ - c, cA - c⟫ := by
    have hmem : p₂ ∈ Metric.closedBall cA rA := by
      rw [← meb_of_nonempty hA]; exact subset_meb A hp₂A
    exact (mem_closedBall_of_dist_eq_iff hp₂_dist (mebRadius_nonneg A)).mp hmem
  have hw₃_pos : 0 < w₃ := by
    by_contra h0
    have hw₃0 : w₃ = 0 := le_antisymm (not_lt.mp h0) hw₃
    rw [hw₃0, zero_smul, add_zero] at hcomb
    have hinner := congrArg (fun x : Point d ↦ ⟪x, cA - c⟫) hcomb
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hinner
    have h12 : w₁ + w₂ = 1 := by linarith
    nlinarith
  have hw₃_le : w₃ ≤ w₁ + w₂ := by
    have heq : w₃ • (p₃ - c) = -(w₁ • (p₁ - c) + w₂ • (p₂ - c)) := eq_neg_of_add_eq_zero_right hcomb
    have hnorm_lhs : ‖w₃ • (p₃ - c)‖ = w₃ * R := by
      rw [norm_smul, Real.norm_of_nonneg hw₃, ← dist_eq_norm, hp₃_dist]
    have hnorm_rhs : ‖-(w₁ • (p₁ - c) + w₂ • (p₂ - c))‖ ≤ (w₁ + w₂) * R := by
      rw [norm_neg]
      calc ‖w₁ • (p₁ - c) + w₂ • (p₂ - c)‖
          ≤ ‖w₁ • (p₁ - c)‖ + ‖w₂ • (p₂ - c)‖ := norm_add_le _ _
        _ = w₁ * R + w₂ * R := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hw₁, Real.norm_of_nonneg hw₂,
              ← dist_eq_norm, ← dist_eq_norm, hp₁_dist, hp₂_dist]
        _ = (w₁ + w₂) * R := by ring
    rw [heq] at hnorm_lhs
    nlinarith
  have hinner0 := congrArg (fun x : Point d ↦ ⟪x, cA - c⟫) hcomb
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left] at hinner0
  have h3 : tA ≤ ⟪antipodal c p₃ - c, cA - c⟫ := by
    rw [antipodal_sub_center, inner_neg_left]
    have hmul : w₃ * tA ≤ w₃ * (-⟪p₃ - c, cA - c⟫) := by nlinarith
    nlinarith
  rw [meb_of_nonempty hA]
  exact (mem_closedBall_of_dist_eq_iff (by rw [dist_antipodal_center, hp₃_dist])
    (mebRadius_nonneg A)).mpr h3

/-- **Case 3a (`main.tex:521–556`)**: if `p₁, p₂, p₃ ∈ S(c, R)` (`R > 0`) contain `c` in their
convex hull, and a disk `B(c₂, r₂)` containing `p₂` blocks both `p₁` and `p₃`, then
`r₁ + r₂ + r₃ < R` is impossible. -/
theorem threeCluster_case3a_contradiction {c p₁ p₂ p₃ c₂ : Point d} {R r₁ r₂ r₃ : ℝ}
    (hR : 0 < R) (hr₁ : 0 ≤ r₁) (hr₃ : 0 ≤ r₃)
    (hp₁_dist : dist p₁ c = R) (hp₂_dist : dist p₂ c = R) (hp₃_dist : dist p₃ c = R)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum_w : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • (p₁ - c) + w₂ • (p₂ - c) + w₃ • (p₃ - c) = 0)
    (hsum_r : r₁ + r₂ + r₃ < R)
    (hp₂_in : dist p₂ c₂ ≤ r₂)
    (hblk₁ : R ^ 2 - ⟪c₂ - c, p₁ - c⟫ ≤ 2 * r₁ * R + r₂ * R)
    (hblk₃ : R ^ 2 - ⟪c₂ - c, p₃ - c⟫ ≤ 2 * r₃ * R + r₂ * R) :
    False := by
  have hblk₂ : R ^ 2 - ⟪c₂ - c, p₂ - c⟫ ≤ r₂ * R := by
    have h1 : ⟪p₂ - c₂, p₂ - c⟫ ≤ r₂ * R := by
      calc ⟪p₂ - c₂, p₂ - c⟫ ≤ ‖p₂ - c₂‖ * ‖p₂ - c‖ := real_inner_le_norm _ _
        _ = dist p₂ c₂ * R := by rw [← dist_eq_norm, ← dist_eq_norm, hp₂_dist]
        _ ≤ r₂ * R := mul_le_mul_of_nonneg_right hp₂_in hR.le
    have h2 : ⟪p₂ - c₂, p₂ - c⟫ = R ^ 2 - ⟪c₂ - c, p₂ - c⟫ := by
      have hrew : p₂ - c₂ = (p₂ - c) - (c₂ - c) := by abel
      rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, hp₂_dist]
    linarith
  have hstep : ∀ {q₁ q₃ : Point d} {s₁ s₃ μ₁ μ₃ : ℝ},
      0 ≤ s₁ → 0 ≤ s₃ → 0 ≤ μ₁ → 0 ≤ μ₃ →
      dist q₁ c = R → dist q₃ c = R →
      μ₁ + w₂ + μ₃ = 1 →
      μ₁ • (q₁ - c) + w₂ • (p₂ - c) + μ₃ • (q₃ - c) = 0 →
      s₁ + r₂ + s₃ < R →
      R ^ 2 - ⟪c₂ - c, q₁ - c⟫ ≤ 2 * s₁ * R + r₂ * R →
      R ^ 2 - ⟪c₂ - c, q₃ - c⟫ ≤ 2 * s₃ * R + r₂ * R →
      2 * s₁ + r₂ ≤ R → False := by
    intro q₁ q₃ s₁ s₃ μ₁ μ₃ hs₁ hs₃ hμ₁ hμ₃ hq₁ hq₃ hμsum hμcomb hsr hb1 hb3 hcap
    by_cases hμ₃0 : μ₃ = 0
    · rw [hμ₃0, zero_smul, add_zero] at hμcomb
      have heq : μ₁ • (q₁ - c) = -(w₂ • (p₂ - c)) := eq_neg_of_add_eq_zero_left hμcomb
      have hnorm : μ₁ * R = w₂ * R := by
        have := congrArg (fun x : Point d ↦ ‖x‖) heq
        simp only [norm_neg, norm_smul, Real.norm_of_nonneg hμ₁, Real.norm_of_nonneg hw₂,
          ← dist_eq_norm, hq₁, hp₂_dist] at this
        exact this
      have hμ₁_eq : μ₁ = w₂ := mul_right_cancel₀ hR.ne' hnorm
      have hμ₁_pos : 0 < μ₁ := by linarith
      have hinner0 := congrArg (fun x : Point d ↦ ⟪c₂ - c, x⟫) hμcomb
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hinner0
      have hsum_in : ⟪c₂ - c, q₁ - c⟫ + ⟪c₂ - c, p₂ - c⟫ = 0 := by nlinarith
      nlinarith
    · have hμ₃_pos : 0 < μ₃ := lt_of_le_of_ne hμ₃ (Ne.symm hμ₃0)
      have hμ₃_le : μ₃ ≤ μ₁ + w₂ := by
        have heq : μ₃ • (q₃ - c) = -(μ₁ • (q₁ - c) + w₂ • (p₂ - c)) :=
          eq_neg_of_add_eq_zero_right hμcomb
        have hnorm_lhs : ‖μ₃ • (q₃ - c)‖ = μ₃ * R := by
          rw [norm_smul, Real.norm_of_nonneg hμ₃, ← dist_eq_norm, hq₃]
        have hnorm_rhs : ‖-(μ₁ • (q₁ - c) + w₂ • (p₂ - c))‖ ≤ (μ₁ + w₂) * R := by
          rw [norm_neg]
          calc ‖μ₁ • (q₁ - c) + w₂ • (p₂ - c)‖
              ≤ ‖μ₁ • (q₁ - c)‖ + ‖w₂ • (p₂ - c)‖ := norm_add_le _ _
            _ = μ₁ * R + w₂ * R := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ₁, Real.norm_of_nonneg hw₂,
                  ← dist_eq_norm, ← dist_eq_norm, hq₁, hp₂_dist]
            _ = (μ₁ + w₂) * R := by ring
        rw [heq] at hnorm_lhs
        nlinarith
      have hinner0 := congrArg (fun x : Point d ↦ ⟪c₂ - c, x⟫) hμcomb
      simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at hinner0
      have hneg_le : (2 * s₁ + r₂ - R) * R ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hR.le
      have hineq1 : μ₃ * (R ^ 2 - 2 * s₃ * R - r₂ * R) ≤ μ₃ * ⟪c₂ - c, q₃ - c⟫ :=
        mul_le_mul_of_nonneg_left (by linarith) hμ₃
      have hineq2 : μ₃ * ⟪c₂ - c, q₃ - c⟫ ≤
          μ₁ * ((2 * s₁ + r₂ - R) * R) + w₂ * ((r₂ - R) * R) := by
        have h_eq : μ₃ * ⟪c₂ - c, q₃ - c⟫ =
            μ₁ * (-⟪c₂ - c, q₁ - c⟫) + w₂ * (-⟪c₂ - c, p₂ - c⟫) := by linarith
        have h1 : μ₁ * (-⟪c₂ - c, q₁ - c⟫) ≤ μ₁ * ((2 * s₁ + r₂ - R) * R) :=
          mul_le_mul_of_nonneg_left (by linarith) hμ₁
        have h2 : w₂ * (-⟪c₂ - c, p₂ - c⟫) ≤ w₂ * ((r₂ - R) * R) :=
          mul_le_mul_of_nonneg_left (by linarith) hw₂
        linarith
      have hineq3 : μ₁ * ((2 * s₁ + r₂ - R) * R) + w₂ * ((r₂ - R) * R) ≤
          (μ₁ + w₂) * ((2 * s₁ + r₂ - R) * R) := by
        have hw_le : w₂ * ((r₂ - R) * R) ≤ w₂ * ((2 * s₁ + r₂ - R) * R) :=
          mul_le_mul_of_nonneg_left (by
            have : 0 ≤ 2 * s₁ * R := by positivity
            linarith) hw₂
        linarith
      have hineq4 : (μ₁ + w₂) * ((2 * s₁ + r₂ - R) * R) ≤ μ₃ * ((2 * s₁ + r₂ - R) * R) :=
        mul_le_mul_of_nonpos_right hμ₃_le hneg_le
      have hchain : μ₃ * (R ^ 2 - 2 * s₃ * R - r₂ * R) ≤ μ₃ * ((2 * s₁ + r₂ - R) * R) :=
        le_trans hineq1 (le_trans hineq2 (le_trans hineq3 hineq4))
      have hcancel : R ^ 2 - 2 * s₃ * R - r₂ * R ≤ (2 * s₁ + r₂ - R) * R :=
        le_of_mul_le_mul_left hchain hμ₃_pos
      have hR_mul : (R - s₁ - r₂ - s₃) * (2 * R) ≤ 0 := by linarith
      have hpos_prod : 0 < (R - s₁ - r₂ - s₃) * (2 * R) :=
        mul_pos (by linarith) (by linarith)
      linarith
  by_cases h1 : 2 * r₁ + r₂ ≤ R
  · exact hstep hr₁ hr₃ hw₁ hw₃ hp₁_dist hp₃_dist hsum_w hcomb hsum_r hblk₁ hblk₃ h1
  · have h3 : 2 * r₃ + r₂ ≤ R := by linarith
    have hcomb' : w₃ • (p₃ - c) + w₂ • (p₂ - c) + w₁ • (p₁ - c) = 0 := by
      rw [← hcomb]; abel
    exact hstep hr₃ hr₁ hw₃ hw₁ hp₃_dist hp₁_dist (by linarith) hcomb' (by linarith) hblk₃ hblk₁ h3

/-- **Norm bound for Case 3b**: if three points `p₁, p₂, p₃ ∈ S(c, R)` (`R > 0`) contain `c` in
their convex hull, then `‖(p₁ - c) + (p₂ - c) + (p₃ - c)‖ ≤ R`. -/
theorem norm_add_three_le_of_convex_combination {c p₁ p₂ p₃ : Point d} {R : ℝ} (hR : 0 < R)
    (hp₁ : dist p₁ c = R) (hp₂ : dist p₂ c = R) (hp₃ : dist p₃ c = R)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • (p₁ - c) + w₂ • (p₂ - c) + w₃ • (p₃ - c) = 0) :
    ‖(p₁ - c) + (p₂ - c) + (p₃ - c)‖ ≤ R := by
  have hmax_case : ∀ {u₁ u₂ u₃ : Point d} {μ₁ μ₂ μ₃ : ℝ},
      ‖u₁‖ = R → ‖u₂‖ = R → ‖u₃‖ = R →
      0 ≤ μ₁ → 0 ≤ μ₂ → 0 ≤ μ₃ →
      μ₁ + μ₂ + μ₃ = 1 →
      μ₁ ≤ μ₃ → μ₂ ≤ μ₃ →
      μ₁ • u₁ + μ₂ • u₂ + μ₃ • u₃ = 0 →
      ‖u₁ + u₂ + u₃‖ ≤ R := by
    intro u₁ u₂ u₃ μ₁ μ₂ μ₃ hu₁ hu₂ hu₃ hμ₁ hμ₂ hμ₃ hμsum h13 h23 hμcomb
    have hμ₃_pos : 0 < μ₃ := by linarith
    have hμ₃_le : μ₃ ≤ μ₁ + μ₂ := by
      have heq : μ₃ • u₃ = -(μ₁ • u₁ + μ₂ • u₂) := eq_neg_of_add_eq_zero_right hμcomb
      have hlhs : ‖μ₃ • u₃‖ = μ₃ * R := by rw [norm_smul, Real.norm_of_nonneg hμ₃, hu₃]
      have hrhs : ‖-(μ₁ • u₁ + μ₂ • u₂)‖ ≤ (μ₁ + μ₂) * R := by
        rw [norm_neg]
        calc ‖μ₁ • u₁ + μ₂ • u₂‖ ≤ ‖μ₁ • u₁‖ + ‖μ₂ • u₂‖ := norm_add_le _ _
          _ = μ₁ * R + μ₂ * R := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg hμ₁, Real.norm_of_nonneg hμ₂, hu₁, hu₂]
          _ = (μ₁ + μ₂) * R := by ring
      rw [heq] at hlhs
      nlinarith
    have hident : μ₃ • (u₁ + u₂ + u₃) = (μ₃ - μ₁) • u₁ + (μ₃ - μ₂) • u₂ := by
      have hsub : μ₃ • u₃ = -(μ₁ • u₁ + μ₂ • u₂) := eq_neg_of_add_eq_zero_right hμcomb
      rw [smul_add, smul_add, hsub, sub_smul, sub_smul]
      abel
    have hbound : μ₃ * ‖u₁ + u₂ + u₃‖ ≤ μ₃ * R := by
      calc μ₃ * ‖u₁ + u₂ + u₃‖
          = ‖μ₃ • (u₁ + u₂ + u₃)‖ := by rw [norm_smul, Real.norm_of_nonneg hμ₃]
        _ = ‖(μ₃ - μ₁) • u₁ + (μ₃ - μ₂) • u₂‖ := by rw [hident]
        _ ≤ ‖(μ₃ - μ₁) • u₁‖ + ‖(μ₃ - μ₂) • u₂‖ := norm_add_le _ _
        _ = (μ₃ - μ₁) * R + (μ₃ - μ₂) * R := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
              Real.norm_of_nonneg (by linarith), hu₁, hu₂]
        _ = (2 * μ₃ - μ₁ - μ₂) * R := by ring
        _ ≤ μ₃ * R := mul_le_mul_of_nonneg_right (by linarith) hR.le
    nlinarith
  have hu₁ : ‖p₁ - c‖ = R := by rw [← dist_eq_norm, hp₁]
  have hu₂ : ‖p₂ - c‖ = R := by rw [← dist_eq_norm, hp₂]
  have hu₃ : ‖p₃ - c‖ = R := by rw [← dist_eq_norm, hp₃]
  rcases le_total w₁ w₂ with h12 | h21
  · rcases le_total w₂ w₃ with h23 | h32
    · exact hmax_case hu₁ hu₂ hu₃ hw₁ hw₂ hw₃ hsum (h12.trans h23) h23 hcomb
    · have hperm : (p₁ - c) + (p₂ - c) + (p₃ - c) = (p₁ - c) + (p₃ - c) + (p₂ - c) := by abel
      rw [hperm]
      exact hmax_case hu₁ hu₃ hu₂ hw₁ hw₃ hw₂ (by linarith) h12 h32 (by rw [← hcomb]; abel)
  · rcases le_total w₁ w₃ with h13 | h31
    · exact hmax_case hu₁ hu₂ hu₃ hw₁ hw₂ hw₃ hsum h13 (h21.trans h13) hcomb
    · have hperm : (p₁ - c) + (p₂ - c) + (p₃ - c) = (p₂ - c) + (p₃ - c) + (p₁ - c) := by abel
      rw [hperm]
      exact hmax_case hu₂ hu₃ hu₁ hw₂ hw₃ hw₁ (by linarith) h21 h31 (by rw [← hcomb]; abel)

/-- **Case 3b (`main.tex:558–597`)**: if `p₁, p₂, p₃ ∈ S(c, R)` (`R > 0`) contain `c` in their
convex hull and satisfy the three pairwise cyclic blocking bounds, then `r₁ + r₂ + r₃ < R` is
impossible. -/
theorem threeCluster_case3b_contradiction {c p₁ p₂ p₃ : Point d} {R r₁ r₂ r₃ : ℝ} (hR : 0 < R)
    (hp₁ : dist p₁ c = R) (hp₂ : dist p₂ c = R) (hp₃ : dist p₃ c = R)
    {w₁ w₂ w₃ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hsum_w : w₁ + w₂ + w₃ = 1)
    (hcomb : w₁ • (p₁ - c) + w₂ • (p₂ - c) + w₃ • (p₃ - c) = 0)
    (hsum_r : r₁ + r₂ + r₃ < R)
    (h12 : R ^ 2 - ⟪p₁ - c, p₂ - c⟫ ≤ 2 * r₁ * R + 2 * r₂ * R)
    (h23 : R ^ 2 - ⟪p₂ - c, p₃ - c⟫ ≤ 2 * r₂ * R + 2 * r₃ * R)
    (h31 : R ^ 2 - ⟪p₃ - c, p₁ - c⟫ ≤ 2 * r₃ * R + 2 * r₁ * R) :
    False := by
  have hnorm_le := norm_add_three_le_of_convex_combination hR hp₁ hp₂ hp₃ hw₁ hw₂ hw₃ hsum_w hcomb
  have hsq_le : ‖(p₁ - c) + (p₂ - c) + (p₃ - c)‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg ((p₁ - c) + (p₂ - c) + (p₃ - c))]) hnorm_le
  have hexp : ‖(p₁ - c) + (p₂ - c) + (p₃ - c)‖ ^ 2 =
      3 * R ^ 2 + 2 * (⟪p₁ - c, p₂ - c⟫ + ⟪p₂ - c, p₃ - c⟫ + ⟪p₃ - c, p₁ - c⟫) := by
    set u₁ := p₁ - c
    set u₂ := p₂ - c
    set u₃ := p₃ - c
    have hu₁ : ‖u₁‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hp₁]
    have hu₂ : ‖u₂‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hp₂]
    have hu₃ : ‖u₃‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hp₃]
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, hu₁, hu₂, hu₃,
      real_inner_comm u₁ u₃]
    ring
  rw [hexp] at hsq_le
  nlinarith

/-- Extracting three convex-combination weights when `c ∈ convexHull ℝ {p₁, p₂, p₃}`. -/
private theorem exists_three_convex_weights {c p₁ p₂ p₃ : Point d}
    (hc : c ∈ convexHull ℝ ({p₁, p₂, p₃} : Set (Point d))) :
    ∃ w₁ w₂ w₃ : ℝ, 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ 0 ≤ w₃ ∧ w₁ + w₂ + w₃ = 1 ∧
      w₁ • (p₁ - c) + w₂ • (p₂ - c) + w₃ • (p₃ - c) = 0 := by
  classical
  set S : Finset (Point d) := {p₁, p₂, p₃}
  have hfin : ({p₁, p₂, p₃} : Set (Point d)) = (S : Set (Point d)) := by simp [S]
  rw [hfin, Finset.convexHull_eq] at hc
  rcases hc with ⟨w, hw_nn, hw_sum, hw_cm⟩
  have hsub : ∑ x ∈ S, w x • (x - c) = 0 := by
    have hcm : ∑ x ∈ S, w x • x = c := by
      simpa [Finset.centerMass, hw_sum] using hw_cm
    calc ∑ x ∈ S, w x • (x - c)
        = ∑ x ∈ S, (w x • x - w x • c) := Finset.sum_congr rfl fun x _ ↦ smul_sub _ _ _
      _ = (∑ x ∈ S, w x • x) - ∑ x ∈ S, w x • c := Finset.sum_sub_distrib _ _
      _ = c - (∑ x ∈ S, w x) • c := by rw [hcm, ← Finset.sum_smul]
      _ = 0 := by rw [hw_sum, one_smul, sub_self]
  by_cases h12 : p₁ = p₂
  · subst h12
    by_cases h13 : p₁ = p₃
    · subst h13
      have hS : S = {p₁} := by simp [S]
      rw [hS] at hw_sum hsub
      simp only [Finset.sum_singleton] at hw_sum hsub
      exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by
        rw [hw_sum] at hsub; simpa using hsub⟩
    · have hS : S = {p₁, p₃} := by ext x; simp [S]
      have h13_mem : p₁ ∈ S := by simp [S]
      have h3_mem : p₃ ∈ S := by simp [S]
      rw [hS] at hw_sum hsub
      rw [Finset.sum_pair h13] at hw_sum hsub
      exact ⟨w p₁, 0, w p₃, hw_nn p₁ h13_mem, le_rfl, hw_nn p₃ h3_mem, by linarith, by
        simpa using hsub⟩
  · by_cases h13 : p₁ = p₃
    · subst h13
      have hS : S = {p₁, p₂} := by ext x; simp [S]; tauto
      have h1_mem : p₁ ∈ S := by simp [S]
      have h2_mem : p₂ ∈ S := by simp [S]
      rw [hS] at hw_sum hsub
      rw [Finset.sum_pair h12] at hw_sum hsub
      exact ⟨w p₁, w p₂, 0, hw_nn p₁ h1_mem, hw_nn p₂ h2_mem, le_rfl, by linarith, by
        simpa using hsub⟩
    · by_cases h23 : p₂ = p₃
      · subst h23
        have hS : S = {p₁, p₂} := by ext x; simp [S]
        have h1_mem : p₁ ∈ S := by simp [S]
        have h2_mem : p₂ ∈ S := by simp [S]
        rw [hS] at hw_sum hsub
        rw [Finset.sum_pair h12] at hw_sum hsub
        exact ⟨w p₁, w p₂, 0, hw_nn p₁ h1_mem, hw_nn p₂ h2_mem, le_rfl, by linarith, by
          simpa using hsub⟩
      · have hnot1 : p₁ ∉ ({p₂, p₃} : Finset (Point d)) := by simp [h12, h13]
        have hsum3 : ∑ x ∈ S, w x = w p₁ + w p₂ + w p₃ := by
          simp only [S, Finset.sum_insert hnot1, Finset.sum_pair h23]
          ring
        have hsub3 : ∑ x ∈ S, w x • (x - c) =
            w p₁ • (p₁ - c) + w p₂ • (p₂ - c) + w p₃ • (p₃ - c) := by
          simp only [S, Finset.sum_insert hnot1, Finset.sum_pair h23]
          abel
        have h1_mem : p₁ ∈ S := by simp [S]
        have h2_mem : p₂ ∈ S := by simp [S]
        have h3_mem : p₃ ∈ S := by simp [S]
        exact ⟨w p₁, w p₂, w p₃, hw_nn p₁ h1_mem, hw_nn p₂ h2_mem, hw_nn p₃ h3_mem,
          by linarith, by rw [← hsub3, hsub]⟩

/-- Helper for **Case 3** (`main.tex:498–597`): when `p₀, p₁, p₂ ∈ S(c, R)` (`R > 0`) contain `c`
in their convex hull and lie in three distinct clusters `C 0, C 1, C 2` with
`r(C 0) + r(C 1) + r(C 2) < R`, some line orthogonal to one of `d(p₀), d(p₁), d(p₂)` separates
the corresponding cluster `C i` from the union of the other two. -/
private theorem threeCluster_case3_all_distinct {c : Point d} {R : ℝ} (hR : 0 < R)
    {p : Fin 3 → Point d} (hp_dist : ∀ i, dist (p i) c = R)
    {wt : Fin 3 → ℝ} (hw_nn : ∀ i, 0 ≤ wt i) (hw_sum : wt 0 + wt 1 + wt 2 = 1)
    (hcomb : wt 0 • (p 0 - c) + wt 1 • (p 1 - c) + wt 2 • (p 2 - c) = 0)
    {C : Fin 3 → Finset (Point d)} (hpC : ∀ i, p i ∈ C i)
    (hsum_r : mebRadius (C 0) + mebRadius (C 1) + mebRadius (C 2) < R) :
    ∃ i : Fin 3, ∃ H : Hyperplane d, H.OrthogonalToDiameter c (p i) ∧
      H.Separates (C i : Set (Point d))
        (((Finset.univ.erase i).biUnion C : Finset (Point d)) : Set (Point d)) := by
  have hne : ∀ i : Fin 3, (C i).Nonempty := fun i ↦ ⟨p i, hpC i⟩
  let ci : Fin 3 → Point d := fun i ↦ mebCenter (C i) (hne i)
  let ri : Fin 3 → ℝ := fun i ↦ mebRadius (C i)
  let vi : Fin 3 → Point d := fun i ↦ p i - c
  have hvi_norm : ∀ i, ‖vi i‖ = R := fun i ↦ by rw [← dist_eq_norm, hp_dist i]
  have hci_lb : ∀ i, R ^ 2 - 2 * ri i * R ≤ ⟪ci i - c, vi i⟫ - ri i * R := fun i ↦ by
    have hpi : dist (p i) (ci i) ≤ ri i := dist_le_mebRadius (hne i) (hpC i)
    have h1 : ⟪p i - ci i, vi i⟫ ≤ ri i * R := by
      calc ⟪p i - ci i, vi i⟫ ≤ ‖p i - ci i‖ * ‖vi i‖ := real_inner_le_norm _ _
        _ = dist (p i) (ci i) * R := by rw [← dist_eq_norm, hvi_norm i]
        _ ≤ ri i * R := mul_le_mul_of_nonneg_right hpi hR.le
    have h2 : ⟪p i - ci i, vi i⟫ = R ^ 2 - ⟪ci i - c, vi i⟫ := by
      have hrew : p i - ci i = vi i - (ci i - c) := by simp only [vi]; abel
      rw [hrew, inner_sub_left, real_inner_self_eq_norm_sq, hvi_norm i]
    linarith
  let blocks : Fin 3 → Fin 3 → Prop := fun j i ↦
    ⟪ci i - c, vi i⟫ - ri i * R ≤ ⟪ci j - c, vi i⟫ + ri j * R
  by_cases hsep_exists : ∃ i : Fin 3, ∀ j : Fin 3, j ≠ i → ¬ blocks j i
  · rcases hsep_exists with ⟨i, hnoblock⟩
    have hv_ne : c - p i ≠ 0 := by
      intro h0
      have h1 : ‖c - p i‖ = R := by rw [← dist_eq_norm, dist_comm, hp_dist i]
      rw [h0, norm_zero] at h1
      linarith
    have hstrict : ∀ a ∈ C i, ∀ b ∈ (Finset.univ.erase i).biUnion C,
        ⟪a, c - p i⟫ < ⟪b, c - p i⟫ := by
      intro a ha b hb
      rcases Finset.mem_biUnion.mp hb with ⟨j, hj_mem, hbj⟩
      have hji : j ≠ i := (Finset.mem_erase.mp hj_mem).1
      have hnb : ⟪ci j - c, vi i⟫ + ri j * R < ⟪ci i - c, vi i⟫ - ri i * R :=
        lt_of_not_ge (hnoblock j hji)
      have ha_lb : ⟪ci i - c, vi i⟫ - ri i * R ≤ ⟪a - c, vi i⟫ := by
        have hda : ‖ci i - a‖ ≤ ri i := by
          rw [← dist_eq_norm, dist_comm]
          exact dist_le_mebRadius (hne i) ha
        have h1 : ⟪ci i - a, vi i⟫ ≤ ri i * R := by
          calc ⟪ci i - a, vi i⟫ ≤ ‖ci i - a‖ * ‖vi i‖ := real_inner_le_norm _ _
            _ = ‖ci i - a‖ * R := by rw [hvi_norm i]
            _ ≤ ri i * R := mul_le_mul_of_nonneg_right hda hR.le
        have hrew : a - c = (ci i - c) - (ci i - a) := by abel
        rw [hrew, inner_sub_left (ci i - c) (ci i - a)]
        linarith
      have hb_ub : ⟪b - c, vi i⟫ ≤ ⟪ci j - c, vi i⟫ + ri j * R := by
        have hdb : ‖b - ci j‖ ≤ ri j := by
          rw [← dist_eq_norm]
          exact dist_le_mebRadius (hne j) hbj
        have h1 : ⟪b - ci j, vi i⟫ ≤ ri j * R := by
          calc ⟪b - ci j, vi i⟫ ≤ ‖b - ci j‖ * ‖vi i‖ := real_inner_le_norm _ _
            _ = ‖b - ci j‖ * R := by rw [hvi_norm i]
            _ ≤ ri j * R := mul_le_mul_of_nonneg_right hdb hR.le
        have hrew : b - c = (b - ci j) + (ci j - c) := by abel
        rw [hrew, inner_add_left]
        linarith
      have hlt_v : ⟪b - c, vi i⟫ < ⟪a - c, vi i⟫ := by linarith
      have hneg : c - p i = -vi i := by simp only [vi]; abel
      rw [hneg, inner_neg_right, inner_neg_right]
      rw [inner_sub_left, inner_sub_left] at hlt_v
      linarith
    rcases exists_hyperplane_separates_of_forall_lt hv_ne (C i) ((Finset.univ.erase i).biUnion C)
        hstrict with ⟨H, hnorm, hsep⟩
    exact ⟨i, H, H.orthogonalToDiameter_of_normal_eq hnorm, hsep⟩
  · -- Every cluster is blocked by another cluster: contradiction via Case 3a or Case 3b
    exfalso
    push Not at hsep_exists
    have hblk_a : ∀ j i, blocks j i → R ^ 2 - ⟪ci j - c, p i - c⟫ ≤ 2 * ri i * R + ri j * R := by
      intro j i hji
      have h1 := hci_lb i
      have h2 : ⟪ci i - c, vi i⟫ - ri i * R ≤ ⟪ci j - c, vi i⟫ + ri j * R := hji
      change R ^ 2 - ⟪ci j - c, vi i⟫ ≤ 2 * ri i * R + ri j * R
      linarith
    have hblk_b : ∀ j i, blocks j i → R ^ 2 - ⟪p j - c, p i - c⟫ ≤ 2 * ri j * R + 2 * ri i * R := by
      intro j i hji
      have ha := hblk_a j i hji
      have hpj : ‖ci j - p j‖ ≤ ri j := by
        rw [← dist_eq_norm, dist_comm]
        exact dist_le_mebRadius (hne j) (hpC j)
      have h1 : ⟪ci j - p j, p i - c⟫ ≤ ri j * R := by
        calc ⟪ci j - p j, p i - c⟫ ≤ ‖ci j - p j‖ * ‖p i - c‖ := real_inner_le_norm _ _
          _ = ‖ci j - p j‖ * R := by rw [← dist_eq_norm (p i) c, hp_dist i]
          _ ≤ ri j * R := mul_le_mul_of_nonneg_right hpj hR.le
      have hrew : ci j - c = (ci j - p j) + (p j - c) := by abel
      rw [hrew, inner_add_left] at ha
      linarith
    rcases hsep_exists 0 with ⟨b0, hb0_ne, hb0⟩
    rcases hsep_exists 1 with ⟨b1, hb1_ne, hb1⟩
    rcases hsep_exists 2 with ⟨b2, hb2_ne, hb2⟩
    have hnn0 : 0 ≤ ri 0 := mebRadius_nonneg (C 0)
    have hnn1 : 0 ≤ ri 1 := mebRadius_nonneg (C 1)
    have hnn2 : 0 ≤ ri 2 := mebRadius_nonneg (C 2)
    fin_cases b0 <;> fin_cases b1 <;> fin_cases b2
    all_goals try exact absurd rfl hb0_ne
    all_goals try exact absurd rfl hb1_ne
    all_goals try exact absurd rfl hb2_ne
    · -- (1, 0, 0): 0 blocks 1 and 2
      exact threeCluster_case3a_contradiction hR hnn1 hnn2 (hp_dist 1) (hp_dist 0) (hp_dist 2)
        (hw_nn 1) (hw_nn 0) (hw_nn 2) (by linarith) (by rw [← hcomb]; abel) (by linarith)
        (dist_le_mebRadius (hne 0) (hpC 0)) (hblk_a 0 1 hb1) (hblk_a 0 2 hb2)
    · -- (1, 0, 1): 1 blocks 0 and 2
      exact threeCluster_case3a_contradiction hR hnn0 hnn2 (hp_dist 0) (hp_dist 1) (hp_dist 2)
        (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_sum hcomb hsum_r
        (dist_le_mebRadius (hne 1) (hpC 1)) (hblk_a 1 0 hb0) (hblk_a 1 2 hb2)
    · -- (1, 2, 0): cycle 1->0, 2->1, 0->2
      exact threeCluster_case3b_contradiction hR (hp_dist 0) (hp_dist 1) (hp_dist 2)
        (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_sum hcomb hsum_r
        (by rw [real_inner_comm, add_comm]; exact hblk_b 1 0 hb0)
        (by rw [real_inner_comm, add_comm]; exact hblk_b 2 1 hb1)
        (by rw [real_inner_comm, add_comm]; exact hblk_b 0 2 hb2)
    · -- (1, 2, 1): 1 blocks 0 and 2
      exact threeCluster_case3a_contradiction hR hnn0 hnn2 (hp_dist 0) (hp_dist 1) (hp_dist 2)
        (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_sum hcomb hsum_r
        (dist_le_mebRadius (hne 1) (hpC 1)) (hblk_a 1 0 hb0) (hblk_a 1 2 hb2)
    · -- (2, 0, 0): 0 blocks 1 and 2
      exact threeCluster_case3a_contradiction hR hnn1 hnn2 (hp_dist 1) (hp_dist 0) (hp_dist 2)
        (hw_nn 1) (hw_nn 0) (hw_nn 2) (by linarith) (by rw [← hcomb]; abel) (by linarith)
        (dist_le_mebRadius (hne 0) (hpC 0)) (hblk_a 0 1 hb1) (hblk_a 0 2 hb2)
    · -- (2, 0, 1): cycle 0->1, 1->2, 2->0
      exact threeCluster_case3b_contradiction hR (hp_dist 0) (hp_dist 1) (hp_dist 2)
        (hw_nn 0) (hw_nn 1) (hw_nn 2) hw_sum hcomb hsum_r
        (hblk_b 0 1 hb1) (hblk_b 1 2 hb2) (hblk_b 2 0 hb0)
    · -- (2, 2, 0): 2 blocks 0 and 1
      exact threeCluster_case3a_contradiction hR hnn0 hnn1 (hp_dist 0) (hp_dist 2) (hp_dist 1)
        (hw_nn 0) (hw_nn 2) (hw_nn 1) (by linarith) (by rw [← hcomb]; abel) (by linarith)
        (dist_le_mebRadius (hne 2) (hpC 2)) (hblk_a 2 0 hb0) (hblk_a 2 1 hb1)
    · -- (2, 2, 1): 2 blocks 0 and 1
      exact threeCluster_case3a_contradiction hR hnn0 hnn1 (hp_dist 0) (hp_dist 2) (hp_dist 1)
        (hw_nn 0) (hw_nn 2) (hw_nn 1) (by linarith) (by rw [← hcomb]; abel) (by linarith)
        (dist_le_mebRadius (hne 2) (hpC 2)) (hblk_a 2 0 hb0) (hblk_a 2 1 hb1)

/-- **Repaired Lemma 5 (, `main.tex:425–431`)**:
For any finite point set `P` in the Euclidean plane (`ℝ²`) and three points `p₁, p₂, p₃ ∈ P`
(with potentially `p₂ = p₃`) defining `MED(P)`, there exists an optimal 3-MinSumRadius clustering
`C` of `P`, a point `q ∈ {p₁, p₂, p₃}`, a line `H` orthogonal to `d(q)`, and a cluster index
`i : Fin 3` such that `H` separates `C i` from the union of the other two clusters. -/
theorem exists_optimal_threeClustering_separated_plane {P : Finset (Point 2)}
    {p₁ p₂ p₃ : Point 2} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P)
    (hdef : med ({p₁, p₂, p₃} : Finset (Point 2)) = med P) :
    ∃ C : Fin 3 → Finset (Point 2), IsOptimalClustering P C ∧
      ∃ q ∈ ({p₁, p₂, p₃} : Finset (Point 2)), ∃ H : Hyperplane 2,
        H.OrthogonalToDiameter (mebCenter P ⟨p₁, hp₁⟩) q ∧
        ∃ i : Fin 3, H.Separates (C i : Set (Point 2))
          (((Finset.univ.erase i).biUnion C : Finset (Point 2)) : Set (Point 2)) := by
  classical
  have hP : P.Nonempty := ⟨p₁, hp₁⟩
  set c := mebCenter P hP
  set R := mebRadius P
  let Q : Finset (Point 2) := {p₁, p₂, p₃}
  have hQ_ne : Q.Nonempty := ⟨p₁, by simp [Q]⟩
  have hQ_subP : Q ⊆ P := by
    intro x hx
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  rcases exists_optimalClustering P (by norm_num : 0 < 3) with ⟨C, hC_opt⟩
  have hcost_le : clusteringCost C ≤ R := hC_opt.cost_le_mebRadius (by norm_num)
  by_cases hlt : clusteringCost C < R
  · have hR_pos : 0 < R := lt_of_le_of_lt (clusteringCost_nonneg C) hlt
    have hsum_r : mebRadius (C 0) + mebRadius (C 1) + mebRadius (C 2) < R := by
      simpa [clusteringCost_eq_sum, Fin.sum_univ_three] using hlt
    have hQ_eq := (meb_eq_iff hQ_ne hP).mp hdef
    -- Restrict `Q` to its boundary points `Q' ⊆ {p₁, p₂, p₃}` on `S(c, R)`
    let Q' : Finset (Point 2) := Q.filter fun q ↦ dist q (mebCenter Q hQ_ne) = mebRadius Q
    have hQ'_spec := meb_filter_sphere_eq hQ_ne
    have hQ'_ne : Q'.Nonempty := hQ'_spec.1
    have hQ'_meb : meb Q' = meb P := hQ'_spec.2.trans hdef
    have hQ'_eq := (meb_eq_iff hQ'_ne hP).mp hQ'_meb
    have hQ'_subQ : Q' ⊆ Q := Finset.filter_subset _ _
    have hQ'_sphere : ∀ q ∈ Q', dist q c = R := fun q hq ↦ by
      have hmem := (Finset.mem_filter.mp hq).2
      rwa [hQ_eq.1, hQ_eq.2] at hmem
    have hc_in_Q' : c ∈ convexHull ℝ (Q' : Set (Point 2)) := by
      change mebCenter P hP ∈ convexHull ℝ (Q' : Set (Point 2))
      rw [← hQ'_eq.1]
      exact mebCenter_mem_convexHull hQ'_ne
    -- Extract a 3-element surjection `q₀, q₁, q₂ ∈ Q'` whose convex hull contains `c`
    have hQ'_card_le : Q'.card ≤ 3 :=
      (Finset.card_le_card hQ'_subQ).trans (by
        calc Q.card ≤ ({p₂, p₃} : Finset (Point 2)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({p₃} : Finset (Point 2)).card + 1 + 1 := by
              have := Finset.card_insert_le p₂ ({p₃} : Finset (Point 2)); omega
          _ = 3 := by simp)
    have hex_triple : ∃ q₀ q₁ q₂ : Point 2,
        q₀ ∈ Q' ∧ q₁ ∈ Q' ∧ q₂ ∈ Q' ∧ (Q' : Set (Point 2)) = {q₀, q₁, q₂} := by
      rcases hQ'_ne with ⟨a, ha⟩
      let R1 := Q'.erase a
      by_cases hR1 : R1.Nonempty
      · rcases hR1 with ⟨b, hb⟩
        have hbQ' : b ∈ Q' := Finset.mem_of_mem_erase hb
        let R2 := R1.erase b
        by_cases hR2 : R2.Nonempty
        · rcases hR2 with ⟨d0, hd0⟩
          have hd0R1 : d0 ∈ R1 := Finset.mem_of_mem_erase hd0
          have hd0Q' : d0 ∈ Q' := Finset.mem_of_mem_erase hd0R1
          have hsub3 : ({a, b, d0} : Finset (Point 2)) ⊆ Q' := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hda : d0 ≠ a := (Finset.mem_erase.mp hd0R1).1
          have hdb : d0 ≠ b := (Finset.mem_erase.mp hd0).1
          have hcard3 : ({a, b, d0} : Finset (Point 2)).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hba.symm, hda.symm]),
              Finset.card_pair hdb.symm]
          have heqQ' : ({a, b, d0} : Finset (Point 2)) = Q' :=
            Finset.eq_of_subset_of_card_le hsub3 (by omega)
          refine ⟨a, b, d0, ha, hbQ', hd0Q', ?_⟩
          rw [← heqQ']
          simp
        · have hR2e : R2 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR2
          refine ⟨a, b, b, ha, hbQ', hbQ', ?_⟩
          ext x
          simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · intro hx
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · have hxR2 : x ∈ R2 :=
                  Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
                rw [hR2e] at hxR2
                exact absurd hxR2 (Finset.notMem_empty x)
          · rintro (rfl | rfl | rfl) <;> assumption
      · have hR1e : R1 = ∅ := Finset.not_nonempty_iff_eq_empty.mp hR1
        refine ⟨a, a, a, ha, ha, ha, ?_⟩
        ext x
        simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl hxa
          · have hxR1 : x ∈ R1 := Finset.mem_erase.mpr ⟨hxa, hx⟩
            rw [hR1e] at hxR1
            exact absurd hxR1 (Finset.notMem_empty x)
        · rintro (rfl | rfl | rfl) <;> exact ha
    rcases hex_triple with ⟨q₀, q₁, q₂, hq₀, hq₁, hq₂, hQ'_set⟩
    rw [hQ'_set] at hc_in_Q'
    rcases exists_three_convex_weights hc_in_Q' with
      ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hcomb⟩
    have hd₀ : dist q₀ c = R := hQ'_sphere q₀ hq₀
    have hd₁ : dist q₁ c = R := hQ'_sphere q₁ hq₁
    have hd₂ : dist q₂ c = R := hQ'_sphere q₂ hq₂
    rcases hC_opt.isClustering.exists_mem (hQ_subP (hQ'_subQ hq₀)) with ⟨i₀, hi₀⟩
    rcases hC_opt.isClustering.exists_mem (hQ_subP (hQ'_subQ hq₁)) with ⟨i₁, hi₁⟩
    rcases hC_opt.isClustering.exists_mem (hQ_subP (hQ'_subQ hq₂)) with ⟨i₂, hi₂⟩
    -- Given an antipodal pair `(q, q*)` in two distinct clusters `C a` and `C b`, apply Case 1
    have hfrom_antipodal : ∀ {q : Point 2}, q ∈ Q → dist q c = R →
        ∀ {a b : Fin 3}, a ≠ b → q ∈ meb (C a) → antipodal c q ∈ meb (C b) →
        ∃ q' ∈ Q, ∃ H : Hyperplane 2, H.OrthogonalToDiameter c q' ∧
          ∃ idx : Fin 3, H.Separates (C idx : Set (Point 2))
            (((Finset.univ.erase idx).biUnion C : Finset (Point 2)) : Set (Point 2)) := by
      intro q hqQ hqd a b hab hqa hqb
      -- Identify the third cluster index `e`
      have hex_e : ∃ e : Fin 3, e ≠ a ∧ e ≠ b ∧
          Finset.univ.erase a = {b, e} ∧ Finset.univ.erase b = {a, e} ∧
          mebRadius (C a) + mebRadius (C b) + mebRadius (C e) < R := by
        fin_cases a <;> fin_cases b <;> dsimp only
        · exact absurd rfl hab
        · refine ⟨2, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 0) + mebRadius (C 1) + mebRadius (C 2) < R; linarith
        · refine ⟨1, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 0) + mebRadius (C 2) + mebRadius (C 1) < R; linarith
        · refine ⟨2, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 1) + mebRadius (C 0) + mebRadius (C 2) < R; linarith
        · exact absurd rfl hab
        · refine ⟨0, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 1) + mebRadius (C 2) + mebRadius (C 0) < R; linarith
        · refine ⟨1, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 2) + mebRadius (C 0) + mebRadius (C 1) < R; linarith
        · refine ⟨0, by decide, by decide, by decide, by decide, ?_⟩
          change mebRadius (C 2) + mebRadius (C 1) + mebRadius (C 0) < R; linarith
        · exact absurd rfl hab
      rcases hex_e with ⟨e, hea, heb, herase_a, herase_b, hsum_abe⟩
      rcases threeCluster_case1_antipodal hR_pos hqd hqa hqb hsum_abe with
        ⟨H, _, horth, hsepA | hsepB⟩
      · refine ⟨q, hqQ, H, horth, a, ?_⟩
        rw [herase_a, Finset.biUnion_insert, Finset.singleton_biUnion]
        exact hsepA
      · refine ⟨q, hqQ, H, horth, b, ?_⟩
        rw [herase_b, Finset.biUnion_insert, Finset.singleton_biUnion]
        exact hsepB
    -- Helper: no single cluster can contain all three defining points `q₀, q₁, q₂`
    have hnot_all_same : ∀ idx : Fin 3, ¬ (q₀ ∈ C idx ∧ q₁ ∈ C idx ∧ q₂ ∈ C idx) := by
      rintro idx ⟨h0, h1, h2⟩
      have hQ'_subC : Q' ⊆ C idx := by
        intro x hx
        have hx' : x ∈ ({q₀, q₁, q₂} : Set (Point 2)) := by rw [← hQ'_set]; exact hx
        rcases hx' with rfl | rfl | rfl <;> assumption
      have hR_le : R ≤ mebRadius (C idx) := by
        change mebRadius P ≤ mebRadius (C idx)
        rw [← hQ'_eq.2]
        exact mebRadius_mono hQ'_subC
      have hr0 : 0 ≤ mebRadius (C 0) := mebRadius_nonneg _
      have hr1 : 0 ≤ mebRadius (C 1) := mebRadius_nonneg _
      have hr2 : 0 ≤ mebRadius (C 2) := mebRadius_nonneg _
      fin_cases idx
      · change R ≤ mebRadius (C 0) at hR_le; linarith
      · change R ≤ mebRadius (C 1) at hR_le; linarith
      · change R ≤ mebRadius (C 2) at hR_le; linarith
    have hr_lt : ∀ idx : Fin 3, mebRadius (C idx) < R := fun idx ↦ by
      have hr0 : 0 ≤ mebRadius (C 0) := mebRadius_nonneg _
      have hr1 : 0 ≤ mebRadius (C 1) := mebRadius_nonneg _
      have hr2 : 0 ≤ mebRadius (C 2) := mebRadius_nonneg _
      fin_cases idx
      · change mebRadius (C 0) < R; linarith
      · change mebRadius (C 1) < R; linarith
      · change mebRadius (C 2) < R; linarith
    -- Case split on whether two of `q₀, q₁, q₂` share a cluster (Cases 1 & 2) or all 3 are distinct
    by_cases h01 : i₀ = i₁
    · have h20 : i₂ ≠ i₀ := fun heq ↦ hnot_all_same i₀ ⟨hi₀, h01 ▸ hi₁, heq ▸ hi₂⟩
      have hant : antipodal c q₂ ∈ meb (C i₀) :=
        mem_meb_antipodal_of_convex_combination hR_pos hd₀ hd₁ hd₂ hw₀ hw₁ hw₂ hw_sum hcomb
          hi₀ (h01 ▸ hi₁) (hr_lt i₀)
      rcases hfrom_antipodal (hQ'_subQ hq₂) hd₂ h20 (subset_meb (C i₂) hi₂) hant with
        ⟨q, hq, H, horth, idx, hsep⟩
      exact ⟨C, hC_opt, q, hq, H, horth, idx, hsep⟩
    · by_cases h02 : i₀ = i₂
      · have h10 : i₁ ≠ i₀ := fun heq ↦ h01 heq.symm
        have hcomb' : w₀ • (q₀ - c) + w₂ • (q₂ - c) + w₁ • (q₁ - c) = 0 := by
          rw [← hcomb]; abel
        have hant : antipodal c q₁ ∈ meb (C i₀) :=
          mem_meb_antipodal_of_convex_combination hR_pos hd₀ hd₂ hd₁ hw₀ hw₂ hw₁
            (by linarith) hcomb' hi₀ (h02 ▸ hi₂) (hr_lt i₀)
        rcases hfrom_antipodal (hQ'_subQ hq₁) hd₁ h10 (subset_meb (C i₁) hi₁) hant with
          ⟨q, hq, H, horth, idx, hsep⟩
        exact ⟨C, hC_opt, q, hq, H, horth, idx, hsep⟩
      · by_cases h12 : i₁ = i₂
        · have h01' : i₀ ≠ i₁ := h01
          have hcomb' : w₁ • (q₁ - c) + w₂ • (q₂ - c) + w₀ • (q₀ - c) = 0 := by
            rw [← hcomb]; abel
          have hant : antipodal c q₀ ∈ meb (C i₁) :=
            mem_meb_antipodal_of_convex_combination hR_pos hd₁ hd₂ hd₀ hw₁ hw₂ hw₀
              (by linarith) hcomb' hi₁ (h12 ▸ hi₂) (hr_lt i₁)
          rcases hfrom_antipodal (hQ'_subQ hq₀) hd₀ h01' (subset_meb (C i₀) hi₀) hant with
            ⟨q, hq, H, horth, idx, hsep⟩
          exact ⟨C, hC_opt, q, hq, H, horth, idx, hsep⟩
        · -- Case 3: `i₀, i₁, i₂` are pairwise distinct, forming a permutation of `Fin 3`
          let σ : Fin 3 → Fin 3 := ![i₀, i₁, i₂]
          have hσ_inj : Function.Injective σ := by
            intro a b hab
            fin_cases a <;> fin_cases b <;> dsimp only [σ] at hab
            · rfl
            · exact absurd hab h01
            · exact absurd hab h02
            · exact absurd hab.symm h01
            · rfl
            · exact absurd hab h12
            · exact absurd hab.symm h02
            · exact absurd hab.symm h12
            · rfl
          let e : Equiv.Perm (Fin 3) :=
            Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
          let C' : Fin 3 → Finset (Point 2) := fun j ↦ C (e j)
          let p' : Fin 3 → Point 2 := ![q₀, q₁, q₂]
          let w' : Fin 3 → ℝ := ![w₀, w₁, w₂]
          have hp'_dist : ∀ j, dist (p' j) c = R := by
            intro j; fin_cases j <;> assumption
          have hw'_nn : ∀ j, 0 ≤ w' j := by
            intro j; fin_cases j <;> assumption
          have hp'C' : ∀ j, p' j ∈ C' j := by
            intro j; fin_cases j <;> assumption
          have hsum_C' : mebRadius (C' 0) + mebRadius (C' 1) + mebRadius (C' 2) < R := by
            have heq_sum : ∑ j : Fin 3, mebRadius (C' j) = ∑ j : Fin 3, mebRadius (C j) :=
              Equiv.sum_comp e (fun j ↦ mebRadius (C j))
            simp only [Fin.sum_univ_three] at heq_sum
            linarith
          rcases threeCluster_case3_all_distinct hR_pos hp'_dist hw'_nn hw_sum hcomb hp'C'
              hsum_C' with ⟨j, H, horth, hsep⟩
          have hp'Q : p' j ∈ Q := by
            fin_cases j
            · exact hQ'_subQ hq₀
            · exact hQ'_subQ hq₁
            · exact hQ'_subQ hq₂
          refine ⟨C, hC_opt, p' j, hp'Q, H, horth, e j, ?_⟩
          have hbiu : (Finset.univ.erase (e j)).biUnion C = (Finset.univ.erase j).biUnion C' := by
            ext x
            simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true, C']
            constructor
            · rintro ⟨m, hme, hxm⟩
              exact ⟨e.symm m, fun h ↦ hme (by rw [← h, e.apply_symm_apply]),
                by simpa using hxm⟩
            · rintro ⟨m, hmj, hxm⟩
              exact ⟨e m, fun h ↦ hmj (e.injective h), hxm⟩
          rw [hbiu]
          exact hsep
  · -- Case `clusteringCost C = R`: trivial clustering `(P, ∅, ∅)` is optimal
    have heq : clusteringCost C = R := le_antisymm hcost_le (not_lt.mp hlt)
    let C₀ : Fin 3 → Finset (Point 2) := singleCluster P (by norm_num)
    have hC₀_opt : IsOptimalClustering P C₀ := by
      refine isOptimalClustering_iff.mpr ⟨isClustering_singleCluster P (by norm_num), fun D hD ↦ ?_⟩
      rw [clusteringCost_singleCluster]
      change R ≤ clusteringCost D
      rw [← heq]
      exact hC_opt.le_of_isClustering hD
    rcases exists_hyperplane_separates_empty P c p₁ with ⟨H, horth, hsep⟩
    refine ⟨C₀, hC₀_opt, p₁, by simp, H, horth, 0, ?_⟩
    have hC0_zero : C₀ 0 = P := singleCluster_zero P (by norm_num)
    have hbiu_empty : (Finset.univ.erase (0 : Fin 3)).biUnion C₀ = ∅ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.notMem_empty, iff_false, not_exists, not_and]
      intro j hj
      change x ∉ singleCluster P (by norm_num : 0 < 3) j
      rw [singleCluster_of_ne P (by norm_num) hj]
      exact Finset.notMem_empty x
    rw [hC0_zero, hbiu_empty]
    simpa using hsep

end ThreeClusteringHelpers

end Papers.arxiv_2312_08803
