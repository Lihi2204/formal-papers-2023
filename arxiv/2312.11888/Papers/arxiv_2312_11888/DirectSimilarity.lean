module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Fang, Xiaolei Li, Lihua Xie,
   "Angle-Displacement Rigidity Theory with Application to Distributed Network Localization",
   arXiv:2312.11888 (v1), https://arxiv.org/abs/2312.11888, DOI:
   https://doi.org/10.1109/TAC.2020.3012630. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11888.Displacement

import Mathlib.LinearAlgebra.CrossProduct

/-!
# Direct Similarity and Quadrilateral Direct Similarity

This module formalizes direct similarity and positive direct similarity of 3-D point
configurations, invariance of angle and displacement constraints under direct similarity, and
quadrilateral direct similarity from angle and coplanar displacement constraints in Lean with
standard axioms.

## Main declarations

- **Direct similarity relations**: `AreDirectlySimilar`, `ArePosDirectlySimilar`, equivalence
  lemmas (`areDirectlySimilar_refl`, `areDirectlySimilar_symm`, `areDirectlySimilar_trans`,
  `arePosDirectlySimilar_refl`, `arePosDirectlySimilar_symm`, `arePosDirectlySimilar_trans`),
  and `areDirectlySimilar_of_pos`.
- **Constraint and angle invariance**: `isAnglePairConstraint_of_areDirectlySimilar`,
  `isTriangleAngleConstraint_of_areDirectlySimilar`, `isDispConstraint_of_areDirectlySimilar`,
  `isCoplanarDispConstraint_of_areDirectlySimilar`, `angle_eq_of_areDirectlySimilar`.
- **Quadrilateral direct similarity**: `quadrilateral_directSimilarity`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section II.E (Angle and Displacement Constraints based Similar Networks): quadrilateral
  direct similarity (`\diamondsuit_{ijkh}(p)` and `\diamondsuit_{ijkh}(q)`).
-/

@[expose] public section

open scoped InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section II.E: Direct Similarity and Quadrilateral Direct Similarity -/

section DirectSimilarity

variable {V : Type*}

/-- Direct similarity of two 3-D configurations: there exist $s \ne 0$, $Q \in \mathrm{SO}(3)$,
and $t \in \mathbb{R}^3$ with $q_v = s Q p_v + t$ for all $v$. -/
def AreDirectlySimilar (p q : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
    s ≠ 0 ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ v, q v = s • Q.toEuclideanLin (p v) + t

/-- Definitional unfolding of `AreDirectlySimilar`. -/
theorem areDirectlySimilar_def (p q : V → EuclideanSpace ℝ (Fin 3)) :
    AreDirectlySimilar p q ↔
      ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
        s ≠ 0 ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ v, q v = s • Q.toEuclideanLin (p v) + t :=
  Iff.rfl

/-- Characterization of `AreDirectlySimilar`. -/
theorem areDirectlySimilar_iff (p q : V → EuclideanSpace ℝ (Fin 3)) :
    AreDirectlySimilar p q ↔
      ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
        s ≠ 0 ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ v, q v = s • Q.toEuclideanLin (p v) + t :=
  Iff.rfl

/-- Reflexivity of `AreDirectlySimilar`. -/
theorem areDirectlySimilar_refl (p : V → EuclideanSpace ℝ (Fin 3)) :
    AreDirectlySimilar p p := by
  refine ⟨1, 1, 0, one_ne_zero, one_mem _, fun v => ?_⟩
  simp

/-- Helper showing that the transpose of a matrix in $\mathrm{SO}(3)$ belongs to
$\mathrm{SO}(3)$. -/
theorem transpose_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    Qᵀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ ⊢
  exact ⟨Matrix.transpose_mem_unitaryGroup_iff.mpr hQ.1, by rw [Matrix.det_transpose, hQ.2]⟩

private lemma transpose_mul_self_of_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) : Qᵀ * Q = 1 := by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff'] at hQ
  exact hQ.1

private lemma mul_toEuclideanLin {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (x : EuclideanSpace ℝ (Fin 3)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x :=
  (LinearMap.congr_fun (Matrix.toLpLin_mul_same 2 A B) x).symm

private lemma transpose_toEuclideanLin_comp_self {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Qᵀ.toEuclideanLin (Q.toEuclideanLin x) = x := by
  rw [mul_toEuclideanLin, transpose_mul_self_of_mem_specialOrthogonalGroup hQ,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Symmetry of `AreDirectlySimilar`. -/
theorem areDirectlySimilar_symm {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) : AreDirectlySimilar q p := by
  obtain ⟨s, Q, t, hs, hQ, hmap⟩ := hpq
  refine ⟨s⁻¹, Qᵀ, -(s⁻¹ • Qᵀ.toEuclideanLin t), inv_ne_zero hs,
    transpose_mem_specialOrthogonalGroup hQ, fun v => ?_⟩
  rw [hmap v, map_add, map_smul, transpose_toEuclideanLin_comp_self hQ, smul_add, smul_smul,
    inv_mul_cancel₀ hs, one_smul]
  abel

/-- Transitivity of `AreDirectlySimilar`. -/
theorem areDirectlySimilar_trans {p q r : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) (hqr : AreDirectlySimilar q r) :
    AreDirectlySimilar p r := by
  obtain ⟨s₁, Q₁, t₁, hs₁, hQ₁, h1⟩ := hpq
  obtain ⟨s₂, Q₂, t₂, hs₂, hQ₂, h2⟩ := hqr
  refine ⟨s₂ * s₁, Q₂ * Q₁, s₂ • Q₂.toEuclideanLin t₁ + t₂, mul_ne_zero hs₂ hs₁,
    Submonoid.mul_mem _ hQ₂ hQ₁, fun v => ?_⟩
  rw [h2 v, h1 v, map_add, map_smul, smul_add, smul_smul, mul_toEuclideanLin]
  abel

/-- Positive direct similarity of two 3-D configurations: there exist $s > 0$,
$Q \in \mathrm{SO}(3)$, and $t \in \mathbb{R}^3$ with $q_v = s Q p_v + t$ for all $v$. -/
def ArePosDirectlySimilar (p q : V → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
    0 < s ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      ∀ v, q v = s • Q.toEuclideanLin (p v) + t

/-- Definitional unfolding of `ArePosDirectlySimilar`. -/
theorem arePosDirectlySimilar_def (p q : V → EuclideanSpace ℝ (Fin 3)) :
    ArePosDirectlySimilar p q ↔
      ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
        0 < s ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ v, q v = s • Q.toEuclideanLin (p v) + t :=
  Iff.rfl

/-- Characterization of `ArePosDirectlySimilar`. -/
theorem arePosDirectlySimilar_iff (p q : V → EuclideanSpace ℝ (Fin 3)) :
    ArePosDirectlySimilar p q ↔
      ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
        0 < s ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
          ∀ v, q v = s • Q.toEuclideanLin (p v) + t :=
  Iff.rfl

/-- Reflexivity of `ArePosDirectlySimilar`. -/
theorem arePosDirectlySimilar_refl (p : V → EuclideanSpace ℝ (Fin 3)) :
    ArePosDirectlySimilar p p := by
  refine ⟨1, 1, 0, one_pos, one_mem _, fun v => ?_⟩
  simp

/-- Symmetry of `ArePosDirectlySimilar`. -/
theorem arePosDirectlySimilar_symm {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : ArePosDirectlySimilar p q) : ArePosDirectlySimilar q p := by
  obtain ⟨s, Q, t, hs, hQ, hmap⟩ := hpq
  refine ⟨s⁻¹, Qᵀ, -(s⁻¹ • Qᵀ.toEuclideanLin t), inv_pos.mpr hs,
    transpose_mem_specialOrthogonalGroup hQ, fun v => ?_⟩
  rw [hmap v, map_add, map_smul, transpose_toEuclideanLin_comp_self hQ, smul_add, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul]
  abel

/-- Transitivity of `ArePosDirectlySimilar`. -/
theorem arePosDirectlySimilar_trans {p q r : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : ArePosDirectlySimilar p q) (hqr : ArePosDirectlySimilar q r) :
    ArePosDirectlySimilar p r := by
  obtain ⟨s₁, Q₁, t₁, hs₁, hQ₁, h1⟩ := hpq
  obtain ⟨s₂, Q₂, t₂, hs₂, hQ₂, h2⟩ := hqr
  refine ⟨s₂ * s₁, Q₂ * Q₁, s₂ • Q₂.toEuclideanLin t₁ + t₂, mul_pos hs₂ hs₁,
    Submonoid.mul_mem _ hQ₂ hQ₁, fun v => ?_⟩
  rw [h2 v, h1 v, map_add, map_smul, smul_add, smul_smul, mul_toEuclideanLin]
  abel

/-- Positive direct similarity implies direct similarity. -/
theorem areDirectlySimilar_of_pos {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : ArePosDirectlySimilar p q) : AreDirectlySimilar p q :=
  let ⟨s, Q, t, hs, hQ, hmap⟩ := hpq
  ⟨s, Q, t, hs.ne', hQ, hmap⟩

/-- Direct similarity preserves pairwise angle constraints. -/
theorem isAnglePairConstraint_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) {i j k : V} {w_ik w_ki : ℝ}
    (hp : IsAnglePairConstraint p i j k w_ik w_ki) :
    IsAnglePairConstraint q i j k w_ik w_ki := by
  obtain ⟨s, Q, t, hs, hQ, hmap⟩ := hpq
  rw [isAnglePairConstraint_iff] at hp ⊢
  refine ⟨?_, hp.2⟩
  have hsub : ∀ a b : V, q a - q b = s • Q.toEuclideanLin (p a - p b) := fun a b => by
    rw [hmap a, hmap b, map_sub, smul_sub]
    abel
  simp only [hsub, real_inner_smul_left, real_inner_smul_right,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]
  linear_combination s * s * hp.1

/-- Direct similarity preserves triangle angle constraints. -/
theorem isTriangleAngleConstraint_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) {i j k : V}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj) :
    IsTriangleAngleConstraint q i j k w_ik w_ki w_ij w_ji w_jk w_kj :=
  ⟨isAnglePairConstraint_of_areDirectlySimilar hpq hp.1,
   isAnglePairConstraint_of_areDirectlySimilar hpq hp.2.1,
   isAnglePairConstraint_of_areDirectlySimilar hpq hp.2.2⟩

/-- Direct similarity preserves 5-node displacement constraints. -/
theorem isDispConstraint_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) {i j k h l : V} {μ : Fin 4 → ℝ}
    (hp : IsDispConstraint p i j k h l μ) :
    IsDispConstraint q i j k h l μ := by
  obtain ⟨s, Q, t, _, _, hmap⟩ := hpq
  rw [isDispConstraint_iff] at hp ⊢
  refine ⟨?_, hp.2⟩
  have hsub : ∀ a : V, q a - q i = s • Q.toEuclideanLin (p a - p i) := fun a => by
    rw [hmap a, hmap i, map_sub, smul_sub]
    abel
  simp only [hsub]
  have hlinsum : μ 0 • (s • Q.toEuclideanLin (p j - p i)) +
      μ 1 • (s • Q.toEuclideanLin (p k - p i)) +
      μ 2 • (s • Q.toEuclideanLin (p h - p i)) +
      μ 3 • (s • Q.toEuclideanLin (p l - p i)) =
      s • Q.toEuclideanLin (μ 0 • (p j - p i) + μ 1 • (p k - p i) +
        μ 2 • (p h - p i) + μ 3 • (p l - p i)) := by
    simp only [map_add, map_smul, smul_add, smul_smul, mul_comm]
  rw [hlinsum, hp.1, map_zero, smul_zero]

/-- Direct similarity preserves 4-node coplanar displacement constraints. -/
theorem isCoplanarDispConstraint_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) {i j k h : V} {μ : Fin 3 → ℝ}
    (hp : IsCoplanarDispConstraint p i j k h μ) :
    IsCoplanarDispConstraint q i j k h μ := by
  obtain ⟨s, Q, t, _, _, hmap⟩ := hpq
  rw [isCoplanarDispConstraint_iff] at hp ⊢
  refine ⟨?_, hp.2⟩
  have hsub : ∀ a : V, q a - q i = s • Q.toEuclideanLin (p a - p i) := fun a => by
    rw [hmap a, hmap i, map_sub, smul_sub]
    abel
  simp only [hsub]
  have hlinsum : μ 0 • (s • Q.toEuclideanLin (p j - p i)) +
      μ 1 • (s • Q.toEuclideanLin (p k - p i)) +
      μ 2 • (s • Q.toEuclideanLin (p h - p i)) =
      s • Q.toEuclideanLin (μ 0 • (p j - p i) + μ 1 • (p k - p i) +
        μ 2 • (p h - p i)) := by
    simp only [map_add, map_smul, smul_add, smul_smul, mul_comm]
  rw [hlinsum, hp.1, map_zero, smul_zero]

/-- Direct similarity preserves angles at any triple of vertices. -/
theorem angle_eq_of_areDirectlySimilar {p q : V → EuclideanSpace ℝ (Fin 3)}
    (hpq : AreDirectlySimilar p q) (j i k : V) :
    ∠ (q j) (q i) (q k) = ∠ (p j) (p i) (p k) := by
  obtain ⟨s, Q, t, hs, hQ, hmap⟩ := hpq
  have hsub : ∀ a : V, q a - q i = s • Q.toEuclideanLin (p a - p i) := fun a => by
    rw [hmap a, hmap i, map_sub, smul_sub]
    abel
  simp only [EuclideanGeometry.angle, vsub_eq_sub, hsub,
    InnerProductGeometry.angle_smul_smul hs]
  rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ,
    norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ,
    norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]

private def frameMatrix (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c => ![u₁, u₂, u₃] c r

private lemma frameMatrix_apply_single_zero (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)) :
    (frameMatrix u₁ u₂ u₃).toEuclideanLin (EuclideanSpace.single 0 1) = u₁ := by
  ext r
  simp only [Fin.isValue, Matrix.ofLp_toLpLin, PiLp.ofLp_single, Matrix.toLin'_apply,
    Matrix.mulVec_single, MulOpposite.op_one, Pi.smul_apply, Matrix.col_apply, one_smul]
  rfl

private lemma frameMatrix_apply_single_one (u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)) :
    (frameMatrix u₁ u₂ u₃).toEuclideanLin (EuclideanSpace.single 1 1) = u₂ := by
  ext r
  simp [frameMatrix, Matrix.toLpLin_apply]
  rfl

private lemma frameMatrix_cross_mem_specialOrthogonalGroup
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0) :
    let u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u₁.ofLp ⨯₃ u₂.ofLp)
    frameMatrix u₁ u₂ u₃ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  intro u₃
  have h11 : u₁.ofLp ⬝ᵥ u₁.ofLp = 1 := by
    have hsq : u₁.ofLp ⬝ᵥ star u₁.ofLp = 1 := by
      rw [← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq, hu₁, one_pow]
    simpa using hsq
  have h22 : u₂.ofLp ⬝ᵥ u₂.ofLp = 1 := by
    have hsq : u₂.ofLp ⬝ᵥ star u₂.ofLp = 1 := by
      rw [← EuclideanSpace.inner_eq_star_dotProduct, real_inner_self_eq_norm_sq, hu₂, one_pow]
    simpa using hsq
  have h12 : u₁.ofLp ⬝ᵥ u₂.ofLp = 0 := by
    have h0 : u₂.ofLp ⬝ᵥ star u₁.ofLp = 0 := hu₁₂
    rw [dotProduct_comm]
    simpa using h0
  have h21 : u₂.ofLp ⬝ᵥ u₁.ofLp = 0 := by rw [dotProduct_comm, h12]
  have h33 : u₃.ofLp ⬝ᵥ u₃.ofLp = 1 := by
    change (u₁.ofLp ⨯₃ u₂.ofLp) ⬝ᵥ (u₁.ofLp ⨯₃ u₂.ofLp) = 1
    rw [cross_dot_cross, h11, h22, h12, h21]
    ring
  have h13 : u₁.ofLp ⬝ᵥ u₃.ofLp = 0 := dot_self_cross u₁.ofLp u₂.ofLp
  have h23 : u₂.ofLp ⬝ᵥ u₃.ofLp = 0 := dot_cross_self u₁.ofLp u₂.ofLp
  have h31 : u₃.ofLp ⬝ᵥ u₁.ofLp = 0 := by rw [dotProduct_comm, h13]
  have h32 : u₃.ofLp ⬝ᵥ u₂.ofLp = 0 := by rw [dotProduct_comm, h23]
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, frameMatrix, Matrix.of_apply,
      Matrix.one_apply]
    simp only [dotProduct, Fin.sum_univ_three] at h11 h12 h13 h21 h22 h23 h31 h32 h33
    fin_cases a <;> fin_cases b <;>
      (simp only [Fin.sum_univ_three];
        first
        | exact h11 | exact h12 | exact h13 | exact h21 | exact h22 | exact h23
        | exact h31 | exact h32 | exact h33)
  · have hT : (frameMatrix u₁ u₂ u₃)ᵀ = ![u₁.ofLp, u₂.ofLp, u₃.ofLp] := by
      ext r c
      fin_cases r <;> simp [frameMatrix]
    rw [← Matrix.det_transpose, hT, ← triple_product_eq_det,
      triple_product_permutation, triple_product_permutation]
    exact h33

private lemma norm_sub_smul_sq {a u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (c : ℝ) :
    ‖a - c • u‖ ^ 2 = ‖a‖ ^ 2 - 2 * c * ⟪u, a⟫_ℝ + c ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
    real_inner_comm a u]
  ring

/-- Quadrilateral direct similarity: if $p_i, p_j, p_k$ are non-collinear and $q_i, q_j, q_k$
are pairwise distinct, if both triangles satisfy the same `IsTriangleAngleConstraint` weights,
and if $p_h$ and $q_h$ satisfy the same coplanar displacement relation
$\mu_0 (p_i - p_h) + \mu_1 (p_j - p_h) + \mu_2 (p_k - p_h) = 0$ with
$\mu_0 + \mu_1 + \mu_2 \ne 0$, then the quadrilaterals $\{i, j, k, h\}$ are positively directly
similar in $\mathbb{R}^3$. -/
theorem quadrilateral_directSimilarity
    {p q : V → EuclideanSpace ℝ (Fin 3)} {i j k h : V}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hp_nc : ¬ Collinear ℝ ({p i, p j, p k} : Set (EuclideanSpace ℝ (Fin 3))))
    (hq_ne : q i ≠ q j ∧ q i ≠ q k ∧ q j ≠ q k)
    (hp_ang : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq_ang : IsTriangleAngleConstraint q i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    {μ : Fin 3 → ℝ} (hμ_sum : μ 0 + μ 1 + μ 2 ≠ 0)
    (hp_disp : μ 0 • (p i - p h) + μ 1 • (p j - p h) + μ 2 • (p k - p h) = 0)
    (hq_disp : μ 0 • (q i - q h) + μ 1 • (q j - q h) + μ 2 • (q k - q h) = 0) :
    ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (t : EuclideanSpace ℝ (Fin 3)),
      0 < s ∧ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
        ∀ v ∈ ({i, j, k, h} : Set V), q v = s • Q.toEuclideanLin (p v) + t := by
  have hpij : p i ≠ p j := ne₁₂_of_not_collinear hp_nc
  have hqij : q i ≠ q j := hq_ne.1
  obtain ⟨s, hs, hnij, hnik, _, hin⟩ :=
    triangle_scale_of_isTriangleAngleConstraint hpij hqij hp_ang hq_ang
  set a₁ : EuclideanSpace ℝ (Fin 3) := p j - p i
  set a₂ : EuclideanSpace ℝ (Fin 3) := p k - p i
  set b₁ : EuclideanSpace ℝ (Fin 3) := q j - q i
  set b₂ : EuclideanSpace ℝ (Fin 3) := q k - q i
  have ha₁_ne : a₁ ≠ 0 := sub_ne_zero.mpr hpij.symm
  have ha₁_pos : 0 < ‖a₁‖ := norm_pos_iff.mpr ha₁_ne
  have hb₁_pos : 0 < ‖b₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqij.symm)
  set u₁ : EuclideanSpace ℝ (Fin 3) := ‖a₁‖⁻¹ • a₁
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₁_pos.le), inv_mul_cancel₀ ha₁_pos.ne']
  set α : ℝ := ⟪u₁, a₂⟫_ℝ
  set a₂_perp : EuclideanSpace ℝ (Fin 3) := a₂ - α • u₁
  have ha₂_perp_ne : a₂_perp ≠ 0 := by
    intro h0
    apply hp_nc
    rw [collinear_iff_of_mem (Set.mem_insert (p i) _)]
    refine ⟨a₁, fun x hx => ?_⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp [a₁]⟩
    · refine ⟨α * ‖a₁‖⁻¹, ?_⟩
      have ha₂ : a₂ = α • u₁ := sub_eq_zero.mp h0
      have ha₂' : p k - p i = (α * ‖a₁‖⁻¹) • a₁ := by
        simpa [u₁, smul_smul] using ha₂
      rw [vadd_eq_add, ← ha₂']
      abel
  have ha₂_perp_pos : 0 < ‖a₂_perp‖ := norm_pos_iff.mpr ha₂_perp_ne
  set u₂ : EuclideanSpace ℝ (Fin 3) := ‖a₂_perp‖⁻¹ • a₂_perp
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha₂_perp_pos.le),
      inv_mul_cancel₀ ha₂_perp_pos.ne']
  have hu₁₂ : ⟪u₁, u₂⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu₁, one_pow, mul_one, sub_self, mul_zero]
  set v₁ : EuclideanSpace ℝ (Fin 3) := ‖b₁‖⁻¹ • b₁
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb₁_pos.le), inv_mul_cancel₀ hb₁_pos.ne']
  have hv₁b₂ : ⟪v₁, b₂⟫_ℝ = s * α := by
    rw [real_inner_smul_left, hnij, hin]
    dsimp only [α, u₁]
    rw [real_inner_smul_left]
    have ha₁0 : ‖a₁‖ ≠ 0 := ha₁_pos.ne'
    have hs0 : s ≠ 0 := hs.ne'
    field_simp
  set b₂_perp : EuclideanSpace ℝ (Fin 3) := b₂ - (s * α) • v₁
  have hb₂_perp_norm : ‖b₂_perp‖ = s * ‖a₂_perp‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    have ha_sq : ‖a₂_perp‖ ^ 2 = ‖a₂‖ ^ 2 - α ^ 2 := by
      rw [norm_sub_smul_sq hu₁]
      change ‖a₂‖ ^ 2 - 2 * α * α + α ^ 2 = ‖a₂‖ ^ 2 - α ^ 2
      ring
    have hb_sq : ‖b₂_perp‖ ^ 2 = ‖b₂‖ ^ 2 - (s * α) ^ 2 := by
      rw [norm_sub_smul_sq hv₁, hv₁b₂]
      ring
    rw [mul_pow, ha_sq, hb_sq, hnik]
    ring
  have hb₂_perp_pos : 0 < ‖b₂_perp‖ := by rw [hb₂_perp_norm]; exact mul_pos hs ha₂_perp_pos
  set v₂ : EuclideanSpace ℝ (Fin 3) := ‖b₂_perp‖⁻¹ • b₂_perp
  have hv₂ : ‖v₂‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb₂_perp_pos.le),
      inv_mul_cancel₀ hb₂_perp_pos.ne']
  have hv₁₂ : ⟪v₁, v₂⟫_ℝ = 0 := by
    rw [inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv₁, one_pow, mul_one, hv₁b₂, sub_self, mul_zero]
  set u₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u₁.ofLp ⨯₃ u₂.ofLp)
  set v₃ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (v₁.ofLp ⨯₃ v₂.ofLp)
  set U : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix u₁ u₂ u₃
  set Vm : Matrix (Fin 3) (Fin 3) ℝ := frameMatrix v₁ v₂ v₃
  have hU : U ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    frameMatrix_cross_mem_specialOrthogonalGroup hu₁ hu₂ hu₁₂
  have hV : Vm ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    frameMatrix_cross_mem_specialOrthogonalGroup hv₁ hv₂ hv₁₂
  refine ⟨s, Vm * Uᵀ, q i - s • (Vm * Uᵀ).toEuclideanLin (p i), hs,
    Submonoid.mul_mem _ hV (transpose_mem_specialOrthogonalGroup hU), ?_⟩
  set Q := Vm * Uᵀ
  have hQU : Q * U = Vm := by
    rw [Matrix.mul_assoc, transpose_mul_self_of_mem_specialOrthogonalGroup hU, Matrix.mul_one]
  have hQu₁ : Q.toEuclideanLin u₁ = v₁ := by
    rw [← frameMatrix_apply_single_zero u₁ u₂ u₃, mul_toEuclideanLin, hQU,
      frameMatrix_apply_single_zero]
  have hQu₂ : Q.toEuclideanLin u₂ = v₂ := by
    rw [← frameMatrix_apply_single_one u₁ u₂ u₃, mul_toEuclideanLin, hQU,
      frameMatrix_apply_single_one]
  have ha₁_decomp : a₁ = ‖a₁‖ • u₁ := by
    rw [smul_smul, mul_inv_cancel₀ ha₁_pos.ne', one_smul]
  have hb₁_decomp : b₁ = (s * ‖a₁‖) • v₁ := by
    rw [← hnij, smul_smul, mul_inv_cancel₀ hb₁_pos.ne', one_smul]
  have ha₂_decomp : a₂ = α • u₁ + ‖a₂_perp‖ • u₂ := by
    have hu₂_s : ‖a₂_perp‖ • u₂ = a₂_perp := by
      rw [smul_smul, mul_inv_cancel₀ ha₂_perp_pos.ne', one_smul]
    rw [hu₂_s]
    change a₂ = α • u₁ + (a₂ - α • u₁)
    abel
  have hb₂_decomp : b₂ = (s * α) • v₁ + (s * ‖a₂_perp‖) • v₂ := by
    have hv₂_s : (s * ‖a₂_perp‖) • v₂ = b₂_perp := by
      rw [← hb₂_perp_norm, smul_smul, mul_inv_cancel₀ hb₂_perp_pos.ne', one_smul]
    rw [hv₂_s]
    change b₂ = (s * α) • v₁ + (b₂ - (s * α) • v₁)
    abel
  have hQi : q i = s • Q.toEuclideanLin (p i) + (q i - s • Q.toEuclideanLin (p i)) := by abel
  have hQj : q j = s • Q.toEuclideanLin (p j) + (q i - s • Q.toEuclideanLin (p i)) := by
    have hdiff : q j - q i = s • Q.toEuclideanLin (p j - p i) := by
      change b₁ = s • Q.toEuclideanLin a₁
      rw [ha₁_decomp, map_smul, hQu₁, smul_smul, hb₁_decomp]
    calc
      q j = q i + (q j - q i) := by abel
      _ = q i + s • Q.toEuclideanLin (p j - p i) := by rw [hdiff]
      _ = s • Q.toEuclideanLin (p j) + (q i - s • Q.toEuclideanLin (p i)) := by
        rw [map_sub, smul_sub]
        abel
  have hQk : q k = s • Q.toEuclideanLin (p k) + (q i - s • Q.toEuclideanLin (p i)) := by
    have hQu₁s : Q.toEuclideanLin (α • u₁) = α • v₁ := by rw [map_smul, hQu₁]
    have hQu₂s : Q.toEuclideanLin (‖a₂_perp‖ • u₂) = ‖a₂_perp‖ • v₂ := by rw [map_smul, hQu₂]
    have hdiff : q k - q i = s • Q.toEuclideanLin (p k - p i) := by
      change b₂ = s • Q.toEuclideanLin a₂
      rw [ha₂_decomp, map_add, hQu₁s, hQu₂s, smul_add, smul_smul s α v₁,
        smul_smul s ‖a₂_perp‖ v₂, hb₂_decomp]
    calc
      q k = q i + (q k - q i) := by abel
      _ = q i + s • Q.toEuclideanLin (p k - p i) := by rw [hdiff]
      _ = s • Q.toEuclideanLin (p k) + (q i - s • Q.toEuclideanLin (p i)) := by
        rw [map_sub, smul_sub]
        abel
  have hQh : q h = s • Q.toEuclideanLin (p h) + (q i - s • Q.toEuclideanLin (p i)) := by
    set t := q i - s • Q.toEuclideanLin (p i)
    have hph_comb : (μ 0 + μ 1 + μ 2) • p h = μ 0 • p i + μ 1 • p j + μ 2 • p k := by
      refine (sub_eq_zero.mp ?_).symm
      calc
        μ 0 • p i + μ 1 • p j + μ 2 • p k - (μ 0 + μ 1 + μ 2) • p h
          = μ 0 • (p i - p h) + μ 1 • (p j - p h) + μ 2 • (p k - p h) := by
              simp only [smul_sub, add_smul]
              abel
        _ = 0 := hp_disp
    have hqh_comb : (μ 0 + μ 1 + μ 2) • q h = μ 0 • q i + μ 1 • q j + μ 2 • q k := by
      refine (sub_eq_zero.mp ?_).symm
      calc
        μ 0 • q i + μ 1 • q j + μ 2 • q k - (μ 0 + μ 1 + μ 2) • q h
          = μ 0 • (q i - q h) + μ 1 • (q j - q h) + μ 2 • (q k - q h) := by
              simp only [smul_sub, add_smul]
              abel
        _ = 0 := hq_disp
    have hscale : (μ 0 + μ 1 + μ 2) • q h =
        (μ 0 + μ 1 + μ 2) • (s • Q.toEuclideanLin (p h) + t) := by
      rw [hqh_comb, hQi, hQj, hQk]
      calc
        μ 0 • (s • Q.toEuclideanLin (p i) + t) +
            μ 1 • (s • Q.toEuclideanLin (p j) + t) +
            μ 2 • (s • Q.toEuclideanLin (p k) + t)
          = s • Q.toEuclideanLin (μ 0 • p i + μ 1 • p j + μ 2 • p k) +
              (μ 0 + μ 1 + μ 2) • t := by
              simp only [map_add, map_smul, smul_add, add_smul]
              rw [smul_comm s (μ 0), smul_comm s (μ 1), smul_comm s (μ 2)]
              abel
        _ = s • Q.toEuclideanLin ((μ 0 + μ 1 + μ 2) • p h) + (μ 0 + μ 1 + μ 2) • t := by
              rw [hph_comb]
        _ = (μ 0 + μ 1 + μ 2) • (s • Q.toEuclideanLin (p h) + t) := by
              rw [map_smul, smul_comm s, ← smul_add]
    exact smul_right_injective (EuclideanSpace ℝ (Fin 3)) hμ_sum hscale
  intro v hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact hQi
  · exact hQj
  · exact hQk
  · exact hQh

end DirectSimilarity

end Papers.arxiv_2312_11888
