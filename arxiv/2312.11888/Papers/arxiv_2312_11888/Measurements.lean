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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Local Sensor Measurements and Angle Constraints

This module formalizes local relative sensor measurements in $\mathrm{SO}(3)$ frames and the
3-D pairwise and triangle angle constraints for angle-displacement rigidity theory in Lean with
standard axioms.

## Main declarations

- **Local sensor measurements**: `relPos`, `relBearing`,
  `inner_toEuclideanLin_of_mem_orthogonalGroup`,
  `inner_toEuclideanLin_of_mem_specialOrthogonalGroup`,
  `norm_toEuclideanLin_of_mem_specialOrthogonalGroup`,
  `inner_relBearing_eq_of_local`, `inner_relBearing_eq_of_localBearing`.
- **Angle constraints**: `IsAnglePairConstraint`, `IsTriangleAngleConstraint`,
  `canonicalAnglePairWeights`, `isAnglePairConstraint_canonicalAnglePairWeights`,
  `exists_isTriangleAngleConstraint`, `inner_eq_scale_of_isTriangleAngleConstraint`,
  `triangle_scale_of_isTriangleAngleConstraint`, `angles_eq_of_isTriangleAngleConstraint_hetero`,
  `angle_eq_of_isTriangleAngleConstraint`, `angles_eq_of_isTriangleAngleConstraint`,
  `existsUnique_angles_of_isTriangleAngleConstraint`.

## Source correspondence

Formalized from `bare_jrnl.tex` (`arXiv:2312.11888v1`):
- Section II.B (Sensor Measurements): eq. `\eqref{local}`, `SO(3)` inner-product invariance.
- Section II.C (Angle Constraint): Eqs. (2)–(5), Lemma 1, Definition 1, and Theorem 1.
-/

@[expose] public section

open scoped InnerProductSpace EuclideanGeometry Matrix

namespace Papers.arxiv_2312_11888

/-! ### Section II.B: Local Sensor Measurements and SO(3) Frames -/

section SensorMeasurements

variable {V : Type*}

/-- Relative position vector $e_{ij} = p_j - p_i$ in $\mathbb{R}^3$. -/
def relPos (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) : EuclideanSpace ℝ (Fin 3) :=
  p j - p i

/-- Definitional unfolding of `relPos`. -/
theorem relPos_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    relPos p i j = p j - p i :=
  rfl

/-- The relative position from a vertex to itself is zero. -/
@[simp, grind =]
theorem relPos_self (p : V → EuclideanSpace ℝ (Fin 3)) (i : V) : relPos p i i = 0 :=
  sub_self (p i)

/-- Coordinatewise evaluation of `relPos`. -/
@[simp, grind =]
theorem relPos_apply (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) (a : Fin 3) :
    relPos p i j a = p j a - p i a :=
  rfl

/-- Swapping endpoints negates the relative position vector. -/
theorem relPos_swap (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    relPos p j i = -relPos p i j :=
  (neg_sub (p j) (p i)).symm

/-- Relative bearing vector $g_{ij} = \|p_i - p_j\|^{-1} (p_j - p_i)$ in $\mathbb{R}^3$.
By Lean totalization, this is `0` when $p_i = p_j$. -/
noncomputable def relBearing (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖p i - p j‖)⁻¹ • (p j - p i)

/-- Definitional unfolding of `relBearing`. -/
theorem relBearing_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    relBearing p i j = (‖p i - p j‖)⁻¹ • (p j - p i) :=
  rfl

/-- The relative bearing from a vertex to itself is zero. -/
@[simp, grind =]
theorem relBearing_self (p : V → EuclideanSpace ℝ (Fin 3)) (i : V) : relBearing p i i = 0 := by
  simp [relBearing_def]

/-- Scaling the relative bearing by the Euclidean distance recovers the relative position. -/
@[simp, grind =]
theorem norm_smul_relBearing (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    ‖p i - p j‖ • relBearing p i j = relPos p i j := by
  rw [relBearing_def, relPos_def, smul_smul]
  by_cases hij : ‖p i - p j‖ = 0
  · have hp : p i = p j := sub_eq_zero.mp (norm_eq_zero.mp hij)
    simp [hp]
  · rw [mul_inv_cancel₀ hij, one_smul]

/-- For distinct positions $p_i \ne p_j$, the relative bearing $g_{ij}$ has unit norm. -/
@[simp, grind =]
theorem norm_relBearing_of_ne {p : V → EuclideanSpace ℝ (Fin 3)} {i j : V} (hij : p i ≠ p j) :
    ‖relBearing p i j‖ = 1 := by
  have hne : ‖p i - p j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij)
  rw [relBearing_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    ← norm_sub_rev (p i) (p j), inv_mul_cancel₀ hne]

/-- Swapping endpoints negates the relative bearing vector. -/
theorem relBearing_swap (p : V → EuclideanSpace ℝ (Fin 3)) (i j : V) :
    relBearing p j i = -relBearing p i j := by
  rw [relBearing_def, relBearing_def, norm_sub_rev, ← neg_sub (p j) (p i), smul_neg]

/-- An orthogonal matrix acts on `EuclideanSpace ℝ (Fin 3)` by an inner-product-preserving
linear map. -/
theorem inner_toEuclideanLin_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [Matrix.toLpLin_apply, star_trivial]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ, Matrix.vecMul_one]

/-- A rotation matrix $Q \in \mathrm{SO}(3)$ preserves the Euclidean inner product. -/
theorem inner_toEuclideanLin_of_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff] at hQ
  exact inner_toEuclideanLin_of_mem_orthogonalGroup hQ.1 x y

/-- A rotation matrix $Q \in \mathrm{SO}(3)$ preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_specialOrthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]

/-- Local-frame invariance of relative bearing inner products: if global relative positions
$p_j - p_i$ and $p_k - p_i$ are obtained from local relative positions $e_{ij}^{\mathrm{loc}}$
and $e_{ik}^{\mathrm{loc}}$ by a rotation $Q \in \mathrm{SO}(3)$, then
$\langle g_{ij}, g_{ik} \rangle = \langle g_{ij}^{\mathrm{loc}}, g_{ik}^{\mathrm{loc}} \rangle$. -/
theorem inner_relBearing_eq_of_local {p : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {e_ij_loc e_ik_loc : EuclideanSpace ℝ (Fin 3)}
    (hij : p j - p i = Q.toEuclideanLin e_ij_loc)
    (hik : p k - p i = Q.toEuclideanLin e_ik_loc) :
    ⟪relBearing p i j, relBearing p i k⟫_ℝ =
      ⟪‖e_ij_loc‖⁻¹ • e_ij_loc, ‖e_ik_loc‖⁻¹ • e_ik_loc⟫_ℝ := by
  have hnij : ‖p i - p j‖ = ‖e_ij_loc‖ := by
    rw [norm_sub_rev, hij, norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]
  have hnik : ‖p i - p k‖ = ‖e_ik_loc‖ := by
    rw [norm_sub_rev, hik, norm_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]
  rw [relBearing_def, relBearing_def, hnij, hnik, hij, hik, ← map_smul, ← map_smul,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]

/-- Equivalent local-bearing formulation: if $g_{ij}^{\mathrm{loc}}$ and $g_{ik}^{\mathrm{loc}}$
are local bearings satisfying $p_j - p_i = \|p_i - p_j\| \, Q g_{ij}^{\mathrm{loc}}$ and
$p_k - p_i = \|p_i - p_k\| \, Q g_{ik}^{\mathrm{loc}}$ for distinct positions $p_i \ne p_j$ and
$p_i \ne p_k$, then $\langle g_{ij}, g_{ik} \rangle =
\langle g_{ij}^{\mathrm{loc}}, g_{ik}^{\mathrm{loc}} \rangle$. -/
theorem inner_relBearing_eq_of_localBearing {p : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    (hij_ne : p i ≠ p j) (hik_ne : p i ≠ p k) {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {g_ij_loc g_ik_loc : EuclideanSpace ℝ (Fin 3)}
    (hij : p j - p i = Q.toEuclideanLin (‖p i - p j‖ • g_ij_loc))
    (hik : p k - p i = Q.toEuclideanLin (‖p i - p k‖ • g_ik_loc)) :
    ⟪relBearing p i j, relBearing p i k⟫_ℝ = ⟪g_ij_loc, g_ik_loc⟫_ℝ := by
  have hdj : ‖p i - p j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hij_ne)
  have hdk : ‖p i - p k‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hik_ne)
  rw [relBearing_def, relBearing_def, hij, hik, ← map_smul, ← map_smul, smul_smul, smul_smul,
    inv_mul_cancel₀ hdj, inv_mul_cancel₀ hdk, one_smul, one_smul,
    inner_toEuclideanLin_of_mem_specialOrthogonalGroup hQ]

end SensorMeasurements

/-! ### Section II.C: Angle Constraints -/

section AngleConstraints

variable {V : Type*}

/-- Pairwise angle constraint $w_{ik} \langle e_{ik}, e_{ij} \rangle +
w_{ki} \langle e_{ki}, e_{kj} \rangle = 0$ with $w_{ik}^2 + w_{ki}^2 \ne 0$. -/
def IsAnglePairConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki : ℝ) : Prop :=
  w_ik * ⟪p k - p i, p j - p i⟫_ℝ + w_ki * ⟪p i - p k, p j - p k⟫_ℝ = 0 ∧
    w_ik ^ 2 + w_ki ^ 2 ≠ 0

/-- Definitional unfolding of `IsAnglePairConstraint`. -/
theorem isAnglePairConstraint_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki : ℝ) :
    IsAnglePairConstraint p i j k w_ik w_ki ↔
      w_ik * ⟪p k - p i, p j - p i⟫_ℝ + w_ki * ⟪p i - p k, p j - p k⟫_ℝ = 0 ∧
        w_ik ^ 2 + w_ki ^ 2 ≠ 0 :=
  Iff.rfl

/-- Characterization of `IsAnglePairConstraint`. -/
@[simp, grind =]
theorem isAnglePairConstraint_iff (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki : ℝ) :
    IsAnglePairConstraint p i j k w_ik w_ki ↔
      w_ik * ⟪p k - p i, p j - p i⟫_ℝ + w_ki * ⟪p i - p k, p j - p k⟫_ℝ = 0 ∧
        w_ik ^ 2 + w_ki ^ 2 ≠ 0 :=
  Iff.rfl

/-- Full triple of triangle angle constraints on vertices `i, j, k` with weights
`(w_ik, w_ki, w_ij, w_ji, w_jk, w_kj)`. -/
def IsTriangleAngleConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki w_ij w_ji w_jk w_kj : ℝ) : Prop :=
  IsAnglePairConstraint p i j k w_ik w_ki ∧
    IsAnglePairConstraint p i k j w_ij w_ji ∧
    IsAnglePairConstraint p j i k w_jk w_kj

/-- Definitional unfolding of `IsTriangleAngleConstraint`. -/
theorem isTriangleAngleConstraint_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki w_ij w_ji w_jk w_kj : ℝ) :
    IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj ↔
      IsAnglePairConstraint p i j k w_ik w_ki ∧
        IsAnglePairConstraint p i k j w_ij w_ji ∧
        IsAnglePairConstraint p j i k w_jk w_kj :=
  Iff.rfl

/-- Expanded characterization of `IsTriangleAngleConstraint` in terms of inner products. -/
@[simp, grind =]
theorem isTriangleAngleConstraint_iff (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V)
    (w_ik w_ki w_ij w_ji w_jk w_kj : ℝ) :
    IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj ↔
      (w_ik * ⟪p k - p i, p j - p i⟫_ℝ + w_ki * ⟪p i - p k, p j - p k⟫_ℝ = 0 ∧
        w_ik ^ 2 + w_ki ^ 2 ≠ 0) ∧
      (w_ij * ⟪p j - p i, p k - p i⟫_ℝ + w_ji * ⟪p i - p j, p k - p j⟫_ℝ = 0 ∧
        w_ij ^ 2 + w_ji ^ 2 ≠ 0) ∧
      (w_jk * ⟪p k - p j, p i - p j⟫_ℝ + w_kj * ⟪p j - p k, p i - p k⟫_ℝ = 0 ∧
        w_jk ^ 2 + w_kj ^ 2 ≠ 0) :=
  Iff.rfl

/-- Canonical angle-pair weights `(w_ik, w_ki)` satisfying `IsAnglePairConstraint p i j k`. -/
noncomputable def canonicalAnglePairWeights (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    ℝ × ℝ :=
  let a := ⟪p k - p i, p j - p i⟫_ℝ
  let b := ⟪p i - p k, p j - p k⟫_ℝ
  if a ≠ 0 ∧ b ≠ 0 then (a⁻¹, -b⁻¹)
  else if a = 0 ∧ b ≠ 0 then (1, 0)
  else if a ≠ 0 ∧ b = 0 then (0, 1)
  else (1, 1)

/-- Definitional unfolding of `canonicalAnglePairWeights`. -/
theorem canonicalAnglePairWeights_def (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    canonicalAnglePairWeights p i j k =
      let a := ⟪p k - p i, p j - p i⟫_ℝ
      let b := ⟪p i - p k, p j - p k⟫_ℝ
      if a ≠ 0 ∧ b ≠ 0 then (a⁻¹, -b⁻¹)
      else if a = 0 ∧ b ≠ 0 then (1, 0)
      else if a ≠ 0 ∧ b = 0 then (0, 1)
      else (1, 1) :=
  rfl

/-- The canonical angle-pair weights unconditionally satisfy `IsAnglePairConstraint`. -/
theorem isAnglePairConstraint_canonicalAnglePairWeights (p : V → EuclideanSpace ℝ (Fin 3))
    (i j k : V) :
    IsAnglePairConstraint p i j k
      (canonicalAnglePairWeights p i j k).1 (canonicalAnglePairWeights p i j k).2 := by
  rw [canonicalAnglePairWeights_def, isAnglePairConstraint_iff]
  dsimp only
  set a := ⟪p k - p i, p j - p i⟫_ℝ
  set b := ⟪p i - p k, p j - p k⟫_ℝ
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_⟩
    · rw [inv_mul_cancel₀ h1.1, neg_mul, inv_mul_cancel₀ h1.2, add_neg_cancel]
    · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (inv_ne_zero h1.1)) (sq_nonneg _)).ne'
  · refine ⟨by simp [h2.1], by norm_num⟩
  · refine ⟨by simp [h3.2], by norm_num⟩
  · have ha : a = 0 := by by_contra ha; exact h1 ⟨ha, fun hb => h3 ⟨ha, hb⟩⟩
    have hb : b = 0 := by by_contra hb; exact h2 ⟨ha, hb⟩
    refine ⟨by simp [ha, hb], by norm_num⟩

/-- Constructive existence of triangle angle constraint weights for any triple of vertices. -/
theorem exists_isTriangleAngleConstraint (p : V → EuclideanSpace ℝ (Fin 3)) (i j k : V) :
    ∃ w_ik w_ki w_ij w_ji w_jk w_kj : ℝ,
      IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj :=
  ⟨(canonicalAnglePairWeights p i j k).1, (canonicalAnglePairWeights p i j k).2,
   (canonicalAnglePairWeights p i k j).1, (canonicalAnglePairWeights p i k j).2,
   (canonicalAnglePairWeights p j i k).1, (canonicalAnglePairWeights p j i k).2,
   isAnglePairConstraint_canonicalAnglePairWeights p i j k,
   isAnglePairConstraint_canonicalAnglePairWeights p i k j,
   isAnglePairConstraint_canonicalAnglePairWeights p j i k⟩

private lemma det_zero_of_pair_constraint {a b a' b' u v : ℝ}
    (h1 : u * a + v * b = 0) (h2 : u * a' + v * b' = 0) (huv : u ^ 2 + v ^ 2 ≠ 0) :
    a * b' = a' * b := by
  have hu : u * (a * b' - a' * b) = 0 := by linear_combination b' * h1 - b * h2
  have hv : v * (a * b' - a' * b) = 0 := by linear_combination (-a') * h1 + a * h2
  rcases mul_eq_zero.mp hu with rfl | hd
  · rcases mul_eq_zero.mp hv with rfl | hd
    · simp at huv
    · linarith
  · linarith

private lemma inner_sum_xy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ⟪c - a, b - a⟫_ℝ + ⟪a - b, c - b⟫_ℝ = ‖b - a‖ ^ 2 := by
  have hcb : c - b = (c - a) - (b - a) := by abel
  have hab : a - b = -(b - a) := by abel
  rw [hcb, hab, inner_neg_left, inner_sub_right (b - a), real_inner_self_eq_norm_sq,
    real_inner_comm (b - a) (c - a)]
  ring

private lemma inner_sum_xz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ⟪c - a, b - a⟫_ℝ + ⟪a - c, b - c⟫_ℝ = ‖c - a‖ ^ 2 := by
  rw [real_inner_comm (b - a) (c - a)]
  exact inner_sum_xy a c b

private lemma inner_sum_yz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b c : E) :
    ⟪a - b, c - b⟫_ℝ + ⟪a - c, b - c⟫_ℝ = ‖c - b‖ ^ 2 := by
  rw [real_inner_comm (b - c) (a - c)]
  exact inner_sum_xy b c a

/-- Core scaling property of triangle angle constraints: if $(p_i, p_j, p_k)$ and
$(q_{i'}, q_{j'}, q_{k'})$ satisfy `IsTriangleAngleConstraint` with the same weights and
$p_i \ne p_j$, $q_{i'} \ne q_{j'}$, then the three vertex inner products of $q$ are a common
positive scalar multiple `c > 0` of those of $p$. -/
theorem inner_eq_scale_of_isTriangleAngleConstraint
    {W : Type*} {p : V → EuclideanSpace ℝ (Fin 3)} {q : W → EuclideanSpace ℝ (Fin 3)}
    {i j k : V} {i' j' k' : W}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hqij : q i' ≠ q j')
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq : IsTriangleAngleConstraint q i' j' k' w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∃ c : ℝ, 0 < c ∧
      ⟪q k' - q i', q j' - q i'⟫_ℝ = c * ⟪p k - p i, p j - p i⟫_ℝ ∧
      ⟪q i' - q j', q k' - q j'⟫_ℝ = c * ⟪p i - p j, p k - p j⟫_ℝ ∧
      ⟪q i' - q k', q j' - q k'⟫_ℝ = c * ⟪p i - p k, p j - p k⟫_ℝ := by
  rw [isTriangleAngleConstraint_iff] at hp hq
  rcases hp with ⟨⟨hp1, hw1⟩, ⟨hp2, hw2⟩, ⟨hp3, hw3⟩⟩
  rcases hq with ⟨⟨hq1, _⟩, ⟨hq2, _⟩, ⟨hq3, _⟩⟩
  set x := ⟪p k - p i, p j - p i⟫_ℝ
  set y := ⟪p i - p j, p k - p j⟫_ℝ
  set z := ⟪p i - p k, p j - p k⟫_ℝ
  set x' := ⟪q k' - q i', q j' - q i'⟫_ℝ
  set y' := ⟪q i' - q j', q k' - q j'⟫_ℝ
  set z' := ⟪q i' - q k', q j' - q k'⟫_ℝ
  have hxy_pos : 0 < x + y := by
    rw [inner_sum_xy]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpij.symm))
  have hxy'_pos : 0 < x' + y' := by
    rw [inner_sum_xy]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqij.symm))
  have hx'z' : x * z' = x' * z := det_zero_of_pair_constraint hp1 hq1 hw1
  have hx'y' : x * y' = x' * y := by
    have hp2' : w_ij * x + w_ji * y = 0 := by
      rw [real_inner_comm (p k - p i) (p j - p i)] at hp2
      exact hp2
    have hq2' : w_ij * x' + w_ji * y' = 0 := by
      rw [real_inner_comm (q k' - q i') (q j' - q i')] at hq2
      exact hq2
    exact det_zero_of_pair_constraint hp2' hq2' hw2
  have hy'z' : y * z' = y' * z := by
    have hp3' : w_jk * y + w_kj * z = 0 := by
      rw [real_inner_comm (p i - p j) (p k - p j), real_inner_comm (p i - p k) (p j - p k)] at hp3
      exact hp3
    have hq3' : w_jk * y' + w_kj * z' = 0 := by
      rw [real_inner_comm (q i' - q j') (q k' - q j'),
        real_inner_comm (q i' - q k') (q j' - q k')] at hq3
      exact hq3
    exact det_zero_of_pair_constraint hp3' hq3' hw3
  have hxy_ne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    linarith
  rcases hxy_ne with hx | hy
  · refine ⟨x' / x, ?_, ?_, ?_, ?_⟩
    · have hsum : (x' / x) * (x + y) = x' + y' := by
        field_simp
        linarith [hx'y']
      nlinarith
    · field_simp
    · field_simp
      linarith [hx'y']
    · field_simp
      linarith [hx'z']
  · refine ⟨y' / y, ?_, ?_, ?_, ?_⟩
    · have hsum : (y' / y) * (x + y) = x' + y' := by
        field_simp
        linarith [hx'y']
      nlinarith
    · field_simp
      linarith [hx'y']
    · field_simp
    · field_simp
      linarith [hy'z']

/-- Triangles with $p_i \ne p_j$ and $q_{i'} \ne q_{j'}$ sharing the same
`IsTriangleAngleConstraint` weights have proportional side lengths and scaled inner products,
with a positive similarity ratio $s > 0$. -/
theorem triangle_scale_of_isTriangleAngleConstraint
    {W : Type*} {p : V → EuclideanSpace ℝ (Fin 3)} {q : W → EuclideanSpace ℝ (Fin 3)}
    {i j k : V} {i' j' k' : W}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hqij : q i' ≠ q j')
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq : IsTriangleAngleConstraint q i' j' k' w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∃ s : ℝ, 0 < s ∧
      ‖q j' - q i'‖ = s * ‖p j - p i‖ ∧
      ‖q k' - q i'‖ = s * ‖p k - p i‖ ∧
      ‖q k' - q j'‖ = s * ‖p k - p j‖ ∧
      ⟪q j' - q i', q k' - q i'⟫_ℝ = s ^ 2 * ⟪p j - p i, p k - p i⟫_ℝ := by
  obtain ⟨c, hc_pos, h1, h2, h3⟩ :=
    inner_eq_scale_of_isTriangleAngleConstraint hpij hqij hp hq
  refine ⟨Real.sqrt c, Real.sqrt_pos.mpr hc_pos, ?_, ?_, ?_, ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hc_pos.le, ← inner_sum_xy (q i') (q j') (q k'), h1, h2, ← mul_add,
      inner_sum_xy]
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hc_pos.le, ← inner_sum_xz (q i') (q j') (q k'), h1, h3, ← mul_add,
      inner_sum_xz]
  · refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt hc_pos.le, ← inner_sum_yz (q i') (q j') (q k'), h2, h3, ← mul_add,
      inner_sum_yz]
  · rw [Real.sq_sqrt hc_pos.le, real_inner_comm (p k - p i) (p j - p i),
      real_inner_comm (q k' - q i') (q j' - q i'), h1]

private lemma angle_eq_of_scaled_inner_sq
    {a b a' b' : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (hna : ‖a'‖ ^ 2 = c * ‖a‖ ^ 2) (hnb : ‖b'‖ ^ 2 = c * ‖b‖ ^ 2)
    (hin : ⟪a', b'⟫_ℝ = c * ⟪a, b⟫_ℝ) :
    InnerProductGeometry.angle a' b' = InnerProductGeometry.angle a b := by
  apply Real.injOn_cos
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · exact ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  · rw [InnerProductGeometry.cos_angle, InnerProductGeometry.cos_angle, hin]
    have hna' : ‖a'‖ ≠ 0 := norm_ne_zero_iff.mpr ha'
    have hnb' : ‖b'‖ ≠ 0 := norm_ne_zero_iff.mpr hb'
    have hna0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have hnb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
    have hprod : ‖a'‖ * ‖b'‖ = c * (‖a‖ * ‖b‖) := by
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, hna, hnb, mul_pow, mul_pow]
      ring
    rw [div_eq_div_iff (mul_ne_zero hna' hnb') (mul_ne_zero hna0 hnb0), hprod]
    ring

/-- Any two pairwise distinct triples satisfying `IsTriangleAngleConstraint` with the same weights
have equal angles at all three vertices (including collinear distinct triples). -/
theorem angles_eq_of_isTriangleAngleConstraint_hetero
    {W : Type*} {p : V → EuclideanSpace ℝ (Fin 3)} {q : W → EuclideanSpace ℝ (Fin 3)}
    {i j k : V} {i' j' k' : W}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hpik : p i ≠ p k) (hpjk : p j ≠ p k)
    (hqij : q i' ≠ q j') (hqik : q i' ≠ q k') (hqjk : q j' ≠ q k')
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq : IsTriangleAngleConstraint q i' j' k' w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∠ (p j) (p i) (p k) = ∠ (q j') (q i') (q k') ∧
      ∠ (p i) (p j) (p k) = ∠ (q i') (q j') (q k') ∧
      ∠ (p i) (p k) (p j) = ∠ (q i') (q k') (q j') := by
  obtain ⟨c, hc_pos, h1, h2, h3⟩ :=
    inner_eq_scale_of_isTriangleAngleConstraint hpij hqij hp hq
  have hnij : ‖q j' - q i'‖ ^ 2 = c * ‖p j - p i‖ ^ 2 := by
    rw [← inner_sum_xy (q i') (q j') (q k'), h1, h2, ← mul_add, inner_sum_xy]
  have hnik : ‖q k' - q i'‖ ^ 2 = c * ‖p k - p i‖ ^ 2 := by
    rw [← inner_sum_xz (q i') (q j') (q k'), h1, h3, ← mul_add, inner_sum_xz]
  have hnjk : ‖q k' - q j'‖ ^ 2 = c * ‖p k - p j‖ ^ 2 := by
    rw [← inner_sum_yz (q i') (q j') (q k'), h2, h3, ← mul_add, inner_sum_yz]
  have hnki : ‖q i' - q k'‖ ^ 2 = c * ‖p i - p k‖ ^ 2 := by
    rw [norm_sub_rev (q i'), norm_sub_rev (p i), hnik]
  have hnkj : ‖q j' - q k'‖ ^ 2 = c * ‖p j - p k‖ ^ 2 := by
    rw [norm_sub_rev (q j'), norm_sub_rev (p j), hnjk]
  have hnji : ‖q i' - q j'‖ ^ 2 = c * ‖p i - p j‖ ^ 2 := by
    rw [norm_sub_rev (q i'), norm_sub_rev (p i), hnij]
  refine ⟨?_, ?_, ?_⟩
  · simp only [EuclideanGeometry.angle, vsub_eq_sub]
    symm
    refine angle_eq_of_scaled_inner_sq hc_pos (sub_ne_zero.mpr hpij.symm)
      (sub_ne_zero.mpr hpik.symm) (sub_ne_zero.mpr hqij.symm) (sub_ne_zero.mpr hqik.symm)
      hnij hnik ?_
    rw [real_inner_comm (q k' - q i') (q j' - q i'), real_inner_comm (p k - p i) (p j - p i), h1]
  · simp only [EuclideanGeometry.angle, vsub_eq_sub]
    symm
    exact angle_eq_of_scaled_inner_sq hc_pos (sub_ne_zero.mpr hpij)
      (sub_ne_zero.mpr hpjk.symm) (sub_ne_zero.mpr hqij) (sub_ne_zero.mpr hqjk.symm)
      hnji hnjk h2
  · simp only [EuclideanGeometry.angle, vsub_eq_sub]
    symm
    exact angle_eq_of_scaled_inner_sq hc_pos (sub_ne_zero.mpr hpik)
      (sub_ne_zero.mpr hpjk) (sub_ne_zero.mpr hqik) (sub_ne_zero.mpr hqjk)
      hnki hnkj h3

/-- Angle equality at vertex `i` for two distinct triples satisfying `IsTriangleAngleConstraint`
with the same weights (including collinear distinct triples). -/
theorem angle_eq_of_isTriangleAngleConstraint
    {p q : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hpik : p i ≠ p k) (hpjk : p j ≠ p k)
    (hqij : q i ≠ q j) (hqik : q i ≠ q k) (hqjk : q j ≠ q k)
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq : IsTriangleAngleConstraint q i j k w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∠ (p j) (p i) (p k) = ∠ (q j) (q i) (q k) :=
  (angles_eq_of_isTriangleAngleConstraint_hetero hpij hpik hpjk hqij hqik hqjk hp hq).1

/-- Simultaneous equality of all three angles $(\theta_i, \theta_j, \theta_k)$ for two distinct
triples satisfying `IsTriangleAngleConstraint` with the same weights. -/
theorem angles_eq_of_isTriangleAngleConstraint
    {p q : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hpik : p i ≠ p k) (hpjk : p j ≠ p k)
    (hqij : q i ≠ q j) (hqik : q i ≠ q k) (hqjk : q j ≠ q k)
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj)
    (hq : IsTriangleAngleConstraint q i j k w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∠ (p j) (p i) (p k) = ∠ (q j) (q i) (q k) ∧
      ∠ (p i) (p j) (p k) = ∠ (q i) (q j) (q k) ∧
      ∠ (p i) (p k) (p j) = ∠ (q i) (q k) (q j) :=
  angles_eq_of_isTriangleAngleConstraint_hetero hpij hpik hpjk hqij hqik hqjk hp hq

/-- Uniqueness of the triangle angles $(\theta_i, \theta_j, \theta_k) \in [0, \pi]^3$
determined by a realizable tuple of `IsTriangleAngleConstraint` parameters. -/
theorem existsUnique_angles_of_isTriangleAngleConstraint
    {p : V → EuclideanSpace ℝ (Fin 3)} {i j k : V}
    {w_ik w_ki w_ij w_ji w_jk w_kj : ℝ}
    (hpij : p i ≠ p j) (hpik : p i ≠ p k) (hpjk : p j ≠ p k)
    (hp : IsTriangleAngleConstraint p i j k w_ik w_ki w_ij w_ji w_jk w_kj) :
    ∃! θ : ℝ × ℝ × ℝ,
      θ.1 ∈ Set.Icc 0 Real.pi ∧ θ.2.1 ∈ Set.Icc 0 Real.pi ∧ θ.2.2 ∈ Set.Icc 0 Real.pi ∧
        ∃ q : Fin 3 → EuclideanSpace ℝ (Fin 3),
          q 0 ≠ q 1 ∧ q 0 ≠ q 2 ∧ q 1 ≠ q 2 ∧
          IsTriangleAngleConstraint q 0 1 2 w_ik w_ki w_ij w_ji w_jk w_kj ∧
          θ = (∠ (q 1) (q 0) (q 2), ∠ (q 0) (q 1) (q 2), ∠ (q 0) (q 2) (q 1)) := by
  refine ⟨(∠ (p j) (p i) (p k), ∠ (p i) (p j) (p k), ∠ (p i) (p k) (p j)), ?_, ?_⟩
  · refine ⟨⟨EuclideanGeometry.angle_nonneg (p j) (p i) (p k),
        EuclideanGeometry.angle_le_pi (p j) (p i) (p k)⟩,
      ⟨EuclideanGeometry.angle_nonneg (p i) (p j) (p k),
        EuclideanGeometry.angle_le_pi (p i) (p j) (p k)⟩,
      ⟨EuclideanGeometry.angle_nonneg (p i) (p k) (p j),
        EuclideanGeometry.angle_le_pi (p i) (p k) (p j)⟩,
      ![p i, p j, p k], hpij, hpik, hpjk, ?_, rfl⟩
    rw [isTriangleAngleConstraint_iff] at hp ⊢
    have h0 : ![p i, p j, p k] 0 = p i := rfl
    have h1 : ![p i, p j, p k] 1 = p j := rfl
    have h2 : ![p i, p j, p k] 2 = p k := rfl
    simpa only [h0, h1, h2] using hp
  · rintro θ ⟨_, _, _, q, hq01, hq02, hq12, hq, rfl⟩
    obtain ⟨hθi, hθj, hθk⟩ :=
      angles_eq_of_isTriangleAngleConstraint_hetero hpij hpik hpjk hq01 hq02 hq12 hp hq
    simp [hθi, hθj, hθk]

end AngleConstraints

end Papers.arxiv_2312_11888
