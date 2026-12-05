module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.CoordCharts

/-!
# The Fuhrmann Triangle and Fuhrmann Circle

Formalization of Section 4 (`A Special Case`) and Subsection 4.1 (`The Fuhrmann Triangle`) of
`arXiv:2312.02024v1` (*Concyclic Centroids and the Anti-Fuhrmann Triangle* by Sudharshan K and
Shantanu Nene), proving properties of the incenter orthocenters, the Nagel point, the Fuhrmann
triangle $\triangle_f$, and the Fuhrmann circle $\Omega_f$ in an arbitrary 2-dimensional
Euclidean affine space under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2312_02024.insphere_polar_midpoint_eq_line`: Lemma 4.1 — the polar of the
  midpoint of $B C$ with respect to the incircle of $A B C$ is the line $H_B H_C$.
* `Papers.arxiv_2312_02024.insphere_polar_subOrthocenterA_eq_line`: dual La Hire formulation of
  Lemma 4.1 — the polar of $H_A$ with respect to the incircle of $A B C$ is the midline $B' C'$.
* `Papers.arxiv_2312_02024.orthocenterTriangles_common_orthocenter_eq_nagelPoint`: Proposition 4.1
  — the common orthocenter of $\triangle_A = A H_B H_C$, $\triangle_B = B H_C H_A$, and
  $\triangle_C = C H_A H_B$ (for $P = I$) is the Nagel point $N_a$.
* `Papers.arxiv_2312_02024.orthocenter_mem_fuhrmannCircle`: Proposition 4.2 — the orthocenter
  $H$ of $A B C$ lies on the Fuhrmann circle $\Omega_f$.
* `Papers.arxiv_2312_02024.fuhrmannCircle_center_eq_pointReflection`: Proposition 4.3 — the
  center $O_f$ of $\Omega_f$ is the reflection of the incenter $I$ in the nine-point center $N$.
* `Papers.arxiv_2312_02024.nagelPoint_isAntipode_orthocenter_fuhrmannCircle`: Proposition 4.4 —
  the Nagel point $N_a$ is the antipode of $H$ in $\Omega_f$.
* `Papers.arxiv_2312_02024.fuhrmannTriangle_orthocenter_eq_incenter`: Theorem 4.1 (Stevanović) —
  the orthocenter of the Fuhrmann triangle $\triangle_f$ is the incenter $I$.
* `Papers.arxiv_2312_02024.fuhrmannTriangle_eulerReflectionPoint_eq_orthocenter`: Proposition 4.5
  — the Euler reflection point of the Fuhrmann triangle $\triangle_f$ is the orthocenter $H$.

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 4 (`A Special Case`, lines 222–225):
    `orthocenterTriangles_common_orthocenter_eq_nagelPoint`.
  - Section 4 (`A Special Case`, lines 231–234):
    `insphere_polar_midpoint_eq_line`, `insphere_polar_subOrthocenterA_eq_line`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, lines 255–258):
    `orthocenter_mem_fuhrmannCircle`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, lines 267–270):
    `fuhrmannCircle_center_eq_pointReflection`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, lines 278–281):
    `nagelPoint_isAntipode_orthocenter_fuhrmannCircle`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, `Theorem 4.1 [Stevanovik]`, lines 287–289):
    `fuhrmannTriangle_orthocenter_eq_incenter`.
  - Subsection 4.1 (`The Fuhrmann Triangle`, `Proposition 4.5`, lines 295–297):
    `fuhrmannTriangle_eulerReflectionPoint_eq_orthocenter`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section RationalIncircleModel

private noncomputable def quarterTurnIso :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, -v 0]
  invFun v := !₂[-v 1, v 0]
  map_add' u v := by
    ext i; fin_cases i
    · rfl
    · change -(u 0 + v 0) = -u 0 + -v 0; ring
  map_smul' c v := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv v := by
    ext i; fin_cases i
    · change -(-v 0) = v 0; ring
    · rfl
  right_inv v := by
    ext i; fin_cases i
    · rfl
    · change -(-v 1) = v 1; ring
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change v 1 ^ 2 + (-v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2
    ring

private noncomputable def reflXIso :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0, v 1]
  invFun v := !₂[-v 0, v 1]
  map_add' u v := by
    ext i; fin_cases i
    · change -(u 0 + v 0) = -u 0 + -v 0; ring
    · rfl
  map_smul' c v := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv v := by
    ext i; fin_cases i
    · change -(-v 0) = v 0; ring
    · rfl
  right_inv v := by
    ext i; fin_cases i
    · change -(-v 0) = v 0; ring
    · rfl
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-v 0) ^ 2 + v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2
    ring

private noncomputable def mA (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (1 + t₂ * t₃), r * (1 - t₂ * t₃) / (1 + t₂ * t₃)]

private noncomputable def mB (r t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r / t₃, -r]

private noncomputable def mC (r t₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r / t₂, -r]

private noncomputable def mHA (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -r * (1 + t₂ * t₃) / (t₂ * t₃)]

private noncomputable def mHB (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * r * t₃ / (1 + t₂ * t₃), r * t₃ * (1 - t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))]

private noncomputable def mHC (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * r * t₂ / (1 + t₂ * t₃), r * t₂ * (1 - t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))]

private noncomputable def mNa (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) * (1 + 2 * t₂ * t₃) / (t₂ * t₃ * (1 + t₂ * t₃)),
    -r * (1 + 3 * t₂ * t₃) / (1 + t₂ * t₃)]

private noncomputable def mH (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (1 + t₂ * t₃),
    r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)) /
      (2 * t₂ * t₃ * (1 + t₂ * t₃))]

private noncomputable def mO (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (2 * t₂ * t₃),
    r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
      (4 * t₂ * t₃ * (1 + t₂ * t₃))]

private noncomputable def mOf (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃ * (1 + t₂ * t₃)),
    -r * (1 - t₂ ^ 2 - t₃ ^ 2 + 4 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2) /
      (4 * t₂ * t₃ * (1 + t₂ * t₃))]

private noncomputable def mOa (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (2 * t₂ * t₃), -r * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃)]

private noncomputable def coordCircumcenter
    (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let Δ := (P₁ 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (P₂ 0 - P₀ 0)
  let n₀ := P₀ 0 ^ 2 + P₀ 1 ^ 2
  let n₁ := P₁ 0 ^ 2 + P₁ 1 ^ 2
  let n₂ := P₂ 0 ^ 2 + P₂ 1 ^ 2
  !₂[((n₁ - n₀) * (P₂ 1 - P₀ 1) - (n₂ - n₀) * (P₁ 1 - P₀ 1)) / (2 * Δ),
    ((P₁ 0 - P₀ 0) * (n₂ - n₀) - (P₂ 0 - P₀ 0) * (n₁ - n₀)) / (2 * Δ)]

private theorem coordCircumcenter_apply0 (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    coordCircumcenter P₀ P₁ P₂ 0 =
      (((P₁ 0 ^ 2 + P₁ 1 ^ 2) - (P₀ 0 ^ 2 + P₀ 1 ^ 2)) * (P₂ 1 - P₀ 1) -
        ((P₂ 0 ^ 2 + P₂ 1 ^ 2) - (P₀ 0 ^ 2 + P₀ 1 ^ 2)) * (P₁ 1 - P₀ 1)) /
      (2 * ((P₁ 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (P₂ 0 - P₀ 0))) := rfl

private theorem coordCircumcenter_apply1 (P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)) :
    coordCircumcenter P₀ P₁ P₂ 1 =
      ((P₁ 0 - P₀ 0) * ((P₂ 0 ^ 2 + P₂ 1 ^ 2) - (P₀ 0 ^ 2 + P₀ 1 ^ 2)) -
        (P₂ 0 - P₀ 0) * ((P₁ 0 ^ 2 + P₁ 1 ^ 2) - (P₀ 0 ^ 2 + P₀ 1 ^ 2))) /
      (2 * ((P₁ 0 - P₀ 0) * (P₂ 1 - P₀ 1) - (P₁ 1 - P₀ 1) * (P₂ 0 - P₀ 0))) := rfl

private noncomputable def mOb (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  coordCircumcenter (mHB r t₂ t₃) (mC r t₂) (mA r t₂ t₃)

private noncomputable def mOc (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  coordCircumcenter (mHC r t₂ t₃) (mB r t₃) (mA r t₂ t₃)

private theorem map_mkTriangle_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {A' B' C' : EuclideanSpace ℝ (Fin 2)} (h' : AffineIndependent ℝ ![A', B', C'])
    (hA : e A = A') (hB : e B = B') (hC : e C = C') :
    (mkTriangle h).map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective =
      mkTriangle h' := by
  ext i; fin_cases i <;> simp [mkTriangle_def, hA, hB, hC]

private theorem eucl_inner_eq' (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem eucl_midpoint_apply0 (x y : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ x y) 0 = (1 / 2 : ℝ) * (x 0 + y 0) := by
  simp [midpoint_eq_smul_add]; ring

private theorem eucl_midpoint_apply1 (x y : EuclideanSpace ℝ (Fin 2)) :
    (midpoint ℝ x y) 1 = (1 / 2 : ℝ) * (x 1 + y 1) := by
  simp [midpoint_eq_smul_add]; ring

private theorem affineSpan_eucl_triangle_top
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, T.independent.finrank_vectorSpan, finrank_euclideanSpace]
    simp
  rw [eq_top_iff]
  intro x _
  have hy : T.points 0 ∈ affineSpan ℝ (Set.range T.points) := subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hsub : x -ᵥ T.points 0 ∈ (affineSpan ℝ (Set.range T.points)).direction := by
    rw [hdir]; trivial
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem hy _).mp hsub

private theorem orthocenter_eucl_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2))
    (h1 : ⟪X -ᵥ T.points 0, T.points 1 -ᵥ T.points 2⟫ = 0)
    (h2 : ⟪X -ᵥ T.points 1, T.points 2 -ᵥ T.points 0⟫ = 0) :
    T.orthocenter = X := by
  have hmem : X ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_eucl_triangle_top T]; trivial
  refine (T.eq_orthocenter_of_forall_mem_altitude (i₁ := 0) (i₂ := 1) (by decide) ?_ ?_).symm
  · rw [T.altitude_eq_mongePlane (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
      Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff]
    refine ⟨?_, hmem⟩
    have hc : ({1, 2}ᶜ : Finset (Fin 3)) = {0} := by decide
    rw [hc, Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk', Submodule.mem_orthogonal']
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rw [real_inner_smul_right, h1, mul_zero]
  · rw [T.altitude_eq_mongePlane (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide),
      Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff]
    refine ⟨?_, hmem⟩
    have hc : ({2, 0}ᶜ : Finset (Fin 3)) = {1} := by decide
    rw [hc, Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk', Submodule.mem_orthogonal']
    intro z hz
    rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
    rw [real_inner_smul_right, h2, mul_zero]

private theorem circumcenter_eucl_eq
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (X : EuclideanSpace ℝ (Fin 2))
    (h1 : dist (T.points 1) X ^ 2 = dist (T.points 0) X ^ 2)
    (h2 : dist (T.points 2) X ^ 2 = dist (T.points 0) X ^ 2) :
    T.circumcenter = X := by
  have hmem : X ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_eucl_triangle_top T]; trivial
  refine (T.eq_circumcenter_of_dist_eq hmem (r := dist (T.points 0) X) fun i ↦ ?_).symm
  fin_cases i
  · rfl
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h1
  · exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h2

private theorem eucl_incircle_signed_coords
    (T₁ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT₁I : T₁.incenter = !₂[0, 0])
    (hT₁D : T₁.touchpoint ∅ 0 = !₂[0, -T₁.inradius]) :
    ∃ t₂ t₃ : ℝ,
      ((0 < t₂ ∧ t₃ < 0) ∨ (t₂ < 0 ∧ 0 < t₃)) ∧ 0 < 1 + t₂ * t₃ ∧
      T₁.points 0 = mA T₁.inradius t₂ t₃ ∧
      T₁.points 1 = mB T₁.inradius t₃ ∧
      T₁.points 2 = mC T₁.inradius t₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  set r := T₁.inradius
  have hr : 0 < r := T₁.inradius_pos
  set A₁ := T₁.points 0
  set B₁ := T₁.points 1
  set C₁ := T₁.points 2
  have hBC_orth : line[ℝ, B₁, C₁] = T₁.insphere.orthRadius !₂[0, -r] := by
    rw [← hT₁D]; exact T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hB₁_mem : B₁ ∈ T₁.insphere.orthRadius !₂[0, -r] :=
    hBC_orth ▸ left_mem_affineSpan_pair ℝ B₁ C₁
  have hC₁_mem : C₁ ∈ T₁.insphere.orthRadius !₂[0, -r] :=
    hBC_orth ▸ right_mem_affineSpan_pair ℝ B₁ C₁
  have hB₁_y : B₁ 1 = -r := by
    rw [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I, eucl_inner_eq'] at hB₁_mem
    change (B₁ 0 - 0) * (0 - 0) + (B₁ 1 - -r) * (-r - 0) = 0 at hB₁_mem
    have hzero := (mul_eq_zero.mp (show (B₁ 1 + r) * r = 0 by linarith)).resolve_right hr.ne'
    linarith
  have hC₁_y : C₁ 1 = -r := by
    rw [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I, eucl_inner_eq'] at hC₁_mem
    change (C₁ 0 - 0) * (0 - 0) + (C₁ 1 - -r) * (-r - 0) = 0 at hC₁_mem
    have hzero := (mul_eq_zero.mp (show (C₁ 1 + r) * r = 0 by linarith)).resolve_right hr.ne'
    linarith
  set E₁ := T₁.touchpoint ∅ 1
  set F₁ := T₁.touchpoint ∅ 2
  have hE₁_sq : E₁ 0 ^ 2 + E₁ 1 ^ 2 = r ^ 2 := by
    have hd := T₁.dist_incenter 1
    rw [hT₁I, ← sq_eq_sq₀ dist_nonneg hr.le, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs] at hd
    change (0 - E₁ 0) ^ 2 + (0 - E₁ 1) ^ 2 = r ^ 2 at hd; linarith
  have hF₁_sq : F₁ 0 ^ 2 + F₁ 1 ^ 2 = r ^ 2 := by
    have hd := T₁.dist_incenter 2
    rw [hT₁I, ← sq_eq_sq₀ dist_nonneg hr.le, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs] at hd
    change (0 - F₁ 0) ^ 2 + (0 - F₁ 1) ^ 2 = r ^ 2 at hd; linarith
  have hE₁_y_ne : E₁ 1 + r ≠ 0 := by
    intro h0
    have hEy : E₁ 1 = -r := by linarith
    have hEx : E₁ 0 = 0 := by nlinarith [sq_nonneg (E₁ 0)]
    have hED : E₁ = !₂[0, -r] := by ext i; fin_cases i <;> assumption
    have hCA_orth : line[ℝ, C₁, A₁] = T₁.insphere.orthRadius !₂[0, -r] := by
      rw [← hED]
      exact T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
    have hA₁_in : A₁ ∈ line[ℝ, B₁, C₁] := by
      rw [hBC_orth, ← hCA_orth]; exact right_mem_affineSpan_pair ℝ C₁ A₁
    have hdet0 : (B₁ 0 - A₁ 0) * (C₁ 1 - A₁ 1) - (B₁ 1 - A₁ 1) * (C₁ 0 - A₁ 0) = 0 := by
      have hcol : Collinear ℝ ({A₁, B₁, C₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
        collinear_insert_of_mem_affineSpan_pair hA₁_in
      rwa [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj] at hcol
    have hp : ![A₁, B₁, C₁] = T₁.points := by funext i; fin_cases i <;> rfl
    exact (affineIndependent_eucl_iff A₁ B₁ C₁).mp (hp.symm ▸ T₁.independent) hdet0
  have hF₁_y_ne : F₁ 1 + r ≠ 0 := by
    intro h0
    have hFy : F₁ 1 = -r := by linarith
    have hFx : F₁ 0 = 0 := by nlinarith [sq_nonneg (F₁ 0)]
    have hFD : F₁ = !₂[0, -r] := by ext i; fin_cases i <;> assumption
    have hAB_orth : line[ℝ, A₁, B₁] = T₁.insphere.orthRadius !₂[0, -r] := by
      rw [← hFD]
      exact T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
    have hA₁_in : A₁ ∈ line[ℝ, B₁, C₁] := by
      rw [hBC_orth, ← hAB_orth]; exact left_mem_affineSpan_pair ℝ A₁ B₁
    have hdet0 : (B₁ 0 - A₁ 0) * (C₁ 1 - A₁ 1) - (B₁ 1 - A₁ 1) * (C₁ 0 - A₁ 0) = 0 := by
      have hcol : Collinear ℝ ({A₁, B₁, C₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
        collinear_insert_of_mem_affineSpan_pair hA₁_in
      rwa [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj] at hcol
    have hp : ![A₁, B₁, C₁] = T₁.points := by funext i; fin_cases i <;> rfl
    exact (affineIndependent_eucl_iff A₁ B₁ C₁).mp (hp.symm ▸ T₁.independent) hdet0
  obtain ⟨t₂, ht₂_def⟩ : ∃ t₂, t₂ = E₁ 0 / (E₁ 1 + r) := ⟨_, rfl⟩
  obtain ⟨t₃, ht₃_def⟩ : ∃ t₃, t₃ = F₁ 0 / (F₁ 1 + r) := ⟨_, rfl⟩
  have ht₂_sq : 1 + t₂ ^ 2 = 2 * r / (E₁ 1 + r) := by
    rw [ht₂_def]; field_simp [hE₁_y_ne]; linear_combination hE₁_sq
  have ht₃_sq : 1 + t₃ ^ 2 = 2 * r / (F₁ 1 + r) := by
    rw [ht₃_def]; field_simp [hF₁_y_ne]; linear_combination hF₁_sq
  have ht₂_sq_ne : 1 + t₂ ^ 2 ≠ 0 := by rw [ht₂_sq]; exact div_ne_zero (by positivity) hE₁_y_ne
  have ht₃_sq_ne : 1 + t₃ ^ 2 ≠ 0 := by rw [ht₃_sq]; exact div_ne_zero (by positivity) hF₁_y_ne
  have hE₁_0 : E₁ 0 = 2 * r * t₂ / (1 + t₂ ^ 2) := by
    rw [ht₂_sq, ht₂_def]; field_simp [hr.ne', hE₁_y_ne]
  have hE₁_1 : E₁ 1 = r * (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
    have hnum : 1 - t₂ ^ 2 = 2 * E₁ 1 / (E₁ 1 + r) := by
      rw [ht₂_def]; field_simp [hE₁_y_ne]; linear_combination -hE₁_sq
    rw [ht₂_sq, hnum]; field_simp [hr.ne', hE₁_y_ne]
  have hF₁_0 : F₁ 0 = 2 * r * t₃ / (1 + t₃ ^ 2) := by
    rw [ht₃_sq, ht₃_def]; field_simp [hr.ne', hF₁_y_ne]
  have hF₁_1 : F₁ 1 = r * (1 - t₃ ^ 2) / (1 + t₃ ^ 2) := by
    have hnum : 1 - t₃ ^ 2 = 2 * F₁ 1 / (F₁ 1 + r) := by
      rw [ht₃_def]; field_simp [hF₁_y_ne]; linear_combination -hF₁_sq
    rw [ht₃_sq, hnum]; field_simp [hr.ne', hF₁_y_ne]
  have hCA_orth : line[ℝ, C₁, A₁] = T₁.insphere.orthRadius E₁ :=
    T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hAB_orth : line[ℝ, A₁, B₁] = T₁.insphere.orthRadius F₁ :=
    T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hC₁_orth : ⟪C₁ -ᵥ E₁, E₁ -ᵥ !₂[0, 0]⟫ = 0 := by
    have hm : C₁ ∈ T₁.insphere.orthRadius E₁ := hCA_orth ▸ left_mem_affineSpan_pair ℝ C₁ A₁
    rwa [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I] at hm
  have hB₁_orth : ⟪B₁ -ᵥ F₁, F₁ -ᵥ !₂[0, 0]⟫ = 0 := by
    have hm : B₁ ∈ T₁.insphere.orthRadius F₁ := hAB_orth ▸ right_mem_affineSpan_pair ℝ A₁ B₁
    rwa [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I] at hm
  have ht₂_ne : t₂ ≠ 0 := by
    rw [eucl_inner_eq'] at hC₁_orth
    change (C₁ 0 - E₁ 0) * (E₁ 0 - 0) + (C₁ 1 - E₁ 1) * (E₁ 1 - 0) = 0 at hC₁_orth
    rw [hC₁_y, hE₁_0, hE₁_1] at hC₁_orth
    field_simp [ht₂_sq_ne] at hC₁_orth
    intro ht0; rw [ht0] at hC₁_orth; nlinarith [sq_pos_of_pos hr]
  have ht₃_ne : t₃ ≠ 0 := by
    rw [eucl_inner_eq'] at hB₁_orth
    change (B₁ 0 - F₁ 0) * (F₁ 0 - 0) + (B₁ 1 - F₁ 1) * (F₁ 1 - 0) = 0 at hB₁_orth
    rw [hB₁_y, hF₁_0, hF₁_1] at hB₁_orth
    field_simp [ht₃_sq_ne] at hB₁_orth
    intro ht0; rw [ht0] at hB₁_orth; nlinarith [sq_pos_of_pos hr]
  have hC₁_0 : C₁ 0 = r / t₂ := by
    rw [eucl_inner_eq'] at hC₁_orth
    change (C₁ 0 - E₁ 0) * (E₁ 0 - 0) + (C₁ 1 - E₁ 1) * (E₁ 1 - 0) = 0 at hC₁_orth
    rw [hC₁_y, hE₁_0, hE₁_1] at hC₁_orth
    field_simp [ht₂_sq_ne] at hC₁_orth
    have hlin : 2 * r * (1 + t₂ ^ 2) * (C₁ 0 * t₂ - r) = 0 := by linear_combination hC₁_orth
    have hmul := (mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') ht₂_sq_ne)
    exact eq_div_of_mul_eq ht₂_ne (by linarith)
  have hB₁_0 : B₁ 0 = r / t₃ := by
    rw [eucl_inner_eq'] at hB₁_orth
    change (B₁ 0 - F₁ 0) * (F₁ 0 - 0) + (B₁ 1 - F₁ 1) * (F₁ 1 - 0) = 0 at hB₁_orth
    rw [hB₁_y, hF₁_0, hF₁_1] at hB₁_orth
    field_simp [ht₃_sq_ne] at hB₁_orth
    have hlin : 2 * r * (1 + t₃ ^ 2) * (B₁ 0 * t₃ - r) = 0 := by linear_combination hB₁_orth
    have hmul := (mul_eq_zero.mp hlin).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') ht₃_sq_ne)
    exact eq_div_of_mul_eq ht₃_ne (by linarith)
  have ht₂_ne_t₃ : t₂ ≠ t₃ := by
    intro heq
    have hBC_eq : B₁ = C₁ := by
      ext i; fin_cases i
      · change B₁ 0 = C₁ 0; rw [hB₁_0, hC₁_0, heq]
      · change B₁ 1 = C₁ 1; rw [hB₁_y, hC₁_y]
    exact T₁.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2) hBC_eq
  have hA₁_orth1 : ⟪A₁ -ᵥ E₁, E₁ -ᵥ !₂[0, 0]⟫ = 0 := by
    have hm : A₁ ∈ T₁.insphere.orthRadius E₁ := hCA_orth ▸ right_mem_affineSpan_pair ℝ C₁ A₁
    rwa [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I] at hm
  have hA₁_orth2 : ⟪A₁ -ᵥ F₁, F₁ -ᵥ !₂[0, 0]⟫ = 0 := by
    have hm : A₁ ∈ T₁.insphere.orthRadius F₁ := hAB_orth ▸ left_mem_affineSpan_pair ℝ A₁ B₁
    rwa [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I] at hm
  have hA₁_eq1 : 2 * t₂ * A₁ 0 + (1 - t₂ ^ 2) * A₁ 1 = r * (1 + t₂ ^ 2) := by
    rw [eucl_inner_eq'] at hA₁_orth1
    change (A₁ 0 - E₁ 0) * (E₁ 0 - 0) + (A₁ 1 - E₁ 1) * (E₁ 1 - 0) = 0 at hA₁_orth1
    rw [hE₁_0, hE₁_1] at hA₁_orth1
    field_simp [ht₂_sq_ne] at hA₁_orth1
    have hlin : r * (1 + t₂ ^ 2) *
        (2 * t₂ * A₁ 0 + (1 - t₂ ^ 2) * A₁ 1 - r * (1 + t₂ ^ 2)) = 0 := by
      linear_combination hA₁_orth1
    have hmul := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hr.ne' ht₂_sq_ne)
    linarith
  have hA₁_eq2 : 2 * t₃ * A₁ 0 + (1 - t₃ ^ 2) * A₁ 1 = r * (1 + t₃ ^ 2) := by
    rw [eucl_inner_eq'] at hA₁_orth2
    change (A₁ 0 - F₁ 0) * (F₁ 0 - 0) + (A₁ 1 - F₁ 1) * (F₁ 1 - 0) = 0 at hA₁_orth2
    rw [hF₁_0, hF₁_1] at hA₁_orth2
    field_simp [ht₃_sq_ne] at hA₁_orth2
    have hlin : r * (1 + t₃ ^ 2) *
        (2 * t₃ * A₁ 0 + (1 - t₃ ^ 2) * A₁ 1 - r * (1 + t₃ ^ 2)) = 0 := by
      linear_combination hA₁_orth2
    have hmul := (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hr.ne' ht₃_sq_ne)
    linarith
  have hA₁_lin : 2 * A₁ 0 = (t₂ + t₃) * (A₁ 1 + r) := by
    have hdiff : (t₂ - t₃) * (2 * A₁ 0 - (t₂ + t₃) * (A₁ 1 + r)) = 0 := by
      linear_combination hA₁_eq1 - hA₁_eq2
    have hmul := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₂_ne_t₃)
    linarith
  have hA₁_y_rel : (1 + t₂ * t₃) * (A₁ 1 + r) = 2 * r := by
    linear_combination hA₁_eq1 - t₂ * hA₁_lin
  have h1t₂t₃_ne : 1 + t₂ * t₃ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hA₁_y_rel; linarith
  have hA₁_1 : A₁ 1 = r * (1 - t₂ * t₃) / (1 + t₂ * t₃) := by
    have h1 : (1 + t₂ * t₃) * A₁ 1 = r * (1 - t₂ * t₃) := by linear_combination hA₁_y_rel
    exact eq_div_of_mul_eq h1t₂t₃_ne (by linarith)
  have hA₁_0 : A₁ 0 = r * (t₂ + t₃) / (1 + t₂ * t₃) := by
    have h1 : 2 * (1 + t₂ * t₃) * A₁ 0 = 2 * (r * (t₂ + t₃)) := by
      linear_combination (1 + t₂ * t₃) * hA₁_lin + (t₂ + t₃) * hA₁_y_rel
    exact eq_div_of_mul_eq h1t₂t₃_ne (by linarith)
  let w := T₁.excenterWeights ∅
  have hw_sum : w 0 + w 1 + w 2 = 1 := by
    simpa [Fin.sum_univ_three] using T₁.excenterExists_empty.sum_excenterWeights_eq_one
  have hw0_pos : 0 < w 0 := T₁.excenterWeights_empty_pos 0
  have hw1_pos : 0 < w 1 := T₁.excenterWeights_empty_pos 1
  have hw2_pos : 0 < w 2 := T₁.excenterWeights_empty_pos 2
  have hI_comb : w 0 • A₁ + w 1 • B₁ + w 2 • C₁ = !₂[0, 0] := by
    have hc : T₁.incenter = Finset.univ.affineCombination ℝ T₁.points (T₁.excenterWeights ∅) := rfl
    rw [hT₁I, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      T₁.excenterExists_empty.sum_excenterWeights_eq_one !₂[0, 0],
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hc
    have hz : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
    change !₂[0, 0] =
      w 0 • (A₁ - !₂[0, 0]) + w 1 • (B₁ - !₂[0, 0]) + w 2 • (C₁ - !₂[0, 0]) + !₂[0, 0] at hc
    rw [hz, sub_zero, sub_zero, sub_zero, add_zero] at hc
    rw [hz]; exact hc.symm
  have hI_0 : w 0 * A₁ 0 + w 1 * B₁ 0 + w 2 * C₁ 0 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hI_comb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hI_1 : w 0 * A₁ 1 + w 1 * B₁ 1 + w 2 * C₁ 1 = 0 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hI_comb
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have h1t₂t₃_pos : 0 < 1 + t₂ * t₃ := by
    rw [hA₁_1, hB₁_y, hC₁_y] at hI_1
    have hrel : w 0 * (r * (1 - t₂ * t₃) / (1 + t₂ * t₃) + r) = r := by
      linear_combination hI_1 + r * hw_sum
    have hrel' : w 0 * (2 * r / (1 + t₂ * t₃)) = r := by
      have : r * (1 - t₂ * t₃) / (1 + t₂ * t₃) + r = 2 * r / (1 + t₂ * t₃) := by
        field_simp [h1t₂t₃_ne]; ring
      rwa [this] at hrel
    have hdiv_pos : 0 < 2 * r / (1 + t₂ * t₃) := by
      by_contra hle; push Not at hle
      have : w 0 * (2 * r / (1 + t₂ * t₃)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0_pos.le hle
      linarith
    exact (div_pos_iff_of_pos_left (by positivity)).mp hdiv_pos
  have hw0_eq : w 0 = (1 + t₂ * t₃) / 2 := by
    rw [hA₁_1, hB₁_y, hC₁_y] at hI_1
    field_simp [h1t₂t₃_ne] at hI_1
    have hrel : r * (2 * w 0 - (1 + t₂ * t₃)) = 0 := by
      linear_combination hI_1 + r * (1 + t₂ * t₃) * hw_sum
    have hzero := (mul_eq_zero.mp hrel).resolve_left hr.ne'
    linarith
  have hw1_rel : 2 * (w 1 * (t₂ - t₃)) = -t₃ * (1 + t₂ ^ 2) := by
    rw [hA₁_0, hB₁_0, hC₁_0, hw0_eq] at hI_0
    field_simp [h1t₂t₃_ne, ht₂_ne, ht₃_ne] at hI_0
    have hrel : r * (2 * w 1 * (t₂ - t₃) + t₃ * (1 + t₂ ^ 2)) = 0 := by
      linear_combination hI_0 - 2 * r * t₃ * (hw_sum - hw0_eq)
    have hzero := (mul_eq_zero.mp hrel).resolve_left hr.ne'
    linarith
  have hw2_rel : 2 * (w 2 * (t₂ - t₃)) = t₂ * (1 + t₃ ^ 2) := by
    rw [hA₁_0, hB₁_0, hC₁_0, hw0_eq] at hI_0
    field_simp [h1t₂t₃_ne, ht₂_ne, ht₃_ne] at hI_0
    have hrel : r * (2 * w 2 * (t₂ - t₃) - t₂ * (1 + t₃ ^ 2)) = 0 := by
      linear_combination -hI_0 + 2 * r * t₂ * (hw_sum - hw0_eq)
    have hzero := (mul_eq_zero.mp hrel).resolve_left hr.ne'
    linarith
  have hsigns : (0 < t₂ ∧ t₃ < 0) ∨ (t₂ < 0 ∧ 0 < t₃) := by
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr ht₂_ne_t₃) with hneg | hpos
    · right
      have h1 : -t₃ * (1 + t₂ ^ 2) < 0 := hw1_rel ▸ mul_neg_of_pos_of_neg (by norm_num)
        (mul_neg_of_pos_of_neg hw1_pos hneg)
      have h2 : t₂ * (1 + t₃ ^ 2) < 0 := hw2_rel ▸ mul_neg_of_pos_of_neg (by norm_num)
        (mul_neg_of_pos_of_neg hw2_pos hneg)
      have ht₃_pos : 0 < t₃ := by linarith [neg_of_mul_neg_left h1 (by positivity)]
      exact ⟨neg_of_mul_neg_left h2 (by positivity), ht₃_pos⟩
    · left
      have h1 : 0 < -t₃ * (1 + t₂ ^ 2) := hw1_rel ▸ mul_pos (by norm_num) (mul_pos hw1_pos hpos)
      have h2 : 0 < t₂ * (1 + t₃ ^ 2) := hw2_rel ▸ mul_pos (by norm_num) (mul_pos hw2_pos hpos)
      have ht₃_neg : 0 < -t₃ := pos_of_mul_pos_left h1 (by positivity)
      exact ⟨pos_of_mul_pos_left h2 (by positivity), by linarith⟩
  refine ⟨t₂, t₃, hsigns, h1t₂t₃_pos, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> assumption
  · ext i; fin_cases i <;> assumption
  · ext i; fin_cases i <;> assumption

private theorem exists_incircle_rational_chart
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    (T : Affine.Triangle ℝ P) :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (r t₂ t₃ : ℝ),
      0 < r ∧ 0 < t₂ ∧ t₃ < 0 ∧ 0 < 1 + t₂ * t₃ ∧
      T.inradius = r ∧
      e T.incenter = !₂[0, 0] ∧
      e (T.points 0) = mA r t₂ t₃ ∧
      e (T.points 1) = mB r t₃ ∧
      e (T.points 2) = mC r t₂ := by
  set I := T.incenter
  set D := T.touchpoint ∅ 0
  set r := T.inradius
  have hr : 0 < r := T.inradius_pos
  have hID_dist : dist I D = r := T.dist_incenter 0
  have hID : I ≠ D := by intro h; rw [h, dist_self] at hID_dist; linarith
  obtain ⟨e₀, he₀I, he₀D⟩ := exists_unitBase_chart hID
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) := e₀.trans quarterTurnIso.toAffineIsometryEquiv
  have heI : e I = !₂[0, 0] := by
    ext i; fin_cases i
    · change (e₀ I) 1 = 0; rw [he₀I]; rfl
    · change -((e₀ I) 0) = 0; rw [he₀I]; change -(0 : ℝ) = 0; ring
  have heD : e D = !₂[0, -r] := by
    ext i; fin_cases i
    · change (e₀ D) 1 = 0; rw [he₀D]; rfl
    · change -((e₀ D) 0) = -r; rw [he₀D, hID_dist]; rfl
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T.map e.toAffineMap e.injective := ⟨_, rfl⟩
  have hT₁I : T₁.incenter = !₂[0, 0] := by
    rw [hT₁]; exact (T.incenter_map e.toAffineIsometry).trans heI
  have hT₁r : T₁.inradius = r := by rw [hT₁]; exact T.inradius_map e.toAffineIsometry
  have hT₁D : T₁.touchpoint ∅ 0 = !₂[0, -T₁.inradius] := by
    rw [hT₁r, hT₁]; exact (T.excenterExists_empty.touchpoint_map e.toAffineIsometry 0).trans heD
  obtain ⟨t₂, t₃, hsigns, h1t, hA₁, hB₁, hC₁⟩ := eucl_incircle_signed_coords T₁ hT₁I hT₁D
  rw [hT₁r] at hA₁ hB₁ hC₁
  have hp0 : e (T.points 0) = T₁.points 0 := by rw [hT₁]; rfl
  have hp1 : e (T.points 1) = T₁.points 1 := by rw [hT₁]; rfl
  have hp2 : e (T.points 2) = T₁.points 2 := by rw [hT₁]; rfl
  rcases hsigns with ⟨ht₂, ht₃⟩ | ⟨ht₂, ht₃⟩
  · exact ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, rfl, heI, hp0.trans hA₁, hp1.trans hB₁, hp2.trans hC₁⟩
  · refine ⟨e.trans reflXIso.toAffineIsometryEquiv, r, -t₂, -t₃, hr, by linarith, by linarith,
      by linarith [show 1 + -t₂ * -t₃ = 1 + t₂ * t₃ from by ring], rfl, ?_, ?_, ?_, ?_⟩
    · change reflXIso (e I) = !₂[0, 0]
      rw [heI]; ext i; fin_cases i
      · change -(0 : ℝ) = 0; ring
      · rfl
    · change reflXIso (e (T.points 0)) = mA r (-t₂) (-t₃)
      rw [hp0, hA₁]; ext i; fin_cases i
      · change -(r * (t₂ + t₃) / (1 + t₂ * t₃)) = r * (-t₂ + -t₃) / (1 + -t₂ * -t₃); ring
      · change r * (1 - t₂ * t₃) / (1 + t₂ * t₃) = r * (1 - -t₂ * -t₃) / (1 + -t₂ * -t₃); ring
    · change reflXIso (e (T.points 1)) = mB r (-t₃)
      rw [hp1, hB₁]; ext i; fin_cases i
      · change -(r / t₃) = r / -t₃; ring
      · rfl
    · change reflXIso (e (T.points 2)) = mC r (-t₂)
      rw [hp2, hC₁]; ext i; fin_cases i
      · change -(r / t₂) = r / -t₂; ring
      · rfl

private theorem orthocenter_eucl_chart_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {A' B' C' X' : EuclideanSpace ℝ (Fin 2)}
    (hA : e A = A') (hB : e B = B') (hC : e C = C')
    (h1 : (X' 0 - A' 0) * (B' 0 - C' 0) + (X' 1 - A' 1) * (B' 1 - C' 1) = 0)
    (h2 : (X' 0 - B' 0) * (C' 0 - A' 0) + (X' 1 - B' 1) * (C' 1 - A' 1) = 0) :
    e (mkTriangle h).orthocenter = X' := by
  have h' : AffineIndependent ℝ ![A', B', C'] := by
    have hm := h.map' e.toAffineMap e.injective
    convert hm using 1; funext i; fin_cases i <;> simp [hA, hB, hC]
  have hmap := orthocenter_map (mkTriangle h) e.toAffineIsometry
  have htri := map_mkTriangle_eq e h h' hA hB hC
  change e.toAffineIsometry (mkTriangle h).orthocenter = X'
  rw [← hmap]
  change Affine.Triangle.orthocenter ((mkTriangle h).map e.toAffineIsometry.toAffineMap
    e.toAffineIsometry.injective) = X'
  rw [htri]
  refine orthocenter_eucl_eq _ _ ?_ ?_
  · rw [eucl_inner_eq']
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    exact h1
  · rw [eucl_inner_eq']
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    exact h2

private theorem chart_subOrthocenterA
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)} {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0)
    (heI : e T.incenter = !₂[0, 0])
    (heB : e (T.points 1) = mB r t₃) (heC : e (T.points 2) = mC r t₂)
    (hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]) :
    e (subOrthocenterA hBIC) = mHA r t₂ t₃ := by
  rw [subOrthocenterA_def]
  refine orthocenter_eucl_chart_eq e hBIC heB heI heC ?_ ?_
  · change (mHA r t₂ t₃ 0 - mB r t₃ 0) * (0 - mC r t₂ 0) +
      (mHA r t₂ t₃ 1 - mB r t₃ 1) * (0 - mC r t₂ 1) = 0
    dsimp [mHA, mB, mC]; field_simp [ht₂.ne, ht₃.ne]; ring
  · change (mHA r t₂ t₃ 0 - 0) * (mC r t₂ 0 - mB r t₃ 0) +
      (mHA r t₂ t₃ 1 - 0) * (mC r t₂ 1 - mB r t₃ 1) = 0
    dsimp [mHA, mB, mC]; field_simp [ht₂.ne, ht₃.ne]; ring

private theorem chart_subOrthocenterB
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)} {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (h1t : 0 < 1 + t₂ * t₃)
    (heI : e T.incenter = !₂[0, 0])
    (heC : e (T.points 2) = mC r t₂) (heA : e (T.points 0) = mA r t₂ t₃)
    (hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]) :
    e (subOrthocenterB hCIA) = mHB r t₂ t₃ := by
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  rw [subOrthocenterB_def]
  refine orthocenter_eucl_chart_eq e hCIA heC heI heA ?_ ?_
  · change (mHB r t₂ t₃ 0 - mC r t₂ 0) * (0 - mA r t₂ t₃ 0) +
      (mHB r t₂ t₃ 1 - mC r t₂ 1) * (0 - mA r t₂ t₃ 1) = 0
    dsimp [mHB, mC, mA]; field_simp [ht₂.ne, h1t.ne', h1t']; ring
  · change (mHB r t₂ t₃ 0 - 0) * (mA r t₂ t₃ 0 - mC r t₂ 0) +
      (mHB r t₂ t₃ 1 - 0) * (mA r t₂ t₃ 1 - mC r t₂ 1) = 0
    dsimp [mHB, mC, mA]; field_simp [ht₂.ne, h1t.ne', h1t']; ring

private theorem chart_subOrthocenterC
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)} {r t₂ t₃ : ℝ}
    (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (heI : e T.incenter = !₂[0, 0])
    (heA : e (T.points 0) = mA r t₂ t₃) (heB : e (T.points 1) = mB r t₃)
    (hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]) :
    e (subOrthocenterC hIAB) = mHC r t₂ t₃ := by
  rw [subOrthocenterC_def]
  refine orthocenter_eucl_chart_eq e hIAB heI heA heB ?_ ?_
  · change (mHC r t₂ t₃ 0 - 0) * (mA r t₂ t₃ 0 - mB r t₃ 0) +
      (mHC r t₂ t₃ 1 - 0) * (mA r t₂ t₃ 1 - mB r t₃ 1) = 0
    dsimp [mHC, mA, mB]; field_simp [ht₃.ne, h1t.ne']; ring
  · change (mHC r t₂ t₃ 0 - mA r t₂ t₃ 0) * (mB r t₃ 0 - 0) +
      (mHC r t₂ t₃ 1 - mA r t₂ t₃ 1) * (mB r t₃ 1 - 0) = 0
    dsimp [mHC, mA, mB]; field_simp [ht₃.ne, h1t.ne']; ring

private theorem chart_nagelPoint
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P]
    {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)} {r t₂ t₃ : ℝ}
    (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (heA : e (T.points 0) = mA r t₂ t₃)
    (heB : e (T.points 1) = mB r t₃)
    (heC : e (T.points 2) = mC r t₂) :
    e (nagelPoint T) = mNa r t₂ t₃ := by
  have hdist_BC : dist (mB r t₃) (mC r t₂) = -r * (t₂ - t₃) / (t₂ * t₃) := by
    have hnonneg : 0 ≤ -r * (t₂ - t₃) / (t₂ * t₃) :=
      (div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)).le
    rw [← sq_eq_sq₀ dist_nonneg hnonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
    change (r / t₃ - r / t₂) ^ 2 + (-r - -r) ^ 2 = (-r * (t₂ - t₃) / (t₂ * t₃)) ^ 2
    field_simp [ht₂.ne, ht₃.ne]; ring
  have hdist_CA : dist (mC r t₂) (mA r t₂ t₃) = r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) := by
    have hnonneg : 0 ≤ r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) := by positivity
    rw [← sq_eq_sq₀ dist_nonneg hnonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
    change (r / t₂ - r * (t₂ + t₃) / (1 + t₂ * t₃)) ^ 2 +
      (-r - r * (1 - t₂ * t₃) / (1 + t₂ * t₃)) ^ 2 =
      (r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))) ^ 2
    field_simp [ht₂.ne, h1t.ne']; ring
  have hdist_AB : dist (mA r t₂ t₃) (mB r t₃) = -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) := by
    have hnonneg : 0 ≤ -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) :=
      (div_pos_of_neg_of_neg (by nlinarith [sq_nonneg t₃]) (by nlinarith)).le
    rw [← sq_eq_sq₀ dist_nonneg hnonneg, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
    change (r * (t₂ + t₃) / (1 + t₂ * t₃) - r / t₃) ^ 2 +
      (r * (1 - t₂ * t₃) / (1 + t₂ * t₃) - -r) ^ 2 =
      (-r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))) ^ 2
    field_simp [ht₃.ne, h1t.ne']; ring
  change e.toAffineIsometry (nagelPoint T) = mNa r t₂ t₃
  rw [← nagelPoint_map T e.toAffineIsometry, nagelPoint_def]
  change baryPoint (e (T.points 0)) (e (T.points 1)) (e (T.points 2))
    (dist (e (T.points 2)) (e (T.points 0)) + dist (e (T.points 0)) (e (T.points 1)) -
      dist (e (T.points 1)) (e (T.points 2)))
    (dist (e (T.points 0)) (e (T.points 1)) + dist (e (T.points 1)) (e (T.points 2)) -
      dist (e (T.points 2)) (e (T.points 0)))
    (dist (e (T.points 1)) (e (T.points 2)) + dist (e (T.points 2)) (e (T.points 0)) -
      dist (e (T.points 0)) (e (T.points 1))) = mNa r t₂ t₃
  rw [heA, heB, heC, hdist_BC, hdist_CA, hdist_AB]
  set u := r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) +
    -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) - -r * (t₂ - t₃) / (t₂ * t₃)
  set v := -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) +
    -r * (t₂ - t₃) / (t₂ * t₃) - r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))
  set w := -r * (t₂ - t₃) / (t₂ * t₃) +
    r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) - -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))
  have hsum : u + v + w ≠ 0 := by
    dsimp [u, v, w]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; nlinarith
  rw [← vsub_eq_zero_iff_eq,
    baryPoint_vsub_right (mA r t₂ t₃) (mB r t₃) (mC r t₂) (mNa r t₂ t₃) hsum]
  ext i; fin_cases i
  · change (u + v + w)⁻¹ * u * (mA r t₂ t₃ 0 - mNa r t₂ t₃ 0) +
      (u + v + w)⁻¹ * v * (mB r t₃ 0 - mNa r t₂ t₃ 0) +
      (u + v + w)⁻¹ * w * (mC r t₂ 0 - mNa r t₂ t₃ 0) = 0
    dsimp [u, v, w, mA, mB, mC, mNa]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne']; ring
  · change (u + v + w)⁻¹ * u * (mA r t₂ t₃ 1 - mNa r t₂ t₃ 1) +
      (u + v + w)⁻¹ * v * (mB r t₃ 1 - mNa r t₂ t₃ 1) +
      (u + v + w)⁻¹ * w * (mC r t₂ 1 - mNa r t₂ t₃ 1) = 0
    dsimp [u, v, w, mA, mB, mC, mNa]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne']; ring

private theorem line_eq_polar_of_mem
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]
    {s : Sphere P} (hs : s.radius ≠ 0) {p q₁ q₂ : P}
    (hp : p ≠ s.center) (hq : q₁ ≠ q₂)
    (h₁ : q₁ ∈ s.polar p) (h₂ : q₂ ∈ s.polar p) :
    s.polar p = line[ℝ, q₁, q₂] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hle : line[ℝ, q₁, q₂] ≤ s.polar p := affineSpan_pair_le_of_mem_of_mem h₁ h₂
  have hdir_le : (line[ℝ, q₁, q₂]).direction ≤ (s.polar p).direction :=
    AffineSubspace.direction_le hle
  have hfin_line : Module.finrank ℝ (line[ℝ, q₁, q₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hq)]
  have hfin_polar : Module.finrank ℝ (s.polar p).direction = 1 := by
    rw [Sphere.direction_polar hs p]
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (p -ᵥ s.center))
    have hspan : Module.finrank ℝ (ℝ ∙ (p -ᵥ s.center)) = 1 :=
      finrank_span_singleton (vsub_ne_zero.mpr hp)
    have hdim : Module.finrank ℝ V = 2 := Fact.out
    linarith
  have hdir_eq : (line[ℝ, q₁, q₂]).direction = (s.polar p).direction :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (by rw [hfin_line, hfin_polar])
  exact (AffineSubspace.ext_of_direction_eq hdir_eq
    ⟨q₁, left_mem_affineSpan_pair ℝ q₁ q₂, h₁⟩).symm

private theorem eulerReflection_weight_sum_ne_zero_of_not_equilateral
    {P₀ P₁ P₂ : EuclideanSpace ℝ (Fin 2)}
    (hf : AffineIndependent ℝ ![P₀, P₁, P₂])
    (hne : dist P₁ P₂ ^ 2 ≠ dist P₂ P₀ ^ 2 ∨ dist P₂ P₀ ^ 2 ≠ dist P₀ P₁ ^ 2) :
    let a2 := dist P₁ P₂ ^ 2
    let b2 := dist P₂ P₀ ^ 2
    let c2 := dist P₀ P₁ ^ 2
    a2 * (c2 - a2) * (a2 - b2) + b2 * (a2 - b2) * (b2 - c2) +
      c2 * (b2 - c2) * (c2 - a2) ≠ 0 := by
  intro a2 b2 c2
  have ha2 : 0 < a2 := sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have hb2 : 0 < b2 := sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (2 : Fin 3) ≠ 0)))
  have hc2 : 0 < c2 := sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  set x1 := b2 + c2 - a2
  set y1 := c2 + a2 - b2
  set z1 := a2 + b2 - c2
  have hxyz_id : a2 * (c2 - a2) * (a2 - b2) + b2 * (a2 - b2) * (b2 - c2) +
      c2 * (b2 - c2) * (c2 - a2) = x1 * y1 * z1 - a2 * b2 * c2 := by dsimp [x1, y1, z1]; ring
  have hpos_prod : 0 < a2 * b2 * c2 := mul_pos (mul_pos ha2 hb2) hc2
  have hlt : x1 * y1 * z1 - a2 * b2 * c2 < 0 := by
    by_cases hx : x1 ≤ 0
    · have hy : 0 < y1 := by dsimp [x1, y1]; linarith
      have hz : 0 < z1 := by dsimp [x1, z1]; linarith
      exact sub_neg.mpr (lt_of_le_of_lt
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx hy.le) hz.le) hpos_prod)
    · push Not at hx
      by_cases hy : y1 ≤ 0
      · have hz : 0 < z1 := by dsimp [y1, z1]; linarith
        have hnp : x1 * y1 * z1 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le hy) hz.le
        exact sub_neg.mpr (lt_of_le_of_lt hnp hpos_prod)
      · push Not at hy
        by_cases hz : z1 ≤ 0
        · exact sub_neg.mpr
            (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le hz) hpos_prod)
        · push Not at hz
          have hsos : 8 * (a2 * b2 * c2 - x1 * y1 * z1) =
              x1 * (y1 - z1) ^ 2 + y1 * (z1 - x1) ^ 2 + z1 * (x1 - y1) ^ 2 := by
            dsimp [x1, y1, z1]; ring
          have hpos8 : 0 < 8 * (a2 * b2 * c2 - x1 * y1 * z1) := by
            rw [hsos]
            have hne_pair : z1 ≠ x1 ∨ y1 ≠ z1 := by
              rcases hne with hab | hbc
              · change a2 ≠ b2 at hab
                by_cases hzx : z1 = x1
                · right; intro hyz; apply hab; dsimp [x1, y1, z1] at *; linarith
                · exact Or.inl hzx
              · change b2 ≠ c2 at hbc
                right; intro hyz; apply hbc; dsimp [y1, z1] at hyz; linarith
            rcases hne_pair with hzx | hyz
            · have ht1 : 0 ≤ x1 * (y1 - z1) ^ 2 := mul_nonneg hx.le (sq_nonneg _)
              have ht2 : 0 < y1 * (z1 - x1) ^ 2 :=
                mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hzx))
              have ht3 : 0 ≤ z1 * (x1 - y1) ^ 2 := mul_nonneg hz.le (sq_nonneg _)
              linarith
            · have ht1 : 0 < x1 * (y1 - z1) ^ 2 :=
                mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr hyz))
              have ht2 : 0 ≤ y1 * (z1 - x1) ^ 2 := mul_nonneg hy.le (sq_nonneg _)
              have ht3 : 0 ≤ z1 * (x1 - y1) ^ 2 := mul_nonneg hz.le (sq_nonneg _)
              linarith
          linarith
  rw [hxyz_id]
  exact hlt.ne

private theorem equilateral_centroid_eq_circumcenter
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hab : dist (T.points 1) (T.points 2) ^ 2 = dist (T.points 2) (T.points 0) ^ 2)
    (hbc : dist (T.points 2) (T.points 0) ^ 2 = dist (T.points 0) (T.points 1) ^ 2) :
    Finset.centroid ℝ Finset.univ T.points = T.circumcenter := by
  set G := Finset.centroid ℝ Finset.univ T.points
  have hG : G = ((3 : ℝ)⁻¹ • (T.points 0 + T.points 1 + T.points 2)) := by
    dsimp [G]; rw [Finset.centroid_def,
      Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
        (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ (by simp)) 0,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    ext i; fin_cases i <;> simp [Finset.centroidWeights]
  have h3 : (T.points 1 0 - T.points 2 0) ^ 2 + (T.points 1 1 - T.points 2 1) ^ 2 =
      (T.points 2 0 - T.points 0 0) ^ 2 + (T.points 2 1 - T.points 0 1) ^ 2 := by
    simpa [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] using hab
  have h4 : (T.points 2 0 - T.points 0 0) ^ 2 + (T.points 2 1 - T.points 0 1) ^ 2 =
      (T.points 0 0 - T.points 1 0) ^ 2 + (T.points 0 1 - T.points 1 1) ^ 2 := by
    simpa [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs] using hbc
  refine (circumcenter_eucl_eq T G ?_ ?_).symm
  · rw [hG, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs,
      Real.dist_eq, sq_abs]
    change (T.points 1 0 - ((3 : ℝ)⁻¹ * (T.points 0 0 + T.points 1 0 + T.points 2 0))) ^ 2 +
      (T.points 1 1 - ((3 : ℝ)⁻¹ * (T.points 0 1 + T.points 1 1 + T.points 2 1))) ^ 2 =
      (T.points 0 0 - ((3 : ℝ)⁻¹ * (T.points 0 0 + T.points 1 0 + T.points 2 0))) ^ 2 +
      (T.points 0 1 - ((3 : ℝ)⁻¹ * (T.points 0 1 + T.points 1 1 + T.points 2 1))) ^ 2
    linear_combination h3 / 3
  · rw [hG, EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs,
      Real.dist_eq, sq_abs]
    change (T.points 2 0 - ((3 : ℝ)⁻¹ * (T.points 0 0 + T.points 1 0 + T.points 2 0))) ^ 2 +
      (T.points 2 1 - ((3 : ℝ)⁻¹ * (T.points 0 1 + T.points 1 1 + T.points 2 1))) ^ 2 =
      (T.points 0 0 - ((3 : ℝ)⁻¹ * (T.points 0 0 + T.points 1 0 + T.points 2 0))) ^ 2 +
      (T.points 0 1 - ((3 : ℝ)⁻¹ * (T.points 0 1 + T.points 1 1 + T.points 2 1))) ^ 2
    linear_combination (h3 + h4) / 3

private lemma mOb_den_eq {r t₂ t₃ : ℝ} (ht₂ : 0 < t₂) (h1t : 0 < 1 + t₂ * t₃) :
    2 * (((mC r t₂) 0 - (mHB r t₂ t₃) 0) * ((mA r t₂ t₃) 1 - (mHB r t₂ t₃) 1) -
      ((mC r t₂) 1 - (mHB r t₂ t₃) 1) * ((mA r t₂ t₃) 0 - (mHB r t₂ t₃) 0)) =
    2 * r ^ 2 * (t₂ - t₃) * (1 + t₂ ^ 2) / (t₂ ^ 2 * (1 + t₂ * t₃) ^ 2) := by
  dsimp [mHB, mC, mA]; field_simp [ht₂.ne, h1t.ne', pow_ne_zero 2 h1t.ne']; ring

private lemma mOc_den_eq {r t₂ t₃ : ℝ} (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) :
    2 * (((mB r t₃) 0 - (mHC r t₂ t₃) 0) * ((mA r t₂ t₃) 1 - (mHC r t₂ t₃) 1) -
      ((mB r t₃) 1 - (mHC r t₂ t₃) 1) * ((mA r t₂ t₃) 0 - (mHC r t₂ t₃) 0)) =
    2 * r ^ 2 * (t₃ - t₂) * (1 + t₃ ^ 2) / (t₃ ^ 2 * (1 + t₂ * t₃) ^ 2) := by
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  dsimp [mHC, mB, mA]; field_simp [ht₃.ne, h1t.ne', h1t', pow_ne_zero 2 h1t.ne']; ring

private lemma mOb_coord0 {r t₂ t₃ : ℝ} (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0)
    (h1t : 0 < 1 + t₂ * t₃) :
    mOb r t₂ t₃ 0 = r * (1 + t₂ ^ 2 + 4 * t₂ * t₃) / (2 * t₂ * (1 + t₂ * t₃)) := by
  have ht₂₃ : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hq₂ : 1 + t₂ ^ 2 ≠ 0 := by positivity
  change coordCircumcenter (mHB r t₂ t₃) (mC r t₂) (mA r t₂ t₃) 0 = _
  rw [coordCircumcenter_apply0, mOb_den_eq ht₂ h1t]
  dsimp [mHB, mC, mA]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne', ht₂₃, hq₂]; ring

private lemma mOb_coord1 {r t₂ t₃ : ℝ} (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0)
    (h1t : 0 < 1 + t₂ * t₃) :
    mOb r t₂ t₃ 1 = r * t₃ * (1 - 3 * t₂ ^ 2) / (2 * t₂ * (1 + t₂ * t₃)) := by
  have ht₂₃ : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hq₂ : 1 + t₂ ^ 2 ≠ 0 := by positivity
  change coordCircumcenter (mHB r t₂ t₃) (mC r t₂) (mA r t₂ t₃) 1 = _
  rw [coordCircumcenter_apply1, mOb_den_eq ht₂ h1t]
  dsimp [mHB, mC, mA]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne', ht₂₃, hq₂]; ring

private lemma mOc_coord0 {r t₂ t₃ : ℝ} (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0)
    (h1t : 0 < 1 + t₂ * t₃) :
    mOc r t₂ t₃ 0 = r * (1 + t₃ ^ 2 + 4 * t₂ * t₃) / (2 * t₃ * (1 + t₂ * t₃)) := by
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  have ht₃₂ : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hq₃ : 1 + t₃ ^ 2 ≠ 0 := by positivity
  change coordCircumcenter (mHC r t₂ t₃) (mB r t₃) (mA r t₂ t₃) 0 = _
  rw [coordCircumcenter_apply0, mOc_den_eq ht₃ h1t]
  dsimp [mHC, mB, mA]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne', h1t', ht₃₂, hq₃]; ring

private lemma mOc_coord1 {r t₂ t₃ : ℝ} (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0)
    (h1t : 0 < 1 + t₂ * t₃) :
    mOc r t₂ t₃ 1 = r * t₂ * (1 - 3 * t₃ ^ 2) / (2 * t₃ * (1 + t₂ * t₃)) := by
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  have ht₃₂ : t₃ - t₂ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have hq₃ : 1 + t₃ ^ 2 ≠ 0 := by positivity
  change coordCircumcenter (mHC r t₂ t₃) (mB r t₃) (mA r t₂ t₃) 1 = _
  rw [coordCircumcenter_apply1, mOc_den_eq ht₃ h1t]
  dsimp [mHC, mB, mA]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne', h1t', ht₃₂, hq₃]; ring

private theorem mOf_ne_origin {r t₂ t₃ : ℝ}
    (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (hf : AffineIndependent ℝ ![mOa r t₂ t₃, mOb r t₂ t₃, mOc r t₂ t₃]) :
    mOf r t₂ t₃ ≠ !₂[0, 0] := by
  intro hOf_eq_I
  have hOf0 : r * ((t₂ + t₃) * (1 + 3 * t₂ * t₃)) = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hOf_eq_I
    change r * (t₂ + t₃) * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) = 0 at h0
    field_simp [ht₂.ne, ht₃.ne, h1t.ne'] at h0; linarith
  have hOf1 : 1 - t₂ ^ 2 - t₃ ^ 2 + 4 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2 = 0 := by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hOf_eq_I
    change -r * (1 - t₂ ^ 2 - t₃ ^ 2 + 4 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2) /
      (4 * t₂ * t₃ * (1 + t₂ * t₃)) = 0 at h1
    field_simp [ht₂.ne, ht₃.ne, h1t.ne'] at h1
    have h1' : r * (1 - t₂ ^ 2 - t₃ ^ 2 + 4 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2) = 0 := by
      linear_combination -h1
    exact (mul_eq_zero.mp h1').resolve_left hr.ne'
  have hboth : t₂ + t₃ = 0 ∧ 1 + 3 * t₂ * t₃ = 0 := by
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hOf0).resolve_left hr.ne') with hs | hp
    · refine ⟨hs, sq_eq_zero_iff.mp ?_⟩
      linear_combination hOf1 + (t₂ + t₃) * hs
    · refine ⟨sq_eq_zero_iff.mp ?_, hp⟩
      linear_combination -hOf1 + (1 + 3 * t₂ * t₃) * hp
  rcases hboth with ⟨hs, hp⟩
  have hOa0 : mOa r t₂ t₃ = !₂[0, 0] := by
    ext i; fin_cases i
    · change r * (t₂ + t₃) / (2 * t₂ * t₃) = 0; rw [hs]; ring
    · change -r * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃) = 0; rw [hp]; ring
  have hOb0 : mOb r t₂ t₃ = !₂[0, 0] := by
    have ht₃_eq : t₃ = -t₂ := by linarith
    have hquad : 3 * t₂ ^ 2 - 1 = 0 := by linear_combination 3 * t₂ * hs - hp
    have ht₂₃ : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr (by linarith)
    have hq₂ : 1 + t₂ ^ 2 ≠ 0 := by positivity
    ext i; fin_cases i
    · change coordCircumcenter (mHB r t₂ t₃) (mC r t₂) (mA r t₂ t₃) 0 = 0
      rw [coordCircumcenter_apply0, mOb_den_eq ht₂ h1t]
      dsimp [mHB, mC, mA]; field_simp [hr.ne', ht₂.ne, h1t.ne', ht₂₃, hq₂]; rw [ht₃_eq]
      linear_combination -2 * r * t₂ * (t₂ ^ 2 + 1) * hquad
    · change coordCircumcenter (mHB r t₂ t₃) (mC r t₂) (mA r t₂ t₃) 1 = 0
      rw [coordCircumcenter_apply1, mOb_den_eq ht₂ h1t]
      dsimp [mHB, mC, mA]; field_simp [hr.ne', ht₂.ne, h1t.ne', ht₂₃, hq₂]; rw [ht₃_eq]
      linear_combination 2 * r * t₂ ^ 2 * (t₂ ^ 2 + 1) * hquad
  exact hf.injective.ne (by decide : (0 : Fin 3) ≠ 1) (hOa0.trans hOb0.symm)

end RationalIncircleModel

section FuhrmannResults

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- **Lemma 4.1**: The polar of the midpoint of $B C$ with
respect to the incircle of $\triangle A B C$ is the line $H_B H_C$, where $H_B$ and $H_C$ are the
orthocenters of $C I A$ and $I A B$. -/
theorem insphere_polar_midpoint_eq_line (T : Affine.Triangle ℝ P)
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]} :
    T.insphere.polar (midpoint ℝ (T.points 1) (T.points 2)) =
      line[ℝ, subOrthocenterB hCIA, subOrthocenterC hIAB] := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, hr_eq, heI, heA, heB, heC⟩ :=
    exists_incircle_rational_chart T
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  set M := midpoint ℝ (T.points 1) (T.points 2)
  have hM_ne : M ≠ T.insphere.center := by
    rw [T.insphere_center]
    intro h
    have hmem : M ∈ line[ℝ, T.points 1, T.points 2] :=
      AffineMap.lineMap_mem_affineSpan_pair (k := ℝ) (2⁻¹ : ℝ) (T.points 1) (T.points 2)
    rw [h] at hmem
    exact T.incenter_notMem_affineSpan_pair 1 2 hmem
  have heM : e M = midpoint ℝ (mB r t₃) (mC r t₂) := by
    change e.toAffineEquiv (midpoint ℝ (T.points 1) (T.points 2)) = midpoint ℝ (mB r t₃) (mC r t₂)
    rw [e.toAffineEquiv.map_midpoint]; exact congrArg₂ (midpoint ℝ) heB heC
  have heHB := chart_subOrthocenterB ht₂ h1t heI heC heA hCIA
  have heHC := chart_subOrthocenterC ht₃ h1t heI heA heB hIAB
  have hBC : subOrthocenterB hCIA ≠ subOrthocenterC hIAB := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrArg e h)
    rw [heHB, heHC] at h0
    change 2 * r * t₃ / (1 + t₂ * t₃) = 2 * r * t₂ / (1 + t₂ * t₃) at h0
    linarith [div_neg_of_neg_of_pos (by nlinarith : 2 * r * t₃ < 0) h1t,
      show 0 < 2 * r * t₂ / (1 + t₂ * t₃) from by positivity]
  have hHB_mem : subOrthocenterB hCIA ∈ T.insphere.polar M := by
    rw [Sphere.mem_polar_iff_inner, T.insphere_center, T.insphere_radius, hr_eq]
    right; right
    rw [← e.linearIsometryEquiv.inner_map_map, e.map_vsub, e.map_vsub,
      heHB, heI, heM, eucl_inner_eq']
    change (mHB r t₂ t₃ 0 - 0) * ((midpoint ℝ (mB r t₃) (mC r t₂)) 0 - 0) +
      (mHB r t₂ t₃ 1 - 0) * ((midpoint ℝ (mB r t₃) (mC r t₂)) 1 - 0) = r ^ 2
    rw [eucl_midpoint_apply0, eucl_midpoint_apply1]
    dsimp [mHB, mB, mC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  have hHC_mem : subOrthocenterC hIAB ∈ T.insphere.polar M := by
    rw [Sphere.mem_polar_iff_inner, T.insphere_center, T.insphere_radius, hr_eq]
    right; right
    rw [← e.linearIsometryEquiv.inner_map_map, e.map_vsub, e.map_vsub,
      heHC, heI, heM, eucl_inner_eq']
    change (mHC r t₂ t₃ 0 - 0) * ((midpoint ℝ (mB r t₃) (mC r t₂)) 0 - 0) +
      (mHC r t₂ t₃ 1 - 0) * ((midpoint ℝ (mB r t₃) (mC r t₂)) 1 - 0) = r ^ 2
    rw [eucl_midpoint_apply0, eucl_midpoint_apply1]
    dsimp [mHC, mB, mC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  have hrs : T.insphere.radius ≠ 0 := by rw [T.insphere_radius, hr_eq]; exact hr.ne'
  exact line_eq_polar_of_mem hrs hM_ne hBC hHB_mem hHC_mem

/-- **Lemma 4.1 (dual La Hire formulation)**: The polar of the orthocenter $H_A$ of $B I C$ with
respect to the incircle of $\triangle A B C$ is the midline joining the midpoints of $C A$ and
$A B$. -/
theorem insphere_polar_subOrthocenterA_eq_line (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]} :
    T.insphere.polar (subOrthocenterA hBIC) =
      line[ℝ, midpoint ℝ (T.points 2) (T.points 0), midpoint ℝ (T.points 0) (T.points 1)] := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, hr_eq, heI, heA, heB, heC⟩ :=
    exists_incircle_rational_chart T
  set M_B := midpoint ℝ (T.points 2) (T.points 0)
  set M_C := midpoint ℝ (T.points 0) (T.points 1)
  have heHA := chart_subOrthocenterA ht₂ ht₃ heI heB heC hBIC
  have heMB : e M_B = midpoint ℝ (mC r t₂) (mA r t₂ t₃) := by
    change e.toAffineEquiv (midpoint ℝ (T.points 2) (T.points 0)) =
      midpoint ℝ (mC r t₂) (mA r t₂ t₃)
    rw [e.toAffineEquiv.map_midpoint]; exact congrArg₂ (midpoint ℝ) heC heA
  have heMC : e M_C = midpoint ℝ (mA r t₂ t₃) (mB r t₃) := by
    change e.toAffineEquiv (midpoint ℝ (T.points 0) (T.points 1)) =
      midpoint ℝ (mA r t₂ t₃) (mB r t₃)
    rw [e.toAffineEquiv.map_midpoint]; exact congrArg₂ (midpoint ℝ) heA heB
  have hMB_mem : M_B ∈ T.insphere.polar (subOrthocenterA hBIC) := by
    rw [Sphere.mem_polar_iff_inner, T.insphere_center, T.insphere_radius, hr_eq]
    right; right
    rw [← e.linearIsometryEquiv.inner_map_map, e.map_vsub, e.map_vsub,
      heMB, heHA, heI, eucl_inner_eq']
    change ((midpoint ℝ (mC r t₂) (mA r t₂ t₃)) 0 - 0) * (mHA r t₂ t₃ 0 - 0) +
      ((midpoint ℝ (mC r t₂) (mA r t₂ t₃)) 1 - 0) * (mHA r t₂ t₃ 1 - 0) = r ^ 2
    rw [eucl_midpoint_apply0, eucl_midpoint_apply1]
    dsimp [mHA, mC, mA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have hMC_mem : M_C ∈ T.insphere.polar (subOrthocenterA hBIC) := by
    rw [Sphere.mem_polar_iff_inner, T.insphere_center, T.insphere_radius, hr_eq]
    right; right
    rw [← e.linearIsometryEquiv.inner_map_map, e.map_vsub, e.map_vsub,
      heMC, heHA, heI, eucl_inner_eq']
    change ((midpoint ℝ (mA r t₂ t₃) (mB r t₃)) 0 - 0) * (mHA r t₂ t₃ 0 - 0) +
      ((midpoint ℝ (mA r t₂ t₃) (mB r t₃)) 1 - 0) * (mHA r t₂ t₃ 1 - 0) = r ^ 2
    rw [eucl_midpoint_apply0, eucl_midpoint_apply1]
    dsimp [mHA, mA, mB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have hHA_ne : subOrthocenterA hBIC ≠ T.insphere.center := by
    rw [T.insphere_center]
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (congrArg e h)
    rw [heHA, heI] at h1
    change -r * (1 + t₂ * t₃) / (t₂ * t₃) = 0 at h1
    field_simp [ht₂.ne, ht₃.ne] at h1
    have hpos : 0 < r * (1 + t₂ * t₃) := mul_pos hr h1t
    linarith
  have hMB_ne_MC : M_B ≠ M_C := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrArg e h)
    rw [heMB, heMC, eucl_midpoint_apply0, eucl_midpoint_apply0] at h1
    dsimp [mC, mA, mB] at h1
    field_simp [ht₂.ne, ht₃.ne, h1t.ne'] at h1
    have hprod : (t₂ - t₃) * (1 + t₂ * t₃) = 0 := by linear_combination -h1
    have hsub0 : t₂ - t₃ = 0 := (mul_eq_zero.mp hprod).resolve_right h1t.ne'
    linarith
  have hrs : T.insphere.radius ≠ 0 := by rw [T.insphere_radius, hr_eq]; exact hr.ne'
  exact line_eq_polar_of_mem hrs hHA_ne hMB_ne_MC hMB_mem hMC_mem

/-- **Proposition 4.1**: For $P = I$, the common orthocenter of
$\triangle_A = A H_B H_C$, $\triangle_B = B H_C H_A$, and $\triangle_C = C H_A H_B$ is the Nagel
point $N_a$ of $\triangle A B C$. -/
theorem orthocenterTriangles_common_orthocenter_eq_nagelPoint (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]} :
    (orthocenterTriangleA hA).orthocenter = nagelPoint T ∧
      (orthocenterTriangleB hB).orthocenter = nagelPoint T ∧
      (orthocenterTriangleC hC).orthocenter = nagelPoint T := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, _, heI, heA, heB, heC⟩ :=
    exists_incircle_rational_chart T
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  have heHA := chart_subOrthocenterA ht₂ ht₃ heI heB heC hBIC
  have heHB := chart_subOrthocenterB ht₂ h1t heI heC heA hCIA
  have heHC := chart_subOrthocenterC ht₃ h1t heI heA heB hIAB
  have heNa := chart_nagelPoint hr ht₂ ht₃ h1t heA heB heC
  refine ⟨e.injective (heNa.symm ▸ ?_), e.injective (heNa.symm ▸ ?_), e.injective (heNa.symm ▸ ?_)⟩
  · rw [orthocenterTriangleA_def]
    refine orthocenter_eucl_chart_eq e hA heA heHB heHC ?_ ?_
    · dsimp [mNa, mA, mHB, mHC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
    · dsimp [mNa, mA, mHB, mHC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [orthocenterTriangleB_def]
    refine orthocenter_eucl_chart_eq e hB heB heHC heHA ?_ ?_
    · dsimp [mNa, mB, mHC, mHA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
    · dsimp [mNa, mB, mHC, mHA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [orthocenterTriangleC_def]
    refine orthocenter_eucl_chart_eq e hC heC heHA heHB ?_ ?_
    · dsimp [mNa, mC, mHA, mHB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
    · dsimp [mNa, mC, mHA, mHB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring

private theorem coordCircumcenter_fuhrmann_eq_mOf {r t₂ t₃ : ℝ}
    (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (hf : AffineIndependent ℝ ![mOa r t₂ t₃, mOb r t₂ t₃, mOc r t₂ t₃]) :
    (mkTriangle hf).circumcenter = mOf r t₂ t₃ := by
  refine circumcenter_eucl_eq _ _ ?_ ?_
  · simp only [mkTriangle_points_zero, mkTriangle_points_one, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Real.dist_eq, sq_abs]
    rw [mOb_coord0 hr ht₂ ht₃ h1t, mOb_coord1 hr ht₂ ht₃ h1t]
    dsimp [mOf, mOa]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  · simp only [mkTriangle_points_zero, mkTriangle_points_two, EuclideanSpace.dist_sq_eq,
      Fin.sum_univ_two, Real.dist_eq, sq_abs]
    have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
    rw [mOc_coord0 hr ht₂ ht₃ h1t, mOc_coord1 hr ht₂ ht₃ h1t]
    dsimp [mOf, mOa]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring

private theorem coordOrthocenter_fuhrmann_eq_zero {r t₂ t₃ : ℝ}
    (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (hf : AffineIndependent ℝ ![mOa r t₂ t₃, mOb r t₂ t₃, mOc r t₂ t₃]) :
    (mkTriangle hf).orthocenter = !₂[0, 0] := by
  refine orthocenter_eucl_eq _ _ ?_ ?_
  · rw [eucl_inner_eq']
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    change (0 - mOa r t₂ t₃ 0) * (mOb r t₂ t₃ 0 - mOc r t₂ t₃ 0) +
      (0 - mOa r t₂ t₃ 1) * (mOb r t₂ t₃ 1 - mOc r t₂ t₃ 1) = 0
    rw [mOb_coord0 hr ht₂ ht₃ h1t, mOb_coord1 hr ht₂ ht₃ h1t,
      mOc_coord0 hr ht₂ ht₃ h1t, mOc_coord1 hr ht₂ ht₃ h1t]
    dsimp [mOa]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  · rw [eucl_inner_eq']
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    change (0 - mOb r t₂ t₃ 0) * (mOc r t₂ t₃ 0 - mOa r t₂ t₃ 0) +
      (0 - mOb r t₂ t₃ 1) * (mOc r t₂ t₃ 1 - mOa r t₂ t₃ 1) = 0
    rw [mOb_coord0 hr ht₂ ht₃ h1t, mOb_coord1 hr ht₂ ht₃ h1t,
      mOc_coord0 hr ht₂ ht₃ h1t, mOc_coord1 hr ht₂ ht₃ h1t]
    dsimp [mOa]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

private theorem fuhrmann_chart_setup (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (r t₂ t₃ : ℝ),
      0 < r ∧ 0 < t₂ ∧ t₃ < 0 ∧ 0 < 1 + t₂ * t₃ ∧
      e T.incenter = !₂[0, 0] ∧
      e T.orthocenter = mH r t₂ t₃ ∧
      e T.circumcenter = mO r t₂ t₃ ∧
      e (nagelPoint T) = mNa r t₂ t₃ ∧
      e (fuhrmannSubTriangleA ha).circumcenter = mOa r t₂ t₃ ∧
      e (fuhrmannSubTriangleB hb).circumcenter = mOb r t₂ t₃ ∧
      e (fuhrmannSubTriangleC hc).circumcenter = mOc r t₂ t₃ ∧
      e (fuhrmannCircle ha hb hc hf).center = mOf r t₂ t₃ ∧
      AffineIndependent ℝ ![mOa r t₂ t₃, mOb r t₂ t₃, mOc r t₂ t₃] := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, _, heI, heA, heB, heC⟩ :=
    exists_incircle_rational_chart T
  have heHA := chart_subOrthocenterA ht₂ ht₃ heI heB heC hBIC
  have heHB := chart_subOrthocenterB ht₂ h1t heI heC heA hCIA
  have heHC := chart_subOrthocenterC ht₃ h1t heI heA heB hIAB
  have heNa := chart_nagelPoint hr ht₂ ht₃ h1t heA heB heC
  have hABC' : AffineIndependent ℝ ![mA r t₂ t₃, mB r t₃, mC r t₂] := by
    have hm := T.independent.map' e.toAffineMap e.injective
    convert hm using 1; funext i; fin_cases i <;> simp [heA, heB, heC]
  have htriT : T.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective =
      mkTriangle hABC' := by
    ext i; fin_cases i <;> simp [mkTriangle_def, heA, heB, heC]
  have heH : e T.orthocenter = mH r t₂ t₃ := by
    change e.toAffineIsometry T.orthocenter = mH r t₂ t₃
    rw [← orthocenter_map T e.toAffineIsometry]
    change Affine.Triangle.orthocenter (T.map e.toAffineIsometry.toAffineMap
      e.toAffineIsometry.injective) = mH r t₂ t₃
    rw [htriT]
    refine orthocenter_eucl_eq _ _ ?_ ?_
    · rw [eucl_inner_eq']
      simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
      change (mH r t₂ t₃ 0 - mA r t₂ t₃ 0) * (mB r t₃ 0 - mC r t₂ 0) +
        (mH r t₂ t₃ 1 - mA r t₂ t₃ 1) * (mB r t₃ 1 - mC r t₂ 1) = 0
      dsimp [mH, mA, mB, mC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · rw [eucl_inner_eq']
      simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
      change (mH r t₂ t₃ 0 - mB r t₃ 0) * (mC r t₂ 0 - mA r t₂ t₃ 0) +
        (mH r t₂ t₃ 1 - mB r t₃ 1) * (mC r t₂ 1 - mA r t₂ t₃ 1) = 0
      dsimp [mH, mA, mB, mC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have heO : e T.circumcenter = mO r t₂ t₃ := by
    have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
    have h1t_sq : 1 + t₂ * t₃ * 2 + t₂ ^ 2 * t₃ ^ 2 ≠ 0 := by
      convert pow_ne_zero 2 h1t.ne' using 1; ring
    have hcmap := T.circumcenter_map e.toAffineIsometry
    change e.toAffineIsometry T.circumcenter = mO r t₂ t₃
    rw [← hcmap, htriT]
    refine circumcenter_eucl_eq _ _ ?_ ?_
    · simp only [mkTriangle_points_zero, mkTriangle_points_one, EuclideanSpace.dist_sq_eq,
        Fin.sum_univ_two, Real.dist_eq, sq_abs]
      change (mB r t₃ 0 - mO r t₂ t₃ 0) ^ 2 + (mB r t₃ 1 - mO r t₂ t₃ 1) ^ 2 =
        (mA r t₂ t₃ 0 - mO r t₂ t₃ 0) ^ 2 + (mA r t₂ t₃ 1 - mO r t₂ t₃ 1) ^ 2
      dsimp [mO, mA, mB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t', h1t_sq]; ring
    · simp only [mkTriangle_points_zero, mkTriangle_points_two, EuclideanSpace.dist_sq_eq,
        Fin.sum_univ_two, Real.dist_eq, sq_abs]
      change (mC r t₂ 0 - mO r t₂ t₃ 0) ^ 2 + (mC r t₂ 1 - mO r t₂ t₃ 1) ^ 2 =
        (mA r t₂ t₃ 0 - mO r t₂ t₃ 0) ^ 2 + (mA r t₂ t₃ 1 - mO r t₂ t₃ 1) ^ 2
      dsimp [mO, mA, mC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t', h1t_sq]; ring
  have heOa : e (fuhrmannSubTriangleA ha).circumcenter = mOa r t₂ t₃ := by
    have ha' : AffineIndependent ℝ ![mHA r t₂ t₃, mB r t₃, mC r t₂] := by
      have hm := ha.map' e.toAffineMap e.injective
      convert hm using 1; funext i; fin_cases i <;> simp [heHA, heB, heC]
    have hcmap := (fuhrmannSubTriangleA ha).circumcenter_map e.toAffineIsometry
    have htri : (fuhrmannSubTriangleA ha).map e.toAffineIsometry.toAffineMap
        e.toAffineIsometry.injective = mkTriangle ha' := by
      rw [fuhrmannSubTriangleA_def]; exact map_mkTriangle_eq e ha ha' heHA heB heC
    change e.toAffineIsometry (fuhrmannSubTriangleA ha).circumcenter = mOa r t₂ t₃
    rw [← hcmap, htri]
    refine circumcenter_eucl_eq _ _ ?_ ?_
    · simp only [mkTriangle_points_zero, mkTriangle_points_one, EuclideanSpace.dist_sq_eq,
        Fin.sum_univ_two, Real.dist_eq, sq_abs]
      change (mB r t₃ 0 - mOa r t₂ t₃ 0) ^ 2 + (mB r t₃ 1 - mOa r t₂ t₃ 1) ^ 2 =
        (mHA r t₂ t₃ 0 - mOa r t₂ t₃ 0) ^ 2 + (mHA r t₂ t₃ 1 - mOa r t₂ t₃ 1) ^ 2
      dsimp [mOa, mHA, mB]; field_simp [ht₂.ne, ht₃.ne]; ring
    · simp only [mkTriangle_points_zero, mkTriangle_points_two, EuclideanSpace.dist_sq_eq,
        Fin.sum_univ_two, Real.dist_eq, sq_abs]
      change (mC r t₂ 0 - mOa r t₂ t₃ 0) ^ 2 + (mC r t₂ 1 - mOa r t₂ t₃ 1) ^ 2 =
        (mHA r t₂ t₃ 0 - mOa r t₂ t₃ 0) ^ 2 + (mHA r t₂ t₃ 1 - mOa r t₂ t₃ 1) ^ 2
      dsimp [mOa, mHA, mC]; field_simp [ht₂.ne, ht₃.ne]; ring
  have heOb : e (fuhrmannSubTriangleB hb).circumcenter = mOb r t₂ t₃ := by
    have hb' : AffineIndependent ℝ ![mHB r t₂ t₃, mC r t₂, mA r t₂ t₃] := by
      convert hb.map' e.toAffineMap e.injective using 1
      funext i; fin_cases i <;> simp [heHB, heC, heA]
    change e.toAffineIsometry (fuhrmannSubTriangleB hb).circumcenter = mOb r t₂ t₃
    rw [← (fuhrmannSubTriangleB hb).circumcenter_map e.toAffineIsometry, fuhrmannSubTriangleB_def,
      map_mkTriangle_eq e hb hb' heHB heC heA, circumcenter_eq_coord]
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; rfl
  have heOc : e (fuhrmannSubTriangleC hc).circumcenter = mOc r t₂ t₃ := by
    have hc' : AffineIndependent ℝ ![mHC r t₂ t₃, mB r t₃, mA r t₂ t₃] := by
      convert hc.map' e.toAffineMap e.injective using 1
      funext i; fin_cases i <;> simp [heHC, heB, heA]
    change e.toAffineIsometry (fuhrmannSubTriangleC hc).circumcenter = mOc r t₂ t₃
    rw [← (fuhrmannSubTriangleC hc).circumcenter_map e.toAffineIsometry, fuhrmannSubTriangleC_def,
      map_mkTriangle_eq e hc hc' heHC heB heA, circumcenter_eq_coord]
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; rfl
  have hf' : AffineIndependent ℝ ![mOa r t₂ t₃, mOb r t₂ t₃, mOc r t₂ t₃] := by
    convert hf.map' e.toAffineMap e.injective using 1
    funext i; fin_cases i <;> simp [heOa, heOb, heOc]
  have heOf : e (fuhrmannCircle ha hb hc hf).center = mOf r t₂ t₃ := by
    rw [fuhrmannCircle_def, Affine.Simplex.circumsphere_center]
    change e.toAffineIsometry (fuhrmannTriangle ha hb hc hf).circumcenter = mOf r t₂ t₃
    rw [← (fuhrmannTriangle ha hb hc hf).circumcenter_map e.toAffineIsometry, fuhrmannTriangle_def,
      map_mkTriangle_eq e hf hf' heOa heOb heOc]
    exact coordCircumcenter_fuhrmann_eq_mOf hr ht₂ ht₃ h1t hf'
  exact ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, heI, heH, heO, heNa, heOa, heOb, heOc, heOf, hf'⟩

/-- **Proposition 4.3**: The center $O_f$ of the Fuhrmann circle
$\Omega_f$ is the reflection of the incenter $I$ in the nine-point center $N$ of
$\triangle A B C$. -/
theorem fuhrmannCircle_center_eq_pointReflection (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    (fuhrmannCircle ha hb hc hf).center =
      Equiv.pointReflection T.ninePointCircle.center T.incenter := by
  obtain ⟨e, r, t₂, t₃, _, ht₂, ht₃, h1t, heI, heH, heO, _, _, _, _, heOf, _⟩ :=
    fuhrmann_chart_setup T (ha := ha) (hb := hb) (hc := hc) (hf := hf)
  apply e.injective
  have heN : e T.ninePointCircle.center = midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃) := by
    have hnmap := congrArg Sphere.center (T.ninePointCircle_map e.toAffineIsometry)
    dsimp only at hnmap
    let T' : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
      T.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective
    have heO' : T'.circumcenter = mO r t₂ t₃ :=
      (T.circumcenter_map e.toAffineIsometry).trans heO
    have heH' : T'.orthocenter = mH r t₂ t₃ :=
      (orthocenter_map T e.toAffineIsometry).trans heH
    change e.toAffineIsometry T.ninePointCircle.center = midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃)
    rw [← hnmap, ninePointCircle_center_eq_midpoint T', heO', heH']
  rw [heOf, Equiv.pointReflection_apply, e.map_vadd, e.map_vsub, heN, heI]
  ext i; fin_cases i
  · change mOf r t₂ t₃ 0 =
      (midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃) 0 - 0) + midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃) 0
    rw [eucl_midpoint_apply0]; dsimp [mOf, mO, mH]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  · change mOf r t₂ t₃ 1 =
      (midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃) 1 - 0) + midpoint ℝ (mO r t₂ t₃) (mH r t₂ t₃) 1
    rw [eucl_midpoint_apply1]; dsimp [mOf, mO, mH]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

/-- **Proposition 4.2**: The orthocenter $H$ of $\triangle A B C$
lies on the Fuhrmann circle $\Omega_f$. -/
theorem orthocenter_mem_fuhrmannCircle (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    T.orthocenter ∈ fuhrmannCircle ha hb hc hf := by
  obtain ⟨e, r, t₂, t₃, _, ht₂, ht₃, h1t, _, heH, _, _, heOa, _, _, heOf, _⟩ :=
    fuhrmann_chart_setup T (ha := ha) (hb := hb) (hc := hc) (hf := hf)
  rw [mem_sphere, fuhrmannCircle_def, Affine.Simplex.circumsphere_radius,
    ← Affine.Simplex.dist_circumcenter_eq_circumradius' (fuhrmannTriangle ha hb hc hf) 0,
    ← Affine.Simplex.circumsphere_center, ← fuhrmannCircle_def,
    ← e.dist_map T.orthocenter,
    ← e.dist_map (fuhrmannCircle ha hb hc hf).center ((fuhrmannTriangle ha hb hc hf).points 0),
    heH, heOf]
  have hp0 : e ((fuhrmannTriangle ha hb hc hf).points 0) = mOa r t₂ t₃ := by
    rw [fuhrmannTriangle_def, mkTriangle_points_zero]; exact heOa
  rw [hp0, ← sq_eq_sq₀ dist_nonneg dist_nonneg, EuclideanSpace.dist_sq_eq,
    EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    Real.dist_eq, sq_abs, Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  change (mH r t₂ t₃ 0 - mOf r t₂ t₃ 0) ^ 2 + (mH r t₂ t₃ 1 - mOf r t₂ t₃ 1) ^ 2 =
    (mOf r t₂ t₃ 0 - mOa r t₂ t₃ 0) ^ 2 + (mOf r t₂ t₃ 1 - mOa r t₂ t₃ 1) ^ 2
  dsimp [mH, mOf, mOa]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

/-- **Proposition 4.4**: The Nagel point $N_a$ is the antipode of the
orthocenter $H$ in the Fuhrmann circle $\Omega_f$. -/
theorem nagelPoint_isAntipode_orthocenter_fuhrmannCircle (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    (fuhrmannCircle ha hb hc hf).IsDiameter (nagelPoint T) T.orthocenter := by
  rw [Sphere.isDiameter_iff_right_mem_and_midpoint_eq_center]
  refine ⟨orthocenter_mem_fuhrmannCircle T, ?_⟩
  obtain ⟨e, r, t₂, t₃, _, ht₂, ht₃, h1t, _, heH, _, heNa, _, _, _, heOf, _⟩ :=
    fuhrmann_chart_setup T (ha := ha) (hb := hb) (hc := hc) (hf := hf)
  apply e.injective
  have heMid : e (midpoint ℝ (nagelPoint T) T.orthocenter) =
      midpoint ℝ (mNa r t₂ t₃) (mH r t₂ t₃) := by
    change e.toAffineEquiv (midpoint ℝ (nagelPoint T) T.orthocenter) =
      midpoint ℝ (mNa r t₂ t₃) (mH r t₂ t₃)
    rw [e.toAffineEquiv.map_midpoint]; exact congrArg₂ (midpoint ℝ) heNa heH
  rw [heMid, heOf]
  ext i; fin_cases i
  · change midpoint ℝ (mNa r t₂ t₃) (mH r t₂ t₃) 0 = mOf r t₂ t₃ 0
    rw [eucl_midpoint_apply0]; dsimp [mNa, mH, mOf]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  · change midpoint ℝ (mNa r t₂ t₃) (mH r t₂ t₃) 1 = mOf r t₂ t₃ 1
    rw [eucl_midpoint_apply1]; dsimp [mNa, mH, mOf]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

/-- **Theorem 4.1 (Stevanović)**: The orthocenter of the Fuhrmann triangle $\triangle_f$ is the
incenter $I$ of $\triangle A B C$. -/
theorem fuhrmannTriangle_orthocenter_eq_incenter (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    (fuhrmannTriangle ha hb hc hf).orthocenter = T.incenter := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, heI, _, _, _, heOa, heOb, heOc, _, hf'⟩ :=
    fuhrmann_chart_setup T (ha := ha) (hb := hb) (hc := hc) (hf := hf)
  have htri : (fuhrmannTriangle ha hb hc hf).map e.toAffineIsometry.toAffineMap
      e.toAffineIsometry.injective = mkTriangle hf' := by
    rw [fuhrmannTriangle_def]; exact map_mkTriangle_eq e hf hf' heOa heOb heOc
  have horth_map : e.toAffineIsometry (fuhrmannTriangle ha hb hc hf).orthocenter =
      (mkTriangle hf').orthocenter :=
    (orthocenter_map (fuhrmannTriangle ha hb hc hf) e.toAffineIsometry).symm.trans
      (congrArg Affine.Triangle.orthocenter htri)
  apply e.injective
  change e.toAffineIsometry (fuhrmannTriangle ha hb hc hf).orthocenter = e T.incenter
  rw [horth_map, heI]
  exact coordOrthocenter_fuhrmann_eq_zero hr ht₂ ht₃ h1t hf'

/-- **Proposition 4.5**: The Euler reflection point of the Fuhrmann triangle $\triangle_f$ is the
orthocenter $H$ of $\triangle A B C$. -/
theorem fuhrmannTriangle_eulerReflectionPoint_eq_orthocenter (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]} :
    eulerReflectionPoint (fuhrmannTriangle ha hb hc hf) = T.orthocenter := by
  obtain ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, _, heH, _, _, heOa, heOb, heOc, _, hf'⟩ :=
    fuhrmann_chart_setup T (ha := ha) (hb := hb) (hc := hc) (hf := hf)
  apply e.injective
  let Tf := fuhrmannTriangle ha hb hc hf
  have hp0 : e (Tf.points 0) = mOa r t₂ t₃ := by
    dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_zero]; exact heOa
  have hp1 : e (Tf.points 1) = mOb r t₂ t₃ := by
    dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_one]; exact heOb
  have hp2 : e (Tf.points 2) = mOc r t₂ t₃ := by
    dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_two]; exact heOc
  set a2 := dist (Tf.points 1) (Tf.points 2) ^ 2
  set b2 := dist (Tf.points 2) (Tf.points 0) ^ 2
  set c2 := dist (Tf.points 0) (Tf.points 1) ^ 2
  set u := a2 * (c2 - a2) * (a2 - b2) with hu
  set v := b2 * (a2 - b2) * (b2 - c2) with hv
  set w := c2 * (b2 - c2) * (c2 - a2) with hw
  have ha2_eq : a2 = (mOb r t₂ t₃ 0 - mOc r t₂ t₃ 0) ^ 2 +
      (mOb r t₂ t₃ 1 - mOc r t₂ t₃ 1) ^ 2 := by
    dsimp [a2]; rw [← e.dist_map, hp1, hp2, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  have hb2_eq : b2 = (mOc r t₂ t₃ 0 - mOa r t₂ t₃ 0) ^ 2 +
      (mOc r t₂ t₃ 1 - mOa r t₂ t₃ 1) ^ 2 := by
    dsimp [b2]; rw [← e.dist_map, hp2, hp0, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  have hc2_eq : c2 = (mOa r t₂ t₃ 0 - mOb r t₂ t₃ 0) ^ 2 +
      (mOa r t₂ t₃ 1 - mOb r t₂ t₃ 1) ^ 2 := by
    dsimp [c2]; rw [← e.dist_map, hp0, hp1, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two,
      Real.dist_eq, sq_abs, Real.dist_eq, sq_abs]
  have ha2_m : dist (mOb r t₂ t₃) (mOc r t₂ t₃) ^ 2 = a2 := by
    rw [ha2_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq,
      sq_abs]
  have hb2_m : dist (mOc r t₂ t₃) (mOa r t₂ t₃) ^ 2 = b2 := by
    rw [hb2_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq,
      sq_abs]
  have hc2_m : dist (mOa r t₂ t₃) (mOb r t₂ t₃) ^ 2 = c2 := by
    rw [hc2_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs, Real.dist_eq,
      sq_abs]
  have hne_sides : dist (mOb r t₂ t₃) (mOc r t₂ t₃) ^ 2 ≠ dist (mOc r t₂ t₃) (mOa r t₂ t₃) ^ 2 ∨
      dist (mOc r t₂ t₃) (mOa r t₂ t₃) ^ 2 ≠ dist (mOa r t₂ t₃) (mOb r t₂ t₃) ^ 2 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨hab, hbc⟩
    have hOf_c : (mkTriangle hf').circumcenter = mOf r t₂ t₃ :=
      coordCircumcenter_fuhrmann_eq_mOf hr ht₂ ht₃ h1t hf'
    have hI_o : (mkTriangle hf').orthocenter = !₂[0, 0] :=
      coordOrthocenter_fuhrmann_eq_zero hr ht₂ ht₃ h1t hf'
    have hcent : Finset.centroid ℝ Finset.univ (mkTriangle hf').points =
        (mkTriangle hf').circumcenter :=
      equilateral_centroid_eq_circumcenter (mkTriangle hf')
        (by simpa [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using hab)
        (by simpa [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] using hbc)
    have horth_eq := (mkTriangle hf').orthocenter_eq_smul_vsub_vadd_circumcenter
    rw [hcent, vsub_self, smul_zero, zero_vadd, hOf_c, hI_o] at horth_eq
    exact mOf_ne_origin hr ht₂ ht₃ h1t hf' horth_eq.symm
  have hsum : u + v + w ≠ 0 := by
    have hs := eulerReflection_weight_sum_ne_zero_of_not_equilateral hf' hne_sides
    dsimp only at hs; rwa [ha2_m, hb2_m, hc2_m] at hs
  rw [eulerReflectionPoint_def]
  change e.toAffineMap (baryPoint (Tf.points 0) (Tf.points 1) (Tf.points 2) u v w) = e T.orthocenter
  rw [map_baryPoint e.toAffineMap (Tf.points 0) (Tf.points 1) (Tf.points 2) hsum]
  change baryPoint (e (Tf.points 0)) (e (Tf.points 1)) (e (Tf.points 2)) u v w = e T.orthocenter
  rw [hp0, hp1, hp2, heH, ← vsub_eq_zero_iff_eq,
    baryPoint_vsub_right (mOa r t₂ t₃) (mOb r t₂ t₃) (mOc r t₂ t₃) (mH r t₂ t₃) hsum]
  clear_value Tf a2 b2 c2 u v w
  have hob0 := mOb_coord0 hr ht₂ ht₃ h1t
  have hob1 := mOb_coord1 hr ht₂ ht₃ h1t
  have hoc0 := mOc_coord0 hr ht₂ ht₃ h1t
  have hoc1 := mOc_coord1 hr ht₂ ht₃ h1t
  ext i; fin_cases i
  · suffices h0 : u * (mOa r t₂ t₃ 0 - mH r t₂ t₃ 0) +
        v * (mOb r t₂ t₃ 0 - mH r t₂ t₃ 0) + w * (mOc r t₂ t₃ 0 - mH r t₂ t₃ 0) = 0 by
      change (u + v + w)⁻¹ * u * (mOa r t₂ t₃ 0 - mH r t₂ t₃ 0) +
        (u + v + w)⁻¹ * v * (mOb r t₂ t₃ 0 - mH r t₂ t₃ 0) +
        (u + v + w)⁻¹ * w * (mOc r t₂ t₃ 0 - mH r t₂ t₃ 0) = 0
      linear_combination (u + v + w)⁻¹ * h0
    rw [hu, hv, hw, ha2_eq, hb2_eq, hc2_eq, hob0, hob1, hoc0, hoc1]
    dsimp [mOa, mH]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  · suffices h1 : u * (mOa r t₂ t₃ 1 - mH r t₂ t₃ 1) +
        v * (mOb r t₂ t₃ 1 - mH r t₂ t₃ 1) + w * (mOc r t₂ t₃ 1 - mH r t₂ t₃ 1) = 0 by
      change (u + v + w)⁻¹ * u * (mOa r t₂ t₃ 1 - mH r t₂ t₃ 1) +
        (u + v + w)⁻¹ * v * (mOb r t₂ t₃ 1 - mH r t₂ t₃ 1) +
        (u + v + w)⁻¹ * w * (mOc r t₂ t₃ 1 - mH r t₂ t₃ 1) = 0
      linear_combination (u + v + w)⁻¹ * h1
    rw [hu, hv, hw, ha2_eq, hb2_eq, hc2_eq, hob0, hob1, hoc0, hoc1]
    dsimp [mOa, mH]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

end FuhrmannResults

end Papers.arxiv_2312_02024
