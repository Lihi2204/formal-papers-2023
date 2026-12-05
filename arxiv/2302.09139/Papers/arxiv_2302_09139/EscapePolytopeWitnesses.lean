module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09139.EscapeWitnesses

/-!
# 3D Cube and 2D Triangle Counterexample and Non-Vacuity Witnesses

Explicit 3D unit-cube and 2D triangle witnesses for Section 1 of Marc Stromberg, *A Class of
Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`, lines 321–381):

- Non-vacuity and sharpness witness for `visitCount_le_recursive_bound` on
  the 3D unit cube $[0, 1]^3$.
- 2-step `IsAlgTrace` counterexample on a 2D triangle showing that Algorithm 1.1 does not preserve
  $p$-visibility even from a $p$-visible starting vertex (`line 353`).

## Main declarations

- `unitCube3Matrix`, `unitCube3Rhs`, `unitCube3_recursive_bound_witness`.
- `tri2Matrix`, `tri2Rhs`, `exists_isAlgTrace_terminates_not_isNearestPoint`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- `\label{al:qm1p1}` and lines 353–356: `exists_isAlgTrace_terminates_not_isNearestPoint`.
- `\label{eq:qm1p7}` (lines 370–381): `unitCube3_recursive_bound_witness`.
-/

public section

open Convex Matrix Set

namespace Papers.arxiv_2302_09139

section PolytopeWitnesses

/-- Constraint matrix for the unit cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube3Matrix : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.1 / 2 = j.1 then if i.1 % 2 = 0 then 1 else -1 else 0

/-- Right-hand side vector for the unit cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube3Rhs : Fin 6 → ℝ := fun i ↦ if i.1 % 2 = 0 then 1 else 0

private lemma unitCube3_mulVec (v : Fin 3 → ℝ) (i : Fin 6) :
    (unitCube3Matrix *ᵥ v) i =
      if i.1 % 2 = 0 then v ⟨i.1 / 2, by omega⟩ else -v ⟨i.1 / 2, by omega⟩ := by
  fin_cases i <;> simp [unitCube3Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma mem_unitCube3_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ polyhedronOfMatrix unitCube3Matrix unitCube3Rhs ↔
      x 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 1 ≤ 1 ∧ 0 ≤ x 1 ∧ x 2 ≤ 1 ∧ 0 ≤ x 2 := by
  rw [mem_polyhedronOfMatrix_iff]
  refine ⟨fun h ↦ ⟨by simpa [unitCube3_mulVec, unitCube3Rhs] using h 0,
    by simpa [unitCube3_mulVec, unitCube3Rhs] using h 1,
    by simpa [unitCube3_mulVec, unitCube3Rhs] using h 2,
    by simpa [unitCube3_mulVec, unitCube3Rhs] using h 3,
    by simpa [unitCube3_mulVec, unitCube3Rhs] using h 4,
    by simpa [unitCube3_mulVec, unitCube3Rhs] using h 5⟩,
  fun ⟨_, _, _, _, _, _⟩ i ↦ by fin_cases i <;> simp [unitCube3_mulVec, unitCube3Rhs] <;> linarith⟩

/-- Non-vacuity and sharpness witness for `visitCount_le_recursive_bound` on $[0, 1]^3$: edge
$F \in \Gamma_2$ lies properly inside facet $G_1 \in \Gamma_1$ (exhibiting `superfaces.Nonempty`)
and attains `visitCount seq F = 2`. -/
theorem unitCube3_recursive_bound_witness :
    let P := polyhedronOfMatrix unitCube3Matrix unitCube3Rhs
    let ℰ := efficientC1EScheme unitCube3Matrix unitCube3Rhs
    let F := P ∩ affineRowLocus unitCube3Matrix unitCube3Rhs {1, 3}
    let G₁ := P ∩ affineRowLocus unitCube3Matrix unitCube3Rhs {1}
    let superfaces := properSuperfacesAbove P 2 F
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, -1, 1 / 2]
    let seq : List (EuclideanSpace ℝ (Fin 3)) :=
      [WithLp.toLp 2 ![0, 0, 1 / 4], WithLp.toLp 2 ![0, 0, 1 / 2]]
    IsFaceConsistentScheme unitCube3Matrix unitCube3Rhs ℰ ∧
      F ∈ codimFaces P 2 ∧ G₁ ∈ codimFaces P 1 ∧ F ⊂ G₁ ∧ superfaces.Nonempty ∧
      IsAlgTrace unitCube3Matrix unitCube3Rhs ℰ p seq ∧ visitCount seq F = 2 := by
  intro P ℰ F G₁ superfaces p seq
  have hP := isConvexPolyhedron_polyhedronOfMatrix unitCube3Matrix unitCube3Rhs
  let e₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1 / 4]
  let e₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1 / 2]
  have he₀ : e₀ ∈ P := (mem_unitCube3_iff e₀).mpr (by dsimp [e₀]; norm_num)
  have he₁ : e₁ ∈ P := (mem_unitCube3_iff e₁).mpr (by dsimp [e₁]; norm_num)
  have ha₀ : pointActiveRows unitCube3Matrix unitCube3Rhs e₀ = {1, 3} :=
    pointActiveRows_eq_of_iff fun i ↦ by fin_cases i <;> simp [unitCube3_mulVec, unitCube3Rhs, e₀]
  have ha₁ : pointActiveRows unitCube3Matrix unitCube3Rhs e₁ = {1, 3} :=
    pointActiveRows_eq_of_iff fun i ↦ by fin_cases i <;> simp [unitCube3_mulVec, unitCube3Rhs, e₁]
  have he₀F : e₀ ∈ F :=
    ⟨he₀, mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₀ ▸ hi)⟩
  have he₁F : e₁ ∈ F :=
    ⟨he₁, mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₁ ▸ hi)⟩
  have hFface : IsFace P F := isFace_inter_affineRowLocus _ _ _
  have hG₁face : IsFace P G₁ := isFace_inter_affineRowLocus _ _ _
  have hFG₁ : F ⊂ G₁ := ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
    ⟨hx.1, mem_affineRowLocus_iff.mpr fun i hi ↦ (mem_affineRowLocus_iff.mp hx.2) i
      (by rw [Finset.mem_singleton.mp hi]; exact Finset.mem_insert_self _ _)⟩,
    fun hEq ↦ by
    let x010 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 0]
    have hx : x010 ∈ G₁ := ⟨(mem_unitCube3_iff x010).mpr (by dsimp [x010]; norm_num),
      mem_affineRowLocus_iff.mpr fun i hi ↦ by
        rw [Finset.mem_singleton.mp hi]; simp [unitCube3_mulVec, unitCube3Rhs, x010]⟩
    have h3 := (mem_affineRowLocus_iff.mp (hEq ▸ hx).2) 3 (by simp)
    simp [unitCube3_mulVec, unitCube3Rhs, x010] at h3⟩
  have hG₁neP : G₁ ≠ P := fun hEq ↦ by
    have hx : WithLp.toLp 2 ![1, 0, 0] ∈ G₁ := by
      rw [hEq]; exact (mem_unitCube3_iff _).mpr (by norm_num)
    have h1 := (mem_affineRowLocus_iff.mp hx.2) 1 (by simp)
    simp [unitCube3_mulVec, unitCube3Rhs] at h1
  have hdimP : affineDim P = 3 := affineDim_eq_of_basis_mem
    ((mem_unitCube3_iff 0).mpr (by norm_num))
    ![WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]]
    (fun j ↦ (mem_unitCube3_iff _).mpr (by fin_cases j <;> simp))
    fun w ↦ ⟨w, by ext i; fin_cases i <;> simp [Fin.sum_univ_three]⟩
  have hdim_F_ge : 1 ≤ affineDim F := one_le_affineDim_of_ne he₀F he₁F fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) h; norm_num [e₀, e₁] at this
  have hdim_F_lt : affineDim F < affineDim G₁ :=
    (hP.of_isFace hG₁face).affineDim_lt_of_isFace_ne
      (isFace_iff.mpr ((isFace_iff.mp hFface).mono (isFace_iff.mp hG₁face).subset hFG₁.subset))
      ⟨e₀, he₀F⟩ hFG₁.ne
  have hdim_G₁_lt : affineDim G₁ < affineDim P :=
    hP.affineDim_lt_of_isFace_ne hG₁face ⟨e₀, hFG₁.subset he₀F⟩ hG₁neP
  have hFcodim : F ∈ codimFaces P 2 := mem_codimFaces_iff.mpr
    ⟨⟨hFface, ⟨e₀, he₀F⟩, fun hEq ↦ hG₁neP (Subset.antisymm (isFace_iff.mp hG₁face).subset
      (hEq ▸ hFG₁.subset))⟩, by rw [faceCodim_def]; omega⟩
  have hG₁codim : G₁ ∈ codimFaces P 1 := mem_codimFaces_iff.mpr
    ⟨⟨hG₁face, ⟨e₀, hFG₁.subset he₀F⟩, hG₁neP⟩, by rw [faceCodim_def]; omega⟩
  have hesc₀ : escStep unitCube3Matrix unitCube3Rhs
      (pointActiveRows unitCube3Matrix unitCube3Rhs e₀) e₀ p = e₁ :=
    ha₀ ▸ escStep_eq_of_orth he₀ he₀F.2 he₁ he₁F.2 fun y hy ↦ by
      have hy0 : y 0 = 0 := by
        simpa [unitCube3_mulVec, unitCube3Rhs] using (mem_affineRowLocus_iff.mp hy) 1 (by simp)
      have hy1 : y 1 = 0 := by
        simpa [unitCube3_mulVec, unitCube3Rhs] using (mem_affineRowLocus_iff.mp hy) 3 (by simp)
      simp [Fin.sum_univ_three, hy0, hy1, p, e₁]
  have hvis₀ : IsVisibleFrom P p e₀ := isVisibleFrom_of_row_lt 1
    (by simp [unitCube3_mulVec, unitCube3Rhs, e₀])
    (by simp [unitCube3_mulVec, unitCube3Rhs, p])
  have halg₀ := algStep_eq_some_of_esc_ne ℰ hesc₀ fun hEq ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hEq; norm_num [e₀, e₁] at this
  have hG₁_sup : G₁ ∈ superfaces :=
    (mem_properSuperfacesAbove_iff hP).mpr ⟨hG₁face, ⟨1, by omega, hG₁codim⟩, hFG₁⟩
  exact ⟨isFaceConsistentScheme_efficientC1EScheme _ _, hFcodim, hG₁codim, hFG₁, ⟨G₁, hG₁_sup⟩,
    isAlgTrace_pair he₀ hvis₀ halg₀, visitCount_pair_eq_two he₀ he₁ ha₀ ha₁⟩

/-- Constraint matrix for the 2D triangle $\{ (x, y) \in \mathbb{R}^2 \mid y \le 0,\,
-x - y \le 0,\, x \le 2 \}$. -/
def tri2Matrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => -1 | 2, 0 => 1 | _, _ => 0

/-- Right-hand side vector for the 2D triangle $\{ y \le 0,\, -x - y \le 0,\, x \le 2 \}$. -/
def tri2Rhs : Fin 3 → ℝ := ![0, 0, 2]

private lemma tri2_mulVec (v : Fin 2 → ℝ) (i : Fin 3) :
    (tri2Matrix *ᵥ v) i = match i.1 with | 0 => v 1 | 1 => -v 0 - v 1 | _ => v 0 := by
  fin_cases i <;> simp [tri2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

private lemma mem_tri2_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ polyhedronOfMatrix tri2Matrix tri2Rhs ↔ x 1 ≤ 0 ∧ -x 0 - x 1 ≤ 0 ∧ x 0 ≤ 2 := by
  rw [mem_polyhedronOfMatrix_iff]
  exact ⟨fun h ↦ ⟨by simpa [tri2_mulVec, tri2Rhs] using h 0,
    by simpa [tri2_mulVec, tri2Rhs] using h 1, by simpa [tri2_mulVec, tri2Rhs] using h 2⟩,
  fun ⟨_, _, _⟩ i ↦ by fin_cases i <;> simp [tri2_mulVec, tri2Rhs] <;> linarith⟩

/-- **2-step `IsAlgTrace` counterexample to line 353**: starting from the $p$-visible vertex
$e_0 = (0, 0)$ of the 2D triangle `tri2Matrix` / `tri2Rhs` with $p = (2, 1) \notin \mathcal{P}$
and a face-consistent C1E scheme $\mathcal{E}$, Algorithm 1.1 ascends to the non-$p$-visible
facet point $e_1 = (1/2, -1/2)$ and terminates (`algStep ... e₁ = none`), even though $e_1$ is
not the nearest point of $\mathcal{P}$ to $p$. -/
theorem exists_isAlgTrace_terminates_not_isNearestPoint :
    let P := polyhedronOfMatrix tri2Matrix tri2Rhs
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -1 / 2]
    ∃ ℰ : Set (EuclideanSpace ℝ (Fin 2)) → List (Finset (Fin 3)),
      IsFaceConsistentScheme tri2Matrix tri2Rhs ℰ ∧ p ∉ P ∧ IsVisibleFrom P p e₀ ∧
      IsAlgTrace tri2Matrix tri2Rhs ℰ p [e₀, e₁] ∧
      algStep tri2Matrix tri2Rhs ℰ p e₁ = none ∧
      ¬ IsVisibleFrom P p e₁ ∧ ¬ IsNearestPoint P p e₁ := by
  classical
  intro P p e₀ e₁
  let ℰ : Set (EuclideanSpace ℝ (Fin 2)) → List (Finset (Fin 3)) := fun K ↦
    if K = minimalFace P e₀ then [{1}, {0}] else efficientC1EScheme tri2Matrix tri2Rhs K
  have hP := isConvexPolyhedron_polyhedronOfMatrix tri2Matrix tri2Rhs
  have hp : p ∉ P := fun h ↦ by have h1 := ((mem_tri2_iff p).mp h).1; norm_num [p] at h1
  have he₀ : e₀ ∈ P := (mem_tri2_iff e₀).mpr (by dsimp [e₀]; norm_num)
  have he₁ : e₁ ∈ P := (mem_tri2_iff e₁).mpr (by dsimp [e₁]; norm_num)
  have ha₀ : pointActiveRows tri2Matrix tri2Rhs e₀ = {0, 1} :=
    pointActiveRows_eq_of_iff fun i ↦ by
      fin_cases i <;> simp [tri2_mulVec, tri2Rhs, e₀]
  have ha₁ : pointActiveRows tri2Matrix tri2Rhs e₁ = {1} :=
    pointActiveRows_eq_of_iff fun i ↦ by
      fin_cases i <;> simp [tri2_mulVec, tri2Rhs, e₁] <;> norm_num
  have hlocus01 : affineRowLocus tri2Matrix tri2Rhs {0, 1} = {e₀} := by
    ext x; simp only [mem_affineRowLocus_iff, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_singleton_iff]
    refine ⟨fun hx ↦ ?_,
      fun h _ hi ↦ by rw [h]; exact mem_pointActiveRows_iff.mp (ha₀ ▸ by simp [hi])⟩
    have hx1 : x 1 = 0 := by simpa [tri2_mulVec, tri2Rhs] using hx 0 (Or.inl rfl)
    have hx01 : -x 0 - x 1 = 0 := by simpa [tri2_mulVec, tri2Rhs] using hx 1 (Or.inr rfl)
    ext i; fin_cases i <;> simp [e₀] <;> linarith
  have hK₀_eq : minimalFace P e₀ = {e₀} := Subset.antisymm
    (by rw [minimalFace_polyhedronOfMatrix_eq _ _ he₀, ha₀, hlocus01]; exact Set.inter_subset_right)
    (Set.singleton_subset_iff.mpr (mem_minimalFace P e₀))
  have hℰ_eff := isFaceConsistentScheme_efficientC1EScheme tri2Matrix tri2Rhs
  have hℰ_fc : IsFaceConsistentScheme tri2Matrix tri2Rhs ℰ := by
    rw [isFaceConsistentScheme_iff, isC1EScheme_iff]
    refine ⟨fun K hK ↦ ?_, fun K hK I hI ↦ ?_⟩
    · by_cases hKm : K = minimalFace P e₀
      · subst hKm
        have hSK₀ : maximalRowSystem tri2Matrix tri2Rhs (minimalFace P e₀) = {0, 1} :=
          (claim_minimalFace_activeSystem _ _ he₀).1.trans ha₀
        refine ⟨fun I hI ↦ ?_, fun F hF hFP ↦ ?_⟩
        · simp only [ℰ, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hI
          rw [hSK₀]; rcases hI with rfl | rfl <;> simp
        · obtain ⟨hFface, hKF, hcodim⟩ := mem_codimSuperfaces_iff.mp hF
          let S := maximalRowSystem tri2Matrix tri2Rhs F
          have hFrep := representsFace_maximalRowSystem hFface
          have hS_sub : S ⊆ {0, 1} := hSK₀ ▸ maximalRowSystem_anti hKF
          have hS_cases : S = {1} ∨ S = {0} := by
            by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S
            · exfalso
              have h01 := Finset.Subset.antisymm hS_sub (by simp [Finset.insert_subset_iff, h0, h1])
              have hFsub : F ⊆ minimalFace P e₀ := fun x hx ↦ by
                have hax : x ∈ affineRowLocus tri2Matrix tri2Rhs {0, 1} := by
                  rw [← h01]
                  rw [← representsFace_iff.mp hFrep]; exact subset_affineSpan ℝ F hx
                rw [hlocus01, Set.mem_singleton_iff] at hax; exact hax ▸ mem_minimalFace P e₀
              rw [faceCodim_def, Subset.antisymm hFsub hKF, Nat.sub_self] at hcodim; omega
            · right; ext i; fin_cases i <;>
                simp [h0, h1, show (2 : Fin 3) ∉ S from fun h ↦ by simpa using hS_sub h]
            · left; ext i; fin_cases i <;>
                simp [h0, h1, show (2 : Fin 3) ∉ S from fun h ↦ by simpa using hS_sub h]
            · exfalso; apply hFP
              have hEmp : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
                rcases Finset.mem_insert.mp (hS_sub hi) with rfl | hi'
                · exact h0 hi
                · exact h1 (Finset.mem_singleton.mp hi' ▸ hi)
              rw [← hP.inter_affineSpan_eq_of_isFace hFface.isFace hFface.nonempty]
              refine Set.inter_eq_self_of_subset_left fun x _ ↦ ?_
              change x ∈ (affineSpan ℝ F : Set _)
              rw [representsFace_iff.mp hFrep]; dsimp only [S] at hEmp; rw [hEmp]; simp
          refine ⟨S, ?_, hFrep⟩
          simp only [ℰ, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]; exact hS_cases
      · have hK_eff := (isC1EScheme_iff.mp hℰ_eff.1) K hK
        simpa [ℰ, hKm] using hK_eff
    · by_cases hKm : K = minimalFace P e₀
      · simp only [ℰ, hKm, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hI
        let m₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
        let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
        have hm₁ : m₁ ∈ P := (mem_tri2_iff m₁).mpr (by dsimp [m₁]; norm_num)
        have hm₀ : m₀ ∈ P := (mem_tri2_iff m₀).mpr (by dsimp [m₀]; norm_num)
        have ham₁ : pointActiveRows tri2Matrix tri2Rhs m₁ = {1} :=
          pointActiveRows_eq_of_iff fun i ↦ by
            fin_cases i <;> simp [tri2_mulVec, tri2Rhs, m₁]
        have ham₀ : pointActiveRows tri2Matrix tri2Rhs m₀ = {0} :=
          pointActiveRows_eq_of_iff fun i ↦ by
            fin_cases i <;> simp [tri2_mulVec, tri2Rhs, m₀]
        have hmin_prop (m x : EuclideanSpace ℝ (Fin 2)) (i₀ : Fin 3) (hm : m ∈ P)
            (ha : pointActiveRows tri2Matrix tri2Rhs m = {i₀}) (hxP : x ∈ P)
            (hx : (tri2Matrix *ᵥ WithLp.ofLp x) i₀ ≠ tri2Rhs i₀) :
            ∃ G, IsProperNonemptyFace P G ∧ RepresentsFace tri2Matrix tri2Rhs G {i₀} :=
          ⟨minimalFace P m, ⟨hP.isFace_minimalFace hm, minimalFace_nonempty P m, fun hEq ↦ by
            have hmem : x ∈ minimalFace P m := by rw [hEq]; exact hxP
            rw [minimalFace_polyhedronOfMatrix_eq _ _ hm, ha] at hmem
            exact hx ((mem_affineRowLocus_iff.mp hmem.2) i₀ (Finset.mem_singleton_self i₀))⟩,
            ha ▸ (claim_minimalFace_activeSystem tri2Matrix tri2Rhs hm).2.1⟩
        rcases hI with rfl | rfl
        · exact hmin_prop m₁ m₀ 1 hm₁ ham₁ hm₀ (by simp [tri2_mulVec, tri2Rhs, m₀])
        · exact hmin_prop m₀ m₁ 0 hm₀ ham₀ hm₁ (by simp [tri2_mulVec, tri2Rhs, m₁])
      · exact hℰ_eff.2 K hK I (by simpa [ℰ, hKm] using hI)
  have hesc0 : escStep tri2Matrix tri2Rhs (pointActiveRows tri2Matrix tri2Rhs e₀) e₀ p = e₀ := by
    rw [ha₀]
    exact escStep_eq_of_orth he₀ (by rw [hlocus01]; exact Set.mem_singleton e₀)
      he₀ (by rw [hlocus01]; exact Set.mem_singleton e₀) fun y hy ↦ by
      rw [hlocus01, Set.mem_singleton_iff] at hy; simp [hy]
  have horth1 : ∀ y ∈ affineRowLocus tri2Matrix tri2Rhs {1},
      ∑ j : Fin 2, (p j - e₁ j) * (y j - e₁ j) = 0 := fun y hy ↦ by
    have hy1 : y 1 = -y 0 := by
      have h' : -y 0 - y 1 = 0 := by
        simpa [tri2_mulVec, tri2Rhs] using (mem_affineRowLocus_iff.mp hy) 1 (by simp)
      linarith
    simp [Fin.sum_univ_two, p, e₁, hy1]; ring
  have hesc_01 : escStep tri2Matrix tri2Rhs {1} e₀ p = e₁ :=
    escStep_eq_of_orth he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₀ ▸ by simp_all))
      he₁ (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₁ ▸ hi)) horth1
  have hesc1 : escStep tri2Matrix tri2Rhs (pointActiveRows tri2Matrix tri2Rhs e₁) e₁ p = e₁ :=
    ha₁ ▸ escStep_eq_of_orth he₁
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₁ ▸ hi))
      he₁ (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₁ ▸ hi)) horth1
  have hrk0 : 1 < (subMatrix tri2Matrix (pointActiveRows tri2Matrix tri2Rhs e₀)).rank := by
    have hdim0 : affineDim (minimalFace P e₀) = 0 := by
      rw [hK₀_eq, affineDim_eq_finrank_direction_affineSpan]; simp
    have h := affineDim_add_rank_eq_of_representsFace (minimalFace_nonempty P e₀)
      (claim_minimalFace_activeSystem tri2Matrix tri2Rhs he₀).2.1
    omega
  have hK₀neP : minimalFace P e₀ ≠ P := fun hEq ↦ by
    let x20 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    have hx : x20 ∈ minimalFace P e₀ := by
      rw [hEq]; exact (mem_tri2_iff x20).mpr (by dsimp [x20]; norm_num)
    rw [hK₀_eq, Set.mem_singleton_iff] at hx
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hx; norm_num [e₀, x20] at this
  have halg0 : algStep tri2Matrix tri2Rhs ℰ p e₀ = some e₁ := by
    have he₁_ne : e₁ ≠ e₀ := fun hEq ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hEq; norm_num [e₀, e₁] at this
    have hℰ_eq : ℰ (minimalFace P e₀) = [{1}, {0}] := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [algStep_eq_find?_of_esc_eq hesc0 hK₀neP hrk0, hℰ_eq]
    simp [hesc_01, he₁_ne]
  have hvis0 : IsVisibleFrom P p e₀ := isVisibleFrom_of_row_lt 0
    (by simp [tri2_mulVec, tri2Rhs, e₀]) (by simp [tri2_mulVec, tri2Rhs, p])
  have hnot_vis1 : ¬ IsVisibleFrom P p e₁ := fun hvis ↦ by
    let m : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    exact isVisibleFrom_iff.mp hvis m ⟨2 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by
      ext i; fin_cases i <;> simp [e₁, p, m] <;> norm_num⟩
      ((mem_tri2_iff m).mpr (by dsimp [m]; norm_num))
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  exact ⟨ℰ, hℰ_fc, hp, hvis0, isAlgTrace_pair he₀ hvis0 halg0,
    algStep_eq_none_of_card_le_one ℰ hesc1 (by rw [ha₁]; simp), hnot_vis1,
    not_isNearestPoint_of_norm_sq_lt ((mem_tri2_iff z).mpr (by dsimp [z]; norm_num))
      (by simp [Fin.sum_univ_two, z, p, e₁]; norm_num)⟩

end PolytopeWitnesses

end Papers.arxiv_2302_09139
