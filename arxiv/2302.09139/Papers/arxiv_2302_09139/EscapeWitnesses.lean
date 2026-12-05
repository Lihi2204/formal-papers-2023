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

public import Papers.arxiv_2302_09139.EscapeVisitSetup

/-!
# Concrete 2D Square Counterexample and Facet-Visit Witness for Algorithm 1.1

Explicit 2D unit-square witnesses for Section 1 of Marc Stromberg, *A Class of Algorithms for
Quadratic Minimization* (`arXiv:2302.09139v1`, lines 321–381):

- 1-step counterexample on the unit square $[0, 1]^2$ showing that `algStep = none` without
  $p$-visibility does not imply nearest-point optimality (`line 353`).
- Non-vacuity and sharpness witness for `IsFaceConsistentScheme` and
  `visitCount_le_two_of_isFacet` on $[0, 1]^2$.

Higher-dimensional $[0, 1]^3$ and 2-step triangle witnesses live in
`Papers.arxiv_2302_09139.EscapePolytopeWitnesses`.

## Main declarations

- `escStep_eq_affineHullProj_of_mem`, `escStep_eq_of_orth`, `pointActiveRows_eq_of_iff`,
  `one_le_affineDim_of_ne`, `affineDim_eq_of_basis_mem`, `isVisibleFrom_of_row_lt`,
  `not_isNearestPoint_of_norm_sq_lt`.
- `unitSquare2Matrix`, `unitSquare2Rhs`,
  `not_isNearestPoint_algStep_eq_none_without_isVisibleFrom`,
  `unitSquare2_faceConsistent_visitCount_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 1):
- `\label{al:qm1p1}` and lines 353–356:
  `not_isNearestPoint_algStep_eq_none_without_isVisibleFrom`.
- `\label{eq:qm1p7}` (lines 370–381): `unitSquare2_faceConsistent_visitCount_witness`.
-/

public section

open Convex Matrix Set

namespace Papers.arxiv_2302_09139

section Witnesses

variable {m n : ℕ}

theorem escStep_eq_affineHullProj_of_mem {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {e₀ p : EuclideanSpace ℝ (Fin n)} (he₀P : e₀ ∈ polyhedronOfMatrix A b)
    (he₀I : e₀ ∈ affineRowLocus A b I)
    (hπP : affineHullProj (affineRowLocus A b I) p ∈ polyhedronOfMatrix A b) :
    escStep A b I e₀ p = affineHullProj (affineRowLocus A b I) p := by
  rw [escStep_eq_escapeStep ⟨e₀, he₀I⟩ (coe_affineSpan_affineRowLocus A b I) he₀I p]
  have h1 : escapeStep (polyhedronOfMatrix A b) (affineRowLocus A b I) e₀ p = 1 :=
    le_antisymm (csSup_le ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa using he₀P⟩ fun _ ht ↦ ht.1.2)
      (le_csSup ⟨1, fun _ ht ↦ ht.1.2⟩ ⟨⟨zero_le_one, le_rfl⟩, by simpa using hπP⟩)
  rw [h1, one_smul, add_sub_cancel]

theorem escStep_eq_of_orth {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {I : Finset (Fin m)} {p e₀ e₁ : EuclideanSpace ℝ (Fin n)} (he₀P : e₀ ∈ polyhedronOfMatrix A b)
    (he₀I : e₀ ∈ affineRowLocus A b I) (he₁P : e₁ ∈ polyhedronOfMatrix A b)
    (he₁I : e₁ ∈ affineRowLocus A b I)
    (horth : ∀ y ∈ affineRowLocus A b I, ∑ j : Fin n, (p j - e₁ j) * (y j - e₁ j) = 0) :
    escStep A b I e₀ p = e₁ := by
  have hπ : affineHullProj (affineRowLocus A b I) p = e₁ := by
    rw [eq_affineHullProj_iff ⟨e₁, he₁I⟩]
    refine ⟨subset_affineSpan ℝ _ he₁I, fun y hy ↦ ?_⟩
    rw [← SetLike.mem_coe, coe_affineSpan_affineRowLocus] at hy
    rw [PiLp.inner_apply]; simpa [RCLike.inner_apply, conj_trivial, mul_comm] using horth y hy
  exact (escStep_eq_affineHullProj_of_mem he₀P he₀I (hπ ▸ he₁P)).trans hπ

theorem pointActiveRows_eq_of_iff {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {e : EuclideanSpace ℝ (Fin n)} {I : Finset (Fin m)}
    (h : ∀ i : Fin m, (A *ᵥ WithLp.ofLp e) i = b i ↔ i ∈ I) :
    pointActiveRows A b e = I := by ext i; rw [mem_pointActiveRows_iff, h]

theorem one_le_affineDim_of_ne {S : Set (EuclideanSpace ℝ (Fin n))}
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    1 ≤ affineDim S := by
  rw [affineDim_def, Submodule.one_le_finrank_iff]
  exact fun hb ↦ hne <| vsub_eq_zero_iff_eq.mp <|
    (Submodule.mem_bot ℝ).mp (hb ▸ vsub_mem_vectorSpan ℝ hx hy)

theorem affineDim_eq_of_basis_mem {P : Set (EuclideanSpace ℝ (Fin n))}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ P)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (hv : ∀ j, x₀ + v j ∈ P)
    (hc : ∀ w : EuclideanSpace ℝ (Fin n), ∃ c : Fin n → ℝ, w = ∑ j, c j • v j) :
    affineDim P = n := by
  have htop : vectorSpan ℝ P = ⊤ := eq_top_iff.mpr fun w _ ↦ by
    rcases hc w with ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (c j)
      (by simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ (hv j) hx₀)
  rw [affineDim_def, htop, finrank_top, finrank_euclideanSpace_fin]

theorem isVisibleFrom_of_row_lt {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {p e₀ : EuclideanSpace ℝ (Fin n)} (i : Fin m)
    (he₀ : (A *ᵥ WithLp.ofLp e₀) i = b i) (hp : b i < (A *ᵥ WithLp.ofLp p) i) :
    IsVisibleFrom (polyhedronOfMatrix A b) p e₀ :=
  isVisibleFrom_iff.mpr fun y ⟨a, c, _, hc, hac, hy⟩ hyP ↦ by
    have hrow : (A *ᵥ WithLp.ofLp y) i ≤ b i := (mem_polyhedronOfMatrix_iff.mp hyP) i
    have hy' : WithLp.ofLp y = a • WithLp.ofLp e₀ + c • WithLp.ofLp p := by rw [← hy]; rfl
    rw [hy', Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hrow
    change a * (A *ᵥ WithLp.ofLp e₀) i + c * (A *ᵥ WithLp.ofLp p) i ≤ b i at hrow
    rw [he₀] at hrow
    have hmul : c * b i < c * (A *ᵥ WithLp.ofLp p) i := mul_lt_mul_of_pos_left hp hc
    have hbi : a * b i + c * b i = b i := by rw [← add_mul, hac, one_mul]
    linarith

theorem not_isNearestPoint_of_norm_sq_lt {P : Set (EuclideanSpace ℝ (Fin n))}
    {p e z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ P)
    (hlt : ∑ i : Fin n, (z i - p i) ^ 2 < ∑ i : Fin n, (e i - p i) ^ 2) :
    ¬ IsNearestPoint P p e := fun hnear ↦ by
  have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnear.norm_sub_le hz)
  simp only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, PiLp.sub_apply] at hle
  exact hlt.not_ge hle

/-- Constraint matrix for the unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2Matrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 1, 0 => -1
    | 2, 1 => 1
    | 3, 1 => -1
    | _, _ => 0

/-- Right-hand side vector for the unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2Rhs : Fin 4 → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => 0

private lemma unitSquare2_mulVec (v : Fin 2 → ℝ) (i : Fin 4) :
    (unitSquare2Matrix *ᵥ v) i =
      match i.1 with | 0 => v 0 | 1 => -v 0 | 2 => v 1 | _ => -v 1 := by
  fin_cases i <;> simp [unitSquare2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mem_unitSquare2_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ polyhedronOfMatrix unitSquare2Matrix unitSquare2Rhs ↔
      x 0 ≤ 1 ∧ 0 ≤ x 0 ∧ x 1 ≤ 1 ∧ 0 ≤ x 1 := by
  rw [mem_polyhedronOfMatrix_iff]
  refine ⟨fun h ↦
    ⟨by simpa [unitSquare2_mulVec, unitSquare2Rhs] using h 0,
     by simpa [unitSquare2_mulVec, unitSquare2Rhs] using h 1,
     by simpa [unitSquare2_mulVec, unitSquare2Rhs] using h 2,
     by simpa [unitSquare2_mulVec, unitSquare2Rhs] using h 3⟩,
  fun ⟨_, _, _, _⟩ i ↦ by fin_cases i <;> simp [unitSquare2_mulVec, unitSquare2Rhs] <;> linarith⟩

/-- **Counterexample to line 353 without $p$-visibility**: on the full-dimensional unit square
$\mathcal{P} = [0, 1]^2 \subset \mathbb{R}^2$, for $p = (-1, 1/2) \notin \mathcal{P}$ and the
non-$p$-visible facet point $e_0 = (1, 1/2) \in \mathcal{P}$, `algStep` terminates immediately
(`= none`) for every C1E scheme $\mathcal{E}$, even though $e_0$ is not the nearest point of
$\mathcal{P}$ to $p$. -/
theorem not_isNearestPoint_algStep_eq_none_without_isVisibleFrom
    (ℰ : Set (EuclideanSpace ℝ (Fin 2)) → List (Finset (Fin 4))) :
    let P := polyhedronOfMatrix unitSquare2Matrix unitSquare2Rhs
    let p : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then -1 else (1 / 2 : ℝ))
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then 1 else (1 / 2 : ℝ))
    p ∉ P ∧ e₀ ∈ P ∧ algStep unitSquare2Matrix unitSquare2Rhs ℰ p e₀ = none ∧
      ¬ IsNearestPoint P p e₀ := by
  intro P p e₀
  have hp : p ∉ P := fun h ↦ by have h0 := ((mem_unitSquare2_iff p).mp h).2.1; norm_num [p] at h0
  have he₀ : e₀ ∈ P := (mem_unitSquare2_iff e₀).mpr (by dsimp [e₀]; norm_num)
  have hact : pointActiveRows unitSquare2Matrix unitSquare2Rhs e₀ = {0} :=
    pointActiveRows_eq_of_iff fun i ↦ by
      fin_cases i <;> simp [unitSquare2_mulVec, unitSquare2Rhs, e₀]
  have hesc : escStep unitSquare2Matrix unitSquare2Rhs
      (pointActiveRows unitSquare2Matrix unitSquare2Rhs e₀) e₀ p = e₀ := by
    rw [hact]
    exact escStep_eq_of_orth he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (hact ▸ hi)) he₀
      (mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (hact ▸ hi)) fun y hy ↦ by
        have hy0 : y 0 = 1 := by
          simpa [unitSquare2_mulVec, unitSquare2Rhs] using
            (mem_affineRowLocus_iff.mp hy) 0 (by simp)
        simp [Fin.sum_univ_two, hy0, p, e₀]
  let z : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun j : Fin 2 ↦ if j.1 = 0 then 0 else (1 / 2 : ℝ))
  refine ⟨hp, he₀, algStep_eq_none_of_card_le_one ℰ hesc (by rw [hact]; simp),
    not_isNearestPoint_of_norm_sq_lt ((mem_unitSquare2_iff z).mpr (by dsimp [z]; norm_num))
      (by simp [Fin.sum_univ_two, z, p, e₀]; norm_num)⟩

/-- Non-vacuity and sharpness witness for `visitCount_le_two_of_isFacet` on $[0, 1]^2$: under
`efficientC1EScheme`, the facet $F = \{0\} \times [0, 1]$ attains `visitCount seq F = 2`. -/
theorem unitSquare2_faceConsistent_visitCount_witness :
    let P := polyhedronOfMatrix unitSquare2Matrix unitSquare2Rhs
    let ℰ := efficientC1EScheme unitSquare2Matrix unitSquare2Rhs
    let F := P ∩ affineRowLocus unitSquare2Matrix unitSquare2Rhs {1}
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1 / 2]
    let seq : List (EuclideanSpace ℝ (Fin 2)) :=
      [WithLp.toLp 2 ![0, 1 / 4], WithLp.toLp 2 ![0, 1 / 2]]
    IsFaceConsistentScheme unitSquare2Matrix unitSquare2Rhs ℰ ∧
      IsFacet P F ∧ F ∈ codimFaces P 1 ∧ p ∉ P ∧
      IsAlgTrace unitSquare2Matrix unitSquare2Rhs ℰ p seq ∧
      algStep unitSquare2Matrix unitSquare2Rhs ℰ p (WithLp.toLp 2 ![0, 1 / 2]) = none ∧
      visitCount seq F = 2 := by
  intro P ℰ F p seq
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 4]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  have hp : p ∉ P := fun h ↦ by have h0 := ((mem_unitSquare2_iff p).mp h).2.1; norm_num [p] at h0
  have he₀ : e₀ ∈ P := (mem_unitSquare2_iff e₀).mpr (by dsimp [e₀]; norm_num)
  have he₁ : e₁ ∈ P := (mem_unitSquare2_iff e₁).mpr (by dsimp [e₁]; norm_num)
  have ha₀ : pointActiveRows unitSquare2Matrix unitSquare2Rhs e₀ = {1} :=
    pointActiveRows_eq_of_iff fun i ↦ by
      fin_cases i <;> simp [unitSquare2_mulVec, unitSquare2Rhs, e₀]
  have ha₁ : pointActiveRows unitSquare2Matrix unitSquare2Rhs e₁ = {1} :=
    pointActiveRows_eq_of_iff fun i ↦ by
      fin_cases i <;> simp [unitSquare2_mulVec, unitSquare2Rhs, e₁]
  have he₀F : e₀ ∈ F :=
    ⟨he₀, mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₀ ▸ hi)⟩
  have he₁F : e₁ ∈ F :=
    ⟨he₁, mem_affineRowLocus_iff.mpr fun _ hi ↦ mem_pointActiveRows_iff.mp (ha₁ ▸ hi)⟩
  have hFface : IsFace P F := isFace_inter_affineRowLocus _ _ _
  have hFneP : F ≠ P := fun hEq ↦ by
    have hx : WithLp.toLp 2 ![1, 0] ∈ F := by
      rw [hEq]; exact (mem_unitSquare2_iff _).mpr (by norm_num)
    have h1 := (mem_affineRowLocus_iff.mp hx.2) 1 (by simp)
    simp [unitSquare2_mulVec, unitSquare2Rhs] at h1
  have hdimP : affineDim P = 2 := affineDim_eq_of_basis_mem
    ((mem_unitSquare2_iff 0).mpr (by norm_num))
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
    (fun j ↦ (mem_unitSquare2_iff _).mpr (by fin_cases j <;> simp))
    fun w ↦ ⟨w, by ext i; fin_cases i <;> simp⟩
  have hdimF : affineDim F = 1 := by
    have h1 := one_le_affineDim_of_ne he₀F he₁F fun h ↦ by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h; norm_num [e₀, e₁] at this
    have h2 : affineDim F < affineDim P :=
      (isConvexPolyhedron_polyhedronOfMatrix _ _).affineDim_lt_of_isFace_ne
        hFface ⟨e₀, he₀F⟩ hFneP
    omega
  have horth : ∀ y ∈ affineRowLocus unitSquare2Matrix unitSquare2Rhs {1},
      ∑ j : Fin 2, (p j - e₁ j) * (y j - e₁ j) = 0 := fun y hy ↦ by
    have hy0 : y 0 = 0 := by
      simpa [unitSquare2_mulVec, unitSquare2Rhs] using
        (mem_affineRowLocus_iff.mp hy) 1 (by simp)
    simp [Fin.sum_univ_two, hy0, p, e₁]
  have hesc₀ : escStep unitSquare2Matrix unitSquare2Rhs
      (pointActiveRows unitSquare2Matrix unitSquare2Rhs e₀) e₀ p = e₁ :=
    ha₀ ▸ escStep_eq_of_orth he₀ he₀F.2 he₁ he₁F.2 horth
  have hesc₁ : escStep unitSquare2Matrix unitSquare2Rhs
      (pointActiveRows unitSquare2Matrix unitSquare2Rhs e₁) e₁ p = e₁ :=
    ha₁ ▸ escStep_eq_of_orth he₁ he₁F.2 he₁ he₁F.2 horth
  have hvis₀ : IsVisibleFrom P p e₀ := isVisibleFrom_of_row_lt 1
    (by simp [unitSquare2_mulVec, unitSquare2Rhs, e₀])
    (by simp [unitSquare2_mulVec, unitSquare2Rhs, p])
  have halg₀ := algStep_eq_some_of_esc_ne ℰ hesc₀ fun hEq ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hEq; norm_num [e₀, e₁] at this
  exact ⟨isFaceConsistentScheme_efficientC1EScheme _ _,
    isFacet_iff.mpr ⟨hFface, ⟨e₀, he₀F⟩, hFneP, by omega⟩,
    mem_codimFaces_iff.mpr ⟨⟨hFface, ⟨e₀, he₀F⟩, hFneP⟩, by rw [faceCodim_def]; omega⟩, hp,
    isAlgTrace_pair he₀ hvis₀ halg₀, algStep_eq_none_of_card_le_one ℰ hesc₁ (by rw [ha₁]; simp),
    visitCount_pair_eq_two he₀ he₁ ha₀ ha₁⟩

end Witnesses

end Papers.arxiv_2302_09139
