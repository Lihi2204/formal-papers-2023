module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Szilasi, "Hagge configurations and a
   projective generalization of inversion", arXiv:2311.15645 (v1),
   https://arxiv.org/abs/2311.15645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15645.ProjectiveInvolution

/-!
# Section 3: The Steiner Correspondence as a Projective Generalization of Inversion

This module formalizes the Steiner correspondence and its properties (1)–(5) from Section 3
(lines 97–112) of Zoltán Szilasi, *"Hagge configurations and a projective generalization of
inversion"* (`arXiv:2311.15645v1`), in any Pappian projective plane `ℙ²(K)` over a commutative
field `K` satisfying Fano's axiom `(2 : K) ≠ 0`:

* **Polarity and self-polar triangles**:
  `polarLine`, `polePoint`, `dotProduct_polarLine_comm` (La Hire's reciprocity),
  `IsSelfPolarTriangle`, `frameMatrix`, and `adjugate_frameMatrix_mulVec`.
* **Observation (1) — Definition, undefinedness at vertices, and involutiveness of the Steiner
  correspondence** (`hagge_en.tex`, Section 3, line 103):
  `steinerCorrespondence M₁ M₂ P := (M₁.mulVec P) ⨯₃ (M₂.mulVec P)`, projective covariance
  `mulVec_steinerCorrespondence_conj`, vanishing at vertices of the common self-polar triangle `Δ`,
  well-definedness on `ℙ²(K) \ Δ`, and involutiveness on `ℙ²(K) \ (D₁D₂ ∪ D₂D₃ ∪ D₃D₁)`.
* **Observation (2) — Image of a line not passing through vertices of `Δ` is a conic**
  (`hagge_en.tex`, Section 3, line 105):
  Poles `L₁, L₂` of `l`, pencil incidence `dotProduct_polarLine_polePoint_eq_zero`, and the image
  conic `steinerDiagConicMatrix` (`isOnConic_steinerDiagConicMatrix_of_mem_line`).
* **Observation (3) — Side lines map to opposite vertices, `S(l)` contains the vertices of `Δ`,
  and the image of a conic passing through the vertices of `Δ` is a line**
  (`hagge_en.tex`, Section 3, line 107):
  `steinerCorrespondence_diagonal_side_lines`, `isOnConic_steinerDiagConicMatrix_vertices`,
  `steinerDiagImageLine`, `dotProduct_steinerDiagImageLine_eq_zero_iff`,
  `det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic`, and the compiling counterexample
  `not_collinear_steinerCorrespondence_conic_through_one_vertex_rat` for
  `README.md#formalization-notes` showing that a
  nondegenerate conic passing through only one vertex of `Δ` does not have collinear image under
  `S`.
* **Observation (4) — Steiner correspondence preserves pairs of an involution**
  (`hagge_en.tex`, Section 3, line 109):
  `det_e0_steinerCorrespondence_diagonal` and
  `arePencilInvolutionPairs_steinerCorrespondence_diagonal_iff`.
* **Observation (5) — Image of a line passing through a vertex `D ∈ Δ`**
  (`hagge_en.tex`, Section 3, line 111):
  Poles `L₁, L₂` lie on the opposite side line `d`
  (`dotProduct_oppositeSide_polePoint_eq_zero_of_mem_vertex`), and `S(l \ {D})` lies on a line
  through `D` (`det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear`).
-/

public section

namespace Papers.arxiv_2311_15645

open Matrix EuclideanGeometry
open scoped Matrix

section CommRingSteiner

variable {K : Type*} [CommRing K]

/-- The polar line `p = M P` of a homogeneous point `P : Fin 3 → K` with respect to a conic matrix
`M : Matrix (Fin 3) (Fin 3) K`. -/
def polarLine (M : Matrix (Fin 3) (Fin 3) K) (P : Fin 3 → K) : Fin 3 → K :=
  M.mulVec P

theorem polarLine_def (M : Matrix (Fin 3) (Fin 3) K) (P : Fin 3 → K) :
    polarLine M P = M.mulVec P := by rfl

/-- The pole `L = adj(M) l` of a homogeneous line `l : Fin 3 → K` with respect to a conic matrix
`M : Matrix (Fin 3) (Fin 3) K`. -/
def polePoint (M : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) : Fin 3 → K :=
  M.adjugate.mulVec l

theorem polePoint_def (M : Matrix (Fin 3) (Fin 3) K) (l : Fin 3 → K) :
    polePoint M l = M.adjugate.mulVec l := by rfl

/-- **La Hire's Reciprocity Theorem** for symmetric conics: `Q` lies on the polar of `P` iff `P`
lies on the polar of `Q`. -/
theorem dotProduct_polarLine_comm {M : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm)
    (P Q : Fin 3 → K) :
    dotProduct (polarLine M P) Q = dotProduct (polarLine M Q) P := by
  calc dotProduct (polarLine M P) Q = dotProduct Q (M.mulVec P) := dotProduct_comm _ _
    _ = dotProduct (vecMul Q Mᵀ) P := by rw [dotProduct_mulVec, hM.eq]
    _ = dotProduct (polarLine M Q) P := by rw [vecMul_transpose, polarLine_def]

/-- For any point `P` on a line `l` (`dotProduct l P = 0`) and any symmetric conic `M`, the polar
line `polarLine M P` passes through the pole `polePoint M l`. -/
theorem dotProduct_polarLine_polePoint_eq_zero {M : Matrix (Fin 3) (Fin 3) K} (hM : M.IsSymm)
    {l P : Fin 3 → K} (hlP : dotProduct l P = 0) :
    dotProduct (polarLine M P) (polePoint M l) = 0 := by
  rw [dotProduct_polarLine_comm hM, polarLine_def, polePoint_def, mulVec_mulVec,
    mul_adjugate, smul_mulVec, one_mulVec, smul_dotProduct, smul_eq_mul, hlP, mul_zero]

/-- Three points `(D₁, D₂, D₃)` form a **self-polar triangle** with respect to `M` if they are
non-collinear (`det[D₁, D₂, D₃] ≠ 0`) and pairwise polar-orthogonal with respect to `M`. -/
def IsSelfPolarTriangle (M : Matrix (Fin 3) (Fin 3) K) (D₁ D₂ D₃ : Fin 3 → K) : Prop :=
  Matrix.det ![D₁, D₂, D₃] ≠ 0 ∧
    dotProduct D₁ (M.mulVec D₂) = 0 ∧
    dotProduct D₂ (M.mulVec D₃) = 0 ∧
    dotProduct D₃ (M.mulVec D₁) = 0

theorem isSelfPolarTriangle_def (M : Matrix (Fin 3) (Fin 3) K) (D₁ D₂ D₃ : Fin 3 → K) :
    IsSelfPolarTriangle M D₁ D₂ D₃ =
      (Matrix.det ![D₁, D₂, D₃] ≠ 0 ∧
        dotProduct D₁ (M.mulVec D₂) = 0 ∧
        dotProduct D₂ (M.mulVec D₃) = 0 ∧
        dotProduct D₃ (M.mulVec D₁) = 0) := by rfl

@[simp, grind =]
theorem isSelfPolarTriangle_iff {M : Matrix (Fin 3) (Fin 3) K} {D₁ D₂ D₃ : Fin 3 → K} :
    IsSelfPolarTriangle M D₁ D₂ D₃ ↔
      Matrix.det ![D₁, D₂, D₃] ≠ 0 ∧
        dotProduct D₁ (M.mulVec D₂) = 0 ∧
        dotProduct D₂ (M.mulVec D₃) = 0 ∧
        dotProduct D₃ (M.mulVec D₁) = 0 := by rfl

/-- The standard reference triangle `e₀ = (1, 0, 0)`, `e₁ = (0, 1, 0)`, `e₂ = (0, 0, 1)` is
self-polar with respect to every diagonal matrix `diagonal d` over a nontrivial ring. -/
theorem isSelfPolarTriangle_diagonal [Nontrivial K] (d : Fin 3 → K) :
    IsSelfPolarTriangle (Matrix.diagonal d) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] := by
  rw [isSelfPolarTriangle_iff, det_row3]
  simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- The frame matrix `S = [D₁, D₂, D₃]ᵀ` whose columns are `D₁, D₂, D₃`. -/
def frameMatrix (D₁ D₂ D₃ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  (Matrix.of ![D₁, D₂, D₃])ᵀ

omit [CommRing K] in
theorem frameMatrix_def (D₁ D₂ D₃ : Fin 3 → K) :
    frameMatrix D₁ D₂ D₃ = (Matrix.of ![D₁, D₂, D₃])ᵀ := by rfl

/-- The determinant of `frameMatrix D₁ D₂ D₃` equals `Matrix.det ![D₁, D₂, D₃]`. -/
theorem frameMatrix_det (D₁ D₂ D₃ : Fin 3 → K) :
    (frameMatrix D₁ D₂ D₃).det = Matrix.det ![D₁, D₂, D₃] := by
  rw [frameMatrix_def, Matrix.det_transpose]
  rfl

/-- `frameMatrix D₁ D₂ D₃` maps the standard basis vectors `e₀, e₁, e₂` to `D₁, D₂, D₃`. -/
@[simp]
theorem frameMatrix_mulVec_e0 (D₁ D₂ D₃ : Fin 3 → K) :
    (frameMatrix D₁ D₂ D₃).mulVec ![1, 0, 0] = D₁ := by
  ext i; fin_cases i <;> simp [frameMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem frameMatrix_mulVec_e1 (D₁ D₂ D₃ : Fin 3 → K) :
    (frameMatrix D₁ D₂ D₃).mulVec ![0, 1, 0] = D₂ := by
  ext i; fin_cases i <;> simp [frameMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

@[simp]
theorem frameMatrix_mulVec_e2 (D₁ D₂ D₃ : Fin 3 → K) :
    (frameMatrix D₁ D₂ D₃).mulVec ![0, 0, 1] = D₃ := by
  ext i; fin_cases i <;> simp [frameMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- Cramer's rule in the frame `(D₁, D₂, D₃)`: multiplying by `(frameMatrix D₁ D₂ D₃).adjugate`
computes the three barycentric sub-determinants
`![det[P, D₂, D₃], det[D₁, P, D₃], det[D₁, D₂, P]]`. -/
theorem adjugate_frameMatrix_mulVec (D₁ D₂ D₃ P : Fin 3 → K) :
    (frameMatrix D₁ D₂ D₃).adjugate.mulVec P =
      ![Matrix.det ![P, D₂, D₃], Matrix.det ![D₁, P, D₃], Matrix.det ![D₁, D₂, P]] := by
  ext i; fin_cases i <;>
    simp [frameMatrix_def, adjugate_fin_three, mulVec, dotProduct, det_row3,
      Fin.sum_univ_three] <;>
    ring

/-- **The Steiner Correspondence** (`hagge_en.tex`, Section 3, Observation (1), line 103):
Given two conics `M₁, M₂ : Matrix (Fin 3) (Fin 3) K`, the Steiner correspondence maps a point `P`
to the intersection `p₁ ⨯₃ p₂` of its polars `p₁ = M₁ P` and `p₂ = M₂ P`. -/
def steinerCorrespondence (M₁ M₂ : Matrix (Fin 3) (Fin 3) K) (P : Fin 3 → K) : Fin 3 → K :=
  (M₁.mulVec P) ⨯₃ (M₂.mulVec P)

theorem steinerCorrespondence_def (M₁ M₂ : Matrix (Fin 3) (Fin 3) K) (P : Fin 3 → K) :
    steinerCorrespondence M₁ M₂ P = (M₁.mulVec P) ⨯₃ (M₂.mulVec P) := by rfl

/-- Homogeneous degree-2 scaling of `steinerCorrespondence`: `S(c • P) = c^2 • S(P)`. -/
theorem steinerCorrespondence_smul (M₁ M₂ : Matrix (Fin 3) (Fin 3) K) (c : K) (P : Fin 3 → K) :
    steinerCorrespondence M₁ M₂ (c • P) = (c ^ 2) • steinerCorrespondence M₁ M₂ P := by
  simp only [steinerCorrespondence_def, mulVec_smul, map_smul, LinearMap.smul_apply,
    smul_smul, sq]

/-- **Projective Covariance of the Steiner Correspondence**:
For any `3 × 3` matrix `S`, `S (S_{Sᵀ M₁ S, Sᵀ M₂ S}(q)) = det(S) • S_{M₁, M₂}(S q)`. -/
theorem mulVec_steinerCorrespondence_conj (M₁ M₂ S : Matrix (Fin 3) (Fin 3) K) (q : Fin 3 → K) :
    S.mulVec (steinerCorrespondence (Sᵀ * M₁ * S) (Sᵀ * M₂ * S) q) =
      S.det • steinerCorrespondence M₁ M₂ (S.mulVec q) := by
  have h1 : steinerCorrespondence (Sᵀ * M₁ * S) (Sᵀ * M₂ * S) q =
      S.adjugate.mulVec (steinerCorrespondence M₁ M₂ (S.mulVec q)) := by
    simp only [steinerCorrespondence_def, Matrix.mul_assoc, ← mulVec_mulVec, crossProduct_mulVec,
      adjugate_transpose, transpose_transpose]
  rw [h1, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- Explicit formula for `steinerCorrespondence` on two diagonal conic matrices
`diagonal d₁` and `diagonal d₂` in the frame of their common self-polar reference triangle:
`S(x, y, z) = (α y z, β z x, γ x y)` with `α = d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2`,
`β = d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0`, `γ = d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1`. -/
theorem steinerCorrespondence_diagonal (d₁ d₂ q : Fin 3 → K) :
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q =
      ![(d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2) * q 1 * q 2,
        (d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0) * q 2 * q 0,
        (d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1) * q 0 * q 1] := by
  ext i; fin_cases i <;>
    simp [steinerCorrespondence_def, cross_apply, mulVec, dotProduct, Fin.sum_univ_three] <;>
    ring

/-- **Observation (1a) — Undefinedness at Vertices of `Δ`** (`hagge_en.tex`, Section 3, line 103):
At each vertex `e₀, e₁, e₂` of the common self-polar triangle `Δ`, the polars `p₁` and `p₂`
coincide with the opposite side line, so `steinerCorrespondence` vanishes. -/
theorem steinerCorrespondence_diagonal_vertices (d₁ d₂ : Fin 3 → K) :
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![1, 0, 0] = 0 ∧
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![0, 1, 0] = 0 ∧
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![0, 0, 1] = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [steinerCorrespondence_diagonal])

/-- **Observation (1b) — Involutiveness of the Steiner Correspondence** (`hagge_en.tex`, Section 3,
line 103):
Iterating `steinerCorrespondence (diagonal d₁) (diagonal d₂)` twice scales any point `q` by
`α * β * γ * q 0 * q 1 * q 2`, so over `ℙ²(K) \ (e₀e₁ ∪ e₁e₂ ∪ e₂e₀)` (`q 0, q 1, q 2 ≠ 0`
and `α, β, γ ≠ 0`) the Steiner correspondence is involutive and invertible. -/
theorem steinerCorrespondence_diagonal_involutive (d₁ d₂ q : Fin 3 → K) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q) =
      (α * β * γ * q 0 * q 1 * q 2) • q := by
  dsimp only
  rw [steinerCorrespondence_diagonal, steinerCorrespondence_diagonal]
  ext i; fin_cases i <;> simp <;> ring

/-- **Observation (2) — Image of a Line Not Passing Through Vertices of `Δ` is a Conic**
(`hagge_en.tex`, Section 3, line 105):
Symmetric matrix of the image conic `S(l)` for a line `l = ![l₀, l₁, l₂]` under the diagonal
Steiner correspondence with parameters `(α, β, γ)`. -/
def steinerDiagConicMatrix (α β γ : K) (l : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of
    ![![0, γ * l 2, β * l 1],
      ![γ * l 2, 0, α * l 0],
      ![β * l 1, α * l 0, 0]]

theorem steinerDiagConicMatrix_def (α β γ : K) (l : Fin 3 → K) :
    steinerDiagConicMatrix α β γ l =
      Matrix.of
        ![![0, γ * l 2, β * l 1],
          ![γ * l 2, 0, α * l 0],
          ![β * l 1, α * l 0, 0]] := by rfl

/-- `steinerDiagConicMatrix α β γ l` is symmetric. -/
theorem steinerDiagConicMatrix_isSymm (α β γ : K) (l : Fin 3 → K) :
    (steinerDiagConicMatrix α β γ l).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `steinerDiagConicMatrix α β γ l` is `2 * α * β * γ * l 0 * l 1 * l 2`,
which is nonzero whenever `(2 : K) ≠ 0`, `α, β, γ ≠ 0`, and `l` does not pass through any vertex
of `Δ` (`l 0, l 1, l 2 ≠ 0`). -/
theorem steinerDiagConicMatrix_det (α β γ : K) (l : Fin 3 → K) :
    (steinerDiagConicMatrix α β γ l).det = 2 * α * β * γ * l 0 * l 1 * l 2 := by
  rw [steinerDiagConicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  ring

/-- Polynomial identity relating line incidence `dotProduct l q` to conic incidence of `S(q)` on
`steinerDiagConicMatrix α β γ l`. -/
theorem dotProduct_steinerDiagConicMatrix_steinerCorrespondence (d₁ d₂ l q : Fin 3 → K) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    let q' := steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q
    dotProduct q' ((steinerDiagConicMatrix α β γ l).mulVec q') =
      2 * α * β * γ * q 0 * q 1 * q 2 * dotProduct l q := by
  dsimp only
  rw [steinerCorrespondence_diagonal, steinerDiagConicMatrix_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- **Observation (2)** (`hagge_en.tex`, Section 3, line 105):
Every point `q` on the line `l` (`dotProduct l q = 0`) maps under the Steiner correspondence to a
point on the conic `steinerDiagConicMatrix α β γ l`. -/
theorem isOnConic_steinerDiagConicMatrix_of_mem_line (d₁ d₂ l q : Fin 3 → K)
    (hq : dotProduct l q = 0) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    IsOnConic (steinerDiagConicMatrix α β γ l)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q) := by
  dsimp only
  rw [isOnConic_iff, dotProduct_steinerDiagConicMatrix_steinerCorrespondence, hq, mul_zero]

/-- **Observation (3a) — Side Lines of `Δ` Map to Opposite Vertices** (`hagge_en.tex`, Section 3,
line 107):
The Steiner correspondence sends every point on a side line of `Δ` into a scalar multiple of the
vertex opposite to that side. -/
theorem steinerCorrespondence_diagonal_side_lines (d₁ d₂ : Fin 3 → K) (a b : K) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![0, a, b] =
      (α * a * b) • ![1, 0, 0] ∧
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![a, 0, b] =
      (β * b * a) • ![0, 1, 0] ∧
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) ![a, b, 0] =
      (γ * a * b) • ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i; fin_cases i <;> simp [steinerCorrespondence_diagonal])

/-- **Observation (3b) — The Conic `S(l)` Contains All Three Vertices of `Δ`** (`hagge_en.tex`,
Section 3, line 107):
For every line `l`, the image conic `steinerDiagConicMatrix α β γ l` passes through all three
vertices `e₀ = (1, 0, 0)`, `e₁ = (0, 1, 0)`, `e₂ = (0, 0, 1)` of `Δ`. -/
theorem isOnConic_steinerDiagConicMatrix_vertices (α β γ : K) (l : Fin 3 → K) :
    IsOnConic (steinerDiagConicMatrix α β γ l) ![1, 0, 0] ∧
    IsOnConic (steinerDiagConicMatrix α β γ l) ![0, 1, 0] ∧
    IsOnConic (steinerDiagConicMatrix α β γ l) ![0, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- **Observation (3c) — Image of a Conic Passing Through the Vertices of `Δ` is a Line**
(`hagge_en.tex`, Section 3, line 107):
The homogeneous line covector representing the image under the diagonal Steiner correspondence of a
conic `M` passing through the three vertices `e₀, e₁, e₂` of `Δ`. -/
def steinerDiagImageLine (α β γ : K) (M : Matrix (Fin 3) (Fin 3) K) : Fin 3 → K :=
  ![β * γ * M 1 2, α * γ * M 0 2, α * β * M 0 1]

theorem steinerDiagImageLine_def (α β γ : K) (M : Matrix (Fin 3) (Fin 3) K) :
    steinerDiagImageLine α β γ M = ![β * γ * M 1 2, α * γ * M 0 2, α * β * M 0 1] := by rfl

/-- For any symmetric conic `M` passing through the three vertices `e₀, e₁, e₂` of `Δ`, pairing
`steinerDiagImageLine α β γ M` with `S(q)` equals `(α * β * γ) * (qᵀ M q)` after multiplying by
`2`. -/
theorem two_mul_dotProduct_steinerDiagImageLine (d₁ d₂ : Fin 3 → K)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2 : IsOnConic M ![0, 0, 1])
    (q : Fin 3 → K) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    2 * dotProduct (steinerDiagImageLine α β γ M)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q) =
      α * β * γ * dotProduct q (M.mulVec q) := by
  dsimp only
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2
  rw [steinerDiagImageLine_def, steinerCorrespondence_diagonal]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  rw [hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2]
  ring

/-- For any symmetric conic `M` passing through `e₀, e₁, e₂`, its determinant equals
`2 * M 1 2 * M 0 2 * M 0 1`. -/
theorem det_of_isOnConic_standard_vertices {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2 : IsOnConic M ![0, 0, 1]) :
    M.det = 2 * M 1 2 * M 0 2 * M 0 1 := by
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2
  rw [det_fin_three, hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2]
  ring

/-- **Observation (4) & (5) Key Determinant Identity** (`hagge_en.tex`, Section 3, lines 109–111):
From the vertex `e₀ = (1, 0, 0)` of `Δ`, the determinant `det[e₀, S(q₁), S(q₂)]` factors as
`-β * γ * q₁ 0 * q₂ 0 * det[e₀, q₁, q₂]`. -/
theorem det_e0_steinerCorrespondence_diagonal (d₁ d₂ q₁ q₂ : Fin 3 → K) :
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    Matrix.det ![![1, 0, 0],
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₁,
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₂] =
      -β * γ * q₁ 0 * q₂ 0 * Matrix.det ![![1, 0, 0], q₁, q₂] := by
  dsimp only
  rw [steinerCorrespondence_diagonal, steinerCorrespondence_diagonal, det_row3, det_row3]
  simp only [Matrix.cons_val]
  ring

/-- **Observation (5a) — Poles of a Line Through a Vertex `e₀ ∈ Δ` Lie on the Opposite Side Line**
(`hagge_en.tex`, Section 3, line 111):
If a line `l` passes through `e₀ = (1, 0, 0)` (`dotProduct l ![1, 0, 0] = 0`), then its poles
`L₁ = polePoint (diagonal d₁) l` and `L₂ = polePoint (diagonal d₂) l` lie on the opposite side
line `d = ![1, 0, 0]` (`e₁ ⨯₃ e₂`), so the projectivity between the pencils `L₁` and `L₂` sends `d`
into itself and is a perspectivity. -/
theorem dotProduct_oppositeSide_polePoint_eq_zero_of_mem_vertex (d : Fin 3 → K) {l : Fin 3 → K}
    (hl : dotProduct l ![1, 0, 0] = 0) :
    dotProduct ![1, 0, 0] (polePoint (Matrix.diagonal d) l) = 0 := by
  have hl0 : l 0 = 0 := by simpa [dotProduct, Fin.sum_univ_three] using hl
  simp [polePoint_def, mulVec, dotProduct, Fin.sum_univ_three, hl0]

/-- **Observation (5b) — Collinearity of `S(l \ {D})` on a Line Through `D`**
(`hagge_en.tex`, Section 3, lines 111 and 113):
If `A` and `X` lie on a line passing through the vertex `e₀ = (1, 0, 0)` (`det[e₀, A, X] = 0`),
then `e₀`, `A' = S(A)`, and `X' = S(X)` are collinear (`det[e₀, S(A), S(X)] = 0`). -/
theorem det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear (d₁ d₂ qA qX : Fin 3 → K)
    (hcol : Matrix.det ![![1, 0, 0], qA, qX] = 0) :
    Matrix.det ![![1, 0, 0],
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) qA,
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) qX] = 0 := by
  rw [det_e0_steinerCorrespondence_diagonal, hcol, mul_zero]

end CommRingSteiner

section FieldSteiner

variable {K : Type*} [Field K]

/-- If three points in `ℙ²(K)` lie on a nonzero line `l`, they are collinear
(`Matrix.det ![p₁, p₂, p₃] = 0`). -/
theorem det_eq_zero_of_dotProduct_line_eq_zero_field {l p₁ p₂ p₃ : Fin 3 → K} (hl : l ≠ 0)
    (h₁ : dotProduct l p₁ = 0) (h₂ : dotProduct l p₂ = 0) (h₃ : dotProduct l p₃ = 0) :
    Matrix.det ![p₁, p₂, p₃] = 0 := by
  simp only [dotProduct, Fin.sum_univ_three] at h₁ h₂ h₃
  have hl0 : l 0 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      (p₂ 1 * p₃ 2 - p₂ 2 * p₃ 1) * h₁ -
      (p₁ 1 * p₃ 2 - p₁ 2 * p₃ 1) * h₂ +
      (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) * h₃
  have hl1 : l 1 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      -(p₂ 0 * p₃ 2 - p₂ 2 * p₃ 0) * h₁ +
      (p₁ 0 * p₃ 2 - p₁ 2 * p₃ 0) * h₂ -
      (p₁ 0 * p₂ 2 - p₁ 2 * p₂ 0) * h₃
  have hl2 : l 2 * Matrix.det ![p₁, p₂, p₃] = 0 := by
    rw [det_row3]
    linear_combination
      (p₂ 0 * p₃ 1 - p₂ 1 * p₃ 0) * h₁ -
      (p₁ 0 * p₃ 1 - p₁ 1 * p₃ 0) * h₂ +
      (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) * h₃
  by_contra hdet
  exact hl (by
    ext i; fin_cases i
    · exact (mul_eq_zero.mp hl0).resolve_right hdet
    · exact (mul_eq_zero.mp hl1).resolve_right hdet
    · exact (mul_eq_zero.mp hl2).resolve_right hdet)

/-- **Observation (1c) — Well-Definedness of `S` on `ℙ²(K) \ Δ`** (`hagge_en.tex`, Section 3,
line 103):
For `α, β, γ ≠ 0` and any point `q` not proportional to any vertex `e₀, e₁, e₂` of `Δ`
(`q ⨯₃ ![1, 0, 0] ≠ 0`, `q ⨯₃ ![0, 1, 0] ≠ 0`, `q ⨯₃ ![0, 0, 1] ≠ 0`), its Steiner image is
nonzero. -/
theorem steinerCorrespondence_diagonal_ne_zero_of_not_vertex {d₁ d₂ q : Fin 3 → K}
    (hα : d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2 ≠ 0)
    (hβ : d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0 ≠ 0)
    (hγ : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0)
    (hq0 : q ⨯₃ ![1, 0, 0] ≠ 0) (hq1 : q ⨯₃ ![0, 1, 0] ≠ 0) (hq2 : q ⨯₃ ![0, 0, 1] ≠ 0) :
    steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q ≠ 0 := by
  intro hzero
  rw [steinerCorrespondence_diagonal] at hzero
  have h0 := congrFun hzero 0
  have h1 := congrFun hzero 1
  have h2 := congrFun hzero 2
  simp only [Matrix.cons_val, Pi.zero_apply] at h0 h1 h2
  have h12 : q 1 * q 2 = 0 :=
    (mul_eq_zero.mp (by rw [mul_assoc] at h0; exact h0)).resolve_left hα
  have h20 : q 2 * q 0 = 0 :=
    (mul_eq_zero.mp (by rw [mul_assoc] at h1; exact h1)).resolve_left hβ
  have h01 : q 0 * q 1 = 0 :=
    (mul_eq_zero.mp (by rw [mul_assoc] at h2; exact h2)).resolve_left hγ
  rcases mul_eq_zero.mp h12 with hq1_zero | hq2_zero
  · rcases mul_eq_zero.mp h20 with hq2_zero | hq0_zero
    · exact hq0 (by ext i; fin_cases i <;> simp [cross_apply, hq1_zero, hq2_zero])
    · exact hq2 (by ext i; fin_cases i <;> simp [cross_apply, hq0_zero, hq1_zero])
  · rcases mul_eq_zero.mp h01 with hq0_zero | hq1_zero
    · exact hq1 (by ext i; fin_cases i <;> simp [cross_apply, hq0_zero, hq2_zero])
    · exact hq0 (by ext i; fin_cases i <;> simp [cross_apply, hq1_zero, hq2_zero])

/-- **Observation (3d) — Exact Line Equivalence for Conics Through `Δ`** (`hagge_en.tex`,
Section 3, line 107):
Over a field `K` with `(2 : K) ≠ 0` and `α, β, γ ≠ 0`, for any symmetric conic `M` passing through
the three vertices `e₀, e₁, e₂` of `Δ` and any point `q`, `q` lies on `M` if and only if its
Steiner image `S(q)` lies on `steinerDiagImageLine α β γ M`. -/
theorem dotProduct_steinerDiagImageLine_eq_zero_iff (h2 : (2 : K) ≠ 0) {d₁ d₂ : Fin 3 → K}
    (hα : d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2 ≠ 0)
    (hβ : d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0 ≠ 0)
    (hγ : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2v : IsOnConic M ![0, 0, 1])
    (q : Fin 3 → K) :
    let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
    let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
    let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
    dotProduct (steinerDiagImageLine α β γ M)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q) = 0 ↔
      IsOnConic M q := by
  dsimp only
  rw [isOnConic_iff]
  have hid := two_mul_dotProduct_steinerDiagImageLine d₁ d₂ hMsym h0 h1 h2v q
  dsimp only at hid
  have hαβγ : (d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2) * (d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0) *
      (d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1) ≠ 0 := mul_ne_zero (mul_ne_zero hα hβ) hγ
  constructor
  · intro hdot
    rw [hdot, mul_zero] at hid
    exact (mul_eq_zero.mp hid.symm).resolve_left hαβγ
  · intro hconic
    rw [hconic, mul_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left h2

/-- If three points `q₁, q₂, q₃` lie on a nondegenerate symmetric conic `M` passing through the
three vertices `e₀, e₁, e₂` of `Δ`, then their Steiner images `S(q₁), S(q₂), S(q₃)` are collinear
(`Matrix.det ![S(q₁), S(q₂), S(q₃)] = 0`). -/
theorem det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic (h2 : (2 : K) ≠ 0)
    {d₁ d₂ : Fin 3 → K}
    (hα : d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2 ≠ 0)
    (hβ : d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0 ≠ 0)
    (hγ : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2v : IsOnConic M ![0, 0, 1])
    {q₁ q₂ q₃ : Fin 3 → K}
    (hq₁ : IsOnConic M q₁) (hq₂ : IsOnConic M q₂) (hq₃ : IsOnConic M q₃) :
    Matrix.det ![steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₁,
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₂,
      steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₃] = 0 := by
  let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
  let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
  let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
  have hdet_eq := det_of_isOnConic_standard_vertices hMsym h0 h1 h2v
  have hM12 : M 1 2 ≠ 0 := fun h ↦ hMdet (by rw [hdet_eq, h]; ring)
  have hl_ne : steinerDiagImageLine α β γ M ≠ 0 := fun h ↦
    mul_ne_zero (mul_ne_zero hβ hγ) hM12 (congrFun h 0)
  exact det_eq_zero_of_dotProduct_line_eq_zero_field hl_ne
    ((dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hMsym h0 h1 h2v q₁).mpr hq₁)
    ((dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hMsym h0 h1 h2v q₂).mpr hq₂)
    ((dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hMsym h0 h1 h2v q₃).mpr hq₃)

/-- **Observation (4) — Steiner Correspondence Preserves Pencil Involution Pairs**
(`hagge_en.tex`, Section 3, line 109):
For six points `q₁, q'₁, q₂, q'₂, q₃, q'₃` not lying on the side line `e₁e₂` opposite to `e₀`
(`q 0 ≠ 0`) and `β, γ ≠ 0`, their Steiner images form pencil involution pairs from `e₀` if and
only if the six points themselves form pencil involution pairs from `e₀`. -/
theorem arePencilInvolutionPairs_steinerCorrespondence_diagonal_iff
    {d₁ d₂ q₁ q'₁ q₂ q'₂ q₃ q'₃ : Fin 3 → K}
    (hβ : d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0 ≠ 0)
    (hγ : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0)
    (hq₁ : q₁ 0 ≠ 0) (hq'₁ : q'₁ 0 ≠ 0)
    (hq₂ : q₂ 0 ≠ 0) (hq'₂ : q'₂ 0 ≠ 0)
    (hq₃ : q₃ 0 ≠ 0) (hq'₃ : q'₃ 0 ≠ 0) :
    ArePencilInvolutionPairs ![1, 0, 0]
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₁)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q'₁)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₂)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q'₂)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q₃)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) q'₃) ↔
    ArePencilInvolutionPairs ![1, 0, 0] q₁ q'₁ q₂ q'₂ q₃ q'₃ := by
  rw [arePencilInvolutionPairs_iff, arePencilInvolutionPairs_iff]
  simp only [det_e0_steinerCorrespondence_diagonal]
  set β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
  set γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
  have hcoef :
      (β ^ 4 * γ ^ 4 * q₁ 0 * q'₁ 0 * q₂ 0 * q'₂ 0 * q₃ 0 ^ 2 * q'₃ 0 ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 4 hβ) (pow_ne_zero 4 hγ)) hq₁) hq'₁) hq₂) hq'₂)
      (pow_ne_zero 2 hq₃)) (pow_ne_zero 2 hq'₃)
  have hfac :
      (-β * γ * q₁ 0 * q₃ 0 * Matrix.det ![![1, 0, 0], q₁, q₃]) *
      (-β * γ * q₂ 0 * q'₃ 0 * Matrix.det ![![1, 0, 0], q₂, q'₃]) *
      ((-β * γ * q'₁ 0 * q₃ 0 * Matrix.det ![![1, 0, 0], q'₁, q₃]) *
        (-β * γ * q'₂ 0 * q'₃ 0 * Matrix.det ![![1, 0, 0], q'₂, q'₃])) -
      (-β * γ * q₁ 0 * q'₃ 0 * Matrix.det ![![1, 0, 0], q₁, q'₃]) *
      (-β * γ * q₂ 0 * q₃ 0 * Matrix.det ![![1, 0, 0], q₂, q₃]) *
      ((-β * γ * q'₁ 0 * q'₃ 0 * Matrix.det ![![1, 0, 0], q'₁, q'₃]) *
        (-β * γ * q'₂ 0 * q₃ 0 * Matrix.det ![![1, 0, 0], q'₂, q₃])) =
      (β ^ 4 * γ ^ 4 * q₁ 0 * q'₁ 0 * q₂ 0 * q'₂ 0 * q₃ 0 ^ 2 * q'₃ 0 ^ 2) *
        (Matrix.det ![![1, 0, 0], q₁, q₃] * Matrix.det ![![1, 0, 0], q₂, q'₃] *
          (Matrix.det ![![1, 0, 0], q'₁, q₃] * Matrix.det ![![1, 0, 0], q'₂, q'₃]) -
        Matrix.det ![![1, 0, 0], q₁, q'₃] * Matrix.det ![![1, 0, 0], q₂, q₃] *
          (Matrix.det ![![1, 0, 0], q'₁, q'₃] * Matrix.det ![![1, 0, 0], q'₂, q₃])) := by ring
  constructor
  · intro h
    have hsub := sub_eq_zero.mpr h
    rw [hfac] at hsub
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hcoef)
  · intro h
    exact sub_eq_zero.mp (by
      linear_combination hfac +
        (β ^ 4 * γ ^ 4 * q₁ 0 * q'₁ 0 * q₂ 0 * q'₂ 0 * q₃ 0 ^ 2 * q'₃ 0 ^ 2) *
          sub_eq_zero.mpr h)

end FieldSteiner

section ErrataCounterexampleObservation3

/-- **Counterexample for `README.md#formalization-notes` Item 1** (`hagge_en.tex`, Section 3,
Observation (3),
line 107, `arXiv:2311.15645v1`):
The italicized sentence in Observation (3) states that *"the image of a conic passing through a
vertex of `Δ` is a line"*, whereas a conic must pass through **all three vertices** of `Δ` (as in
`dotProduct_steinerDiagImageLine_eq_zero_iff` and
`det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic`, and as satisfied by all four conics
`Σ`, `BCDEF`, `ACDEF`, `ABDEF` in Theorem 2) for its Steiner image to be a line.
Concretely, over `ℚ` with standard self-polar triangle `Δ = {e₀, e₁, e₂}` and diagonal conics
`M₁ = diag(1, 1, 1)`, `M₂ = diag(1, 2, -1)` (`α = -3`, `β = 2`, `γ = 1`), the nondegenerate
symmetric conic `M`: `y^2 + z^2 - 2 y z - 2 z x = 0` passes through the vertex `e₀ = (1, 0, 0)` of
`Δ`, yet the three points `P₁ = (2, 3, 1)`, `P₂ = (1, 4, 2)`, `P₃ = (8, 5, 1)` on `M` (all off
the side lines of `Δ`) have non-collinear Steiner images `S(P₁), S(P₂), S(P₃)`
(`Matrix.det ![S(P₁), S(P₂), S(P₃)] = 792 ≠ 0`). -/
theorem not_collinear_steinerCorrespondence_conic_through_one_vertex_rat :
    let d₁ : Fin 3 → ℚ := ![1, 1, 1]
    let d₂ : Fin 3 → ℚ := ![1, 2, -1]
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of ![![0, 0, -1], ![0, 1, -1], ![-1, -1, 1]]
    let P₁ : Fin 3 → ℚ := ![2, 3, 1]
    let P₂ : Fin 3 → ℚ := ![1, 4, 2]
    let P₃ : Fin 3 → ℚ := ![8, 5, 1]
    IsSelfPolarTriangle (Matrix.diagonal d₁) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ∧
    IsSelfPolarTriangle (Matrix.diagonal d₂) ![1, 0, 0] ![0, 1, 0] ![0, 0, 1] ∧
    (Matrix.diagonal d₁).det ≠ 0 ∧ (Matrix.diagonal d₂).det ≠ 0 ∧
    M.IsSymm ∧ M.det ≠ 0 ∧
    IsOnConic M ![1, 0, 0] ∧
    IsOnConic M P₁ ∧ IsOnConic M P₂ ∧ IsOnConic M P₃ ∧
    ¬ AreCollinear
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) P₁)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) P₂)
      (steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂) P₃) := by
  dsimp only
  refine ⟨isSelfPolarTriangle_diagonal _, isSelfPolarTriangle_diagonal _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three]
  · rw [Matrix.det_diagonal]; simp [Fin.prod_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [det_fin_three]; simp [Matrix.of_apply, Matrix.cons_val]
  · simp [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]
  · simp [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]
    norm_num

end ErrataCounterexampleObservation3

end Papers.arxiv_2311_15645
