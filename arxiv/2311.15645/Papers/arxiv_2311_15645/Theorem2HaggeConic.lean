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

public import Papers.arxiv_2311_15645.SteinerCorrespondence
public import Papers.arxiv_2311_15645.Theorem1Inversion

/-!
# Theorem 2: Projective Hagge Conic Configurations via the Steiner Correspondence

This module formalizes the complete synthetic proof of Theorem 2 from Section 1 (lines 65–75) and
Section 3 (line 113) of Zoltán Szilasi, *"Hagge configurations and a projective generalization of
inversion"* (`arXiv:2311.15645v1`):

* **Theorem 2 in any Pappian Projective Plane Satisfying Fano's Axiom**
  (`theorem2_hagge_conic_reference_frame`, `theorem2_hagge_conic_pappian`):
  Over any commutative field `K` with `(2 : K) ≠ 0`, given a triangle `ABC`, non-collinear points
  `D, E, F` none of which lies on a side line of `ABC`, a nondegenerate conic `Σ` passing through
  `D, E, F` (and distinct from the conics `BCDEF`, `ACDEF`, `ABDEF`), if `Σ \ {D, E, F}` meets the
  conics `BCDEF`, `ACDEF`, `ABDEF` at `U, V, W` and `Σ \ {D}` meets the lines `AD`, `BD`, `CD` at
  `X, Y, Z`, then the lines `UX`, `VY`, `WZ` are concurrent.
* **Theorem 2 in the Euclidean Plane** (`theorem2_hagge_conic_euclidean`):
  Specialization of Theorem 2 to `EuclideanSpace ℝ (Fin 2)` via `affineToProj`.
* **Deduction of Theorem 1 from Theorem 2 via Circular Points at Infinity**
  (`circularPointPos`, `circularPointNeg`, `isOnConic_complexSphereConicMatrix_circularPoints`,
  `det_complexAffineToProj_circularPoints`, `theorem1_from_theorem2_via_circularPoints`;
  `hagge_en.tex`, Section 1, line 74):
  Every Euclidean circle conic passes through the circular points at infinity
  `E = (1, i, 0)` and `F = (1, -i, 0)` in `ℙ²(ℂ)`, yielding a direct proof of Theorem 1 from
  Theorem 2 over `ℂ`.
* **Concrete Non-Vacuity Witness and Errata Witness**
  (`theorem2_hagge_conic_and_errata_line113_witness_rat`):
  Explicit non-degenerate rational Theorem 2 configuration in `ℙ²(ℚ)` whose three pairwise distinct
  chord lines `UX`, `VY`, `WZ` concur at `(44, 25, 8)`, and where the Steiner images satisfy
  `AreCollinear U' B' C'` and `AreCollinear V' A' C'` while `¬ AreCollinear U' A' C'` and
  `¬ AreCollinear V' B' C'`.
-/

public section

namespace Papers.arxiv_2311_15645

open Matrix EuclideanGeometry
open scoped Matrix EuclideanSpace

section ConicRegularLocusLemmas

variable {K : Type*} [Field K]

/-- If a point `q` lies on a nondegenerate symmetric conic `M` passing through the standard
vertices `e₀ = (1, 0, 0)`, `e₁ = (0, 1, 0)`, `e₂ = (0, 0, 1)` over a field with `(2 : K) ≠ 0`, and
`q` is projectively distinct from `e₁` and `e₂` (`q ⨯₃ ![0, 1, 0] ≠ 0` and `q ⨯₃ ![0, 0, 1] ≠ 0`),
then `q 0 ≠ 0` (i.e. `q` does not lie on the side line `e₁e₂`). -/
theorem coord0_ne_zero_of_isOnConic_standard_vertices (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2v : IsOnConic M ![0, 0, 1])
    {q : Fin 3 → K} (hq : IsOnConic M q)
    (hq1 : q ⨯₃ ![0, 1, 0] ≠ 0) (hq2 : q ⨯₃ ![0, 0, 1] ≠ 0) :
    q 0 ≠ 0 := by
  intro hq0
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2v
  have hdet_eq := det_of_isOnConic_standard_vertices hMsym h0 h1 h2v
  have hM12 : M 1 2 ≠ 0 := fun h ↦ hMdet (by rw [hdet_eq, h]; ring)
  rw [isOnConic_iff] at hq
  simp only [mulVec, dotProduct, Fin.sum_univ_three] at hq
  rw [hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2, hq0] at hq
  have hprod : (2 * M 1 2) * (q 1 * q 2) = 0 := by linear_combination hq
  have hq12 : q 1 * q 2 = 0 := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h2 hM12)
  rcases mul_eq_zero.mp hq12 with hq1_0 | hq2_0
  · exact hq2 (by ext i; fin_cases i <;> simp [cross_apply, hq0, hq1_0])
  · exact hq1 (by ext i; fin_cases i <;> simp [cross_apply, hq0, hq2_0])

/-- If `q` lies on a nondegenerate symmetric conic `M` passing through `e₀, e₁, e₂` and is
projectively distinct from `e₀, e₁, e₂`, then all three coordinates `q 0, q 1, q 2` are nonzero
(i.e. `q` lies off all three side lines of `Δ`). -/
theorem coords_ne_zero_of_isOnConic_standard_vertices (h2 : (2 : K) ≠ 0)
    {M : Matrix (Fin 3) (Fin 3) K} (hMsym : M.IsSymm) (hMdet : M.det ≠ 0)
    (h0 : IsOnConic M ![1, 0, 0]) (h1 : IsOnConic M ![0, 1, 0]) (h2v : IsOnConic M ![0, 0, 1])
    {q : Fin 3 → K} (hq : IsOnConic M q)
    (hq0 : q ⨯₃ ![1, 0, 0] ≠ 0) (hq1 : q ⨯₃ ![0, 1, 0] ≠ 0) (hq2 : q ⨯₃ ![0, 0, 1] ≠ 0) :
    q 0 ≠ 0 ∧ q 1 ≠ 0 ∧ q 2 ≠ 0 := by
  have hc0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hMsym hMdet h0 h1 h2v hq hq1 hq2
  have hs : ∀ i j, M j i = M i j := fun i j ↦ congrFun (congrFun hMsym i) j
  have hM00 : M 0 0 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h0
  have hM11 : M 1 1 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h1
  have hM22 : M 2 2 = 0 := by
    simpa [isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three] using h2v
  have hdet_eq := det_of_isOnConic_standard_vertices hMsym h0 h1 h2v
  have hM02 : M 0 2 ≠ 0 := fun h ↦ hMdet (by rw [hdet_eq, h]; ring)
  have hM01 : M 0 1 ≠ 0 := fun h ↦ hMdet (by rw [hdet_eq, h]; ring)
  rw [isOnConic_iff] at hq
  simp only [mulVec, dotProduct, Fin.sum_univ_three] at hq
  rw [hM00, hM11, hM22, hs 0 1, hs 0 2, hs 1 2] at hq
  refine ⟨hc0, fun hc1 ↦ ?_, fun hc2 ↦ ?_⟩
  · rw [hc1] at hq
    have hprod : (2 * M 0 2 * q 0) * q 2 = 0 := by linear_combination hq
    have hc2 : q 2 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero h2 hM02) hc0)
    exact hq0 (by ext i; fin_cases i <;> simp [cross_apply, hc1, hc2])
  · rw [hc2] at hq
    have hprod : (2 * M 0 1 * q 0) * q 1 = 0 := by linear_combination hq
    have hc1 : q 1 = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero h2 hM01) hc0)
    exact hq0 (by ext i; fin_cases i <;> simp [cross_apply, hc1, hc2])

/-- If `A` has `A 1 ≠ 0` and `A 2 ≠ 0` (off the side lines through `e₀ = (1, 0, 0)`), and `X` lies
on the line `e₀ A` (`Matrix.det ![![1, 0, 0], A, X] = 0`) with `X ⨯₃ ![1, 0, 0] ≠ 0`, then `X` is
automatically projectively distinct from `e₁ = (0, 1, 0)` and `e₂ = (0, 0, 1)`. -/
theorem crossProduct_e1_e2_ne_zero_of_collinear_e0 {A X : Fin 3 → K}
    (hA1 : A 1 ≠ 0) (hA2 : A 2 ≠ 0)
    (hcol : Matrix.det ![![1, 0, 0], A, X] = 0) (hX0 : X ⨯₃ ![1, 0, 0] ≠ 0) :
    X ⨯₃ ![0, 1, 0] ≠ 0 ∧ X ⨯₃ ![0, 0, 1] ≠ 0 := by
  rw [det_row3] at hcol
  simp only [Matrix.cons_val] at hcol
  have hrel : A 1 * X 2 = A 2 * X 1 := by linear_combination hcol
  have hX1 : X 1 ≠ 0 := fun h1 ↦ by
    have h2 : X 2 = 0 :=
      (mul_eq_zero.mp (by rw [h1, mul_zero] at hrel; exact hrel)).resolve_left hA1
    exact hX0 (by ext i; fin_cases i <;> simp [cross_apply, h1, h2])
  have hX2 : X 2 ≠ 0 := fun h2 ↦ by
    have h1 : X 1 = 0 :=
      (mul_eq_zero.mp (by rw [h2, mul_zero] at hrel; exact hrel.symm)).resolve_left hA2
    exact hX0 (by ext i; fin_cases i <;> simp [cross_apply, h1, h2])
  refine ⟨fun h ↦ hX2 ?_, fun h ↦ hX1 ?_⟩
  · have := congrFun h 0
    simp only [cross_apply, Matrix.cons_val, Pi.zero_apply] at this
    linear_combination -this
  · have := congrFun h 0
    simp only [cross_apply, Matrix.cons_val, Pi.zero_apply] at this
    linear_combination this

end ConicRegularLocusLemmas

section Theorem2Proof

variable {K : Type*} [Field K]

/-- **Theorem 2 in the Reference Self-Polar Frame `Δ = (e₀, e₁, e₂)`** (`hagge_en.tex`, Section 3,
line 113):
Formalizes the Section 3 Steiner-correspondence proof of Theorem 2 in coordinates where
`D = (1, 0, 0)`, `E = (0, 1, 0)`, `F = (0, 0, 1)`. -/
theorem theorem2_hagge_conic_reference_frame (h2 : (2 : K) ≠ 0)
    {A B C U V W X Y Z : Fin 3 → K}
    {M_Sigma M_BCD M_ACD M_ABD : Matrix (Fin 3) (Fin 3) K}
    (hABD : Matrix.det ![A, B, ![1, 0, 0]] ≠ 0)
    (hBCD : Matrix.det ![B, C, ![1, 0, 0]] ≠ 0)
    (hCAD : Matrix.det ![C, A, ![1, 0, 0]] ≠ 0)
    (hABE : Matrix.det ![A, B, ![0, 1, 0]] ≠ 0)
    (hBCE : Matrix.det ![B, C, ![0, 1, 0]] ≠ 0)
    (hABF : Matrix.det ![A, B, ![0, 0, 1]] ≠ 0)
    (hBCF : Matrix.det ![B, C, ![0, 0, 1]] ≠ 0)
    (hSig_sym : M_Sigma.IsSymm) (hSig_det : M_Sigma.det ≠ 0)
    (hSig_D : IsOnConic M_Sigma ![1, 0, 0])
    (hSig_E : IsOnConic M_Sigma ![0, 1, 0])
    (hSig_F : IsOnConic M_Sigma ![0, 0, 1])
    (hSig_U : IsOnConic M_Sigma U) (hSig_V : IsOnConic M_Sigma V) (hSig_W : IsOnConic M_Sigma W)
    (hSig_X : IsOnConic M_Sigma X) (hSig_Y : IsOnConic M_Sigma Y) (hSig_Z : IsOnConic M_Sigma Z)
    (hUD : U ⨯₃ ![1, 0, 0] ≠ 0) (hUE : U ⨯₃ ![0, 1, 0] ≠ 0) (hUF : U ⨯₃ ![0, 0, 1] ≠ 0)
    (hVD : V ⨯₃ ![1, 0, 0] ≠ 0) (hVE : V ⨯₃ ![0, 1, 0] ≠ 0) (hVF : V ⨯₃ ![0, 0, 1] ≠ 0)
    (hWD : W ⨯₃ ![1, 0, 0] ≠ 0) (hWE : W ⨯₃ ![0, 1, 0] ≠ 0) (hWF : W ⨯₃ ![0, 0, 1] ≠ 0)
    (hXD : X ⨯₃ ![1, 0, 0] ≠ 0) (hYD : Y ⨯₃ ![1, 0, 0] ≠ 0) (hZD : Z ⨯₃ ![1, 0, 0] ≠ 0)
    (hBCD_sym : M_BCD.IsSymm) (hBCD_det : M_BCD.det ≠ 0)
    (hBCD_B : IsOnConic M_BCD B) (hBCD_C : IsOnConic M_BCD C) (hBCD_U : IsOnConic M_BCD U)
    (hBCD_D : IsOnConic M_BCD ![1, 0, 0])
    (hBCD_E : IsOnConic M_BCD ![0, 1, 0])
    (hBCD_F : IsOnConic M_BCD ![0, 0, 1])
    (hACD_sym : M_ACD.IsSymm) (hACD_det : M_ACD.det ≠ 0)
    (hACD_A : IsOnConic M_ACD A) (hACD_C : IsOnConic M_ACD C) (hACD_V : IsOnConic M_ACD V)
    (hACD_D : IsOnConic M_ACD ![1, 0, 0])
    (hACD_E : IsOnConic M_ACD ![0, 1, 0])
    (hACD_F : IsOnConic M_ACD ![0, 0, 1])
    (hABD_sym : M_ABD.IsSymm) (hABD_det : M_ABD.det ≠ 0)
    (hABD_A : IsOnConic M_ABD A) (hABD_B : IsOnConic M_ABD B) (hABD_W : IsOnConic M_ABD W)
    (hABD_D : IsOnConic M_ABD ![1, 0, 0])
    (hABD_E : IsOnConic M_ABD ![0, 1, 0])
    (hABD_F : IsOnConic M_ABD ![0, 0, 1])
    (hADX : Matrix.det ![A, ![1, 0, 0], X] = 0)
    (hBDY : Matrix.det ![B, ![1, 0, 0], Y] = 0)
    (hCDZ : Matrix.det ![C, ![1, 0, 0], Z] = 0)
    (hnotBC : ¬ (IsOnConic M_Sigma B ∧ IsOnConic M_Sigma C))
    (hnotAC : ¬ (IsOnConic M_Sigma A ∧ IsOnConic M_Sigma C))
    (hnotAB : ¬ (IsOnConic M_Sigma A ∧ IsOnConic M_Sigma B)) :
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) := by
  let D : Fin 3 → K := ![1, 0, 0]
  let E : Fin 3 → K := ![0, 1, 0]
  let F : Fin 3 → K := ![0, 0, 1]
  have hcross_ne_of_det : ∀ {u v w : Fin 3 → K}, Matrix.det ![u, v, w] ≠ 0 →
      u ⨯₃ w ≠ 0 ∧ v ⨯₃ w ≠ 0 := fun {u v w} hdet ↦ by
    refine ⟨fun h ↦ hdet ?_, fun h ↦ hdet ?_⟩
    · have : Matrix.det ![u, v, w] = -dotProduct v (u ⨯₃ w) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero, neg_zero]
    · have : Matrix.det ![u, v, w] = dotProduct u (v ⨯₃ w) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero]
  have hAD : A ⨯₃ D ≠ 0 := (hcross_ne_of_det hABD).1
  have hBD : B ⨯₃ D ≠ 0 := (hcross_ne_of_det hABD).2
  have hCD : C ⨯₃ D ≠ 0 := (hcross_ne_of_det hBCD).2
  have hAE : A ⨯₃ E ≠ 0 := (hcross_ne_of_det hABE).1
  have hBE : B ⨯₃ E ≠ 0 := (hcross_ne_of_det hABE).2
  have hCE : C ⨯₃ E ≠ 0 := (hcross_ne_of_det hBCE).2
  have hAF : A ⨯₃ F ≠ 0 := (hcross_ne_of_det hABF).1
  have hBF : B ⨯₃ F ≠ 0 := (hcross_ne_of_det hABF).2
  have hCF : C ⨯₃ F ≠ 0 := (hcross_ne_of_det hBCF).2
  obtain ⟨hA0, hA1, hA2⟩ := coords_ne_zero_of_isOnConic_standard_vertices h2 hABD_sym hABD_det
    hABD_D hABD_E hABD_F hABD_A hAD hAE hAF
  obtain ⟨hB0, hB1, hB2⟩ := coords_ne_zero_of_isOnConic_standard_vertices h2 hBCD_sym hBCD_det
    hBCD_D hBCD_E hBCD_F hBCD_B hBD hBE hBF
  obtain ⟨hC0, hC1, hC2⟩ := coords_ne_zero_of_isOnConic_standard_vertices h2 hBCD_sym hBCD_det
    hBCD_D hBCD_E hBCD_F hBCD_C hCD hCE hCF
  have hU0 : U 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_U hUE hUF
  have hV0 : V 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_V hVE hVF
  have hW0 : W 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_W hWE hWF
  have hDAX_det : Matrix.det ![D, A, X] = 0 := by
    rw [det_row3] at hADX ⊢; linear_combination -hADX
  have hDBY_det : Matrix.det ![D, B, Y] = 0 := by
    rw [det_row3] at hBDY ⊢; linear_combination -hBDY
  have hDCZ_det : Matrix.det ![D, C, Z] = 0 := by
    rw [det_row3] at hCDZ ⊢; linear_combination -hCDZ
  obtain ⟨hXE, hXF⟩ := crossProduct_e1_e2_ne_zero_of_collinear_e0 hA1 hA2 hDAX_det hXD
  obtain ⟨hYE, hYF⟩ := crossProduct_e1_e2_ne_zero_of_collinear_e0 hB1 hB2 hDBY_det hYD
  obtain ⟨hZE, hZF⟩ := crossProduct_e1_e2_ne_zero_of_collinear_e0 hC1 hC2 hDCZ_det hZD
  have hX0 : X 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_X hXE hXF
  have hY0 : Y 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_Y hYE hYF
  have hZ0 : Z 0 ≠ 0 := coord0_ne_zero_of_isOnConic_standard_vertices h2 hSig_sym hSig_det
    hSig_D hSig_E hSig_F hSig_Z hZE hZF
  let d₁ : Fin 3 → K := ![1, 1, 0]
  let d₂ : Fin 3 → K := ![0, -1, 1]
  have hα : d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2 ≠ 0 := by simp [d₁, d₂]
  have hβ : d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0 ≠ 0 := by simp [d₁, d₂]
  have hγ : d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1 ≠ 0 := by simp [d₁, d₂]
  let S := steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂)
  let A' := S A; let B' := S B; let C' := S C
  let U' := S U; let V' := S V; let W' := S W
  let X' := S X; let Y' := S Y; let Z' := S Z
  let α := d₁ 1 * d₂ 2 - d₂ 1 * d₁ 2
  let β := d₁ 2 * d₂ 0 - d₂ 2 * d₁ 0
  let γ := d₁ 0 * d₂ 1 - d₂ 0 * d₁ 1
  let l := steinerDiagImageLine α β γ M_Sigma
  have hSig_det_eq := det_of_isOnConic_standard_vertices hSig_sym hSig_D hSig_E hSig_F
  have hM12 : M_Sigma 1 2 ≠ 0 := fun h ↦ hSig_det (by rw [hSig_det_eq, h]; ring)
  have hlD : dotProduct l D ≠ 0 := by
    change dotProduct (steinerDiagImageLine α β γ M_Sigma) ![1, 0, 0] ≠ 0
    simp only [steinerDiagImageLine_def, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
      mul_one, mul_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero hβ hγ) hM12
  have hlU : dotProduct l U' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F U).mpr hSig_U
  have hlV : dotProduct l V' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F V).mpr hSig_V
  have hlW : dotProduct l W' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F W).mpr hSig_W
  have hlX : dotProduct l X' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F X).mpr hSig_X
  have hlY : dotProduct l Y' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F Y).mpr hSig_Y
  have hlZ : dotProduct l Z' = 0 :=
    (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
      hSig_D hSig_E hSig_F Z).mpr hSig_Z
  have hBCU : Matrix.det ![B', C', U'] = 0 :=
    det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic h2 hα hβ hγ hBCD_sym hBCD_det
      hBCD_D hBCD_E hBCD_F hBCD_B hBCD_C hBCD_U
  have hACV : Matrix.det ![A', C', V'] = 0 :=
    det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic h2 hα hβ hγ hACD_sym hACD_det
      hACD_D hACD_E hACD_F hACD_A hACD_C hACD_V
  have hABW : Matrix.det ![A', B', W'] = 0 :=
    det_steinerCorrespondence_diagonal_eq_zero_of_isOnConic h2 hα hβ hγ hABD_sym hABD_det
      hABD_D hABD_E hABD_F hABD_A hABD_B hABD_W
  have hDAX' : Matrix.det ![D, A', X'] = 0 :=
    det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear d₁ d₂ A X hDAX_det
  have hDBY' : Matrix.det ![D, B', Y'] = 0 :=
    det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear d₁ d₂ B Y hDBY_det
  have hDCZ' : Matrix.det ![D, C', Z'] = 0 :=
    det_e0_steinerCorrespondence_diagonal_eq_zero_of_collinear d₁ d₂ C Z hDCZ_det
  have hDBC_ne : Matrix.det ![D, B, C] ≠ 0 := fun h0 ↦ hBCD (by
    rw [det_row3] at h0 ⊢; linear_combination h0)
  have hDCA_ne : Matrix.det ![D, C, A] ≠ 0 := fun h0 ↦ hCAD (by
    rw [det_row3] at h0 ⊢; linear_combination h0)
  have hDAB_ne : Matrix.det ![D, A, B] ≠ 0 := fun h0 ↦ hABD (by
    rw [det_row3] at h0 ⊢; linear_combination h0)
  have hdetDBC' : Matrix.det ![D, B', C'] ≠ 0 := by
    rw [det_e0_steinerCorrespondence_diagonal]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) hγ) hB0) hC0)
      hDBC_ne
  have hdetDCA' : Matrix.det ![D, C', A'] ≠ 0 := by
    rw [det_e0_steinerCorrespondence_diagonal]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) hγ) hC0) hA0)
      hDCA_ne
  have hdetDAB' : Matrix.det ![D, A', B'] ≠ 0 := by
    rw [det_e0_steinerCorrespondence_diagonal]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hβ) hγ) hA0) hB0)
      hDAB_ne
  have hcross_ne_of_det3 : ∀ {u v w : Fin 3 → K}, Matrix.det ![u, v, w] ≠ 0 →
      v ⨯₃ w ≠ 0 ∧ u ⨯₃ v ≠ 0 := fun {u v w} hdet ↦ by
    refine ⟨fun h ↦ hdet ?_, fun h ↦ hdet ?_⟩
    · have : Matrix.det ![u, v, w] = dotProduct u (v ⨯₃ w) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero]
    · have : Matrix.det ![u, v, w] = dotProduct w (u ⨯₃ v) := by
        rw [det_row3]; simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring
      rw [this, h, dotProduct_zero]
  have hBCl : (B' ⨯₃ C') ⨯₃ l ≠ 0 := by
    refine double_cross_line_ne_zero (hcross_ne_of_det3 hdetDBC').1 ?_
    by_contra hboth; push Not at hboth
    exact hnotBC
      ⟨(dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F B).mp hboth.1,
       (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F C).mp hboth.2⟩
  have hACl : (A' ⨯₃ C') ⨯₃ l ≠ 0 := by
    have hAC_ne : A' ⨯₃ C' ≠ 0 := fun h0 ↦ (hcross_ne_of_det3 hdetDCA').1 (by
      have hswap : C' ⨯₃ A' = -(A' ⨯₃ C') := by
        ext i; fin_cases i <;> simp [cross_apply] <;> ring
      rw [hswap, h0, neg_zero])
    refine double_cross_line_ne_zero hAC_ne ?_
    by_contra hboth; push Not at hboth
    exact hnotAC
      ⟨(dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F A).mp hboth.1,
       (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F C).mp hboth.2⟩
  have hABl : (A' ⨯₃ B') ⨯₃ l ≠ 0 := by
    refine double_cross_line_ne_zero (hcross_ne_of_det3 hdetDAB').1 ?_
    by_contra hboth; push Not at hboth
    exact hnotAB
      ⟨(dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F A).mp hboth.1,
       (dotProduct_steinerDiagImageLine_eq_zero_iff h2 hα hβ hγ hSig_sym
          hSig_D hSig_E hSig_F B).mp hboth.2⟩
  have hDAl : (D ⨯₃ A') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det3 hdetDAB').2 (Or.inl hlD)
  have hDBl : (D ⨯₃ B') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det3 hdetDBC').2 (Or.inl hlD)
  have hDCl : (D ⨯₃ C') ⨯₃ l ≠ 0 :=
    double_cross_line_ne_zero (hcross_ne_of_det3 hdetDCA').2 (Or.inl hlD)
  have hinv_line : ArePencilInvolutionPairs D U' X' V' Y' W' Z' :=
    desargues_involution_theorem hBCl hACl hABl hDAl hDBl hDCl
      hlU hlV hlW hlX hlY hlZ hBCU hACV hABW hDAX' hDBY' hDCZ'
  have hinv_conic : ArePencilInvolutionPairs D U X V Y W Z :=
    (arePencilInvolutionPairs_steinerCorrespondence_diagonal_iff
      hβ hγ hU0 hX0 hV0 hY0 hW0 hZ0).mp hinv_line
  exact concurrent_chords_of_conic_involution h2 hSig_sym hSig_det
    hSig_D hSig_U hSig_V hSig_W hSig_X hSig_Y hSig_Z
    hUD hVD hWD hXD hYD hZD hinv_conic

/-- **Theorem 2 in Any Pappian Projective Plane Satisfying Fano's Axiom** (`hagge_en.tex`,
Theorem 2, lines 65–67, line 74, and Section 3, line 113):
Let `ABC` be a triangle in `ℙ²(K)` over a commutative field `K` with `(2 : K) ≠ 0`, and let
`D, E, F` be non-collinear points (`det[D, E, F] ≠ 0`), none of which lies on a side line of `ABC`.
If a nondegenerate conic `Σ` passes through `D, E, F` (and is distinct from the conics
`BCDEF`, `ACDEF`, `ABDEF`), meets `BCDEF`, `ACDEF`, `ABDEF` at `U, V, W` outside `{D, E, F}`, and
meets the lines `AD`, `BD`, `CD` at `X, Y, Z` outside `{D}`, then the lines `UX`, `VY`, `WZ` are
concurrent. -/
theorem theorem2_hagge_conic_pappian (h2 : (2 : K) ≠ 0)
    {A B C D E F U V W X Y Z : Fin 3 → K}
    {M_Sigma M_BCD M_ACD M_ABD : Matrix (Fin 3) (Fin 3) K}
    (hDEF : Matrix.det ![D, E, F] ≠ 0)
    (hABD : Matrix.det ![A, B, D] ≠ 0)
    (hBCD : Matrix.det ![B, C, D] ≠ 0)
    (hCAD : Matrix.det ![C, A, D] ≠ 0)
    (hABE : Matrix.det ![A, B, E] ≠ 0)
    (hBCE : Matrix.det ![B, C, E] ≠ 0)
    (hABF : Matrix.det ![A, B, F] ≠ 0)
    (hBCF : Matrix.det ![B, C, F] ≠ 0)
    (hSig_sym : M_Sigma.IsSymm) (hSig_det : M_Sigma.det ≠ 0)
    (hSig_D : IsOnConic M_Sigma D) (hSig_E : IsOnConic M_Sigma E) (hSig_F : IsOnConic M_Sigma F)
    (hSig_U : IsOnConic M_Sigma U) (hSig_V : IsOnConic M_Sigma V) (hSig_W : IsOnConic M_Sigma W)
    (hSig_X : IsOnConic M_Sigma X) (hSig_Y : IsOnConic M_Sigma Y) (hSig_Z : IsOnConic M_Sigma Z)
    (hUD : U ⨯₃ D ≠ 0) (hUE : U ⨯₃ E ≠ 0) (hUF : U ⨯₃ F ≠ 0)
    (hVD : V ⨯₃ D ≠ 0) (hVE : V ⨯₃ E ≠ 0) (hVF : V ⨯₃ F ≠ 0)
    (hWD : W ⨯₃ D ≠ 0) (hWE : W ⨯₃ E ≠ 0) (hWF : W ⨯₃ F ≠ 0)
    (hXD : X ⨯₃ D ≠ 0) (hYD : Y ⨯₃ D ≠ 0) (hZD : Z ⨯₃ D ≠ 0)
    (hBCD_sym : M_BCD.IsSymm) (hBCD_det : M_BCD.det ≠ 0)
    (hBCD_B : IsOnConic M_BCD B) (hBCD_C : IsOnConic M_BCD C) (hBCD_U : IsOnConic M_BCD U)
    (hBCD_D : IsOnConic M_BCD D) (hBCD_E : IsOnConic M_BCD E) (hBCD_F : IsOnConic M_BCD F)
    (hACD_sym : M_ACD.IsSymm) (hACD_det : M_ACD.det ≠ 0)
    (hACD_A : IsOnConic M_ACD A) (hACD_C : IsOnConic M_ACD C) (hACD_V : IsOnConic M_ACD V)
    (hACD_D : IsOnConic M_ACD D) (hACD_E : IsOnConic M_ACD E) (hACD_F : IsOnConic M_ACD F)
    (hABD_sym : M_ABD.IsSymm) (hABD_det : M_ABD.det ≠ 0)
    (hABD_A : IsOnConic M_ABD A) (hABD_B : IsOnConic M_ABD B) (hABD_W : IsOnConic M_ABD W)
    (hABD_D : IsOnConic M_ABD D) (hABD_E : IsOnConic M_ABD E) (hABD_F : IsOnConic M_ABD F)
    (hADX : Matrix.det ![A, D, X] = 0)
    (hBDY : Matrix.det ![B, D, Y] = 0)
    (hCDZ : Matrix.det ![C, D, Z] = 0)
    (hnotBC : ¬ (IsOnConic M_Sigma B ∧ IsOnConic M_Sigma C))
    (hnotAC : ¬ (IsOnConic M_Sigma A ∧ IsOnConic M_Sigma C))
    (hnotAB : ¬ (IsOnConic M_Sigma A ∧ IsOnConic M_Sigma B)) :
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) := by
  let S := frameMatrix D E F
  have hSdet : S.det ≠ 0 := by rw [frameMatrix_det]; exact hDEF
  have hSSinv : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hSdet)
  have hSinvS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hSdet)
  have hSp : ∀ p : Fin 3 → K, S.mulVec (S⁻¹.mulVec p) = p := fun p ↦ by
    rw [mulVec_mulVec, hSSinv, one_mulVec]
  have hSinv_D : S⁻¹.mulVec D = ![1, 0, 0] := by
    rw [← frameMatrix_mulVec_e0 D E F, mulVec_mulVec, hSinvS, one_mulVec]
  have hSinv_E : S⁻¹.mulVec E = ![0, 1, 0] := by
    rw [← frameMatrix_mulVec_e1 D E F, mulVec_mulVec, hSinvS, one_mulVec]
  have hSinv_F : S⁻¹.mulVec F = ![0, 0, 1] := by
    rw [← frameMatrix_mulVec_e2 D E F, mulVec_mulVec, hSinvS, one_mulVec]
  have hisSymm_conj : ∀ {M : Matrix (Fin 3) (Fin 3) K}, M.IsSymm → (Sᵀ * M * S).IsSymm :=
    fun {M} hM ↦ by
      rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, transpose_transpose, hM.eq]
      simp only [Matrix.mul_assoc]
  have hdet_conj : ∀ {M : Matrix (Fin 3) (Fin 3) K}, M.det ≠ 0 → (Sᵀ * M * S).det ≠ 0 :=
    fun {M} hM ↦ by
      simp only [Matrix.det_mul, Matrix.det_transpose]
      exact mul_ne_zero (mul_ne_zero hSdet hM) hSdet
  have hon_conj : ∀ (M : Matrix (Fin 3) (Fin 3) K) (p : Fin 3 → K),
      IsOnConic (Sᵀ * M * S) (S⁻¹.mulVec p) ↔ IsOnConic M p := fun M p ↦ by
    rw [← isOnConic_mulVec, hSp]
  have hdet_inv_ne : S⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hSdet
  have hdet3_ne : ∀ {p q r : Fin 3 → K}, Matrix.det ![p, q, r] ≠ 0 →
      Matrix.det ![S⁻¹.mulVec p, S⁻¹.mulVec q, S⁻¹.mulVec r] ≠ 0 := fun h ↦ by
    rw [det_mulVec_rows]; exact mul_ne_zero hdet_inv_ne h
  have hdet3_eq : ∀ {p q r : Fin 3 → K}, Matrix.det ![p, q, r] = 0 →
      Matrix.det ![S⁻¹.mulVec p, S⁻¹.mulVec q, S⁻¹.mulVec r] = 0 := fun h ↦ by
    rw [det_mulVec_rows, h, mul_zero]
  have hcross_inv_ne : ∀ {p q : Fin 3 → K}, p ⨯₃ q ≠ 0 →
      (S⁻¹.mulVec p) ⨯₃ (S⁻¹.mulVec q) ≠ 0 := fun {p q} hpq h0 ↦ by
    apply hpq
    rw [← hSp p, ← hSp q, crossProduct_mulVec, h0, mulVec_zero]
  have href := theorem2_hagge_conic_reference_frame h2
    (A := S⁻¹.mulVec A) (B := S⁻¹.mulVec B) (C := S⁻¹.mulVec C)
    (U := S⁻¹.mulVec U) (V := S⁻¹.mulVec V) (W := S⁻¹.mulVec W)
    (X := S⁻¹.mulVec X) (Y := S⁻¹.mulVec Y) (Z := S⁻¹.mulVec Z)
    (M_Sigma := Sᵀ * M_Sigma * S) (M_BCD := Sᵀ * M_BCD * S)
    (M_ACD := Sᵀ * M_ACD * S) (M_ABD := Sᵀ * M_ABD * S)
    (by rw [← hSinv_D]; exact hdet3_ne hABD)
    (by rw [← hSinv_D]; exact hdet3_ne hBCD)
    (by rw [← hSinv_D]; exact hdet3_ne hCAD)
    (by rw [← hSinv_E]; exact hdet3_ne hABE)
    (by rw [← hSinv_E]; exact hdet3_ne hBCE)
    (by rw [← hSinv_F]; exact hdet3_ne hABF)
    (by rw [← hSinv_F]; exact hdet3_ne hBCF)
    (hisSymm_conj hSig_sym) (hdet_conj hSig_det)
    (by rw [← hSinv_D, hon_conj]; exact hSig_D)
    (by rw [← hSinv_E, hon_conj]; exact hSig_E)
    (by rw [← hSinv_F, hon_conj]; exact hSig_F)
    ((hon_conj M_Sigma U).mpr hSig_U)
    ((hon_conj M_Sigma V).mpr hSig_V)
    ((hon_conj M_Sigma W).mpr hSig_W)
    ((hon_conj M_Sigma X).mpr hSig_X)
    ((hon_conj M_Sigma Y).mpr hSig_Y)
    ((hon_conj M_Sigma Z).mpr hSig_Z)
    (by rw [← hSinv_D]; exact hcross_inv_ne hUD)
    (by rw [← hSinv_E]; exact hcross_inv_ne hUE)
    (by rw [← hSinv_F]; exact hcross_inv_ne hUF)
    (by rw [← hSinv_D]; exact hcross_inv_ne hVD)
    (by rw [← hSinv_E]; exact hcross_inv_ne hVE)
    (by rw [← hSinv_F]; exact hcross_inv_ne hVF)
    (by rw [← hSinv_D]; exact hcross_inv_ne hWD)
    (by rw [← hSinv_E]; exact hcross_inv_ne hWE)
    (by rw [← hSinv_F]; exact hcross_inv_ne hWF)
    (by rw [← hSinv_D]; exact hcross_inv_ne hXD)
    (by rw [← hSinv_D]; exact hcross_inv_ne hYD)
    (by rw [← hSinv_D]; exact hcross_inv_ne hZD)
    (hisSymm_conj hBCD_sym) (hdet_conj hBCD_det)
    ((hon_conj M_BCD B).mpr hBCD_B) ((hon_conj M_BCD C).mpr hBCD_C) ((hon_conj M_BCD U).mpr hBCD_U)
    (by rw [← hSinv_D, hon_conj]; exact hBCD_D)
    (by rw [← hSinv_E, hon_conj]; exact hBCD_E)
    (by rw [← hSinv_F, hon_conj]; exact hBCD_F)
    (hisSymm_conj hACD_sym) (hdet_conj hACD_det)
    ((hon_conj M_ACD A).mpr hACD_A) ((hon_conj M_ACD C).mpr hACD_C) ((hon_conj M_ACD V).mpr hACD_V)
    (by rw [← hSinv_D, hon_conj]; exact hACD_D)
    (by rw [← hSinv_E, hon_conj]; exact hACD_E)
    (by rw [← hSinv_F, hon_conj]; exact hACD_F)
    (hisSymm_conj hABD_sym) (hdet_conj hABD_det)
    ((hon_conj M_ABD A).mpr hABD_A) ((hon_conj M_ABD B).mpr hABD_B) ((hon_conj M_ABD W).mpr hABD_W)
    (by rw [← hSinv_D, hon_conj]; exact hABD_D)
    (by rw [← hSinv_E, hon_conj]; exact hABD_E)
    (by rw [← hSinv_F, hon_conj]; exact hABD_F)
    (by rw [← hSinv_D]; exact hdet3_eq hADX)
    (by rw [← hSinv_D]; exact hdet3_eq hBDY)
    (by rw [← hSinv_D]; exact hdet3_eq hCDZ)
    (by rw [hon_conj, hon_conj]; exact hnotBC)
    (by rw [hon_conj, hon_conj]; exact hnotAC)
    (by rw [hon_conj, hon_conj]; exact hnotAB)
  have hUX : U ⨯₃ X = S.adjugateᵀ *ᵥ ((S⁻¹ *ᵥ U) ⨯₃ (S⁻¹ *ᵥ X)) := by
    conv_lhs => rw [← hSp U, ← hSp X]
    exact crossProduct_mulVec S (S⁻¹ *ᵥ U) (S⁻¹ *ᵥ X)
  have hVY : V ⨯₃ Y = S.adjugateᵀ *ᵥ ((S⁻¹ *ᵥ V) ⨯₃ (S⁻¹ *ᵥ Y)) := by
    conv_lhs => rw [← hSp V, ← hSp Y]
    exact crossProduct_mulVec S (S⁻¹ *ᵥ V) (S⁻¹ *ᵥ Y)
  have hWZ : W ⨯₃ Z = S.adjugateᵀ *ᵥ ((S⁻¹ *ᵥ W) ⨯₃ (S⁻¹ *ᵥ Z)) := by
    conv_lhs => rw [← hSp W, ← hSp Z]
    exact crossProduct_mulVec S (S⁻¹ *ᵥ W) (S⁻¹ *ᵥ Z)
  rw [areConcurrent_iff] at href ⊢
  rw [hUX, hVY, hWZ, det_mulVec_rows, href, mul_zero]

/-- **Theorem 2 in the Euclidean Plane** (`hagge_en.tex`, Theorem 2, lines 65–67):
Specialization of Theorem 2 to `EuclideanSpace ℝ (Fin 2)` via `affineToProj`. -/
theorem theorem2_hagge_conic_euclidean
    {A B C D E F U V W X Y Z : EuclideanSpace ℝ (Fin 2)}
    {M_Sigma M_BCD M_ACD M_ABD : Matrix (Fin 3) (Fin 3) ℝ}
    (hDEF : ¬ Collinear ℝ ({D, E, F} : Set (EuclideanSpace ℝ (Fin 2))))
    (hABD : ¬ Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCD : ¬ Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCAD : ¬ Collinear ℝ ({C, A, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hABE : ¬ Collinear ℝ ({A, B, E} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCE : ¬ Collinear ℝ ({B, C, E} : Set (EuclideanSpace ℝ (Fin 2))))
    (hABF : ¬ Collinear ℝ ({A, B, F} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCF : ¬ Collinear ℝ ({B, C, F} : Set (EuclideanSpace ℝ (Fin 2))))
    (hSig_sym : M_Sigma.IsSymm) (hSig_det : M_Sigma.det ≠ 0)
    (hSig_D : IsOnConic M_Sigma (affineToProj D))
    (hSig_E : IsOnConic M_Sigma (affineToProj E))
    (hSig_F : IsOnConic M_Sigma (affineToProj F))
    (hSig_U : IsOnConic M_Sigma (affineToProj U))
    (hSig_V : IsOnConic M_Sigma (affineToProj V))
    (hSig_W : IsOnConic M_Sigma (affineToProj W))
    (hSig_X : IsOnConic M_Sigma (affineToProj X))
    (hSig_Y : IsOnConic M_Sigma (affineToProj Y))
    (hSig_Z : IsOnConic M_Sigma (affineToProj Z))
    (hUD : U ≠ D) (hUE : U ≠ E) (hUF : U ≠ F)
    (hVD : V ≠ D) (hVE : V ≠ E) (hVF : V ≠ F)
    (hWD : W ≠ D) (hWE : W ≠ E) (hWF : W ≠ F)
    (hXD : X ≠ D) (hYD : Y ≠ D) (hZD : Z ≠ D)
    (hBCD_sym : M_BCD.IsSymm) (hBCD_det : M_BCD.det ≠ 0)
    (hBCD_B : IsOnConic M_BCD (affineToProj B))
    (hBCD_C : IsOnConic M_BCD (affineToProj C))
    (hBCD_U : IsOnConic M_BCD (affineToProj U))
    (hBCD_D : IsOnConic M_BCD (affineToProj D))
    (hBCD_E : IsOnConic M_BCD (affineToProj E))
    (hBCD_F : IsOnConic M_BCD (affineToProj F))
    (hACD_sym : M_ACD.IsSymm) (hACD_det : M_ACD.det ≠ 0)
    (hACD_A : IsOnConic M_ACD (affineToProj A))
    (hACD_C : IsOnConic M_ACD (affineToProj C))
    (hACD_V : IsOnConic M_ACD (affineToProj V))
    (hACD_D : IsOnConic M_ACD (affineToProj D))
    (hACD_E : IsOnConic M_ACD (affineToProj E))
    (hACD_F : IsOnConic M_ACD (affineToProj F))
    (hABD_sym : M_ABD.IsSymm) (hABD_det : M_ABD.det ≠ 0)
    (hABD_A : IsOnConic M_ABD (affineToProj A))
    (hABD_B : IsOnConic M_ABD (affineToProj B))
    (hABD_W : IsOnConic M_ABD (affineToProj W))
    (hABD_D : IsOnConic M_ABD (affineToProj D))
    (hABD_E : IsOnConic M_ABD (affineToProj E))
    (hABD_F : IsOnConic M_ABD (affineToProj F))
    (hADX : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBDY : Collinear ℝ ({B, D, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCDZ : Collinear ℝ ({C, D, Z} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnotBC : ¬ (IsOnConic M_Sigma (affineToProj B) ∧ IsOnConic M_Sigma (affineToProj C)))
    (hnotAC : ¬ (IsOnConic M_Sigma (affineToProj A) ∧ IsOnConic M_Sigma (affineToProj C)))
    (hnotAB : ¬ (IsOnConic M_Sigma (affineToProj A) ∧ IsOnConic M_Sigma (affineToProj B))) :
    AreConcurrent
      (affineToProj U ⨯₃ affineToProj X)
      (affineToProj V ⨯₃ affineToProj Y)
      (affineToProj W ⨯₃ affineToProj Z) :=
  theorem2_hagge_conic_pappian (two_ne_zero : (2 : ℝ) ≠ 0)
    (fun h ↦ hDEF ((affineToProj_det_eq_zero_iff_collinear D E F).mp h))
    (fun h ↦ hABD ((affineToProj_det_eq_zero_iff_collinear A B D).mp h))
    (fun h ↦ hBCD ((affineToProj_det_eq_zero_iff_collinear B C D).mp h))
    (fun h ↦ hCAD ((affineToProj_det_eq_zero_iff_collinear C A D).mp h))
    (fun h ↦ hABE ((affineToProj_det_eq_zero_iff_collinear A B E).mp h))
    (fun h ↦ hBCE ((affineToProj_det_eq_zero_iff_collinear B C E).mp h))
    (fun h ↦ hABF ((affineToProj_det_eq_zero_iff_collinear A B F).mp h))
    (fun h ↦ hBCF ((affineToProj_det_eq_zero_iff_collinear B C F).mp h))
    hSig_sym hSig_det hSig_D hSig_E hSig_F hSig_U hSig_V hSig_W hSig_X hSig_Y hSig_Z
    (affineToProj_crossProduct_ne_zero_of_ne hUD)
    (affineToProj_crossProduct_ne_zero_of_ne hUE)
    (affineToProj_crossProduct_ne_zero_of_ne hUF)
    (affineToProj_crossProduct_ne_zero_of_ne hVD)
    (affineToProj_crossProduct_ne_zero_of_ne hVE)
    (affineToProj_crossProduct_ne_zero_of_ne hVF)
    (affineToProj_crossProduct_ne_zero_of_ne hWD)
    (affineToProj_crossProduct_ne_zero_of_ne hWE)
    (affineToProj_crossProduct_ne_zero_of_ne hWF)
    (affineToProj_crossProduct_ne_zero_of_ne hXD)
    (affineToProj_crossProduct_ne_zero_of_ne hYD)
    (affineToProj_crossProduct_ne_zero_of_ne hZD)
    hBCD_sym hBCD_det hBCD_B hBCD_C hBCD_U hBCD_D hBCD_E hBCD_F
    hACD_sym hACD_det hACD_A hACD_C hACD_V hACD_D hACD_E hACD_F
    hABD_sym hABD_det hABD_A hABD_B hABD_W hABD_D hABD_E hABD_F
    ((affineToProj_det_eq_zero_iff_collinear A D X).mpr hADX)
    ((affineToProj_det_eq_zero_iff_collinear B D Y).mpr hBDY)
    ((affineToProj_det_eq_zero_iff_collinear C D Z).mpr hCDZ)
    hnotBC hnotAC hnotAB

end Theorem2Proof

section CircularPointsReduction

/-- The positive circular point at infinity `I = (1, i, 0)` in `ℙ²(ℂ)`
(`hagge_en.tex`, Section 1, line 74). -/
def circularPointPos : Fin 3 → ℂ := ![1, Complex.I, 0]

/-- The negative circular point at infinity `J = (1, -i, 0)` in `ℙ²(ℂ)`
(`hagge_en.tex`, Section 1, line 74). -/
def circularPointNeg : Fin 3 → ℂ := ![1, -Complex.I, 0]

theorem circularPointPos_def : circularPointPos = ![1, Complex.I, 0] := by rfl

theorem circularPointNeg_def : circularPointNeg = ![1, -Complex.I, 0] := by rfl

/-- Complexification `(sphereConicMatrix S).map (algebraMap ℝ ℂ)` of a Euclidean circle conic
matrix into `ℙ²(ℂ)`. -/
noncomputable def complexSphereConicMatrix
    (S : Sphere (EuclideanSpace ℝ (Fin 2))) : Matrix (Fin 3) (Fin 3) ℂ :=
  (sphereConicMatrix S).map (algebraMap ℝ ℂ)

theorem complexSphereConicMatrix_def (S : Sphere (EuclideanSpace ℝ (Fin 2))) :
    complexSphereConicMatrix S = (sphereConicMatrix S).map (algebraMap ℝ ℂ) := by rfl

/-- Every Euclidean circle passes through both circular points at infinity `(1, ±i, 0)` in `ℙ²(ℂ)`
(`hagge_en.tex`, Section 1, line 74: *"Theorem 2 indeed reduces to Theorem 1 if `E` and `F` are the
'circular points at infinity'"*). -/
theorem isOnConic_complexSphereConicMatrix_circularPoints
    (S : Sphere (EuclideanSpace ℝ (Fin 2))) :
    IsOnConic (complexSphereConicMatrix S) circularPointPos ∧
      IsOnConic (complexSphereConicMatrix S) circularPointNeg := by
  refine ⟨?_, ?_⟩ <;>
    simp [isOnConic_iff, complexSphereConicMatrix_def, sphereConicMatrix_def,
      circularPointPos_def, circularPointNeg_def, mulVec, dotProduct, Fin.sum_univ_three]

/-- For any real affine point `p ∈ ℝ²`, its complexified projective embedding
`(algebraMap ℝ ℂ) ∘ affineToProj p = (p₀, p₁, 1)` forms a non-collinear triangle with the two
circular points at infinity `circularPointPos = (1, i, 0)` and `circularPointNeg = (1, -i, 0)`
(`det = -2 i ≠ 0`). -/
theorem det_complexAffineToProj_circularPoints (p : EuclideanSpace ℝ (Fin 2)) :
    Matrix.det ![(algebraMap ℝ ℂ) ∘ affineToProj p, circularPointPos, circularPointNeg] =
      -2 * Complex.I ∧
    Matrix.det ![(algebraMap ℝ ℂ) ∘ affineToProj p, circularPointPos, circularPointNeg] ≠ 0 := by
  have hdet :
      Matrix.det ![(algebraMap ℝ ℂ) ∘ affineToProj p, circularPointPos, circularPointNeg] =
        -2 * Complex.I := by
    rw [det_row3]
    simp only [Function.comp_apply, affineToProj_def, circularPointPos_def, circularPointNeg_def,
      Matrix.cons_val, map_one]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- **Deduction of Theorem 1 from Theorem 2 via the Circular Points at Infinity**
(`hagge_en.tex`, Section 1, line 74):
Specializing `theorem2_hagge_conic_pappian` over `ℂ` to `E = circularPointPos = (1, i, 0)` and
`F = circularPointNeg = (1, -i, 0)` directly deduces Theorem 1 (`theorem1_hagge_circle_projective`)
from Theorem 2 without using circle inversion. -/
theorem theorem1_from_theorem2_via_circularPoints
    {A B C D U V W X Y Z : EuclideanSpace ℝ (Fin 2)}
    {Sigma S_BCD S_ACD S_ABD : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hABD : ¬ Collinear ℝ ({A, B, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBCD : ¬ Collinear ℝ ({B, C, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCAD : ¬ Collinear ℝ ({C, A, D} : Set (EuclideanSpace ℝ (Fin 2))))
    (hDSigma : D ∈ Sigma)
    (hUSigma : U ∈ Sigma) (hVSigma : V ∈ Sigma) (hWSigma : W ∈ Sigma)
    (hXSigma : X ∈ Sigma) (hYSigma : Y ∈ Sigma) (hZSigma : Z ∈ Sigma)
    (hUD : U ≠ D) (hVD : V ≠ D) (hWD : W ≠ D)
    (hXD : X ≠ D) (hYD : Y ≠ D) (hZD : Z ≠ D)
    (hB_BCD : B ∈ S_BCD) (hC_BCD : C ∈ S_BCD) (hD_BCD : D ∈ S_BCD) (hU_BCD : U ∈ S_BCD)
    (hA_ACD : A ∈ S_ACD) (hC_ACD : C ∈ S_ACD) (hD_ACD : D ∈ S_ACD) (hV_ACD : V ∈ S_ACD)
    (hA_ABD : A ∈ S_ABD) (hB_ABD : B ∈ S_ABD) (hD_ABD : D ∈ S_ABD) (hW_ABD : W ∈ S_ABD)
    (hADX : Collinear ℝ ({A, D, X} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBDY : Collinear ℝ ({B, D, Y} : Set (EuclideanSpace ℝ (Fin 2))))
    (hCDZ : Collinear ℝ ({C, D, Z} : Set (EuclideanSpace ℝ (Fin 2))))
    (hnotBC : ¬ (B ∈ Sigma ∧ C ∈ Sigma))
    (hnotAC : ¬ (A ∈ Sigma ∧ C ∈ Sigma))
    (hnotAB : ¬ (A ∈ Sigma ∧ B ∈ Sigma)) :
    AreConcurrent
      (affineToProj U ⨯₃ affineToProj X)
      (affineToProj V ⨯₃ affineToProj Y)
      (affineToProj W ⨯₃ affineToProj Z) := by
  let emb : EuclideanSpace ℝ (Fin 2) → (Fin 3 → ℂ) := fun p ↦ (algebraMap ℝ ℂ) ∘ affineToProj p
  have hdet_real : ∀ p q r : EuclideanSpace ℝ (Fin 2),
      Matrix.det ![emb p, emb q, emb r] =
        algebraMap ℝ ℂ (Matrix.det ![affineToProj p, affineToProj q, affineToProj r]) := by
    intro p q r
    rw [det_row3, det_row3]
    simp only [emb, Function.comp_apply, map_add, map_sub, map_mul]
  have hdet_ne : ∀ {p q r : EuclideanSpace ℝ (Fin 2)},
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) →
      Matrix.det ![emb p, emb q, emb r] ≠ 0 := by
    intro p q r hnc
    rw [hdet_real, ne_eq, map_eq_zero]
    exact fun h0 ↦ hnc ((affineToProj_det_eq_zero_iff_collinear p q r).mp h0)
  have hne_of_nc : ∀ {p q r : EuclideanSpace ℝ (Fin 2)},
      ¬ Collinear ℝ ({p, q, r} : Set (EuclideanSpace ℝ (Fin 2))) → p ≠ q ∧ p ≠ r ∧ q ≠ r := by
    intro p q r hnc
    refine ⟨fun h ↦ hnc ?_, fun h ↦ hnc ?_, fun h ↦ hnc ?_⟩ <;>
      rw [← affineToProj_det_eq_zero_iff_collinear, h, det_affineToProj] <;> ring
  have hAB : A ≠ B := (hne_of_nc hABD).1
  have hBC : B ≠ C := (hne_of_nc hBCD).1
  have hBD : B ≠ D := (hne_of_nc hBCD).2.1
  have hAD : A ≠ D := (hne_of_nc hABD).2.1
  have halg_re : ∀ x : ℝ, (algebraMap ℝ ℂ x).re = x := fun _ ↦ rfl
  have halg_im : ∀ x : ℝ, (algebraMap ℝ ℂ x).im = 0 := fun _ ↦ rfl
  have hdet_circ_pos : ∀ {p q : EuclideanSpace ℝ (Fin 2)}, p ≠ q →
      Matrix.det ![emb p, emb q, circularPointPos] ≠ 0 := by
    intro p q hpq h0
    rw [det_row3] at h0
    simp only [emb, Function.comp_apply, affineToProj_def, circularPointPos_def,
      Matrix.cons_val, map_one, mul_zero, zero_sub, mul_one, mul_neg] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.neg_im, Complex.zero_im, halg_re, halg_im] at hre him
    apply hpq
    ext i; fin_cases i <;> dsimp <;> linarith
  have hdet_circ_neg : ∀ {p q : EuclideanSpace ℝ (Fin 2)}, p ≠ q →
      Matrix.det ![emb p, emb q, circularPointNeg] ≠ 0 := by
    intro p q hpq h0
    rw [det_row3] at h0
    simp only [emb, Function.comp_apply, affineToProj_def, circularPointNeg_def,
      Matrix.cons_val, map_one, mul_zero, zero_sub, mul_one, mul_neg] at h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.one_re,
      Complex.one_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.neg_im, Complex.zero_im, halg_re, halg_im] at hre him
    apply hpq
    ext i; fin_cases i <;> dsimp <;> linarith
  have hsym_c : ∀ S : Sphere (EuclideanSpace ℝ (Fin 2)), (complexSphereConicMatrix S).IsSymm := by
    intro S; ext i j
    simp only [Matrix.transpose_apply, complexSphereConicMatrix_def, Matrix.map_apply]
    exact congrArg (algebraMap ℝ ℂ) (congrFun (congrFun (sphereConicMatrix_isSymm S).eq i) j)
  have hrad_ne : ∀ {S : Sphere (EuclideanSpace ℝ (Fin 2))} {p q : EuclideanSpace ℝ (Fin 2)},
      p ∈ S → q ∈ S → p ≠ q → S.radius ≠ 0 := by
    intro S p q hp hq hpq hr0
    have hp' : p = S.center := dist_eq_zero.mp (by rw [mem_sphere.mp hp, hr0])
    have hq' : q = S.center := dist_eq_zero.mp (by rw [mem_sphere.mp hq, hr0])
    exact hpq (hp'.trans hq'.symm)
  have hdet_c : ∀ {S : Sphere (EuclideanSpace ℝ (Fin 2))}, S.radius ≠ 0 →
      (complexSphereConicMatrix S).det ≠ 0 := by
    intro S hR
    have hdet : (complexSphereConicMatrix S).det = algebraMap ℝ ℂ (sphereConicMatrix S).det := by
      rw [complexSphereConicMatrix_def, det_fin_three, det_fin_three]
      simp only [Matrix.map_apply, map_add, map_sub, map_mul]
    rw [hdet, sphereConicMatrix_det, ne_eq, map_eq_zero]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hR)
  have hon_c : ∀ {S : Sphere (EuclideanSpace ℝ (Fin 2))} (hR : 0 ≤ S.radius)
      (p : EuclideanSpace ℝ (Fin 2)), IsOnConic (complexSphereConicMatrix S) (emb p) ↔ p ∈ S := by
    intro S hR p
    rw [← isOnConic_sphereConicMatrix_affineToProj_iff hR p, isOnConic_iff, isOnConic_iff]
    have hval : dotProduct (emb p) ((complexSphereConicMatrix S).mulVec (emb p)) =
        algebraMap ℝ ℂ (dotProduct (affineToProj p)
          ((sphereConicMatrix S).mulVec (affineToProj p))) := by
      simp only [emb, complexSphereConicMatrix_def, Function.comp_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.map_apply, map_add, map_mul]
    rw [hval, map_eq_zero]
  have hcross_real : ∀ {p q : EuclideanSpace ℝ (Fin 2)}, p ≠ q → emb p ⨯₃ emb q ≠ 0 := by
    intro p q hpq h0
    apply affineToProj_crossProduct_ne_zero_of_ne hpq
    ext i
    have hi := congrFun h0 i
    have hcomp : (emb p ⨯₃ emb q) i = algebraMap ℝ ℂ ((affineToProj p ⨯₃ affineToProj q) i) := by
      fin_cases i <;> simp [emb, cross_apply, map_sub, map_mul]
    rw [hcomp, Pi.zero_apply, map_eq_zero] at hi
    exact hi
  have hcross_pos : ∀ p : EuclideanSpace ℝ (Fin 2), emb p ⨯₃ circularPointPos ≠ 0 := fun p h0 ↦ by
    have h := congrFun h0 0
    simp only [emb, Function.comp_apply, affineToProj_def, circularPointPos_def, cross_apply,
      Matrix.cons_val, map_one, mul_zero, one_mul, zero_sub, Pi.zero_apply, neg_eq_zero] at h
    exact Complex.I_ne_zero h
  have hcross_neg : ∀ p : EuclideanSpace ℝ (Fin 2), emb p ⨯₃ circularPointNeg ≠ 0 := fun p h0 ↦ by
    have h := congrFun h0 0
    simp only [emb, Function.comp_apply, affineToProj_def, circularPointNeg_def, cross_apply,
      Matrix.cons_val, map_one, mul_zero, one_mul, zero_sub, Pi.zero_apply, neg_neg] at h
    exact Complex.I_ne_zero h
  have hrSig0 : 0 ≤ Sigma.radius := by rw [← mem_sphere.mp hDSigma]; exact dist_nonneg
  have hrBCD0 : 0 ≤ S_BCD.radius := by rw [← mem_sphere.mp hD_BCD]; exact dist_nonneg
  have hrACD0 : 0 ≤ S_ACD.radius := by rw [← mem_sphere.mp hD_ACD]; exact dist_nonneg
  have hrABD0 : 0 ≤ S_ABD.radius := by rw [← mem_sphere.mp hD_ABD]; exact dist_nonneg
  have hconc_c := theorem2_hagge_conic_pappian (two_ne_zero : (2 : ℂ) ≠ 0)
    (det_complexAffineToProj_circularPoints D).2
    (hdet_ne hABD) (hdet_ne hBCD) (hdet_ne hCAD)
    (hdet_circ_pos hAB) (hdet_circ_pos hBC)
    (hdet_circ_neg hAB) (hdet_circ_neg hBC)
    (hsym_c Sigma) (hdet_c (hrad_ne hUSigma hDSigma hUD))
    ((hon_c hrSig0 D).mpr hDSigma)
    (isOnConic_complexSphereConicMatrix_circularPoints Sigma).1
    (isOnConic_complexSphereConicMatrix_circularPoints Sigma).2
    ((hon_c hrSig0 U).mpr hUSigma) ((hon_c hrSig0 V).mpr hVSigma) ((hon_c hrSig0 W).mpr hWSigma)
    ((hon_c hrSig0 X).mpr hXSigma) ((hon_c hrSig0 Y).mpr hYSigma) ((hon_c hrSig0 Z).mpr hZSigma)
    (hcross_real hUD) (hcross_pos U) (hcross_neg U)
    (hcross_real hVD) (hcross_pos V) (hcross_neg V)
    (hcross_real hWD) (hcross_pos W) (hcross_neg W)
    (hcross_real hXD) (hcross_real hYD) (hcross_real hZD)
    (hsym_c S_BCD) (hdet_c (hrad_ne hB_BCD hD_BCD hBD))
    ((hon_c hrBCD0 B).mpr hB_BCD) ((hon_c hrBCD0 C).mpr hC_BCD) ((hon_c hrBCD0 U).mpr hU_BCD)
    ((hon_c hrBCD0 D).mpr hD_BCD)
    (isOnConic_complexSphereConicMatrix_circularPoints S_BCD).1
    (isOnConic_complexSphereConicMatrix_circularPoints S_BCD).2
    (hsym_c S_ACD) (hdet_c (hrad_ne hA_ACD hD_ACD hAD))
    ((hon_c hrACD0 A).mpr hA_ACD) ((hon_c hrACD0 C).mpr hC_ACD) ((hon_c hrACD0 V).mpr hV_ACD)
    ((hon_c hrACD0 D).mpr hD_ACD)
    (isOnConic_complexSphereConicMatrix_circularPoints S_ACD).1
    (isOnConic_complexSphereConicMatrix_circularPoints S_ACD).2
    (hsym_c S_ABD) (hdet_c (hrad_ne hA_ABD hD_ABD hAD))
    ((hon_c hrABD0 A).mpr hA_ABD) ((hon_c hrABD0 B).mpr hB_ABD) ((hon_c hrABD0 W).mpr hW_ABD)
    ((hon_c hrABD0 D).mpr hD_ABD)
    (isOnConic_complexSphereConicMatrix_circularPoints S_ABD).1
    (isOnConic_complexSphereConicMatrix_circularPoints S_ABD).2
    (by rw [hdet_real, (affineToProj_det_eq_zero_iff_collinear A D X).mpr hADX, map_zero])
    (by rw [hdet_real, (affineToProj_det_eq_zero_iff_collinear B D Y).mpr hBDY, map_zero])
    (by rw [hdet_real, (affineToProj_det_eq_zero_iff_collinear C D Z).mpr hCDZ, map_zero])
    (by rw [hon_c hrSig0 B, hon_c hrSig0 C]; exact hnotBC)
    (by rw [hon_c hrSig0 A, hon_c hrSig0 C]; exact hnotAC)
    (by rw [hon_c hrSig0 A, hon_c hrSig0 B]; exact hnotAB)
  rw [areConcurrent_iff] at hconc_c ⊢
  have hmap : Matrix.det ![emb U ⨯₃ emb X, emb V ⨯₃ emb Y, emb W ⨯₃ emb Z] =
      algebraMap ℝ ℂ (Matrix.det ![affineToProj U ⨯₃ affineToProj X,
        affineToProj V ⨯₃ affineToProj Y, affineToProj W ⨯₃ affineToProj Z]) := by
    rw [det_row3, det_row3]
    simp only [emb, Function.comp_apply, cross_apply, Matrix.cons_val, map_add, map_sub, map_mul]
  rw [hmap, map_eq_zero] at hconc_c
  exact hconc_c

end CircularPointsReduction

section Theorem2WitnessAndErrata

/-- **Concrete Non-Vacuity Witness for Theorem 2 and `README.md#formalization-notes` Item 2**
(`hagge_en.tex`, Theorem 2, lines 65–67, and Section 3, line 113, `arXiv:2311.15645v1`):
In `ℙ²(ℚ)` with `D = (1, 0, 0)`, `E = (0, 1, 0)`, `F = (0, 0, 1)`, nondegenerate diagonal conics
`M₁ = diag(1, 1, 1)` and `M₂ = diag(1, 2, -1)` sharing the self-polar triangle `DEF`
(`S(x, y, z) = (-3 y z, 2 z x, x y)`), triangle `A = (4, 4, 1)`, `B = (2, 1, 2)`,
`C = (15, 5, 3)`, and conic `Σ`: `y z + 2 z x - x y = 0`, the six points `U = (36, 9, 4)`,
`V = (65, 39, 15)`, `W = (102, 85, 30)`, `X = (2, 4, 1)`, `Y = (2, -3, -6)`, `Z = (15, -5, -3)`
satisfy every hypothesis of Theorem 2:
1. The three chord lines `UX`, `VY`, `WZ` are nonzero, pairwise distinct, and concurrent
   (`AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z)`), meeting at the nonzero point `P = (44, 25, 8)`.
2. Under the Steiner correspondence `S`, the collinear image triples are `{U', V', W'}`,
   `{U', B', C'}`, `{V', A', C'}`, `{W', A', B'}` (matching Section 2, line 90, and the
   opposite-sides pairing `(B'C', DA')`, `(A'C', DB')`, `(A'B', DC')` of the complete quadrangle
   `A'B'C'D`), whereas `{U', A', C'}` and `{V', B', C'}` listed on line 113 are **not** collinear
   (`det[U', A', C'] = -90720 ≠ 0` and `det[V', B', C'] = -491400 ≠ 0`). -/
theorem theorem2_hagge_conic_and_errata_line113_witness_rat :
    let D : Fin 3 → ℚ := ![1, 0, 0]
    let E : Fin 3 → ℚ := ![0, 1, 0]
    let F : Fin 3 → ℚ := ![0, 0, 1]
    let d₁ : Fin 3 → ℚ := ![1, 1, 1]
    let d₂ : Fin 3 → ℚ := ![1, 2, -1]
    let S := steinerCorrespondence (Matrix.diagonal d₁) (Matrix.diagonal d₂)
    let A : Fin 3 → ℚ := ![4, 4, 1]
    let B : Fin 3 → ℚ := ![2, 1, 2]
    let C : Fin 3 → ℚ := ![15, 5, 3]
    let U : Fin 3 → ℚ := ![36, 9, 4]
    let V : Fin 3 → ℚ := ![65, 39, 15]
    let W : Fin 3 → ℚ := ![102, 85, 30]
    let X : Fin 3 → ℚ := ![2, 4, 1]
    let Y : Fin 3 → ℚ := ![2, -3, -6]
    let Z : Fin 3 → ℚ := ![15, -5, -3]
    let P : Fin 3 → ℚ := ![44, 25, 8]
    let M_Sigma := steinerDiagConicMatrix (1 : ℚ) 1 1 (![1, 2, -1] : Fin 3 → ℚ)
    let M_BCD := steinerDiagConicMatrix (1 : ℚ) 1 1 (![7, -4, 1] : Fin 3 → ℚ)
    let M_ACD := steinerDiagConicMatrix (1 : ℚ) 1 1 (![-7, -1, 2] : Fin 3 → ℚ)
    let M_ABD := steinerDiagConicMatrix (1 : ℚ) 1 1 (![-7, 3, 1] : Fin 3 → ℚ)
    IsSelfPolarTriangle (Matrix.diagonal d₁) D E F ∧
    IsSelfPolarTriangle (Matrix.diagonal d₂) D E F ∧
    (Matrix.diagonal d₁).det ≠ 0 ∧ (Matrix.diagonal d₂).det ≠ 0 ∧
    Matrix.det ![A, B, C] ≠ 0 ∧ Matrix.det ![D, E, F] ≠ 0 ∧
    Matrix.det ![A, B, D] ≠ 0 ∧ Matrix.det ![B, C, D] ≠ 0 ∧ Matrix.det ![C, A, D] ≠ 0 ∧
    Matrix.det ![A, B, E] ≠ 0 ∧ Matrix.det ![B, C, E] ≠ 0 ∧ Matrix.det ![C, A, E] ≠ 0 ∧
    Matrix.det ![A, B, F] ≠ 0 ∧ Matrix.det ![B, C, F] ≠ 0 ∧ Matrix.det ![C, A, F] ≠ 0 ∧
    M_Sigma.IsSymm ∧ M_Sigma.det ≠ 0 ∧
    M_BCD.IsSymm ∧ M_BCD.det ≠ 0 ∧
    M_ACD.IsSymm ∧ M_ACD.det ≠ 0 ∧
    M_ABD.IsSymm ∧ M_ABD.det ≠ 0 ∧
    IsOnConic M_Sigma D ∧ IsOnConic M_Sigma E ∧ IsOnConic M_Sigma F ∧
    IsOnConic M_Sigma U ∧ IsOnConic M_Sigma V ∧ IsOnConic M_Sigma W ∧
    IsOnConic M_Sigma X ∧ IsOnConic M_Sigma Y ∧ IsOnConic M_Sigma Z ∧
    U ⨯₃ D ≠ 0 ∧ U ⨯₃ E ≠ 0 ∧ U ⨯₃ F ≠ 0 ∧
    V ⨯₃ D ≠ 0 ∧ V ⨯₃ E ≠ 0 ∧ V ⨯₃ F ≠ 0 ∧
    W ⨯₃ D ≠ 0 ∧ W ⨯₃ E ≠ 0 ∧ W ⨯₃ F ≠ 0 ∧
    X ⨯₃ D ≠ 0 ∧ Y ⨯₃ D ≠ 0 ∧ Z ⨯₃ D ≠ 0 ∧
    ¬ IsOnConic M_Sigma A ∧ ¬ IsOnConic M_Sigma B ∧ ¬ IsOnConic M_Sigma C ∧
    IsOnConic M_BCD B ∧ IsOnConic M_BCD C ∧ IsOnConic M_BCD U ∧
    IsOnConic M_BCD D ∧ IsOnConic M_BCD E ∧ IsOnConic M_BCD F ∧
    IsOnConic M_ACD A ∧ IsOnConic M_ACD C ∧ IsOnConic M_ACD V ∧
    IsOnConic M_ACD D ∧ IsOnConic M_ACD E ∧ IsOnConic M_ACD F ∧
    IsOnConic M_ABD A ∧ IsOnConic M_ABD B ∧ IsOnConic M_ABD W ∧
    IsOnConic M_ABD D ∧ IsOnConic M_ABD E ∧ IsOnConic M_ABD F ∧
    AreCollinear A D X ∧ AreCollinear B D Y ∧ AreCollinear C D Z ∧
    AreCollinear (S U) (S V) (S W) ∧
    AreCollinear (S U) (S B) (S C) ∧
    AreCollinear (S V) (S A) (S C) ∧
    AreCollinear (S W) (S A) (S B) ∧
    ¬ AreCollinear (S U) (S A) (S C) ∧
    ¬ AreCollinear (S V) (S B) (S C) ∧
    U ⨯₃ X ≠ 0 ∧ V ⨯₃ Y ≠ 0 ∧ W ⨯₃ Z ≠ 0 ∧
    (U ⨯₃ X) ⨯₃ (V ⨯₃ Y) ≠ 0 ∧ (V ⨯₃ Y) ⨯₃ (W ⨯₃ Z) ≠ 0 ∧ (W ⨯₃ Z) ⨯₃ (U ⨯₃ X) ≠ 0 ∧
    P ≠ 0 ∧
    AreConcurrent (U ⨯₃ X) (V ⨯₃ Y) (W ⨯₃ Z) ∧
    dotProduct (U ⨯₃ X) P = 0 ∧
    dotProduct (V ⨯₃ Y) P = 0 ∧
    dotProduct (W ⨯₃ Z) P = 0 := by
  dsimp only
  open Fin in
  refine ⟨isSelfPolarTriangle_diagonal _, isSelfPolarTriangle_diagonal _, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    steinerDiagConicMatrix_isSymm _ _ _ _, ?_,
    steinerDiagConicMatrix_isSymm _ _ _ _, ?_,
    steinerDiagConicMatrix_isSymm _ _ _ _, ?_,
    steinerDiagConicMatrix_isSymm _ _ _ _, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_diagonal]; simp [prod_univ_three]
  · rw [Matrix.det_diagonal]; simp [prod_univ_three]
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [det_row3]; norm_num
  · rw [steinerDiagConicMatrix_det]; norm_num
  · rw [steinerDiagConicMatrix_det]; norm_num
  · rw [steinerDiagConicMatrix_det]; norm_num
  · rw [steinerDiagConicMatrix_det]; norm_num
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.2
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · intro h; have := congrFun h 1; simp [cross_apply] at this
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.2
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.2
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · simp [isOnConic_iff, steinerDiagConicMatrix_def, mulVec, dotProduct, sum_univ_three]; norm_num
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.1
  · exact (isOnConic_steinerDiagConicMatrix_vertices _ _ _ _).2.2
  · rw [areCollinear_iff, det_row3]; norm_num
  · rw [areCollinear_iff, det_row3]; norm_num
  · rw [areCollinear_iff, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · rw [areCollinear_iff, steinerCorrespondence_diagonal, steinerCorrespondence_diagonal,
      steinerCorrespondence_diagonal, det_row3]; norm_num
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp [cross_apply] at this; norm_num at this
  · intro h; have := congrFun h 0; simp at this
  · rw [areConcurrent_iff, det_row3]; simp [cross_apply]; norm_num
  · simp [cross_apply, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [cross_apply, dotProduct, Fin.sum_univ_three]; norm_num
  · simp [cross_apply, dotProduct, Fin.sum_univ_three]; norm_num

end Theorem2WitnessAndErrata

end Papers.arxiv_2311_15645
