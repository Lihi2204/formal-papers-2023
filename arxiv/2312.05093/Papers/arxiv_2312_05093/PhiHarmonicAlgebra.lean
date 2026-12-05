module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Papers.arxiv_2312_05093.CyclicLamellarMap
public import Papers.arxiv_2312_05093.PreTwistedCalculus

/-!
# $\varphi$-Harmonic Three-Dimensional Algebras and the Cyclic Algebra

Formalization of Subsection 1.3 (`\eqref{varfi}`–`\eqref{dvarphi:yz:cuadrado}`, lines 922–990) and
Section 2 (`\label{s3}`, lines 992–1286) of *Potentials for solenoidal fields using the
three-dimensional $\varphi$-harmonic cyclic algebra* (`arXiv:2312.05093v1`) by Homero G.
Díaz-Marín, Elifalet López-González, and Osvaldo Osuna.

## Main declarations

- `Papers.arxiv_2312_05093.affineVecField`: affine map $\varphi(q) = A q + k$ in
  $\mathbb{A}^3_1(p_1, \dots, p_6)$ (`\eqref{varfi}`).
- `Papers.arxiv_2312_05093.IsPhiHarmonicAlg1`: $\varphi$-harmonicity predicate
  $\varphi_x^2 + \varphi_y^2 + \varphi_z^2 = 0$ (Definition 2.1, `\eqref{par:varfi}`).
- `Papers.arxiv_2312_05093.beckh_widmanstetter_no_harmonic_threeDimAlg`: Beckh–Widmanstetter
  non-existence of a 3D harmonic algebra with $e_1^2 + e_2^2 + e_3^2 = 0$.
- `Papers.arxiv_2312_05093.SatisfiesPhiHarmonicSystem`,
  `Papers.arxiv_2312_05093.SatisfiesPhiHarmonicSystem9`,
  `Papers.arxiv_2312_05093.isPhiHarmonicAlg1_affineVecField_iff`,
  `not_isPhiHarmonicAlg1_of_orthonormal`: Proposition 2.1 and orthonormal obstruction.
- `Papers.arxiv_2312_05093.cyclicHarmonicMat`, `Papers.arxiv_2312_05093.cyclicHarmonicMap`,
  `Papers.arxiv_2312_05093.isPhiHarmonicAlg1_cyclicHarmonicMap`: Corollary 2.1.
- `Papers.arxiv_2312_05093.cyclicHarmonicLin`, `Papers.arxiv_2312_05093.ker_cyclicHarmonicLin`,
  `Papers.arxiv_2312_05093.cyclicHarmonicNodalEquiv`: Lemma 2.1.
- `Papers.arxiv_2312_05093.SatisfiesCyclicCR9`, `Papers.arxiv_2312_05093.SatisfiesCyclicCR4`,
  `Papers.arxiv_2312_05093.satisfiesCyclicCR9_iff_satisfiesCyclicCR4`,
  `Papers.arxiv_2312_05093.exists_hasPreTwistedDerivAt_cyclicHarmonic_iff`: Lemma 2.2.
- `Papers.arxiv_2312_05093.laplacian_eq_zero_of_cyclicHarmonic`: Theorem 2.1.
- `Papers.arxiv_2312_05093.cyclicQuadExample`: Example 2.1 (`\eqref{ej:F-plane}`).

## Formalization Notes

- **Equations `\eqref{dvarphi:x:cuadrado}`–`\eqref{dvarphi:yz:cuadrado}` (`main.tex`,
  lines 931–979)**: `\eqref{dvarphi:x:cuadrado}`, `\eqref{dvarphi:y:cuadrado}`, and
  `\eqref{dvarphi:z:cuadrado}` omit the factor $p_3$ in the $2 a_2 a_3 p_3 e_2$ (and $b, c$)
  terms, while `\eqref{dvarphi:xy:cuadrado}`–`\eqref{dvarphi:yz:cuadrado}` misprint the cross-term
  structure constants (`erratum_dvarphi_sq_and_cross_counterexample`).
- **Lemma 2.2 (`main.tex`, lines 1131–1142)**: the 4-equation CR system `\eqref{eq:system2}` is
  necessary for $\varphi\mathbb{A}$-differentiability (and sufficient whenever $\mathbf{F}_x,
  \mathbf{F}_y, \mathbf{F}_z \in \Pi$), but without the nodal-plane condition it admits
  non-$\varphi\mathbb{A}$-differentiable solutions such as $\mathbf{F}(x,y,z) = x(e_1 + e_2 + e_3)$
  (`erratum_cyclicCR4_without_nodalPlane_counterexample`).
-/

public section

noncomputable section

open Matrix Module PaperLib Submodule Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### 1. Affine Transformations and Quadratic Product Systems
(`\eqref{varfi}`–`\eqref{dvarphi:yz:cuadrado}`) -/

/-- Linear part $q \mapsto A q$ of an affine map into $\mathbb{A}^3_1(p_1, \dots, p_6)$. -/
def affineLinCLM {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Euclid3 →L[ℝ] ThreeDimCommAlg1 p :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ ThreeDimCommAlg.ofEuclid (WithLp.toLp 2 (A.mulVec (fun j ↦ q j)))
      map_add' := fun q₁ q₂ ↦ ext_coord fun i ↦ by
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r q ↦ ext_coord fun i ↦ by
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm] }

/-- Affine vector field $\varphi(q) = A q + k$ in $\mathbb{A}^3_1(p_1, \dots, p_6)$
(`\eqref{varfi}`). -/
def affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) : ThreeDimCommAlg1 p :=
  affineLinCLM A q + k

theorem affineVecField_def {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) :
    affineVecField A k q = affineLinCLM A q + k := by
  rfl

@[simp, grind =]
theorem coord_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) (i : Fin 3) :
    coord i (affineVecField A k q) = (∑ j : Fin 3, A i j * q j) + coord i k := by
  simp [affineVecField, affineLinCLM, Matrix.mulVec, dotProduct]

theorem hasFDerivAt_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) :
    HasFDerivAt (affineVecField A k) (affineLinCLM A) q :=
  (affineLinCLM A).hasFDerivAt.add_const k

theorem differentiableAt_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) :
    DifferentiableAt ℝ (affineVecField A k) q :=
  (hasFDerivAt_affineVecField A k q).differentiableAt

theorem fderiv_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) :
    fderiv ℝ (affineVecField A k) q = affineLinCLM A :=
  (hasFDerivAt_affineVecField A k q).fderiv

theorem fderiv_affineVecField_eq_const {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q₁ q₂ : Euclid3) :
    fderiv ℝ (affineVecField A k) q₁ = fderiv ℝ (affineVecField A k) q₂ := by
  rw [fderiv_affineVecField, fderiv_affineVecField]

@[simp, grind =]
theorem coord_vecPartialDeriv_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) (i j : Fin 3) :
    coord i (vecPartialDeriv j (affineVecField A k) q) = A i j := by
  rw [vecPartialDeriv_eq_fderiv, fderiv_affineVecField]
  change coord i (ThreeDimCommAlg.ofEuclid
    (WithLp.toLp 2 (A.mulVec (fun l ↦ (EuclideanSpace.single j (1 : ℝ)) l)))) = A i j
  simp [Matrix.mulVec, dotProduct, PiLp.single_apply]

/-- Exact coordinate formula for $\partial_j \varphi(q)^2$ in $\mathbb{A}^3_1(p_1, \dots, p_6)$
(repaired `\eqref{dvarphi:x:cuadrado}`–`\eqref{dvarphi:z:cuadrado}`). -/
theorem coord_vecPartialDeriv_sq_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) (j : Fin 3) :
    coord 0 (vecPartialDeriv j (affineVecField A k) q ^ 2) =
      A 0 j ^ 2 + A 1 j ^ 2 * assocParam7 p + A 2 j ^ 2 * assocParam9 p +
        2 * A 1 j * A 2 j * assocParam8 p ∧
    coord 1 (vecPartialDeriv j (affineVecField A k) q ^ 2) =
      2 * A 0 j * A 1 j + 2 * A 1 j * A 2 j * p 2 + A 1 j ^ 2 * p 0 + A 2 j ^ 2 * p 4 ∧
    coord 2 (vecPartialDeriv j (affineVecField A k) q ^ 2) =
      2 * A 0 j * A 2 j + A 1 j ^ 2 * p 1 + 2 * A 1 j * A 2 j * p 3 + A 2 j ^ 2 * p 5 := by
  rw [sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [coord_zero_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring
  · rw [coord_one_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring
  · rw [coord_two_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring

/-- Exact coordinate formula for $\partial_j \varphi(q) \cdot \partial_l \varphi(q)$ in
$\mathbb{A}^3_1(p_1, \dots, p_6)$
(repaired `\eqref{dvarphi:xy:cuadrado}`–`\eqref{dvarphi:yz:cuadrado}`). -/
theorem coord_vecPartialDeriv_mul_affineVecField {p : Fin 6 → ℝ} (A : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ThreeDimCommAlg1 p) (q : Euclid3) (j l : Fin 3) :
    coord 0 (vecPartialDeriv j (affineVecField A k) q * vecPartialDeriv l (affineVecField A k) q) =
      A 0 j * A 0 l + A 1 j * A 1 l * assocParam7 p +
        (A 1 j * A 2 l + A 2 j * A 1 l) * assocParam8 p + A 2 j * A 2 l * assocParam9 p ∧
    coord 1 (vecPartialDeriv j (affineVecField A k) q * vecPartialDeriv l (affineVecField A k) q) =
      A 0 j * A 1 l + A 1 j * A 0 l + A 1 j * A 1 l * p 0 +
        (A 1 j * A 2 l + A 2 j * A 1 l) * p 2 + A 2 j * A 2 l * p 4 ∧
    coord 2 (vecPartialDeriv j (affineVecField A k) q * vecPartialDeriv l (affineVecField A k) q) =
      A 0 j * A 2 l + A 2 j * A 0 l + A 1 j * A 1 l * p 1 +
        (A 1 j * A 2 l + A 2 j * A 1 l) * p 3 + A 2 j * A 2 l * p 5 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coord_zero_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring
  · rw [coord_one_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring
  · rw [coord_two_mul_threeDimCommAlg1]
    simp only [coord_vecPartialDeriv_affineVecField]
    ring

/-- **Erratum 4 counterexample (`\eqref{dvarphi:x:cuadrado}` and `\eqref{dvarphi:xy:cuadrado}`,
lines 934 and 955–959)**: for $p = (0, 0, 2, 0, 0, 0)$ and $a = b = (0, 1, 1)^T$, the true
$e_2$-coordinate of $\varphi_x^2$ is $4$ (whereas the literal expression $2 a_1 a_2 + 2 a_2 a_3 +
a_2^2 p_1 + a_3^2 p_5$ in `\eqref{dvarphi:x:cuadrado}` evaluates to $2$), and the true
$e_1$-coordinate of $\varphi_x \varphi_y$ is $4$ (whereas the literal expression in
`\eqref{dvarphi:xy:cuadrado}` evaluates to $0$). -/
theorem erratum_dvarphi_sq_and_cross_counterexample :
    let p : Fin 6 → ℝ := ![0, 0, 2, 0, 0, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![1, 1, 0], ![1, 1, 0]]
    coord 1 (vecPartialDeriv 0 (affineVecField A (0 : ThreeDimCommAlg1 p)) 0 ^ 2) = 4 ∧
      2 * A 0 0 * A 1 0 + 2 * A 1 0 * A 2 0 + A 1 0 ^ 2 * p 0 + A 2 0 ^ 2 * p 4 = 2 ∧
    coord 0 (vecPartialDeriv 0 (affineVecField A (0 : ThreeDimCommAlg1 p)) 0 *
      vecPartialDeriv 1 (affineVecField A (0 : ThreeDimCommAlg1 p)) 0) = 4 ∧
      A 0 0 * A 0 1 + A 1 0 * A 1 1 * (-p 0 * p 3 + p 1 * p 2 - p 1 * p 5 + p 3 ^ 2) +
        A 1 0 * A 2 1 * (-p 0 * p 3 + p 1 * p 2) +
        A 1 0 * A 2 1 * (-p 1 * p 5 + p 3 ^ 2) +
        A 2 0 * A 1 1 * (p 1 * p 4 - p 2 * p 3) +
        A 2 0 * A 2 1 * (p 1 * p 4 + p 2 * p 3) = 0 := by
  intro p A
  have hsq := (coord_vecPartialDeriv_sq_affineVecField A (0 : ThreeDimCommAlg1 p) 0 0).2.1
  have hmul := (coord_vecPartialDeriv_mul_affineVecField A (0 : ThreeDimCommAlg1 p) 0 0 1).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsq]; norm_num [p, A]
  · norm_num [p, A]
  · rw [hmul, assocParam7_def, assocParam8_def, assocParam9_def]
    norm_num [p, A]
  · norm_num [p, A]

/-! ### 2. $\varphi$-Harmonic Algebras, Beckh–Widmanstetter Theorem,
and Proposition 2.1 -/

/-- Definition 2.1 (`\eqref{par:varfi}`, lines 999–1008): an algebra $\mathbb{A}^3_1(p_1, \dots,
p_6)$ is a *$\varphi$-harmonic algebra* for an affine vector field $\varphi$ if
$\varphi_x^2 + \varphi_y^2 + \varphi_z^2 = 0$. -/
def IsPhiHarmonicAlg1 (p : Fin 6 → ℝ) (φ : Euclid3 → ThreeDimCommAlg1 p) : Prop :=
  (∀ q₁ q₂ : Euclid3, fderiv ℝ φ q₁ = fderiv ℝ φ q₂) ∧
    ∀ q : Euclid3,
      vecPartialDeriv 0 φ q ^ 2 + vecPartialDeriv 1 φ q ^ 2 + vecPartialDeriv 2 φ q ^ 2 = 0

/-- **Beckh–Widmanstetter non-existence theorem (lines 1015–1018)**: there does not exist a
3D commutative unital real algebra $\mathbb{A}^3_r(p_1, \dots, p_6)$ satisfying
$e_1^2 + e_2^2 + e_3^2 = 0$. -/
theorem beckh_widmanstetter_no_harmonic_threeDimAlg (perm : Equiv.Perm (Fin 3)) (p : Fin 6 → ℝ) :
    (basisElem 0 : ThreeDimCommAlg perm p) ^ 2 + (basisElem 1 : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem 2 : ThreeDimCommAlg perm p) ^ 2 ≠ 0 := by
  intro h
  have hsum :
      (basisElem (perm 0) : ThreeDimCommAlg perm p) ^ 2 +
        (basisElem (perm 1) : ThreeDimCommAlg perm p) ^ 2 +
        (basisElem (perm 2) : ThreeDimCommAlg perm p) ^ 2 = 0 := by
    calc (basisElem (perm 0) : ThreeDimCommAlg perm p) ^ 2 +
          (basisElem (perm 1) : ThreeDimCommAlg perm p) ^ 2 +
          (basisElem (perm 2) : ThreeDimCommAlg perm p) ^ 2
        = ∑ i : Fin 3, (basisElem (perm i) : ThreeDimCommAlg perm p) ^ 2 :=
          (Fin.sum_univ_three (fun i ↦ (basisElem (perm i) : ThreeDimCommAlg perm p) ^ 2)).symm
      _ = ∑ k : Fin 3, (basisElem k : ThreeDimCommAlg perm p) ^ 2 :=
          Equiv.sum_comp perm (fun k ↦ (basisElem k : ThreeDimCommAlg perm p) ^ 2)
      _ = (basisElem 0 : ThreeDimCommAlg perm p) ^ 2 +
          (basisElem 1 : ThreeDimCommAlg perm p) ^ 2 +
          (basisElem 2 : ThreeDimCommAlg perm p) ^ 2 :=
          Fin.sum_univ_three (fun k ↦ (basisElem k : ThreeDimCommAlg perm p) ^ 2)
      _ = 0 := h
  have h0 : coord (perm 0) ((basisElem (perm 0) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 1) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 2) : ThreeDimCommAlg perm p) ^ 2) = 0 := by
    simpa [coord_zero] using congrArg (coord (perm 0)) hsum
  have h1 : coord (perm 1) ((basisElem (perm 0) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 1) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 2) : ThreeDimCommAlg perm p) ^ 2) = 0 := by
    simpa [coord_zero] using congrArg (coord (perm 1)) hsum
  have h2 : coord (perm 2) ((basisElem (perm 0) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 1) : ThreeDimCommAlg perm p) ^ 2 +
      (basisElem (perm 2) : ThreeDimCommAlg perm p) ^ 2) = 0 := by
    simpa [coord_zero] using congrArg (coord (perm 2)) hsum
  simp only [sq, coord_add, coord_perm_mul_zero, coord_perm_mul_one, coord_perm_mul_two,
    coord_basisElem, perm.injective.eq_iff, Fin.isValue, ↓reduceIte, one_ne_zero,
    Fin.reduceEq, assocParam7_def, assocParam9_def] at h0 h1 h2
  ring_nf at h0 h1 h2
  have hp4 : p 4 = -p 0 := by linarith
  have hp5 : p 5 = -p 1 := by linarith
  rw [hp4, hp5] at h0
  nlinarith [sq_nonneg (p 0 - p 3), sq_nonneg (p 1 + p 2)]

/-- Row vector $A_{i+1} = (a_{i+1}, b_{i+1}, c_{i+1}) \in \mathbb{R}^3$ of a $3 \times 3$ matrix
`A` (line 1036). -/
def rowVec (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : Euclid3 :=
  WithLp.toLp 2 (fun j ↦ A i j)

@[simp, grind =]
theorem rowVec_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rowVec A i j = A i j := by
  rfl

theorem norm_sq_rowVec (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    ‖rowVec A i‖ ^ 2 = A i 0 ^ 2 + A i 1 ^ 2 + A i 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [rowVec]

theorem inner_rowVec (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    inner ℝ (rowVec A i) (rowVec A j) = A i 0 * A j 0 + A i 1 * A j 1 + A i 2 * A j 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [rowVec]; ring

/-- Three-equation linear system on $(p_1, \dots, p_6)$ from `\eqref{cond:varphi:armonicas}`
(with $p_7, p_8, p_9$ given by `\eqref{ceq}`). -/
def SatisfiesPhiHarmonicSystem (A : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 6 → ℝ) : Prop :=
  ‖rowVec A 1‖ ^ 2 * p 0 + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * p 2 +
      ‖rowVec A 2‖ ^ 2 * p 4 = -2 * inner ℝ (rowVec A 0) (rowVec A 1) ∧
    ‖rowVec A 1‖ ^ 2 * p 1 + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * p 3 +
      ‖rowVec A 2‖ ^ 2 * p 5 = -2 * inner ℝ (rowVec A 0) (rowVec A 2) ∧
    ‖rowVec A 1‖ ^ 2 * assocParam7 p + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * assocParam8 p +
      ‖rowVec A 2‖ ^ 2 * assocParam9 p = -‖rowVec A 0‖ ^ 2

/-- Full six-equation system `\eqref{cond:varphi:armonicas}` in nine variables
$(x_1, \dots, x_9)$ (lines 1026–1035). -/
def SatisfiesPhiHarmonicSystem9 (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 9 → ℝ) : Prop :=
  -x 0 * x 3 + x 1 * x 2 - x 1 * x 5 + x 3 ^ 2 - x 6 = 0 ∧
    x 1 * x 4 - x 2 * x 3 - x 7 = 0 ∧
    -x 0 * x 4 + x 2 ^ 2 - x 2 * x 5 + x 3 * x 4 - x 8 = 0 ∧
    ‖rowVec A 1‖ ^ 2 * x 0 + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * x 2 +
      ‖rowVec A 2‖ ^ 2 * x 4 = -2 * inner ℝ (rowVec A 0) (rowVec A 1) ∧
    ‖rowVec A 1‖ ^ 2 * x 1 + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * x 3 +
      ‖rowVec A 2‖ ^ 2 * x 5 = -2 * inner ℝ (rowVec A 0) (rowVec A 2) ∧
    ‖rowVec A 1‖ ^ 2 * x 6 + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * x 7 +
      ‖rowVec A 2‖ ^ 2 * x 8 = -‖rowVec A 0‖ ^ 2

/-- Coordinate expansion `\eqref{Cond:harm}` (lines 1043–1050) for
$\varphi_x^2 + \varphi_y^2 + \varphi_z^2$ of an affine vector field $\varphi(q) = A q + k$. -/
theorem coord_sum_sq_vecPartialDeriv_affineVecField {p : Fin 6 → ℝ}
    (A : Matrix (Fin 3) (Fin 3) ℝ) (k : ThreeDimCommAlg1 p) (q : Euclid3) :
    coord 0 (vecPartialDeriv 0 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) q ^ 2) =
      ‖rowVec A 0‖ ^ 2 + ‖rowVec A 1‖ ^ 2 * assocParam7 p + ‖rowVec A 2‖ ^ 2 * assocParam9 p +
        2 * inner ℝ (rowVec A 1) (rowVec A 2) * assocParam8 p ∧
    coord 1 (vecPartialDeriv 0 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) q ^ 2) =
      ‖rowVec A 1‖ ^ 2 * p 0 + ‖rowVec A 2‖ ^ 2 * p 4 +
        2 * inner ℝ (rowVec A 0) (rowVec A 1) + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * p 2 ∧
    coord 2 (vecPartialDeriv 0 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) q ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) q ^ 2) =
      ‖rowVec A 1‖ ^ 2 * p 1 + ‖rowVec A 2‖ ^ 2 * p 5 +
        2 * inner ℝ (rowVec A 0) (rowVec A 2) + 2 * inner ℝ (rowVec A 1) (rowVec A 2) * p 3 := by
  have h0 := coord_vecPartialDeriv_sq_affineVecField A k q 0
  have h1 := coord_vecPartialDeriv_sq_affineVecField A k q 1
  have h2 := coord_vecPartialDeriv_sq_affineVecField A k q 2
  refine ⟨?_, ?_, ?_⟩
  · simp only [coord_add, h0.1, h1.1, h2.1, norm_sq_rowVec, inner_rowVec]; ring
  · simp only [coord_add, h0.2.1, h1.2.1, h2.2.1, norm_sq_rowVec, inner_rowVec]; ring
  · simp only [coord_add, h0.2.2, h1.2.2, h2.2.2, norm_sq_rowVec, inner_rowVec]; ring

/-- **Proposition 2.1 (`\label{con:alg:sist}`, lines 1024–1053)**: for $\varphi(q) = A q + k$,
$\mathbb{A}^3_1(p_1, \dots, p_6)$ is $\varphi$-harmonic if and only if `(A, p)` solves
`SatisfiesPhiHarmonicSystem`. -/
theorem isPhiHarmonicAlg1_affineVecField_iff {p : Fin 6 → ℝ}
    (A : Matrix (Fin 3) (Fin 3) ℝ) (k : ThreeDimCommAlg1 p) :
    IsPhiHarmonicAlg1 p (affineVecField A k) ↔ SatisfiesPhiHarmonicSystem A p := by
  constructor
  · rintro ⟨_, hharm⟩
    have h := coord_sum_sq_vecPartialDeriv_affineVecField A k 0
    have hq := hharm 0
    have hc0 : coord 0 (vecPartialDeriv 0 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) 0 ^ 2) = 0 := by rw [hq, coord_zero]
    have hc1 : coord 1 (vecPartialDeriv 0 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) 0 ^ 2) = 0 := by rw [hq, coord_zero]
    have hc2 : coord 2 (vecPartialDeriv 0 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 1 (affineVecField A k) 0 ^ 2 +
        vecPartialDeriv 2 (affineVecField A k) 0 ^ 2) = 0 := by rw [hq, coord_zero]
    rw [h.1] at hc0
    rw [h.2.1] at hc1
    rw [h.2.2] at hc2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hs1, hs2, hs3⟩
    refine ⟨fderiv_affineVecField_eq_const A k, fun q ↦ ext_coord fun i ↦ ?_⟩
    have h := coord_sum_sq_vecPartialDeriv_affineVecField A k q
    fin_cases i
    · change coord 0 _ = 0; rw [h.1]; linarith
    · change coord 1 _ = 0; rw [h.2.1]; linarith
    · change coord 2 _ = 0; rw [h.2.2]; linarith

/-- Sufficiency of the 9-variable system `\eqref{cond:varphi:armonicas}` (Proposition 2.1). -/
theorem isPhiHarmonicAlg1_of_satisfiesPhiHarmonicSystem9 {A : Matrix (Fin 3) (Fin 3) ℝ}
    {x : Fin 9 → ℝ} (hx : SatisfiesPhiHarmonicSystem9 A x)
    (k : ThreeDimCommAlg1 ![x 0, x 1, x 2, x 3, x 4, x 5]) :
    IsPhiHarmonicAlg1 ![x 0, x 1, x 2, x 3, x 4, x 5] (affineVecField A k) := by
  rw [isPhiHarmonicAlg1_affineVecField_iff]
  rcases hx with ⟨h7, h8, h9, hs1, hs2, hs3⟩
  have hp7 : assocParam7 ![x 0, x 1, x 2, x 3, x 4, x 5] = x 6 := by
    rw [assocParam7_def]; simp; linarith
  have hp8 : assocParam8 ![x 0, x 1, x 2, x 3, x 4, x 5] = x 7 := by
    rw [assocParam8_def]; simp; linarith
  have hp9 : assocParam9 ![x 0, x 1, x 2, x 3, x 4, x 5] = x 8 := by
    rw [assocParam9_def]; simp; linarith
  refine ⟨?_, ?_, ?_⟩
  · simpa using hs1
  · simpa using hs2
  · simpa [hp7, hp8, hp9] using hs3

/-- **Orthonormal obstruction (line 1055)**: Proposition 2.1 cannot be satisfied when the rows
$\{A_1, A_2, A_3\}$ of $A$ form an orthonormal basis of $\mathbb{R}^3$. -/
theorem not_isPhiHarmonicAlg1_of_orthonormal {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hnorm : ∀ i : Fin 3, ‖rowVec A i‖ = 1)
    (horth : ∀ i j : Fin 3, i ≠ j → inner ℝ (rowVec A i) (rowVec A j) = 0)
    (p : Fin 6 → ℝ) (k : ThreeDimCommAlg1 p) :
    ¬IsPhiHarmonicAlg1 p (affineVecField A k) := by
  rw [isPhiHarmonicAlg1_affineVecField_iff]
  rintro ⟨hs1, hs2, hs3⟩
  have hn0 : ‖rowVec A 0‖ ^ 2 = 1 := by rw [hnorm 0]; norm_num
  have hn1 : ‖rowVec A 1‖ ^ 2 = 1 := by rw [hnorm 1]; norm_num
  have hn2 : ‖rowVec A 2‖ ^ 2 = 1 := by rw [hnorm 2]; norm_num
  have h01 : inner ℝ (rowVec A 0) (rowVec A 1) = 0 := horth 0 1 (by decide)
  have h02 : inner ℝ (rowVec A 0) (rowVec A 2) = 0 := horth 0 2 (by decide)
  have h12 : inner ℝ (rowVec A 1) (rowVec A 2) = 0 := horth 1 2 (by decide)
  rw [hn1, hn2, h12, h01] at hs1
  rw [hn1, hn2, h12, h02] at hs2
  rw [hn0, hn1, hn2, h12, assocParam7_def, assocParam9_def] at hs3
  have hp4 : p 4 = -p 0 := by linarith
  have hp5 : p 5 = -p 1 := by linarith
  rw [hp4, hp5] at hs3
  nlinarith [sq_nonneg (p 0 - p 3), sq_nonneg (p 1 + p 2)]

/-! ### 3. The $\varphi$-Harmonic Cyclic Algebra and Lemma 2.1 -/

/-- Canonical $3 \times 3$ matrix $A$ in `\eqref{eq:A}` making the 3D cyclic algebra
$\varphi$-harmonic. -/
def cyclicHarmonicMat : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, -1, 0], ![1, 0, -1], ![0, 1, 1]]

theorem cyclicHarmonicMat_def :
    cyclicHarmonicMat = Matrix.of ![![-1, -1, 0], ![1, 0, -1], ![0, 1, 1]] := by
  rw [cyclicHarmonicMat]

/-- Affine map $\varphi(x,y,z) = (-x - y + k_1, x - z + k_2, y + z + k_3) = A q + k$
(`\eqref{varfi:p:acyc1}`, `\eqref{eq:phiA}`). -/
def cyclicHarmonicMap (k : CyclicAlg3D) (q : Euclid3) : CyclicAlg3D :=
  affineVecField cyclicHarmonicMat k q

theorem cyclicHarmonicMap_def (k : CyclicAlg3D) (q : Euclid3) :
    cyclicHarmonicMap k q = affineVecField cyclicHarmonicMat k q := by
  rfl

@[simp, grind =]
theorem coord_zero_cyclicHarmonicMap (k : CyclicAlg3D) (q : Euclid3) :
    coord 0 (cyclicHarmonicMap k q) = -q 0 - q 1 + coord 0 k := by
  simp [cyclicHarmonicMap, cyclicHarmonicMat, Fin.sum_univ_three]; ring

@[simp, grind =]
theorem coord_one_cyclicHarmonicMap (k : CyclicAlg3D) (q : Euclid3) :
    coord 1 (cyclicHarmonicMap k q) = q 0 - q 2 + coord 1 k := by
  simp [cyclicHarmonicMap, cyclicHarmonicMat, Fin.sum_univ_three]; ring

@[simp, grind =]
theorem coord_two_cyclicHarmonicMap (k : CyclicAlg3D) (q : Euclid3) :
    coord 2 (cyclicHarmonicMap k q) = q 1 + q 2 + coord 2 k := by
  simp [cyclicHarmonicMap, cyclicHarmonicMat, Fin.sum_univ_three]

@[simp, grind =]
theorem coord_vecPartialDeriv_cyclicHarmonicMap (k : CyclicAlg3D) (q : Euclid3) (i j : Fin 3) :
    coord i (vecPartialDeriv j (cyclicHarmonicMap k) q) = cyclicHarmonicMat i j := by
  have hfun : cyclicHarmonicMap k = affineVecField cyclicHarmonicMat k :=
    funext (cyclicHarmonicMap_def k)
  rw [hfun]
  exact coord_vecPartialDeriv_affineVecField cyclicHarmonicMat k q i j

theorem cyclicHarmonicMat_rowVec_norm_sq (i : Fin 3) :
    ‖rowVec cyclicHarmonicMat i‖ ^ 2 = 2 := by
  rw [norm_sq_rowVec]
  fin_cases i <;> norm_num [cyclicHarmonicMat]

theorem cyclicHarmonicMat_rowVec_inner (i j : Fin 3) (hij : i ≠ j) :
    inner ℝ (rowVec cyclicHarmonicMat i) (rowVec cyclicHarmonicMat j) = -1 := by
  rw [inner_rowVec]
  fin_cases i <;> fin_cases j <;>
    simp_all only [ne_eq, not_true_eq_false] <;>
    norm_num [cyclicHarmonicMat]

/-- **Corollary 2.1 (`\label{harmonic1}`, lines 1059–1101)**: for $\varphi(q) = A q + k$ in
`\eqref{varfi:p:acyc1}`, the 3D cyclic algebra $\mathbb{A}^3_1(0,1,0,0,1,0)$ is
$\varphi$-harmonic. -/
theorem isPhiHarmonicAlg1_cyclicHarmonicMap (k : CyclicAlg3D) :
    IsPhiHarmonicAlg1 cyclicParams (cyclicHarmonicMap k) := by
  have hfun : cyclicHarmonicMap k = affineVecField cyclicHarmonicMat k :=
    funext (cyclicHarmonicMap_def k)
  rw [hfun, isPhiHarmonicAlg1_affineVecField_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclicHarmonicMat_rowVec_norm_sq 1, cyclicHarmonicMat_rowVec_norm_sq 2,
      cyclicHarmonicMat_rowVec_inner 1 2 (by decide),
      cyclicHarmonicMat_rowVec_inner 0 1 (by decide),
      cyclicParams_zero, cyclicParams_two, cyclicParams_four]
    norm_num
  · rw [cyclicHarmonicMat_rowVec_norm_sq 1, cyclicHarmonicMat_rowVec_norm_sq 2,
      cyclicHarmonicMat_rowVec_inner 1 2 (by decide),
      cyclicHarmonicMat_rowVec_inner 0 2 (by decide),
      cyclicParams_one, cyclicParams_three, cyclicParams_five]
    norm_num
  · rw [cyclicHarmonicMat_rowVec_norm_sq 0, cyclicHarmonicMat_rowVec_norm_sq 1,
      cyclicHarmonicMat_rowVec_norm_sq 2, cyclicHarmonicMat_rowVec_inner 1 2 (by decide),
      assocParam7_cyclicParams, assocParam8_cyclicParams, assocParam9_cyclicParams]
    norm_num

/-- Linear part $u \mapsto A u$ of `cyclicHarmonicMap` acting on `CyclicAlg3D`. -/
def cyclicHarmonicLin : CyclicAlg3D →ₗ[ℝ] CyclicAlg3D where
  toFun u :=
    (-coord 0 u - coord 1 u) • e1 + (coord 0 u - coord 2 u) • e2 +
      (coord 1 u + coord 2 u) • e3
  map_add' u v := ext_coord fun i ↦ by fin_cases i <;> simp <;> ring
  map_smul' c u := ext_coord fun i ↦ by fin_cases i <;> simp <;> ring

@[simp, grind =]
theorem coord_zero_cyclicHarmonicLin (u : CyclicAlg3D) :
    coord 0 (cyclicHarmonicLin u) = -coord 0 u - coord 1 u := by
  simp [cyclicHarmonicLin]

@[simp, grind =]
theorem coord_one_cyclicHarmonicLin (u : CyclicAlg3D) :
    coord 1 (cyclicHarmonicLin u) = coord 0 u - coord 2 u := by
  simp [cyclicHarmonicLin]

@[simp, grind =]
theorem coord_two_cyclicHarmonicLin (u : CyclicAlg3D) :
    coord 2 (cyclicHarmonicLin u) = coord 1 u + coord 2 u := by
  simp [cyclicHarmonicLin]

theorem cyclicHarmonicMap_eq_cyclicHarmonicLin (k u : CyclicAlg3D) :
    cyclicHarmonicMap k u.toEuclid = cyclicHarmonicLin u + k := by
  refine ext_coord fun i ↦ ?_
  have hc : ∀ j : Fin 3, u.toEuclid j = coord j u := fun _ ↦ rfl
  fin_cases i <;> simp [hc]

theorem cyclicHarmonicLin_mem_nodalPlane (u : CyclicAlg3D) :
    cyclicHarmonicLin u ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  simp only [coord_zero_cyclicHarmonicLin, coord_one_cyclicHarmonicLin,
    coord_two_cyclicHarmonicLin]
  ring

/-- **Lemma 2.1 (`\label{lma:phi(A)}`, lines 1104–1126)**: basis action, kernel, and
$\Pi$-invariance of the linear map $A$. -/
theorem cyclicHarmonicLin_e2_sub_e3 :
    cyclicHarmonicLin (e2 - e3) = e2 - e1 := by
  refine ext_coord fun i ↦ ?_
  fin_cases i <;> simp

theorem cyclicHarmonicLin_e2_sub_e1 :
    cyclicHarmonicLin (e2 - e1) = -(e2 - e3) := by
  refine ext_coord fun i ↦ ?_
  fin_cases i <;> simp

theorem cyclicHarmonicMap_e2_sub_e3 (k : CyclicAlg3D) :
    cyclicHarmonicMap k (e2 - e3).toEuclid = e2 - e1 + k := by
  rw [cyclicHarmonicMap_eq_cyclicHarmonicLin, cyclicHarmonicLin_e2_sub_e3]

theorem cyclicHarmonicMap_e2_sub_e1 (k : CyclicAlg3D) :
    cyclicHarmonicMap k (e2 - e1).toEuclid = -(e2 - e3) + k := by
  rw [cyclicHarmonicMap_eq_cyclicHarmonicLin, cyclicHarmonicLin_e2_sub_e1]

theorem ker_cyclicHarmonicLin :
    LinearMap.ker cyclicHarmonicLin = Submodule.span ℝ {e1 - e2 + e3} := by
  ext u
  rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro h
    have h0 : coord 0 (cyclicHarmonicLin u) = 0 := by rw [h, coord_zero]
    have h1 : coord 1 (cyclicHarmonicLin u) = 0 := by rw [h, coord_zero]
    rw [coord_zero_cyclicHarmonicLin] at h0
    rw [coord_one_cyclicHarmonicLin] at h1
    refine ⟨coord 0 u, ext_coord fun i ↦ ?_⟩
    fin_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    refine ext_coord fun i ↦ ?_
    fin_cases i <;> simp

/-- Bundled $90^\circ$-rotation automorphism $A|_\Pi : \Pi \xrightarrow{\sim} \Pi$. -/
def cyclicHarmonicNodalEquiv : nodalPlane ≃ₗ[ℝ] nodalPlane where
  toFun u := ⟨cyclicHarmonicLin u.1, cyclicHarmonicLin_mem_nodalPlane u.1⟩
  invFun w := ⟨-cyclicHarmonicLin w.1, nodalPlane.neg_mem (cyclicHarmonicLin_mem_nodalPlane w.1)⟩
  map_add' u v := by ext1; simp
  map_smul' c u := by ext1; simp
  left_inv u := by
    ext1
    have hu := (mem_nodalPlane_iff u.1).mp u.2
    refine ext_coord fun i ↦ ?_
    fin_cases i <;> simp <;> linarith
  right_inv w := by
    ext1
    have hw := (mem_nodalPlane_iff w.1).mp w.2
    refine ext_coord fun i ↦ ?_
    fin_cases i <;> simp <;> linarith

theorem map_nodalPlane_cyclicHarmonicLin :
    nodalPlane.map cyclicHarmonicLin = nodalPlane := by
  apply le_antisymm
  · rintro _ ⟨u, _, rfl⟩
    exact cyclicHarmonicLin_mem_nodalPlane u
  · intro w hw
    refine ⟨(cyclicHarmonicNodalEquiv.symm ⟨w, hw⟩).1,
      (cyclicHarmonicNodalEquiv.symm ⟨w, hw⟩).2, ?_⟩
    exact congrArg Subtype.val (cyclicHarmonicNodalEquiv.apply_symm_apply ⟨w, hw⟩)

/-! ### 4. Cyclic Cauchy–Riemann System, Theorem 2.1, and Example 2.1 -/

/-- Nine-equation pre-twisted Cauchy–Riemann system `\eqref{eq:system1}` (lines 1205–1220) for
the 3D cyclic algebra and $\varphi(q) = A q + k$. -/
def SatisfiesCyclicCR9 (F : Euclid3 → CyclicAlg3D) (q : Euclid3) : Prop :=
  (-coord 0 (vecPartialDeriv 1 F q) + coord 0 (vecPartialDeriv 0 F q) -
      coord 1 (vecPartialDeriv 0 F q) + coord 2 (vecPartialDeriv 1 F q) = 0 ∧
    coord 0 (vecPartialDeriv 1 F q) - coord 1 (vecPartialDeriv 1 F q) +
      coord 1 (vecPartialDeriv 0 F q) - coord 2 (vecPartialDeriv 0 F q) = 0 ∧
    -coord 0 (vecPartialDeriv 0 F q) - coord 2 (vecPartialDeriv 1 F q) +
      coord 2 (vecPartialDeriv 0 F q) + coord 1 (vecPartialDeriv 1 F q) = 0) ∧
  (-coord 0 (vecPartialDeriv 2 F q) - coord 1 (vecPartialDeriv 0 F q) +
      coord 2 (vecPartialDeriv 2 F q) + coord 2 (vecPartialDeriv 0 F q) = 0 ∧
    coord 0 (vecPartialDeriv 2 F q) + coord 0 (vecPartialDeriv 0 F q) -
      coord 1 (vecPartialDeriv 2 F q) - coord 2 (vecPartialDeriv 0 F q) = 0 ∧
    -coord 0 (vecPartialDeriv 0 F q) - coord 2 (vecPartialDeriv 2 F q) +
      coord 1 (vecPartialDeriv 2 F q) + coord 1 (vecPartialDeriv 0 F q) = 0) ∧
  (-coord 0 (vecPartialDeriv 2 F q) + coord 1 (vecPartialDeriv 2 F q) -
      coord 1 (vecPartialDeriv 1 F q) + coord 2 (vecPartialDeriv 1 F q) = 0 ∧
    coord 0 (vecPartialDeriv 1 F q) - coord 1 (vecPartialDeriv 2 F q) +
      coord 2 (vecPartialDeriv 2 F q) - coord 2 (vecPartialDeriv 1 F q) = 0 ∧
    coord 0 (vecPartialDeriv 2 F q) - coord 0 (vecPartialDeriv 1 F q) -
      coord 2 (vecPartialDeriv 2 F q) + coord 1 (vecPartialDeriv 1 F q) = 0)

/-- Four-equation reduced cyclic Cauchy–Riemann system `\eqref{eq:system2}` (lines 1136–1139). -/
def SatisfiesCyclicCR4 (F : Euclid3 → CyclicAlg3D) (q : Euclid3) : Prop :=
  coord 0 (vecPartialDeriv 0 F q) - coord 0 (vecPartialDeriv 1 F q) -
      coord 1 (vecPartialDeriv 0 F q) + coord 2 (vecPartialDeriv 1 F q) = 0 ∧
    -coord 0 (vecPartialDeriv 0 F q) + coord 1 (vecPartialDeriv 1 F q) +
      coord 2 (vecPartialDeriv 0 F q) - coord 2 (vecPartialDeriv 1 F q) = 0 ∧
    -coord 0 (vecPartialDeriv 2 F q) - coord 1 (vecPartialDeriv 0 F q) +
      coord 2 (vecPartialDeriv 0 F q) + coord 2 (vecPartialDeriv 2 F q) = 0 ∧
    coord 0 (vecPartialDeriv 0 F q) + coord 0 (vecPartialDeriv 2 F q) -
      coord 1 (vecPartialDeriv 2 F q) - coord 2 (vecPartialDeriv 0 F q) = 0

theorem satisfiesCyclicCR4_iff (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    SatisfiesCyclicCR4 F q ↔
      (coord 0 (vecPartialDeriv 0 F q) - coord 0 (vecPartialDeriv 1 F q) -
          coord 1 (vecPartialDeriv 0 F q) + coord 2 (vecPartialDeriv 1 F q) = 0 ∧
        -coord 0 (vecPartialDeriv 0 F q) + coord 1 (vecPartialDeriv 1 F q) +
          coord 2 (vecPartialDeriv 0 F q) - coord 2 (vecPartialDeriv 1 F q) = 0 ∧
        -coord 0 (vecPartialDeriv 2 F q) - coord 1 (vecPartialDeriv 0 F q) +
          coord 2 (vecPartialDeriv 0 F q) + coord 2 (vecPartialDeriv 2 F q) = 0 ∧
        coord 0 (vecPartialDeriv 0 F q) + coord 0 (vecPartialDeriv 2 F q) -
          coord 1 (vecPartialDeriv 2 F q) - coord 2 (vecPartialDeriv 0 F q) = 0) :=
  Iff.rfl

/-- Equivalence between `SatisfiesPreTwistedCR (cyclicHarmonicMap k) F q`, the 9-equation system
`\eqref{eq:system1}`, and the 4-equation system `\eqref{eq:system2}` (Lemma 2.2, lines
1131–1226). -/
theorem satisfiesPreTwistedCR_cyclicHarmonic_iff_satisfiesCyclicCR9
    (k : CyclicAlg3D) (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    SatisfiesPreTwistedCR (cyclicHarmonicMap k) F q ↔ SatisfiesCyclicCR9 F q := by
  rw [satisfiesPreTwistedCR_iff]
  have hcoord : ∀ (u v w z : CyclicAlg3D),
      u * v = w * z ↔
        coord 0 (u * v) = coord 0 (w * z) ∧
        coord 1 (u * v) = coord 1 (w * z) ∧
        coord 2 (u * v) = coord 2 (w * z) := fun u v w z ↦
    ⟨fun h ↦ ⟨by rw [h], by rw [h], by rw [h]⟩,
     fun ⟨h0, h1, h2⟩ ↦ ext_coord fun i ↦ by fin_cases i <;> assumption⟩
  rw [hcoord, hcoord, hcoord]
  simp only [coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic,
    coord_vecPartialDeriv_cyclicHarmonicMap, cyclicHarmonicMat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, SatisfiesCyclicCR9]
  constructor
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩⟩
  · rintro ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩⟩

theorem satisfiesCyclicCR9_iff_satisfiesCyclicCR4 (F : Euclid3 → CyclicAlg3D) (q : Euclid3) :
    SatisfiesCyclicCR9 F q ↔ SatisfiesCyclicCR4 F q := by
  constructor
  · rintro ⟨⟨h1, _, _⟩, ⟨h4, h5, _⟩, ⟨_, h8, _⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨e1, e2, e3, e4⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩,
           ⟨by linarith, by linarith, by linarith⟩⟩

/-- **Exact characterization of $\varphi\mathbb{A}$-differentiability for the cyclic algebra**
(repaired Lemma 2.2): a differentiable map `F` is `(cyclicHarmonicMap k)`-differentiable at `q`
if and only if `SatisfiesCyclicCR4 F q` holds and its partial derivatives at `q` lie in the
nodal plane $\Pi$. -/
theorem exists_hasPreTwistedDerivAt_cyclicHarmonic_iff
    (k : CyclicAlg3D) {F : Euclid3 → CyclicAlg3D} {q : Euclid3} (hF : DifferentiableAt ℝ F q) :
    (∃ F' : CyclicAlg3D, HasPreTwistedDerivAt (cyclicHarmonicMap k) F F' q) ↔
      SatisfiesCyclicCR4 F q ∧
        vecPartialDeriv 0 F q ∈ nodalPlane ∧
        vecPartialDeriv 1 F q ∈ nodalPlane ∧
        vecPartialDeriv 2 F q ∈ nodalPlane := by
  constructor
  · rintro ⟨F', h⟩
    have hcr : SatisfiesCyclicCR4 F q :=
      (satisfiesCyclicCR9_iff_satisfiesCyclicCR4 F q).mp
        ((satisfiesPreTwistedCR_cyclicHarmonic_iff_satisfiesCyclicCR9 k F q).mp
          h.satisfiesPreTwistedCR)
    refine ⟨hcr, ?_, ?_, ?_⟩ <;>
    · rw [h.vecPartialDeriv_eq]
      refine nodalPlane_mul_mem_right ?_ F'
      rw [mem_nodalPlane_iff]
      simp [cyclicHarmonicMat]
  · rintro ⟨⟨e1, e2, e3, e4⟩, hp0, hp1, hp2⟩
    rw [mem_nodalPlane_iff] at hp0 hp1 hp2
    have ha_mem : vecPartialDeriv 0 (cyclicHarmonicMap k) q ∈ nodalPlane := by
      rw [mem_nodalPlane_iff]
      simp [cyclicHarmonicMat]
    have ha_ne : vecPartialDeriv 0 (cyclicHarmonicMap k) q ≠ 0 := fun ha0 ↦ by
      have h0 : coord 0 (vecPartialDeriv 0 (cyclicHarmonicMap k) q) = 0 := by rw [ha0, coord_zero]
      simp [cyclicHarmonicMat] at h0
    obtain ⟨F', _, hF'_mul⟩ :=
      (existsUnique_mem_nodalPlane_mul_eq ha_mem hp0 ha_ne).exists
    have h0_eq : vecPartialDeriv 0 F q = F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q :=
      hF'_mul.symm
    have h1_eq : vecPartialDeriv 1 F q = F' * vecPartialDeriv 1 (cyclicHarmonicMap k) q := by
      refine ext_coord fun i ↦ ?_
      have hc0 : coord 0 (vecPartialDeriv 0 F q) =
          coord 0 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      have hc1 : coord 1 (vecPartialDeriv 0 F q) =
          coord 1 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      have hc2 : coord 2 (vecPartialDeriv 0 F q) =
          coord 2 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      simp only [coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic,
        coord_vecPartialDeriv_cyclicHarmonicMap, cyclicHarmonicMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hc0 hc1 hc2 ⊢
      fin_cases i <;> simp [cyclicHarmonicMat] <;> linarith
    have h2_eq : vecPartialDeriv 2 F q = F' * vecPartialDeriv 2 (cyclicHarmonicMap k) q := by
      refine ext_coord fun i ↦ ?_
      have hc0 : coord 0 (vecPartialDeriv 0 F q) =
          coord 0 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      have hc1 : coord 1 (vecPartialDeriv 0 F q) =
          coord 1 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      have hc2 : coord 2 (vecPartialDeriv 0 F q) =
          coord 2 (F' * vecPartialDeriv 0 (cyclicHarmonicMap k) q) := by rw [h0_eq]
      simp only [coord_zero_mul_cyclic, coord_one_mul_cyclic, coord_two_mul_cyclic,
        coord_vecPartialDeriv_cyclicHarmonicMap, cyclicHarmonicMat, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hc0 hc1 hc2 ⊢
      fin_cases i <;> simp [cyclicHarmonicMat] <;> linarith
    refine ⟨F', (hasPreTwistedDerivAt_iff _ _ _ _).mpr
      ⟨differentiableAt_affineVecField _ _ q, hF, fun v ↦ ?_⟩⟩
    rw [fderiv_apply_eq_sum_vecPartialDeriv F q v,
      fderiv_apply_eq_sum_vecPartialDeriv (cyclicHarmonicMap k) q v,
      Fin.sum_univ_three, Fin.sum_univ_three, h0_eq, h1_eq, h2_eq]
    simp only [mul_add, mul_smul_comm]

/-- For a $\Pi$-valued differentiable vector field `F`, `SatisfiesCyclicCR4 F q` is both
necessary and sufficient for `(cyclicHarmonicMap k)`-differentiability at `q`. -/
theorem exists_hasPreTwistedDerivAt_cyclicHarmonic_of_mem_nodalPlane_iff
    (k : CyclicAlg3D) {F : Euclid3 → CyclicAlg3D} (hF_plane : ∀ p : Euclid3, F p ∈ nodalPlane)
    {q : Euclid3} (hF : DifferentiableAt ℝ F q) :
    (∃ F' : CyclicAlg3D, HasPreTwistedDerivAt (cyclicHarmonicMap k) F F' q) ↔
      SatisfiesCyclicCR4 F q := by
  rw [exists_hasPreTwistedDerivAt_cyclicHarmonic_iff k hF]
  have hmem : ∀ j : Fin 3, vecPartialDeriv j F q ∈ nodalPlane := fun j ↦ by
    rw [mem_nodalPlane_iff, vecPartialDeriv_eq_fderiv]
    let sumCLM : CyclicAlg3D →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun u ↦ coord 0 u + coord 1 u + coord 2 u
          map_add' := fun u v ↦ by simp; ring
          map_smul' := fun c u ↦ by simp; ring }
    have hzero : (⇑sumCLM ∘ F) = 0 := funext fun p ↦ by
      change coord 0 (F p) + coord 1 (F p) + coord 2 (F p) = 0
      exact (mem_nodalPlane_iff (F p)).mp (hF_plane p)
    have hd := (sumCLM.hasFDerivAt.comp q hF.hasFDerivAt).fderiv
    rw [hzero, fderiv_zero] at hd
    have h0 := congrArg (· (EuclideanSpace.single j (1 : ℝ))) hd
    simpa [sumCLM] using h0.symm
  exact ⟨fun h ↦ h.1, fun hcr ↦ ⟨hcr, hmem 0, hmem 1, hmem 2⟩⟩

/-- **Erratum 5 counterexample (Lemma 2.2, lines 1131–1142)**: the linear vector field
$\mathbf{F}(x, y, z) = x (e_1 + e_2 + e_3)$ satisfies both `SatisfiesCyclicCR9` and
`SatisfiesCyclicCR4` everywhere, yet is not $\varphi\mathbb{A}$-differentiable at any point. -/
theorem erratum_cyclicCR4_without_nodalPlane_counterexample (k : CyclicAlg3D) (q : Euclid3) :
    let F : Euclid3 → CyclicAlg3D := fun p ↦ (p 0) • (e1 + e2 + e3)
    SatisfiesCyclicCR9 F q ∧ SatisfiesCyclicCR4 F q ∧
      ¬∃ F' : CyclicAlg3D, HasPreTwistedDerivAt (cyclicHarmonicMap k) F F' q := by
  intro F
  let L : Euclid3 →L[ℝ] CyclicAlg3D :=
    LinearMap.toContinuousLinearMap
      { toFun := F
        map_add' := fun p₁ p₂ ↦ by simp only [F, PiLp.add_apply, add_smul]
        map_smul' := fun r p ↦ by
          simp only [F, PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] }
  have hF_diff : DifferentiableAt ℝ F q := L.differentiableAt
  have hp : ∀ j : Fin 3, vecPartialDeriv j F q =
      if j = 0 then (e1 + e2 + e3 : CyclicAlg3D) else 0 := fun j ↦ by
    rw [vecPartialDeriv_eq_fderiv]
    change fderiv ℝ L q (EuclideanSpace.single j (1 : ℝ)) = _
    rw [L.fderiv]
    fin_cases j <;> simp [L, F]
  have hcr4 : SatisfiesCyclicCR4 F q := by
    simp [SatisfiesCyclicCR4, hp]
  refine ⟨(satisfiesCyclicCR9_iff_satisfiesCyclicCR4 F q).mpr hcr4, hcr4, ?_⟩
  rw [exists_hasPreTwistedDerivAt_cyclicHarmonic_iff k hF_diff]
  rintro ⟨_, hp0, _, _⟩
  simp only [hp, ↓reduceIte, mem_nodalPlane_iff, coord_add, coord_e1, coord_e2, coord_e3,
    Fin.isValue, one_ne_zero, Fin.reduceEq, add_zero, zero_add] at hp0
  norm_num at hp0

/-- **Theorem 2.1 (`\label{teo:0}`, lines 1229–1243)**: for the 3D cyclic algebra and
$\varphi(q) = A q + k$ (`\eqref{eq:phiA}`), any $C^2$ vector field $\mathbf{F}$ that is twice
$\varphi\mathbb{A}$-differentiable on an open set $\mathcal{U}$ is harmonic ($\Delta \mathbf{F} =
\mathbf{0}$ and $\Delta F^i = 0$ for $i = 1, 2, 3$). -/
theorem laplacian_eq_zero_of_cyclicHarmonic (k : CyclicAlg3D)
    {F F' : Euclid3 → CyclicAlg3D} {F'' : CyclicAlg3D} {U : Set Euclid3} {q : Euclid3}
    (hU : IsOpen U) (hq : q ∈ U) (hF2 : ContDiffAt ℝ 2 F q)
    (hF' : HasPreTwistedDerivOn (cyclicHarmonicMap k) F F' U)
    (hF'' : HasPreTwistedDerivAt (cyclicHarmonicMap k) F' F'' q) :
    Laplacian.laplacian F q = 0 ∧
      ∀ i : Fin 3, Laplacian.laplacian (fun p ↦ coord i (F p)) q = 0 := by
  have hharm := (isPhiHarmonicAlg1_cyclicHarmonicMap k).2 q
  have hlap : Laplacian.laplacian F q = 0 :=
    laplacian_eq_zero_of_sum_sq_eq_zero hU hq
      (fun p _ ↦ fderiv_affineVecField_eq_const cyclicHarmonicMat k p q) hharm hF2 hF' hF''
  refine ⟨hlap, fun i ↦ ?_⟩
  let coordCLM : CyclicAlg3D →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u ↦ coord i u
        map_add' := fun u v ↦ coord_add i u v
        map_smul' := fun c u ↦ coord_smul i c u }
  exact (hF2.laplacian_CLM_comp_left (l := coordCLM)).trans
    ((congrArg coordCLM hlap).trans (map_zero coordCLM))

/-- **Example 2.1 (`\eqref{ej:F-plane}`, lines 1256–1285)**: the quadratic
$\varphi\mathbb{A}$-polynomial $\mathbf{F}(q) = \varphi(q)^2$ for $\varphi(q) = A q$ ($k = 0$) is
$\Pi$-valued and harmonic, while having nonzero divergence and curl. -/
def cyclicQuadExample (q : Euclid3) : CyclicAlg3D :=
  (cyclicHarmonicMap 0 q) ^ 2

theorem cyclicQuadExample_def (q : Euclid3) :
    cyclicQuadExample q = (cyclicHarmonicMap 0 q) ^ 2 := by
  rfl

@[simp, grind =]
theorem coord_zero_cyclicQuadExample (q : Euclid3) :
    coord 0 (cyclicQuadExample q) =
      (q 0 + q 1) ^ 2 + 2 * (q 0 - q 2) * (q 1 + q 2) := by
  rw [cyclicQuadExample_def, sq, coord_zero_mul_cyclic]
  simp only [coord_zero_cyclicHarmonicMap, coord_one_cyclicHarmonicMap,
    coord_two_cyclicHarmonicMap, coord_zero, add_zero]
  ring

@[simp, grind =]
theorem coord_one_cyclicQuadExample (q : Euclid3) :
    coord 1 (cyclicQuadExample q) =
      (q 1 + q 2) ^ 2 - 2 * (q 0 + q 1) * (q 0 - q 2) := by
  rw [cyclicQuadExample_def, sq, coord_one_mul_cyclic]
  simp only [coord_zero_cyclicHarmonicMap, coord_one_cyclicHarmonicMap,
    coord_two_cyclicHarmonicMap, coord_zero, add_zero]
  ring

@[simp, grind =]
theorem coord_two_cyclicQuadExample (q : Euclid3) :
    coord 2 (cyclicQuadExample q) =
      (q 0 - q 2) ^ 2 - 2 * (q 0 + q 1) * (q 1 + q 2) := by
  rw [cyclicQuadExample_def, sq, coord_two_mul_cyclic]
  simp only [coord_zero_cyclicHarmonicMap, coord_one_cyclicHarmonicMap,
    coord_two_cyclicHarmonicMap, coord_zero, add_zero]
  ring

theorem cyclicQuadExample_mem_nodalPlane (q : Euclid3) :
    cyclicQuadExample q ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  simp only [coord_zero_cyclicQuadExample, coord_one_cyclicQuadExample,
    coord_two_cyclicQuadExample]
  ring

theorem laplacian_cyclicQuadExample_eq_zero (q : Euclid3) :
    Laplacian.laplacian cyclicQuadExample q = 0 := by
  have hφ_diff : ∀ p : Euclid3, DifferentiableAt ℝ (cyclicHarmonicMap 0) p :=
    fun p ↦ differentiableAt_affineVecField cyclicHarmonicMat 0 p
  have hF' : HasPreTwistedDerivOn (cyclicHarmonicMap 0) cyclicQuadExample
      (fun p ↦ (2 : ℝ) • cyclicHarmonicMap 0 p) Set.univ :=
    (hasPreTwistedDerivOn_iff _ _ _ _).mpr fun p _ ↦ by
      have h2 := (hasPreTwistedDerivAt_iff _ _ _ _).mp (hasPreTwistedDerivAt_pow_self (hφ_diff p) 2)
      refine (hasPreTwistedDerivAt_iff _ _ _ _).mpr ⟨h2.1, ?_, fun v ↦ ?_⟩
      · have hsq : cyclicQuadExample = fun r ↦ cyclicHarmonicMap 0 r ^ 2 :=
          funext cyclicQuadExample_def
        rw [hsq]
        exact h2.2.1
      · have hsq : cyclicQuadExample = fun r ↦ cyclicHarmonicMap 0 r ^ 2 :=
          funext cyclicQuadExample_def
        rw [hsq, h2.2.2 v]
        simp [two_smul, add_mul, two_mul]
  have hF'' : HasPreTwistedDerivAt (cyclicHarmonicMap 0)
      (fun p ↦ (2 : ℝ) • cyclicHarmonicMap 0 p) ((2 : ℝ) • (1 : CyclicAlg3D)) q :=
    (hasPreTwistedDerivAt_self (hφ_diff q)).const_smul 2
  have hp : ∀ j : Fin 3, ContDiff ℝ 2 (fun p : Euclid3 ↦ p j) :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).contDiff
  have hc0 : ContDiff ℝ 2 (fun p ↦ coord 0 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 0 (cyclicQuadExample p)) =
        fun p ↦ (p 0 + p 1) ^ 2 + (2 : ℝ) * ((p 0 - p 2) * (p 1 + p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 0).add (hp 1)).pow 2).add
      ((((hp 0).sub (hp 2)).mul ((hp 1).add (hp 2))).const_smul (2 : ℝ))
  have hc1 : ContDiff ℝ 2 (fun p ↦ coord 1 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 1 (cyclicQuadExample p)) =
        fun p ↦ (p 1 + p 2) ^ 2 - (2 : ℝ) * ((p 0 + p 1) * (p 0 - p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 1).add (hp 2)).pow 2).sub
      ((((hp 0).add (hp 1)).mul ((hp 0).sub (hp 2))).const_smul (2 : ℝ))
  have hc2 : ContDiff ℝ 2 (fun p ↦ coord 2 (cyclicQuadExample p)) := by
    have heq : (fun p ↦ coord 2 (cyclicQuadExample p)) =
        fun p ↦ (p 0 - p 2) ^ 2 - (2 : ℝ) * ((p 0 + p 1) * (p 1 + p 2)) :=
      funext fun p ↦ by simp [mul_assoc]
    rw [heq]
    exact (((hp 0).sub (hp 2)).pow 2).sub
      ((((hp 0).add (hp 1)).mul ((hp 1).add (hp 2))).const_smul (2 : ℝ))
  have hF2 : ContDiff ℝ 2 cyclicQuadExample := by
    have hdecomp : cyclicQuadExample = fun p ↦
        coord 0 (cyclicQuadExample p) • e1 + coord 1 (cyclicQuadExample p) • e2 +
          coord 2 (cyclicQuadExample p) • e3 := funext fun p ↦
      ext_coord fun i ↦ by fin_cases i <;> simp
    rw [hdecomp]
    exact ((hc0.smul contDiff_const).add (hc1.smul contDiff_const)).add (hc2.smul contDiff_const)
  exact (laplacian_eq_zero_of_cyclicHarmonic 0 isOpen_univ (Set.mem_univ q)
    hF2.contDiffAt hF' hF'').1

theorem divergence_and_curl_cyclicQuadExample (q : Euclid3) :
    Curvilinear.divergence (fun i p ↦ coord i (cyclicQuadExample p)) q =
      -4 * q 0 + 4 * q 1 + 8 * q 2 ∧
    curl3D (fun p ↦ (cyclicQuadExample p).toEuclid) q =
      (-4 * (q 0 + 2 * q 1 + q 2) • e1 - 4 * (2 * q 0 + q 1 - q 2) • e3).toEuclid := by
  have hp : ∀ j : Fin 3, HasFDerivAt (fun p : Euclid3 ↦ p j)
      (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ) q :=
    fun j ↦ (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).hasFDerivAt
  have hd0 : HasFDerivAt (fun p ↦ coord 0 (cyclicQuadExample p)) _ q :=
    ((((hp 0).add (hp 1)).mul ((hp 0).add (hp 1))).add
      ((((hp 0).sub (hp 2)).mul ((hp 1).add (hp 2))).const_mul (2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [coord_zero_cyclicQuadExample, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          ring)
  have hd1 : HasFDerivAt (fun p ↦ coord 1 (cyclicQuadExample p)) _ q :=
    ((((hp 1).add (hp 2)).mul ((hp 1).add (hp 2))).sub
      ((((hp 0).add (hp 1)).mul ((hp 0).sub (hp 2))).const_mul (2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [coord_one_cyclicQuadExample, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          ring)
  have hd2 : HasFDerivAt (fun p ↦ coord 2 (cyclicQuadExample p)) _ q :=
    ((((hp 0).sub (hp 2)).mul ((hp 0).sub (hp 2))).sub
      ((((hp 0).add (hp 1)).mul ((hp 1).add (hp 2))).const_mul (2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p ↦ by
          simp only [coord_two_cyclicQuadExample, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
          ring)
  have hp0 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun p ↦ coord 0 (cyclicQuadExample p)) q =
      _ := fun j ↦ by
    rw [Curvilinear.partialDeriv_eq_fderiv, hd0.fderiv]
  have hp1 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun p ↦ coord 1 (cyclicQuadExample p)) q =
      _ := fun j ↦ by
    rw [Curvilinear.partialDeriv_eq_fderiv, hd1.fderiv]
  have hp2 : ∀ j : Fin 3, Curvilinear.partialDeriv j (fun p ↦ coord 2 (cyclicQuadExample p)) q =
      _ := fun j ↦ by
    rw [Curvilinear.partialDeriv_eq_fderiv, hd2.fderiv]
  refine ⟨?_, ?_⟩
  · rw [Curvilinear.divergence_def, Fin.sum_univ_three, hp0 0, hp1 1, hp2 2]
    simp; ring
  · have h4 : (4 : CyclicAlg3D) = (4 : ℝ) • (1 : CyclicAlg3D) := by
      rw [show (4 : CyclicAlg3D) = 1 + 1 + 1 + 1 by norm_num]; module
    ext i
    fin_cases i
    · change curl3D (fun p ↦ (cyclicQuadExample p).toEuclid) q 0 =
        coord 0 (-4 * (q 0 + 2 * q 1 + q 2) • e1 - 4 * (2 * q 0 + q 1 - q 2) • e3)
      rw [curl3D_apply_zero]
      have h2' : (fun p ↦ (cyclicQuadExample p).toEuclid 2) =
          fun p ↦ coord 2 (cyclicQuadExample p) := rfl
      have h1' : (fun p ↦ (cyclicQuadExample p).toEuclid 1) =
          fun p ↦ coord 1 (cyclicQuadExample p) := rfl
      rw [h2', h1', hp2 1, hp1 2]
      simp [h4]; ring
    · change curl3D (fun p ↦ (cyclicQuadExample p).toEuclid) q 1 =
        coord 1 (-4 * (q 0 + 2 * q 1 + q 2) • e1 - 4 * (2 * q 0 + q 1 - q 2) • e3)
      rw [curl3D_apply_one]
      have h0' : (fun p ↦ (cyclicQuadExample p).toEuclid 0) =
          fun p ↦ coord 0 (cyclicQuadExample p) := rfl
      have h2' : (fun p ↦ (cyclicQuadExample p).toEuclid 2) =
          fun p ↦ coord 2 (cyclicQuadExample p) := rfl
      rw [h0', h2', hp0 2, hp2 0]
      simp [h4]; ring
    · change curl3D (fun p ↦ (cyclicQuadExample p).toEuclid) q 2 =
        coord 2 (-4 * (q 0 + 2 * q 1 + q 2) • e1 - 4 * (2 * q 0 + q 1 - q 2) • e3)
      rw [curl3D_apply_two]
      have h1' : (fun p ↦ (cyclicQuadExample p).toEuclid 1) =
          fun p ↦ coord 1 (cyclicQuadExample p) := rfl
      have h0' : (fun p ↦ (cyclicQuadExample p).toEuclid 0) =
          fun p ↦ coord 0 (cyclicQuadExample p) := rfl
      rw [h1', h0', hp1 0, hp0 1]
      simp [h4]; ring

end Papers.arxiv_2312_05093
