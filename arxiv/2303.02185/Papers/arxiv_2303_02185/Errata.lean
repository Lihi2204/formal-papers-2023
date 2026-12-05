module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hassan Abdelraouf, Eric Feron, and Jeff Shamma,
"Algebraic Lyapunov Functions for Homogeneous Dynamic Systems", arXiv:2303.02185 (v1),
https://arxiv.org/abs/2303.02185. Original paper copyright (c) 2023 Hassan Abdelraouf, Eric Feron,
and Jeff Shamma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors or copyright holders is implied. See
Papers/arxiv-2303.02185/README.md. -/

public import Papers.arxiv_2303_02185.Example
public import Papers.arxiv_2303_02185.MonomialGram

/-!
# Source Discrepancies, Counterexamples, and Sharp Repairs

This module records compiling counterexamples and sharp repairs for the two mathematical
discrepancies in `arXiv:2303.02185v1` (`main.tex`), documented in
`README.md#formalization-notes`:

1. **Section 2, Definition 1 (`main.tex`, lines 58–61)**:
   - The displayed homogeneity equation is printed as $f(\lambda x) = \lambda^{\nu + 1} x$, omitting
     $f$ on the right-hand side. Even for the linear system $\dot{x} = -x$ (`exampleVecField`,
     which has degree $\nu = 0$), `not_literal_homogeneity_eq_one_neg_eye` shows that
     $f(\lambda x) = \lambda^{0 + 1} x$ fails, whereas `IsHomogeneousField 0 exampleVecField`
     ($f(\lambda x) = \lambda^{\nu + 1} f(x)$) holds.
2. **Section 4, Proof of Proposition 1 (`main.tex`, lines 117–139)**:
   - First, `examplePoly_sub_const_not_nonneg` shows that in the paper's own Section 5 example
     $P(y) = (y_1 - 1)^2 + (y_2 + 1)^2 - 4$, $P(y) - M_0 = P(y) - P(0)$ takes negative values
     inside the invariant disk (e.g., $P(1, -1) - P(0) = -2 < 0$) and therefore cannot equal
     $z(y)^{\mathsf{T}} Q z(y)$ globally for any positive semidefinite matrix $Q$.
   - Second, `exists_posDef_gram_with_radial_grad_neg` constructs an explicit symmetric positive
     definite matrix $Q_{\mathrm{ce}} \in \mathbb{R}^{5 \times 5}$ and quartic polynomial
     $P_{\mathrm{ce}}$ with $P_{\mathrm{ce}}(y) - P_{\mathrm{ce}}(0) =
     z(y)^{\mathsf{T}} Q_{\mathrm{ce}} z(y)$ for all $y \in \mathbb{R}^2$, yet
     $\langle \nabla P_{\mathrm{ce}}(y_0), y_0 \rangle =
     2 z(y_0)^{\mathsf{T}} T Q_{\mathrm{ce}} z(y_0) = -1/5 < 0$ at $y_0 = (1, 0) \ne 0$,
     disproving the claim in `main.tex` lines 134–139 that $Q > 0$ and $T > 0$ alone imply
     $2 z(y)^{\mathsf{T}} T Q z(y) > 0$ for all $y \ne 0$.
   - `repaired_radial_grad_pos_of_symmPart` and `repaired_radial_grad_pos_of_starConvex` supply the
     sharp repairs under $(T Q + Q T) > 0$ and under star-convexity with radial transversality.

## Main declarations

* `not_literal_homogeneity_eq_one_neg_eye`, `linearVecField_satisfies_repaired_homogeneity`.
* `examplePoly_sub_const_not_nonneg`, `counterexampleGramMatrix2D`,
  `counterexampleGramMatrix2D_isSymm`, `counterexampleGramMatrix2D_posDef`,
  `counterexampleQuarticPoly2D`, `exists_posDef_gram_with_radial_grad_neg`,
  `repaired_radial_grad_pos_of_symmPart`, `repaired_radial_grad_pos_of_starConvex`.

## Source correspondence

* Section 2, Definition 1 (`main.tex`, lines 58–61):
  `not_literal_homogeneity_eq_one_neg_eye`, `linearVecField_satisfies_repaired_homogeneity`.
* Section 4, Proof of Proposition 1 (`main.tex`, lines 117–139):
  `examplePoly_sub_const_not_nonneg`, `counterexampleGramMatrix2D`,
  `counterexampleGramMatrix2D_posDef`, `counterexampleQuarticPoly2D`,
  `exists_posDef_gram_with_radial_grad_neg`, `repaired_radial_grad_pos_of_symmPart`,
  `repaired_radial_grad_pos_of_starConvex`.
-/

public section

namespace Papers.arxiv_2303_02185

open Matrix MvPolynomial
open scoped RealInnerProductSpace

/-! ### 1. Erratum 1: Missing $f$ on the Right-Hand Side of Definition 1 -/

section DefinitionOneErratum

/-- **Counterexample to the literal displayed formula in Definition 1 (`main.tex`, line 60)**:
for the linear system `exampleVecField` ($f(x) = -x$, homogeneous of degree $\nu = 0$), the
literal equation $f(\lambda x) = \lambda^{0 + 1} x$ fails. -/
theorem not_literal_homogeneity_eq_one_neg_eye :
    ¬ (∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      exampleVecField (c • x) = (c ^ (0 + 1)) • x) := by
  intro h
  have h1 := h 1 (WithLp.toLp 2 ![1, 0])
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
  simp at h0
  norm_num at h0

/-- **Sharp repair of Definition 1**: with $f(\lambda x) = \lambda^{\nu + 1} f(x)$, every linear
system `linearVecField A` is homogeneous of degree `0`. -/
theorem linearVecField_satisfies_repaired_homogeneity {σ : Type*} [Fintype σ]
    (A : Matrix σ σ ℝ) : IsHomogeneousField 0 (linearVecField A) :=
  isHomogeneousField_zero_linearVecField A

end DefinitionOneErratum

/-! ### 2. Erratum 2: Global SOS Representation and $Q > 0 \implies z^{\mathsf{T}} T Q z > 0$ -/

section GramPositivityErratum

/-- **Counterexample to global positivity of $P(y) - M_0$ (`main.tex`, line 117)**:
in the paper's own Section 5 example `examplePoly`, $P(1, -1) - P(0, 0) = -2 < 0$, so $P(y) - M_0$
cannot equal $z(y)^{\mathsf{T}} Q z(y)$ globally for any positive semidefinite matrix $Q$. -/
theorem examplePoly_sub_const_not_nonneg :
    ∃ y : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval y examplePoly -
        MvPolynomial.eval (0 : EuclideanSpace ℝ (Fin 2)) examplePoly < 0 := by
  refine ⟨WithLp.toLp 2 ![1, -1], ?_⟩
  rw [eval_examplePoly, eval_zero_examplePoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

private def vec5 (a b c d e : ℝ) (i : Fin (stackedMonomialDim2D 2)) : ℝ :=
  if i.1 = 0 then a
  else if i.1 = 1 then b
  else if i.1 = 2 then c
  else if i.1 = 3 then d
  else e

private lemma stackedMonomialVec2D_two_vec5 (y : EuclideanSpace ℝ (Fin 2)) :
    stackedMonomialVec2D 2 y = vec5 (y 0 ^ 2) (y 0 * y 1) (y 1 ^ 2) (y 0) (y 1) := by
  ext i
  rw [stackedMonomialVec2D_two_eq]
  have hi : i.1 < 5 := by simpa [stackedMonomialDim2D_two] using i.2
  interval_cases h : i.1
  · have hi0 : i = ⟨0, by simp⟩ := Fin.ext h; rw [hi0]; rfl
  · have hi1 : i = ⟨1, by simp⟩ := Fin.ext h; rw [hi1]; rfl
  · have hi2 : i = ⟨2, by simp⟩ := Fin.ext h; rw [hi2]; rfl
  · have hi3 : i = ⟨3, by simp⟩ := Fin.ext h; rw [hi3]; rfl
  · have hi4 : i = ⟨4, by simp⟩ := Fin.ext h; rw [hi4]; rfl

private lemma degreeWeightDiag2D_two_vec5 :
    degreeWeightDiag2D 2 = vec5 2 2 2 1 1 := by
  ext i
  rw [degreeWeightDiag2D_two_eq]
  have hi : i.1 < 5 := by simpa [stackedMonomialDim2D_two] using i.2
  interval_cases h : i.1
  · have hi0 : i = ⟨0, by simp⟩ := Fin.ext h; rw [hi0]; rfl
  · have hi1 : i = ⟨1, by simp⟩ := Fin.ext h; rw [hi1]; rfl
  · have hi2 : i = ⟨2, by simp⟩ := Fin.ext h; rw [hi2]; rfl
  · have hi3 : i = ⟨3, by simp⟩ := Fin.ext h; rw [hi3]; rfl
  · have hi4 : i = ⟨4, by simp⟩ := Fin.ext h; rw [hi4]; rfl

private lemma sum_fin_stackedTwo (f : Fin (stackedMonomialDim2D 2) → ℝ) :
    ∑ i : Fin (stackedMonomialDim2D 2), f i =
      f ⟨0, by simp⟩ + f ⟨1, by simp⟩ + f ⟨2, by simp⟩ + f ⟨3, by simp⟩ + f ⟨4, by simp⟩ := by
  have h5 : (Finset.univ : Finset (Fin (stackedMonomialDim2D 2))) =
      {⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨4, by simp⟩} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff, Fin.ext_iff]
    have hj : j.1 < 5 := by simpa [stackedMonomialDim2D_two] using j.2
    omega
  rw [h5,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff]; omega),
    Finset.sum_singleton]
  ring

/-- Explicit $5 \times 5$ symmetric matrix
$$Q_{\mathrm{ce}} = \begin{pmatrix}
  1 & 0 & 0 & -7/5 & 0 \\
  0 & 1 & 0 & 0 & 0 \\
  0 & 0 & 1 & 0 & 0 \\
  -7/5 & 0 & 0 & 2 & 0 \\
  0 & 0 & 0 & 0 & 1
\end{pmatrix}$$
for $k = 2$ (`stackedMonomialDim2D 2 = 5`). -/
noncomputable def counterexampleGramMatrix2D :
    Matrix (Fin (stackedMonomialDim2D 2)) (Fin (stackedMonomialDim2D 2)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 ∧ j.1 = 3 then -(7 / 5)
    else if i.1 = 3 ∧ j.1 = 0 then -(7 / 5)
    else if i.1 = 3 ∧ j.1 = 3 then 2
    else if i.1 = j.1 then 1
    else 0

/-- `counterexampleGramMatrix2D` is symmetric. -/
theorem counterexampleGramMatrix2D_isSymm : counterexampleGramMatrix2D.IsSymm := by
  ext i j
  simp only [counterexampleGramMatrix2D, Matrix.transpose_apply, Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- `counterexampleGramMatrix2D` is strictly positive definite (`Q.PosDef`). -/
theorem counterexampleGramMatrix2D_posDef : counterexampleGramMatrix2D.PosDef := by
  have hherm : counterexampleGramMatrix2D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact counterexampleGramMatrix2D_isSymm.apply i j
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm ?_
  intro v hv
  let v0 : ℝ := v ⟨0, by simp⟩
  let v1 : ℝ := v ⟨1, by simp⟩
  let v2 : ℝ := v ⟨2, by simp⟩
  let v3 : ℝ := v ⟨3, by simp⟩
  let v4 : ℝ := v ⟨4, by simp⟩
  have heq :
      star v ⬝ᵥ (counterexampleGramMatrix2D *ᵥ v) =
        (v0 - (7 / 5) * v3) ^ 2 + (1 / 25) * v3 ^ 2 + v1 ^ 2 + v2 ^ 2 + v4 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, sum_fin_stackedTwo,
      counterexampleGramMatrix2D, Matrix.of_apply]
    norm_num
    dsimp only [v0, v1, v2, v3, v4]
    ring
  rw [heq]
  have hnonneg :
      0 ≤ (v0 - (7 / 5) * v3) ^ 2 + (1 / 25) * v3 ^ 2 + v1 ^ 2 + v2 ^ 2 + v4 ^ 2 := by
    positivity
  refine lt_of_le_of_ne hnonneg (Ne.symm fun h0 ↦ hv ?_)
  have hv1 : v1 = 0 := by nlinarith
  have hv2 : v2 = 0 := by nlinarith
  have hv3 : v3 = 0 := by nlinarith
  have hv4 : v4 = 0 := by nlinarith
  have hv0 : v0 = 0 := by nlinarith [hv3]
  ext j
  have hj : j.1 < 5 := by simpa [stackedMonomialDim2D_two] using j.2
  interval_cases hj_val : j.1
  · have : j = ⟨0, by simp⟩ := Fin.ext hj_val; rw [this]; exact hv0
  · have : j = ⟨1, by simp⟩ := Fin.ext hj_val; rw [this]; exact hv1
  · have : j = ⟨2, by simp⟩ := Fin.ext hj_val; rw [this]; exact hv2
  · have : j = ⟨3, by simp⟩ := Fin.ext hj_val; rw [this]; exact hv3
  · have : j = ⟨4, by simp⟩ := Fin.ext hj_val; rw [this]; exact hv4

/-- Explicit quartic polynomial
$P_{\mathrm{ce}}(y_1, y_2) = y_1^4 - \frac{14}{5} y_1^3 + 2 y_1^2 + y_1^2 y_2^2 + y_2^4 + y_2^2 - 1$
generated by `counterexampleGramMatrix2D`. -/
noncomputable def counterexampleQuarticPoly2D : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 - C (14 / 5) * X 0 ^ 3 + C 2 * X 0 ^ 2 + X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 + X 1 ^ 2 - C 1

/-- **Counterexample to `main.tex` lines 134–139**: `counterexampleGramMatrix2D` is symmetric and
strictly positive definite (`Q.PosDef`), `P_ce(y) - P_ce(0) = z(y)^T Q z(y)` holds for all
$y \in \mathbb{R}^2$, yet at the nonzero point $y_0 = (1, 0)$,
$\langle \nabla P_{\mathrm{ce}}(y_0), y_0 \rangle = 2 z(y_0)^{\mathsf{T}} T Q z(y_0) = -2/5 < 0$. -/
theorem exists_posDef_gram_with_radial_grad_neg :
    counterexampleGramMatrix2D.IsSymm ∧
    counterexampleGramMatrix2D.PosDef ∧
    (∀ y : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval y counterexampleQuarticPoly2D - counterexampleQuarticPoly2D.coeff 0 =
        gramQuadForm2D 2 counterexampleGramMatrix2D y) ∧
    ∃ y₀ : EuclideanSpace ℝ (Fin 2), y₀ ≠ 0 ∧
      ⟪counterexampleQuarticPoly2D.euclideanGrad y₀, y₀⟫ = -(2 / 5) ∧
      2 * dotProduct (stackedMonomialVec2D 2 y₀)
        ((degreeWeightDiagMatrix2D 2 * counterexampleGramMatrix2D) *ᵥ
          stackedMonomialVec2D 2 y₀) = -(2 / 5) := by
  have hcoeff : counterexampleQuarticPoly2D.coeff 0 = -1 := by
    rw [← constantCoeff_eq, ← eval_zero]
    simp [counterexampleQuarticPoly2D]
  have hP : ∀ y : EuclideanSpace ℝ (Fin 2),
      MvPolynomial.eval y counterexampleQuarticPoly2D - counterexampleQuarticPoly2D.coeff 0 =
        gramQuadForm2D 2 counterexampleGramMatrix2D y := by
    intro y
    rw [hcoeff]
    simp only [counterexampleQuarticPoly2D, map_sub, map_add, map_mul, map_pow, eval_X, eval_C,
      gramQuadForm2D_apply, stackedMonomialVec2D_two_vec5, dotProduct, Matrix.mulVec,
      sum_fin_stackedTwo, counterexampleGramMatrix2D, Matrix.of_apply, vec5]
    norm_num
    ring
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hy₀_ne : y₀ ≠ 0 := by
    intro h0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [y₀] at h
  have hgrad_val :
      2 * dotProduct (stackedMonomialVec2D 2 y₀)
        ((degreeWeightDiagMatrix2D 2 * counterexampleGramMatrix2D) *ᵥ
          stackedMonomialVec2D 2 y₀) = -(2 / 5) := by
    rw [degreeWeightDiagMatrix2D_def, degreeWeightDiag2D_two_vec5]
    simp only [y₀, stackedMonomialVec2D_two_vec5, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.diagonal, sum_fin_stackedTwo, counterexampleGramMatrix2D, Matrix.of_apply,
      Fin.ext_iff, vec5, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  have hinner_val : ⟪counterexampleQuarticPoly2D.euclideanGrad y₀, y₀⟫ = -(2 / 5) := by
    rw [inner_euclideanGrad_eq_two_dotProduct_mulVec counterexampleGramMatrix2D_isSymm hP y₀,
      hgrad_val]
  exact ⟨counterexampleGramMatrix2D_isSymm, counterexampleGramMatrix2D_posDef, hP,
    y₀, hy₀_ne, hinner_val, hgrad_val⟩

/-- **Sharp repair 1 (Gram-matrix condition)**: requiring $T Q + Q T > 0$ (which automatically
holds in the homogeneous degree-$2k$ case $T = k I$, $Q > 0$) guarantees
$\langle \nabla P(y), y \rangle > 0$ for all $y \ne 0$. -/
theorem repaired_radial_grad_pos_of_symmPart {k : ℕ} (hk : 1 ≤ k)
    {P : MvPolynomial (Fin 2) ℝ}
    {Q : Matrix (Fin (stackedMonomialDim2D k)) (Fin (stackedMonomialDim2D k)) ℝ}
    (hQ : Q.IsSymm)
    (hTQ : (degreeWeightDiagMatrix2D k * Q + Q * degreeWeightDiagMatrix2D k).PosDef)
    (hP : ∀ y : EuclideanSpace ℝ (Fin 2), eval y P - P.coeff 0 = gramQuadForm2D k Q y)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ :=
  inner_euclideanGrad_pos_of_symmPart_posDef hk hQ hTQ hP hy

/-- **Sharp repair 2 (general-dimension star-convexity condition)**: without any global SOS
hypothesis, star-convexity of `polySublevelSet P` about `0` together with radial transversality
$\langle \nabla P(y), y \rangle \ne 0$ on $\{P = 0\}$ guarantees
$\langle \nabla P(y), y \rangle > 0$ on $\{P = 0\}$ in any finite dimension. -/
theorem repaired_radial_grad_pos_of_starConvex {σ : Type*} [Fintype σ] {P : MvPolynomial σ ℝ}
    (hstar : StarConvex ℝ (0 : EuclideanSpace ℝ σ) (polySublevelSet P))
    {y : EuclideanSpace ℝ σ} (hy : y ∈ polyZeroSet P)
    (hrad : ⟪P.euclideanGrad y, y⟫ ≠ 0) :
    0 < ⟪P.euclideanGrad y, y⟫ :=
  inner_euclideanGrad_self_pos_of_starConvex hstar hy hrad

end GramPositivityErratum

end Papers.arxiv_2303_02185
