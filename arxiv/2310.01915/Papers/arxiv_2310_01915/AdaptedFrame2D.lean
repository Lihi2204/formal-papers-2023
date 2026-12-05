module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Sattin, L. Salasnich, "Revisiting the
   Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems", arXiv:2310.01915
   (v1), https://arxiv.org/abs/2310.01915, DOI: https://doi.org/10.1016/j.physd.2024.134067.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01915.HamiltonianVariational
public import PaperLib.Analysis.ODE.RouthHurwitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Adapted Phase-Space Frame and Projected $3 \times 3$ Variational Matrix ($N = 2$)

Formalizes Subsection 2.1 (`Eq:5`--`Eq:7a`) of F. Sattin and L. Salasnich, *Revisiting the
Toda-Brumer-Duff criterion for order-chaos transition in dynamical systems* (`arXiv:2310.01915v1`,
`toda5.tex` lines 173--234), proving all results under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_01915.kineticNorm2D`, `Papers.arxiv_2310_01915.phaseNorm2D`:
  kinetic momentum norm $\mathcal{K} = \sqrt{p_x^2 + p_y^2}$ and phase-space normalization
  $Q = \sqrt{V_x^2 + V_y^2 + \mathcal{K}^2}$ (`Eq:5`, `Eq:5.1`).
- `Papers.arxiv_2310_01915.frame2D`, `Papers.arxiv_2310_01915.frame2DBasis`:
  local orthonormal frame $\{\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$ in
  $\mathbb{R}^4$ (`Eq:5`), with geometric alignment to $\nabla H$ (`frame2D_zero_mem_grad`),
  the Hamiltonian flow (`frame2D_one_mem_flow`), and isoenergetic tangency
  (`frame2D_tangent_energy`).
- `Papers.arxiv_2310_01915.tbdVariationalMatrix2D`,
  `Papers.arxiv_2310_01915.projectedMatrixW`:
  $4 \times 4$ variational matrix $\hat{\mathbf{M}}$ identified with
  `tbdVariationalMatrix`, its $3 \times 3$ energy-surface projection
  $W_{ij} = \langle \mathbf{e}_{i+1}, \hat{\mathbf{M}} \mathbf{e}_{j+1} \rangle$, and the
  projected ODE `hasDerivAt_projected_alpha` (`Eq:5.11`--`Eq:5.2a`).
- `Papers.arxiv_2310_01915.charpolyC2`, `Papers.arxiv_2310_01915.charpolyC1`,
  `Papers.arxiv_2310_01915.charpolyC0`: exact characteristic polynomial coefficients of
  $\hat{\mathbf{W}}$ (`Eq:7`), together with `charpoly_projectedMatrixW_eq` and
  `det_projectedMatrixW_sub_scalar`.
- `Papers.arxiv_2310_01915.erratum_eq7a_counterexample`: explicit counterexample demonstrating
  that the printed denominators $Q^3$ (in $c_1$) and $Q^4$ (in $c_0$) of `Eq:7a` disagree with
  the true characteristic polynomial coefficients (all three have denominator $Q^2$).

## Source correspondence

- `Eq:5`, `Eq:5.1`: `kineticNorm2D`, `kineticNorm2D_eq_sqrt_energy`, `phaseNorm2D`, `frame2D`,
  `frame2D_orthonormal`, `frame2DBasis`, `frame2D_zero_mem_grad`, `frame2D_one_mem_flow`,
  `frame2D_tangent_energy`.
- `Eq:5.11`, `Eq:5.2a`: `tbdVariationalMatrix2D`, `tbdVariationalMatrix2D_eq_reindex`,
  `projectedMatrixW`, `hasDerivAt_projected_alpha`.
- `Eq:7`, `Eq:7a`: `scaledProjectedMatrixW`, `charpolyC2`, `charpolyC1`, `charpolyC0`,
  `trace_projectedMatrixW`, `neg_principalMinorSum_two_projectedMatrixW`, `det_projectedMatrixW`,
  `charpoly_projectedMatrixW_eq`, `det_projectedMatrixW_sub_scalar`.

## Formalization notes

- `Eq:7a` (`toda5.tex` lines 228--231): the paper prints denominators $Q^3$ for $c_1$ and $Q^4$
  for $c_0$, whereas the true characteristic polynomial $\det(\hat{\mathbf{W}} - \lambda I)$
  has denominator $Q^2 = V_x^2 + V_y^2 + p_x^2 + p_y^2$ in all three coefficients
  $c_2, c_1, c_0$; see `erratum_eq7a_counterexample`.
-/

namespace Papers.arxiv_2310_01915

open scoped InnerProductSpace Matrix

public section

/-! ### 1. Kinetic and Total Phase-Space Norms (`Eq:5`, `Eq:5.1`) -/

/-- Kinetic momentum norm $\mathcal{K} = \sqrt{p_x^2 + p_y^2}$ in $N = 2$ (`toda5.tex:186`). -/
noncomputable def kineticNorm2D (px py : ℝ) : ℝ :=
  Real.sqrt (px ^ 2 + py ^ 2)

theorem kineticNorm2D_def :
    kineticNorm2D = fun px py ↦ Real.sqrt (px ^ 2 + py ^ 2) := by
  rfl

@[simp]
theorem kineticNorm2D_apply (px py : ℝ) :
    kineticNorm2D px py = Real.sqrt (px ^ 2 + py ^ 2) := by
  rfl

theorem kineticNorm2D_sq (px py : ℝ) :
    kineticNorm2D px py ^ 2 = px ^ 2 + py ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Along an energy level $E = \frac{1}{2}(p_x^2 + p_y^2) + V(x,y)$ (`Eq:5.1`), the kinetic
norm equals $\mathcal{K} = \sqrt{2(E - V)}$ (`toda5.tex:186`). -/
theorem kineticNorm2D_eq_sqrt_energy {px py Vxy E : ℝ}
    (hE : E = (1 / 2 : ℝ) * (px ^ 2 + py ^ 2) + Vxy) :
    kineticNorm2D px py = Real.sqrt (2 * (E - Vxy)) := by
  rw [kineticNorm2D_apply, show 2 * (E - Vxy) = px ^ 2 + py ^ 2 by linarith]

/-- Total phase-space norm $Q = \sqrt{V_x^2 + V_y^2 + p_x^2 + p_y^2}$ (`toda5.tex:186`). -/
noncomputable def phaseNorm2D (vx vy px py : ℝ) : ℝ :=
  Real.sqrt (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)

theorem phaseNorm2D_def :
    phaseNorm2D = fun vx vy px py ↦ Real.sqrt (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) := by
  rfl

theorem phaseNorm2D_apply (vx vy px py : ℝ) :
    phaseNorm2D vx vy px py = Real.sqrt (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) := by
  rfl

theorem phaseNorm2D_eq_kineticNorm2D (vx vy px py : ℝ) :
    phaseNorm2D vx vy px py = Real.sqrt (vx ^ 2 + vy ^ 2 + kineticNorm2D px py ^ 2) := by
  rw [phaseNorm2D_apply, kineticNorm2D_sq, add_assoc]

theorem phaseNorm2D_sq (vx vy px py : ℝ) :
    phaseNorm2D vx vy px py ^ 2 = vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem phaseNorm2D_pos_iff (vx vy px py : ℝ) :
    0 < phaseNorm2D vx vy px py ↔ vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0 := by
  rw [phaseNorm2D_apply, Real.sqrt_pos]
  constructor
  · intro h
    by_contra h0
    push Not at h0
    rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simp at h
  · rintro (h | h | h | h) <;> positivity

theorem phaseNorm2D_ne_zero {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    phaseNorm2D vx vy px py ≠ 0 :=
  ((phaseNorm2D_pos_iff vx vy px py).mpr hQ).ne'

theorem sum_sq_ne_zero_of_ne {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 ≠ 0 := by
  rw [← phaseNorm2D_sq]
  exact pow_ne_zero 2 (phaseNorm2D_ne_zero hQ)

/-! ### 2. Local Orthonormal Frame `Eq:5` and Geometric Correspondence -/

/-- Local orthonormal phase-space frame $\{\mathbf{e}_0, \mathbf{e}_1, \mathbf{e}_2,
\mathbf{e}_3\}$ in $\mathbb{R}^4$ (`Eq:5`, `toda5.tex:179--186`). -/
noncomputable def frame2D (vx vy px py : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
  ![(phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vx, vy, px, py],
    (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![px, py, -vx, -vy],
    (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![-py, px, -vy, vx],
    (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vy, -vx, -py, px]]

theorem frame2D_def :
    frame2D = fun vx vy px py ↦
      ![(phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vx, vy, px, py],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![px, py, -vx, -vy],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![-py, px, -vy, vx],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vy, -vx, -py, px]] := by
  rfl

theorem frame2D_apply (vx vy px py : ℝ) (i : Fin 4) :
    frame2D vx vy px py i =
      ![(phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vx, vy, px, py],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![px, py, -vx, -vy],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![-py, px, -vy, vx],
        (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vy, -vx, -py, px]] i := by
  rfl

@[simp]
theorem frame2D_zero (vx vy px py : ℝ) :
    frame2D vx vy px py 0 =
      (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vx, vy, px, py] := by
  rfl

@[simp]
theorem frame2D_one (vx vy px py : ℝ) :
    frame2D vx vy px py 1 =
      (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![px, py, -vx, -vy] := by
  rfl

@[simp]
theorem frame2D_two (vx vy px py : ℝ) :
    frame2D vx vy px py 2 =
      (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![-py, px, -vy, vx] := by
  rfl

@[simp]
theorem frame2D_three (vx vy px py : ℝ) :
    frame2D vx vy px py 3 =
      (phaseNorm2D vx vy px py)⁻¹ • WithLp.toLp 2 ![vy, -vx, -py, px] := by
  rfl

/-- At every regular phase-space point with $Q > 0$, `frame2D` is an orthonormal family in
$\mathbb{R}^4$ (`Eq:5`). -/
theorem frame2D_orthonormal {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    Orthonormal ℝ (frame2D vx vy px py) := by
  have hsq : phaseNorm2D vx vy px py ^ 2 = vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 :=
    phaseNorm2D_sq vx vy px py
  have hsum_ne : vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne hQ
  rw [orthonormal_iff_ite]
  intro i j
  by_cases hij : i = j
  · subst hij
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, ↓reduceIte,
        PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        frame2D_zero, frame2D_one, frame2D_two, frame2D_three, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] <;>
      · trans (phaseNorm2D vx vy px py)⁻¹ ^ 2 * (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)
        · ring
        · rw [inv_pow, hsq, inv_mul_cancel₀ hsum_ne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    fin_cases i <;> fin_cases j <;>
      try exact absurd rfl hij
    all_goals
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        frame2D_zero, frame2D_one, frame2D_two, frame2D_three, PiLp.smul_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      ring

/-- The local frame `frame2D` promoted to an `OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4))`
at any non-equilibrium phase-space point. -/
noncomputable def frame2DBasis {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  OrthonormalBasis.mk (frame2D_orthonormal hQ)
    ((frame2D_orthonormal hQ).linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge

theorem frame2DBasis_def {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    frame2DBasis hQ =
      OrthonormalBasis.mk (frame2D_orthonormal hQ)
        ((frame2D_orthonormal hQ).linearIndependent.span_eq_top_of_card_eq_finrank
          (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).ge := by
  rfl

@[simp]
theorem frame2DBasis_apply {vx vy px py : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (i : Fin 4) :
    frame2DBasis hQ i = frame2D vx vy px py i := by
  rw [frame2DBasis_def, OrthonormalBasis.coe_mk]

/-- Geometric correspondence for $\mathbf{e}_0$ (`toda5.tex:192`): the phase-space differential of
`mechanicalHamiltonian pot` at `(q, p)` is $Q \langle \mathbf{e}_0, \cdot \rangle$. -/
theorem frame2D_zero_mem_grad {pot : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q p : EuclideanSpace ℝ (Fin 2)} {vx vy : ℝ}
    (hpot : HasFDerivAt pot (innerSL ℝ (WithLp.toLp 2 ![vx, vy])) q)
    (u : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (mechanicalHamiltonian pot) (q, p)
        (WithLp.toLp 2 ![u 0, u 1], WithLp.toLp 2 ![u 2, u 3]) =
      phaseNorm2D vx vy (p 0) (p 1) * ⟪frame2D vx vy (p 0) (p 1) 0, u⟫_ℝ := by
  have hH := hasFDerivAt_mechanicalHamiltonian (p := p) hpot
  rw [hH.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
    frame2D_zero, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  by_cases hQ : phaseNorm2D vx vy (p 0) (p 1) = 0
  · have hsum : vx ^ 2 + vy ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 = 0 := by
      rw [← phaseNorm2D_sq, hQ]; ring
    have hvx : vx = 0 := by nlinarith [sq_nonneg vy, sq_nonneg (p 0), sq_nonneg (p 1)]
    have hvy : vy = 0 := by nlinarith [sq_nonneg vx, sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy, sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy, sq_nonneg (p 0)]
    simp [hvx, hvy, hp0, hp1]
  · field_simp [hQ]
    ring

/-- The kernel of `fderiv ℝ (mechanicalHamiltonian pot) (q, p)` coincides with the orthogonal
complement of $\mathbf{e}_0$ at every non-equilibrium point. -/
theorem frame2D_fderiv_eq_zero_iff {pot : EuclideanSpace ℝ (Fin 2) → ℝ}
    {q p : EuclideanSpace ℝ (Fin 2)} {vx vy : ℝ}
    (hpot : HasFDerivAt pot (innerSL ℝ (WithLp.toLp 2 ![vx, vy])) q)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ p 0 ≠ 0 ∨ p 1 ≠ 0) (u : EuclideanSpace ℝ (Fin 4)) :
    fderiv ℝ (mechanicalHamiltonian pot) (q, p)
        (WithLp.toLp 2 ![u 0, u 1], WithLp.toLp 2 ![u 2, u 3]) = 0 ↔
      ⟪frame2D vx vy (p 0) (p 1) 0, u⟫_ℝ = 0 := by
  rw [frame2D_zero_mem_grad hpot u]
  simp [phaseNorm2D_ne_zero hQ]

/-- Geometric correspondence for $\mathbf{e}_1$ (`toda5.tex:193`): $\mathbf{e}_1$ is aligned
along the Hamiltonian vector field `(p, -∇V(q))` up to the positive scale factor $Q$. -/
theorem frame2D_one_mem_flow {gradPot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {q p : EuclideanSpace ℝ (Fin 2)} {vx vy : ℝ}
    (hgrad : gradPot q = WithLp.toLp 2 ![vx, vy])
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ p 0 ≠ 0 ∨ p 1 ≠ 0) :
    WithLp.toLp 2
        ((phaseSpaceSumEquivProd 2).symm (mechanicalHamiltonianField gradPot (q, p)) ∘
          finSumFinEquiv.symm) =
      phaseNorm2D vx vy (p 0) (p 1) • frame2D vx vy (p 0) (p 1) 1 := by
  have hne := phaseNorm2D_ne_zero hQ
  have hl0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) = 0 := by decide
  have hl1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) = 1 := by decide
  have hr0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0) = 2 := by decide
  have hr1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1) = 3 := by decide
  have hsymm :
      (phaseSpaceSumEquivProd 2).symm (mechanicalHamiltonianField gradPot (q, p)) =
        (phaseNorm2D vx vy (p 0) (p 1) • frame2D vx vy (p 0) (p 1) 1).ofLp ∘
          finSumFinEquiv := by
    rw [LinearEquiv.symm_apply_eq, mechanicalHamiltonianField_apply, hgrad,
      phaseSpaceSumEquivProd_apply]
    ext i
    · fin_cases i
      · simp [hl0, smul_smul, mul_inv_cancel₀ hne]
      · simp [hl1, smul_smul, mul_inv_cancel₀ hne]
    · fin_cases i
      · simp [hr0, smul_smul, mul_inv_cancel₀ hne]
      · simp [hr1, smul_smul, mul_inv_cancel₀ hne]
  have hvec :
      (phaseSpaceSumEquivProd 2).symm (mechanicalHamiltonianField gradPot (q, p)) ∘
          finSumFinEquiv.symm =
        (phaseNorm2D vx vy (p 0) (p 1) • frame2D vx vy (p 0) (p 1) 1).ofLp := by
    ext k
    rw [Function.comp_apply, hsymm, Function.comp_apply, Equiv.apply_symm_apply]
  rw [hvec]

/-- The vectors $\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3$ are orthogonal to
$(V_x, V_y, p_x, p_y)$, spanning the hyperplane tangent to $H = E$ (`Eq:5.11`). -/
theorem frame2D_tangent_energy (vx vy px py : ℝ) (i : Fin 3) :
    ⟪WithLp.toLp 2 ![vx, vy, px, py], frame2D vx vy px py i.succ⟫_ℝ = 0 := by
  fin_cases i <;>
    simp [PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial] <;>
    ring

/-! ### 3. Projected $3 \times 3$ Variational Matrix $\hat{\mathbf{W}}$ (`Eq:5.11`--`Eq:5.2a`) -/

/-- Explicit $4 \times 4$ Toda-Brumer-Duff variational matrix for $N = 2$ (`Eq:4`),
corresponding to a symmetric $2 \times 2$ potential Hessian
$\begin{pmatrix} V_{xx} & V_{xy} \\ V_{xy} & V_{yy} \end{pmatrix}$. -/
def tbdVariationalMatrix2D (vxx vxy vyy : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-vxx, -vxy, 0, 0], ![-vxy, -vyy, 0, 0]]

theorem tbdVariationalMatrix2D_def (vxx vxy vyy : ℝ) :
    tbdVariationalMatrix2D vxx vxy vyy =
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-vxx, -vxy, 0, 0], ![-vxy, -vyy, 0, 0]] := by
  rfl

@[simp]
theorem tbdVariationalMatrix2D_apply (vxx vxy vyy : ℝ) (i j : Fin 4) :
    tbdVariationalMatrix2D vxx vxy vyy i j =
      ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-vxx, -vxy, 0, 0], ![-vxy, -vyy, 0, 0]] i j := by
  rfl

/-- Identification of `tbdVariationalMatrix2D` with `tbdVariationalMatrix` reindexed along
`finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4`. -/
theorem tbdVariationalMatrix2D_eq_reindex (vxx vxy vyy : ℝ) :
    tbdVariationalMatrix2D vxx vxy vyy =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (tbdVariationalMatrix (Matrix.of ![![vxx, vxy], ![vxy, vyy]])) := by
  have h0 : (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 := by decide
  have h2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := by decide
  have h3 : (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, h0, h1, h2, h3]

/-- Projected $3 \times 3$ variational matrix
$W_{ij} = \mathbf{e}_{i+1} \cdot \hat{\mathbf{M}} \cdot \mathbf{e}_{j+1}$
on the energy-surface tangent subspace (`toda5.tex:204`). -/
noncomputable def projectedMatrixW (vx vy px py vxx vxy vyy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    ⟪frame2D vx vy px py i.succ,
      WithLp.toLp 2 (tbdVariationalMatrix2D vxx vxy vyy *ᵥ (frame2D vx vy px py j.succ).ofLp)⟫_ℝ

theorem projectedMatrixW_def (vx vy px py vxx vxy vyy : ℝ) :
    projectedMatrixW vx vy px py vxx vxy vyy =
      Matrix.of fun i j ↦
        ⟪frame2D vx vy px py i.succ,
          WithLp.toLp 2
            (tbdVariationalMatrix2D vxx vxy vyy *ᵥ (frame2D vx vy px py j.succ).ofLp)⟫_ℝ := by
  rfl

@[simp]
theorem projectedMatrixW_apply (vx vy px py vxx vxy vyy : ℝ) (i j : Fin 3) :
    projectedMatrixW vx vy px py vxx vxy vyy i j =
      ⟪frame2D vx vy px py i.succ,
        WithLp.toLp 2
          (tbdVariationalMatrix2D vxx vxy vyy *ᵥ (frame2D vx vy px py j.succ).ofLp)⟫_ℝ := by
  rfl

/-- Reduced tangent ODE (`Eq:5.2a`, `toda5.tex:197--210`): if the displacement vector
$\mathbf{D}(s) = \sum_{j=0}^{2} \alpha_j(s) \mathbf{e}_{j+1}$ lies in the tangent subspace
(`Eq:5.11`) and its derivative at `t` agrees with $\hat{\mathbf{M}} \mathbf{D}(t)$ upon
orthogonal projection onto $\mathrm{span}\{\mathbf{e}_1, \mathbf{e}_2, \mathbf{e}_3\}$, then
$\dot{\bm{\alpha}}(t) = \hat{\mathbf{W}}\,\bm{\alpha}(t)$. -/
theorem hasDerivAt_projected_alpha {vx vy px py vxx vxy vyy : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0)
    {α : ℝ → Fin 3 → ℝ} {D : ℝ → Fin 4 → ℝ} {v : Fin 4 → ℝ} {t : ℝ}
    (hD_eq : ∀ s, D s = ∑ j : Fin 3, α s j • (frame2D vx vy px py j.succ).ofLp)
    (hD : HasDerivAt D v t)
    (hproj : ∀ i : Fin 3,
      ⟪frame2D vx vy px py i.succ, WithLp.toLp 2 v⟫_ℝ =
        ⟪frame2D vx vy px py i.succ,
          WithLp.toLp 2 (tbdVariationalMatrix2D vxx vxy vyy *ᵥ D t)⟫_ℝ) :
    HasDerivAt α (projectedMatrixW vx vy px py vxx vxy vyy *ᵥ α t) t := by
  have hon := orthonormal_iff_ite.mp (frame2D_orthonormal hQ)
  have hD_comp : ∀ k : Fin 4, HasDerivAt (fun s ↦ D s k) (v k) t :=
    hasDerivAt_pi.mp hD
  rw [hasDerivAt_pi]
  intro i
  have hcoord : ∀ s, α s i = ∑ k : Fin 4, frame2D vx vy px py i.succ k * D s k := by
    intro s
    have hinner : ⟪frame2D vx vy px py i.succ, WithLp.toLp 2 (D s)⟫_ℝ = α s i := by
      have hvec : WithLp.toLp 2 (D s) = ∑ j : Fin 3, α s j • frame2D vx vy px py j.succ := by
        ext k
        simp [hD_eq s, Finset.sum_apply]
      rw [hvec, inner_sum]
      simp only [inner_smul_right]
      rw [Finset.sum_eq_single i]
      · rw [hon i.succ i.succ]
        simp
      · intro j _ hji
        rw [hon i.succ j.succ,
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.succ_inj.mp h).symm hji, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsum : ⟪frame2D vx vy px py i.succ, WithLp.toLp 2 (D s)⟫_ℝ =
        ∑ k : Fin 4, frame2D vx vy px py i.succ k * D s k := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    exact (hsum.symm.trans hinner).symm
  have hderiv_sum :
      HasDerivAt (fun s ↦ ∑ k : Fin 4, frame2D vx vy px py i.succ k * D s k)
        (∑ k : Fin 4, frame2D vx vy px py i.succ k * v k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hD_comp k).const_mul _
  have hrhs :
      ∑ k : Fin 4, frame2D vx vy px py i.succ k * v k =
        (projectedMatrixW vx vy px py vxx vxy vyy *ᵥ α t) i := by
    have hv_inner :
        ∑ k : Fin 4, frame2D vx vy px py i.succ k * v k =
          ⟪frame2D vx vy px py i.succ, WithLp.toLp 2 v⟫_ℝ := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hv_inner, hproj i]
    have hDt : tbdVariationalMatrix2D vxx vxy vyy *ᵥ D t =
        ∑ j : Fin 3, α t j •
          (tbdVariationalMatrix2D vxx vxy vyy *ᵥ (frame2D vx vy px py j.succ).ofLp) := by
      rw [hD_eq t, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul]
    have hW_vec :
        WithLp.toLp 2 (tbdVariationalMatrix2D vxx vxy vyy *ᵥ D t) =
          ∑ j : Fin 3, α t j •
            WithLp.toLp 2
              (tbdVariationalMatrix2D vxx vxy vyy *ᵥ (frame2D vx vy px py j.succ).ofLp) := by
      ext k
      simp [hDt, Finset.sum_apply]
    rw [hW_vec, inner_sum]
    simp only [inner_smul_right, Matrix.mulVec, dotProduct, projectedMatrixW_apply, mul_comm]
  rw [← hrhs]
  exact hderiv_sum.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord)

/-- Specialization of `hasDerivAt_projected_alpha` when `D` solves `D'(t) = M2D *ᵥ D(t)`
directly without needing an explicit normal projection. -/
theorem hasDerivAt_projected_alpha_of_exact {vx vy px py vxx vxy vyy : ℝ}
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0)
    {α : ℝ → Fin 3 → ℝ} {D : ℝ → Fin 4 → ℝ} {t : ℝ}
    (hD_eq : ∀ s, D s = ∑ j : Fin 3, α s j • (frame2D vx vy px py j.succ).ofLp)
    (hD : HasDerivAt D (tbdVariationalMatrix2D vxx vxy vyy *ᵥ D t) t) :
    HasDerivAt α (projectedMatrixW vx vy px py vxx vxy vyy *ᵥ α t) t :=
  hasDerivAt_projected_alpha hQ hD_eq hD fun _ ↦ rfl

/-! ### 4. Scaled Polynomial Form and Characteristic Polynomial (`Eq:7`--`Eq:7a`) -/

/-- Pure polynomial matrix $Q^2 \hat{\mathbf{W}}$ with division-free entries in
`(vx, vy, px, py, vxx, vxy, vyy)`. -/
def scaledProjectedMatrixW (vx vy px py vxx vxy vyy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy),
        py * vx - px * vy - vxx * py * vx + vxy * px * vx - vxy * py * vy + vyy * px * vy,
        (vxx - vyy) * vx * vy + vxy * (vy ^ 2 - vx ^ 2)],
      ![py * vx - px * vy + vxx * px * vy + vxy * py * vy - vxy * px * vx - vyy * vx * py,
        px * vx * (1 - vyy) + py * vy * (1 - vxx) + vxy * (px * vy + py * vx),
        px ^ 2 + py ^ 2 + vxx * vy ^ 2 - 2 * vxy * vx * vy + vyy * vx ^ 2],
      ![(vxx - vyy) * px * py + vxy * (py ^ 2 - px ^ 2),
        -vx ^ 2 - vy ^ 2 - vxx * py ^ 2 + 2 * vxy * px * py - vyy * px ^ 2,
        px * vx * (vyy - 1) + py * vy * (vxx - 1) - vxy * (px * vy + py * vx)]]

theorem scaledProjectedMatrixW_def (vx vy px py vxx vxy vyy : ℝ) :
    scaledProjectedMatrixW vx vy px py vxx vxy vyy =
      Matrix.of
        ![![px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy),
            py * vx - px * vy - vxx * py * vx + vxy * px * vx - vxy * py * vy + vyy * px * vy,
            (vxx - vyy) * vx * vy + vxy * (vy ^ 2 - vx ^ 2)],
          ![py * vx - px * vy + vxx * px * vy + vxy * py * vy - vxy * px * vx - vyy * vx * py,
            px * vx * (1 - vyy) + py * vy * (1 - vxx) + vxy * (px * vy + py * vx),
            px ^ 2 + py ^ 2 + vxx * vy ^ 2 - 2 * vxy * vx * vy + vyy * vx ^ 2],
          ![(vxx - vyy) * px * py + vxy * (py ^ 2 - px ^ 2),
            -vx ^ 2 - vy ^ 2 - vxx * py ^ 2 + 2 * vxy * px * py - vyy * px ^ 2,
            px * vx * (vyy - 1) + py * vy * (vxx - 1) - vxy * (px * vy + py * vx)]] := by
  rfl

@[simp]
theorem scaledProjectedMatrixW_apply (vx vy px py vxx vxy vyy : ℝ) (i j : Fin 3) :
    scaledProjectedMatrixW vx vy px py vxx vxy vyy i j =
      ![![px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy),
          py * vx - px * vy - vxx * py * vx + vxy * px * vx - vxy * py * vy + vyy * px * vy,
          (vxx - vyy) * vx * vy + vxy * (vy ^ 2 - vx ^ 2)],
        ![py * vx - px * vy + vxx * px * vy + vxy * py * vy - vxy * px * vx - vyy * vx * py,
          px * vx * (1 - vyy) + py * vy * (1 - vxx) + vxy * (px * vy + py * vx),
          px ^ 2 + py ^ 2 + vxx * vy ^ 2 - 2 * vxy * vx * vy + vyy * vx ^ 2],
        ![(vxx - vyy) * px * py + vxy * (py ^ 2 - px ^ 2),
          -vx ^ 2 - vy ^ 2 - vxx * py ^ 2 + 2 * vxy * px * py - vyy * px ^ 2,
          px * vx * (vyy - 1) + py * vy * (vxx - 1) - vxy * (px * vy + py * vx)]] i j := by
  rfl

/-- Exact scaling identity $\hat{\mathbf{W}} = Q^{-2} \cdot (Q^2 \hat{\mathbf{W}})$. -/
theorem projectedMatrixW_eq_inv_smul_scaled (vx vy px py vxx vxy vyy : ℝ) :
    projectedMatrixW vx vy px py vxx vxy vyy =
      (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)⁻¹ •
        scaledProjectedMatrixW vx vy px py vxx vxy vyy := by
  have hsq : phaseNorm2D vx vy px py ^ 2 = vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 :=
    phaseNorm2D_sq vx vy px py
  have hs0 : (0 : Fin 3).succ = 1 := rfl
  have hs1 : (1 : Fin 3).succ = 2 := rfl
  have hs2 : (2 : Fin 3).succ = 3 := rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [projectedMatrixW_apply, Matrix.smul_apply, smul_eq_mul,
      scaledProjectedMatrixW_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hs0, hs1, hs2,
      PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial, frame2D_one,
      frame2D_two, frame2D_three, PiLp.smul_apply, Matrix.mulVec, dotProduct,
      tbdVariationalMatrix2D_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.isValue]
  all_goals
    rw [← hsq]
    ring

/-- Polynomial trace identity for `scaledProjectedMatrixW`. -/
theorem trace_scaledProjectedMatrixW (vx vy px py vxx vxy vyy : ℝ) :
    (scaledProjectedMatrixW vx vy px py vxx vxy vyy).trace =
      px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy) := by
  rw [Matrix.trace_fin_three]
  simp only [scaledProjectedMatrixW_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Polynomial order-2 principal minor sum identity for `scaledProjectedMatrixW`:
$Q^2 = V_x^2 + V_y^2 + p_x^2 + p_y^2$ divides the minor sum identically. -/
theorem principalMinorSum_two_scaledProjectedMatrixW (vx vy px py vxx vxy vyy : ℝ) :
    (scaledProjectedMatrixW vx vy px py vxx vxy vyy).principalMinorSum 2 =
      (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) *
        (vxx * (py ^ 2 + vy ^ 2) + vyy * (px ^ 2 + vx ^ 2) -
          2 * vxy * (px * py + vx * vy)) := by
  rw [Matrix.principalMinorSum_two_fin_three]
  simp only [scaledProjectedMatrixW_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Polynomial determinant identity for `scaledProjectedMatrixW`:
$Q^4 = (V_x^2 + V_y^2 + p_x^2 + p_y^2)^2$ divides the determinant identically. -/
theorem det_scaledProjectedMatrixW (vx vy px py vxx vxy vyy : ℝ) :
    (scaledProjectedMatrixW vx vy px py vxx vxy vyy).det =
      -(vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) ^ 2 *
        (px * vx * (vxy ^ 2 + vyy - vxx * vyy) +
          py * vy * (vxy ^ 2 + vxx - vxx * vyy) - vxy * (py * vx + px * vy)) := by
  rw [Matrix.det_fin_three]
  simp only [scaledProjectedMatrixW_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Exact quadratic coefficient $c_2 = \mathrm{tr}(\hat{\mathbf{W}})$ (`Eq:7`--`Eq:7a`). -/
noncomputable def charpolyC2 (vx vy px py vxx vxy vyy : ℝ) : ℝ :=
  (px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy)) /
    (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)

theorem charpolyC2_def (vx vy px py vxx vxy vyy : ℝ) :
    charpolyC2 vx vy px py vxx vxy vyy =
      (px * vx * (vxx - 1) + py * vy * (vyy - 1) + vxy * (py * vx + px * vy)) /
        (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) := by
  rfl

/-- Exact linear coefficient $c_1 = -M_2(\hat{\mathbf{W}})$ with true denominator $Q^2$
(`Eq:7`). -/
noncomputable def charpolyC1 (vx vy px py vxx vxy vyy : ℝ) : ℝ :=
  -(vxx * (py ^ 2 + vy ^ 2) + vyy * (px ^ 2 + vx ^ 2) - 2 * vxy * (px * py + vx * vy)) /
    (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)

theorem charpolyC1_def (vx vy px py vxx vxy vyy : ℝ) :
    charpolyC1 vx vy px py vxx vxy vyy =
      -(vxx * (py ^ 2 + vy ^ 2) + vyy * (px ^ 2 + vx ^ 2) - 2 * vxy * (px * py + vx * vy)) /
        (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) := by
  rfl

/-- Exact constant coefficient $c_0 = \det(\hat{\mathbf{W}})$ with true denominator $Q^2$
(`Eq:7`). -/
noncomputable def charpolyC0 (vx vy px py vxx vxy vyy : ℝ) : ℝ :=
  -(px * vx * (vxy ^ 2 + vyy - vxx * vyy) + py * vy * (vxy ^ 2 + vxx - vxx * vyy) -
      vxy * (py * vx + px * vy)) /
    (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2)

theorem charpolyC0_def (vx vy px py vxx vxy vyy : ℝ) :
    charpolyC0 vx vy px py vxx vxy vyy =
      -(px * vx * (vxy ^ 2 + vyy - vxx * vyy) + py * vy * (vxy ^ 2 + vxx - vxx * vyy) -
          vxy * (py * vx + px * vy)) /
        (vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2) := by
  rfl

/-- Trace formula $\mathrm{tr}(\hat{\mathbf{W}}) = c_2$. -/
theorem trace_projectedMatrixW {vx vy px py : ℝ} (vxx vxy vyy : ℝ)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    (projectedMatrixW vx vy px py vxx vxy vyy).trace =
      charpolyC2 vx vy px py vxx vxy vyy := by
  have hsum_ne : vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne hQ
  rw [projectedMatrixW_eq_inv_smul_scaled, Matrix.trace_smul, smul_eq_mul,
    trace_scaledProjectedMatrixW, charpolyC2_def]
  field_simp [hsum_ne]

/-- Second invariant formula $-M_2(\hat{\mathbf{W}}) = c_1$ with true denominator $Q^2$. -/
theorem neg_principalMinorSum_two_projectedMatrixW {vx vy px py : ℝ} (vxx vxy vyy : ℝ)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    -(projectedMatrixW vx vy px py vxx vxy vyy).principalMinorSum 2 =
      charpolyC1 vx vy px py vxx vxy vyy := by
  have hsum_ne : vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne hQ
  rw [projectedMatrixW_eq_inv_smul_scaled, Matrix.principalMinorSum_smul,
    principalMinorSum_two_scaledProjectedMatrixW, charpolyC1_def]
  field_simp [hsum_ne]

/-- Determinant formula $\det(\hat{\mathbf{W}}) = c_0$ with true denominator $Q^2$. -/
theorem det_projectedMatrixW {vx vy px py : ℝ} (vxx vxy vyy : ℝ)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    (projectedMatrixW vx vy px py vxx vxy vyy).det =
      charpolyC0 vx vy px py vxx vxy vyy := by
  have hsum_ne : vx ^ 2 + vy ^ 2 + px ^ 2 + py ^ 2 ≠ 0 := sum_sq_ne_zero_of_ne hQ
  rw [projectedMatrixW_eq_inv_smul_scaled, Matrix.det_smul, Fintype.card_fin,
    det_scaledProjectedMatrixW, charpolyC0_def]
  field_simp [hsum_ne]

/-- Exact characteristic polynomial of $\hat{\mathbf{W}}$ (`Eq:7`):
$\chi_{\hat{\mathbf{W}}}(X) = X^3 - c_2 X^2 - c_1 X - c_0$. -/
theorem charpoly_projectedMatrixW_eq {vx vy px py : ℝ} (vxx vxy vyy : ℝ)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) :
    (projectedMatrixW vx vy px py vxx vxy vyy).charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C (charpolyC2 vx vy px py vxx vxy vyy) * Polynomial.X ^ 2 -
        Polynomial.C (charpolyC1 vx vy px py vxx vxy vyy) * Polynomial.X -
        Polynomial.C (charpolyC0 vx vy px py vxx vxy vyy) := by
  rw [Matrix.charpoly_fin_three, trace_projectedMatrixW vxx vxy vyy hQ,
    ← neg_principalMinorSum_two_projectedMatrixW vxx vxy vyy hQ,
    det_projectedMatrixW vxx vxy vyy hQ, map_neg]
  ring

/-- Determinant form of the characteristic equation (`Eq:7`):
$\det(\hat{\mathbf{W}} - \lambda I_3) = -\lambda^3 + c_2 \lambda^2 + c_1 \lambda + c_0$. -/
theorem det_projectedMatrixW_sub_scalar {vx vy px py : ℝ} (vxx vxy vyy : ℝ)
    (hQ : vx ≠ 0 ∨ vy ≠ 0 ∨ px ≠ 0 ∨ py ≠ 0) (lam : ℝ) :
    (projectedMatrixW vx vy px py vxx vxy vyy - Matrix.scalar (Fin 3) lam).det =
      -lam ^ 3 +
        charpolyC2 vx vy px py vxx vxy vyy * lam ^ 2 +
        charpolyC1 vx vy px py vxx vxy vyy * lam +
        charpolyC0 vx vy px py vxx vxy vyy := by
  have hsub :
      projectedMatrixW vx vy px py vxx vxy vyy - Matrix.scalar (Fin 3) lam =
        -(Matrix.scalar (Fin 3) lam - projectedMatrixW vx vy px py vxx vxy vyy) := by
    abel
  rw [hsub, Matrix.det_neg, Fintype.card_fin, ← Matrix.eval_charpoly,
    Matrix.eval_charpoly_fin_three, trace_projectedMatrixW vxx vxy vyy hQ,
    ← neg_principalMinorSum_two_projectedMatrixW vxx vxy vyy hQ,
    det_projectedMatrixW vxx vxy vyy hQ]
  ring

/-! ### 5. Erratum Counterexample for `Eq:7a` (`toda5.tex:228-231`) -/

/-- Literal `Eq:7a` expression for $c_1$ printed in `toda5.tex:228`, which has $Q^3$ in the
denominator instead of the true $Q^2$. -/
noncomputable def paperEq7aC1 (vx vy px py vxx vxy vyy : ℝ) : ℝ :=
  -(vxx * (py ^ 2 + vy ^ 2) + vyy * (px ^ 2 + vx ^ 2) - 2 * vxy * (px * py + vx * vy)) /
    phaseNorm2D vx vy px py ^ 3

theorem paperEq7aC1_def (vx vy px py vxx vxy vyy : ℝ) :
    paperEq7aC1 vx vy px py vxx vxy vyy =
      -(vxx * (py ^ 2 + vy ^ 2) + vyy * (px ^ 2 + vx ^ 2) - 2 * vxy * (px * py + vx * vy)) /
        phaseNorm2D vx vy px py ^ 3 := by
  rfl

/-- Literal `Eq:7a` expression for $c_0$ printed in `toda5.tex:229-231`, which has $Q^4$ in the
denominator instead of the true $Q^2$. -/
noncomputable def paperEq7aC0 (vx vy px py vxx vxy vyy : ℝ) : ℝ :=
  -(px * vx * (vxy ^ 2 + vyy - vxx * vyy) + py * vy * (vxy ^ 2 + vxx - vxx * vyy) -
      vxy * (py * vx + px * vy)) /
    phaseNorm2D vx vy px py ^ 4

theorem paperEq7aC0_def (vx vy px py vxx vxy vyy : ℝ) :
    paperEq7aC0 vx vy px py vxx vxy vyy =
      -(px * vx * (vxy ^ 2 + vyy - vxx * vyy) + py * vy * (vxy ^ 2 + vxx - vxx * vyy) -
          vxy * (py * vx + px * vy)) /
        phaseNorm2D vx vy px py ^ 4 := by
  rfl

/-- **Erratum (`Eq:7a`, `toda5.tex:228--231`)**: the printed denominators $Q^3$ (in $c_1$) and
$Q^4$ (in $c_0$) disagree with the true characteristic polynomial coefficients of
$\hat{\mathbf{W}}$ (both have denominator $Q^2$). Witnessed at `(vx, vy, px, py) = (1, 0, 1, 0)`
with `(vxx, vxy, vyy) = (2, 0, 3)` (`Q^2 = 2`) and at `(0, 0, 2, 0)` with `(3, 0, 5)`
(`Q = 2`, giving `charpolyC1 = -5 ≠ -5/2 = paperEq7aC1`). -/
theorem erratum_eq7a_counterexample :
    paperEq7aC1 1 0 1 0 2 0 3 ≠ charpolyC1 1 0 1 0 2 0 3 ∧
      paperEq7aC0 1 0 1 0 2 0 3 ≠ charpolyC0 1 0 1 0 2 0 3 ∧
      charpolyC1 0 0 2 0 3 0 5 = -5 ∧
      paperEq7aC1 0 0 2 0 3 0 5 = -(5 / 2) ∧
      paperEq7aC1 0 0 2 0 3 0 5 ≠ charpolyC1 0 0 2 0 3 0 5 := by
  have hq1 : phaseNorm2D 1 0 1 0 = Real.sqrt 2 := by
    rw [phaseNorm2D_apply]
    norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hne1 : Real.sqrt 2 ≠ 1 := by
    intro h
    have hsq : Real.sqrt 2 ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
    linarith [hsq2]
  have hc1_1 : charpolyC1 1 0 1 0 2 0 3 = -3 := by
    rw [charpolyC1_def]; norm_num
  have hp1_1 : paperEq7aC1 1 0 1 0 2 0 3 = -(3 / Real.sqrt 2) := by
    rw [paperEq7aC1_def, hq1,
      show Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 by ring, hsq2]
    norm_num
    ring
  have hneq1 : paperEq7aC1 1 0 1 0 2 0 3 ≠ charpolyC1 1 0 1 0 2 0 3 := by
    rw [hp1_1, hc1_1]
    intro heq
    have hmul : (3 : ℝ) / Real.sqrt 2 = 3 := by linarith
    have hmul2 : (3 : ℝ) = 3 * Real.sqrt 2 := (div_eq_iff hpos2.ne').mp hmul
    exact hne1 (by linarith)
  have hq1_4 : phaseNorm2D 1 0 1 0 ^ 4 = 4 := by
    rw [hq1, show (Real.sqrt 2) ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hsq2]
    norm_num
  have hneq0 : paperEq7aC0 1 0 1 0 2 0 3 ≠ charpolyC0 1 0 1 0 2 0 3 := by
    rw [paperEq7aC0_def, charpolyC0_def, hq1_4]
    norm_num
  have hq2 : phaseNorm2D 0 0 2 0 = 2 := by
    rw [phaseNorm2D_apply,
      show (0 : ℝ) ^ 2 + 0 ^ 2 + 2 ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hc1_2 : charpolyC1 0 0 2 0 3 0 5 = -5 := by
    rw [charpolyC1_def]; norm_num
  have hp1_2 : paperEq7aC1 0 0 2 0 3 0 5 = -(5 / 2) := by
    rw [paperEq7aC1_def, hq2]; norm_num
  refine ⟨hneq1, hneq0, hc1_2, hp1_2, ?_⟩
  rw [hc1_2, hp1_2]
  norm_num

/-- Direct matrix-level erratum witness for `Eq:7a` (`toda5.tex:228--231`): at the
non-equilibrium points `(1, 0, 1, 0)` and `(0, 0, 2, 0)`, the printed `Eq:7a` expressions
disagree with the actual second invariant `-M_2(Ŵ)` and determinant `det(Ŵ)` of
`projectedMatrixW`. -/
theorem erratum_eq7a_counterexample_projectedMatrixW :
    paperEq7aC1 1 0 1 0 2 0 3 ≠ -(projectedMatrixW 1 0 1 0 2 0 3).principalMinorSum 2 ∧
      paperEq7aC0 1 0 1 0 2 0 3 ≠ (projectedMatrixW 1 0 1 0 2 0 3).det ∧
      paperEq7aC1 0 0 2 0 3 0 5 ≠ -(projectedMatrixW 0 0 2 0 3 0 5).principalMinorSum 2 := by
  have h1 : (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 ∨ (1 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := Or.inl one_ne_zero
  have h2 : (0 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 ∨ (2 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 :=
    Or.inr (Or.inr (Or.inl two_ne_zero))
  rw [neg_principalMinorSum_two_projectedMatrixW 2 0 3 h1, det_projectedMatrixW 2 0 3 h1,
    neg_principalMinorSum_two_projectedMatrixW 3 0 5 h2]
  exact ⟨erratum_eq7a_counterexample.1, erratum_eq7a_counterexample.2.1,
    erratum_eq7a_counterexample.2.2.2.2⟩

end

end Papers.arxiv_2310_01915
