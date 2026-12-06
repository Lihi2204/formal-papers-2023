module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. Pan-Collantes, C. Muriel, A. Ruiz, J.
   L. Romero, "$\mathcal{C}^{\infty}$-structures in the integration of involutive
   distributions", arXiv:2305.07509, https://arxiv.org/abs/2305.07509, DOI:
   https://doi.org/10.1088/1402-4896/ace403. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07509.FourDimDistributionExample

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Geometry.Manifold.DifferentialForm.Opens

/-!
# Four-Dimensional Solvable Structure Example (Example 5.1) & Erratum 2

Formalizes Section 5 Example 5.1 (`\label{ex51}`, lines 1303--1400) of Pan-Collantes, Muriel,
Ruiz, and Romero (`arXiv:2305.07509v1`, *Phys. Scr.* **98** (2023) 085222), together with Erratum 2
correcting the two printed formulas for $[Y_2, Z_1]$:
- Relative integrating factors $\mu_2 = -(x_2 - x_3 x_4)^{-2}$ and $\mu_1 = -(x_2 x_3^2 (x_2 - x_3
  x_4))^{-1}$, verifying $d(\mu_1 \omega_1) = -\frac{1}{x_2^2(x_2 - x_3 x_4)^2}
  dx_2 \wedge \omega_2 \neq 0$.
- Relative symmetrizing factors $f_2 = (x_2 - x_3 x_4)^2 / x_2$ and
  $f_1 = -x_3^2 (x_2 - x_3 x_4)$ via Theorem 4.1
  (`isSymmetrizingFactor_iff_isRelativeIntegratingFactor`).
- Non-symmetry of $Y_2$ for $\mathcal{Z}$, Lie brackets of $\langle Y_1, Y_2 \rangle$, and the
  solvable structure $\langle Y_1, Y_2 \rangle$ via Remark 4.3
  (`isSolvableStructure_of_symmetrizingFactors`).
- Erratum 2: repaired identities for $[Y_2, Z_1]$ and counterexamples at $(0, 1, 2, 0)$ disproving
  the printed formulas at lines 1334 and 1378 of `arXiv:2305.07509v1`.

## Source correspondence

- `01_estilo_Arxiv_original.tex` (`arXiv:2305.07509v1`):
  - Section 5, Example 5.1 (`\label{ex51}`, lines 1303--1400):
    `isRelativeIntegratingFactor_mu2_ex1`, `isSymmetrizingFactor_f2_ex1`,
    `isDistributionSymmetry_Y2_X1`, `not_isDistributionSymmetry_Y2_Z`, `mextDeriv_mu1_omega1_ex1`,
    `isRelativeIntegratingFactor_mu1_ex1`, `not_isIntegratingFactor_mu1_ex1`,
    `isSymmetrizingFactor_f1_ex1`, `mlieBracket_Y1_Z1_ex1`, `mlieBracket_Y1_Z2_ex1`,
    `isDistributionSymmetry_Y1_Z`, `mlieBracket_Y2_Z2_ex1`, `mlieBracket_Y2_Y1_ex1`,
    `isSolvableStructure_Y_ex1`.

## Formalization Notes

- Lines 1334 & 1378 (`arXiv:2305.07509v1`, Section 5 Example 5.1):
  `erratum2_line1334_counterexample`, `erratum2_line1378_counterexample`,
  `mlieBracket_Y2_Z1_ex1_repaired_first`, `mlieBracket_Y2_Z1_ex1_repaired_second`.
-/

@[expose] public section

open Bundle Filter Manifold VectorField TauCeti
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2305_07509

section Example5_1_And_Erratum2

private theorem isRelativeIntegratingFactor_congr {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {m : ℕ} {eta : Fin m → SmoothForm I M ℝ 1} {i₀ : Fin m}
    {mu₁ mu₂ : C^∞⟮I, M; ℝ⟯} (hmu : ∀ x : M, mu₁ x = mu₂ x) :
    IsRelativeIntegratingFactor eta i₀ mu₁ ↔ IsRelativeIntegratingFactor eta i₀ mu₂ := by
  have heq : mu₁ = mu₂ := DFunLike.ext _ _ hmu; subst heq; rfl

private theorem hasDerivAt_coord_line {n : ℕ} (x v : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t : ℝ ↦ (x + t • v) i) (v i) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)

/-! ### Open domain for Example 5.1 -/

/-- Open domain $U_{12} = \{x \in \mathbb{R}^4 : x_2 \neq 0,\, x_3 \neq 0,\, x_2 - x_3 x_4 \neq 0\}$
on which $\mu_1, \mu_2, f_1, f_2, Y_1, Y_2$ are all well-defined and smooth. -/
def openDomainU12 : TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := {x : Fin 4 → ℝ | x 1 ≠ 0 ∧ x 2 ≠ 0 ∧ x 1 - x 2 * x 3 ≠ 0}
  is_open' := (isOpen_ne.preimage (continuous_apply 1)).inter
    ((isOpen_ne.preimage (continuous_apply 2)).inter
      (isOpen_ne.preimage ((continuous_apply 1).sub ((continuous_apply 2).mul (continuous_apply
        3)))))

/-- Inclusion $U_{12} \le U_2$. -/
theorem openDomainU12_le_openDomainU2 : openDomainU12 ≤ openDomainU2 := fun _ hx ↦ ⟨hx.1, hx.2.2⟩

/-- Inclusion $U_{12} \le U$. -/
theorem openDomainU12_le_openDomainU : openDomainU12 ≤ openDomainU := fun _ hx ↦ hx.1

/-! ### $\mathcal{S}(\Lambda_2)$-integrating factor and $\mathcal{S}(\mathcal{X}_1)$-symmetrizing
factor -/

/-- $\mu_2 = -(x_2 - x_3 x_4)^{-2}$ is an $\mathcal{S}(\Lambda_2)$-integrating factor of $\omega_2$
on $U_2$ (Example 5.1 (1)). -/
theorem isRelativeIntegratingFactor_mu2_ex1 :
    IsRelativeIntegratingFactor
      ![omega1_ex1_on openDomainU2, omega2_ex1_on openDomainU2] (1 : Fin 2) mu2_ex1 := by
  rw [show (1 : Fin 2) = Fin.last 1 from rfl,
    isRelativeIntegratingFactor_last_iff_isIntegratingFactor]
  refine ⟨fun x ↦ neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 x.2.2)), ?_⟩
  change mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (mu2_ex1 • omega2_ex1_on openDomainU2) = 0
  ext x vw; rw [mextDerivₗ_apply, ← mextDeriv_I2_ex1, mextDerivₗ_apply,
    SmoothForm.mextDeriv_mextDeriv]; rfl

/-- Coordinate expression of $f_2$. -/
def f2_fun (x : Fin 4 → ℝ) : ℝ := (x 1 - x 2 * x 3) ^ 2 / x 1

@[simp] theorem f2_fun_apply (x : Fin 4 → ℝ) : f2_fun x = (x 1 - x 2 * x 3) ^ 2 / x 1 := rfl

theorem contDiffOn_f2_fun {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) : ContDiffOn ℝ ∞ f2_fun W := by
  unfold f2_fun; fun_prop (disch := intro _ hx; exact hW hx)

/-- Relative symmetrizing factor $f_2 = (x_2 - x_3 x_4)^2 / x_2$ of $X_2$ w.r.t.
$\mathcal{S}(\mathcal{X}_1) = \mathcal{S}(\{Z_1, Z_2, X_1\})$. -/
def f2_ex1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU2; ℝ⟯ :=
  mkOpensFun openDomainU2 f2_fun (contDiffOn_f2_fun openDomainU2_le_openDomainU)

@[simp] theorem f2_ex1_apply (x : openDomainU2) : f2_ex1 x = f2_fun x.1 := rfl

/-- Algebraic identity $f_2 = 1 / (\mu_2 (X_2 \lrcorner \omega_2))$. -/
theorem f2_ex1_eq_inv_mu2_contract (x : openDomainU2) :
    f2_ex1 x =
      (mu2_ex1 x * contractOneForm (X_ex1_on openDomainU2 1) (omega2_ex1_on openDomainU2) x)⁻¹ := by
  have hx1 : x.1 1 ≠ 0 := x.2.1; have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2
  have hX2w2 : contractOneForm (X_ex1_on openDomainU2 1) (omega2_ex1_on openDomainU2) x =
      -x.1 1 := by
    rw [contractOneForm_apply, omega2_ex1_on_apply]
    simp only [X_ex1_on_one, mkOpensVF_apply, X2_fun_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]; ring
  rw [hX2w2, f2_ex1_apply, f2_fun_apply, mu2_ex1_apply]; field_simp [hx1, hB]

/-- Theorem 4.1 (`isSymmetrizingFactor_iff_isRelativeIntegratingFactor`) applied to $\mu_2$:
$f_2$ is a symmetrizing factor of $X_2$ with respect to $\mathcal{S}(\mathcal{X}_1)$
(Example 5.1 (1)). -/
theorem isSymmetrizingFactor_f2_ex1 :
    IsSymmetrizingFactor
      (partialFrame (Z_ex1_on openDomainU2) (X_ex1_on openDomainU2) (1 : Fin 2).castSucc)
      (X_ex1_on openDomainU2 1) f2_ex1 := by
  have hrel := areZRelated_ex1_on openDomainU2_le_openDomainU
  rw [isSymmetrizingFactor_iff_isRelativeIntegratingFactor hrel (1 : Fin 2)
    (fun x ↦ div_ne_zero (pow_ne_zero 2 x.2.2) x.2.1)]
  refine (isRelativeIntegratingFactor_congr fun x ↦ ?_).mp isRelativeIntegratingFactor_mu2_ex1
  change mu2_ex1 x =
    (f2_ex1 x * contractOneForm (X_ex1_on openDomainU2 1) (omega2_ex1_on openDomainU2) x)⁻¹
  have hne : contractOneForm (X_ex1_on openDomainU2 1) (omega2_ex1_on openDomainU2) x ≠ 0 :=
    hrel.contract_diag_ne_zero (1 : Fin 2) x
  rw [f2_ex1_eq_inv_mu2_contract x, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Coordinate expression of $Y_2 = f_2 X_2 = \frac{(x_2 - x_3 x_4)^2}{x_2} \partial_{x_4}$. -/
def Y2_fun (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, 0, f2_fun x]

@[simp] theorem Y2_fun_apply (x : Fin 4 → ℝ) : Y2_fun x = ![0, 0, 0, f2_fun x] := rfl

theorem contDiffOn_Y2_fun {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) : ContDiffOn ℝ ∞ Y2_fun W := by
  rw [contDiffOn_pi]; intro i
  fin_cases i <;> [exact contDiffOn_const; exact contDiffOn_const; exact contDiffOn_const;
    exact contDiffOn_f2_fun hW]

/-- Symmetry vector field $Y_2 = f_2 X_2$ restricted to `W ≤ openDomainU`. -/
def Y2_ex1_on (W : TopologicalSpace.Opens (Fin 4 → ℝ)) (hW : W ≤ openDomainU) :
    SmoothVF 𝓘(ℝ, Fin 4 → ℝ) W :=
  mkOpensFun W f2_fun (contDiffOn_f2_fun hW) • X_ex1_on W 1

/-- Symmetry vector field $Y_2 = f_2 X_2$ on $U_2$. -/
def Y2_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU2 :=
  Y2_ex1_on openDomainU2 openDomainU2_le_openDomainU

/-- Restriction of $Y_2$ to $U_{12}$. -/
def Y2_ex1_U12 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 :=
  Y2_ex1_on openDomainU12 openDomainU12_le_openDomainU

@[simp] private theorem Y2_ex1_on_apply {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) (x : W) : (Y2_ex1_on W hW x : Fin 4 → ℝ) = Y2_fun x.1 := by
  funext i; rw [Y2_ex1_on, smul_vf_apply]
  fin_cases i <;>
    (change f2_fun x.1 * _ = _; simp [Y2_fun_apply])

@[simp] private theorem Y2_ex1_apply (x : openDomainU2) : (Y2_ex1 x : Fin 4 → ℝ) = Y2_fun x.1 :=
  Y2_ex1_on_apply openDomainU2_le_openDomainU x

@[simp] private theorem Y2_ex1_U12_apply (x : openDomainU12) :
    (Y2_ex1_U12 x : Fin 4 → ℝ) = Y2_fun x.1 :=
  Y2_ex1_on_apply openDomainU12_le_openDomainU x

/-- $Y_2$ is a symmetry of $\mathcal{S}(\{Z_1, Z_2, X_1\})$ on $U_2$ (Example 5.1 (1)). -/
theorem isDistributionSymmetry_Y2_X1 :
    IsDistributionSymmetry
      (partialFrame (Z_ex1_on openDomainU2) (X_ex1_on openDomainU2) (1 : Fin 2).castSucc)
      Y2_ex1 :=
  isSymmetrizingFactor_f2_ex1.2

private theorem fderiv_f2_fun {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (v : Fin 4 → ℝ) :
    fderiv ℝ f2_fun x v = (2 * (x 1 - x 2 * x 3) * (v 1 - v 2 * x 3 - x 2 * v 3) * x 1 -
      (x 1 - x 2 * x 3) ^ 2 * v 1) / x 1 ^ 2 := by
  have hdiff : DifferentiableAt ℝ f2_fun x :=
    ((contDiffOn_f2_fun le_rfl).differentiableOn (by simp) x hx).differentiableAt
      (openDomainU.isOpen.mem_nhds hx)
  refine fderiv_scalar_apply_of_hasDerivAt hdiff _ ?_
  have h1 := hasDerivAt_coord_line x v 1; have hB := hasDerivAt_B_line x v
  have h10 : (x + (0 : ℝ) • v) 1 ≠ 0 := by simpa using hx
  change HasDerivAt ((fun t : ℝ ↦ (x + t • v) 1 - (x + t • v) 2 * (x + t • v) 3) ^ 2 /
    (fun t : ℝ ↦ (x + t • v) 1)) _ 0
  refine ((hB.pow 2).fun_div h1 h10).congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.pow_apply]; field_simp [hx]; ring

private theorem fderiv_Y2_fun {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) (v : Fin 4 → ℝ) :
    fderiv ℝ Y2_fun x v = ![0, 0, 0, fderiv ℝ f2_fun x v] := by
  have hdiff : DifferentiableAt ℝ Y2_fun x :=
    ((contDiffOn_Y2_fun le_rfl).differentiableOn (by simp) x hx).differentiableAt
      (openDomainU.isOpen.mem_nhds hx)
  have hf2_diff : DifferentiableAt ℝ f2_fun x :=
    ((contDiffOn_f2_fun le_rfl).differentiableOn (by simp) x hx).differentiableAt
      (openDomainU.isOpen.mem_nhds hx)
  refine fderiv_vec_apply_of_hasDerivAt Y2_fun hdiff _ ?_; intro i; fin_cases i <;> dsimp [Y2_fun]
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hf0 : HasFDerivAt f2_fun (fderiv ℝ f2_fun x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using hf2_diff.hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline

private theorem mlieBracket_Y2_Z1_val {x : Fin 4 → ℝ} (hx : x 1 ≠ 0) :
    fderiv ℝ Z1_fun x (Y2_fun x) - fderiv ℝ Y2_fun x (Z1_fun x) =
      ![0, -(x 2 * (x 1 - x 2 * x 3) ^ 2 / x 1), 0,
        -(x 2 * x 3 * (x 1 - x 2 * x 3) ^ 2 / x 1 ^ 2)] := by
  rw [fderiv_Z1_fun, fderiv_Y2_fun hx, fderiv_f2_fun hx]
  funext i; fin_cases i
  · change 0 - 0 = (0 : ℝ); ring
  · change (0 - 0 * x 3 - x 2 * f2_fun x) - 0 = -(x 2 * (x 1 - x 2 * x 3) ^ 2 / x 1)
    rw [f2_fun_apply]; ring
  · change (-0) - 0 = (0 : ℝ); ring
  · change f2_fun x - (2 * (x 1 - x 2 * x 3) *
        ((x 1 - x 2 * x 3) - (-x 2) * x 3 - x 2 * x 3) * x 1 -
        (x 1 - x 2 * x 3) ^ 2 * (x 1 - x 2 * x 3)) / x 1 ^ 2 =
      -(x 2 * x 3 * (x 1 - x 2 * x 3) ^ 2 / x 1 ^ 2)
    rw [f2_fun_apply]; field_simp [hx]; ring

private theorem mlieBracket_Y2_Z1_on_apply {W : TopologicalSpace.Opens (Fin 4 → ℝ)}
    (hW : W ≤ openDomainU) (x : W) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (Y2_ex1_on W hW) (Z_ex1_on W 0) x =
      ![0, -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1), 0,
        -(x.1 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2)] := by
  have hY2_eq : Y2_ex1_on W hW = mkOpensVF W Y2_fun (contDiffOn_Y2_fun hW) := by
    ext y; funext i; exact congrFun (Y2_ex1_on_apply hW y) i
  rw [hY2_eq, Z_ex1_on_zero, mlieBracket_mkOpensVF_apply]
  exact mlieBracket_Y2_Z1_val (hW x.2)

/-- Explicit coordinate formula for $[Y_2, Z_1]$ on $U_2$. -/
theorem mlieBracket_Y2_Z1_ex1_apply (x : openDomainU2) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1 (Z_ex1_on openDomainU2 0) x =
      ![0, -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1), 0,
        -(x.1 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2)] :=
  mlieBracket_Y2_Z1_on_apply openDomainU2_le_openDomainU x

/-- Whenever $x_3 \neq 0$ and $x_2 - x_3 x_4 \neq 0$, $[Y_2, Z_1](x) \notin \mathcal{Z}_x$, so
$Y_2$ is **not** a symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ (Example 5.1 (1)). -/
theorem mlieBracket_Y2_Z1_notMem_span_Z (x : openDomainU2) (hx3 : x.1 2 ≠ 0) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1 (Z_ex1_on openDomainU2 0) x ∉
      spanDistribution (Z_ex1_on openDomainU2) x := by
  intro hmem; rw [mem_spanDistribution_iff] at hmem
  obtain ⟨c, hc⟩ := hmem; rw [Fin.sum_univ_two, mlieBracket_Y2_Z1_ex1_apply] at hc
  have hx1 : x.1 1 ≠ 0 := x.2.1; have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2
  have hc1 : c 1 = 0 := by
    have h0 := congrFun hc 0
    change c 0 * 0 + c 1 * 1 = (0 : ℝ) at h0; linarith
  have hc0 : c 0 = 0 := by
    have h2 := congrFun hc 2
    change c 0 * (-x.1 2) + c 1 * (-x.1 2 ^ 2) = (0 : ℝ) at h2
    rw [hc1] at h2
    have hmul : c 0 * (-x.1 2) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (neg_ne_zero.mpr hx3)
  have h1 := congrFun hc 1
  change c 0 * (x.1 1 - x.1 2 * x.1 3) + c 1 * 0 =
    -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) at h1
  rw [hc0, hc1] at h1
  have hneg : -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) = 0 := by linarith
  have hdiv : x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 = 0 := neg_eq_zero.mp hneg
  rcases mul_eq_zero.mp ((div_eq_zero_iff.mp hdiv).resolve_right hx1) with h0' | hB'
  · exact hx3 h0'
  · exact pow_ne_zero 2 hB hB'

/-- $Y_2$ is not a symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ on $U_2$
(Example 5.1 (1)). -/
theorem not_isDistributionSymmetry_Y2_Z :
    ¬ IsDistributionSymmetry (Z_ex1_on openDomainU2) Y2_ex1 := by
  intro hsym; let x₀ : openDomainU2 := ⟨![0, 1, 2, 0], ⟨by norm_num, by norm_num⟩⟩
  have hx3 : x₀.1 2 ≠ 0 := by
    intro h0; have h0' : (![0, 1, 2, 0] : Fin 4 → ℝ) 2 = 0 := h0; norm_num at h0'
  exact mlieBracket_Y2_Z1_notMem_span_Z x₀ hx3 (hsym 0 x₀)

/-! ### $\mathcal{S}(\Lambda_1)$-integrating factor $\mu_1$ and $\mathcal{Z}$-symmetrizing factor
$f_1$ -/

/-- Coordinate expression of $\mu_1(x) = -\frac{1}{x_2 x_3^2 (x_2 - x_3 x_4)}$. -/
def mu1_fun (x : Fin 4 → ℝ) : ℝ := -(x 1 * x 2 ^ 2 * (x 1 - x 2 * x 3))⁻¹

/-- Coordinate expression of $f_1(x) = -x_3^2 (x_2 - x_3 x_4)$. -/
def f1_fun (x : Fin 4 → ℝ) : ℝ := -(x 2 ^ 2 * (x 1 - x 2 * x 3))

@[simp] theorem mu1_fun_apply (x : Fin 4 → ℝ) :
    mu1_fun x = -(x 1 * x 2 ^ 2 * (x 1 - x 2 * x 3))⁻¹ := rfl

@[simp] theorem f1_fun_apply (x : Fin 4 → ℝ) :
    f1_fun x = -(x 2 ^ 2 * (x 1 - x 2 * x 3)) := rfl

theorem contDiffOn_mu1_fun : ContDiffOn ℝ ∞ mu1_fun openDomainU12 := by
  unfold mu1_fun
  fun_prop (disch := intro _ hx; exact mul_ne_zero (mul_ne_zero hx.1 (pow_ne_zero 2 hx.2.1)) hx.2.2)

theorem contDiff_f1_fun : ContDiff ℝ ∞ f1_fun := by unfold f1_fun; fun_prop

private theorem contDiffOn_theta12_coeff :
    ContDiffOn ℝ ∞ (fun x : Fin 4 → ℝ ↦ -(x 1 ^ 2 * (x 1 - x 2 * x 3) ^ 2)⁻¹) openDomainU12 := by
  fun_prop (disch := intro _ hx; exact mul_ne_zero (pow_ne_zero 2 hx.1) (pow_ne_zero 2 hx.2.2))

/-- Relative integrating factor $\mu_1 = -\frac{1}{x_2 x_3^2 (x_2 - x_3 x_4)}$ of $\omega_1$
with respect to $\mathcal{S}(\Lambda_1) = \mathcal{S}(\{\omega_2\})$. -/
def mu1_ex1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU12; ℝ⟯ :=
  mkOpensFun openDomainU12 mu1_fun contDiffOn_mu1_fun

/-- Symmetrizing factor $f_1 = -x_3^2 (x_2 - x_3 x_4)$ of $X_1$ w.r.t. $\mathcal{Z}$. -/
def f1_ex1 : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU12; ℝ⟯ :=
  mkOpensFun openDomainU12 f1_fun contDiff_f1_fun.contDiffOn

@[simp] theorem mu1_ex1_apply (x : openDomainU12) : mu1_ex1 x = mu1_fun x.1 := rfl
@[simp] theorem f1_ex1_apply (x : openDomainU12) : f1_ex1 x = f1_fun x.1 := rfl

private theorem mvfderiv_mu1_omega1_coeff (x : openDomainU12)
    (w u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) (fun y : openDomainU12 ↦
      -(y.1 1 * y.1 2 ^ 2 * (y.1 1 - y.1 2 * y.1 3))⁻¹ *
        (y.1 2 ^ 2 * (y.1 1 - y.1 2 * y.1 3) * w 0 + y.1 2 * w 1 +
          (y.1 1 - y.1 2 * y.1 3) * w 2)) x u =
      u 1 * w 0 / x.1 1 ^ 2 + ((u 1 * x.1 2 + x.1 1 * u 2) * (x.1 1 - x.1 2 * x.1 3) +
        x.1 1 * x.1 2 * (u 1 - u 2 * x.1 3 - x.1 2 * u 3)) * w 1 /
        (x.1 1 * x.1 2 * (x.1 1 - x.1 2 * x.1 3)) ^ 2 +
      (u 1 * x.1 2 ^ 2 + x.1 1 * (2 * x.1 2 * u 2)) * w 2 / (x.1 1 * x.1 2 ^ 2) ^ 2 := by
  have hx1 : x.1 1 ≠ 0 := x.2.1; have hx2 : x.1 2 ≠ 0 := x.2.2.1
  have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2.2; let u₀ : Fin 4 → ℝ := u
  let F : (Fin 4 → ℝ) → ℝ := fun y ↦ -(y 1 * y 2 ^ 2 * (y 1 - y 2 * y 3))⁻¹ *
    (y 2 ^ 2 * (y 1 - y 2 * y 3) * w 0 + y 2 * w 1 + (y 1 - y 2 * y 3) * w 2)
  have hF_diff : DifferentiableAt ℝ F x.1 :=
    ((contDiffOn_mu1_fun.mul (by fun_prop)).differentiableOn (by simp) x.1 x.2).differentiableAt
      (openDomainU12.isOpen.mem_nhds x.2)
  refine mvfderiv_opens_apply_of_hasDerivAt openDomainU12 hF_diff u₀ _ ?_
  have h1 := hasDerivAt_coord_line x.1 u₀ 1; have h2 := hasDerivAt_coord_line x.1 u₀ 2
  have hB_line := hasDerivAt_B_line x.1 u₀
  have hD_line : HasDerivAt (fun t : ℝ ↦ (x.1 + t • u₀) 1 * (x.1 + t • u₀) 2 ^ 2 *
      ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3))
      ((u₀ 1 * x.1 2 ^ 2 + x.1 1 * (2 * x.1 2 * u₀ 2)) * (x.1 1 - x.1 2 * x.1 3) +
        x.1 1 * x.1 2 ^ 2 * (u₀ 1 - u₀ 2 * x.1 3 - x.1 2 * u₀ 3)) 0 := by
    refine ((h1.fun_mul (h2.pow 2)).fun_mul hB_line).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.pow_apply]; ring
  have hD0 : (x.1 + (0 : ℝ) • u₀) 1 * (x.1 + (0 : ℝ) • u₀) 2 ^ 2 *
      ((x.1 + (0 : ℝ) • u₀) 1 - (x.1 + (0 : ℝ) • u₀) 2 * (x.1 + (0 : ℝ) • u₀) 3) ≠ 0 := by
    simpa using mul_ne_zero (mul_ne_zero hx1 (pow_ne_zero 2 hx2)) hB
  have hN_line : HasDerivAt (fun t : ℝ ↦ (x.1 + t • u₀) 2 ^ 2 *
      ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3) * w 0 + (x.1 + t • u₀) 2 * w 1 +
      ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3) * w 2)
      ((2 * x.1 2 * u₀ 2 * (x.1 1 - x.1 2 * x.1 3) +
        x.1 2 ^ 2 * (u₀ 1 - u₀ 2 * x.1 3 - x.1 2 * u₀ 3)) * w 0 + u₀ 2 * w 1 +
        (u₀ 1 - u₀ 2 * x.1 3 - x.1 2 * u₀ 3) * w 2) 0 := by
    refine (((((h2.pow 2).fun_mul hB_line).mul_const (w 0)).fun_add
      (h2.mul_const (w 1))).fun_add (hB_line.mul_const (w 2))).congr_deriv ?_
    simp only [zero_smul, add_zero, Pi.pow_apply]; ring
  change HasDerivAt ((fun t : ℝ ↦ -(((x.1 + t • u₀) 1 * (x.1 + t • u₀) 2 ^ 2 *
    ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3))⁻¹)) * (fun t : ℝ ↦
      (x.1 + t • u₀) 2 ^ 2 * ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3) * w 0 +
      (x.1 + t • u₀) 2 * w 1 +
      ((x.1 + t • u₀) 1 - (x.1 + t • u₀) 2 * (x.1 + t • u₀) 3) * w 2)) _ 0
  refine ((hD_line.inv hD0).neg.fun_mul hN_line).congr_deriv ?_
  simp only [Pi.neg_apply, Pi.inv_apply, zero_smul, add_zero]; field_simp [hx1, hx2, hB]; ring

/-- Exact exterior derivative $d(\mu_1 \omega_1) = -\frac{1}{x_2^2 (x_2 - x_3 x_4)^2} dx_2 \wedge
\omega_2$ on $U_{12}$ (`\label{mu1_ex1}`, Example 5.1 (2)). -/
theorem mextDeriv_mu1_omega1_ex1 :
    ∃ theta12 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 ℝ 1,
      (∀ (x : openDomainU12) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x),
        theta12.1 x ![v] = -(x.1 1 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2)⁻¹ * v 1) ∧
      mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (mu1_ex1 • omega1_ex1_on openDomainU12) =
        SmoothForm.wedge theta12 (omega2_ex1_on openDomainU12) := by
  let theta12 : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 ℝ 1 :=
    mkOpensFun openDomainU12 (fun x : Fin 4 → ℝ ↦ -(x 1 ^ 2 * (x 1 - x 2 * x 3) ^ 2)⁻¹)
      contDiffOn_theta12_coeff • coordOneFormOpens openDomainU12 1
  have hsmul : ∀ (f : C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU12; ℝ⟯)
      (a : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 ℝ 1) (y : openDomainU12)
      (v : Fin 1 → TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y), (f • a).1 y v = f y * a.1 y v :=
    fun f a y v ↦ SmoothForm.smul_contMDiffMap_apply f a y v
  refine ⟨theta12, fun x v ↦ ?_, ?_⟩
  · rw [hsmul, coordOneFormOpens_apply]; rfl
  · ext x vw; have hvw : vw = ![vw 0, vw 1] := by ext i; fin_cases i <;> rfl
    rw [hvw, SmoothForm.coe_wedge, mextDerivₗ_apply, mextDeriv_opens_oneForm_apply]
    have hx1 : x.1 1 ≠ 0 := x.2.1; have hx2 : x.1 2 ≠ 0 := x.2.2.1
    have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2.2
    have hcongr : ∀ w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
        (fun y : openDomainU12 ↦ (mu1_ex1 • omega1_ex1_on openDomainU12).1 y ![w]) =
          fun y : openDomainU12 ↦ -(y.1 1 * y.1 2 ^ 2 * (y.1 1 - y.1 2 * y.1 3))⁻¹ *
            (y.1 2 ^ 2 * (y.1 1 - y.1 2 * y.1 3) * w 0 + y.1 2 * w 1 +
              (y.1 1 - y.1 2 * y.1 3) * w 2) := fun w ↦ by
      funext y; let wy : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y := (w : Fin 4 → ℝ)
      rw [hsmul, omega1_ex1_on_apply openDomainU12 y wy]; rfl
    rw [hcongr (vw 1), hcongr (vw 0), mvfderiv_mu1_omega1_coeff x (vw 1) (vw 0),
      mvfderiv_mu1_omega1_coeff x (vw 0) (vw 1)]
    simp only [theta12, RoughForm.wedge_apply_one_one, hsmul,
      coordOneFormOpens_apply, omega2_ex1_on_apply, mkOpensFun_apply]
    field_simp [hx1, hx2, hB]; ring

/-- $\mu_1 = -\frac{1}{x_2 x_3^2 (x_2 - x_3 x_4)}$ is a relative integrating factor of $\omega_1$
with respect to $\mathcal{S}(\Lambda_1)$ (`\label{mu1_ex1}`, Example 5.1 (2)). -/
theorem isRelativeIntegratingFactor_mu1_ex1 :
    IsRelativeIntegratingFactor
      ![omega1_ex1_on openDomainU12, omega2_ex1_on openDomainU12] (0 : Fin 2) mu1_ex1 := by
  obtain ⟨theta12, _, htheta12⟩ := mextDeriv_mu1_omega1_ex1
  refine ⟨fun x ↦ neg_ne_zero.mpr (inv_ne_zero
    (mul_ne_zero (mul_ne_zero x.2.1 (pow_ne_zero 2 x.2.2.1)) x.2.2.2)), ![theta12], fun x ↦ ?_⟩
  change mextDeriv (mu1_ex1 • omega1_ex1_on openDomainU12).1 x = ∑ j : Fin 1,
    RoughForm.wedge ((![theta12] : Fin 1 → _) j).1 (omega2_ex1_on openDomainU12).1 x
  rw [Fin.sum_univ_one, ← mextDerivₗ_apply, ← SmoothForm.coe_wedge]
  exact congrArg (fun α : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 ℝ 2 ↦ α.1 x) htheta12

/-- $\mu_1$ is **not** an ordinary integrating factor of $\omega_1$, since
$d(\mu_1 \omega_1) \neq 0$ (Example 5.1 (2)). -/
theorem not_isIntegratingFactor_mu1_ex1 :
    mextDerivₗ 𝓘(ℝ, Fin 4 → ℝ) 1 (mu1_ex1 • omega1_ex1_on openDomainU12) ≠ 0 := by
  intro h0; obtain ⟨theta12, htheta_val, htheta12⟩ := mextDeriv_mu1_omega1_ex1; rw [h0] at htheta12
  let x₀ : openDomainU12 := ⟨![0, 1, 1, 0], ⟨by norm_num, by norm_num, by norm_num⟩⟩
  let v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ := ![0, 1, 0, 0]
  let w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x₀ := ![0, 0, 0, 1]
  have hev := congrArg
    (fun α : SmoothForm 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 ℝ 2 ↦ α.1 x₀ ![v, w]) htheta12
  rw [SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one, htheta_val x₀ v, htheta_val x₀ w,
    omega2_ex1_on_apply, omega2_ex1_on_apply] at hev
  change (0 : ℝ) = _ at hev; dsimp [x₀, v, w] at hev; norm_num at hev

/-- Algebraic identity $f_1 = 1 / (\mu_1 (X_1 \lrcorner \omega_1))$. -/
theorem f1_ex1_eq_inv_mu1_contract (x : openDomainU12) :
    f1_ex1 x =
      (mu1_ex1 x * contractOneForm (X_ex1_on openDomainU12 0) (omega1_ex1_on openDomainU12) x)⁻¹
        := by
  have hx1 : x.1 1 ≠ 0 := x.2.1; have hx2 : x.1 2 ≠ 0 := x.2.2.1
  have hB : x.1 1 - x.1 2 * x.1 3 ≠ 0 := x.2.2.2
  have hX1w1 : contractOneForm (X_ex1_on openDomainU12 0) (omega1_ex1_on openDomainU12) x =
      x.1 1 := by
    rw [contractOneForm_apply, omega1_ex1_on_apply]
    change x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) * 0 + x.1 2 * x.1 3 +
      (x.1 1 - x.1 2 * x.1 3) * 1 = x.1 1; ring
  rw [hX1w1, f1_ex1_apply, f1_fun_apply, mu1_ex1_apply, mu1_fun_apply]; field_simp [hx1, hx2, hB]

/-- Theorem 4.1 (`isSymmetrizingFactor_iff_isRelativeIntegratingFactor`) applied to $\mu_1$:
$f_1 = -x_3^2 (x_2 - x_3 x_4)$ is a symmetrizing factor of $X_1$ w.r.t. $\mathcal{Z}$
(Example 5.1 (2)). -/
theorem isSymmetrizingFactor_f1_ex1 :
    IsSymmetrizingFactor
      (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12) (0 : Fin 2).castSucc)
      (X_ex1_on openDomainU12 0) f1_ex1 := by
  have hrel := areZRelated_ex1_on openDomainU12_le_openDomainU
  rw [isSymmetrizingFactor_iff_isRelativeIntegratingFactor hrel (0 : Fin 2)
    (fun x ↦ neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 x.2.2.1) x.2.2.2))]
  refine (isRelativeIntegratingFactor_congr fun x ↦ ?_).mp isRelativeIntegratingFactor_mu1_ex1
  change mu1_ex1 x =
    (f1_ex1 x * contractOneForm (X_ex1_on openDomainU12 0) (omega1_ex1_on openDomainU12) x)⁻¹
  have hne : contractOneForm (X_ex1_on openDomainU12 0) (omega1_ex1_on openDomainU12) x ≠ 0 :=
    hrel.contract_diag_ne_zero (0 : Fin 2) x
  rw [f1_ex1_eq_inv_mu1_contract x, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ hne, mul_one]

/-- Symmetry vector field
$Y_1 = f_1 X_1 = -x_3^2 (x_2 - x_3 x_4)(x_4 \partial_{x_2} + \partial_{x_3})$. -/
def Y1_ex1 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU12 := f1_ex1 • X_ex1_on openDomainU12 0

@[simp] private theorem Y1_ex1_apply (x : openDomainU12) :
    (Y1_ex1 x : Fin 4 → ℝ) =
      ![0, -x.1 3 * x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3),
        -x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3), 0] := by
  funext i; rw [Y1_ex1, smul_vf_apply]
  fin_cases i
  · change f1_ex1 x * 0 = (0 : ℝ); ring
  · change f1_ex1 x * x.1 3 = -x.1 3 * x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3)
    rw [f1_ex1_apply, f1_fun_apply]; ring
  · change f1_ex1 x * 1 = -x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3)
    rw [f1_ex1_apply, f1_fun_apply]; ring
  · change f1_ex1 x * 0 = (0 : ℝ); ring

private theorem mvfderiv_f1_ex1_apply (x : openDomainU12) (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    mvfderiv 𝓘(ℝ, Fin 4 → ℝ) f1_ex1 x v =
      -(2 * x.1 2 * v 2 * (x.1 1 - x.1 2 * x.1 3) +
        x.1 2 ^ 2 * (v 1 - v 2 * x.1 3 - x.1 2 * v 3)) := by
  let v₀ : Fin 4 → ℝ := v
  have hdiff : DifferentiableAt ℝ f1_fun x.1 := (contDiff_f1_fun.differentiable (by simp)) x.1
  refine mvfderiv_opens_apply_of_hasDerivAt openDomainU12 hdiff v₀ _ ?_
  have h2 := hasDerivAt_coord_line x.1 v₀ 2; have hB := hasDerivAt_B_line x.1 v₀
  change HasDerivAt (-((fun t : ℝ ↦ (x.1 + t • v₀) 2) ^ 2 *
    (fun t : ℝ ↦ (x.1 + t • v₀) 1 - (x.1 + t • v₀) 2 * (x.1 + t • v₀) 3))) _ 0
  refine ((h2.pow 2).fun_mul hB).neg.congr_deriv ?_
  simp only [zero_smul, add_zero, Pi.pow_apply]; ring

private theorem vfDeriv_Z_ex1_f1 (x : openDomainU12) :
    vfDeriv (Z_ex1_on openDomainU12 0) f1_ex1 x = -f1_ex1 x ∧
    vfDeriv (Z_ex1_on openDomainU12 1) f1_ex1 x = -x.1 2 * f1_ex1 x := by
  refine ⟨?_, ?_⟩
  · rw [vfDeriv_apply, mvfderiv_f1_ex1_apply]
    simp only [Z_ex1_on_zero, f1_ex1_apply, mkOpensVF_apply, Z1_fun_apply, f1_fun_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  · rw [vfDeriv_apply, mvfderiv_f1_ex1_apply]
    simp only [Z_ex1_on_one, f1_ex1_apply, mkOpensVF_apply, Z2_fun_apply, f1_fun_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring

/-- Commutation relation $[Y_1, Z_1] = 0$ (`\label{solvable_ex1}`, Example 5.1 (2)). -/
theorem mlieBracket_Y1_Z1_ex1 :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y1_ex1 (Z_ex1_on openDomainU12 0) = 0 := by
  ext x
  have hbr : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on openDomainU12 0) (Z_ex1_on openDomainU12 0) x =
      -X_ex1_on openDomainU12 0 x := by
    rw [X_ex1_on_zero, Z_ex1_on_zero, mlieBracket_mkOpensVF_apply]
    have h1 := mlieBracket_X1_Z1_ex1 x.1; rw [mlieBracket_mkSmoothVF_apply] at h1; exact h1
  have hZ1f1 := (vfDeriv_Z_ex1_f1 x).1
  rw [Y1_ex1, mlieBracket_smul_left_apply, hbr, hZ1f1, Pi.zero_apply]
  simp only [smul_neg, neg_smul]; abel

/-- Commutation relation $[Y_1, Z_2] = f_1 Z_1$ (`\label{solvable_ex1}`, Example 5.1 (2)). -/
theorem mlieBracket_Y1_Z2_ex1 :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y1_ex1 (Z_ex1_on openDomainU12 1) =
      (f1_ex1 • Z_ex1_on openDomainU12 0 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU12) := by
  ext x
  have hbr : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) (X_ex1_on openDomainU12 0) (Z_ex1_on openDomainU12 1) x =
      Z_ex1_on openDomainU12 0 x - x.1 2 • X_ex1_on openDomainU12 0 x := by
    rw [X_ex1_on_zero, Z_ex1_on_one, mlieBracket_mkOpensVF_apply]
    have h1 := mlieBracket_X1_Z2_ex1 x.1; rw [mlieBracket_mkSmoothVF_apply] at h1; exact h1
  have hZ2f1 := (vfDeriv_Z_ex1_f1 x).2
  rw [Y1_ex1, mlieBracket_smul_left_apply, hbr, hZ2f1, smul_vf_apply]
  simp only [smul_sub, smul_smul, neg_mul, neg_smul, mul_comm (f1_ex1 x) (x.1 2)]; abel

/-- $Y_1$ is a symmetry of $\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ on $U_{12}$
(Example 5.1 (2)). -/
theorem isDistributionSymmetry_Y1_Z : IsDistributionSymmetry (Z_ex1_on openDomainU12) Y1_ex1 := by
  have hpf0 : partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12) (0 : Fin 2).castSucc =
      Z_ex1_on openDomainU12 := by ext j; fin_cases j <;> rfl
  have h := isSymmetrizingFactor_f1_ex1.2; rw [hpf0] at h; exact h

/-! ### Erratum 2 (Lines 1334 & 1378 of `arXiv:2305.07509v1`) and Solvable Structure -/

private theorem mlieBracket_Y2_Z1_U12_apply (x : openDomainU12) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x =
      ![0, -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1), 0,
        -(x.1 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2)] :=
  mlieBracket_Y2_Z1_on_apply openDomainU12_le_openDomainU x

/-- **Erratum 2 (repaired first form of $[Y_2, Z_1]$, line 1334)**:
$[Y_2, Z_1] = -\frac{x_3 (x_2 - x_3 x_4)^2}{x_2^2} (Z_1 + x_3 X_1)$ on $U_{12}$. -/
theorem mlieBracket_Y2_Z1_ex1_repaired_first (x : openDomainU12) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x =
      -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) •
        (Z_ex1_on openDomainU12 0 x + x.1 2 • X_ex1_on openDomainU12 0 x) := by
  rw [mlieBracket_Y2_Z1_U12_apply]; have hx1 : x.1 1 ≠ 0 := x.2.1; funext i
  fin_cases i
  · change 0 = -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * (0 + x.1 2 * 0); ring
  · change -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) =
      -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * ((x.1 1 - x.1 2 * x.1 3) + x.1 2 * x.1 3)
    field_simp [hx1]; ring
  · change 0 = -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * (-x.1 2 + x.1 2 * 1); ring
  · change -(x.1 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) =
      -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * (x.1 3 + x.1 2 * 0); ring

/-- **Erratum 2 (repaired second form of $[Y_2, Z_1]$, line 1378)**:
$[Y_2, Z_1] = -\frac{x_3 (x_2 - x_3 x_4)^2}{x_2^2} Z_1 + \frac{x_2 - x_3 x_4}{x_2^2} Y_1$
on $U_{12}$ (with a $+$ sign on the $Y_1$ term). -/
theorem mlieBracket_Y2_Z1_ex1_repaired_second (x : openDomainU12) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x =
      -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) • Z_ex1_on openDomainU12 0 x +
        ((x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) • Y1_ex1 x := by
  have hx1 : x.1 1 ≠ 0 := x.2.1
  have hcoeff : -(x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * x.1 2 =
      ((x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) * f1_ex1 x := by
    rw [f1_ex1_apply, f1_fun_apply]; field_simp [hx1]
  rw [mlieBracket_Y2_Z1_ex1_repaired_first, smul_add, Y1_ex1, smul_vf_apply]
  congr 1; rw [smul_smul, smul_smul, hcoeff]

/-- **Erratum 2 (counterexample to line 1334 of `arXiv:2305.07509v1`)**: at
$x_0 = (0, 1, 2, 0) \in U_{12}$, $[Y_2, Z_1](x_0) = (0, -2, 0, 0)$, whereas the printed formula
$-(x_3(x_2 - x_3 x_4)/x_2)^2 (Z_1 + x_3 X_1)$ evaluates to $(0, -4, 0, 0)$. -/
theorem erratum2_line1334_counterexample :
    let x₀ : openDomainU12 := ⟨![0, 1, 2, 0], ⟨by norm_num, by norm_num, by norm_num⟩⟩
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x₀ ≠
      -((x₀.1 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) / x₀.1 1) ^ 2) •
        (Z_ex1_on openDomainU12 0 x₀ + x₀.1 2 • X_ex1_on openDomainU12 0 x₀) := by
  intro x₀ heq; rw [mlieBracket_Y2_Z1_U12_apply] at heq; have h1 := congrFun heq 1
  change -(x₀.1 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) ^ 2 / x₀.1 1) =
    -((x₀.1 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) / x₀.1 1) ^ 2) *
      ((x₀.1 1 - x₀.1 2 * x₀.1 3) + x₀.1 2 * x₀.1 3) at h1
  have hval : x₀.1 = ![0, 1, 2, 0] := rfl
  rw [hval] at h1; norm_num at h1

/-- **Erratum 2 (counterexample to line 1378 of `arXiv:2305.07509v1`)**: at
$x_0 = (0, 1, 2, 0) \in U_{12}$, $[Y_2, Z_1](x_0) = (0, -2, 0, 0)$, whereas the printed formula
$-\frac{x_3(x_2 - x_3 x_4)^2}{x_2^2} Z_1 - \frac{x_2 - x_3 x_4}{x_2^2} Y_1$ evaluates to
$(0, -2, 8, 0)$. -/
theorem erratum2_line1378_counterexample :
    let x₀ : openDomainU12 := ⟨![0, 1, 2, 0], ⟨by norm_num, by norm_num, by norm_num⟩⟩
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x₀ ≠
      -(x₀.1 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) ^ 2 / x₀.1 1 ^ 2) • Z_ex1_on openDomainU12 0 x₀ -
        ((x₀.1 1 - x₀.1 2 * x₀.1 3) / x₀.1 1 ^ 2) • Y1_ex1 x₀ := by
  intro x₀ heq
  rw [mlieBracket_Y2_Z1_U12_apply] at heq
  have h2 := congrFun heq 2
  have hY : (Y1_ex1 x₀ : Fin 4 → ℝ) 2 = -x₀.1 2 ^ 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) := by
    rw [Y1_ex1_apply]; rfl
  have hZ : (Z_ex1_on openDomainU12 0 x₀ : Fin 4 → ℝ) 2 = -x₀.1 2 := rfl
  have hval : x₀.1 = ![0, 1, 2, 0] := rfl
  have h2' : (0 : ℝ) =
      -(x₀.1 2 * (x₀.1 1 - x₀.1 2 * x₀.1 3) ^ 2 / x₀.1 1 ^ 2) *
        (Z_ex1_on openDomainU12 0 x₀ : Fin 4 → ℝ) 2 -
      ((x₀.1 1 - x₀.1 2 * x₀.1 3) / x₀.1 1 ^ 2) * (Y1_ex1 x₀ : Fin 4 → ℝ) 2 := h2
  rw [hY, hZ, hval] at h2'
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h2'
  norm_num at h2'

/-- Commutation relation $[Y_2, Z_2] = 0$ (`\label{solvable_ex1}`, Example 5.1 (3)). -/
theorem mlieBracket_Y2_Z2_ex1 :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 1) = 0 := by
  ext x; funext i; have hx1 : x.1 1 ≠ 0 := x.2.1
  have hY2_eq : Y2_ex1_U12 = mkOpensVF openDomainU12 Y2_fun
      (contDiffOn_Y2_fun openDomainU12_le_openDomainU) := by
    ext y; funext j; exact congrFun (Y2_ex1_U12_apply y) j
  rw [hY2_eq, Z_ex1_on_one, mlieBracket_mkOpensVF_apply, fderiv_Z2_fun, fderiv_Y2_fun hx1,
    fderiv_f2_fun hx1]
  fin_cases i
  · change 0 - 0 = (0 : ℝ); ring
  · change 0 - 0 = (0 : ℝ); ring
  · change -2 * x.1 2 * 0 - 0 = (0 : ℝ); ring
  · change (2 * 0 * x.1 3 + 2 * x.1 2 * f2_fun x.1 - 0) -
      (2 * (x.1 1 - x.1 2 * x.1 3) *
        (0 - (-x.1 2 ^ 2) * x.1 3 - x.1 2 * (2 * x.1 2 * x.1 3 - x.1 1)) * x.1 1 -
        (x.1 1 - x.1 2 * x.1 3) ^ 2 * 0) / x.1 1 ^ 2 = 0
    rw [f2_fun_apply]; field_simp [hx1]; ring

private theorem mlieBracket_Y2_X1_U12_apply (x : openDomainU12) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (X_ex1_on openDomainU12 0) x =
      ![0, (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1, 0,
        x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2] := by
  have hx1 : x.1 1 ≠ 0 := x.2.1
  have hY2_eq : Y2_ex1_U12 = mkOpensVF openDomainU12 Y2_fun
      (contDiffOn_Y2_fun openDomainU12_le_openDomainU) := by
    ext y; funext j; exact congrFun (Y2_ex1_U12_apply y) j
  rw [hY2_eq, X_ex1_on_zero, mlieBracket_mkOpensVF_apply, fderiv_X1_fun, fderiv_Y2_fun hx1,
    fderiv_f2_fun hx1]
  funext i; fin_cases i
  · change 0 - 0 = (0 : ℝ); ring
  · change f2_fun x.1 - 0 = (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1
    rw [f2_fun_apply]; ring
  · change 0 - 0 = (0 : ℝ); ring
  · change 0 - (2 * (x.1 1 - x.1 2 * x.1 3) * (x.1 3 - 1 * x.1 3 - x.1 2 * 0) * x.1 1 -
        (x.1 1 - x.1 2 * x.1 3) ^ 2 * x.1 3) / x.1 1 ^ 2 =
      x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2
    ring

/-- Commutation relation $[Y_2, Y_1] = -\frac{x_3^2(x_2 - x_3 x_4)^3}{x_2^2} Z_1 -
\frac{x_3^2 x_4(x_2 - x_3 x_4)}{x_2^2} Y_1$ (`\label{solvable_ex1}`, Example 5.1 (3)). -/
theorem mlieBracket_Y2_Y1_ex1 (x : openDomainU12) :
    mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 Y1_ex1 x =
      -(x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 3 / x.1 1 ^ 2) • Z_ex1_on openDomainU12 0 x -
        (x.1 2 ^ 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) • Y1_ex1 x := by
  have hx1 : x.1 1 ≠ 0 := x.2.1
  have hY1_def : Y1_ex1 =
      (f1_ex1 • X_ex1_on openDomainU12 0 : SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU12) := rfl
  rw [hY1_def, mlieBracket_swap, Pi.neg_apply, mlieBracket_smul_left_apply,
    mlieBracket_swap (V := ⇑(X_ex1_on openDomainU12 0)) (W := ⇑Y2_ex1_U12), Pi.neg_apply,
    smul_neg, neg_add, neg_neg]
  have hY2_f1 : vfDeriv Y2_ex1_U12 f1_ex1 x =
      x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 := by
    rw [vfDeriv_apply, mvfderiv_f1_ex1_apply, Y2_ex1_U12_apply]
    change -(2 * x.1 2 * 0 * (x.1 1 - x.1 2 * x.1 3) +
      x.1 2 ^ 2 * (0 - 0 * x.1 3 - x.1 2 * f2_fun x.1)) =
      x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1
    rw [f2_fun_apply]; field_simp [hx1]; ring
  rw [mlieBracket_Y2_X1_U12_apply, hY2_f1, ← hY1_def, Y1_ex1_apply]
  funext i; fin_cases i
  · change -(-(x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) * 0) + f1_ex1 x * 0 =
      -(x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 3 / x.1 1 ^ 2) * 0 -
        (x.1 2 ^ 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) * 0
    ring
  · change -(-(x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) * x.1 3) +
        f1_ex1 x * ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) =
      -(x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 3 / x.1 1 ^ 2) * (x.1 1 - x.1 2 * x.1 3) -
        (x.1 2 ^ 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) *
          (-x.1 3 * x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3))
    rw [f1_ex1_apply, f1_fun_apply]; field_simp [hx1]; ring
  · change -(-(x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) * 1) + f1_ex1 x * 0 =
      -(x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 3 / x.1 1 ^ 2) * (-x.1 2) -
        (x.1 2 ^ 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) *
          (-x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3))
    rw [f1_ex1_apply, f1_fun_apply]; field_simp [hx1]; ring
  · change -(-(x.1 2 ^ 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1) * 0) +
        f1_ex1 x * (x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) =
      -(x.1 2 ^ 2 * (x.1 1 - x.1 2 * x.1 3) ^ 3 / x.1 1 ^ 2) * x.1 3 -
        (x.1 2 ^ 2 * x.1 3 * (x.1 1 - x.1 2 * x.1 3) / x.1 1 ^ 2) * 0
    rw [f1_ex1_apply, f1_fun_apply]; field_simp [hx1]; ring

/-- $\langle Y_1, Y_2 \rangle$ is a solvable structure for
$\mathcal{Z} = \mathcal{S}(\{Z_1, Z_2\})$ on
$U_{12} = \{x \in \mathbb{R}^4 : x_2 \neq 0,\, x_3 \neq 0,\, x_2 - x_3 x_4 \neq 0\}$
(Example 5.1 (3), via Remark 4.3 `isSolvableStructure_of_symmetrizingFactors`). -/
theorem isSolvableStructure_Y_ex1 :
    IsSolvableStructure (Z_ex1_on openDomainU12) ![Y1_ex1, Y2_ex1_U12] := by
  let f : Fin 2 → C^∞⟮𝓘(ℝ, Fin 4 → ℝ), openDomainU12; ℝ⟯ :=
    ![f1_ex1, mkOpensFun openDomainU12 f2_fun (contDiffOn_f2_fun openDomainU12_le_openDomainU)]
  have heq : (![Y1_ex1, Y2_ex1_U12] : Fin 2 → SmoothVF 𝓘(ℝ, Fin 4 → ℝ) openDomainU12) =
      fun k : Fin 2 ↦ f k • X_ex1_on openDomainU12 k := by ext k; fin_cases k <;> rfl
  rw [heq]; refine isSolvableStructure_of_symmetrizingFactors
    (isCInfStructure_ex1_on openDomainU12_le_openDomainU) fun k ↦ ?_; fin_cases k
  · exact isSymmetrizingFactor_f1_ex1
  · refine ⟨fun x ↦ div_ne_zero (pow_ne_zero 2 x.2.2.2) x.2.1, fun j x ↦ ?_⟩; fin_cases j
    · change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 0) x ∈
        spanDistribution (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12)
          (1 : Fin 2).castSucc) x
      rw [mlieBracket_Y2_Z1_ex1_repaired_second x, Y1_ex1, smul_vf_apply, smul_smul]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 2 x))
    · have hbr : mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 1) x = 0 := by
        rw [mlieBracket_Y2_Z2_ex1]; rfl
      change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (Z_ex1_on openDomainU12 1) x ∈ _
      rw [hbr]; exact Submodule.zero_mem _
    · change mlieBracket 𝓘(ℝ, Fin 4 → ℝ) Y2_ex1_U12 (X_ex1_on openDomainU12 0) x ∈ _
      rw [mlieBracket_Y2_X1_U12_apply]
      have hcomb : (![0, (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1, 0,
            x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2] : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) =
          ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) •
            (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12) (1 : Fin 2).castSucc 0
              x) +
          (x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) •
            (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12) (1 : Fin 2).castSucc 2
              x) := by
        have hx1 : x.1 1 ≠ 0 := x.2.1
        have hp0 : (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12)
            (1 : Fin 2).castSucc 0 x : Fin 4 → ℝ) =
            ![0, x.1 1 - x.1 2 * x.1 3, -x.1 2, x.1 3] := rfl
        have hp2 : (partialFrame (Z_ex1_on openDomainU12) (X_ex1_on openDomainU12)
            (1 : Fin 2).castSucc 2 x : Fin 4 → ℝ) = ![0, x.1 3, 1, 0] := rfl
        funext l; fin_cases l
        · change 0 = ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * 0 +
            (x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * 0; ring
        · change (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 =
            ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * (x.1 1 - x.1 2 * x.1 3) +
              (x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * x.1 3
          field_simp [hx1]; ring
        · change 0 = ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * (-x.1 2) +
            (x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * 1; ring
        · change x.1 3 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2 =
            ((x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * x.1 3 +
              (x.1 2 * (x.1 1 - x.1 2 * x.1 3) ^ 2 / x.1 1 ^ 2) * 0; ring
      rw [hcomb]; exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 0 x))
        (Submodule.smul_mem _ _ (generator_mem_spanDistribution _ 2 x))

end Example5_1_And_Erratum2

end Papers.arxiv_2305_07509
