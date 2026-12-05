module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v1), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContinuumStrain
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2308_09394.AdjointCalculus
public import Papers.arxiv_2308_09394.DunfordCauchy
public import Papers.arxiv_2308_09394.PoiseuilleAndSIMPLEC
public import Papers.arxiv_2308_09394.ScalarFunctions
public import TauCeti.Analysis.Matrix.Exponential.Derivative
public import TauCeti.Analysis.Matrix.Exponential.Log
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.SpecialFunctions.Exponential

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equivalence of Log-Conformation Formulations, Free Energy, and Complex Poles

This module formalizes the polymeric free energy density, the equivalence between the
conformation-tensor and log-conformation constitutive equations, the Hulsen and
Fattal--Kupferman eigenvalue-based reformulations, the Dunford/Cauchy double-integral
representation of $f(\mathrm{ad}\,\mathbf{\Psi})$, and the complex pole and radius-of-convergence
obstructions for $f(z)$ and $g(z)$ from `main.tex`
(`arXiv:2308.09394v1`), using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `freeEnergyC`, `freeEnergyPsi`, `freeEnergyC_exp_eq_freeEnergyPsi`, `freeEnergyPsi_nonneg`,
  `freeEnergyPsi_eq_zero_iff`: polymeric free energy density and equilibrium characterization.
* `expFDeriv_logconf_rhs`, `conf_iff_logconf_algebraic`, `conf_iff_logconf_spacetime`,
  `conf_iff_logconf_oldroydB`, `conf_iff_logconf_giesekus`: exact equivalence between the
  conformation and log-conformation equations.
* `hulsenB`, `eqn_sameashulsen`: Hulsen's diagonal-split formulation.
* `tildeM`, `fattalKupfermanOmega`, `fkOmegaEntry`, `eqn_fattal_kupferman`,
  `fattalKupfermanOmega_isSkewSymm`: Fattal--Kupferman formulation under distinct eigenvalues.
* `resolventMat`, `resolventMat_eq_sum_projOp`, `dunfordCauchy_eq_fOpAd`,
  `dunfordCauchy_eq_fOpAd_box`, `dunfordCauchy_large_spectrum_witness`: Dunford/Cauchy
  double rectangular contour integral representation of $f(\mathrm{ad}\,\mathbf{\Psi})$ for
  arbitrary real symmetric matrices regardless of spectral diameter.
* `tendsto_norm_complexF_two_pi_mul_I`, `tendsto_norm_complexF_neg_two_pi_mul_I`,
  `tendsto_abs_scalarG_neg_pi_sq`, `not_hasSum_scalarG_on_Ioo_of_pi_sq_lt`: pole blow-up and
  convergence-radius obstructions.
* `formulationEquivalence_joint_nonvacuity`: explicit non-commuting $2\times 2$ joint witness.

## Source correspondence

* `main.tex` (Section 1, lines 185–188): `freeEnergyC`,
  `freeEnergyPsi`, `log_det_exp_eq_trace`, `log_det_posDef_eq_trace_cfc_log`,
  `freeEnergyC_exp_eq_freeEnergyPsi`, `trace_exp_eq_sum_eigenvalues`, `freeEnergyPsi_nonneg`,
  `freeEnergyPsi_eq_zero_iff`.
* `main.tex` (Section 2, lines 209–231): `conjStarAlgAut_projOp_mul_projOp`,
  `expFDeriv_logconf_rhs`,
  `commute_self_of_commute_exp`, `expFDeriv_mul_exp_neg_of_commute`,
  `conf_iff_logconf_algebraic`, `conf_iff_logconf_spacetime`, `conf_iff_logconf_oldroydB`,
  `conf_iff_logconf_giesekus`.
* `main.tex` (Section 2, lines 307–337): `hulsenB`, `hulsenB_eq_jacobian_proj`,
  `rotational_sub_two_fOpAd_eq_sum_expDivDiff`, `eqn_sameashulsen`.
* `main.tex` (Section 2, lines 339–376): `tildeM`,
  `hulsenB_eq_conj_diagonal_tildeM`, `fattalKupfermanOmega`, `fkOmegaEntry`,
  `eqn_fattal_kupferman`, `fattalKupfermanOmega_eq_conj_tildeM`,
  `fattalKupfermanOmega_isSkewSymm`.
* `main.tex` (Section 2, lines 380–387): `resolventMat`,
  `resolventMat_eq_sum_projOp`, `dunfordCauchy_eq_fOpAd`, `dunfordCauchy_eq_fOpAd_box`,
  `dunfordCauchy_large_spectrum_witness`.
* `main.tex` (Section 2, line 279; Section 3, lines 429–433):
  `tendsto_norm_complexF_two_pi_mul_I`, `tendsto_norm_complexF_neg_two_pi_mul_I`,
  `tendsto_abs_scalarG_neg_pi_sq`, `not_hasSum_scalarG_on_Ioo_of_pi_sq_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_09394

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology

/-! ### 1. Polymeric Free Energy Density -/

section FreeEnergy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Polymeric free energy density in the conformation tensor
$\mathcal{F}_P(\mathbf{C}) = \frac{\mu_P}{2\lambda}(\mathrm{tr}(\mathbf{C}) -
\log\det\mathbf{C} - d)$. -/
def freeEnergyC (muP lam : ℝ) (C : Matrix n n ℝ) : ℝ :=
  (muP / (2 * lam)) * (C.trace - Real.log C.det - (Fintype.card n : ℝ))

/-- Unapplied definitional unfolding of `freeEnergyC`. -/
theorem freeEnergyC_def (muP lam : ℝ) :
    freeEnergyC (n := n) muP lam = fun C ↦
      (muP / (2 * lam)) * (C.trace - Real.log C.det - (Fintype.card n : ℝ)) := by rfl

/-- Pointwise formula for `freeEnergyC`. -/
@[simp]
theorem freeEnergyC_apply (muP lam : ℝ) (C : Matrix n n ℝ) :
    freeEnergyC muP lam C =
      (muP / (2 * lam)) * (C.trace - Real.log C.det - (Fintype.card n : ℝ)) := by rfl

/-- Polymeric free energy density in the log-conformation tensor
$\mathcal{F}_P(\mathbf{\Psi}) = \frac{\mu_P}{2\lambda}
\mathrm{tr}(e^{\mathbf{\Psi}} - \mathbf{\Psi} - \mathbf{1})$. -/
def freeEnergyPsi (muP lam : ℝ) (Psi : Matrix n n ℝ) : ℝ :=
  (muP / (2 * lam)) * (NormedSpace.exp Psi - Psi - 1).trace

/-- Unapplied definitional unfolding of `freeEnergyPsi`. -/
theorem freeEnergyPsi_def (muP lam : ℝ) :
    freeEnergyPsi (n := n) muP lam = fun Psi ↦
      (muP / (2 * lam)) * (NormedSpace.exp Psi - Psi - 1).trace := by rfl

/-- Pointwise formula for `freeEnergyPsi`. -/
@[simp]
theorem freeEnergyPsi_apply (muP lam : ℝ) (Psi : Matrix n n ℝ) :
    freeEnergyPsi muP lam Psi = (muP / (2 * lam)) * (NormedSpace.exp Psi - Psi - 1).trace := by
  rfl

/-- Identity $\log\det(\exp \mathbf{\Psi}) = \mathrm{tr}(\mathbf{\Psi})$ for real matrices. -/
theorem log_det_exp_eq_trace (Psi : Matrix n n ℝ) :
    Real.log (NormedSpace.exp Psi).det = Psi.trace := by
  rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ, Real.log_exp]

/-- Identity $\log\det \mathbf{C} = \mathrm{tr}(\log \mathbf{C})$ for positive definite real
matrices. -/
theorem log_det_posDef_eq_trace_cfc_log {C : Matrix n n ℝ} (hC : C.PosDef) :
    Real.log C.det = (cfc Real.log C).trace := by
  conv_lhs => rw [← hC.exp_cfc_log]
  rw [log_det_exp_eq_trace]

/-- Agreement of the polymeric free energy densities under $\mathbf{C} = \exp\mathbf{\Psi}$. -/
theorem freeEnergyC_exp_eq_freeEnergyPsi (muP lam : ℝ) (Psi : Matrix n n ℝ) :
    freeEnergyC muP lam (NormedSpace.exp Psi) = freeEnergyPsi muP lam Psi := by
  rw [freeEnergyC_apply, freeEnergyPsi_apply, log_det_exp_eq_trace, Matrix.trace_sub,
    Matrix.trace_sub, Matrix.trace_one]

private noncomputable def unitaryFromHermitian {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    (Matrix n n ℝ)ˣ :=
  let u := (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary
  ⟨u, star u, Unitary.coe_mul_star_self u, Unitary.coe_star_mul_self u⟩

private theorem exp_conj_eigenvectorUnitary {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
        (NormedSpace.exp Psi) =
      Matrix.diagonal (fun i ↦ Real.exp (hPsi'.eigenvalues i)) := by
  intro hPsi'
  let U := unitaryFromHermitian hPsi
  have hspec : (U⁻¹ : (Matrix n n ℝ)ˣ) * Psi * (U : (Matrix n n ℝ)ˣ) =
      Matrix.diagonal hPsi'.eigenvalues := by
    simpa [Unitary.conjStarAlgAut_apply, U, unitaryFromHermitian] using
      hPsi'.conjStarAlgAut_star_eigenvectorUnitary
  have hexp : (U⁻¹ : (Matrix n n ℝ)ˣ) * NormedSpace.exp Psi * (U : (Matrix n n ℝ)ˣ) =
      NormedSpace.exp (Matrix.diagonal hPsi'.eigenvalues) := by
    rw [← hspec, Matrix.exp_units_conj']
  rw [Matrix.exp_diagonal] at hexp; ext i j
  have hij := congrArg (fun M : Matrix n n ℝ ↦ M i j) hexp
  simp only [Matrix.diagonal_apply, Pi.coe_exp, ← Real.exp_eq_exp_ℝ] at hij
  simpa [Matrix.diagonal_apply, Unitary.conjStarAlgAut_apply, U, unitaryFromHermitian] using hij

/-- Trace of the matrix exponential of a real symmetric matrix equals the sum of the
exponentials of its eigenvalues. -/
theorem trace_exp_eq_sum_eigenvalues {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    (NormedSpace.exp Psi).trace =
      ∑ i : n, Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  have htr : (Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
      (NormedSpace.exp Psi)).trace = (NormedSpace.exp Psi).trace := by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul]
  rw [← htr, exp_conj_eigenvectorUnitary hPsi, Matrix.trace_diagonal]

private theorem trace_exp_sub_self_sub_one {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    (NormedSpace.exp Psi - Psi - 1).trace =
      ∑ i : n, (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
        (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i - 1) := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  rw [Matrix.trace_sub, Matrix.trace_sub, trace_exp_eq_sum_eigenvalues hPsi,
    hPsi'.trace_eq_sum_eigenvalues, Matrix.trace_one, Fintype.card_eq_sum_ones]
  simp only [RCLike.ofReal_real_eq_id, id_eq, Nat.cast_sum, Nat.cast_one, Finset.sum_sub_distrib]

/-- Nonnegativity of the polymeric free energy density $\mathcal{F}_P(\mathbf{\Psi}) \ge 0$ for
real symmetric $\mathbf{\Psi}$ when $\mu_P \ge 0$ and $\lambda > 0$. -/
theorem freeEnergyPsi_nonneg {muP lam : ℝ} (hmuP : 0 ≤ muP) (hlam : 0 < lam)
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) : 0 ≤ freeEnergyPsi muP lam Psi := by
  rw [freeEnergyPsi_apply, trace_exp_sub_self_sub_one hPsi]
  refine mul_nonneg (div_nonneg hmuP (by positivity)) (Finset.sum_nonneg fun i _ ↦ ?_)
  linarith [Real.add_one_le_exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i)]

/-- Equilibrium characterization: for $\mu_P > 0$, $\lambda > 0$, and real symmetric
$\mathbf{\Psi}$, $\mathcal{F}_P(\mathbf{\Psi}) = 0 \iff \mathbf{\Psi} = 0$. -/
theorem freeEnergyPsi_eq_zero_iff {muP lam : ℝ} (hmuP : 0 < muP) (hlam : 0 < lam)
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) : freeEnergyPsi muP lam Psi = 0 ↔ Psi = 0 := by
  constructor
  · intro h
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    rw [freeEnergyPsi_apply, trace_exp_sub_self_sub_one hPsi, mul_eq_zero] at h
    have hsum := h.resolve_left (div_pos hmuP (by positivity)).ne'
    have hnonneg : ∀ i ∈ Finset.univ,
        0 ≤ Real.exp (hPsi'.eigenvalues i) - hPsi'.eigenvalues i - 1 := fun i _ ↦ by
      linarith [Real.add_one_le_exp (hPsi'.eigenvalues i)]
    refine hPsi'.eigenvalues_eq_zero_iff.mp (funext fun i ↦ by_contra fun hne ↦ ?_)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    linarith [Real.add_one_lt_exp hne]
  · rintro rfl; simp [freeEnergyPsi_apply, NormedSpace.exp_zero]

end FreeEnergy

/-! ### 2. Equivalence of `eqn:conf` and `eqn:logconf` -/

section FormulationEquivalence

section MatrixLevel
variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem conjStarAlgAut_projOp {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (i : n) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary) (projOp hPsi i) =
      Matrix.diagonal (Pi.single i (1 : ℝ)) := by
  intro hPsi'
  have hortho : ∀ a b : n,
      ∑ k : n, hPsi'.eigenvectorBasis a k * hPsi'.eigenvectorBasis b k =
        if a = b then (1 : ℝ) else 0 := fun a b ↦ by
    have h1 := orthonormal_iff_ite.mp hPsi'.eigenvectorBasis.orthonormal a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
    simpa [RCLike.star_def, conj_trivial, mul_comm] using h1
  ext p q
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, Matrix.mul_assoc,
    Matrix.mul_apply]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, RCLike.star_def,
    conj_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.diagonal_apply]
  have hcol : ∀ k : n,
      (projOp hPsi i * (hPsi'.eigenvectorUnitary : Matrix n n ℝ)) k q =
        hPsi'.eigenvectorBasis i k * (if i = q then (1 : ℝ) else 0) := fun k ↦ by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.IsHermitian.eigenvectorUnitary_apply, projOp_apply, mul_assoc,
      ← Finset.mul_sum, hortho i q]
  simp_rw [hcol, ← mul_assoc, ← Finset.sum_mul, hortho p i]
  by_cases hp : p = i <;> by_cases hq : i = q <;> simp [hp, hq, Pi.single_apply, eq_comm]

private theorem conjStarAlgAut_apply_real {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (A : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary) A =
      (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ * A *
        (hPsi'.eigenvectorUnitary : Matrix n n ℝ) := by
  intro hPsi'
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Eigenbasis representation of the sandwich $\mathbf{P}_i B \mathbf{P}_j$ under orthogonal
conjugation by the eigenvector matrix $\mathbf{O}$ of a real symmetric matrix $\mathbf{\Psi}$. -/
theorem conjStarAlgAut_projOp_mul_projOp {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (B : Matrix n n ℝ) (i j : n) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
        (projOp hPsi i * B * projOp hPsi j) =
      Matrix.of (fun p q ↦ if p = i ∧ q = j then
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary) B i j
        else 0) := by
  intro hPsi'
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  calc
    e (projOp hPsi i * B * projOp hPsi j)
        = e (projOp hPsi i) * e B * e (projOp hPsi j) := by simp only [map_mul]
    _ = Matrix.diagonal (Pi.single i (1 : ℝ)) * e B *
          Matrix.diagonal (Pi.single j (1 : ℝ)) := by
        rw [conjStarAlgAut_projOp hPsi i, conjStarAlgAut_projOp hPsi j]
    _ = Matrix.of (fun p q ↦ if p = i ∧ q = j then e B i j else 0) := by
        ext p q
        simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply, Pi.single_apply]
        by_cases hp : p = i <;> by_cases hq : q = j <;> simp [hp, hq]

/-- Fréchet derivative of $\exp$ at symmetric $\mathbf{\Psi}$ applied to the rotational and
stretching terms of the log-conformation PDE yields
$J e^{\mathbf{\Psi}} + e^{\mathbf{\Psi}} J^T$. -/
theorem expFDeriv_logconf_rhs {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    TauCeti.expFDeriv ℝ Psi (Matrix.infinitesimalRotation J * Psi -
        Psi * Matrix.infinitesimalRotation J +
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J)) =
      J * NormedSpace.exp Psi + NormedSpace.exp Psi * Jᵀ := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  apply e.injective
  have hY : Matrix.infinitesimalRotation J * Psi - Psi * Matrix.infinitesimalRotation J +
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) =
      ∑ i : n, ∑ j : n,
        ((-(hPsi'.eigenvalues i - hPsi'.eigenvalues j)) •
            (projOp hPsi i * Matrix.infinitesimalRotation J * projOp hPsi j) +
          (2 * scalarF (hPsi'.eigenvalues i - hPsi'.eigenvalues j)) •
            (projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi j)) := by
    have hrot : Matrix.infinitesimalRotation J * Psi - Psi * Matrix.infinitesimalRotation J =
        -adOp Psi (Matrix.infinitesimalRotation J) := by rw [adOp_apply]; abel
    rw [hrot, adOp_eq_sum_projOp hPsi, fOpAd_eq_sum_projOp hPsi, Finset.smul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [neg_smul, smul_smul]
  have heY : ∀ i j : n,
      e (Matrix.infinitesimalRotation J * Psi - Psi * Matrix.infinitesimalRotation J +
          (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J)) i j =
        -(hPsi'.eigenvalues i - hPsi'.eigenvalues j) *
            e (Matrix.infinitesimalRotation J) i j +
          2 * scalarF (hPsi'.eigenvalues i - hPsi'.eigenvalues j) *
            e (Matrix.infinitesimalStrain J) i j := by
    intro i j
    rw [hY]
    simp only [map_sum, map_add, map_smul, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ i) h)]
    · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ j) h)]
      · dsimp only [e]; rw [conjStarAlgAut_projOp_mul_projOp,
        conjStarAlgAut_projOp_mul_projOp]; simp
      · intro q _ hqj; dsimp only [e]
        rw [conjStarAlgAut_projOp_mul_projOp, conjStarAlgAut_projOp_mul_projOp]; simp [hqj.symm]
    · intro p _ hpi; refine Finset.sum_eq_zero fun q _ ↦ ?_; dsimp only [e]
      rw [conjStarAlgAut_projOp_mul_projOp, conjStarAlgAut_projOp_mul_projOp]; simp [hpi.symm]
  have he_ω : ∀ i j : n,
      e (Matrix.infinitesimalRotation J) i j = (e J i j - e Jᵀ i j) / 2 := fun i j ↦ by
    rw [Matrix.infinitesimalRotation_def, map_smul, map_sub]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  have he_ε : ∀ i j : n,
      e (Matrix.infinitesimalStrain J) i j = (e J i j + e Jᵀ i j) / 2 := fun i j ↦ by
    rw [Matrix.infinitesimalStrain_def, map_smul, map_add]
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hL : e (TauCeti.expFDeriv ℝ Psi (Matrix.infinitesimalRotation J * Psi -
        Psi * Matrix.infinitesimalRotation J +
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J))) =
      Matrix.of (fun i j ↦ dslope Real.exp (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) *
        e (Matrix.infinitesimalRotation J * Psi - Psi * Matrix.infinitesimalRotation J +
          (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J)) i j) :=
    hPsi'.expFDeriv_eigenbasis _
  change e (TauCeti.expFDeriv ℝ Psi (Matrix.infinitesimalRotation J * Psi -
      Psi * Matrix.infinitesimalRotation J +
      (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J))) =
    e (J * NormedSpace.exp Psi + NormedSpace.exp Psi * Jᵀ)
  rw [hL]
  conv_rhs => rw [map_add, map_mul, map_mul, exp_conj_eigenvectorUnitary hPsi]
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [heY i j, he_ω i j, he_ε i j]
  have hid := scalarF_expDivDiff_identity (hPsi'.eigenvalues i) (hPsi'.eigenvalues j)
    (e J i j) (e Jᵀ i j)
  rw [show -(hPsi'.eigenvalues i - hPsi'.eigenvalues j) * ((e J i j - e Jᵀ i j) / 2) +
      2 * scalarF (hPsi'.eigenvalues i - hPsi'.eigenvalues j) * ((e J i j + e Jᵀ i j) / 2) =
      expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) *
        (Real.exp (hPsi'.eigenvalues j) * e J i j +
          Real.exp (hPsi'.eigenvalues i) * e Jᵀ i j) by linarith,
    expDivDiff_eq_inv_dslope, ← mul_assoc,
    mul_inv_cancel₀ (Real.dslope_exp_pos _ _).ne', one_mul]
  ring

private theorem conj_entry_eq_zero_of_commute_exp {Psi M : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hM : Commute M (NormedSpace.exp Psi)) {i j : n}
    (hij : (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i ≠
      (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) :
    Unitary.conjStarAlgAut ℝ (Matrix n n ℝ)
      (star (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary) M i j = 0 := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  have heM : e M * Matrix.diagonal (fun k ↦ Real.exp (hPsi'.eigenvalues k)) =
      Matrix.diagonal (fun k ↦ Real.exp (hPsi'.eigenvalues k)) * e M := by
    rw [← exp_conj_eigenvectorUnitary hPsi, ← map_mul, ← map_mul, hM.eq]
  have h0 := congrArg (fun A : Matrix n n ℝ ↦ A i j) heM
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h0
  exact (mul_eq_zero.mp (show (Real.exp (hPsi'.eigenvalues j) -
      Real.exp (hPsi'.eigenvalues i)) * e M i j = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr (Real.exp_injective.ne hij.symm))

/-- If a matrix commutes with $\exp\mathbf{\Psi}$ for real symmetric $\mathbf{\Psi}$, then it
commutes with $\mathbf{\Psi}$ itself. -/
theorem commute_self_of_commute_exp {Psi M : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hM : Commute M (NormedSpace.exp Psi)) : Commute M Psi := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  apply e.injective
  have hcomm : e M * e Psi = e Psi * e M := by
    have hePsi : e Psi = Matrix.diagonal hPsi'.eigenvalues :=
      hPsi'.conjStarAlgAut_star_eigenvectorUnitary
    rw [hePsi]
    ext i j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : hPsi'.eigenvalues i = hPsi'.eigenvalues j
    · rw [hij, mul_comm]
    · have h0 : e M i j = 0 := conj_entry_eq_zero_of_commute_exp hPsi hM hij
      simp [h0]
  rw [← map_mul, ← map_mul] at hcomm
  exact hcomm

/-- If $M$ commutes with $\exp\mathbf{\Psi}$ for real symmetric $\mathbf{\Psi}$, then
$\mathrm{D}\exp(\mathbf{\Psi})(M e^{-\mathbf{\Psi}}) = M$. -/
theorem expFDeriv_mul_exp_neg_of_commute {Psi M : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hM : Commute M (NormedSpace.exp Psi)) :
    TauCeti.expFDeriv ℝ Psi (M * NormedSpace.exp (-Psi)) = M := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  have heneg : e (NormedSpace.exp (-Psi)) =
      Matrix.diagonal (fun i ↦ Real.exp (-hPsi'.eigenvalues i)) := by
    have hmul : Matrix.diagonal (fun i ↦ Real.exp (hPsi'.eigenvalues i)) *
        e (NormedSpace.exp (-Psi)) = 1 := by
      rw [← exp_conj_eigenvectorUnitary hPsi, ← map_mul, Matrix.exp_mul_exp_neg, map_one]
    have hinv : Matrix.diagonal (fun i ↦ Real.exp (-hPsi'.eigenvalues i)) *
        Matrix.diagonal (fun i ↦ Real.exp (hPsi'.eigenvalues i)) = 1 := by
      ext i j; simp only [Matrix.mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, ← Real.exp_add]
    rw [← Matrix.one_mul (e (NormedSpace.exp (-Psi))), ← hinv, Matrix.mul_assoc, hmul,
      Matrix.mul_one]
  apply e.injective
  have hL : e (TauCeti.expFDeriv ℝ Psi (M * NormedSpace.exp (-Psi))) =
      Matrix.of (fun i j ↦ dslope Real.exp (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) *
        e (M * NormedSpace.exp (-Psi)) i j) := hPsi'.expFDeriv_eigenbasis _
  change e (TauCeti.expFDeriv ℝ Psi (M * NormedSpace.exp (-Psi))) = e M
  rw [hL]; ext i j
  simp only [Matrix.of_apply, map_mul, heneg, Matrix.mul_diagonal]
  by_cases hij : hPsi'.eigenvalues i = hPsi'.eigenvalues j
  · rw [hij, dslope_same, (Real.hasDerivAt_exp _).deriv, mul_left_comm, ← Real.exp_add,
      add_neg_cancel, Real.exp_zero, mul_one]
  · have h0 : e M i j = 0 := conj_entry_eq_zero_of_commute_exp hPsi hM hij
    simp [h0]

/-- Algebraic equivalence of the conformation and log-conformation PDEs via bijectivity of
$\mathrm{D}\exp(\mathbf{\Psi})$ at real symmetric $\mathbf{\Psi}$. -/
theorem conf_iff_logconf_algebraic {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (DPsi J Pval : Matrix n n ℝ) (hP : Commute Pval (NormedSpace.exp Psi)) :
    DPsi + (Psi * Matrix.infinitesimalRotation J - Matrix.infinitesimalRotation J * Psi) -
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) +
        Pval * NormedSpace.exp (-Psi) = 0 ↔
      TauCeti.expFDeriv ℝ Psi DPsi - J * NormedSpace.exp Psi -
        NormedSpace.exp Psi * Jᵀ = -Pval := by
  have hinj := (Matrix.isHermitian_iff_isSymm.mpr hPsi).bijective_expFDeriv (𝕜 := ℝ) |>.injective
  have hre :
      DPsi + (Psi * Matrix.infinitesimalRotation J - Matrix.infinitesimalRotation J * Psi) -
          (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) +
          Pval * NormedSpace.exp (-Psi) =
        DPsi - (Matrix.infinitesimalRotation J * Psi - Psi * Matrix.infinitesimalRotation J +
            (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J)) +
            Pval * NormedSpace.exp (-Psi) := by abel
  rw [hre, ← hinj.eq_iff, map_zero, map_add, map_sub,
    expFDeriv_logconf_rhs hPsi J, expFDeriv_mul_exp_neg_of_commute hPsi hP]
  constructor <;> intro h
  · rw [show TauCeti.expFDeriv ℝ Psi DPsi - J * NormedSpace.exp Psi - NormedSpace.exp Psi * Jᵀ =
      (TauCeti.expFDeriv ℝ Psi DPsi - (J * NormedSpace.exp Psi + NormedSpace.exp Psi * Jᵀ) +
        Pval) - Pval by abel, h, zero_sub]
  · rw [show TauCeti.expFDeriv ℝ Psi DPsi - (J * NormedSpace.exp Psi +
        NormedSpace.exp Psi * Jᵀ) + Pval =
      (TauCeti.expFDeriv ℝ Psi DPsi - J * NormedSpace.exp Psi - NormedSpace.exp Psi * Jᵀ) +
        Pval by abel, h, neg_add_cancel]

end MatrixLevel

/-- Spacetime PDE equivalence between the conformation-tensor equation and the log-conformation
equation for $\mathbf{C}(s, y) = \exp(\mathbf{\Psi}(s, y))$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem conf_iff_logconf_spacetime {d : ℕ}
    (Psi : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
    (DPsit : Matrix (Fin d) (Fin d) ℝ)
    (DPsix : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hPsi : (Psi t x).IsSymm) (ht : HasDerivAt (fun s ↦ Psi s x) DPsit t)
    (hx : HasFDerivAt (fun y ↦ Psi t y) DPsix x)
    (hP : Commute (P (NormedSpace.exp (Psi t x))) (NormedSpace.exp (Psi t x))) :
    deriv (fun s ↦ NormedSpace.exp (Psi s x)) t +
        fderiv ℝ (fun y ↦ NormedSpace.exp (Psi t y)) x (u x) -
        Matrix.deformationMatrix u x * NormedSpace.exp (Psi t x) -
        NormedSpace.exp (Psi t x) * (Matrix.deformationMatrix u x)ᵀ =
          -P (NormedSpace.exp (Psi t x)) ↔
      deriv (fun s ↦ Psi s x) t + fderiv ℝ (fun y ↦ Psi t y) x (u x) +
        (Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x) -
        (2 : ℝ) • fOpAd (Psi t x) hPsi
          (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
        P (NormedSpace.exp (Psi t x)) * NormedSpace.exp (-(Psi t x)) = 0 := by
  have hexp_t := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (Psi t x)).comp_hasDerivAt t ht
  have hexp_x := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (Psi t x)).comp x hx
  have hdt : deriv (fun s ↦ NormedSpace.exp (Psi s x)) t =
      TauCeti.expFDeriv ℝ (Psi t x) (deriv (fun s ↦ Psi s x) t) := by
    rw [show (fun s ↦ NormedSpace.exp (Psi s x)) = NormedSpace.exp ∘ fun s ↦ Psi s x from rfl,
      hexp_t.deriv, ht.deriv]
  have hdx : fderiv ℝ (fun y ↦ NormedSpace.exp (Psi t y)) x (u x) =
      TauCeti.expFDeriv ℝ (Psi t x) (fderiv ℝ (fun y ↦ Psi t y) x (u x)) := by
    rw [show (fun y ↦ NormedSpace.exp (Psi t y)) = NormedSpace.exp ∘ Psi t from rfl,
      hexp_x.fderiv, hx.fderiv]
    rfl
  rw [hdt, hdx, ← map_add]
  exact (conf_iff_logconf_algebraic hPsi
    (deriv (fun s ↦ Psi s x) t + fderiv ℝ (fun y ↦ Psi t y) x (u x))
    (Matrix.deformationMatrix u x) (P (NormedSpace.exp (Psi t x))) hP).symm

/-- Equivalence of the conformation and log-conformation formulations for the Oldroyd-B
relaxation model. -/
theorem conf_iff_logconf_oldroydB {d : ℕ} (lam : ℝ)
    (Psi : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (DPsit : Matrix (Fin d) (Fin d) ℝ)
    (DPsix : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hPsi : (Psi t x).IsSymm) (ht : HasDerivAt (fun s ↦ Psi s x) DPsit t)
    (hx : HasFDerivAt (fun y ↦ Psi t y) DPsix x) :
    deriv (fun s ↦ NormedSpace.exp (Psi s x)) t +
        fderiv ℝ (fun y ↦ NormedSpace.exp (Psi t y)) x (u x) -
        Matrix.deformationMatrix u x * NormedSpace.exp (Psi t x) -
        NormedSpace.exp (Psi t x) * (Matrix.deformationMatrix u x)ᵀ =
      -oldroydBP lam (NormedSpace.exp (Psi t x)) ↔
      deriv (fun s ↦ Psi s x) t + fderiv ℝ (fun y ↦ Psi t y) x (u x) +
        (Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x) -
        (2 : ℝ) • fOpAd (Psi t x) hPsi
          (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
        oldroydBP lam (NormedSpace.exp (Psi t x)) * NormedSpace.exp (-(Psi t x)) = 0 :=
  conf_iff_logconf_spacetime Psi u (oldroydBP lam) t x DPsit DPsix hPsi ht hx
    (oldroydBP_commute lam _)

/-- Equivalence of the conformation and log-conformation formulations for the Giesekus
relaxation model. -/
theorem conf_iff_logconf_giesekus {d : ℕ} (lam alpha : ℝ)
    (Psi : ℝ → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (DPsit : Matrix (Fin d) (Fin d) ℝ)
    (DPsix : EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ)
    (hPsi : (Psi t x).IsSymm) (ht : HasDerivAt (fun s ↦ Psi s x) DPsit t)
    (hx : HasFDerivAt (fun y ↦ Psi t y) DPsix x) :
    deriv (fun s ↦ NormedSpace.exp (Psi s x)) t +
        fderiv ℝ (fun y ↦ NormedSpace.exp (Psi t y)) x (u x) -
        Matrix.deformationMatrix u x * NormedSpace.exp (Psi t x) -
        NormedSpace.exp (Psi t x) * (Matrix.deformationMatrix u x)ᵀ =
      -giesekusP lam alpha (NormedSpace.exp (Psi t x)) ↔
      deriv (fun s ↦ Psi s x) t + fderiv ℝ (fun y ↦ Psi t y) x (u x) +
        (Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x) -
        (2 : ℝ) • fOpAd (Psi t x) hPsi
          (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
        giesekusP lam alpha (NormedSpace.exp (Psi t x)) * NormedSpace.exp (-(Psi t x)) = 0 :=
  conf_iff_logconf_spacetime Psi u (giesekusP lam alpha) t x DPsit DPsix hPsi ht hx
    (giesekusP_commute lam alpha _)

end FormulationEquivalence

/-! ### 3. Hulsen Equivalence -/

section Hulsen

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Hulsen's diagonal projection stretching matrix
$\mathbf{B} = \sum_i \mathbf{P}_i \epsilon(J) \mathbf{P}_i$. -/
noncomputable def hulsenB {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    Matrix n n ℝ :=
  ∑ i : n, projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi i

/-- Unapplied definitional unfolding of `hulsenB`. -/
theorem hulsenB_def {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    hulsenB hPsi = fun J ↦ ∑ i : n, projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi i :=
  by rfl

/-- Pointwise formula for `hulsenB`. -/
@[simp]
theorem hulsenB_apply {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    hulsenB hPsi J = ∑ i : n, projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi i := by
  rfl

/-- Symmetry of `hulsenB hPsi J`. -/
theorem hulsenB_isSymm {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    (hulsenB hPsi J).IsSymm := by
  rw [hulsenB_apply, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.transpose_mul, Matrix.transpose_mul, (projOp_isSymm hPsi i).eq,
    (Matrix.isSymm_infinitesimalStrain J).eq, Matrix.mul_assoc]

private theorem projOp_mul_transpose_mul_projOp {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (i : n) (J : Matrix n n ℝ) :
    projOp hPsi i * Jᵀ * projOp hPsi i = projOp hPsi i * J * projOp hPsi i := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  apply e.injective
  have h1 := conjStarAlgAut_projOp_mul_projOp hPsi Jᵀ i i
  have h2 := conjStarAlgAut_projOp_mul_projOp hPsi J i i
  change e (projOp hPsi i * Jᵀ * projOp hPsi i) = e (projOp hPsi i * J * projOp hPsi i)
  rw [h1, h2]
  ext p q
  simp only [Matrix.of_apply]
  split_ifs with h
  · have hcomm : (e J)ᵀ = e Jᵀ := by
      dsimp only [e]
      rw [conjStarAlgAut_apply_real hPsi, conjStarAlgAut_apply_real hPsi, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have h1 := congrArg (fun M : Matrix n n ℝ ↦ M i i) hcomm.symm
    rw [Matrix.transpose_apply] at h1
    simpa [e, h.1, h.2] using h1
  · rfl

/-- Diagonal projection equivalence
$\sum_i \mathbf{P}_i \epsilon(J) \mathbf{P}_i = \sum_i \mathbf{P}_i J \mathbf{P}_i$. -/
theorem hulsenB_eq_jacobian_proj {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    hulsenB hPsi J = ∑ i : n, projOp hPsi i * J * projOp hPsi i := by
  rw [hulsenB_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.infinitesimalStrain_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.add_mul, projOp_mul_transpose_mul_projOp hPsi i J, ← two_smul ℝ, smul_smul]
  norm_num

/-- Divided-difference expansion of the rotational and stretching terms in `eqn:logconf`. -/
theorem rotational_sub_two_fOpAd_eq_sum_expDivDiff {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Psi * Matrix.infinitesimalRotation J - Matrix.infinitesimalRotation J * Psi -
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) =
      -∑ i : n, ∑ j : n, expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) •
        (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
          Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j) := by
  intro hPsi'
  rw [← adOp_apply Psi (Matrix.infinitesimalRotation J), adOp_eq_sum_projOp hPsi,
    fOpAd_eq_sum_projOp hPsi, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let a := hPsi'.eigenvalues i; let b := hPsi'.eigenvalues j
  let X := projOp hPsi i * J * projOp hPsi j; let Y := projOp hPsi i * Jᵀ * projOp hPsi j
  have hω : projOp hPsi i * Matrix.infinitesimalRotation J * projOp hPsi j =
    (1 / 2 : ℝ) • (X - Y) := by
    rw [Matrix.infinitesimalRotation_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
      Matrix.sub_mul]
  have hε : projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi j =
    (1 / 2 : ℝ) • (X + Y) := by
    rw [Matrix.infinitesimalStrain_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul]
  have hrhs : projOp hPsi i * (Real.exp b • J + Real.exp a • Jᵀ) * projOp hPsi j =
      Real.exp b • X + Real.exp a • Y := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul]
  have hc1 := scalarF_expDivDiff_identity a b 1 0
  have hc2 := scalarF_expDivDiff_identity a b 0 1
  rw [hω, hε, hrhs]; simp only [smul_sub, smul_add, smul_smul]
  have h1 : (a - b) * (1 / 2 : ℝ) - 2 * (scalarF (a - b) * (1 / 2 : ℝ)) =
      -(expDivDiff a b * Real.exp b) := by linarith
  have h2 : -((a - b) * (1 / 2 : ℝ)) - 2 * (scalarF (a - b) * (1 / 2 : ℝ)) =
      -(expDivDiff a b * Real.exp a) := by linarith
  calc
    _ = ((a - b) * (1 / 2 : ℝ) - 2 * (scalarF (a - b) * (1 / 2 : ℝ))) • X +
          (-((a - b) * (1 / 2 : ℝ)) - 2 * (scalarF (a - b) * (1 / 2 : ℝ))) • Y := by
        simp only [sub_smul, neg_smul]; abel
    _ = -((expDivDiff a b * Real.exp b) • X + (expDivDiff a b * Real.exp a) • Y) := by
        rw [h1, h2, neg_smul, neg_smul, neg_add]

/-- Hulsen's equivalence splitting out the diagonal $i = j$ part from the divided-difference
expansion. -/
theorem eqn_sameashulsen {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    Psi * Matrix.infinitesimalRotation J - Matrix.infinitesimalRotation J * Psi -
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) =
      -(2 : ℝ) • hulsenB hPsi J -
        ∑ i : n, ∑ j ∈ Finset.univ.erase i,
          expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) •
            (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
              Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j) := by
  intro hPsi'
  rw [rotational_sub_two_fOpAd_eq_sum_expDivDiff hPsi J]
  have hsplit : ∀ i : n,
      (∑ j : n, expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) •
        (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
          Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j)) =
      (2 : ℝ) • (projOp hPsi i * Matrix.infinitesimalStrain J * projOp hPsi i) +
        ∑ j ∈ Finset.univ.erase i, expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) •
          (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
            Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j) := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    rw [expDivDiff_self, ← smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, Matrix.infinitesimalStrain_def,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul]; norm_num
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.smul_sum, ← hulsenB_apply hPsi J]
  rw [neg_add, neg_smul, sub_eq_add_neg]

end Hulsen

/-! ### 4. Fattal--Kupferman Equivalence -/

section FattalKupferman

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Orthogonal eigenbasis transform $\tilde{\mathbf{M}} = \mathbf{O}^T J \mathbf{O}$ of the
velocity gradient $J$. -/
noncomputable def tildeM {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    Matrix n n ℝ :=
  ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ)ᵀ * J *
    ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ)

/-- Unapplied definitional unfolding of `tildeM`. -/
theorem tildeM_def {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    tildeM hPsi = fun J ↦
      ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ)ᵀ * J *
        ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ) := by rfl

/-- Pointwise formula for `tildeM`. -/
@[simp]
theorem tildeM_apply {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) (i j : n) :
    tildeM hPsi J i j =
      (((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ)ᵀ * J *
        ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvectorUnitary : Matrix n n ℝ)) i j := by
  rfl

private theorem tildeM_eq_conjStarAlgAut {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    tildeM hPsi J =
      Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary) J := by
  intro hPsi'
  rw [tildeM, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
    Matrix.star_eq_conjTranspose]
  rfl

private theorem conj_eigenvectorUnitary_cancel {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (M : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    (hPsi'.eigenvectorUnitary : Matrix n n ℝ) *
        Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary) M *
        (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ = M := by
  intro hPsi'
  have hOO : (hPsi'.eigenvectorUnitary : Matrix n n ℝ) *
      (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hPsi'.eigenvectorUnitary
    rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [conjStarAlgAut_apply_real hPsi]
  calc (hPsi'.eigenvectorUnitary : Matrix n n ℝ) *
        ((hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ * M *
          (hPsi'.eigenvectorUnitary : Matrix n n ℝ)) *
        (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ
      = ((hPsi'.eigenvectorUnitary : Matrix n n ℝ) *
          (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ) * M *
          ((hPsi'.eigenvectorUnitary : Matrix n n ℝ) *
            (hPsi'.eigenvectorUnitary : Matrix n n ℝ)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hOO, Matrix.one_mul, Matrix.mul_one]

/-- Eigenbasis diagonalization $\mathbf{B} = \mathbf{O}\,\mathrm{diag}(\tilde{m}_{ii})\,
\mathbf{O}^T$. -/
theorem hulsenB_eq_conj_diagonal_tildeM {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    let O : Matrix n n ℝ := hPsi'.eigenvectorUnitary
    hulsenB hPsi J = O * Matrix.diagonal (fun i ↦ tildeM hPsi J i i) * Oᵀ := by
  intro hPsi' O
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  have heB : e (hulsenB hPsi J) = Matrix.diagonal (fun i ↦ tildeM hPsi J i i) := by
    rw [hulsenB_eq_jacobian_proj hPsi J, map_sum]
    ext p q
    simp only [Matrix.sum_apply, Matrix.diagonal_apply]
    have hterm : ∀ i : n, e (projOp hPsi i * J * projOp hPsi i) p q =
        if p = i ∧ q = i then tildeM hPsi J i i else 0 := fun i ↦ by
      change Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
        (projOp hPsi i * J * projOp hPsi i) p q = _
      rw [conjStarAlgAut_projOp_mul_projOp hPsi J i i, Matrix.of_apply,
        tildeM_eq_conjStarAlgAut hPsi J]
    simp_rw [hterm]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)]
      · simp
      · intro i _ hip; simp [hip.symm]
    · simp only [hpq, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        split_ifs with h <;> [exact absurd (h.1.trans h.2.symm) hpq; rfl]
  rw [← conj_eigenvectorUnitary_cancel hPsi (hulsenB hPsi J)]
  change O * e (hulsenB hPsi J) * Oᵀ = _
  rw [heB]

/-- Fattal--Kupferman skew-symmetric rotation matrix $\mathbf{\Omega}$ constructed from the
spectral projections and velocity gradient. -/
noncomputable def fattalKupfermanOmega {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) : Matrix n n ℝ :=
  -∑ i : n, ∑ j ∈ Finset.univ.erase i,
    (1 / (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
        Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j))) •
      (projOp hPsi i * (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) • J +
        Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) • Jᵀ) * projOp hPsi j)

/-- Unapplied definitional unfolding of `fattalKupfermanOmega`. -/
theorem fattalKupfermanOmega_def {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) :
    fattalKupfermanOmega hPsi = fun J ↦ -∑ i : n, ∑ j ∈ Finset.univ.erase i,
      (1 / (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j))) •
        (projOp hPsi i * (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) • J +
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) • Jᵀ) *
          projOp hPsi j) := by rfl

/-- Pointwise formula for `fattalKupfermanOmega`. -/
@[simp]
theorem fattalKupfermanOmega_apply {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) :
    fattalKupfermanOmega hPsi J = -∑ i : n, ∑ j ∈ Finset.univ.erase i,
      (1 / (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j))) •
        (projOp hPsi i * (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) • J +
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) • Jᵀ) *
          projOp hPsi j) := by rfl

/-- Off-diagonal entry $\omega_{ij}$ of $\mathbf{O}^T \mathbf{\Omega} \mathbf{O}$ in the
Fattal--Kupferman formulation. -/
noncomputable def fkOmegaEntry {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) (i j : n) : ℝ :=
  -(Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) * tildeM hPsi J i j +
      Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) * tildeM hPsi J j i) /
    (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
      Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j))

/-- Unapplied definitional unfolding of `fkOmegaEntry`. -/
theorem fkOmegaEntry_def {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (J : Matrix n n ℝ) :
    fkOmegaEntry hPsi J = fun i j ↦
      -(Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) * tildeM hPsi J i j +
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) * tildeM hPsi J j i) /
        (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j)) := by rfl

/-- Pointwise formula for `fkOmegaEntry`. -/
@[simp]
theorem fkOmegaEntry_apply {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (J : Matrix n n ℝ) (i j : n) :
    fkOmegaEntry hPsi J i j =
      -(Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j) * tildeM hPsi J i j +
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) * tildeM hPsi J j i) /
        (Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i) -
          Real.exp ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j)) := by rfl

/-- Fattal--Kupferman equivalence when $\mathbf{\Psi}$ has distinct eigenvalues:
$\mathbf{\Psi}\omega - \omega\mathbf{\Psi} - 2 f(\mathrm{ad}\mathbf{\Psi})\epsilon =
-2\mathbf{B} + \mathbf{\Psi}\mathbf{\Omega} - \mathbf{\Omega}\mathbf{\Psi}$. -/
theorem eqn_fattal_kupferman {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hdist : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues)
    (J : Matrix n n ℝ) :
    Psi * Matrix.infinitesimalRotation J - Matrix.infinitesimalRotation J * Psi -
        (2 : ℝ) • fOpAd Psi hPsi (Matrix.infinitesimalStrain J) =
      -(2 : ℝ) • hulsenB hPsi J +
        (Psi * fattalKupfermanOmega hPsi J - fattalKupfermanOmega hPsi J * Psi) := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  have hcomm : Psi * fattalKupfermanOmega hPsi J - fattalKupfermanOmega hPsi J * Psi =
      -∑ i : n, ∑ j ∈ Finset.univ.erase i,
        expDivDiff (hPsi'.eigenvalues i) (hPsi'.eigenvalues j) •
          (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
            Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j) := by
    rw [← adOp_apply Psi (fattalKupfermanOmega hPsi J), fattalKupfermanOmega_apply,
      map_neg, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [map_smul, adOp_projOp_mul_projOp hPsi, smul_smul,
      expDivDiff_of_ne (hdist.ne (Finset.mem_erase.mp hj).1.symm)]
    congr 1; ring
  rw [eqn_sameashulsen hPsi J, hcomm, sub_eq_add_neg]

/-- Eigenbasis representation $\mathbf{\Omega} = \mathbf{O}(\omega_{ij})_{i,j}\mathbf{O}^T$ under
distinct eigenvalues (`main.tex:352`). -/
theorem fattalKupfermanOmega_eq_conj_tildeM {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hdist : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues)
    (J : Matrix n n ℝ) :
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    let O : Matrix n n ℝ := hPsi'.eigenvectorUnitary
    fattalKupfermanOmega hPsi J =
      O * Matrix.of (fun i j ↦ if i = j then 0 else fkOmegaEntry hPsi J i j) * Oᵀ := by
  intro hPsi' O
  let e := Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
  have hJT : e Jᵀ = (e J)ᵀ := by
    dsimp only [e]
    rw [conjStarAlgAut_apply_real hPsi, conjStarAlgAut_apply_real hPsi, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have heO : e (fattalKupfermanOmega hPsi J) =
      Matrix.of (fun i j ↦ if i = j then 0 else fkOmegaEntry hPsi J i j) := by
    rw [fattalKupfermanOmega_apply, map_neg, map_sum]
    ext p q
    simp only [Matrix.neg_apply, Matrix.sum_apply, map_sum, map_smul, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    have hterm : ∀ i j : n,
        e (projOp hPsi i * (Real.exp (hPsi'.eigenvalues j) • J +
          Real.exp (hPsi'.eigenvalues i) • Jᵀ) * projOp hPsi j) p q =
        if p = i ∧ q = j then Real.exp (hPsi'.eigenvalues j) * tildeM hPsi J i j +
          Real.exp (hPsi'.eigenvalues i) * tildeM hPsi J j i else 0 := fun i j ↦ by
      change Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star hPsi'.eigenvectorUnitary)
        (projOp hPsi i * _ * projOp hPsi j) p q = _
      rw [conjStarAlgAut_projOp_mul_projOp hPsi _ i j, Matrix.of_apply]
      split_ifs
      · simp only [map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        change Real.exp (hPsi'.eigenvalues j) * e J i j +
            Real.exp (hPsi'.eigenvalues i) * e Jᵀ i j = _
        rw [hJT, Matrix.transpose_apply, ← tildeM_eq_conjStarAlgAut hPsi J]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_eq_single p _ (fun h ↦ absurd (Finset.mem_univ p) h)]
    · by_cases hpq : p = q
      · subst hpq; simp only [↓reduceIte, neg_eq_zero]
        exact Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
      · simp only [hpq, ↓reduceIte]
        have hden : Real.exp (hPsi'.eigenvalues p) - Real.exp (hPsi'.eigenvalues q) ≠ 0 :=
          sub_ne_zero.mpr (Real.exp_injective.ne (hdist.ne hpq))
        rw [Finset.sum_eq_single q]
        · simp only [and_self, ↓reduceIte, fkOmegaEntry_apply]
          field_simp [hden]
        · intro j _ hjq; simp [hjq.symm]
        · intro hq; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩) hq
    · intro i _ hip; exact Finset.sum_eq_zero fun j _ ↦ by simp [hip.symm]
  rw [← conj_eigenvectorUnitary_cancel hPsi (fattalKupfermanOmega hPsi J)]
  change O * e (fattalKupfermanOmega hPsi J) * Oᵀ = _
  rw [heO]

/-- Skew-symmetry of the Fattal--Kupferman rotation matrix $\mathbf{\Omega}$ under distinct
eigenvalues (`main.tex:352`). -/
theorem fattalKupfermanOmega_isSkewSymm {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm)
    (hdist : Function.Injective (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues)
    (J : Matrix n n ℝ) : (fattalKupfermanOmega hPsi J).IsSkewSymm := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let M : Matrix n n ℝ := Matrix.of (fun i j ↦ if i = j then 0 else fkOmegaEntry hPsi J i j)
  have hM : Mᵀ = -M := by
    ext i j
    simp only [M, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hden : Real.exp (hPsi'.eigenvalues j) - Real.exp (hPsi'.eigenvalues i) ≠ 0 :=
        sub_ne_zero.mpr (Real.exp_injective.ne (hdist.ne (Ne.symm hij)))
      simp only [hij, Ne.symm hij, ↓reduceIte, fkOmegaEntry_apply]
      rw [show Real.exp (hPsi'.eigenvalues i) - Real.exp (hPsi'.eigenvalues j) =
        -(Real.exp (hPsi'.eigenvalues j) - Real.exp (hPsi'.eigenvalues i)) by ring]
      field_simp [hden]
      ring
  rw [fattalKupfermanOmega_eq_conj_tildeM hPsi hdist J, Matrix.isSkewSymm_def, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, hM, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]

end FattalKupferman

/-! ### 5. Dunford / Cauchy-Type Double Integral Representation -/

section DunfordCauchy

private theorem complexMap_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℝ) :
    (∑ i ∈ s, f i).map Complex.ofReal = ∑ i ∈ s, (f i).map Complex.ofReal := by
  ext r c; simp [Matrix.sum_apply]

private theorem complexMap_mul {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext r c; simp [Matrix.mul_apply]

private theorem complexMap_smul {n : Type*} (c : ℝ) (A : Matrix n n ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by
  ext r col; simp

private theorem complexMap_one {n : Type*} [DecidableEq n] :
    (1 : Matrix n n ℝ).map Complex.ofReal = (1 : Matrix n n ℂ) := by
  ext r c; by_cases h : r = c <;> simp [h, Matrix.one_apply]

/-- Matrix resolvent $(z\mathbf{1} - \mathbf{\Psi})^{-1}$ over $\mathbb{C}$. -/
noncomputable def resolventMat {n : Type*} [Fintype n] [DecidableEq n]
    (Psi : Matrix n n ℝ) (z : ℂ) : Matrix n n ℂ :=
  (z • 1 - Psi.map Complex.ofReal)⁻¹

/-- Unapplied definitional unfolding of `resolventMat`. -/
theorem resolventMat_def {n : Type*} [Fintype n] [DecidableEq n] (Psi : Matrix n n ℝ) :
    resolventMat Psi = fun z ↦ (z • 1 - Psi.map Complex.ofReal)⁻¹ := by rfl

/-- Entrywise formula for `resolventMat`. -/
@[simp]
theorem resolventMat_apply {n : Type*} [Fintype n] [DecidableEq n] (Psi : Matrix n n ℝ)
    (z : ℂ) (i j : n) :
    resolventMat Psi z i j = (z • 1 - Psi.map Complex.ofReal)⁻¹ i j := by rfl

/-- Spectral projection expansion of the resolvent $(z\mathbf{1} - \mathbf{\Psi})^{-1}$ off
the spectrum of $\mathbf{\Psi}$. -/
theorem resolventMat_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n]
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) {z : ℂ}
    (hz : ∀ i : n, z ≠ ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i : ℂ)) :
    resolventMat Psi z =
      ∑ i : n, (z - ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i : ℂ))⁻¹ •
        (projOp hPsi i).map Complex.ofReal := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let Q : n → Matrix n n ℂ := fun i ↦ (projOp hPsi i).map Complex.ofReal
  have hsumQ : ∑ i : n, Q i = 1 := by
    simp only [Q, ← complexMap_sum, sum_projOp_eq_one hPsi, complexMap_one]
  have hPsiQ : ∀ i : n, Psi.map Complex.ofReal * Q i = (hPsi'.eigenvalues i : ℂ) • Q i :=
    fun i ↦ by
      simp only [Q, ← complexMap_mul, self_mul_projOp hPsi i, complexMap_smul]
  have hprod : (z • (1 : Matrix n n ℂ) - Psi.map Complex.ofReal) *
      (∑ j : n, (z - (hPsi'.eigenvalues j : ℂ))⁻¹ • Q j) = 1 := by
    rw [Matrix.mul_sum]
    calc
      ∑ j : n, (z • (1 : Matrix n n ℂ) - Psi.map Complex.ofReal) *
            ((z - (hPsi'.eigenvalues j : ℂ))⁻¹ • Q j)
          = ∑ j : n, ((z - (hPsi'.eigenvalues j : ℂ))⁻¹ •
              (z • Q j - (hPsi'.eigenvalues j : ℂ) • Q j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, hPsiQ j]
      _ = ∑ j : n, ((z - (hPsi'.eigenvalues j : ℂ))⁻¹ * (z - (hPsi'.eigenvalues j : ℂ))) •
            Q j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← sub_smul, smul_smul]
      _ = ∑ j : n, Q j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [inv_mul_cancel₀ (sub_ne_zero.mpr (hz j)), one_smul]
      _ = 1 := hsumQ
  rw [resolventMat]
  exact Matrix.inv_eq_right_inv hprod

private theorem sinh_half_ne_zero_of_im_lt_two_pi {w : ℂ} (hw0 : w ≠ 0)
    (hw : |w.im| < 2 * Real.pi) : Complex.sinh (w / 2) ≠ 0 := by
  intro hsh
  rcases Complex.sin_eq_zero_iff.mp (by rw [Complex.sin_mul_I, hsh, zero_mul]) with ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, mul_zero,
    Complex.I_im, mul_one, zero_sub, Complex.intCast_re, Complex.ofReal_re, Complex.intCast_im,
    Complex.ofReal_im, sub_zero] at hre
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [Int.cast_zero, zero_mul] at hk
    have hw2 := (mul_eq_zero.mp hk).resolve_right Complex.I_ne_zero
    exact hw0 ((div_eq_zero_iff.mp hw2).resolve_right two_ne_zero)
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have him_eq : |w.im| = 2 * |(k : ℝ)| * Real.pi := by
      rw [show w.im = -(2 * (k : ℝ) * Real.pi) by linarith, abs_neg, abs_mul, abs_mul,
        abs_of_pos two_pos, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]

private theorem complexF_differentiableAt_of_im_lt_two_pi {w : ℂ}
    (hw : |w.im| < 2 * Real.pi) : DifferentiableAt ℂ complexF w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · have hev : complexF =ᶠ[𝓝 (0 : ℂ)] fun z : ℂ ↦ Bernoulli.bernoulliGenKernel 0 z + z / 2 :=
      eventually_of_mem (Metric.ball_mem_nhds 0 Real.two_pi_pos) fun z hz ↦
        complexF_eq_bernoulliGenKernel_add (by simpa [Metric.mem_ball, dist_zero_right] using hz)
    have hbg :=
      Bernoulli.differentiableAt_bernoulliGenKernel 0 (by rw [norm_zero]; exact Real.two_pi_pos)
    exact (hbg.add (differentiableAt_id.div_const (2 : ℂ))).congr_of_eventuallyEq hev
  · have hz2 : DifferentiableAt ℂ (fun z : ℂ ↦ z / 2) w := differentiableAt_id.div_const (2 : ℂ)
    have hdiff : DifferentiableAt ℂ
        (fun z : ℂ ↦ (z / 2) * (Complex.cosh (z / 2) / Complex.sinh (z / 2))) w :=
      hz2.mul ((Complex.differentiable_cosh.differentiableAt.comp w hz2).div
        (Complex.differentiable_sinh.differentiableAt.comp w hz2)
        (sinh_half_ne_zero_of_im_lt_two_pi hw0 hw))
    refine hdiff.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw0] with z hz
    rw [complexF_apply, Complex.mulCoth_of_ne_zero (div_ne_zero hz two_ne_zero), Complex.coth_def]

private theorem complexF_continuousOn_strip :
    ContinuousOn complexF {w : ℂ | |w.im| < 2 * Real.pi} := fun _ hw ↦
  (complexF_differentiableAt_of_im_lt_two_pi hw).continuousAt.continuousWithinAt

section RectContour
open scoped Interval

private theorem rect_integrable_sub_inv_complexF {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {z₀ w₀ a b : ℂ}
    (ha : ∀ w ∈ [[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]],
      w ≠ a)
    (hb : ∀ w ∈ [[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]],
      |w.im - b.im| < 2 * Real.pi)
    (v : E) :
    RectBoundaryIntegrable z₀ w₀ (fun z ↦ (z - a)⁻¹ • (complexF (z - b) • v)) :=
  .of_continuousOn_boundary <|
    (((continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ sub_ne_zero.mpr (ha z hz)).smul
      ((complexF_continuousOn_strip.comp (continuousOn_id.sub continuousOn_const)
        fun z hz ↦ by simpa [Complex.sub_im] using hb z hz).smul continuousOn_const))

private theorem rect_cauchy_complexF_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {z₀ w₀ a b : ℂ}
    (ha : a ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im)
    (hb : ∀ z ∈ [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]], |z.im - b.im| < 2 * Real.pi)
    (v : E) :
    rectBoundaryIntegral z₀ w₀ (fun z ↦ (z - a)⁻¹ • (complexF (z - b) • v)) =
      (2 * Real.pi * Complex.I) • (complexF (a - b) • v) := by
  let G : ℂ → E := fun z ↦ complexF (z - b) • v
  have hcG : ContinuousOn G ([[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]) :=
    (complexF_continuousOn_strip.comp (continuousOn_id.sub continuousOn_const)
      fun z hz ↦ by simpa [Complex.sub_im] using hb z hz).smul continuousOn_const
  have hdG : ∀ z ∈ Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im, DifferentiableAt ℂ G z :=
    fun z hz ↦ ((complexF_differentiableAt_of_im_lt_two_pi (by
      simpa [Complex.sub_im] using hb z ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hz.1),
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self hz.2)⟩)).comp z
      (differentiableAt_id.sub (differentiableAt_const _))).smul_const _
  exact rectBoundaryIntegral_sub_inv_smul_eq ha hcG hdG

/-- Dunford / Cauchy-type double rectangular contour integral representation of
$f(\mathrm{ad}\mathbf{\Psi}) B$ for arbitrary real symmetric $\mathbf{\Psi}$, integrating over
any axis-aligned rectangle containing the spectrum of $\mathbf{\Psi}$ in its interior with
imaginary height $w_0.\mathrm{im} - z_0.\mathrm{im} < 2\pi$ (so $|(z - z').\mathrm{im}| < 2\pi$
throughout the closed rectangle, avoiding the poles $\pm 2\pi i k$ ($k \ne 0$) of
`complexF`). -/
theorem dunfordCauchy_eq_fOpAd {n : Type*} [Fintype n] [DecidableEq n]
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (B : Matrix n n ℝ) (z₀ w₀ : ℂ)
    (hwidth : w₀.im - z₀.im < 2 * Real.pi)
    (hspec : ∀ i : n,
      ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i : ℂ) ∈
        Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im) :
    ((2 * Real.pi * Complex.I)⁻¹ ^ 2) •
        rectBoundaryIntegral z₀ w₀ (fun z ↦
          rectBoundaryIntegral z₀ w₀ (fun z' ↦
            complexF (z - z') •
              (resolventMat Psi z * B.map Complex.ofReal * resolventMat Psi z'))) =
      (fOpAd Psi hPsi B).map Complex.ofReal := by
  by_cases hn : Nonempty n
  · obtain ⟨i₀⟩ := hn
    let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
    let Q : n → Matrix n n ℂ := fun i ↦ (projOp hPsi i).map Complex.ofReal
    let Bc : Matrix n n ℂ := B.map Complex.ofReal
    have hy_le : z₀.im ≤ w₀.im := ((hspec i₀).2.1.trans (hspec i₀).2.2).le
    let bd : Set ℂ :=
      [[z₀.re, w₀.re]] ×ℂ {z₀.im, w₀.im} ∪ {z₀.re, w₀.re} ×ℂ [[z₀.im, w₀.im]]
    let rect : Set ℂ := [[z₀.re, w₀.re]] ×ℂ [[z₀.im, w₀.im]]
    have hbd_sub : bd ⊆ rect := by
      rintro ζ (⟨hre, h | h⟩ | ⟨h | h, him⟩)
      · exact ⟨hre, (show ζ.im = z₀.im from h) ▸ Set.left_mem_uIcc⟩
      · exact ⟨hre, (Set.mem_singleton_iff.mp h) ▸ Set.right_mem_uIcc⟩
      · exact ⟨(show ζ.re = z₀.re from h) ▸ Set.left_mem_uIcc, him⟩
      · exact ⟨(Set.mem_singleton_iff.mp h) ▸ Set.right_mem_uIcc, him⟩
    have hspec_rect : ∀ i : n, (hPsi'.eigenvalues i : ℂ) ∈ rect := fun i ↦
      ⟨Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self (hspec i).1),
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self (hspec i).2)⟩
    have him_rect : ∀ u ∈ rect, ∀ v ∈ rect, |u.im - v.im| < 2 * Real.pi := by
      intro u hu v hv
      have hu' : u.im ∈ Set.Icc z₀.im w₀.im := Set.uIcc_of_le hy_le ▸ hu.2
      have hv' : v.im ∈ Set.Icc z₀.im w₀.im := Set.uIcc_of_le hy_le ▸ hv.2
      rw [abs_sub_lt_iff]; constructor <;> linarith [hu'.1, hu'.2, hv'.1, hv'.2]
    have hne_bd : ∀ w ∈ bd, ∀ i : n, w ≠ (hPsi'.eigenvalues i : ℂ) := by
      rintro w (⟨_, h | h⟩ | ⟨h | h, _⟩) i rfl
      · exact (hspec i).2.1.ne h.symm
      · exact (hspec i).2.2.ne h
      · exact (hspec i).1.1.ne h.symm
      · exact (hspec i).1.2.ne h
    have htwo : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    have hinner : Set.EqOn
        (fun z ↦ rectBoundaryIntegral z₀ w₀ (fun z' ↦
          complexF (z - z') • (resolventMat Psi z * Bc * resolventMat Psi z')))
        (fun z ↦ (2 * Real.pi * Complex.I) • ∑ i : n, ∑ j : n,
          (z - (hPsi'.eigenvalues i : ℂ))⁻¹ •
            (complexF (z - (hPsi'.eigenvalues j : ℂ)) • (Q i * Bc * Q j))) bd := by
      intro z hz
      dsimp only
      let term : n → n → ℂ → Matrix n n ℂ := fun i j z' ↦
        (z' - (hPsi'.eigenvalues j : ℂ))⁻¹ •
          (complexF (z' - z) • ((z - (hPsi'.eigenvalues i : ℂ))⁻¹ • (Q i * Bc * Q j)))
      have heq_on : Set.EqOn
          (fun z' ↦ complexF (z - z') • (resolventMat Psi z * Bc * resolventMat Psi z'))
          (fun z' ↦ ∑ i : n, ∑ j : n, term i j z') bd := by
        intro z' hz'; dsimp only
        rw [resolventMat_eq_sum_projOp hPsi (hne_bd z hz),
          resolventMat_eq_sum_projOp hPsi (hne_bd z' hz'),
          Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hfeven : complexF (z - z') = complexF (z' - z) := by rw [← complexF_neg, neg_sub]
        simp only [term, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Q, hfeven]
        congr 1; ring
      have hint_j : ∀ i j : n, RectBoundaryIntegrable z₀ w₀ (term i j) := fun i j ↦
        rect_integrable_sub_inv_complexF (fun w hw ↦ hne_bd w hw j)
          (fun w hw ↦ him_rect w (hbd_sub hw) z (hbd_sub hz)) _
      have hsum_out : rectBoundaryIntegral z₀ w₀ (fun z' ↦ ∑ i : n, ∑ j : n, term i j z') =
          ∑ i : n, ∑ j : n, rectBoundaryIntegral z₀ w₀ (term i j) := by
        rw [rectBoundaryIntegral_sum (f := fun i z' ↦ ∑ j : n, term i j z') fun i _ ↦
          RectBoundaryIntegrable.sum fun j _ ↦ hint_j i j]
        exact Finset.sum_congr rfl fun i _ ↦ rectBoundaryIntegral_sum fun j _ ↦ hint_j i j
      rw [rectBoundaryIntegral_congr_of_eqOn heq_on, hsum_out, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hev : complexF ((hPsi'.eigenvalues j : ℂ) - z) =
          complexF (z - (hPsi'.eigenvalues j : ℂ)) := by rw [← complexF_neg, neg_sub]
      rw [rect_cauchy_complexF_eval (hspec j)
        (fun z' hz' ↦ him_rect z' hz' z (hbd_sub hz)) _, hev]
      congr 1; rw [smul_comm]
    let termz : n → n → ℂ → Matrix n n ℂ := fun i j z ↦
      (z - (hPsi'.eigenvalues i : ℂ))⁻¹ •
        (complexF (z - (hPsi'.eigenvalues j : ℂ)) • (Q i * Bc * Q j))
    have hint_z : ∀ i j : n, RectBoundaryIntegrable z₀ w₀ (termz i j) := fun i j ↦
      rect_integrable_sub_inv_complexF (fun w hw ↦ hne_bd w hw i)
        (fun w hw ↦ him_rect w (hbd_sub hw) _ (hspec_rect j)) _
    have hsum_z : rectBoundaryIntegral z₀ w₀ (fun z ↦ ∑ i : n, ∑ j : n, termz i j z) =
        ∑ i : n, ∑ j : n, rectBoundaryIntegral z₀ w₀ (termz i j) := by
      rw [rectBoundaryIntegral_sum (f := fun i z ↦ ∑ j : n, termz i j z) fun i _ ↦
        RectBoundaryIntegrable.sum fun j _ ↦ hint_z i j]
      exact Finset.sum_congr rfl fun i _ ↦ rectBoundaryIntegral_sum fun j _ ↦ hint_z i j
    rw [rectBoundaryIntegral_congr_of_eqOn hinner, rectBoundaryIntegral_smul, hsum_z, smul_smul,
      show ((2 * Real.pi * Complex.I)⁻¹ ^ 2) * (2 * Real.pi * Complex.I) =
        (2 * Real.pi * Complex.I)⁻¹ by rw [sq]; field_simp [htwo],
      Finset.smul_sum, fOpAd_eq_sum_projOp hPsi B, complexMap_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum, complexMap_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rect_cauchy_complexF_eval (hspec i) (fun z hz ↦ him_rect z hz _ (hspec_rect j)) _,
      inv_smul_smul₀ htwo, ← Complex.ofReal_sub, complexF_ofReal,
      complexMap_smul, complexMap_mul, complexMap_mul]
  · have : IsEmpty n := not_nonempty_iff.mp hn
    exact Subsingleton.elim _ _

end RectContour

private theorem abs_eigenvalue_le_l2_opNorm {n : Type*} [Fintype n] [DecidableEq n]
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (i : n) :
    |(Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i| ≤ ‖Psi‖ := by
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  let v := hPsi'.eigenvectorBasis i
  have h1 := Matrix.l2_opNorm_mulVec Psi v
  rw [hPsi'.mulVec_eigenvectorBasis i,
    show (EuclideanSpace.equiv n ℝ).symm (hPsi'.eigenvalues i • v.ofLp) =
      hPsi'.eigenvalues i • v from rfl,
    norm_smul, hPsi'.eigenvectorBasis.orthonormal.norm_eq_one i, Real.norm_eq_abs] at h1
  simpa using h1

/-- Canonical eigenvalue-free rectangular contour representation of
$f(\mathrm{ad}\mathbf{\Psi}) B$ for arbitrary real symmetric $\mathbf{\Psi}$ over the rectangle
with corners $-(‖\mathbf{\Psi}‖ + 1) - i$ and $(‖\mathbf{\Psi}‖ + 1) + i$, requiring no
eigenvalue computation. -/
theorem dunfordCauchy_eq_fOpAd_box {n : Type*} [Fintype n] [DecidableEq n]
    {Psi : Matrix n n ℝ} (hPsi : Psi.IsSymm) (B : Matrix n n ℝ) :
    let z₀ : ℂ := (-(‖Psi‖ + 1) : ℝ) - Complex.I
    let w₀ : ℂ := ((‖Psi‖ + 1) : ℝ) + Complex.I
    ((2 * Real.pi * Complex.I)⁻¹ ^ 2) •
        rectBoundaryIntegral z₀ w₀ (fun z ↦
          rectBoundaryIntegral z₀ w₀ (fun z' ↦
            complexF (z - z') •
              (resolventMat Psi z * B.map Complex.ofReal * resolventMat Psi z'))) =
      (fOpAd Psi hPsi B).map Complex.ofReal := by
  let z₀ : ℂ := (-(‖Psi‖ + 1) : ℝ) - Complex.I
  let w₀ : ℂ := ((‖Psi‖ + 1) : ℝ) + Complex.I
  have hwidth : w₀.im - z₀.im < 2 * Real.pi := by
    simp only [w₀, z₀, Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.I_im]
    linarith [Real.pi_gt_three]
  have hspec : ∀ i : n, ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i : ℂ) ∈
      Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := fun i ↦ by
    rcases abs_le.mp (abs_eigenvalue_le_l2_opNorm hPsi i) with ⟨hlo, hhi⟩
    exact ⟨⟨by simp [z₀]; linarith, by simp [w₀]; linarith⟩,
      ⟨by simp [z₀], by simp [w₀]⟩⟩
  exact dunfordCauchy_eq_fOpAd hPsi B z₀ w₀ hwidth hspec

/-- Non-vacuity witness for `dunfordCauchy_eq_fOpAd` on a $2\times 2$ symmetric matrix whose
spectral diameter $10 > 2\pi$ exceeds the circular contour restriction $2\pi$. -/
theorem dunfordCauchy_large_spectrum_witness :
    let Psi : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 10]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    let z₀ : ℂ := (-1 : ℝ) - Complex.I
    let w₀ : ℂ := (11 : ℝ) + Complex.I
    ∃ hPsi : Psi.IsSymm,
      (∃ i j : Fin 2, 2 * Real.pi <
        |(Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues j|) ∧
      w₀.im - z₀.im < 2 * Real.pi ∧
      (∀ i : Fin 2, ((Matrix.isHermitian_iff_isSymm.mpr hPsi).eigenvalues i : ℂ) ∈
        Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im) ∧
      ((2 * Real.pi * Complex.I)⁻¹ ^ 2) •
          rectBoundaryIntegral z₀ w₀ (fun z ↦
            rectBoundaryIntegral z₀ w₀ (fun z' ↦
              complexF (z - z') •
                (resolventMat Psi z * B.map Complex.ofReal * resolventMat Psi z'))) =
        (fOpAd Psi hPsi B).map Complex.ofReal := by
  let Psi : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 10]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let z₀ : ℂ := (-1 : ℝ) - Complex.I; let w₀ : ℂ := (11 : ℝ) + Complex.I
  have hPsi : Psi.IsSymm := Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  let hPsi' := Matrix.isHermitian_iff_isSymm.mpr hPsi
  have htr : hPsi'.eigenvalues 0 + hPsi'.eigenvalues 1 = 10 := by
    simpa [Fin.sum_univ_two, Matrix.trace, Psi] using hPsi'.trace_eq_sum_eigenvalues.symm
  have hdet : hPsi'.eigenvalues 0 * hPsi'.eigenvalues 1 = 0 := by
    simpa [Fin.prod_univ_two, Matrix.det_fin_two, Psi] using hPsi'.det_eq_prod_eigenvalues.symm
  have heig : (hPsi'.eigenvalues 0 = 0 ∧ hPsi'.eigenvalues 1 = 10) ∨
      (hPsi'.eigenvalues 0 = 10 ∧ hPsi'.eigenvalues 1 = 0) :=
    (mul_eq_zero.mp hdet).elim (fun h0 ↦ Or.inl ⟨h0, by linarith⟩)
      (fun h1 ↦ Or.inr ⟨by linarith, h1⟩)
  have hdiam : ∃ i j : Fin 2, 2 * Real.pi < |hPsi'.eigenvalues i - hPsi'.eigenvalues j| :=
    ⟨0, 1, by
      rcases heig with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> norm_num <;>
        linarith [Real.pi_lt_four]⟩
  have hwidth : w₀.im - z₀.im < 2 * Real.pi := by simp [w₀, z₀]; linarith [Real.pi_gt_three]
  have hspec : ∀ i : Fin 2, (hPsi'.eigenvalues i : ℂ) ∈
      Set.Ioo z₀.re w₀.re ×ℂ Set.Ioo z₀.im w₀.im := fun i ↦ by
    refine ⟨?_, ⟨by simp [z₀], by simp [w₀]⟩⟩
    fin_cases i <;> rcases heig with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [z₀, w₀, h0, h1] <;> norm_num
  exact ⟨hPsi, hdiam, hwidth, hspec, dunfordCauchy_eq_fOpAd hPsi B z₀ w₀ hwidth hspec⟩

end DunfordCauchy

/-! ### 6. Complex Poles and Convergence-Radius Obstructions for `scalarG` -/

section PolesAndConvergence

private theorem tendsto_div_two_nhdsNE (z₀ : ℂ) :
    Tendsto (fun z : ℂ ↦ z / 2) (𝓝[≠] z₀) (𝓝[≠] (z₀ / 2)) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨((continuous_id.div_const (2 : ℂ)).continuousAt (x := z₀)).tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun z hz h ↦
        hz (by have h2 := congrArg (fun w : ℂ ↦ 2 * w) h; ring_nf at h2; exact h2)⟩

/-- Norm blow-up $\|f(z)\| \to +\infty$ as $z \to 2\pi i$ in $\mathbb{C} \setminus \{2\pi i\}$. -/
theorem tendsto_norm_complexF_two_pi_mul_I :
    Tendsto (fun z : ℂ ↦ ‖complexF z‖) (𝓝[≠] (2 * Real.pi * Complex.I)) atTop := by
  have hlim := tendsto_div_two_nhdsNE (2 * Real.pi * Complex.I)
  rw [show (2 * Real.pi * Complex.I) / (2 : ℂ) = Real.pi * Complex.I by ring] at hlim
  simp_rw [complexF_apply]
  exact Complex.tendsto_norm_mulCoth_pi_mul_I.comp hlim

/-- Norm blow-up $\|f(z)\| \to +\infty$ as $z \to -2\pi i$ in
$\mathbb{C} \setminus \{-2\pi i\}$. -/
theorem tendsto_norm_complexF_neg_two_pi_mul_I :
    Tendsto (fun z : ℂ ↦ ‖complexF z‖) (𝓝[≠] (-(2 * Real.pi * Complex.I))) atTop := by
  have hlim := tendsto_div_two_nhdsNE (-(2 * Real.pi * Complex.I))
  rw [show (-(2 * Real.pi * Complex.I)) / (2 : ℂ) = -(Real.pi * Complex.I) by ring] at hlim
  simp_rw [complexF_apply]
  exact Complex.tendsto_norm_mulCoth_neg_pi_mul_I.comp hlim

/-- Pole blow-up $|g(z)| \to +\infty$ as $z \to -\pi^2$ in $\mathbb{R} \setminus \{-\pi^2\}$. -/
theorem tendsto_abs_scalarG_neg_pi_sq :
    Tendsto (fun z : ℝ ↦ |scalarG z|) (𝓝[≠] (-Real.pi ^ 2)) atTop := by
  have hev_neg : ∀ᶠ z : ℝ in 𝓝[≠] (-Real.pi ^ 2), z < 0 :=
    nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (neg_lt_zero.mpr (sq_pos_of_pos Real.pi_pos)))
  have hev_sin_ne : ∀ᶠ z : ℝ in 𝓝[≠] (-Real.pi ^ 2), Real.sin (Real.sqrt (-z)) ≠ 0 := by
    have hcont_u : ContinuousAt (fun z : ℝ ↦ Real.sqrt (-z)) (-Real.pi ^ 2) :=
      (Real.continuous_sqrt.comp continuous_neg).continuousAt
    have hev_Ioo : ∀ᶠ z : ℝ in 𝓝[≠] (-Real.pi ^ 2), Real.sqrt (-z) ∈ Set.Ioo 0 (2 * Real.pi) :=
      nhdsWithin_le_nhds (hcont_u.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        rw [neg_neg, Real.sqrt_sq Real.pi_pos.le]
        exact ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩)))
    filter_upwards [hev_neg, self_mem_nhdsWithin, hev_Ioo] with z hz_neg hz_ne hz_Ioo
    have hu_ne : Real.sqrt (-z) ≠ Real.pi := fun hsq ↦ by
      have hsq2 := congrArg (fun t : ℝ ↦ t ^ 2) hsq
      rw [Real.sq_sqrt (neg_pos.mpr hz_neg).le] at hsq2
      exact hz_ne (show z = -Real.pi ^ 2 by linarith)
    rcases lt_or_gt_of_ne hu_ne with hlt | hgt
    · exact (Real.sin_pos_of_pos_of_lt_pi hz_Ioo.1 hlt).ne'
    · rw [show Real.sin (Real.sqrt (-z)) = -Real.sin (Real.sqrt (-z) - Real.pi) by
        rw [← Real.sin_add_pi (Real.sqrt (-z) - Real.pi), sub_add_cancel], neg_ne_zero]
      exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [hz_Ioo.2])).ne'
  have hsin_tend : Tendsto (fun z : ℝ ↦ |Real.sin (Real.sqrt (-z))|)
      (𝓝[≠] (-Real.pi ^ 2)) (𝓝[>] 0) := by
    have hc : ContinuousAt (fun z : ℝ ↦ |Real.sin (Real.sqrt (-z))|) (-Real.pi ^ 2) :=
      (Real.continuous_sin.comp (Real.continuous_sqrt.comp continuous_neg)).abs.continuousAt
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev_sin_ne.mono fun z hz ↦ abs_pos.mpr hz⟩
    simpa [neg_neg, Real.sqrt_sq Real.pi_pos.le, Real.sin_pi] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  have hnum_lim : Tendsto (fun z : ℝ ↦ |Real.sqrt (-z) * Real.cos (Real.sqrt (-z))|)
      (𝓝[≠] (-Real.pi ^ 2)) (𝓝 Real.pi) := by
    have hc : ContinuousAt (fun z : ℝ ↦ |Real.sqrt (-z) * Real.cos (Real.sqrt (-z))|)
        (-Real.pi ^ 2) :=
      ((Real.continuous_sqrt.comp continuous_neg).mul
        (Real.continuous_cos.comp (Real.continuous_sqrt.comp continuous_neg))).abs.continuousAt
    simpa [neg_neg, Real.sqrt_sq Real.pi_pos.le, Real.cos_pi, abs_of_pos Real.pi_pos] using
      hc.tendsto.mono_left nhdsWithin_le_nhds
  refine (Tendsto.pos_mul_atTop Real.pi_pos hnum_lim
    (tendsto_inv_nhdsGT_zero.comp hsin_tend)).congr' ?_
  filter_upwards [hev_neg] with z hz
  dsimp only [Function.comp_apply]; rw [scalarG_of_neg hz, abs_div, div_eq_mul_inv]

/-- Power-series convergence obstruction for `scalarG`: no real power series converges to
`scalarG` throughout `Set.Ioo (-R) R` when `Real.pi ^ 2 < R`. -/
theorem not_hasSum_scalarG_on_Ioo_of_pi_sq_lt {c : ℕ → ℝ} {R : ℝ} (hR : Real.pi ^ 2 < R) :
    ¬ ∀ z ∈ Set.Ioo (-R) R, HasSum (fun k : ℕ ↦ c k * z ^ k) (scalarG z) := by
  intro h
  have hR_pos : 0 < R := lt_trans (sq_pos_of_pos Real.pi_pos) hR
  let R' : ℝ := 2 * Real.sqrt R
  have hR'_gt : 2 * Real.pi < R' := by
    have hsqrt : Real.pi < Real.sqrt R := by
      simpa [Real.sqrt_sq Real.pi_pos.le] using Real.sqrt_lt_sqrt (sq_nonneg Real.pi) hR
    dsimp only [R']; linarith
  let b : ℕ → ℝ := fun m ↦ if Even m then c (m / 2) / 4 ^ (m / 2) else 0
  refine not_hasSum_scalarF_on_Ioo_of_two_pi_lt (c := b) (R := R') hR'_gt fun x hx ↦ ?_
  have hxsq : x ^ 2 / 4 < R := by
    have hsq := sq_lt_sq' hx.1 hx.2
    have hR'sq : R' ^ 2 = 4 * R := by
      dsimp only [R']; rw [mul_pow, Real.sq_sqrt hR_pos.le]; norm_num
    linarith
  have hG := h (x ^ 2 / 4) ⟨by linarith [sq_nonneg x], hxsq⟩
  rw [scalarG_sq_div_four] at hG
  have heven : HasSum (fun k : ℕ ↦ b (2 * k) * x ^ (2 * k)) (scalarF x) :=
    hG.congr_fun fun k ↦ by
      simp only [b, even_two, Even.mul_right, ↓reduceIte, Nat.mul_div_right k (by decide : 0 < 2)]
      rw [div_pow, pow_mul, div_eq_mul_inv, div_eq_mul_inv]; ring
  have hodd : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k), b m * x ^ m = 0 := fun m hm ↦ by
    have : ¬ Even m := by rintro ⟨k, rfl⟩; exact hm ⟨k, by ring⟩
    simp [b, this]
  exact ((mul_right_injective₀ (two_ne_zero' ℕ)).hasSum_iff hodd).mp heven

end PolesAndConvergence

/-! ### 7. Joint Non-Vacuity Witness -/

section JointNonVacuity

/-- Joint non-vacuity witness: an explicit non-commuting $2\times 2$ symmetric matrix family
$\mathbf{\Psi}(t, x)$ and shear velocity field $u$ on `EuclideanSpace ℝ (Fin 2)` satisfying
$\mathbf{\Psi}\omega - \omega\mathbf{\Psi} \ne 0$, $\mathrm{ad}\,\mathbf{\Psi}\,\epsilon \ne 0$,
and the Oldroyd-B equivalence `conf_iff_logconf_oldroydB`. -/
theorem formulationEquivalence_joint_nonvacuity :
    ∃ (Psi : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (t : ℝ) (x : EuclideanSpace ℝ (Fin 2))
      (DPsit : Matrix (Fin 2) (Fin 2) ℝ)
      (DPsix : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ),
      0 < lam ∧ ∃ hPsi : (Psi t x).IsSymm,
        HasDerivAt (fun s ↦ Psi s x) DPsit t ∧ HasFDerivAt (fun y ↦ Psi t y) DPsix x ∧
        Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
          Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x ≠ 0 ∧
        adOp (Psi t x) (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) ≠ 0 ∧
        0 < freeEnergyPsi 1 lam (Psi t x) ∧
        (deriv (fun s ↦ NormedSpace.exp (Psi s x)) t +
            fderiv ℝ (fun y ↦ NormedSpace.exp (Psi t y)) x (u x) -
            Matrix.deformationMatrix u x * NormedSpace.exp (Psi t x) -
            NormedSpace.exp (Psi t x) * (Matrix.deformationMatrix u x)ᵀ =
          -oldroydBP lam (NormedSpace.exp (Psi t x)) ↔
          deriv (fun s ↦ Psi s x) t + fderiv ℝ (fun y ↦ Psi t y) x (u x) +
            (Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
              Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x) -
            (2 : ℝ) • fOpAd (Psi t x) hPsi
              (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) +
            oldroydBP lam (NormedSpace.exp (Psi t x)) * NormedSpace.exp (-(Psi t x)) = 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
  let Psi : ℝ → EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s y ↦ (s + y 0 + 1) • A
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := TauCeti.PDE.planarShearVelocity id
  let t : ℝ := 0; let x : EuclideanSpace ℝ (Fin 2) := 0
  let proj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hPsi_val : Psi t x = A := by simp [Psi, t, x]
  have hPsi_symm : (Psi t x).IsSymm := by
    rw [hPsi_val]; exact Matrix.IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have ht : HasDerivAt (fun s ↦ Psi s x) A t := by
    simpa [Psi] using (((hasDerivAt_id t).add_const (x 0)).add_const 1).smul_const A
  have hx : HasFDerivAt (fun y ↦ Psi t y) (proj0.smulRight A) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ Psi t y) = fun y ↦ (t + proj0 y + 1) • A from rfl]
    simpa [proj0] using ((proj0.hasFDerivAt.const_add t).add_const 1).smul_const A
  have hu_fderiv : fderiv ℝ u x =
      ((1 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
    simpa [u, deriv_id''] using
      TauCeti.PDE.fderiv_planarShearVelocity (ψ := id) (x := x) differentiableAt_id
  have hJ : Matrix.deformationMatrix u x = !![0, 1; 0, 0] := by
    ext i j
    have hcol := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (Matrix.deformationMatrix_mulVec u x (EuclideanSpace.single j (1 : ℝ)))
    rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct,
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [EuclideanSpace.single, hkj])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), hu_fderiv] at hcol
    simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_eq_same, mul_one] at hcol
    rw [hcol]; fin_cases i <;> fin_cases j <;> simp [ContinuousLinearMap.smulRight_apply]
  have hrot_ne : Psi t x * Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) -
      Matrix.infinitesimalRotation (Matrix.deformationMatrix u x) * Psi t x ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    rw [hPsi_val, hJ] at h00
    simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      Matrix.infinitesimalRotation_apply] at h00
    norm_num at h00
  have had_ne : adOp (Psi t x) (Matrix.infinitesimalStrain (Matrix.deformationMatrix u x)) ≠ 0 :=
    fun h0 ↦ by
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) h0
      rw [hPsi_val, hJ] at h01
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
        Matrix.infinitesimalStrain_apply, adOp_apply] at h01
      norm_num at h01
  have hFE : 0 < freeEnergyPsi 1 1 (Psi t x) :=
    lt_of_le_of_ne (freeEnergyPsi_nonneg zero_le_one zero_lt_one hPsi_symm) fun hzero ↦ by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
        ((freeEnergyPsi_eq_zero_iff zero_lt_one zero_lt_one hPsi_symm).mp hzero.symm)
      rw [hPsi_val] at h00; simp [A] at h00
  exact ⟨Psi, u, t, x, A, proj0.smulRight A, 1, zero_lt_one, hPsi_symm, ht, hx, hrot_ne, had_ne,
    hFE, conf_iff_logconf_oldroydB 1 Psi u t x A (proj0.smulRight A) hPsi_symm ht hx⟩

end JointNonVacuity

end Papers.arxiv_2308_09394
