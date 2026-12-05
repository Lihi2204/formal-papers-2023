module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guannan Chen, Mohammadali Foroozandeh,
   Chris Budd, Pranav Singh, "Quantum simulation of highly-oscillatory many-body Hamiltonians
   for near-term devices", arXiv:2312.08310 (v1), https://arxiv.org/abs/2312.08310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.MagnusExpansion
public import PaperLib.NumericalAnalysis.TimeIntegration.YoshidaSplitting
public import Papers.arxiv_2312_08310.CommutatorElimination
public import Papers.arxiv_2312_08310.SingleSpinEuler
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Normed.Algebra.Basic

/-!
# Trotterized Quantum Circuits and Global Error Bounds (Section 4, Theorem 5)

This module formalizes Section 4 (`sec: splitting and circuit`) of Chen, Foroozandeh, Budd, and
Singh (`arXiv:2312.08310v1`): the fourth-order Yoshida splitting circuit $\Upsilon$ for
$\Omega$-structured exponentials (`eq: yoshida for Omega`), the modified Yoshida circuit
$\widetilde{\Upsilon}$ incorporating the Euler-factored commutator eliminator
(`eq: Trotter type E`), and the global fourth-order propagator error bounds (**Theorem 5**,
`eq: main error bound`, together with its universal explicit-constant form and the isotropic
specialization).

## Main declarations

- `yoshidaOmegaGamma`, `yoshidaOmegaStep`, `yoshidaOmegaStep_eq_yoshidaThreeStep`,
  `yoshidaOmegaStep_mem_unitaryGroup`, `norm_exp_commonStructure_sub_yoshidaOmegaStep_le`:
  the 13-factor fourth-order Yoshida circuit $\Upsilon = e^{\frac{x}{2}\Omega^X} \Gamma
  e^{\frac{x}{2}\Omega^X}$ (`eq: yoshida for Omega`), its unitarity, and its
  $\mathcal{O}(\|\Omega\|^5)$ splitting error bound.
- `eliminatorVec`, `modifiedYoshidaStep`, `modifiedYoshidaCircuit`,
  `modifiedYoshidaStep_eq_modifiedYoshidaCircuit`, `exists_euler_modifiedYoshidaCircuit`,
  `modifiedYoshidaStep_mem_unitaryGroup`: the modified Yoshida step $\widetilde{\Upsilon}$
  (`eq: Trotter type E`) merging the $\pm \widetilde{E}^X$ Euler layers into
  $\frac{x}{2} W^X$ via Lemma 1 (`comm_siteOp_same`, `comm_siteOp_mul`) and Theorem 3
  (`exists_single_spin_euler_factorization`).
- `norm_exp_eliminatedOp_sub_yoshidaOmegaStep_le`,
  `norm_exp_theta2_isotropic_sub_yoshidaOmegaStep_le`: unconditional local Yoshida splitting error
  bounds for general and isotropic Hamiltonians for all $h > 0$.
- `contDiff_schrodingerGen`, `deriv_schrodingerGen`, `deriv_deriv_schrodingerGen`: exact
  time-derivative formulas and operator-norm bounds for $\mathcal{A}(t) = -i\mathcal{H}(t)$.
- `global_error_bound_universal`, `global_error_bound_fixed_hamiltonian`,
  `global_error_bound_isotropic`: **Theorem 5** (`eq: main error bound`) establishing fourth-order
  global propagator accuracy over $[0, T]$ with the repaired lower product index $n = 0$, both
  with an explicit universal constant (accounting for $\rho^5$ and second-derivative control
  $\gamma_2$) and in the fixed-Hamiltonian printed form.

## Source correspondence

- `4_trotterized_circuit.tex` (`arXiv:2312.08310v1`):
  - `\label{eq: yoshida for Omega}`: `yoshidaOmegaGamma`, `yoshidaOmegaStep`.
  - `\label{eq: Trotter type E}`: `modifiedYoshidaStep`, `modifiedYoshidaCircuit`,
    `exists_euler_modifiedYoshidaCircuit`.
  - `\label{eq: main error bound}` (Theorem 5): `global_error_bound_universal`,
    `global_error_bound_fixed_hamiltonian`, `global_error_bound_isotropic`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2312_08310/Errata.lean` for
the repaired lower index $n = 0$ (printed as $n = 1$ in `eq: main error bound`), the universal
scaling exponent $\rho^5$ (printed as $\rho^4$), and the explicit second-derivative dependence
$\gamma_2$ needed for a universal constant across oscillatory controls.
-/

@[expose] public section

namespace Papers.arxiv_2312_08310

open scoped Matrix MatrixGroups Matrix.Norms.L2Operator

/-- File-local real normed algebra structure on $M$-qubit matrices under the $\ell^2$
operator norm. -/
noncomputable local instance instTrotterCircuitL2OpAlgReal {M : ℕ} :
    NormedAlgebra ℝ (QubitMat M) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Fourth-Order Yoshida Circuit for $\Omega$ (`eq: yoshida for Omega`) -/

/-- Interior 11-factor Yoshida block $\Gamma$ for $hA = \Omega^X$, $hB = \Omega^Z$, and
$hC = \Omega^Y$. -/
noncomputable def yoshidaOmegaGamma {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M)
    (h : ℝ) : QubitMat M :=
  let x := NumericalAnalysis.yoshidaX
  let y := NumericalAnalysis.yoshidaY
  let ΩX := axisComponent .X a C h
  let ΩY := axisComponent .Y a C h
  let ΩZ := axisComponent .Z a C h
  NormedSpace.exp ((x / 2 : ℝ) • ΩZ) *
    NormedSpace.exp (x • ΩY) *
    NormedSpace.exp ((x / 2 : ℝ) • ΩZ) *
    NormedSpace.exp (((x + y) / 2 : ℝ) • ΩX) *
    NormedSpace.exp ((y / 2 : ℝ) • ΩZ) *
    NormedSpace.exp (y • ΩY) *
    NormedSpace.exp ((y / 2 : ℝ) • ΩZ) *
    NormedSpace.exp (((x + y) / 2 : ℝ) • ΩX) *
    NormedSpace.exp ((x / 2 : ℝ) • ΩZ) *
    NormedSpace.exp (x • ΩY) *
    NormedSpace.exp ((x / 2 : ℝ) • ΩZ)

/-- Fourth-order Yoshida Trotterization $\Upsilon = e^{\frac{x}{2}\Omega^X} \Gamma
e^{\frac{x}{2}\Omega^X}$ approximating $e^{\Omega(\mathbf{a}, \mathcal{C}, h)}$. -/
noncomputable def yoshidaOmegaStep {M : ℕ} (a : SpinVec M ℝ) (C : InteractionTensor M)
    (h : ℝ) : QubitMat M :=
  let x := NumericalAnalysis.yoshidaX
  let ΩX := axisComponent .X a C h
  NormedSpace.exp ((x / 2 : ℝ) • ΩX) * yoshidaOmegaGamma a C h *
    NormedSpace.exp ((x / 2 : ℝ) • ΩX)

/-- `yoshidaOmegaStep` coincides with `NumericalAnalysis.yoshidaThreeStep` at step size `1`
with generators $(\Omega^X, \Omega^Z, \Omega^Y)$. -/
theorem yoshidaOmegaStep_eq_yoshidaThreeStep {M : ℕ} (a : SpinVec M ℝ)
    (C : InteractionTensor M) (h : ℝ) :
    yoshidaOmegaStep a C h =
      NumericalAnalysis.yoshidaThreeStep (axisComponent .X a C h)
        (axisComponent .Z a C h) (axisComponent .Y a C h) 1 := by
  rw [NumericalAnalysis.yoshidaThreeStep_eq_thirteen_factors]
  simp only [yoshidaOmegaStep, yoshidaOmegaGamma, mul_one, mul_assoc]

/-- `yoshidaOmegaStep` is unitary for strictly pairwise couplings. -/
theorem yoshidaOmegaStep_mem_unitaryGroup {M : ℕ} (a : SpinVec M ℝ) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (h : ℝ) :
    yoshidaOmegaStep a C h ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ := by
  rw [yoshidaOmegaStep_eq_yoshidaThreeStep]
  exact NumericalAnalysis.yoshidaThreeStep_mem_unitary
    (axisComponent_conjTranspose .X a hC h)
    (axisComponent_conjTranspose .Z a hC h)
    (axisComponent_conjTranspose .Y a hC h) 1

/-- Fourth-order Yoshida splitting error bound on $\Omega(\mathbf{a}, \mathcal{C}, h)$:
in the absence of mixed couplings,
$\|e^{\Omega} - \Upsilon\| \le 1300000 \|\Omega\|^5$. -/
theorem norm_exp_commonStructure_sub_yoshidaOmegaStep_le {M : ℕ} (a : SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (hNM : HasNoMixedCouplings C) (h : ℝ) :
    ‖NormedSpace.exp (commonStructure a C h) - yoshidaOmegaStep a C h‖ ≤
      1300000 * ‖commonStructure a C h‖ ^ 5 := by
  have hsum : commonStructure a C h =
      (1 : ℝ) • (axisComponent .X a C h + axisComponent .Z a C h + axisComponent .Y a C h) := by
    rw [one_smul, commonStructure_eq_sum_axisComponent a hNM h, sum_pauliAxis]
    abel
  have hbound := NumericalAnalysis.norm_exp_sub_yoshidaThreeStep_le_of_skew
    (M := ‖commonStructure a C h‖) (norm_nonneg _)
    (axisComponent_conjTranspose .X a hC h)
    (axisComponent_conjTranspose .Z a hC h)
    (axisComponent_conjTranspose .Y a hC h)
    (norm_axisComponent_le_norm_commonStructure a hC .X h)
    (norm_axisComponent_le_norm_commonStructure a hC .Z h)
    (norm_axisComponent_le_norm_commonStructure a hC .Y h) 1
  rw [← hsum, ← yoshidaOmegaStep_eq_yoshidaThreeStep] at hbound
  simpa only [abs_one, mul_one] using hbound

/-! ### 2. Modified Yoshida Circuit $\widetilde{\Upsilon}$ with Euler Factorization
(`eq: Trotter type E`) -/

/-- Rescaled single-spin vector $\frac{2}{h} \mathbf{u}(t_n)$ generating the commutator eliminator
$E(t_n) = -i (\frac{2}{h}\mathbf{u}(t_n))^\top \mathbb{S}$. -/
noncomputable def eliminatorVec {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) : SpinVec M ℝ :=
  fun α k ↦ (2 / h) * uVec e tₙ h α k

/-- `eliminatorOp` expressed as `-i • singleSpinTerm (eliminatorVec e tₙ h)`. -/
theorem eliminatorOp_eq_neg_I_smul_singleSpinTerm {M : ℕ} (e : ℝ → SpinVec M ℝ) (tₙ h : ℝ) :
    eliminatorOp e tₙ h = (-Complex.I) • singleSpinTerm (eliminatorVec e tₙ h) := by
  rw [eliminatorOp_def, ← smul_smul, ← singleSpinTerm_smul]
  rfl

/-- Modified Yoshida single-step operator
$\widetilde{\Upsilon}(t_n) = e^{-E(t_n)} \Upsilon(\tilde{\mathbf{r}}(t_n), \mathcal{C}, h)
e^{E(t_n)}$. -/
noncomputable def modifiedYoshidaStep {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (tₙ h : ℝ) : QubitMat M :=
  NormedSpace.exp (-eliminatorOp e tₙ h) *
    yoshidaOmegaStep (rTildeVec e tₙ h) C h *
    NormedSpace.exp (eliminatorOp e tₙ h)

/-- Explicit circuit form of $\widetilde{\Upsilon}(t_n)$ with Euler angles $\lambda$ for $E(t_n)$,
absorbing $\pm \widetilde{E}^X$ into the outer $\frac{x}{2} W^X$ exponentials. -/
noncomputable def modifiedYoshidaCircuit {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    (tₙ h : ℝ) (lam : SpinVec M ℝ) : QubitMat M :=
  let x := NumericalAnalysis.yoshidaX
  let EX := (-Complex.I) • axisSingleSpinTerm .X (lam .X)
  let EY := (-Complex.I) • axisSingleSpinTerm .Y (lam .Y)
  let EZ := (-Complex.I) • axisSingleSpinTerm .Z (lam .Z)
  let ΩX := axisComponent .X (rTildeVec e tₙ h) C h
  NormedSpace.exp (-EZ) *
    NormedSpace.exp (-EY) *
    NormedSpace.exp (-EX + (x / 2 : ℝ) • ΩX) *
    yoshidaOmegaGamma (rTildeVec e tₙ h) C h *
    NormedSpace.exp ((x / 2 : ℝ) • ΩX + EX) *
    NormedSpace.exp EY *
    NormedSpace.exp EZ

/-- `modifiedYoshidaStep` is unitary for strictly pairwise couplings. -/
theorem modifiedYoshidaStep_mem_unitaryGroup {M : ℕ} (e : ℝ → SpinVec M ℝ)
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (tₙ h : ℝ) :
    modifiedYoshidaStep e C tₙ h ∈ Matrix.unitaryGroup (Fin M → Bool) ℂ :=
  Submonoid.mul_mem _
    (Submonoid.mul_mem _
      (exp_neg_eliminatorOp_mem_unitaryGroup e tₙ h)
      (yoshidaOmegaStep_mem_unitaryGroup (rTildeVec e tₙ h) hC h))
    (exp_eliminatorOp_mem_unitaryGroup e tₙ h)

private lemma commute_axisSingleSpinTerm_axisInteractionOp {M : ℕ} (α : PauliAxis)
    (v : Fin M → ℝ) (C : InteractionTensor M) :
    Commute (axisSingleSpinTerm α v) (axisInteractionOp α C) := by
  change axisSingleSpinTerm α v * axisInteractionOp α C =
    axisInteractionOp α C * axisSingleSpinTerm α v
  have h1 : axisSingleSpinTerm α v = ∑ i : Fin M, (v i : ℂ) • pauliSite M α i := rfl
  have h2 : axisInteractionOp α C =
      ∑ j : Fin M, ∑ k : Fin M, (C α α j k : ℂ) • (pauliSite M α j * pauliSite M α k) := rfl
  rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm (v i : ℂ) (C α α j k : ℂ)]
  congr 1
  rw [← siteOp_pauliMat, ← siteOp_pauliMat, ← siteOp_pauliMat]
  exact sub_eq_zero.mp (comm_siteOp_mul (pauliMat α) i j k)

/-- Any single-axis spin operator commutes with the corresponding axis component
$\Omega^\alpha(\mathbf{a}, \mathcal{C}, h)$. -/
theorem commute_axisSingleSpinTerm_axisComponent {M : ℕ} (α : PauliAxis) (v : Fin M → ℝ)
    (a : SpinVec M ℝ) (C : InteractionTensor M) (h : ℝ) :
    Commute (axisSingleSpinTerm α v) (axisComponent α a C h) := by
  have hdef : axisComponent α a C h =
      (-Complex.I) • axisSingleSpinTerm α (a α) +
        (-Complex.I * ((h / 2 : ℝ) : ℂ)) • axisInteractionOp α C := rfl
  rw [hdef]
  have hc1 : Commute (axisSingleSpinTerm α v) (axisSingleSpinTerm α (a α)) :=
    sub_eq_zero.mp (comm_axisSingleSpinTerm_self α v (a α))
  have hc2 := commute_axisSingleSpinTerm_axisInteractionOp α v C
  exact (hc1.smul_right (-Complex.I)).add_right (hc2.smul_right (-Complex.I * ((h / 2 : ℝ) : ℂ)))

/-- Merging identity: given any single-spin Euler factorization $\lambda$ of $E(t_n)$,
`modifiedYoshidaStep` equals `modifiedYoshidaCircuit`, absorbing $\pm \widetilde{E}^X$ into the
outer $\frac{x}{2} W^X$ exponentials. -/
theorem modifiedYoshidaStep_eq_modifiedYoshidaCircuit {M : ℕ} (e : ℝ → SpinVec M ℝ)
    (C : InteractionTensor M) (tₙ h : ℝ) (lam : SpinVec M ℝ)
    (hfac : NormedSpace.exp (eliminatorOp e tₙ h) =
      NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .X (lam .X)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Y (lam .Y)) *
        NormedSpace.exp ((-Complex.I) • axisSingleSpinTerm .Z (lam .Z))) :
    modifiedYoshidaStep e C tₙ h = modifiedYoshidaCircuit e C tₙ h lam := by
  let _ : NormedAlgebra ℚ (QubitMat M) := TauCeti.normedAlgebraRatOfReal
  set EX := (-Complex.I) • axisSingleSpinTerm .X (lam .X)
  set EY := (-Complex.I) • axisSingleSpinTerm .Y (lam .Y)
  set EZ := (-Complex.I) • axisSingleSpinTerm .Z (lam .Z)
  set ΩX := axisComponent .X (rTildeVec e tₙ h) C h
  set sX := (NumericalAnalysis.yoshidaX / 2 : ℝ) • ΩX
  have hneg : NormedSpace.exp (-eliminatorOp e tₙ h) =
      NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) * NormedSpace.exp (-EX) := by
    rw [eliminatorOp_eq_neg_I_smul_singleSpinTerm] at hfac ⊢
    exact exp_neg_singleSpinTerm_euler (eliminatorVec e tₙ h) lam hfac
  have hcomm : Commute EX sX :=
    ((commute_axisSingleSpinTerm_axisComponent .X (lam .X) (rTildeVec e tₙ h) C h).smul_left
      (-Complex.I)).smul_right (NumericalAnalysis.yoshidaX / 2 : ℝ)
  have hL : NormedSpace.exp (-EX) * NormedSpace.exp sX = NormedSpace.exp (-EX + sX) :=
    (NormedSpace.exp_add_of_commute hcomm.neg_left).symm
  have hR : NormedSpace.exp sX * NormedSpace.exp EX = NormedSpace.exp (sX + EX) :=
    (NormedSpace.exp_add_of_commute hcomm.symm).symm
  simp only [modifiedYoshidaStep, modifiedYoshidaCircuit, yoshidaOmegaStep, hneg, hfac]
  calc
    (NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) * NormedSpace.exp (-EX)) *
        (NormedSpace.exp sX * yoshidaOmegaGamma (rTildeVec e tₙ h) C h * NormedSpace.exp sX) *
        (NormedSpace.exp EX * NormedSpace.exp EY * NormedSpace.exp EZ)
        = NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) *
            (NormedSpace.exp (-EX) * NormedSpace.exp sX) *
            yoshidaOmegaGamma (rTildeVec e tₙ h) C h *
            (NormedSpace.exp sX * NormedSpace.exp EX) *
            NormedSpace.exp EY * NormedSpace.exp EZ := by
          simp only [mul_assoc]
    _ = NormedSpace.exp (-EZ) * NormedSpace.exp (-EY) *
            NormedSpace.exp (-EX + sX) *
            yoshidaOmegaGamma (rTildeVec e tₙ h) C h *
            NormedSpace.exp (sX + EX) *
            NormedSpace.exp EY * NormedSpace.exp EZ := by
          rw [hL, hR]

/-- For every time step, there exist Euler angles $\lambda$ realizing `modifiedYoshidaStep` as the
merged `modifiedYoshidaCircuit` with $\pm \widetilde{E}^X$ absorbed into the outer $X$-blocks. -/
theorem exists_euler_modifiedYoshidaCircuit {M : ℕ} (e : ℝ → SpinVec M ℝ)
    (C : InteractionTensor M) (tₙ h : ℝ) :
    ∃ lam : SpinVec M ℝ, modifiedYoshidaStep e C tₙ h = modifiedYoshidaCircuit e C tₙ h lam := by
  obtain ⟨lam, hfac⟩ := exists_single_spin_euler_factorization (eliminatorVec e tₙ h)
  rw [← eliminatorOp_eq_neg_I_smul_singleSpinTerm] at hfac
  exact ⟨lam, modifiedYoshidaStep_eq_modifiedYoshidaCircuit e C tₙ h lam hfac⟩

/-! ### 3. Regularity and Time Derivatives of $\mathcal{A}(t) = -i\mathcal{H}(t)$ -/

private lemma complex_ofReal_smul_eq_real_smul {M : ℕ} (r : ℝ) (A : QubitMat M) :
    (r : ℂ) • A = r • A := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]

private lemma singleSpinTerm_eq_real_smul {M : ℕ} (v : SpinVec M ℝ) :
    singleSpinTerm v = ∑ α : PauliAxis, ∑ k : Fin M, (v α k) • pauliSite M α k := by
  change (∑ α : PauliAxis, ∑ k : Fin M, (v α k : ℂ) • pauliSite M α k) = _
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun k _ ↦
    complex_ofReal_smul_eq_real_smul _ _

private lemma contDiff_singleSpinTerm {M : ℕ} {n : WithTop ℕ∞} {f : ℝ → SpinVec M ℝ}
    (hf : ∀ α k, ContDiff ℝ n (fun t ↦ f t α k)) :
    ContDiff ℝ n (fun t ↦ singleSpinTerm (f t)) := by
  have heq : (fun t ↦ singleSpinTerm (f t)) =
      fun t ↦ ∑ α : PauliAxis, ∑ k : Fin M, (f t α k) • pauliSite M α k :=
    funext fun t ↦ singleSpinTerm_eq_real_smul (f t)
  rw [heq]
  exact ContDiff.sum fun α _ ↦ ContDiff.sum fun k _ ↦ (hf α k).smul contDiff_const

private lemma hasDerivAt_singleSpinTerm {M : ℕ} {f : ℝ → SpinVec M ℝ} {f' : SpinVec M ℝ} {t₀ : ℝ}
    (hf : ∀ α k, HasDerivAt (fun t ↦ f t α k) (f' α k) t₀) :
    HasDerivAt (fun t ↦ singleSpinTerm (f t)) (singleSpinTerm f') t₀ := by
  have heq : (fun t ↦ singleSpinTerm (f t)) =
      fun t ↦ ∑ α : PauliAxis, ∑ k : Fin M, (f t α k) • pauliSite M α k :=
    funext fun t ↦ singleSpinTerm_eq_real_smul (f t)
  rw [heq, singleSpinTerm_eq_real_smul f']
  exact HasDerivAt.fun_sum fun α _ ↦ HasDerivAt.fun_sum fun k _ ↦
    (hf α k).smul_const (pauliSite M α k)

private noncomputable def negISmulCLM (M : ℕ) : QubitMat M →L[ℝ] QubitMat M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (-Complex.I) • A
      map_add' := fun A B ↦ smul_add (-Complex.I) A B
      map_smul' := fun r A ↦ by
        simp only [RingHom.id_apply, ← complex_ofReal_smul_eq_real_smul, smul_comm (-Complex.I)] }

/-- If every control component $e^\alpha_k$ is $C^n$, then the Schrödinger generator
$\mathcal{A}(t) = -i \mathcal{H}(t)$ is $C^n$. -/
theorem contDiff_schrodingerGen {M : ℕ} {n : WithTop ℕ∞} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, ContDiff ℝ n (fun t ↦ e t α k)) (C : InteractionTensor M) :
    ContDiff ℝ n (schrodingerGen e C) := by
  have heq : schrodingerGen e C =
      fun t ↦ negISmulCLM M (singleSpinTerm (e t) + interactionHam C) := rfl
  rw [heq]
  exact (negISmulCLM M).contDiff.comp ((contDiff_singleSpinTerm he).add contDiff_const)

/-- Exact first time derivative of $\mathcal{A}(t) = -i\mathcal{H}(t)$:
$\mathcal{A}'(t) = -i (\mathbf{e}'(t))^\top \boldsymbol{\sigma}$. -/
theorem deriv_schrodingerGen {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Differentiable ℝ (fun t ↦ e t α k)) (C : InteractionTensor M) (t : ℝ) :
    deriv (schrodingerGen e C) t =
      (-Complex.I) • singleSpinTerm (fun α k ↦ deriv (fun s ↦ e s α k) t) := by
  have hd : HasDerivAt (fun s ↦ singleSpinTerm (e s) + interactionHam C)
      (singleSpinTerm (fun α k ↦ deriv (fun s ↦ e s α k) t)) t := by
    simpa only [add_zero] using
      (hasDerivAt_singleSpinTerm fun α k ↦ (he α k t).hasDerivAt).add_const (interactionHam C)
  have hcomp : HasDerivAt (schrodingerGen e C)
      (negISmulCLM M (singleSpinTerm (fun α k ↦ deriv (fun s ↦ e s α k) t))) t :=
    (negISmulCLM M).hasFDerivAt.comp_hasDerivAt t hd
  exact hcomp.deriv

/-- Exact second time derivative of $\mathcal{A}(t) = -i\mathcal{H}(t)$:
$\mathcal{A}''(t) = -i (\mathbf{e}''(t))^\top \boldsymbol{\sigma}$. -/
theorem deriv_deriv_schrodingerGen {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, ContDiff ℝ 2 (fun t ↦ e t α k)) (C : InteractionTensor M) (t : ℝ) :
    deriv (deriv (schrodingerGen e C)) t =
      (-Complex.I) • singleSpinTerm (fun α k ↦ deriv (deriv (fun s ↦ e s α k)) t) := by
  have he1 : ∀ α k, Differentiable ℝ (fun s ↦ e s α k) :=
    fun α k ↦ (he α k).differentiable (by decide)
  have he2 : ∀ α k, Differentiable ℝ (deriv (fun s ↦ e s α k)) := fun α k ↦ by
    have hc1 : ContDiff ℝ 1 (deriv (fun s ↦ e s α k)) :=
      (contDiff_succ_iff_deriv (n := 1).mp (he α k)).2.2
    exact hc1.differentiable (by decide)
  have hfun : deriv (schrodingerGen e C) =
      fun s ↦ negISmulCLM M (singleSpinTerm (fun α k ↦ deriv (fun τ ↦ e τ α k) s)) :=
    funext (deriv_schrodingerGen he1 C)
  rw [hfun]
  have hd : HasDerivAt (fun s ↦ singleSpinTerm (fun α k ↦ deriv (fun τ ↦ e τ α k) s))
      (singleSpinTerm (fun α k ↦ deriv (deriv (fun τ ↦ e τ α k)) t)) t :=
    hasDerivAt_singleSpinTerm fun α k ↦ (he2 α k t).hasDerivAt
  exact ((negISmulCLM M).hasFDerivAt.comp_hasDerivAt t hd).deriv

/-! ### 4. Unconditional Local Splitting Error Bounds on $W(t_n)$ and Isotropic $\Theta_2(t_n)$ -/

private lemma isStrictlyPairwise_of_isIsotropic {M : ℕ} {C : InteractionTensor M}
    {C₀ : Matrix (Fin M) (Fin M) ℝ} (hiso : IsIsotropicCoupling C C₀) :
    IsStrictlyPairwise C := fun α β j ↦ by
  rw [hiso.2.2 α β]
  split_ifs
  · exact hiso.2.1 j
  · rfl

private lemma hasNoMixedCouplings_of_isIsotropic {M : ℕ} {C : InteractionTensor M}
    {C₀ : Matrix (Fin M) (Fin M) ℝ} (hiso : IsIsotropicCoupling C C₀) :
    HasNoMixedCouplings C := fun α β hne ↦ by
  simp [hiso.2.2 α β, hne]

/-- Unconditional local Yoshida splitting error on the eliminated generator $W(t_n)$:
for all $h > 0$,
$\|e^{W(t_n)} - \Upsilon(\tilde{\mathbf{r}}(t_n), \mathcal{C}, h)\| \le 75000000 (\rho_n h)^5$. -/
theorem norm_exp_eliminatedOp_sub_yoshidaOmegaStep_le {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, Continuous (fun t ↦ e t α k)) {C : InteractionTensor M}
    (hC : IsStrictlyPairwise C) (hNM : HasNoMixedCouplings C)
    {tₙ h ρₙ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖NormedSpace.exp (eliminatedOp e C tₙ h) -
        yoshidaOmegaStep (rTildeVec e tₙ h) C h‖ ≤
      75000000 * (ρₙ * h) ^ 5 := by
  by_cases hρh : ρₙ * h ≤ 1
  · have hW := norm_eliminatedOp_le_of_mul_le_one he C hh hρ hρh hnorm
    have hsplit := norm_exp_commonStructure_sub_yoshidaOmegaStep_le (rTildeVec e tₙ h) hC hNM h
    rw [← eliminatedOp_def] at hsplit
    have hpow : ‖eliminatedOp e C tₙ h‖ ^ 5 ≤ ((9 / 4 : ℝ) * (ρₙ * h)) ^ 5 :=
      pow_le_pow_left₀ (norm_nonneg _) hW 5
    have hconst : (1300000 : ℝ) * ((9 / 4 : ℝ) * (ρₙ * h)) ^ 5 ≤ 75000000 * (ρₙ * h) ^ 5 := by
      have hpos : 0 ≤ (ρₙ * h) ^ 5 := by positivity
      rw [mul_pow]
      nlinarith
    exact hsplit.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hconst)
  · push Not at hρh
    have h1 := NumericalAnalysis.norm_mem_unitary_le_one
      (exp_eliminatedOp_mem_unitaryGroup e hC tₙ h)
    have h2 := NumericalAnalysis.norm_mem_unitary_le_one
      (yoshidaOmegaStep_mem_unitaryGroup (rTildeVec e tₙ h) hC h)
    have hpow : (1 : ℝ) ≤ (ρₙ * h) ^ 5 := one_le_pow₀ hρh.le
    calc
      ‖NormedSpace.exp (eliminatedOp e C tₙ h) - yoshidaOmegaStep (rTildeVec e tₙ h) C h‖
          ≤ ‖NormedSpace.exp (eliminatedOp e C tₙ h)‖ +
              ‖yoshidaOmegaStep (rTildeVec e tₙ h) C h‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ ≤ 75000000 * (ρₙ * h) ^ 5 := by nlinarith

private lemma norm_theta2_le {M : ℕ} (e : ℝ → SpinVec M ℝ) (C : InteractionTensor M)
    {tₙ h ρₙ : ℝ} (hh : 0 ≤ h)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam e C t‖ ≤ ρₙ) :
    ‖theta2 e C tₙ h‖ ≤ ρₙ * h + (1 / 2 : ℝ) * (ρₙ * h) ^ 2 := by
  have hA : ∀ s ∈ Set.Icc tₙ (tₙ + h), ‖schrodingerGen e C s‖ ≤ ρₙ := fun s hs ↦ by
    change ‖(-Complex.I) • fullHam e C s‖ ≤ ρₙ
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hnorm s hs
  rw [theta2_def, NumericalAnalysis.magnusOrder4_def]
  have h1 := NumericalAnalysis.norm_magnusTerm1_le hh hA
  have h2 := NumericalAnalysis.norm_magnusTerm2_le hh hA
  have htri := norm_add_le (NumericalAnalysis.magnusTerm1 (schrodingerGen e C) tₙ h)
    (NumericalAnalysis.magnusTerm2 (schrodingerGen e C) tₙ h)
  nlinarith [mul_pow ρₙ h 2]

/-- Unconditional local Yoshida splitting error on the isotropic fourth-order Magnus generator
$\Theta_2(t_n)$: for all $h > 0$,
$\|e^{\Theta_2(t_n)} - \Upsilon(\mathbf{r}_{\mathrm{iso}}(t_n), \mathcal{C}, h)\| \le
10000000 (\rho_n h)^5$. -/
theorem norm_exp_theta2_isotropic_sub_yoshidaOmegaStep_le {M : ℕ} {px py : ℝ → ℝ}
    (hpx : Continuous px) (hpy : Continuous py) (Ω : Fin M → ℝ)
    {C : InteractionTensor M} {C₀ : Matrix (Fin M) (Fin M) ℝ}
    (hiso : IsIsotropicCoupling C C₀)
    {tₙ h ρₙ : ℝ} (hh : 0 < h) (hρ : 0 ≤ ρₙ)
    (hnorm : ∀ t ∈ Set.Icc tₙ (tₙ + h), ‖fullHam (identicalControls px py Ω) C t‖ ≤ ρₙ) :
    ‖NormedSpace.exp (theta2 (identicalControls px py Ω) C tₙ h) -
        yoshidaOmegaStep (rVecIsotropic px py Ω tₙ h) C h‖ ≤
      10000000 * (ρₙ * h) ^ 5 := by
  have hC : IsStrictlyPairwise C := isStrictlyPairwise_of_isIsotropic hiso
  have hNM : HasNoMixedCouplings C := hasNoMixedCouplings_of_isIsotropic hiso
  rw [theta2_isotropic_eq hpx hpy Ω hiso tₙ h]
  by_cases hρh : ρₙ * h ≤ 1
  · have hT2_norm : ‖commonStructure (rVecIsotropic px py Ω tₙ h) C h‖ ≤
        (3 / 2 : ℝ) * (ρₙ * h) := by
      rw [← theta2_isotropic_eq hpx hpy Ω hiso tₙ h]
      have hle := norm_theta2_le (identicalControls px py Ω) C hh.le hnorm
      have hsq : (ρₙ * h) ^ 2 ≤ ρₙ * h := by nlinarith [mul_nonneg hρ hh.le]
      linarith
    have hsplit := norm_exp_commonStructure_sub_yoshidaOmegaStep_le
      (rVecIsotropic px py Ω tₙ h) hC hNM h
    have hpow : ‖commonStructure (rVecIsotropic px py Ω tₙ h) C h‖ ^ 5 ≤
        ((3 / 2 : ℝ) * (ρₙ * h)) ^ 5 :=
      pow_le_pow_left₀ (norm_nonneg _) hT2_norm 5
    have hconst : (1300000 : ℝ) * ((3 / 2 : ℝ) * (ρₙ * h)) ^ 5 ≤ 10000000 * (ρₙ * h) ^ 5 := by
      have hpos : 0 ≤ (ρₙ * h) ^ 5 := by positivity
      rw [mul_pow]
      nlinarith
    exact hsplit.trans ((mul_le_mul_of_nonneg_left hpow (by norm_num)).trans hconst)
  · push Not at hρh
    have h1 := NumericalAnalysis.norm_mem_unitary_le_one
      (NumericalAnalysis.exp_mem_unitary_of_skew
        (commonStructure_conjTranspose (rVecIsotropic px py Ω tₙ h) hC h))
    have h2 := NumericalAnalysis.norm_mem_unitary_le_one
      (yoshidaOmegaStep_mem_unitaryGroup (rVecIsotropic px py Ω tₙ h) hC h)
    have hpow : (1 : ℝ) ≤ (ρₙ * h) ^ 5 := one_le_pow₀ hρh.le
    calc
      ‖NormedSpace.exp (commonStructure (rVecIsotropic px py Ω tₙ h) C h) -
          yoshidaOmegaStep (rVecIsotropic px py Ω tₙ h) C h‖
          ≤ ‖NormedSpace.exp (commonStructure (rVecIsotropic px py Ω tₙ h) C h)‖ +
              ‖yoshidaOmegaStep (rVecIsotropic px py Ω tₙ h) C h‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add h1 h2
      _ ≤ 10000000 * (ρₙ * h) ^ 5 := by nlinarith

/-! ### 5. Global Fourth-Order Propagator Error Bounds (Theorem 5) -/

private lemma uniform_step_subset_zero {T : ℝ} {N k : ℕ} (hT : 0 ≤ T) (hN : 0 < N) (hk : k < N) :
    Set.Icc ((k : ℝ) * (T / N)) ((k : ℝ) * (T / N) + T / N) ⊆ Set.Icc 0 T := by
  intro s hs
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 ≤ T / (N : ℝ) := div_nonneg hT hNpos.le
  have hk1 : ((k : ℝ) + 1) * (T / N) ≤ (N : ℝ) * (T / N) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hk : k + 1 ≤ N)) hh
  exact ⟨by linarith [hs.1, mul_nonneg (Nat.cast_nonneg k) hh],
    by linarith [hs.2, hk1, mul_div_cancel₀ T hNpos.ne']⟩

/-- Universal explicit-constant global fourth-order error bound: for strictly pairwise couplings
with no mixed couplings, $C^2$ controls on $\mathbb{R}$ satisfying $\|\mathcal{H}(t)\| \le \rho$,
$\|\mathbf{e}'(t)\|_\infty \le \gamma$, and $\|\mathbf{e}''(t)\|_\infty \le \gamma_2$ on $[0, T]$,
and any $T > 0$ and $N > 0$ ($h = T / N$), the left-ordered product of $N$ modified Yoshida steps
$\widetilde{\Upsilon}(n h)$ ($n = 0, \dots, N - 1$) satisfies
$$\|U(T, 0) - \prod_{n=0}^{N-1} \widetilde{\Upsilon}(n h)\| \le
75000100 \cdot T (\rho^5 + M \gamma \rho^3 + M^2 \gamma^2 \rho + M \gamma_2 \rho^2) h^4.$$ -/
theorem global_error_bound_universal {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, ContDiff ℝ 2 (fun t ↦ e t α k))
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (hNM : HasNoMixedCouplings C)
    {T ρ γ γ₂ : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂)
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖fullHam e C t‖ ≤ ρ)
    (hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γ)
    (hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α k, |deriv (deriv (fun s ↦ e s α k)) t| ≤ γ₂) :
    let h := T / (N : ℝ)
    ‖TauCeti.linearPropagator (schrodingerGen e C) T 0 -
        TauCeti.leftOrderedProd N (fun n ↦ modifiedYoshidaStep e C ((n : ℝ) * h) h)‖ ≤
      75000100 * T *
        (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ + (M : ℝ) * γ₂ * ρ ^ 2) *
        h ^ 4 := by
  dsimp only
  set h : ℝ := T / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos hT hNpos
  have he_diff : ∀ α k, Differentiable ℝ (fun t ↦ e t α k) :=
    fun α k ↦ (he α k).differentiable (by decide)
  have he_cont : ∀ α k, Continuous (fun t ↦ e t α k) :=
    fun α k ↦ (he_diff α k).continuous
  have hA_c2 : ContDiff ℝ 2 (schrodingerGen e C) := contDiff_schrodingerGen he C
  have hA_skew : ∀ t, star (schrodingerGen e C t) = -schrodingerGen e C t :=
    fun t ↦ schrodingerGen_conjTranspose e hC t
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hgrid : TauCeti.linearPropagator (schrodingerGen e C) T 0 =
      TauCeti.leftOrderedProd N
        (fun k ↦ TauCeti.linearPropagator (schrodingerGen e C) (τ (k + 1)) (τ k)) := by
    have h0 : τ 0 = 0 := by simp [τ]
    have hN' : τ N = T := by simp [τ, h, mul_div_cancel₀ _ hNpos.ne']
    simpa only [h0, hN'] using
      TauCeti.linearPropagator_grid_eq_leftOrderedProd hA_c2.continuous τ N
  rw [hgrid]
  refine (NumericalAnalysis.norm_leftOrderedProd_sub_leftOrderedProd_le_of_mem_unitary
    (fun k _ ↦ TauCeti.linearPropagator_mem_unitary hA_c2.continuous hA_skew (τ (k + 1)) (τ k))
    (fun k _ ↦ modifiedYoshidaStep_mem_unitaryGroup e hC (τ k) h)).trans ?_
  set E : ℝ := 75000100 *
    (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ + (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5
  have hstep : ∀ k ∈ Finset.range N,
      ‖TauCeti.linearPropagator (schrodingerGen e C) (τ (k + 1)) (τ k) -
          modifiedYoshidaStep e C (τ k) h‖ ≤ E := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hsub := uniform_step_subset_zero hT.le hN hklt
    have hτ1 : τ (k + 1) = τ k + h := by simp only [τ, Nat.cast_add, Nat.cast_one]; ring
    rw [hτ1]
    have hnorm_k : ∀ t ∈ Set.Icc (τ k) (τ k + h), ‖fullHam e C t‖ ≤ ρ :=
      fun t ht ↦ hnorm t (hsub ht)
    have hderiv1_k : ∀ t ∈ Set.Icc (τ k) (τ k + h), ∀ α j,
        |deriv (fun s ↦ e s α j) t| ≤ γ :=
      fun t ht α j ↦ hderiv1 t (hsub ht) α j
    have hderiv2_k : ∀ t ∈ Set.Icc (τ k) (τ k + h), ∀ α j,
        |deriv (deriv (fun s ↦ e s α j)) t| ≤ γ₂ :=
      fun t ht α j ↦ hderiv2 t (hsub ht) α j
    have hA_norm_k : ∀ s ∈ Set.Icc (τ k) (τ k + h), ‖schrodingerGen e C s‖ ≤ ρ := fun s hs ↦ by
      have hA : schrodingerGen e C s = (-Complex.I) • fullHam e C s := rfl
      rw [hA, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hnorm_k s hs
    have hA_d1_k : ∀ s ∈ Set.Icc (τ k) (τ k + h),
        ‖deriv (schrodingerGen e C) s‖ ≤ 3 * (M : ℝ) * γ := fun s hs ↦ by
      rw [deriv_schrodingerGen he_diff C s, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_singleSpinTerm_le _).trans
        (mul_le_mul_of_nonneg_left ((spinVecInftyNorm_le_iff hγ).mpr (hderiv1_k s hs))
          (by positivity))
    have hA_d2_k : ∀ s ∈ Set.Icc (τ k) (τ k + h),
        ‖deriv (deriv (schrodingerGen e C)) s‖ ≤ 3 * (M : ℝ) * γ₂ := fun s hs ↦ by
      rw [deriv_deriv_schrodingerGen he C s, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact (norm_singleSpinTerm_le _).trans
        (mul_le_mul_of_nonneg_left ((spinVecInftyNorm_le_iff hγ₂).mpr (hderiv2_k s hs))
          (by positivity))
    have hmag := NumericalAnalysis.norm_linearPropagator_sub_exp_magnusOrder4_le_of_contDiff
      hA_c2 hA_skew hh.le hρ (by positivity : 0 ≤ 3 * (M : ℝ) * γ)
      (by positivity : 0 ≤ 3 * (M : ℝ) * γ₂) hA_norm_k hA_d1_k hA_d2_k
    rw [← theta2_def] at hmag
    have helim := commutator_elimination_error_bound he_diff hC hh hρ hγ hnorm_k hderiv1_k
    have hsplit : ‖NormedSpace.exp (-eliminatorOp e (τ k) h) *
          NormedSpace.exp (eliminatedOp e C (τ k) h) *
          NormedSpace.exp (eliminatorOp e (τ k) h) -
          modifiedYoshidaStep e C (τ k) h‖ ≤ 75000000 * (ρ * h) ^ 5 := by
      have hfac : NormedSpace.exp (-eliminatorOp e (τ k) h) *
            NormedSpace.exp (eliminatedOp e C (τ k) h) *
            NormedSpace.exp (eliminatorOp e (τ k) h) -
            modifiedYoshidaStep e C (τ k) h =
          NormedSpace.exp (-eliminatorOp e (τ k) h) *
            (NormedSpace.exp (eliminatedOp e C (τ k) h) -
              yoshidaOmegaStep (rTildeVec e (τ k) h) C h) *
            NormedSpace.exp (eliminatorOp e (τ k) h) := by
        simp only [modifiedYoshidaStep]; noncomm_ring
      rw [hfac,
        CStarRing.norm_mul_mem_unitary _ (exp_eliminatorOp_mem_unitaryGroup e (τ k) h),
        CStarRing.norm_mem_unitary_mul _ (exp_neg_eliminatorOp_mem_unitaryGroup e (τ k) h)]
      exact norm_exp_eliminatedOp_sub_yoshidaOmegaStep_le he_cont hC hNM hh hρ hnorm_k
    set U1 := TauCeti.linearPropagator (schrodingerGen e C) (τ k + h) (τ k)
    set U2 := NormedSpace.exp (theta2 e C (τ k) h)
    set U3 := NormedSpace.exp (-eliminatorOp e (τ k) h) *
        NormedSpace.exp (eliminatedOp e C (τ k) h) * NormedSpace.exp (eliminatorOp e (τ k) h)
    set U4 := modifiedYoshidaStep e C (τ k) h
    have htri : ‖U1 - U4‖ ≤ ‖U1 - U2‖ + ‖U3 - U2‖ + ‖U3 - U4‖ := by
      have h12 : ‖U1 - U4‖ ≤ ‖U1 - U2‖ + ‖U2 - U4‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (U1 - U2) (U2 - U4)
      have h24 : ‖U2 - U4‖ ≤ ‖U2 - U3‖ + ‖U3 - U4‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (U2 - U3) (U3 - U4)
      rw [norm_sub_rev U2 U3] at h24
      linarith
    have hpos_r5 : 0 ≤ ρ ^ 5 * h ^ 5 := by positivity
    have hpos_mgr3 : 0 ≤ (M : ℝ) * γ * ρ ^ 3 * h ^ 5 := by positivity
    have hpos_m2g2r : 0 ≤ (M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5 := by positivity
    have hpos_mg2r2 : 0 ≤ (M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by positivity
    have hsum_alg :
        8 * (ρ ^ 5 + 3 * (M : ℝ) * γ * ρ ^ 3 + (3 * (M : ℝ) * γ) ^ 2 * ρ +
            3 * (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 +
          ((M : ℝ) ^ 2 * γ ^ 2 * ρ + 2 * (M : ℝ) * γ * ρ ^ 3) * h ^ 5 +
          75000000 * (ρ * h) ^ 5 ≤ E := by
      dsimp only [E]
      have hl :
          8 * (ρ ^ 5 + 3 * (M : ℝ) * γ * ρ ^ 3 + (3 * (M : ℝ) * γ) ^ 2 * ρ +
              3 * (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 +
            ((M : ℝ) ^ 2 * γ ^ 2 * ρ + 2 * (M : ℝ) * γ * ρ ^ 3) * h ^ 5 +
            75000000 * (ρ * h) ^ 5 =
            75000008 * (ρ ^ 5 * h ^ 5) + 26 * ((M : ℝ) * γ * ρ ^ 3 * h ^ 5) +
              73 * ((M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5) + 24 * ((M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) := by
        ring
      have hr :
          75000100 * (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ +
              (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 =
            75000100 * (ρ ^ 5 * h ^ 5) + 75000100 * ((M : ℝ) * γ * ρ ^ 3 * h ^ 5) +
              75000100 * ((M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5) +
              75000100 * ((M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) := by
        ring
      linarith
    exact htri.trans (by linarith)
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, E, h]
  field_simp [hNpos.ne']

/-- Fixed-Hamiltonian global fourth-order error bound: for any fixed Hamiltonian $\mathcal{H}(t)$
satisfying the regularity and norm bounds on $[0, T]$, there exists a constant $c \ge 0$
independent of $N$ and $h = T / N$ such that for all $N > 0$,
$$\|U(T, 0) - \prod_{n=0}^{N-1} \widetilde{\Upsilon}(n h)\| \le
c T \bigl[\rho^4 + M \gamma \rho (M \gamma + \rho^2) + \gamma \rho^3\bigr] h^4.$$ -/
theorem global_error_bound_fixed_hamiltonian {M : ℕ} {e : ℝ → SpinVec M ℝ}
    (he : ∀ α k, ContDiff ℝ 2 (fun t ↦ e t α k))
    {C : InteractionTensor M} (hC : IsStrictlyPairwise C) (hNM : HasNoMixedCouplings C)
    {T ρ γ γ₂ : ℝ} (hT : 0 < T) (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂)
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖fullHam e C t‖ ≤ ρ)
    (hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α k, |deriv (fun s ↦ e s α k) t| ≤ γ)
    (hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α k, |deriv (deriv (fun s ↦ e s α k)) t| ≤ γ₂) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ N : ℕ, 0 < N →
      let h := T / (N : ℝ)
      ‖TauCeti.linearPropagator (schrodingerGen e C) T 0 -
          TauCeti.leftOrderedProd N (fun n ↦ modifiedYoshidaStep e C ((n : ℝ) * h) h)‖ ≤
        c * T * (ρ ^ 4 + (M : ℝ) * γ * ρ * ((M : ℝ) * γ + ρ ^ 2) + γ * ρ ^ 3) * h ^ 4 := by
  by_cases hρ0 : ρ = 0
  · refine ⟨0, le_rfl, fun N hN ↦ ?_⟩
    have hu := global_error_bound_universal he hC hNM hT hN hρ hγ hγ₂ hnorm hderiv1 hderiv2
    simpa only [hρ0, zero_pow (by norm_num : 5 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_mul] using hu
  · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
    set D : ℝ := ρ ^ 4 + (M : ℝ) * γ * ρ * ((M : ℝ) * γ + ρ ^ 2) + γ * ρ ^ 3
    have hDpos : 0 < D := by
      have h1 : 0 < ρ ^ 4 := pow_pos hρpos 4
      have h2 : 0 ≤ (M : ℝ) * γ * ρ * ((M : ℝ) * γ + ρ ^ 2) := by positivity
      have h3 : 0 ≤ γ * ρ ^ 3 := by positivity
      linarith
    set S : ℝ := ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ + (M : ℝ) * γ₂ * ρ ^ 2
    have hS0 : 0 ≤ S := by positivity
    refine ⟨75000100 * S / D, div_nonneg (by positivity) hDpos.le, fun N hN ↦ ?_⟩
    have hu := global_error_bound_universal he hC hNM hT hN hρ hγ hγ₂ hnorm hderiv1 hderiv2
    have hcancel : 75000100 * T * S * (T / (N : ℝ)) ^ 4 =
        (75000100 * S / D) * T * D * (T / (N : ℝ)) ^ 4 := by
      field_simp [hDpos.ne']
    exact hu.trans_eq hcancel

/-- Isotropic global fourth-order error bound: for an isotropic Hamiltonian (`IsIsotropicCoupling`)
with identical $C^2$ controls (`identicalControls px py Ω`), the fourth-order Magnus commutator
vanishes and the plain fourth-order Yoshida circuit $\Upsilon(\mathbf{r}_{\mathrm{iso}}(n h),
\mathcal{C}, h)$ achieves global fourth-order accuracy with explicit universal constant
`10000100`. -/
theorem global_error_bound_isotropic {M : ℕ} {px py : ℝ → ℝ}
    (hpx : ContDiff ℝ 2 px) (hpy : ContDiff ℝ 2 py) (Ω : Fin M → ℝ)
    {C : InteractionTensor M} {C₀ : Matrix (Fin M) (Fin M) ℝ}
    (hiso : IsIsotropicCoupling C C₀)
    {T ρ γ γ₂ : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγ₂ : 0 ≤ γ₂)
    (hnorm : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖fullHam (identicalControls px py Ω) C t‖ ≤ ρ)
    (hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) T, |deriv px t| ≤ γ ∧ |deriv py t| ≤ γ)
    (hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) T,
      |deriv (deriv px) t| ≤ γ₂ ∧ |deriv (deriv py) t| ≤ γ₂) :
    let h := T / (N : ℝ)
    ‖TauCeti.linearPropagator (schrodingerGen (identicalControls px py Ω) C) T 0 -
        TauCeti.leftOrderedProd N
          (fun n ↦ yoshidaOmegaStep (rVecIsotropic px py Ω ((n : ℝ) * h) h) C h)‖ ≤
      10000100 * T *
        (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ + (M : ℝ) * γ₂ * ρ ^ 2) *
        h ^ 4 := by
  dsimp only
  set e := identicalControls px py Ω
  set h : ℝ := T / (N : ℝ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh : 0 < h := div_pos hT hNpos
  have he : ∀ α k, ContDiff ℝ 2 (fun t ↦ e t α k) := fun α k ↦ by
    cases α with
    | X => exact hpx
    | Y => exact hpy
    | Z => exact contDiff_const
  have he_diff : ∀ α k, Differentiable ℝ (fun t ↦ e t α k) :=
    fun α k ↦ (he α k).differentiable (by decide)
  have hC : IsStrictlyPairwise C := isStrictlyPairwise_of_isIsotropic hiso
  have hA_c2 : ContDiff ℝ 2 (schrodingerGen e C) := contDiff_schrodingerGen he C
  have hA_skew : ∀ t, star (schrodingerGen e C t) = -schrodingerGen e C t :=
    fun t ↦ schrodingerGen_conjTranspose e hC t
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have hgrid : TauCeti.linearPropagator (schrodingerGen e C) T 0 =
      TauCeti.leftOrderedProd N
        (fun k ↦ TauCeti.linearPropagator (schrodingerGen e C) (τ (k + 1)) (τ k)) := by
    have h0 : τ 0 = 0 := by simp [τ]
    have hN' : τ N = T := by simp [τ, h, mul_div_cancel₀ _ hNpos.ne']
    simpa only [h0, hN'] using
      TauCeti.linearPropagator_grid_eq_leftOrderedProd hA_c2.continuous τ N
  rw [hgrid]
  refine (NumericalAnalysis.norm_leftOrderedProd_sub_leftOrderedProd_le_of_mem_unitary
    (fun k _ ↦ TauCeti.linearPropagator_mem_unitary hA_c2.continuous hA_skew (τ (k + 1)) (τ k))
    (fun k _ ↦ yoshidaOmegaStep_mem_unitaryGroup (rVecIsotropic px py Ω (τ k) h) hC h)).trans ?_
  set E : ℝ := 10000100 *
    (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ + (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5
  have hstep : ∀ k ∈ Finset.range N,
      ‖TauCeti.linearPropagator (schrodingerGen e C) (τ (k + 1)) (τ k) -
          yoshidaOmegaStep (rVecIsotropic px py Ω (τ k) h) C h‖ ≤ E := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    have hsub := uniform_step_subset_zero hT.le hN hklt
    have hτ1 : τ (k + 1) = τ k + h := by simp only [τ, Nat.cast_add, Nat.cast_one]; ring
    rw [hτ1]
    have hnorm_k : ∀ t ∈ Set.Icc (τ k) (τ k + h), ‖fullHam e C t‖ ≤ ρ :=
      fun t ht ↦ hnorm t (hsub ht)
    have hA_norm_k : ∀ s ∈ Set.Icc (τ k) (τ k + h), ‖schrodingerGen e C s‖ ≤ ρ := fun s hs ↦ by
      have hA : schrodingerGen e C s = (-Complex.I) • fullHam e C s := rfl
      rw [hA, norm_smul, norm_neg, Complex.norm_I, one_mul]
      exact hnorm_k s hs
    have hA_d1_k : ∀ s ∈ Set.Icc (τ k) (τ k + h),
        ‖deriv (schrodingerGen e C) s‖ ≤ 3 * (M : ℝ) * γ := fun s hs ↦ by
      rw [deriv_schrodingerGen he_diff C s, norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_singleSpinTerm_le _).trans
        (mul_le_mul_of_nonneg_left ((spinVecInftyNorm_le_iff hγ).mpr fun α j ↦ ?_) (by positivity))
      cases α with
      | X => exact (hderiv1 s (hsub hs)).1
      | Y => exact (hderiv1 s (hsub hs)).2
      | Z =>
        change |deriv (fun _ : ℝ ↦ Ω j) s| ≤ γ
        simpa only [deriv_const, abs_zero] using hγ
    have hA_d2_k : ∀ s ∈ Set.Icc (τ k) (τ k + h),
        ‖deriv (deriv (schrodingerGen e C)) s‖ ≤ 3 * (M : ℝ) * γ₂ := fun s hs ↦ by
      rw [deriv_deriv_schrodingerGen he C s, norm_smul, norm_neg, Complex.norm_I, one_mul]
      refine (norm_singleSpinTerm_le _).trans
        (mul_le_mul_of_nonneg_left ((spinVecInftyNorm_le_iff hγ₂).mpr fun α j ↦ ?_) (by positivity))
      cases α with
      | X => exact (hderiv2 s (hsub hs)).1
      | Y => exact (hderiv2 s (hsub hs)).2
      | Z =>
        change |deriv (deriv (fun _ : ℝ ↦ Ω j)) s| ≤ γ₂
        have hconst : deriv (fun _ : ℝ ↦ Ω j) = fun _ ↦ 0 := deriv_const' (Ω j)
        simpa only [hconst, deriv_const, abs_zero] using hγ₂
    have hmag := NumericalAnalysis.norm_linearPropagator_sub_exp_magnusOrder4_le_of_contDiff
      hA_c2 hA_skew hh.le hρ (by positivity : 0 ≤ 3 * (M : ℝ) * γ)
      (by positivity : 0 ≤ 3 * (M : ℝ) * γ₂) hA_norm_k hA_d1_k hA_d2_k
    rw [← theta2_def] at hmag
    have hsplit := norm_exp_theta2_isotropic_sub_yoshidaOmegaStep_le
      hpx.continuous hpy.continuous Ω hiso hh hρ hnorm_k
    have htri : ‖TauCeti.linearPropagator (schrodingerGen e C) (τ k + h) (τ k) -
          yoshidaOmegaStep (rVecIsotropic px py Ω (τ k) h) C h‖ ≤
        ‖TauCeti.linearPropagator (schrodingerGen e C) (τ k + h) (τ k) -
            NormedSpace.exp (theta2 e C (τ k) h)‖ +
          ‖NormedSpace.exp (theta2 e C (τ k) h) -
            yoshidaOmegaStep (rVecIsotropic px py Ω (τ k) h) C h‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le
        (TauCeti.linearPropagator (schrodingerGen e C) (τ k + h) (τ k) -
          NormedSpace.exp (theta2 e C (τ k) h))
        (NormedSpace.exp (theta2 e C (τ k) h) -
          yoshidaOmegaStep (rVecIsotropic px py Ω (τ k) h) C h)
    have hpos_r5 : 0 ≤ ρ ^ 5 * h ^ 5 := by positivity
    have hpos_mgr3 : 0 ≤ (M : ℝ) * γ * ρ ^ 3 * h ^ 5 := by positivity
    have hpos_m2g2r : 0 ≤ (M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5 := by positivity
    have hpos_mg2r2 : 0 ≤ (M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5 := by positivity
    have hsum_alg :
        8 * (ρ ^ 5 + 3 * (M : ℝ) * γ * ρ ^ 3 + (3 * (M : ℝ) * γ) ^ 2 * ρ +
            3 * (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 +
          10000000 * (ρ * h) ^ 5 ≤ E := by
      dsimp only [E]
      have hl :
          8 * (ρ ^ 5 + 3 * (M : ℝ) * γ * ρ ^ 3 + (3 * (M : ℝ) * γ) ^ 2 * ρ +
              3 * (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 +
            10000000 * (ρ * h) ^ 5 =
            10000008 * (ρ ^ 5 * h ^ 5) + 24 * ((M : ℝ) * γ * ρ ^ 3 * h ^ 5) +
              72 * ((M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5) + 24 * ((M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) := by
        ring
      have hr :
          10000100 * (ρ ^ 5 + (M : ℝ) * γ * ρ ^ 3 + (M : ℝ) ^ 2 * γ ^ 2 * ρ +
              (M : ℝ) * γ₂ * ρ ^ 2) * h ^ 5 =
            10000100 * (ρ ^ 5 * h ^ 5) + 10000100 * ((M : ℝ) * γ * ρ ^ 3 * h ^ 5) +
              10000100 * ((M : ℝ) ^ 2 * γ ^ 2 * ρ * h ^ 5) +
              10000100 * ((M : ℝ) * γ₂ * ρ ^ 2 * h ^ 5) := by
        ring
      linarith
    exact htri.trans (by linarith)
  refine (Finset.sum_le_sum hstep).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, E, h]
  field_simp [hNpos.ne']

end Papers.arxiv_2312_08310
