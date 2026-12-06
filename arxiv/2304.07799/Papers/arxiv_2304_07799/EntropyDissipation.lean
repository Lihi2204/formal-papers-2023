module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Lifeng Wang, "On the
   computation of thermo-relaxing multi-component flows with the Baer-Nunziato model",
   arXiv:2304.07799 (v1), https://arxiv.org/abs/2304.07799v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_07799.MixtureSplitting
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Inter-Phase Relaxation and Second-Law Entropy Dissipation

Formalizes the reduced entropy evolution equation and the Appendix proof of the second-law
entropy dissipation inequality in Chao Zhang and Lifeng Wang,
*On the computation of thermo-relaxing multi-component flows with the Baer-Nunziato model*,
`arXiv:2304.07799v1`.

## Main declarations

- `Papers.arxiv_2304_07799.velocityRelaxation`,
  `Papers.arxiv_2304_07799.pressureRelaxation`,
  `Papers.arxiv_2304_07799.thermalRelaxation`: inter-phase relaxation source terms
  $\mathcal{M}_k$, $\mathcal{F}_k$, and $\mathcal{Q}_k$.
- `Papers.arxiv_2304_07799.reducedEntropyGeneration`: reduced entropy generation rate
  $\bigl((p_k - p_I)\mathcal{F}_k + \mathcal{G}_k\bigr) / T_k$.
- `Papers.arxiv_2304_07799.euclidDiv`, `Papers.arxiv_2304_07799.euclidGrad`,
  `Papers.arxiv_2304_07799.fourierHeatFlux`: Euclidean divergence, gradient, and Fourier
  heat flux $\mathbf{q}_k = -\alpha_k \lambda_k \nabla T_k$.
- `Papers.arxiv_2304_07799.entropyProduction_identity`: exact decomposition of total entropy
  production into pressure relaxation, thermal relaxation, viscous dissipation, and heat
  conduction (`apssamp.tex`, lines 870–874).
- `Papers.arxiv_2304_07799.secondLaw_entropy_dissipation`: non-negativity of total entropy
  production in spatial dimension $d \le 3$ (`apssamp.tex`, Eq. (17) / `eq:entropy_ineq`).
- `Papers.arxiv_2304_07799.secondLaw_entropy_dissipation_witness`: non-degenerate 3D
  instantiation verifying joint satisfiability and strict entropy production.

## Source correspondence

- Section 2.1 (`apssamp.tex`, eq. `eq:relaxations`, lines 264–268 & line 295): inter-phase
  exchange terms $\mathcal{M}_k, \mathcal{F}_k, \mathcal{Q}_k$ and source $\mathcal{G}_k$.
- Section 2.3 (`apssamp.tex`, eqs. `eq:reduce_entropy` & `eq:entropy_ineq`, lines 433–443):
  reduced entropy equation and second-law entropy inequality.
- Appendix (`apssamp.tex`, lines 868–879): exact identity and non-negativity proof for
  pressure relaxation, thermal relaxation, viscous dissipation, and Fourier heat conduction.

## Formalization Notes

- Spatial dimension guard in `secondLaw_entropy_dissipation` (`apssamp.tex`, Appendix, line 875):
  non-negativity of viscous dissipation $\mathcal{S}_k \ge 0$ with the 3D Stokes $-2/3$ trace
  coefficient requires $d \le 3$ (see `viscousDissipation_four_dim_counterexample` in
  `MixtureSplitting.lean`).
-/

public section

namespace Papers.arxiv_2304_07799

noncomputable section

open scoped InnerProductSpace

/-! ### 1. Inter-Phase Relaxation Terms and Reduced Entropy Generation -/

/-- Inter-phase velocity relaxation $\mathcal{M}_k = \vartheta (\mathbf{u}_{k^*} - \mathbf{u}_k)$.
-/
@[nolint defsWithUnderscore]
def velocityRelaxation {d : ℕ} (ϑ : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin d))
    (k : Fin 2) : EuclideanSpace ℝ (Fin d) :=
  ϑ • (u (otherIdx k) - u k)

theorem velocityRelaxation_def {d : ℕ} (ϑ : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin d))
    (k : Fin 2) :
    velocityRelaxation ϑ u k = ϑ • (u (otherIdx k) - u k) := by rfl

/-- Inter-phase pressure relaxation $\mathcal{F}_k = \varsigma (p_k - p_{k^*})$. -/
@[nolint defsWithUnderscore]
def pressureRelaxation (ς : ℝ) (p : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  ς * (p k - p (otherIdx k))

theorem pressureRelaxation_def (ς : ℝ) (p : Fin 2 → ℝ) (k : Fin 2) :
    pressureRelaxation ς p k = ς * (p k - p (otherIdx k)) := by rfl

/-- Inter-phase thermal relaxation $\mathcal{Q}_k = \eta (T_{k^*} - T_k)$. -/
@[nolint defsWithUnderscore]
def thermalRelaxation (η : ℝ) (T : Fin 2 → ℝ) (k : Fin 2) : ℝ :=
  η * (T (otherIdx k) - T k)

theorem thermalRelaxation_def (η : ℝ) (T : Fin 2 → ℝ) (k : Fin 2) :
    thermalRelaxation η T k = η * (T (otherIdx k) - T k) := by rfl

/-- Action-reaction symmetry $\mathcal{Q}_0 + \mathcal{Q}_1 = 0$. -/
theorem thermalRelaxation_zero_add_one (η : ℝ) (T : Fin 2 → ℝ) :
    thermalRelaxation η T 0 + thermalRelaxation η T 1 = 0 := by
  simp only [thermalRelaxation_def, otherIdx_zero, otherIdx_one]
  ring

/-- Action-reaction symmetry $\mathcal{F}_0 + \mathcal{F}_1 = 0$. -/
theorem pressureRelaxation_zero_add_one (ς : ℝ) (p : Fin 2 → ℝ) :
    pressureRelaxation ς p 0 + pressureRelaxation ς p 1 = 0 := by
  simp only [pressureRelaxation_def, otherIdx_zero, otherIdx_one]
  ring

/-- Total internal energy source $\mathcal{G}_k = q_k + \mathcal{I}_k + \mathcal{S}_k +
\mathcal{Q}_k$. -/
@[nolint defsWithUnderscore]
def internalEnergySource (q extSrc viscDiss thermRelax : ℝ) : ℝ :=
  q + extSrc + viscDiss + thermRelax

theorem internalEnergySource_def (q extSrc viscDiss thermRelax : ℝ) :
    internalEnergySource q extSrc viscDiss thermRelax = q + extSrc + viscDiss + thermRelax := by rfl

/-- Reduced entropy generation rate $\bigl((p_k - p_I)\mathcal{F}_k + \mathcal{G}_k\bigr) / T_k$.
-/
@[nolint defsWithUnderscore]
def reducedEntropyGeneration (p pI F G T : ℝ) : ℝ :=
  ((p - pI) * F + G) / T

theorem reducedEntropyGeneration_def (p pI F G T : ℝ) :
    reducedEntropyGeneration p pI F G T = ((p - pI) * F + G) / T := by rfl

/-- Exact interfacial pressure-relaxation entropy production identity:
$\sum_{k=0}^1 \frac{(p_k - p_I)\mathcal{F}_k}{T_k} =
\frac{\alpha_1 \varsigma (p_0 - p_1)^2}{T_0} + \frac{\alpha_0 \varsigma (p_1 - p_0)^2}{T_1}$. -/
theorem interfacialPressureWork_entropy_sum {α p T : Fin 2 → ℝ} (ς : ℝ)
    (hα : α 0 + α 1 = 1) (hT0 : T 0 ≠ 0) (hT1 : T 1 ≠ 0) :
    (p 0 - interfacialPressure α p) * pressureRelaxation ς p 0 / T 0 +
      (p 1 - interfacialPressure α p) * pressureRelaxation ς p 1 / T 1 =
      α 1 * ς * (p 0 - p 1) ^ 2 / T 0 + α 0 * ς * (p 1 - p 0) ^ 2 / T 1 := by
  rw [phase_sub_interfacialPressure hα 0, phase_sub_interfacialPressure hα 1]
  simp only [pressureRelaxation_def, otherIdx_zero, otherIdx_one]
  field_simp [hT0, hT1]

/-- Exact thermal-relaxation entropy production identity:
$\frac{\mathcal{Q}_0}{T_0} + \frac{\mathcal{Q}_1}{T_1} = \frac{\eta (T_1 - T_0)^2}{T_0 T_1}$. -/
theorem thermalRelaxation_entropy_sum {T : Fin 2 → ℝ} (η : ℝ)
    (hT0 : T 0 ≠ 0) (hT1 : T 1 ≠ 0) :
    thermalRelaxation η T 0 / T 0 + thermalRelaxation η T 1 / T 1 =
      η * (T 1 - T 0) ^ 2 / (T 0 * T 1) := by
  simp only [thermalRelaxation_def, otherIdx_zero, otherIdx_one]
  field_simp [hT0, hT1]
  ring

/-! ### 2. Euclidean Divergence, Gradient, and Fourier Heat Conduction -/

/-- Divergence $\nabla \cdot \mathbf{v} = \sum_{i=0}^{d-1} \langle e_i, D\mathbf{v}(e_i)\rangle$
of a Fréchet derivative $D\mathbf{v} : \mathbb{R}^d \toL[\mathbb{R}] \mathbb{R}^d$. -/
@[nolint defsWithUnderscore]
def euclidDiv {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d,
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (D (EuclideanSpace.single i (1 : ℝ)))

theorem euclidDiv_def {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    euclidDiv D =
      ∑ i : Fin d,
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) (D (EuclideanSpace.single i (1 : ℝ))) := by
  rfl

/-- Gradient vector $\nabla f = \sum_{i=0}^{d-1} Df(e_i) e_i$ of a Fréchet derivative
$Df : \mathbb{R}^d \toL[\mathbb{R}] \mathbb{R}$. -/
@[nolint defsWithUnderscore]
def euclidGrad {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ L (EuclideanSpace.single i (1 : ℝ)))

theorem euclidGrad_def {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    euclidGrad L = WithLp.toLp 2 (fun i : Fin d ↦ L (EuclideanSpace.single i (1 : ℝ))) := by rfl

@[simp]
theorem euclidGrad_apply {d : ℕ} (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (i : Fin d) :
    (euclidGrad L).ofLp i = L (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Fourier heat conduction flux $\mathbf{q}_k = -\alpha_k \lambda_k \nabla T_k$. -/
@[nolint defsWithUnderscore]
def fourierHeatFlux {d : ℕ} (α lam : ℝ) (gradT : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (-(α * lam)) • gradT

theorem fourierHeatFlux_def {d : ℕ} (α lam : ℝ) (gradT : EuclideanSpace ℝ (Fin d)) :
    fourierHeatFlux α lam gradT = (-(α * lam)) • gradT := by rfl

private lemma euclidDiv_eq_sum {d : ℕ}
    (D : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    euclidDiv D = ∑ i : Fin d, (D (EuclideanSpace.single i (1 : ℝ))).ofLp i := by
  simp [euclidDiv_def, EuclideanSpace.inner_single_left]

private lemma inv_hasFDerivAt_eq {d : ℕ}
    {TField : EuclideanSpace ℝ (Fin d) → ℝ}
    {DT D_invT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hT : HasFDerivAt TField DT x) (hTx : TField x ≠ 0)
    (hinvT : HasFDerivAt (fun y ↦ (TField y)⁻¹) D_invT x) :
    D_invT = (-(TField x ^ 2)⁻¹) • DT := by
  have h1 := ((hasDerivAt_inv hTx).hasFDerivAt).comp x hT
  have h2 := hinvT.unique h1
  ext v
  rw [h2]
  simp [mul_comm]

/-- Product/quotient divergence identity:
$-\frac{\nabla \cdot \mathbf{q}}{T} + \nabla \cdot \left(\frac{\mathbf{q}}{T}\right) =
\left\langle \mathbf{q}, \nabla\!\left(\frac{1}{T}\right) \right\rangle$. -/
theorem neg_div_add_div_inv_smul {d : ℕ}
    {qField : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {TField : EuclideanSpace ℝ (Fin d) → ℝ}
    {Dq D_qT : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {DT D_invT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hq : HasFDerivAt qField Dq x) (hT : HasFDerivAt TField DT x) (hTx : TField x ≠ 0)
    (hqT : HasFDerivAt (fun y ↦ (TField y)⁻¹ • qField y) D_qT x)
    (hinvT : HasFDerivAt (fun y ↦ (TField y)⁻¹) D_invT x) :
    (-euclidDiv Dq) / TField x + euclidDiv D_qT =
      inner ℝ (qField x) (euclidGrad D_invT) := by
  have hinv_eq : D_invT = (-(TField x ^ 2)⁻¹) • DT := inv_hasFDerivAt_eq hT hTx hinvT
  have hqT_eq : D_qT = (TField x)⁻¹ • Dq + D_invT.smulRight (qField x) :=
    hqT.unique (hinvT.smul hq)
  rw [hqT_eq, hinv_eq]
  simp only [euclidDiv_eq_sum, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, PiLp.inner_apply, euclidGrad_apply, RCLike.inner_apply, conj_trivial]
  field_simp [hTx]
  ring

/-- Under Fourier's law $\mathbf{q} = -\alpha \lambda \nabla T$, the heat-conduction entropy
production term $\langle \mathbf{q}, \nabla(1/T)\rangle$ equals
$\alpha \lambda \|\nabla T\|^2 / T^2 \ge 0$. -/
theorem fourier_grad_inv_inner_eq {d : ℕ}
    {TField : EuclideanSpace ℝ (Fin d) → ℝ}
    {DT D_invT : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hT : HasFDerivAt TField DT x) (hTx : TField x ≠ 0)
    (hinvT : HasFDerivAt (fun y ↦ (TField y)⁻¹) D_invT x) (α lam : ℝ) :
    inner ℝ (fourierHeatFlux α lam (euclidGrad DT)) (euclidGrad D_invT) =
      α * lam * ‖euclidGrad DT‖ ^ 2 / (TField x) ^ 2 := by
  have hinv_eq : D_invT = (-(TField x ^ 2)⁻¹) • DT := inv_hasFDerivAt_eq hT hTx hinvT
  rw [hinv_eq, fourierHeatFlux_def]
  have hgrad_smul : euclidGrad ((-(TField x ^ 2)⁻¹) • DT) =
      (-(TField x ^ 2)⁻¹) • euclidGrad DT := by
    ext i
    simp
  rw [hgrad_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hTx]

/-! ### 3. Exact Entropy Production Identity and Second-Law Inequality -/

/-- Exact entropy production decomposition into pressure relaxation, thermal relaxation,
viscous dissipation, and Fourier heat conduction:
$$\sum_{k=0}^1 \mathrm{DsDt}_k +
\sum_{k=0}^1 \nabla \cdot \left(\frac{\mathbf{q}_k}{T_k}\right) -
\sum_{k=0}^1 \frac{\mathcal{I}_k}{T_k} =
\frac{\alpha_1 \varsigma (p_0 - p_1)^2}{T_0} +
\frac{\alpha_0 \varsigma (p_1 - p_0)^2}{T_1} +
\frac{\eta (T_1 - T_0)^2}{T_0 T_1} +
\sum_{k=0}^1 \frac{\mathcal{S}_k}{T_k} +
\sum_{k=0}^1 \left\langle \mathbf{q}_k, \nabla\!\left(\frac{1}{T_k}\right) \right\rangle.$$ -/
theorem entropyProduction_identity {d : ℕ}
    {α p I_src S_visc DsDt : Fin 2 → ℝ} (ς η : ℝ)
    {qField : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {TField : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dq D_qT : Fin 2 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {DT D_invT : Fin 2 → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hα : α 0 + α 1 = 1)
    (hq : ∀ k, HasFDerivAt (qField k) (Dq k) x)
    (hT : ∀ k, HasFDerivAt (TField k) (DT k) x)
    (hTx : ∀ k, TField k x ≠ 0)
    (hqT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹ • qField k y) (D_qT k) x)
    (hinvT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹) (D_invT k) x)
    (hEnt : ∀ k, DsDt k = reducedEntropyGeneration (p k) (interfacialPressure α p)
      (pressureRelaxation ς p k)
      (internalEnergySource (-euclidDiv (Dq k)) (I_src k) (S_visc k)
        (thermalRelaxation η (fun j ↦ TField j x) k))
      (TField k x)) :
    (DsDt 0 + DsDt 1) + (euclidDiv (D_qT 0) + euclidDiv (D_qT 1)) -
        (I_src 0 / TField 0 x + I_src 1 / TField 1 x) =
      α 1 * ς * (p 0 - p 1) ^ 2 / TField 0 x +
        α 0 * ς * (p 1 - p 0) ^ 2 / TField 1 x +
        η * (TField 1 x - TField 0 x) ^ 2 / (TField 0 x * TField 1 x) +
        (S_visc 0 / TField 0 x + S_visc 1 / TField 1 x) +
        (inner ℝ (qField 0 x) (euclidGrad (D_invT 0)) +
          inner ℝ (qField 1 x) (euclidGrad (D_invT 1))) := by
  rw [hEnt 0, hEnt 1]
  simp only [reducedEntropyGeneration_def, internalEnergySource_def]
  have hp := interfacialPressureWork_entropy_sum (p := p) (T := fun j ↦ TField j x) ς hα
    (hTx 0) (hTx 1)
  have hth := thermalRelaxation_entropy_sum (T := fun j ↦ TField j x) η (hTx 0) (hTx 1)
  have hdiv0 := neg_div_add_div_inv_smul (hq 0) (hT 0) (hTx 0) (hqT 0) (hinvT 0)
  have hdiv1 := neg_div_add_div_inv_smul (hq 1) (hT 1) (hTx 1) (hqT 1) (hinvT 1)
  have hsplit0 : ((p 0 - interfacialPressure α p) * pressureRelaxation ς p 0 +
      (-euclidDiv (Dq 0) + I_src 0 + S_visc 0 +
        thermalRelaxation η (fun j ↦ TField j x) 0)) / TField 0 x =
      (p 0 - interfacialPressure α p) * pressureRelaxation ς p 0 / TField 0 x +
        (-euclidDiv (Dq 0)) / TField 0 x + I_src 0 / TField 0 x + S_visc 0 / TField 0 x +
        thermalRelaxation η (fun j ↦ TField j x) 0 / TField 0 x := by
    field_simp [hTx 0]
    ring
  have hsplit1 : ((p 1 - interfacialPressure α p) * pressureRelaxation ς p 1 +
      (-euclidDiv (Dq 1) + I_src 1 + S_visc 1 +
        thermalRelaxation η (fun j ↦ TField j x) 1)) / TField 1 x =
      (p 1 - interfacialPressure α p) * pressureRelaxation ς p 1 / TField 1 x +
        (-euclidDiv (Dq 1)) / TField 1 x + I_src 1 / TField 1 x + S_visc 1 / TField 1 x +
        thermalRelaxation η (fun j ↦ TField j x) 1 / TField 1 x := by
    field_simp [hTx 1]
    ring
  rw [hsplit0, hsplit1]
  linarith

/-- Second-Law Entropy Dissipation Inequality: in spatial dimension $d \le 3$, under
$\alpha_0 + \alpha_1 = 1$, $\alpha_k \ge 0$, $T_k > 0$, $\varsigma \ge 0$, $\eta \ge 0$,
Newtonian viscous stresses ($\mu_k \ge 0, \mu_{b,k} \ge 0$), and Fourier heat conduction
($\lambda_k \ge 0$), total reduced entropy production is non-negative:
$$0 \le \sum_{k=0}^1 \mathrm{DsDt}_k +
\sum_{k=0}^1 \nabla \cdot \left(\frac{\mathbf{q}_k}{T_k}\right) -
\sum_{k=0}^1 \frac{\mathcal{I}_k}{T_k}.$$ -/
theorem secondLaw_entropy_dissipation {d : ℕ} (hd : d ≤ 3)
    {α p μ μb lam I_src DsDt : Fin 2 → ℝ} (ς η : ℝ)
    {gradU : Fin 2 → Matrix (Fin d) (Fin d) ℝ}
    {qField : Fin 2 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {TField : Fin 2 → EuclideanSpace ℝ (Fin d) → ℝ}
    {Dq D_qT : Fin 2 → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {DT D_invT : Fin 2 → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin d)}
    (hα_sum : α 0 + α 1 = 1) (hα : ∀ k, 0 ≤ α k)
    (hT_pos : ∀ k, 0 < TField k x)
    (hς : 0 ≤ ς) (hη : 0 ≤ η)
    (hμ : ∀ k, 0 ≤ μ k) (hμb : ∀ k, 0 ≤ μb k) (hlam : ∀ k, 0 ≤ lam k)
    (hq : ∀ k, HasFDerivAt (qField k) (Dq k) x)
    (hT : ∀ k, HasFDerivAt (TField k) (DT k) x)
    (hqT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹ • qField k y) (D_qT k) x)
    (hinvT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹) (D_invT k) x)
    (hfourier : ∀ k, qField k x = fourierHeatFlux (α k) (lam k) (euclidGrad (DT k)))
    (hEnt : ∀ k, DsDt k = reducedEntropyGeneration (p k) (interfacialPressure α p)
      (pressureRelaxation ς p k)
      (internalEnergySource (-euclidDiv (Dq k)) (I_src k)
        (viscousDissipation (α k) (μ k) (μb k) (gradU k))
        (thermalRelaxation η (fun j ↦ TField j x) k))
      (TField k x)) :
    0 ≤ (DsDt 0 + DsDt 1) + (euclidDiv (D_qT 0) + euclidDiv (D_qT 1)) -
        (I_src 0 / TField 0 x + I_src 1 / TField 1 x) := by
  rw [entropyProduction_identity ς η hα_sum hq hT (fun k ↦ (hT_pos k).ne') hqT hinvT hEnt]
  have hp0 : 0 ≤ α 1 * ς * (p 0 - p 1) ^ 2 / TField 0 x := by
    have := hα 1; have := hT_pos 0; positivity
  have hp1 : 0 ≤ α 0 * ς * (p 1 - p 0) ^ 2 / TField 1 x := by
    have := hα 0; have := hT_pos 1; positivity
  have hth : 0 ≤ η * (TField 1 x - TField 0 x) ^ 2 / (TField 0 x * TField 1 x) := by
    have := hT_pos 0; have := hT_pos 1; positivity
  have hs0 : 0 ≤ viscousDissipation (α 0) (μ 0) (μb 0) (gradU 0) / TField 0 x :=
    div_nonneg (viscousDissipation_nonneg hd (hα 0) (hμ 0) (hμb 0) (gradU 0)) (hT_pos 0).le
  have hs1 : 0 ≤ viscousDissipation (α 1) (μ 1) (μb 1) (gradU 1) / TField 1 x :=
    div_nonneg (viscousDissipation_nonneg hd (hα 1) (hμ 1) (hμb 1) (gradU 1)) (hT_pos 1).le
  have hq0 : 0 ≤ inner ℝ (qField 0 x) (euclidGrad (D_invT 0)) := by
    rw [hfourier 0, fourier_grad_inv_inner_eq (hT 0) (hT_pos 0).ne' (hinvT 0)]
    have := hα 0; have := hlam 0; have := hT_pos 0; positivity
  have hq1 : 0 ≤ inner ℝ (qField 1 x) (euclidGrad (D_invT 1)) := by
    rw [hfourier 1, fourier_grad_inv_inner_eq (hT 1) (hT_pos 1).ne' (hinvT 1)]
    have := hα 1; have := hlam 1; have := hT_pos 1; positivity
  linarith

/-- Non-degenerate 3D witness showing that all hypotheses of `secondLaw_entropy_dissipation`
are jointly satisfiable with non-zero pressure/temperature disequilibrium, viscous shear, and
heat conduction, yielding strictly positive entropy production. -/
theorem secondLaw_entropy_dissipation_witness :
    ∃ (α p μ μb lam I_src DsDt : Fin 2 → ℝ) (ς η : ℝ)
      (gradU : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ)
      (qField : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (TField : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ)
      (Dq D_qT : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (DT D_invT : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin 3)),
      α 0 + α 1 = 1 ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, 0 < TField k x) ∧
      0 ≤ ς ∧ 0 ≤ η ∧ (∀ k, 0 ≤ μ k) ∧ (∀ k, 0 ≤ μb k) ∧ (∀ k, 0 ≤ lam k) ∧
      (∀ k, HasFDerivAt (qField k) (Dq k) x) ∧ (∀ k, HasFDerivAt (TField k) (DT k) x) ∧
      (∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹ • qField k y) (D_qT k) x) ∧
      (∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹) (D_invT k) x) ∧
      (∀ k, qField k x = fourierHeatFlux (α k) (lam k) (euclidGrad (DT k))) ∧
      (∀ k, DsDt k = reducedEntropyGeneration (p k) (interfacialPressure α p)
        (pressureRelaxation ς p k)
        (internalEnergySource (-euclidDiv (Dq k)) (I_src k)
          (viscousDissipation (α k) (μ k) (μb k) (gradU k))
          (thermalRelaxation η (fun j ↦ TField j x) k))
        (TField k x)) ∧
      0 < (DsDt 0 + DsDt 1) + (euclidDiv (D_qT 0) + euclidDiv (D_qT 1)) -
        (I_src 0 / TField 0 x + I_src 1 / TField 1 x) := by
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let p : Fin 2 → ℝ := ![2, 1]
  let μ : Fin 2 → ℝ := fun _ ↦ 1
  let μb : Fin 2 → ℝ := fun _ ↦ 0
  let lam : Fin 2 → ℝ := fun _ ↦ 1
  let I_src : Fin 2 → ℝ := fun _ ↦ 0
  let ς : ℝ := 1
  let η : ℝ := 1
  let gradU : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![Matrix.of (fun i j ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0), 0]
  let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 (1 : ℝ)
  let x : EuclideanSpace ℝ (Fin 3) := 0
  let DT0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ e0
  let DT : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ![DT0, 0]
  let TField : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ :=
    ![fun y ↦ 1 + DT0 y, fun _ ↦ 2]
  let q0 : EuclideanSpace ℝ (Fin 3) := fourierHeatFlux (α 0) (lam 0) (euclidGrad DT0)
  let qField : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    ![fun _ ↦ q0, fun _ ↦ 0]
  let Dq : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := 0
  let D_invT0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (-(1 : ℝ)) • DT0
  let D_invT : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := ![D_invT0, 0]
  let D_qT : Fin 2 → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ![D_invT0.smulRight q0, 0]
  let DsDt : Fin 2 → ℝ := fun k ↦
    reducedEntropyGeneration (p k) (interfacialPressure α p) (pressureRelaxation ς p k)
      (internalEnergySource (-euclidDiv (Dq k)) (I_src k)
        (viscousDissipation (α k) (μ k) (μb k) (gradU k))
        (thermalRelaxation η (fun j ↦ TField j x) k))
      (TField k x)
  have hT0_val : TField 0 x = 1 := by simp [TField, x, DT0]
  have hT1_val : TField 1 x = 2 := rfl
  have hα_sum : α 0 + α 1 = 1 := by norm_num [α]
  have hα : ∀ k, 0 ≤ α k := fun _ ↦ by norm_num [α]
  have hT_pos : ∀ k, 0 < TField k x := fun k ↦ by
    fin_cases k <;> simp [hT0_val, hT1_val]
  have hς : 0 ≤ ς := zero_le_one
  have hη : 0 ≤ η := zero_le_one
  have hμ : ∀ k, 0 ≤ μ k := fun _ ↦ zero_le_one
  have hμb : ∀ k, 0 ≤ μb k := fun _ ↦ le_rfl
  have hlam : ∀ k, 0 ≤ lam k := fun _ ↦ zero_le_one
  have hq : ∀ k, HasFDerivAt (qField k) (Dq k) x := fun k ↦ by
    fin_cases k <;> exact hasFDerivAt_const _ x
  have hT : ∀ k, HasFDerivAt (TField k) (DT k) x := fun k ↦ by
    fin_cases k
    · exact DT0.hasFDerivAt.const_add 1
    · exact hasFDerivAt_const _ x
  have hinvT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹) (D_invT k) x := fun k ↦ by
    fin_cases k
    · have h1 := ((hasDerivAt_inv (by simp [hT0_val] : TField 0 x ≠ 0)).hasFDerivAt).comp x
        (hT 0)
      refine h1.congr_fderiv ?_
      ext v
      simp [D_invT, D_invT0, hT0_val, DT]
    · simpa [TField, D_invT] using hasFDerivAt_const (2 : ℝ)⁻¹ x
  have hqT : ∀ k, HasFDerivAt (fun y ↦ (TField k y)⁻¹ • qField k y) (D_qT k) x := fun k ↦ by
    fin_cases k
    · refine ((hinvT 0).smul (hq 0)).congr_fderiv ?_
      ext v
      simp [Dq, D_qT, qField, D_invT]
    · simpa [qField, D_qT] using hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin 3)) x
  have hfourier : ∀ k, qField k x = fourierHeatFlux (α k) (lam k) (euclidGrad (DT k)) := by
    intro k
    fin_cases k
    · rfl
    · rw [fourierHeatFlux_def, euclidGrad_def]
      ext i
      simp [qField, DT]
  have hEnt : ∀ k, DsDt k = reducedEntropyGeneration (p k) (interfacialPressure α p)
      (pressureRelaxation ς p k)
      (internalEnergySource (-euclidDiv (Dq k)) (I_src k)
        (viscousDissipation (α k) (μ k) (μb k) (gradU k))
        (thermalRelaxation η (fun j ↦ TField j x) k))
      (TField k x) := fun _ ↦ rfl
  have hid := entropyProduction_identity ς η hα_sum hq hT (fun k ↦ (hT_pos k).ne') hqT hinvT hEnt
  have hnonneg := secondLaw_entropy_dissipation (by decide : 3 ≤ 3) ς η hα_sum hα hT_pos hς hη
    hμ hμb hlam hq hT hqT hinvT hfourier hEnt
  have hne : (DsDt 0 + DsDt 1) + (euclidDiv (D_qT 0) + euclidDiv (D_qT 1)) -
      (I_src 0 / TField 0 x + I_src 1 / TField 1 x) ≠ 0 := by
    rw [hid]
    have hp0 : 0 < α 1 * ς * (p 0 - p 1) ^ 2 / TField 0 x := by
      simp [α, ς, p, hT0_val]
    have hp1 : 0 ≤ α 0 * ς * (p 1 - p 0) ^ 2 / TField 1 x := by
      have := hα 0; have := hT_pos 1; positivity
    have hth : 0 ≤ η * (TField 1 x - TField 0 x) ^ 2 / (TField 0 x * TField 1 x) := by
      have := hT_pos 0; have := hT_pos 1; positivity
    have hs0 : 0 ≤ viscousDissipation (α 0) (μ 0) (μb 0) (gradU 0) / TField 0 x :=
      div_nonneg (viscousDissipation_nonneg (by decide) (hα 0) (hμ 0) (hμb 0) (gradU 0))
        (hT_pos 0).le
    have hs1 : 0 ≤ viscousDissipation (α 1) (μ 1) (μb 1) (gradU 1) / TField 1 x :=
      div_nonneg (viscousDissipation_nonneg (by decide) (hα 1) (hμ 1) (hμb 1) (gradU 1))
        (hT_pos 1).le
    have hq0 : 0 ≤ inner ℝ (qField 0 x) (euclidGrad (D_invT 0)) := by
      rw [hfourier 0, fourier_grad_inv_inner_eq (hT 0) (hT_pos 0).ne' (hinvT 0)]
      have := hα 0; have := hlam 0; have := hT_pos 0; positivity
    have hq1 : 0 ≤ inner ℝ (qField 1 x) (euclidGrad (D_invT 1)) := by
      rw [hfourier 1, fourier_grad_inv_inner_eq (hT 1) (hT_pos 1).ne' (hinvT 1)]
      have := hα 1; have := hlam 1; have := hT_pos 1; positivity
    linarith
  exact ⟨α, p, μ, μb, lam, I_src, DsDt, ς, η, gradU, qField, TField, Dq, D_qT, DT, D_invT, x,
    hα_sum, hα, hT_pos, hς, hη, hμ, hμb, hlam, hq, hT, hqT, hinvT, hfourier, hEnt,
    lt_of_le_of_ne hnonneg hne.symm⟩

end

end Papers.arxiv_2304_07799
