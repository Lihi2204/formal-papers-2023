module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav R. Karamched, Christopher E. Miles,
   "Stochastic switching of delayed feedback suppresses oscillations in genetic regulatory
   systems", arXiv:2302.04754 (v2), https://arxiv.org/abs/2302.04754v2, DOI:
   https://doi.org/10.1098/rsif.2023.0059. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Papers.arxiv_2302_04754.SingleDelay
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General Formulation and Fast Switching Limit

This module formalizes Section 3 (`main.tex:181-285`) of Bhargav R. Karamched and
Christopher E. Miles, *"Stochastic switching of delayed feedback suppresses oscillations in
genetic regulatory systems"* (`arXiv:2302.04754v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2302_04754.delayedMasterFeedback` and
  `Papers.arxiv_2302_04754.delayedMasterRHS`: the delayed negative feedback series and
  right-hand side of the microscopic delayed master equation (Eq. (3.1),
  `main.tex:185-192`).
- `Papers.arxiv_2302_04754.chapmanKolmogorovIntegralRHS` and
  `Papers.arxiv_2302_04754.chapmanKolmogorovMeanRHS`: the van Kampen Chapman-Kolmogorov
  equations (Eq. (3.2), `main.tex:193-198`, and Eq. (3.3), `main.tex:199-209`) with
  certainty-equivalent delayed variables $\chi_i$.
- `Papers.arxiv_2302_04754.smoluchowskiFluxOp` and
  `Papers.arxiv_2302_04754.smoluchowskiVectorOp`: the spatial transport operators
  $\mathbb{L}_i(F)(x) = -\frac{\partial}{\partial x}((I - \gamma x - w f(\chi_i)) F(x))$ and
  vector operator $\mathbb{L}(|p\rangle)$ (`main.tex:220-232, 244-249`).
- `Papers.arxiv_2302_04754.switchingRateMatrix` and `Papers.arxiv_2302_04754.cokernelOnes`:
  the Markov transition generator matrix $\mathbf{A}$ (`main.tex:234-243`) and its co-kernel
  basis vector $\langle \psi | = (1, 1, \dots, 1)$ (`main.tex:250-255`).
- `Papers.arxiv_2302_04754.IsNormalizedStationaryVec`,
  `Papers.arxiv_2302_04754.cokernelComponent`, `Papers.arxiv_2302_04754.orthogonalComponent`,
  `Papers.arxiv_2302_04754.complementProjector`, `Papers.arxiv_2302_04754.cokernelField`, and
  `Papers.arxiv_2302_04754.orthogonalField`: the stationary kernel vector $|\phi\rangle$
  satisfying $\mathbf{A} |\phi\rangle = 0$ and $\langle \psi | \phi \rangle = 1$, the projection
  $q(x, \pmb{\chi}, t) = \langle \psi | p \rangle$, the orthogonal complement
  $|w\rangle = |p\rangle - q |\phi\rangle$, and the complement projector
  $\mathbb{I}_N - |\phi\rangle \langle \psi |$ (`main.tex:254-265`).
- `Papers.arxiv_2302_04754.IsFastSwitchingCKSystem` and
  `Papers.arxiv_2302_04754.smoluchowskiEffectiveRHS`: the rescaled spatiotemporal
  matrix-vector PDE system (Eq. (3.4), `main.tex:214-249`) and the effective Smoluchowski
  right-hand side $\langle \psi | \mathbb{L} | q \phi \rangle$ (Eq. (3.7),
  `main.tex:272-284`).

## Main results

- `Papers.arxiv_2302_04754.delayedMasterFeedback_indep_eq` and
  `Papers.arxiv_2302_04754.delayedMasterRHS_indep_eq`: factorization of Eq. (3.1)
  under two-time statistical independence (`main.tex:191-192`).
- `Papers.arxiv_2302_04754.chapmanKolmogorovIntegralRHS_eq_chapmanKolmogorovMeanRHS`,
  `Papers.arxiv_2302_04754.existsUnique_certaintyEquivalent_delay_of_density`, and
  `Papers.arxiv_2302_04754.existsUnique_chi_chapmanKolmogorovIntegralRHS_eq_meanRHS`: unique
  existence of the certainty-equivalent delayed variable $\chi_i \ge 0$ (`main.tex:205-209`) and
  derivation of Eq. (3.3) from Eq. (3.2) (`main.tex:199-209`).
- `Papers.arxiv_2302_04754.isMetzler_switchingRateMatrix`,
  `Papers.arxiv_2302_04754.switchingRateMatrix_mulVec_apply`,
  `Papers.arxiv_2302_04754.vecMul_cokernelOnes_switchingRateMatrix`,
  `Papers.arxiv_2302_04754.cokernelOnes_dotProduct_switchingRateMatrix_mulVec`,
  `Papers.arxiv_2302_04754.cokernelOnes_dotProduct_orthogonalComponent`,
  `Papers.arxiv_2302_04754.decomp_eq_orthogonalComponent_add`, and
  `Papers.arxiv_2302_04754.decomp_field_eq`: Metzler structure, co-kernel identity
  $\langle \psi | \mathbf{A} = 0$, and co-kernel/orthogonal decomposition (`main.tex:234-261`).
- `Papers.arxiv_2302_04754.hasDerivAt_cokernelComponent_eq_left`,
  `hasDerivAt_orthogonalComponent_eq_mid`, `tendsto_orthogonalField_eq_zero_of_ck`,
  `leadingOrder_orthogonalComponent_eq_zero_of_ck`, and
  `leadingOrder_orthogonalComponent_eq_zero`: projected evolution (Eq. (3.5), Eq. (3.6))
  and explicit $\varepsilon \to 0^+$ closure $|w_\varepsilon\rangle \to 0$ (`main.tex:256-270`).
- `Papers.arxiv_2302_04754.tendsto_deriv_cokernelField_sub_smoluchowski_zero`,
  `tendsto_deriv_cokernelField_smoluchowski`,
  `hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero`,
  `smoluchowskiEffectiveRHS_eq_sum`, `smoluchowskiEffectiveRHS_eq_flux`, and
  `hasDerivAt_cokernelField_smoluchowski_sum_of_orthogonalField_eq_zero`: asymptotic and exact
  derivations of the multivariate Smoluchowski equation Eq. (3.7)
  (`main.tex:272-284`).
- `Papers.arxiv_2302_04754.exists_isFastSwitchingCKSystem_twoState_witness` and
  `Papers.arxiv_2302_04754.exists_smoluchowski_limit_twoState_witness`: non-degenerate
  joint-hypothesis witnesses for the fast-switching Chapman-Kolmogorov system and its vanishing
  orthogonal-field Smoluchowski limit.

## Source correspondence

- Eq. (3.1) (`main.tex:185-192`) ↔ `delayedMasterFeedback`, `delayedMasterRHS`,
  `delayedMasterFeedback_indep_eq`, `delayedMasterRHS_indep_eq`
- Eq. (3.2) (`main.tex:193-198`) ↔ `chapmanKolmogorovIntegralRHS`
- Eq. (3.3) (`main.tex:199-209`) ↔ `chapmanKolmogorovMeanRHS`,
  `chapmanKolmogorovIntegralRHS_eq_chapmanKolmogorovMeanRHS`,
  `existsUnique_certaintyEquivalent_delay_of_density`,
  `existsUnique_chi_chapmanKolmogorovIntegralRHS_eq_meanRHS`
- Eq. (3.4) (`main.tex:214-249`) ↔ `switchingRateMatrix`, `isMetzler_switchingRateMatrix`,
  `switchingRateMatrix_mulVec_apply`, `smoluchowskiFluxOp`, `smoluchowskiVectorOp`,
  `IsFastSwitchingCKSystem`
- `main.tex:250-255` ↔ `cokernelOnes`, `cokernelOnes_dotProduct`,
  `vecMul_cokernelOnes_switchingRateMatrix`, `cokernelOnes_dotProduct_switchingRateMatrix_mulVec`,
  `IsNormalizedStationaryVec`, `cokernelComponent`, `orthogonalComponent`, `cokernelField`,
  `orthogonalField`, `cokernelOnes_dotProduct_orthogonalComponent`,
  `decomp_eq_orthogonalComponent_add`, `decomp_field_eq`
- Eq. (3.5) (`main.tex:256-260`) ↔ `hasDerivAt_cokernelComponent_eq_left`
- Eq. (3.6) (`main.tex:261-265`) ↔ `complementProjector`, `complementProjector_mulVec`,
  `hasDerivAt_orthogonalComponent_eq_mid`
- `main.tex:261-270` ↔ `tendsto_orthogonalField_eq_zero_of_ck`,
  `leadingOrder_orthogonalComponent_eq_zero_of_ck`, `leadingOrder_orthogonalComponent_eq_zero`
- Eq. (3.7) (`main.tex:272-284`) ↔ `smoluchowskiEffectiveRHS`,
  `tendsto_deriv_cokernelField_sub_smoluchowski_zero`, `tendsto_deriv_cokernelField_smoluchowski`,
  `left_rhs_at_zero_orthogonalComponent_eq_smoluchowskiEffectiveRHS`,
  `hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero`,
  `smoluchowskiEffectiveRHS_eq_sum`, `smoluchowskiEffectiveRHS_eq_flux`,
  `hasDerivAt_cokernelField_smoluchowski_sum_of_orthogonalField_eq_zero`,
  `exists_isFastSwitchingCKSystem_twoState_witness`, `exists_smoluchowski_limit_twoState_witness`

## References

- Bhargav R. Karamched and Christopher E. Miles, *Stochastic switching of delayed feedback
  suppresses oscillations in genetic regulatory systems*, `arXiv:2302.04754v2`, *Journal of the
  Royal Society Interface*, 20:20230059, 2023, `https://doi.org/10.1098/rsif.2023.0059`.
-/

public section

namespace Papers.arxiv_2302_04754

open MeasureTheory Matrix
open scoped Topology

/-! ### Section 3: Microscopic Delayed Master Equation (Eq. (3.1)) and
Chapman-Kolmogorov Equations (Eq. (3.2), Eq. (3.3)) -/

/-- Delayed negative feedback series term
$\sum_{j=1}^N \sum_{M=1}^\infty \frac{M^n}{K^n + M^n}
(P_2(m, \tau_j; M, \tau_i) - P_2(m+1, \tau_j; M, \tau_i))$
in the microscopic delayed master equation Eq. (3.1) (`main.tex:187`). -/
noncomputable def delayedMasterFeedback {N : ℕ} (K : ℝ) (n : ℕ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) : ℝ :=
  ∑ j : Fin N, ∑' M : ℕ,
    hillFunction K n ((M + 1 : ℕ) : ℝ) * (P2 m j (M + 1) i - P2 (m + 1) j (M + 1) i)

theorem delayedMasterFeedback_def {N : ℕ} (K : ℝ) (n : ℕ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterFeedback K n P2 m i =
      ∑ j : Fin N, ∑' M : ℕ,
        hillFunction K n ((M + 1 : ℕ) : ℝ) * (P2 m j (M + 1) i - P2 (m + 1) j (M + 1) i) := by
  rfl

@[simp]
theorem delayedMasterFeedback_apply {N : ℕ} (K : ℝ) (n : ℕ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterFeedback K n P2 m i =
      ∑ j : Fin N, ∑' M : ℕ,
        hillFunction K n ((M + 1 : ℕ) : ℝ) * (P2 m j (M + 1) i - P2 (m + 1) j (M + 1) i) := by
  rw [delayedMasterFeedback_def]

/-- Right-hand side of the microscopic delayed master equation Eq. (3.1)
(`main.tex:186-189`) for molecule count $m \in \mathbb{N}$ and delay state $i \in \mathrm{Fin}\,N$,
where `Pprev` denotes $P(m - 1, t, \tau_i)$ ($0$ at $m = 0$). -/
noncomputable def delayedMasterRHS {N : ℕ} (I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (P : ℕ → Fin N → ℝ) (Pprev : Fin N → ℝ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) : ℝ :=
  I * (Pprev i - P m i) -
    γ * ((m : ℝ) * P m i - ((m + 1 : ℕ) : ℝ) * P (m + 1) i) -
    w * delayedMasterFeedback K n P2 m i +
    masterRHS W (P m) i

theorem delayedMasterRHS_def {N : ℕ} (I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (P : ℕ → Fin N → ℝ) (Pprev : Fin N → ℝ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterRHS I γ w K n W P Pprev P2 m i =
      I * (Pprev i - P m i) -
        γ * ((m : ℝ) * P m i - ((m + 1 : ℕ) : ℝ) * P (m + 1) i) -
        w * delayedMasterFeedback K n P2 m i +
        masterRHS W (P m) i := by
  rfl

@[simp]
theorem delayedMasterRHS_apply {N : ℕ} (I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (P : ℕ → Fin N → ℝ) (Pprev : Fin N → ℝ)
    (P2 : ℕ → Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterRHS I γ w K n W P Pprev P2 m i =
      I * (Pprev i - P m i) -
        γ * ((m : ℝ) * P m i - ((m + 1 : ℕ) : ℝ) * P (m + 1) i) -
        w * delayedMasterFeedback K n P2 m i +
        masterRHS W (P m) i := by
  rw [delayedMasterRHS_def]

/-- Under the two-time independence closure
$P(m, t, \tau_j; M, t - \tau_i, \tau_j) = P(m, t, \tau_j) P(M, t - \tau_i, \tau_j)$
(`main.tex:191-192`), the delayed feedback term in Eq. (3.1) factors into a sum over
delay states $j$ of the product of $(P(m, t, \tau_j) - P(m + 1, t, \tau_j))$ and the delayed
expected Hill value $\sum_{M=1}^\infty f(M) P(M, t - \tau_i, \tau_j)$. -/
theorem delayedMasterFeedback_indep_eq {N : ℕ} (K : ℝ) (n : ℕ)
    (P : ℕ → Fin N → ℝ) (Pdel : Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterFeedback K n (fun m' j M i' ↦ P m' j * Pdel i' M j) m i =
      ∑ j : Fin N, (P m j - P (m + 1) j) *
        ∑' M : ℕ, hillFunction K n ((M + 1 : ℕ) : ℝ) * Pdel i (M + 1) j := by
  rw [delayedMasterFeedback_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfactor : ∀ M : ℕ,
      hillFunction K n ((M + 1 : ℕ) : ℝ) *
        (P m j * Pdel i (M + 1) j - P (m + 1) j * Pdel i (M + 1) j) =
      (P m j - P (m + 1) j) * (hillFunction K n ((M + 1 : ℕ) : ℝ) * Pdel i (M + 1) j) := by
    intro M
    ring
  simp_rw [hfactor, tsum_mul_left]

/-- Under two-time independence (`main.tex:191-192`), the delayed master equation Eq. (3.1)
closes on one-time probability distributions. -/
theorem delayedMasterRHS_indep_eq {N : ℕ} (I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (P : ℕ → Fin N → ℝ) (Pprev : Fin N → ℝ)
    (Pdel : Fin N → ℕ → Fin N → ℝ) (m : ℕ) (i : Fin N) :
    delayedMasterRHS I γ w K n W P Pprev (fun m' j M i' ↦ P m' j * Pdel i' M j) m i =
      I * (Pprev i - P m i) -
        γ * ((m : ℝ) * P m i - ((m + 1 : ℕ) : ℝ) * P (m + 1) i) -
        w * (∑ j : Fin N, (P m j - P (m + 1) j) *
          ∑' M : ℕ, hillFunction K n ((M + 1 : ℕ) : ℝ) * Pdel i (M + 1) j) +
        masterRHS W (P m) i := by
  rw [delayedMasterRHS_apply, delayedMasterFeedback_indep_eq]

/-- Right-hand side of the van Kampen Chapman-Kolmogorov equation Eq. (3.2) (`main.tex:195-197`)
with system size $\mathcal{N}$, density $p_i(x, t)$, and delayed density
$p_{\mathrm{del}}(\xi, t - \tau_i, \tau_j)$. -/
noncomputable def chapmanKolmogorovIntegralRHS {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ → ℝ) (pDel : Fin N → Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  -(1 / calN) * deriv (fun y : ℝ ↦ (I - γ * y) * p i y) x +
    (1 / calN) * (∑ j : Fin N,
      ∫ ξ in Set.Ioi (0 : ℝ), deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ) +
    masterRHS W (fun k ↦ p k x) i

theorem chapmanKolmogorovIntegralRHS_def {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ → ℝ) (pDel : Fin N → Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    chapmanKolmogorovIntegralRHS calN I γ w K n W p pDel i x =
      -(1 / calN) * deriv (fun y : ℝ ↦ (I - γ * y) * p i y) x +
        (1 / calN) * (∑ j : Fin N,
          ∫ ξ in Set.Ioi (0 : ℝ), deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ) +
        masterRHS W (fun k ↦ p k x) i := by
  rfl

@[simp]
theorem chapmanKolmogorovIntegralRHS_apply {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ → ℝ) (pDel : Fin N → Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    chapmanKolmogorovIntegralRHS calN I γ w K n W p pDel i x =
      -(1 / calN) * deriv (fun y : ℝ ↦ (I - γ * y) * p i y) x +
        (1 / calN) * (∑ j : Fin N,
          ∫ ξ in Set.Ioi (0 : ℝ), deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ) +
        masterRHS W (fun k ↦ p k x) i := by
  rw [chapmanKolmogorovIntegralRHS_def]

/-- Right-hand side of the Chapman-Kolmogorov equation Eq. (3.3) (`main.tex:199-209`)
after evaluating the delayed expectation via the certainty-equivalent delayed variable
$\chi_i$ (`xDel i`, representing $\pmb{\chi} = (\chi_1, \dots, \chi_N)$) satisfying
$\mathbb{E}\!\left(\frac{\xi^n}{K^n + \xi^n}\right) = \frac{\chi_i^n}{K^n + \chi_i^n}$. -/
noncomputable def chapmanKolmogorovMeanRHS {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) : ℝ :=
  -(1 / calN) * deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y (xDel i) * p i y) x +
    masterRHS W (fun k ↦ p k x) i

theorem chapmanKolmogorovMeanRHS_def {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    chapmanKolmogorovMeanRHS calN I γ w K n W xDel p i x =
      -(1 / calN) * deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y (xDel i) * p i y) x +
        masterRHS W (fun k ↦ p k x) i := by
  rfl

@[simp]
theorem chapmanKolmogorovMeanRHS_apply {N : ℕ} (calN I γ w K : ℝ) (n : ℕ)
    (W : Fin N → Fin N → ℝ) (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ) :
    chapmanKolmogorovMeanRHS calN I γ w K n W xDel p i x =
      -(1 / calN) * deriv (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y (xDel i) * p i y) x +
        masterRHS W (fun k ↦ p k x) i := by
  rw [chapmanKolmogorovMeanRHS_def]

/-- Derivation of Eq. (3.3) from Eq. (3.2) (`main.tex:199-209`): when $p_i$ is
differentiable at $x$ and the delayed expectation
$\sum_{j=1}^N \int_0^\infty \frac{\xi^n}{K^n + \xi^n} p(\xi, t - \tau_i, \tau_j)\,\mathrm{d}\xi$
equals $\frac{\chi_i^n}{K^n + \chi_i^n}$ (`xDel i` $= \chi_i$), the integral Chapman-Kolmogorov
equation Eq. (3.2) reduces to Eq. (3.3). -/
theorem chapmanKolmogorovIntegralRHS_eq_chapmanKolmogorovMeanRHS {N : ℕ}
    (calN I γ w K : ℝ) (n : ℕ) (W : Fin N → Fin N → ℝ)
    (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (pDel : Fin N → Fin N → ℝ → ℝ)
    (i : Fin N) (x : ℝ)
    (hp : DifferentiableAt ℝ (p i) x)
    (hmean : ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ =
      hillFunction K n (xDel i)) :
    chapmanKolmogorovIntegralRHS calN I γ w K n W p pDel i x =
      chapmanKolmogorovMeanRHS calN I γ w K n W xDel p i x := by
  rw [chapmanKolmogorovIntegralRHS_apply, chapmanKolmogorovMeanRHS_apply]
  have hsum : ∑ j : Fin N,
      ∫ ξ in Set.Ioi (0 : ℝ), deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ =
        deriv (p i) x * (w * hillFunction K n (xDel i)) := by
    have hint : ∀ j : Fin N,
        (∫ ξ in Set.Ioi (0 : ℝ), deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ) =
          (deriv (p i) x * w) * ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ := by
      intro j
      have hfun : (fun ξ : ℝ ↦ deriv (p i) x * (w * hillFunction K n ξ) * pDel i j ξ) =
          fun ξ : ℝ ↦ (deriv (p i) x * w) * (hillFunction K n ξ * pDel i j ξ) := by
        ext ξ
        ring
      rw [hfun, integral_const_mul]
    simp_rw [hint, ← Finset.mul_sum, hmean]
    ring
  rw [hsum]
  have hlin_diff : DifferentiableAt ℝ (fun y : ℝ ↦ (I - γ * y) * p i y) x :=
    (differentiableAt_const I |>.sub (differentiableAt_id.const_mul γ)).mul hp
  have hconst_diff : DifferentiableAt ℝ
      (fun y : ℝ ↦ (w * hillFunction K n (xDel i)) * p i y) x :=
    hp.const_mul (w * hillFunction K n (xDel i))
  have hfun_eq : (fun y : ℝ ↦ dnfDrift I γ w (hillFunction K n) y (xDel i) * p i y) =
      (fun y : ℝ ↦ (I - γ * y) * p i y - (w * hillFunction K n (xDel i)) * p i y) := by
    ext y
    rw [dnfDrift_apply]
    ring
  rw [hfun_eq, deriv_fun_sub hlin_diff hconst_diff, deriv_const_mul _ hp]
  ring

/-- For $K > 0$, $n \ge 1$, and any state-$i$ conditional delayed density
$p(\xi, t - \tau_i, \tau_j)$ supported on $(0, \infty)$ with unit total mass
$\sum_{j=1}^N \int_0^\infty p(\xi, t - \tau_i, \tau_j)\,\mathrm{d}\xi = 1$, the delayed Hill
expectation lies in $[0, 1)$ and therefore determines a unique certainty-equivalent delayed
variable $\chi_i \ge 0$ (`main.tex:205-209`). -/
theorem existsUnique_certaintyEquivalent_delay_of_density {N : ℕ} {K : ℝ} {n : ℕ}
    (hK : 0 < K) (hn : 1 ≤ n) (pDel : Fin N → Fin N → ℝ → ℝ) (i : Fin N)
    (hp_nonneg : ∀ j, 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] pDel i j)
    (hp_int : ∀ j, IntegrableOn (pDel i j) (Set.Ioi (0 : ℝ)))
    (hp_mass : ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), pDel i j ξ = 1) :
    ∃! χ : ℝ, 0 ≤ χ ∧
      hillFunction K n χ =
        ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hcont : ContinuousOn (hillFunction K n) (Set.Ioi (0 : ℝ)) := by
    have hfn : hillFunction K n = fun ξ ↦ ξ ^ n / (K ^ n + ξ ^ n) :=
      funext (hillFunction_apply K n)
    rw [hfn]
    refine ContinuousOn.div (continuousOn_id.pow n)
      (continuousOn_const.add (continuousOn_id.pow n)) ?_
    intro ξ hξ
    exact (hillFunction_denom_pos hK (le_of_lt hξ) n).ne'
  have haesm : AEStronglyMeasurable (hillFunction K n) μ :=
    hcont.aestronglyMeasurable measurableSet_Ioi
  have hmem_ae : ∀ᵐ ξ ∂μ, ξ ∈ Set.Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hbound : ∀ᵐ ξ ∂μ, ‖hillFunction K n ξ‖ ≤ (1 : ℝ) := by
    filter_upwards [hmem_ae] with ξ hξ
    have hξ0 : 0 ≤ ξ := le_of_lt hξ
    have h0 : 0 ≤ hillFunction K n ξ := hillFunction_nonneg hK hξ0 n
    have h1 : hillFunction K n ξ < 1 := hillFunction_lt_one hK hξ0 n
    rw [Real.norm_of_nonneg h0]
    exact h1.le
  have hint_mul : ∀ j : Fin N, Integrable (fun ξ ↦ hillFunction K n ξ * pDel i j ξ) μ :=
    fun j ↦ Integrable.bdd_mul (hp_int j).integrable haesm hbound
  have hnonneg_each : ∀ j : Fin N,
      0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ := by
    intro j
    refine integral_nonneg_of_ae ?_
    filter_upwards [hmem_ae, hp_nonneg j] with ξ hξ hpj
    change 0 ≤ pDel i j ξ at hpj
    change 0 ≤ hillFunction K n ξ * pDel i j ξ
    exact mul_nonneg (hillFunction_nonneg hK (le_of_lt hξ) n) hpj
  have hnonneg : 0 ≤ ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ :=
    Finset.sum_nonneg fun j _ ↦ hnonneg_each j
  have hcompl_nonneg_ae : ∀ j : Fin N,
      0 ≤ᵐ[μ] fun ξ ↦ (1 - hillFunction K n ξ) * pDel i j ξ := by
    intro j
    filter_upwards [hmem_ae, hp_nonneg j] with ξ hξ hpj
    change 0 ≤ pDel i j ξ at hpj
    change 0 ≤ (1 - hillFunction K n ξ) * pDel i j ξ
    have hlt1 : hillFunction K n ξ < 1 := hillFunction_lt_one hK (le_of_lt hξ) n
    exact mul_nonneg (sub_nonneg.mpr hlt1.le) hpj
  have hcompl_int : ∀ j : Fin N,
      Integrable (fun ξ ↦ (1 - hillFunction K n ξ) * pDel i j ξ) μ := by
    intro j
    have hfun : (fun ξ ↦ (1 - hillFunction K n ξ) * pDel i j ξ) =
        pDel i j - fun ξ ↦ hillFunction K n ξ * pDel i j ξ := by
      ext ξ
      change (1 - hillFunction K n ξ) * pDel i j ξ =
        pDel i j ξ - hillFunction K n ξ * pDel i j ξ
      ring
    rw [hfun]
    exact Integrable.sub (hp_int j).integrable (hint_mul j)
  have hcompl_each : ∀ j : Fin N,
      0 ≤ ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ :=
    fun j ↦ integral_nonneg_of_ae (hcompl_nonneg_ae j)
  have hcompl_sum_eq :
      ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ =
        1 - ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ := by
    have hterm : ∀ j : Fin N,
        (∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ) =
          (∫ ξ in Set.Ioi (0 : ℝ), pDel i j ξ) -
            (∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ) := by
      intro j
      have hfun : (fun ξ ↦ (1 - hillFunction K n ξ) * pDel i j ξ) =
          fun ξ ↦ pDel i j ξ - hillFunction K n ξ * pDel i j ξ := by
        ext ξ
        ring
      rw [hfun]
      exact integral_sub (hp_int j).integrable (hint_mul j)
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hp_mass]
  have hlt_one : ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ < 1 := by
    by_contra hge
    push Not at hge
    have hsum_nonpos :
        ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ ≤ 0 := by
      rw [hcompl_sum_eq]
      linarith
    have hsum_nonneg :
        0 ≤ ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ :=
      Finset.sum_nonneg fun j _ ↦ hcompl_each j
    have hsum_zero :
        ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ = 0 :=
      le_antisymm hsum_nonpos hsum_nonneg
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hcompl_each j] at hsum_zero
    have hp_zero : ∀ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), pDel i j ξ = 0 := by
      intro j
      have hj0 : ∫ ξ in Set.Ioi (0 : ℝ), (1 - hillFunction K n ξ) * pDel i j ξ = 0 :=
        hsum_zero j (Finset.mem_univ j)
      have hae0 : (fun ξ ↦ (1 - hillFunction K n ξ) * pDel i j ξ) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (hcompl_nonneg_ae j) (hcompl_int j)).mp hj0
      have hp_ae0 : pDel i j =ᵐ[μ] 0 := by
        filter_upwards [hmem_ae, hae0] with ξ hξ hmul0
        change (1 - hillFunction K n ξ) * pDel i j ξ = 0 at hmul0
        change pDel i j ξ = 0
        have hpos : 0 < 1 - hillFunction K n ξ :=
          sub_pos.mpr (hillFunction_lt_one hK (le_of_lt hξ) n)
        exact (mul_eq_zero.mp hmul0).resolve_left hpos.ne'
      exact integral_eq_zero_of_ae hp_ae0
    have hmass0 : ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), pDel i j ξ = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hp_zero j
    linarith [hp_mass]
  exact existsUnique_hillFunction_eq_of_mem_Ico hK hn ⟨hnonneg, hlt_one⟩

/-- For $K > 0$, $n \ge 1$, and normalized nonnegative state-wise delayed densities
$p_{\mathrm{del}}(\xi, t - \tau_i, \tau_j)$, there exists a unique certainty-equivalent delay vector
$\pmb{\chi} = (\chi_1, \dots, \chi_N) \in [0, \infty)^N$ satisfying
$\frac{\chi_i^n}{K^n + \chi_i^n} =
\sum_{j=1}^N \int_0^\infty \frac{\xi^n}{K^n + \xi^n} p(\xi, t - \tau_i, \tau_j)\,\mathrm{d}\xi$
for all $i$ and reducing Eq. (3.2) to Eq. (3.3) at every differentiable point
(`main.tex:199-209`). -/
theorem existsUnique_chi_chapmanKolmogorovIntegralRHS_eq_meanRHS {N : ℕ}
    (calN I γ w K : ℝ) (n : ℕ) (hK : 0 < K) (hn : 1 ≤ n)
    (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ → ℝ) (pDel : Fin N → Fin N → ℝ → ℝ)
    (hp_nonneg : ∀ i j, 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] pDel i j)
    (hp_int : ∀ i j, IntegrableOn (pDel i j) (Set.Ioi (0 : ℝ)))
    (hp_mass : ∀ i, ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), pDel i j ξ = 1) :
    ∃! χ : Fin N → ℝ, (∀ i, 0 ≤ χ i) ∧
      (∀ i, hillFunction K n (χ i) =
        ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ) ∧
      ∀ i x, DifferentiableAt ℝ (p i) x →
        chapmanKolmogorovIntegralRHS calN I γ w K n W p pDel i x =
          chapmanKolmogorovMeanRHS calN I γ w K n W χ p i x := by
  have hex : ∀ i : Fin N, ∃ χi : ℝ, 0 ≤ χi ∧
      hillFunction K n χi =
        ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ := by
    intro i
    rcases existsUnique_certaintyEquivalent_delay_of_density hK hn pDel i
        (hp_nonneg i) (hp_int i) (hp_mass i) with ⟨χi, hχi, _⟩
    exact ⟨χi, hχi⟩
  choose χ hχ using hex
  have hχ_nonneg : ∀ i, 0 ≤ χ i := fun i ↦ (hχ i).1
  have hχ_eq : ∀ i, hillFunction K n (χ i) =
      ∑ j : Fin N, ∫ ξ in Set.Ioi (0 : ℝ), hillFunction K n ξ * pDel i j ξ :=
    fun i ↦ (hχ i).2
  refine ⟨χ, ⟨hχ_nonneg, hχ_eq, ?_⟩, ?_⟩
  · intro i x hp
    exact chapmanKolmogorovIntegralRHS_eq_chapmanKolmogorovMeanRHS
      calN I γ w K n W χ p pDel i x hp (hχ_eq i).symm
  · rintro χ' ⟨hχ'_nonneg, hχ'_eq, _⟩
    ext i
    exact injOn_hillFunction hK hn (hχ'_nonneg i) (hχ_nonneg i)
      ((hχ'_eq i).trans (hχ_eq i).symm)

/-! ### Subsection 3.1: Fast Switching Limit (Eq. (3.4), Eq. (3.5), Eq. (3.6),
Eq. (3.7)) -/

/-- Spatial transport operator
$\mathbb{L}_i(F)(x) = -\frac{\partial}{\partial x}((I - \gamma x - w f(\chi_i)) F(x))$
acting on a density $F : \mathbb{R} \to \mathbb{R}$ for the certainty-equivalent delayed
variable $\chi_i$ (`xDel`, `main.tex:244-249`, specifically `main.tex:247`). -/
noncomputable def smoluchowskiFluxOp (I γ w : ℝ) (f : ℝ → ℝ) (xDel : ℝ)
    (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y : ℝ ↦ dnfDrift I γ w f y xDel * F y) x

theorem smoluchowskiFluxOp_def (I γ w : ℝ) (f : ℝ → ℝ) (xDel : ℝ)
    (F : ℝ → ℝ) (x : ℝ) :
    smoluchowskiFluxOp I γ w f xDel F x =
      -deriv (fun y : ℝ ↦ dnfDrift I γ w f y xDel * F y) x := by
  rfl

@[simp]
theorem smoluchowskiFluxOp_apply (I γ w : ℝ) (f : ℝ → ℝ) (xDel : ℝ)
    (F : ℝ → ℝ) (x : ℝ) :
    smoluchowskiFluxOp I γ w f xDel F x =
      -deriv (fun y : ℝ ↦ dnfDrift I γ w f y xDel * F y) x := by
  rw [smoluchowskiFluxOp_def]

/-- Product-rule expansion of $\mathbb{L}_i(F)(x)$ for a differentiable density $F$ and
certainty-equivalent delayed variable $\chi_i$ (`xDel`, `main.tex:247`). -/
theorem smoluchowskiFluxOp_eq_of_differentiableAt (I γ w : ℝ) (f : ℝ → ℝ) (xDel : ℝ)
    {F : ℝ → ℝ} {x : ℝ} (hF : DifferentiableAt ℝ F x) :
    smoluchowskiFluxOp I γ w f xDel F x =
      γ * F x - dnfDrift I γ w f x xDel * deriv F x := by
  rw [smoluchowskiFluxOp_apply]
  have hdrift : HasDerivAt (fun y : ℝ ↦ dnfDrift I γ w f y xDel) (-γ) x := by
    simp_rw [dnfDrift_apply]
    have h1 : HasDerivAt (fun y : ℝ ↦ I - γ * y) (0 - γ * 1) x :=
      HasDerivAt.sub (hasDerivAt_const x I) ((hasDerivAt_id' x).const_mul γ)
    have h2 : HasDerivAt (fun y : ℝ ↦ I - γ * y - w * f xDel) (0 - γ * 1 - 0) x :=
      HasDerivAt.sub h1 (hasDerivAt_const x (w * f xDel))
    refine h2.congr_deriv ?_
    ring
  have hprod := (hdrift.mul hF.hasDerivAt).deriv
  have hfun : (fun y : ℝ ↦ dnfDrift I γ w f y xDel * F y) =
      ((fun y : ℝ ↦ dnfDrift I γ w f y xDel) * F) := rfl
  rw [hfun, hprod]
  ring

/-- The operator $\mathbb{L}_i$ is linear in the scalar multiplier $c \in \mathbb{R}$:
$\mathbb{L}_i(c F) = c \mathbb{L}_i(F)$ (`main.tex:244-249`). -/
theorem smoluchowskiFluxOp_const_mul (I γ w : ℝ) (f : ℝ → ℝ) (xDel c : ℝ)
    (F : ℝ → ℝ) (x : ℝ) :
    smoluchowskiFluxOp I γ w f xDel (fun y ↦ c * F y) x =
      c * smoluchowskiFluxOp I γ w f xDel F x := by
  rw [smoluchowskiFluxOp_apply, smoluchowskiFluxOp_apply]
  have hfun : (fun y : ℝ ↦ dnfDrift I γ w f y xDel * (c * F y)) =
      fun y : ℝ ↦ c * (dnfDrift I γ w f y xDel * F y) := by
    ext y
    ring
  rw [hfun, deriv_const_mul_field]
  ring

/-- The operator $\mathbb{L}_i$ is additive on differentiable densities
$F, G : \mathbb{R} \to \mathbb{R}$ (`main.tex:244-249`). -/
theorem smoluchowskiFluxOp_add (I γ w : ℝ) (f : ℝ → ℝ) (xDel : ℝ)
    {F G : ℝ → ℝ} {x : ℝ} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    smoluchowskiFluxOp I γ w f xDel (F + G) x =
      smoluchowskiFluxOp I γ w f xDel F x + smoluchowskiFluxOp I γ w f xDel G x := by
  rw [smoluchowskiFluxOp_eq_of_differentiableAt I γ w f xDel (hF.add hG),
    smoluchowskiFluxOp_eq_of_differentiableAt I γ w f xDel hF,
    smoluchowskiFluxOp_eq_of_differentiableAt I γ w f xDel hG, deriv_add hF hG, Pi.add_apply]
  ring

/-- Vector transport operator $\mathbb{L}(|p\rangle)_i = \mathbb{L}_i(p_i)$ acting via the
certainty-equivalent delay vector $\pmb{\chi} = (\chi_1, \dots, \chi_N)$ (`xDel`,
`main.tex:220-232, 244-249`). -/
noncomputable def smoluchowskiVectorOp {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (x : ℝ) (i : Fin N) : ℝ :=
  smoluchowskiFluxOp I γ w f (xDel i) (p i) x

theorem smoluchowskiVectorOp_def {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (x : ℝ) (i : Fin N) :
    smoluchowskiVectorOp I γ w f xDel p x i =
      smoluchowskiFluxOp I γ w f (xDel i) (p i) x := by
  rfl

@[simp]
theorem smoluchowskiVectorOp_apply {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (x : ℝ) (i : Fin N) :
    smoluchowskiVectorOp I γ w f xDel p x i =
      smoluchowskiFluxOp I γ w f (xDel i) (p i) x := by
  rw [smoluchowskiVectorOp_def]

/-- The $N \times N$ Markov transition rate matrix $\mathbf{A}$ governing delay switching, with
off-diagonal entries $\mathbf{A}_{i k} = \mathcal{W}_{k \to i}$ ($k \neq i$) and diagonal entries
$\mathbf{A}_{i i} = -\sum_{k \neq i} \mathcal{W}_{i \to k}$ (`main.tex:234-243`). -/
def switchingRateMatrix {N : ℕ} (W : Fin N → Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k ↦
    if i = k then -∑ j ∈ Finset.univ.erase i, W i j else W k i

theorem switchingRateMatrix_def {N : ℕ} (W : Fin N → Fin N → ℝ) :
    switchingRateMatrix W =
      Matrix.of fun i k ↦
        if i = k then -∑ j ∈ Finset.univ.erase i, W i j else W k i := by
  rfl

@[simp]
theorem switchingRateMatrix_diag {N : ℕ} (W : Fin N → Fin N → ℝ) (i : Fin N) :
    switchingRateMatrix W i i = -∑ j ∈ Finset.univ.erase i, W i j := by
  simp [switchingRateMatrix_def]

theorem switchingRateMatrix_of_ne {N : ℕ} (W : Fin N → Fin N → ℝ) {i k : Fin N}
    (hik : i ≠ k) :
    switchingRateMatrix W i k = W k i := by
  simp [switchingRateMatrix_def, hik]

/-- When all off-diagonal transition propensities $\mathcal{W}_{k \to i}$ ($k \neq i$) are
nonnegative, the switching rate matrix $\mathbf{A}$ is a Metzler matrix (`Matrix.IsMetzler`,
`main.tex:234-243`). -/
theorem isMetzler_switchingRateMatrix {N : ℕ} {W : Fin N → Fin N → ℝ}
    (hW : ∀ i k : Fin N, i ≠ k → 0 ≤ W i k) :
    (switchingRateMatrix W).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i k hik
  rw [switchingRateMatrix_of_ne W hik]
  exact hW k i hik.symm

/-- Matrix-vector multiplication $(\mathbf{A} |p\rangle)_i$ equals the master equation transition
sum $\sum_{k \neq i} (\mathcal{W}_{k \to i} p_k - \mathcal{W}_{i \to k} p_i)$
(`main.tex:202, 217, 234-243`). -/
theorem switchingRateMatrix_mulVec_apply {N : ℕ} (W : Fin N → Fin N → ℝ)
    (p : Fin N → ℝ) (i : Fin N) :
    (switchingRateMatrix W *ᵥ p) i = masterRHS W p i := by
  rw [mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  rw [switchingRateMatrix_diag]
  have hsum : ∑ k ∈ Finset.univ.erase i, switchingRateMatrix W i k * p k =
      ∑ k ∈ Finset.univ.erase i, W k i * p k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    rw [switchingRateMatrix_of_ne W hik]
  rw [hsum, masterRHS_apply, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- Co-kernel basis vector $\langle \psi | = (1, 1, \dots, 1)$ of the switching rate matrix
$\mathbf{A}$ (`main.tex:250-253`). -/
def cokernelOnes (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ 1

theorem cokernelOnes_def (N : ℕ) :
    cokernelOnes N = fun _ ↦ 1 := by
  rfl

@[simp]
theorem cokernelOnes_apply (N : ℕ) (i : Fin N) :
    cokernelOnes N i = 1 := by
  rw [cokernelOnes_def]

/-- Applying $\langle \psi | = (1, 1, \dots, 1)$ to any vector $|p\rangle$ computes the sum of its
components $\langle \psi | p \rangle = \sum_{i=1}^N p_i$ (`main.tex:252-256`). -/
theorem cokernelOnes_dotProduct {N : ℕ} (p : Fin N → ℝ) :
    cokernelOnes N ⬝ᵥ p = ∑ i : Fin N, p i := by
  simp [dotProduct]

/-- Every column of $\mathbf{A}$ sums to zero, so $\langle \psi | \mathbf{A} = 0$ — i.e.,
$\langle \psi | = (1, 1, \dots, 1)$ lies in the left kernel (co-kernel) of $\mathbf{A}$
(`main.tex:250-253`). -/
theorem vecMul_cokernelOnes_switchingRateMatrix {N : ℕ} (W : Fin N → Fin N → ℝ) :
    cokernelOnes N ᵥ* switchingRateMatrix W = 0 := by
  ext k
  rw [Pi.zero_apply, vecMul, dotProduct]
  simp only [cokernelOnes_apply, one_mul]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), switchingRateMatrix_diag]
  have hrest : ∑ i ∈ Finset.univ.erase k, switchingRateMatrix W i k =
      ∑ i ∈ Finset.univ.erase k, W k i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact switchingRateMatrix_of_ne W (Finset.ne_of_mem_erase hi)
  rw [hrest, neg_add_cancel]

/-- For every vector $|p\rangle$, $\langle \psi | \mathbf{A} |p\rangle = 0$ (`main.tex:250-259`). -/
theorem cokernelOnes_dotProduct_switchingRateMatrix_mulVec {N : ℕ}
    (W : Fin N → Fin N → ℝ) (p : Fin N → ℝ) :
    cokernelOnes N ⬝ᵥ (switchingRateMatrix W *ᵥ p) = 0 := by
  rw [cokernelOnes_dotProduct]
  simp_rw [switchingRateMatrix_mulVec_apply]
  exact sum_masterRHS_eq_zero W p

/-- Predicate that $|\phi\rangle \in \mathbb{R}^N$ is a normalized right-kernel (stationary)
vector of $\mathbf{A}$, satisfying $\mathbf{A} |\phi\rangle = 0$ and
$\langle \psi | \phi \rangle = 1$ (`main.tex:254-255`). -/
def IsNormalizedStationaryVec {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (φ : Fin N → ℝ) : Prop :=
  A *ᵥ φ = 0 ∧ cokernelOnes N ⬝ᵥ φ = 1

theorem isNormalizedStationaryVec_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (φ : Fin N → ℝ) :
    IsNormalizedStationaryVec A φ = (A *ᵥ φ = 0 ∧ cokernelOnes N ⬝ᵥ φ = 1) := by
  rfl

@[simp]
theorem isNormalizedStationaryVec_iff {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {φ : Fin N → ℝ} :
    IsNormalizedStationaryVec A φ ↔ A *ᵥ φ = 0 ∧ cokernelOnes N ⬝ᵥ φ = 1 := by
  rw [isNormalizedStationaryVec_def]

/-- Total probability component $q = \langle \psi | p \rangle = \sum_{i=1}^N p_i$ along the
co-kernel of $\mathbf{A}$ (`main.tex:256`). -/
def cokernelComponent {N : ℕ} (p : Fin N → ℝ) : ℝ :=
  cokernelOnes N ⬝ᵥ p

theorem cokernelComponent_def {N : ℕ} (p : Fin N → ℝ) :
    cokernelComponent p = cokernelOnes N ⬝ᵥ p := by
  rfl

@[simp]
theorem cokernelComponent_apply {N : ℕ} (p : Fin N → ℝ) :
    cokernelComponent p = ∑ i : Fin N, p i := by
  rw [cokernelComponent_def, cokernelOnes_dotProduct]

/-- Fluctuation component $|w\rangle = |p\rangle - q |\phi\rangle$ in the orthogonal complement of
the co-kernel vector $\langle \psi |$ (`main.tex:256`). -/
def orthogonalComponent {N : ℕ} (φ p : Fin N → ℝ) : Fin N → ℝ :=
  p - cokernelComponent p • φ

theorem orthogonalComponent_def {N : ℕ} (φ p : Fin N → ℝ) :
    orthogonalComponent φ p = p - cokernelComponent p • φ := by
  rfl

@[simp]
theorem orthogonalComponent_apply {N : ℕ} (φ p : Fin N → ℝ) (i : Fin N) :
    orthogonalComponent φ p i = p i - cokernelComponent p * φ i := by
  rw [orthogonalComponent_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Decomposition identity $|p\rangle = |w\rangle + q |\phi\rangle$ (`main.tex:256-261`). -/
theorem decomp_eq_orthogonalComponent_add {N : ℕ} (φ p : Fin N → ℝ) :
    p = orthogonalComponent φ p + cokernelComponent p • φ := by
  rw [orthogonalComponent_def, sub_add_cancel]

/-- Whenever $\langle \psi | \phi \rangle = 1$, the fluctuation vector
$|w\rangle = |p\rangle - q |\phi\rangle$ lies in the orthogonal complement
$\langle \psi | w \rangle = 0$ of $\langle \psi |$ (`main.tex:256`). -/
theorem cokernelOnes_dotProduct_orthogonalComponent {N : ℕ} {φ : Fin N → ℝ}
    (hφ : cokernelOnes N ⬝ᵥ φ = 1) (p : Fin N → ℝ) :
    cokernelOnes N ⬝ᵥ orthogonalComponent φ p = 0 := by
  rw [orthogonalComponent_def, dotProduct_sub, dotProduct_smul, hφ, smul_eq_mul, mul_one,
    cokernelComponent_def, sub_self]

/-- Rank-one oblique projection matrix $\mathbb{I}_N - |\phi\rangle \langle \psi |$ onto the
complement $\langle \psi |^\perp$ along $|\phi\rangle$ (Eq. (3.6), `main.tex:264-265`). -/
def complementProjector {N : ℕ} (φ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - Matrix.of fun i j ↦ φ i * cokernelOnes N j

theorem complementProjector_def {N : ℕ} (φ : Fin N → ℝ) :
    complementProjector φ = 1 - Matrix.of fun i j ↦ φ i * cokernelOnes N j := by
  rfl

/-- Action of the complement projector $(\mathbb{I}_N - |\phi\rangle \langle \psi |)$ on a vector
$v \in \mathbb{R}^N$:
$(\mathbb{I}_N - |\phi\rangle \langle \psi |) v = v - \langle \psi | v \rangle |\phi\rangle$
(`main.tex:264`). -/
@[simp]
theorem complementProjector_mulVec {N : ℕ} (φ v : Fin N → ℝ) :
    complementProjector φ *ᵥ v = v - (cokernelOnes N ⬝ᵥ v) • φ := by
  rw [complementProjector_def, sub_mulVec, one_mulVec]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, of_apply,
    cokernelOnes_apply, mul_one, one_mul]
  rw [← Finset.mul_sum, mul_comm]

/-- Spatial total probability density $q(x, \pmb{\chi}, t) = \langle \psi | p(x) \rangle =
\sum_{i=1}^N p_i(x)$ obtained by applying the co-kernel vector $\langle \psi |$ pointwise in $x$
(`main.tex:256, 272-278`). -/
def cokernelField {N : ℕ} (p : Fin N → ℝ → ℝ) (x : ℝ) : ℝ :=
  cokernelComponent (fun k ↦ p k x)

theorem cokernelField_def {N : ℕ} (p : Fin N → ℝ → ℝ) (x : ℝ) :
    cokernelField p x = cokernelComponent (fun k ↦ p k x) := by
  rfl

@[simp]
theorem cokernelField_apply {N : ℕ} (p : Fin N → ℝ → ℝ) (x : ℝ) :
    cokernelField p x = ∑ k : Fin N, p k x := by
  rw [cokernelField_def, cokernelComponent_apply]

/-- Spatial fluctuation field $|w(x)\rangle = |p(x)\rangle - q(x) |\phi\rangle$ in the
orthogonal complement of $\langle \psi |$ (`main.tex:256`). -/
def orthogonalField {N : ℕ} (φ : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) : ℝ :=
  orthogonalComponent φ (fun k ↦ p k x) i

theorem orthogonalField_def {N : ℕ} (φ : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    orthogonalField φ p i x = orthogonalComponent φ (fun k ↦ p k x) i := by
  rfl

@[simp]
theorem orthogonalField_apply {N : ℕ} (φ : Fin N → ℝ) (p : Fin N → ℝ → ℝ) (i : Fin N) (x : ℝ) :
    orthogonalField φ p i x = p i x - cokernelField p x * φ i := by
  rw [orthogonalField_def, orthogonalComponent_apply, cokernelField_def]

/-- Spatiotemporal decomposition identity $|p(x)\rangle = |w(x)\rangle + q(x) |\phi\rangle$
(`main.tex:256-261`). -/
theorem decomp_field_eq {N : ℕ} (φ : Fin N → ℝ) (p : Fin N → ℝ → ℝ) :
    p = fun i x ↦ orthogonalField φ p i x + cokernelField p x * φ i := by
  ext i x
  rw [orthogonalField_apply]
  ring

/-- Rescaled matrix-vector Chapman-Kolmogorov PDE system
$\frac{\partial}{\partial t} |p(x, \pmb{\chi}, t)\rangle =
\frac{1}{\varepsilon} \mathbf{A} |p(x, \pmb{\chi}, t)\rangle +
\mathbb{L}_t(|p(\cdot, \pmb{\chi}, t)\rangle)(x)$
for spatiotemporal probability densities
$p : \mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R} \to \mathbb{R}$ (for fixed or time-varying
certainty-equivalent delay vector $\pmb{\chi} = (\chi_1, \dots, \chi_N)$) and spatial differential
operator
$\mathbb{L} : \mathbb{R} \to (\mathrm{Fin}\,N \to \mathbb{R} \to \mathbb{R}) \to
\mathbb{R} \to \mathrm{Fin}\,N \to \mathbb{R}$
such as `fun t ↦ smoluchowskiVectorOp I γ w f (xDel t)` (Eq. (3.4),
`main.tex:209, 214-249`). -/
def IsFastSwitchingCKSystem {N : ℕ} (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ) (p : ℝ → Fin N → ℝ → ℝ) : Prop :=
  ∀ t x : ℝ, ∀ i : Fin N,
    HasDerivAt (fun s ↦ p s i x) ((1 / ε) * (A *ᵥ (fun k ↦ p t k x)) i + L t (p t) x i) t

theorem isFastSwitchingCKSystem_def {N : ℕ} (ε : ℝ) (A : Matrix (Fin N) (Fin N) ℝ)
    (L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ) (p : ℝ → Fin N → ℝ → ℝ) :
    IsFastSwitchingCKSystem ε A L p =
      (∀ t x : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ p s i x)
          ((1 / ε) * (A *ᵥ (fun k ↦ p t k x)) i + L t (p t) x i) t) := by
  rfl

@[simp]
theorem isFastSwitchingCKSystem_iff {N : ℕ} {ε : ℝ} {A : Matrix (Fin N) (Fin N) ℝ}
    {L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ} {p : ℝ → Fin N → ℝ → ℝ} :
    IsFastSwitchingCKSystem ε A L p ↔
      ∀ t x : ℝ, ∀ i : Fin N,
        HasDerivAt (fun s ↦ p s i x)
          ((1 / ε) * (A *ᵥ (fun k ↦ p t k x)) i + L t (p t) x i) t := by
  rw [isFastSwitchingCKSystem_def]

/-- Applying $\langle \psi |$ to both sides of Eq. (3.4) and using
$\langle \psi | \mathbf{A} = 0$ and $|p\rangle = |w + q \phi\rangle$ yields
$\frac{\partial q}{\partial t}(x, t) = \langle \psi | \mathbb{L}_t(|w + q \phi\rangle)(x)$
(Eq. (3.5), `main.tex:256-260`). -/
theorem hasDerivAt_cokernelComponent_eq_left {N : ℕ} {ε : ℝ}
    {W : Fin N → Fin N → ℝ} {L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → ℝ → ℝ} (φ : Fin N → ℝ)
    (hsys : IsFastSwitchingCKSystem ε (switchingRateMatrix W) L p) (t x : ℝ) :
    HasDerivAt (fun s ↦ cokernelField (p s) x)
      (cokernelOnes N ⬝ᵥ
        L t (fun i y ↦ orthogonalField φ (p t) i y + cokernelField (p t) y * φ i) x) t := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset (Fin N)))
    (A := fun i s ↦ p s i x) (fun i _ ↦ hsys t x i)
  have hfun : (∑ i ∈ (Finset.univ : Finset (Fin N)), fun s : ℝ ↦ p s i x) =
      fun s : ℝ ↦ cokernelField (p s) x := by
    ext s
    simp [cokernelField_apply]
  rw [hfun] at hsum
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← cokernelOnes_dotProduct (switchingRateMatrix W *ᵥ (fun k ↦ p t k x)),
    cokernelOnes_dotProduct_switchingRateMatrix_mulVec, mul_zero, zero_add,
    ← cokernelOnes_dotProduct (L t (p t) x),
    ← decomp_field_eq φ (p t)]

/-- Substituting $|p\rangle = |w + q \phi\rangle$ into Eq. (3.4) and using
$\mathbf{A} |\phi\rangle = 0$ yields the spatiotemporal fluctuation evolution equation
$\frac{\partial}{\partial t} |w(x, t)\rangle = \frac{1}{\varepsilon} \mathbf{A} |w(x, t)\rangle +
(\mathbb{I}_N - |\phi\rangle \langle \psi |) \mathbb{L}_t(|w + q \phi\rangle)(x)$
(Eq. (3.6), `main.tex:261-265`). -/
theorem hasDerivAt_orthogonalComponent_eq_mid {N : ℕ} {ε : ℝ}
    {W : Fin N → Fin N → ℝ} {L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → ℝ → ℝ} {φ : Fin N → ℝ}
    (hφ : switchingRateMatrix W *ᵥ φ = 0)
    (hsys : IsFastSwitchingCKSystem ε (switchingRateMatrix W) L p)
    (t x : ℝ) (i : Fin N) :
    HasDerivAt (fun s ↦ orthogonalField φ (p s) i x)
      ((1 / ε) * (switchingRateMatrix W *ᵥ (fun k ↦ orthogonalField φ (p t) k x)) i +
        (complementProjector φ *ᵥ
          L t (fun k y ↦ orthogonalField φ (p t) k y + cokernelField (p t) y * φ k) x) i) t := by
  have hpi := hsys t x i
  have hq := (hasDerivAt_cokernelComponent_eq_left φ hsys t x).mul_const (φ i)
  have hsub : HasDerivAt (fun s ↦ p s i x - cokernelField (p s) x * φ i)
      (((1 / ε) * (switchingRateMatrix W *ᵥ (fun k ↦ p t k x)) i + L t (p t) x i) -
        (cokernelOnes N ⬝ᵥ
          L t (fun k y ↦ orthogonalField φ (p t) k y + cokernelField (p t) y * φ k) x) *
            φ i) t :=
    HasDerivAt.sub hpi hq
  have hfn : (fun s ↦ p s i x - cokernelField (p s) x * φ i) =
      fun s ↦ orthogonalField φ (p s) i x := by
    ext s
    rw [orthogonalField_apply]
  rw [hfn] at hsub
  refine hsub.congr_deriv ?_
  have hAw : switchingRateMatrix W *ᵥ (fun k ↦ p t k x) =
      switchingRateMatrix W *ᵥ (fun k ↦ orthogonalField φ (p t) k x) := by
    have hvec : (fun k ↦ p t k x) =
        (fun k ↦ orthogonalField φ (p t) k x) + cokernelField (p t) x • φ := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, orthogonalField_apply]
      ring
    rw [hvec, mulVec_add, mulVec_smul, hφ, smul_zero, add_zero]
  rw [hAw, complementProjector_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    ← decomp_field_eq φ (p t)]
  ring

/-- Collecting $O(\varepsilon^{-1})$ terms in the perturbation expansion
$|w\rangle = |w_0\rangle + \varepsilon |w_1\rangle + O(\varepsilon^2)$ of Eq. (3.6) yields
$\mathbf{A} |w_0\rangle = 0$; since $\langle \psi | w_0 \rangle = 0$ and the right kernel of
$\mathbf{A}$ is one-dimensional and spanned by $|\phi\rangle$ with
$\langle \psi | \phi \rangle = 1$, it follows that $|w_0\rangle = 0$ (`main.tex:266-270`). -/
theorem leadingOrder_orthogonalComponent_eq_zero {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {φ w₀ : Fin N → ℝ}
    (hφ : IsNormalizedStationaryVec A φ)
    (hker : ∀ v : Fin N → ℝ, A *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hw₀_ker : A *ᵥ w₀ = 0)
    (hw₀_orth : cokernelOnes N ⬝ᵥ w₀ = 0) :
    w₀ = 0 := by
  obtain ⟨c, rfl⟩ := hker w₀ hw₀_ker
  rw [dotProduct_smul, hφ.2, smul_eq_mul, mul_one] at hw₀_orth
  rw [hw₀_orth, zero_smul]

private theorem tendsto_zero_of_switchingRateMatrix_mulVec_tendsto_zero {N : ℕ}
    {W : Fin N → Fin N → ℝ} {φ : Fin N → ℝ}
    (hφ : IsNormalizedStationaryVec (switchingRateMatrix W) φ)
    (hker : ∀ v : Fin N → ℝ, switchingRateMatrix W *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    {α : Type*} {F : Filter α} {w : α → Fin N → ℝ}
    (hw_orth : ∀ a, cokernelOnes N ⬝ᵥ w a = 0)
    (hAw : Filter.Tendsto (fun a ↦ switchingRateMatrix W *ᵥ w a) F (𝓝 0)) :
    Filter.Tendsto w F (𝓝 0) := by
  let Lψ : (Fin N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ cokernelOnes N ⬝ᵥ v
      map_add' := fun u v ↦ dotProduct_add (cokernelOnes N) u v
      map_smul' := fun c v ↦ by simp [dotProduct_smul] }
  let V₀ : Submodule ℝ (Fin N → ℝ) := LinearMap.ker Lψ
  let T : V₀ →ₗ[ℝ] V₀ :=
    { toFun := fun v ↦
        ⟨switchingRateMatrix W *ᵥ v.1,
          LinearMap.mem_ker.mpr (cokernelOnes_dotProduct_switchingRateMatrix_mulVec W v.1)⟩
      map_add' := fun u v ↦ by
        ext i
        simp [mulVec_add]
      map_smul' := fun c v ↦ by
        ext i
        simp [mulVec_smul] }
  have hT_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨v, hv⟩ hTv
    have hAv : switchingRateMatrix W *ᵥ v = 0 := congrArg Subtype.val hTv
    obtain ⟨c, rfl⟩ := hker v hAv
    have hv0 : cokernelOnes N ⬝ᵥ (c • φ) = 0 := hv
    rw [dotProduct_smul, hφ.2, smul_eq_mul, mul_one] at hv0
    subst hv0
    simp
  have hT_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hT_inj
  let e : V₀ ≃ₗ[ℝ] V₀ := LinearEquiv.ofBijective T ⟨hT_inj, hT_surj⟩
  have hcont : Continuous (e.symm : V₀ →ₗ[ℝ] V₀) := LinearMap.continuous_of_finiteDimensional _
  let wV : α → V₀ := fun a ↦ ⟨w a, LinearMap.mem_ker.mpr (hw_orth a)⟩
  have hTw : Filter.Tendsto (fun a ↦ T (wV a)) F (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact hAw
  have he_tend : Filter.Tendsto (fun a ↦ (e.symm : V₀ →ₗ[ℝ] V₀) (T (wV a))) F (𝓝 0) := by
    have h0 : (e.symm : V₀ →ₗ[ℝ] V₀) 0 = 0 := map_zero _
    rw [← h0]
    exact (hcont.tendsto 0).comp hTw
  have hwV_tend : Filter.Tendsto wV F (𝓝 0) := by
    refine he_tend.congr fun a ↦ ?_
    exact e.symm_apply_apply (wV a)
  exact (continuous_subtype_val.tendsto 0).comp hwV_tend

/-- Explicit $\varepsilon \to 0^+$ fast-switching collapse of the transverse fluctuation field
$|w_\varepsilon(t, x)\rangle \to 0$ derived directly from Eq. (3.6) (`main.tex:261-270`)
without assuming $\mathbf{A} |w_0\rangle = 0$ a priori: for any family of solutions
$p_\varepsilon$ of Eq. (3.4) (`IsFastSwitchingCKSystem`), if
$\mathbf{A} = \text{switchingRateMatrix } W$ has one-dimensional right kernel spanned by
$|\phi\rangle$ ($\langle \psi | \phi \rangle = 1$) and both
$\varepsilon \partial_t |w_\varepsilon\rangle \to 0$ and
$\varepsilon \mathbb{L}_t(|p_\varepsilon\rangle) \to 0$
as $\varepsilon \to 0^+$, then $\mathbf{A} |w_\varepsilon\rangle \to 0$ and hence
$|w_\varepsilon(t, \cdot, x)\rangle \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_orthogonalField_eq_zero_of_ck {N : ℕ}
    {W : Fin N → Fin N → ℝ} {L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ}
    {p : ℝ → ℝ → Fin N → ℝ → ℝ} {φ : Fin N → ℝ}
    (hφ : IsNormalizedStationaryVec (switchingRateMatrix W) φ)
    (hker : ∀ v : Fin N → ℝ, switchingRateMatrix W *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hsys : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsFastSwitchingCKSystem ε (switchingRateMatrix W) L (p ε))
    {t x : ℝ}
    (hdt : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * deriv (fun s ↦ orthogonalField φ (p ε s) i x) t)
      (𝓝[>] 0) (𝓝 0))
    (hL : ∀ i : Fin N, Filter.Tendsto (fun ε : ℝ ↦ ε * L t (p ε t) x i) (𝓝[>] 0) (𝓝 0)) :
    Filter.Tendsto (fun ε : ℝ ↦ fun i : Fin N ↦ orthogonalField φ (p ε t) i x)
      (𝓝[>] 0) (𝓝 0) := by
  have hAw : Filter.Tendsto
      (fun ε : ℝ ↦ switchingRateMatrix W *ᵥ (fun k ↦ orthogonalField φ (p ε t) k x))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro i
    have hL_vec : Filter.Tendsto (fun ε : ℝ ↦ fun k : Fin N ↦ ε * L t (p ε t) x k)
        (𝓝[>] 0) (𝓝 0) := tendsto_pi_nhds.mpr hL
    have hproj_cont : Continuous (fun v : Fin N → ℝ ↦ (complementProjector φ *ᵥ v) i) :=
      (continuous_apply i).comp
        (LinearMap.continuous_of_finiteDimensional (complementProjector φ).mulVecLin)
    have hproj_tend : Filter.Tendsto
        (fun ε : ℝ ↦ (complementProjector φ *ᵥ (fun k ↦ ε * L t (p ε t) x k)) i)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (complementProjector φ *ᵥ (0 : Fin N → ℝ)) i = 0 := by simp
      have hcomp : Filter.Tendsto
          (fun ε : ℝ ↦ (complementProjector φ *ᵥ (fun k ↦ ε * L t (p ε t) x k)) i)
          (𝓝[>] 0) (𝓝 ((complementProjector φ *ᵥ (0 : Fin N → ℝ)) i)) :=
        (hproj_cont.tendsto 0).comp hL_vec
      simpa only [h0] using hcomp
    have hdiff_tend : Filter.Tendsto
        (fun ε : ℝ ↦ ε * deriv (fun s ↦ orthogonalField φ (p ε s) i x) t -
          (complementProjector φ *ᵥ (fun k ↦ ε * L t (p ε t) x k)) i)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (hdt i).sub hproj_tend
    refine hdiff_tend.congr' ?_
    filter_upwards [hsys, self_mem_nhdsWithin] with ε hsys_ε (hε : 0 < ε)
    have hmid := (hasDerivAt_orthogonalComponent_eq_mid hφ.1 hsys_ε t x i).deriv
    have hdecomp : (fun k y ↦ orthogonalField φ (p ε t) k y + cokernelField (p ε t) y * φ k) =
        p ε t := (decomp_field_eq φ (p ε t)).symm
    rw [hdecomp] at hmid
    have hsmul : (complementProjector φ *ᵥ (fun k ↦ ε * L t (p ε t) x k)) i =
        ε * (complementProjector φ *ᵥ L t (p ε t) x) i := by
      have hvec : (fun k ↦ ε * L t (p ε t) x k) = ε • L t (p ε t) x := rfl
      rw [hvec, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, hmid, mul_add]
    have hcancel : ε * ((1 / ε) * (switchingRateMatrix W *ᵥ
        (fun k ↦ orthogonalField φ (p ε t) k x)) i) =
        (switchingRateMatrix W *ᵥ (fun k ↦ orthogonalField φ (p ε t) k x)) i := by
      field_simp [hε.ne']
    linarith
  exact tendsto_zero_of_switchingRateMatrix_mulVec_tendsto_zero hφ hker
    (fun ε ↦ cokernelOnes_dotProduct_orthogonalComponent hφ.2 (fun k ↦ p ε t k x)) hAw

/-- Derivation of $\mathbf{A} |w_0\rangle = 0$ and $|w_0\rangle = 0$ from the
$\varepsilon \to 0^+$ limit of Eq. (3.6) (`main.tex:261-270`): if a family of solutions
$p_\varepsilon$ of Eq. (3.4) has leading-order orthogonal component
$|w_\varepsilon\rangle \to |w_0\rangle$ as $\varepsilon \to 0^+$ under the fast-switching scaling
conditions of `tendsto_orthogonalField_eq_zero_of_ck`, then both $\mathbf{A} |w_0\rangle = 0$ and
$|w_0\rangle = 0$ follow directly without assuming $\mathbf{A} |w_0\rangle = 0$. -/
theorem leadingOrder_orthogonalComponent_eq_zero_of_ck {N : ℕ}
    {W : Fin N → Fin N → ℝ} {L : ℝ → (Fin N → ℝ → ℝ) → ℝ → Fin N → ℝ}
    {p : ℝ → ℝ → Fin N → ℝ → ℝ} {φ w₀ : Fin N → ℝ}
    (hφ : IsNormalizedStationaryVec (switchingRateMatrix W) φ)
    (hker : ∀ v : Fin N → ℝ, switchingRateMatrix W *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hsys : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsFastSwitchingCKSystem ε (switchingRateMatrix W) L (p ε))
    {t x : ℝ}
    (hdt : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * deriv (fun s ↦ orthogonalField φ (p ε s) i x) t)
      (𝓝[>] 0) (𝓝 0))
    (hL : ∀ i : Fin N, Filter.Tendsto (fun ε : ℝ ↦ ε * L t (p ε t) x i) (𝓝[>] 0) (𝓝 0))
    (hw₀ : Filter.Tendsto (fun ε : ℝ ↦ fun i : Fin N ↦ orthogonalField φ (p ε t) i x)
      (𝓝[>] 0) (𝓝 w₀)) :
    switchingRateMatrix W *ᵥ w₀ = 0 ∧ w₀ = 0 := by
  have hzero := tendsto_orthogonalField_eq_zero_of_ck hφ hker hsys hdt hL
  have hw₀_eq : w₀ = 0 := tendsto_nhds_unique hw₀ hzero
  exact ⟨by rw [hw₀_eq, mulVec_zero], hw₀_eq⟩

/-- Right-hand side $\langle \psi | \mathbb{L} | q \phi \rangle$ of the leading-order
multivariate Smoluchowski equation Eq. (3.7) for $q(x, \pmb{\chi}, t)$ obtained by
substituting $|w_0\rangle = 0$ into Eq. (3.5), evaluated at the certainty-equivalent delay
vector $\pmb{\chi} = (\chi_1, \dots, \chi_N)$ (`xDel`, `main.tex:272-278`). -/
noncomputable def smoluchowskiEffectiveRHS {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel φ : Fin N → ℝ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  cokernelOnes N ⬝ᵥ smoluchowskiVectorOp I γ w f xDel (fun i y ↦ φ i * q y) x

theorem smoluchowskiEffectiveRHS_def {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel φ : Fin N → ℝ) (q : ℝ → ℝ) (x : ℝ) :
    smoluchowskiEffectiveRHS I γ w f xDel φ q x =
      cokernelOnes N ⬝ᵥ smoluchowskiVectorOp I γ w f xDel (fun i y ↦ φ i * q y) x := by
  rfl

/-- When $|w\rangle = 0$, the exact co-kernel right-hand side
$\langle \psi | \mathbb{L}(|w + q \phi\rangle)$ in Eq. (3.5) reduces to the leading-order
Smoluchowski right-hand side $\langle \psi | \mathbb{L}(|q \phi\rangle)$ in
Eq. (3.7) (`main.tex:272-278`). -/
theorem left_rhs_at_zero_orthogonalComponent_eq_smoluchowskiEffectiveRHS {N : ℕ}
    (I γ w : ℝ) (f : ℝ → ℝ) (xDel φ : Fin N → ℝ) (q : ℝ → ℝ) (x : ℝ) :
    cokernelOnes N ⬝ᵥ
      smoluchowskiVectorOp I γ w f xDel (fun i y ↦ (0 : Fin N → ℝ → ℝ) i y + q y * φ i) x =
    smoluchowskiEffectiveRHS I γ w f xDel φ q x := by
  rw [smoluchowskiEffectiveRHS_def]
  congr 1
  ext i
  simp [mul_comm]

/-- End-to-end derivation of Eq. (3.7) from the spatiotemporal fast-switching PDE
Eq. (3.4) with the concrete transport operator `smoluchowskiVectorOp` (`main.tex:214-278`):
whenever the transverse fluctuation field $|w(\cdot, t)\rangle$ vanishes at time $t$, the total
probability density $q(x, \pmb{\chi}, t) = \langle \psi | p(x, \pmb{\chi}, t) \rangle$ satisfies
$\frac{\partial q}{\partial t}(x, \pmb{\chi}, t) =
\langle \psi | \mathbb{L}_t | q(\cdot, \pmb{\chi}, t) \phi \rangle(x)$. -/
theorem hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero {N : ℕ}
    {ε I γ w : ℝ} {f : ℝ → ℝ} {W : Fin N → Fin N → ℝ} {xDel : ℝ → Fin N → ℝ}
    {p : ℝ → Fin N → ℝ → ℝ} (φ : Fin N → ℝ)
    (hsys : IsFastSwitchingCKSystem ε (switchingRateMatrix W)
      (fun t ↦ smoluchowskiVectorOp I γ w f (xDel t)) p)
    {t : ℝ} (hw : ∀ i y, orthogonalField φ (p t) i y = 0) (x : ℝ) :
    HasDerivAt (fun s ↦ cokernelField (p s) x)
      (smoluchowskiEffectiveRHS I γ w f (xDel t) φ (cokernelField (p t)) x) t := by
  have hleft := hasDerivAt_cokernelComponent_eq_left φ hsys t x
  refine hleft.congr_deriv ?_
  have hfield : (fun i y ↦ orthogonalField φ (p t) i y + cokernelField (p t) y * φ i) =
      fun i y ↦ (0 : Fin N → ℝ → ℝ) i y + cokernelField (p t) y * φ i := by
    ext i y
    rw [hw i y]
    rfl
  rw [hfield, left_rhs_at_zero_orthogonalComponent_eq_smoluchowskiEffectiveRHS]

/-- Explicit expansion of the leading-order multivariate Smoluchowski equation
Eq. (3.7) for $q(x, \pmb{\chi}, t)$:
$\langle \psi | \mathbb{L} | q \phi \rangle = \sum_{i=1}^N \phi_i \mathbb{L}_i(q)(x)$
with certainty-equivalent delayed variables $\chi_i$ (`xDel i`, `main.tex:273-278`). -/
theorem smoluchowskiEffectiveRHS_eq_sum {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel φ : Fin N → ℝ) (q : ℝ → ℝ) (x : ℝ) :
    smoluchowskiEffectiveRHS I γ w f xDel φ q x =
      ∑ i : Fin N, φ i * smoluchowskiFluxOp I γ w f (xDel i) q x := by
  rw [smoluchowskiEffectiveRHS_def, cokernelOnes_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smoluchowskiVectorOp_apply, smoluchowskiFluxOp_const_mul]

/-- When $\langle \psi | \phi \rangle = \sum_{i=1}^N \phi_i = 1$ and $q(\cdot, \pmb{\chi}, t)$
is differentiable at $x$, the leading-order Smoluchowski right-hand side Eq. (3.7)
equals the divergence of a single effective probability flux with weighted drift
$I - \gamma x - w \sum_{i=1}^N \phi_i f(\chi_i)$ (`main.tex:273-278`). -/
theorem smoluchowskiEffectiveRHS_eq_flux {N : ℕ} (I γ w : ℝ) (f : ℝ → ℝ)
    (xDel : Fin N → ℝ) {φ : Fin N → ℝ} (hφ : cokernelOnes N ⬝ᵥ φ = 1)
    {q : ℝ → ℝ} {x : ℝ} (hq : DifferentiableAt ℝ q x) :
    smoluchowskiEffectiveRHS I γ w f xDel φ q x =
      -deriv (fun y : ℝ ↦ (I - γ * y - w * ∑ i : Fin N, φ i * f (xDel i)) * q y) x := by
  rw [cokernelOnes_dotProduct] at hφ
  rw [smoluchowskiEffectiveRHS_eq_sum]
  have hterm : ∀ i : Fin N,
      φ i * smoluchowskiFluxOp I γ w f (xDel i) q x =
        φ i * (γ * q x - (I - γ * x) * deriv q x) +
          w * (φ i * f (xDel i)) * deriv q x := by
    intro i
    rw [smoluchowskiFluxOp_eq_of_differentiableAt I γ w f (xDel i) hq, dnfDrift_apply]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hφ, one_mul]
  have hdrift : HasDerivAt
      (fun y : ℝ ↦ I - γ * y - w * ∑ i : Fin N, φ i * f (xDel i)) (-γ) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ I - γ * y) (0 - γ * 1) x :=
      HasDerivAt.sub (hasDerivAt_const x I) ((hasDerivAt_id' x).const_mul γ)
    have h2 : HasDerivAt
        (fun y : ℝ ↦ I - γ * y - w * ∑ i : Fin N, φ i * f (xDel i)) (0 - γ * 1 - 0) x :=
      HasDerivAt.sub h1 (hasDerivAt_const x (w * ∑ i : Fin N, φ i * f (xDel i)))
    refine h2.congr_deriv ?_
    ring
  have hprod := (hdrift.mul hq.hasDerivAt).deriv
  have hfun : (fun y : ℝ ↦ (I - γ * y - w * ∑ i : Fin N, φ i * f (xDel i)) * q y) =
      ((fun y : ℝ ↦ I - γ * y - w * ∑ i : Fin N, φ i * f (xDel i)) * q) := rfl
  rw [hfun, hprod]
  ring

/-- Multivariate Smoluchowski equation Eq. (3.7) (`main.tex:273-278`) for
$q(x, \pmb{\chi}, t) = \langle \psi | p(x, \pmb{\chi}, t) \rangle$ at fixed certainty-equivalent
delay vector $\pmb{\chi} = (\chi_1, \dots, \chi_N)$: whenever the fast-switching Chapman-Kolmogorov
system Eq. (3.4) holds for `smoluchowskiVectorOp I γ w f χ` and the transverse fluctuation
field $|w(\cdot, \pmb{\chi}, t)\rangle$ vanishes at time $t$,
$\frac{\partial q}{\partial t}(x, \pmb{\chi}, t) =
\sum_{i=1}^N \phi_i \mathbb{L}_i(q(\cdot, \pmb{\chi}, t))(x)$. -/
theorem hasDerivAt_cokernelField_smoluchowski_sum_of_orthogonalField_eq_zero {N : ℕ}
    {ε I γ w : ℝ} {f : ℝ → ℝ} {W : Fin N → Fin N → ℝ} {χ : Fin N → ℝ}
    {p : ℝ → Fin N → ℝ → (Fin N → ℝ) → ℝ} (φ : Fin N → ℝ)
    (hsys : IsFastSwitchingCKSystem ε (switchingRateMatrix W)
      (fun _ ↦ smoluchowskiVectorOp I γ w f χ) (fun s i y ↦ p s i y χ))
    {t : ℝ} (hw : ∀ i y, orthogonalField φ (fun k z ↦ p t k z χ) i y = 0) (x : ℝ) :
    HasDerivAt (fun s ↦ cokernelField (fun i y ↦ p s i y χ) x)
      (∑ i : Fin N,
        φ i * smoluchowskiFluxOp I γ w f (χ i) (fun y ↦ cokernelField (fun k z ↦ p t k z χ) y) x)
      t := by
  have hsm := hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero φ hsys hw x
  rwa [smoluchowskiEffectiveRHS_eq_sum] at hsm

private theorem tendsto_finset_sum_real {α ι : Type*} {F : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) F (𝓝 (l i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) F (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Explicit $\varepsilon \to 0^+$ asymptotic derivation of the multivariate Smoluchowski equation
Eq. (3.7) (`main.tex:272-284`) without assuming $|w_\varepsilon\rangle = 0$: for a
family of solutions $p_\varepsilon$ of Eq. (3.4) with spatial operator `smoluchowskiVectorOp`,
under the fast-switching scaling conditions of `tendsto_orthogonalField_eq_zero_of_ck` and
$\partial_x |w_\varepsilon(t, x)\rangle \to 0$, both $|w_\varepsilon(t, \cdot, x)\rangle \to 0$ and
the Smoluchowski PDE residual
$\frac{\partial q_\varepsilon}{\partial t}(t, x) -
\langle \psi | \mathbb{L}_t | q_\varepsilon(\cdot, t) \phi \rangle(x)$
converge to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_deriv_cokernelField_sub_smoluchowski_zero {N : ℕ}
    {I γ w : ℝ} {f : ℝ → ℝ} {W : Fin N → Fin N → ℝ} {xDel : ℝ → Fin N → ℝ}
    {p : ℝ → ℝ → Fin N → ℝ → ℝ} {φ : Fin N → ℝ}
    (hφ : IsNormalizedStationaryVec (switchingRateMatrix W) φ)
    (hker : ∀ v : Fin N → ℝ, switchingRateMatrix W *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hsys : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsFastSwitchingCKSystem ε (switchingRateMatrix W)
        (fun t ↦ smoluchowskiVectorOp I γ w f (xDel t)) (p ε))
    {t x : ℝ}
    (hdiff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin N, DifferentiableAt ℝ (p ε t i) x)
    (hdt : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * deriv (fun s ↦ orthogonalField φ (p ε s) i x) t)
      (𝓝[>] 0) (𝓝 0))
    (hL : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * smoluchowskiVectorOp I γ w f (xDel t) (p ε t) x i)
      (𝓝[>] 0) (𝓝 0))
    (hdx_w : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ deriv (fun y ↦ orthogonalField φ (p ε t) i y) x)
      (𝓝[>] 0) (𝓝 0)) :
    Filter.Tendsto (fun ε : ℝ ↦ fun i : Fin N ↦ orthogonalField φ (p ε t) i x) (𝓝[>] 0) (𝓝 0) ∧
      Filter.Tendsto
        (fun ε : ℝ ↦ deriv (fun s ↦ cokernelField (p ε s) x) t -
          smoluchowskiEffectiveRHS I γ w f (xDel t) φ (cokernelField (p ε t)) x)
        (𝓝[>] 0) (𝓝 0) := by
  have hw_tend := tendsto_orthogonalField_eq_zero_of_ck hφ hker hsys hdt hL
  refine ⟨hw_tend, ?_⟩
  have hterm_tend : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ γ * orthogonalField φ (p ε t) i x -
        dnfDrift I γ w f x (xDel t i) * deriv (fun y ↦ orthogonalField φ (p ε t) i y) x)
      (𝓝[>] 0) (𝓝 0) := by
    intro i
    have hw_i : Filter.Tendsto (fun ε : ℝ ↦ orthogonalField φ (p ε t) i x) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_pi_nhds.mp hw_tend) i
    simpa using (hw_i.const_mul γ).sub ((hdx_w i).const_mul (dnfDrift I γ w f x (xDel t i)))
  have hsum_tend : Filter.Tendsto
      (fun ε : ℝ ↦ ∑ i : Fin N, (γ * orthogonalField φ (p ε t) i x -
        dnfDrift I γ w f x (xDel t i) * deriv (fun y ↦ orthogonalField φ (p ε t) i y) x))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum_real Finset.univ fun i _ ↦ hterm_tend i
  refine hsum_tend.congr' ?_
  filter_upwards [hsys, hdiff] with ε hsys_ε hdiff_ε
  have hleft := (hasDerivAt_cokernelComponent_eq_left φ hsys_ε t x).deriv
  have hq_diff : DifferentiableAt ℝ (cokernelField (p ε t)) x := by
    have hfun : cokernelField (p ε t) = fun y ↦ ∑ i : Fin N, p ε t i y := by
      ext y; exact cokernelField_apply (p ε t) y
    rw [hfun]
    exact DifferentiableAt.fun_sum fun i _ ↦ hdiff_ε i
  have hw_diff : ∀ i : Fin N, DifferentiableAt ℝ (fun y ↦ orthogonalField φ (p ε t) i y) x := by
    intro i
    have hfun : (fun y ↦ orthogonalField φ (p ε t) i y) =
        fun y ↦ p ε t i y - cokernelField (p ε t) y * φ i := by
      ext y; exact orthogonalField_apply φ (p ε t) i y
    rw [hfun]
    exact (hdiff_ε i).sub (hq_diff.mul_const (φ i))
  rw [hleft, cokernelOnes_dotProduct, smoluchowskiEffectiveRHS_eq_sum]
  have hsplit : ∀ i : Fin N,
      smoluchowskiVectorOp I γ w f (xDel t)
        (fun j y ↦ orthogonalField φ (p ε t) j y + cokernelField (p ε t) y * φ j) x i =
      (γ * orthogonalField φ (p ε t) i x -
        dnfDrift I γ w f x (xDel t i) * deriv (fun y ↦ orthogonalField φ (p ε t) i y) x) +
      φ i * smoluchowskiFluxOp I γ w f (xDel t i) (cokernelField (p ε t)) x := by
    intro i
    rw [smoluchowskiVectorOp_apply]
    have hq_mul : (fun y ↦ cokernelField (p ε t) y * φ i) =
        fun y ↦ φ i * cokernelField (p ε t) y := by
      ext y; ring
    have hadd : smoluchowskiFluxOp I γ w f (xDel t i)
        (fun y ↦ orthogonalField φ (p ε t) i y + cokernelField (p ε t) y * φ i) x =
        smoluchowskiFluxOp I γ w f (xDel t i) (fun y ↦ orthogonalField φ (p ε t) i y) x +
          smoluchowskiFluxOp I γ w f (xDel t i) (fun y ↦ cokernelField (p ε t) y * φ i) x :=
      smoluchowskiFluxOp_add I γ w f (xDel t i) (hw_diff i) (hq_diff.mul_const (φ i))
    rw [hadd, hq_mul, smoluchowskiFluxOp_const_mul,
      smoluchowskiFluxOp_eq_of_differentiableAt I γ w f (xDel t i) (hw_diff i)]
  simp_rw [hsplit, Finset.sum_add_distrib]
  ring

/-- Convergence of the time derivative $\frac{\partial q_\varepsilon}{\partial t}(t, x)$ to the
Smoluchowski right-hand side $\langle \psi | \mathbb{L}_t | q_0 \phi \rangle(x)$
(Eq. (3.7), `main.tex:272-284`) as $\varepsilon \to 0^+$ when
$q_\varepsilon(t, \cdot)$ converges to a differentiable density $q_0$ at $x$ in $C^1$. -/
theorem tendsto_deriv_cokernelField_smoluchowski {N : ℕ}
    {I γ w : ℝ} {f : ℝ → ℝ} {W : Fin N → Fin N → ℝ} {xDel : ℝ → Fin N → ℝ}
    {p : ℝ → ℝ → Fin N → ℝ → ℝ} {φ : Fin N → ℝ} {q₀ : ℝ → ℝ}
    (hφ : IsNormalizedStationaryVec (switchingRateMatrix W) φ)
    (hker : ∀ v : Fin N → ℝ, switchingRateMatrix W *ᵥ v = 0 → ∃ c : ℝ, v = c • φ)
    (hsys : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsFastSwitchingCKSystem ε (switchingRateMatrix W)
        (fun t ↦ smoluchowskiVectorOp I γ w f (xDel t)) (p ε))
    {t x : ℝ}
    (hdiff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : Fin N, DifferentiableAt ℝ (p ε t i) x)
    (hdt : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * deriv (fun s ↦ orthogonalField φ (p ε s) i x) t)
      (𝓝[>] 0) (𝓝 0))
    (hL : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ ε * smoluchowskiVectorOp I γ w f (xDel t) (p ε t) x i)
      (𝓝[>] 0) (𝓝 0))
    (hdx_w : ∀ i : Fin N, Filter.Tendsto
      (fun ε : ℝ ↦ deriv (fun y ↦ orthogonalField φ (p ε t) i y) x)
      (𝓝[>] 0) (𝓝 0))
    (hq₀ : DifferentiableAt ℝ q₀ x)
    (hq_val : Filter.Tendsto (fun ε : ℝ ↦ cokernelField (p ε t) x) (𝓝[>] 0) (𝓝 (q₀ x)))
    (hq_deriv : Filter.Tendsto (fun ε : ℝ ↦ deriv (cokernelField (p ε t)) x) (𝓝[>] 0)
      (𝓝 (deriv q₀ x))) :
    Filter.Tendsto (fun ε : ℝ ↦ deriv (fun s ↦ cokernelField (p ε s) x) t) (𝓝[>] 0)
      (𝓝 (smoluchowskiEffectiveRHS I γ w f (xDel t) φ q₀ x)) := by
  have hres := (tendsto_deriv_cokernelField_sub_smoluchowski_zero hφ hker hsys hdiff hdt hL hdx_w).2
  have hrhs_tend : Filter.Tendsto
      (fun ε : ℝ ↦ smoluchowskiEffectiveRHS I γ w f (xDel t) φ (cokernelField (p ε t)) x)
      (𝓝[>] 0) (𝓝 (smoluchowskiEffectiveRHS I γ w f (xDel t) φ q₀ x)) := by
    have hterm : ∀ i : Fin N, Filter.Tendsto
        (fun ε : ℝ ↦ φ i * (γ * cokernelField (p ε t) x -
          dnfDrift I γ w f x (xDel t i) * deriv (cokernelField (p ε t)) x))
        (𝓝[>] 0)
        (𝓝 (φ i * (γ * q₀ x - dnfDrift I γ w f x (xDel t i) * deriv q₀ x))) := by
      intro i
      exact ((hq_val.const_mul γ).sub
        (hq_deriv.const_mul (dnfDrift I γ w f x (xDel t i)))).const_mul (φ i)
    have hsum : Filter.Tendsto
        (fun ε : ℝ ↦ ∑ i : Fin N, φ i * (γ * cokernelField (p ε t) x -
          dnfDrift I γ w f x (xDel t i) * deriv (cokernelField (p ε t)) x))
        (𝓝[>] 0)
        (𝓝 (∑ i : Fin N, φ i * (γ * q₀ x - dnfDrift I γ w f x (xDel t i) * deriv q₀ x))) :=
      tendsto_finset_sum_real Finset.univ fun i _ ↦ hterm i
    have hlim_eq : (∑ i : Fin N, φ i * (γ * q₀ x - dnfDrift I γ w f x (xDel t i) * deriv q₀ x)) =
        smoluchowskiEffectiveRHS I γ w f (xDel t) φ q₀ x := by
      rw [smoluchowskiEffectiveRHS_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smoluchowskiFluxOp_eq_of_differentiableAt I γ w f (xDel t i) hq₀]
    rw [hlim_eq] at hsum
    refine hsum.congr' ?_
    filter_upwards [hdiff] with ε hdiff_ε
    have hq_diff : DifferentiableAt ℝ (cokernelField (p ε t)) x := by
      have hfun : cokernelField (p ε t) = fun y ↦ ∑ i : Fin N, p ε t i y := by
        ext y; exact cokernelField_apply (p ε t) y
      rw [hfun]
      exact DifferentiableAt.fun_sum fun i _ ↦ hdiff_ε i
    rw [smoluchowskiEffectiveRHS_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smoluchowskiFluxOp_eq_of_differentiableAt I γ w f (xDel t i) hq_diff]
  simpa using hres.add hrhs_tend

/-- Non-degenerate joint-hypothesis witness for `IsFastSwitchingCKSystem` in the two-state
Markov switching system with off-diagonal rates $\alpha, \beta > 0$ (`main.tex:214-249`): there
exists an exact solution $p(t, i, x)$ whose orthogonal fluctuation component $|w(0, 0)\rangle$ is
nonzero. -/
theorem exists_isFastSwitchingCKSystem_twoState_witness
    {I γ w K α β ε : ℝ} {n : ℕ} (hα : 0 < α) (hβ : 0 < β)
    (xDel : ℝ → Fin 2 → ℝ) :
    ∃ p : ℝ → Fin 2 → ℝ → ℝ,
      IsFastSwitchingCKSystem ε (switchingRateMatrix (twoStatePropensity α β))
        (fun t ↦ smoluchowskiVectorOp I γ w (hillFunction K n) (xDel t)) p ∧
      orthogonalField (fun i ↦ if i = 0 then β / (α + β) else α / (α + β)) (p 0) 0 0 ≠ 0 := by
  have hsum_pos : 0 < α + β := add_pos hα hβ
  let φ : Fin 2 → ℝ := fun i ↦ if i = 0 then β / (α + β) else α / (α + β)
  let v : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else -1
  have hφ0 : φ 0 = β / (α + β) := rfl
  have hφ1 : φ 1 = α / (α + β) := rfl
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = -1 := rfl
  let p : ℝ → Fin 2 → ℝ → ℝ :=
    fun t i _ ↦ φ i * Real.exp (γ * t) + v i * Real.exp ((γ - (α + β) / ε) * t)
  refine ⟨p, ?_, ?_⟩
  · rw [isFastSwitchingCKSystem_iff]
    intro t x i
    have hconst : DifferentiableAt ℝ (p t i) x := differentiableAt_const _
    have hL : smoluchowskiVectorOp I γ w (hillFunction K n) (xDel t) (p t) x i =
        γ * p t i x := by
      rw [smoluchowskiVectorOp_apply,
        smoluchowskiFluxOp_eq_of_differentiableAt I γ w (hillFunction K n) (xDel t i) hconst]
      have hdz : deriv (p t i) x = 0 := deriv_const x _
      rw [hdz, mul_zero, sub_zero]
    have hA : (switchingRateMatrix (twoStatePropensity α β) *ᵥ (fun k ↦ p t k x)) i =
        -(α + β) * v i * Real.exp ((γ - (α + β) / ε) * t) := by
      rw [switchingRateMatrix_mulVec_apply]
      have hp0 : p t 0 x =
          β / (α + β) * Real.exp (γ * t) + Real.exp ((γ - (α + β) / ε) * t) := by
        change φ 0 * Real.exp (γ * t) + v 0 * Real.exp ((γ - (α + β) / ε) * t) = _
        rw [hφ0, hv0]
        ring
      have hp1 : p t 1 x =
          α / (α + β) * Real.exp (γ * t) - Real.exp ((γ - (α + β) / ε) * t) := by
        change φ 1 * Real.exp (γ * t) + v 1 * Real.exp ((γ - (α + β) / ε) * t) = _
        rw [hφ1, hv1]
        ring
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [masterRHS_twoState_zero, hp0, hp1, hv0]
        ring
      · have hi1 : i = 1 :=
          Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega)
        subst hi1
        rw [masterRHS_twoState_one, hp0, hp1, hv1]
        ring
    have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ * s) γ t :=
        ((hasDerivAt_id' t).const_mul γ).congr_deriv (mul_one γ)
      exact hlin.exp.congr_deriv (mul_comm _ _)
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp ((γ - (α + β) / ε) * s))
        ((γ - (α + β) / ε) * Real.exp ((γ - (α + β) / ε) * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (γ - (α + β) / ε) * s) (γ - (α + β) / ε) t :=
        ((hasDerivAt_id' t).const_mul (γ - (α + β) / ε)).congr_deriv
          (mul_one (γ - (α + β) / ε))
      exact hlin.exp.congr_deriv (mul_comm _ _)
    have hderiv : HasDerivAt (fun s : ℝ ↦ p s i x)
        (φ i * (γ * Real.exp (γ * t)) +
          v i * ((γ - (α + β) / ε) * Real.exp ((γ - (α + β) / ε) * t))) t :=
      (hexp1.const_mul (φ i)).add (hexp2.const_mul (v i))
    refine hderiv.congr_deriv ?_
    rw [hL, hA]
    change φ i * (γ * Real.exp (γ * t)) +
        v i * ((γ - (α + β) / ε) * Real.exp ((γ - (α + β) / ε) * t)) =
      (1 / ε) * (-(α + β) * v i * Real.exp ((γ - (α + β) / ε) * t)) +
        γ * (φ i * Real.exp (γ * t) + v i * Real.exp ((γ - (α + β) / ε) * t))
    ring
  · have hp0_zero : p 0 0 0 = β / (α + β) + 1 := by
      change φ 0 * Real.exp (γ * 0) + v 0 * Real.exp ((γ - (α + β) / ε) * 0) = _
      rw [hφ0, hv0, mul_zero, mul_zero, Real.exp_zero]
      ring
    have hp1_zero : p 0 1 0 = α / (α + β) - 1 := by
      change φ 1 * Real.exp (γ * 0) + v 1 * Real.exp ((γ - (α + β) / ε) * 0) = _
      rw [hφ1, hv1, mul_zero, mul_zero, Real.exp_zero]
      ring
    have hsum_q : cokernelField (p 0) 0 = 1 := by
      rw [cokernelField_apply, Fin.sum_univ_two, hp0_zero, hp1_zero]
      have hfrac : β / (α + β) + α / (α + β) = 1 := by
        rw [← add_div, add_comm, div_self hsum_pos.ne']
      linarith
    rw [orthogonalField_apply, hsum_q, one_mul]
    change p 0 0 0 - φ 0 ≠ 0
    rw [hp0_zero, hφ0]
    have hdiff : β / (α + β) + 1 - β / (α + β) = 1 := by ring
    rw [hdiff]
    exact one_ne_zero

/-- Non-degenerate joint-hypothesis witness for
`hasDerivAt_cokernelField_smoluchowski_of_orthogonalField_eq_zero` in the two-state Markov
switching system with off-diagonal rates $\alpha, \beta > 0$ (`main.tex:272-278`): there exists
an exact solution $p(t, i, x)$ whose orthogonal fluctuation field vanishes identically while its
total density $q(0, 0) = \langle \psi | p(0, 0) \rangle$ is nonzero. -/
theorem exists_smoluchowski_limit_twoState_witness
    {I γ w K α β ε : ℝ} {n : ℕ} (hα : 0 < α) (hβ : 0 < β) (xDel : ℝ → Fin 2 → ℝ) :
    ∃ p : ℝ → Fin 2 → ℝ → ℝ,
      IsFastSwitchingCKSystem ε (switchingRateMatrix (twoStatePropensity α β))
        (fun t ↦ smoluchowskiVectorOp I γ w (hillFunction K n) (xDel t)) p ∧
      (∀ t i y,
        orthogonalField (fun j ↦ if j = 0 then β / (α + β) else α / (α + β)) (p t) i y = 0) ∧
      cokernelField (p 0) 0 ≠ 0 := by
  have hsum_pos : 0 < α + β := add_pos hα hβ
  let φ : Fin 2 → ℝ := fun j ↦ if j = 0 then β / (α + β) else α / (α + β)
  have hφ0 : φ 0 = β / (α + β) := rfl
  have hφ1 : φ 1 = α / (α + β) := rfl
  let p : ℝ → Fin 2 → ℝ → ℝ := fun t i _ ↦ φ i * Real.exp (γ * t)
  have hcok : ∀ t y : ℝ, cokernelField (p t) y = Real.exp (γ * t) := by
    intro t y
    rw [cokernelField_apply, Fin.sum_univ_two]
    have hp0 : p t 0 y = β / (α + β) * Real.exp (γ * t) := by
      change φ 0 * Real.exp (γ * t) = _
      rw [hφ0]
    have hp1 : p t 1 y = α / (α + β) * Real.exp (γ * t) := by
      change φ 1 * Real.exp (γ * t) = _
      rw [hφ1]
    have hfrac : β / (α + β) + α / (α + β) = 1 := by
      rw [← add_div, add_comm, div_self hsum_pos.ne']
    rw [hp0, hp1, ← add_mul, hfrac, one_mul]
  refine ⟨p, ?_, ?_, ?_⟩
  · rw [isFastSwitchingCKSystem_iff]
    intro t x i
    have hconst : DifferentiableAt ℝ (p t i) x := differentiableAt_const _
    have hL : smoluchowskiVectorOp I γ w (hillFunction K n) (xDel t) (p t) x i =
        γ * p t i x := by
      rw [smoluchowskiVectorOp_apply,
        smoluchowskiFluxOp_eq_of_differentiableAt I γ w (hillFunction K n) (xDel t i) hconst]
      have hdz : deriv (p t i) x = 0 := deriv_const x _
      rw [hdz, mul_zero, sub_zero]
    have hA : (switchingRateMatrix (twoStatePropensity α β) *ᵥ (fun k ↦ p t k x)) i = 0 := by
      rw [switchingRateMatrix_mulVec_apply]
      have hp0 : p t 0 x = β / (α + β) * Real.exp (γ * t) := by
        change φ 0 * Real.exp (γ * t) = _
        rw [hφ0]
      have hp1 : p t 1 x = α / (α + β) * Real.exp (γ * t) := by
        change φ 1 * Real.exp (γ * t) = _
        rw [hφ1]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [masterRHS_twoState_zero, hp0, hp1]
        ring
      · have hi1 : i = 1 :=
          Fin.ext (by have := i.isLt; have : i.val ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega)
        subst hi1
        rw [masterRHS_twoState_one, hp0, hp1]
        ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ γ * s) γ t :=
        ((hasDerivAt_id' t).const_mul γ).congr_deriv (mul_one γ)
      exact hlin.exp.congr_deriv (mul_comm _ _)
    have hderiv : HasDerivAt (fun s : ℝ ↦ p s i x) (φ i * (γ * Real.exp (γ * t))) t :=
      hexp.const_mul (φ i)
    refine hderiv.congr_deriv ?_
    rw [hL, hA, mul_zero, zero_add]
    change φ i * (γ * Real.exp (γ * t)) = γ * (φ i * Real.exp (γ * t))
    ring
  · intro t i y
    rw [orthogonalField_apply, hcok t y]
    change p t i y - Real.exp (γ * t) * φ i = 0
    have hpi : p t i y = φ i * Real.exp (γ * t) := rfl
    rw [hpi]
    ring
  · rw [hcok 0 0, mul_zero, Real.exp_zero]
    exact one_ne_zero

end Papers.arxiv_2302_04754

end
