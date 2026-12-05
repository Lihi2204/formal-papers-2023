module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Coombes, Mustafa Sayli, Rüdiger
   Thul, Rachel Nicks, Mason A Porter, Yi Ming Lai, "Oscillatory Networks: Insights from
   Piecewise-Linear Modeling", arXiv:2308.09655v1, https://arxiv.org/abs/2308.09655v1, DOI:
   https://doi.org/10.1137/22m1534365. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Dynamics.PiecewiseLinear.MasterStability
public import PaperLib.Dynamics.PiecewiseLinear.Saltation

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Strongly Coupled Spiking Neural, Neural-Mass, and Cardiac Alternans Networks

Lean 4 formalization under standard Lean axioms of Sections 6.5–6.7 of Stephen Coombes,
Mustafa Şayli, Rüdiger Thul, Rachel Nicks, Mason A. Porter, and Yi Ming Lai, *Oscillatory
networks: Insights from piecewise-linear modeling*, `arXiv:2308.09655`
(`SIAMRevMaintex-arxiv.tex`):

1. **Section 6.5 — Synaptically coupled spiking planar IF neural networks**: $\alpha$-synapse
   second-order linear filter, 4D state space $(v, w, s, u)^{\top} \in \mathbb{R}^4$ with reset
   $\mathcal{J}$ and coupling $\mathcal{H}$, Fréchet derivatives
   $D\mathcal{J} = \mathrm{diag}(0, 1, 1, 1)$ and $D\mathcal{H} = E_{0,2}$, explicit $4 \times 4$
   saltation matrix and determinant, tonic-orbit threshold and reset closing equations, tonic MSF
   monodromy $\Psi(\beta) = S(T)\exp(T(A_2 + \beta D\mathcal{H}))$, and balanced symmetric
   circulant ring synchrony and spectral symmetry.
2. **Section 6.6 — PWL Wilson–Cowan neural-mass networks**: continuous ramp $F_\epsilon$ with
   bounds and piecewise derivatives, row-sum synchronous reduction, exponentially decaying ring
   matrices, transformation $Y = \mathcal{W} X + C$, simultaneous modal block-diagonalization into
   $N$ decoupled $2 \times 2$ blocks $A_p + \Lambda_p J D$, $S = I$, and 8-piece monodromy
   $\Psi_p$.
3. **Section 6.7 — Subcellular cardiac calcium alternans in coupled CRU networks**:
   $5N$-dimensional voltage-clamped CRU network with $\Delta$-periodic drive
   $F(t) = \mathbf{1}_N \otimes v(t)$, Laplacian synchronous reduction, drive cancellation,
   5D modal equations $\dot{\xi}_l = (A_i - \lambda_l H)\xi_l$, and $m$-piece
   continuous-switching monodromy $\Psi(\lambda_l)$.

## Main declarations

- **Section 6.5**: `alphaSynapseS`, `alphaSynapseS_zero`, `alphaSynapseU`, `alphaSynapseU_zero`,
  `hasDerivAt_alphaSynapseS`, `hasDerivAt_alphaSynapseU`, `alphaSynapse_ode`, `spikingIFA`,
  `spikingIFB`, `spikingIFField`, `hasDerivAt_spikingIFField_of_alphaSynapse`, `spikingIFReset`,
  `spikingIFCouplingH`, `spikingIFCouplingDH`, `spikingIFCouplingDH_apply`,
  `spikingIFCouplingDH_mulVec`, `hasFDerivAt_spikingIFReset`, `hasFDerivAt_spikingIFCouplingH`,
  `spikingIFSaltationExplicit`, `spikingIF_saltationMatrix_eq`, `spikingIF_tonic_periodic_iff`,
  `spikingIFMonodromy`, `spikingIF_network_monodromy_blockDiag`,
  `spikingIF_network_sync_balanced`, `spikingIF_balanced_ring_spectrum`, `spikingIFRingProfile`,
  `spikingIFRingProfile_apply`, `spikingIFBalanceParam`, `spikingIFBalanceParam_def`,
  `spikingIFRingProfile_symm`, `spikingIFRingProfile_sum_eq_zero_iff`,
  `spikingIFRingProfile_balanced_spectrum`, `spikingIFRingProfile_odd31_spectrum`,
  `exists_spikingIF_saltation_and_ring_witness`.
- **Section 6.6**: `wilsonCowanRate`, `continuous_wilsonCowanRate`, `wilsonCowanRate_bounds`,
  `hasDerivAt_wilsonCowanRate_neg`, `hasDerivAt_wilsonCowanRate_Ioo`,
  `hasDerivAt_wilsonCowanRate_gt`, `wilsonCowanSingleRHS`, `wilsonCowanNetworkRHS`,
  `wilsonCowanNetworkRHS_sync`, `wc_saltation_eq_one`, `SimpleGraph.cycleDist`, `wcRingProfile`,
  `wcRingMatrix`, `wcRingMatrix_apply`, `wcRingMatrix_properties`,
  `wcRingMatrix_mulVec_circulantEigvec`,
  `wcBlockW`, `wcTimeScaleJ`, `wcBlockJ`, `wcInputC`, `wcBlockA`, `hasDerivAt_wcTransformedY`,
  `wcSyncY_eq`, `wcModeLambda`, `wcModeA`, `wcBlockW_conj_blockDiag`, `wcBlockA_conj_blockDiag`,
  `wcVariational_conj_deltaZ`, `wcVariational_conj_blockDiag`, `wcProjPlus`, `wcProjMinus`,
  `wcModeAPlus`, `wcModeAMinus`, `wcModeMonodromy`, `wcNetworkMonodromy_eight_conj_blockDiag`,
  `exists_wilsonCowan_fig14_modal_witness`.
- **Section 6.7**: `cardiacSingleRHS`, `cardiacDrive`, `periodic_cardiacDrive`,
  `cardiacNetworkGeneralRHS`, `cardiacNetworkGeneralRHS_neg_H`, `cardiacSyncPieceRHS`,
  `cardiac_kronecker_laplacian_sync_eq_zero`, `cardiacSyncPieceRHS_sync`,
  `hasDerivAt_cardiacSyncPiece_sync`, `cardiacSyncPieceRHS_sub_sync`,
  `cardiac_variational_modal_decoupling`, `hasDerivAt_cardiac_modal_component`,
  `cardiacSyncPieceRHSLiteral`, `cardiacSyncPieceRHSLiteral_def`,
  `erratum_cardiac_general_network_sign`, `cardiac_saltation_eq_one`, `cardiacModeMonodromy`,
  `cardiac_monodromy_blockDiag`, `det_cardiac_network_monodromy`,
  `exists_cardiac_cru_msf_witness`.

## Source correspondence

`SIAMRevMaintex-arxiv.tex` (`\label{sec:strongly}`,
lines 1639–2003):
- Section 6.5 (`\label{history}`, `\label{Gamma1}`, `\label{Fig:MSFIF}`, `\label{Fig:pwlIFsim}`,
  lines 1639–1750, including the Mexican-hat ring profile and balance condition on lines
  1707–1709 and Fig. 12 parameters $N = 31$, $d = 3$ on line 1745).
- Section 6.6 (`\label{eq:WC}`, `\label{pwlrate}`, `\label{eq:WCnetwork}`, `\label{eq:WCN_dY}`,
  `\label{eq:perturbN}`, `\label{deltaZ}`, `\label{cool}`, `\label{eq:Gamma}`,
  `\label{Fig:PWLSpectrumN31}`, lines 1753–1900).
- Section 6.7 (`\label{eq:general_network}`, `\label{eq:MSF_components}`,
  `\label{eq:Gamma-cardiac}`, `\label{fig:cardiac MSF}`, `\label{fig:2d-TP_0_9}`,
  lines 1905–2002).

## Formalization notes

- **Section 6.7 coupling sign (`\label{eq:general_network}`, line 1922 vs.
  `\label{eq:MSF_components}`, line 1939)**: Line 1922 (`arXiv:2308.09655`) writes
  $\dot{x} = A x + F(t) + (\mathcal{L} \otimes H) x$ (`cardiacSyncPieceRHSLiteral`), whose
  linearization decouples into $A_i + \lambda_l H$ rather than $A_i - \lambda_l H$ (lines
  1939, 1952). The repaired sign $-\mathcal{L} \otimes H$ (`cardiacNetworkGeneralRHS`,
  `cardiacSyncPieceRHS`, `cardiacNetworkGeneralRHS_neg_H`) yields $A_i - \lambda_l H$, while
  `erratum_cardiac_general_network_sign` proves a 2-CRU counterexample ($A_i = -I_5$,
  $H = E_{0,0}$, $\lambda_1 = 2$) where literal $+$ gives transverse entry $+1 > 0 \neq -3$.
-/

@[expose] public section

open Filter Matrix Set
open scoped BigOperators Kronecker Matrix Topology

namespace Papers.arxiv_2308_09655

private lemma hasDerivAt_const_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {g : ℝ → ι → ℝ} {g' : ι → ℝ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ M *ᵥ g s) (M *ᵥ g') t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  simpa [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ((hasDerivAt_pi.mp hg) j).const_mul (M i j)

private lemma continuous_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma map_ofReal_kronecker {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    (A ⊗ₖ B).map Complex.ofReal = A.map Complex.ofReal ⊗ₖ B.map Complex.ofReal := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp

private lemma map_ofReal_mul {m : Type*} [Fintype m] (A B : Matrix m m ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

private lemma map_ofReal_one {m : Type*} [DecidableEq m] :
    (1 : Matrix m m ℝ).map Complex.ofReal = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

private lemma triple_mul_conj {R : Type*} [Monoid R] {u v : R} (huv : u * v = 1) (A B C : R) :
    v * (A * B * C) * u = (v * A * u) * (v * B * u) * (v * C * u) := by
  calc v * (A * B * C) * u = v * A * (u * v) * B * (u * v) * C * u := by
        rw [huv, mul_one, mul_one]; simp [mul_assoc]
    _ = (v * A * u) * (v * B * u) * (v * C * u) := by simp only [mul_assoc]

private lemma list_prod_conj_block {R : Type*} [Monoid R] {u v : R}
    (h1 : v * u = 1) (h2 : u * v = 1) (L : List R) :
    v * L.prod * u = (L.map fun x ↦ v * x * u).prod := by
  induction L with
  | nil => simp [h1]
  | cons x xs ih =>
    simp only [List.prod_cons, List.map_cons, ← ih]
    calc v * (x * xs.prod) * u = v * x * (u * v) * xs.prod * u := by
          rw [h2, mul_one]; simp only [mul_assoc]
      _ = (v * x * u) * (v * xs.prod * u) := by simp only [mul_assoc]

private lemma blockDiagLeft_list_prod {ι m R : Type*} [Fintype ι] [Fintype m]
    [DecidableEq ι] [DecidableEq m] [Semiring R] (L : List (ι → Matrix m m R)) :
    (L.map Matrix.blockDiagLeft).prod =
      Matrix.blockDiagLeft (fun l ↦ (L.map fun F ↦ F l).prod) := by
  induction L with
  | nil => simp
  | cons F Fs ih => simp only [List.map_cons, List.prod_cons, ih, Matrix.blockDiagLeft_mul]

private lemma cycleDist_eq_zero_sub {N : ℕ} [NeZero N] (i j : Fin N) :
    SimpleGraph.cycleDist N i j = SimpleGraph.cycleDist N 0 (j - i) := by
  simp [SimpleGraph.cycleDist_def, sub_zero, zero_sub, neg_sub]

private lemma cycleDist_zero_neg {N : ℕ} [NeZero N] (j : Fin N) :
    SimpleGraph.cycleDist N 0 (-j) = SimpleGraph.cycleDist N 0 j := by
  simpa using (cycleDist_eq_zero_sub j 0).symm.trans (SimpleGraph.cycleDist_comm j 0)

/-! ### 1. Section 6.5: Synaptically Coupled Spiking Planar IF Neural Networks -/

section Section65

/-- Post-synaptic $\alpha$-function response $s(t) = \alpha^2 t \mathrm{e}^{-\alpha t}$. -/
noncomputable def alphaSynapseS (α t : ℝ) : ℝ := α ^ 2 * t * Real.exp (-α * t)
@[simp, grind =] theorem alphaSynapseS_zero (α : ℝ) : alphaSynapseS α 0 = 0 := by
  simp [alphaSynapseS]

/-- Auxiliary synaptic filter state $u(t) = \alpha \mathrm{e}^{-\alpha t}$. -/
noncomputable def alphaSynapseU (α t : ℝ) : ℝ := α * Real.exp (-α * t)
@[simp, grind =] theorem alphaSynapseU_zero (α : ℝ) : alphaSynapseU α 0 = α := by
  simp [alphaSynapseU]

private lemma hasDerivAt_exp_neg_mul (α t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Real.exp (-α * τ)) (-α * Real.exp (-α * t)) t := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -α * τ) (-α) t := by
    simpa using (hasDerivAt_id t).const_mul (-α)
  exact ((Real.hasDerivAt_exp (-α * t)).scomp t hlin).congr_deriv (by simp [mul_comm])

/-- Derivative $\dot{s}(t) = -\alpha s(t) + \alpha u(t)$ of the $\alpha$-synapse response. -/
theorem hasDerivAt_alphaSynapseS (α t : ℝ) :
    HasDerivAt (alphaSynapseS α) (-α * alphaSynapseS α t + α * alphaSynapseU α t) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ α ^ 2 * τ) (α ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (α ^ 2)
  refine (h1.mul (hasDerivAt_exp_neg_mul α t)).congr_deriv ?_
  simp only [alphaSynapseS, alphaSynapseU]; ring

/-- Derivative $\dot{u}(t) = -\alpha u(t)$ of the auxiliary $\alpha$-synapse filter state. -/
theorem hasDerivAt_alphaSynapseU (α t : ℝ) :
    HasDerivAt (alphaSynapseU α) (-α * alphaSynapseU α t) t := by
  refine ((hasDerivAt_exp_neg_mul α t).const_mul α).congr_deriv ?_
  simp only [alphaSynapseU]; ring

/-- **Second-order linear $\alpha$-synapse ODE system**: for $\alpha > 0$ and $t > 0$,
$s(t) = \alpha^2 t \mathrm{e}^{-\alpha t}$ and $u(t) = \alpha \mathrm{e}^{-\alpha t}$ satisfy
$s(0) = 0$, $u(0) = \alpha$, $s(t) > 0$, $u(t) > 0$,
$(1 + \alpha^{-1}\frac{\mathrm{d}}{\mathrm{d}t}) s = u$, and
$(1 + \alpha^{-1}\frac{\mathrm{d}}{\mathrm{d}t}) u = 0$. -/
theorem alphaSynapse_ode {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    alphaSynapseS α 0 = 0 ∧ alphaSynapseU α 0 = α ∧
    0 < alphaSynapseS α t ∧ 0 < alphaSynapseU α t ∧
    HasDerivAt (alphaSynapseS α) (-α * alphaSynapseS α t + α * alphaSynapseU α t) t ∧
    alphaSynapseS α t + α⁻¹ * deriv (alphaSynapseS α) t = alphaSynapseU α t ∧
    HasDerivAt (alphaSynapseU α) (-α * alphaSynapseU α t) t ∧
    alphaSynapseU α t + α⁻¹ * deriv (alphaSynapseU α) t = 0 := by
  have hs := hasDerivAt_alphaSynapseS α t
  have hu := hasDerivAt_alphaSynapseU α t
  refine ⟨alphaSynapseS_zero α, alphaSynapseU_zero α,
    mul_pos (mul_pos (sq_pos_of_pos hα) ht) (Real.exp_pos _), mul_pos hα (Real.exp_pos _), hs,
    by rw [hs.deriv]; field_simp [hα.ne']; ring, hu, by rw [hu.deriv]; field_simp [hα.ne']; ring⟩

/-- Four-dimensional linear regime matrix $A_m$ for $x = (v, w, s, u)^{\top} \in \mathbb{R}^4$. -/
noncomputable def spikingIFA (a_m a_w b_w τ α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then a_m else if j = 1 then -1 else 0)
    else if i = 1 then (if j = 0 then a_w / τ else if j = 1 then b_w / τ else 0)
    else if i = 2 then (if j = 2 then -α else if j = 3 then α else 0)
    else if j = 3 then -α else 0

/-- Constant background drive vector $b = (I, 0, 0, 0)^{\top} \in \mathbb{R}^4$. -/
def spikingIFB (I : ℝ) : Fin 4 → ℝ := ![I, 0, 0, 0]

/-- Four-dimensional subthreshold affine vector field $f(x) = A_m x + b$. -/
noncomputable def spikingIFField (a_m a_w b_w τ α I : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  spikingIFA a_m a_w b_w τ α *ᵥ x + spikingIFB I

/-- **Embedding of planar IF + $\alpha$-synapse dynamics into 4D PWL form**: if $(v, w)$ solves
the planar IF subthreshold ODE and $(s, u) = (\alpha^2 t \mathrm{e}^{-\alpha t},
\alpha \mathrm{e}^{-\alpha t})$, then $x = (v, w, s, u)^{\top}$ satisfies $\dot{x} = A_m x + b$.
-/
theorem hasDerivAt_spikingIFField_of_alphaSynapse (a_m a_w b_w τ α I : ℝ)
    {v w : ℝ → ℝ} {t : ℝ}
    (hv : HasDerivAt v (a_m * v t - w t + I) t)
    (hw : HasDerivAt w (a_w / τ * v t + b_w / τ * w t) t) :
    let x : ℝ → Fin 4 → ℝ := fun s ↦ ![v s, w s, alphaSynapseS α s, alphaSynapseU α s]
    HasDerivAt x (spikingIFField a_m a_w b_w τ α I (x t)) t := by
  intro x
  have hmul : ∀ i : Fin 4, (spikingIFA a_m a_w b_w τ α *ᵥ x t) i =
      spikingIFA a_m a_w b_w τ α i 0 * v t + spikingIFA a_m a_w b_w τ α i 1 * w t +
        spikingIFA a_m a_w b_w τ α i 2 * alphaSynapseS α t +
        spikingIFA a_m a_w b_w τ α i 3 * alphaSynapseU α t := fun i ↦ by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]; rfl
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · exact hv.congr_deriv
      (by rw [spikingIFField, Pi.add_apply, hmul]; simp [spikingIFA, spikingIFB]; ring)
  · exact hw.congr_deriv
      (by rw [spikingIFField, Pi.add_apply, hmul]; simp [spikingIFA, spikingIFB])
  · exact (hasDerivAt_alphaSynapseS α t).congr_deriv
      (by rw [spikingIFField, Pi.add_apply, hmul]; simp [spikingIFA, spikingIFB])
  · exact (hasDerivAt_alphaSynapseU α t).congr_deriv
      (by rw [spikingIFField, Pi.add_apply, hmul]; simp [spikingIFA, spikingIFB])

/-- Four-dimensional firing reset $\mathcal{J}(v, w, s, u) = (v_{\mathrm{r}}, w + \kappa/\tau, s,
u + \alpha)^{\top}$ applied at $h(x) = v - v_{\mathrm{th}} = 0$. -/
noncomputable def spikingIFReset (v_r κ τ α : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![v_r, x 1 + κ / τ, x 2, x 3 + α]

/-- Synaptic interaction vector function $\mathcal{H}(v, w, s, u) = (s, 0, 0, 0)^{\top}$. -/
def spikingIFCouplingH (x : Fin 4 → ℝ) : Fin 4 → ℝ := ![x 2, 0, 0, 0]

/-- Constant $4 \times 4$ coupling Jacobian $D\mathcal{H} = E_{0, 2}$ (`[DH]_{ij} = 1` iff
`i = 0, j = 2` in $0$-indexed `Fin 4`). -/
def spikingIFCouplingDH : Matrix (Fin 4) (Fin 4) ℝ := Matrix.single 0 2 1

@[simp, grind =] theorem spikingIFCouplingDH_apply (i j : Fin 4) :
    spikingIFCouplingDH i j = if i = 0 ∧ j = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [spikingIFCouplingDH, Matrix.single]

@[simp] theorem spikingIFCouplingDH_mulVec (x : Fin 4 → ℝ) :
    spikingIFCouplingDH *ᵥ x = spikingIFCouplingH x := by
  ext i; fin_cases i <;> simp [spikingIFCouplingH, Matrix.mulVec, dotProduct]

/-- **Fréchet derivative of `spikingIFReset`**: exact Jacobian $\mathrm{diag}(0, 1, 1, 1)$. -/
theorem hasFDerivAt_spikingIFReset (v_r κ τ α : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (spikingIFReset v_r κ τ α)
      (Matrix.diagonal ![(0 : ℝ), 1, 1, 1]).mulVecLin.toContinuousLinearMap x := by
  have heq : spikingIFReset v_r κ τ α = fun y ↦
      (Matrix.diagonal ![(0 : ℝ), 1, 1, 1]).mulVecLin.toContinuousLinearMap y +
        ![v_r, κ / τ, 0, α] := by
    ext y i; fin_cases i <;> simp [spikingIFReset, Matrix.mulVec_diagonal]
  rw [heq]
  exact
    (Matrix.diagonal ![(0 : ℝ), 1, 1, 1]).mulVecLin.toContinuousLinearMap.hasFDerivAt.add_const _

/-- **Fréchet derivative of `spikingIFCouplingH`**: exact Jacobian `spikingIFCouplingDH`. -/
theorem hasFDerivAt_spikingIFCouplingH (x : Fin 4 → ℝ) :
    HasFDerivAt spikingIFCouplingH spikingIFCouplingDH.mulVecLin.toContinuousLinearMap x := by
  have heq : spikingIFCouplingH = spikingIFCouplingDH.mulVecLin.toContinuousLinearMap := by
    ext y i; exact (congrFun (spikingIFCouplingDH_mulVec y) i).symm
  rw [heq]; exact spikingIFCouplingDH.mulVecLin.toContinuousLinearMap.hasFDerivAt

/-- Explicit $4 \times 4$ firing saltation matrix for $\dot{v}^- = f^-_0 \neq 0$. -/
noncomputable def spikingIFSaltationExplicit (fMinus fPlus : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if j = 0 then (if i = 0 then fPlus 0 / fMinus 0 else (fPlus i - fMinus i) / fMinus 0)
    else if i = j then 1 else 0

/-- **Explicit $4 \times 4$ saltation matrix and determinant for spiking IF neurons**: plugging
$D\mathcal{J} = \mathrm{diag}(0, 1, 1, 1)$ and $\nabla h = (1, 0, 0, 0)^{\top}$ into
`Dynamics.saltationMatrix` under $f^-_0 \neq 0$ yields `spikingIFSaltationExplicit`, maps $f^-$
to $f^+$, and has determinant $f^+_0 / f^-_0$. -/
theorem spikingIF_saltationMatrix_eq {fMinus : Fin 4 → ℝ} (fPlus : Fin 4 → ℝ)
    (hf₀ : fMinus 0 ≠ 0) :
    let S := Dynamics.saltationMatrix (Matrix.diagonal ![(0 : ℝ), 1, 1, 1])
      fMinus fPlus ![1, 0, 0, 0]
    S = spikingIFSaltationExplicit fMinus fPlus ∧ S *ᵥ fMinus = fPlus ∧
      S.det = fPlus 0 / fMinus 0 := by
  have hdot : (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) ⬝ᵥ fMinus = fMinus 0 := by
    simp [dotProduct, Fin.sum_univ_four]
  have hS : Dynamics.saltationMatrix (Matrix.diagonal ![(0 : ℝ), 1, 1, 1])
      fMinus fPlus ![1, 0, 0, 0] = spikingIFSaltationExplicit fMinus fPlus := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Dynamics.saltationMatrix_apply, spikingIFSaltationExplicit, hdot,
        Matrix.mulVec_diagonal, div_eq_inv_mul]
  refine ⟨hS, Dynamics.saltationMatrix_mulVec_pre _ fPlus (hdot ▸ hf₀), ?_⟩
  rw [hS]
  have hup : (spikingIFSaltationExplicit fMinus fPlus)ᵀ.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [spikingIFSaltationExplicit]
  rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hup, Fin.prod_univ_four]
  simp [spikingIFSaltationExplicit]

/-- Single-zone tonic MSF monodromy $\Psi(\beta) = S(T)\exp(T(A_2 + \beta D\mathcal{H}))$. -/
noncomputable def spikingIFMonodromy {𝕜 : Type*} [RCLike 𝕜]
    (S A₂ DH : Matrix (Fin 4) (Fin 4) 𝕜) (T β : 𝕜) : Matrix (Fin 4) (Fin 4) 𝕜 :=
  S * NormedSpace.exp (T • (A₂ + β • DH))

/-- **Spiking IF network monodromy block-diagonalization**: when $P^{-1} W P =
\mathrm{diag}(\lambda)$, the $4N \times 4N$ tonic-orbit monodromy matrix conjugates by
$P \otimes I_4$ to $\mathrm{diag}_l(\Psi(\sigma \lambda_l))$. -/
theorem spikingIF_network_monodromy_blockDiag {N : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Pinv W : Matrix (Fin N) (Fin N) 𝕜} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {lam : Fin N → 𝕜} (hdiag : Pinv * W * P = Matrix.diagonal lam)
    (S A₂ DH : Matrix (Fin 4) (Fin 4) 𝕜) (T σ : 𝕜) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) 𝕜)) *
        (((1 : Matrix (Fin N) (Fin N) 𝕜) ⊗ₖ S) *
          NormedSpace.exp (T • ((1 : Matrix (Fin N) (Fin N) 𝕜) ⊗ₖ A₂ + σ • (W ⊗ₖ DH)))) *
        (P ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) 𝕜)) =
      Matrix.blockDiagLeft (fun l ↦ spikingIFMonodromy S A₂ DH T (σ * lam l)) := by
  have h := Dynamics.msf_monodromy_blockDiag hPinv hP hdiag ![A₂] ![S] DH ![T] (-σ)
  simp only [List.ofFn_succ, List.ofFn_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, neg_smul, sub_neg_eq_add,
    neg_mul] at h
  rw [h]; congr 1; funext l; simp [spikingIFMonodromy, Dynamics.msfMonodromy_def]

/-- **Balanced-network synchronous invariance**: when $\sum_j W_{ij} = 0$, the synchronous vector
field reduces to the uncoupled 4D neuron field independent of $\sigma$. -/
theorem spikingIF_network_sync_balanced {N : ℕ} (a_m a_w b_w τ α I σ : ℝ)
    {W : Matrix (Fin N) (Fin N) ℝ} (hbal : ∀ i : Fin N, ∑ j : Fin N, W i j = 0)
    (s : Fin 4 → ℝ) (i : Fin N) :
    spikingIFField a_m a_w b_w τ α I s + σ • ∑ j : Fin N, W i j • spikingIFCouplingH s =
      spikingIFField a_m a_w b_w τ α I s := by
  rw [Dynamics.sum_coupling_balanced hbal (spikingIFCouplingH s) i, smul_zero, add_zero]

/-- **Balanced symmetric circulant ring network properties**: for $w(-j) = w(j)$ with
$\sum_j w_j = 0$, `Matrix.rowCirculant w` has zero row sums, is symmetric, and satisfies
$\lambda_0 = 0$, $\mathrm{Im}(\lambda_l) = 0$, $\lambda_{-l} = \lambda_l$, and
$e_m + e_{-m} = 2\,\mathrm{Re}(e_m)$. -/
theorem spikingIF_balanced_ring_spectrum {N : ℕ} [NeZero N] {w : Fin N → ℝ}
    (hsym : ∀ j : Fin N, w (-j) = w j) (hbal : ∑ j : Fin N, w j = 0) :
    (∀ i : Fin N, ∑ j : Fin N, Matrix.rowCirculant w i j = 0) ∧
    (Matrix.rowCirculant w).IsSymm ∧ Dynamics.circulantEigval w 0 = 0 ∧
    (∀ l : Fin N, (Dynamics.circulantEigval w l).im = 0) ∧
    (∀ l : Fin N, Dynamics.circulantEigval w (-l) = Dynamics.circulantEigval w l) ∧
    (∀ m k : Fin N,
      Dynamics.circulantEigvec N m k + Dynamics.circulantEigvec N (-m) k =
        (2 * (Dynamics.circulantEigvec N m k).re : ℂ)) := by
  refine ⟨fun i ↦ by simpa [Matrix.rowCirculant_apply] using
      (Equiv.subRight i).sum_comp w |>.trans hbal,
    by ext i j; simp only [Matrix.transpose_apply, Matrix.rowCirculant_apply]
       simpa [neg_sub] using (hsym (i - j)).symm,
    by simp [Dynamics.circulantEigval_def, Dynamics.circulantRoot_def, ← Complex.ofReal_sum,
      hbal],
    Dynamics.circulantEigval_real_of_symm hsym, Dynamics.circulantEigval_neg_of_symm hsym, ?_⟩
  intro m k
  have hconj : Dynamics.circulantEigvec N (-m) k =
      starRingEnd ℂ (Dynamics.circulantEigvec N m k) := by
    rw [Dynamics.circulantEigvec_apply, Dynamics.circulantEigvec_apply, map_pow]; congr 1
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    rw [Dynamics.circulantRoot_def, Dynamics.circulantRoot_def, ← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    by_cases hm : (m : ℕ) = 0
    · have hm0 : m = 0 := Fin.ext hm; subst hm0; simp
    · have hneg : ((-m : Fin N) : ℕ) = N - (m : ℕ) := by
        rw [Fin.val_neg']
        exact Nat.mod_eq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne N))
          (Nat.pos_of_ne_zero hm))
      rw [hneg, Nat.cast_sub (Nat.le_of_lt m.isLt)]
      have hdiff : 2 * Real.pi * Complex.I * ((N : ℂ) - (m : ℕ)) / N =
          2 * Real.pi * -Complex.I * (m : ℕ) / N + ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hN]; ring
      rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hconj, Complex.add_conj]; push_cast; ring

/-- Mexican-hat ring decay profile $w(j) = (1 - a\,|j|/d)\,\mathrm{e}^{-|j|/d}$ on
`SimpleGraph.cycleDist`. -/
noncomputable def spikingIFRingProfile (N : ℕ) [NeZero N] (d a : ℝ) (j : Fin N) : ℝ :=
  (1 - a * (SimpleGraph.cycleDist N 0 j : ℝ) / d) *
    Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)
@[simp, grind =] theorem spikingIFRingProfile_apply (N : ℕ) [NeZero N] (d a : ℝ) (j : Fin N) :
    spikingIFRingProfile N d a j = (1 - a * (SimpleGraph.cycleDist N 0 j : ℝ) / d) *
      Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d) := rfl

/-- Unique balance parameter $a = d \sum_j \mathrm{e}^{-|j|/d} / \sum_j |j|\,\mathrm{e}^{-|j|/d}$
enforcing $\sum_j w(j) = 0$. -/
noncomputable def spikingIFBalanceParam (N : ℕ) [NeZero N] (d : ℝ) : ℝ :=
  d * (∑ j : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)) /
    ∑ j : Fin N, (SimpleGraph.cycleDist N 0 j : ℝ) *
      Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)
theorem spikingIFBalanceParam_def (N : ℕ) [NeZero N] (d : ℝ) : spikingIFBalanceParam N d =
    d * (∑ j : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)) /
      ∑ j : Fin N, (SimpleGraph.cycleDist N 0 j : ℝ) *
        Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d) := rfl

/-- Circular reflection symmetry $w(-j) = w(j)$ of the Mexican-hat ring decay profile. -/
theorem spikingIFRingProfile_symm {N : ℕ} [NeZero N] (d a : ℝ) (j : Fin N) :
    spikingIFRingProfile N d a (-j) = spikingIFRingProfile N d a j := by
  simp only [spikingIFRingProfile_apply, cycleDist_zero_neg]

/-- **Positivity and uniqueness of the Mexican-hat ring balance parameter**: for $N \ge 2$ and
$d > 0$, `spikingIFBalanceParam N d > 0` uniquely solves $\sum_j w(j) = 0$. -/
theorem spikingIFRingProfile_sum_eq_zero_iff {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {d : ℝ} (hd : 0 < d) : 0 < spikingIFBalanceParam N d ∧
      ∀ a : ℝ, ∑ j : Fin N, spikingIFRingProfile N d a j = 0 ↔ a = spikingIFBalanceParam N d := by
  set S₀ : ℝ := ∑ j : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)
  set S₁ : ℝ := ∑ j : Fin N,
    (SimpleGraph.cycleDist N 0 j : ℝ) * Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)
  have hS₀ : 0 < S₀ := Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  let j₁ : Fin N := ⟨1, by omega⟩
  have hj₁_ne : j₁ ≠ 0 := fun h ↦ by simpa [j₁] using congrArg Fin.val h
  have hdist_pos : 0 < SimpleGraph.cycleDist N 0 j₁ := by
    rw [SimpleGraph.cycleDist_def, lt_min_iff]
    exact ⟨Nat.pos_of_ne_zero fun h ↦ hj₁_ne (sub_eq_zero.mp (Fin.ext h)),
      Nat.pos_of_ne_zero fun h ↦ hj₁_ne (sub_eq_zero.mp (Fin.ext h)).symm⟩
  have hS₁ : 0 < S₁ := Finset.sum_pos'
    (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
    ⟨j₁, Finset.mem_univ j₁, mul_pos (Nat.cast_pos.mpr hdist_pos) (Real.exp_pos _)⟩
  have hbal_eq : spikingIFBalanceParam N d = d * S₀ / S₁ := rfl
  refine ⟨hbal_eq ▸ div_pos (mul_pos hd hS₀) hS₁, fun a ↦ ?_⟩
  have hsum : ∑ j : Fin N, spikingIFRingProfile N d a j = S₀ - a / d * S₁ := by
    have hterm : ∀ j : Fin N, spikingIFRingProfile N d a j =
        Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d) - a / d *
          ((SimpleGraph.cycleDist N 0 j : ℝ) *
            Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / d)) := fun j ↦ by
      rw [spikingIFRingProfile_apply]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [hsum, hbal_eq]; have hd_ne : d ≠ 0 := hd.ne'; have hS₁_ne : S₁ ≠ 0 := hS₁.ne'
  refine ⟨fun h ↦ eq_div_of_mul_eq hS₁_ne ?_, fun h ↦ by subst h; field_simp; ring⟩
  have h1 : a / d * S₁ = S₀ := (sub_eq_zero.mp h).symm
  calc a * S₁ = d * (a / d * S₁) := by field_simp
    _ = d * S₀ := by rw [h1]

/-- **Balanced Mexican-hat circulant ring spectrum**: for $N \ge 2$ and $d > 0$, choosing
$a = \mathrm{spikingIFBalanceParam}\ N\ d > 0$ yields a balanced symmetric circulant matrix
with $\lambda_0 = 0$, real spectrum, $\lambda_{-l} = \lambda_l$, and conjugate-mode sum. -/
theorem spikingIFRingProfile_balanced_spectrum {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {d : ℝ} (hd : 0 < d) :
    let w := spikingIFRingProfile N d (spikingIFBalanceParam N d)
    0 < spikingIFBalanceParam N d ∧ (∀ i : Fin N, ∑ j : Fin N, Matrix.rowCirculant w i j = 0) ∧
    (Matrix.rowCirculant w).IsSymm ∧ Dynamics.circulantEigval w 0 = 0 ∧
    (∀ l : Fin N, (Dynamics.circulantEigval w l).im = 0) ∧
    (∀ l : Fin N, Dynamics.circulantEigval w (-l) = Dynamics.circulantEigval w l) ∧
    (∀ m k : Fin N, Dynamics.circulantEigvec N m k + Dynamics.circulantEigvec N (-m) k =
      (2 * (Dynamics.circulantEigvec N m k).re : ℂ)) :=
  have ⟨ha, hiff⟩ := spikingIFRingProfile_sum_eq_zero_iff hN hd
  ⟨ha, spikingIF_balanced_ring_spectrum (spikingIFRingProfile_symm d _) ((hiff _).mpr rfl)⟩

/-- Concrete odd-ring ($N = 31$, $d = 3$) instantiation of the balanced Mexican-hat spectrum. -/
theorem spikingIFRingProfile_odd31_spectrum :
    let w := spikingIFRingProfile 31 3 (spikingIFBalanceParam 31 3)
    0 < spikingIFBalanceParam 31 3 ∧ (∀ i : Fin 31, ∑ j : Fin 31, Matrix.rowCirculant w i j = 0) ∧
    (Matrix.rowCirculant w).IsSymm ∧ Dynamics.circulantEigval w 0 = 0 ∧
    (∀ l : Fin 31, (Dynamics.circulantEigval w l).im = 0) ∧
    (∀ l : Fin 31, Dynamics.circulantEigval w (-l) = Dynamics.circulantEigval w l) ∧
    (∀ m k : Fin 31, Dynamics.circulantEigvec 31 m k + Dynamics.circulantEigvec 31 (-m) k =
      (2 * (Dynamics.circulantEigvec 31 m k).re : ℂ)) :=
  spikingIFRingProfile_balanced_spectrum (by decide : 2 ≤ 31) (by norm_num : (0 : ℝ) < 3)

/-- Intended-domain witness for Section 6.5: $4 \times 4$ spiking IF saltation with
$\det S = 1/2 \notin \{0, 1\}$ and an odd-$N$ ($N = 3$) balanced symmetric circulant ring. -/
theorem exists_spikingIF_saltation_and_ring_witness :
    let fMinus : Fin 4 → ℝ := ![2, -1, 1, -2]
    let fPlus : Fin 4 → ℝ := ![1, 0, 1, 2]
    let S := Dynamics.saltationMatrix (Matrix.diagonal ![(0 : ℝ), 1, 1, 1])
      fMinus fPlus ![1, 0, 0, 0]
    let w : Fin 3 → ℝ := ![1, -1 / 2, -1 / 2]
    S.det = 1 / 2 ∧ S.det ≠ 0 ∧ S.det ≠ 1 ∧ S *ᵥ fMinus = fPlus ∧
    ∑ j : Fin 3, w j = 0 ∧ (∀ j : Fin 3, w (-j) = w j) ∧
    Dynamics.circulantEigval w 0 = 0 ∧ (Dynamics.circulantEigval w 1).im = 0 ∧
    Dynamics.circulantEigval w (-1) = Dynamics.circulantEigval w 1 := by
  dsimp only
  obtain ⟨_, hmul, hdet⟩ := spikingIF_saltationMatrix_eq ![(1 : ℝ), 0, 1, 2]
    (show (![(2 : ℝ), -1, 1, -2] : Fin 4 → ℝ) 0 ≠ 0 by norm_num)
  have hdet' : (Dynamics.saltationMatrix (Matrix.diagonal ![(0 : ℝ), 1, 1, 1])
      ![2, -1, 1, -2] ![1, 0, 1, 2] ![1, 0, 0, 0]).det = 1 / 2 := by rw [hdet]; norm_num
  have hbal : ∑ j : Fin 3, (![(1 : ℝ), -1 / 2, -1 / 2] : Fin 3 → ℝ) j = 0 := by
    simp [Fin.sum_univ_three]; norm_num
  have hsym : ∀ j : Fin 3,
      (![(1 : ℝ), -1 / 2, -1 / 2] : Fin 3 → ℝ) (-j) = (![1, -1 / 2, -1 / 2] : Fin 3 → ℝ) j := by
    intro j; fin_cases j <;> rfl
  obtain ⟨_, _, h0, him, hneg, _⟩ := spikingIF_balanced_ring_spectrum hsym hbal
  exact ⟨hdet', by rw [hdet']; norm_num, by rw [hdet']; norm_num, hmul,
    hbal, hsym, h0, him 1, hneg 1⟩

/-- **Tonic periodic-orbit threshold & reset closing conditions (Section 6.5, line 1675)**:
for a single-zone tonic orbit $x(t) = \mathrm{affineFlow}(A_2, b, t, [v_{\mathrm{r}}, w_0, s_0,
u_0]^\top)$, the trajectory hits $v(T) = v_{\mathrm{th}}$ and resets to $x(0)$ via
`spikingIFReset` iff $x_T 0 = v_{\mathrm{th}}$, $w_0 = x_T 1 + \kappa / \tau$, $s_0 = x_T 2$,
and $u_0 = x_T 3 + \alpha$. -/
theorem spikingIF_tonic_periodic_iff (a_2 a_w b_w τ α I v_th v_r κ w₀ s₀ u₀ T : ℝ) :
    let xT :=
      Dynamics.affineFlow (spikingIFA a_2 a_w b_w τ α) (spikingIFB I) T ![v_r, w₀, s₀, u₀]
    (xT 0 = v_th ∧ spikingIFReset v_r κ τ α xT = ![v_r, w₀, s₀, u₀]) ↔
      xT 0 = v_th ∧ w₀ = xT 1 + κ / τ ∧ s₀ = xT 2 ∧ u₀ = xT 3 + α := by
  dsimp only; constructor
  · rintro ⟨hv, hres⟩
    refine ⟨hv, (congrFun hres 1).symm, (congrFun hres 2).symm, (congrFun hres 3).symm⟩
  · rintro ⟨hv, hw, hs, hu⟩
    refine ⟨hv, ?_⟩
    ext i; fin_cases i <;> [rfl; exact hw.symm; exact hs.symm; exact hu.symm]

end Section65

/-! ### 2. Section 6.6: Piecewise-Linear Wilson–Cowan Neural-Mass Networks -/

section Section66

/-- Piecewise-linear firing-rate ramp $F_\epsilon(x) = 0$ ($x \le 0$), $\epsilon^{-1} x$
($0 < x < \epsilon$), and $1$ ($x \ge \epsilon$). -/
noncomputable def wilsonCowanRate (ε x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x < ε then ε⁻¹ * x else 1

/-- **Global continuity of `wilsonCowanRate`** for $\epsilon > 0$. -/
theorem continuous_wilsonCowanRate {ε : ℝ} (hε : 0 < ε) : Continuous (wilsonCowanRate ε) := by
  have heq : wilsonCowanRate ε = fun x ↦ max 0 (min (ε⁻¹ * x) 1) := by
    ext x; rw [wilsonCowanRate]; have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
    split_ifs with h1 h2
    · have hle : ε⁻¹ * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hεinv.le h1
      rw [min_eq_left (hle.trans zero_le_one), max_eq_left hle]
    · push Not at h1
      have hlt1 : ε⁻¹ * x ≤ 1 :=
        (mul_le_mul_of_nonneg_left h2.le hεinv.le).trans_eq (inv_mul_cancel₀ hε.ne')
      rw [min_eq_left hlt1, max_eq_right (mul_nonneg hεinv.le h1.le)]
    · push Not at h1 h2
      rw [min_eq_right ((inv_mul_cancel₀ hε.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left h2 hεinv.le)), max_eq_right zero_le_one]
  rw [heq]; exact continuous_const.max ((continuous_const.mul continuous_id).min continuous_const)

/-- **Unit-interval bounds**: $0 \le F_\epsilon(x) \le 1$ for all $\epsilon, x \in \mathbb{R}$. -/
theorem wilsonCowanRate_bounds (ε x : ℝ) :
    0 ≤ wilsonCowanRate ε x ∧ wilsonCowanRate ε x ≤ 1 := by
  rw [wilsonCowanRate]; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · push Not at h1; have hε : 0 < ε := lt_trans h1 h2; have hεinv : 0 < ε⁻¹ := inv_pos.mpr hε
    exact ⟨mul_nonneg hεinv.le h1.le,
      (mul_le_mul_of_nonneg_left h2.le hεinv.le).trans_eq (inv_mul_cancel₀ hε.ne')⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- **Piecewise derivative on $(-\infty, 0)$**: $F_\epsilon'(x) = 0$ for $x < 0$. -/
theorem hasDerivAt_wilsonCowanRate_neg (ε : ℝ) {x : ℝ} (hx : x < 0) :
    HasDerivAt (wilsonCowanRate ε) 0 x := by
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hx] with y hy; simp [wilsonCowanRate, le_of_lt hy]

/-- **Piecewise derivative on $(0, \epsilon)$**: $F_\epsilon'(x) = \epsilon^{-1}$. -/
theorem hasDerivAt_wilsonCowanRate_Ioo {ε x : ℝ} (hx0 : 0 < x) (hxε : x < ε) :
    HasDerivAt (wilsonCowanRate ε) ε⁻¹ x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ ε⁻¹ * y) ε⁻¹ x := by
    simpa using (hasDerivAt_id x).const_mul ε⁻¹
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx0 hxε] with y hy; simp [wilsonCowanRate, not_le.mpr hy.1, hy.2]

/-- **Piecewise derivative on $(\epsilon, \infty)$**: for $\epsilon > 0$, $F_\epsilon'(x) = 0$. -/
theorem hasDerivAt_wilsonCowanRate_gt {ε x : ℝ} (hε : 0 < ε) (hx : ε < x) :
    HasDerivAt (wilsonCowanRate ε) 0 x := by
  refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [wilsonCowanRate, not_le.mpr (lt_trans hε hy), not_lt.mpr (le_of_lt hy)]

/-- Single-region Wilson–Cowan neural-mass vector field. -/
noncomputable def wilsonCowanSingleRHS (F : ℝ → ℝ) (τ Iu Iv wuu wvu wuv wvv : ℝ)
    (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-x 0 + F (Iu + wuu * x 0 - wvu * x 1), τ⁻¹ * (-x 1 + F (Iv + wuv * x 0 - wvv * x 1))]

/-- $N$-node coupled Wilson–Cowan network right-hand side. -/
noncomputable def wilsonCowanNetworkRHS {N : ℕ} (F : ℝ → ℝ) (τ Iu Iv : ℝ)
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin 2 → ℝ) (i : Fin N) :
    Fin 2 → ℝ :=
  ![-x i 0 + F (Iu + ∑ j : Fin N, Wuu i j * x j 0 - ∑ j : Fin N, Wvu i j * x j 1),
    τ⁻¹ * (-x i 1 + F (Iv + ∑ j : Fin N, Wuv i j * x j 0 - ∑ j : Fin N, Wvv i j * x j 1))]

/-- **Wilson–Cowan row-sum synchronous reduction**: under $\sum_j \mathcal{W}^{\alpha\beta}_{ij} =
w^{\alpha\beta}$, any synchronous state $(u_i, v_i) = (u, v)$ satisfies the single-node system. -/
theorem wilsonCowanNetworkRHS_sync {N : ℕ} (F : ℝ → ℝ) (τ Iu Iv wuu wvu wuv wvv : ℝ)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    (huu : ∀ i : Fin N, ∑ j : Fin N, Wuu i j = wuu)
    (hvu : ∀ i : Fin N, ∑ j : Fin N, Wvu i j = wvu)
    (huv : ∀ i : Fin N, ∑ j : Fin N, Wuv i j = wuv)
    (hvv : ∀ i : Fin N, ∑ j : Fin N, Wvv i j = wvv) (s : Fin 2 → ℝ) (i : Fin N) :
    wilsonCowanNetworkRHS F τ Iu Iv Wuu Wvu Wuv Wvv (fun _ ↦ s) i =
      wilsonCowanSingleRHS F τ Iu Iv wuu wvu wuv wvv s := by
  ext a; fin_cases a <;>
    simp [wilsonCowanNetworkRHS, wilsonCowanSingleRHS, ← Finset.sum_mul,
      huu i, hvu i, huv i, hvv i]

/-- **No-saltation property ($S = I$) for PWL Wilson–Cowan networks**: for $\epsilon > 0$,
the network vector field is continuous on $\mathbb{R}^{2N}$ and its saltation matrix is $I$. -/
theorem wc_saltation_eq_one {N : ℕ} {ε : ℝ} (hε : 0 < ε) (τ Iu Iv : ℝ)
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → Fin 2 → ℝ)
    (gradH : Fin N × Fin 2 → ℝ) :
    let f :=
      Function.uncurry (wilsonCowanNetworkRHS (wilsonCowanRate ε) τ Iu Iv Wuu Wvu Wuv Wvv x)
    Continuous (wilsonCowanNetworkRHS (wilsonCowanRate ε) τ Iu Iv Wuu Wvu Wuv Wvv) ∧
    Dynamics.saltationMatrix (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) f f gradH = 1 := by
  refine ⟨?_, Dynamics.saltationMatrix_one_of_eq rfl gradH⟩
  have hF := continuous_wilsonCowanRate hε
  have hc : ∀ (j : Fin N) (b : Fin 2), Continuous fun y : Fin N → Fin 2 → ℝ ↦ y j b :=
    fun j b ↦ (continuous_apply b).comp (continuous_apply j)
  have harg : ∀ (I : ℝ) (W₁ W₂ : Matrix (Fin N) (Fin N) ℝ) (i : Fin N),
      Continuous fun y : Fin N → Fin 2 → ℝ ↦
        I + ∑ j : Fin N, W₁ i j * y j 0 - ∑ j : Fin N, W₂ i j * y j 1 := fun I W₁ W₂ i ↦
    (continuous_const.add
      (continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (hc j 0))).sub
      (continuous_sum_real Finset.univ fun j _ ↦ continuous_const.mul (hc j 1))
  refine continuous_pi fun i ↦ continuous_pi fun a ↦ ?_
  fin_cases a
  · simp only [Fin.zero_eta, wilsonCowanNetworkRHS, Matrix.cons_val_zero]
    exact (hc i 0).neg.add (hF.comp (harg Iu Wuu Wvu i))
  · simp only [Fin.mk_one, wilsonCowanNetworkRHS, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact continuous_const.mul ((hc i 1).neg.add (hF.comp (harg Iv Wuv Wvv i)))

/-- First-row profile of the exponentially decaying ring connectivity matrix. -/
noncomputable def wcRingProfile (N : ℕ) [NeZero N] (w_ab σ_ab : ℝ) (k : Fin N) : ℝ :=
  w_ab * Real.exp (-(SimpleGraph.cycleDist N 0 k : ℝ) / σ_ab) /
    ∑ j : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 j : ℝ) / σ_ab)

/-- Exponentially decaying ring connectivity matrix $\mathcal{W}^{\alpha\beta}$. -/
noncomputable def wcRingMatrix (N : ℕ) [NeZero N] (w_ab σ_ab : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    w_ab * Real.exp (-(SimpleGraph.cycleDist N i j : ℝ) / σ_ab) /
      ∑ k : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 k : ℝ) / σ_ab)

@[simp, grind =] theorem wcRingMatrix_apply (N : ℕ) [NeZero N] (w_ab σ_ab : ℝ) (i j : Fin N) :
    wcRingMatrix N w_ab σ_ab i j =
      w_ab * Real.exp (-(SimpleGraph.cycleDist N i j : ℝ) / σ_ab) /
        ∑ k : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 k : ℝ) / σ_ab) := rfl

private lemma wcRingMatrix_eq_rowCirculant (N : ℕ) [NeZero N] (w_ab σ_ab : ℝ) :
    wcRingMatrix N w_ab σ_ab = Matrix.rowCirculant (wcRingProfile N w_ab σ_ab) := by
  ext i j; simp only [wcRingMatrix_apply, Matrix.rowCirculant_apply, wcRingProfile,
    cycleDist_eq_zero_sub i j]

/-- **Properties of exponentially decaying ring connectivity matrices**: for $N \ge 1$ and
$\sigma_{\alpha\beta} > 0$, `wcRingMatrix N w_ab σ_ab` is a symmetric `rowCirculant` matrix with
row sums `w_ab`, radially decreasing kernel, and real Fourier spectrum. -/
theorem wcRingMatrix_properties {N : ℕ} [NeZero N] (w_ab : ℝ) {σ_ab : ℝ} (hσ : 0 < σ_ab) :
    wcRingMatrix N w_ab σ_ab = Matrix.rowCirculant (wcRingProfile N w_ab σ_ab) ∧
    (wcRingMatrix N w_ab σ_ab).IsSymm ∧
    (∀ i : Fin N, ∑ j : Fin N, wcRingMatrix N w_ab σ_ab i j = w_ab) ∧
    (∀ i j k : Fin N, SimpleGraph.cycleDist N i j ≤ SimpleGraph.cycleDist N i k →
      Real.exp (-(SimpleGraph.cycleDist N i k : ℝ) / σ_ab) ≤
        Real.exp (-(SimpleGraph.cycleDist N i j : ℝ) / σ_ab)) ∧
    (∀ l : Fin N, (Dynamics.circulantEigval (wcRingProfile N w_ab σ_ab) l).im = 0) := by
  have hrc := wcRingMatrix_eq_rowCirculant N w_ab σ_ab
  have hrow : ∀ i : Fin N, ∑ j : Fin N, wcRingMatrix N w_ab σ_ab i j = w_ab := fun i ↦ by
    have hZpos : 0 < ∑ k : Fin N, Real.exp (-(SimpleGraph.cycleDist N 0 k : ℝ) / σ_ab) :=
      Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty
    rw [hrc]
    have hshift : ∑ j : Fin N, Matrix.rowCirculant (wcRingProfile N w_ab σ_ab) i j =
        ∑ k : Fin N, wcRingProfile N w_ab σ_ab k := by
      simpa [Matrix.rowCirculant_apply] using
        (Equiv.subRight i).sum_comp (wcRingProfile N w_ab σ_ab)
    rw [hshift]; simp only [wcRingProfile, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
    exact mul_inv_cancel_right₀ hZpos.ne' w_ab
  have hprof_sym : ∀ k : Fin N, wcRingProfile N w_ab σ_ab (-k) = wcRingProfile N w_ab σ_ab k :=
    fun k ↦ by
      have hk : SimpleGraph.cycleDist N 0 (-k) = SimpleGraph.cycleDist N 0 k := by
        simpa using (cycleDist_eq_zero_sub k 0).symm.trans (SimpleGraph.cycleDist_comm k 0)
      simp only [wcRingProfile, hk]
  refine ⟨hrc, by
      ext i j
      simp only [Matrix.transpose_apply, wcRingMatrix_apply, SimpleGraph.cycleDist_comm j i],
    hrow, fun i j k hle ↦ Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hle)) hσ.le),
    Dynamics.circulantEigval_real_of_symm hprof_sym⟩

/-- Every `wcRingMatrix` shares the universal Fourier eigenvector basis `circulantEigvec N l`. -/
theorem wcRingMatrix_mulVec_circulantEigvec {N : ℕ} [NeZero N] (w_ab σ_ab : ℝ) (l : Fin N) :
    (wcRingMatrix N w_ab σ_ab).map Complex.ofReal *ᵥ Dynamics.circulantEigvec N l =
      Dynamics.circulantEigval (wcRingProfile N w_ab σ_ab) l • Dynamics.circulantEigvec N l := by
  rw [wcRingMatrix_eq_rowCirculant]
  exact Dynamics.rowCirculant_mulVec_circulantEigvec (NeZero.ne N) _ l

/-- $2N \times 2N$ block coupling matrix $\mathcal{W}$. -/
def wcBlockW {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  Wuu ⊗ₖ Matrix.single 0 0 1 - Wvu ⊗ₖ Matrix.single 0 1 1 +
    Wuv ⊗ₖ Matrix.single 1 0 1 - Wvv ⊗ₖ Matrix.single 1 1 1

/-- Single-node $2 \times 2$ time-scale matrix $J = \mathrm{diag}(1, \tau^{-1})$. -/
noncomputable def wcTimeScaleJ (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, τ⁻¹]

/-- $2N \times 2N$ network time-scale matrix $\mathcal{J} = I_N \otimes J$. -/
noncomputable def wcBlockJ (N : ℕ) (τ : ℝ) : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  (1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ wcTimeScaleJ τ

/-- Stacked background input vector $C = \mathbf{1}_N \otimes [I_u, I_v]^{\top}$. -/
def wcInputC (N : ℕ) (Iu Iv : ℝ) : Fin N × Fin 2 → ℝ := fun p ↦ (![Iu, Iv] : Fin 2 → ℝ) p.2

/-- Transformed linear decay matrix $\mathcal{A} = -\mathcal{W} \mathcal{J} \mathcal{W}^{-1}$. -/
noncomputable def wcBlockA {N : ℕ} (τ : ℝ) (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ :=
  -(wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ * wcBlockWinv)

private lemma wcBlockW_mulVec_uncurry {N : ℕ} (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ)
    (x : Fin N → Fin 2 → ℝ) (i : Fin N) :
    (wcBlockW Wuu Wvu Wuv Wvv *ᵥ Function.uncurry x) (i, 0) =
      ∑ j : Fin N, Wuu i j * x j 0 - ∑ j : Fin N, Wvu i j * x j 1 ∧
    (wcBlockW Wuu Wvu Wuv Wvv *ᵥ Function.uncurry x) (i, 1) =
      ∑ j : Fin N, Wuv i j * x j 0 - ∑ j : Fin N, Wvv i j * x j 1 := by
  have he0 : ∀ j : Fin N, wcBlockW Wuu Wvu Wuv Wvv (i, 0) (j, 0) = Wuu i j ∧
      wcBlockW Wuu Wvu Wuv Wvv (i, 0) (j, 1) = -Wvu i j ∧
      wcBlockW Wuu Wvu Wuv Wvv (i, 1) (j, 0) = Wuv i j ∧
      wcBlockW Wuu Wvu Wuv Wvv (i, 1) (j, 1) = -Wvv i j :=
    fun j ↦ by simp [wcBlockW, Matrix.single]
  exact ⟨by simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Fin.sum_univ_two, Fin.isValue, Function.uncurry_apply_pair, (he0 _).1, (he0 _).2.1,
      neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib],
    by simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
      Fin.sum_univ_two, Fin.isValue, Function.uncurry_apply_pair, (he0 _).2.2.1, (he0 _).2.2.2,
      neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib]⟩

/-- **Wilson–Cowan $Y = \mathcal{W} X + C$ dynamics**: if $x(t)$ solves the $N$-node Wilson–Cowan
network, then $Y = \mathcal{W} X + C$ satisfies $\dot{Y} = -\mathcal{W} \mathcal{J} X +
\mathcal{W} \mathcal{J} F(Y)$, which equals $\mathcal{A}(Y - C) + \mathcal{W} \mathcal{J} F(Y)$
when $\mathcal{W} \mathcal{W}^{-1} = I$. -/
theorem hasDerivAt_wcTransformedY {N : ℕ} (F : ℝ → ℝ) (τ Iu Iv : ℝ)
    (Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ) {x : ℝ → Fin N → Fin 2 → ℝ} {t : ℝ}
    (hx : ∀ i : Fin N, HasDerivAt (fun s ↦ x s i)
      (wilsonCowanNetworkRHS F τ Iu Iv Wuu Wvu Wuv Wvv (x t) i) t) :
    let X : ℝ → Fin N × Fin 2 → ℝ := fun s ↦ Function.uncurry (x s)
    let Y : ℝ → Fin N × Fin 2 → ℝ := fun s ↦ wcBlockW Wuu Wvu Wuv Wvv *ᵥ X s + wcInputC N Iu Iv
    HasDerivAt Y (-(wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) *ᵥ X t +
        (wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) *ᵥ (F ∘ Y t)) t ∧
    (∀ wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ,
      wcBlockW Wuu Wvu Wuv Wvv * wcBlockWinv = 1 →
      HasDerivAt Y (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv *ᵥ (Y t - wcInputC N Iu Iv) +
          (wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) *ᵥ (F ∘ Y t)) t) := by
  intro X Y
  have hXeq : Function.uncurry (wilsonCowanNetworkRHS F τ Iu Iv Wuu Wvu Wuv Wvv (x t)) =
      wcBlockJ N τ *ᵥ (-X t + (F ∘ Y t)) := by
    ext ⟨i, a⟩; obtain ⟨hy0, hy1⟩ := wcBlockW_mulVec_uncurry Wuu Wvu Wuv Wvv (x t) i
    rw [wcBlockJ, Matrix.one_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_mulVec]
    fin_cases a
    · simp only [Fin.zero_eta, Function.uncurry_apply_pair, wilsonCowanNetworkRHS,
        Matrix.cons_val_zero, wcTimeScaleJ, Matrix.mulVec_diagonal, Pi.add_apply, Pi.neg_apply,
        Function.comp_apply, X, Y, hy0, wcInputC, one_mul]; congr 2; ring
    · simp only [Fin.mk_one, Function.uncurry_apply_pair, wilsonCowanNetworkRHS,
        Matrix.cons_val_one, Matrix.cons_val_zero, wcTimeScaleJ, Matrix.mulVec_diagonal,
        Pi.add_apply, Pi.neg_apply, Function.comp_apply, X, Y, hy1, wcInputC]; congr 3; ring
  have hX : HasDerivAt X (wcBlockJ N τ *ᵥ (-X t + (F ∘ Y t))) t := by
    rw [← hXeq, hasDerivAt_pi]; exact fun ⟨i, a⟩ ↦ (hasDerivAt_pi.mp (hx i)) a
  have hY1 : HasDerivAt Y
      (-(wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) *ᵥ X t +
        (wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) *ᵥ (F ∘ Y t)) t := by
    refine ((hasDerivAt_const_mulVec (wcBlockW Wuu Wvu Wuv Wvv) hX).add_const
      (wcInputC N Iu Iv)).congr_deriv ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.neg_mulVec]
  refine ⟨hY1, fun wcBlockWinv hWinv ↦ hY1.congr_deriv ?_⟩
  have hmat : -(wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ) =
      wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv * wcBlockW Wuu Wvu Wuv Wvv := by
    rw [wcBlockA, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      mul_eq_one_comm.mp hWinv, Matrix.mul_one]
  congr 1; rw [hmat, ← Matrix.mulVec_mulVec]; simp only [Y, add_sub_cancel_right]

/-- Synchronous transformed coordinates $\overline{Y}(t) = \mathbf{1}_N \otimes
(\overline{U}(t), \overline{V}(t))^{\top}$ under the row-sum constraints. -/
theorem wcSyncY_eq {N : ℕ} (Iu Iv wuu wvu wuv wvv : ℝ)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    (huu : ∀ i : Fin N, ∑ j : Fin N, Wuu i j = wuu)
    (hvu : ∀ i : Fin N, ∑ j : Fin N, Wvu i j = wvu)
    (huv : ∀ i : Fin N, ∑ j : Fin N, Wuv i j = wuv)
    (hvv : ∀ i : Fin N, ∑ j : Fin N, Wvv i j = wvv) (s : Fin 2 → ℝ) (i : Fin N) :
    let Y := wcBlockW Wuu Wvu Wuv Wvv *ᵥ Function.uncurry (fun _ : Fin N ↦ s) + wcInputC N Iu Iv
    Y (i, 0) = wuu * s 0 - wvu * s 1 + Iu ∧ Y (i, 1) = wuv * s 0 - wvv * s 1 + Iv := by
  intro Y; obtain ⟨hy0, hy1⟩ := wcBlockW_mulVec_uncurry Wuu Wvu Wuv Wvv (fun _ ↦ s) i
  exact ⟨by simp [Y, hy0, wcInputC, ← Finset.sum_mul, huu i, hvu i],
    by simp [Y, hy1, wcInputC, ← Finset.sum_mul, huv i, hvv i]⟩

/-- $2 \times 2$ modal coupling matrix $\Lambda_p$. -/
def wcModeLambda {N : ℕ} (νuu νvu νuv νvv : Fin N → ℂ) (p : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦
    match a, b with
    | 0, 0 => νuu p | 0, 1 => -νvu p | 1, 0 => νuv p | 1, 1 => -νvv p

/-- $2 \times 2$ modal linear matrix $A_p = -\Lambda_p J \Lambda_p^{-1}$. -/
noncomputable def wcModeA (Λp Λpinv : Matrix (Fin 2) (Fin 2) ℂ) (τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  -(Λp * (wcTimeScaleJ τ).map Complex.ofReal * Λpinv)

/-- **Simultaneous modal block-diagonalization of `wcBlockW`**:
$(P \otimes I_2)^{-1} \mathcal{W} (P \otimes I_2) =
\mathrm{diag}(\Lambda_1, \dots, \Lambda_N)$. -/
theorem wcBlockW_conj_blockDiag {N : ℕ} {P Pinv : Matrix (Fin N) (Fin N) ℂ}
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ} {νuu νvu νuv νvv : Fin N → ℂ}
    (huu : Pinv * Wuu.map Complex.ofReal * P = Matrix.diagonal νuu)
    (hvu : Pinv * Wvu.map Complex.ofReal * P = Matrix.diagonal νvu)
    (huv : Pinv * Wuv.map Complex.ofReal * P = Matrix.diagonal νuv)
    (hvv : Pinv * Wvv.map Complex.ofReal * P = Matrix.diagonal νvv) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.blockDiagLeft (wcModeLambda νuu νvu νuv νvv) := by
  have hterm : ∀ (W : Matrix (Fin N) (Fin N) ℝ) (ν : Fin N → ℂ),
      Pinv * W.map Complex.ofReal * P = Matrix.diagonal ν → ∀ E : Matrix (Fin 2) (Fin 2) ℝ,
      (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (W ⊗ₖ E).map Complex.ofReal *
          (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.blockDiagLeft (fun p ↦ ν p • E.map Complex.ofReal) := fun W ν hW E ↦ by
    rw [map_ofReal_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, hW, Matrix.diagonal_kronecker_eq_blockDiagLeft]
  have hsplit : (wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal =
      (Wuu ⊗ₖ Matrix.single 0 0 1).map Complex.ofReal -
        (Wvu ⊗ₖ Matrix.single 0 1 1).map Complex.ofReal +
        (Wuv ⊗ₖ Matrix.single 1 0 1).map Complex.ofReal -
        (Wvv ⊗ₖ Matrix.single 1 1 1).map Complex.ofReal := by ext p q; simp [wcBlockW]
  rw [hsplit]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    hterm Wuu νuu huu, hterm Wvu νvu hvu, hterm Wuv νuv huv, hterm Wvv νvv hvv,
    ← Matrix.blockDiagLeft_sub, ← Matrix.blockDiagLeft_add]
  congr 1; funext p; ext a b; fin_cases a <;> fin_cases b <;> simp [wcModeLambda, Matrix.single]

private lemma wcBlockJ_conj {N : ℕ} {P Pinv : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (τ : ℝ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (wcBlockJ N τ).map Complex.ofReal *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.blockDiagLeft (fun _ ↦ (wcTimeScaleJ τ).map Complex.ofReal) := by
  rw [wcBlockJ, map_ofReal_kronecker, map_ofReal_one,
    Dynamics.kronecker_saltation_conj hPinv ((wcTimeScaleJ τ).map Complex.ofReal),
    Matrix.one_kronecker_eq_blockDiagLeft]

/-- **Modal block-diagonalization of `wcBlockA`**: $(P \otimes I_2)^{-1} \mathcal{A}
(P \otimes I_2) = \mathrm{diag}_p(-\Lambda_p J \Lambda_p^{-1})$. -/
theorem wcBlockA_conj_blockDiag {N : ℕ} {P Pinv : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    {wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hWinv : wcBlockW Wuu Wvu Wuv Wvv * wcBlockWinv = 1)
    {νuu νvu νuv νvv : Fin N → ℂ}
    (huu : Pinv * Wuu.map Complex.ofReal * P = Matrix.diagonal νuu)
    (hvu : Pinv * Wvu.map Complex.ofReal * P = Matrix.diagonal νvu)
    (huv : Pinv * Wuv.map Complex.ofReal * P = Matrix.diagonal νuv)
    (hvv : Pinv * Wvv.map Complex.ofReal * P = Matrix.diagonal νvv)
    {Λinv : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hΛ : ∀ p : Fin N, wcModeLambda νuu νvu νuv νvv p * Λinv p = 1) (τ : ℝ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv).map Complex.ofReal *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.blockDiagLeft (fun p ↦ wcModeA (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ) := by
  set U : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := P ⊗ₖ 1
  set Uinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ := Pinv ⊗ₖ 1
  have hUinvU : Uinv * U = 1 := by simp [Uinv, U, ← Matrix.mul_kronecker_mul, hPinv]
  have hUUinv : U * Uinv = 1 := by simp [Uinv, U, ← Matrix.mul_kronecker_mul, hP]
  have hWconj := wcBlockW_conj_blockDiag huu hvu huv hvv
  have hWinv_map :
      (wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal * wcBlockWinv.map Complex.ofReal = 1 := by
    rw [← map_ofReal_mul, hWinv, map_ofReal_one]
  have hprod1 : Matrix.blockDiagLeft (wcModeLambda νuu νvu νuv νvv) *
      (Uinv * wcBlockWinv.map Complex.ofReal * U) = 1 := by
    calc Matrix.blockDiagLeft (wcModeLambda νuu νvu νuv νvv) *
          (Uinv * wcBlockWinv.map Complex.ofReal * U)
        = (Uinv * (wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal * U) *
            (Uinv * wcBlockWinv.map Complex.ofReal * U) := by rw [hWconj]
      _ = Uinv * ((wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal *
            (U * Uinv) * wcBlockWinv.map Complex.ofReal) * U := by simp only [Matrix.mul_assoc]
      _ = Uinv * U := by rw [hUUinv, Matrix.mul_one, hWinv_map, Matrix.mul_one]
      _ = 1 := hUinvU
  have hΛinvL : Matrix.blockDiagLeft Λinv *
      Matrix.blockDiagLeft (wcModeLambda νuu νvu νuv νvv) = 1 := by
    rw [Matrix.blockDiagLeft_mul,
      show (fun p ↦ Λinv p * wcModeLambda νuu νvu νuv νvv p) = fun _ ↦ 1 from
        funext fun p ↦ mul_eq_one_comm.mp (hΛ p), Matrix.blockDiagLeft_one]
  have hWinv_conj : Uinv * wcBlockWinv.map Complex.ofReal * U = Matrix.blockDiagLeft Λinv := by
    rw [← Matrix.one_mul (Uinv * wcBlockWinv.map Complex.ofReal * U), ← hΛinvL,
      Matrix.mul_assoc, hprod1, Matrix.mul_one]
  have hmapA : (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv).map Complex.ofReal =
      -((wcBlockW Wuu Wvu Wuv Wvv).map Complex.ofReal *
        (wcBlockJ N τ).map Complex.ofReal * wcBlockWinv.map Complex.ofReal) := by
    rw [wcBlockA, ← map_ofReal_mul, ← map_ofReal_mul]; ext p q; simp
  rw [hmapA, Matrix.mul_neg, Matrix.neg_mul, triple_mul_conj hUUinv, hWconj,
    wcBlockJ_conj hPinv τ, hWinv_conj, Matrix.blockDiagLeft_mul, Matrix.blockDiagLeft_mul]
  ext ⟨p, a⟩ ⟨q, b⟩; by_cases hpq : p = q <;> simp [Matrix.blockDiagLeft_apply, wcModeA, hpq]

/-- **Modal variational operator in factored Kronecker form**
$\Lambda (I_N \otimes J) [-\Lambda^{-1} + (I_N \otimes D)]$ for $\delta Z = (P \otimes I_2)^{-1}
\delta Y$. -/
theorem wcVariational_conj_deltaZ {N : ℕ} {P Pinv : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    {wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hWinv : wcBlockW Wuu Wvu Wuv Wvv * wcBlockWinv = 1)
    {νuu νvu νuv νvv : Fin N → ℂ}
    (huu : Pinv * Wuu.map Complex.ofReal * P = Matrix.diagonal νuu)
    (hvu : Pinv * Wvu.map Complex.ofReal * P = Matrix.diagonal νvu)
    (huv : Pinv * Wuv.map Complex.ofReal * P = Matrix.diagonal νuv)
    (hvv : Pinv * Wvv.map Complex.ofReal * P = Matrix.diagonal νvv)
    {Λinv : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hΛ : ∀ p : Fin N, wcModeLambda νuu νvu νuv νvv p * Λinv p = 1) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) :
    let Λ := Matrix.blockDiagLeft (wcModeLambda νuu νvu νuv νvv)
    let Λ_inv := Matrix.blockDiagLeft Λinv
    let JC := (wcTimeScaleJ τ).map Complex.ofReal
    let DC := D.map Complex.ofReal
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv +
          wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ *
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D)).map Complex.ofReal *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Λ * ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ JC) *
        (-Λ_inv + ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ DC)) := by
  intro Λ Λ_inv JC DC
  have hUUinv : (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Pinv ⊗ₖ 1) = 1 := by
    simp [← Matrix.mul_kronecker_mul, hP]
  have hmap_add : ∀ A B : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ,
      (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal :=
    fun A B ↦ by ext p q; simp
  rw [hmap_add, Matrix.mul_add, Matrix.add_mul,
    wcBlockA_conj_blockDiag hPinv hP hWinv huu hvu huv hvv hΛ τ, map_ofReal_mul,
    map_ofReal_mul, triple_mul_conj hUUinv, wcBlockW_conj_blockDiag huu hvu huv hvv,
    wcBlockJ_conj hPinv τ, map_ofReal_kronecker, map_ofReal_one,
    Dynamics.kronecker_saltation_conj hPinv DC, Matrix.one_kronecker_eq_blockDiagLeft JC,
    Matrix.one_kronecker_eq_blockDiagLeft DC, Matrix.mul_add, Matrix.mul_neg]
  congr 1; simp only [Λ, Λ_inv, Matrix.blockDiagLeft_mul]; ext ⟨p, a⟩ ⟨q, b⟩
  by_cases hpq : p = q <;> simp [Matrix.blockDiagLeft_apply, wcModeA, JC, hpq]

/-- **Modal variational block-diagonalization**: conjugating $\mathcal{A} + \mathcal{W}\mathcal{J}
(I_N \otimes D)$ by $P \otimes I_2$ yields the $N$ decoupled $2 \times 2$ blocks
$A_p + \Lambda_p J D$. -/
theorem wcVariational_conj_blockDiag {N : ℕ} {P Pinv : Matrix (Fin N) (Fin N) ℂ}
    (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    {wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hWinv : wcBlockW Wuu Wvu Wuv Wvv * wcBlockWinv = 1)
    {νuu νvu νuv νvv : Fin N → ℂ}
    (huu : Pinv * Wuu.map Complex.ofReal * P = Matrix.diagonal νuu)
    (hvu : Pinv * Wvu.map Complex.ofReal * P = Matrix.diagonal νvu)
    (huv : Pinv * Wuv.map Complex.ofReal * P = Matrix.diagonal νuv)
    (hvv : Pinv * Wvv.map Complex.ofReal * P = Matrix.diagonal νvv)
    {Λinv : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hΛ : ∀ p : Fin N, wcModeLambda νuu νvu νuv νvv p * Λinv p = 1) (τ : ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv +
          wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ *
            ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D)).map Complex.ofReal *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.blockDiagLeft (fun p ↦
        wcModeA (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ +
          wcModeLambda νuu νvu νuv νvv p * (wcTimeScaleJ τ).map Complex.ofReal *
            D.map Complex.ofReal) := by
  rw [wcVariational_conj_deltaZ hPinv hP hWinv huu hvu huv hvv hΛ τ D,
    Matrix.mul_add, Matrix.mul_neg]
  simp only [Matrix.one_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_mul]
  ext ⟨p, a⟩ ⟨q, b⟩; by_cases hpq : p = q <;> simp [Matrix.blockDiagLeft_apply, wcModeA, hpq]

/-- Excitatory-strip projection matrix $T^+ = \mathrm{diag}(1, 0)$. -/
def wcProjPlus : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]

/-- Inhibitory-strip projection matrix $T^- = \mathrm{diag}(0, 1)$. -/
def wcProjMinus : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]

/-- Active-$U$ strip modal matrix $A_p^+(\epsilon) = A_p + \epsilon^{-1} \Lambda_p J T^+$. -/
noncomputable def wcModeAPlus (Λp Λpinv : Matrix (Fin 2) (Fin 2) ℂ) (τ ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  wcModeA Λp Λpinv τ +
    (ε⁻¹ : ℂ) • (Λp * (wcTimeScaleJ τ).map Complex.ofReal * wcProjPlus.map Complex.ofReal)

/-- Active-$V$ strip modal matrix $A_p^-(\epsilon) = A_p + \epsilon^{-1} \Lambda_p J T^-$. -/
noncomputable def wcModeAMinus (Λp Λpinv : Matrix (Fin 2) (Fin 2) ℂ) (τ ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  wcModeA Λp Λpinv τ +
    (ε⁻¹ : ℂ) • (Λp * (wcTimeScaleJ τ).map Complex.ofReal * wcProjMinus.map Complex.ofReal)

/-- Eight-piece PWL Wilson–Cowan modal monodromy matrix $\Psi_p$ ($0$-indexed $\Delta$). -/
noncomputable def wcModeMonodromy (Λp Λpinv : Matrix (Fin 2) (Fin 2) ℂ) (τ ε : ℝ)
    (Δ : Fin 8 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp ((Δ 7 : ℂ) • wcModeA Λp Λpinv τ) *
    NormedSpace.exp ((Δ 6 : ℂ) • wcModeAMinus Λp Λpinv τ ε) *
    NormedSpace.exp ((Δ 5 : ℂ) • wcModeA Λp Λpinv τ) *
    NormedSpace.exp ((Δ 4 : ℂ) • wcModeAMinus Λp Λpinv τ ε) *
    NormedSpace.exp ((Δ 3 : ℂ) • wcModeA Λp Λpinv τ) *
    NormedSpace.exp ((Δ 2 : ℂ) • wcModeAPlus Λp Λpinv τ ε) *
    NormedSpace.exp ((Δ 1 : ℂ) • wcModeA Λp Λpinv τ) *
    NormedSpace.exp ((Δ 0 : ℂ) • wcModeAMinus Λp Λpinv τ ε)

/-- **Eight-piece Wilson–Cowan network monodromy block-diagonalization**: conjugating the full
$2N \times 2N$ continuous-switching monodromy product by $P \otimes I_2$ yields
$\mathrm{diag}_p(\Psi_p)$ with $\Psi_p = \mathrm{wcModeMonodromy}$. -/
theorem wcNetworkMonodromy_eight_conj_blockDiag {N : ℕ}
    {P Pinv : Matrix (Fin N) (Fin N) ℂ} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {Wuu Wvu Wuv Wvv : Matrix (Fin N) (Fin N) ℝ}
    {wcBlockWinv : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℝ}
    (hWinv : wcBlockW Wuu Wvu Wuv Wvv * wcBlockWinv = 1)
    {νuu νvu νuv νvv : Fin N → ℂ}
    (huu : Pinv * Wuu.map Complex.ofReal * P = Matrix.diagonal νuu)
    (hvu : Pinv * Wvu.map Complex.ofReal * P = Matrix.diagonal νvu)
    (huv : Pinv * Wuv.map Complex.ofReal * P = Matrix.diagonal νuv)
    (hvv : Pinv * Wvv.map Complex.ofReal * P = Matrix.diagonal νvv)
    {Λinv : Fin N → Matrix (Fin 2) (Fin 2) ℂ}
    (hΛ : ∀ p : Fin N, wcModeLambda νuu νvu νuv νvv p * Λinv p = 1) (τ ε : ℝ) (Δ : Fin 8 → ℝ) :
    let D8 : Fin 8 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![ε⁻¹ • wcProjMinus, 0, ε⁻¹ • wcProjPlus, 0, ε⁻¹ • wcProjMinus, 0, ε⁻¹ • wcProjMinus, 0]
    (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (List.ofFn fun k : Fin 8 ↦
          NormedSpace.exp ((Δ k : ℂ) •
            (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv +
              wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ *
                ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D8 k)).map Complex.ofReal)).reverse.prod *
        (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      Matrix.blockDiagLeft (fun p ↦
        wcModeMonodromy (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ ε Δ) := by
  intro D8
  let u : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ :=
    ⟨P ⊗ₖ 1, Pinv ⊗ₖ 1, by simp [← Matrix.mul_kronecker_mul, hP],
      by simp [← Matrix.mul_kronecker_mul, hPinv]⟩
  have huval : (u : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = P ⊗ₖ 1 := rfl
  have huinv : ((u⁻¹ : (Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ)ˣ) :
      Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) = Pinv ⊗ₖ 1 := rfl
  have hUinvU : (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (P ⊗ₖ 1) = 1 := by
    simp [← Matrix.mul_kronecker_mul, hPinv]
  have hUUinv : (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (Pinv ⊗ₖ 1) = 1 := by
    simp [← Matrix.mul_kronecker_mul, hP]
  have hstage : ∀ k : Fin 8,
      (Pinv ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * NormedSpace.exp ((Δ k : ℂ) •
          (wcBlockA τ Wuu Wvu Wuv Wvv wcBlockWinv +
            wcBlockW Wuu Wvu Wuv Wvv * wcBlockJ N τ *
              ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ D8 k)).map Complex.ofReal) *
          (P ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        Matrix.blockDiagLeft (fun p ↦
          NormedSpace.exp ((Δ k : ℂ) •
            (wcModeA (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ +
              wcModeLambda νuu νvu νuv νvv p * (wcTimeScaleJ τ).map Complex.ofReal *
                (D8 k).map Complex.ofReal))) := fun k ↦ by
    rw [← huval, ← huinv, ← Matrix.exp_units_conj' u, huval, huinv, Matrix.mul_smul,
      Matrix.smul_mul,
      wcVariational_conj_blockDiag hPinv hP hWinv huu hvu huv hvv hΛ τ (D8 k),
      ← Matrix.blockDiagLeft_smul, Matrix.exp_blockDiagLeft]
  rw [list_prod_conj_block hUinvU hUUinv, List.map_reverse, List.map_ofFn]
  simp only [Function.comp_def, hstage]
  rw [show (List.ofFn fun k : Fin 8 ↦
        Matrix.blockDiagLeft (fun p ↦
          NormedSpace.exp ((Δ k : ℂ) •
            (wcModeA (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ +
              wcModeLambda νuu νvu νuv νvv p * (wcTimeScaleJ τ).map Complex.ofReal *
                (D8 k).map Complex.ofReal)))).reverse =
      ((List.ofFn fun k : Fin 8 ↦ fun p : Fin N ↦
        NormedSpace.exp ((Δ k : ℂ) •
          (wcModeA (wcModeLambda νuu νvu νuv νvv p) (Λinv p) τ +
            wcModeLambda νuu νvu νuv νvv p * (wcTimeScaleJ τ).map Complex.ofReal *
              (D8 k).map Complex.ofReal))).reverse).map Matrix.blockDiagLeft by
    rw [List.map_reverse, List.map_ofFn]; rfl]
  rw [blockDiagLeft_list_prod]; congr 1; funext p
  have hsmul : ∀ T : Matrix (Fin 2) (Fin 2) ℝ,
      (ε⁻¹ • T).map Complex.ofReal = (ε⁻¹ : ℂ) • T.map Complex.ofReal := fun T ↦ by ext; simp
  have hzero : (0 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofReal = 0 := by ext; simp
  rw [List.map_reverse, List.map_ofFn]
  simp only [Function.comp_def, D8, List.ofFn_succ, List.ofFn_zero, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, hsmul, hzero, Matrix.mul_zero,
    add_zero, Matrix.mul_smul, wcModeMonodromy, wcModeAPlus, wcModeAMinus, Matrix.mul_assoc]; rfl

/-- Intended-domain witness for Section 6.6 using $(w^{uu}, w^{vu}, w^{uv}, w^{vv}) = (1, 2, 1,
1/4)$ and $\epsilon = 1/25$ on a 2-node ring with $\sigma_{\alpha\beta} = 1$: all four
`wcRingMatrix` matrices have row sums $(1, 2, 1, 1/4)$, and `wcBlockW` is invertible. -/
theorem exists_wilsonCowan_fig14_modal_witness :
    let Wuu := wcRingMatrix 2 1 1
    let Wvu := wcRingMatrix 2 2 1
    let Wuv := wcRingMatrix 2 1 1
    let Wvv := wcRingMatrix 2 (1 / 4) 1
    (∀ i : Fin 2, ∑ j : Fin 2, Wuu i j = 1) ∧ (∀ i : Fin 2, ∑ j : Fin 2, Wvu i j = 2) ∧
    (∀ i : Fin 2, ∑ j : Fin 2, Wuv i j = 1) ∧ (∀ i : Fin 2, ∑ j : Fin 2, Wvv i j = 1 / 4) ∧
    Continuous (wilsonCowanRate (1 / 25)) ∧
    (wcModeLambda ![1, 0] ![2, 0] ![1, 0] ![1 / 4, 0] 0).det = 7 / 4 ∧
    IsUnit (wcBlockW Wuu Wvu Wuv Wvv).det := by
  dsimp only
  have hp1 := (wcRingMatrix_properties (N := 2) 1 (σ_ab := 1) one_pos).2.2.1
  have hp2 := (wcRingMatrix_properties (N := 2) 2 (σ_ab := 1) one_pos).2.2.1
  have hp4 := (wcRingMatrix_properties (N := 2) (1 / 4) (σ_ab := 1) one_pos).2.2.1
  refine ⟨hp1, hp2, hp1, hp4, continuous_wilsonCowanRate (by norm_num), ?_, ?_⟩
  · rw [Matrix.det_fin_two]; simp [wcModeLambda]; norm_num
  · set r : ℝ := (1 - Real.exp (-1)) / (1 + Real.exp (-1))
    have hr_pos : 0 < r := div_pos
      (by linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]) (by positivity)
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • P
    have hdiag_w : ∀ w : ℝ, Pinv * (wcRingMatrix 2 w 1).map Complex.ofReal * P =
        Matrix.diagonal ![((w : ℝ) : ℂ), ((w * r : ℝ) : ℂ)] := fun w ↦ by
      have hd00 : SimpleGraph.cycleDist 2 0 0 = 0 := by decide
      have hd01 : SimpleGraph.cycleDist 2 0 1 = 1 := by decide
      have hd10 : SimpleGraph.cycleDist 2 1 0 = 1 := by decide
      have hd11 : SimpleGraph.cycleDist 2 1 1 = 0 := by decide
      have hZ : (1 + Real.exp (-1) : ℂ) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < 1 + Real.exp (-1) by positivity).ne'
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
          Matrix.of_apply, Matrix.map_apply, wcRingMatrix_apply, hd00, hd01, hd10, hd11,
          Nat.cast_zero, Nat.cast_one, neg_zero, Real.exp_zero, div_one, Complex.ofReal_div,
          Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, Matrix.diagonal_apply,
          Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, zero_ne_one, and_self, and_false,
          false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, r,
          Complex.ofReal_sub] <;> field_simp [hZ] <;> ring
    have hconj := wcBlockW_conj_blockDiag (hdiag_w 1) (hdiag_w 2) (hdiag_w 1) (hdiag_w (1 / 4))
    have hdet_prod : (Matrix.blockDiagLeft (wcModeLambda
          ![((1 : ℝ) : ℂ), ((1 * r : ℝ) : ℂ)] ![((2 : ℝ) : ℂ), ((2 * r : ℝ) : ℂ)]
          ![((1 : ℝ) : ℂ), ((1 * r : ℝ) : ℂ)]
          ![((1 / 4 : ℝ) : ℂ), (((1 / 4) * r : ℝ) : ℂ)])).det ≠ 0 := by
      rw [Matrix.det_blockDiagLeft, Fin.prod_univ_two, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [wcModeLambda, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast
      rw [show ((1 : ℂ) * -(1 / 4) - -2 * 1) * (1 * r * -(1 / 4 * r) - -(2 * r) * (1 * r)) =
          (49 / 16 : ℂ) * (r : ℂ) ^ 2 by ring]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hrC)
    rw [isUnit_iff_ne_zero]; intro hdet0; apply hdet_prod
    have hdet_map :
        ((wcBlockW (wcRingMatrix 2 1 1) (wcRingMatrix 2 2 1) (wcRingMatrix 2 1 1)
            (wcRingMatrix 2 (1 / 4) 1)).map Complex.ofReal).det =
          Complex.ofRealHom (wcBlockW (wcRingMatrix 2 1 1) (wcRingMatrix 2 2 1)
            (wcRingMatrix 2 1 1) (wcRingMatrix 2 (1 / 4) 1)).det :=
      (Complex.ofRealHom.map_det _).symm
    rw [← hconj, Matrix.det_mul, Matrix.det_mul, hdet_map, hdet0, map_zero, mul_zero, zero_mul]

end Section66

/-! ### 3. Section 6.7: Subcellular Cardiac Calcium Alternans in Coupled CRU Networks -/

section Section67

/-- Five-dimensional voltage-clamped single-CRU right-hand side $\dot{s} = A_i s + v(t)$. -/
def cardiacSingleRHS (Ai : Matrix (Fin 5) (Fin 5) ℝ) (v s : Fin 5 → ℝ) : Fin 5 → ℝ := Ai *ᵥ s + v

/-- $5N$-dimensional voltage-clamped network drive $F(t) = \mathbf{1}_N \otimes v(t)$. -/
def cardiacDrive (N : ℕ) (v : Fin 5 → ℝ) : Fin N × Fin 5 → ℝ := fun p ↦ v p.2

/-- $\Delta$-periodicity of $F(t) = \mathbf{1}_N \otimes v(t)$ from $\Delta$-periodicity of
$v$. -/
theorem periodic_cardiacDrive (N : ℕ) {v : ℝ → Fin 5 → ℝ} {Δ : ℝ} (hv : Function.Periodic v Δ) :
    Function.Periodic (fun t ↦ cardiacDrive N (v t)) Δ :=
  fun t ↦ funext fun p ↦ congrFun (hv t) p.2

/-- General $5N$-dimensional diffusively coupled CRU network right-hand side
$\dot{x} = \mathrm{diag}_\mu(A_{\mathrm{node}}(\mu)) x + (\mathbf{1}_N \otimes v)
- (\mathcal{L} \otimes H) x$. -/
def cardiacNetworkGeneralRHS {N : ℕ} (Anode : Fin N → Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v : Fin 5 → ℝ) (x : Fin N × Fin 5 → ℝ) : Fin N × Fin 5 → ℝ :=
  Matrix.blockDiagLeft Anode *ᵥ x + cardiacDrive N v - (L ⊗ₖ H) *ᵥ x

/-- Equivalence of $-\mathcal{L} \otimes H$ and $+\mathcal{L} \otimes H$ upon $H \mapsto -H$. -/
theorem cardiacNetworkGeneralRHS_neg_H {N : ℕ} (Anode : Fin N → Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v : Fin 5 → ℝ) (x : Fin N × Fin 5 → ℝ) :
    cardiacNetworkGeneralRHS Anode L (-H) v x =
      Matrix.blockDiagLeft Anode *ᵥ x + cardiacDrive N v + (L ⊗ₖ H) *ᵥ x := by
  have hneg : L ⊗ₖ (-H) = -(L ⊗ₖ H) := by ext; simp
  rw [cardiacNetworkGeneralRHS, hneg, Matrix.neg_mulVec, sub_neg_eq_add]

/-- Synchronous-piece $5N$-dimensional CRU network right-hand side
$\dot{x} = (I_N \otimes A_i - \mathcal{L} \otimes H) x + (\mathbf{1}_N \otimes v)$. -/
def cardiacSyncPieceRHS {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v : Fin 5 → ℝ) (x : Fin N × Fin 5 → ℝ) : Fin N × Fin 5 → ℝ :=
  ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai - L ⊗ₖ H) *ᵥ x + cardiacDrive N v

/-- **Zero-row-sum Kronecker Laplacian annihilation**:
$(\mathcal{L} \otimes H) (\mathbf{1}_N \otimes s) = 0$. -/
theorem cardiac_kronecker_laplacian_sync_eq_zero {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (H : Matrix (Fin 5) (Fin 5) ℝ) (s : Fin 5 → ℝ) :
    (W.outLaplacian ⊗ₖ H) *ᵥ (fun p : Fin N × Fin 5 ↦ s p.2) = 0 := by
  ext ⟨μ, α⟩
  simp only [Matrix.mulVec, dotProduct, ← Finset.univ_product_univ, Finset.sum_product,
    Matrix.kronecker_apply, Pi.zero_apply]
  have hfac : ∑ x : Fin N, ∑ y : Fin 5, W.outLaplacian μ x * H α y * s y =
      (∑ x : Fin N, W.outLaplacian μ x) * ∑ y : Fin 5, H α y * s y := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hfac, Matrix.sum_outLaplacian_row W μ, zero_mul]

/-- **Synchronous CRU network reduction**: on $x = \mathbf{1}_N \otimes s$, diffusive coupling
vanishes and every CRU evaluates to `cardiacSingleRHS Ai v s`. -/
theorem cardiacSyncPieceRHS_sync {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ) (v s : Fin 5 → ℝ) :
    cardiacSyncPieceRHS Ai W.outLaplacian H v (fun p ↦ s p.2) =
      fun p ↦ cardiacSingleRHS Ai v s p.2 := by
  rw [cardiacSyncPieceRHS, Matrix.sub_mulVec, cardiac_kronecker_laplacian_sync_eq_zero, sub_zero]
  ext ⟨μ, α⟩
  rw [Pi.add_apply, Matrix.one_kronecker_eq_blockDiagLeft, Matrix.blockDiagLeft_mulVec,
    cardiacDrive, cardiacSingleRHS, Pi.add_apply]

/-- **Flow-invariance of the synchronous voltage-clamped CRU state**: if $\dot{s} = A_i s + v(t)$,
then $x(t) = \mathbf{1}_N \otimes s(t)$ solves the $5N$-dimensional coupled CRU network. -/
theorem hasDerivAt_cardiacSyncPiece_sync {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (W : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ) {v s : ℝ → Fin 5 → ℝ} {t : ℝ}
    (hs : HasDerivAt s (cardiacSingleRHS Ai (v t) (s t)) t) :
    let x : ℝ → Fin N × Fin 5 → ℝ := fun r p ↦ s r p.2
    HasDerivAt x (cardiacSyncPieceRHS Ai W.outLaplacian H (v t) (x t)) t := by
  intro x; rw [cardiacSyncPieceRHS_sync, hasDerivAt_pi]
  exact fun ⟨_, α⟩ ↦ (hasDerivAt_pi.mp hs) α

/-- **Drive cancellation upon linearization around synchrony**: inserting
$x = (\mathbf{1}_N \otimes s) + \delta x$ cancels $F(t) = \mathbf{1}_N \otimes v(t)$. -/
theorem cardiacSyncPieceRHS_sub_sync {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v s : Fin 5 → ℝ) (δx : Fin N × Fin 5 → ℝ) :
    cardiacSyncPieceRHS Ai L H v ((fun p ↦ s p.2) + δx) -
      cardiacSyncPieceRHS Ai L H v (fun p ↦ s p.2) =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai - L ⊗ₖ H) *ᵥ δx := by
  simp only [cardiacSyncPieceRHS, Matrix.mulVec_add]; abel

/-- **Cardiac CRU modal variational decoupling**: conjugating $I_N \otimes A_i - \mathcal{L}
\otimes H$ by $P \otimes I_5$ yields the $N$ independent $5 \times 5$ modal blocks
$A_i - \lambda_l H$. -/
theorem cardiac_variational_modal_decoupling {N : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    {P Pinv L : Matrix (Fin N) (Fin N) 𝕜} (hPinv : Pinv * P = 1)
    {lam : Fin N → 𝕜} (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (Ai H : Matrix (Fin 5) (Fin 5) 𝕜) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) 𝕜)) *
        ((1 : Matrix (Fin N) (Fin N) 𝕜) ⊗ₖ Ai - L ⊗ₖ H) *
        (P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) 𝕜)) =
      Matrix.blockDiagLeft (fun l : Fin N ↦ Ai - lam l • H) := by
  have h := Dynamics.kronecker_variational_conj hPinv L Ai H (1 : 𝕜)
  rw [one_smul, one_smul] at h; rw [h, hdiag]
  simpa [one_smul, one_mul] using Dynamics.kronecker_variational_diagonal_eq lam Ai H (1 : 𝕜)

/-- **Componentwise 5D modal ODE $\dot{\xi}_l = (A_i - \lambda_l H) \xi_l$**: each 5D modal
projection $\xi_l(t) = ((P^{-1} \otimes I_5)\,\delta x(t))_{l, \cdot}$ satisfies
$\dot{\xi}_l = (A_i - \lambda_l H) \xi_l$. -/
theorem hasDerivAt_cardiac_modal_component {N : ℕ}
    {P Pinv L : Matrix (Fin N) (Fin N) ℝ} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {lam : Fin N → ℝ} (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (Ai H : Matrix (Fin 5) (Fin 5) ℝ) {δx : ℝ → Fin N × Fin 5 → ℝ} {t : ℝ}
    (hδx : HasDerivAt δx (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai - L ⊗ₖ H) *ᵥ δx t) t)
    (l : Fin N) :
    let ξl : ℝ → Fin 5 → ℝ := fun r α ↦
      ((Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ δx r) (l, α)
    HasDerivAt ξl ((Ai - lam l • H) *ᵥ ξl t) t := by
  intro ξl
  set U : Matrix (Fin N × Fin 5) (Fin N × Fin 5) ℝ := P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)
  set Uinv : Matrix (Fin N × Fin 5) (Fin N × Fin 5) ℝ := Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)
  have hUUinv : U * Uinv = 1 := by simp [U, Uinv, ← Matrix.mul_kronecker_mul, hP]
  have hZ := hasDerivAt_const_mulVec Uinv hδx
  have hvec : Uinv *ᵥ (((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai - L ⊗ₖ H) *ᵥ δx t) =
      Matrix.blockDiagLeft (fun k : Fin N ↦ Ai - lam k • H) *ᵥ (Uinv *ᵥ δx t) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
    rw [← cardiac_variational_modal_decoupling hPinv hdiag Ai H,
      Matrix.mul_assoc _ U, hUUinv, Matrix.mul_one]
  rw [hvec] at hZ; rw [hasDerivAt_pi]; intro α
  simpa [ξl, Uinv, Matrix.blockDiagLeft_mulVec] using (hasDerivAt_pi.mp hZ) (l, α)

/-- Literal `+`-sign synchronous-piece $5N$-dimensional CRU network right-hand side. -/
def cardiacSyncPieceRHSLiteral {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v : Fin 5 → ℝ) (x : Fin N × Fin 5 → ℝ) : Fin N × Fin 5 → ℝ :=
  ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai + L ⊗ₖ H) *ᵥ x + cardiacDrive N v

theorem cardiacSyncPieceRHSLiteral_def {N : ℕ} (Ai : Matrix (Fin 5) (Fin 5) ℝ)
    (L : Matrix (Fin N) (Fin N) ℝ) (H : Matrix (Fin 5) (Fin 5) ℝ)
    (v : Fin 5 → ℝ) (x : Fin N × Fin 5 → ℝ) : cardiacSyncPieceRHSLiteral Ai L H v x =
      ((1 : Matrix (Fin N) (Fin N) ℝ) ⊗ₖ Ai + L ⊗ₖ H) *ᵥ x + cardiacDrive N v := rfl

/-- **Counterexample to literal `+\mathcal{L} \otimes H` sign in coupled CRU modal reduction**:
for $N = 2$ reciprocally coupled 5D CRUs ($L = W.\mathrm{outLaplacian}$, eigenvalues $(0, 2)$),
$A_i = -I_5$, and $H = E_{0,0}$, linearizing `cardiacSyncPieceRHSLiteral` around
$\mathbf{1}_2 \otimes s$ yields modal blocks $A_i + \lambda_l H$ with transverse $l = 1$ entry
$+1 > 0 \neq (A_i - 2 H)_{0,0} = -3$. -/
theorem erratum_cardiac_general_network_sign :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let L := W.outLaplacian
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![1, -1]]
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • P
    let Ai : Matrix (Fin 5) (Fin 5) ℝ := -1
    let H : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 0 0 1
    Pinv * P = 1 ∧ P * Pinv = 1 ∧ Pinv * L * P = Matrix.diagonal ![0, 2] ∧
    (∀ (v s : Fin 5 → ℝ) (δx : Fin 2 × Fin 5 → ℝ),
      cardiacSyncPieceRHSLiteral Ai L H v ((fun p ↦ s p.2) + δx) -
        cardiacSyncPieceRHSLiteral Ai L H v (fun p ↦ s p.2) =
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Ai + L ⊗ₖ H) *ᵥ δx) ∧
    (Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Ai + L ⊗ₖ H) * (P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) =
      Matrix.blockDiagLeft (fun l : Fin 2 ↦ Ai + (![(0 : ℝ), 2] l) • H) ∧
    (Ai + (![(0 : ℝ), 2] 1) • H) 0 0 = 1 ∧ 0 < (Ai + (![(0 : ℝ), 2] 1) • H) 0 0 ∧
    (Ai - (![(0 : ℝ), 2] 1) • H) 0 0 = -3 ∧
    (Ai + (![(0 : ℝ), 2] 1) • H) 0 0 ≠ (Ai - (![(0 : ℝ), 2] 1) • H) 0 0 := by
  intro W L P Pinv Ai H
  have hPinv : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : Pinv * L * P = Matrix.diagonal ![0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_two,
      L, W, P, Pinv, Matrix.outLaplacian_apply, Matrix.outWeight_def] <;> norm_num
  have hconj : (Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) *
        ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Ai + L ⊗ₖ H) * (P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) =
      Matrix.blockDiagLeft (fun l : Fin 2 ↦ Ai + (![(0 : ℝ), 2] l) • H) := by
    have h := cardiac_variational_modal_decoupling hPinv hdiag Ai (-H)
    have hkr : (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Ai - L ⊗ₖ (-H) =
        (1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ Ai + L ⊗ₖ H := by
      ext ⟨i, a⟩ ⟨j, b⟩; simp [sub_eq_add_neg]
    rw [hkr] at h; exact h.trans (by congr 1; funext l; simp [smul_neg, sub_neg_eq_add])
  have hpos1 : (Ai + (![(0 : ℝ), 2] 1) • H) 0 0 = 1 := by norm_num [Ai, H, Matrix.single]
  have hneg3 : (Ai - (![(0 : ℝ), 2] 1) • H) 0 0 = -3 := by norm_num [Ai, H, Matrix.single]
  exact ⟨hPinv, mul_eq_one_comm.mp hPinv, hdiag,
    fun v s δx ↦ by simp only [cardiacSyncPieceRHSLiteral, Matrix.mulVec_add]; abel,
    hconj, hpos1, by linarith, hneg3, by linarith⟩

/-- **Continuous switching ($S = I_5$) for the cardiac CRU model**. -/
theorem cardiac_saltation_eq_one {fMinus fPlus : Fin 5 → ℝ} (hcont : fPlus = fMinus)
    (gradH : Fin 5 → ℝ) :
    Dynamics.saltationMatrix (1 : Matrix (Fin 5) (Fin 5) ℝ) fMinus fPlus gradH = 1 :=
  Dynamics.saltationMatrix_one_of_eq hcont gradH

/-- Multi-piece continuous-switching ($S = I_5$) cardiac CRU MSF monodromy matrix
$\Psi(\eta) = \exp((A_{m-1} - \eta H) \Delta_{m-1}) \cdots \exp((A_0 - \eta H) \Delta_0)$. -/
noncomputable def cardiacModeMonodromy {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Fin m → Matrix (Fin 5) (Fin 5) 𝕜) (H : Matrix (Fin 5) (Fin 5) 𝕜)
    (Δ : Fin m → 𝕜) (η : 𝕜) : Matrix (Fin 5) (Fin 5) 𝕜 :=
  (List.ofFn fun i : Fin m ↦ NormedSpace.exp (Δ i • (A i - η • H))).reverse.prod

/-- **Cardiac CRU multi-piece MSF monodromy block-diagonalization**: conjugating the
$5N \times 5N$ $m$-piece continuous-switching propagator by $P \otimes I_5$ yields
$\mathrm{diag}_l(\Psi(\lambda_l))$. -/
theorem cardiac_monodromy_blockDiag {N m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Pinv L : Matrix (Fin N) (Fin N) 𝕜} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {lam : Fin N → 𝕜} (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A : Fin m → Matrix (Fin 5) (Fin 5) 𝕜) (H : Matrix (Fin 5) (Fin 5) 𝕜) (Δ : Fin m → 𝕜) :
    (Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) 𝕜)) *
        (List.ofFn fun i : Fin m ↦
          NormedSpace.exp
            (Δ i • ((1 : Matrix (Fin N) (Fin N) 𝕜) ⊗ₖ A i - L ⊗ₖ H))).reverse.prod *
        (P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) 𝕜)) =
      Matrix.blockDiagLeft (fun l : Fin N ↦ cardiacModeMonodromy A H Δ (lam l)) := by
  have h := Dynamics.msf_monodromy_blockDiag hPinv hP hdiag A (fun _ ↦ 1) H Δ (1 : 𝕜)
  simp only [Matrix.one_kronecker_one, one_mul, one_smul] at h
  rw [h]; congr 1; funext l; simp [cardiacModeMonodromy, Dynamics.msfMonodromy_def]

/-- **Determinant factorization of the $5N \times 5N$ cardiac CRU network monodromy**. -/
theorem det_cardiac_network_monodromy {N m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {P Pinv L : Matrix (Fin N) (Fin N) 𝕜} (hPinv : Pinv * P = 1) (hP : P * Pinv = 1)
    {lam : Fin N → 𝕜} (hdiag : Pinv * L * P = Matrix.diagonal lam)
    (A : Fin m → Matrix (Fin 5) (Fin 5) 𝕜) (H : Matrix (Fin 5) (Fin 5) 𝕜) (Δ : Fin m → 𝕜) :
    ((List.ofFn fun i : Fin m ↦
        NormedSpace.exp
          (Δ i • ((1 : Matrix (Fin N) (Fin N) 𝕜) ⊗ₖ A i - L ⊗ₖ H))).reverse.prod).det =
      ∏ l : Fin N, (cardiacModeMonodromy A H Δ (lam l)).det := by
  have h := Dynamics.det_msf_network_monodromy hPinv hP hdiag A (fun _ ↦ 1) H Δ (1 : 𝕜)
  simp only [Matrix.one_kronecker_one, one_mul, one_smul] at h
  rw [h]; exact Finset.prod_congr rfl fun l _ ↦ by
    simp [cardiacModeMonodromy, Dynamics.msfMonodromy_def]

/-- Intended-domain witness for Section 6.7: reciprocally coupled 2-CRU network ($5N = 10$) under
$\Delta$-periodic voltage-clamp drive with Laplacian eigenvalues $(0, 2)$. -/
theorem exists_cardiac_cru_msf_witness :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let L := W.outLaplacian
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1
    let Pinv : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • P
    let A : Fin 2 → Matrix (Fin 5) (Fin 5) ℝ := ![-1, -2 • 1]
    let H : Matrix (Fin 5) (Fin 5) ℝ := Matrix.single 0 0 1
    let Δ : Fin 2 → ℝ := ![1 / 2, 2 / 5]
    let v : ℝ → Fin 5 → ℝ := fun t ↦ ![Real.cos (2 * Real.pi * t / (9 / 10)), 0, 0, 0, 0]
    Function.Periodic (fun t ↦ cardiacDrive 2 (v t)) (9 / 10) ∧
    (∀ s : Fin 5 → ℝ,
      cardiacSyncPieceRHS (A 0) L H (v 0) (fun p ↦ s p.2) =
        fun p ↦ cardiacSingleRHS (A 0) (v 0) s p.2) ∧
    (Pinv ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) *
        (List.ofFn fun i : Fin 2 ↦
          NormedSpace.exp
            (Δ i • ((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ A i - L ⊗ₖ H))).reverse.prod *
        (P ⊗ₖ (1 : Matrix (Fin 5) (Fin 5) ℝ)) =
      Matrix.blockDiagLeft ![cardiacModeMonodromy A H Δ 0, cardiacModeMonodromy A H Δ 2] := by
  intro W L P Pinv A H Δ v
  have hv_per : Function.Periodic v (9 / 10) := fun t ↦ by
    ext α; fin_cases α
    · simp only [v, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [show 2 * Real.pi * (t + 9 / 10) / (9 / 10) =
        2 * Real.pi * t / (9 / 10) + 2 * Real.pi by ring, Real.cos_add_two_pi]
    all_goals rfl
  have hPinv : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hdiag : Pinv * L * P = Matrix.diagonal ![0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [L, W, P, Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.outLaplacian_apply,
        Matrix.outWeight_def]
  refine ⟨periodic_cardiacDrive 2 hv_per, fun s ↦ cardiacSyncPieceRHS_sync (A 0) W H (v 0) s, ?_⟩
  rw [cardiac_monodromy_blockDiag hPinv (mul_eq_one_comm.mp hPinv) hdiag A H Δ]
  congr 1; funext l; fin_cases l <;> rfl

end Section67

end Papers.arxiv_2308_09655
