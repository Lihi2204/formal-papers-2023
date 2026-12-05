module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iván León, Riccardo Muolo, Shigefumi Hata,
   Hiroya Nakao, "Higher-order interactions induce anomalous transitions to synchrony",
   arXiv:2309.09265 (v2), https://arxiv.org/abs/2309.09265, DOI:
   https://doi.org/10.1063/5.0176748. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09265.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Two-Cluster States, Stability Eigenvalues, and Slow Switching

Formalization of the two-cluster reduction and linear stability analysis (Appendix C,
Eqs. (B1)–(B6)), the symmetric $\Delta = \pi$ two-cluster family at $\alpha = \beta = 0$
(Section IV remark), and the Kori–Kuramoto slow-switching heteroclinic cycle stability
conditions (Appendix D) from León, Muolo, Hata, and Nakao (`arXiv:2309.09265v2`), proved
under standard Lean axioms.

## Main declarations

- `twoClusterConfig`, `rescaledTwoThreeBodyRHS_twoCluster_left`,
  `rescaledTwoThreeBodyRHS_twoCluster_right`: exact finite-$N$ reduction of Eq. (B1) to the
  two-cluster phase dynamics Eqs. (B2)–(B3).
- `clusterPhaseARHS_sub_clusterPhaseBRHS_eq_clusterDiffRHS`: derivation of the phase-difference
  equation $\dot{\Delta} = \dot{\theta}_A - \dot{\theta}_B$ (Eq. (B4)).
- `hasDerivAt_clusterDiffRHS`, `testOscillatorClusterRHS`,
  `hasDerivAt_testOscillatorClusterRHS_A`, `clusterBDisintegrationEigenvalue_eq_swap`:
  linearization identities giving the locking eigenvalue $\lambda_L$ (Eq. (B5)) and cluster
  disintegration eigenvalues $\lambda_A, \lambda_B$ (Eq. (B6)).
- `clusterDiffRHS_pi`, `isTwoClusterEquilibrium_pi_of_zero_lags`,
  `clusterLockingEigenvalue_pi_zero_lags`, `clusterADisintegrationEigenvalue_pi_zero_lags`,
  `clusterBDisintegrationEigenvalue_pi_zero_lags`, `isLinearlyStableTwoCluster_pi_iff`,
  `exists_isLinearlyStableTwoCluster_pi_iff`: existence and stability threshold
  $2K(2p - 1)^2 > 1$ (hence $K > 1/2$) for the $\Delta = \pi$ two-cluster state at
  $\alpha = \beta = 0$.
- `slowSwitching_implies_unstable_boundary_clusters_and_sync`,
  `exists_isStableSlowSwitching_witness`: necessity of unstable full synchronization and
  unstable saddle boundary two-cluster states for slow switching, together with an explicit
  parameter witness satisfying all Appendix D conditions.
-/

public section

namespace Papers.arxiv_2309_09265

/-! ### Finite-$N$ Two-Cluster Reduction (Appendix C, Eqs. (B1)–(B4)) -/

/-- Two-cluster phase configuration with $N_A$ oscillators in cluster $A$ at phase $\theta_A$
and $N_B$ oscillators in cluster $B$ at phase $\theta_B$. -/
def twoClusterConfig (NA NB : ℕ) (θA θB : ℝ) : Fin (NA + NB) → ℝ :=
  Fin.addCases (fun _ ↦ θA) (fun _ ↦ θB)

@[simp]
theorem twoClusterConfig_castAdd (NA NB : ℕ) (θA θB : ℝ) (i : Fin NA) :
    twoClusterConfig NA NB θA θB (Fin.castAdd NB i) = θA := by
  simp [twoClusterConfig]

@[simp]
theorem twoClusterConfig_natAdd (NA NB : ℕ) (θA θB : ℝ) (j : Fin NB) :
    twoClusterConfig NA NB θA θB (Fin.natAdd NA j) = θB := by
  simp [twoClusterConfig]

/-- Exact finite-$N$ reduction of the rescaled two- and three-body vector field for an
oscillator in cluster $A$ (Eq. (B2)), with cluster fraction $p = N_A / (N_A + N_B)$ and
phase separation $\Delta = \theta_A - \theta_B$. -/
theorem rescaledTwoThreeBodyRHS_twoCluster_left (K α β θA θB p : ℝ) {NA NB : ℕ}
    (hN : 0 < NA + NB) (hp : p = (NA : ℝ) / ((NA + NB : ℕ) : ℝ)) (i : Fin NA) :
    rescaledTwoThreeBodyRHS K α β (twoClusterConfig NA NB θA θB) (Fin.castAdd NB i) =
      clusterPhaseARHS K α β p (θA - θB) := by
  have hN0 : ((NA + NB : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, clusterPhaseARHS_def,
    pairwiseKernel_def, tripletKernel_def, twoClusterConfig_castAdd]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [twoClusterConfig_castAdd, twoClusterConfig_natAdd, Fin.sum_univ_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : θA - θA + α = 0 + α := by ring
  have h1 : θB - θA + α = -(θA - θB) + α := by ring
  have h2 : θA + θA - 2 * θA + β = 0 + β := by ring
  have h3 : θA + θB - 2 * θA + β = -(θA - θB) + β := by ring
  have h4 : θB + θA - 2 * θA + β = -(θA - θB) + β := by ring
  have h5 : θB + θB - 2 * θA + β = -2 * (θA - θB) + β := by ring
  rw [h0, h1, h2, h3, h4, h5, hp]
  push_cast
  push_cast at hN0
  field_simp [hN0]
  ring

/-- Exact finite-$N$ reduction of the rescaled two- and three-body vector field for an
oscillator in cluster $B$ (Eq. (B3)), with cluster fraction $p = N_A / (N_A + N_B)$ and
phase separation $\Delta = \theta_A - \theta_B$. -/
theorem rescaledTwoThreeBodyRHS_twoCluster_right (K α β θA θB p : ℝ) {NA NB : ℕ}
    (hN : 0 < NA + NB) (hp : p = (NA : ℝ) / ((NA + NB : ℕ) : ℝ)) (j : Fin NB) :
    rescaledTwoThreeBodyRHS K α β (twoClusterConfig NA NB θA θB) (Fin.natAdd NA j) =
      clusterPhaseBRHS K α β p (θA - θB) := by
  have hN0 : ((NA + NB : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [rescaledTwoThreeBodyRHS_def, twoThreeBodyRHS_def, clusterPhaseBRHS_def,
    pairwiseKernel_def, tripletKernel_def, twoClusterConfig_natAdd]
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [twoClusterConfig_castAdd, twoClusterConfig_natAdd, Fin.sum_univ_add,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : θB - θB + α = 0 + α := by ring
  have h1 : θA - θB + α = (θA - θB) + α := by ring
  have h2 : θB + θB - 2 * θB + β = 0 + β := by ring
  have h3 : θA + θB - 2 * θB + β = (θA - θB) + β := by ring
  have h4 : θB + θA - 2 * θB + β = (θA - θB) + β := by ring
  have h5 : θA + θA - 2 * θB + β = 2 * (θA - θB) + β := by ring
  rw [h0, h1, h2, h3, h4, h5, hp]
  push_cast
  push_cast at hN0
  field_simp [hN0]
  ring

/-- The evolution equation $\dot{\Delta} = \dot{\theta}_A - \dot{\theta}_B$ (Eq. (B4)) equals
the difference between the cluster-$A$ and cluster-$B$ angular velocities. -/
theorem clusterPhaseARHS_sub_clusterPhaseBRHS_eq_clusterDiffRHS (K α β p Δ : ℝ) :
    clusterPhaseARHS K α β p Δ - clusterPhaseBRHS K α β p Δ = clusterDiffRHS K α β p Δ := by
  simp only [clusterPhaseARHS_def, clusterPhaseBRHS_def, clusterDiffRHS_def]
  ring

/-! ### Stability Eigenvalues as Exact Linearizations (Appendix C, Eqs. (B5)–(B6)) -/

private lemma hasDerivAt_sin_linear (a b x : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (a * t + b)) (Real.cos (a * x + b) * a) x := by
  have ha : HasDerivAt (fun t ↦ a * t + b) a x := by
    convert ((hasDerivAt_id x).const_mul a).add_const b using 1
    · funext t
      simp
    · ring
  convert (Real.hasDerivAt_sin (a * x + b)).comp x ha using 1
  rfl

/-- Phase-locking stability eigenvalue $\lambda_L = \partial \dot{\Delta} / \partial \Delta$
as the exact derivative of `clusterDiffRHS` with respect to $\Delta$ (Eq. (B5)). -/
theorem hasDerivAt_clusterDiffRHS (K α β p Δ : ℝ) :
    HasDerivAt (fun x ↦ clusterDiffRHS K α β p x) (clusterLockingEigenvalue K α β p Δ) Δ := by
  have h1 : HasDerivAt (fun x ↦ Real.sin (-x + α)) (Real.cos (-Δ + α) * (-1)) Δ := by
    simpa [neg_one_mul] using hasDerivAt_sin_linear (-1) α Δ
  have h2 : HasDerivAt (fun x ↦ Real.sin (x + α)) (Real.cos (Δ + α) * 1) Δ := by
    simpa [one_mul] using hasDerivAt_sin_linear 1 α Δ
  have h3 : HasDerivAt (fun x ↦ Real.sin (-x + β)) (Real.cos (-Δ + β) * (-1)) Δ := by
    simpa [neg_one_mul] using hasDerivAt_sin_linear (-1) β Δ
  have h4 : HasDerivAt (fun x ↦ Real.sin (x + β)) (Real.cos (Δ + β) * 1) Δ := by
    simpa [one_mul] using hasDerivAt_sin_linear 1 β Δ
  have h5 : HasDerivAt (fun x ↦ Real.sin (-2 * x + β)) (Real.cos (-2 * Δ + β) * (-2)) Δ :=
    hasDerivAt_sin_linear (-2) β Δ
  have h6 : HasDerivAt (fun x ↦ Real.sin (2 * x + β)) (Real.cos (2 * Δ + β) * 2) Δ :=
    hasDerivAt_sin_linear 2 β Δ
  have htot :=
    ((((hasDerivAt_const Δ ((2 * p - 1) * pairwiseKernel α 0)).add (h1.const_mul (1 - p))).sub
      (h2.const_mul p)).add (hasDerivAt_const Δ ((2 * p - 1) * tripletKernel K β 0))).add
      (((h3.const_mul K).sub (h4.const_mul K)).const_mul (2 * p * (1 - p))) |>.add
      (((h5.const_mul K).const_mul ((1 - p) ^ 2)).sub ((h6.const_mul K).const_mul (p ^ 2)))
  convert htot using 1
  · funext x
    simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def,
      Pi.add_apply, Pi.sub_apply]
    ring
  · simp only [clusterLockingEigenvalue_def]
    ring

/-- Instantaneous angular velocity of a test oscillator at phase $\theta$ coupled to cluster $A$
(fraction $p$, phase $\theta_A$) and cluster $B$ (fraction $1 - p$, phase $\theta_B$). -/
@[expose] noncomputable def testOscillatorClusterRHS (K α β p θA θB θ : ℝ) : ℝ :=
  p * pairwiseKernel α (θA - θ) + (1 - p) * pairwiseKernel α (θB - θ) +
    p ^ 2 * tripletKernel K β (2 * θA - 2 * θ) +
    2 * p * (1 - p) * tripletKernel K β (θA + θB - 2 * θ) +
    (1 - p) ^ 2 * tripletKernel K β (2 * θB - 2 * θ)

@[simp]
theorem testOscillatorClusterRHS_def (K α β p θA θB θ : ℝ) :
    testOscillatorClusterRHS K α β p θA θB θ =
      p * pairwiseKernel α (θA - θ) + (1 - p) * pairwiseKernel α (θB - θ) +
        p ^ 2 * tripletKernel K β (2 * θA - 2 * θ) +
        2 * p * (1 - p) * tripletKernel K β (θA + θB - 2 * θ) +
        (1 - p) ^ 2 * tripletKernel K β (2 * θB - 2 * θ) :=
  rfl

/-- Cluster-$A$ disintegration eigenvalue $\lambda_A$ as the derivative of the test-oscillator
vector field with respect to $\theta$ evaluated at $\theta = \theta_A$ (Eq. (B6)). -/
theorem hasDerivAt_testOscillatorClusterRHS_A (K α β p θA θB : ℝ) :
    HasDerivAt (fun θ ↦ testOscillatorClusterRHS K α β p θA θB θ)
      (clusterADisintegrationEigenvalue K α β p (θA - θB)) θA := by
  have h1 : HasDerivAt (fun θ ↦ Real.sin (θA - θ + α)) (Real.cos α * (-1)) θA := by
    convert hasDerivAt_sin_linear (-1) (θA + α) θA using 2 <;> ring_nf
  have h2 : HasDerivAt (fun θ ↦ Real.sin (θB - θ + α))
      (Real.cos (-(θA - θB) + α) * (-1)) θA := by
    convert hasDerivAt_sin_linear (-1) (θB + α) θA using 2 <;> ring_nf
  have h3 : HasDerivAt (fun θ ↦ Real.sin (2 * θA - 2 * θ + β)) (Real.cos β * (-2)) θA := by
    convert hasDerivAt_sin_linear (-2) (2 * θA + β) θA using 2 <;> ring_nf
  have h4 : HasDerivAt (fun θ ↦ Real.sin (θA + θB - 2 * θ + β))
      (Real.cos (-(θA - θB) + β) * (-2)) θA := by
    convert hasDerivAt_sin_linear (-2) (θA + θB + β) θA using 2 <;> ring_nf
  have h5 : HasDerivAt (fun θ ↦ Real.sin (2 * θB - 2 * θ + β))
      (Real.cos (-2 * (θA - θB) + β) * (-2)) θA := by
    convert hasDerivAt_sin_linear (-2) (2 * θB + β) θA using 2 <;> ring_nf
  have htot :=
    ((((h1.const_mul p).add (h2.const_mul (1 - p))).add
      ((h3.const_mul K).const_mul (p ^ 2))).add
      ((h4.const_mul K).const_mul (2 * p * (1 - p)))).add
      ((h5.const_mul K).const_mul ((1 - p) ^ 2))
  convert htot using 1
  · funext θ
    simp only [testOscillatorClusterRHS_def, pairwiseKernel_def, tripletKernel_def, Pi.add_apply]
  · simp only [clusterADisintegrationEigenvalue_def]
    ring

/-- Cluster-exchange symmetry $\lambda_B(p, \Delta) = \lambda_A(1 - p, -\Delta)$ (Appendix C). -/
theorem clusterBDisintegrationEigenvalue_eq_swap (K α β p Δ : ℝ) :
    clusterBDisintegrationEigenvalue K α β p Δ =
      clusterADisintegrationEigenvalue K α β (1 - p) (-Δ) := by
  simp only [clusterBDisintegrationEigenvalue_def, clusterADisintegrationEigenvalue_def]
  ring_nf

/-! ### Symmetric $\Delta = \pi$ Two-Cluster Family at $\alpha = \beta = 0$ (Section IV) -/

private lemma sin_neg_pi_add (x : ℝ) : Real.sin (-Real.pi + x) = -Real.sin x := by
  have h : -Real.pi + x = -(Real.pi - x) := by ring
  rw [h, Real.sin_neg, Real.sin_pi_sub]

private lemma sin_pi_add (x : ℝ) : Real.sin (Real.pi + x) = -Real.sin x := by
  rw [add_comm, Real.sin_add_pi]

private lemma sin_neg_two_pi_add (x : ℝ) : Real.sin (-2 * Real.pi + x) = Real.sin x := by
  have h : -2 * Real.pi + x = x - 2 * Real.pi := by ring
  rw [h, Real.sin_sub_two_pi]

private lemma sin_two_pi_add (x : ℝ) : Real.sin (2 * Real.pi + x) = Real.sin x := by
  rw [add_comm, Real.sin_add_two_pi]

private lemma cos_neg_two_pi : Real.cos (-2 * Real.pi) = 1 := by
  have h : -2 * Real.pi = -(2 * Real.pi) := by ring
  rw [h, Real.cos_neg, Real.cos_two_pi]

/-- Exact evaluation of $\dot{\Delta}$ at $\Delta = \pi$ for arbitrary parameters. -/
theorem clusterDiffRHS_pi (K α β p : ℝ) :
    clusterDiffRHS K α β p Real.pi = 2 * (2 * p - 1) * Real.sin α := by
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, zero_add,
    sin_neg_pi_add, sin_pi_add, sin_neg_two_pi_add, sin_two_pi_add]
  ring

/-- For zero phase lags $\alpha = \beta = 0$, the symmetric antiphase state $\Delta = \pi$ is a
two-cluster equilibrium for every cluster fraction $p \in (0, 1)$. -/
theorem isTwoClusterEquilibrium_pi_of_zero_lags (K p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsTwoClusterEquilibrium K 0 0 p Real.pi := by
  refine ⟨hp0, hp1, Real.pi_pos, by linarith [Real.pi_pos], ?_⟩
  rw [clusterDiffRHS_pi]
  simp

/-- Phase-locking eigenvalue $\lambda_L = 1 - 2K(2p - 1)^2$ at $\alpha = \beta = 0$,
$\Delta = \pi$. -/
theorem clusterLockingEigenvalue_pi_zero_lags (K p : ℝ) :
    clusterLockingEigenvalue K 0 0 p Real.pi = 1 - 2 * K * (2 * p - 1) ^ 2 := by
  simp only [clusterLockingEigenvalue_def, add_zero, Real.cos_neg, Real.cos_pi,
    cos_neg_two_pi, Real.cos_two_pi]
  ring

/-- Cluster-$A$ disintegration eigenvalue $\lambda_A = -(2p - 1) - 2K(2p - 1)^2$ at
$\alpha = \beta = 0, \Delta = \pi$. -/
theorem clusterADisintegrationEigenvalue_pi_zero_lags (K p : ℝ) :
    clusterADisintegrationEigenvalue K 0 0 p Real.pi = -(2 * p - 1) - 2 * K * (2 * p - 1) ^ 2 := by
  simp only [clusterADisintegrationEigenvalue_def, add_zero, Real.cos_zero, Real.cos_neg,
    Real.cos_pi, cos_neg_two_pi]
  ring

/-- Cluster-$B$ disintegration eigenvalue $\lambda_B = (2p - 1) - 2K(2p - 1)^2$ at
$\alpha = \beta = 0, \Delta = \pi$. -/
theorem clusterBDisintegrationEigenvalue_pi_zero_lags (K p : ℝ) :
    clusterBDisintegrationEigenvalue K 0 0 p Real.pi = (2 * p - 1) - 2 * K * (2 * p - 1) ^ 2 := by
  simp only [clusterBDisintegrationEigenvalue_def, add_zero, Real.cos_zero, Real.cos_pi,
    Real.cos_two_pi]
  ring

/-- At $\alpha = \beta = 0$, the symmetric $\Delta = \pi$ two-cluster state with fraction
$p \in (0, 1)$ is linearly stable if and only if $2K(2p - 1)^2 > 1$ (Section IV remark). -/
theorem isLinearlyStableTwoCluster_pi_iff (K p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    IsLinearlyStableTwoCluster K 0 0 p Real.pi ↔ 1 < 2 * K * (2 * p - 1) ^ 2 := by
  rw [isLinearlyStableTwoCluster_def, clusterLockingEigenvalue_pi_zero_lags,
    clusterADisintegrationEigenvalue_pi_zero_lags,
    clusterBDisintegrationEigenvalue_pi_zero_lags]
  refine ⟨fun ⟨_, hL, _, _⟩ ↦ by linarith, fun h ↦ ?_⟩
  refine ⟨isTwoClusterEquilibrium_pi_of_zero_lags K p hp0 hp1, by linarith, by linarith,
    by linarith⟩

/-- At $\alpha = \beta = 0$, a linearly stable $\Delta = \pi$ two-cluster state exists for
some cluster fraction $p$ if and only if $K > 1/2$ (Section IV remark). -/
theorem exists_isLinearlyStableTwoCluster_pi_iff (K : ℝ) :
    (∃ p, IsLinearlyStableTwoCluster K 0 0 p Real.pi) ↔ (1 / 2 : ℝ) < K := by
  constructor
  · rintro ⟨p, h⟩
    have hp0 : 0 < p := h.1.1
    have hp1 : p < 1 := h.1.2.1
    have hK : 1 < 2 * K * (2 * p - 1) ^ 2 :=
      (isLinearlyStableTwoCluster_pi_iff K p hp0 hp1).mp h
    have hsq_lt : (2 * p - 1) ^ 2 < 1 := by nlinarith
    have hsq_nonneg : 0 ≤ (2 * p - 1) ^ 2 := sq_nonneg _
    nlinarith
  · intro hK
    have h2K : 0 < 2 * K := by linarith
    let r : ℝ := 1 / (2 * K)
    have hr0 : 0 < r := div_pos zero_lt_one h2K
    have hr1 : r < 1 := (div_lt_one h2K).mpr (by linarith)
    let u : ℝ := (1 + r) / 2
    have hu0 : 0 < u := by dsimp only [u]; linarith
    have hu1 : u < 1 := by dsimp only [u]; linarith
    have hru : r < u ^ 2 := by dsimp only [u]; nlinarith
    let p : ℝ := (1 + u) / 2
    have hp0 : 0 < p := by dsimp only [p]; linarith
    have hp1 : p < 1 := by dsimp only [p]; linarith
    have h2p : 2 * p - 1 = u := by dsimp only [p]; ring
    refine ⟨p, (isLinearlyStableTwoCluster_pi_iff K p hp0 hp1).mpr ?_⟩
    rw [h2p]
    have hKr : 2 * K * r = 1 := mul_div_cancel₀ 1 h2K.ne'
    nlinarith

/-! ### Slow-Switching Heteroclinic Cycle Stability (Appendix D) -/

/-- Whenever the Kori–Kuramoto slow-switching conditions hold, full synchronization is
linearly unstable and both boundary two-cluster equilibria $\Delta_1 < \Delta_3$ forming the
heteroclinic cycle are linearly unstable saddles (Appendix D). -/
theorem slowSwitching_implies_unstable_boundary_clusters_and_sync (K α β : ℝ)
    (h : IsStableSlowSwitching K α β) :
    ¬ IsLinearlyStableFullSync K α β ∧
      ∃ p Δ₁ Δ₃ : ℝ,
        IsTwoClusterEquilibrium K α β p Δ₁ ∧
        IsTwoClusterEquilibrium K α β p Δ₃ ∧
        Δ₁ < Δ₃ ∧
        ¬ IsLinearlyStableTwoCluster K α β p Δ₁ ∧
        ¬ IsLinearlyStableTwoCluster K α β p Δ₃ := by
  rcases h with ⟨p, Δ₁, Δ₂, Δ₃, hEq1, _, hEq3, h12, h23, hSync, _, _, _, hA1, _, _, hB3⟩
  refine ⟨hSync, p, Δ₁, Δ₃, hEq1, hEq3, lt_trans h12 h23, ?_, ?_⟩
  · intro hStab1
    linarith [hStab1.2.2.1]
  · intro hStab3
    linarith [hStab3.2.2.2]

private lemma clusterDiffRHS_half_zero_beta (K α Δ : ℝ) :
    clusterDiffRHS K α 0 (1 / 2) Δ = -Real.sin Δ * (Real.cos α + K * (1 + Real.cos Δ)) := by
  have h1 : Real.sin (-Δ + α) - Real.sin (Δ + α) = -2 * Real.sin Δ * Real.cos α := by
    have hs1 : Real.sin (-Δ + α) = -Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α := by
      have : -Δ + α = α - Δ := by ring
      rw [this, Real.sin_sub]
      ring
    have hs2 : Real.sin (Δ + α) = Real.sin Δ * Real.cos α + Real.cos Δ * Real.sin α :=
      Real.sin_add Δ α
    linarith
  have h2 : Real.sin (-2 * Δ) - Real.sin (2 * Δ) = -4 * Real.sin Δ * Real.cos Δ := by
    have hs : -2 * Δ = -(2 * Δ) := by ring
    rw [hs, Real.sin_neg, Real.sin_two_mul]
    ring
  simp only [clusterDiffRHS_def, pairwiseKernel_def, tripletKernel_def, add_zero, Real.sin_neg]
  linear_combination (1 / 2 : ℝ) * h1 + (1 / 4 : ℝ) * K * h2

private lemma clusterLockingEigenvalue_negOne_half (α Δ : ℝ) :
    clusterLockingEigenvalue (-1) α 0 (1 / 2) Δ =
      2 * Real.cos Δ ^ 2 + (1 - Real.cos α) * Real.cos Δ - 1 := by
  have h1 : Real.cos (-Δ + α) + Real.cos (Δ + α) = 2 * Real.cos Δ * Real.cos α := by
    have hc1 : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
      have : -Δ + α = α - Δ := by ring
      rw [this, Real.cos_sub]
      ring
    have hc2 : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
      Real.cos_add Δ α
    linarith
  have h2 : Real.cos (-2 * Δ) = Real.cos (2 * Δ) := by
    have : -2 * Δ = -(2 * Δ) := by ring
    rw [this, Real.cos_neg]
  simp only [clusterLockingEigenvalue_def, add_zero, Real.cos_neg, h2, Real.cos_two_mul]
  linear_combination -(1 / 2 : ℝ) * h1

private lemma clusterADisintegrationEigenvalue_negOne_half (α Δ : ℝ) :
    clusterADisintegrationEigenvalue (-1) α 0 (1 / 2) Δ =
      Real.cos Δ ^ 2 + (1 - (1 / 2) * Real.cos α) * Real.cos Δ -
        (1 / 2) * Real.cos α - (1 / 2) * Real.sin Δ * Real.sin α := by
  have hc1 : Real.cos (-Δ + α) = Real.cos Δ * Real.cos α + Real.sin Δ * Real.sin α := by
    have : -Δ + α = α - Δ := by ring
    rw [this, Real.cos_sub]
    ring
  have h2 : Real.cos (-2 * Δ) = Real.cos (2 * Δ) := by
    have : -2 * Δ = -(2 * Δ) := by ring
    rw [this, Real.cos_neg]
  simp only [clusterADisintegrationEigenvalue_def, add_zero, Real.cos_zero, Real.cos_neg,
    hc1, h2, Real.cos_two_mul]
  ring

private lemma clusterBDisintegrationEigenvalue_negOne_half (α Δ : ℝ) :
    clusterBDisintegrationEigenvalue (-1) α 0 (1 / 2) Δ =
      Real.cos Δ ^ 2 + (1 - (1 / 2) * Real.cos α) * Real.cos Δ -
        (1 / 2) * Real.cos α + (1 / 2) * Real.sin Δ * Real.sin α := by
  have hc1 : Real.cos (Δ + α) = Real.cos Δ * Real.cos α - Real.sin Δ * Real.sin α :=
    Real.cos_add Δ α
  simp only [clusterBDisintegrationEigenvalue_def, add_zero, Real.cos_zero, hc1, Real.cos_two_mul]
  ring

/-- Existence of coupling parameters $(K, \alpha, \beta)$ satisfying all Kori–Kuramoto
slow-switching heteroclinic cycle stability conditions in Appendix D (specifically $K = -1$,
$\beta = 0$, $\cos\alpha = 1/4$ with $\alpha \in (-\pi/2, 0)$, and $p = 1/2$). -/
theorem exists_isStableSlowSwitching_witness :
    ∃ K α β, IsStableSlowSwitching K α β := by
  have ⟨θ₀, ⟨hθ₀_pos, hθ₀_lt⟩, hcosθ₀⟩ :
      ∃ θ₀ ∈ Set.Ioo 0 (Real.pi / 2), Real.cos θ₀ = 1 / 4 :=
    intermediate_value_Ioo' (by positivity) Real.continuous_cos.continuousOn
      ⟨by rw [Real.cos_pi_div_two]; norm_num, by rw [Real.cos_zero]; norm_num⟩
  have ⟨θ₁, ⟨hθ₁_gt, hθ₁_lt⟩, hcosθ₁⟩ :
      ∃ θ₁ ∈ Set.Ioo (Real.pi / 2) Real.pi, Real.cos θ₁ = -3 / 4 :=
    intermediate_value_Ioo' (by linarith [Real.pi_pos]) Real.continuous_cos.continuousOn
      ⟨by rw [Real.cos_pi]; norm_num, by rw [Real.cos_pi_div_two]; norm_num⟩
  let α : ℝ := -θ₀
  have hcosα : Real.cos α = 1 / 4 := by simp [α, hcosθ₀]
  have hsinα_neg : Real.sin α < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by dsimp only [α]; linarith)
      (by dsimp only [α]; linarith [Real.pi_pos])
  have hsinα_sq : Real.sin α ^ 2 = 15 / 16 := by
    nlinarith [Real.sin_sq_add_cos_sq α]
  have hsinθ₁_pos : 0 < Real.sin θ₁ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) hθ₁_lt
  have hsinθ₁_sq : Real.sin θ₁ ^ 2 = 7 / 16 := by
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  let Δ₁ : ℝ := θ₁
  let Δ₂ : ℝ := Real.pi
  let Δ₃ : ℝ := 2 * Real.pi - θ₁
  have hcosΔ₃ : Real.cos Δ₃ = -3 / 4 := by
    dsimp only [Δ₃]
    rw [Real.cos_two_pi_sub, hcosθ₁]
  have hsinΔ₃ : Real.sin Δ₃ = -Real.sin θ₁ := by
    dsimp only [Δ₃]
    exact Real.sin_two_pi_sub θ₁
  have hprod : 7 / 16 < -(Real.sin θ₁ * Real.sin α) := by
    have hpos : 0 < -(Real.sin θ₁ * Real.sin α) := by nlinarith
    have hsq : (7 / 16 : ℝ) ^ 2 < (-(Real.sin θ₁ * Real.sin α)) ^ 2 := by
      have : (-(Real.sin θ₁ * Real.sin α)) ^ 2 = Real.sin θ₁ ^ 2 * Real.sin α ^ 2 := by ring
      rw [this, hsinθ₁_sq, hsinα_sq]
      norm_num
    nlinarith
  refine ⟨-1, α, 0, 1 / 2, Δ₁, Δ₂, Δ₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by dsimp only [Δ₁]; linarith [Real.pi_pos],
      by dsimp only [Δ₁]; linarith [Real.pi_pos], ?_⟩
    rw [clusterDiffRHS_half_zero_beta, hcosα]
    dsimp only [Δ₁]
    rw [hcosθ₁]
    ring
  · refine ⟨by norm_num, by norm_num, Real.pi_pos, by dsimp only [Δ₂]; linarith [Real.pi_pos], ?_⟩
    rw [clusterDiffRHS_half_zero_beta]
    simp [Δ₂]
  · refine ⟨by norm_num, by norm_num, by dsimp only [Δ₃]; linarith [Real.pi_pos],
      by dsimp only [Δ₃]; linarith [Real.pi_pos], ?_⟩
    rw [clusterDiffRHS_half_zero_beta, hcosα, hcosΔ₃]
    ring
  · dsimp only [Δ₁, Δ₂]; linarith
  · dsimp only [Δ₂, Δ₃]; linarith
  · simp only [isLinearlyStableFullSync_def, Real.cos_zero, hcosα]
    norm_num
  · rw [clusterLockingEigenvalue_negOne_half]
    dsimp only [Δ₂]
    rw [Real.cos_pi, hcosα]
    norm_num
  · rw [clusterLockingEigenvalue_negOne_half]
    dsimp only [Δ₁]
    rw [hcosθ₁, hcosα]
    norm_num
  · rw [clusterLockingEigenvalue_negOne_half, hcosΔ₃, hcosα]
    norm_num
  · rw [clusterADisintegrationEigenvalue_negOne_half]
    dsimp only [Δ₁]
    rw [hcosθ₁, hcosα]
    linarith
  · rw [clusterBDisintegrationEigenvalue_negOne_half]
    dsimp only [Δ₁]
    rw [hcosθ₁, hcosα]
    linarith
  · rw [clusterADisintegrationEigenvalue_negOne_half, hcosΔ₃, hsinΔ₃, hcosα]
    linarith
  · rw [clusterBDisintegrationEigenvalue_negOne_half, hcosΔ₃, hsinΔ₃, hcosα]
    linarith

end Papers.arxiv_2309_09265
