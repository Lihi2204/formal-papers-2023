module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Doyon, Friedrich Hübner, Takato
   Yoshimura, "Generalised $T\bar{T}$-deformations of classical free particles",
   arXiv:2312.14855 (v1), https://arxiv.org/abs/2312.14855. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14855.Integrability
public import Papers.arxiv_2312_14855.TBACounterexamples
public import Papers.arxiv_2312_14855.TTBarFlow
public import Papers.arxiv_2312_14855.TracerBoxTBA

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# Main Theorems and Joint Domain Non-Vacuity

This module assembles the headline main theorems of Doyon–Hübner–Yoshimura (`arXiv:2312.14855v1`)
under standard Lean axioms and proves joint domain non-vacuity on genuine interacting Bethe
potentials:

1. Generalised $T\bar{T}$-deformation of free particles (`Theorem \ref{thsummaryttbar}`,
   `\eqref{Hhatsummary}`, `\eqref{genTTbarsummary}`) and conventional polynomial $T\bar{T}$
   specialisation (`Remark 2.2`, `\eqref{TTbarconventional}` with repaired alternating weights).
2. Finite-volume local TBA theorem (`Theorem \ref{theoTBA}`, `\eqref{fTBAL}`–`\eqref{eq:limkappa}`,
   with sharp repaired $(1 - A)^{-1}$ bound).
3. Infinite-volume local TBA theorem (`Theorem \ref{thsummaryTBA}` and `Theorem \ref{theoTBA2}`,
   establishing `TakesLocalTBAForm`, bounded uniqueness, `< 2\pi` bound, and sharp repaired
   free-energy bounds, together with the polynomial-charge LDA branch `\eqref{eq:ggelda}`).
4. Joint non-vacuity (`bethe_joint_domain_nonvacuity`) witnessing all dynamical, $T\bar{T}$,
   polynomial-$T\bar{T}$, homogeneous TBA, tracer TBA, finite-volume TBA, and local TBA
   hypotheses jointly on non-degenerate interacting `BethePotential` systems.

## Main declarations

- `thsummaryttbar`, `isTTBarDeformation_of_polynomial_deformationW`
- `takesFiniteVolumeTBAForm_hamiltonian`, `theoTBA_hamiltonian`
- `tbaCoupling_lt_one_of_boundD`, `tbaCoupling_lt_one_of_boundCE`
- `takesLocalTBAForm_hamiltonian`, `thsummaryTBA`, `theoTBA2`
- `ldaPartitionFunction_eq_tracerLDAPartitionFunction_poly`,
  `takesLocalTBAForm_ldaPartitionFunction_poly`
- `bethe_joint_domain_nonvacuity`

## Source correspondence

- `main.tex`, Section 2 (`Theorem \ref{thsummaryttbar}`,
  `Remark 2.2`, `Theorem \ref{thsummaryTBA}`, `Remark` at lines 475–477), Section 3
  (`Definition \ref{defiTTbar}`, `Definition \ref{defigenTTbar}`, `Definition \ref{defiTBAlocal}`,
  `Definition \ref{defiTBAfinite}`, `\eqref{eq:ggelda}`, `\eqref{eq:ggetracerlda}`), and
  Sections 4.4, 5.3 (`Theorem \ref{theoTBA}`, `Theorem \ref{theoTBA2}`).

## Formalization notes

See `FiniteVolumeTBA.lean`, `TTBarFlow.lean`, `TBACounterexamples.lean`, `ForestResummation.lean`,
`DirectedMatrixTree.lean`, and `Papers/arxiv_2312_14855/README.md` (`## Formalization Notes`).
-/

public section
noncomputable section
namespace Papers.arxiv_2312_14855

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

/-! ### 1. Generalised and Conventional $T\bar{T}$-Deformation Theorems -/

private lemma scale_max_eq (P : BethePotential) {lam : ℝ} (hlam : 0 ≤ lam) :
    P.scale (le_max_left 0 lam) = P.scale hlam := by
  ext w <;> simp [max_eq_right hlam]

/-- Main generalised $T\bar{T}$-deformation theorem (`Theorem \ref{thsummaryttbar}`): the flow
$\lambda \mapsto H_{\lambda\psi}$ satisfies `\eqref{Hhatsummary}` and `\eqref{genTTbarsummary}`
everywhere on phase space with $w(x, \theta) = \frac{1}{2} \psi_x(x, \theta)$, and exhibits
$H_\psi$ as a generalised $T\bar{T}$-deformation (`Definition \ref{defigenTTbar}`) of classical
free particles $H_0(\mathbf{x}, \mathbf{p}) = \frac{1}{2} \sum_i p_i^2$. -/
theorem thsummaryttbar (P : BethePotential) :
    (∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      HasDerivWithinAt (fun μ ↦ hamiltonian (P.scale (le_max_left 0 μ)) z)
        (genTTBarRHS (hamiltonian (P.scale (le_max_left 0 lam)))
          (asymptoticTheta (P.scale (le_max_left 0 lam))) (deformationW P) z)
        (Icc 0 1) lam) ∧
    (∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      HasDerivWithinAt (fun μ ↦ hamiltonian (P.scale (le_max_left 0 μ)) z)
        (continuumDensity (asymptoticTheta (P.scale (le_max_left 0 lam))) z (fun p ↦
            continuumCurrent (hamiltonian (P.scale (le_max_left 0 lam)))
              (asymptoticTheta (P.scale (le_max_left 0 lam))) z
              (fun q ↦ deformationW P (p.1 - q.1, p.2 - q.2))) -
          continuumCurrent (hamiltonian (P.scale (le_max_left 0 lam)))
            (asymptoticTheta (P.scale (le_max_left 0 lam))) z (fun p ↦
              continuumDensity (asymptoticTheta (P.scale (le_max_left 0 lam))) z
                (fun q ↦ deformationW P (p.1 - q.1, p.2 - q.2))))
        (Icc 0 1) lam) ∧
    IsGenTTBarDeformation (fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2)
      (fun N ↦ hamiltonian (N := N) P) := by
  let H : ℝ → ∀ N : ℕ, V N × V N → ℝ := fun μ _ z ↦ hamiltonian (P.scale (le_max_left 0 μ)) z
  have hderiv_all : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      HasDerivWithinAt (fun μ ↦ H μ N z)
        (genTTBarRHS (H lam N) (asymptoticTheta (P.scale (le_max_left 0 lam)))
          (deformationW P) z) (Icc 0 1) lam := by
    intro lam hlam N z
    have hd := hasDerivWithinAt_hamiltonian_scale_eq_genTTBarRHS P hlam z
    rwa [← scale_max_eq P hlam.1] at hd
  have hcont_all : ∀ lam ∈ Icc (0 : ℝ) 1, ∀ (N : ℕ) (z : V N × V N),
      HasDerivWithinAt (fun μ ↦ H μ N z)
        (continuumDensity (asymptoticTheta (P.scale (le_max_left 0 lam))) z (fun p ↦
            continuumCurrent (H lam N) (asymptoticTheta (P.scale (le_max_left 0 lam))) z
              (fun q ↦ deformationW P (p.1 - q.1, p.2 - q.2))) -
          continuumCurrent (H lam N) (asymptoticTheta (P.scale (le_max_left 0 lam))) z (fun p ↦
            continuumDensity (asymptoticTheta (P.scale (le_max_left 0 lam))) z
              (fun q ↦ deformationW P (p.1 - q.1, p.2 - q.2))))
        (Icc 0 1) lam := by
    intro lam hlam N z
    rw [continuumDensity_continuumCurrent_eq_genTTBarRHS]
    exact hderiv_all lam hlam N z
  refine ⟨hderiv_all, hcont_all, ?_⟩
  rw [isGenTTBarDeformation_iff]
  have h0 : H 0 = fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2 := by
    funext N z
    dsimp only [H]
    rw [scale_max_eq P le_rfl, hamiltonian_scale_zero]
  have h1 : H 1 = fun N ↦ hamiltonian (N := N) P := by
    funext N z
    dsimp only [H]
    rw [scale_max_eq P zero_le_one, hamiltonian_scale_one]
  refine ⟨H, fun lam ↦ (P.scale (le_max_left 0 lam)).ε,
    fun lam q ↦ scatteringShift (P.scale (le_max_left 0 lam)) (q.1 - q.2),
    fun lam N ↦ asymptoticTheta (P.scale (le_max_left 0 lam)), deformationW P,
    h0, h1, contDiff_deformationW P, fun lam _ ↦ isFiniteRangeLiouvilleIntegrable_hamiltonian _,
    fun lam hlam N z ↦ differentiableWithinAt_hamiltonian_scale P hlam z, ?_⟩
  intro lam hlam
  obtain ⟨hε, hφ, hHθ, hW_ex, θLoc, hθLoc_cd, hθLoc_eq⟩ :=
    isFiniteRangeTracerDynamics_iff.1
      (isFiniteRangeTracerDynamics_hamiltonian (P.scale (le_max_left 0 lam)))
  refine ⟨hε, hφ, fun N ↦ (hHθ N).2.2, ⟨θLoc, hθLoc_cd, hθLoc_eq⟩, fun N ↦ ?_⟩
  obtain ⟨W, hW_σ, hW_θ⟩ := hW_ex N
  exact ⟨W, hW_σ, hW_θ, fun z _ ↦ hderiv_all lam hlam N z⟩

private lemma ttbarBilinear_const_mul {N : ℕ} (H : V N × V N → ℝ) (c : ℝ) (h : ℝ → ℝ)
    (A B : Fin N → V N × V N → ℝ) (z : V N × V N) :
    ttbarBilinear H (fun x ↦ c * h x) A B z = c * ttbarBilinear H h A B z := by
  simp only [ttbarBilinear_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [show (fun u ↦ c * h (z.1 i - u)) = fun u ↦ c * (fun t ↦ h (z.1 i - t)) u from rfl,
    show (fun y ↦ c * h (y - z.1 j)) = fun y ↦ c * (fun t ↦ h (t - z.1 j)) y from rfl,
    MeasureTheory.integral_const_mul]
  ring

private lemma fin_sum_eq_range_sum {M : ℕ} (f : ℕ → ℝ) :
    (∑ a : Fin (M + 1), f a.1) = ∑ a ∈ Finset.range (M + 1), f a :=
  Finset.sum_bij (fun (a : Fin (M + 1)) _ ↦ a.1)
    (fun a _ ↦ Finset.mem_range.2 a.2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun n hn ↦ ⟨⟨n, Finset.mem_range.1 hn⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Polynomial $T\bar{T}$ specialisation (`Remark 2.2`, `\eqref{TTbarconventional}` repaired with
alternating binomial weights): if $w(x, \theta) = h(x) \sum_{c=0}^M w_c \theta^c$ with
$h \in C^1(\mathbb{R})$, then $H_\psi$ is a standard $T\bar{T}$-deformation
(`Definition \ref{defiTTbar}`) of classical free particles driven by the tracer conserved densities
and currents of $A_{a,i} = (\theta_i^\lambda)^a$ with weights
$w_{a,b}(x) = (-1)^b w_{a+b} \binom{a+b}{a} h(x)$. -/
theorem isTTBarDeformation_of_polynomial_deformationW (P : BethePotential) (M : ℕ)
    {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) (wc : ℕ → ℝ)
    (hw : ∀ q : ℝ × ℝ, deformationW P q = h q.1 * ∑ c ∈ Finset.range (M + 1), wc c * q.2 ^ c) :
    IsTTBarDeformation (fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2)
      (fun N ↦ hamiltonian (N := N) P) := by
  rw [isTTBarDeformation_iff]
  let H : ℝ → ∀ N : ℕ, V N × V N → ℝ := fun μ _ z ↦ hamiltonian (P.scale (le_max_left 0 μ)) z
  let wc' : ℕ → ℝ := fun c ↦ if c ≤ M then wc c else 0
  let w : Fin (M + 1) → Fin (M + 1) → ℝ → ℝ := fun a b x ↦
    ((-1 : ℝ) ^ b.1 * wc' (a.1 + b.1) * ((a.1 + b.1).choose a.1 : ℝ)) * h x
  let A : ℝ → ∀ N : ℕ, Fin (M + 1) → Fin N → V N × V N → ℝ := fun lam _ a i u ↦
    (asymptoticTheta (P.scale (le_max_left 0 lam)) u i) ^ a.1
  have h0 : H 0 = fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2 := by
    funext N z; dsimp only [H]; rw [scale_max_eq P le_rfl, hamiltonian_scale_zero]
  have h1 : H 1 = fun N ↦ hamiltonian (N := N) P := by
    funext N z; dsimp only [H]; rw [scale_max_eq P zero_le_one, hamiltonian_scale_one]
  refine ⟨H, M + 1, w, A, h0, h1, fun a b ↦ contDiff_const.mul hh,
    fun _ _ ↦ isFiniteRangeLiouvilleIntegrable_hamiltonian _, fun lam hlam N z ↦ ?_⟩
  refine ⟨fun a ↦ isConservedCurrent_asymptoticTheta_pow (P.scale (le_max_left 0 lam)) a.1, ?_⟩
  have hwc' : ∀ c, M < c → wc' c = 0 := fun c hc ↦ ite_eq_right (not_le.2 hc)
  have hsum_eq : (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
      ttbarBilinear (H lam N) (w a b) (A lam N a) (A lam N b) z) =
      genTTBarRHS (H lam N) (asymptoticTheta (P.scale (le_max_left 0 lam)))
        (deformationW P) z := by
    let term (a b : ℕ) : ℝ := (-1 : ℝ) ^ b * wc' (a + b) * ((a + b).choose a : ℝ) *
      ttbarBilinear (H lam N) h
        (fun i u ↦ (asymptoticTheta (P.scale (le_max_left 0 lam)) u i) ^ a)
        (fun i u ↦ (asymptoticTheta (P.scale (le_max_left 0 lam)) u i) ^ b) z
    have hcoeff : (∑ a : Fin (M + 1), ∑ b : Fin (M + 1),
        ttbarBilinear (H lam N) (w a b) (A lam N a) (A lam N b) z) =
        ∑ a ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), term a b := by
      have h1 : ∀ a b : Fin (M + 1),
          ttbarBilinear (H lam N) (w a b) (A lam N a) (A lam N b) z = term a.1 b.1 :=
        fun a b ↦ ttbarBilinear_const_mul _ _ h _ _ z
      simp_rw [h1]
      trans ∑ a : Fin (M + 1), ∑ b ∈ Finset.range (M + 1), term a.1 b
      · exact Finset.sum_congr rfl fun a _ ↦ fin_sum_eq_range_sum (term a.1)
      · exact fin_sum_eq_range_sum (fun a ↦ ∑ b ∈ Finset.range (M + 1), term a b)
    rw [hcoeff]
    have hs := sum_ttbarBilinear_polynomial_eq_genTTBarRHS P (le_max_left 0 lam) h wc' hwc' z
    have hfun : (fun q : ℝ × ℝ ↦ h q.1 * ∑ c ∈ Finset.range (M + 1), wc' c * q.2 ^ c) =
        deformationW P := funext fun q ↦ by
      rw [hw q]; congr 1
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [show wc' c = wc c from ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hc))]
    rwa [hfun] at hs
  rw [hsum_eq]
  have hd := hasDerivWithinAt_hamiltonian_scale_eq_genTTBarRHS P hlam z
  rwa [← scale_max_eq P hlam.1] at hd

/-! ### 2. Finite-Volume Local TBA Theorem (`Theorem \ref{theoTBA}`) -/

/-- Finite-volume TBA form (`Definition \ref{defiTBAfinite}`) for semiclassical Bethe systems at
any scale $L > 0$ and all couplings $0 \le A < 1$. -/
theorem takesFiniteVolumeTBAForm_hamiltonian (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {L : ℝ} (hL : 0 < L) :
    TakesFiniteVolumeTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) (betheTBAKernel P) L := by
  have htba := finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL
  rw [takesFiniteVolumeTBAForm_iff]
  refine ⟨hL, isFiniteRangeLiouvilleIntegrable_hamiltonian P,
    isFiniteRangeTracerDynamics_hamiltonian P,
    fun L' _ θ θ' ↦ differentiable_betheTBAKernel P L' θ θ',
    tendsto_betheTBAKernel_sub P, htba.1, finiteVolPseudoEnergy P β L,
    integrable_mbFreeEnergy_finiteVolPseudoEnergy P hβ hφ hF hsup hA hL, ?_, htba.2.2.1, ?_⟩
  · refine Eventually.of_forall fun p ↦ ?_
    simp_rw [deriv_betheTBAKernel]
    exact integrable_finiteVolTBAConv P hβ hφ hsup hA L p
  · refine Eventually.of_forall fun p ↦ ?_
    simp_rw [deriv_betheTBAKernel]
    exact finiteVolPseudoEnergy_eq_tba P hβ hφ hsup hA L p

/-- Finite-volume local TBA theorem (`Theorem \ref{theoTBA}`, `\eqref{fTBAL}`–`\eqref{eq:limkappa}`,
with sharp repaired $(1 - A)^{-1}$ bound replacing the uncalibrated $A/(1-A)$ numerator) for all
$0 \le A < 1$ and $L > 0$. -/
theorem theoTBA_hamiltonian (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1) :
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
    (∀ {L : ℝ}, 0 < L → Z L < ⊤ ∧ finiteVolFreeEnergy Z L ≤ 0 ∧
      finiteVolFreeEnergy Z L ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) ∧
      |finiteVolFreeEnergy Z L| ≤
        (boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) ∧
      TakesFiniteVolumeTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
        (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
        (fun q ↦ scatteringShift P (q.1 - q.2)) (betheTBAKernel P) L) ∧
    (⨆ L : {L : ℝ // 0 < L}, |finiteVolFreeEnergy Z L.1|) ≤
      (boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) := by
  refine ⟨fun {L} hL ↦ ?_, iSup_abs_finiteVolFreeEnergy_le P hβ hφ hF hsup hA⟩
  have htba := finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL
  exact ⟨htba.1, htba.2.2.2.2.1, htba.2.2.2.1, htba.2.2.2.2.2,
    takesFiniteVolumeTBAForm_hamiltonian P hβ hφ hF hsup hA hL⟩

/-! ### 3. Coupling Conversion and Infinite-Volume Local TBA
    (`Theorem \ref{thsummaryTBA}`, `\ref{theoTBA2}`) -/

/-- The quadratic coupling bound `\eqref{eq:boundD}`,
$A < \frac{e}{2}(\sqrt{1 + 4 e^{-1}} - 1)$, implies $A < 1$. -/
theorem tbaCoupling_lt_one_of_boundD {A : ℝ}
    (hD : A < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1)) : A < 1 := by
  have he : Real.exp 1 * Real.exp (-1) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hen : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hsq : Real.sqrt (1 + 4 * Real.exp (-1)) < 1 + 2 * Real.exp (-1) :=
    (Real.sqrt_lt' (by positivity)).2 (by nlinarith [sq_pos_of_pos hen])
  have hlt : (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) < 1 := by
    have h1 := mul_lt_mul_of_pos_left (sub_lt_sub_right hsq 1)
      (by positivity : (0 : ℝ) < Real.exp 1 / 2)
    have h2 : (Real.exp 1 / 2) * ((1 + 2 * Real.exp (-1)) - 1) = 1 := by
      calc (Real.exp 1 / 2) * ((1 + 2 * Real.exp (-1)) - 1)
        _ = Real.exp 1 * Real.exp (-1) := by ring
        _ = 1 := he
    linarith
  exact hD.trans hlt

/-- The main-theorem coupling bound `\eqref{eq:boundCE}`,
$e^{-\beta_-} \varphi_{\mathrm{tot}} < \pi (\sqrt{1 + 4 e^{-1}} - 1)$, implies both
`\eqref{eq:boundD}` and $A < 1$. -/
theorem tbaCoupling_lt_one_of_boundCE (P : BethePotential) (β : ℝ × ℝ → EReal)
    (hCE : (boltzmannSup β).toReal * totalScatteringShift P <
      Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1)) :
    tbaCoupling P β < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) ∧
      tbaCoupling P β < 1 := by
  have hD : tbaCoupling P β < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
    rw [tbaCoupling_def]
    have hmul := mul_lt_mul_of_pos_left hCE (by positivity : (0 : ℝ) < Real.exp 1 / (2 * Real.pi))
    calc Real.exp 1 * (boltzmannSup β).toReal * totalScatteringShift P / (2 * Real.pi)
      _ = (Real.exp 1 / (2 * Real.pi)) * ((boltzmannSup β).toReal * totalScatteringShift P) := by
          ring
      _ < (Real.exp 1 / (2 * Real.pi)) * (Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1)) :=
          hmul
      _ = (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
          field_simp [Real.pi_pos.ne']
  exact ⟨hD, tbaCoupling_lt_one_of_boundD hD⟩

/-- Infinite-volume local TBA form (`Definition \ref{defiTBAlocal}`) for semiclassical Bethe systems
under $A < 1$ and $x$-uniform continuity `\eqref{eq:uniformcontinuity}`. -/
theorem takesLocalTBAForm_hamiltonian (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤) (hA : tbaCoupling P β < 1)
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    TakesLocalTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) := by
  have htba := theoTBA2_local P hβ hφ hF hsup hA hS hR_lim hR
  rw [takesLocalTBAForm_iff]
  refine ⟨isFiniteRangeLiouvilleIntegrable_hamiltonian P,
    isFiniteRangeTracerDynamics_hamiltonian P,
    fun L hL ↦ (finiteVolFreeEnergy_eq_tba P hβ hφ hF hsup hA hL).1,
    localTBAPseudoEnergy P β,
    ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (localTBAPseudoEnergy P β p),
    htba.1, htba.2.2.1, htba.2.1, rfl, ?_⟩
  rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae htba.2.2.2.1] with p hp
  exact (hp p.2).2

/-- Main infinite-volume local TBA theorem (`Theorem \ref{thsummaryTBA}` under
`\eqref{eq:boundCE}`), bundling `TakesLocalTBAForm`, existence and convergence to the local TBA
integral, bounded uniqueness for solutions satisfying $e^{-\varepsilon'} \varphi_{\mathrm{tot}} \le
c < 2\pi$, strict `< 2\pi` bound, and sharp repaired free-energy bounds
$-(F / (2\pi))(1 - A)^{-1} \le f \le -F / (2\pi) \le 0$. -/
theorem thsummaryTBA (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤)
    (hCE : (boltzmannSup β).toReal * totalScatteringShift P <
      Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1))
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
    let ε := localTBAPseudoEnergy P β
    let f := ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)
    TakesLocalTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
    Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)) ∧
    Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
    (∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ'))) ∧
      ε (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) : ℝ) : EReal)) ∧
    (∀ {ε' : ℝ × ℝ → EReal} {c : ℝ},
      (∀ᵐ x : ℝ, ∀ θ : ℝ,
        Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ'))) ∧
        ε' (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ')) : ℝ) : EReal)) →
      c < 2 * Real.pi → (∀ x θ : ℝ, (EReal.exp (-ε' (x, θ))).toReal * totalScatteringShift P ≤ c) →
      ∀ᵐ x : ℝ, ∀ θ : ℝ, ε' (x, θ) = ε (x, θ)) ∧
    (∀ x θ : ℝ, (EReal.exp (-ε (x, θ))).toReal * totalScatteringShift P < 2 * Real.pi) ∧
    -(boltzmannLIntegral β).toReal / (2 * Real.pi * (1 - tbaCoupling P β)) ≤ f ∧
    f ≤ -(boltzmannLIntegral β).toReal / (2 * Real.pi) ∧ f ≤ 0 := by
  have hA := (tbaCoupling_lt_one_of_boundCE P β hCE).2
  have htba := theoTBA2_local P hβ hφ hF hsup hA hS hR_lim hR
  refine ⟨takesLocalTBAForm_hamiltonian P hβ hφ hF hsup hA hS hR_lim hR,
    htba.1, htba.2.1, htba.2.2.2.1, ?_, fun x θ ↦ (htba.2.2.2.2.1 x θ).1,
    htba.2.2.2.2.2.1, htba.2.2.2.2.2.2.1, htba.2.2.2.2.2.2.2⟩
  intro ε' c hSol hc hBnd
  exact localTBAPseudoEnergy_unique_of_bound P hβ hφ hF hsup hA hS hR_lim hR hSol hc hBnd

/-- Section 5.3 infinite-volume local TBA theorem (`Theorem \ref{theoTBA2}` under
`\eqref{eq:boundD}`), yielding `TakesLocalTBAForm`, existence and convergence to the local TBA
integral, bounded uniqueness under $e^{-\varepsilon'} \varphi_{\mathrm{tot}} \le c < 2\pi$, and
strict bound $e^{-\varepsilon(x, \theta)} \varphi_{\mathrm{tot}} < 2\pi$. -/
theorem theoTBA2 (P : BethePotential) {β : ℝ × ℝ → EReal}
    (hβ : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β q)) (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral β < ⊤) (hsup : boltzmannSup β < ⊤)
    (hD : tbaCoupling P β < (Real.exp 1 / 2) * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1))
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-β (q.1 + u₀, q.2))).toReal - (EReal.exp (-β q)).toReal| ≤ R u₀) :
    let Z := tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β
    let ε := localTBAPseudoEnergy P β
    let f := ∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)
    TakesLocalTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
    Integrable (fun p : ℝ × ℝ ↦ (2 * Real.pi)⁻¹ * mbFreeEnergy (ε p)) ∧
    Tendsto (finiteVolFreeEnergy Z) atTop (𝓝 f) ∧
    (∀ᵐ x : ℝ, ∀ θ : ℝ,
      Integrable (fun θ' : ℝ ↦
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ'))) ∧
      ε (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
        (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε (x, θ')) : ℝ) : EReal)) ∧
    (∀ {ε' : ℝ × ℝ → EReal} {c : ℝ},
      (∀ᵐ x : ℝ, ∀ θ : ℝ,
        Integrable (fun θ' : ℝ ↦
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ'))) ∧
        ε' (x, θ) = β (x, θ) + ((∫ θ' : ℝ,
          (2 * Real.pi)⁻¹ * scatteringShift P (θ' - θ) * mbFreeEnergy (ε' (x, θ')) : ℝ) : EReal)) →
      c < 2 * Real.pi → (∀ x θ : ℝ, (EReal.exp (-ε' (x, θ))).toReal * totalScatteringShift P ≤ c) →
      ∀ᵐ x : ℝ, ∀ θ : ℝ, ε' (x, θ) = ε (x, θ)) ∧
    (∀ x θ : ℝ, (EReal.exp (-ε (x, θ))).toReal * totalScatteringShift P < 2 * Real.pi) := by
  have hA := tbaCoupling_lt_one_of_boundD hD
  have htba := theoTBA2_local P hβ hφ hF hsup hA hS hR_lim hR
  refine ⟨takesLocalTBAForm_hamiltonian P hβ hφ hF hsup hA hS hR_lim hR,
    htba.1, htba.2.1, htba.2.2.2.1, ?_, fun x θ ↦ (htba.2.2.2.2.1 x θ).1⟩
  intro ε' c hSol hc hBnd
  exact localTBAPseudoEnergy_unique_of_bound P hβ hφ hF hsup hA hS hR_lim hR hSol hc hBnd

/-- Exact equivalence between the polynomial-charge LDA grand-canonical partition function
`\eqref{eq:ggelda}` and `tracerLDAPartitionFunction` (`\eqref{eq:ggetracerlda}`) for
$\beta(x, \theta) = \sum_{a=0}^b \beta_a(x) \theta^a$. -/
theorem ldaPartitionFunction_eq_tracerLDAPartitionFunction_poly (P : BethePotential) (b : ℕ)
    (βa : Fin (b + 1) → ℝ → ℝ) (L : ℝ) :
    let B : ℝ → ∀ N : ℕ, V N × V N → EReal := fun L' N z ↦
      ((∑ a : Fin (b + 1), ∑ i : Fin N,
        βa a (z.1 i / L') * (asymptoticTheta P z i) ^ a.1 : ℝ) : EReal)
    let β : ℝ × ℝ → EReal := fun q ↦
      ((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal)
    ldaPartitionFunction B L =
      tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β L := by
  intro B β
  rw [ldaPartitionFunction_def, tracerLDAPartitionFunction_def]
  refine tsum_congr fun N ↦ ?_
  congr 1
  refine lintegral_congr fun z ↦ ?_
  have hsum : (∑ a : Fin (b + 1), ∑ i : Fin N,
      βa a (z.1 i / L) * (asymptoticTheta P z i) ^ a.1) =
      ∑ i : Fin N, ∑ a : Fin (b + 1), βa a (z.1 i / L) * (asymptoticTheta P z i) ^ a.1 :=
    Finset.sum_comm
  dsimp only [B, β]
  rw [hsum, ← EReal.coe_neg, EReal.exp_coe, ← Finset.sum_neg_distrib, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← EReal.coe_neg, EReal.exp_coe]

/-- Polynomial-charge LDA branch (`\eqref{eq:ggelda}`, `Definition \ref{defiTBAlocal}`, and
Section 2.4 `Remark`): under the hypotheses of `Theorem \ref{thsummaryTBA}` for
$\beta(x, \theta) = \sum_{a=0}^b \beta_a(x) \theta^a$, the system takes the local TBA form and
the finite-volume free energy of `ldaPartitionFunction` converges to the local TBA integral. -/
theorem takesLocalTBAForm_ldaPartitionFunction_poly (P : BethePotential) (b : ℕ)
    (βa : Fin (b + 1) → ℝ → ℝ)
    (hβ : Measurable fun q : ℝ × ℝ ↦
      EReal.exp (-((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal)))
    (hφ : Integrable (scatteringShift P))
    (hF : boltzmannLIntegral
      (fun q : ℝ × ℝ ↦ ((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal)) < ⊤)
    (hsup : boltzmannSup
      (fun q : ℝ × ℝ ↦ ((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal)) < ⊤)
    (hCE : (boltzmannSup
      (fun q : ℝ × ℝ ↦ ((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal))).toReal *
      totalScatteringShift P < Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1))
    {S : Set (ℝ × ℝ)} (hS : volume S = 0) {R : ℝ → ℝ} (hR_lim : Tendsto R (𝓝 0) (𝓝 0))
    (hR : ∀ q ∉ S, ∀ u₀ : ℝ,
      |(EReal.exp (-((∑ a : Fin (b + 1), βa a (q.1 + u₀) * q.2 ^ a.1 : ℝ) : EReal))).toReal -
        (EReal.exp (-((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal))).toReal| ≤
        R u₀) :
    let B : ℝ → ∀ N : ℕ, V N × V N → EReal := fun L N z ↦
      ((∑ a : Fin (b + 1), ∑ i : Fin N,
        βa a (z.1 i / L) * (asymptoticTheta P z i) ^ a.1 : ℝ) : EReal)
    let β : ℝ × ℝ → EReal := fun q ↦
      ((∑ a : Fin (b + 1), βa a q.1 * q.2 ^ a.1 : ℝ) : EReal)
    TakesLocalTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
      (fun N ↦ asymptoticTheta (N := N) P) β mbFreeEnergy
      (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
    Tendsto (finiteVolFreeEnergy (ldaPartitionFunction B)) atTop
      (𝓝 (∫ p : ℝ × ℝ, (2 * Real.pi)⁻¹ * mbFreeEnergy (localTBAPseudoEnergy P β p))) := by
  intro B β
  have htba := thsummaryTBA P (β := β) hβ hφ hF hsup hCE hS hR_lim hR
  refine ⟨htba.1, ?_⟩
  have hfe_eq : finiteVolFreeEnergy (ldaPartitionFunction B) =
      finiteVolFreeEnergy
        (tracerLDAPartitionFunction (fun N ↦ asymptoticTheta (N := N) P) β) :=
    funext fun L ↦ by
      simp only [finiteVolFreeEnergy_apply]
      exact congrArg (fun x : ℝ≥0∞ ↦ -L⁻¹ * Real.log x.toReal)
        (ldaPartitionFunction_eq_tracerLDAPartitionFunction_poly P b βa L)
  rw [hfe_eq]
  exact htba.2.2.1

/-! ### 4. Joint Non-Vacuity on Genuine Interacting Domain Systems -/

private lemma exp_one_lt_four : Real.exp 1 < 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 2
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    exact hpow
  have hlt : (1 / 4 : ℝ) < Real.exp (-1) := lt_of_le_of_ne h2 (by
    intro heq
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by linarith [Real.add_one_le_exp (-1 / 4 : ℝ)] : (3 / 4 : ℝ) ≤ Real.exp (-1 / 4)) 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith)
  rw [Real.exp_neg] at hlt
  have hinv := (inv_lt_inv₀ (inv_pos.2 (Real.exp_pos 1)) (by norm_num : (0 : ℝ) < 1 / 4)).2 hlt
  simpa using hinv

private lemma lipschitzWith_exp_neg_sq : LipschitzWith 1 (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
  refine lipschitzWith_of_nnNorm_deriv_le (differentiable_id.pow 2).neg.exp fun t ↦ ?_
  have hd : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_id t).pow 2).neg.exp).congr_deriv (by norm_num; ring)
  rw [hd.deriv, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos (-t ^ 2))]
  have hpoly : |-2 * t| ≤ Real.exp (t ^ 2) := by
    have h1 : |-2 * t| = 2 * |t| := by rw [abs_mul]; norm_num
    have h2 : 2 * |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
    have h3 : 1 + t ^ 2 ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    exact h1.symm ▸ h2.trans h3
  calc |-2 * t| * Real.exp (-t ^ 2)
    _ ≤ Real.exp (t ^ 2) * Real.exp (-t ^ 2) := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Joint non-vacuity of all main theorem hypotheses on genuine non-degenerate interacting Bethe
systems:
1. A Lorentzian potential $\varphi_{\mathrm{lor}}(\theta) = \frac{1}{100}(1 + \theta^2)^{-1} > 0$
   with Gaussian chemical potentials $\beta_{\mathrm{loc}}(x, \theta) = x^2 + \theta^2$ and
   $\beta_{\mathrm{poly}}(\theta) = \theta^2$ satisfies all hypotheses of `dynamics_summary`,
   `thsummaryttbar`, `theoTBA_hamiltonian`, `thsummaryTBA`, `theoTBA2`,
   `takesTracerTBAForm_hamiltonian`, and `takesTBAForm_hamiltonian`.
2. A constant-shift potential $\varphi \equiv 1 > 0$ (whose $x$-derivative factors as
   $h(x) \theta$) satisfies all hypotheses of `thsummaryttbar` and
   `isTTBarDeformation_of_polynomial_deformationW`. -/
theorem bethe_joint_domain_nonvacuity :
    (∃ (P : BethePotential) (β_loc : ℝ × ℝ → EReal) (β_poly : Fin 3 → ℝ)
        (R : ℝ → ℝ) (S : Set (ℝ × ℝ)),
      (∀ θ : ℝ, 0 < scatteringShift P θ) ∧
      Integrable (scatteringShift P) ∧
      totalScatteringShift P = Real.pi / 100 ∧
      Measurable (fun q : ℝ × ℝ ↦ EReal.exp (-β_loc q)) ∧
      boltzmannLIntegral β_loc = ENNReal.ofReal Real.pi ∧
      boltzmannSup β_loc = 1 ∧
      tbaCoupling P β_loc < 1 ∧
      (boltzmannSup β_loc).toReal * totalScatteringShift P <
        Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) ∧
      volume S = 0 ∧ Tendsto R (𝓝 0) (𝓝 0) ∧
      (∀ q ∉ S, ∀ u₀ : ℝ,
        |(EReal.exp (-β_loc (q.1 + u₀, q.2))).toReal - (EReal.exp (-β_loc q)).toReal| ≤ R u₀) ∧
      IsFiniteRangeLiouvilleIntegrable (fun N ↦ hamiltonian (N := N) P) ∧
      IsGenTTBarDeformation (fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2)
        (fun N ↦ hamiltonian (N := N) P) ∧
      TakesFiniteVolumeTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
        (fun N ↦ asymptoticTheta (N := N) P) β_loc mbFreeEnergy
        (fun q ↦ scatteringShift P (q.1 - q.2)) (betheTBAKernel P) 1 ∧
      TakesLocalTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
        (fun N ↦ asymptoticTheta (N := N) P) β_loc mbFreeEnergy
        (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
      TakesTracerTBAForm P.ε (fun N ↦ hamiltonian (N := N) P)
        (fun N ↦ asymptoticTheta (N := N) P)
        (fun θ ↦ ((∑ a : Fin 3, β_poly a * θ ^ a.1 : ℝ) : EReal)) mbFreeEnergy
        (fun q ↦ scatteringShift P (q.1 - q.2)) ∧
      TakesTBAForm (fun N ↦ hamiltonian (N := N) P) (betheCharge P) 2 β_poly mbFreeEnergy
        (fun q ↦ scatteringShift P (q.1 - q.2))) ∧
    (∃ (P_poly : BethePotential) (h : ℝ → ℝ) (wc : ℕ → ℝ),
      (∀ θ : ℝ, scatteringShift P_poly θ = 1) ∧
      ContDiff ℝ 1 h ∧
      (∀ q : ℝ × ℝ, deformationW P_poly q = h q.1 * ∑ c ∈ Finset.range 2, wc c * q.2 ^ c) ∧
      IsGenTTBarDeformation (fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2)
        (fun N ↦ hamiltonian (N := N) P_poly) ∧
      IsTTBarDeformation (fun N z ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (z.2 i) ^ 2)
        (fun N ↦ hamiltonian (N := N) P_poly)) := by
  refine ⟨?_, ?_⟩
  · let φ : ℝ → ℝ := fun θ ↦ (1 / 100 : ℝ) * (1 + θ ^ 2)⁻¹
    have hφ_cd : ContDiff ℝ 1 φ := contDiff_const.mul
      ((contDiff_const.add (contDiff_id.pow 2)).inv fun θ : ℝ ↦ by dsimp; positivity)
    have hφ_pos : ∀ θ : ℝ, 0 < φ θ := fun θ ↦ by dsimp only [φ]; positivity
    let P := BethePotential.ofScatteringShift φ hφ_cd (fun θ ↦ (hφ_pos θ).le)
      (fun θ ↦ by simp [φ]) 1 zero_lt_one
    have hPφ : scatteringShift P = φ :=
      BethePotential.scatteringShift_ofScatteringShift φ hφ_cd (fun θ ↦ (hφ_pos θ).le)
        (fun θ ↦ by simp [φ]) 1 zero_lt_one
    have hφ_int : Integrable (scatteringShift P) :=
      hPφ ▸ integrable_inv_one_add_sq.const_mul (1 / 100 : ℝ)
    have htot : totalScatteringShift P = Real.pi / 100 := by
      rw [totalScatteringShift_apply, hPφ]
      dsimp only [φ]
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
      ring
    let β_loc : ℝ × ℝ → EReal := fun q ↦ ((q.1 ^ 2 + q.2 ^ 2 : ℝ) : EReal)
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2)
    have hg_int : Integrable g := by simpa [g] using integrable_exp_neg_mul_sq (b := 1) zero_lt_one
    have hg_eq : (∫ t : ℝ, g t) = √Real.pi := by
      simpa [g] using integral_gaussian (1 : ℝ)
    have hlg : (∫⁻ t : ℝ, ENNReal.ofReal (g t)) = ENNReal.ofReal (√Real.pi) := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int
        (Eventually.of_forall fun t ↦ (Real.exp_pos _).le), hg_eq]
    have hexp_loc : ∀ q : ℝ × ℝ, EReal.exp (-β_loc q) =
        ENNReal.ofReal (g q.1) * ENNReal.ofReal (g q.2) := fun q ↦ by
      dsimp only [β_loc, g]
      rw [← EReal.coe_neg, EReal.exp_coe, neg_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    have hm_g : Measurable fun t : ℝ ↦ ENNReal.ofReal (g t) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (continuous_id.pow 2).neg).measurable
    have hm_loc : Measurable fun q : ℝ × ℝ ↦ EReal.exp (-β_loc q) := by
      rw [funext hexp_loc]
      exact (hm_g.comp measurable_fst).mul (hm_g.comp measurable_snd)
    have hF_loc : boltzmannLIntegral β_loc = ENNReal.ofReal Real.pi := by
      rw [boltzmannLIntegral_apply, funext hexp_loc, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        MeasureTheory.lintegral_prod_mul hm_g.aemeasurable hm_g.aemeasurable, hlg,
        ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt Real.pi_pos.le]
    have hsup_loc : boltzmannSup β_loc = 1 := by
      rw [boltzmannSup_apply]
      refine le_antisymm (iSup_le fun q ↦ ?_) ?_
      · rw [hexp_loc q, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by
          rw [← Real.exp_add]
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.1, sq_nonneg q.2]))
      · have h0 := le_iSup (fun q : ℝ × ℝ ↦ EReal.exp (-β_loc q)) (0, 0)
        simpa [hexp_loc (0, 0), g] using h0
    have hCE : (boltzmannSup β_loc).toReal * totalScatteringShift P <
        Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) := by
      rw [hsup_loc, ENNReal.toReal_one, one_mul, htot]
      have h14 : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
          linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
        have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h1 2
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow
        exact hpow
      have hsq2 : (6 / 5 : ℝ) ≤ Real.sqrt (1 + 4 * Real.exp (-1)) :=
        Real.le_sqrt_of_sq_le (by linarith)
      calc Real.pi / 100 = Real.pi * (1 / 100) := by ring
        _ < Real.pi * (Real.sqrt (1 + 4 * Real.exp (-1)) - 1) :=
            mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
    have hA_loc := (tbaCoupling_lt_one_of_boundCE P β_loc hCE).2
    have hR : ∀ q ∉ (∅ : Set (ℝ × ℝ)), ∀ u₀ : ℝ,
        |(EReal.exp (-β_loc (q.1 + u₀, q.2))).toReal - (EReal.exp (-β_loc q)).toReal| ≤ |u₀| := by
      intro q _ u₀
      rw [hexp_loc (q.1 + u₀, q.2), hexp_loc q, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
        ← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlip : |g (q.1 + u₀) - g q.1| ≤ |u₀| := by
        simpa [Real.dist_eq, add_sub_cancel_left] using
          lipschitzWith_exp_neg_sq.dist_le_mul (q.1 + u₀) q.1
      have hle1 : g q.2 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg q.2])
      exact (mul_le_mul hlip hle1 (Real.exp_pos _).le (abs_nonneg _)).trans_eq (mul_one _)
    let β_poly : Fin 3 → ℝ := ![0, 0, 1]
    let β₁ : ℝ → EReal := fun θ ↦ ((∑ a : Fin 3, β_poly a * θ ^ a.1 : ℝ) : EReal)
    have hpoly_eq : ∀ θ : ℝ, (∑ a : Fin 3, β_poly a * θ ^ a.1) = θ ^ 2 := fun θ ↦ by
      simp [β_poly, Fin.sum_univ_three]
    have hβ_int : (∫⁻ θ : ℝ, EReal.exp (-β₁ θ)) < ⊤ := by
      simp_rw [β₁, hpoly_eq, ← EReal.coe_neg, EReal.exp_coe]
      change (∫⁻ t : ℝ, ENNReal.ofReal (g t)) < ⊤
      rw [hlg]
      exact ENNReal.ofReal_lt_top
    have hβ_sup_eq : (⨆ θ : ℝ, EReal.exp (-β₁ θ)) = 1 := by
      refine le_antisymm (iSup_le fun θ ↦ ?_) ?_
      · simp only [β₁, hpoly_eq, ← EReal.coe_neg, EReal.exp_coe]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg θ]))
      · have h0 := le_iSup (fun θ : ℝ ↦ EReal.exp (-β₁ θ)) (0 : ℝ)
        simpa [β₁, hpoly_eq] using h0
    have hβ_sup : (⨆ θ : ℝ, EReal.exp (-β₁ θ)) < ⊤ := hβ_sup_eq ▸ ENNReal.one_lt_top
    have hA_poly : Real.exp 1 * (⨆ θ : ℝ, EReal.exp (-β₁ θ)).toReal *
        totalScatteringShift P / (2 * Real.pi) < 1 := by
      rw [hβ_sup_eq, ENNReal.toReal_one, mul_one, htot]
      have h1 : Real.exp 1 * (Real.pi / 100) / (2 * Real.pi) = Real.exp 1 / 200 := by
        field_simp [Real.pi_pos.ne']; ring
      rw [h1]
      linarith [exp_one_lt_four]
    have htr := takesTracerTBAForm_hamiltonian P hφ_int (by
      have heq : (fun θ : ℝ ↦ EReal.exp (-β₁ θ)) = fun t ↦ ENNReal.ofReal (g t) :=
        funext fun t ↦ by simp only [β₁, hpoly_eq, ← EReal.coe_neg, EReal.exp_coe, g]
      rw [heq]; exact hm_g) hβ_int hβ_sup hA_poly
    exact ⟨P, β_loc, β_poly, abs, ∅, fun θ ↦ hPφ ▸ hφ_pos θ, hφ_int, htot, hm_loc,
      hF_loc, hsup_loc, hA_loc, hCE, measure_empty, by simpa using continuous_abs.tendsto (0 : ℝ),
      hR, (dynamics_summary P).2.2.1, (thsummaryttbar P).2.2,
      takesFiniteVolumeTBAForm_hamiltonian P hm_loc hφ_int (hF_loc ▸ ENNReal.ofReal_lt_top)
        (hsup_loc ▸ ENNReal.one_lt_top) hA_loc zero_lt_one,
      takesLocalTBAForm_hamiltonian P hm_loc hφ_int (hF_loc ▸ ENNReal.ofReal_lt_top)
        (hsup_loc ▸ ENNReal.one_lt_top) hA_loc measure_empty
        (by simpa using continuous_abs.tendsto (0 : ℝ)) hR,
      htr, takesTBAForm_hamiltonian P hφ_int 2 β_poly hβ_int hβ_sup hA_poly⟩
  · let P_poly := BethePotential.ofScatteringShift (fun _ ↦ (1 : ℝ)) contDiff_const
      (fun _ ↦ zero_le_one) (fun _ ↦ rfl) 1 zero_lt_one
    have hPφ : ∀ θ : ℝ, scatteringShift P_poly θ = 1 := fun θ ↦
      congrFun (BethePotential.scatteringShift_ofScatteringShift (fun _ ↦ (1 : ℝ)) contDiff_const
        (fun _ ↦ zero_le_one) (fun _ ↦ rfl) 1 zero_lt_one) θ
    let h : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * partialX P_poly x 1
    let wc : ℕ → ℝ := fun c ↦ if c = 1 then 1 else 0
    have hψ_scale : ∀ x θ : ℝ, P_poly.ψ (x, θ) = θ * P_poly.ψ (x, 1) := fun x θ ↦ by
      rw [BethePotential.ofScatteringShift_apply_eq_piecewise _ _ _ _ zero_lt_one x θ,
        BethePotential.ofScatteringShift_apply_eq_piecewise _ _ _ _ zero_lt_one x 1]
      simp [intervalIntegral.integral_const, smul_eq_mul]
    have hw_eq : ∀ q : ℝ × ℝ,
        deformationW P_poly q = h q.1 * ∑ c ∈ Finset.range 2, wc c * q.2 ^ c := fun q ↦ by
      have hderiv : partialX P_poly q.1 q.2 = q.2 * partialX P_poly q.1 1 := by
        rw [partialX_def, show (fun x' ↦ P_poly.ψ (x', q.2)) = fun x' ↦ q.2 * P_poly.ψ (x', 1) from
          funext fun x' ↦ hψ_scale x' q.2,
          ((hasDerivAt_partialX_left P_poly q.1 1).const_mul q.2).deriv]
      rw [deformationW_def, hderiv]
      dsimp only [h, wc]
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      norm_num; ring
    have hh_cd : ContDiff ℝ 1 h := contDiff_const.mul (contDiff_partialX_left P_poly 1)
    exact ⟨P_poly, h, wc, hPφ, hh_cd, hw_eq, (thsummaryttbar P_poly).2.2,
      isTTBarDeformation_of_polynomial_deformationW P_poly 1 hh_cd wc hw_eq⟩

end Papers.arxiv_2312_14855
