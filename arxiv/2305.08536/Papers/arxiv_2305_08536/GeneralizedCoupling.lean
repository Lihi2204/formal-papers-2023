module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tong Guanchun and Michael Muehlebach, "A Dynamical Systems Perspective on Discrete Optimization",
arXiv:2305.08536 (v1), https://arxiv.org/abs/2305.08536v1. Original paper copyright (c) 2023
Tong Guanchun and Michael Muehlebach, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2305_08536.PenalizedApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Generalized Coupling Energy, Approximation Ratio, and Differentiability at $\pi$

Formalization of penalty-free oscillator coupling energies, generalized coupling classes, guarded
random-rounding approximation ratios, concrete cosine, third-harmonic, and quadratic couplings, and
non-differentiability at $\pi$ for optimal couplings from Section 4 of Tong Guanchun and Michael
Muehlebach, *A Dynamical Systems Perspective on Discrete Optimization* (`arXiv:2305.08536v1`).

Given a finite simple graph $G = (V, E)$ with real adjacency matrix $A \in \{0, 1\}^{V \times V}$
and an interaction profile $g : \mathbb{S}^1 \to \mathbb{R}$ on `Real.Angle`, the generalized
coupling energy
$$L(\theta; A, g) = \frac{1}{2} \sum_{i \in V} \sum_{j \in V} A_{ij}\, g(\theta_i - \theta_j)$$
eliminates the explicit sub-harmonic penalty term while retaining rotational shift invariance
$L(\theta + c\mathbf{1}; A, g) = L(\theta; A, g)$. For any continuous even coupling $g$
(`Papers.arxiv_2305_08536.IsContinuousCoupling`), the guarded approximation ratio
$$\mathrm{couplingApproxRatio}(g) = \inf_{\substack{x \in [0, \pi] \\ g(x) \ne 1}}
  \frac{2}{\pi} \frac{x}{1 - g(x)}$$
satisfies $\mathrm{couplingApproxRatio}(g) \in [0, 1]$, attaining $\alpha \in (0.878, 0.879)$ for
$g_1(\theta) = \cos\theta$, at least $\alpha / 3 > 0$ for $g_3(\theta) = \cos(3\theta)$, and $1$
for $g_2(\theta) = 1 - 2\|\theta\|^2 / \pi^2$. No even coupling with optimal ratio $1$ is
differentiable at $\pi$, so the literal differentiable optimal class
`Papers.arxiv_2305_08536.IsOptimalDifferentiableCoupling` is empty while the continuous optimal
class `Papers.arxiv_2305_08536.IsOptimalContinuousCoupling` contains $g_2$. Global-minimizer
characterizations and circle-orbit uniqueness for optimal continuous couplings are formalized in
`Papers.arxiv_2305_08536.OptimalCoupling`.

## Main declarations

- **Generalized coupling energy and symmetry properties**:
  `Papers.arxiv_2305_08536.generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_def`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_bot`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_fin_eq`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_add_const`,
  `Papers.arxiv_2305_08536.continuous_generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.exists_isMinOn_generalizedCouplingObj`,
  `Papers.arxiv_2305_08536.g_two_pi_sub_of_even`,
  `Papers.arxiv_2305_08536.g_pi_sub_eq_g_pi_add_of_even`,
  `Papers.arxiv_2305_08536.g_eq_g_norm`.
- **Coupling classes and guarded approximation ratio**:
  `Papers.arxiv_2305_08536.IsContinuousCoupling`,
  `Papers.arxiv_2305_08536.isContinuousCoupling_def`,
  `Papers.arxiv_2305_08536.isContinuousCoupling_iff`,
  `Papers.arxiv_2305_08536.IsGeneralizedCoupling`,
  `Papers.arxiv_2305_08536.isGeneralizedCoupling_def`,
  `Papers.arxiv_2305_08536.isGeneralizedCoupling_iff`,
  `Papers.arxiv_2305_08536.couplingApproxRatio`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_def`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_of_nonempty`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_of_not_nonempty`,
  `Papers.arxiv_2305_08536.IsContinuousCoupling.couplingApproxRatio_nonneg`,
  `Papers.arxiv_2305_08536.IsContinuousCoupling.couplingApproxRatio_le_one`,
  `Papers.arxiv_2305_08536.IsContinuousCoupling.couplingApproxRatio_mul_one_sub_div_two_le`,
  `Papers.arxiv_2305_08536.IsContinuousCoupling.couplingApproxRatio_eq_one_iff`,
  `Papers.arxiv_2305_08536.IsOptimalDifferentiableCoupling`,
  `Papers.arxiv_2305_08536.isOptimalDifferentiableCoupling_def`,
  `Papers.arxiv_2305_08536.isOptimalDifferentiableCoupling_iff`,
  `Papers.arxiv_2305_08536.IsOptimalContinuousCoupling`,
  `Papers.arxiv_2305_08536.isOptimalContinuousCoupling_def`,
  `Papers.arxiv_2305_08536.isOptimalContinuousCoupling_iff`,
  `Papers.arxiv_2305_08536.IsOptimalContinuousCoupling.one_sub_div_two_le_norm_div_pi`.
- **Concrete cosine, third-harmonic, and quadratic couplings**:
  `Papers.arxiv_2305_08536.cosineCoupling`,
  `Papers.arxiv_2305_08536.cosineCoupling_def`,
  `Papers.arxiv_2305_08536.cosineCoupling_apply`,
  `Papers.arxiv_2305_08536.isContinuousCoupling_cosineCoupling`,
  `Papers.arxiv_2305_08536.isGeneralizedCoupling_cosineCoupling`,
  `Papers.arxiv_2305_08536.generalizedCouplingObj_cosineCoupling_eq`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_cosineCoupling`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_cosineCoupling_bounds`,
  `Papers.arxiv_2305_08536.not_isOptimalContinuousCoupling_cosineCoupling`,
  `Papers.arxiv_2305_08536.cosThreeCoupling`,
  `Papers.arxiv_2305_08536.cosThreeCoupling_def`,
  `Papers.arxiv_2305_08536.cosThreeCoupling_apply`,
  `Papers.arxiv_2305_08536.cosThreeCoupling_two_pi_div_three`,
  `Papers.arxiv_2305_08536.isContinuousCoupling_cosThreeCoupling`,
  `Papers.arxiv_2305_08536.isGeneralizedCoupling_cosThreeCoupling`,
  `goemansWilliamsonRatio_div_three_le_couplingApproxRatio_cosThreeCoupling`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_cosThreeCoupling_pos`,
  `Papers.arxiv_2305_08536.quadraticCoupling`,
  `Papers.arxiv_2305_08536.quadraticCoupling_def`,
  `Papers.arxiv_2305_08536.quadraticCoupling_apply`,
  `Papers.arxiv_2305_08536.quadraticCoupling_coe_of_mem_Icc_zero_pi`,
  `Papers.arxiv_2305_08536.quadraticCoupling_coe_of_mem_Icc_pi_two_pi`,
  `Papers.arxiv_2305_08536.isContinuousCoupling_quadraticCoupling`,
  `Papers.arxiv_2305_08536.couplingApproxRatio_quadraticCoupling`,
  `Papers.arxiv_2305_08536.isOptimalContinuousCoupling_quadraticCoupling`,
  `Papers.arxiv_2305_08536.differentiableAt_quadraticCoupling_of_ne_pi`.
- **Differentiability-at-$\pi$ disproofs**:
  `Papers.arxiv_2305_08536.IsOptimalContinuousCoupling.not_differentiableAt_pi`,
  `Papers.arxiv_2305_08536.not_isOptimalDifferentiableCoupling`,
  `Papers.arxiv_2305_08536.not_differentiableAt_quadraticCoupling_pi`,
  `Papers.arxiv_2305_08536.not_isGeneralizedCoupling_quadraticCoupling`.

## Source correspondence

Corresponds to `l4dc2023-dsco.tex` (`arXiv:2305.08536v1`):
- Section 4, Eq. (12) (`\label{eq:energy-g}`, lines 466–469) and class
  $\mathcal{G}$ (line 470): `generalizedCouplingObj`, `generalizedCouplingObj_fin_eq`,
  `generalizedCouplingObj_add_const`, `continuous_generalizedCouplingObj`,
  `exists_isMinOn_generalizedCouplingObj`, `IsContinuousCoupling`, `IsGeneralizedCoupling`,
  `g_two_pi_sub_of_even`, `g_pi_sub_eq_g_pi_add_of_even`, `g_eq_g_norm`.
- Section 4, Figure 3 (`\label{fig: energy coupling and lowerbound ratio}`, lines 550–576),
  third-harmonic sanity benchmark $g_3(\theta) = \cos(3\theta)$, and numerical comparison of
  $g_1(x) = \cos x$ vs. $g_2(x) = 1 - 2x^2/\pi^2$ (line 866):
  `cosineCoupling`, `isGeneralizedCoupling_cosineCoupling`,
  `generalizedCouplingObj_cosineCoupling_eq`, `couplingApproxRatio_cosineCoupling`,
  `couplingApproxRatio_cosineCoupling_bounds`, `not_isOptimalContinuousCoupling_cosineCoupling`,
  `cosThreeCoupling`, `cosThreeCoupling_two_pi_div_three`,
  `isGeneralizedCoupling_cosThreeCoupling`,
  `goemansWilliamsonRatio_div_three_le_couplingApproxRatio_cosThreeCoupling`,
  `couplingApproxRatio_cosThreeCoupling_pos`, `quadraticCoupling`,
  `quadraticCoupling_coe_of_mem_Icc_zero_pi`, `quadraticCoupling_coe_of_mem_Icc_pi_two_pi`,
  `isContinuousCoupling_quadraticCoupling`, `couplingApproxRatio_quadraticCoupling`,
  `isOptimalContinuousCoupling_quadraticCoupling`,
  `differentiableAt_quadraticCoupling_of_ne_pi`, `not_differentiableAt_quadraticCoupling_pi`,
  `not_isGeneralizedCoupling_quadraticCoupling`.
- Section 4, Theorem 6 (`\label{thm:optimal coupling}`, lines 582–623), Eq. (13)
  (lines 606–611): `couplingApproxRatio`, `IsContinuousCoupling.couplingApproxRatio_eq_one_iff`,
  `IsContinuousCoupling.couplingApproxRatio_mul_one_sub_div_two_le`,
  `IsOptimalDifferentiableCoupling`, `IsOptimalContinuousCoupling`,
  `IsOptimalContinuousCoupling.not_differentiableAt_pi`, `not_isOptimalDifferentiableCoupling`.

## Formalization Notes

1. **Differentiability at $\pi$ vs. optimal approximation ratio in $\mathcal{G}^*$ (lines 470,
   586, 866)**: Line 470 defines $\mathcal{G}$ to require differentiability on $\mathbb{S}^1$ with
   minimum value $-1$ at $\pi$, and Theorem 6 (line 586) defines
   $\mathcal{G}^* = \{g \in \mathcal{G} \mid \min_{x \in [0, \pi]} \frac{2}{\pi}\frac{x}{1-g(x)}
   = 1\}$. Any coupling with optimal ratio $1$ and evenness around $\pi$ cannot be differentiable
   at $\pi$ (`Papers.arxiv_2305_08536.IsOptimalContinuousCoupling.not_differentiableAt_pi`),
   because evenness forces vanishing derivative at $\pi$ whereas $(1 - g(x)) / 2 \le x / \pi$
   forces one-sided difference quotients at $\pi$ to have magnitude at least $2 / \pi > 0$.
   Consequently, the literal differentiable class
   `Papers.arxiv_2305_08536.IsOptimalDifferentiableCoupling` is empty
   (`Papers.arxiv_2305_08536.not_isOptimalDifferentiableCoupling`), and the paper's own
   quadratic coupling $g_2(x) = 1 - 2x^2/\pi^2$ (`Papers.arxiv_2305_08536.quadraticCoupling`) has
   a non-differentiable corner at $\pi$
   (`Papers.arxiv_2305_08536.not_differentiableAt_quadraticCoupling_pi`, consistent with
   line 866 where a Fourier truncation is introduced for gradient-flow integration). Relaxing
   $\mathcal{G}$ to continuous even couplings
   (`Papers.arxiv_2305_08536.IsOptimalContinuousCoupling`) includes $g_2$ while preserving the
   entire proof of Theorem 6.
-/

public section

namespace Papers.arxiv_2305_08536

/-! ### 1. Generalized Coupling Energy and Coupling Function Classes -/

noncomputable section

private lemma sum_eq_two_mul_sum_Ioi_of_symm_diag_zero' {n : ℕ} (F : Fin n → Fin n → ℝ)
    (hF : ∀ i j : Fin n, F j i = F i j) (hdiag : ∀ i : Fin n, F i i = 0) :
    (∑ i : Fin n, ∑ j : Fin n, F i j) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
  have herase : ∀ i : Fin n, ∑ j : Fin n, F i j = ∑ j ∈ Finset.univ.erase i, F i j := fun i ↦ by
    rw [← Finset.add_sum_erase Finset.univ (F i) (Finset.mem_univ i), hdiag i, zero_add]
  simp_rw [herase]
  have hsplit : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hpart : (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j) =
      (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) + ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hsplit i, Finset.sum_union (hdisj i)]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.Iio i, F i j) =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j := by
    have h1 : ∀ i : Fin n, ∑ j ∈ Finset.Iio i, F i j = ∑ j : Fin n, if j < i then F i j else 0 :=
      fun i ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h2 : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, F i j = ∑ j : Fin n, if i < j then F i j else 0 :=
      fun i ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
    simp_rw [h1, h2]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hF i j]
  rw [hpart, hswap, two_mul]

/-- Generalized oscillator coupling energy on a finite simple graph `G` with interaction profile
`g : Real.Angle → ℝ` and phase configuration `θ : V → Real.Angle`:
$$L(\theta; A, g) = \frac{1}{2} \sum_{i \in V} \sum_{j \in V} A_{ij}\, g(\theta_i - \theta_j).$$ -/
def generalizedCouplingObj {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (g : Real.Angle → ℝ) (θ : V → Real.Angle) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * g (θ i - θ j)

/-- Definitional unfolding of `generalizedCouplingObj`. -/
theorem generalizedCouplingObj_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Real.Angle → ℝ) (θ : V → Real.Angle) :
    generalizedCouplingObj G g θ =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * g (θ i - θ j) := by
  rw [generalizedCouplingObj]

@[simp]
theorem generalizedCouplingObj_bot {V : Type*} [Fintype V] (g : Real.Angle → ℝ)
    (θ : V → Real.Angle) :
    generalizedCouplingObj (⊥ : SimpleGraph V) g θ = 0 := by
  simp [generalizedCouplingObj_def]

/-- On `Fin n` with an even coupling profile `g (-φ) = g φ`, `generalizedCouplingObj G g θ` equals
the strictly upper-triangular sum $\sum_{i < j} A_{ij}\, g(\theta_i - \theta_j)$. -/
theorem generalizedCouplingObj_fin_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {g : Real.Angle → ℝ} (hg_even : ∀ φ : Real.Angle, g (-φ) = g φ)
    (θ : Fin n → Real.Angle) :
    generalizedCouplingObj G g θ =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, G.adjMatrix ℝ i j * g (θ i - θ j) := by
  rw [generalizedCouplingObj_def, sum_eq_two_mul_sum_Ioi_of_symm_diag_zero'
    (fun i j ↦ G.adjMatrix ℝ i j * g (θ i - θ j))
    (fun i j ↦ by
      rw [(G.isSymm_adjMatrix (α := ℝ)).apply i j, ← neg_sub (θ i) (θ j), hg_even])
    (fun i ↦ by simp)]
  ring

/-- Global circle-shift invariance of `generalizedCouplingObj`: adding a uniform angle `c` to every
oscillator phase leaves the energy unchanged. -/
@[simp]
theorem generalizedCouplingObj_add_const {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (g : Real.Angle → ℝ) (θ : V → Real.Angle) (c : Real.Angle) :
    generalizedCouplingObj G g (fun i ↦ θ i + c) = generalizedCouplingObj G g θ := by
  rw [generalizedCouplingObj_def, generalizedCouplingObj_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [add_sub_add_right_eq_sub]

/-- Continuity of `generalizedCouplingObj G g` on the compact torus `V → Real.Angle` whenever the
coupling profile `g` is continuous. -/
@[continuity, fun_prop]
theorem continuous_generalizedCouplingObj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {g : Real.Angle → ℝ} (hg : Continuous g) :
    Continuous (generalizedCouplingObj G g) := by
  rw [funext (generalizedCouplingObj_def G g)]
  fun_prop

/-- Existence of a global minimizer of `generalizedCouplingObj G g` on the compact phase torus
`V → Real.Angle` for any continuous coupling profile `g`. -/
theorem exists_isMinOn_generalizedCouplingObj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {g : Real.Angle → ℝ} (hg : Continuous g) :
    ∃ θ_min : V → Real.Angle, IsMinOn (generalizedCouplingObj G g) Set.univ θ_min := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have : CompactSpace Real.Angle := AddCircle.compactSpace (2 * Real.pi)
  obtain ⟨θ_min, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    (continuous_generalizedCouplingObj G hg).continuousOn
  exact ⟨θ_min, hmin⟩

/-- Any even function `g` on `Real.Angle` satisfies $g(2\pi - x) = g(x)$ for all $x \in \mathbb{R}$.
-/
theorem g_two_pi_sub_of_even {g : Real.Angle → ℝ} (hg : ∀ θ : Real.Angle, g (-θ) = g θ)
    (x : ℝ) :
    g ((2 * Real.pi - x : ℝ) : Real.Angle) = g (x : Real.Angle) := by
  rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, hg]

/-- Any even function `g` on `Real.Angle` is symmetric with respect to $\pi$, satisfying
$g(\pi - x) = g(\pi + x)$ for all $x \in \mathbb{R}$. -/
theorem g_pi_sub_eq_g_pi_add_of_even {g : Real.Angle → ℝ} (hg : ∀ θ : Real.Angle, g (-θ) = g θ)
    (x : ℝ) :
    g ((Real.pi - x : ℝ) : Real.Angle) = g ((Real.pi + x : ℝ) : Real.Angle) := by
  rw [← hg ((Real.pi + x : ℝ) : Real.Angle)]
  congr 1
  rw [Real.Angle.coe_sub, Real.Angle.coe_add, neg_add_rev, Real.Angle.neg_coe_pi, sub_eq_add_neg,
    add_comm]

/-- Any even function `g` on `Real.Angle` depends only on the circle geodesic norm `‖θ‖`:
$g(\theta) = g(\|\theta\|)$. -/
theorem g_eq_g_norm {g : Real.Angle → ℝ} (hg : ∀ θ : Real.Angle, g (-θ) = g θ)
    (θ : Real.Angle) :
    g θ = g (‖θ‖ : Real.Angle) := by
  rw [norm_angle_eq_abs_toReal]
  rcases le_total 0 θ.toReal with h0 | h0
  · rw [abs_of_nonneg h0, θ.coe_toReal]
  · rw [abs_of_nonpos h0, Real.Angle.coe_neg, θ.coe_toReal, hg]

/-- Continuous even coupling predicate on `Real.Angle`: `g` is continuous, takes values in
`[-1, 1]`, attains its maximum `1` at `0` and its minimum `-1` at `π`, and satisfies
`g (-θ) = g θ`. -/
def IsContinuousCoupling (g : Real.Angle → ℝ) : Prop :=
  Continuous g ∧ (∀ θ : Real.Angle, g θ ∈ Set.Icc (-1) 1) ∧
    g 0 = 1 ∧ g (Real.pi : Real.Angle) = -1 ∧ ∀ θ : Real.Angle, g (-θ) = g θ

/-- Definitional unfolding of `IsContinuousCoupling`. -/
theorem isContinuousCoupling_def (g : Real.Angle → ℝ) :
    IsContinuousCoupling g =
      (Continuous g ∧ (∀ θ : Real.Angle, g θ ∈ Set.Icc (-1) 1) ∧
        g 0 = 1 ∧ g (Real.pi : Real.Angle) = -1 ∧ ∀ θ : Real.Angle, g (-θ) = g θ) := by
  rw [IsContinuousCoupling]

@[simp, grind =]
theorem isContinuousCoupling_iff {g : Real.Angle → ℝ} :
    IsContinuousCoupling g ↔
      Continuous g ∧ (∀ θ : Real.Angle, g θ ∈ Set.Icc (-1) 1) ∧
        g 0 = 1 ∧ g (Real.pi : Real.Angle) = -1 ∧ ∀ θ : Real.Angle, g (-θ) = g θ := by
  rw [isContinuousCoupling_def]

/-- Continuity of a coupling satisfying `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.continuous {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    Continuous g :=
  hg.1

/-- Range bound `g θ ∈ [-1, 1]` for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.mem_Icc {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g)
    (θ : Real.Angle) :
    g θ ∈ Set.Icc (-1) 1 :=
  hg.2.1 θ

/-- Pointwise lower bound `-1 ≤ g θ` for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.neg_one_le {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g)
    (θ : Real.Angle) :
    -1 ≤ g θ :=
  (hg.mem_Icc θ).1

/-- Pointwise upper bound `g θ ≤ 1` for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.le_one {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g)
    (θ : Real.Angle) :
    g θ ≤ 1 :=
  (hg.mem_Icc θ).2

/-- Value `g 0 = 1` at zero phase difference for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.map_zero {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    g 0 = 1 :=
  hg.2.2.1

/-- Value `g π = -1` at antipodal phase difference for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.map_pi {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    g (Real.pi : Real.Angle) = -1 :=
  hg.2.2.2.1

/-- Evenness `g (-θ) = g θ` for `IsContinuousCoupling`. -/
theorem IsContinuousCoupling.map_neg {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g)
    (θ : Real.Angle) :
    g (-θ) = g θ :=
  hg.2.2.2.2 θ

/-- Differentiable coupling class $\mathcal{G}$: `g : Real.Angle → ℝ` lifts to a differentiable
$2\pi$-periodic function on $\mathbb{R}$ and satisfies `IsContinuousCoupling g`. -/
def IsGeneralizedCoupling (g : Real.Angle → ℝ) : Prop :=
  Differentiable ℝ (fun x : ℝ ↦ g x) ∧ IsContinuousCoupling g

/-- Definitional unfolding of `IsGeneralizedCoupling`. -/
theorem isGeneralizedCoupling_def (g : Real.Angle → ℝ) :
    IsGeneralizedCoupling g =
      (Differentiable ℝ (fun x : ℝ ↦ g x) ∧ IsContinuousCoupling g) := by
  rw [IsGeneralizedCoupling]

@[simp, grind =]
theorem isGeneralizedCoupling_iff {g : Real.Angle → ℝ} :
    IsGeneralizedCoupling g ↔
      Differentiable ℝ (fun x : ℝ ↦ g x) ∧ IsContinuousCoupling g := by
  rw [isGeneralizedCoupling_def]

/-- Differentiability of the real lift `x ↦ g x` for `IsGeneralizedCoupling`. -/
theorem IsGeneralizedCoupling.differentiable {g : Real.Angle → ℝ} (hg : IsGeneralizedCoupling g) :
    Differentiable ℝ (fun x : ℝ ↦ g x) :=
  hg.1

/-- Every `IsGeneralizedCoupling` satisfies `IsContinuousCoupling`. -/
theorem IsGeneralizedCoupling.isContinuousCoupling {g : Real.Angle → ℝ}
    (hg : IsGeneralizedCoupling g) :
    IsContinuousCoupling g :=
  hg.2

/-- Guarded lower-bound random-rounding approximation ratio associated to a coupling profile
`g : Real.Angle → ℝ`:
$$\inf_{\substack{x \in [0, \pi] \\ g(x) \ne 1}} \frac{2}{\pi} \frac{x}{1 - g(x)},$$
excluding points where $1 - g(x) = 0$ and defaulting to `1` when
$\{x \in [0, \pi] \mid g(x) \ne 1\}$ is empty. -/
def couplingApproxRatio (g : Real.Angle → ℝ) : ℝ :=
  @ite ℝ {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty
    (Classical.propDecidable _)
    (⨅ x : ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1},
      (2 / Real.pi) * ((x : ℝ) / (1 - g (x : ℝ)))) 1

/-- Definitional unfolding of `couplingApproxRatio`. -/
theorem couplingApproxRatio_def (g : Real.Angle → ℝ)
    [Decidable {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty] :
    couplingApproxRatio g =
      if {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty then
        ⨅ x : ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1},
          (2 / Real.pi) * ((x : ℝ) / (1 - g (x : ℝ)))
      else 1 := by
  simp only [couplingApproxRatio]; congr

/-- When `{x ∈ [0, π] | g x ≠ 1}` is nonempty, `couplingApproxRatio g` equals the infimum of
`(2 / π) * (x / (1 - g x))` over `{x ∈ [0, π] | g x ≠ 1}`. -/
theorem couplingApproxRatio_of_nonempty {g : Real.Angle → ℝ}
    (h : {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty) :
    couplingApproxRatio g =
      ⨅ x : ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1},
        (2 / Real.pi) * ((x : ℝ) / (1 - g (x : ℝ))) := by
  simp only [couplingApproxRatio, h, ↓reduceIte]

/-- When `{x ∈ [0, π] | g x ≠ 1}` is empty, `couplingApproxRatio g` evaluates to `1`. -/
theorem couplingApproxRatio_of_not_nonempty {g : Real.Angle → ℝ}
    (h : ¬ {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty) :
    couplingApproxRatio g = 1 := by
  simp only [couplingApproxRatio, h, ↓reduceIte]

private lemma pi_mem_couplingDomain {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    Real.pi ∈ {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1} :=
  ⟨⟨Real.pi_pos.le, le_rfl⟩, by rw [hg.map_pi]; norm_num⟩

private lemma couplingDomain_nonempty {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1}.Nonempty :=
  ⟨Real.pi, pi_mem_couplingDomain hg⟩

private lemma bddBelow_couplingRatio {g : Real.Angle → ℝ} (hg : IsContinuousCoupling g) :
    BddBelow (Set.range fun x : ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1} ↦
      (2 / Real.pi) * ((x : ℝ) / (1 - g (x : ℝ)))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
    (div_nonneg x.2.1.1 (sub_nonneg.mpr (hg.le_one _)))

/-- For any continuous coupling `g`, `0 ≤ couplingApproxRatio g`. -/
theorem IsContinuousCoupling.couplingApproxRatio_nonneg {g : Real.Angle → ℝ}
    (hg : IsContinuousCoupling g) :
    0 ≤ couplingApproxRatio g := by
  have hne := couplingDomain_nonempty hg
  rw [couplingApproxRatio_of_nonempty hne]
  have : Nonempty ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1} := hne.to_subtype
  exact le_ciInf fun x ↦ mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
    (div_nonneg x.2.1.1 (sub_nonneg.mpr (hg.le_one _)))

/-- For any continuous coupling `g`, `couplingApproxRatio g ≤ 1` (witnessed at $x = \pi$ where
$g(\pi) = -1$). -/
theorem IsContinuousCoupling.couplingApproxRatio_le_one {g : Real.Angle → ℝ}
    (hg : IsContinuousCoupling g) :
    couplingApproxRatio g ≤ 1 := by
  rw [couplingApproxRatio_of_nonempty (couplingDomain_nonempty hg)]
  have hle := ciInf_le (bddBelow_couplingRatio hg) ⟨Real.pi, pi_mem_couplingDomain hg⟩
  have hval : (2 / Real.pi) * (Real.pi / (1 - g (Real.pi : Real.Angle))) = 1 := by
    rw [hg.map_pi]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  exact hle.trans_eq hval

/-- Universal circle-norm bound for any continuous coupling `g` and angle `θ : Real.Angle`:
$$\mathrm{couplingApproxRatio}(g) \cdot \frac{1 - g(\theta)}{2} \le \frac{\|\theta\|}{\pi}.$$ -/
theorem IsContinuousCoupling.couplingApproxRatio_mul_one_sub_div_two_le {g : Real.Angle → ℝ}
    (hg : IsContinuousCoupling g) (θ : Real.Angle) :
    couplingApproxRatio g * ((1 - g θ) / 2) ≤ ‖θ‖ / Real.pi := by
  rw [g_eq_g_norm hg.map_neg θ]
  by_cases h1 : g (‖θ‖ : Real.Angle) = 1
  · rw [h1, sub_self, zero_div, mul_zero]
    exact div_nonneg (norm_nonneg θ) Real.pi_pos.le
  · have hmem : ‖θ‖ ∈ {x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1} :=
      ⟨⟨norm_nonneg θ, norm_angle_le_pi θ⟩, h1⟩
    have hpos : 0 < 1 - g (‖θ‖ : Real.Angle) :=
      sub_pos.mpr (lt_of_le_of_ne (hg.le_one _) h1)
    have hle : couplingApproxRatio g ≤
        (2 / Real.pi) * (‖θ‖ / (1 - g (‖θ‖ : Real.Angle))) := by
      rw [couplingApproxRatio_of_nonempty ⟨‖θ‖, hmem⟩]
      exact ciInf_le (bddBelow_couplingRatio hg) ⟨‖θ‖, hmem⟩
    have hmul := mul_le_mul_of_nonneg_right hle (div_nonneg hpos.le zero_le_two)
    have hrhs : (2 / Real.pi) * (‖θ‖ / (1 - g (‖θ‖ : Real.Angle))) *
        ((1 - g (‖θ‖ : Real.Angle)) / 2) = ‖θ‖ / Real.pi := by
      have hne : 1 - g (‖θ‖ : Real.Angle) ≠ 0 := hpos.ne'
      field_simp
    exact hmul.trans_eq hrhs

/-- Characterization of optimal approximation ratio `couplingApproxRatio g = 1` for a continuous
coupling `g`: `(1 - g x) / 2 ≤ x / π` for all `x ∈ [0, π]`. -/
theorem IsContinuousCoupling.couplingApproxRatio_eq_one_iff {g : Real.Angle → ℝ}
    (hg : IsContinuousCoupling g) :
    couplingApproxRatio g = 1 ↔
      ∀ x ∈ Set.Icc (0 : ℝ) Real.pi, (1 - g (x : ℝ)) / 2 ≤ x / Real.pi := by
  constructor
  · intro hratio x hx
    have h := hg.couplingApproxRatio_mul_one_sub_div_two_le (x : Real.Angle)
    rwa [hratio, one_mul, norm_angle_coe_of_mem_Icc hx] at h
  · intro hdom
    refine le_antisymm hg.couplingApproxRatio_le_one ?_
    have hne := couplingDomain_nonempty hg
    rw [couplingApproxRatio_of_nonempty hne]
    have : Nonempty ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | g (x : ℝ) ≠ 1} := hne.to_subtype
    refine le_ciInf fun x ↦ ?_
    have hpos : 0 < 1 - g (x.1 : Real.Angle) :=
      sub_pos.mpr (lt_of_le_of_ne (hg.le_one _) x.2.2)
    have hbound := hdom x.1 x.2.1
    rw [mul_div_assoc', le_div_iff₀ hpos, one_mul, div_mul_eq_mul_div]
    linarith [show 2 * (x.1 / Real.pi) = 2 * x.1 / Real.pi by ring]

/-- Literal differentiable optimal coupling class: `g` belongs to `IsGeneralizedCoupling` and has
`couplingApproxRatio g = 1`. -/
def IsOptimalDifferentiableCoupling (g : Real.Angle → ℝ) : Prop :=
  IsGeneralizedCoupling g ∧ couplingApproxRatio g = 1

/-- Definitional unfolding of `IsOptimalDifferentiableCoupling`. -/
theorem isOptimalDifferentiableCoupling_def (g : Real.Angle → ℝ) :
    IsOptimalDifferentiableCoupling g =
      (IsGeneralizedCoupling g ∧ couplingApproxRatio g = 1) := by
  rw [IsOptimalDifferentiableCoupling]

@[simp, grind =]
theorem isOptimalDifferentiableCoupling_iff {g : Real.Angle → ℝ} :
    IsOptimalDifferentiableCoupling g ↔
      IsGeneralizedCoupling g ∧ couplingApproxRatio g = 1 := by
  rw [isOptimalDifferentiableCoupling_def]

/-- Continuous optimal coupling class: `g` belongs to `IsContinuousCoupling` and has
`couplingApproxRatio g = 1`. -/
def IsOptimalContinuousCoupling (g : Real.Angle → ℝ) : Prop :=
  IsContinuousCoupling g ∧ couplingApproxRatio g = 1

/-- Definitional unfolding of `IsOptimalContinuousCoupling`. -/
theorem isOptimalContinuousCoupling_def (g : Real.Angle → ℝ) :
    IsOptimalContinuousCoupling g =
      (IsContinuousCoupling g ∧ couplingApproxRatio g = 1) := by
  rw [IsOptimalContinuousCoupling]

@[simp, grind =]
theorem isOptimalContinuousCoupling_iff {g : Real.Angle → ℝ} :
    IsOptimalContinuousCoupling g ↔
      IsContinuousCoupling g ∧ couplingApproxRatio g = 1 := by
  rw [isOptimalContinuousCoupling_def]

/-- Underlying `IsContinuousCoupling` structure of an `IsOptimalContinuousCoupling`. -/
theorem IsOptimalContinuousCoupling.isContinuousCoupling {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) :
    IsContinuousCoupling g :=
  hg.1

/-- Optimal approximation ratio `couplingApproxRatio g = 1` of an `IsOptimalContinuousCoupling`. -/
theorem IsOptimalContinuousCoupling.couplingApproxRatio_eq_one {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) :
    couplingApproxRatio g = 1 :=
  hg.2

/-- Universal circle-norm domination `(1 - g θ) / 2 ≤ ‖θ‖ / π` for any optimal continuous coupling
`g` and every angle `θ : Real.Angle`. -/
theorem IsOptimalContinuousCoupling.one_sub_div_two_le_norm_div_pi {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) (θ : Real.Angle) :
    (1 - g θ) / 2 ≤ ‖θ‖ / Real.pi := by
  simpa only [hg.2, one_mul] using hg.1.couplingApproxRatio_mul_one_sub_div_two_le θ

/-! ### 2. Concrete Cosine, Third-Harmonic, and Quadratic Couplings -/

/-- Standard sinusoidal oscillator coupling $g_1(\theta) = \cos \theta$ on `Real.Angle`. -/
def cosineCoupling : Real.Angle → ℝ :=
  Real.Angle.cos

/-- Definitional unfolding of `cosineCoupling`. -/
theorem cosineCoupling_def : cosineCoupling = Real.Angle.cos := by
  rw [cosineCoupling]

@[simp, grind =]
theorem cosineCoupling_apply (θ : Real.Angle) : cosineCoupling θ = Real.Angle.cos θ := by
  rw [cosineCoupling]

/-- `cosineCoupling` is a continuous even coupling taking values in `[-1, 1]`. -/
theorem isContinuousCoupling_cosineCoupling : IsContinuousCoupling cosineCoupling := by
  rw [isContinuousCoupling_iff]
  refine ⟨Real.Angle.continuous_cos, fun θ ↦ ?_, Real.Angle.cos_zero, Real.Angle.cos_coe_pi,
    Real.Angle.cos_neg⟩
  rw [cosineCoupling_apply, ← θ.cos_toReal]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- `cosineCoupling` belongs to the differentiable coupling class `IsGeneralizedCoupling`. -/
theorem isGeneralizedCoupling_cosineCoupling : IsGeneralizedCoupling cosineCoupling :=
  isGeneralizedCoupling_iff.mpr
    ⟨(funext Real.Angle.cos_coe) ▸ Real.differentiable_cos, isContinuousCoupling_cosineCoupling⟩

/-- With `cosineCoupling`, `generalizedCouplingObj G cosineCoupling θ` coincides with the zero-
penalty torus Ising energy `torusPenalizedObj (-G.adjMatrix ℝ) 0 θ`. -/
theorem generalizedCouplingObj_cosineCoupling_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : V → Real.Angle) :
    generalizedCouplingObj G cosineCoupling θ = torusPenalizedObj (-G.adjMatrix ℝ) 0 θ := by
  rw [generalizedCouplingObj_def, torusPenalizedObj_def, zero_div, zero_mul, add_zero]
  have herase : ∀ i : V,
      ∑ j ∈ Finset.univ.erase i, (-G.adjMatrix ℝ) i j * Real.Angle.cos (θ i - θ j) =
        -∑ j : V, G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j) := fun i ↦ by
    rw [← Finset.sum_neg_distrib, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ -(G.adjMatrix ℝ i j * Real.Angle.cos (θ i - θ j))) (Finset.mem_univ i)]
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte, zero_mul, neg_zero,
      zero_add, Matrix.neg_apply, neg_mul]
  simp_rw [cosineCoupling_apply, herase, Finset.sum_neg_distrib]; ring

/-- The approximation ratio of `cosineCoupling` equals the Goemans–Williamson constant
`goemansWilliamsonRatio`. -/
theorem couplingApproxRatio_cosineCoupling :
    couplingApproxRatio cosineCoupling = goemansWilliamsonRatio := by
  have hdom : {x ∈ Set.Icc (0 : ℝ) Real.pi | cosineCoupling (x : ℝ) ≠ 1} =
      Set.Ioc (0 : ℝ) Real.pi := by
    ext x; simp only [Set.mem_Icc, Set.mem_Ioc, cosineCoupling_apply, Real.Angle.cos_coe]
    refine ⟨fun ⟨⟨h0, hpi⟩, hne⟩ ↦
      ⟨lt_of_le_of_ne h0 fun h ↦ hne (by rw [← h, Real.cos_zero]), hpi⟩,
      fun ⟨h0, hpi⟩ ↦ ⟨⟨h0.le, hpi⟩, ?_⟩⟩
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
    rw [Real.cos_zero] at hlt; exact hlt.ne
  rw [couplingApproxRatio_of_nonempty (couplingDomain_nonempty isContinuousCoupling_cosineCoupling),
    goemansWilliamsonRatio_eq_iInf, hdom]
  simp only [cosineCoupling_apply, Real.Angle.cos_coe]

/-- Explicit numerical enclosure `0.878 < couplingApproxRatio cosineCoupling < 0.879` for the
cosine coupling. -/
theorem couplingApproxRatio_cosineCoupling_bounds :
    (0.878 : ℝ) < couplingApproxRatio cosineCoupling ∧
      couplingApproxRatio cosineCoupling < 0.879 := by
  rw [couplingApproxRatio_cosineCoupling]
  exact ⟨goemansWilliamsonRatio_gt, goemansWilliamsonRatio_lt⟩

/-- `cosineCoupling` does not achieve optimal approximation ratio `1`. -/
theorem not_isOptimalContinuousCoupling_cosineCoupling :
    ¬ IsOptimalContinuousCoupling cosineCoupling := fun h ↦ by
  linarith [couplingApproxRatio_cosineCoupling_bounds.2, h.couplingApproxRatio_eq_one]

/-- Third-harmonic oscillator coupling $g_3(\theta) = \cos(3\theta)$ on `Real.Angle`, which
attains the maximum value `1` at the interior phase difference `2π / 3 ∈ (0, π]` while still
belonging to `IsGeneralizedCoupling`. -/
def cosThreeCoupling (θ : Real.Angle) : ℝ :=
  Real.Angle.cos ((3 : ℕ) • θ)

/-- Definitional unfolding of `cosThreeCoupling`. -/
theorem cosThreeCoupling_def (θ : Real.Angle) :
    cosThreeCoupling θ = Real.Angle.cos ((3 : ℕ) • θ) := by
  rw [cosThreeCoupling]

@[simp, grind =]
theorem cosThreeCoupling_apply (θ : Real.Angle) :
    cosThreeCoupling θ = Real.Angle.cos ((3 : ℕ) • θ) := by
  rw [cosThreeCoupling]

private lemma cosThreeCoupling_coe (x : ℝ) :
    cosThreeCoupling (x : Real.Angle) = Real.cos (3 * x) := by
  rw [cosThreeCoupling_apply, ← Real.Angle.coe_nsmul, Real.Angle.cos_coe, nsmul_eq_mul,
    Nat.cast_ofNat]

/-- `cosThreeCoupling` attains the value `1` at the interior angle `2π / 3 ∈ (0, π]`. -/
theorem cosThreeCoupling_two_pi_div_three :
    (2 * Real.pi / 3 : ℝ) ∈ Set.Ioc (0 : ℝ) Real.pi ∧
      cosThreeCoupling ((2 * Real.pi / 3 : ℝ) : Real.Angle) = 1 := by
  refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [cosThreeCoupling_coe, show (3 : ℝ) * (2 * Real.pi / 3) = 2 * Real.pi by ring,
    Real.cos_two_pi]

/-- `cosThreeCoupling` is a continuous even coupling taking values in `[-1, 1]` with value `1` at
`0` and `-1` at `π`. -/
theorem isContinuousCoupling_cosThreeCoupling : IsContinuousCoupling cosThreeCoupling := by
  rw [isContinuousCoupling_iff]
  refine ⟨Real.Angle.continuous_cos.comp (continuous_const_smul (3 : ℕ)), fun θ ↦ ?_,
    by simp [cosThreeCoupling_apply], ?_,
    fun θ ↦ by rw [cosThreeCoupling_apply, cosThreeCoupling_apply, smul_neg, Real.Angle.cos_neg]⟩
  · rw [cosThreeCoupling_apply, ← ((3 : ℕ) • θ).cos_toReal]
    exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  · rw [cosThreeCoupling_coe, show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_pi]

/-- `cosThreeCoupling` belongs to the differentiable coupling class `IsGeneralizedCoupling`. -/
theorem isGeneralizedCoupling_cosThreeCoupling : IsGeneralizedCoupling cosThreeCoupling := by
  rw [isGeneralizedCoupling_iff]
  exact ⟨by rw [funext cosThreeCoupling_coe]; fun_prop, isContinuousCoupling_cosThreeCoupling⟩

/-- Explicit positive lower bound
`goemansWilliamsonRatio / 3 ≤ couplingApproxRatio cosThreeCoupling` on the guarded approximation
ratio of `cosThreeCoupling`, despite its interior maximum `1` at `2π / 3`. -/
theorem goemansWilliamsonRatio_div_three_le_couplingApproxRatio_cosThreeCoupling :
    goemansWilliamsonRatio / 3 ≤ couplingApproxRatio cosThreeCoupling := by
  have hne := couplingDomain_nonempty isContinuousCoupling_cosThreeCoupling
  rw [couplingApproxRatio_of_nonempty hne]
  have : Nonempty ↑{x ∈ Set.Icc (0 : ℝ) Real.pi | cosThreeCoupling (x : ℝ) ≠ 1} := hne.to_subtype
  refine le_ciInf fun ⟨x, hx_icc, hx_ne⟩ ↦ ?_
  dsimp only; rw [cosThreeCoupling_coe] at hx_ne ⊢
  have hx_pos : 0 < x :=
    lt_of_le_of_ne hx_icc.1 fun h ↦ hx_ne (by rw [← h, mul_zero, Real.cos_zero])
  by_cases hx_third : x ≤ Real.pi / 3
  · have hbdd_gw : BddBelow (Set.range fun y : Set.Ioc (0 : ℝ) Real.pi ↦
        (2 / Real.pi) * ((y : ℝ) / (1 - Real.cos y))) := ⟨0, by
      rintro _ ⟨y, rfl⟩
      exact mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le)
        (div_nonneg y.2.1.le (sub_nonneg.mpr (Real.cos_le_one _)))⟩
    have hgw_le : goemansWilliamsonRatio ≤ (2 / Real.pi) * ((3 * x) / (1 - Real.cos (3 * x))) := by
      rw [goemansWilliamsonRatio_eq_iInf]
      exact ciInf_le hbdd_gw ⟨3 * x, by linarith, by linarith⟩
    linarith [show (2 / Real.pi) * ((3 * x) / (1 - Real.cos (3 * x))) =
      3 * ((2 / Real.pi) * (x / (1 - Real.cos (3 * x)))) by ring]
  · push Not at hx_third
    have hdenom_pos : 0 < 1 - Real.cos (3 * x) :=
      sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) hx_ne)
    have hdenom_le : 1 - Real.cos (3 * x) ≤ 2 := by linarith [Real.neg_one_le_cos (3 * x)]
    have hquot_ge : Real.pi / 6 ≤ x / (1 - Real.cos (3 * x)) := by
      rw [le_div_iff₀ hdenom_pos]
      linarith [mul_le_mul_of_nonneg_left hdenom_le (show 0 ≤ Real.pi / 6 by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hquot_ge (div_nonneg zero_le_two Real.pi_pos.le)
    have hlhs : (2 / Real.pi) * (Real.pi / 6) = (1 / 3 : ℝ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    rw [hlhs] at hmul
    linarith [goemansWilliamsonRatio_lt]

/-- Strict positivity `0 < couplingApproxRatio cosThreeCoupling` of the guarded approximation ratio
for `cosThreeCoupling`. -/
theorem couplingApproxRatio_cosThreeCoupling_pos :
    0 < couplingApproxRatio cosThreeCoupling :=
  lt_of_lt_of_le (by linarith [goemansWilliamsonRatio_gt])
    goemansWilliamsonRatio_div_three_le_couplingApproxRatio_cosThreeCoupling

/-- Quadratic bi-stability-promoting coupling $g_2(\theta) = 1 - 2\|\theta\|^2 / \pi^2$ on
`Real.Angle`. -/
def quadraticCoupling (θ : Real.Angle) : ℝ :=
  1 - 2 * ‖θ‖ ^ 2 / Real.pi ^ 2

/-- Definitional unfolding of `quadraticCoupling`. -/
theorem quadraticCoupling_def (θ : Real.Angle) :
    quadraticCoupling θ = 1 - 2 * ‖θ‖ ^ 2 / Real.pi ^ 2 := by
  rw [quadraticCoupling]

@[simp, grind =]
theorem quadraticCoupling_apply (θ : Real.Angle) :
    quadraticCoupling θ = 1 - 2 * ‖θ‖ ^ 2 / Real.pi ^ 2 := by
  rw [quadraticCoupling]

/-- On `[0, π]`, `quadraticCoupling (x : Real.Angle)` evaluates to $1 - 2x^2 / \pi^2$. -/
theorem quadraticCoupling_coe_of_mem_Icc_zero_pi {x : ℝ} (hx : x ∈ Set.Icc 0 Real.pi) :
    quadraticCoupling (x : Real.Angle) = 1 - 2 * x ^ 2 / Real.pi ^ 2 := by
  rw [quadraticCoupling_apply, norm_angle_coe_of_mem_Icc hx]

/-- On `[π, 2π]`, `quadraticCoupling (x : Real.Angle)` evaluates to
$1 - 2(2\pi - x)^2 / \pi^2$. -/
theorem quadraticCoupling_coe_of_mem_Icc_pi_two_pi {x : ℝ}
    (hx : x ∈ Set.Icc Real.pi (2 * Real.pi)) :
    quadraticCoupling (x : Real.Angle) = 1 - 2 * (2 * Real.pi - x) ^ 2 / Real.pi ^ 2 := by
  have heq : (x : Real.Angle) = -((2 * Real.pi - x : ℝ) : Real.Angle) := by
    rw [Real.Angle.coe_sub, Real.Angle.coe_two_pi, zero_sub, neg_neg]
  rw [heq, quadraticCoupling_apply, norm_neg,
    norm_angle_coe_of_mem_Icc ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- `quadraticCoupling` is a continuous even coupling taking values in `[-1, 1]` with value `1` at
`0` and `-1` at `π`. -/
theorem isContinuousCoupling_quadraticCoupling : IsContinuousCoupling quadraticCoupling := by
  rw [isContinuousCoupling_iff]
  have hcont : Continuous quadraticCoupling := by
    rw [show quadraticCoupling = fun θ : Real.Angle ↦ 1 - 2 * ‖θ‖ ^ 2 / Real.pi ^ 2 from rfl]
    exact continuous_const.sub ((continuous_const.mul (continuous_norm.pow 2)).div_const _)
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨hcont, fun θ ↦ ?_, ?_, ?_, fun θ ↦ by simp [quadraticCoupling_apply]⟩
  · rw [quadraticCoupling_apply]
    have hsq_le : ‖θ‖ ^ 2 ≤ Real.pi ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg θ) (norm_angle_le_pi θ) 2
    have hdiv_nonneg : 0 ≤ 2 * ‖θ‖ ^ 2 / Real.pi ^ 2 := by positivity
    have hdiv_le : 2 * ‖θ‖ ^ 2 / Real.pi ^ 2 ≤ 2 := by
      rw [div_le_iff₀ hpi_sq_pos]
      linarith
    exact ⟨by linarith, by linarith⟩
  · simp [quadraticCoupling_apply]
  · rw [quadraticCoupling_apply, norm_angle_coe_pi]
    have hpi_ne : Real.pi ^ 2 ≠ 0 := hpi_sq_pos.ne'
    field_simp
    ring

/-- The quadratic coupling achieves optimal approximation ratio `couplingApproxRatio = 1`. -/
theorem couplingApproxRatio_quadraticCoupling : couplingApproxRatio quadraticCoupling = 1 := by
  rw [isContinuousCoupling_quadraticCoupling.couplingApproxRatio_eq_one_iff]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  intro x hx
  rw [quadraticCoupling_coe_of_mem_Icc_zero_pi hx]
  have hsub : (1 - (1 - 2 * x ^ 2 / Real.pi ^ 2)) / 2 = x ^ 2 / Real.pi ^ 2 := by ring
  rw [hsub, div_le_div_iff₀ hpi_sq_pos hpi_pos]
  have hprod : 0 ≤ x * Real.pi * (Real.pi - x) :=
    mul_nonneg (mul_nonneg hx.1 hpi_pos.le) (sub_nonneg.mpr hx.2)
  nlinarith

/-- `quadraticCoupling` belongs to the continuous optimal coupling class
`IsOptimalContinuousCoupling`. -/
theorem isOptimalContinuousCoupling_quadraticCoupling :
    IsOptimalContinuousCoupling quadraticCoupling :=
  ⟨isContinuousCoupling_quadraticCoupling, couplingApproxRatio_quadraticCoupling⟩

private lemma norm_angle_coe_sq_of_abs_le_pi {u : ℝ} (hu : |u| ≤ Real.pi) :
    ‖(u : Real.Angle)‖ ^ 2 = u ^ 2 := by
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    rw [norm_angle_coe_of_mem_Icc ⟨hu0, hu⟩]
  · rw [abs_of_nonpos hu0] at hu
    have heq : (u : Real.Angle) = -((-u : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_neg, neg_neg]
    rw [heq, norm_neg, norm_angle_coe_of_mem_Icc ⟨by linarith, hu⟩]
    ring

/-- At every real phase $x$ with $(x : \mathrm{Real.Angle}) \ne \pi$, the real lift
$t \mapsto \mathrm{quadraticCoupling}(t)$ is differentiable (locally agreeing with a smooth
quadratic polynomial). -/
theorem differentiableAt_quadraticCoupling_of_ne_pi {x : ℝ}
    (hx : (x : Real.Angle) ≠ (Real.pi : Real.Angle)) :
    DifferentiableAt ℝ (fun t : ℝ ↦ quadraticCoupling t) x := by
  let y : ℝ := (x : Real.Angle).toReal
  have hy_ne_pi : y ≠ Real.pi := fun hpi ↦ hx ((x : Real.Angle).coe_toReal ▸ congrArg _ hpi)
  have hy_lt_pi : |y| < Real.pi := abs_lt.mpr
    ⟨(x : Real.Angle).neg_pi_lt_toReal, lt_of_le_of_ne (x : Real.Angle).toReal_le_pi hy_ne_pi⟩
  let c : ℝ := x - y
  have hc_zero : (c : Real.Angle) = 0 := by
    simp only [c, y, Real.Angle.coe_sub, Real.Angle.coe_toReal, sub_self]
  have hev : (fun t : ℝ ↦ quadraticCoupling t) =ᶠ[nhds x]
      fun t : ℝ ↦ 1 - 2 * (t - c) ^ 2 / Real.pi ^ 2 := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds x (sub_pos.mpr hy_lt_pi)) fun t ht ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have hsplit : t - c = (t - x) + y := by dsimp [c]; ring
    have htc_abs : |t - c| ≤ Real.pi := by
      have htri := abs_add_le (t - x) y; rw [← hsplit] at htri; linarith
    have hcoe : (t : Real.Angle) = ((t - c : ℝ) : Real.Angle) := by
      rw [Real.Angle.coe_sub, hc_zero, sub_zero]
    dsimp only; rw [hcoe, quadraticCoupling_apply, norm_angle_coe_sq_of_abs_le_pi htc_abs]
  exact (by fun_prop : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - 2 * (t - c) ^ 2 / Real.pi ^ 2) x)
    |>.congr_of_eventuallyEq hev

/-! ### 3. Vacuity of Differentiable $\mathcal{G}^*$ and Corner of $g_2$ at $\pi$ -/

/-- No coupling in `IsOptimalContinuousCoupling` is differentiable at $\pi$: evenness around $\pi$
forces vanishing derivative at $\pi$, whereas `(1 - g x) / 2 ≤ x / π` forces one-sided difference
quotients at $\pi$ to have magnitude at least `2 / π > 0`. -/
theorem IsOptimalContinuousCoupling.not_differentiableAt_pi {g : Real.Angle → ℝ}
    (hg : IsOptimalContinuousCoupling g) :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ g x) Real.pi := by
  intro hd
  let f : ℝ → ℝ := fun x ↦ g x
  let φ : ℝ → ℝ := fun h ↦ f (Real.pi - h)
  have hφ_even : ∀ h : ℝ, φ (-h) = φ h := fun h ↦ by
    dsimp only [φ, f]; rw [sub_neg_eq_add, g_pi_sub_eq_g_pi_add_of_even hg.1.map_neg h]
  have hsub_deriv : HasDerivAt (fun h : ℝ ↦ Real.pi - h) (-1) 0 := by
    simpa only [zero_sub] using
      HasDerivAt.fun_sub (hasDerivAt_const (0 : ℝ) Real.pi) (hasDerivAt_id' (0 : ℝ))
  have hφ_deriv : HasDerivAt φ (deriv f Real.pi * (-1)) 0 :=
    (by simpa only [sub_zero] using hd.hasDerivAt : HasDerivAt f _ (Real.pi - 0)).comp 0 hsub_deriv
  have hφ_deriv_neg : HasDerivAt φ ((deriv f Real.pi * (-1)) * (-1)) 0 := by
    have hcomp := (by simpa only [neg_zero] using hφ_deriv : HasDerivAt φ _ (-0)).comp 0
      (hasDerivAt_neg (0 : ℝ))
    rwa [show φ ∘ Neg.neg = φ from funext hφ_even] at hcomp
  have hd_zero : deriv f Real.pi * (-1) = 0 := by linarith [hφ_deriv.unique hφ_deriv_neg]
  rw [hd_zero] at hφ_deriv
  have htend_compl := (hasDerivAt_iff_tendsto_slope_zero.mp hφ_deriv).mono_left
    (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht))
  have hφ0 : φ 0 = -1 := by simp [φ, f, hg.1.map_pi]
  have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      2 / Real.pi ≤ t⁻¹ • (φ (0 + t) - φ 0) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun t ht ↦ ?_
    have hdom := (hg.1.couplingApproxRatio_eq_one_iff.mp hg.2) (Real.pi - t)
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change (1 - φ t) / 2 ≤ (Real.pi - t) / Real.pi at hdom
    rw [sub_div, sub_div, div_self Real.pi_pos.ne'] at hdom
    rw [zero_add, hφ0, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ ht.1, div_mul_eq_mul_div]
    linarith [show 2 * (t / Real.pi) = 2 * t / Real.pi by ring]
  have hneBot : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  linarith [ge_of_tendsto htend_compl hbound, div_pos two_pos Real.pi_pos]

/-- **Vacuity of the literal differentiable optimal coupling class $\mathcal{G}^*$**: no coupling
function satisfies `IsOptimalDifferentiableCoupling`. -/
theorem not_isOptimalDifferentiableCoupling (g : Real.Angle → ℝ) :
    ¬ IsOptimalDifferentiableCoupling g :=
  fun ⟨⟨hd, hc⟩, hr⟩ ↦ IsOptimalContinuousCoupling.not_differentiableAt_pi ⟨hc, hr⟩ (hd Real.pi)

/-- The real lift $t \mapsto \mathrm{quadraticCoupling}(t)$ has a non-differentiable corner at
$t = \pi$. -/
theorem not_differentiableAt_quadraticCoupling_pi :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ quadraticCoupling t) Real.pi :=
  isOptimalContinuousCoupling_quadraticCoupling.not_differentiableAt_pi

/-- `quadraticCoupling` does not belong to the everywhere-differentiable coupling class
`IsGeneralizedCoupling`. -/
theorem not_isGeneralizedCoupling_quadraticCoupling :
    ¬ IsGeneralizedCoupling quadraticCoupling :=
  fun h ↦ not_differentiableAt_quadraticCoupling_pi (h.1 Real.pi)

end

end Papers.arxiv_2305_08536
