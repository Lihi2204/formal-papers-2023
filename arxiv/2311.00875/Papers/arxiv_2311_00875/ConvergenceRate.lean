module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Feng, Ming Zhong, "Learning
   Collective Behaviors from Observation", arXiv:2311.00875 (v1),
   https://arxiv.org/abs/2311.00875. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Layercake
public import Papers.arxiv_2311_00875.VariationalCoercivity
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Minimax $L^2(\rho)$ Convergence Rate for First-Order Interaction Kernels

This module formalizes Theorem 1 (`\label{thm:first_order_thm}`, Theorem 3.1 in Lu et al., PNAS
116(29):14424--14429, 2019) from Section 3.1 of Feng and Zhong (`arXiv:2311.00875v1`) under
standard Lean axioms:

- **Admissible kernel class & approximation spaces**: `AdmissibleKernel` ($\mathcal{K}_{R, S}$)
  and `ApproxSubspaceFamily` ($\{\mathcal{H}_n\}_{n \ge 1}$ with $\dim(\mathcal{H}_n) \le c_0 n$
  and $L^\infty([0, R])$ approximation rate $c_1 n^{-s}$).
- **Single-kernel Bennett concentration**: `single_kernel_bennett_one_sided_upper` and
  `single_kernel_bennett_one_sided_lower`, bounding the probability that empirical and population
  losses deviate by $\frac{1}{2}(\mathcal{E}_L(\varphi) + \varepsilon)$ using
  `ProbabilityTheory.iIndepFun.measureReal_sum_ge_le_exp_bennettRate` and
  `ProbabilityTheory.exp_neg_bennettRate_le_exp_bernstein`.
- **Uniform covering-number concentration & layer-cake expectation**:
  `empiricalMinimizer_populationLoss_tail` (combining
  `TauCeti.coveringNumber_le_of_subset_closedBall` and `Metric.exists_set_encard_eq_coveringNumber`)
  and `empiricalMinimizer_expected_populationLoss`.
- **Main theorem (`firstOrder_minimax_convergence_rate`)**: proves the optimal $L^2(\rho)$ rate
  $\mathbb{E}[\|\hat{\phi}_{L, M, \mathcal{H}_{n_*}}(\cdot)\cdot - \phi_0(\cdot)\cdot\|_{L^2(\rho)}]
  \le \frac{C}{\sqrt{C_{L, N, \mathcal{H}}}} \left(\frac{M}{\log M}\right)^{-\frac{s}{2s+1}}$
  (and $\frac{C}{C_{L, N, \mathcal{H}}} (M / \log M)^{-s/(2s+1)}$ when
  $C_{L, N, \mathcal{H}} \le 1$) for $n_* = \lfloor (M / \log M)^{1/(2s+1)} \rfloor$.

## Main declarations

- `Papers.arxiv_2311_00875.AdmissibleKernel`,
  `Papers.arxiv_2311_00875.ApproxSubspaceFamily`:
  admissible $C^1$ compactly supported kernel class $\mathcal{K}_{R, S}$ and finite-dimensional
  approximation subspace family $\{\mathcal{H}_n\}_{n \ge 1}$.
- `Papers.arxiv_2311_00875.single_kernel_bennett_one_sided_upper`,
  `Papers.arxiv_2311_00875.single_kernel_bennett_one_sided_lower`:
  one-sided Bernstein/Bennett ratio concentration bounds for empirical vs. population risk.
- `Papers.arxiv_2311_00875.empiricalMinimizer_populationLoss_tail`,
  `Papers.arxiv_2311_00875.empiricalMinimizer_expected_populationLoss`:
  uniform $\delta$-net concentration and integrated expected excess population risk bound.
- `Papers.arxiv_2311_00875.firstOrder_minimax_convergence_rate`,
  `Papers.arxiv_2311_00875.firstOrder_minimax_convergence_rate_of_coercivity_le_one`:
  Theorem 1 $L^2(\rho)$ convergence rate.
- `Papers.arxiv_2311_00875.errata_firstOrder_rate_exponent_counterexample`:
  formal verification that the positive exponent $+\frac{s}{2s+1}$ printed at line 298 of
  `arXiv:2311.00875v1` diverges as $M \to \infty$, whereas $-\frac{s}{2s+1}$ decays to $0$.

## Source correspondence

Compiled source `main.tex` (`arXiv:2311.00875v1`):
- Section 3.1 (`\label{thm:first_order_thm}`, lines 295--301): `AdmissibleKernel`,
  `ApproxSubspaceFamily`, `firstOrder_minimax_convergence_rate`,
  `firstOrder_minimax_convergence_rate_of_coercivity_le_one`.

## Formalization notes

Line 298 of `arXiv:2311.00875v1` prints
$(M/\log(M))^{\frac{s}{2s+1}}$ with a positive exponent and denominator $C_{L, N, \mathcal{H}}$; the
true rate (Theorem 3.1 in Lu et al., PNAS 116(29), 2019) has negative exponent $-\frac{s}{2s+1}$
and denominator $\sqrt{C_{L, N, \mathcal{H}}}$ (bounded by $C_{L, N, \mathcal{H}}^{-1}$ when
$C_{L, N, \mathcal{H}} \le 1$). See `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2311_00875

/-! ### 1. Admissible kernel class $\mathcal{K}_{R, S}$ and approximation subspaces -/

/-- Admissible interaction kernel class
$\mathcal{K}_{R, S} = \{\phi \in C^1(\mathbb{R}_+) : \mathrm{supp}(\phi) \subset [0, R], \,
\sup_{r \in [0, R]} (|\phi(r)| + |\phi'(r)|) \le S\}$. -/
def AdmissibleKernel (R S : ℝ) : Set (ℝ → ℝ) :=
  {φ | DifferentiableOn ℝ φ (Set.Ici 0) ∧
    (∀ r, R < r → φ r = 0) ∧
    ∀ r ∈ Set.Icc (0 : ℝ) R, |φ r| + |deriv φ r| ≤ S}

/-- Pointwise bound $|\phi(r)| \le S$ on $r \ge 0$ for $\phi \in \mathcal{K}_{R, S}$. -/
lemma admissibleKernel_abs_le {R S : ℝ} (hS : 0 ≤ S) {φ : ℝ → ℝ}
    (hφ : φ ∈ AdmissibleKernel R S) {r : ℝ} (hr : 0 ≤ r) :
    |φ r| ≤ S := by
  by_cases hrR : r ≤ R
  · have hsum := hφ.2.2 r ⟨hr, hrR⟩
    linarith [abs_nonneg (deriv φ r)]
  · push Not at hrR
    rw [hφ.2.1 r hrR, abs_zero]
    exact hS

/-- Pointwise weighted bound $r |\phi(r)| \le R S$ on $r \ge 0$ for
$\phi \in \mathcal{K}_{R, S}$. -/
lemma admissibleKernel_r_mul_abs_le {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S) {φ : ℝ → ℝ}
    (hφ : φ ∈ AdmissibleKernel R S) {r : ℝ} (hr : 0 ≤ r) :
    r * |φ r| ≤ R * S := by
  by_cases hrR : r ≤ R
  · exact mul_le_mul hrR (admissibleKernel_abs_le hS hφ hr) (abs_nonneg _) hR
  · push Not at hrR
    rw [hφ.2.1 r hrR, abs_zero, mul_zero]
    exact mul_nonneg hR hS

/-- Sequence of finite-dimensional approximation subspaces $\{\mathcal{H}_n\}_{n \ge 1}$ of
$L^\infty([0, R])$ with $\dim(\mathcal{H}_n) \le c_0 n$ and uniform approximation error
$\inf_{\varphi \in \mathcal{H}_n} \|\varphi - \phi_0\|_{L^\infty([0, R])} \le c_1 n^{-s}$. -/
structure ApproxSubspaceFamily (R S c₀ c₁ s : ℝ) (φ₀ : ℝ → ℝ) where
  /-- Carrier normed space at resolution level $n$. -/
  H : ℕ → Type*
  /-- Normed additive group structure on $\mathcal{H}_n$. -/
  instNormedAddCommGroup : ∀ n, NormedAddCommGroup (H n)
  /-- Real normed vector space structure on $\mathcal{H}_n$. -/
  instNormedSpace : ∀ n, NormedSpace ℝ (H n)
  /-- Finite-dimensionality of $\mathcal{H}_n$. -/
  instFiniteDimensional : ∀ n, FiniteDimensional ℝ (H n)
  /-- Linear embedding of $\mathcal{H}_n$ into real-valued kernels supported on $[0, R]$. -/
  eval : ∀ n, H n →ₗ[ℝ] (ℝ → ℝ)
  /-- Support containment $\mathrm{supp}(\mathrm{eval}_n(h)) \subset [0, R]$ on $\mathbb{R}_+$. -/
  support_le : ∀ n (h : H n) (r : ℝ), R < r → eval n h r = 0
  /-- Non-expansiveness $|\mathrm{eval}_n(h)(r)| \le \|h\|$ on $[0, R]$. -/
  abs_eval_le_norm : ∀ n (h : H n) (r : ℝ), r ∈ Set.Icc (0 : ℝ) R → |eval n h r| ≤ ‖h‖
  /-- Dimension bound $\dim(\mathcal{H}_n) \le c_0 n$. -/
  finrank_le : ∀ n : ℕ, (Module.finrank ℝ (H n) : ℝ) ≤ c₀ * (n : ℝ)
  /-- Uniform approximation rate $c_1 n^{-s}$ inside the $S$-ball of $\mathcal{H}_n$. -/
  approx : ∀ n : ℕ, 1 ≤ n → ∃ h ∈ Metric.closedBall (0 : H n) S,
    ∀ r ∈ Set.Icc (0 : ℝ) R, |eval n h r - φ₀ r| ≤ c₁ * (n : ℝ) ^ (-s)

attribute [instance] ApproxSubspaceFamily.instNormedAddCommGroup
  ApproxSubspaceFamily.instNormedSpace ApproxSubspaceFamily.instFiniteDimensional

/-- Pointwise bound $|\mathrm{eval}_n(h)(r)| \le \|h\|$ for all $r \ge 0$. -/
lemma ApproxSubspaceFamily.abs_eval_le_norm_of_nonneg {R S c₀ c₁ s : ℝ} {φ₀ : ℝ → ℝ}
    (F : ApproxSubspaceFamily R S c₀ c₁ s φ₀) (n : ℕ) (h : F.H n) {r : ℝ} (hr : 0 ≤ r) :
    |F.eval n h r| ≤ ‖h‖ := by
  by_cases hrR : r ≤ R
  · exact F.abs_eval_le_norm n h r ⟨hr, hrR⟩
  · push Not at hrR
    rw [F.support_le n h r hrR, abs_zero]
    exact norm_nonneg h

/-! ### 2. Single-trajectory defect, uniform bounds, and Lipschitz continuity -/

/-- Auxiliary bound `systemNormSq (firstOrderRhs ψ X) ≤ C ^ 2` when `0 ≤ C` and
`r * |ψ r| ≤ C` for all `r ≥ 0`. -/
private lemma systemNormSq_firstOrderRhs_le_of_r_mul_abs_le {N d : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {ψ : ℝ → ℝ} (hbound : ∀ r : ℝ, 0 ≤ r → r * |ψ r| ≤ C) (X : SystemState N d) :
    systemNormSq (firstOrderRhs ψ X) ≤ C ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [systemNormSq_def, sq_nonneg]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcomp : ∀ i : Fin N, ‖firstOrderRhs ψ X i‖ ≤ C := by
    intro i
    rw [firstOrderRhs_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
    have hterm : ∀ i' ∈ Finset.univ.erase i, ‖ψ ‖X i' - X i‖ • (X i' - X i)‖ ≤ C := by
      intro i' _
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact hbound _ (norm_nonneg _)
    have hsum : ‖∑ i' ∈ Finset.univ.erase i, ψ ‖X i' - X i‖ • (X i' - X i)‖ ≤
        ((Finset.univ.erase i).card : ℝ) * C :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (by simp))
    have hcard : ((Finset.univ.erase i).card : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Finset.card_erase_le.trans (by simp))
    calc
      (N : ℝ)⁻¹ * ‖∑ i' ∈ Finset.univ.erase i, ψ ‖X i' - X i‖ • (X i' - X i)‖
        ≤ (N : ℝ)⁻¹ * (((Finset.univ.erase i).card : ℝ) * C) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hC)
            (inv_nonneg.mpr hNpos.le)
      _ = C := inv_mul_cancel_left₀ hNpos.ne' C
  rw [systemNormSq_def]
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), ‖firstOrderRhs ψ X i‖ ^ 2 ≤ C ^ 2 := by
    intro i _
    exact sq_le_sq' (by linarith [norm_nonneg (firstOrderRhs ψ X i)]) (hcomp i)
  calc
    (N : ℝ)⁻¹ * ∑ i : Fin N, ‖firstOrderRhs ψ X i‖ ^ 2
      ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, C ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (inv_nonneg.mpr hNpos.le)
    _ = C ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ hNpos.ne' _

/-- Single-trajectory time-averaged squared residual
$Y_\varphi(z) = \frac{1}{L}\sum_{l=1}^L
\|\dot{\mathbf{X}}_l(z) - \mathbf{f}_\varphi(\mathbf{X}_l(z))\|_{\mathcal{S}}^2$. -/
noncomputable def singleTrajectoryDefect {Ω₀ : Type*} {N d L : ℕ}
    (X Xdot : Fin L → Ω₀ → SystemState N d) (φ : ℝ → ℝ) (z : Ω₀) : ℝ :=
  ((L : ℝ)⁻¹) * ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ (X l z))

/-- Nonnegativity of `singleTrajectoryDefect`. -/
lemma singleTrajectoryDefect_nonneg {Ω₀ : Type*} {N d L : ℕ}
    (X Xdot : Fin L → Ω₀ → SystemState N d) (φ : ℝ → ℝ) (z : Ω₀) :
    0 ≤ singleTrajectoryDefect X Xdot φ z :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg L))
    (Finset.sum_nonneg fun _ _ ↦ systemNormSq_nonneg _)

/-- Uniform upper bound $Y_\varphi(z) \le (R B)^2$ when
$\dot{\mathbf{X}}_l = \mathbf{f}_{\phi_0}(\mathbf{X}_l)$ and
$r |\varphi(r) - \phi_0(r)| \le R B$ for all $r \ge 0$. -/
lemma singleTrajectoryDefect_le {Ω₀ : Type*} {N d L : ℕ}
    {X Xdot : Fin L → Ω₀ → SystemState N d} {φ₀ φ : ℝ → ℝ} {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hbound : ∀ r : ℝ, 0 ≤ r → r * |φ r - φ₀ r| ≤ R * B) (z : Ω₀) :
    singleTrajectoryDefect X Xdot φ z ≤ (R * B) ^ 2 := by
  unfold singleTrajectoryDefect
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, inv_zero, zero_mul]
    exact sq_nonneg _
  · have hterm : ∀ l : Fin L,
        systemNormSq (Xdot l z - firstOrderRhs φ (X l z)) ≤ (R * B) ^ 2 := by
      intro l
      rw [hode l z, ← firstOrderRhs_sub]
      exact systemNormSq_firstOrderRhs_le_of_r_mul_abs_le (mul_nonneg hR hB)
        (fun r hr ↦ by simpa [abs_sub_comm] using hbound r hr) (X l z)
    have hsum : ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ (X l z)) ≤
        (L : ℝ) * (R * B) ^ 2 := by
      calc
        ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ (X l z))
          ≤ ∑ _l : Fin L, (R * B) ^ 2 := Finset.sum_le_sum fun l _ ↦ hterm l
        _ = (L : ℝ) * (R * B) ^ 2 := by simp
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    calc
      ((L : ℝ)⁻¹) * ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ (X l z))
        ≤ ((L : ℝ)⁻¹) * ((L : ℝ) * (R * B) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hL_pos.le)
      _ = (R * B) ^ 2 := inv_mul_cancel_left₀ hL_pos.ne' _

/-- Perturbation bound $|Y_{\varphi_1}(z) - Y_{\varphi_2}(z)| \le 4 R^2 S \delta$ when
$|\varphi_1(r) - \varphi_2(r)| \le \delta$ on $[0, R]$ and $|\varphi_k(r) - \phi_0(r)| \le 2 S$. -/
lemma singleTrajectoryDefect_abs_sub_le {Ω₀ : Type*} {N d L : ℕ}
    {X Xdot : Fin L → Ω₀ → SystemState N d} {φ₀ φ₁ φ₂ : ℝ → ℝ} {R S δ : ℝ}
    (hR : 0 ≤ R) (hS : 0 ≤ S) (hδ : 0 ≤ δ)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hb₁ : ∀ r : ℝ, 0 ≤ r → r * |φ₁ r - φ₀ r| ≤ R * (2 * S))
    (hb₂ : ∀ r : ℝ, 0 ≤ r → r * |φ₂ r - φ₀ r| ≤ R * (2 * S))
    (hdiff : ∀ r : ℝ, 0 ≤ r → r * |φ₁ r - φ₂ r| ≤ R * δ) (z : Ω₀) :
    |singleTrajectoryDefect X Xdot φ₁ z - singleTrajectoryDefect X Xdot φ₂ z| ≤
      4 * R ^ 2 * S * δ := by
  unfold singleTrajectoryDefect
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Nat.cast_zero, inv_zero, zero_mul, sub_self, abs_zero]
    positivity
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have hterm : ∀ l : Fin L,
        |systemNormSq (Xdot l z - firstOrderRhs φ₁ (X l z)) -
          systemNormSq (Xdot l z - firstOrderRhs φ₂ (X l z))| ≤ 4 * R ^ 2 * S * δ := by
      intro l
      rw [hode l z]
      set u := firstOrderRhs φ₀ (X l z) - firstOrderRhs φ₁ (X l z)
      set v := firstOrderRhs φ₀ (X l z) - firstOrderRhs φ₂ (X l z)
      have huv_sub : u - v = firstOrderRhs (φ₂ - φ₁) (X l z) := by
        dsimp only [u, v]
        rw [firstOrderRhs_sub]
        abel
      have hu_sq : systemNormSq u ≤ (R * (2 * S)) ^ 2 := by
        have hu_eq : u = firstOrderRhs (φ₀ - φ₁) (X l z) :=
          (firstOrderRhs_sub φ₀ φ₁ (X l z)).symm
        rw [hu_eq]
        exact systemNormSq_firstOrderRhs_le_of_r_mul_abs_le (by positivity)
          (fun r hr ↦ by simpa [abs_sub_comm] using hb₁ r hr) (X l z)
      have hv_sq : systemNormSq v ≤ (R * (2 * S)) ^ 2 := by
        have hv_eq : v = firstOrderRhs (φ₀ - φ₂) (X l z) :=
          (firstOrderRhs_sub φ₀ φ₂ (X l z)).symm
        rw [hv_eq]
        exact systemNormSq_firstOrderRhs_le_of_r_mul_abs_le (by positivity)
          (fun r hr ↦ by simpa [abs_sub_comm] using hb₂ r hr) (X l z)
      have huv_sq : systemNormSq (u - v) ≤ (R * δ) ^ 2 := by
        rw [huv_sub]
        exact systemNormSq_firstOrderRhs_le_of_r_mul_abs_le (by positivity)
          (fun r hr ↦ by simpa [abs_sub_comm] using hdiff r hr) (X l z)
      have hsymm_bound : |systemNormSq u - systemNormSq v| ≤
          2 * (R * δ) * (R * (2 * S)) := by
        have hpol : systemNormSq u - systemNormSq v = systemInner (u - v) (u + v) := by
          have hsub_eq : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
          rw [hsub_eq, systemNormSq_eq_systemInner, systemNormSq_eq_systemInner,
            systemInner_add_left, systemInner_add_right, systemInner_add_right,
            systemInner_smul_left, systemInner_smul_left, systemInner_comm v u]
          ring
        have hadd_sq : systemNormSq (u + v) ≤ 2 * systemNormSq u + 2 * systemNormSq v := by
          have hid : systemNormSq (u + v) + systemNormSq (u - v) =
              2 * systemNormSq u + 2 * systemNormSq v := by
            have hsub_eq : u - v = u + (-1 : ℝ) • v := by rw [neg_one_smul, sub_eq_add_neg]
            rw [hsub_eq, systemNormSq_eq_systemInner, systemNormSq_eq_systemInner,
              systemNormSq_eq_systemInner, systemNormSq_eq_systemInner,
              systemInner_add_left, systemInner_add_right, systemInner_add_right,
              systemInner_add_left, systemInner_add_right, systemInner_add_right,
              systemInner_smul_left, systemInner_smul_right,
              systemInner_smul_left, systemInner_smul_right, systemInner_comm v u]
            ring
          linarith [systemNormSq_nonneg (u - v)]
        have hadd_le : systemNormSq (u + v) ≤ (2 * (R * (2 * S))) ^ 2 := by
          have h1 : 2 * systemNormSq u + 2 * systemNormSq v ≤
              2 * (R * (2 * S)) ^ 2 + 2 * (R * (2 * S)) ^ 2 := by linarith
          linarith [show 2 * (R * (2 * S)) ^ 2 + 2 * (R * (2 * S)) ^ 2 =
            (2 * (R * (2 * S))) ^ 2 by ring]
        rw [hpol]
        have hcs2 : |systemInner (u - v) (u + v)| ≤
            Real.sqrt (systemNormSq (u - v)) * Real.sqrt (systemNormSq (u + v)) := by
          simp only [systemInner_def, systemNormSq_def]
          have hsum_abs :
              |((N : ℝ)⁻¹) * ∑ i : Fin N, inner ℝ ((u - v) i) ((u + v) i)| ≤
                ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u - v) i‖ * ‖(u + v) i‖ := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))]
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg N))
            exact (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ abs_real_inner_le_norm _ _)
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · simp
          · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            refine hsum_abs.trans ?_
            have hfin_cs :
                (∑ i : Fin N, ‖(u - v) i‖ * ‖(u + v) i‖) ^ 2 ≤
                  (∑ i : Fin N, ‖(u - v) i‖ ^ 2) * (∑ i : Fin N, ‖(u + v) i‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun i ↦ ‖(u - v) i‖) (fun i ↦ ‖(u + v) i‖)
            have ha_nn : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u - v) i‖ * ‖(u + v) i‖ :=
              mul_nonneg (inv_nonneg.mpr hN_pos.le)
                (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
            have hb_nn : 0 ≤ ((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u - v) i‖ ^ 2 :=
              mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            rw [← Real.sqrt_sq ha_nn, ← Real.sqrt_mul hb_nn]
            refine Real.sqrt_le_sqrt ?_
            calc
              (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u - v) i‖ * ‖(u + v) i‖) ^ 2
                = ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, ‖(u - v) i‖ * ‖(u + v) i‖) ^ 2 := by ring
              _ ≤ ((N : ℝ)⁻¹) ^ 2 *
                    ((∑ i : Fin N, ‖(u - v) i‖ ^ 2) * (∑ i : Fin N, ‖(u + v) i‖ ^ 2)) :=
                  mul_le_mul_of_nonneg_left hfin_cs (sq_nonneg _)
              _ = (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u - v) i‖ ^ 2) *
                    (((N : ℝ)⁻¹) * ∑ i : Fin N, ‖(u + v) i‖ ^ 2) := by ring
        calc
          |systemInner (u - v) (u + v)|
            ≤ Real.sqrt (systemNormSq (u - v)) * Real.sqrt (systemNormSq (u + v)) := hcs2
          _ ≤ Real.sqrt ((R * δ) ^ 2) * Real.sqrt ((2 * (R * (2 * S))) ^ 2) :=
              mul_le_mul (Real.sqrt_le_sqrt huv_sq) (Real.sqrt_le_sqrt hadd_le)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 2 * (R * δ) * (R * (2 * S)) := by
              rw [Real.sqrt_sq (mul_nonneg hR hδ), Real.sqrt_sq (by positivity)]
              ring
      linarith [show 2 * (R * δ) * (R * (2 * S)) = 4 * R ^ 2 * S * δ by ring]
    calc
      |((L : ℝ)⁻¹) * ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ₁ (X l z)) -
          ((L : ℝ)⁻¹) * ∑ l : Fin L, systemNormSq (Xdot l z - firstOrderRhs φ₂ (X l z))|
        = ((L : ℝ)⁻¹) * |∑ l : Fin L, (systemNormSq (Xdot l z - firstOrderRhs φ₁ (X l z)) -
            systemNormSq (Xdot l z - firstOrderRhs φ₂ (X l z)))| := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hL_pos.le)]
      _ ≤ ((L : ℝ)⁻¹) * ∑ l : Fin L, |systemNormSq (Xdot l z - firstOrderRhs φ₁ (X l z)) -
            systemNormSq (Xdot l z - firstOrderRhs φ₂ (X l z))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hL_pos.le)
      _ ≤ ((L : ℝ)⁻¹) * ((L : ℝ) * (4 * R ^ 2 * S * δ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hL_pos.le)
          calc
            ∑ l : Fin L, |systemNormSq (Xdot l z - firstOrderRhs φ₁ (X l z)) -
                systemNormSq (Xdot l z - firstOrderRhs φ₂ (X l z))|
              ≤ ∑ _l : Fin L, (4 * R ^ 2 * S * δ) := Finset.sum_le_sum fun l _ ↦ hterm l
            _ = (L : ℝ) * (4 * R ^ 2 * S * δ) := by simp
      _ = 4 * R ^ 2 * S * δ := inv_mul_cancel_left₀ hL_pos.ne' _

/-- Rewriting `populationLoss` as the $\mu_0$-integral of `singleTrajectoryDefect`. -/
lemma populationLoss_eq_integral_singleTrajectoryDefect {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (μ₀ : Measure Ω₀) {N d L : ℕ} (X Xdot : Fin L → Ω₀ → SystemState N d) (φ : ℝ → ℝ)
    (hint : ∀ l : Fin L,
      Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs φ (X l z))) μ₀) :
    populationLoss μ₀ X Xdot φ = ∫ z, singleTrajectoryDefect X Xdot φ z ∂μ₀ := by
  simp only [populationLoss_def, singleTrajectoryDefect, integral_const_mul]
  congr 1
  have hs_int : ∀ s : Finset (Fin L),
      Integrable (fun z ↦ ∑ i ∈ s, systemNormSq (Xdot i z - firstOrderRhs φ (X i z))) μ₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      convert (hint a).add ih using 1
      ext z
      exact Finset.sum_insert ha
  induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
  | empty => simp
  | insert l s hl ih =>
    simp only [Finset.sum_insert hl]
    rw [integral_add (hint l) (hs_int s), ih]

/-- Rewriting `empiricalLoss` over $M$ sample trajectories $\xi_1(\omega), \dots, \xi_M(\omega)$
as the sample average of `singleTrajectoryDefect`. -/
lemma empiricalLoss_eq_avg_singleTrajectoryDefect {Ω₀ Ω : Type*} {N d L M : ℕ}
    (X Xdot : Fin L → Ω₀ → SystemState N d) (ξ : Fin M → Ω → Ω₀) (φ : ℝ → ℝ) (ω : Ω) :
    empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ =
      ((M : ℝ)⁻¹) * ∑ m : Fin M, singleTrajectoryDefect X Xdot φ (ξ m ω) := by
  simp only [empiricalLoss_def, singleTrajectoryDefect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-! ### 3. Single-kernel Bennett / Bernstein ratio tail bounds -/

/-- Auxiliary ratio inequality: for $M_0 > 0$, $\mu \ge 0$, and $\varepsilon > 0$,
$\frac{3 M \varepsilon}{28 M_0} \le
\frac{(M (\mu + \varepsilon) / 2)^2}{2 (M M_0 \mu + M_0 (M (\mu + \varepsilon) / 2) / 3)}$. -/
private lemma bernstein_ratio_exponent_le {M M₀ μ ε : ℝ}
    (hM : 0 ≤ M) (hM₀ : 0 < M₀) (hμ : 0 ≤ μ) (hε : 0 < ε) :
    3 * M * ε / (28 * M₀) ≤
      (M * (μ + ε) / 2) ^ 2 / (2 * (M * M₀ * μ + M₀ * (M * (μ + ε) / 2) / 3)) := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · simp
  · have hden : 0 < 2 * (M * M₀ * μ + M₀ * (M * (μ + ε) / 2) / 3) := by positivity
    rw [div_le_div_iff₀ (by positivity) hden]
    nlinarith [sq_nonneg (M * μ), sq_nonneg (M * ε)]

/-- **One-sided upper Bernstein/Bennett ratio bound** for a single kernel $\varphi$:
for $M \ge 1$ i.i.d. trajectory samples $\xi_1, \dots, \xi_M \sim \mu_0$ and
$M_0 = (2 R S)^2 = 4 R^2 S^2 > 0$,
$\mathbb{P}\{\mathcal{E}_L(\varphi) - \mathcal{E}_{L, M}(\varphi) \ge
\frac{1}{2}(\mathcal{E}_L(\varphi) + \varepsilon)\}
  \le \exp\left(-\frac{3 M \varepsilon}{28 M_0}\right)$. -/
theorem single_kernel_bennett_one_sided_upper {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N d L M : ℕ} (hM : 1 ≤ M)
    {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀}
    (hξ_meas : ∀ m : Fin M, Measurable (ξ m))
    (hξ_law : ∀ m : Fin M, Measure.map (ξ m) P = μ₀)
    (hξ_indep : iIndepFun ξ P)
    {φ₀ φ : ℝ → ℝ} {R S ε : ℝ} (hR : 0 < R) (hS : 0 < S) (hε : 0 < ε)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hbound : ∀ r : ℝ, 0 ≤ r → r * |φ r - φ₀ r| ≤ R * (2 * S))
    (hmeas_Y : Measurable (singleTrajectoryDefect X Xdot φ))
    (hint_L : ∀ l : Fin L,
      Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs φ (X l z))) μ₀) :
    let M₀ : ℝ := (R * (2 * S)) ^ 2
    P.real {ω | (populationLoss μ₀ X Xdot φ + ε) / 2 ≤
        populationLoss μ₀ X Xdot φ -
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ} ≤
      Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := by
  dsimp only
  set M₀ : ℝ := (R * (2 * S)) ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  set μ : ℝ := populationLoss μ₀ X Xdot φ
  have hμ_nonneg : 0 ≤ μ := populationLoss_nonneg μ₀ X Xdot φ
  set Y : Ω₀ → ℝ := singleTrajectoryDefect X Xdot φ
  have hY_nonneg : ∀ z, 0 ≤ Y z := singleTrajectoryDefect_nonneg X Xdot φ
  have hY_le : ∀ z, Y z ≤ M₀ :=
    singleTrajectoryDefect_le hR.le (by positivity) hode hbound
  have hEY : ∫ z, Y z ∂μ₀ = μ :=
    (populationLoss_eq_integral_singleTrajectoryDefect μ₀ X Xdot φ hint_L).symm
  have hint_Y0 : Integrable Y μ₀ :=
    Integrable.of_bound hmeas_Y.aestronglyMeasurable M₀
      (ae_of_all μ₀ fun z ↦ by rw [Real.norm_of_nonneg (hY_nonneg z)]; exact hY_le z)
  have hμ_le : μ ≤ M₀ := by
    rw [← hEY]
    exact (integral_mono hint_Y0 (integrable_const M₀) hY_le).trans (by simp)
  -- Centered variable `W m ω = μ - Y (ξ m ω)`
  set W : Fin M → Ω → ℝ := fun m ω ↦ μ - Y (ξ m ω)
  have hW_meas : ∀ m : Fin M, Measurable (W m) := fun m ↦
    measurable_const.sub (hmeas_Y.comp (hξ_meas m))
  have hW_abs : ∀ m : Fin M, ∀ ω : Ω, |W m ω| ≤ M₀ := by
    intro m ω
    rw [abs_le]
    constructor
    · linarith [hY_le (ξ m ω), hμ_nonneg]
    · linarith [hY_nonneg (ξ m ω), hμ_le]
  have hW_memLp : ∀ m : Fin M, MemLp (W m) 2 P := fun m ↦
    MemLp.of_bound (hW_meas m).aestronglyMeasurable M₀ (ae_of_all P (hW_abs m))
  have hW_mean : ∀ m : Fin M, P[W m] = 0 := by
    intro m
    have hcomp : ∫ ω, Y (ξ m ω) ∂P = ∫ z, Y z ∂(Measure.map (ξ m) P) :=
      (integral_map (hξ_meas m).aemeasurable hmeas_Y.aestronglyMeasurable).symm
    rw [hξ_law m, hEY] at hcomp
    have hint_Y : Integrable (fun ω ↦ Y (ξ m ω)) P :=
      ((hξ_law m).symm ▸ hint_Y0).comp_measurable (hξ_meas m)
    simp only [W, integral_sub (integrable_const μ) hint_Y, integral_const, probReal_univ,
      one_smul, hcomp, sub_self]
  have hW_indep : iIndepFun W P :=
    hξ_indep.comp (fun _ z ↦ μ - Y z) (fun _ ↦ measurable_const.sub hmeas_Y)
  have hW_var : ∀ m : Fin M, ∫ ω, (W m ω) ^ 2 ∂P ≤ M₀ * μ := by
    intro m
    have hcomp : ∫ ω, (W m ω) ^ 2 ∂P = ∫ z, (μ - Y z) ^ 2 ∂μ₀ := by
      rw [← hξ_law m]
      exact (integral_map (hξ_meas m).aemeasurable
        ((measurable_const.sub hmeas_Y).pow_const 2).aestronglyMeasurable).symm
    rw [hcomp]
    have hint_Ysq : Integrable (fun z ↦ (Y z) ^ 2) μ₀ :=
      Integrable.of_bound (hmeas_Y.pow_const 2).aestronglyMeasurable (M₀ ^ 2)
        (ae_of_all μ₀ fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hY_nonneg z) (hY_le z) 2)
    have hexp_sq : ∫ z, (μ - Y z) ^ 2 ∂μ₀ = (∫ z, (Y z) ^ 2 ∂μ₀) - μ ^ 2 := by
      have hfun : (fun z ↦ (μ - Y z) ^ 2) = fun z ↦ (μ ^ 2 - 2 * μ * Y z) + (Y z) ^ 2 := by
        ext z; ring
      rw [hfun,
        integral_add (f := fun z ↦ μ ^ 2 - 2 * μ * Y z) (g := fun z ↦ (Y z) ^ 2)
          ((integrable_const (μ ^ 2)).sub (hint_Y0.const_mul (2 * μ))) hint_Ysq,
        integral_sub (f := fun _ ↦ μ ^ 2) (g := fun z ↦ 2 * μ * Y z)
          (integrable_const (μ ^ 2)) (hint_Y0.const_mul (2 * μ)),
        integral_const, probReal_univ, one_smul, integral_const_mul, hEY]
      ring
    have hYsq_le : ∫ z, (Y z) ^ 2 ∂μ₀ ≤ M₀ * μ := by
      calc
        ∫ z, (Y z) ^ 2 ∂μ₀
          ≤ ∫ z, M₀ * Y z ∂μ₀ := integral_mono hint_Ysq (hint_Y0.const_mul M₀) fun z ↦ by
              nlinarith [hY_nonneg z, hY_le z]
        _ = M₀ * μ := by rw [integral_const_mul, hEY]
    rw [hexp_sq]
    linarith [sq_nonneg μ]
  -- Rewrite event in terms of `∑ m, W m ω ≥ M * (μ + ε) / 2`
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
  set dev : ℝ := (M : ℝ) * (μ + ε) / 2
  have hdev_pos : 0 < dev := by positivity
  have hevent :
      {ω | (μ + ε) / 2 ≤ μ - empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ} ⊆
        {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [empiricalLoss_eq_avg_singleTrajectoryDefect] at hω
    have hsum_W : ∑ m ∈ Finset.univ, W m ω =
        (M : ℝ) * (μ - ((M : ℝ)⁻¹) * ∑ m : Fin M, Y (ξ m ω)) := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    rw [hsum_W]
    dsimp only [dev]
    nlinarith
  have hprob_mono :
      P.real {ω | (μ + ε) / 2 ≤
          μ - empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ} ≤
        P.real {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} :=
    measureReal_mono hevent
  set v : ℝ := ∑ m ∈ (Finset.univ : Finset (Fin M)), ∫ ω, (W m ω) ^ 2 ∂P
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (M : ℝ) * M₀ * μ := by
    calc
      v ≤ ∑ _m ∈ (Finset.univ : Finset (Fin M)), M₀ * μ :=
          Finset.sum_le_sum fun m _ ↦ hW_var m
      _ = (M : ℝ) * M₀ * μ := by simp [mul_assoc]
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hzero := hW_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun m _ ↦ hW_memLp m) hv0.symm hdev_pos
    calc
      P.real {ω | (μ + ε) / 2 ≤
          μ - empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ}
        ≤ P.real {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} := hprob_mono
      _ = 0 := hzero
      _ ≤ Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := (Real.exp_pos _).le
  · have hbennett := hW_indep.measureReal_sum_ge_le_exp_bennettRate
      (fun m _ ↦ hW_memLp m) (fun m _ ↦ hW_mean m)
      (fun m _ ↦ ae_of_all P fun ω ↦ (le_abs_self _).trans (hW_abs m ω))
      hM₀_pos hv_pos hdev_pos.le
    have hbern_rate : (M₀ * dev / v) ^ 2 / (2 * (1 + (M₀ * dev / v) / 3)) ≤
        bennettRate (M₀ * dev / v) :=
      (bernstein_rate_lt_bennettRate (by positivity)).le
    have hbern : Real.exp (-(v / M₀ ^ 2) * bennettRate (M₀ * dev / v)) ≤
        Real.exp (-dev ^ 2 / (2 * (v + M₀ * dev / 3))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hbern_rate (by positivity : 0 ≤ v / M₀ ^ 2)
      have halg : (v / M₀ ^ 2) * ((M₀ * dev / v) ^ 2 / (2 * (1 + (M₀ * dev / v) / 3))) =
          dev ^ 2 / (2 * (v + M₀ * dev / 3)) := by
        field_simp [hM₀_pos.ne', hv_pos.ne']
      rw [halg] at hmul
      linarith [show -(v / M₀ ^ 2) * bennettRate (M₀ * dev / v) =
          -((v / M₀ ^ 2) * bennettRate (M₀ * dev / v)) by ring,
        show -dev ^ 2 / (2 * (v + M₀ * dev / 3)) =
          -(dev ^ 2 / (2 * (v + M₀ * dev / 3))) by ring]
    have hexp_mono :
        Real.exp (-dev ^ 2 / (2 * (v + M₀ * dev / 3))) ≤
          Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden1 : 0 < 2 * (v + M₀ * dev / 3) := by positivity
      have hden2 : 0 < 2 * ((M : ℝ) * M₀ * μ + M₀ * dev / 3) := by positivity
      have hstep1 : -dev ^ 2 / (2 * (v + M₀ * dev / 3)) ≤
          -dev ^ 2 / (2 * ((M : ℝ) * M₀ * μ + M₀ * dev / 3)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg dev) hden1 (by linarith)
      have hstep2 := bernstein_ratio_exponent_le hM_pos.le hM₀_pos hμ_nonneg hε
      dsimp only [dev] at hstep1 hstep2 ⊢
      linarith [show -3 * (M : ℝ) * ε / (28 * M₀) = -(3 * (M : ℝ) * ε / (28 * M₀)) by ring,
        show -((M : ℝ) * (μ + ε) / 2) ^ 2 /
            (2 * ((M : ℝ) * M₀ * μ + M₀ * ((M : ℝ) * (μ + ε) / 2) / 3)) =
          -(((M : ℝ) * (μ + ε) / 2) ^ 2 /
            (2 * ((M : ℝ) * M₀ * μ + M₀ * ((M : ℝ) * (μ + ε) / 2) / 3))) by ring]
    exact hprob_mono.trans (hbennett.trans (hbern.trans hexp_mono))

/-- **One-sided lower Bernstein/Bennett ratio bound** for a single kernel $\varphi$:
$\mathbb{P}\{\mathcal{E}_{L, M}(\varphi) - \mathcal{E}_L(\varphi) \ge
\frac{1}{2}(\mathcal{E}_L(\varphi) + \varepsilon)\}
  \le \exp\left(-\frac{3 M \varepsilon}{28 M_0}\right)$. -/
theorem single_kernel_bennett_one_sided_lower {Ω₀ Ω : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω]
    {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {N d L M : ℕ} (hM : 1 ≤ M)
    {X Xdot : Fin L → Ω₀ → SystemState N d} {ξ : Fin M → Ω → Ω₀}
    (hξ_meas : ∀ m : Fin M, Measurable (ξ m))
    (hξ_law : ∀ m : Fin M, Measure.map (ξ m) P = μ₀)
    (hξ_indep : iIndepFun ξ P)
    {φ₀ φ : ℝ → ℝ} {R S ε : ℝ} (hR : 0 < R) (hS : 0 < S) (hε : 0 < ε)
    (hode : ∀ l z, Xdot l z = firstOrderRhs φ₀ (X l z))
    (hbound : ∀ r : ℝ, 0 ≤ r → r * |φ r - φ₀ r| ≤ R * (2 * S))
    (hmeas_Y : Measurable (singleTrajectoryDefect X Xdot φ))
    (hint_L : ∀ l : Fin L,
      Integrable (fun z ↦ systemNormSq (Xdot l z - firstOrderRhs φ (X l z))) μ₀) :
    let M₀ : ℝ := (R * (2 * S)) ^ 2
    P.real {ω | (populationLoss μ₀ X Xdot φ + ε) / 2 ≤
        empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ -
          populationLoss μ₀ X Xdot φ} ≤
      Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := by
  dsimp only
  set M₀ : ℝ := (R * (2 * S)) ^ 2
  have hM₀_pos : 0 < M₀ := by positivity
  set μ : ℝ := populationLoss μ₀ X Xdot φ
  have hμ_nonneg : 0 ≤ μ := populationLoss_nonneg μ₀ X Xdot φ
  set Y : Ω₀ → ℝ := singleTrajectoryDefect X Xdot φ
  have hY_nonneg : ∀ z, 0 ≤ Y z := singleTrajectoryDefect_nonneg X Xdot φ
  have hY_le : ∀ z, Y z ≤ M₀ :=
    singleTrajectoryDefect_le hR.le (by positivity) hode hbound
  have hEY : ∫ z, Y z ∂μ₀ = μ :=
    (populationLoss_eq_integral_singleTrajectoryDefect μ₀ X Xdot φ hint_L).symm
  have hint_Y0 : Integrable Y μ₀ :=
    Integrable.of_bound hmeas_Y.aestronglyMeasurable M₀
      (ae_of_all μ₀ fun z ↦ by rw [Real.norm_of_nonneg (hY_nonneg z)]; exact hY_le z)
  have hμ_le : μ ≤ M₀ := by
    rw [← hEY]
    exact (integral_mono hint_Y0 (integrable_const M₀) hY_le).trans (by simp)
  -- Centered variable `W m ω = Y (ξ m ω) - μ`
  set W : Fin M → Ω → ℝ := fun m ω ↦ Y (ξ m ω) - μ
  have hW_meas : ∀ m : Fin M, Measurable (W m) := fun m ↦
    (hmeas_Y.comp (hξ_meas m)).sub measurable_const
  have hW_abs : ∀ m : Fin M, ∀ ω : Ω, |W m ω| ≤ M₀ := by
    intro m ω
    rw [abs_le]
    constructor
    · linarith [hY_nonneg (ξ m ω), hμ_le]
    · linarith [hY_le (ξ m ω), hμ_nonneg]
  have hW_memLp : ∀ m : Fin M, MemLp (W m) 2 P := fun m ↦
    MemLp.of_bound (hW_meas m).aestronglyMeasurable M₀ (ae_of_all P (hW_abs m))
  have hW_mean : ∀ m : Fin M, P[W m] = 0 := by
    intro m
    have hcomp : ∫ ω, Y (ξ m ω) ∂P = ∫ z, Y z ∂(Measure.map (ξ m) P) :=
      (integral_map (hξ_meas m).aemeasurable hmeas_Y.aestronglyMeasurable).symm
    rw [hξ_law m, hEY] at hcomp
    have hint_Y : Integrable (fun ω ↦ Y (ξ m ω)) P :=
      ((hξ_law m).symm ▸ hint_Y0).comp_measurable (hξ_meas m)
    simp only [W, integral_sub hint_Y (integrable_const μ), integral_const, probReal_univ,
      one_smul, hcomp, sub_self]
  have hW_indep : iIndepFun W P :=
    hξ_indep.comp (fun _ z ↦ Y z - μ) (fun _ ↦ hmeas_Y.sub measurable_const)
  have hW_var : ∀ m : Fin M, ∫ ω, (W m ω) ^ 2 ∂P ≤ M₀ * μ := by
    intro m
    have hcomp : ∫ ω, (W m ω) ^ 2 ∂P = ∫ z, (Y z - μ) ^ 2 ∂μ₀ := by
      rw [← hξ_law m]
      exact (integral_map (hξ_meas m).aemeasurable
        ((hmeas_Y.sub measurable_const).pow_const 2).aestronglyMeasurable).symm
    rw [hcomp]
    have hint_Ysq : Integrable (fun z ↦ (Y z) ^ 2) μ₀ :=
      Integrable.of_bound (hmeas_Y.pow_const 2).aestronglyMeasurable (M₀ ^ 2)
        (ae_of_all μ₀ fun z ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hY_nonneg z) (hY_le z) 2)
    have hexp_sq : ∫ z, (Y z - μ) ^ 2 ∂μ₀ = (∫ z, (Y z) ^ 2 ∂μ₀) - μ ^ 2 := by
      have hfun : (fun z ↦ (Y z - μ) ^ 2) = fun z ↦ ((Y z) ^ 2 - 2 * μ * Y z) + μ ^ 2 := by
        ext z; ring
      rw [hfun,
        integral_add (f := fun z ↦ (Y z) ^ 2 - 2 * μ * Y z) (g := fun _ ↦ μ ^ 2)
          (hint_Ysq.sub (hint_Y0.const_mul (2 * μ))) (integrable_const (μ ^ 2)),
        integral_sub (f := fun z ↦ (Y z) ^ 2) (g := fun z ↦ 2 * μ * Y z)
          hint_Ysq (hint_Y0.const_mul (2 * μ)),
        integral_const, probReal_univ, one_smul, integral_const_mul, hEY]
      ring
    have hYsq_le : ∫ z, (Y z) ^ 2 ∂μ₀ ≤ M₀ * μ := by
      calc
        ∫ z, (Y z) ^ 2 ∂μ₀
          ≤ ∫ z, M₀ * Y z ∂μ₀ := integral_mono hint_Ysq (hint_Y0.const_mul M₀) fun z ↦ by
              nlinarith [hY_nonneg z, hY_le z]
        _ = M₀ * μ := by rw [integral_const_mul, hEY]
    rw [hexp_sq]
    linarith [sq_nonneg μ]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hM)
  set dev : ℝ := (M : ℝ) * (μ + ε) / 2
  have hdev_pos : 0 < dev := by positivity
  have hevent :
      {ω | (μ + ε) / 2 ≤ empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ - μ} ⊆
        {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [empiricalLoss_eq_avg_singleTrajectoryDefect] at hω
    have hsum_W : ∑ m ∈ Finset.univ, W m ω =
        (M : ℝ) * (((M : ℝ)⁻¹) * ∑ m : Fin M, Y (ξ m ω) - μ) := by
      simp only [W, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    rw [hsum_W]
    dsimp only [dev]
    nlinarith
  have hprob_mono :
      P.real {ω | (μ + ε) / 2 ≤
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ - μ} ≤
        P.real {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} :=
    measureReal_mono hevent
  set v : ℝ := ∑ m ∈ (Finset.univ : Finset (Fin M)), ∫ ω, (W m ω) ^ 2 ∂P
  have hv_nonneg : 0 ≤ v := Finset.sum_nonneg fun m _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_le : v ≤ (M : ℝ) * M₀ * μ := by
    calc
      v ≤ ∑ _m ∈ (Finset.univ : Finset (Fin M)), M₀ * μ :=
          Finset.sum_le_sum fun m _ ↦ hW_var m
      _ = (M : ℝ) * M₀ * μ := by simp [mul_assoc]
  rcases hv_nonneg.eq_or_lt with hv0 | hv_pos
  · have hzero := hW_indep.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero
      (fun m _ ↦ hW_memLp m) hv0.symm hdev_pos
    calc
      P.real {ω | (μ + ε) / 2 ≤
          empiricalLoss (fun l m ↦ X l (ξ m ω)) (fun l m ↦ Xdot l (ξ m ω)) φ - μ}
        ≤ P.real {ω | dev ≤ ∑ m ∈ Finset.univ, W m ω} := hprob_mono
      _ = 0 := hzero
      _ ≤ Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := (Real.exp_pos _).le
  · have hbennett := hW_indep.measureReal_sum_ge_le_exp_bennettRate
      (fun m _ ↦ hW_memLp m) (fun m _ ↦ hW_mean m)
      (fun m _ ↦ ae_of_all P fun ω ↦ (le_abs_self _).trans (hW_abs m ω))
      hM₀_pos hv_pos hdev_pos.le
    have hbern_rate : (M₀ * dev / v) ^ 2 / (2 * (1 + (M₀ * dev / v) / 3)) ≤
        bennettRate (M₀ * dev / v) :=
      (bernstein_rate_lt_bennettRate (by positivity)).le
    have hbern : Real.exp (-(v / M₀ ^ 2) * bennettRate (M₀ * dev / v)) ≤
        Real.exp (-dev ^ 2 / (2 * (v + M₀ * dev / 3))) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hbern_rate (by positivity : 0 ≤ v / M₀ ^ 2)
      have halg : (v / M₀ ^ 2) * ((M₀ * dev / v) ^ 2 / (2 * (1 + (M₀ * dev / v) / 3))) =
          dev ^ 2 / (2 * (v + M₀ * dev / 3)) := by
        field_simp [hM₀_pos.ne', hv_pos.ne']
      rw [halg] at hmul
      linarith [show -(v / M₀ ^ 2) * bennettRate (M₀ * dev / v) =
          -((v / M₀ ^ 2) * bennettRate (M₀ * dev / v)) by ring,
        show -dev ^ 2 / (2 * (v + M₀ * dev / 3)) =
          -(dev ^ 2 / (2 * (v + M₀ * dev / 3))) by ring]
    have hexp_mono :
        Real.exp (-dev ^ 2 / (2 * (v + M₀ * dev / 3))) ≤
          Real.exp (-3 * (M : ℝ) * ε / (28 * M₀)) := by
      refine Real.exp_le_exp.mpr ?_
      have hden1 : 0 < 2 * (v + M₀ * dev / 3) := by positivity
      have hden2 : 0 < 2 * ((M : ℝ) * M₀ * μ + M₀ * dev / 3) := by positivity
      have hstep1 : -dev ^ 2 / (2 * (v + M₀ * dev / 3)) ≤
          -dev ^ 2 / (2 * ((M : ℝ) * M₀ * μ + M₀ * dev / 3)) := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sq_nonneg dev) hden1 (by linarith)
      have hstep2 := bernstein_ratio_exponent_le hM_pos.le hM₀_pos hμ_nonneg hε
      dsimp only [dev] at hstep1 hstep2 ⊢
      linarith [show -3 * (M : ℝ) * ε / (28 * M₀) = -(3 * (M : ℝ) * ε / (28 * M₀)) by ring,
        show -((M : ℝ) * (μ + ε) / 2) ^ 2 /
            (2 * ((M : ℝ) * M₀ * μ + M₀ * ((M : ℝ) * (μ + ε) / 2) / 3)) =
          -(((M : ℝ) * (μ + ε) / 2) ^ 2 /
            (2 * ((M : ℝ) * M₀ * μ + M₀ * ((M : ℝ) * (μ + ε) / 2) / 3))) by ring]
    exact hprob_mono.trans (hbennett.trans (hbern.trans hexp_mono))

end Papers.arxiv_2311_00875
