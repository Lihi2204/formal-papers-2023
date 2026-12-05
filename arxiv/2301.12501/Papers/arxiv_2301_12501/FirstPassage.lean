module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Angelani and R. Garra,
"G-fractional diffusion on bounded domains in $\mathbb{R}^d$", arXiv:2301.12501 (v1),
https://arxiv.org/abs/2301.12501 (Fractal Fract. 2023, 7, 235). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_12501/README.md.
-/

public import Papers.arxiv_2301_12501.DirichletEvolution

import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Survival Probability, First-Passage Time Distribution, and Mean First-Passage Time

Formalizes the survival probability $\mathbb{P}(t) = \int_\Omega u(\mathbf{r}, t)\,d\mathbf{r}$,
spatial mode integrals $\Phi_n = \int_\Omega \phi_n(\mathbf{r})\,d\mathbf{r}$, first-passage time
distribution (FPTD) $\varphi(t) = -\frac{d\mathbb{P}}{dt}(t)$, and mean first-passage time (MFPT)
$\tau = \int_0^\infty t\,\varphi(t)\,dt$ for $g$-fractional diffusion on bounded open domains in
$\mathbb{R}^{d+1}$ (`arXiv:2301.12501v1`, Section 3). Proves asymptotic extinction
$\lim_{t \to \infty} \mathbb{P}(t) = 0$ when $g(t) \to +\infty$, the exact modal series
representation of $\varphi(t)$, the long-time asymptotic
$\varphi(t) \sim -(D \Gamma(-\alpha))^{-1} g'(t) g(t)^{-(\alpha + 1)}
\sum_n u_{0, n} \Phi_n / \lambda_n$,
and the exact threshold $\beta > 1/\alpha$ for finite MFPT under power-law scales $g(t) = t^\beta$.

## Main declarations

* `Papers.arxiv_2301_12501.modeIntegral`, `Papers.arxiv_2301_12501.survivalProb`,
  `Papers.arxiv_2301_12501.fptd`, `Papers.arxiv_2301_12501.mfpt`: spatial mode integrals,
  survival probability, FPTD, and MFPT.
* `Papers.arxiv_2301_12501.tendsto_survivalProb_zero_atTop`: asymptotic absorption
  $\lim_{t \to \infty} \mathbb{P}(t) = 0$ whenever $\lim_{t \to \infty} g(t) = +\infty$.
* `Papers.arxiv_2301_12501.hasDerivAt_survivalProb`, `Papers.arxiv_2301_12501.fptd_eq_tsum`:
  term-by-term differentiability of $\mathbb{P}(t)$ and the exact modal series for $\varphi(t)$.
* `Papers.arxiv_2301_12501.tendsto_fptd_div_atTop`: long-time asymptotic scaling of $\varphi(t)$
  as $t \to \infty$ when $g(t) \to +\infty$.
* `Papers.arxiv_2301_12501.integrableOn_mul_fptd_Ioi`,
  `Papers.arxiv_2301_12501.not_integrableOn_mul_fptd_Ioi_of_liminf_pos`,
  `Papers.arxiv_2301_12501.integrableOn_mul_fptd_max_rpow_iff`: finite vs. divergent MFPT
  criteria and the exact power-law threshold $\beta > 1/\alpha$ for $g(t) = t^\beta$.

## Source correspondence

* Section 3 (`Angelani_Garra.tex`, lines 149–211): `modeIntegral`,
  `summable_abs_inner_mul_modeIntegral`, `survivalProb`, `hasSum_survivalProb`,
  `survivalProb_eq_tsum`, `survivalProb_zero`, `tendsto_survivalProb_zero_atTop`, `fptd`,
  `hasDerivAt_survivalProb`, `fptd_eq_tsum`, `tendsto_fptd_div_atTop`, `mfpt`,
  `integrableOn_mul_fptd_Ioi`, `not_integrableOn_mul_fptd_Ioi_of_liminf_pos`,
  `integrableOn_mul_fptd_max_rpow_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12501

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Spatial Mode Integrals and Survival Probability -/

/-- Spatial integral $\Phi(\varphi) = \int_\Omega \varphi(x)\,dx$ of an $L^2(\Omega)$ profile over
an open domain $\Omega \subseteq \mathbb{R}^\iota$ (`Angelani_Garra.tex`, Eq. (3.5)
`\label{Phi}`). -/
def modeIntegral {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    (φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ ι)), φ x

/-- Definitional unfolding of `Papers.arxiv_2301_12501.modeIntegral`. -/
lemma modeIntegral_def {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    (φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    modeIntegral φ = ∫ x in (Omega : Set (EuclideanSpace ℝ ι)), φ x := by
  rw [modeIntegral]

private lemma isFiniteMeasure_restrict_of_isBounded {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) := by
  obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ ι)
  exact isFiniteMeasure_restrict.mpr ((measure_mono hR).trans_lt measure_ball_lt_top).ne

private lemma modeIntegral_eq_inner_const_one {ι : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    [IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))]
    (φ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    modeIntegral φ = ⟪φ, Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) 1⟫_ℝ := by
  rw [modeIntegral_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) (1 : ℝ)]
    with x hx
  rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, one_mul]

/-- Absolute summability of $|u_{0, k} \Phi_k| = |\langle e_k, u_0 \rangle \int_\Omega e_k|$ on a
bounded open domain $\Omega$, for every Hilbert basis $(e_k)_{k \in \mathrm{idx}}$ of $L^2(\Omega)$
and initial profile $u_0 \in L^2(\Omega)$. -/
theorem summable_abs_inner_mul_modeIntegral {ι idx : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    (basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    Summable fun k : idx ↦ |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  let oneLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) 1
  have hsum_sq : Summable fun k : idx ↦ (‖⟪basis k, u₀⟫_ℝ‖ ^ 2 + ‖⟪basis k, oneLp⟫_ℝ‖ ^ 2) / 2 :=
    ((basis.orthonormal.inner_products_summable u₀).add
      (basis.orthonormal.inner_products_summable oneLp)).div_const 2
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsum_sq
  have hmode : modeIntegral (basis k) = ⟪basis k, oneLp⟫_ℝ := modeIntegral_eq_inner_const_one _
  rw [hmode, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hsq : 0 ≤ (|⟪basis k, u₀⟫_ℝ| - |⟪basis k, oneLp⟫_ℝ|) ^ 2 := sq_nonneg _
  linarith

/-- **Survival probability** $\mathbb{P}(t) = \int_\Omega u(x, t)\,dx$ (`Angelani_Garra.tex`, Eq.
(3.2) `\label{SP}`) for $g$-fractional diffusion on an open domain
$\Omega \subseteq \mathbb{R}^{d+1}$ with absorbing boundary conditions. -/
def survivalProb {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ)
    (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    dirichletGFractionalEvolution Omega α D g u₀ t x

/-- Definitional unfolding of `Papers.arxiv_2301_12501.survivalProb`. -/
lemma survivalProb_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ)
    (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) :
    survivalProb Omega α D g u₀ t =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        dirichletGFractionalEvolution Omega α D g u₀ t x := by
  rw [survivalProb]

/-- Unconditional modal series expansion of the survival probability $\mathbb{P}(t)$ in any weak
$H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis `(basis, κ)`:
$\mathbb{P}(t) = \sum_k u_{0, k} \Phi_k E_\alpha(-\kappa_k D g(t)^\alpha)$. -/
theorem hasSum_survivalProb {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : idx ↦
        ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLefflerOne α (-(κ k * D * g t ^ α)))
      (survivalProb Omega α D g u₀ t) := by
  let _ : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  let oneLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) 1
  have hsurv : survivalProb Omega α D g u₀ t =
      ⟪oneLp, dirichletGFractionalEvolution Omega α D g u₀ t⟫_ℝ := by
    rw [survivalProb_def, ← modeIntegral_def, modeIntegral_eq_inner_const_one, real_inner_comm]
  rw [hsurv]
  refine ((innerSL ℝ oneLp).hasSum
    (hasSum_dirichletGFractionalEvolution hOmega hOmega_nonempty hb hα0 hα1 hD hgt u₀)).congr_fun
    fun k ↦ ?_
  have hmode : ⟪oneLp, basis k⟫_ℝ = modeIntegral (basis k) := by
    rw [real_inner_comm, modeIntegral_eq_inner_const_one]
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_smul_right, hmode]
  ring

/-- `tsum` modal series representation of `survivalProb` in any weak $H^1_0(\Omega)$ Dirichlet
Laplacian eigenbasis `(basis, κ)`. -/
theorem survivalProb_eq_tsum {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    survivalProb Omega α D g u₀ t =
      ∑' k : idx, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) :=
  (hasSum_survivalProb hOmega hOmega_nonempty hb hα0 hα1 hD hgt u₀).tsum_eq.symm

@[simp]
theorem survivalProb_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hg0 : g 0 = 0)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    survivalProb Omega α D g u₀ 0 =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), u₀ x := by
  rw [survivalProb_def, dirichletGFractionalEvolution_zero hOmega hOmega_nonempty hα0 hα1 hD hg0]

/-- **Certainty of absorption for unbounded scales** (`Angelani_Garra.tex`, lines 161–165):
whenever $0 < \alpha \le 1$, $D > 0$, $g$ is an admissible scale with $\lim_{t \to \infty} g(t) =
+\infty$, and $\Omega \subseteq \mathbb{R}^{d+1}$ is nonempty and bounded, the survival probability
vanishes asymptotically: $\lim_{t \to \infty} \mathbb{P}(t) = 0$. -/
theorem tendsto_survivalProb_zero_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D)
    (hg : IsAdmissibleScale g) (hg_top : Tendsto g atTop atTop)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (survivalProb Omega α D g u₀) atTop (𝓝 0) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ0 (hκ_mono (Nat.zero_le k))
  let F : ℕ → ℝ → ℝ := fun k t ↦
    ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
      Real.mittagLefflerOne α (-(κ k * D * g t ^ α))
  let bound : ℕ → ℝ := fun k ↦ |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|
  have hbound : Summable bound := summable_abs_inner_mul_modeIntegral hOmega basis u₀
  have hlim : Tendsto (fun t ↦ ∑' k : ℕ, F k t) atTop (𝓝 (∑' k : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_) ?_
    · obtain ⟨C, _, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
        (by linarith : α < 2) 1
      have harg_top : Tendsto (fun t ↦ κ k * D * g t ^ α) atTop atTop :=
        ((tendsto_rpow_atTop hα0).comp hg_top).const_mul_atTop (mul_pos (hκ_pos k) hD)
      have hml_zero : Tendsto (fun t ↦ Real.mittagLefflerOne α (-(κ k * D * g t ^ α)))
          atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          ((tendsto_const_nhds (x := C)).div_atTop
            (harg_top.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [sub_zero, Real.norm_eq_abs, Real.mittagLefflerOne_def]
        have hξ : 0 ≤ κ k * D * g t ^ α :=
          mul_nonneg (mul_nonneg (hκ_pos k).le hD.le)
            (Real.rpow_nonneg (hg.nonneg_of_nonneg ht.le) α)
        simpa [add_comm] using hml_bd (κ k * D * g t ^ α) hξ
      simpa [F] using hml_zero.const_mul (⟪basis k, u₀⟫_ℝ * modeIntegral (basis k))
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht k
      have hξ : 0 ≤ κ k * D * g t ^ α :=
        mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg (hg.nonneg_of_nonneg ht.le) α)
      have hpos : 0 < Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) := by
        rw [Real.mittagLefflerOne_def]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hξ
      have hle1 : Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) ≤ 1 := by
        rw [Real.mittagLefflerOne_def]
        have := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1 hξ
        rwa [Real.Gamma_one, inv_one] at this
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
      exact mul_le_of_le_one_right (abs_nonneg _) hle1
  rw [tsum_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  exact (survivalProb_eq_tsum hOmega hOmega_nonempty hb hα0 hα1 hD.le
    (hg.nonneg_of_nonneg ht.le) u₀).symm

/-! ### Section 2: First-Passage Time Distribution (FPTD) and Long-Time Asymptotics -/

/-- **First-passage time distribution (FPTD)** $\varphi(t) = -\frac{d\mathbb{P}}{dt}(t)$
(`Angelani_Garra.tex`, Eq. (3.1) `\label{FPTD}`). -/
def fptd {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) : ℝ :=
  -deriv (survivalProb Omega α D g u₀) t

/-- Definitional unfolding of `Papers.arxiv_2301_12501.fptd`. -/
lemma fptd_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) :
    fptd Omega α D g u₀ t = -deriv (survivalProb Omega α D g u₀) t := by
  rw [fptd]

/-- **Mean first-passage time (MFPT)** $\tau = \int_0^\infty t\,\varphi(t)\,dt$
(`Angelani_Garra.tex`, Eq. (3.3) `\label{MFPT}`). -/
def mfpt {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t * fptd Omega α D g u₀ t

/-- Definitional unfolding of `Papers.arxiv_2301_12501.mfpt`. -/
lemma mfpt_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))) (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    mfpt Omega α D g u₀ = ∫ t in Ioi (0 : ℝ), t * fptd Omega α D g u₀ t := by
  rw [mfpt]

/-- **Exact term-by-term derivative of the survival probability** (`Angelani_Garra.tex`, Eqs.
(3.4)–(3.6) `\label{FPTD1}`): in any weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis
`(basis, κ)` with positive spectral gap $\kappa_k \ge \kappa_0 > 0$, $\mathbb{P}(t)$ is
differentiable for every $t > 0$ with
$\mathbb{P}'(t) = -D g'(t) g(t)^{\alpha - 1} \sum_k \kappa_k u_{0, k} \Phi_k
E_{\alpha, \alpha}(-\kappa_k D g(t)^\alpha)$. -/
theorem hasDerivAt_survivalProb {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasDerivAt (survivalProb Omega α D g u₀)
      (-D * deriv g t * g t ^ (α - 1) *
        ∑' k : idx, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))) t := by
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ₀ (hκ_ge k)
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  let term : idx → ℝ → ℝ := fun k s ↦
    ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
      Real.mittagLefflerOne α (-(κ k * D * g s ^ α))
  let dterm : idx → ℝ → ℝ := fun k s ↦
    -D * deriv g s * g s ^ (α - 1) *
      (κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLeffler α α (-(κ k * D * g s ^ α)))
  have hdterm_eval : ∀ k, ∀ s > 0, HasDerivAt (term k) (dterm k s) s := by
    intro k s hs
    have hd := Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 (κ k * D)
      (hg.pos_of_pos hs) (hg.hasDerivAt hs)
    exact (hd.const_mul (⟪basis k, u₀⟫_ℝ * modeIntegral (basis k))).congr_deriv (by
      dsimp only [dterm]; ring)
  obtain ⟨a, b, ha0, hst, _⟩ : ∃ a b : ℝ, 0 < a ∧ t ∈ Ioo a b ∧ a < b :=
    ⟨t / 2, t + 1, half_pos ht, ⟨half_lt_self ht, lt_add_one t⟩, by linarith⟩
  obtain ⟨M_dg, hM_dg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_deriv.mono fun r hr ↦ lt_of_lt_of_le ha0 hr.1)
  let B₀ : ℝ := max M_dg 0 * g a ^ (α - 1) * (C_ml / g a ^ α)
  let bound : idx → ℝ := fun k ↦ B₀ * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|
  have hbound : Summable bound :=
    (summable_abs_inner_mul_modeIntegral hOmega basis u₀).mul_left B₀
  have hdom : ∀ (k : idx) (y : ℝ), y ∈ Ioo a b → ‖dterm k y‖ ≤ bound k := by
    intro k y hy
    have hy0 : 0 < y := lt_trans ha0 hy.1
    have hgy : 0 < g y := hg.pos_of_pos hy0
    have hga : 0 < g a := hg.pos_of_pos ha0
    have hga_le : g a ≤ g y :=
      hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr ha0.le) (mem_Ici.mpr hy0.le) hy.1.le
    have hgy_rpow : g y ^ (α - 1) ≤ g a ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos hga hga_le (by linarith)
    have hdg_bd : deriv g y ≤ max M_dg 0 :=
      (le_abs_self _).trans ((hM_dg y (Ioo_subset_Icc_self hy)).trans (le_max_left _ _))
    have hξ : 0 ≤ κ k * D * g y ^ α :=
      mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgy.le α)
    have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * g y ^ α)) :=
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le
    have hml_le : Real.mittagLeffler α α (-(κ k * D * g y ^ α)) ≤
        C_ml / (1 + κ k * D * g y ^ α) := by
      have h1 := hml_sq (κ k * D * g y ^ α) hξ
      rw [abs_of_nonneg hml_nn] at h1
      have hden1 : 1 ≤ 1 + κ k * D * g y ^ α := by linarith
      exact h1.trans (div_le_div_of_nonneg_left hC_ml.le (by positivity)
        (by nlinarith))
    have hκ_ml : D * (κ k * Real.mittagLeffler α α (-(κ k * D * g y ^ α))) ≤ C_ml / g a ^ α := by
      have hden_pos : 0 < 1 + κ k * D * g y ^ α := by positivity
      calc D * (κ k * Real.mittagLeffler α α (-(κ k * D * g y ^ α)))
          ≤ D * (κ k * (C_ml / (1 + κ k * D * g y ^ α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hml_le (hκ_pos k).le) hD.le
        _ = C_ml * ((κ k * D * g y ^ α) / (1 + κ k * D * g y ^ α)) / g y ^ α := by
            have : 0 < g y ^ α := Real.rpow_pos_of_pos hgy α
            field_simp [this.ne', hden_pos.ne']
        _ ≤ C_ml * 1 / g y ^ α := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC_ml.le)
              (Real.rpow_nonneg hgy.le α)
            exact (div_le_one hden_pos).mpr (by linarith)
        _ ≤ C_ml / g a ^ α := by
            rw [mul_one]
            exact div_le_div_of_nonneg_left hC_ml.le (Real.rpow_pos_of_pos hga α)
              (Real.rpow_le_rpow hga.le hga_le hα0.le)
    rw [Real.norm_eq_abs]
    dsimp only [dterm, bound, B₀]
    rw [abs_mul, abs_mul, abs_mul (-D), abs_neg, abs_of_pos hD, abs_of_pos (hg.2.2.2 y hy0),
      abs_of_pos (Real.rpow_pos_of_pos hgy _), abs_mul, mul_assoc (κ k), abs_mul (κ k),
      abs_of_pos (hκ_pos k), abs_of_nonneg hml_nn]
    calc D * deriv g y * g y ^ (α - 1) *
            (κ k * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| *
              Real.mittagLeffler α α (-(κ k * D * g y ^ α)))
        = (deriv g y * g y ^ (α - 1) *
            (D * (κ k * Real.mittagLeffler α α (-(κ k * D * g y ^ α))))) *
            |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
      _ ≤ (max M_dg 0 * g a ^ (α - 1) * (C_ml / g a ^ α)) *
            |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by
          have := hg.2.2.2 y hy0
          have := Real.rpow_pos_of_pos hga α
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul hdg_bd hgy_rpow (Real.rpow_nonneg hgy.le _)
              (le_max_right _ _)) hκ_ml (mul_nonneg hD.le (mul_nonneg (hκ_pos k).le hml_nn))
              (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hga.le _)))
            (abs_nonneg _)
  have h0_sum : Summable (fun k ↦ term k t) :=
    (hasSum_survivalProb hOmega hOmega_nonempty hb hα0 hα1.le hD.le
      (hg.pos_of_pos ht).le u₀).summable
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo isPreconnected_Ioo
    (fun k y hy ↦ hdterm_eval k y (lt_trans ha0 hy.1)) hdom hst h0_sum hst
  have htsum_pull : ∑' k : idx, dterm k t =
      -D * deriv g t * g t ^ (α - 1) *
        ∑' k : idx, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α)) := by
    rw [← tsum_mul_left]
  rw [htsum_pull] at hd_tsum
  refine hd_tsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  exact survivalProb_eq_tsum hOmega hOmega_nonempty hb hα0 hα1.le hD.le
    (hg.pos_of_pos hr).le u₀

/-- **Exact modal series expansion of the FPTD** (`Angelani_Garra.tex`, Eq. (3.6) `\label{FPTD1}`):
$\varphi(t) = D g'(t) g(t)^{\alpha - 1} \sum_k \kappa_k u_{0, k} \Phi_k
E_{\alpha, \alpha}(-\kappa_k D g(t)^\alpha)$. -/
theorem fptd_eq_tsum {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    fptd Omega α D g u₀ t =
      D * deriv g t * g t ^ (α - 1) *
        ∑' k : idx, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α)) := by
  rw [fptd_def, (hasDerivAt_survivalProb hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1 hD ht hg
    hg_deriv u₀).deriv]
  ring

/-- **Long-time asymptotic scaling of the FPTD** (`Angelani_Garra.tex`, Eq. (3.8)
`\label{FPTDasy}`): for $0 < \alpha < 1$, $D > 0$, and an admissible scale $g$ with $g'$ continuous
on $(0, \infty)$ and $\lim_{t \to \infty} g(t) = +\infty$,
$\lim_{t \to \infty} \frac{\varphi(t)}{g'(t) g(t)^{-(\alpha + 1)}} =
-\frac{1}{D \Gamma(-\alpha)} \sum_{k=0}^\infty \frac{u_{0, k} \Phi_k}{\kappa_k}$. -/
theorem tendsto_fptd_div_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_top : Tendsto g atTop atTop)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (fun t ↦ fptd Omega α D g u₀ t / (deriv g t * g t ^ (-(α + 1)))) atTop
      (𝓝 (-(D * Real.Gamma (-α))⁻¹ *
        ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k)) := by
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ₀ (hκ_ge k)
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  let F : ℕ → ℝ → ℝ := fun k t ↦
    (⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / (D * κ k)) *
      ((κ k * D * g t ^ α) ^ 2 * Real.mittagLeffler α α (-(κ k * D * g t ^ α)))
  let L : ℕ → ℝ := fun k ↦
    (⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / (D * κ k)) * (-(Real.Gamma (-α))⁻¹)
  let bound : ℕ → ℝ := fun k ↦ (C_ml / (D * κ₀)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|
  have hbound : Summable bound :=
    (summable_abs_inner_mul_modeIntegral hOmega basis u₀).mul_left (C_ml / (D * κ₀))
  have hlim : Tendsto (fun t ↦ ∑' k : ℕ, F k t) atTop (𝓝 (∑' k : ℕ, L k)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_) ?_
    · have harg_top : Tendsto (fun t ↦ κ k * D * g t ^ α) atTop atTop :=
        ((tendsto_rpow_atTop hα0).comp hg_top).const_mul_atTop (mul_pos (hκ_pos k) hD)
      exact ((Real.tendsto_sq_mul_mittagLeffler_self_neg_atTop hα0 hα1).comp harg_top).const_mul _
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht k
      have hξ : 0 ≤ κ k * D * g t ^ α :=
        mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg (hg.nonneg_of_nonneg ht.le) α)
      have hsq_le : |(κ k * D * g t ^ α) ^ 2 *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))| ≤ C_ml := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        calc (κ k * D * g t ^ α) ^ 2 * |Real.mittagLeffler α α (-(κ k * D * g t ^ α))|
            ≤ (κ k * D * g t ^ α) ^ 2 * (C_ml / (1 + κ k * D * g t ^ α) ^ 2) :=
              mul_le_mul_of_nonneg_left (hml_sq (κ k * D * g t ^ α) hξ) (sq_nonneg _)
          _ = C_ml * ((κ k * D * g t ^ α) ^ 2 / (1 + κ k * D * g t ^ α) ^ 2) := by ring
          _ ≤ C_ml * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ hC_ml.le
              exact (div_le_one (by positivity)).mpr (by nlinarith)
          _ = C_ml := mul_one _
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (mul_pos hD (hκ_pos k))]
      calc |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| / (D * κ k) *
              |(κ k * D * g t ^ α) ^ 2 * Real.mittagLeffler α α (-(κ k * D * g t ^ α))|
          ≤ |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| / (D * κ₀) * C_ml := by
            refine mul_le_mul
              (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hD hκ₀)
                (mul_le_mul_of_nonneg_left (hκ_ge k) hD.le))
              hsq_le (abs_nonneg _) (div_nonneg (abs_nonneg _) (mul_pos hD hκ₀).le)
        _ = (C_ml / (D * κ₀)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
  have hL_eq : ∑' k : ℕ, L k =
      -(D * Real.Gamma (-α))⁻¹ *
        ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp only [L]
    rw [mul_inv, neg_mul, mul_neg]
    ring
  rw [hL_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hgt : 0 < g t := hg.pos_of_pos ht
  have hdg : deriv g t ≠ 0 := (hg.2.2.2 t ht).ne'
  have hrpow_ne : g t ^ (-(α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hgt _).ne'
  have hdiv : (D * deriv g t * g t ^ (α - 1) *
      ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLeffler α α (-(κ k * D * g t ^ α))) /
      (deriv g t * g t ^ (-(α + 1))) =
      ((D * deriv g t * g t ^ (α - 1)) / (deriv g t * g t ^ (-(α + 1)))) *
        ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α)) :=
    mul_div_right_comm _ _ _
  rw [fptd_eq_tsum hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1 hD ht hg hg_deriv u₀,
    hdiv, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  dsimp only [F]
  have hκ_ne : κ k ≠ 0 := (hκ_pos k).ne'
  have hpow : g t ^ (α - 1) / g t ^ (-(α + 1)) = (g t ^ α) ^ 2 := by
    rw [← Real.rpow_sub hgt, ← Real.rpow_natCast, ← Real.rpow_mul hgt.le]
    congr 1
    ring
  calc (⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / (D * κ k)) *
          ((κ k * D * g t ^ α) ^ 2 * Real.mittagLeffler α α (-(κ k * D * g t ^ α)))
    _ = (D * deriv g t * g t ^ (α - 1) / (deriv g t * g t ^ (-(α + 1)))) *
          (κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g t ^ α))) := by
        field_simp [hdg, hrpow_ne]
        rw [← hpow]
        field_simp [hrpow_ne]

/-! ### Section 3: Finite vs. Divergent Mean First-Passage Time Criteria -/

/-- Global quadratic-decay upper bound $|\varphi(t)| \le C_0 g'(t) g(t)^{-(\alpha + 1)}$ for all
$t > 0$ (`Angelani_Garra.tex`, Eq. (3.8)). -/
theorem exists_const_abs_fptd_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ∃ C₀ ≥ 0, ∀ t > 0, |fptd Omega α D g u₀ t| ≤ C₀ * (deriv g t * g t ^ (-(α + 1))) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ0 (hκ_ge k)
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  have hS_sum : Summable fun k : ℕ ↦ |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
    summable_abs_inner_mul_modeIntegral hOmega basis u₀
  generalize hS_def : (∑' k : ℕ, |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|) = S_abs
  have hS_nn : 0 ≤ S_abs := hS_def ▸ tsum_nonneg fun _ ↦ abs_nonneg _
  refine ⟨(C_ml / (D * κ 0)) * S_abs,
    mul_nonneg (div_nonneg hC_ml.le (mul_pos hD hκ0).le) hS_nn,
    fun t ht ↦ ?_⟩
  have hgt : 0 < g t := hg.pos_of_pos ht
  rw [fptd_eq_tsum hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD ht hg hg_deriv u₀, abs_mul,
    abs_of_pos (mul_pos (mul_pos hD (hg.2.2.2 t ht)) (Real.rpow_pos_of_pos hgt _))]
  have hseries_le :
      |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLeffler α α (-(κ k * D * g t ^ α))| ≤
      (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) * S_abs := by
    have hdom_sum : Summable fun k : ℕ ↦
        (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
      hS_sum.mul_left _
    have hterm_le : ∀ k : ℕ,
        ‖κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))‖ ≤
        (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by
      intro k
      have hξ : 0 ≤ κ k * D * g t ^ α :=
        mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgt.le α)
      have hml_le : Real.mittagLeffler α α (-(κ k * D * g t ^ α)) ≤
          C_ml / (κ k * D * g t ^ α) ^ 2 := by
        have h1' := hml_sq (κ k * D * g t ^ α) hξ
        rw [abs_of_nonneg (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le] at h1'
        have hpos_arg : 0 < κ k * D * g t ^ α :=
          mul_pos (mul_pos (hκ_pos k) hD) (Real.rpow_pos_of_pos hgt α)
        exact h1'.trans (div_le_div_of_nonneg_left hC_ml.le (pow_pos hpos_arg 2) (by nlinarith))
      rw [Real.norm_eq_abs, abs_mul, mul_assoc (κ k), abs_mul (κ k), abs_of_pos (hκ_pos k),
        abs_of_nonneg (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le]
      have hfac_le : κ k * Real.mittagLeffler α α (-(κ k * D * g t ^ α)) ≤
          C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α)) := by
        calc κ k * Real.mittagLeffler α α (-(κ k * D * g t ^ α))
            ≤ κ k * (C_ml / (κ k * D * g t ^ α) ^ 2) :=
              mul_le_mul_of_nonneg_left hml_le (hκ_pos k).le
          _ = C_ml / (D ^ 2 * κ k * g t ^ (2 * α)) := by
              have h2a : (g t ^ α) ^ 2 = g t ^ (2 * α) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hgt.le]; congr 1; ring
              rw [mul_pow, mul_pow, h2a]
              have hsq_eq : (κ k) ^ 2 * D ^ 2 * g t ^ (2 * α) =
                  κ k * (D ^ 2 * κ k * g t ^ (2 * α)) := by ring
              rw [hsq_eq, ← mul_div_assoc, mul_div_mul_left _ _ (hκ_pos k).ne']
          _ ≤ C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α)) := by
              refine div_le_div_of_nonneg_left hC_ml.le (by positivity) ?_
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hκ_ge k) (sq_nonneg D))
                (Real.rpow_nonneg hgt.le _)
      calc κ k * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| *
              Real.mittagLeffler α α (-(κ k * D * g t ^ α))
          = (κ k * Real.mittagLeffler α α (-(κ k * D * g t ^ α))) *
              |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
        _ ≤ (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) *
              |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
            mul_le_mul_of_nonneg_right hfac_le (abs_nonneg _)
    have hsum_norm : Summable fun k : ℕ ↦
        ‖κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_sum
    calc |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g t ^ α))|
        ≤ ∑' k : ℕ, ‖κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g t ^ α))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) *
            |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
          hsum_norm.tsum_le_tsum hterm_le hdom_sum
      _ = (C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) * S_abs := by rw [tsum_mul_left, hS_def]
  calc D * deriv g t * g t ^ (α - 1) *
          |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g t ^ α))|
      ≤ (D * deriv g t * g t ^ (α - 1)) * ((C_ml / (D ^ 2 * κ 0 * g t ^ (2 * α))) * S_abs) := by
        have := hg.2.2.2 t ht
        exact mul_le_mul_of_nonneg_left hseries_le (by positivity)
    _ = ((C_ml / (D * κ 0)) * S_abs) * (deriv g t * g t ^ (-(α + 1))) := by
        have hpow : g t ^ (α - 1) * (g t ^ (2 * α))⁻¹ = g t ^ (-(α + 1)) := by
          rw [← div_eq_mul_inv, ← Real.rpow_sub hgt]; congr 1; ring
        have hden_fac : D ^ 2 * κ 0 * g t ^ (2 * α) = D * (D * κ 0) * g t ^ (2 * α) := by ring
        rw [hden_fac, div_eq_mul_inv, mul_inv, mul_inv]
        calc D * deriv g t * g t ^ (α - 1) *
                (C_ml * ((D⁻¹ * (D * κ 0)⁻¹) * (g t ^ (2 * α))⁻¹) * S_abs)
            = (D * D⁻¹) * (C_ml * (D * κ 0)⁻¹ * S_abs) *
                (deriv g t * (g t ^ (α - 1) * (g t ^ (2 * α))⁻¹)) := by ring
          _ = C_ml / (D * κ 0) * S_abs * (deriv g t * g t ^ (-(α + 1))) := by
                rw [mul_inv_cancel₀ hD.ne', one_mul, hpow, ← div_eq_mul_inv]

/-- **Tail integrability criterion for finite MFPT** (`Angelani_Garra.tex`, lines 209–210):
for any $T > 0$, if $t \mapsto t g'(t) g(t)^{-(\alpha + 1)}$ is Lebesgue integrable on
$(T, \infty)$, then $t \mapsto t\,\varphi(t)$ is Lebesgue integrable on $(T, \infty)$. -/
theorem integrableOn_mul_fptd_Ioi_of_tail {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D T : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hT : 0 < T)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (htail : IntegrableOn (fun t ↦ t * (deriv g t * g t ^ (-(α + 1)))) (Ioi T)) :
    IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi T) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  obtain ⟨C₀, hC₀, hbd⟩ := exists_const_abs_fptd_le hOmega hOmega_nonempty hα0 hα1 hD hg hg_deriv u₀
  have hfptd_cont : ContinuousOn (fptd Omega α D g u₀) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    obtain ⟨a, b, ha0, hst, _⟩ : ∃ a b : ℝ, 0 < a ∧ t ∈ Ioo a b ∧ a < b :=
      ⟨t / 2, t + 1, half_pos ht0, ⟨half_lt_self ht0, lt_add_one t⟩, by linarith⟩
    have hcont_on : ContinuousOn (fptd Omega α D g u₀) (Ioo a b) := by
      have hcongr : EqOn (fptd Omega α D g u₀)
          (fun s ↦ D * deriv g s * g s ^ (α - 1) *
            ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
              Real.mittagLeffler α α (-(κ k * D * g s ^ α))) (Ioo a b) :=
        fun s hs ↦ fptd_eq_tsum hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD
          (lt_trans ha0 hs.1) hg hg_deriv u₀
      refine ContinuousOn.congr ?_ hcongr
      have h1 : ContinuousOn (fun s ↦ D * deriv g s * g s ^ (α - 1)) (Ioo a b) :=
        ((continuousOn_const (c := D)).mul
          (hg_deriv.mono fun s hs ↦ lt_trans ha0 (mem_Ioo.mp hs).1)).mul
          (ContinuousOn.rpow_const (p := α - 1)
            ((hg.continuousOn_Icc (b := b) (by linarith)).mono
              (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha0.le)))
            fun s hs ↦ Or.inl (hg.pos_of_pos (lt_trans ha0 (mem_Ioo.mp hs).1)).ne')
      -- Note: the series converges uniformly on `(a, b)`
      obtain ⟨C_ml, hC_ml, hml_sq⟩ :=
        Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
      let bound : ℕ → ℝ := fun k ↦
        (C_ml / (D * (g a) ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|
      have hbound : Summable bound :=
        (summable_abs_inner_mul_modeIntegral hOmega basis u₀).mul_left _
      have hunif : TendstoUniformlyOn
          (fun (s : Finset ℕ) (x : ℝ) ↦ ∑ k ∈ s, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g x ^ α)))
          (fun x ↦ ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g x ^ α)))
          atTop (Ioo a b) := by
        refine tendstoUniformlyOn_tsum hbound fun k x hx ↦ ?_
        have hx0 : 0 < x := lt_trans ha0 hx.1
        have hgx : 0 < g x := hg.pos_of_pos hx0
        have hga : 0 < g a := hg.pos_of_pos ha0
        have hga_le : g a ≤ g x :=
          hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr ha0.le) (mem_Ici.mpr hx0.le) hx.1.le
        have hξ : 0 ≤ κ k * D * g x ^ α :=
          mul_nonneg (mul_nonneg (lt_of_lt_of_le hκ0 (hκ_ge k)).le hD.le)
            (Real.rpow_nonneg hgx.le α)
        have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * g x ^ α)) :=
          (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le
        have hml_le : Real.mittagLeffler α α (-(κ k * D * g x ^ α)) ≤
            C_ml / (1 + κ k * D * g x ^ α) := by
          have h1' := hml_sq (κ k * D * g x ^ α) hξ
          rw [abs_of_nonneg hml_nn] at h1'
          exact h1'.trans (div_le_div_of_nonneg_left hC_ml.le (by positivity)
            (by nlinarith [show 0 ≤ κ k * D * g x ^ α from hξ]))
        rw [Real.norm_eq_abs, abs_mul, mul_assoc (κ k), abs_mul (κ k),
          abs_of_pos (lt_of_lt_of_le hκ0 (hκ_ge k)), abs_of_nonneg hml_nn]
        dsimp only [bound]
        have hden_pos : 0 < 1 + κ k * D * g x ^ α := by positivity
        have hfac : κ k * Real.mittagLeffler α α (-(κ k * D * g x ^ α)) ≤
            C_ml / (D * g a ^ α) := by
          calc κ k * Real.mittagLeffler α α (-(κ k * D * g x ^ α))
              ≤ κ k * (C_ml / (1 + κ k * D * g x ^ α)) :=
                mul_le_mul_of_nonneg_left hml_le (lt_of_lt_of_le hκ0 (hκ_ge k)).le
            _ ≤ C_ml / (D * g x ^ α) := by
                have : 0 < D * g x ^ α := mul_pos hD (Real.rpow_pos_of_pos hgx α)
                rw [← mul_div_assoc, div_le_div_iff₀ hden_pos this]
                nlinarith [hC_ml.le, mul_pos hD (Real.rpow_pos_of_pos hgx α),
                  lt_of_lt_of_le hκ0 (hκ_ge k)]
            _ ≤ C_ml / (D * g a ^ α) :=
                div_le_div_of_nonneg_left hC_ml.le (mul_pos hD (Real.rpow_pos_of_pos hga α))
                  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hga.le hga_le hα0.le) hD.le)
        calc κ k * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| *
                Real.mittagLeffler α α (-(κ k * D * g x ^ α))
            = (κ k * Real.mittagLeffler α α (-(κ k * D * g x ^ α))) *
                |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
          _ ≤ (C_ml / (D * g a ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
              mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have h2 : ContinuousOn
          (fun x ↦ ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g x ^ α))) (Ioo a b) := by
        refine hunif.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
        induction s using Finset.induction_on with
        | empty => simp [continuousOn_const]
        | @insert k s hk ih =>
          simp only [Finset.sum_insert hk]
          refine ContinuousOn.add ?_ ih
          exact continuousOn_const.mul
            ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
              (continuousOn_const.mul (ContinuousOn.rpow_const (p := α)
                ((hg.continuousOn_Icc (b := b) (by linarith)).mono
                  (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ha0.le)))
                fun x hx ↦ Or.inl (hg.pos_of_pos (lt_trans ha0 (mem_Ioo.mp hx).1)).ne')).neg)
      exact h1.mul h2
    exact (hcont_on.continuousAt (isOpen_Ioo.mem_nhds hst)).continuousWithinAt
  have haes : AEStronglyMeasurable (fun t ↦ t * fptd Omega α D g u₀ t) (volume.restrict (Ioi T)) :=
    (continuousOn_id.mul (hfptd_cont.mono fun t ht ↦ lt_trans hT ht)).aestronglyMeasurable
      measurableSet_Ioi
  refine (htail.const_mul C₀).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := lt_trans hT ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos ht0]
  calc t * |fptd Omega α D g u₀ t|
      ≤ t * (C₀ * (deriv g t * g t ^ (-(α + 1)))) := mul_le_mul_of_nonneg_left (hbd t ht0) ht0.le
    _ = C₀ * (t * (deriv g t * g t ^ (-(α + 1)))) := by ring

/-- **Divergence of the MFPT when $t^2 g'(t) g(t)^{-(\alpha + 1)}$ does not vanish**
(`Angelani_Garra.tex`, lines 209–210): if $\lim_{t \to \infty} g(t) = +\infty$,
$S = -\frac{1}{D \Gamma(-\alpha)} \sum_{k=0}^\infty \frac{u_{0, k} \Phi_k}{\kappa_k} > 0$, and
there exist $c > 0$ and $T > 0$ such that $t^2 g'(t) g(t)^{-(\alpha + 1)} \ge c$ for all $t \ge T$,
then $t \mapsto t\,\varphi(t)$ is not Lebesgue integrable on $(0, \infty)$. -/
theorem not_integrableOn_mul_fptd_Ioi_of_liminf_pos {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_top : Tendsto g atTop atTop)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hS : 0 < -(D * Real.Gamma (-α))⁻¹ *
      ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k)
    {c T₀ : ℝ} (hc : 0 < c) (_hT₀ : 0 < T₀)
    (hscale : ∀ t ≥ T₀, c ≤ t ^ 2 * (deriv g t * g t ^ (-(α + 1)))) :
    ¬ IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi 0) := by
  intro hint
  set S : ℝ := -(D * Real.Gamma (-α))⁻¹ *
    ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k
  have hlim := tendsto_fptd_div_atTop hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1 hD hg hg_deriv
    hg_top u₀
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₁, hN₁⟩ := hlim (S / 2) (half_pos hS)
  let T : ℝ := max (max T₀ N₁) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlow : ∀ t ∈ Ioi T, (S * c / 2) * t⁻¹ ≤ t * fptd Omega α D g u₀ t := by
    intro t ht
    have ht_T : T < t := ht
    have ht0 : 0 < t := lt_trans hT_pos ht_T
    have ht_N₁ : N₁ ≤ t := ((le_max_right T₀ N₁).trans (le_max_left _ _)).trans ht_T.le
    have ht_T₀ : T₀ ≤ t := ((le_max_left T₀ N₁).trans (le_max_left _ _)).trans ht_T.le
    have hclose := hN₁ t ht_N₁
    rw [Real.dist_eq, abs_sub_lt_iff] at hclose
    have hratio : S / 2 ≤ fptd Omega α D g u₀ t / (deriv g t * g t ^ (-(α + 1))) := by linarith
    have hker_pos : 0 < deriv g t * g t ^ (-(α + 1)) :=
      mul_pos (hg.2.2.2 t ht0) (Real.rpow_pos_of_pos (hg.pos_of_pos ht0) _)
    have hfptd_ge : (S / 2) * (deriv g t * g t ^ (-(α + 1))) ≤ fptd Omega α D g u₀ t :=
      (le_div_iff₀ hker_pos).mp hratio
    have hmul_ge : (S / 2) * c ≤ t ^ 2 * fptd Omega α D g u₀ t :=
      (mul_le_mul_of_nonneg_left (hscale t ht_T₀) (half_pos hS).le).trans
        (by
          calc (S / 2) * (t ^ 2 * (deriv g t * g t ^ (-(α + 1))))
              = t ^ 2 * ((S / 2) * (deriv g t * g t ^ (-(α + 1)))) := by ring
            _ ≤ t ^ 2 * fptd Omega α D g u₀ t :=
                mul_le_mul_of_nonneg_left hfptd_ge (sq_nonneg t))
    calc (S * c / 2) * t⁻¹
        = ((S / 2) * c) * t⁻¹ := by ring
      _ ≤ (t ^ 2 * fptd Omega α D g u₀ t) * t⁻¹ :=
          mul_le_mul_of_nonneg_right hmul_ge (inv_nonneg.mpr ht0.le)
      _ = t * fptd Omega α D g u₀ t := by field_simp [ht0.ne']
  have hint_T : IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ioi hT_pos.le)
  have hint_inv : IntegrableOn (fun t : ℝ ↦ t⁻¹) (Ioi T) := by
    have hdom := (hint_T.norm).const_mul ((S * c / 2)⁻¹)
    refine hdom.mono'
      ((continuousOn_id.inv₀ fun t ht ↦ (lt_trans hT_pos (mem_Ioi.mp ht)).ne').aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hT_pos ht
    have hsc_pos : 0 < S * c / 2 := div_pos (mul_pos hS hc) two_pos
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), Real.norm_eq_abs,
      abs_of_nonneg ((mul_nonneg hsc_pos.le (inv_nonneg.mpr ht0.le)).trans (hlow t ht))]
    calc t⁻¹
        = (S * c / 2)⁻¹ * ((S * c / 2) * t⁻¹) := by field_simp [hsc_pos.ne', ht0.ne']
      _ ≤ (S * c / 2)⁻¹ * (t * fptd Omega α D g u₀ t) :=
          mul_le_mul_of_nonneg_left (hlow t ht) (inv_nonneg.mpr hsc_pos.le)
  exact not_integrableOn_Ioi_inv hint_inv

private lemma deriv_max_rpow_pos {β t : ℝ} (ht : 0 < t) :
    deriv (fun s : ℝ ↦ (max s 0) ^ β) t = β * t ^ (β - 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ (max s 0) ^ β) (β * t ^ (β - 1)) t := by
    refine (Real.hasDerivAt_rpow_const (p := β) (Or.inl ht.ne')).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrArg (· ^ β) (max_eq_left (mem_Ioi.mp hs).le)
  exact hd.deriv

private lemma abs_tsum_fptd_series_le_div_rpow {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hκ_pos : ∀ k, 0 < κ k)
    {α D gt C₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hgt : 0 < gt)
    (hml_bd : ∀ x ≥ 0, |Real.mittagLeffler α α (-x)| ≤ C₁ / (1 + x))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
      Real.mittagLeffler α α (-(κ k * D * gt ^ α))| ≤
      (C₁ / (D * gt ^ α)) * ∑' k : ℕ, |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by
  have hC₁_nn : 0 ≤ C₁ := by
    have h0 := (abs_nonneg _).trans (hml_bd 0 le_rfl)
    simpa using h0
  have hS_sum : Summable fun k : ℕ ↦ |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
    summable_abs_inner_mul_modeIntegral hOmega basis u₀
  have hdom_sum : Summable fun k : ℕ ↦
      (C₁ / (D * gt ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
    hS_sum.mul_left _
  have hterm_le : ∀ k : ℕ,
      ‖κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLeffler α α (-(κ k * D * gt ^ α))‖ ≤
      (C₁ / (D * gt ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by
    intro k
    have hξ : 0 ≤ κ k * D * gt ^ α :=
      mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgt.le α)
    have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * gt ^ α)) :=
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl hξ).le
    have hml_le : Real.mittagLeffler α α (-(κ k * D * gt ^ α)) ≤
        C₁ / (1 + κ k * D * gt ^ α) := by
      have h1' := hml_bd (κ k * D * gt ^ α) hξ
      rwa [abs_of_nonneg hml_nn] at h1'
    have hden_pos : 0 < 1 + κ k * D * gt ^ α := by positivity
    have hfac : κ k * Real.mittagLeffler α α (-(κ k * D * gt ^ α)) ≤
        C₁ / (D * gt ^ α) := by
      calc κ k * Real.mittagLeffler α α (-(κ k * D * gt ^ α))
          ≤ κ k * (C₁ / (1 + κ k * D * gt ^ α)) :=
            mul_le_mul_of_nonneg_left hml_le (hκ_pos k).le
        _ = (κ k * C₁) / (1 + κ k * D * gt ^ α) := mul_div_assoc' _ _ _
        _ ≤ C₁ / (D * gt ^ α) := by
            have : 0 < D * gt ^ α := mul_pos hD (Real.rpow_pos_of_pos hgt α)
            rw [div_le_div_iff₀ hden_pos this]
            nlinarith [hC₁_nn, this, hκ_pos k]
    rw [Real.norm_eq_abs, abs_mul, mul_assoc (κ k), abs_mul (κ k), abs_of_pos (hκ_pos k),
      abs_of_nonneg hml_nn]
    calc κ k * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| *
            Real.mittagLeffler α α (-(κ k * D * gt ^ α))
        = (κ k * Real.mittagLeffler α α (-(κ k * D * gt ^ α))) *
            |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
      _ ≤ (C₁ / (D * gt ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
          mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_sum
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le hdom_sum).trans_eq tsum_mul_left)

private lemma integrableOn_mul_fptd_Ioc_max_rpow {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α β D : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hD : 0 < D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    IntegrableOn (fun t ↦ t * fptd Omega α D (fun s : ℝ ↦ (max s 0) ^ β) u₀ t) (Ioc 0 1) := by
  let g : ℝ → ℝ := fun s ↦ (max s 0) ^ β
  have hg : IsAdmissibleScale g := isAdmissibleScale_max_rpow hβ
  have hg_deriv : ContinuousOn (deriv g) (Ioi 0) := by
    refine (((continuousOn_const (c := β)).mul
      (ContinuousOn.rpow_const (p := β - 1) continuousOn_id
        fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))).congr fun t ht ↦ ?_
    exact deriv_max_rpow_pos ht
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ₀ (hκ_ge k)
  obtain ⟨C₁, _, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
    (by linarith : α < 2) α
  generalize hS_def : (∑' k : ℕ, |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|) = S_abs
  have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, |t * fptd Omega α D g u₀ t| ≤ (C₁ * β) * S_abs := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hgt : g t = t ^ β := by simp [g, max_eq_left ht0.le]
    have hgt_pos : 0 < g t := hg.pos_of_pos ht0
    rw [fptd_eq_tsum hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1 hD ht0 hg hg_deriv u₀,
      abs_mul, abs_of_pos ht0, abs_mul,
      abs_of_pos (mul_pos (mul_pos hD (hg.2.2.2 t ht0)) (Real.rpow_pos_of_pos hgt_pos _))]
    have hser : |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))| ≤
        (C₁ / (D * g t ^ α)) * S_abs :=
      hS_def ▸ abs_tsum_fptd_series_le_div_rpow hOmega hκ_pos hα0 hα1 hD hgt_pos hml_bd u₀
    calc t * (D * deriv g t * g t ^ (α - 1) *
            |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
              Real.mittagLeffler α α (-(κ k * D * g t ^ α))|)
        ≤ t * (D * deriv g t * g t ^ (α - 1) * ((C₁ / (D * g t ^ α)) * S_abs)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hser (by have := hg.2.2.2 t ht0; positivity)) ht0.le
      _ = (C₁ * β) * S_abs := by
          rw [deriv_max_rpow_pos ht0, hgt, ← Real.rpow_mul ht0.le, ← Real.rpow_mul ht0.le]
          have hba_ne : t ^ (β * α) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
          calc t * (D * (β * t ^ (β - 1)) * t ^ (β * (α - 1)) *
                  ((C₁ / (D * t ^ (β * α))) * S_abs))
              = (C₁ * β) * S_abs * (t * (t ^ (β - 1) / t ^ (β * α) *
                  t ^ (β * (α - 1)))) := by
                field_simp [hD.ne', hba_ne]
            _ = (C₁ * β) * S_abs * (t * t⁻¹) := by
                have hcomb : t ^ (β - 1) / t ^ (β * α) * t ^ (β * (α - 1)) = t⁻¹ := by
                  rw [← Real.rpow_sub ht0, ← Real.rpow_add ht0, ← Real.rpow_neg_one t]
                  congr 1
                  ring
                rw [hcomb]
            _ = (C₁ * β) * S_abs := by rw [mul_inv_cancel₀ ht0.ne', mul_one]
  have haes : AEStronglyMeasurable (fun t ↦ t * fptd Omega α D g u₀ t)
      (volume.restrict (Ioc 0 1)) := by
    have h1 : AEStronglyMeasurable (fun t ↦ t * fptd Omega α D g u₀ t)
        (volume.restrict (Ioo 0 1)) := by
      have hd : AEStronglyMeasurable (deriv (survivalProb Omega α D g u₀))
          (volume.restrict (Ioo 0 1)) :=
        aestronglyMeasurable_deriv (survivalProb Omega α D g u₀) (volume.restrict (Ioo 0 1))
      exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul
        (hd.neg.congr (Eventually.of_forall fun t ↦ (fptd_def Omega α D g u₀ t).symm))
    rwa [← Ioo_union_right zero_lt_one, Measure.restrict_union
      (disjoint_singleton_right.mpr right_notMem_Ioo) (measurableSet_singleton 1),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, add_zero]
  have hconst : IntegrableOn (fun _ : ℝ ↦ (C₁ * β) * S_abs) (Ioc 0 1) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  refine hconst.mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact hpt t ht

/-- **Exact power-law MFPT finiteness threshold $\beta > 1/\alpha$** (`Angelani_Garra.tex`, lines
209–210): for $g(t) = (\max t 0)^\beta$ with $\beta > 0$ and positive asymptotic coefficient
$S = -\frac{1}{D \Gamma(-\alpha)} \sum_{k=0}^\infty \frac{u_{0, k} \Phi_k}{\kappa_k} > 0$,
the weighted FPTD $t \mapsto t\,\varphi(t)$ is Lebesgue integrable on $(0, \infty)$ (yielding a
finite MFPT $\tau < \infty$) if and only if $\beta > 1/\alpha$ (equivalently $1 < \alpha\beta$). -/
theorem integrableOn_mul_fptd_max_rpow_iff {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α β D : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hD : 0 < D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hS : 0 < -(D * Real.Gamma (-α))⁻¹ *
      ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k) :
    IntegrableOn (fun t ↦ t * fptd Omega α D (fun s : ℝ ↦ (max s 0) ^ β) u₀ t) (Ioi 0) ↔
      1 < α * β := by
  let g : ℝ → ℝ := fun s ↦ (max s 0) ^ β
  have hg : IsAdmissibleScale g := isAdmissibleScale_max_rpow hβ
  have hg_deriv : ContinuousOn (deriv g) (Ioi 0) := by
    refine (((continuousOn_const (c := β)).mul
      (ContinuousOn.rpow_const (p := β - 1) continuousOn_id
        fun t ht ↦ Or.inl (mem_Ioi.mp ht).ne'))).congr fun t ht ↦ ?_
    exact deriv_max_rpow_pos ht
  have hg_top : Tendsto g atTop atTop := by
    refine ((tendsto_rpow_atTop hβ).comp tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [g, max_eq_left ht]
  constructor
  · intro hint
    by_contra! hab
    refine not_integrableOn_mul_fptd_Ioi_of_liminf_pos hOmega hOmega_nonempty hb hκ₀ hκ_ge
      hα0 hα1 hD hg hg_deriv hg_top u₀ hS hβ zero_lt_one (fun t ht ↦ ?_) hint
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hgt : g t = t ^ β := by simp [g, max_eq_left ht0.le]
    rw [deriv_max_rpow_pos ht0, hgt, ← Real.rpow_mul ht0.le]
    calc β ≤ β * t ^ (1 - α * β) :=
          le_mul_of_one_le_right hβ.le (Real.one_le_rpow ht (by linarith))
      _ = t ^ 2 * (β * t ^ (β - 1) * t ^ (β * -(α + 1))) := by
          have : t ^ 2 * (β * t ^ (β - 1) * t ^ (β * -(α + 1))) =
              β * (t ^ (2 : ℝ) * t ^ (β - 1) * t ^ (β * -(α + 1))) := by
            rw [← Real.rpow_natCast t 2]; norm_num; ring
          rw [this, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
          congr 2
          ring
  · intro hab
    have htail : IntegrableOn (fun t ↦ t * (deriv g t * g t ^ (-(α + 1)))) (Ioi 1) := by
      have hint_rpow : IntegrableOn (fun t : ℝ ↦ t ^ (-α * β)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine (hint_rpow.const_mul β).congr
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦ ?_))
      have ht0 : 0 < t := lt_trans zero_lt_one ht
      have hgt : g t = t ^ β := by simp [g, max_eq_left ht0.le]
      dsimp only [g]
      rw [deriv_max_rpow_pos ht0, show (max t 0) ^ β = t ^ β from hgt,
        ← Real.rpow_mul ht0.le]
      calc β * t ^ (-α * β)
          = β * t ^ (1 + (β - 1) + β * -(α + 1)) := by congr 2; ring
        _ = β * (t ^ (1 : ℝ) * t ^ (β - 1) * t ^ (β * -(α + 1))) := by
            rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
        _ = t * (β * t ^ (β - 1) * t ^ (β * -(α + 1))) := by
            rw [Real.rpow_one]; ring
    have hint_Ioi1 : IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi 1) :=
      integrableOn_mul_fptd_Ioi_of_tail hOmega hOmega_nonempty hα0 hα1 hD zero_lt_one hg hg_deriv u₀
        htail
    have hint_Ioc01 : IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioc 0 1) :=
      integrableOn_mul_fptd_Ioc_max_rpow hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1 hβ hD u₀
    have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    rw [hunion]
    exact hint_Ioc01.union hint_Ioi1

/-- **Divergence of the MFPT in the classical Caputo limit ($\beta = 1$, $0 < \alpha < 1$)**
(`Angelani_Garra.tex`, line 210): for $g(t) = \max(t, 0)$ (so $g(t) = t$ for $t \ge 0$), whenever
$0 < \alpha < 1$ and $S > 0$, the mean first-passage time integral $\int_0^\infty t\,\varphi(t)\,dt$
diverges. -/
theorem not_integrableOn_mul_fptd_max_one {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {κ₀ : ℝ} (hκ₀ : 0 < κ₀) (hκ_ge : ∀ k, κ₀ ≤ κ k)
    {α D : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hS : 0 < -(D * Real.Gamma (-α))⁻¹ *
      ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) / κ k) :
    ¬ IntegrableOn (fun t ↦ t * fptd Omega α D (fun s : ℝ ↦ max s 0) u₀ t) (Ioi 0) := by
  have hfun : (fun s : ℝ ↦ max s 0) = fun s : ℝ ↦ (max s 0) ^ (1 : ℝ) := by
    ext s
    rw [Real.rpow_one]
  rw [hfun, integrableOn_mul_fptd_max_rpow_iff hOmega hOmega_nonempty hb hκ₀ hκ_ge hα0 hα1
    zero_lt_one hD u₀ hS, mul_one]
  exact not_lt_of_gt hα1

/-- **Local integrability of $t\,\varphi(t)$ on $(0, T]$** (`Angelani_Garra.tex`, Section 3): for
any $T > 0$ and admissible scale $g$ with $g'$ continuous on $(0, \infty)$ such that
$t \mapsto t g'(t) / g(t)$ is Lebesgue integrable on $(0, T]$, the weighted first-passage time
density $t \mapsto t\,\varphi(t)$ is Lebesgue integrable on $(0, T]$. -/
theorem integrableOn_mul_fptd_Ioc {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D T : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hT : 0 < T)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_ratio : IntegrableOn (fun t ↦ t * deriv g t / g t) (Ioc 0 T))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioc 0 T) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ0 (hκ_ge k)
  obtain ⟨C₁, _, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
    (by linarith : α < 2) α
  generalize hS_def : (∑' k : ℕ, |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|) = S_abs
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T,
      |t * fptd Omega α D g u₀ t| ≤ (C₁ * S_abs) * (t * deriv g t / g t) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have hgt_pos : 0 < g t := hg.pos_of_pos ht0
    rw [fptd_eq_tsum hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD ht0 hg hg_deriv u₀,
      abs_mul, abs_of_pos ht0, abs_mul,
      abs_of_pos (mul_pos (mul_pos hD (hg.2.2.2 t ht0)) (Real.rpow_pos_of_pos hgt_pos _))]
    have hser : |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g t ^ α))| ≤
        (C₁ / (D * g t ^ α)) * S_abs :=
      hS_def ▸ abs_tsum_fptd_series_le_div_rpow hOmega hκ_pos hα0 hα1 hD hgt_pos hml_bd u₀
    calc t * (D * deriv g t * g t ^ (α - 1) *
            |∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
              Real.mittagLeffler α α (-(κ k * D * g t ^ α))|)
        ≤ t * (D * deriv g t * g t ^ (α - 1) * ((C₁ / (D * g t ^ α)) * S_abs)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hser (by have := hg.2.2.2 t ht0; positivity)) ht0.le
      _ = (C₁ * S_abs) * (t * deriv g t / g t) := by
          have hga_ne : g t ^ α ≠ 0 := (Real.rpow_pos_of_pos hgt_pos α).ne'
          have hpow : g t ^ (α - 1) / g t ^ α = (g t)⁻¹ := by
            rw [← Real.rpow_sub hgt_pos, ← Real.rpow_neg_one (g t)]
            congr 1
            ring
          calc t * (D * deriv g t * g t ^ (α - 1) * ((C₁ / (D * g t ^ α)) * S_abs))
              = (C₁ * S_abs) * (t * deriv g t * (g t ^ (α - 1) / g t ^ α)) := by
                field_simp [hD.ne', hga_ne]
            _ = (C₁ * S_abs) * (t * deriv g t / g t) := by
                rw [hpow, div_eq_mul_inv, mul_assoc]
  have haes : AEStronglyMeasurable (fun t ↦ t * fptd Omega α D g u₀ t)
      (volume.restrict (Ioc 0 T)) := by
    have h1 : AEStronglyMeasurable (fun t ↦ t * fptd Omega α D g u₀ t)
        (volume.restrict (Ioo 0 T)) := by
      have hd : AEStronglyMeasurable (deriv (survivalProb Omega α D g u₀))
          (volume.restrict (Ioo 0 T)) :=
        aestronglyMeasurable_deriv (survivalProb Omega α D g u₀) (volume.restrict (Ioo 0 T))
      exact (continuousOn_id.aestronglyMeasurable measurableSet_Ioo).mul
        (hd.neg.congr (Eventually.of_forall fun t ↦ (fptd_def Omega α D g u₀ t).symm))
    rwa [← Ioo_union_right hT, Measure.restrict_union
      (disjoint_singleton_right.mpr right_notMem_Ioo) (measurableSet_singleton T),
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, add_zero]
  refine (hg_ratio.const_mul (C₁ * S_abs)).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Real.norm_eq_abs]
  exact hpt t ht

/-- **Full-line integrability criterion for finite MFPT** (`Angelani_Garra.tex`, lines
209–210): if there exists $T > 0$ such that $t \mapsto t g'(t) / g(t)$ is Lebesgue integrable on
$(0, T]$ and $t \mapsto t g'(t) g(t)^{-(\alpha + 1)}$ is Lebesgue integrable on $(T, \infty)$, then
$t \mapsto t\,\varphi(t)$ is Lebesgue integrable on $(0, \infty)$ (yielding a finite mean
first-passage time). -/
theorem integrableOn_mul_fptd_Ioi {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D T : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hT : 0 < T)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_ratio : IntegrableOn (fun t ↦ t * deriv g t / g t) (Ioc 0 T))
    (htail : IntegrableOn (fun t ↦ t * (deriv g t * g t ^ (-(α + 1)))) (Ioi T))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi 0) := by
  have hint_Ioc : IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioc 0 T) :=
    integrableOn_mul_fptd_Ioc hOmega hOmega_nonempty hα0 hα1 hD hT hg hg_deriv hg_ratio u₀
  have hint_Ioi : IntegrableOn (fun t ↦ t * fptd Omega α D g u₀ t) (Ioi T) :=
    integrableOn_mul_fptd_Ioi_of_tail hOmega hOmega_nonempty hα0 hα1 hD hT hg hg_deriv u₀ htail
  rw [← Ioc_union_Ioi_eq_Ioi hT.le]
  exact hint_Ioc.union hint_Ioi

/-- **Vanishing of $t^2 \varphi(t)$ as $t \to \infty$** (`Angelani_Garra.tex`, line 209):
if $\lim_{t \to \infty} g(t) = +\infty$ and
$\lim_{t \to \infty} t^2 g'(t) g(t)^{-(\alpha + 1)} = 0$, then
$\lim_{t \to \infty} t^2 \varphi(t) = 0$. -/
theorem tendsto_sq_mul_fptd_zero_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_top : Tendsto g atTop atTop)
    (hscale : Tendsto (fun t ↦ t ^ 2 * (deriv g t * g t ^ (-(α + 1)))) atTop (𝓝 0))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (fun t ↦ t ^ 2 * fptd Omega α D g u₀ t) atTop (𝓝 0) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  have hlim := tendsto_fptd_div_atTop hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD hg hg_deriv
    hg_top u₀
  have hprod := hlim.mul hscale
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hgt : 0 < g t := hg.pos_of_pos ht
  have hdg_ne : deriv g t ≠ 0 := (hg.2.2.2 t ht).ne'
  have hrpow_ne : g t ^ (-(α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hgt _).ne'
  field_simp [hdg_ne, hrpow_ne]

end

end Papers.arxiv_2301_12501
