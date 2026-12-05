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

public import Papers.arxiv_2301_12501.RectangularDomain

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Fractional Dodson Diffusion, Frozen Stationary States, and Bounded Scales

Formalizes Section 5 of `arXiv:2301.12501v1` (Eqs. (5.1)–(5.9)): the fractional Dodson
time-derivative operator ${}^C(e^{\beta t}\partial_t)^\alpha$ associated with the saturating
relaxation scale $g(t) = (1 - e^{-\beta t}) / \beta$, its classical Dodson limit as
$\alpha \to 1^-$, the $d$-dimensional fractional Dodson Dirichlet evolution, convergence to a
frozen stationary profile $u_{\mathrm{st.}}$ as $t \to \infty$, and the positive asymptotic
survival probability $\mathbb{P}_\infty = \int_\Omega u_{\mathrm{st.}}(\mathbf{r})\,d\mathbf{r}$
with defective total absorption $\mathbb{P}(0) - \mathbb{P}_\infty$ for arbitrary bounded
admissible scales $\lim_{t \to \infty} g(t) = g_\infty \in (0, \infty)$.

## Main declarations

* `Papers.arxiv_2301_12501.fractionalDodsonDeriv`,
  `Papers.arxiv_2301_12501.fractionalDodsonDeriv_eq_setIntegral`,
  `Papers.arxiv_2301_12501.tendsto_fractionalDodsonDeriv_nhdsLT_one`: fractional Dodson
  time-derivative operator and its classical Dodson limit
  $e^{\beta t} f'(t)$ as $\alpha \to 1^-$.
* `Papers.arxiv_2301_12501.dodsonDirichletEvolution`,
  `Papers.arxiv_2301_12501.hasSum_dodsonDirichletEvolution`,
  `Papers.arxiv_2301_12501.scaleCaputoDeriv_dodsonDirichletEvolution`: $d$-dimensional
  fractional Dodson Dirichlet evolution and strong $L^2(\Omega)$
  PDE satisfaction.
* `Papers.arxiv_2301_12501.stationaryLimitEvolution`,
  `Papers.arxiv_2301_12501.tendsto_dirichletGFractionalEvolution_boundedScale_atTop`,
  `Papers.arxiv_2301_12501.tendsto_dodsonDirichletEvolution_atTop`: frozen stationary state
  $u_{\mathrm{st.}}$ for any bounded admissible scale
  $\lim_{t \to \infty} g(t) = g_\infty \in (0, \infty)$ and for the Dodson scale
  $g_\infty = \beta^{-1}$.
* `Papers.arxiv_2301_12501.asymptoticSurvivalProb`,
  `Papers.arxiv_2301_12501.tendsto_survivalProb_boundedScale_atTop`,
  `Papers.arxiv_2301_12501.tendsto_integral_fptd_Icc_atTop`,
  `Papers.arxiv_2301_12501.not_tendsto_survivalProb_zero_of_asymptoticSurvivalProb_ne_zero`,
  `Papers.arxiv_2301_12501.not_integrableOn_survivalProb_Ioi_of_asymptoticSurvivalProb_ne_zero`,
  `Papers.arxiv_2301_12501.asymptoticSurvivalProb_rectBox_principal_pos`: asymptotic survival
  probability $\mathbb{P}_\infty$ (Eq. (5.9)), defective total absorbed probability
  $\mathbb{P}(0) - \mathbb{P}_\infty$, non-vanishing $\lim_{t \to \infty} \mathbb{P}(t) \ne 0$
  and divergence of $\int_0^\infty \mathbb{P}(t)\,dt$ when $\mathbb{P}_\infty \ne 0$, and a
  strictly positive rectangular-box witness.

## Source correspondence

* Section 5 (`Angelani_Garra.tex`, lines 322–400, Eq. (5.9)):
  `fractionalDodsonDeriv`, `fractionalDodsonDeriv_eq_setIntegral`,
  `tendsto_fractionalDodsonDeriv_nhdsLT_one`, `dodsonDirichletEvolution`,
  `hasSum_dodsonDirichletEvolution`, `scaleCaputoDeriv_dodsonDirichletEvolution`,
  `stationaryLimitEvolution`, `tendsto_dirichletGFractionalEvolution_boundedScale_atTop`,
  `tendsto_dodsonDirichletEvolution_atTop`, `asymptoticSurvivalProb`,
  `tendsto_survivalProb_boundedScale_atTop`, `tendsto_integral_fptd_Icc_atTop`,
  `not_tendsto_survivalProb_zero_of_asymptoticSurvivalProb_ne_zero`,
  `not_integrableOn_survivalProb_Ioi_of_asymptoticSurvivalProb_ne_zero`,
  `asymptoticSurvivalProb_rectBox_principal_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_12501

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### Section 1: Fractional Dodson Time-Derivative Operator and Classical Limit -/

/-- **Fractional Dodson time-derivative operator**
${}^C\!\left(e^{\beta t}\frac{\partial}{\partial t}\right)^\alpha f(t) =
{}^C D_{0^+}^{\alpha, g_\beta} f(t)$ with $g_\beta(t) = (1 - e^{-\beta t}) / \beta$
(`Angelani_Garra.tex`, Eq. (5.3) `\label{3.1}`). -/
def fractionalDodsonDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  scaleCaputoDeriv α 0 (dodsonScale β) f t

/-- Definitional unfolding of `Papers.arxiv_2301_12501.fractionalDodsonDeriv`. -/
lemma fractionalDodsonDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (f : ℝ → E) (t : ℝ) :
    fractionalDodsonDeriv α β f t = scaleCaputoDeriv α 0 (dodsonScale β) f t := by
  rw [fractionalDodsonDeriv]

/-- Explicit integral representation (`Angelani_Garra.tex`, Eq. (5.3) `\label{3.1}`):
${}^C\!\left(e^{\beta t}\frac{\partial}{\partial t}\right)^\alpha f(t) =
\int_0^t \frac{((e^{-\beta \tau} - e^{-\beta t}) / \beta)^{-\alpha}}{\Gamma(1 - \alpha)}
f'(\tau)\,d\tau$. -/
theorem fractionalDodsonDeriv_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α β : ℝ) (f : ℝ → E) (t : ℝ) :
    fractionalDodsonDeriv α β f t =
      ∫ τ in Ioo 0 t,
        (((Real.exp (-β * τ) - Real.exp (-β * t)) / β) ^ (-α) / Real.Gamma (1 - α)) •
          deriv f τ := by
  rw [fractionalDodsonDeriv_def, scaleCaputoDeriv_def]
  simp only [dodsonScale_sub]

/-- **Classical Dodson operator limit as $\alpha \to 1^-$** (`Angelani_Garra.tex`, Eq. (5.1)
`\label{0}` and line 347): for $\beta > 0$, $t > 0$, and $f'$ continuous on $[0, t]$,
$\lim_{\alpha \to 1^-} {}^C\!\left(e^{\beta t}\frac{\partial}{\partial t}\right)^\alpha f(t) =
e^{\beta t} f'(t)$. -/
theorem tendsto_fractionalDodsonDeriv_nhdsLT_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {β t : ℝ} (hβ : 0 < β) (ht : 0 < t)
    {f : ℝ → E} (hf'_cont : ContinuousOn (deriv f) (Icc 0 t)) :
    Tendsto (fun α ↦ fractionalDodsonDeriv α β f t) (𝓝[<] 1)
      (𝓝 (Real.exp (β * t) • deriv f t)) := by
  have hg_cont : ContinuousOn (deriv (dodsonScale β)) (Icc 0 t) :=
    ContinuousOn.congr (f := fun s : ℝ ↦ Real.exp (-β * s)) (by fun_prop)
      fun s _ ↦ deriv_dodsonScale hβ.ne' s
  have hg_pos : ∀ s ∈ Icc (0 : ℝ) t, 0 < deriv (dodsonScale β) s := fun s _ ↦ by
    rw [deriv_dodsonScale hβ.ne' s]
    exact Real.exp_pos _
  have hlim := tendsto_scaleCaputoDeriv_nhdsLT_one ht hf'_cont hg_cont hg_pos
  have hinv : (deriv (dodsonScale β) t)⁻¹ • deriv f t = Real.exp (β * t) • deriv f t := by
    rw [deriv_dodsonScale hβ.ne' t, ← Real.exp_neg, neg_mul, neg_neg]
  rwa [hinv] at hlim

/-! ### Section 2: Fractional Dodson Dirichlet Evolution and Frozen Stationary Limit -/

/-- **$d$-dimensional fractional Dodson Dirichlet evolution** (`Angelani_Garra.tex`, Eqs.
(5.4)–(5.6) `\label{neww}`): $u(\mathbf{r}, t)$ solving
${}^C(e^{\beta t}\partial_t)^\alpha u = D \nabla^2 u$ with $u|_{\partial\Omega} = 0$. -/
def dodsonDirichletEvolution {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α β D : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
  dirichletGFractionalEvolution Omega α D (dodsonScale β) u₀ t

/-- Definitional unfolding of `Papers.arxiv_2301_12501.dodsonDirichletEvolution`. -/
lemma dodsonDirichletEvolution_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α β D : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) :
    dodsonDirichletEvolution Omega α β D u₀ t =
      dirichletGFractionalEvolution Omega α D (dodsonScale β) u₀ t := by
  rw [dodsonDirichletEvolution]

/-- Spectral series expansion (`Angelani_Garra.tex`, Eq. (5.6) `\label{urtD}`) of the fractional
Dodson Dirichlet evolution in any weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis. -/
theorem hasSum_dodsonDirichletEvolution {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α β D t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hD : 0 ≤ D) (ht : 0 ≤ t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : idx ↦
        Real.mittagLefflerOne α (-(κ k * D * ((1 - Real.exp (-β * t)) / β) ^ α)) •
          ⟪basis k, u₀⟫_ℝ • basis k)
      (dodsonDirichletEvolution Omega α β D u₀ t) := by
  rw [dodsonDirichletEvolution_def]
  exact hasSum_dirichletGFractionalEvolution hOmega hOmega_nonempty hb hα0 hα1 hD
    ((isAdmissibleScale_dodsonScale hβ).nonneg_of_nonneg ht) u₀

/-- Strong $L^2(\Omega)$ operator satisfaction of the fractional Dodson diffusion equation
${}^C(e^{\beta t}\partial_t)^\alpha u = D\,\Delta_{D, 2} u$ (`Angelani_Garra.tex`, Eq. (5.4)
`\label{neww}`) for $u_0 \in \mathrm{dom}(\Delta_{D, 2})$. -/
theorem scaleCaputoDeriv_dodsonDirichletEvolution {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α β D t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hD : 0 < D) (ht : 0 < t)
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    let u₀ := dirichletResolventL2 Omega one_pos f₀
    let u_t := dodsonDirichletEvolution Omega α β D u₀ t
    u_t ∈ (dirichletLaplacianL2 Omega).domain ∧
      ScaleCaputoIntegrable α 0 (dodsonScale β) (dodsonDirichletEvolution Omega α β D u₀) t ∧
      ∀ hu_dom : u_t ∈ (dirichletLaplacianL2 Omega).domain,
        fractionalDodsonDeriv α β (dodsonDirichletEvolution Omega α β D u₀) t =
          D • dirichletLaplacianL2 Omega ⟨u_t, hu_dom⟩ := by
  have hg := isAdmissibleScale_dodsonScale hβ
  have hg_deriv : ContinuousOn (deriv (dodsonScale β)) (Ioi 0) :=
    ContinuousOn.congr (f := fun s : ℝ ↦ Real.exp (-β * s)) (by fun_prop)
      fun s _ ↦ deriv_dodsonScale hβ.ne' s
  have hev : dodsonDirichletEvolution Omega α β D
      (dirichletResolventL2 Omega one_pos f₀) =
      dirichletGFractionalEvolution Omega α D (dodsonScale β)
        (dirichletResolventL2 Omega one_pos f₀) := by
    funext s
    exact dodsonDirichletEvolution_def Omega α β D _ s
  dsimp only
  rw [hev]
  simpa only [fractionalDodsonDeriv_def] using
    scaleCaputoDeriv_dirichletGFractionalEvolution hOmega hOmega_nonempty hα0 hα1 hD ht hg
      hg_deriv f₀

/-- **Frozen stationary state $u_{\mathrm{st.}}$** (`Angelani_Garra.tex`, Eq. (5.8) `\label{urtDst}`
and lines 394–396): the canonical basis-independent $L^2(\Omega)$ profile obtained by evaluating
the Mittag-Leffler propagator at an asymptotic scale limit $g_\infty > 0$. -/
def stationaryLimitEvolution {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α D g_inf : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  classical
  exact if h : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty then
    let spec := exists_nat_isDirichletLaplacianEigenbasis_monotone h.1 h.2
    modalGFractionalPropagator spec.choose spec.choose_spec.choose α D g_inf u₀
  else
    0

/-- Identification of `stationaryLimitEvolution` with `modalGFractionalPropagator` at $g_\infty$
in any weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis `(basis, κ)`. -/
theorem stationaryLimitEvolution_eq_modalGFractionalPropagator {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    (α D g_inf : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    stationaryLimitEvolution Omega α D g_inf u₀ =
      modalGFractionalPropagator basis κ α D g_inf u₀ := by
  unfold stationaryLimitEvolution
  rw [dite_eq_left ⟨hOmega, hOmega_nonempty⟩]
  have hb₀ : IsDirichletLaplacianEigenbasis
      (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty).choose
      (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega
        hOmega_nonempty).choose_spec.choose :=
    (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega
      hOmega_nonempty).choose_spec.choose_spec.1
  exact DFunLike.congr_fun (modalGFractionalPropagator_eq_of_isDirichletLaplacianEigenbasis
    hb₀ hb α D g_inf) u₀

/-- Spectral series expansion (`Angelani_Garra.tex`, Eq. (5.8) `\label{urtDst}`) of the frozen
stationary limit $u_{\mathrm{st.}}$. -/
theorem hasSum_stationaryLimitEvolution {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D g_inf : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hg_inf : 0 ≤ g_inf)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : idx ↦
        Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)) • ⟪basis k, u₀⟫_ℝ • basis k)
      (stationaryLimitEvolution Omega α D g_inf u₀) := by
  rw [stationaryLimitEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb]
  exact hasSum_modalGFractionalPropagator basis hα0 hα1 hD hg_inf hb.eigenvalue_nonneg u₀

/-- **Convergence to a frozen stationary state for any bounded scale** (`Angelani_Garra.tex`,
lines 394–396): whenever $g$ is an admissible scale with finite asymptotic limit
$\lim_{t \to \infty} g(t) = g_\infty \in (0, \infty)$, the Dirichlet evolution $u(\cdot, t)$
converges strongly in $L^2(\Omega)$ to `stationaryLimitEvolution Omega α D g_inf u₀`. -/
theorem tendsto_dirichletGFractionalEvolution_boundedScale_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) (hg_inf : 0 < g_inf)
    (hg : IsAdmissibleScale g) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (dirichletGFractionalEvolution Omega α D g u₀) atTop
      (𝓝 (stationaryLimitEvolution Omega α D g_inf u₀)) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ0 (hκ_mono (Nat.zero_le k))
  let F : ℕ → ℝ → ℝ := fun k t ↦
    ((Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
      Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) * ⟪basis k, u₀⟫_ℝ) ^ 2
  let bound : ℕ → ℝ := fun k ↦ 4 * ‖⟪basis k, u₀⟫_ℝ‖ ^ 2
  have hbound : Summable bound := (basis.orthonormal.inner_products_summable u₀).mul_left 4
  have hsq_lim : Tendsto (fun t ↦ ∑' k : ℕ, F k t) atTop (𝓝 (∑' k : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun k ↦ ?_) ?_
    · have hml_cont : Continuous fun s : ℝ ↦ Real.mittagLefflerOne α (-(κ k * D * s ^ α)) := by
        simp_rw [Real.mittagLefflerOne_def]
        exact (Real.contDiff_mittagLeffler hα0 1).continuous.comp
          (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le)).neg
      have ht_ml : Tendsto (fun t ↦ Real.mittagLefflerOne α (-(κ k * D * g t ^ α)))
          atTop (𝓝 (Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)))) :=
        (hml_cont.continuousAt.tendsto).comp hg_lim
      have hdiff : Tendsto (fun t ↦
          ((Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
            Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) * ⟪basis k, u₀⟫_ℝ) ^ 2)
          atTop (𝓝 (((Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)) -
            Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) * ⟪basis k, u₀⟫_ℝ) ^ 2)) :=
        ((ht_ml.sub tendsto_const_nhds).mul_const _).pow 2
      simpa [F] using hdiff
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht k
      have hξt : 0 ≤ κ k * D * g t ^ α :=
        mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg (hg.nonneg_of_nonneg ht.le) α)
      have hξinf : 0 ≤ κ k * D * g_inf ^ α :=
        mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hg_inf.le α)
      have hpos_t : 0 < Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) := by
        rw [Real.mittagLefflerOne_def]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hξt
      have hle1_t : Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) ≤ 1 := by
        rw [Real.mittagLefflerOne_def]
        have := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1 hξt
        rwa [Real.Gamma_one, inv_one] at this
      have hpos_inf : 0 < Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)) := by
        rw [Real.mittagLefflerOne_def]
        exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hξinf
      have hle1_inf : Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)) ≤ 1 := by
        rw [Real.mittagLefflerOne_def]
        have := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1 hξinf
        rwa [Real.Gamma_one, inv_one] at this
      have hdiff_abs : |Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
          Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith
      dsimp only [F, bound]
      rw [Real.norm_eq_abs, abs_sq, Real.norm_eq_abs, sq_abs]
      calc ((Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
              Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) * ⟪basis k, u₀⟫_ℝ) ^ 2
          = (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
              Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) ^ 2 * ⟪basis k, u₀⟫_ℝ ^ 2 := by ring
        _ ≤ 4 * ⟪basis k, u₀⟫_ℝ ^ 2 := by
            have hsq4 : (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
                Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α))) ^ 2 ≤ 4 := by
              nlinarith [sq_abs (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) -
                Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)))]
            exact mul_le_mul_of_nonneg_right hsq4 (sq_nonneg _)
  rw [tsum_zero] at hsq_lim
  have hnorm_sq : Tendsto (fun t ↦
      ‖dirichletGFractionalEvolution Omega α D g u₀ t -
        stationaryLimitEvolution Omega α D g_inf u₀‖ ^ 2) atTop (𝓝 0) := by
    refine hsq_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    set v := dirichletGFractionalEvolution Omega α D g u₀ t -
      stationaryLimitEvolution Omega α D g_inf u₀
    have hparseval : ‖v‖ ^ 2 = ∑' k : ℕ, ⟪basis k, v⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← basis.tsum_inner_mul_inner v v]
      refine tsum_congr fun k ↦ ?_
      rw [real_inner_comm v (basis k), sq]
    rw [hparseval]
    refine tsum_congr fun k ↦ ?_
    dsimp only [v, F]
    rw [inner_sub_right,
      dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
      stationaryLimitEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
      inner_basis_modalGFractionalPropagator basis hα0 hα1 hD.le (hg.nonneg_of_nonneg ht.le)
        hb.eigenvalue_nonneg,
      inner_basis_modalGFractionalPropagator basis hα0 hα1 hD.le hg_inf.le hb.eigenvalue_nonneg]
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero, ← Real.sqrt_zero]
  refine ((Real.continuous_sqrt.continuousAt.tendsto).comp hnorm_sq).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

/-- **Convergence of fractional Dodson evolution to the frozen stationary limit**
(`Angelani_Garra.tex`, Eq. (5.8) `\label{urtDst}`): for $\beta > 0$,
$\lim_{t \to \infty} u(\cdot, t) = u_{\mathrm{st.}}$ in $L^2(\Omega)$ with asymptotic scale
$g_\infty = \beta^{-1}$. -/
theorem tendsto_dodsonDirichletEvolution_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α β D : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hD : 0 < D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (dodsonDirichletEvolution Omega α β D u₀) atTop
      (𝓝 (stationaryLimitEvolution Omega α D β⁻¹ u₀)) :=
  tendsto_dirichletGFractionalEvolution_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1 hD
    (inv_pos.mpr hβ) (isAdmissibleScale_dodsonScale hβ) (tendsto_dodsonScale_atTop hβ) u₀

/-- Initial condition $u(\cdot, 0) = u_0$ for the fractional Dodson Dirichlet evolution. -/
@[simp]
theorem dodsonDirichletEvolution_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α β D : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    dodsonDirichletEvolution Omega α β D u₀ 0 = u₀ := by
  rw [dodsonDirichletEvolution_def,
    dirichletGFractionalEvolution_zero hOmega hOmega_nonempty hα0 hα1 hD (dodsonScale_zero β)]

/-- Instantaneous $H^1_0(\Omega)$ absorbing-boundary regularity $u(\cdot, t) \in H^1_0(\Omega)$
for every $t > 0$ along the fractional Dodson Dirichlet evolution. -/
theorem exists_w1p0_dodsonDirichletEvolution {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α β D t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hD : 0 < D) (ht : 0 < t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ∃ U : W1p0 volume Omega 2,
      W1p.value (U : W1p volume Omega 2) = dodsonDirichletEvolution Omega α β D u₀ t := by
  obtain ⟨U, hU, _⟩ := exists_w1p0_dirichletGFractionalEvolution hOmega hOmega_nonempty hα0 hα1 hD
    ((isAdmissibleScale_dodsonScale hβ).pos_of_pos ht) u₀
  exact ⟨U, hU.trans (dodsonDirichletEvolution_def Omega α β D u₀ t).symm⟩

/-! ### Section 3: Asymptotic Survival Probability $\mathbb{P}_\infty$ and Defective Absorption -/

/-- **Asymptotic survival probability**
$\mathbb{P}_\infty = \int_\Omega u_{\mathrm{st.}}(\mathbf{r})\,d\mathbf{r}$
(`Angelani_Garra.tex`, Eq. (5.9)). -/
def asymptoticSurvivalProb {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α D g_inf : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
    stationaryLimitEvolution Omega α D g_inf u₀ x

/-- Definitional unfolding of `Papers.arxiv_2301_12501.asymptoticSurvivalProb`. -/
lemma asymptoticSurvivalProb_def {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α D g_inf : ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    asymptoticSurvivalProb Omega α D g_inf u₀ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))),
        stationaryLimitEvolution Omega α D g_inf u₀ x := by
  rw [asymptoticSurvivalProb]

/-- **Convergence of survival probability to $\mathbb{P}_\infty$ for any bounded scale**
(`Angelani_Garra.tex`, Eq. (5.9) and lines 394–396):
$\lim_{t \to \infty} \mathbb{P}(t) = \mathbb{P}_\infty$. -/
theorem tendsto_survivalProb_boundedScale_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) (hg_inf : 0 < g_inf)
    (hg : IsAdmissibleScale g) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (survivalProb Omega α D g u₀) atTop
      (𝓝 (asymptoticSurvivalProb Omega α D g_inf u₀)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
    exact isFiniteMeasure_restrict.mpr ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  let oneLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) 1
  have hinner : ∀ v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), v x) = ⟪oneLp, v⟫_ℝ := by
    intro v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (1 : ℝ)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, mul_one]
  have hsurv_eq : survivalProb Omega α D g u₀ =
      fun t ↦ ⟪oneLp, dirichletGFractionalEvolution Omega α D g u₀ t⟫_ℝ := by
    ext t
    rw [survivalProb_def, hinner]
  have hasym_eq : asymptoticSurvivalProb Omega α D g_inf u₀ =
      ⟪oneLp, stationaryLimitEvolution Omega α D g_inf u₀⟫_ℝ := by
    rw [asymptoticSurvivalProb_def, hinner]
  rw [hsurv_eq, hasym_eq]
  exact ((innerSL ℝ oneLp).continuous.continuousAt.tendsto).comp
    (tendsto_dirichletGFractionalEvolution_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1 hD
      hg_inf hg hg_lim u₀)

/-- **Defective cumulative absorption $\lim_{T \to \infty} \int_\varepsilon^T \varphi(t)\,dt =
\mathbb{P}(\varepsilon) - \mathbb{P}_\infty$** (`Angelani_Garra.tex`, lines 392–393): for every
$\varepsilon > 0$, the cumulative absorption on $[\varepsilon, T]$ converges as $T \to \infty$ to
$\mathbb{P}(\varepsilon) - \mathbb{P}_\infty$. -/
theorem tendsto_integral_fptd_Icc_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf ε : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hg_inf : 0 < g_inf) (hε : 0 < ε)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (fun T ↦ ∫ t in ε..T, fptd Omega α D g u₀ t) atTop
      (𝓝 (survivalProb Omega α D g u₀ ε - asymptoticSurvivalProb Omega α D g_inf u₀)) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  obtain ⟨C_ml, hC_ml, hml_sq⟩ := Real.exists_abs_mittagLeffler_self_neg_le_div_one_add_sq hα0 hα1
  have hsub_lim : Tendsto (fun T ↦ survivalProb Omega α D g u₀ ε - survivalProb Omega α D g u₀ T)
      atTop (𝓝 (survivalProb Omega α D g u₀ ε - asymptoticSurvivalProb Omega α D g_inf u₀)) :=
    tendsto_const_nhds.sub
      (tendsto_survivalProb_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1.le hD hg_inf hg
        hg_lim u₀)
  refine hsub_lim.congr' ?_
  filter_upwards [eventually_gt_atTop ε] with T hT
  have hfptd_cont : ContinuousOn (fptd Omega α D g u₀) (Icc ε T) := by
    have hcongr : EqOn (fptd Omega α D g u₀)
        (fun s ↦ D * deriv g s * g s ^ (α - 1) *
          ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
            Real.mittagLeffler α α (-(κ k * D * g s ^ α))) (Icc ε T) :=
      fun s (hs : s ∈ Icc ε T) ↦ fptd_eq_tsum hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD
        (lt_of_lt_of_le hε hs.1) hg hg_deriv u₀
    refine ContinuousOn.congr ?_ hcongr
    have h1 : ContinuousOn (fun s ↦ D * deriv g s * g s ^ (α - 1)) (Icc ε T) :=
      (continuousOn_const.mul (hg_deriv.mono fun s (hs : s ∈ Icc ε T) ↦
        lt_of_lt_of_le hε hs.1)).mul
        (ContinuousOn.rpow_const (hg.2.1.mono fun s (hs : s ∈ Icc ε T) ↦
          (lt_of_lt_of_le hε hs.1).le)
          fun s (hs : s ∈ Icc ε T) ↦ Or.inl (hg.pos_of_pos (lt_of_lt_of_le hε hs.1)).ne')
    let bound : ℕ → ℝ := fun k ↦
      (C_ml / (D * g ε ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)|
    have hbound : Summable bound :=
      (summable_abs_inner_mul_modeIntegral hOmega basis u₀).mul_left _
    have hunif : TendstoUniformlyOn
        (fun (s : Finset ℕ) (x : ℝ) ↦ ∑ k ∈ s, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g x ^ α)))
        (fun x ↦ ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g x ^ α)))
        atTop (Icc ε T) := by
      refine tendstoUniformlyOn_tsum hbound fun k x hx ↦ ?_
      have hx0 : 0 < x := lt_of_lt_of_le hε hx.1
      have hgx : 0 < g x := hg.pos_of_pos hx0
      have hgε : 0 < g ε := hg.pos_of_pos hε
      have hgε_le : g ε ≤ g x :=
        hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hε.le) (mem_Ici.mpr hx0.le) hx.1
      have hξ : 0 ≤ κ k * D * g x ^ α :=
        mul_nonneg (mul_nonneg (lt_of_lt_of_le hκ0 (hκ_ge k)).le hD.le) (Real.rpow_nonneg hgx.le α)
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
          C_ml / (D * g ε ^ α) := by
        calc κ k * Real.mittagLeffler α α (-(κ k * D * g x ^ α))
            ≤ κ k * (C_ml / (1 + κ k * D * g x ^ α)) :=
              mul_le_mul_of_nonneg_left hml_le (lt_of_lt_of_le hκ0 (hκ_ge k)).le
          _ ≤ C_ml / (D * g x ^ α) := by
              have : 0 < D * g x ^ α := mul_pos hD (Real.rpow_pos_of_pos hgx α)
              rw [← mul_div_assoc, div_le_div_iff₀ hden_pos this]
              nlinarith [hC_ml.le, mul_pos hD (Real.rpow_pos_of_pos hgx α),
                lt_of_lt_of_le hκ0 (hκ_ge k)]
          _ ≤ C_ml / (D * g ε ^ α) :=
              div_le_div_of_nonneg_left hC_ml.le (mul_pos hD (Real.rpow_pos_of_pos hgε α))
                (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgε.le hgε_le hα0.le) hD.le)
      calc κ k * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| *
              Real.mittagLeffler α α (-(κ k * D * g x ^ α))
          = (κ k * Real.mittagLeffler α α (-(κ k * D * g x ^ α))) *
              |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| := by ring
        _ ≤ (C_ml / (D * g ε ^ α)) * |⟪basis k, u₀⟫_ℝ * modeIntegral (basis k)| :=
            mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
    have h2 : ContinuousOn
        (fun x ↦ ∑' k : ℕ, κ k * ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLeffler α α (-(κ k * D * g x ^ α))) (Icc ε T) := by
      refine hunif.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
      induction s using Finset.induction_on with
      | empty => simp [continuousOn_const]
      | @insert k s hk ih =>
        simp only [Finset.sum_insert hk]
        refine ContinuousOn.add ?_ ih
        exact continuousOn_const.mul
          ((Real.contDiff_mittagLeffler hα0 α).continuous.comp_continuousOn
            (continuousOn_const.mul (ContinuousOn.rpow_const
              (hg.2.1.mono fun x (hx : x ∈ Icc ε T) ↦ (lt_of_lt_of_le hε hx.1).le)
              fun x (hx : x ∈ Icc ε T) ↦
                Or.inl (hg.pos_of_pos (lt_of_lt_of_le hε hx.1)).ne')).neg)
    exact h1.mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -survivalProb Omega α D g u₀ t) (f' := fptd Omega α D g u₀)
    (fun t ht ↦ by
      rw [uIcc_of_le hT.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hε ht.1
      refine ((hasDerivAt_survivalProb hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD
        ht0 hg hg_deriv u₀).neg).congr_deriv ?_
      rw [fptd_eq_tsum hOmega hOmega_nonempty hb hκ0 hκ_ge hα0 hα1 hD ht0 hg hg_deriv u₀]
      ring)
    (uIcc_of_le hT.le ▸ hfptd_cont).intervalIntegrable
  rw [hftc]
  ring

/-- Right-hand continuity limit $\lim_{\varepsilon \to 0^+} (\mathbb{P}(\varepsilon) -
\mathbb{P}_\infty) = \mathbb{P}(0) - \mathbb{P}_\infty$ completing the defective total absorbed
mass formula $\int_0^\infty \varphi(t)\,dt = \mathbb{P}(0) - \mathbb{P}_\infty$. -/
theorem tendsto_sub_asymptoticSurvivalProb_nhdsGT_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) (hg : IsAdmissibleScale g)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (fun ε ↦ survivalProb Omega α D g u₀ ε - asymptoticSurvivalProb Omega α D g_inf u₀)
      (𝓝[>] 0)
      (𝓝 (survivalProb Omega α D g u₀ 0 - asymptoticSurvivalProb Omega α D g_inf u₀)) := by
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_ge : ∀ k, κ 0 ≤ κ k := fun k ↦ hκ_mono (Nat.zero_le k)
  have hunif : TendstoUniformlyOn
      (fun (s : Finset ℕ) (t : ℝ) ↦ ∑ k ∈ s, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLefflerOne α (-(κ k * D * g t ^ α)))
      (fun t ↦ ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLefflerOne α (-(κ k * D * g t ^ α)))
      atTop (Ici 0) := by
    refine tendstoUniformlyOn_tsum (summable_abs_inner_mul_modeIntegral hOmega basis u₀)
      fun k t ht ↦ ?_
    have hξ : 0 ≤ κ k * D * g t ^ α :=
      mul_nonneg (mul_nonneg (lt_of_lt_of_le hκ0 (hκ_ge k)).le hD.le)
        (Real.rpow_nonneg (hg.nonneg_of_nonneg ht) α)
    have hpos : 0 < Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) := by
      rw [Real.mittagLefflerOne_def]
      exact Real.mittagLeffler_neg_pos hα0 hα1 hα1 hξ
    have hle1 : Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) ≤ 1 := by
      rw [Real.mittagLefflerOne_def]
      have := Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1 hα1 hξ
      rwa [Real.Gamma_one, inv_one] at this
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right (abs_nonneg _) hle1
  have hcont_tsum : ContinuousOn
      (fun t ↦ ∑' k : ℕ, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLefflerOne α (-(κ k * D * g t ^ α))) (Ici 0) := by
    refine hunif.continuousOn (Eventually.of_forall fun s ↦ ?_).frequently
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      refine ContinuousOn.add ?_ ih
      refine continuousOn_const.mul ?_
      simp_rw [Real.mittagLefflerOne_def]
      exact (Real.contDiff_mittagLeffler hα0 1).continuous.comp_continuousOn
        (continuousOn_const.mul (ContinuousOn.rpow_const hg.2.1
          fun _ _ ↦ Or.inr hα0.le)).neg
  have hP_cont : ContinuousOn (survivalProb Omega α D g u₀) (Ici 0) :=
    hcont_tsum.congr fun t ht ↦ survivalProb_eq_tsum hOmega hOmega_nonempty hb hα0 hα1 hD.le
      (hg.nonneg_of_nonneg ht) u₀
  have hnhds : Tendsto (survivalProb Omega α D g u₀) (𝓝[>] 0)
      (𝓝 (survivalProb Omega α D g u₀ 0)) :=
    (hP_cont.continuousWithinAt (mem_Ici.mpr le_rfl)).mono_left
      (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx)
  exact hnhds.sub tendsto_const_nhds

/-- **Non-vanishing of asymptotic survival probability** whenever $\mathbb{P}_\infty \ne 0$:
the survival probability $\mathbb{P}(t)$ does not converge to $0$ as $t \to \infty$, reflecting a
nonzero asymptotic probability of never being absorbed at the boundaries. -/
theorem not_tendsto_survivalProb_zero_of_asymptoticSurvivalProb_ne_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) (hg_inf : 0 < g_inf)
    (hg : IsAdmissibleScale g) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hP_ne : asymptoticSurvivalProb Omega α D g_inf u₀ ≠ 0) :
    ¬ Tendsto (survivalProb Omega α D g u₀) atTop (𝓝 0) :=
  fun h0 ↦ hP_ne (tendsto_nhds_unique
    (tendsto_survivalProb_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1 hD hg_inf hg hg_lim u₀)
    h0)

/-- **Divergence of integrated survival probability $\int_0^\infty \mathbb{P}(t)\,dt$ whenever
$\mathbb{P}_\infty \ne 0$** (`Angelani_Garra.tex`, lines 392–393): if
$\lim_{t \to \infty} \mathbb{P}(t) = \mathbb{P}_\infty \ne 0$, then $\mathbb{P}$ is not Lebesgue
integrable on $(0, \infty)$. -/
theorem not_integrableOn_survivalProb_Ioi_of_asymptoticSurvivalProb_ne_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D g_inf : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D) (hg_inf : 0 < g_inf)
    (hg : IsAdmissibleScale g) (hg_lim : Tendsto g atTop (𝓝 g_inf))
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (hP_ne : asymptoticSurvivalProb Omega α D g_inf u₀ ≠ 0) :
    ¬ IntegrableOn (survivalProb Omega α D g u₀) (Ioi 0) := by
  intro hint
  set P_inf := asymptoticSurvivalProb Omega α D g_inf u₀
  have hc_pos : 0 < |P_inf| / 2 := half_pos (abs_pos.mpr hP_ne)
  have hlim := tendsto_survivalProb_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1 hD hg_inf hg
    hg_lim u₀
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N₁, hN₁⟩ := hlim (|P_inf| / 2) hc_pos
  let T : ℝ := max N₁ 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hint_T : IntegrableOn (survivalProb Omega α D g u₀) (Ioi T) :=
    hint.mono_set (Ioi_subset_Ioi hT_pos.le)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ |P_inf| / 2) (Ioi T) := by
    refine hint_T.norm.mono' (continuousOn_const.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hclose := hN₁ t ((le_max_left N₁ 1).trans ht.le)
    rw [Real.dist_eq] at hclose
    rw [Real.norm_eq_abs, abs_of_pos hc_pos, Real.norm_eq_abs]
    have htri : |P_inf| - |survivalProb Omega α D g u₀ t| ≤
        |survivalProb Omega α D g u₀ t - P_inf| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub P_inf (survivalProb Omega α D g u₀ t)
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((∫ _ in Ioi T, |P_inf| / 2) / (|P_inf| / 2))
  have hmono : (∫ _ in Ioc T (T + (n : ℝ)), |P_inf| / 2) ≤ ∫ _ in Ioi T, |P_inf| / 2 :=
    setIntegral_mono_set hint_const (Eventually.of_forall fun _ ↦ hc_pos.le)
      Ioc_subset_Ioi_self.eventuallySubset
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
    add_sub_cancel_left, smul_eq_mul] at hmono
  have hgt : (∫ _ in Ioi T, |P_inf| / 2) < (n : ℝ) * (|P_inf| / 2) :=
    (div_lt_iff₀ hc_pos).mp hn
  linarith

/-- **Positive asymptotic survival probability witness on a rectangular box**
(`Angelani_Garra.tex`, Eq. (5.9)): for the principal sine eigenmode
$u_0 = \phi_0$ on `rectBox L` and any asymptotic scale limit $g_\infty > 0$,
$\mathbb{P}_\infty = \Phi_0 E_\alpha(-\lambda_0 D g_\infty^\alpha) > 0$. -/
theorem asymptoticSurvivalProb_rectBox_principal_pos {d : ℕ} {L : Fin (d + 1) → ℝ}
    (hL : ∀ i, 0 < L i) {α D g_inf : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 < D)
    (hg_inf : 0 < g_inf) :
    0 < asymptoticSurvivalProb (rectBox L) α D g_inf (rectBoxEigenbasis hL 0) := by
  have hfin : IsFiniteMeasure
      (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    obtain ⟨R, hR⟩ := (rectBox_isBounded L).subset_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
    exact isFiniteMeasure_restrict.mpr ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  let oneLp : Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Lp.const 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))) 1
  have hinner : ∀ v : Lp ℝ 2 (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      (∫ x in (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1)))), v x) = ⟪oneLp, v⟫_ℝ := by
    intro v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (rectBox L : Set (EuclideanSpace ℝ (Fin (d + 1))))) (1 : ℝ)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, mul_one]
  have hzero_eq : (0 : Fin (d + 1) → ℕ) = fun i ↦ 2 * (0 : Fin (d + 1) → ℕ) i := by
    ext
    simp
  rw [asymptoticSurvivalProb_def, hinner,
    stationaryLimitEvolution_eq_modalGFractionalPropagator (rectBox_isBounded L)
      (rectBox_nonempty hL) (isDirichletLaplacianEigenbasis_rectBoxEigenbasis hL),
    modalGFractionalPropagator_basis (rectBoxEigenbasis hL) hα0 hα1 hD.le hg_inf.le
      (isDirichletLaplacianEigenbasis_rectBoxEigenbasis hL).eigenvalue_nonneg 0,
    inner_smul_right, ← hinner, ← modeIntegral_def, hzero_eq,
    modeIntegral_rectBoxEigenbasis_two_mul hL 0]
  have hmode_pos : 0 < ∏ i : Fin (d + 1),
      2 * Real.sqrt (2 * L i) / (π * ((2 * (0 : Fin (d + 1) → ℕ) i + 1 : ℕ) : ℝ)) :=
    Finset.prod_pos fun i _ ↦ by
      have : 0 < Real.sqrt (2 * L i) := Real.sqrt_pos.mpr (mul_pos two_pos (hL i))
      positivity
  have hml_pos : 0 < Real.mittagLefflerOne α
      (-(rectBoxEigenvalue L 0 * D * g_inf ^ α)) := by
    rw [Real.mittagLefflerOne_def]
    exact Real.mittagLeffler_neg_pos hα0 hα1 hα1
      (mul_nonneg (mul_nonneg (rectBoxEigenvalue_pos hL 0).le hD.le)
        (Real.rpow_nonneg hg_inf.le α))
  exact mul_pos hml_pos hmode_pos

/-- Spectral series expansion of the asymptotic survival probability $\mathbb{P}_\infty$ in any
weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis `(basis, κ)`. -/
theorem hasSum_asymptoticSurvivalProb {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D g_inf : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hg_inf : 0 ≤ g_inf)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : idx ↦
        ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
          Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)))
      (asymptoticSurvivalProb Omega α D g_inf u₀) := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
    obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin (d + 1)))
    exact isFiniteMeasure_restrict.mpr ((measure_mono hR).trans_lt measure_ball_lt_top).ne
  let oneLp : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) :=
    Lp.const 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) 1
  have hinner : ∀ v : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))),
      (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))), v x) = ⟪oneLp, v⟫_ℝ := by
    intro v
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) (1 : ℝ)] with x hx
    rw [RCLike.inner_apply, conj_trivial, hx, Function.const_apply, mul_one]
  have hasym : asymptoticSurvivalProb Omega α D g_inf u₀ =
      ⟪oneLp, stationaryLimitEvolution Omega α D g_inf u₀⟫_ℝ := by
    rw [asymptoticSurvivalProb_def, hinner]
  rw [hasym]
  refine ((innerSL ℝ oneLp).hasSum
    (hasSum_stationaryLimitEvolution hOmega hOmega_nonempty hb hα0 hα1 hD hg_inf u₀)).congr_fun
    fun k ↦ ?_
  have hmode : ⟪oneLp, basis k⟫_ℝ = modeIntegral (basis k) := by
    rw [modeIntegral_def, hinner]
  rw [innerSL_apply_apply, real_inner_smul_right, real_inner_smul_right, hmode]
  ring

/-- `tsum` spectral series representation of `asymptoticSurvivalProb` in any weak
$H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis `(basis, κ)`. -/
theorem asymptoticSurvivalProb_eq_tsum {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D g_inf : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hg_inf : 0 ≤ g_inf)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    asymptoticSurvivalProb Omega α D g_inf u₀ =
      ∑' k : idx, ⟪basis k, u₀⟫_ℝ * modeIntegral (basis k) *
        Real.mittagLefflerOne α (-(κ k * D * g_inf ^ α)) :=
  (hasSum_asymptoticSurvivalProb hOmega hOmega_nonempty hb hα0 hα1 hD hg_inf u₀).tsum_eq.symm

/-- Convergence of the fractional Dodson survival probability $\mathbb{P}(t)$ as $t \to \infty$
to the asymptotic survival probability $\mathbb{P}_\infty$ with scale $g_\infty = \beta^{-1}$. -/
theorem tendsto_dodsonSurvivalProb_atTop {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α β D : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hD : 0 < D)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Tendsto (survivalProb Omega α D (dodsonScale β) u₀) atTop
      (𝓝 (asymptoticSurvivalProb Omega α D β⁻¹ u₀)) :=
  tendsto_survivalProb_boundedScale_atTop hOmega hOmega_nonempty hα0 hα1 hD
    (inv_pos.mpr hβ) (isAdmissibleScale_dodsonScale hβ) (tendsto_dodsonScale_atTop hβ) u₀

end

end Papers.arxiv_2301_12501
