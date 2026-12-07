module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. García-Parrado, "An ideal conformally
   covariant characterization of the Kerr conformal structure", arXiv:2308.04783 (v2),
   https://arxiv.org/abs/2308.04783. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04783.Defs

/-!
# Ideal Conformally Invariant Characterization of Einstein Spacetimes (Section 3)

Formalization of Section 3 of A. García-Parrado,
*"An ideal conformally covariant characterization of the Kerr conformal structure"*
(`arXiv:2308.04783v2`):

1. Einstein physical spacetimes ($\tilde{R}_{ab} = \lambda \tilde{g}_{ab}$, Eq. 12).
2. Proof identities of Section 3: conformal transformation of the Schouten tensor (Eq. 14),
   integrability condition (Eq. 15) and its Einstein specialization (Eq. 16), Gover--Nurowski
   1-form identity $\Lambda_a = \Upsilon_a$ for Einstein $\tilde{g}$ (Eq. 17), conformal
   transformation $\tilde{\Lambda}_d = \Lambda_d - \Upsilon_d$ (Eq. 19), and vanishing of
   $\Lambda_a, E_{ab}$ on Einstein metrics (Eq. 23 and `main.tex:374`).
3. Theorem 1 (`theo:ideal-einstein`, Eq. 13 `eq:ideal-einstein`, Gover & Nurowski 2006): local
   conformality to an Einstein spacetime in terms of `goverNurowskiTensor = 0` (`C · C ≠ 0`),
   conformal invariance of `E_{ab}`, and explicit non-vacuity / separation witnesses on
   `ads2H2Metric` and `ingoingKerrNUTMetric`.
-/

public section

namespace Papers.arxiv_2308_04783

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. Einstein Spacetimes and Section 3 Proof Identities (Eqs. 12, 14--23) -/

section Section3Identities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Eq. (12) (`eq:vacuum-lambda`): $\tilde{g}_{ab}$ is an Einstein spacetime iff
$\tilde{R}_{ab} = \lambda \tilde{g}_{ab}$ for some constant $\lambda \in \mathbb{R}$. -/
theorem eq_12_einstein_spacetime
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g₀.IsEinstein ↔
      ∃ lam : ℝ, ∀ x : M, g₀.leviCivitaConnection.ricciTensor x = lam • (g₀ x).toBilinForm := by
  rw [g₀.isEinstein_iff]
  refine ⟨fun ⟨lam, h⟩ ↦ ⟨lam, fun x ↦ (g₀.isEinsteinWith_iff _ lam).mp h x⟩,
    fun ⟨lam, h⟩ ↦ ⟨lam, (g₀.isEinsteinWith_iff _ lam).mpr h⟩⟩

/-- Eq. (14) (`eq:nabla-upsilon`): conformal Schouten identity
$L_{ab} = \tilde{L}_{ab} - \Upsilon_a \Upsilon_b +
  \frac{1}{2} g_{ab} \Upsilon^2 - \nabla_b \Upsilon_a$. -/
theorem eq_14_schouten_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) (u v : TangentSpace I x) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g.schoutenTensor g.leviCivitaConnection x u v =
      g₀.schoutenTensor g₀.leviCivitaConnection x u v - Υ x u * Υ x v +
        (1 / 2 : ℝ) * g x (g.sharp x (Υ x)) (g.sharp x (Υ x)) * g x u v -
        g.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x v u :=
  g₀.schoutenTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn x u v

/-- Eq. (15) (`eq:integrability-schouten`) & Cotton conformal law:
$\tilde{\nabla}_{[b}\tilde{L}_{e]a} = \nabla_{[b}L_{e]a} + \frac{1}{2} \Upsilon^c C_{acbe}$
(written here via $\mathrm{Cot}_{\tilde{g}}(a, e, b) = \mathrm{Cot}_g(a, e, b) -
W_g(a, \Upsilon^{\sharp_g}, b, e)$). -/
theorem eq_15_integrability_cotton_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) (a e b : TangentSpace I x) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g₀.cottonTensor g₀.leviCivitaConnection x a e b =
      g.cottonTensor g.leviCivitaConnection x a e b -
        g.weylTensor g.leviCivitaConnection x a (g.sharp x (Υ x)) b e :=
  g₀.cottonTensor_conformalScaleNeZero Θ hΘ hΘ_ne hn x a e b

/-- Eq. (16) (`main.tex:300`): when $\tilde{g}_{ab}$ is Einstein,
$W_g(a, \Upsilon^{\sharp_g}, b, e) =
  \mathrm{Cot}_g(a, e, b)$ (i.e., $\Upsilon^b C_{abmp} + 2 \nabla_{[m} L_{p]a} = 0$). -/
theorem eq_16_weyl_upsilon_eq_cotton_of_isEinstein
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g₀.IsEinstein)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) (a e b : TangentSpace I x) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let Υ := logDerivForm (I := I) Θ
    g.weylTensor g.leviCivitaConnection x a (g.sharp x (Υ x)) b e =
      g.cottonTensor g.leviCivitaConnection x a e b := by
  have hcot := eq_15_integrability_cotton_conformalScale g₀ Θ hΘ hΘ_ne hn x a e b
  rw [hE.cottonTensor_eq_zero x] at hcot
  exact (sub_eq_zero.mp hcot.symm).symm

/-- Eq. (17) (`eq:ideal-upsilon`): if $\tilde{g}_{ab}$ is Einstein in dimension `4` and
$C \cdot C \neq 0$, then $\Lambda_a = \Upsilon_a$. -/
theorem eq_17_lambda_eq_upsilon_of_isEinstein
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g₀.IsEinstein)
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M}
    (hW : (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).weylScalar x ≠ 0) :
    (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).goverNurowskiForm x = logDerivForm (I := I) Θ x :=
  g₀.goverNurowskiForm_eq_logDerivForm_of_isEinstein hE hdim Θ hΘ hΘ_ne hW

/-- Eq. (19) (`main.tex:336`): universal 4D conformal transformation law of the
Gover--Nurowski 1-form, $\tilde{\Lambda}_d = \Lambda_d - \Upsilon_d$ (under $g = \Theta^2 \tilde{g}$
where `g₀` is $\tilde{g}$ and $C \cdot C \neq 0$). -/
theorem eq_19_lambda_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    g₀.goverNurowskiForm x =
      (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).goverNurowskiForm x - logDerivForm (I := I) Θ x :=
  g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW

/-- Eq. (23) (`eq:ideal-lambda`) and `main.tex:374`: on any 4D Einstein metric, both $\Lambda_a = 0$
and $E_{ab} = 0$. -/
theorem eq_23_einstein_lambda_eq_zero
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g₀.IsEinstein)
    (hn : 3 ≤ Module.finrank ℝ E) (x : M) :
    g₀.goverNurowskiForm x = 0 ∧ g₀.goverNurowskiTensor x = 0 :=
  ⟨hE.goverNurowskiForm_eq_zero x, hE.goverNurowskiTensor_eq_zero hn x⟩

end Section3Identities

/-! ### 2. Theorem 1: Gover--Nurowski Characterization of Conformal Einstein Spacetimes -/

section Theorem1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Theorem 1 (Gover & Nurowski 2006, global form)**: on a 4-dimensional smooth Hausdorff
pseudo-Riemannian manifold `(M, g)` with $C \cdot C \neq 0$ everywhere, `g` is locally conformal to
an Einstein spacetime if and only if $E_{ab}(g) = 0$ everywhere on `M`. -/
theorem theorem_1_ideal_einstein
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (hW : ∀ x : M, g.weylScalar x ≠ 0) :
    IsLocallyConformalToEinstein g ↔ ∀ x : M, g.goverNurowskiTensor x = 0 :=
  g.isLocallyConformalToEinstein_iff_goverNurowskiTensor_eq_zero hdim hW

/-- **Theorem 1 (local germ form)**: at a point `x₀ : M` where $C \cdot C(x_0) \neq 0$, `g` is
locally conformal to an Einstein spacetime at `x₀` if and only if $E_{ab}(g) = 0$ in a
neighborhood of `x₀`. -/
theorem theorem_1_ideal_einstein_at
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) {x₀ : M} (hW : g.weylScalar x₀ ≠ 0) :
    IsLocallyConformalToEinsteinAt g x₀ ↔ ∀ᶠ y in 𝓝 x₀, g.goverNurowskiTensor y = 0 :=
  g.isLocallyConformalToEinsteinAt_iff_eventually_goverNurowskiTensor_eq_zero hdim hW

/-- **Theorem 1 (conformal invariance of $E_{ab}$)**: under $g = \Theta^2 \tilde{g}$,
$\tilde{E}_{ab}(\tilde{g}, \tilde{\nabla}) = E_{ab}(g, \nabla)$ wherever $C \cdot C \neq 0$
(conformal weight `0`). -/
theorem theorem_1_goverNurowskiTensor_conformalInvariance
    (hdim : Module.finrank ℝ E = 4) :
    IsConformallyCovariantWeightOn
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ g.weylScalar x ≠ 0)
      (fun g x ↦ g.goverNurowskiTensor x) 0 := by
  rw [isConformallyCovariantWeightOn_iff]
  intro g₀ Θ hΘ hΘ_ne x hW
  rw [zpow_zero, one_smul]
  exact g₀.goverNurowskiTensor_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW

end Theorem1

/-! ### 3. Joint Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- **Positive witness for Theorem 1**: `ads2H2Metric 1 1` is a 4D Lorentzian Einstein product
spacetime with non-vanishing Weyl scalar $C \cdot C = 16 / 3 \neq 0$, vanishing Gover--Nurowski
tensor $E_{ab} = 0$, and `IsLocallyConformalToEinstein`. -/
theorem witness_theorem_1_positive :
    (Lorentzian.ads2H2Metric 1 1).weylScalar 0 = 16 / 3 ∧
      (Lorentzian.ads2H2Metric 1 1).weylScalar 0 ≠ 0 ∧
      (Lorentzian.ads2H2Metric 1 1).goverNurowskiTensor 0 = 0 ∧
      IsLocallyConformalToEinstein (Lorentzian.ads2H2Metric 1 1) :=
  ⟨Lorentzian.weylScalar_ads2H2Metric_one_one 0,
    Lorentzian.weylScalar_ads2H2Metric_one_one_ne_zero 0,
    Lorentzian.goverNurowskiTensor_ads2H2Metric_one_one 0,
    Lorentzian.isLocallyConformalToEinstein_ads2H2Metric_one_one⟩

/-- **Sharp negative witness for Theorem 1**: `ads2H2Metric 2 1` is Cotton-flat with
$C \cdot C = 100 / 3 \neq 0$, yet $E_{ab}(0) \neq 0$ and it is not locally conformal to any
Einstein spacetime. -/
theorem witness_theorem_1_negative :
    (Lorentzian.ads2H2Metric 2 1).cottonTensor
        (Lorentzian.ads2H2Metric 2 1).leviCivitaConnection 0 = 0 ∧
      (Lorentzian.ads2H2Metric 2 1).weylScalar 0 ≠ 0 ∧
      (Lorentzian.ads2H2Metric 2 1).goverNurowskiTensor 0 ≠ 0 ∧
      ¬ IsLocallyConformalToEinstein (Lorentzian.ads2H2Metric 2 1) :=
  ⟨Lorentzian.cottonTensor_ads2H2Metric_eq_zero 2 1 0,
    Lorentzian.weylScalar_ads2H2Metric_two_one_ne_zero 0,
    Lorentzian.goverNurowskiTensor_ads2H2Metric_two_one_ne_zero 0,
    Lorentzian.not_isLocallyConformalToEinstein_ads2H2Metric_two_one⟩

/-- **Kerr--NUT Einstein witness**: on the domain `kerrNUTDomain a₀ n₀`, `ingoingKerrNUTMetric`
satisfies $E_{ab} = 0$ and `IsLocallyConformalToEinstein` for all `(M₀, a₀, n₀)`, and at the
explicit point `x₀ = (0, 1, 0, 0)` with `M₀ ≠ 0` and `n₀ = 0` it satisfies $C \cdot C \neq 0$. -/
theorem witness_theorem_1_kerrNUT (M₀ a₀ : ℝ) (hM : M₀ ≠ 0) :
    let x₀ : Lorentzian.kerrNUTDomain a₀ 0 :=
      ⟨WithLp.toLp 2 ![0, 1, 0, 0], Lorentzian.witness_mem_kerrNUTDomain a₀ 0⟩
    let g := Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0
    (∀ x, g.goverNurowskiTensor x = 0) ∧
      IsLocallyConformalToEinstein g ∧
      g.weylScalar x₀ ≠ 0 := by
  intro x₀ g
  have hEin : g.IsEinstein := Lorentzian.isEinstein_ingoingKerrNUTMetric M₀ a₀ 0
  have hre : (Lorentzian.weylScalarA g (Lorentzian.kerrNUTOrientation a₀ 0) x₀).re =
      (1 / 2 : ℝ) * g.weylScalar x₀ :=
    Lorentzian.re_weylScalarA_eq_half_weylScalar_of_isLorentzianMetric g
      (Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ 0)
      (Lorentzian.kerrNUTOrientation a₀ 0) x₀
  have hA : Lorentzian.weylScalarA g (Lorentzian.kerrNUTOrientation a₀ 0) x₀ =
      ((24 * M₀ ^ 2 : ℝ) : ℂ) := by
    rw [Lorentzian.weylScalarA_ingoingKerrNUTMetric, Lorentzian.kerrNUTWeylW_def]
    simp [x₀, Lorentzian.kerrNUTRho_def]
  have hW_val : g.weylScalar x₀ = 48 * M₀ ^ 2 := by
    rw [hA, Complex.ofReal_re] at hre; linarith
  have hW_ne : g.weylScalar x₀ ≠ 0 := by
    rw [hW_val]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hM)
  exact ⟨fun x ↦ hEin.goverNurowskiTensor_eq_zero (by simp) x,
    hEin.isLocallyConformalToEinstein, hW_ne⟩

end Witnesses

end

end Papers.arxiv_2308_04783
