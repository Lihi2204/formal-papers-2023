module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie He, Youde Wang, Guodong Wei, "Gradient
   estimate for solutions of the equation $$\Delta _pv +av^{q}=0$$ on a complete Riemannian
   manifold", arXiv:2304.08238, https://arxiv.org/abs/2304.08238, DOI:
   https://doi.org/10.1007/s00209-024-03446-3. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.PLaplaceCaccioppoli
public import Papers.arxiv_2304_08238.PointwiseBochner

import Papers.arxiv_2304_08238.Counterexamples

/-!
# Weighted Caccioppoli–Saloff-Coste Integral Inequality for Lane–Emden Solutions

Formalizes (under standard Lean axioms) the local weighted Caccioppoli–Saloff-Coste Sobolev integral
inequality for the squared gradient norm $f(y) = \|\nabla u(y)\|^2$ of the logarithmic transform
$u = -(p - 1)\ln v$ of positive weak solutions $v$ to $\Delta_p v + a v^q = 0$ on geodesic balls
$B(o, R)$ of complete boundaryless smooth Riemannian $n$-manifolds ($n \ge 2$, $p > 1$,
$\mathrm{Ric} \ge -(n - 1)\kappa$, $\kappa \ge 0$).

Combining the unified $(n, p, q)$-only normalized pointwise Bochner bound
`Papers.arxiv_2304_08238.lemma3_1_unified_normalized` with the positive-part truncation
Caccioppoli–Saloff-Coste engine `RiemannianGeometry.pLaplace_caccioppoli_saloffCoste_ball` yields:
1. Explicit $(n, p, q)$-only structural constants `heC3`, `heC4`, `heC5`, and `heBaseCoeff`
   (independent of $a$, $\kappa$, $R$, $M$, and $v$), together with the base Moser exponent
   `heT0 n p q κ R = heBaseCoeff n p q * (1 + √κ * R) ≥ 2`;
2. The dimension-general integral inequality `lemma3_2_integral_inequality` ($n \ge 2$, using the
   effective Saloff-Coste Sobolev dimension $\nu = \mathrm{saloffCosteDim}\,n$, without assuming
   $u \in W^{2,2}_{\mathrm{loc}}$ across critical points) and its $n > 2$ specialization
   `lemma3_2_integral_inequality_three_le` with literal exponent $2n / (n - 2)$ and volume factor
   $V^{2 / n}$;
3. A concrete geodesic-ball witness `lemma3_2_euclidean_r3_witness` on `EuclideanSpace ℝ (Fin 3)`
   for the non-constant positive solution $v(x) = 5 - \|x\|^2$ of $\Delta_2 v + 6 v^0 = 0$ on
   $B(0, 2)$.

## Main declarations

* `Papers.arxiv_2304_08238.lemma2_2_saloff_coste_sobolev`,
  `Papers.arxiv_2304_08238.lemma2_2_saloff_coste_sobolev_three_le`: Saloff-Coste local Sobolev
  inequalities on geodesic balls for $n \ge 2$ (effective dimension
  $\nu = \mathrm{saloffCosteDim}\,n$) and $n \ge 3$ (literal exponent $2n / (n - 2)$).
* `Papers.arxiv_2304_08238.IsLaneEmdenPLaplaceSolOn.contMDiffOn`,
  `Papers.arxiv_2304_08238.IsLaneEmdenPLaplaceSolOn.contMDiffOn_logTransform`: $C^1$ regularity of
  positive Lane–Emden weak solutions and their logarithmic transforms on the solution domain.
* `Papers.arxiv_2304_08238.heC3`, `Papers.arxiv_2304_08238.heC4`,
  `Papers.arxiv_2304_08238.heC5`, `Papers.arxiv_2304_08238.heBaseCoeff`,
  `Papers.arxiv_2304_08238.heT0`: explicit $(n, p, q)$-only Caccioppoli–Saloff-Coste constants and
  initial Moser truncation exponent, with positivity and lower-bound lemmas (`heC3_pos`,
  `heC4_pos`, `heC5_pos`, `two_le_heBaseCoeff`, `heBaseCoeff_pos`, `heT0_eq_heBaseCoeff_mul`,
  `heT0_zero_kappa`, `heT0_zero_radius`, `heBaseCoeff_le_heT0`, `two_le_heT0`, `heT0_pos`).
* `Papers.arxiv_2304_08238.lemma3_2_integral_inequality`: weighted Caccioppoli–Saloff-Coste
  integral inequality on geodesic balls for $2 \le n$ with effective Sobolev dimension
  $\nu = \mathrm{saloffCosteDim}\,n$.
* `Papers.arxiv_2304_08238.lemma3_2_integral_inequality_three_le`: specialization to $2 < n$
  ($n \ge 3$) with literal Sobolev exponent $2n / (n - 2)$ and volume power $V^{2 / n}$.
* `Papers.arxiv_2304_08238.lemma3_2_euclidean_r3_witness`: concrete non-constant positive-solution
  witness on $B(0, 2) \subset \mathbb{R}^3$ at $(a, p, q, \kappa) = (6, 2, 0, 0)$ with strictly
  active interior gradient norm.

## Source correspondence

* `main.tex` (`arXiv:2304.08238`), Section 2 (Lemma 2.2, lines 316–322):
  - Saloff-Coste uniform local Sobolev inequalities on geodesic balls:
    `lemma2_2_saloff_coste_sobolev`, `lemma2_2_saloff_coste_sobolev_three_le`.
* `main.tex` (`arXiv:2304.08238`), Section 3.2 (`\label{sec3.2}`,
  lines 717–885):
  - Structural $(n, p, q)$-only constants $a_3, a_4, a_5$ (lines 723–728, 829–833, 870–873),
    $c_1(n, p, q)$ (line 865), and $t_0 = c_1(n, p, q)(1 + \sqrt{\kappa} R)$ (line 865):
    `heC3`, `heC4`, `heC5`, `heBaseCoeff`, `heT0`.
  - Main integral inequality (Lemma 3.2 on lines 719–729 and `\eqref{2.34}` on lines 875–884):
    `lemma3_2_integral_inequality`, `lemma3_2_integral_inequality_three_le`.
  - Non-vacuity geodesic-ball witness for Section 3.2: `lemma3_2_euclidean_r3_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative MeasureTheory Metric RiemannianGeometry Set TauCeti
  TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

/-! ### 1. Regularity extractors for positive Lane–Emden weak solutions -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Every weak solution of $\Delta_p v + a v^q = 0$ on `Ω` is $C^1$ on `Ω`. -/
theorem IsLaneEmdenPLaplaceSolOn.contMDiffOn {p a q : ℝ} {Ω : Set M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v) :
    ContMDiffOn I 𝓘(ℝ) 1 v Ω :=
  ((isWeakPLaplaceSolOn_iff I p (laneEmdenNonlin a q) Ω v).mp
    ((isLaneEmdenPLaplaceSolOn_iff I p a q Ω v).mp hv)).1

/-- For every positive weak solution `v` of $\Delta_p v + a v^q = 0$ on `Ω`, the logarithmic
transform `logTransform p v` is $C^1$ on `Ω`. -/
theorem IsLaneEmdenPLaplaceSolOn.contMDiffOn_logTransform {p a q : ℝ} {Ω : Set M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Ω v) (hvpos : ∀ x ∈ Ω, 0 < v x) :
    ContMDiffOn I 𝓘(ℝ) 1 (logTransform p v) Ω :=
  contMDiffOn_one_logTransform p hv.contMDiffOn hvpos

end Regularity

/-! ### 2. Explicit `(n, p, q)`-only Caccioppoli–Saloff-Coste structural constants -/

section Constants

/-- Sobolev prefactor constant `a_3(n, p, q) = pLaplaceMoserC3 p (heAlpha0 n p q)`, depending only
on `(n, p, q)`. -/
def heC3 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC3 p (heAlpha0 n p q)

theorem heC3_def (n : ℕ) (p q : ℝ) :
    heC3 n p q = pLaplaceMoserC3 p (heAlpha0 n p q) := rfl

/-- `heC3 n p q` is strictly positive whenever `1 < p`. -/
theorem heC3_pos {n : ℕ} {p q : ℝ} (hp : 1 < p) : 0 < heC3 n p q := by
  rw [heC3_def]
  exact pLaplaceMoserC3_pos hp (three_halves_le_heAlpha0 n p q)

/-- `heC3 n p q` never exceeds the uniform ellipticity constant `pLaplaceEllipticity p` when
`1 < p`. -/
theorem heC3_le_pLaplaceEllipticity {n : ℕ} {p q : ℝ} (hp : 1 < p) :
    heC3 n p q ≤ pLaplaceEllipticity p := by
  rw [heC3_def]
  exact pLaplaceMoserC3_le_pLaplaceEllipticity hp (three_halves_le_heAlpha0 n p q)

/-- Cutoff-gradient constant `a_4(p) = pLaplaceMoserC4 p`, depending only on `p`. -/
def heC4 (p : ℝ) : ℝ :=
  pLaplaceMoserC4 p

theorem heC4_def (p : ℝ) : heC4 p = pLaplaceMoserC4 p := rfl

@[simp, grind =]
theorem heC4_two : heC4 2 = 38 := by
  rw [heC4_def, pLaplaceMoserC4_two]

/-- `heC4 p` is strictly positive whenever `1 < p`. -/
theorem heC4_pos {p : ℝ} (hp : 1 < p) : 0 < heC4 p := by
  rw [heC4_def]
  exact pLaplaceMoserC4_pos hp

/-- Curvature and zero-order Sobolev constant
`a_5(n, p, q) = pLaplaceMoserC5 n p (heAlpha0 n p q)`, depending only on `(n, p, q)`. -/
def heC5 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC5 n p (heAlpha0 n p q)

theorem heC5_def (n : ℕ) (p q : ℝ) :
    heC5 n p q = pLaplaceMoserC5 n p (heAlpha0 n p q) := rfl

/-- `heC5 n p q` is strictly positive whenever `2 ≤ n` and `1 < p`. -/
theorem heC5_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heC5 n p q := by
  rw [heC5_def]
  exact pLaplaceMoserC5_pos hn hp (three_halves_le_heAlpha0 n p q)

/-- Base Moser threshold coefficient
`c_1(n, p, q) = pLaplaceMoserBaseCoeff n p (heBeta n p q) (bochnerC1 n p)`, depending only on
`(n, p, q)`. -/
def heBaseCoeff (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserBaseCoeff n p (heBeta n p q) (bochnerC1 n p)

theorem heBaseCoeff_def (n : ℕ) (p q : ℝ) :
    heBaseCoeff n p q = pLaplaceMoserBaseCoeff n p (heBeta n p q) (bochnerC1 n p) := rfl

/-- `heBaseCoeff n p q` is unconditionally at least `2`. -/
theorem two_le_heBaseCoeff (n : ℕ) (p q : ℝ) : 2 ≤ heBaseCoeff n p q := by
  rw [heBaseCoeff_def]
  exact two_le_pLaplaceMoserBaseCoeff n p (heBeta n p q) (bochnerC1 n p)

/-- `heBaseCoeff n p q` is unconditionally strictly positive. -/
theorem heBaseCoeff_pos (n : ℕ) (p q : ℝ) : 0 < heBaseCoeff n p q := by
  linarith [two_le_heBaseCoeff n p q]

/-- Initial Moser truncation exponent
`t_0(n, p, q, κ, R) = pLaplaceMoserBaseExp n p (heBeta n p q) (bochnerC1 n p) κ R`, equal to
`heBaseCoeff n p q * (1 + √κ * R)`. -/
def heT0 (n : ℕ) (p q κ R : ℝ) : ℝ :=
  pLaplaceMoserBaseExp n p (heBeta n p q) (bochnerC1 n p) κ R

theorem heT0_def (n : ℕ) (p q κ R : ℝ) :
    heT0 n p q κ R = pLaplaceMoserBaseExp n p (heBeta n p q) (bochnerC1 n p) κ R := rfl

/-- Factorization `heT0 n p q κ R = heBaseCoeff n p q * (1 + √κ * R)`. -/
theorem heT0_eq_heBaseCoeff_mul (n : ℕ) (p q κ R : ℝ) :
    heT0 n p q κ R = heBaseCoeff n p q * (1 + Real.sqrt κ * R) := by
  rw [heT0_def, pLaplaceMoserBaseExp_def, heBaseCoeff_def]

@[simp, grind =]
theorem heT0_zero_kappa (n : ℕ) (p q R : ℝ) :
    heT0 n p q 0 R = heBaseCoeff n p q := by
  rw [heT0_eq_heBaseCoeff_mul, Real.sqrt_zero, zero_mul, add_zero, mul_one]

@[simp, grind =]
theorem heT0_zero_radius (n : ℕ) (p q κ : ℝ) :
    heT0 n p q κ 0 = heBaseCoeff n p q := by
  rw [heT0_eq_heBaseCoeff_mul, mul_zero, add_zero, mul_one]

/-- For `0 ≤ R`, `heT0 n p q κ R` is bounded below by `heBaseCoeff n p q`. -/
theorem heBaseCoeff_le_heT0 {n : ℕ} {p q κ R : ℝ} (hR : 0 ≤ R) :
    heBaseCoeff n p q ≤ heT0 n p q κ R := by
  rw [heT0_def, heBaseCoeff_def]
  exact pLaplaceMoserBaseCoeff_le_pLaplaceMoserBaseExp hR

/-- For `0 ≤ R`, `heT0 n p q κ R` is at least `2`. -/
theorem two_le_heT0 {n : ℕ} {p q κ R : ℝ} (hR : 0 ≤ R) : 2 ≤ heT0 n p q κ R := by
  rw [heT0_def]
  exact two_le_pLaplaceMoserBaseExp hR

/-- For `0 ≤ R`, `heT0 n p q κ R` is strictly positive. -/
theorem heT0_pos {n : ℕ} {p q κ R : ℝ} (hR : 0 ≤ R) : 0 < heT0 n p q κ R := by
  linarith [two_le_heT0 (n := n) (p := p) (q := q) (κ := κ) hR]

end Constants

/-! ### 3. Weighted Caccioppoli–Saloff-Coste integral inequality on geodesic balls -/

section IntegralInequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_IntegralInequality : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_IntegralInequality :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Saloff-Coste local Sobolev inequality on geodesic balls (`2 ≤ n`, Lemma 2.2 `\label{salof}`):
on a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), every `C¹` function `f` supported in a geodesic ball
`B(o, R)` satisfies the uniform local Sobolev inequality with effective Sobolev dimension
`ν = saloffCosteDim n`. -/
theorem lemma2_2_saloff_coste_sobolev
    (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    have n := Module.finrank ℝ E
    have ν := (saloffCosteDim n : ℝ)
    have μ := TauCeti.riemannianVolume I M
    have V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(2 / ν)) * R ^ 2 *
        (∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ) :=
  saloffCoste_sobolev_ball hdim hκ hRic o hR hf hsupp

/-- Saloff-Coste local Sobolev inequality on geodesic balls in dimensions `n ≥ 3` (Lemma 2.2
`\label{salof}`): specialization of `lemma2_2_saloff_coste_sobolev` to `3 ≤ n` with literal
Sobolev exponent `2n / (n - 2)` and volume factor `V ^ (-(2 / n))`. -/
theorem lemma2_2_saloff_coste_sobolev_three_le
    (hdim : 3 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    have n := Module.finrank ℝ E
    have μ := TauCeti.riemannianVolume I M
    have V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂μ) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(2 / (n : ℝ))) * R ^ 2 *
        (∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ) :=
  saloffCoste_sobolev_ball_three_le hdim hκ hRic o hR hf hsupp

/-- Weighted Caccioppoli–Saloff-Coste integral inequality on geodesic balls (`2 ≤ n`): on a
complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature bounded
below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds, and `v`
is a strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then for every
nonnegative `C¹` cutoff `η` with `tsupport η ⊆ B(o, R)` and every `t ≥ heT0 n p q κ R`, the squared
gradient norm `f y = ‖∇(logTransform p v)(y)‖²` satisfies the weighted local Sobolev integral
inequality with effective Sobolev dimension `ν = saloffCosteDim n`. -/
theorem lemma3_2_integral_inequality
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ R t : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ Metric.ball o R)
    (ht : heT0 (Module.finrank ℝ E) p q κ R ≤ t) :
    let n : ℕ := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := TauCeti.riemannianVolume I M
    let V : ℝ := μ.real (Metric.ball o R)
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let α₀ : ℝ := heAlpha0 n p q
    let t₀ : ℝ := heT0 n p q κ R
    heBeta n p q * ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t) * η x ^ 2 ∂μ +
        (heC3 n p q / t) * Real.exp (-t₀) * V ^ (2 / ν) * R ^ (-2 : ℝ) *
          (∫ x in Metric.ball o R,
              (f x ^ ((α₀ + t - 1) / 2 + p / 4) * η x) ^ (2 * ν / (ν - 2)) ∂μ) ^
            ((ν - 2) / ν) ≤
      (heC5 n p q * t₀ ^ 2 / R ^ 2) *
          ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t - 1) * η x ^ 2 ∂μ +
        (heC4 p / t) *
          ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t - 1) * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n ν μ V u f α₀ t₀
  have hu₁ : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball o R) := hv.contMDiffOn_logTransform hvpos
  have hpt := fun x (hx : x ∈ Metric.ball o R) (hfx : 0 < ‖mgradient I u x‖ ^ 2) ↦
    lemma3_1_unified_normalized hn hp hadm Metric.isOpen_ball (fun y _ W ↦ hRic y W) hv hvpos hx hfx
  have ht' :
      pLaplaceMoserBaseExp n p (heBeta n p q) (bochnerC1 n p) κ R ≤ t := by
    rwa [← heT0_def]
  have hcacc := pLaplace_caccioppoli_saloffCoste_ball hn hp (three_halves_le_heAlpha0 n p q)
    (heBeta_pos hn hp) hκ hR hRic o hu₁ hpt hη hη_nn hη_supp ht'
  dsimp only at hcacc
  rwa [← heC3_def, ← heC4_def, ← heC5_def, ← heT0_def] at hcacc

/-- Weighted Caccioppoli–Saloff-Coste integral inequality in dimensions `n > 2`: on a complete
boundaryless smooth Riemannian `n`-manifold (`2 < n`) with global Ricci curvature bounded below by
`-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds, and `v` is a
strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then for every nonnegative
`C¹` cutoff `η` with `tsupport η ⊆ B(o, R)` and every `t ≥ heT0 n p q κ R`, the squared gradient
norm `f y = ‖∇(logTransform p v)(y)‖²` satisfies the local Sobolev integral inequality with literal
exponent `2n / (n - 2)` and volume factor `V ^ (2 / n)`. -/
theorem lemma3_2_integral_inequality_three_le
    (hn : 2 < Module.finrank ℝ E) {p a q κ R t : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x)
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ) 1 η) (hη_nn : ∀ x, 0 ≤ η x)
    (hη_supp : tsupport η ⊆ Metric.ball o R)
    (ht : heT0 (Module.finrank ℝ E) p q κ R ≤ t) :
    let n : ℕ := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let V : ℝ := μ.real (Metric.ball o R)
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let α₀ : ℝ := heAlpha0 n p q
    let t₀ : ℝ := heT0 n p q κ R
    heBeta n p q * ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t) * η x ^ 2 ∂μ +
        (heC3 n p q / t) * Real.exp (-t₀) * V ^ (2 / (n : ℝ)) * R ^ (-2 : ℝ) *
          (∫ x in Metric.ball o R,
              (f x ^ ((α₀ + t - 1) / 2 + p / 4) * η x) ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂μ) ^
            (((n : ℝ) - 2) / (n : ℝ)) ≤
      (heC5 n p q * t₀ ^ 2 / R ^ 2) *
          ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t - 1) * η x ^ 2 ∂μ +
        (heC4 p / t) *
          ∫ x in Metric.ball o R, f x ^ (α₀ + p / 2 + t - 1) * ‖mgradient I η x‖ ^ 2 ∂μ := by
  intro n μ V u f α₀ t₀
  have hgen := lemma3_2_integral_inequality (by omega) hp hκ hR hadm hRic hv hvpos
    hη hη_nn hη_supp ht
  dsimp only at hgen
  rwa [saloffCosteDim_of_three_le (show 3 ≤ n by omega)] at hgen

end IntegralInequality

/-! ### 4. Concrete `[Nontrivial]` geodesic-ball witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Concrete `[Nontrivial]` geodesic-ball witness on `EuclideanSpace ℝ (Fin 3)` (`n = 3 > 2`,
`o = 0`, `R = 2`, `(a, p, q, κ) = (6, 2, 0, 0)`) with the non-constant positive weak solution
`v x = 5 - ‖x‖ ^ 2` of `Δ_2 v + 6 v^0 = 0` on `B(0, 2)`: there exist a smooth nonnegative radial
cutoff `η` equal to `1` on `closedBall 0 1` with `tsupport η ⊆ ball 0 2` and an interior point
`x₁ ∈ ball 0 1` where `0 < ‖∇(logTransform 2 v)(x₁)‖²` and `η x₁ = 1` such that `0 < V` and the
`n > 2` weighted Caccioppoli–Saloff-Coste integral inequality holds at `t = heBaseCoeff 3 2 0`. -/
theorem lemma3_2_euclidean_r3_witness :
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₃) (n := ∞)
    let μ := TauCeti.riemannianVolume I₃ E₃
    let V : ℝ := μ.real (Metric.ball (0 : E₃) 2)
    let v : E₃ → ℝ := fun x ↦ 5 - ‖x‖ ^ 2
    let u : E₃ → ℝ := logTransform 2 v
    let f : E₃ → ℝ := fun y ↦ ‖mgradient I₃ u y‖ ^ 2
    let α₀ : ℝ := heAlpha0 3 2 0
    let t₀ : ℝ := heBaseCoeff 3 2 0
    0 < V ∧
    IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 (Metric.ball (0 : E₃) 2) v ∧
    (∀ x ∈ Metric.ball (0 : E₃) 2, 0 < v x) ∧
    ∃ (η : E₃ → ℝ) (x₁ : E₃),
      ContMDiff I₃ 𝓘(ℝ) ∞ η ∧
      (∀ x, 0 ≤ η x) ∧
      (∀ x ∈ Metric.closedBall (0 : E₃) 1, η x = 1) ∧
      tsupport η ⊆ Metric.ball (0 : E₃) 2 ∧
      x₁ ∈ Metric.ball (0 : E₃) 1 ∧
      0 < f x₁ ∧
      η x₁ = 1 ∧
      heBeta 3 2 0 * ∫ x in Metric.ball (0 : E₃) 2,
          f x ^ (α₀ + 2 / 2 + t₀) * η x ^ 2 ∂μ +
        (heC3 3 2 0 / t₀) * Real.exp (-t₀) * V ^ (2 / (3 : ℝ)) * (2 : ℝ) ^ (-2 : ℝ) *
          (∫ x in Metric.ball (0 : E₃) 2,
              (f x ^ ((α₀ + t₀ - 1) / 2 + 2 / 4) * η x) ^
                (2 * (3 : ℝ) / ((3 : ℝ) - 2)) ∂μ) ^
            (((3 : ℝ) - 2) / (3 : ℝ)) ≤
      (heC5 3 2 0 * t₀ ^ 2 / (2 : ℝ) ^ 2) *
          ∫ x in Metric.ball (0 : E₃) 2,
            f x ^ (α₀ + 2 / 2 + t₀ - 1) * η x ^ 2 ∂μ +
        (heC4 2 / t₀) *
          ∫ x in Metric.ball (0 : E₃) 2,
            f x ^ (α₀ + 2 / 2 + t₀ - 1) * ‖mgradient I₃ η x‖ ^ 2 ∂μ := by
  intro _ μ V v u f α₀ t₀
  obtain ⟨hdim, hdim_gt2, _, hRic0, hp1, _, _, hadm, _, hvpos, hsol, ⟨x₁, hx₁_ball1, hgrad_pos⟩,
    -⟩ := euclidean_r3_ball_pos_sol_witness
  have hR_pos : (0 : ℝ) < 2 := two_pos
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E₃) hR_pos).ne' measure_ball_lt_top.ne
  obtain ⟨η, hη_smooth, -, hη_01, hη_one, hη_supp, -⟩ :=
    exists_smooth_radial_bump_ball (I := I₃) (0 : E₃) (r₁ := 1) (r₂ := 2) (by norm_num)
  have hη_cd1 : ContMDiff I₃ 𝓘(ℝ) 1 η := hη_smooth.of_le (by simp)
  have hη_nn : ∀ x, 0 ≤ η x := fun x ↦ (hη_01 x).1
  have hx₁_ball2 : x₁ ∈ Metric.ball (0 : E₃) 2 :=
    Metric.ball_subset_ball (by norm_num) hx₁_ball1
  have hv_md : MDifferentiableAt I₃ 𝓘(ℝ) v x₁ :=
    ((hsol.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hx₁_ball2))).mdifferentiableAt
      one_ne_zero
  have hfx₁_eq : f x₁ = ‖mgradient I₃ v x₁‖ ^ 2 / (v x₁) ^ 2 := by
    dsimp only [f, u]
    rw [norm_mgradient_logTransform hp1 hv_md (hvpos x₁ hx₁_ball2), div_pow]
    ring
  have hfx₁_pos : 0 < f x₁ := by rwa [hfx₁_eq]
  have hη_x₁ : η x₁ = 1 := hη_one x₁ (Metric.ball_subset_closedBall hx₁_ball1)
  have hRic : ∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (0 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W := fun x W ↦ by
    rw [hRic0 x W]; simp
  have hadm' : AdmissibleParams (Module.finrank ℝ E₃) 6 2 0 := hdim.symm ▸ hadm
  have ht : heT0 (Module.finrank ℝ E₃) 2 0 0 2 ≤ t₀ := by
    rw [hdim, heT0_zero_kappa]
  have hineq := lemma3_2_integral_inequality_three_le hdim_gt2 hp1 le_rfl hR_pos hadm' hRic
    hsol hvpos hη_cd1 hη_nn hη_supp ht
  dsimp only at hineq
  rw [hdim, heT0_zero_kappa] at hineq
  exact ⟨hV_pos, hsol, hvpos, η, x₁, hη_smooth, hη_nn, hη_one, hη_supp, hx₁_ball1,
    hfx₁_pos, hη_x₁, hineq⟩

end Witness

end Papers.arxiv_2304_08238

end
