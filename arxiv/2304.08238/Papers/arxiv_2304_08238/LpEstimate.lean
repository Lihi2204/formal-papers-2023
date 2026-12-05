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

public import PaperLib.Geometry.Riemannian.PLaplaceLp
public import Papers.arxiv_2304_08238.IntegralInequality

import Papers.arxiv_2304_08238.Counterexamples

/-!
# Local `L^γ` Gradient Estimate on Three-Quarter Geodesic Balls for Lane–Emden Solutions

Formalizes (under standard Lean axioms) the local Sobolev-boosted $L^{\gamma}(B(o, 3R / 4))$ upper
bound for the squared gradient norm $f(y) = \|\nabla u(y)\|^2$ of the logarithmic transform
$u = -(p - 1)\ln v$ of positive weak solutions $v$ to $\Delta_p v + a v^q = 0$ on geodesic balls
$B(o, R)$ of complete boundaryless smooth Riemannian $n$-manifolds ($n \ge 2$, $p > 1$,
$\mathrm{Ric} \ge -(n - 1)\kappa$, $\kappa \ge 0$).

Combining the unified $(n, p, q)$-only normalized pointwise Bochner bound
`Papers.arxiv_2304_08238.lemma3_1_unified_normalized` with the three-quarter ball local $L^\gamma$
gradient engine `RiemannianGeometry.pLaplace_lp_gradient_ball` yields:
1. Explicit $(n, p, q)$-only structural constants `heC6`, `heC7`, and `heC8` (independent of $a$,
   $\kappa$, $R$, $M$, and $v$), together with the Sobolev-boosted exponent `heGamma n p q κ R`;
2. The dimension-general local $L^\gamma$ gradient bound `lemma3_3_lp_bound` ($n \ge 2$, using the
   effective Saloff-Coste Sobolev dimension $\nu = \mathrm{saloffCosteDim}\,n$) and its $n > 2$
   specialization `lemma3_3_lp_bound_three_le` with literal exponent
   $\beta = (\alpha_0 + t_0 + p / 2 - 1) \cdot n / (n - 2)$;
3. A concrete geodesic-ball witness `lemma3_3_euclidean_r3_witness` on `EuclideanSpace ℝ (Fin 3)`
   for the non-constant positive solution $v(x) = 5 - \|x\|^2$ of $\Delta_2 v + 6 v^0 = 0$ on
   $B(0, 2)$, exhibiting strictly positive $L^\beta(B(0, 3R / 4))$ norm while
   $u = \mathrm{logTransform}\,2\,v < 0$ everywhere on $B(0, 2)$.

## Main declarations

* `Papers.arxiv_2304_08238.heGamma`: Sobolev-boosted Moser exponent
  `pLaplaceMoserGamma n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p) κ R`, with `heGamma_def`,
  `heGamma_two`, `heGamma_of_three_le`, `two_lt_heGamma`, and `heGamma_pos`.
* `Papers.arxiv_2304_08238.heC6`, `Papers.arxiv_2304_08238.heC7`,
  `Papers.arxiv_2304_08238.heC8`: explicit $(n, p, q)$-only structural constants for the
  three-quarter ball $L^\gamma$ gradient bound, with definitional, lower-bound, and positivity
  lemmas (`heC6_def`, `heC6_pos`, `heC7_def`, `one_le_heC7`, `heC7_pos`, `heC8_def`, `heC8_pos`).
* `Papers.arxiv_2304_08238.lemma3_3_lp_bound`: local $L^\gamma$ gradient estimate on
  $B(o, 3R / 4)$ for $2 \le n$ with exponent `heGamma n p q κ R`.
* `Papers.arxiv_2304_08238.lemma3_3_lp_bound_three_le`: specialization to $2 < n$ ($n \ge 3$) with
  literal exponent $(\alpha_0 + t_0 + p / 2 - 1) \cdot n / (n - 2)$.
* `Papers.arxiv_2304_08238.lemma3_3_euclidean_r3_witness`: concrete non-constant positive-solution
  witness on $B(0, 2) \subset \mathbb{R}^3$ at $(a, p, q, \kappa) = (6, 2, 0, 0)$ with strictly
  negative logarithmic transform $u < 0$ on $B(0, 2)$ and strictly positive $L^\beta$ norm on
  $B(0, 3 \cdot 2 / 4)$.

## Source correspondence

* `main.tex` (`arXiv:2304.08238`), Section 3.3 (`\label{sec3.3}`,
  lines 887–979):
  - Sobolev-boosted exponent $\beta = (\alpha_0 + t_0 + p / 2 - 1)\frac{n}{n - 2}$ (line 890) and
    $(n, p, q)$-only constants $a_6, a_7, a_8$ (lines 940, 960–964, 970–973):
    `heGamma`, `heC6`, `heC7`, `heC8`.
  - Main local $L^\beta$ gradient bound (Lemma 3.3 `\label{lpbound}`, `\eqref{lpbpund}`, lines
    889–896 and 974–979): `lemma3_3_lp_bound`, `lemma3_3_lp_bound_three_le`.
  - Non-vacuity geodesic-ball witness for Section 3.3: `lemma3_3_euclidean_r3_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative Filter MeasureTheory Metric RiemannianGeometry Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold

/-! ### 1. Explicit `(n, p, q)`-only structural constants and Sobolev-boosted exponent -/

section Constants

/-- Initial Sobolev-boosted Moser exponent
`pLaplaceMoserGamma n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p) κ R`, equal to
`(ν / (ν - 2)) * (heAlpha0 n p q + p / 2 + heT0 n p q κ R - 1)` where `ν = (saloffCosteDim n : ℝ)`.
-/
def heGamma (n : ℕ) (p q κ R : ℝ) : ℝ :=
  pLaplaceMoserGamma n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p) κ R

theorem heGamma_def (n : ℕ) (p q κ R : ℝ) :
    heGamma n p q κ R =
      pLaplaceMoserGamma n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p) κ R := rfl

@[simp, grind =]
theorem heGamma_two (p q κ R : ℝ) :
    heGamma 2 p q κ R = 2 * (heAlpha0 2 p q + p / 2 + heT0 2 p q κ R - 1) := by
  rw [heGamma_def, pLaplaceMoserGamma_two, ← heT0_def]

/-- Formula for `heGamma` in dimensions `3 ≤ n`, where `saloffCosteDim n = n`. -/
theorem heGamma_of_three_le {n : ℕ} (hn : 3 ≤ n) (p q κ R : ℝ) :
    heGamma n p q κ R =
      (heAlpha0 n p q + heT0 n p q κ R + p / 2 - 1) * ((n : ℝ) / ((n : ℝ) - 2)) := by
  rw [heGamma_def, pLaplaceMoserGamma_of_three_le hn, ← heT0_def]
  ring

/-- Strict lower bound `2 < heGamma n p q κ R` for `2 ≤ n`, `1 < p`, and `0 ≤ R`. -/
theorem two_lt_heGamma {n : ℕ} (hn : 2 ≤ n) {p q κ R : ℝ} (hp : 1 < p) (hR : 0 ≤ R) :
    2 < heGamma n p q κ R := by
  rw [heGamma_def]
  exact two_lt_pLaplaceMoserGamma hn hp (three_halves_le_heAlpha0 n p q) hR

/-- Positivity of `heGamma n p q κ R` for `2 ≤ n`, `1 < p`, and `0 ≤ R`. -/
theorem heGamma_pos {n : ℕ} (hn : 2 ≤ n) {p q κ R : ℝ} (hp : 1 < p) (hR : 0 ≤ R) :
    0 < heGamma n p q κ R :=
  zero_lt_two.trans (two_lt_heGamma hn hp hR)

/-- Scaled cutoff-gradient constant `a_6(n, p, q) = pLaplaceMoserC6 p (heAlpha0 n p q)`, depending
only on `(n, p, q)`. -/
def heC6 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC6 p (heAlpha0 n p q)

theorem heC6_def (n : ℕ) (p q : ℝ) :
    heC6 n p q = pLaplaceMoserC6 p (heAlpha0 n p q) := rfl

/-- `heC6 n p q` is strictly positive whenever `1 < p`. -/
theorem heC6_pos {n : ℕ} {p q : ℝ} (hp : 1 < p) : 0 < heC6 n p q := by
  rw [heC6_def]
  exact pLaplaceMoserC6_pos hp (three_halves_le_heAlpha0 n p q)

/-- Combined polynomial base constant
`a_7(n, p, q) = pLaplaceMoserC7 n p (heAlpha0 n p q) (heBeta n p q)`, depending only on
`(n, p, q)`. -/
def heC7 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC7 n p (heAlpha0 n p q) (heBeta n p q)

theorem heC7_def (n : ℕ) (p q : ℝ) :
    heC7 n p q = pLaplaceMoserC7 n p (heAlpha0 n p q) (heBeta n p q) := rfl

/-- Lower bound `1 ≤ heC7 n p q` whenever `2 ≤ n` and `1 < p`. -/
theorem one_le_heC7 {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 1 ≤ heC7 n p q := by
  rw [heC7_def]
  exact one_le_pLaplaceMoserC7 hn hp (three_halves_le_heAlpha0 n p q) (heBeta_pos hn hp)

/-- `heC7 n p q` is strictly positive whenever `2 ≤ n` and `1 < p`. -/
theorem heC7_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heC7 n p q :=
  zero_lt_one.trans_le (one_le_heC7 hn hp)

/-- Local `L^γ` gradient constant
`a_8(n, p, q) = pLaplaceMoserC8 n p (heAlpha0 n p q) (heBeta n p q)` on three-quarter geodesic
balls, depending only on `(n, p, q)`. -/
def heC8 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC8 n p (heAlpha0 n p q) (heBeta n p q)

theorem heC8_def (n : ℕ) (p q : ℝ) :
    heC8 n p q = pLaplaceMoserC8 n p (heAlpha0 n p q) (heBeta n p q) := rfl

/-- `heC8 n p q` is strictly positive whenever `2 ≤ n` and `1 < p`. -/
theorem heC8_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heC8 n p q := by
  rw [heC8_def]
  exact pLaplaceMoserC8_pos hn hp (three_halves_le_heAlpha0 n p q) (heBeta_pos hn hp)

end Constants

/-! ### 2. Local `L^γ` gradient estimate on three-quarter geodesic balls -/

section LpEstimate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_LpEstimate : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_LpEstimate :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-- Local `L^γ` gradient estimate on three-quarter geodesic balls (`2 ≤ n`): on a complete
boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature bounded below by
`-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds, and `v` is a
strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then the squared gradient norm
`f y = ‖∇(logTransform p v)(y)‖²` satisfies the local `L^γ` upper bound on `B(o, 3R / 4)` with
exponent `γ = heGamma n p q κ R`, base exponent `t₀ = heT0 n p q κ R`, and `(n, p, q)`-only
constant `heC8 n p q`. -/
theorem lemma3_3_lp_bound
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ R : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x) :
    let n : ℕ := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let V : ℝ := μ.real (Metric.ball o R)
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let t₀ : ℝ := heT0 n p q κ R
    let γ : ℝ := heGamma n p q κ R
    (∫ x in Metric.ball o (3 * R / 4), f x ^ γ ∂μ) ^ (1 / γ) ≤
      heC8 n p q * V ^ (1 / γ) * (t₀ ^ 2 / R ^ 2) := by
  intro n μ V u f t₀ γ
  have hu₁ : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball o R) := hv.contMDiffOn_logTransform hvpos
  have hpt := fun x (hx : x ∈ Metric.ball o R) (hfx : 0 < ‖mgradient I u x‖ ^ 2) ↦
    lemma3_1_unified_normalized hn hp hadm Metric.isOpen_ball (fun y _ W ↦ hRic y W) hv hvpos hx hfx
  have hlp := pLaplace_lp_gradient_ball hn hp (three_halves_le_heAlpha0 n p q)
    (heBeta_pos hn hp) hκ hR hRic o hu₁ hpt
  dsimp only at hlp
  rwa [← heC8_def, ← heT0_def, ← heGamma_def] at hlp

/-- Local `L^β` gradient estimate on three-quarter geodesic balls in dimensions `n > 2`: on a
complete boundaryless smooth Riemannian `n`-manifold (`2 < n`) with global Ricci curvature bounded
below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds, and `v` is
a strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then the squared gradient
norm `f y = ‖∇(logTransform p v)(y)‖²` satisfies the local `L^β` upper bound on `B(o, 3R / 4)` with
literal Sobolev-boosted exponent `β = (heAlpha0 n p q + t₀ + p / 2 - 1) * (n / (n - 2))`,
`t₀ = heT0 n p q κ R`, and `(n, p, q)`-only constant `heC8 n p q`. -/
theorem lemma3_3_lp_bound_three_le
    (hn : 2 < Module.finrank ℝ E) {p a q κ R : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x) :
    let n : ℕ := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let V : ℝ := μ.real (Metric.ball o R)
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    let t₀ : ℝ := heT0 n p q κ R
    let β : ℝ := (heAlpha0 n p q + t₀ + p / 2 - 1) * ((n : ℝ) / ((n : ℝ) - 2))
    (∫ x in Metric.ball o (3 * R / 4), f x ^ β ∂μ) ^ (1 / β) ≤
      heC8 n p q * V ^ (1 / β) * (t₀ ^ 2 / R ^ 2) := by
  intro n μ V u f t₀ β
  have hgen := lemma3_3_lp_bound (by omega) hp hκ hR hadm hRic hv hvpos
  dsimp only at hgen
  rwa [heGamma_of_three_le (show 3 ≤ n by omega)] at hgen

end LpEstimate

/-! ### 3. Concrete `[Nontrivial]` geodesic-ball witness on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Concrete `[Nontrivial]` geodesic-ball witness on `EuclideanSpace ℝ (Fin 3)` (`n = 3 > 2`,
`o = 0`, `R = 2`, `(a, p, q, κ) = (6, 2, 0, 0)`) with the non-constant positive weak solution
`v x = 5 - ‖x‖ ^ 2` of `Δ_2 v + 6 v^0 = 0` on `B(0, 2)`: the volume `V = μ.real (B(0, 2))` is
strictly positive, `v` is strictly positive on `B(0, 2)` while its logarithmic transform
`u = logTransform 2 v` is strictly negative everywhere on `B(0, 2)`, the `L^β` seminorm of
`f y = ‖∇u(y)‖²` on `B(0, 3 * 2 / 4)` is strictly positive, and the `n > 2` local `L^β` gradient
upper bound holds on `B(0, 3 * 2 / 4)`. -/
theorem lemma3_3_euclidean_r3_witness :
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₃) (n := ∞)
    let μ := TauCeti.riemannianVolume I₃ E₃
    let V : ℝ := μ.real (Metric.ball (0 : E₃) 2)
    let v : E₃ → ℝ := fun x ↦ 5 - ‖x‖ ^ 2
    let u : E₃ → ℝ := logTransform 2 v
    let f : E₃ → ℝ := fun y ↦ ‖mgradient I₃ u y‖ ^ 2
    let t₀ : ℝ := heT0 3 2 0 0 2
    let β : ℝ := (heAlpha0 3 2 0 + t₀ + (2 : ℝ) / 2 - 1) * ((3 : ℝ) / ((3 : ℝ) - 2))
    0 < V ∧
    IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 (Metric.ball (0 : E₃) 2) v ∧
    (∀ x ∈ Metric.ball (0 : E₃) 2, 0 < v x) ∧
    (∀ x ∈ Metric.ball (0 : E₃) 2, logTransform 2 v x < 0) ∧
    0 < (∫ x in Metric.ball (0 : E₃) (3 * 2 / 4), f x ^ β ∂μ) ^ (1 / β) ∧
    (∫ x in Metric.ball (0 : E₃) (3 * 2 / 4), f x ^ β ∂μ) ^ (1 / β) ≤
      heC8 3 2 0 * V ^ (1 / β) * (t₀ ^ 2 / (2 : ℝ) ^ 2) := by
  intro _ μ V v u f t₀ β
  obtain ⟨hdim, hdim_gt2, _, hRic0, hp1, _, _, hadm, _, hvpos, hsol, ⟨x₁, hx₁_ball1, hgrad_pos⟩,
    -⟩ := euclidean_r3_ball_pos_sol_witness
  have hR_pos : (0 : ℝ) < 2 := two_pos
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ (0 : E₃) hR_pos).ne' measure_ball_lt_top.ne
  have hu_neg : ∀ x ∈ Metric.ball (0 : E₃) 2, logTransform 2 v x < 0 := fun x hx ↦ by
    have hnorm : ‖x‖ < 2 := by simpa only [mem_ball_zero_iff] using hx
    have hnn : 0 ≤ ‖x‖ := norm_nonneg x
    have hv_gt1 : 1 < v x := by dsimp only [v]; nlinarith
    have hlog : 0 < Real.log (v x) := Real.log_pos hv_gt1
    rw [logTransform_def]
    linarith
  have hRic : ∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (0 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W := fun x W ↦ by
    rw [hRic0 x W]; simp
  have hadm' : AdmissibleParams (Module.finrank ℝ E₃) 6 2 0 := hdim.symm ▸ hadm
  have hub := lemma3_3_lp_bound_three_le hdim_gt2 hp1 le_rfl hR_pos hadm' hRic hsol hvpos
  dsimp only at hub
  rw [hdim] at hub
  have hβ_pos : 0 < β := by
    have hγ := heGamma_pos (n := 3) (by decide) hp1 hR_pos.le (q := 0) (κ := 0)
    rwa [heGamma_of_three_le (le_refl 3)] at hγ
  have hu₁ : ContMDiffOn I₃ 𝓘(ℝ) 1 u (Metric.ball (0 : E₃) 2) :=
    hsol.contMDiffOn_logTransform hvpos
  have hf_cont : ContinuousOn f (Metric.ball (0 : E₃) 2) :=
    continuousOn_norm_sq_mgradient_of_contMDiffOn Metric.isOpen_ball hu₁
  have hG_cont : ContinuousOn (fun x : E₃ ↦ f x ^ β) (Metric.ball (0 : E₃) 2) :=
    hf_cont.rpow_const fun _ _ ↦ Or.inr hβ_pos.le
  have hcl_sub : Metric.closedBall (0 : E₃) (3 * 2 / 4) ⊆ Metric.ball (0 : E₃) 2 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hG_int : IntegrableOn (fun x : E₃ ↦ f x ^ β) (Metric.ball (0 : E₃) (3 * 2 / 4)) μ :=
    ((hG_cont.mono hcl_sub).integrableOn_compact
      (isCompact_closedBall (0 : E₃) (3 * 2 / 4))).mono_set Metric.ball_subset_closedBall
  have hx₁_ball34 : x₁ ∈ Metric.ball (0 : E₃) (3 * 2 / 4) :=
    Metric.ball_subset_ball (by norm_num) hx₁_ball1
  have hx₁_ball2 : x₁ ∈ Metric.ball (0 : E₃) 2 :=
    Metric.ball_subset_ball (by norm_num) hx₁_ball1
  have hv_md : MDifferentiableAt I₃ 𝓘(ℝ) v x₁ :=
    (hsol.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hx₁_ball2)).mdifferentiableAt
      one_ne_zero
  have hfx₁_eq : f x₁ = ‖mgradient I₃ v x₁‖ ^ 2 / (v x₁) ^ 2 := by
    dsimp only [f, u]
    rw [norm_mgradient_logTransform hp1 hv_md (hvpos x₁ hx₁_ball2), div_pow]
    ring
  have hGx₁_pos : 0 < f x₁ ^ β := Real.rpow_pos_of_pos (hfx₁_eq ▸ hgrad_pos) β
  have hnhds : {x : E₃ | f x₁ ^ β / 2 < f x ^ β} ∩ Metric.ball (0 : E₃) (3 * 2 / 4) ∈ 𝓝 x₁ := by
    refine Filter.inter_mem ?_ (Metric.isOpen_ball.mem_nhds hx₁_ball34)
    have hcontAt : ContinuousAt (fun x : E₃ ↦ f x ^ β) x₁ :=
      hG_cont.continuousAt (Metric.isOpen_ball.mem_nhds hx₁_ball2)
    exact hcontAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hGx₁_pos))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  have hBδ_sub : Metric.ball x₁ δ ⊆ Metric.ball (0 : E₃) (3 * 2 / 4) :=
    fun x hx ↦ (hδ_sub hx).2
  have hμBδ_lt : μ (Metric.ball x₁ δ) < ⊤ := measure_ball_lt_top
  have hμBδ_pos : 0 < μ.real (Metric.ball x₁ δ) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ x₁ hδ_pos).ne' hμBδ_lt.ne
  have hpos_int : 0 < ∫ x in Metric.ball (0 : E₃) (3 * 2 / 4), f x ^ β ∂μ := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := hμBδ_lt.ne))
      (hG_int.mono_set hBδ_sub) Metric.isOpen_ball.measurableSet
      fun x hx ↦ (hδ_sub hx).1.le
    rw [setIntegral_const, smul_eq_mul] at h1
    have h2 := setIntegral_mono_set hG_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) (Eventually.of_forall hBδ_sub)
    have hprod_pos : 0 < μ.real (Metric.ball x₁ δ) * (f x₁ ^ β / 2) := by positivity
    exact hprod_pos.trans_le (h1.trans h2)
  exact ⟨hV_pos, hsol, hvpos, hu_neg, Real.rpow_pos_of_pos hpos_int (1 / β), hub⟩

end Witness

end Papers.arxiv_2304_08238

end
