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

public import PaperLib.Geometry.Riemannian.PLaplaceMoser
public import Papers.arxiv_2304_08238.LpEstimate

import Papers.arxiv_2304_08238.Counterexamples

/-!
# Moser Iteration, Local Gradient Estimates, Liouville Theorems, and Harnack Inequality

Formalizes (under standard Lean axioms) the main theorems of He, Wang, and Wei, *Gradient estimate
for solutions of the equation $\Delta_p v + a v^q = 0$ on a complete Riemannian manifold*
(`main.tex`, `arXiv:2304.08238`), closing the Moser iteration chain
from the three-quarter ball local $L^\gamma$ estimate (`Papers.arxiv_2304_08238.LpEstimate`)
through the Nash–Moser engine (`PaperLib.Geometry.Riemannian.PLaplaceMoser`).

All main theorems hold for every complete boundaryless smooth Riemannian $n$-manifold of dimension
$n \ge 2$ (strictly generalizing the paper's $n > 2$ assumption via the effective Saloff-Coste
Sobolev dimension $\nu = \mathrm{saloffCosteDim}\,n$) with Ricci curvature bounded below by
$-(n - 1)\kappa g$ ($\kappa \ge 0$), every $p > 1$, and every admissible tuple $(a, p, q)$,
with explicit $(n, p, q)$-only constants independent of $a$, $\kappa$, $R$, $M$, and $v$:
1. **Explicit Moser and gradient/Harnack constants**: `heC9`, `heC10`, `heC11`, `heGradConst`, and
   `heHarnackConst`, together with definitional and positivity APIs;
2. **Lemma 3.4 (`lemma3_4_moser_linfty`)**: local $L^\infty$ bound on $B(o, R / 2)$ for
   $f = \|\nabla u\|^2$ ($u = \mathrm{logTransform}\,p\,v$) in pointwise, `BddAbove` + `sSup`, and
   `eLpNorm · ⊤` forms;
3. **Theorem 1.1 (`theorem1_1_gradient_estimate`, `theorem1_1_pHarmonic`) and Corollary 1.2
   (`corollary1_2_gradient_estimate`)**: local gradient estimate on $B(o, R / 2)$ for
   $\|\nabla v\|^2 / v^2$ under `AdmissibleParams`, its $a = 0$ specialization recovering
   Wang–Zhang's $(n, p)$-only gradient estimate for positive $p$-harmonic functions, and the
   sign-split corollary under `CorollaryParams`;
4. **Theorem 1.3 (`theorem1_3_const_of_nonneg_ricci`, `theorem1_3_liouville`,
   `theorem1_3_liouville_noncompact`, `theorem1_3_liouville_of_corollaryParams`) and Remark 1
   item (3) (`remark1_3_semilinear_liouville`, `remark1_3_semilinear_liouville_noncompact`)**:
   global constancy and vanishing gradient for all admissible $a \in \mathbb{R}$ when
   $\mathrm{Ric} \ge 0$ (forcing $a = 0$ on nonempty manifolds), together with the sharp Liouville
   non-existence theorems under $a \ne 0$ (equivalently `CorollaryParams`) and their $p = 2$,
   $a > 0$, $q < (n + 3) / (n - 1)$ semilinear specialization on nonempty or non-compact manifolds;
5. **Theorem 1.4 (`\label{thm1.6}`, `theorem1_4_global_gradient_bound`, `theorem1_4_harnack`)**:
   global logarithmic gradient bound and two-sided Harnack inequality on complete manifolds with
   $\mathrm{Ric} \ge -(n - 1)\kappa g$ ($\kappa \ge 0$);
6. **Concrete joint-hypothesis witnesses** on `EuclideanSpace ℝ (Fin 3)` for Theorem 1.1 /
   Corollary 1.2, Theorem 1.3, and Theorem 1.4.

## Main declarations

* **Explicit `(n, p, q)`-only constants**:
  `Papers.arxiv_2304_08238.heC9` (`heC9_def`, `one_le_heC9`, `heC9_pos`),
  `Papers.arxiv_2304_08238.heC10` (`heC10_def`, `heC10_two`, `heC10_pos`),
  `Papers.arxiv_2304_08238.heC11` (`heC11_def`, `heC11_eq`, `heC11_pos`),
  `Papers.arxiv_2304_08238.heGradConst` (`heGradConst_def`, `heGradConst_pos`),
  `Papers.arxiv_2304_08238.heHarnackConst` (`heHarnackConst_def`, `heHarnackConst_pos`,
  `sq_heHarnackConst`).
* **Section 3.4 Moser $L^\infty$ estimate (Lemma 3.4)**:
  `Papers.arxiv_2304_08238.lemma3_4_moser_linfty`.
* **Theorem 1.1 and Corollary 1.2**: `Papers.arxiv_2304_08238.theorem1_1_gradient_estimate`,
  `Papers.arxiv_2304_08238.theorem1_1_pHarmonic`,
  `Papers.arxiv_2304_08238.corollary1_2_gradient_estimate`.
* **Theorem 1.3 and Remark 1 item (3) (constancy and Liouville non-existence)**:
  `Papers.arxiv_2304_08238.theorem1_3_const_of_nonneg_ricci`,
  `Papers.arxiv_2304_08238.theorem1_3_liouville`,
  `Papers.arxiv_2304_08238.theorem1_3_liouville_noncompact`,
  `Papers.arxiv_2304_08238.theorem1_3_liouville_of_corollaryParams`,
  `Papers.arxiv_2304_08238.remark1_3_semilinear_liouville`,
  `Papers.arxiv_2304_08238.remark1_3_semilinear_liouville_noncompact`.
* **Theorem 1.4 (`\label{thm1.6}`, global gradient bound and Harnack inequality)**:
  `Papers.arxiv_2304_08238.theorem1_4_global_gradient_bound`,
  `Papers.arxiv_2304_08238.theorem1_4_harnack`.
* **Concrete joint-hypothesis witnesses**:
  `Papers.arxiv_2304_08238.theorem1_1_and_corollary1_2_euclidean_r3_witness`,
  `Papers.arxiv_2304_08238.theorem1_3_liouville_euclidean_r3_witness`,
  `Papers.arxiv_2304_08238.theorem1_4_harnack_euclidean_r3_witness`.

## Source correspondence

* `main.tex` (`arXiv:2304.08238`), Section 3.4 (`\label{sec3.4}`,
  lines 982–1046):
  - Moser iteration constants $a_9, a_{10}, a_{11}$ (lines 1017–1020, 1037–1040, 1045):
    `heC9`, `heC10`, `heC11`.
  - Lemma 3.4 (`\label{bound}`, lines 983–988): `lemma3_4_moser_linfty`.
* `main.tex` (`arXiv:2304.08238`), Section 1 (lines 215–288) and
  Section 3.4 (lines 1048–1120):
  - Theorem 1.1 (`\label{thm1}`, lines 215–230 and 1049–1062) and Wang–Zhang $a = 0$ remark
    (line 232): `heGradConst`, `theorem1_1_gradient_estimate`, `theorem1_1_pHarmonic`.
  - Corollary 1.2 (`\label{cor2}`, lines 235–251 and 1065–1075):
    `corollary1_2_gradient_estimate`.
  - Theorem 1.3 (`\label{thm2}`, lines 254–256 and 1077–1090) and Remark 1 item (3) (lines
    267–275): `theorem1_3_const_of_nonneg_ricci`, `theorem1_3_liouville`,
    `theorem1_3_liouville_noncompact`, `theorem1_3_liouville_of_corollaryParams`,
    `remark1_3_semilinear_liouville`, `remark1_3_semilinear_liouville_noncompact`.
  - Theorem 1.4 (`\label{thm1.6}`, lines 279–288 and 1093–1120):
    `heHarnackConst`, `theorem1_4_global_gradient_bound`, `theorem1_4_harnack`.

## Formalization Notes

* **Omitted $a \ne 0$ hypothesis in Theorem 1.3 (`\label{thm2}`, lines 254–256 and 1089)**:
  Theorem 1.3 states non-existence of positive solutions for all $(a, p, q)$ satisfying
  `\eqref{cond1}` or `\eqref{cond2}`, and line 1089 concludes that $v = \mathrm{const} > 0$ with
  $\Delta_p v = 0$ contradicts `\eqref{equ0}`. When $a = 0$, `\eqref{cond1}` holds identically and
  `\eqref{cond2}` is independent of $a$, while every positive constant solves $\Delta_p v = 0$, as
  witnessed by `erratum_thm2_a_eq_zero` on $\mathbb{R}^3$ at $(a, p, q) = (0, 2, 2)$ with
  $v \equiv 1$. `theorem1_3_const_of_nonneg_ricci` proves the sharp general rigidity conclusion
  valid for all $a \in \mathbb{R}$ (constancy plus `Nonempty M → a = 0`), while
  `theorem1_3_liouville`, `theorem1_3_liouville_noncompact`, and
  `theorem1_3_liouville_of_corollaryParams` supply the non-existence theorems under `a ≠ 0` (or
  `CorollaryParams`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_08238

open Bundle CovariantDerivative Filter MeasureTheory Metric RiemannianGeometry Set TauCeti
  TauCeti.Manifold Topology
open scoped ContDiff ENNReal Manifold

/-! ### 1. Explicit `(n, p, q)`-only Moser, gradient, and Harnack constants -/

section Constants

/-- Single-step Nash–Moser iteration constant
`a_9(n, p, q) = pLaplaceMoserC9 n p (heAlpha0 n p q)`, depending only on `(n, p, q)`. -/
def heC9 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC9 n p (heAlpha0 n p q)

/-- Definitional unfolding of `heC9`. -/
theorem heC9_def (n : ℕ) (p q : ℝ) :
    heC9 n p q = pLaplaceMoserC9 n p (heAlpha0 n p q) := rfl

/-- Lower bound `1 ≤ heC9 n p q` for all parameters. -/
theorem one_le_heC9 (n : ℕ) (p q : ℝ) : 1 ≤ heC9 n p q := by
  rw [heC9_def]
  exact one_le_pLaplaceMoserC9 n p (heAlpha0 n p q)

/-- Strict positivity of `heC9 n p q` for all parameters. -/
theorem heC9_pos (n : ℕ) (p q : ℝ) : 0 < heC9 n p q :=
  zero_lt_one.trans_le (one_le_heC9 n p q)

/-- Cumulative Nash–Moser product constant
`a_10(n, p, q) = pLaplaceMoserC10 n p (heAlpha0 n p q)`, depending only on `(n, p, q)`. -/
def heC10 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC10 n p (heAlpha0 n p q)

/-- Definitional unfolding of `heC10`. -/
theorem heC10_def (n : ℕ) (p q : ℝ) :
    heC10 n p q = pLaplaceMoserC10 n p (heAlpha0 n p q) := rfl

/-- Evaluation of `heC10` in dimension `n = 2`. -/
@[simp, grind =]
theorem heC10_two (p q : ℝ) :
    heC10 2 p q = heC9 2 p q * Real.exp 8 * 256 := by
  rw [heC10_def, pLaplaceMoserC10_two, ← heC9_def]

/-- Strict positivity of `heC10 n p q` for all parameters. -/
theorem heC10_pos (n : ℕ) (p q : ℝ) : 0 < heC10 n p q := by
  rw [heC10_def]
  exact pLaplaceMoserC10_pos n p (heAlpha0 n p q)

/-- Full Nash–Moser `L^∞` constant
`a_11(n, p, q) = pLaplaceMoserC11 n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p)` for
`‖∇(logTransform p v)‖²`, depending only on `(n, p, q)`. -/
def heC11 (n : ℕ) (p q : ℝ) : ℝ :=
  pLaplaceMoserC11 n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p)

/-- Definitional unfolding of `heC11`. -/
theorem heC11_def (n : ℕ) (p q : ℝ) :
    heC11 n p q = pLaplaceMoserC11 n p (heAlpha0 n p q) (heBeta n p q) (bochnerC1 n p) := rfl

/-- Factorization `heC11 n p q = heC10 n p q * heC8 n p q * heBaseCoeff n p q ^ 2`. -/
theorem heC11_eq (n : ℕ) (p q : ℝ) :
    heC11 n p q = heC10 n p q * heC8 n p q * heBaseCoeff n p q ^ 2 := by
  rw [heC11_def, pLaplaceMoserC11_def, heC10_def, heC8_def, heBaseCoeff_def]

/-- Strict positivity of `heC11 n p q` whenever `2 ≤ n` and `1 < p`. -/
theorem heC11_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heC11 n p q := by
  rw [heC11_def]
  exact pLaplaceMoserC11_pos hn hp (three_halves_le_heAlpha0 n p q) (heBeta_pos hn hp)

/-- Explicit `(n, p, q)`-only gradient estimate constant `heC11 n p q / (p - 1) ^ 2` bounding
`‖∇v‖² / v²` on half-balls. -/
def heGradConst (n : ℕ) (p q : ℝ) : ℝ :=
  heC11 n p q / (p - 1) ^ 2

/-- Definitional unfolding of `heGradConst`. -/
theorem heGradConst_def (n : ℕ) (p q : ℝ) :
    heGradConst n p q = heC11 n p q / (p - 1) ^ 2 := rfl

/-- Strict positivity of `heGradConst n p q` whenever `2 ≤ n` and `1 < p`. -/
theorem heGradConst_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) : 0 < heGradConst n p q := by
  rw [heGradConst_def]
  have h11 : 0 < heC11 n p q := heC11_pos hn hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  positivity

/-- Explicit `(n, p, q)`-only Harnack constant `Real.sqrt (heGradConst n p q)` for global
logarithmic gradient and Harnack bounds. -/
def heHarnackConst (n : ℕ) (p q : ℝ) : ℝ :=
  Real.sqrt (heGradConst n p q)

/-- Definitional unfolding of `heHarnackConst`. -/
theorem heHarnackConst_def (n : ℕ) (p q : ℝ) :
    heHarnackConst n p q = Real.sqrt (heGradConst n p q) := rfl

/-- Strict positivity of `heHarnackConst n p q` whenever `2 ≤ n` and `1 < p`. -/
theorem heHarnackConst_pos {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) :
    0 < heHarnackConst n p q := by
  rw [heHarnackConst_def]
  exact Real.sqrt_pos.mpr (heGradConst_pos hn hp)

/-- Square identity `heHarnackConst n p q ^ 2 = heGradConst n p q` for `2 ≤ n` and `1 < p`. -/
theorem sq_heHarnackConst {n : ℕ} (hn : 2 ≤ n) {p q : ℝ} (hp : 1 < p) :
    heHarnackConst n p q ^ 2 = heGradConst n p q := by
  rw [heHarnackConst_def, Real.sq_sqrt (heGradConst_pos hn hp).le]

end Constants

/-! ### 2. Main theorems on complete Riemannian manifolds (`n ≥ 2`) -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]

local instance instManifoldOne_MainTheorems : IsManifold I 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
local instance instContRiem_MainTheorems :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
    (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! #### Moser `L^∞` estimate for `‖∇u‖²` on half-balls -/

/-- **Moser `L^∞` gradient estimate on half-balls (`2 ≤ n`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds,
and `v` is a strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then
`f y = ‖∇(logTransform p v)(y)‖²` is bounded on `B(o, R / 2)` by
`heC11 n p q * ((1 + √κ * R)² / R²)` pointwise, in supremum (`BddAbove` and `sSup`), and in
essential supremum (`eLpNorm · ⊤` with respect to the Riemannian volume measure). -/
theorem lemma3_4_moser_linfty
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
    let u : M → ℝ := logTransform p v
    let f : M → ℝ := fun y ↦ ‖mgradient I u y‖ ^ 2
    (∀ x ∈ Metric.ball o (R / 2),
      f x ≤ heC11 n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)) ∧
    BddAbove (f '' Metric.ball o (R / 2)) ∧
    sSup (f '' Metric.ball o (R / 2)) ≤
      heC11 n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2) ∧
    eLpNorm f ⊤ ((TauCeti.riemannianVolume I M).restrict (Metric.ball o (R / 2))) ≤
      ENNReal.ofReal (heC11 n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)) := by
  intro n u f
  have hu₁ : ContMDiffOn I 𝓘(ℝ) 1 u (Metric.ball o R) := hv.contMDiffOn_logTransform hvpos
  have hpt := fun x (hx : x ∈ Metric.ball o R) (hfx : 0 < ‖mgradient I u x‖ ^ 2) ↦
    lemma3_1_unified_normalized hn hp hadm Metric.isOpen_ball (fun y _ W ↦ hRic y W) hv hvpos hx hfx
  have hα₀ : (3 : ℝ) / 2 ≤ heAlpha0 n p q := three_halves_le_heAlpha0 n p q
  have hβ : 0 < heBeta n p q := heBeta_pos hn hp
  have hpw : ∀ x ∈ Metric.ball o (R / 2),
      f x ≤ heC11 n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2) := fun x hx ↦ by
    have h := pLaplace_moser_gradient_ball hn hp hα₀ hβ hκ hR hRic o hu₁ hpt hx
    rwa [← heC11_def, div_pow] at h
  obtain ⟨hbdd, hsup⟩ := pLaplace_moser_sSup_gradient_ball hn hp hα₀ hβ hκ hR hRic o hu₁ hpt
  rw [← heC11_def, div_pow] at hsup
  have hess := pLaplace_moser_eLpNorm_top_gradient_ball hn hp hα₀ hβ hκ hR hRic o hu₁ hpt
  rw [← heC11_def, div_pow] at hess
  exact ⟨hpw, hbdd, hsup, hess⟩

/-! #### Local gradient estimates on half-balls -/

/-- **Local gradient estimate on half-balls under `AdmissibleParams` (`2 ≤ n`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `AdmissibleParams n a p q` holds,
and `v` is a strictly positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then
`g y = ‖∇v(y)‖² / v(y)²` is bounded above on `B(o, R / 2)` by
`heGradConst n p q * ((1 + √κ * R)² / R²)` both pointwise and in supremum. -/
theorem theorem1_1_gradient_estimate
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
    let g : M → ℝ := fun y ↦ ‖mgradient I v y‖ ^ 2 / v y ^ 2
    (∀ x ∈ Metric.ball o (R / 2),
      g x ≤ heGradConst n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)) ∧
    BddAbove (g '' Metric.ball o (R / 2)) ∧
    sSup (g '' Metric.ball o (R / 2)) ≤
      heGradConst n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2) := by
  intro n g
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp1_sq : 0 < (p - 1) ^ 2 := sq_pos_of_pos hp1
  have hmoser := (lemma3_4_moser_linfty hn hp hκ hR hadm hRic hv hvpos).1
  set B : ℝ := heGradConst n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)
  have hpw : ∀ x ∈ Metric.ball o (R / 2), g x ≤ B := fun x hx ↦ by
    have hxR : x ∈ Metric.ball o R := Metric.ball_subset_ball (by linarith) hx
    have hv_md : MDifferentiableAt I 𝓘(ℝ) v x :=
      (hv.contMDiffOn.contMDiffAt (Metric.isOpen_ball.mem_nhds hxR)).mdifferentiableAt one_ne_zero
    have hnorm := norm_mgradient_logTransform hp hv_md (hvpos x hxR)
    have hfg : ‖mgradient I (logTransform p v) x‖ ^ 2 = (p - 1) ^ 2 * g x := by
      dsimp only [g]
      rw [hnorm, div_pow, mul_pow]
      ring
    have hx_le := hmoser x hx
    dsimp only at hx_le
    rw [hfg] at hx_le
    have hdiv := div_le_div_of_nonneg_right hx_le hp1_sq.le
    rw [mul_div_cancel_left₀ _ hp1_sq.ne'] at hdiv
    refine hdiv.trans_eq ?_
    dsimp only [B]
    rw [heGradConst_def]
    ring
  refine ⟨hpw, ⟨B, ?_⟩, csSup_le ⟨g o, o, Metric.mem_ball_self (half_pos hR), rfl⟩ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hpw y hy
  · rintro _ ⟨y, hy, rfl⟩
    exact hpw y hy

/-- **Wang–Zhang local gradient estimate for positive `p`-harmonic functions (`a = 0`, `2 ≤ n`).**
Specialization of `theorem1_1_gradient_estimate` to `a = 0` (`Δ_p v = 0`) requiring no
`AdmissibleParams` hypothesis, with purely `(n, p)`-dependent constant `heGradConst n p 0`. -/
theorem theorem1_1_pHarmonic
    (hn : 2 ≤ Module.finrank ℝ E) {p q κ R : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p 0 q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x) :
    let n : ℕ := Module.finrank ℝ E
    let g : M → ℝ := fun y ↦ ‖mgradient I v y‖ ^ 2 / v y ^ 2
    (∀ x ∈ Metric.ball o (R / 2),
      g x ≤ heGradConst n p 0 * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)) ∧
    BddAbove (g '' Metric.ball o (R / 2)) ∧
    sSup (g '' Metric.ball o (R / 2)) ≤
      heGradConst n p 0 * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2) := by
  have hv0 : IsLaneEmdenPLaplaceSolOn I p 0 0 (Metric.ball o R) v := by
    rw [isLaneEmdenPLaplaceSolOn_iff] at hv ⊢
    have hnonlin : laneEmdenNonlin 0 q = laneEmdenNonlin 0 0 := funext fun s ↦ by simp
    rwa [← hnonlin]
  exact theorem1_1_gradient_estimate hn hp hκ hR
    (admissibleParams_zero_a (Module.finrank ℝ E) p 0) hRic hv0 hvpos

/-- **Local gradient estimate under the sign-split parameter regime (`2 ≤ n`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `0 < R`, `CorollaryParams n a p q` holds
(i.e. `a > 0 ∧ q < (n + 3) / (n - 1) * (p - 1)` or `a < 0 ∧ q > p - 1`), and `v` is a strictly
positive weak solution of `Δ_p v + a v^q = 0` on `B(o, R)`, then `g y = ‖∇v(y)‖² / v(y)²` is
bounded above on `B(o, R / 2)` by `heGradConst n p q * ((1 + √κ * R)² / R²)` both pointwise and in
supremum. -/
theorem corollary1_2_gradient_estimate
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ R : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ) (hR : 0 < R)
    (hcor : CorollaryParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {o : M} {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q (Metric.ball o R) v)
    (hvpos : ∀ x ∈ Metric.ball o R, 0 < v x) :
    let n : ℕ := Module.finrank ℝ E
    let g : M → ℝ := fun y ↦ ‖mgradient I v y‖ ^ 2 / v y ^ 2
    (∀ x ∈ Metric.ball o (R / 2),
      g x ≤ heGradConst n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2)) ∧
    BddAbove (g '' Metric.ball o (R / 2)) ∧
    sSup (g '' Metric.ball o (R / 2)) ≤
      heGradConst n p q * ((1 + Real.sqrt κ * R) ^ 2 / R ^ 2) :=
  theorem1_1_gradient_estimate hn hp hκ hR
    ((corollaryParams_iff_admissibleParams_and_ne_zero hn hp).mp hcor).1 hRic hv hvpos

/-! #### Global constancy and Liouville non-existence for `Ric ≥ 0` -/

/-- **Global constancy and parameter rigidity for nonnegative Ricci curvature (`2 ≤ n`, all `a`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with nonnegative Ricci
curvature `Ric ≥ 0`, if `1 < p`, `AdmissibleParams n a p q` holds, and `v` is a global strictly
positive weak solution of `Δ_p v + a v^q = 0` on `Set.univ`, then `∇v = 0` everywhere, `v` is
globally constant on `M`, and `a = 0` whenever `M` is nonempty. -/
theorem theorem1_3_const_of_nonneg_ricci
    (hn : 2 ≤ Module.finrank ℝ E) {p a q : ℝ}
    (hp : 1 < p)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Set.univ v)
    (hvpos : ∀ x : M, 0 < v x) :
    (∀ x : M, mgradient I v x = 0) ∧
    (∀ x y : M, v x = v y) ∧
    (Nonempty M → a = 0) := by
  set n : ℕ := Module.finrank ℝ E
  set u : M → ℝ := logTransform p v
  have hv₁ : ContMDiff I 𝓘(ℝ) 1 v := contMDiffOn_univ.mp hv.contMDiffOn
  have hu₁ : ContMDiff I 𝓘(ℝ) 1 u :=
    contMDiffOn_univ.mp (hv.contMDiffOn_logTransform fun x _ ↦ hvpos x)
  have hRic0 : ∀ x ∈ (Set.univ : Set M), ∀ W : TangentSpace I x,
      -(((Module.finrank ℝ E : ℝ) - 1) * (0 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x W W := fun x _ W ↦ by
    simpa using hRic x W
  have hpt : ∀ x : M, 0 < ‖mgradient I u x‖ ^ 2 →
      ContMDiffAt I 𝓘(ℝ) 3 u x ∧ ContMDiffAt I 𝓘(ℝ) 2 (fun y ↦ ‖mgradient I u y‖ ^ 2) x ∧
        heBeta n p q * (‖mgradient I u x‖ ^ 2) ^ 2 -
          (bochnerC1 n p / 2) * ‖mgradient I (fun y ↦ ‖mgradient I u y‖ ^ 2) x‖ *
            (‖mgradient I u x‖ ^ 2) ^ ((1 : ℝ) / 2) ≤
          (‖mgradient I u x‖ ^ 2) ^ (2 - heAlpha0 n p q - p / 2) / (2 * heAlpha0 n p q) *
            linearizedPLaplaceDiv I p u (fun y ↦ (‖mgradient I u y‖ ^ 2) ^ heAlpha0 n p q) x :=
    fun x hfx ↦ by
      have h := lemma3_1_unified_normalized hn hp hadm isOpen_univ hRic0 hv
        (fun y _ ↦ hvpos y) (Set.mem_univ x) hfx
      simpa using h
  obtain ⟨hgrad_u, hconst_u⟩ := pLaplace_moser_const_of_nonneg_ricci hn hp
    (three_halves_le_heAlpha0 n p q) (heBeta_pos hn hp) hRic hu₁ hpt
  have hgrad_v : ∀ x : M, mgradient I v x = 0 := fun x ↦ by
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hv_md : MDifferentiableAt I 𝓘(ℝ) v x := (hv₁ x).mdifferentiableAt one_ne_zero
    have hnorm0 : (p - 1) * ‖mgradient I v x‖ / v x = 0 := by
      rw [← norm_mgradient_logTransform hp hv_md (hvpos x), hgrad_u x, norm_zero]
    have hmul0 : (p - 1) * ‖mgradient I v x‖ = 0 := (div_eq_zero_iff.mp hnorm0).resolve_right
      (hvpos x).ne'
    exact norm_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hp1.ne')
  have hconst_v : ∀ x y : M, v x = v y := fun x y ↦ by
    rw [← exp_neg_logTransform_div hp (hvpos x), ← exp_neg_logTransform_div hp (hvpos y)]
    change Real.exp (-u x / (p - 1)) = Real.exp (-u y / (p - 1))
    rw [hconst_u x y]
  refine ⟨hgrad_v, hconst_v, ?_⟩
  rintro ⟨o⟩
  have hv_eq : v = Function.const M (v o) := funext fun x ↦ hconst_v x o
  rw [hv_eq] at hv
  exact a_eq_zero_of_isLaneEmdenPLaplaceSolOn_const_pos I isOpen_univ ⟨o, Set.mem_univ o⟩
    (hvpos o) hv

/-- **Liouville non-existence theorem for nonzero coupling (`2 ≤ n`, `[Nonempty M]`, `a ≠ 0`).**
On a nonempty complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with nonnegative Ricci
curvature `Ric ≥ 0`, if `1 < p`, `AdmissibleParams n a p q` holds, and `a ≠ 0`, then
`Δ_p v + a v^q = 0` admits no global strictly positive weak solution on `M`. -/
theorem theorem1_3_liouville [Nonempty M]
    (hn : 2 ≤ Module.finrank ℝ E) {p a q : ℝ}
    (hp : 1 < p)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (ha : a ≠ 0)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V) :
    ¬ ∃ v : M → ℝ, (∀ x : M, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I p a q Set.univ v := by
  rintro ⟨v, hvpos, hv⟩
  exact ha ((theorem1_3_const_of_nonneg_ricci hn hp hadm hRic hv hvpos).2.2 inferInstance)

/-- **Liouville non-existence theorem on non-compact manifolds (`2 ≤ n`, `¬ CompactSpace M`,
`a ≠ 0`).**
On a complete non-compact boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with nonnegative
Ricci curvature `Ric ≥ 0`, if `1 < p`, `AdmissibleParams n a p q` holds, and `a ≠ 0`, then
`Δ_p v + a v^q = 0` admits no global strictly positive weak solution on `M`. -/
theorem theorem1_3_liouville_noncompact
    (hn : 2 ≤ Module.finrank ℝ E) (hnc : ¬ CompactSpace M) {p a q : ℝ}
    (hp : 1 < p)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (ha : a ≠ 0)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V) :
    ¬ ∃ v : M → ℝ, (∀ x : M, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I p a q Set.univ v := by
  have : Nonempty M := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnc inferInstance
  exact theorem1_3_liouville hn hp hadm ha hRic

/-- **Liouville non-existence theorem under the sign-split parameter regime (`2 ≤ n`,
`[Nonempty M]`).**
On a nonempty complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with nonnegative Ricci
curvature `Ric ≥ 0`, if `1 < p` and `CorollaryParams n a p q` holds (which automatically ensures
`a ≠ 0`), then `Δ_p v + a v^q = 0` admits no global strictly positive weak solution on `M`. -/
theorem theorem1_3_liouville_of_corollaryParams [Nonempty M]
    (hn : 2 ≤ Module.finrank ℝ E) {p a q : ℝ}
    (hp : 1 < p)
    (hcor : CorollaryParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V) :
    ¬ ∃ v : M → ℝ, (∀ x : M, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I p a q Set.univ v := by
  obtain ⟨hadm, ha⟩ := (corollaryParams_iff_admissibleParams_and_ne_zero hn hp).mp hcor
  exact theorem1_3_liouville hn hp hadm ha hRic

/-- **Remark 1 item (3): semilinear Liouville theorem (`p = 2`, `a > 0`, `2 ≤ n`, `[Nonempty M]`).**
When `p = 2`, `a > 0`, and `q < (n + 3) / (n - 1)`, the semilinear equation `Δ_2 v + a v^q = 0`
admits no global strictly positive weak solution on a nonempty complete boundaryless smooth
Riemannian `n`-manifold (`n ≥ 2`) with nonnegative Ricci curvature `Ric ≥ 0`. -/
theorem remark1_3_semilinear_liouville [Nonempty M]
    (hn : 2 ≤ Module.finrank ℝ E) {a q : ℝ}
    (ha : 0 < a)
    (hq : q < ((Module.finrank ℝ E : ℝ) + 3) / ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V) :
    ¬ ∃ v : M → ℝ, (∀ x : M, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I 2 a q Set.univ v := by
  have hcor : CorollaryParams (Module.finrank ℝ E) a 2 q :=
    corollaryParams_iff.mpr
      (Or.inl ⟨ha, by rw [show ((2 : ℝ) - 1) = 1 by norm_num, mul_one]; exact hq⟩)
  exact theorem1_3_liouville_of_corollaryParams hn one_lt_two hcor hRic

/-- **Remark 1 item (3): semilinear Liouville theorem on non-compact manifolds (`p = 2`, `a > 0`,
`2 ≤ n`, `¬ CompactSpace M`).**
When `p = 2`, `a > 0`, and `q < (n + 3) / (n - 1)`, the semilinear equation `Δ_2 v + a v^q = 0`
admits no global strictly positive weak solution on a complete non-compact boundaryless smooth
Riemannian `n`-manifold (`n ≥ 2`) with nonnegative Ricci curvature `Ric ≥ 0`. -/
theorem remark1_3_semilinear_liouville_noncompact
    (hn : 2 ≤ Module.finrank ℝ E) (hnc : ¬ CompactSpace M) {a q : ℝ}
    (ha : 0 < a)
    (hq : q < ((Module.finrank ℝ E : ℝ) + 3) / ((Module.finrank ℝ E : ℝ) - 1))
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).ricciTensor x V V) :
    ¬ ∃ v : M → ℝ, (∀ x : M, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I 2 a q Set.univ v := by
  have hcor : CorollaryParams (Module.finrank ℝ E) a 2 q :=
    corollaryParams_iff.mpr
      (Or.inl ⟨ha, by rw [show ((2 : ℝ) - 1) = 1 by norm_num, mul_one]; exact hq⟩)
  obtain ⟨hadm, ha0⟩ := (corollaryParams_iff_admissibleParams_and_ne_zero hn one_lt_two).mp hcor
  exact theorem1_3_liouville_noncompact hn hnc one_lt_two hadm ha0 hRic

/-! #### Global logarithmic gradient bound and two-sided Harnack inequality -/

/-- **Global logarithmic gradient estimate (`2 ≤ n`, `Ric ≥ -(n - 1) κ g`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `AdmissibleParams n a p q` holds, and `v` is
a global strictly positive weak solution of `Δ_p v + a v^q = 0` on `Set.univ`, then at every point
`x : M`, both `‖∇(log v)(x)‖` and `‖∇v(x)‖ / v(x)` are bounded above by
`heHarnackConst n p q * √κ`. -/
theorem theorem1_4_global_gradient_bound
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Set.univ v)
    (hvpos : ∀ x : M, 0 < v x) :
    let n : ℕ := Module.finrank ℝ E
    ∀ x : M,
      ‖mgradient I (fun y ↦ Real.log (v y)) x‖ ≤ heHarnackConst n p q * Real.sqrt κ ∧
      ‖mgradient I v x‖ / v x ≤ heHarnackConst n p q * Real.sqrt κ := by
  intro n x
  set u : M → ℝ := logTransform p v
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hv₁ : ContMDiff I 𝓘(ℝ) 1 v := contMDiffOn_univ.mp hv.contMDiffOn
  have hu₁ : ContMDiff I 𝓘(ℝ) 1 u :=
    contMDiffOn_univ.mp (hv.contMDiffOn_logTransform fun y _ ↦ hvpos y)
  have hpt := fun y (hfy : 0 < ‖mgradient I u y‖ ^ 2) ↦
    lemma3_1_unified_normalized hn hp hadm isOpen_univ (fun z _ W ↦ hRic z W) hv
      (fun z _ ↦ hvpos z) (Set.mem_univ y) hfy
  have hsq_u : ‖mgradient I u x‖ ^ 2 ≤ heC11 n p q * κ := by
    rw [heC11_def]
    exact pLaplace_moser_gradient_global hn hp (three_halves_le_heAlpha0 n p q)
      (heBeta_pos hn hp) hκ hRic hu₁ hpt x
  have hdiv_sq : (‖mgradient I u x‖ / (p - 1)) ^ 2 ≤ heGradConst n p q * κ := by
    rw [div_pow, heGradConst_def, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hsq_u (sq_nonneg (p - 1))
  have hdiv_le : ‖mgradient I u x‖ / (p - 1) ≤ heHarnackConst n p q * Real.sqrt κ := by
    have hnn : 0 ≤ ‖mgradient I u x‖ / (p - 1) := div_nonneg (norm_nonneg _) hp1.le
    calc ‖mgradient I u x‖ / (p - 1)
        = Real.sqrt ((‖mgradient I u x‖ / (p - 1)) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (heGradConst n p q * κ) := Real.sqrt_le_sqrt hdiv_sq
      _ = Real.sqrt (heGradConst n p q) * Real.sqrt κ :=
          Real.sqrt_mul (heGradConst_pos hn hp).le κ
      _ = heHarnackConst n p q * Real.sqrt κ := by rw [heHarnackConst_def]
  have hlog_eq : (fun y ↦ Real.log (v y)) = (-(p - 1)⁻¹) • u := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, u, logTransform_def]
    field_simp [hp1.ne']
  have hlog_norm : ‖mgradient I (fun y ↦ Real.log (v y)) x‖ = ‖mgradient I u x‖ / (p - 1) := by
    rw [hlog_eq, mgradient_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hp1), inv_mul_eq_div]
  have hv_norm : ‖mgradient I v x‖ / v x = ‖mgradient I u x‖ / (p - 1) := by
    have hv_md : MDifferentiableAt I 𝓘(ℝ) v x := (hv₁ x).mdifferentiableAt one_ne_zero
    rw [norm_mgradient_logTransform hp hv_md (hvpos x)]
    field_simp [hp1.ne', (hvpos x).ne']
  exact ⟨hlog_norm.le.trans hdiv_le, hv_norm.le.trans hdiv_le⟩

/-- **Two-sided Harnack inequality for global positive weak solutions (`2 ≤ n`).**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with global Ricci curvature
bounded below by `-(n - 1) κ g` (`κ ≥ 0`), if `1 < p`, `AdmissibleParams n a p q` holds, and `v` is
a global strictly positive weak solution of `Δ_p v + a v^q = 0` on `Set.univ`, then for all
`x₀ x : M`, `v x₀ * exp (-heHarnackConst n p q * √κ * dist x x₀) ≤ v x` and
`v x ≤ v x₀ * exp (heHarnackConst n p q * √κ * dist x x₀)`. -/
theorem theorem1_4_harnack
    (hn : 2 ≤ Module.finrank ℝ E) {p a q κ : ℝ}
    (hp : 1 < p) (hκ : 0 ≤ κ)
    (hadm : AdmissibleParams (Module.finrank ℝ E) a p q)
    (hRic : ∀ (x : M) (V : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖V‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x V V)
    {v : M → ℝ}
    (hv : IsLaneEmdenPLaplaceSolOn I p a q Set.univ v)
    (hvpos : ∀ x : M, 0 < v x) (x₀ x : M) :
    let n : ℕ := Module.finrank ℝ E
    v x₀ * Real.exp (-heHarnackConst n p q * Real.sqrt κ * dist x x₀) ≤ v x ∧
    v x ≤ v x₀ * Real.exp (heHarnackConst n p q * Real.sqrt κ * dist x x₀) := by
  intro n
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hu₁ : ContMDiff I 𝓘(ℝ) 1 (logTransform p v) :=
    contMDiffOn_univ.mp (hv.contMDiffOn_logTransform fun y _ ↦ hvpos y)
  have hlog_eq : (fun y ↦ Real.log (v y)) = fun y ↦ -(p - 1)⁻¹ * logTransform p v y := by
    funext y
    rw [logTransform_def]
    field_simp [hp1.ne']
  have hlog₁ : ContMDiff I 𝓘(ℝ) 1 (fun y ↦ Real.log (v y)) := by
    rw [hlog_eq]
    exact contMDiff_const.mul hu₁
  have hC_nn : 0 ≤ heHarnackConst n p q * Real.sqrt κ :=
    mul_nonneg (heHarnackConst_pos hn hp).le (Real.sqrt_nonneg κ)
  have hgrad : ∀ y : M,
      ‖mgradient I (fun z ↦ Real.log (v z)) y‖ ≤ heHarnackConst n p q * Real.sqrt κ := fun y ↦
    (theorem1_4_global_gradient_bound hn hp hκ hadm hRic hv hvpos y).1
  have hlip := abs_sub_le_mul_dist_of_norm_mgradient_le hlog₁ hC_nn hgrad x x₀
  obtain ⟨hlo, hhi⟩ := abs_le.mp hlip
  constructor
  · have harg : Real.log (v x₀) + (-heHarnackConst n p q * Real.sqrt κ * dist x x₀) ≤
        Real.log (v x) := by
      linarith
    have hexp := Real.exp_le_exp.mpr harg
    rwa [Real.exp_add, Real.exp_log (hvpos x₀), Real.exp_log (hvpos x)] at hexp
  · have harg : Real.log (v x) ≤
        Real.log (v x₀) + heHarnackConst n p q * Real.sqrt κ * dist x x₀ := by
      linarith
    have hexp := Real.exp_le_exp.mpr harg
    rwa [Real.exp_add, Real.exp_log (hvpos x₀), Real.exp_log (hvpos x)] at hexp

end MainTheorems

/-! ### 3. Concrete joint-hypothesis witnesses on `EuclideanSpace ℝ (Fin 3)` -/

section Witness

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "I₃" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

/-- Concrete joint-hypothesis witness for the half-ball local gradient estimates on
`EuclideanSpace ℝ (Fin 3)` (`n = 3 > 2`, `o = 0`, `R = 2`, `(a, p, q, κ) = (6, 2, 0, 0)`) with the
non-constant positive weak solution `v x = 5 - ‖x‖ ^ 2` of `Δ_2 v + 6 v^0 = 0` on `B(0, 2)`:
all hypotheses of `theorem1_1_gradient_estimate` and `corollary1_2_gradient_estimate` hold
simultaneously, `v ≡ 1` is not a solution, and `sSup ((fun x ↦ ‖∇v(x)‖² / v(x)²) '' B(0, 1))` is
strictly positive and bounded above by `heGradConst 3 2 0 * ((1 + √0 * 2)² / 2²)`. -/
theorem theorem1_1_and_corollary1_2_euclidean_r3_witness :
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₃) (n := ∞)
    let v : E₃ → ℝ := fun x ↦ 5 - ‖x‖ ^ 2
    let g : E₃ → ℝ := fun x ↦ ‖mgradient I₃ v x‖ ^ 2 / v x ^ 2
    Module.finrank ℝ E₃ = 3 ∧
    2 < Module.finrank ℝ E₃ ∧
    CompleteSpace E₃ ∧
    (1 : ℝ) < 2 ∧
    (0 : ℝ) ≤ 0 ∧
    (0 : ℝ) < 2 ∧
    AdmissibleParams 3 6 2 0 ∧
    CorollaryParams 3 6 2 0 ∧
    (∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (0 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W) ∧
    IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 (Metric.ball (0 : E₃) 2) v ∧
    (∀ x ∈ Metric.ball (0 : E₃) 2, 0 < v x) ∧
    ¬ IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 (Metric.ball (0 : E₃) 2) (Function.const E₃ 1) ∧
    0 < heGradConst 3 2 0 ∧
    BddAbove (g '' Metric.ball (0 : E₃) 1) ∧
    0 < sSup (g '' Metric.ball (0 : E₃) 1) ∧
    sSup (g '' Metric.ball (0 : E₃) 1) ≤
      heGradConst 3 2 0 * ((1 + Real.sqrt 0 * 2) ^ 2 / 2 ^ 2) := by
  intro _ v g
  obtain ⟨hdim, hdim_gt2, hcomp, hRic0, hp1, -, -, hadm, hcor, hvpos, hsol,
    ⟨x₁, hx₁_ball1, hgrad_pos⟩, hnot_const⟩ := euclidean_r3_ball_pos_sol_witness
  have hRic : ∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (0 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W := fun x W ↦ by
    rw [hRic0 x W]; simp
  have hcor' : CorollaryParams (Module.finrank ℝ E₃) 6 2 0 := hdim.symm ▸ hcor
  obtain ⟨-, hbdd, hsup⟩ := corollary1_2_gradient_estimate (by omega) hp1 le_rfl two_pos hcor'
    hRic hsol hvpos
  rw [show (2 : ℝ) / 2 = 1 by norm_num] at hbdd
  rw [hdim, show (2 : ℝ) / 2 = 1 by norm_num] at hsup
  have hsup_pos : 0 < sSup (g '' Metric.ball (0 : E₃) 1) :=
    hgrad_pos.trans_le (le_csSup hbdd ⟨x₁, hx₁_ball1, rfl⟩)
  exact ⟨hdim, hdim_gt2, hcomp, hp1, le_rfl, two_pos, hadm, hcor, hRic, hsol, hvpos, hnot_const,
    heGradConst_pos (by decide) hp1, hbdd, hsup_pos, hsup⟩

/-- Concrete joint-hypothesis witness for the Liouville non-existence theorems on
`EuclideanSpace ℝ (Fin 3)` (`n = 3 > 2`, complete, non-compact, nonnegative Ricci curvature) at
`(a, p, q) = (6, 2, 0)`: all hypotheses of `theorem1_3_liouville`,
`theorem1_3_liouville_noncompact`, and `theorem1_3_liouville_of_corollaryParams` hold, so no global
positive weak solution exists on `Set.univ` (even though `v x = 5 - ‖x‖ ^ 2` is a positive weak
solution on `B(0, 2)`). -/
theorem theorem1_3_liouville_euclidean_r3_witness :
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₃) (n := ∞)
    Module.finrank ℝ E₃ = 3 ∧
    2 < Module.finrank ℝ E₃ ∧
    CompleteSpace E₃ ∧
    ¬ CompactSpace E₃ ∧
    (1 : ℝ) < 2 ∧
    (6 : ℝ) ≠ 0 ∧
    AdmissibleParams 3 6 2 0 ∧
    CorollaryParams 3 6 2 0 ∧
    (∀ (x : E₃) (W : TangentSpace I₃ x),
      0 ≤ (leviCivitaConnection I₃ E₃).ricciTensor x W W) ∧
    ¬ ∃ v : E₃ → ℝ, (∀ x : E₃, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 Set.univ v := by
  intro _
  obtain ⟨hdim, hdim_gt2, hcomp, hRic0, hp1, ha_pos, -, hadm, hcor, -, -, -, -⟩ :=
    euclidean_r3_ball_pos_sol_witness
  have hnc : ¬ CompactSpace E₃ := not_compactSpace_iff.mpr inferInstance
  have hRic : ∀ (x : E₃) (W : TangentSpace I₃ x),
      0 ≤ (leviCivitaConnection I₃ E₃).ricciTensor x W W := fun x W ↦ by
    rw [hRic0 x W]
  have hadm' : AdmissibleParams (Module.finrank ℝ E₃) 6 2 0 := hdim.symm ▸ hadm
  have hno : ¬ ∃ v : E₃ → ℝ,
      (∀ x : E₃, 0 < v x) ∧ IsLaneEmdenPLaplaceSolOn I₃ 2 6 0 Set.univ v :=
    theorem1_3_liouville_noncompact (by omega) hnc hp1 hadm' ha_pos.ne' hRic
  exact ⟨hdim, hdim_gt2, hcomp, hnc, hp1, ha_pos.ne', hadm, hcor, hRic, hno⟩

/-- Concrete joint-hypothesis witness for `theorem1_4_harnack` on `EuclideanSpace ℝ (Fin 3)`
(`n = 3 > 2`, complete, non-compact, `Ric ≥ -(3 - 1) * 1 * g` with `κ = 1`): at
`(a, p, q) = (0, 2, 0)`, all hypotheses of `theorem1_4_harnack` hold for `v = Function.const E₃ 1`,
`0 < heHarnackConst 3 2 0`, and the two-sided Harnack inequality holds for all `x₀ x : E₃`. -/
theorem theorem1_4_harnack_euclidean_r3_witness :
    let _ : IsContinuousRiemannianBundle E₃ (fun x : E₃ ↦ TangentSpace I₃ x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I₃) (n := ∞)
    let v : E₃ → ℝ := Function.const E₃ 1
    Module.finrank ℝ E₃ = 3 ∧
    2 < Module.finrank ℝ E₃ ∧
    CompleteSpace E₃ ∧
    ¬ CompactSpace E₃ ∧
    (1 : ℝ) < 2 ∧
    (0 : ℝ) ≤ 1 ∧
    AdmissibleParams 3 0 2 0 ∧
    (∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (1 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W) ∧
    IsLaneEmdenPLaplaceSolOn I₃ 2 0 0 Set.univ v ∧
    (∀ x : E₃, 0 < v x) ∧
    0 < heHarnackConst 3 2 0 ∧
    ∀ x₀ x : E₃,
      v x₀ * Real.exp (-heHarnackConst 3 2 0 * Real.sqrt 1 * dist x x₀) ≤ v x ∧
      v x ≤ v x₀ * Real.exp (heHarnackConst 3 2 0 * Real.sqrt 1 * dist x x₀) := by
  intro _ v
  have hdim : Module.finrank ℝ E₃ = 3 := finrank_euclideanSpace_fin
  have hdim_gt2 : 2 < Module.finrank ℝ E₃ := by omega
  have hnc : ¬ CompactSpace E₃ := not_compactSpace_iff.mpr inferInstance
  have hp1 : (1 : ℝ) < 2 := one_lt_two
  have hadm : AdmissibleParams 3 0 2 0 := admissibleParams_zero_a 3 2 0
  have hadm' : AdmissibleParams (Module.finrank ℝ E₃) 0 2 0 := hdim.symm ▸ hadm
  have hRic : ∀ (x : E₃) (W : TangentSpace I₃ x),
      -(((Module.finrank ℝ E₃ : ℝ) - 1) * (1 : ℝ)) * ‖W‖ ^ 2 ≤
        (leviCivitaConnection I₃ E₃).ricciTensor x W W := fun x W ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x, hdim]
    simp only [LinearMap.zero_apply, Nat.cast_ofNat]
    nlinarith [sq_nonneg ‖W‖]
  have hsol : IsLaneEmdenPLaplaceSolOn I₃ 2 0 0 Set.univ v :=
    isLaneEmdenPLaplaceSolOn_const_zero_a I₃
  have hvpos : ∀ x : E₃, 0 < v x := fun _ ↦ zero_lt_one
  have hharnack : ∀ x₀ x : E₃,
      v x₀ * Real.exp (-heHarnackConst 3 2 0 * Real.sqrt 1 * dist x x₀) ≤ v x ∧
      v x ≤ v x₀ * Real.exp (heHarnackConst 3 2 0 * Real.sqrt 1 * dist x x₀) := fun x₀ x ↦ by
    have h := theorem1_4_harnack (by omega) hp1 zero_le_one hadm' hRic hsol hvpos x₀ x
    dsimp only at h
    rwa [hdim] at h
  exact ⟨hdim, hdim_gt2, inferInstance, hnc, hp1, zero_le_one, hadm, hRic, hsol, hvpos,
    heHarnackConst_pos (by decide) hp1, hharnack⟩

end Witness

end Papers.arxiv_2304_08238

end
