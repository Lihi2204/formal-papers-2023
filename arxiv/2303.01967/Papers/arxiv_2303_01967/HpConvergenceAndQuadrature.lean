module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daan Huybrechs, Lloyd N. Trefethen,
   "Sigmoid functions and multiscale resolution of singularities", arXiv:2303.01967,
   https://arxiv.org/abs/2303.01967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.DoubleExponential
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2303_01967.HpMeshRefinement
public import Papers.arxiv_2303_01967.SigmoidRational

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.ContinuousOn

/-!
# Global $hp$ Root-Exponential Convergence and Double-Exponential Quadrature

This module formalizes the global 1D $hp$ piecewise-polynomial convergence theorem of Section 2
and the double-exponential (`tanh-sinh`) quadrature bridge of Section 3 of Daan Huybrechs and
Lloyd N. Trefethen, *Sigmoid functions and multiscale resolution of singularities*
(`arXiv:2303.01967`), under standard Lean axioms.

Gluing endpoint-matched best polynomial approximants across dyadic layers $[2^{-(j+1)}, 2^{-j}]$
with a secant linear element on $[0, 2^{-M}]$ produces globally continuous piecewise-polynomial
approximants `hpGradedSqrtMap ρ M` (linearly tapered degrees) and `hpUniformSqrtMap ρ M` (uniform
degree). Re-indexing by total degrees of freedom $N$ yields root-exponential convergence
$O(\exp(-C_{\mathrm{tap}} \sqrt{N}))$ for `hpSqrtByDOFWith ρ N` versus
$O(\exp(-C_{\mathrm{unif}} \sqrt{N}))$ for `hpUniformSqrtByDOFWith ρ N`, with
$C_{\mathrm{tap}}^2 = 2 C_{\mathrm{unif}}^2$ ($C_{\mathrm{tap}} = \sqrt{2}\, C_{\mathrm{unif}}$).
For fixed polynomial degree $p$, the equal-oscillation grid $x_k = (k/N)^2$ achieves only
algebraic $O(1/N)$ accuracy (strictly slower than any geometric mesh $\sigma^N$), whereas genuine
super-exponential $h$-refinement $x_k = \exp(-c k^2)$ clusters faster than any geometric mesh and
`taperedLogMeshNode` realizes exact linear log-density tapering via $h$-refinement. For
Takahasi--Mori `tanh-sinh` quadrature on $[0, 1]$, the abscissae satisfy
$x_{0,1}(t) = \sigma(\pi \sinh t)$, giving a strictly decreasing logarithmic step derivative
$\mathrm{d}s / \mathrm{d}t$ on $(-\infty, 0]$ asymptotic to $-s(t)$ as $t \to -\infty$ and
uniform double-exponential tail accuracy across $x^\alpha$ ($\alpha \in [0, 1]$).

## Main declarations

* `Papers.arxiv_2303_01967.secantDyadicPoly`, `Papers.arxiv_2303_01967.endpointMatchedPoly`,
  `Papers.arxiv_2303_01967.hpLayerPoly`, `Papers.arxiv_2303_01967.hpGradedSqrtMap`,
  `Papers.arxiv_2303_01967.hpUniformSqrtMap`, `Papers.arxiv_2303_01967.hpSqrtByDOF`,
  `Papers.arxiv_2303_01967.hpUniformSqrtByDOFWith`: globally continuous 1D $hp$
  piecewise-polynomial approximants to `modelSqrt` on $[0, 1]$.
* `Papers.arxiv_2303_01967.taperedRateConst`, `Papers.arxiv_2303_01967.uniformRateConst`,
  `Papers.arxiv_2303_01967.taperedRateConst_eq_sqrt_two_mul`,
  `Papers.arxiv_2303_01967.taperedRateConst_sq_eq_two_mul`,
  `Papers.arxiv_2303_01967.isBigO_modelSqrt_sub_hpSqrtByDOF`,
  `Papers.arxiv_2303_01967.isBigO_modelSqrt_sub_hpUniformSqrtByDOFWith`: $\sqrt{2}$
  convergence-rate speedup and $N$-indexed root-exponential convergence comparison between tapered
  and uniform-degree 1D $hp$ approximation.
* `Papers.arxiv_2303_01967.algEqualOscillation_sqrt_le`,
  `Papers.arxiv_2303_01967.tendsto_geom_div_algEqualOscillation`,
  `Papers.arxiv_2303_01967.superExpMeshNode`,
  `Papers.arxiv_2303_01967.superExpMeshNode_div_geom_tendsto_zero`,
  `Papers.arxiv_2303_01967.taperedLogMeshNode`,
  `Papers.arxiv_2303_01967.taperedLogMeshNode_log_eq`: fixed-degree algebraic $O(1/N)$
  equal-oscillation grid, genuine super-exponential $h$-refinement, and exact linearly tapered
  log-density mesh.
* `Papers.arxiv_2303_01967.deAbscissa_zero_one_eq_sigmoid`,
  `Papers.arxiv_2303_01967.hasDerivAt_log_deAbscissa_zero_one`,
  `Papers.arxiv_2303_01967.strictAntiOn_deriv_log_deAbscissa_zero_one`,
  `Papers.arxiv_2303_01967.tendsto_deriv_log_deAbscissa_div_neg_log`,
  `Papers.arxiv_2303_01967.integral_dePullback_rpow_zero_one`,
  `Papers.arxiv_2303_01967.abs_deQuadInf_sub_deQuadTrunc_rpow_uniform_Icc`: `tanh-sinh`
  sigmoid representation, strictly decreasing and asymptotically linear logarithmic step derivative,
  and uniform double-exponential convergence across $x^\alpha$ ($\alpha \in [0, 1]$).

## Source correspondence

From Sections 2 and 3 (`p.tex:190-273`) of `arXiv:2303.01967`:
* Global 1D $hp$ piecewise-polynomial approximation and factor-of-$2$ DOF speedup
  (`p.tex:195-201, 237-243`): `secantDyadicPoly`, `endpointMatchedPoly`, `hpLayerPoly`,
  `hpGradedSqrtMap`, `hpUniformSqrtMap`, `hpSqrtByDOFWith`, `hpSqrtByDOF`,
  `layerCountOfUniformDOF`, `hpUniformSqrtByDOFWith`, `taperedRateConst_eq_sqrt_two_mul`,
  `taperedRateConst_sq_eq_two_mul`, `uniformRateConst_mul_sqrt_two_mul`,
  `norm_modelSqrt_sub_hpGradedSqrtMap_le_taperedDOF`,
  `norm_modelSqrt_sub_hpUniformSqrtMap_le_uniformDOF`, `isBigO_modelSqrt_sub_hpSqrtByDOF`,
  `isBigO_modelSqrt_sub_hpUniformSqrtByDOFWith`.
* Fixed-degree $h$-refinement and linearly tapered log-density meshes (`p.tex:244-248`):
  `algEqualOscillation_sqrt_le`, `tendsto_geom_div_algEqualOscillation`, `superExpMeshNode`,
  `superExpMeshNode_ratio_tendsto_zero`, `superExpMeshNode_div_geom_tendsto_zero`,
  `superExpMeshNode_log_step`, `superExpPiecewiseConst_sqrt_inner_le`, `taperedLogMeshNode`,
  `taperedLogMeshNode_mem_Icc`, `taperedLogMeshNode_log_eq`.
* Section 3 `tanh-sinh` quadrature bridge (`p.tex:250-273`): `deAbscissa_zero_one_eq_sigmoid`,
  `deWeight_zero_one_eq_sigmoid`, `deAbscissa_zero_one_neg_le_exp`,
  `hasDerivAt_log_deAbscissa_zero_one`, `log_deAbscissa_zero_one_deriv_ge_of_nonpos`,
  `inv_log_deAbscissa_zero_one_deriv_le_of_nonpos`,
  `tendsto_inv_log_deAbscissa_zero_one_deriv_atBot`,
  `strictAntiOn_deriv_log_deAbscissa_zero_one`,
  `tendsto_deriv_log_deAbscissa_div_neg_log`, `tendsto_log_deAbscissa_zero_one_atBot`,
  `integral_dePullback_rpow_zero_one`, `abs_deQuadInf_sub_deQuadTrunc_rpow_le`,
  `abs_deQuadInf_sub_deQuadTrunc_rpow_uniform_Icc`, `deQuad_rpow_witnesses`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Polynomial Topology Asymptotics

namespace Papers.arxiv_2303_01967

/-! ### 1. Global Continuous 1D `hp` Piecewise Polynomials and Root-Exponential Speedup -/

section GlobalHpConvergence

private lemma dyadicLayer_lt (j : ℕ) : (1 / 2 : ℝ) ^ (j + 1) < (1 / 2 : ℝ) ^ j :=
  pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self j)

private lemma sqrt_half_pow_eq (M : ℕ) : Real.sqrt ((1 / 2 : ℝ) ^ M) = ((Real.sqrt 2)⁻¹) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ, Real.sqrt_div zero_le_one,
      Real.sqrt_one, one_div]

private lemma inv_sqrt_two_pow_eq_exp' (m : ℕ) :
    ((Real.sqrt 2)⁻¹) ^ m = Real.exp (-(Real.log 2 / 2) * (m : ℝ)) := by
  have hbase : (Real.sqrt 2)⁻¹ = Real.exp (-(Real.log 2 / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg zero_le_two, Real.rpow_def_of_pos two_pos]; congr 1; ring
  rw [hbase, ← Real.exp_nat_mul]; congr 1; ring

/-- Secant linear polynomial $x \mapsto (\sqrt{2})^M x$ on $[0, 2^{-M}]$. -/
noncomputable def secantDyadicPoly (M : ℕ) : ℝ[X] := Polynomial.C ((Real.sqrt 2) ^ M) * Polynomial.X

theorem secantDyadicPoly_def (M : ℕ) :
    secantDyadicPoly M = Polynomial.C ((Real.sqrt 2) ^ M) * Polynomial.X := by rfl

/-- `secantDyadicPoly M` has degree at most $1$. -/
theorem secantDyadicPoly_mem_degreeLE (M : ℕ) : secantDyadicPoly M ∈ Polynomial.degreeLE ℝ 1 := by
  rw [secantDyadicPoly_def, Polynomial.mem_degreeLE]
  exact (Polynomial.natDegree_le_iff_degree_le (n := 1)).mp
    ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X (R := ℝ)).le)

/-- Endpoint interpolation at $0$ for `secantDyadicPoly M`. -/
theorem eval_secantDyadicPoly_zero (M : ℕ) : (secantDyadicPoly M).eval 0 = 0 := by
  simp [secantDyadicPoly_def]

/-- Endpoint interpolation at $2^{-M}$ for `secantDyadicPoly M`. -/
theorem eval_secantDyadicPoly_knot (M : ℕ) :
    (secantDyadicPoly M).eval ((1 / 2 : ℝ) ^ M) = Real.sqrt ((1 / 2 : ℝ) ^ M) := by
  rw [secantDyadicPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_pow,
    sqrt_half_pow_eq]
  congr 1; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith

/-- Uniform error bound $| \sqrt{x} - (\sqrt{2})^M x | \le (\sqrt{2})^{-M}$ on $[0, 2^{-M}]$. -/
theorem abs_sqrt_sub_eval_secantDyadicPoly_le (M : ℕ) {x : ℝ} (hx0 : 0 ≤ x)
    (hxM : x ≤ (1 / 2 : ℝ) ^ M) :
    |Real.sqrt x - (secantDyadicPoly M).eval x| ≤ ((Real.sqrt 2)⁻¹) ^ M := by
  let u : ℝ := 2 ^ M * x; have hu0 : 0 ≤ u := mul_nonneg (by positivity) hx0
  have hu1 : u ≤ 1 := (mul_le_mul_of_nonneg_left hxM (by positivity)).trans_eq
    (by rw [← mul_pow]; norm_num)
  have hx_eq : x = (1 / 2 : ℝ) ^ M * u := by dsimp [u]; rw [← mul_assoc, ← mul_pow]; norm_num
  have heval_x : (secantDyadicPoly M).eval x = ((Real.sqrt 2)⁻¹) ^ M * u := by
    rw [secantDyadicPoly_def, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, hx_eq,
      ← mul_assoc, ← mul_pow]
    congr 2; have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    field_simp [(Real.sqrt_pos.mpr two_pos).ne']; linarith
  have hu_diff : |Real.sqrt u - u| ≤ 1 := by
    have hsqrt_le : Real.sqrt u ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
    have hu_sq_le : u ^ 2 ≤ u := by nlinarith
    have hu_le_sqrt : u ≤ Real.sqrt u :=
      (Real.sqrt_sq hu0).symm.trans_le (Real.sqrt_le_sqrt hu_sq_le)
    rw [abs_of_nonneg (sub_nonneg.mpr hu_le_sqrt)]; linarith
  rw [show Real.sqrt x = ((Real.sqrt 2)⁻¹) ^ M * Real.sqrt u by
    rw [hx_eq, Real.sqrt_mul (by positivity), sqrt_half_pow_eq], heval_x, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hu_diff

/-- Best degree-$d$ approximant on $[a, b]$ corrected to interpolate both endpoints. -/
noncomputable def endpointMatchedPoly (a b : ℝ) (_ha : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) : ℝ[X] :=
  let p := Classical.choose (Polynomial.exists_bestUniformApproximant a b d f)
  let ea := p.eval a - f ⟨a, left_mem_Icc.mpr _ha.le⟩
  let eb := p.eval b - f ⟨b, right_mem_Icc.mpr _ha.le⟩
  p - (Polynomial.C ((eb - ea) / (b - a)) * (Polynomial.X - Polynomial.C a) + Polynomial.C ea)

private lemma endpointMatchedPoly_mem_degreeLE (a b : ℝ) (ha : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    endpointMatchedPoly a b ha d f ∈ Polynomial.degreeLE ℝ (max 1 d) := by
  dsimp [endpointMatchedPoly]
  refine sub_mem (Polynomial.degreeLE_mono (Nat.cast_le.mpr (le_max_right 1 d))
    (Classical.choose_spec (Polynomial.exists_bestUniformApproximant a b d f)).1) (add_mem ?_ ?_)
  · rw [Polynomial.mem_degreeLE]
    refine (Polynomial.natDegree_le_iff_degree_le (n := max 1 d)).mp ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans ?_)
    exact max_le ((Polynomial.natDegree_X (R := ℝ)).le.trans (le_max_left 1 d))
      (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
  · rw [Polynomial.mem_degreeLE]
    refine (Polynomial.natDegree_le_iff_degree_le (n := max 1 d)).mp ?_
    rw [Polynomial.natDegree_C]; exact Nat.zero_le _

private lemma eval_endpointMatchedPoly_left (a b : ℝ) (ha : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    (endpointMatchedPoly a b ha d f).eval a = f ⟨a, left_mem_Icc.mpr ha.le⟩ := by
  dsimp [endpointMatchedPoly]; simp

private lemma eval_endpointMatchedPoly_right (a b : ℝ) (ha : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) :
    (endpointMatchedPoly a b ha d f).eval b = f ⟨b, right_mem_Icc.mpr ha.le⟩ := by
  dsimp [endpointMatchedPoly]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  rw [div_mul_cancel₀ _ (sub_pos.mpr ha).ne']; ring

private lemma abs_sub_eval_endpointMatchedPoly_le (a b : ℝ) (ha : a < b) (d : ℕ)
    (f : C(Set.Icc a b, ℝ)) (x : Set.Icc a b) :
    |f x - (endpointMatchedPoly a b ha d f).eval x.1| ≤
      2 * Polynomial.bestUniformError a b d f := by
  dsimp [endpointMatchedPoly]
  set p := Classical.choose (Polynomial.exists_bestUniformApproximant a b d f)
  have hp_err := (Classical.choose_spec (Polynomial.exists_bestUniformApproximant a b d f)).2
  let ea := p.eval a - f ⟨a, left_mem_Icc.mpr ha.le⟩
  let eb := p.eval b - f ⟨b, right_mem_Icc.mpr ha.le⟩
  let corr := Polynomial.C ((eb - ea) / (b - a)) * (Polynomial.X - Polynomial.C a) + Polynomial.C ea
  have hpt : ∀ y : Set.Icc a b, |p.eval y.1 - f y| ≤ Polynomial.bestUniformError a b d f :=
    fun y ↦ by rw [abs_sub_comm, ← Real.norm_eq_abs, ← hp_err]; simpa using
      ContinuousMap.norm_coe_le_norm (f - p.toContinuousMapOn (Set.Icc a b)) y
  let t : ℝ := (x.1 - a) / (b - a); have hba : 0 < b - a := sub_pos.mpr ha
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr x.2.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right x.2.2 a)
  have hcorr_abs : |corr.eval x.1| ≤ Polynomial.bestUniformError a b d f := by
    rw [show corr.eval x.1 = (1 - t) * ea + t * eb by
      dsimp [corr, t]; simp; field_simp [hba.ne']; ring]
    calc |(1 - t) * ea + t * eb| ≤ (1 - t) * |ea| + t * |eb| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
      _ ≤ (1 - t) * Polynomial.bestUniformError a b d f +
            t * Polynomial.bestUniformError a b d f := by
          gcongr; exacts [hpt ⟨a, left_mem_Icc.mpr ha.le⟩, hpt ⟨b, right_mem_Icc.mpr ha.le⟩]
      _ = Polynomial.bestUniformError a b d f := by ring
  rw [show f x - (p - corr).eval x.1 = -(p.eval x.1 - f x) + corr.eval x.1 by simp; ring]
  calc |-(p.eval x.1 - f x) + corr.eval x.1|
      ≤ |-(p.eval x.1 - f x)| + |corr.eval x.1| := abs_add_le _ _
    _ = |p.eval x.1 - f x| + |corr.eval x.1| := by rw [abs_neg]
    _ ≤ 2 * Polynomial.bestUniformError a b d f := by linarith [hpt x]

private lemma continuous_if_le_of_eq {b : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) (hEq : g₁ b = g₂ b) :
    Continuous (fun x : ℝ ↦ if x ≤ b then g₁ x else g₂ x) := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ b then g₁ x else g₂ x
  have h1 : ContinuousOn f (Set.Iic b) := hg₁.continuousOn.congr fun x hx ↦ by
    dsimp [f]; split_ifs with hxb <;> [rfl; exact absurd hx hxb]
  have h2 : ContinuousOn f (Set.Ici b) := hg₂.continuousOn.congr fun x hx ↦ by
    dsimp [f]; split_ifs with hxb <;> [rw [le_antisymm hxb hx, hEq]; rfl]
  have hunion := (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici).mpr ⟨h1, h2⟩
  rwa [Set.Iic_union_Ici, continuousOn_univ] at hunion

private noncomputable def dyadicGlueAux (M : ℕ) (base : ℝ → ℝ) (layer : Fin M → ℝ → ℝ) :
    ℕ → ℝ → ℝ
  | 0, x => base x
  | k + 1, x =>
    if x ≤ (1 / 2 : ℝ) ^ (M - k) then dyadicGlueAux M base layer k x
    else if _ : k < M then layer ⟨M - 1 - k, by omega⟩ x
    else dyadicGlueAux M base layer k x

private lemma dyadicGlueAux_freeze {M : ℕ} {base : ℝ → ℝ} {layer : Fin M → ℝ → ℝ}
    {k m : ℕ} {x : ℝ} (hkm : k + m ≤ M) (hx : x ≤ (1 / 2 : ℝ) ^ (M - k)) :
    dyadicGlueAux M base layer (k + m) x = dyadicGlueAux M base layer k x := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    have hexp : M - (k + m) ≤ M - k := by omega
    have hle := hx.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp)
    rw [Nat.add_succ, dyadicGlueAux]; split_ifs with h
    · exact ihm (by omega)
    · exact absurd hle h

private lemma dyadicGlueAux_knot {M : ℕ} {base : ℝ → ℝ} {layer : Fin M → ℝ → ℝ}
    (hbase_right : base ((1 / 2 : ℝ) ^ M) = Real.sqrt ((1 / 2 : ℝ) ^ M))
    (hlayer_right : ∀ j : Fin M, layer j ((1 / 2 : ℝ) ^ j.1) = Real.sqrt ((1 / 2 : ℝ) ^ j.1))
    {k : ℕ} (hk : k ≤ M) :
    dyadicGlueAux M base layer k ((1 / 2 : ℝ) ^ (M - k)) = Real.sqrt ((1 / 2 : ℝ) ^ (M - k)) := by
  cases k with
  | zero => simpa [dyadicGlueAux] using hbase_right
  | succ k =>
    have hlt := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by omega : M - (k + 1) < M - k)
    rw [dyadicGlueAux]; split_ifs with h1 h2
    · exact absurd h1 (not_le.mpr hlt)
    · simpa [show M - 1 - k = M - (k + 1) by omega] using hlayer_right ⟨M - 1 - k, by omega⟩
    · omega

private lemma continuous_dyadicGlueAux {M : ℕ} {base : ℝ → ℝ} {layer : Fin M → ℝ → ℝ}
    (hbase_cont : Continuous base) (hlayer_cont : ∀ j : Fin M, Continuous (layer j))
    (hbase_right : base ((1 / 2 : ℝ) ^ M) = Real.sqrt ((1 / 2 : ℝ) ^ M))
    (hlayer_left : ∀ j : Fin M,
      layer j ((1 / 2 : ℝ) ^ (j.1 + 1)) = Real.sqrt ((1 / 2 : ℝ) ^ (j.1 + 1)))
    (hlayer_right : ∀ j : Fin M, layer j ((1 / 2 : ℝ) ^ j.1) = Real.sqrt ((1 / 2 : ℝ) ^ j.1))
    {k : ℕ} (hk : k ≤ M) : Continuous (dyadicGlueAux M base layer k) := by
  induction k with
  | zero => exact hbase_cont
  | succ k ih =>
    let j₀ : Fin M := ⟨M - 1 - k, by omega⟩
    have hEq : dyadicGlueAux M base layer k ((1 / 2 : ℝ) ^ (M - k)) =
        layer j₀ ((1 / 2 : ℝ) ^ (M - k)) := by
      rw [dyadicGlueAux_knot hbase_right hlayer_right (by omega),
        show M - k = j₀.1 + 1 by dsimp [j₀]; omega, hlayer_left j₀]
    rw [show dyadicGlueAux M base layer (k + 1) =
      fun x ↦ if x ≤ (1 / 2 : ℝ) ^ (M - k) then dyadicGlueAux M base layer k x else layer j₀ x by
        ext x; rw [dyadicGlueAux]; split_ifs with _ h2 <;> [rfl; rfl; omega]]
    exact continuous_if_le_of_eq (ih (by omega)) (hlayer_cont j₀) hEq

private lemma dyadicGlueAux_eq_layer {M : ℕ} {base : ℝ → ℝ} {layer : Fin M → ℝ → ℝ}
    (hbase_right : base ((1 / 2 : ℝ) ^ M) = Real.sqrt ((1 / 2 : ℝ) ^ M))
    (hlayer_left : ∀ j : Fin M,
      layer j ((1 / 2 : ℝ) ^ (j.1 + 1)) = Real.sqrt ((1 / 2 : ℝ) ^ (j.1 + 1)))
    (hlayer_right : ∀ j : Fin M, layer j ((1 / 2 : ℝ) ^ j.1) = Real.sqrt ((1 / 2 : ℝ) ^ j.1))
    (j : Fin M) {x : ℝ} (hx : x ∈ Set.Icc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1)) :
    dyadicGlueAux M base layer M x = layer j x := by
  let k₀ : ℕ := M - 1 - j.1; have hk₀_lt : k₀ < M := by dsimp [k₀]; omega
  have hMk₀ : M - k₀ = j.1 + 1 := by dsimp [k₀]; omega
  rcases eq_or_lt_of_le hx.1 with h_eq | h_gt
  · have hM_eq := dyadicGlueAux_freeze (base := base) (layer := layer) (k := k₀) (m := M - k₀)
      (x := (1 / 2 : ℝ) ^ (M - k₀)) (by omega) le_rfl
    rw [Nat.add_sub_of_le hk₀_lt.le] at hM_eq
    rw [← h_eq, ← hMk₀, hM_eq, dyadicGlueAux_knot hbase_right hlayer_right hk₀_lt.le, hMk₀,
      hlayer_left j]
  · have h_step : dyadicGlueAux M base layer (k₀ + 1) x = layer j x := by
      rw [dyadicGlueAux]; split_ifs with h1
      · exact absurd h1 (by rw [hMk₀]; exact not_le.mpr h_gt)
      · have hj_eq : (⟨M - 1 - k₀, by dsimp [k₀]; omega⟩ : Fin M) = j :=
          Fin.ext (by dsimp [k₀]; omega)
        rw [hj_eq]
    have hM_eq := dyadicGlueAux_freeze (base := base) (layer := layer) (k := k₀ + 1)
      (m := M - (k₀ + 1)) (x := x) (by omega)
      (by rw [show M - (k₀ + 1) = j.1 by dsimp [k₀]; omega]; exact hx.2)
    rw [Nat.add_sub_of_le hk₀_lt] at hM_eq; exact hM_eq.trans h_step

private noncomputable def hpDyadicPoly (M : ℕ) (deg : Fin M → ℕ) (j : Fin M) : ℝ[X] :=
  endpointMatchedPoly ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (dyadicLayer_lt j.1)
    (deg j) (sqrtOnIcc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (by positivity))

private noncomputable def hpDyadicPiecewiseMap (M : ℕ) (deg : Fin M → ℕ) :
    C(Set.Icc (0 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ dyadicGlueAux M (fun t ↦ (secantDyadicPoly M).eval t)
      (fun j t ↦ (hpDyadicPoly M deg j).eval t) M x.1,
    (continuous_dyadicGlueAux (secantDyadicPoly M).continuous
      (fun j ↦ (hpDyadicPoly M deg j).continuous) (eval_secantDyadicPoly_knot M)
      (fun _ ↦ (eval_endpointMatchedPoly_left _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _))
      (fun _ ↦ (eval_endpointMatchedPoly_right _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _))
      le_rfl).comp continuous_subtype_val⟩

/-- Local endpoint-matched polynomial on $[2^{-(j+1)}, 2^{-j}]$ of tapered degree. -/
noncomputable def hpLayerPoly (ρ : ℝ) (M : ℕ) (j : Fin M) : ℝ[X] :=
  hpDyadicPoly M (fun i ↦ Nat.ceil (sqrtLayerSlope ρ * ((M - i.1 : ℕ) : ℝ))) j

/-- `hpLayerPoly ρ M j` has degree at most $\max(1, \lceil \mu (M - j) \rceil)$. -/
theorem hpLayerPoly_mem_degreeLE (ρ : ℝ) (M : ℕ) (j : Fin M) :
    hpLayerPoly ρ M j ∈
      Polynomial.degreeLE ℝ (max 1 (Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ)))) :=
  endpointMatchedPoly_mem_degreeLE _ _ (dyadicLayer_lt j.1) _ _

/-- For $\rho > 1$, `hpLayerPoly ρ M j` has degree bound $\lceil \mu (M - j) \rceil$. -/
theorem hpLayerPoly_mem_degreeLE_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) (M : ℕ) (j : Fin M) :
    hpLayerPoly ρ M j ∈
      Polynomial.degreeLE ℝ (Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ))) := by
  have h1 : 1 ≤ Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ)) :=
    Nat.one_le_ceil_iff.mpr (mul_pos (sqrtLayerSlope_pos hρ)
      (Nat.cast_pos.mpr (Nat.sub_pos_of_lt j.isLt)))
  exact Polynomial.degreeLE_mono (Nat.cast_le.mpr (max_eq_right h1).le)
    (hpLayerPoly_mem_degreeLE ρ M j)

/-- Globally continuous 1D $hp$ piecewise-polynomial approximant to `modelSqrt` on $[0, 1]$. -/
noncomputable def hpGradedSqrtMap (ρ : ℝ) (M : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  hpDyadicPiecewiseMap M (fun j ↦ Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ)))

/-- On $[0, 2^{-M}]$, `hpGradedSqrtMap ρ M` agrees with `secantDyadicPoly M`. -/
theorem hpGradedSqrtMap_eqOn_inner (ρ : ℝ) (M : ℕ) {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ≤ (1 / 2 : ℝ) ^ M) : hpGradedSqrtMap ρ M x = (secantDyadicPoly M).eval x.1 := by
  dsimp only [hpGradedSqrtMap, hpDyadicPiecewiseMap, ContinuousMap.coe_mk]
  have hfr := dyadicGlueAux_freeze (base := fun t ↦ (secantDyadicPoly M).eval t)
    (layer := fun j t ↦
      (hpDyadicPoly M (fun i ↦ Nat.ceil (sqrtLayerSlope ρ * ((M - i.1 : ℕ) : ℝ))) j).eval t)
    (k := 0) (m := M) (x := x.1) (by omega) (by simpa using hx)
  simpa only [Nat.zero_add, dyadicGlueAux] using hfr

/-- On layer $[2^{-(j+1)}, 2^{-j}]$, `hpGradedSqrtMap ρ M` agrees with `hpLayerPoly ρ M j`. -/
theorem hpGradedSqrtMap_eqOn_layer (ρ : ℝ) (M : ℕ) (j : Fin M) {x : Set.Icc (0 : ℝ) 1}
    (hx : x.1 ∈ Set.Icc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1)) :
    hpGradedSqrtMap ρ M x = (hpLayerPoly ρ M j).eval x.1 := by
  dsimp only [hpGradedSqrtMap, hpDyadicPiecewiseMap, hpLayerPoly, ContinuousMap.coe_mk]
  exact dyadicGlueAux_eq_layer (eval_secantDyadicPoly_knot M)
    (fun _ ↦ (eval_endpointMatchedPoly_left _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _))
    (fun _ ↦ (eval_endpointMatchedPoly_right _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _)) j hx

/-- `hpGradedSqrtMap ρ M` matches `modelSqrt` at $x = 0$. -/
theorem hpGradedSqrtMap_zero (ρ : ℝ) (M : ℕ) :
    hpGradedSqrtMap ρ M ⟨0, left_mem_Icc.mpr zero_le_one⟩ =
      modelSqrt ⟨0, left_mem_Icc.mpr zero_le_one⟩ := by
  rw [hpGradedSqrtMap_eqOn_inner ρ M (by positivity), eval_secantDyadicPoly_zero, modelSqrt_zero]

/-- `hpGradedSqrtMap ρ M` matches `modelSqrt` at every dyadic knot $2^{-k}$ ($k \le M$). -/
theorem hpGradedSqrtMap_dyadic_knot (ρ : ℝ) {M k : ℕ} (hk : k ≤ M) :
    hpGradedSqrtMap ρ M ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ =
      modelSqrt ⟨(1 / 2 : ℝ) ^ k, by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩ := by
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · rw [hpGradedSqrtMap_eqOn_inner ρ k le_rfl, eval_secantDyadicPoly_knot, modelSqrt_apply]
  · let j : Fin M := ⟨k, hk_lt⟩
    rw [hpGradedSqrtMap_eqOn_layer ρ M j ⟨(dyadicLayer_lt k).le, le_rfl⟩, modelSqrt_apply]
    exact (eval_endpointMatchedPoly_right _ _ (dyadicLayer_lt j.1) _ _).trans
      (sqrtOnIcc_apply _ _ _ _)

private lemma exists_dyadic_layer_mem {M : ℕ} {x : ℝ} (hx_gt : (1 / 2 : ℝ) ^ M < x) (hx1 : x ≤ 1) :
    ∃ j : Fin M, x ∈ Set.Icc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) := by
  induction M with
  | zero => simp at hx_gt; linarith
  | succ M ih =>
    by_cases hM : (1 / 2 : ℝ) ^ M < x
    · obtain ⟨j, hj⟩ := ih hM; exact ⟨j.castSucc, hj⟩
    · exact ⟨⟨M, Nat.lt_succ_self M⟩, hx_gt.le, not_lt.mp hM⟩

private lemma norm_modelSqrt_sub_hpDyadicPiecewiseMap_le {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) (M : ℕ) (deg : Fin M → ℕ)
    (hdeg : ∀ j : Fin M, Nat.ceil (sqrtLayerSlope ρ * ((M - j.1 : ℕ) : ℝ)) ≤ deg j) :
    ‖modelSqrt - hpDyadicPiecewiseMap M deg‖ ≤
      max 1 (8 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  rw [ContinuousMap.sub_apply, modelSqrt_apply, Real.norm_eq_abs]
  dsimp only [hpDyadicPiecewiseMap, ContinuousMap.coe_mk]
  by_cases hx : x.1 ≤ (1 / 2 : ℝ) ^ M
  · have hfr := dyadicGlueAux_freeze (base := fun t ↦ (secantDyadicPoly M).eval t)
      (layer := fun j t ↦ (hpDyadicPoly M deg j).eval t)
      (k := 0) (m := M) (x := x.1) (by omega) (by simpa using hx)
    rw [show dyadicGlueAux M (fun t ↦ (secantDyadicPoly M).eval t)
        (fun j t ↦ (hpDyadicPoly M deg j).eval t) M x.1 = (secantDyadicPoly M).eval x.1 by
      simpa only [Nat.zero_add, dyadicGlueAux] using hfr]
    exact (abs_sqrt_sub_eval_secantDyadicPoly_le M x.2.1 hx).trans
      (le_mul_of_one_le_left (by positivity) (le_max_left 1 (8 / (ρ - 1))))
  · obtain ⟨j, hj⟩ := exists_dyadic_layer_mem (not_le.mp hx) x.2.2
    rw [dyadicGlueAux_eq_layer (eval_secantDyadicPoly_knot M)
      (fun _ ↦ (eval_endpointMatchedPoly_left _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _))
      (fun _ ↦ (eval_endpointMatchedPoly_right _ _ _ _ _).trans (sqrtOnIcc_apply _ _ _ _)) j hj]
    calc |Real.sqrt x.1 - (hpDyadicPoly M deg j).eval x.1|
        ≤ 2 * Polynomial.bestUniformError ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (deg j)
            (sqrtOnIcc _ _ (by positivity)) := by
          dsimp only [hpDyadicPoly]
          rw [← sqrtOnIcc_apply ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1)
            (by positivity) ⟨x.1, hj⟩]
          exact abs_sub_eval_endpointMatchedPoly_le _ _ (dyadicLayer_lt j.1) (deg j)
            (sqrtOnIcc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) (by positivity)) ⟨x.1, hj⟩
      _ ≤ 2 * ((4 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M) := by
          gcongr
          exact (Polynomial.bestUniformError_anti _ _ (hdeg j) _).trans
            (bestUniformError_sqrt_dyadic_layer_le_of_linear_taper_explicit hρ1 hρ2 M j)
      _ = (8 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M := by ring
      _ ≤ max 1 (8 / (ρ - 1)) * ((Real.sqrt 2)⁻¹) ^ M :=
        mul_le_mul_of_nonneg_right (le_max_right 1 (8 / (ρ - 1))) (by positivity)

/-- **Layer-indexed exponential accuracy** of `hpGradedSqrtMap ρ M` on $[0, 1]$. -/
theorem norm_modelSqrt_sub_hpGradedSqrtMap_le {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    ∃ K > 0, ∀ M : ℕ, ‖modelSqrt - hpGradedSqrtMap ρ M‖ ≤ K * ((Real.sqrt 2)⁻¹) ^ M :=
  ⟨max 1 (8 / (ρ - 1)), lt_max_of_lt_left one_pos, fun M ↦
    norm_modelSqrt_sub_hpDyadicPiecewiseMap_le hρ1 hρ2 M _ fun _ ↦ le_rfl⟩

/-- Local endpoint-matched polynomial on layer $j < M$ of uniform degree
$\max(1, \lceil \mu M \rceil)$. -/
noncomputable def hpUniformLayerPoly (ρ : ℝ) (M : ℕ) (j : Fin M) : ℝ[X] :=
  hpDyadicPoly M (fun _ ↦ Nat.ceil (sqrtLayerSlope ρ * (M : ℝ))) j

/-- `hpUniformLayerPoly ρ M j` has degree at most $\max(1, \lceil \mu M \rceil)$. -/
theorem hpUniformLayerPoly_mem_degreeLE (ρ : ℝ) (M : ℕ) (j : Fin M) :
    hpUniformLayerPoly ρ M j ∈
      Polynomial.degreeLE ℝ (max 1 (Nat.ceil (sqrtLayerSlope ρ * (M : ℝ)))) :=
  endpointMatchedPoly_mem_degreeLE _ _ (dyadicLayer_lt j.1) _ _

/-- Globally continuous 1D piecewise-polynomial approximant with uniform layer degree
$\lceil \mu M \rceil$. -/
noncomputable def hpUniformSqrtMap (ρ : ℝ) (M : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  hpDyadicPiecewiseMap M (fun _ ↦ Nat.ceil (sqrtLayerSlope ρ * (M : ℝ)))

/-- Layer-indexed exponential accuracy of `hpUniformSqrtMap ρ M`. -/
theorem norm_modelSqrt_sub_hpUniformSqrtMap_le {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    ∃ K > 0, ∀ M : ℕ, ‖modelSqrt - hpUniformSqrtMap ρ M‖ ≤ K * ((Real.sqrt 2)⁻¹) ^ M :=
  ⟨max 1 (8 / (ρ - 1)), lt_max_of_lt_left one_pos, fun M ↦
    norm_modelSqrt_sub_hpDyadicPiecewiseMap_le hρ1 hρ2 M _ fun j ↦
      Nat.ceil_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le M j.1))
        (sqrtLayerSlope_pos hρ1).le)⟩

/-- Root-exponential rate constant $C_{\mathrm{unif}} = \sqrt{(\log 2)(\log \rho) / 2}$. -/
noncomputable def uniformRateConst (ρ : ℝ) : ℝ := Real.sqrt (Real.log 2 * Real.log ρ / 2)

/-- Root-exponential rate constant $C_{\mathrm{tap}} = \sqrt{(\log 2)(\log \rho)}$. -/
noncomputable def taperedRateConst (ρ : ℝ) : ℝ := Real.sqrt (Real.log 2 * Real.log ρ)

theorem uniformRateConst_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < uniformRateConst ρ :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (Real.log_pos one_lt_two) (Real.log_pos hρ)) zero_lt_two)

theorem taperedRateConst_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < taperedRateConst ρ :=
  Real.sqrt_pos.mpr (mul_pos (Real.log_pos one_lt_two) (Real.log_pos hρ))

/-- Exact $\sqrt{2}$ rate speedup: $C_{\mathrm{tap}} = \sqrt{2}\, C_{\mathrm{unif}}$. -/
theorem taperedRateConst_eq_sqrt_two_mul (ρ : ℝ) :
    taperedRateConst ρ = Real.sqrt 2 * uniformRateConst ρ := by
  rw [taperedRateConst, uniformRateConst]
  rcases le_or_gt 0 (Real.log 2 * Real.log ρ) with h | h
  · rw [← Real.sqrt_mul zero_le_two, show 2 * (Real.log 2 * Real.log ρ / 2) =
      Real.log 2 * Real.log ρ by ring]
  · rw [Real.sqrt_eq_zero_of_nonpos h.le,
      Real.sqrt_eq_zero_of_nonpos (show Real.log 2 * Real.log ρ / 2 ≤ 0 by linarith), mul_zero]

/-- **Factor-of-$2$ DOF equivalence**: $C_{\mathrm{unif}} \sqrt{2N} = C_{\mathrm{tap}} \sqrt{N}$. -/
theorem uniformRateConst_mul_sqrt_two_mul (ρ N : ℝ) :
    uniformRateConst ρ * Real.sqrt (2 * N) = taperedRateConst ρ * Real.sqrt N := by
  rw [taperedRateConst_eq_sqrt_two_mul, Real.sqrt_mul zero_le_two]; ring

private lemma div_sqrt_slope {ρ : ℝ} (hρ : 1 < ρ) :
    (Real.log 2 / 2) / Real.sqrt (sqrtLayerSlope ρ) = uniformRateConst ρ := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two; have hlogρ := Real.log_pos hρ
  rw [sqrtLayerSlope_def, Real.sqrt_div hlog2, Real.sqrt_mul zero_le_two, uniformRateConst,
    Real.sqrt_div (mul_nonneg hlog2 hlogρ.le), Real.sqrt_mul hlog2]
  have hs2_ne := (Real.sqrt_pos.mpr (Real.log_pos one_lt_two)).ne'
  have hs2_sq : Real.sqrt (Real.log 2) ^ 2 = Real.log 2 := Real.sq_sqrt hlog2
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two; field_simp [hs2_ne]; nlinarith

private lemma div_sqrt_half_slope {ρ : ℝ} (hρ : 1 < ρ) :
    (Real.log 2 / 2) / Real.sqrt ((1 / 2) * sqrtLayerSlope ρ) = taperedRateConst ρ := by
  rw [Real.sqrt_mul (by norm_num),
    show (Real.log 2 / 2) / (Real.sqrt (1 / 2) * Real.sqrt (sqrtLayerSlope ρ)) =
      ((Real.log 2 / 2) / Real.sqrt (sqrtLayerSlope ρ)) / Real.sqrt (1 / 2) by ring,
    div_sqrt_slope hρ, taperedRateConst_eq_sqrt_two_mul, Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div, div_inv_eq_mul, mul_comm]

private lemma inv_sqrt_two_pow_le_exp_of_quad_upper {A b : ℝ} (hA : 0 < A)
    (M : ℕ) {N : ℝ} (hN_le : N ≤ A * (M : ℝ) ^ 2 + b * (M : ℝ) + 1) :
    ((Real.sqrt 2)⁻¹) ^ M ≤
      Real.exp ((Real.log 2 / 2) * (max 1 (b / (2 * Real.sqrt A)) / Real.sqrt A)) *
        Real.exp (-((Real.log 2 / 2) / Real.sqrt A) * Real.sqrt N) := by
  let D : ℝ := max 1 (b / (2 * Real.sqrt A)); have hsqrtA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hD_sq : 1 ≤ D ^ 2 := by have : 1 ≤ D := le_max_left _ _; nlinarith
  have hD_lin : b ≤ 2 * Real.sqrt A * D :=
    (div_le_iff₀' (mul_pos two_pos hsqrtA)).mp (le_max_right _ _)
  have hquad : N ≤ (Real.sqrt A * (M : ℝ) + D) ^ 2 := by
    calc N ≤ A * (M : ℝ) ^ 2 + b * (M : ℝ) + 1 := hN_le
      _ ≤ A * (M : ℝ) ^ 2 + (2 * Real.sqrt A * D) * (M : ℝ) + D ^ 2 := by nlinarith
      _ = (Real.sqrt A * (M : ℝ) + D) ^ 2 := by rw [add_sq, mul_pow, Real.sq_sqrt hA.le]; ring
  have hM_ge : (Real.sqrt N - D) / Real.sqrt A ≤ (M : ℝ) :=
    (div_le_iff₀ hsqrtA).mpr
      (by linarith [(Real.sqrt_le_sqrt hquad).trans_eq (Real.sqrt_sq (by positivity))])
  rw [inv_sqrt_two_pow_eq_exp', ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left hM_ge (div_nonneg (Real.log_nonneg one_le_two) zero_le_two)
  linarith [show (Real.log 2 / 2) * ((Real.sqrt N - D) / Real.sqrt A) =
    ((Real.log 2 / 2) / Real.sqrt A) * Real.sqrt N - (Real.log 2 / 2) * (D / Real.sqrt A) by ring]

private noncomputable def taperedExpConst (ρ : ℝ) : ℝ :=
  let A := (1 / 2) * sqrtLayerSlope ρ
  let b := (1 / 2) * sqrtLayerSlope ρ + 1
  Real.exp ((Real.log 2 / 2) * (max 1 (b / (2 * Real.sqrt A)) / Real.sqrt A))

private lemma inv_sqrt_two_pow_le_exp_tapered {ρ : ℝ} (hρ : 1 < ρ) (M : ℕ) {N : ℝ}
    (hN : N ≤ (taperedMeshDOF (sqrtLayerSlope ρ) M : ℝ)) :
    ((Real.sqrt 2)⁻¹) ^ M ≤ taperedExpConst ρ * Real.exp (-taperedRateConst ρ * Real.sqrt N) := by
  let μ := sqrtLayerSlope ρ; let A := (1 / 2) * μ; let b := (1 / 2) * μ + 1
  have hμ := sqrtLayerSlope_pos hρ; have hA : 0 < A := by dsimp [A]; positivity
  have h := inv_sqrt_two_pow_le_exp_of_quad_upper (b := b) hA M
    (hN.trans ((taperedMeshDOF_upper_bound hμ.le M).trans_eq (by dsimp [A, b]; ring)))
  rwa [div_sqrt_half_slope hρ] at h

/-- **DOF-indexed root-exponential convergence for linearly tapered 1D $hp$ meshes**. -/
theorem norm_modelSqrt_sub_hpGradedSqrtMap_le_taperedDOF {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    ∃ K' > 0, ∀ M : ℕ, ‖modelSqrt - hpGradedSqrtMap ρ M‖ ≤ K' *
      Real.exp (-taperedRateConst ρ * Real.sqrt (taperedMeshDOF (sqrtLayerSlope ρ) M : ℝ)) := by
  obtain ⟨K, hK, hlayer⟩ := norm_modelSqrt_sub_hpGradedSqrtMap_le hρ1 hρ2
  refine ⟨K * taperedExpConst ρ, mul_pos hK (Real.exp_pos _), fun M ↦ ?_⟩
  have h := inv_sqrt_two_pow_le_exp_tapered hρ1 M (le_rfl)
  calc ‖modelSqrt - hpGradedSqrtMap ρ M‖ ≤ K * ((Real.sqrt 2)⁻¹) ^ M := hlayer M
    _ ≤ (K * taperedExpConst ρ) *
          Real.exp (-taperedRateConst ρ * Real.sqrt (taperedMeshDOF (sqrtLayerSlope ρ) M : ℝ)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hK.le

/-- **DOF-indexed root-exponential rate for uniform-degree geometric meshes**. -/
theorem norm_modelSqrt_sub_hpUniformSqrtMap_le_uniformDOF {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    (∃ K' > 0, ∀ M : ℕ, ‖modelSqrt - hpUniformSqrtMap ρ M‖ ≤ K' *
      Real.exp (-uniformRateConst ρ * Real.sqrt (uniformMeshDOF (sqrtLayerSlope ρ) M : ℝ))) ∧
    (∀ M : ℕ, Real.exp (-uniformRateConst ρ * Real.sqrt (uniformMeshDOF (sqrtLayerSlope ρ) M : ℝ)) ≤
      ((Real.sqrt 2)⁻¹) ^ M) := by
  let μ := sqrtLayerSlope ρ; have hμ : 0 < μ := sqrtLayerSlope_pos hρ1
  constructor
  · obtain ⟨K, hK, hlayer⟩ := norm_modelSqrt_sub_hpUniformSqrtMap_le hρ1 hρ2
    let C₁ : ℝ := Real.exp ((Real.log 2 / 2) * (max 1 (1 / (2 * Real.sqrt μ)) / Real.sqrt μ))
    refine ⟨K * C₁, mul_pos hK (Real.exp_pos _), fun M ↦ ?_⟩
    have h := inv_sqrt_two_pow_le_exp_of_quad_upper (b := 1) hμ M
      (by simpa using uniformMeshDOF_upper_bound hμ.le M)
    rw [div_sqrt_slope hρ1] at h
    calc ‖modelSqrt - hpUniformSqrtMap ρ M‖ ≤ K * ((Real.sqrt 2)⁻¹) ^ M := hlayer M
      _ ≤ (K * C₁) * Real.exp (-uniformRateConst ρ * Real.sqrt (uniformMeshDOF μ M : ℝ)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hK.le
  · intro M
    have hsqrt_ge : Real.sqrt (sqrtLayerSlope ρ) * (M : ℝ) ≤
        Real.sqrt (uniformMeshDOF μ M : ℝ) := by
      calc Real.sqrt (sqrtLayerSlope ρ) * (M : ℝ) = Real.sqrt (μ * (M : ℝ) ^ 2) := by
            rw [Real.sqrt_mul hμ.le, Real.sqrt_sq (Nat.cast_nonneg M)]
        _ ≤ Real.sqrt (uniformMeshDOF μ M : ℝ) :=
            Real.sqrt_le_sqrt (uniformMeshDOF_lower_bound hμ.le M)
    have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (uniformRateConst_pos hρ1).le
    have h2 : uniformRateConst ρ * (Real.sqrt (sqrtLayerSlope ρ) * (M : ℝ)) =
        (Real.log 2 / 2) * (M : ℝ) := by
      rw [← div_sqrt_slope hρ1]; field_simp [(Real.sqrt_pos.mpr (sqrtLayerSlope_pos hρ1)).ne']
    rw [inv_sqrt_two_pow_eq_exp', Real.exp_le_exp]; linarith

/-- Largest geometric layer count $M \le N$ satisfying `taperedMeshDOF μ M ≤ N`. -/
noncomputable def layerCountOfDOF (μ : ℝ) (N : ℕ) : ℕ :=
  let s := (Finset.range (N + 1)).filter (fun M ↦ taperedMeshDOF μ M ≤ N)
  if h : s.Nonempty then s.max' h else 0

private lemma layerCountOfDOF_spec {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N) :
    taperedMeshDOF μ (layerCountOfDOF μ N) ≤ N ∧
      N < taperedMeshDOF μ (layerCountOfDOF μ N + 1) := by
  classical
  let s : Finset ℕ := (Finset.range (N + 1)).filter (fun M ↦ taperedMeshDOF μ M ≤ N)
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa [taperedMeshDOF_zero] using hN⟩⟩
  have h_eq : layerCountOfDOF μ N = s.max' hne := by
    dsimp [layerCountOfDOF, s]; split_ifs with h <;> [rfl; exact absurd hne h]
  have hM_le : taperedMeshDOF μ (layerCountOfDOF μ N) ≤ N := by
    have hmem := s.max'_mem hne; rw [← h_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hnot_mem : layerCountOfDOF μ N + 1 ∉ s := fun hmem ↦ by
    have hle := s.le_max' (layerCountOfDOF μ N + 1) hmem; rw [← h_eq] at hle; omega
  exact ⟨hM_le, not_le.mp fun hle ↦ hnot_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((add_one_le_taperedMeshDOF hμ _).trans hM_le)), hle⟩)⟩

/-- $N$-indexed continuous geometric-mesh piecewise polynomial approximation of `modelSqrt`. -/
noncomputable def hpSqrtByDOFWith (ρ : ℝ) (N : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  if 1 ≤ N then hpGradedSqrtMap ρ (layerCountOfDOF (sqrtLayerSlope ρ) N) else 0

/-- Canonical $N$-indexed continuous geometric-mesh piecewise-polynomial approximants
($\rho = 5$). -/
noncomputable def hpSqrtByDOF (N : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) := hpSqrtByDOFWith 5 N

/-- Explicit piecewise-polynomial and DOF-budget characterization of `hpSqrtByDOFWith ρ N`. -/
theorem hpSqrtByDOFWith_piecewise_poly_and_dof {ρ : ℝ} (hρ : 1 < ρ) {N : ℕ} (hN : 1 ≤ N) :
    let M := layerCountOfDOF (sqrtLayerSlope ρ) N
    hpSqrtByDOFWith ρ N = hpGradedSqrtMap ρ M ∧
      taperedMeshDOF (sqrtLayerSlope ρ) M ≤ N ∧
      (∀ x : Set.Icc (0 : ℝ) 1, x.1 ≤ (1 / 2 : ℝ) ^ M →
        hpSqrtByDOFWith ρ N x = (secantDyadicPoly M).eval x.1) ∧
      (∀ (j : Fin M) (x : Set.Icc (0 : ℝ) 1),
        x.1 ∈ Set.Icc ((1 / 2 : ℝ) ^ (j.1 + 1)) ((1 / 2 : ℝ) ^ j.1) →
          hpSqrtByDOFWith ρ N x = (hpLayerPoly ρ M j).eval x.1) := by
  have heq : hpSqrtByDOFWith ρ N = hpGradedSqrtMap ρ (layerCountOfDOF (sqrtLayerSlope ρ) N) := by
    dsimp [hpSqrtByDOFWith]; split_ifs; rfl
  refine ⟨heq, (layerCountOfDOF_spec (sqrtLayerSlope_pos hρ) hN).1,
    fun x hx ↦ by rw [heq]; exact hpGradedSqrtMap_eqOn_inner ρ _ hx,
    fun j x hx ↦ by rw [heq]; exact hpGradedSqrtMap_eqOn_layer ρ _ j hx⟩

/-- Explicit piecewise-polynomial and DOF-budget characterization of `hpSqrtByDOF N`. -/
theorem hpSqrtByDOF_piecewise_poly_and_dof {N : ℕ} (hN : 1 ≤ N) :
    let M := layerCountOfDOF (sqrtLayerSlope 5) N
    hpSqrtByDOF N = hpGradedSqrtMap 5 M ∧ taperedMeshDOF (sqrtLayerSlope 5) M ≤ N :=
  let h := hpSqrtByDOFWith_piecewise_poly_and_dof (by norm_num : (1 : ℝ) < 5) hN; ⟨h.1, h.2.1⟩

/-- **DOF-indexed root-exponential convergence** of `hpSqrtByDOFWith ρ N`. -/
theorem isBigO_modelSqrt_sub_hpSqrtByDOFWith {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    (fun N : ℕ ↦ ‖modelSqrt - hpSqrtByDOFWith ρ N‖) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.exp (-taperedRateConst ρ * Real.sqrt (N : ℝ))) := by
  obtain ⟨K, hK, hlayer⟩ := norm_modelSqrt_sub_hpGradedSqrtMap_le hρ1 hρ2
  refine Asymptotics.IsBigO.of_bound (K * (Real.sqrt 2 * taperedExpConst ρ)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdef : hpSqrtByDOFWith ρ N = hpGradedSqrtMap ρ (layerCountOfDOF (sqrtLayerSlope ρ) N) := by
    dsimp [hpSqrtByDOFWith]; split_ifs with h <;> [rfl; exact absurd hN h]
  let M := layerCountOfDOF (sqrtLayerSlope ρ) N
  have hexp := inv_sqrt_two_pow_le_exp_tapered hρ1 (M + 1)
    (Nat.cast_le.mpr (layerCountOfDOF_spec (sqrtLayerSlope_pos hρ1) hN).2.le)
  have hstep : ((Real.sqrt 2)⁻¹) ^ M = Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ (M + 1) := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]
  calc ‖modelSqrt - hpSqrtByDOFWith ρ N‖ = ‖modelSqrt - hpGradedSqrtMap ρ M‖ := by rw [hdef]
    _ ≤ K * ((Real.sqrt 2)⁻¹) ^ M := hlayer M
    _ = K * (Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ (M + 1)) := by rw [hstep]
    _ ≤ K * (Real.sqrt 2 *
          (taperedExpConst ρ * Real.exp (-taperedRateConst ρ * Real.sqrt (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg 2)) hK.le
    _ = (K * (Real.sqrt 2 * taperedExpConst ρ)) *
          Real.exp (-taperedRateConst ρ * Real.sqrt (N : ℝ)) := by ring

/-- **Canonical $N$-indexed root-exponential convergence** of `hpSqrtByDOF` on $[0, 1]$. -/
theorem isBigO_modelSqrt_sub_hpSqrtByDOF :
    0 < taperedRateConst 5 ∧
      (fun N : ℕ ↦ ‖modelSqrt - hpSqrtByDOF N‖) =O[Filter.atTop]
        (fun N : ℕ ↦ Real.exp (-taperedRateConst 5 * Real.sqrt (N : ℝ))) :=
  ⟨taperedRateConst_pos (by norm_num),
    isBigO_modelSqrt_sub_hpSqrtByDOFWith (by norm_num) five_lt_optimalSqrtBernsteinRho⟩

/-- Largest geometric layer count $M \le N$ satisfying `uniformMeshDOF μ M ≤ N`. -/
noncomputable def layerCountOfUniformDOF (μ : ℝ) (N : ℕ) : ℕ :=
  let s := (Finset.range (N + 1)).filter (fun M ↦ uniformMeshDOF μ M ≤ N)
  if h : s.Nonempty then s.max' h else 0

theorem layerCountOfUniformDOF_def (μ : ℝ) (N : ℕ) :
    layerCountOfUniformDOF μ N =
      let s := (Finset.range (N + 1)).filter (fun M ↦ uniformMeshDOF μ M ≤ N)
      if h : s.Nonempty then s.max' h else 0 := by rfl

private lemma add_one_le_uniformMeshDOF {μ : ℝ} (hμ : 0 < μ) (M : ℕ) :
    M + 1 ≤ uniformMeshDOF μ M := by
  rw [uniformMeshDOF_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · norm_num
  · have h1 : 1 ≤ Nat.ceil (μ * (M : ℝ)) :=
      Nat.one_le_ceil_iff.mpr (mul_pos hμ (Nat.cast_pos.mpr hM))
    have h2 : M * 1 ≤ M * Nat.ceil (μ * (M : ℝ)) := Nat.mul_le_mul_left M h1
    omega

private lemma layerCountOfUniformDOF_spec {μ : ℝ} (hμ : 0 < μ) {N : ℕ} (hN : 1 ≤ N) :
    uniformMeshDOF μ (layerCountOfUniformDOF μ N) ≤ N ∧
      N < uniformMeshDOF μ (layerCountOfUniformDOF μ N + 1) := by
  classical
  let s : Finset ℕ := (Finset.range (N + 1)).filter (fun M ↦ uniformMeshDOF μ M ≤ N)
  have h0 : uniformMeshDOF μ 0 = 1 := by simp [uniformMeshDOF_def]
  have hne : s.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simpa [h0] using hN⟩⟩
  have h_eq : layerCountOfUniformDOF μ N = s.max' hne := by
    dsimp [layerCountOfUniformDOF, s]; split_ifs with h <;> [rfl; exact absurd hne h]
  have hM_le : uniformMeshDOF μ (layerCountOfUniformDOF μ N) ≤ N := by
    have hmem := s.max'_mem hne; rw [← h_eq] at hmem; exact (Finset.mem_filter.mp hmem).2
  have hnot_mem : layerCountOfUniformDOF μ N + 1 ∉ s := fun hmem ↦ by
    have hle := s.le_max' (layerCountOfUniformDOF μ N + 1) hmem; rw [← h_eq] at hle; omega
  exact ⟨hM_le, not_le.mp fun hle ↦ hnot_mem (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((add_one_le_uniformMeshDOF hμ _).trans hM_le)), hle⟩)⟩

/-- $N$-indexed continuous uniform-degree geometric-mesh piecewise-polynomial approximant to
`modelSqrt`. -/
noncomputable def hpUniformSqrtByDOFWith (ρ : ℝ) (N : ℕ) : C(Set.Icc (0 : ℝ) 1, ℝ) :=
  if 1 ≤ N then hpUniformSqrtMap ρ (layerCountOfUniformDOF (sqrtLayerSlope ρ) N) else 0

theorem hpUniformSqrtByDOFWith_def (ρ : ℝ) (N : ℕ) :
    hpUniformSqrtByDOFWith ρ N =
      if 1 ≤ N then hpUniformSqrtMap ρ (layerCountOfUniformDOF (sqrtLayerSlope ρ) N) else 0 := by
  rfl

/-- Exact squared rate identity $C_{\mathrm{tap}}^2 = 2 C_{\mathrm{unif}}^2$. -/
theorem taperedRateConst_sq_eq_two_mul (ρ : ℝ) :
    taperedRateConst ρ ^ 2 = 2 * uniformRateConst ρ ^ 2 := by
  rw [taperedRateConst_eq_sqrt_two_mul, mul_pow, Real.sq_sqrt zero_le_two]

private noncomputable def uniformExpConst (ρ : ℝ) : ℝ :=
  let μ := sqrtLayerSlope ρ
  Real.exp ((Real.log 2 / 2) * (max 1 (1 / (2 * Real.sqrt μ)) / Real.sqrt μ))

private lemma inv_sqrt_two_pow_le_exp_uniform {ρ : ℝ} (hρ : 1 < ρ) (M : ℕ) {N : ℝ}
    (hN : N ≤ (uniformMeshDOF (sqrtLayerSlope ρ) M : ℝ)) :
    ((Real.sqrt 2)⁻¹) ^ M ≤ uniformExpConst ρ * Real.exp (-uniformRateConst ρ * Real.sqrt N) := by
  let μ := sqrtLayerSlope ρ
  have hμ := sqrtLayerSlope_pos hρ
  have h := inv_sqrt_two_pow_le_exp_of_quad_upper (b := 1) hμ M
    (hN.trans (by simpa using uniformMeshDOF_upper_bound hμ.le M))
  rwa [div_sqrt_slope hρ] at h

/-- **DOF-indexed root-exponential convergence** of `hpUniformSqrtByDOFWith ρ N`. -/
theorem isBigO_modelSqrt_sub_hpUniformSqrtByDOFWith {ρ : ℝ} (hρ1 : 1 < ρ)
    (hρ2 : ρ < optimalSqrtBernsteinRho) :
    (fun N : ℕ ↦ ‖modelSqrt - hpUniformSqrtByDOFWith ρ N‖) =O[Filter.atTop]
      (fun N : ℕ ↦ Real.exp (-uniformRateConst ρ * Real.sqrt (N : ℝ))) := by
  obtain ⟨K, hK, hlayer⟩ := norm_modelSqrt_sub_hpUniformSqrtMap_le hρ1 hρ2
  refine Asymptotics.IsBigO.of_bound (K * (Real.sqrt 2 * uniformExpConst ρ)) ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.exp_pos _).le]
  have hdef : hpUniformSqrtByDOFWith ρ N =
      hpUniformSqrtMap ρ (layerCountOfUniformDOF (sqrtLayerSlope ρ) N) := by
    dsimp [hpUniformSqrtByDOFWith]; split_ifs with h <;> [rfl; exact absurd hN h]
  let M := layerCountOfUniformDOF (sqrtLayerSlope ρ) N
  have hexp := inv_sqrt_two_pow_le_exp_uniform hρ1 (M + 1)
    (Nat.cast_le.mpr (layerCountOfUniformDOF_spec (sqrtLayerSlope_pos hρ1) hN).2.le)
  have hstep : ((Real.sqrt 2)⁻¹) ^ M = Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ (M + 1) := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr two_pos).ne', one_mul]
  calc ‖modelSqrt - hpUniformSqrtByDOFWith ρ N‖ = ‖modelSqrt - hpUniformSqrtMap ρ M‖ := by rw [hdef]
    _ ≤ K * ((Real.sqrt 2)⁻¹) ^ M := hlayer M
    _ = K * (Real.sqrt 2 * ((Real.sqrt 2)⁻¹) ^ (M + 1)) := by rw [hstep]
    _ ≤ K * (Real.sqrt 2 *
          (uniformExpConst ρ * Real.exp (-uniformRateConst ρ * Real.sqrt (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg 2)) hK.le
    _ = (K * (Real.sqrt 2 * uniformExpConst ρ)) *
          Real.exp (-uniformRateConst ρ * Real.sqrt (N : ℝ)) := by ring

/-- Algebraic $p = 0$ equal-oscillation grid $x_k = (k / N)^2$ on $[0, 1]$: equalizing
$\sqrt{x_{k+1}} - \sqrt{x_k} = 1 / N$ yields $O(1 / N)$ piecewise-constant accuracy (algebraic,
strictly slower than any geometric mesh $\sigma^N$). -/
theorem algEqualOscillation_sqrt_le {N : ℕ} (hN : 0 < N) (k : Fin N) (x : Set.Icc (0 : ℝ) 1)
    (hx0 : ((k.1 : ℝ) / (N : ℝ)) ^ 2 ≤ x.1)
    (hx1 : x.1 ≤ (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2) :
    |Real.sqrt x.1 - (k.1 : ℝ) / (N : ℝ)| ≤ 1 / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_nn : 0 ≤ (k.1 : ℝ) / (N : ℝ) := by positivity
  have hk1_nn : 0 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hlo : (k.1 : ℝ) / (N : ℝ) ≤ Real.sqrt x.1 :=
    (Real.sqrt_sq hk_nn).symm.trans_le (Real.sqrt_le_sqrt hx0)
  have hhi : Real.sqrt x.1 ≤ ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
    (Real.sqrt_le_sqrt hx1).trans_eq (Real.sqrt_sq hk1_nn)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  have hdiff : ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (k.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
    push_cast; ring
  linarith

/-- Every geometric mesh $\sigma^N$ ($0 < \sigma < 1$) concentrates near $x = 0$ strictly faster
than the algebraic equal-oscillation mesh $(1 / N)^2$. -/
theorem tendsto_geom_div_algEqualOscillation {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    Tendsto (fun N : ℕ ↦ σ ^ N / (1 / (N : ℝ)) ^ 2) Filter.atTop (𝓝 0) := by
  let r : ℝ := -Real.log σ
  have hr : 0 < r := neg_pos.mpr (Real.log_neg hσ0 hσ1)
  have hlim : Tendsto (fun N : ℕ ↦ r⁻¹ ^ 2 * ((r * (N : ℝ)) ^ 2 * Real.exp (-(r * (N : ℝ)))))
      Filter.atTop (𝓝 0) := by
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hr)
    have hmul := hcomp.const_mul (r⁻¹ ^ 2)
    rwa [mul_zero] at hmul
  refine hlim.congr fun N ↦ ?_
  have hpow : σ ^ N = Real.exp (-(r * (N : ℝ))) := by
    rw [show -(r * (N : ℝ)) = (N : ℝ) * Real.log σ by dsimp [r]; ring,
      Real.exp_nat_mul, Real.exp_log hσ0]
  rw [one_div, div_eq_mul_inv, ← inv_pow, inv_inv, mul_comm, hpow]
  field_simp [hr.ne']

/-- Super-exponential $h$-refinement mesh nodes $x_k = \exp(-c k^2)$ near $x = 0$. -/
noncomputable def superExpMeshNode (c : ℝ) (k : ℕ) : ℝ := Real.exp (-c * (k : ℝ) ^ 2)

theorem superExpMeshNode_def (c : ℝ) (k : ℕ) :
    superExpMeshNode c k = Real.exp (-c * (k : ℝ) ^ 2) := by rfl

/-- Consecutive mesh-node ratios $x_{k+1} / x_k = \exp(-c (2k + 1))$ tend to $0$ as $k \to \infty$
for $c > 0$. -/
theorem superExpMeshNode_ratio_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun k : ℕ ↦ superExpMeshNode c (k + 1) / superExpMeshNode c k)
      Filter.atTop (𝓝 0) := by
  have hpos : Tendsto (fun k : ℕ ↦ c * (2 * (k : ℝ) + 1)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (zero_lt_two' ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
  have harg : Tendsto (fun k : ℕ ↦ -(c * (2 * (k : ℝ) + 1))) Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp hpos
  refine (Real.tendsto_exp_atBot.comp harg).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [superExpMeshNode_def, superExpMeshNode_def, ← Real.exp_sub]
  congr 1; push_cast; ring

/-- Super-exponential $h$-refinement nodes $x_k = \exp(-c k^2)$ ($c > 0$) decay strictly faster
than any geometric mesh $\sigma^k$ ($\sigma > 0$). -/
theorem superExpMeshNode_div_geom_tendsto_zero {c σ : ℝ} (hc : 0 < c) (hσ : 0 < σ) :
    Tendsto (fun k : ℕ ↦ superExpMeshNode c k / σ ^ k) Filter.atTop (𝓝 0) := by
  have hlin : Tendsto (fun k : ℕ ↦ c * (k : ℝ) + Real.log σ) Filter.atTop Filter.atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_add
      (tendsto_const_nhds (x := Real.log σ))
  have hpos : Tendsto (fun k : ℕ ↦ (k : ℝ) * (c * (k : ℝ) + Real.log σ))
      Filter.atTop Filter.atTop :=
    tendsto_atTop_mono' Filter.atTop
      ((hlin.eventually_ge_atTop 1).mono fun k hk ↦ le_mul_of_one_le_right (Nat.cast_nonneg k) hk)
      tendsto_natCast_atTop_atTop
  have harg : Tendsto (fun k : ℕ ↦ -((k : ℝ) * (c * (k : ℝ) + Real.log σ)))
      Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp hpos
  refine (Real.tendsto_exp_atBot.comp harg).congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [superExpMeshNode_def,
    show σ ^ k = Real.exp ((k : ℝ) * Real.log σ) by rw [Real.exp_nat_mul, Real.exp_log hσ],
    ← Real.exp_sub]
  congr 1; ring

/-- Logarithmic step size $\log x_k - \log x_{k+1} = c (2k + 1)$ of `superExpMeshNode c`. -/
theorem superExpMeshNode_log_step (c : ℝ) (k : ℕ) :
    Real.log (superExpMeshNode c k) - Real.log (superExpMeshNode c (k + 1)) =
      c * (2 * (k : ℝ) + 1) := by
  rw [superExpMeshNode_def, superExpMeshNode_def, Real.log_exp, Real.log_exp]
  push_cast; ring

/-- Inner-element $p = 0$ approximation error $|\sqrt{x} - 0| \le \exp(-c M^2 / 2)$ on
$[0, x_M]$. -/
theorem superExpPiecewiseConst_sqrt_inner_le (c : ℝ) (M : ℕ)
    (x : Set.Icc (0 : ℝ) 1) (hx : x.1 ≤ superExpMeshNode c M) :
    |Real.sqrt x.1 - 0| ≤ Real.exp (-c * (M : ℝ) ^ 2 / 2) := by
  rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt x.1 ≤ Real.sqrt (superExpMeshNode c M) := Real.sqrt_le_sqrt hx
    _ = Real.exp (-c * (M : ℝ) ^ 2 / 2) := by
        rw [superExpMeshNode_def, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

/-- Exact linearly tapered log-density mesh nodes
$x_k = \exp(s_{\min} (1 - \sqrt{1 - k / M}))$ realizing linear log-density tapering via
fixed-degree $h$-refinement. -/
noncomputable def taperedLogMeshNode (sMin : ℝ) (M k : ℕ) : ℝ :=
  Real.exp (sMin * (1 - Real.sqrt (1 - (k : ℝ) / (M : ℝ))))

theorem taperedLogMeshNode_def (sMin : ℝ) (M k : ℕ) :
    taperedLogMeshNode sMin M k =
      Real.exp (sMin * (1 - Real.sqrt (1 - (k : ℝ) / (M : ℝ)))) := by rfl

/-- Every `taperedLogMeshNode sMin M k` ($0 \le k \le M$, $s_{\min} \le 0$) lies in
$[\exp(s_{\min}), 1]$. -/
theorem taperedLogMeshNode_mem_Icc {sMin : ℝ} (hsMin : sMin ≤ 0) {M k : ℕ} (hk : k ≤ M) :
    taperedLogMeshNode sMin M k ∈ Set.Icc (Real.exp sMin) 1 := by
  have hkm0 : 0 ≤ (k : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg M)
  have hkm1 : (k : ℝ) / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg M)
  have hsqrt0 : 0 ≤ Real.sqrt (1 - (k : ℝ) / (M : ℝ)) := Real.sqrt_nonneg _
  have hsqrt1 : Real.sqrt (1 - (k : ℝ) / (M : ℝ)) ≤ 1 :=
    Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  rw [Set.mem_Icc, taperedLogMeshNode_def]
  exact ⟨Real.exp_le_exp.mpr (by nlinarith), Real.exp_le_one_iff.mpr (by nlinarith)⟩

/-- Exact cumulative log-density identity for `taperedLogMeshNode`: the normalized node index
$(k / M) \cdot \frac{1}{2} |s_{\min}|$ equals $-s_k - s_k^2 / (2 |s_{\min}|)$ where
$s_k = \log x_k$, matching the antiderivative of linearly tapered pole density on $[s_{\min},
  0]$. -/
theorem taperedLogMeshNode_log_eq {sMin : ℝ} (hsMin : sMin < 0) {M k : ℕ} (hM : 0 < M)
    (hk : k ≤ M) :
    ((k : ℝ) / (M : ℝ)) * ((1 / 2) * (-sMin)) =
      -(Real.log (taperedLogMeshNode sMin M k)) -
        (Real.log (taperedLogMeshNode sMin M k)) ^ 2 / (2 * (-sMin)) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hs_ne : (-sMin) ≠ 0 := (neg_pos.mpr hsMin).ne'
  rw [taperedLogMeshNode_def, Real.log_exp]
  have hu_sq : Real.sqrt (1 - (k : ℝ) / (M : ℝ)) ^ 2 = 1 - (k : ℝ) / (M : ℝ) :=
    Real.sq_sqrt (sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr hk) (Nat.cast_nonneg M)))
  rw [show -(sMin * (1 - Real.sqrt (1 - (k : ℝ) / (M : ℝ)))) -
      (sMin * (1 - Real.sqrt (1 - (k : ℝ) / (M : ℝ)))) ^ 2 / (2 * (-sMin)) =
    -(sMin * (1 - Real.sqrt (1 - (k : ℝ) / (M : ℝ)))) -
      sMin ^ 2 * (1 - 2 * Real.sqrt (1 - (k : ℝ) / (M : ℝ)) +
        Real.sqrt (1 - (k : ℝ) / (M : ℝ)) ^ 2) / (2 * (-sMin)) by ring]
  rw [hu_sq]
  field_simp [hM_ne, hs_ne]
  ring

end GlobalHpConvergence

/-! ### 2. Double-Exponential (`tanh-sinh`) Endpoint Clustering and Singular Quadrature -/

section DoubleExponentialBridge

/-- **Exact sigmoid representation** of Takahasi--Mori `tanh-sinh` abscissae on $[0, 1]$. -/
theorem deAbscissa_zero_one_eq_sigmoid (t : ℝ) :
    Quadrature.deAbscissa 0 1 t = Real.sigmoid (Real.pi * Real.sinh t) := by
  rw [Quadrature.deAbscissa_def, Quadrature.deUnitMap_def, sigmoid_eq_one_add_tanh,
    show Real.pi / 2 * Real.sinh t = (Real.pi * Real.sinh t) / 2 by ring]; ring

/-- **Exact sigmoid representation** of `deWeight 0 1 t`. -/
theorem deWeight_zero_one_eq_sigmoid (t : ℝ) :
    Quadrature.deWeight 0 1 t =
      Real.pi * Real.cosh t * Real.sigmoid (Real.pi * Real.sinh t) *
        (1 - Real.sigmoid (Real.pi * Real.sinh t)) := by
  have h1 : HasDerivAt (Real.sigmoid ∘ fun s : ℝ ↦ Real.pi * Real.sinh s)
      (Quadrature.deWeight 0 1 t) t := by
    change HasDerivAt (fun s : ℝ ↦ Real.sigmoid (Real.pi * Real.sinh s)) _ t
    simpa [funext deAbscissa_zero_one_eq_sigmoid] using Quadrature.hasDerivAt_deAbscissa 0 1 t
  have hu : HasDerivAt (fun s : ℝ ↦ Real.pi * Real.sinh s) (Real.pi * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul Real.pi
  exact (h1.unique ((Real.hasDerivAt_sigmoid (Real.pi * Real.sinh t)).comp t hu)).trans (by ring)

/-- Strict positivity of `Quadrature.deAbscissa 0 1 (-t)` for all $t \in \mathbb{R}$. -/
theorem deAbscissa_zero_one_neg_pos (t : ℝ) : 0 < Quadrature.deAbscissa 0 1 (-t) :=
  (Quadrature.deAbscissa_mem_Ioo zero_lt_one (-t)).1

/-- **Double-exponential clustering near $x = 0$**: `deAbscissa 0 1 (-t) ≤ exp (-π * sinh t)`. -/
theorem deAbscissa_zero_one_neg_le_exp {t : ℝ} (ht : 0 ≤ t) :
    Quadrature.deAbscissa 0 1 (-t) ≤ Real.exp (-Real.pi * Real.sinh t) := by
  rw [Quadrature.deAbscissa_eq_left_add_of_nonpos (neg_nonpos.mpr ht)]
  have hdist := Quadrature.deUnitDist_le_two_mul_exp (-t)
  rw [Real.sinh_neg, abs_neg, abs_of_nonneg (Real.sinh_nonneg_iff.mpr ht)] at hdist; nlinarith

/-- **Logarithmic step derivative** for `s(t) = log (deAbscissa 0 1 t)`. -/
theorem hasDerivAt_log_deAbscissa_zero_one (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Quadrature.deAbscissa 0 1 s))
      (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t))) t := by
  have hpos := (Quadrature.deAbscissa_mem_Ioo zero_lt_one t).1.ne'
  refine ((Real.hasDerivAt_log hpos).comp t
    (Quadrature.hasDerivAt_deAbscissa 0 1 t)).congr_deriv ?_
  rw [deWeight_zero_one_eq_sigmoid, deAbscissa_zero_one_eq_sigmoid]
  field_simp [(Real.sigmoid_pos _).ne']

private lemma sinh_le_self_of_nonpos {t : ℝ} (ht : t ≤ 0) : Real.sinh t ≤ t := by
  have hmono : Monotone (fun u : ℝ ↦ Real.sinh u - u) := by
    refine monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun u ↦ ?_
    have hd : HasDerivAt (fun x : ℝ ↦ Real.sinh x - x) (Real.cosh u - 1) u :=
      (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    rw [hd.deriv]; linarith [Real.one_le_cosh u]
  have h := hmono ht; simp only [Real.sinh_zero, sub_zero] at h; linarith

/-- **Exponential log-step lower bound** for $t \le 0$. -/
theorem log_deAbscissa_zero_one_deriv_ge_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    (Real.pi / 2) * Real.exp (-t) ≤
      Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t)) := by
  have hexp_le : Real.exp (Real.pi * Real.sinh t) ≤ Real.exp (2 * t) :=
    Real.exp_le_exp.mpr (by nlinarith [sinh_le_self_of_nonpos ht, Real.two_le_pi])
  have hexp_2t : Real.exp (2 * t) = Real.exp t / Real.exp (-t) := by
    rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg, ← Real.exp_add]; congr 1; ring
  rw [show 1 - Real.sigmoid (Real.pi * Real.sinh t) = (1 + Real.exp (Real.pi * Real.sinh t))⁻¹ by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg], Real.cosh_eq]
  have hden_pos : 0 < 1 + Real.exp (Real.pi * Real.sinh t) := by positivity
  have h_core : (1 / 2 : ℝ) * Real.exp (-t) ≤
      ((Real.exp t + Real.exp (-t)) / 2) * (1 + Real.exp (Real.pi * Real.sinh t))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hden_pos]
    have hmul := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos (-t)).le
    rw [hexp_2t, mul_div_cancel₀ _ (Real.exp_pos (-t)).ne'] at hmul; linarith
  calc (Real.pi / 2) * Real.exp (-t) = Real.pi * ((1 / 2) * Real.exp (-t)) := by ring
    _ ≤ Real.pi * (((Real.exp t + Real.exp (-t)) / 2) *
          (1 + Real.exp (Real.pi * Real.sinh t))⁻¹) :=
        mul_le_mul_of_nonneg_left h_core Real.pi_pos.le
    _ = _ := by ring

/-- **Tapered inverse node density in logarithmic coordinates** for $t \le 0$. -/
theorem inv_log_deAbscissa_zero_one_deriv_le_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    0 < (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t)))⁻¹ ∧
      (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t)))⁻¹ ≤
        (2 / Real.pi) * Real.exp t := by
  have hlow := log_deAbscissa_zero_one_deriv_ge_of_nonpos ht
  have hlow_pos : 0 < (Real.pi / 2) * Real.exp (-t) := mul_pos (by positivity) (Real.exp_pos _)
  refine ⟨inv_pos.mpr (hlow_pos.trans_le hlow), (inv_anti₀ hlow_pos hlow).trans_eq ?_⟩
  rw [mul_inv, inv_div, ← Real.exp_neg, neg_neg]

/-- The inverse log-coordinate node density $(\mathrm{d}s / \mathrm{d}t)^{-1}$ tapers to $0$ as
$t \to -\infty$. -/
theorem tendsto_inv_log_deAbscissa_zero_one_deriv_atBot :
    Tendsto (fun t : ℝ ↦ (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t)))⁻¹)
      Filter.atBot (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ (0 : ℝ))
    (h := fun t ↦ (2 / Real.pi) * Real.exp t) tendsto_const_nhds
    (by simpa using Real.tendsto_exp_atBot.const_mul (2 / Real.pi))
    (eventually_le_atBot (0 : ℝ) |>.mono fun _ ht ↦
      (inv_log_deAbscissa_zero_one_deriv_le_of_nonpos ht).1.le)
    (eventually_le_atBot (0 : ℝ) |>.mono fun _ ht ↦
      (inv_log_deAbscissa_zero_one_deriv_le_of_nonpos ht).2)

/-- The logarithmic step derivative $\mathrm{d}s / \mathrm{d}t$ of `tanh-sinh` abscissae on
$[0, 1]$ is strictly decreasing on $(-\infty, 0]$, so the logarithmic node density
$(\mathrm{d}s / \mathrm{d}t)^{-1}$ strictly decreases toward $0$ as $t \to -\infty$. -/
theorem strictAntiOn_deriv_log_deAbscissa_zero_one :
    StrictAntiOn
      (fun t : ℝ ↦ Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t)))
      (Set.Iic 0) := by
  let f : ℝ → ℝ := fun t ↦ Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t))
  let f' : ℝ → ℝ := fun t ↦
    (1 - Real.sigmoid (Real.pi * Real.sinh t)) *
      (Real.pi * Real.sinh t - (Real.pi * Real.cosh t) ^ 2 * Real.sigmoid (Real.pi * Real.sinh t))
  have hder : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.pi * Real.cosh x) (Real.pi * Real.sinh t) t :=
      (Real.hasDerivAt_cosh t).const_mul Real.pi
    have hu : HasDerivAt (fun x : ℝ ↦ Real.pi * Real.sinh x) (Real.pi * Real.cosh t) t :=
      (Real.hasDerivAt_sinh t).const_mul Real.pi
    have hsig : HasDerivAt (fun x : ℝ ↦ 1 - Real.sigmoid (Real.pi * Real.sinh x))
        (-(Real.sigmoid (Real.pi * Real.sinh t) *
          (1 - Real.sigmoid (Real.pi * Real.sinh t)) * (Real.pi * Real.cosh t))) t := by
      simpa only [Function.comp_apply] using
        ((Real.hasDerivAt_sigmoid (Real.pi * Real.sinh t)).comp t hu).const_sub (1 : ℝ)
    exact (h1.mul hsig).congr_deriv (by dsimp [f']; ring)
  have hcont : ContinuousOn f (Set.Iic 0) :=
    (Differentiable.continuous fun t ↦ (hder t).differentiableAt).continuousOn
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic 0) hcont
    (fun t _ ↦ (hder t).hasDerivWithinAt) fun t ht ↦ ?_
  have ht0 : t ≤ 0 := interior_subset ht
  have h1_pos : 0 < 1 - Real.sigmoid (Real.pi * Real.sinh t) :=
    sub_pos.mpr (Real.sigmoid_lt_one _)
  have hsinh_le : Real.pi * Real.sinh t ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le (Real.sinh_nonpos_iff.mpr ht0)
  have hterm_pos : 0 < (Real.pi * Real.cosh t) ^ 2 * Real.sigmoid (Real.pi * Real.sinh t) :=
    mul_pos (sq_pos_of_pos (mul_pos Real.pi_pos (Real.cosh_pos t))) (Real.sigmoid_pos _)
  exact mul_neg_of_pos_of_neg h1_pos (by linarith)

/-- Asymptotic tapering of the logarithmic step derivative: $\mathrm{d}s / \mathrm{d}t \sim -s(t)$
as $t \to -\infty$, where $s(t) = \log x_{0, 1}(t)$. -/
theorem tendsto_deriv_log_deAbscissa_div_neg_log :
    Tendsto
      (fun t : ℝ ↦
        (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t))) /
          (-Real.log (Quadrature.deAbscissa 0 1 t)))
      Filter.atBot (𝓝 1) := by
  have hsinh_bot : Tendsto Real.sinh Filter.atBot Filter.atBot :=
    (tendsto_neg_atTop_atBot.comp
      (Real.sinhOrderIso.tendsto_atTop.comp tendsto_neg_atBot_atTop)).congr
      fun t ↦ by change -Real.sinh (-t) = Real.sinh t; simp
  have hu_top : Tendsto (fun t : ℝ ↦ -Real.pi * Real.sinh t) Filter.atBot Filter.atTop := by
    simpa [neg_mul] using (tendsto_neg_atBot_atTop.comp hsinh_bot).const_mul_atTop Real.pi_pos
  have hexp_u : Tendsto (fun t : ℝ ↦ Real.exp (-(-Real.pi * Real.sinh t)))
      Filter.atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hu_top)
  have hfac2 : Tendsto (fun t : ℝ ↦ (1 + Real.exp (-(-Real.pi * Real.sinh t)))⁻¹)
      Filter.atBot (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_u).inv₀
      (by norm_num : (1 : ℝ) + 0 ≠ 0)
  have hlog_zero : Tendsto (fun t : ℝ ↦ Real.log (1 + Real.exp (-(-Real.pi * Real.sinh t))))
      Filter.atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-(-Real.pi * Real.sinh t)))
        Filter.atBot (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp_u
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  have hlog_div : Tendsto
      (fun t : ℝ ↦
        Real.log (1 + Real.exp (-(-Real.pi * Real.sinh t))) / (-Real.pi * Real.sinh t))
      Filter.atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog_zero.mul (tendsto_inv_atTop_zero.comp hu_top)
  have hexp_2t : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) Filter.atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot zero_lt_two)
  have hcosh_div : Tendsto (fun t : ℝ ↦ Real.cosh t / (-Real.sinh t)) Filter.atBot (𝓝 1) := by
    have hlim : Tendsto (fun t : ℝ ↦ (1 + Real.exp (2 * t)) / (1 - Real.exp (2 * t)))
        Filter.atBot (𝓝 1) := by
      have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).add hexp_2t).div
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_2t) (by norm_num : (1 : ℝ) - 0 ≠ 0)
      simpa only [Pi.div_def, add_zero, sub_zero, div_one] using hdiv
    refine hlim.congr' (eventually_le_atBot (-1 : ℝ) |>.mono fun t _ ↦ ?_)
    have hexp_t : Real.exp t = Real.exp (2 * t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only
    rw [Real.cosh_eq, Real.sinh_eq, hexp_t,
      show (Real.exp (2 * t) * Real.exp (-t) + Real.exp (-t)) / 2 =
        ((1 + Real.exp (2 * t)) / 2) * Real.exp (-t) by ring,
      show -((Real.exp (2 * t) * Real.exp (-t) - Real.exp (-t)) / 2) =
        ((1 - Real.exp (2 * t)) / 2) * Real.exp (-t) by ring,
      mul_div_mul_right _ _ (Real.exp_ne_zero (-t)),
      div_div_div_cancel_right₀ two_ne_zero]
  have hprod : Tendsto
      (fun t : ℝ ↦
        (Real.cosh t / (-Real.sinh t) * (1 + Real.exp (-(-Real.pi * Real.sinh t)))⁻¹) /
          (1 + Real.log (1 + Real.exp (-(-Real.pi * Real.sinh t))) / (-Real.pi * Real.sinh t)))
      Filter.atBot (𝓝 1) := by
    have hdiv := (hcosh_div.mul hfac2).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hlog_div) (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa only [Pi.div_def, mul_one, add_zero, div_one] using hdiv
  refine hprod.congr' (eventually_le_atBot (-1 : ℝ) |>.mono fun t ht ↦ ?_)
  let u : ℝ := -Real.pi * Real.sinh t
  have hsinh_neg : Real.sinh t < 0 := Real.sinh_neg_iff.mpr (by linarith)
  have hu_pos : 0 < u := mul_pos_of_neg_of_neg (neg_neg_of_pos Real.pi_pos) hsinh_neg
  have habs_arg : |Real.pi / 2 * Real.sinh t| = -(Real.pi / 2 * Real.sinh t) :=
    abs_of_neg (mul_neg_of_pos_of_neg (half_pos Real.pi_pos) hsinh_neg)
  have habsc : Quadrature.deAbscissa 0 1 t = (1 + Real.exp u)⁻¹ := by
    rw [Quadrature.deAbscissa_eq_left_add_of_nonpos (by linarith), Quadrature.deUnitDist_def,
      habs_arg, show 2 * -(Real.pi / 2 * Real.sinh t) = u by dsimp [u]; ring]
    ring
  have hlog_absc : -Real.log (Quadrature.deAbscissa 0 1 t) = u + Real.log (1 + Real.exp (-u)) := by
    rw [habsc, Real.log_inv, neg_neg,
      show 1 + Real.exp u = Real.exp u * (1 + Real.exp (-u)) by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm],
      Real.log_mul (Real.exp_ne_zero u) (by positivity), Real.log_exp]
  have hsig : 1 - Real.sigmoid (Real.pi * Real.sinh t) = (1 + Real.exp (-u))⁻¹ := by
    rw [show Real.pi * Real.sinh t = -u by dsimp [u]; ring, Real.sigmoid_def, neg_neg]
    have h1 : (0 : ℝ) < 1 + Real.exp u := by positivity
    have h2 : (0 : ℝ) < 1 + Real.exp (-u) := by positivity
    have hexp_inv : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp
    nlinarith [hexp_inv]
  have hlog_nn : 0 ≤ Real.log (1 + Real.exp (-u)) :=
    Real.log_nonneg (by linarith [Real.exp_pos (-u)])
  have hden1 : (0 : ℝ) < 1 + Real.exp (-u) := by positivity
  have hden2 : (0 : ℝ) < u + Real.log (1 + Real.exp (-u)) := by linarith
  have hden3 : (0 : ℝ) < 1 + Real.log (1 + Real.exp (-u)) / u := by positivity
  change (Real.cosh t / (-Real.sinh t) * (1 + Real.exp (-u))⁻¹) /
      (1 + Real.log (1 + Real.exp (-u)) / u) =
    (Real.pi * Real.cosh t * (1 - Real.sigmoid (Real.pi * Real.sinh t))) /
      (-Real.log (Quadrature.deAbscissa 0 1 t))
  rw [hlog_absc, hsig]
  field_simp [hsinh_neg.ne, (neg_pos.mpr hsinh_neg).ne', hden1.ne', hu_pos.ne', hden2.ne',
    hden3.ne']
  dsimp [u]; ring

/-- The logarithmic coordinate $s(t) = \log x_{0, 1}(t)$ tends to $-\infty$ as $t \to -\infty$. -/
theorem tendsto_log_deAbscissa_zero_one_atBot :
    Tendsto (fun t : ℝ ↦ Real.log (Quadrature.deAbscissa 0 1 t)) Filter.atBot Filter.atBot := by
  have hsig : Tendsto (fun t : ℝ ↦ Quadrature.deAbscissa 0 1 t) Filter.atBot (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun t ↦ (Quadrature.deAbscissa_mem_Ioo zero_lt_one t).1⟩
    have h_arg : Tendsto (fun t : ℝ ↦ Real.pi * Real.sinh t) Filter.atBot Filter.atBot :=
      (tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop Real.pi_pos
        (Real.sinhOrderIso.tendsto_atTop.comp tendsto_neg_atBot_atTop))).congr
          fun t ↦ by change -(Real.pi * Real.sinh (-t)) = Real.pi * Real.sinh t; simp
    exact (Real.tendsto_sigmoid_atBot.comp h_arg).congr
      fun t ↦ (deAbscissa_zero_one_eq_sigmoid t).symm
  exact Real.tendsto_log_nhdsGT_zero.comp hsig

/-- Exact power-function integral $\int_0^1 x^\alpha\,\mathrm{d}x = 1 / (\alpha + 1)$ for
$\alpha > -1$. -/
theorem intervalIntegral_rpow_zero_one {α : ℝ} (hα : -1 < α) :
    ∫ x in (0 : ℝ)..1, x ^ α = 1 / (α + 1) := by
  rw [integral_rpow (Or.inl hα), Real.one_rpow,
    Real.zero_rpow (by linarith : α + 1 ≠ 0), sub_zero]

/-- **Improper `tanh-sinh` pullback identity across all endpoint singularities** $x^\alpha$
($\alpha > -1$). -/
theorem integral_dePullback_rpow_zero_one {α : ℝ} (hα : -1 < α) :
    Integrable (fun t : ℝ ↦ (Quadrature.deAbscissa 0 1 t) ^ α * Quadrature.deWeight 0 1 t) ∧
      (∫ t : ℝ, (Quadrature.deAbscissa 0 1 t) ^ α * Quadrature.deWeight 0 1 t) = 1 / (α + 1) := by
  have hint_Ioo : IntegrableOn (fun x : ℝ ↦ x ^ α) (Set.Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' hα)
  refine ⟨(Quadrature.integrable_dePullback_iff zero_lt_one _).mpr hint_Ioo, ?_⟩
  rw [Quadrature.integral_dePullback_eq_intervalIntegral zero_lt_one (fun x : ℝ ↦ x ^ α),
    intervalIntegral_rpow_zero_one hα]

/-- **Double-exponential truncation tail bound** for `tanh-sinh` quadrature on $x^\alpha$. -/
theorem abs_deQuadInf_sub_deQuadTrunc_rpow_le {α h : ℝ} (hα : -1 < α) (hh : 0 < h) (N : ℕ) :
    |Quadrature.deQuadInf (fun x : ℝ ↦ x ^ α) 0 1 h -
        Quadrature.deQuadTrunc (fun x : ℝ ↦ x ^ α) 0 1 h N| ≤
      (2 * Real.exp h / min (α + 1) 1) *
        Real.exp (-Real.pi * min (α + 1) 1 * Real.sinh ((N : ℝ) * h)) := by
  have hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      |x ^ α| ≤ 1 * (x - 0) ^ ((α + 1) - 1) * (1 - x) ^ ((1 : ℝ) - 1) := fun x hx ↦ by
    rw [sub_zero, sub_self, Real.rpow_zero, mul_one, one_mul, add_sub_cancel_right,
      abs_of_nonneg (Real.rpow_nonneg hx.1.le α)]
  simpa using Quadrature.abs_deQuadInf_sub_deQuadTrunc_le_of_algSingularity zero_lt_one
    (by linarith : 0 < α + 1) zero_lt_one zero_le_one hh hf N

/-- **Universal double-exponential tail bound** across $\{x^\alpha : \alpha \in [0, 1]\}$. -/
theorem abs_deQuadInf_sub_deQuadTrunc_rpow_uniform_Icc {α h : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hh : 0 < h) (N : ℕ) :
    |Quadrature.deQuadInf (fun x : ℝ ↦ x ^ α) 0 1 h -
        Quadrature.deQuadTrunc (fun x : ℝ ↦ x ^ α) 0 1 h N| ≤
      2 * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := by
  have hbound := abs_deQuadInf_sub_deQuadTrunc_rpow_le (by linarith [hα.1] : -1 < α) hh N
  rwa [min_eq_right (by linarith [hα.1]), div_one, mul_one] at hbound

/-- Convergence of `deQuadTrunc (fun x ↦ x ^ α) 0 1 h N` to `deQuadInf` for $\alpha > -1$. -/
theorem tendsto_deQuadTrunc_rpow {α h : ℝ} (hα : -1 < α) (hh : 0 < h) :
    Tendsto (fun N : ℕ ↦ Quadrature.deQuadTrunc (fun x : ℝ ↦ x ^ α) 0 1 h N)
      Filter.atTop (𝓝 (Quadrature.deQuadInf (fun x : ℝ ↦ x ^ α) 0 1 h)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hmin : 0 < min (α + 1) 1 := lt_min (by linarith) zero_lt_one
  have hs : Tendsto (fun N : ℕ ↦ -(Real.pi * min (α + 1) 1 * Real.sinh ((N : ℝ) * h)))
      Filter.atTop Filter.atBot :=
    tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop (mul_pos Real.pi_pos hmin)
      (Real.sinhOrderIso.tendsto_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (Real.tendsto_exp_atBot.comp hs).const_mul (2 * Real.exp h / min (α + 1) 1))
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact (abs_deQuadInf_sub_deQuadTrunc_rpow_le hα hh N).trans_eq (by congr 2; ring)

/-- Concrete singularity witnesses at $\alpha = -1 / 2$ and $\alpha = 1 / 2$. -/
theorem deQuad_rpow_witnesses {h : ℝ} (hh : 0 < h) (N : ℕ) :
    (∫ t : ℝ, (Quadrature.deAbscissa 0 1 t) ^ (-1 / 2 : ℝ) * Quadrature.deWeight 0 1 t) = 2 ∧
      (∫ t : ℝ, (Quadrature.deAbscissa 0 1 t) ^ (1 / 2 : ℝ) * Quadrature.deWeight 0 1 t) =
        2 / 3 ∧
      |Quadrature.deQuadInf (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) 0 1 h -
          Quadrature.deQuadTrunc (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ)) 0 1 h N| ≤
        4 * Real.exp h * Real.exp (-(Real.pi / 2) * Real.sinh ((N : ℝ) * h)) ∧
      |Quadrature.deQuadInf (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 1 h -
          Quadrature.deQuadTrunc (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) 0 1 h N| ≤
        2 * Real.exp h * Real.exp (-Real.pi * Real.sinh ((N : ℝ) * h)) := by
  have hint_neg := (integral_dePullback_rpow_zero_one (by norm_num : (-1 : ℝ) < -1 / 2)).2
  have hint_pos := (integral_dePullback_rpow_zero_one (by norm_num : (-1 : ℝ) < 1 / 2)).2
  have htail_neg := abs_deQuadInf_sub_deQuadTrunc_rpow_le (by norm_num : (-1 : ℝ) < -1 / 2) hh N
  have htail_pos :=
    abs_deQuadInf_sub_deQuadTrunc_rpow_uniform_Icc (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) hh N
  refine ⟨by simpa [neg_div] using hint_neg.trans (by norm_num),
    by simpa using hint_pos.trans (by norm_num), ?_, htail_pos⟩
  rw [show min ((-1 / 2 : ℝ) + 1) 1 = 1 / 2 by norm_num] at htail_neg
  refine htail_neg.trans_eq ?_; congr 1; · ring
  · congr 1; ring

end DoubleExponentialBridge

end Papers.arxiv_2303_01967
