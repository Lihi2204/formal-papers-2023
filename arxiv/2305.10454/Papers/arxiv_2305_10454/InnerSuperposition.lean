module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by piecewise function multiplication and composition operators", arXiv:2305.10454,
   https://arxiv.org/abs/2305.10454v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Precomposition
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Inner Superposition Operators and Polynomial Covariance Commutation Relations

This module formalizes under standard Lean axioms the theory of polynomial covariance type
commutation relations $B A = F(A) B$ for inner superposition (weighted precomposition),
translation, dilation, and countable piecewise unit-shift operators on Lebesgue spaces
$L_p(\mathbb{R})$ ($1 \le p \le \infty$).

All operators are modeled as genuine bounded linear endomorphisms
`MeasureTheory.Lp ℝ p (volume : Measure ℝ) →L[ℝ] MeasureTheory.Lp ℝ p (volume : Measure ℝ)`
built from `MeasureTheory.Lp.compOfMapLeSmul` and `ContinuousLinearMap.holderL`.

## Main declarations

* `Papers.arxiv_2305_10454.zero_mul_eq_aeval_mul_zero`,
  `Papers.arxiv_2305_10454.mul_zero_eq_aeval_zero_mul_iff`: degenerate-case characterizations of
  $B A = F(A) B$ when $B = 0$ or $A = 0$.
* `Papers.arxiv_2305_10454.IsInnerSuperpositionAdmissible`,
  `Papers.arxiv_2305_10454.innerSuperpositionLpOp`: bounded linear inner superposition operator
  $(A x)(t) = \alpha x(\upsilon(t))$ on $L_p(\mathbb{R})$ for continuous
  $\upsilon : \mathbb{R} \to \mathbb{R}$ (quasi-measure-preserving at $p = \infty$, dominated
  Lebesgue pushforward for $1 \le p < \infty$).
* `Papers.arxiv_2305_10454.coeFn_innerSuperpositionLpOp_pow`: $m$-fold power formula
  $(A^m x)(t) = \alpha^m x(\upsilon^{\circ m}(t))$ almost everywhere.
* `Papers.arxiv_2305_10454.prop_innerSuperposition_monomial_comm_iff` and
  `Papers.arxiv_2305_10454.prop_innerSuperposition_monomial_comm_iff_of_op`: characterization of
  $B A x = F(A) B x$ for monomials $F(z) = \delta z^m$ and inner superposition operators $A, B$ on
  $L_p(\mathbb{R})$ ($1 \le p \le \infty$).
* `Papers.arxiv_2305_10454.waveletShiftLpOp`, `Papers.arxiv_2305_10454.dilationLpOp`,
  `Papers.arxiv_2305_10454.waveletDilateLpOp`: unit translation $(A x)(t) = x(t - 1)$, general
  dilation $(B x)(t) = \beta x(\gamma t)$, and normalized wavelet dilation
  $(B x)(t) = \sqrt{\gamma}\, x(\gamma t)$ on $L_p(\mathbb{R})$.
* `Papers.arxiv_2305_10454.waveletDilate_mul_waveletShift_eq_iff`,
  `Papers.arxiv_2305_10454.waveletDilate_one_div_mul_waveletShift`,
  `Papers.arxiv_2305_10454.waveletDilate_half_mul_waveletShift_two`: wavelet covariance
  identities $B A = A^m B$ for $\gamma = 1 / m$ on $L_p(\mathbb{R})$ and $B A = A^2 B$ for
  $\gamma = 1 / 2$ on $L_2(\mathbb{R})$, together with non-triviality and non-commutativity
  ($A B \ne B A$) witnesses.
* `Papers.arxiv_2305_10454.piecewiseWeight`, `Papers.arxiv_2305_10454.piecewiseShiftLpOp`:
  countable piecewise unit-shift operator
  $(A x)(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t) x(t - 1)$ on $L_p(\mathbb{R})$.
* `Papers.arxiv_2305_10454.prop_piecewiseShift_monomial_comm_iff_general`: exact general
  characterization of $B A x = F(A) B x$ with shifted weight product
  $\prod_{k = 0}^{m - 1} w(t - k)$.
* `Papers.arxiv_2305_10454.prop_piecewiseShift_monomial_comm_iff_of_periodic`: characterization
  recovering the unshifted power sum $\sum_{i \in \mathbb{Z}} \alpha_i^m I_{G_i}(t)$ when each
  piece $G_i$ is $1$-periodic up to Lebesgue measure zero, instantiated on the non-trivial
  $1$-periodic partition `Papers.arxiv_2305_10454.periodicHalfUnitPartition`.
* `Papers.arxiv_2305_10454.counterexample_prop_piecewiseShift_without_periodicity`: explicit
  $L_2(\mathbb{R})$ counterexample showing that without $1$-periodicity of $G_i$, the unshifted
  condition can hold everywhere while $B A x \ne F(A) B x$ in $L_2(\mathbb{R})$.

## Source correspondence

Corresponds to Section 4 of `arXiv:2305.10454v1`:
* Introductory remarks on $B = 0$ and $A = 0$ (`main.tex` lines 565–568):
  `zero_mul_eq_aeval_mul_zero`, `mul_zero_eq_aeval_zero_mul_iff`.
* Proposition 4.1 (equation (8), `main.tex` lines 571–630):
  `piecewiseShiftLpOp`, `prop_piecewiseShift_monomial_comm_iff_general`,
  `prop_piecewiseShift_monomial_comm_iff_of_periodic`,
  `counterexample_prop_piecewiseShift_without_periodicity`.
* Proposition 4.2 (`main.tex` lines 631–668):
  `innerSuperpositionLpOp`, `coeFn_innerSuperpositionLpOp_pow`,
  `prop_innerSuperposition_monomial_comm_iff`, `prop_innerSuperposition_monomial_comm_ae_iff`.
* Example 4.3 (`main.tex` lines 670–690):
  `waveletShiftLpOp`, `waveletDilateLpOp`, `waveletDilate_mul_waveletShift_eq_iff`,
  `waveletDilate_one_div_mul_waveletShift`, `waveletDilate_half_mul_waveletShift_two`,
  `waveletShiftLpOp_mul_waveletDilateLpOp_ne_comm`.

## Formalization Notes

* **Proposition 4.1 (equation (8), `main.tex` lines 571–616)**: For
  $(A x)(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t) x(t - 1)$, evaluating $(A x)(t - 1)$ in
  $(A^2 x)(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t) (A x)(t - 1)$ yields the shifted
  indicator $I_{G_j}(t - 1)$ rather than $I_{G_j}(t)$ (`main.tex` line 592). Without an additional
  $1$-periodicity hypothesis on the measurable sets $G_i$, equation (8) is not equivalent to
  $B A x = F(A) B x$: on $L_2(\mathbb{R})$ with $G_0 = [0, \infty)$, $G_i = \emptyset$ ($i \ne 0$),
  $\alpha_0 = 1$, $\alpha_i = 0$ ($i \ne 0$), $\beta = 1$, $\gamma = 1 / 2$, $\delta = 1$, $m = 2$,
  and $x = I_{[-1, 0]} \in L_2(\mathbb{R})$, equation (8) holds identically on $\mathbb{R}$, yet
  $(B A x)(t) = 1$ while $(A^2 B x)(t) = 0$ for almost every $t \in [0, 1)$
  (`counterexample_prop_piecewiseShift_without_periodicity`). Both the exact general
  characterization involving $\prod_{k = 0}^{m - 1} w(t - k)$
  (`prop_piecewiseShift_monomial_comm_iff_general`) and the exact $1$-periodic partition
  characterization (`prop_piecewiseShift_monomial_comm_iff_of_periodic`) are formalized here.
-/

public section

noncomputable section

open MeasureTheory Polynomial Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2305_10454

/-! ### Degenerate-case covariance characterizations ($B = 0$ and $A = 0$) -/

section DegenerateCases

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- When $B = 0$, the polynomial covariance relation $B A = F(A) B$ holds for every bounded linear
operator $A$ and every polynomial $F \in \mathbb{R}[X]$. -/
theorem zero_mul_eq_aeval_mul_zero (A : E →L[ℝ] E) (F : ℝ[X]) :
    (0 : E →L[ℝ] E) * A = Polynomial.aeval A F * (0 : E →L[ℝ] E) := by
  simp

private lemma aeval_zero_eq_smul_one (F : ℝ[X]) :
    Polynomial.aeval (0 : E →L[ℝ] E) F = F.eval 0 • (1 : E →L[ℝ] E) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
    Algebra.algebraMap_eq_smul_one]

private theorem aeval_monomial_eq_smul_pow (A : E →L[ℝ] E) (m : ℕ) (δ : ℝ) :
    Polynomial.aeval A (Polynomial.monomial m δ) = δ • A ^ m := by
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def]

/-- When $A = 0$, the polynomial covariance relation $B A = F(A) B$ holds if and only if $B = 0$
or $F(0) = 0$. -/
theorem mul_zero_eq_aeval_zero_mul_iff (B : E →L[ℝ] E) (F : ℝ[X]) :
    B * (0 : E →L[ℝ] E) = Polynomial.aeval (0 : E →L[ℝ] E) F * B ↔ B = 0 ∨ F.eval 0 = 0 := by
  rw [mul_zero, aeval_zero_eq_smul_one, smul_mul_assoc, one_mul, eq_comm, smul_eq_zero, or_comm]

end DegenerateCases

/-! ### Inner superposition operators on $L_p(\mathbb{R})$ -/

section InnerSuperposition

private theorem quasiMeasurePreserving_iterate {υ : ℝ → ℝ}
    (h : QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ)) :
    ∀ m : ℕ, QuasiMeasurePreserving (υ^[m]) (volume : Measure ℝ) (volume : Measure ℝ)
  | 0 => QuasiMeasurePreserving.id (volume : Measure ℝ)
  | m + 1 => by
      rw [Function.iterate_succ]
      exact (quasiMeasurePreserving_iterate h m).comp h

/-- Exact measure-theoretic admissibility condition for an inner superposition operator
$(A x)(t) = \alpha x(\upsilon(t))$ to define a bounded linear operator on $L_p(\mathbb{R})$
($1 \le p \le \infty$):
* for $p = \infty$, $\upsilon$ is quasi-measure-preserving;
* for $1 \le p < \infty$, $\upsilon$ pushes Lebesgue measure forward to at most
  $C \cdot \mathrm{volume}$ for some $C \in \mathbb{R}_{\ge 0}$ (which also implies
  quasi-measure-preservation). -/
@[expose]
def IsInnerSuperpositionAdmissible (p : ℝ≥0∞) (υ : ℝ → ℝ) : Prop :=
  QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ) ∧
    (p ≠ ∞ → ∃ C : ℝ≥0, Measure.map υ (volume : Measure ℝ) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ))

/-- Construct `IsInnerSuperpositionAdmissible p υ` from a Lebesgue pushforward domination bound
(valid for all $1 \le p \le \infty$). -/
theorem IsInnerSuperpositionAdmissible.of_map_le_smul {p : ℝ≥0∞} {υ : ℝ → ℝ}
    (hυ : Measurable υ) {C : ℝ≥0}
    (hmap : Measure.map υ (volume : Measure ℝ) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ)) :
    IsInnerSuperpositionAdmissible p υ :=
  ⟨QuasiMeasurePreserving.of_map_le_smul hυ hmap, fun _ ↦ ⟨C, hmap⟩⟩

/-- At $p = \infty$, quasi-measure-preservation alone suffices for `IsInnerSuperpositionAdmissible`.
-/
theorem IsInnerSuperpositionAdmissible.of_qmp_top {υ : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ)) :
    IsInnerSuperpositionAdmissible ∞ υ :=
  ⟨hqmp, fun h ↦ False.elim (h rfl)⟩

/-- Every admissible map is quasi-measure-preserving. -/
theorem IsInnerSuperpositionAdmissible.qmp {p : ℝ≥0∞} {υ : ℝ → ℝ}
    (h : IsInnerSuperpositionAdmissible p υ) :
    QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ) :=
  h.1

private def compOfQuasiMeasurePreservingTopₗ {f : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ)) :
    Lp ℝ ∞ (volume : Measure ℝ) →ₗ[ℝ] Lp ℝ ∞ (volume : Measure ℝ) where
  toFun g := ⟨g.1.compQuasiMeasurePreserving f hqmp,
    ((Lp.memLp g).comp_quasiMeasurePreserving_top hqmp).ae_eq
      (AEEqFun.coeFn_compQuasiMeasurePreserving g.1 hqmp).symm⟩
  map_add' g h := by
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hqmp).trans <|
      .trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [hqmp.ae_eq_comp (Lp.coeFn_add g h),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : ℝ →ₘ[volume] ℝ) hqmp,
      AEEqFun.coeFn_compQuasiMeasurePreserving (h : ℝ →ₘ[volume] ℝ) hqmp] with x hx hgx hhx
    exact hx.trans (congr_arg₂ (· + ·) hgx.symm hhx.symm)
  map_smul' c g := by
    refine Lp.ext <| (AEEqFun.coeFn_compQuasiMeasurePreserving _ hqmp).trans <|
      .trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [hqmp.ae_eq_comp (Lp.coeFn_smul c g),
      AEEqFun.coeFn_compQuasiMeasurePreserving (g : ℝ →ₘ[volume] ℝ) hqmp] with x hx hgx
    exact hx.trans (congr_arg (c • ·) hgx.symm)

private theorem norm_compOfQuasiMeasurePreservingTopₗ_le {f : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ))
    (g : Lp ℝ ∞ (volume : Measure ℝ)) :
    ‖compOfQuasiMeasurePreservingTopₗ hqmp g‖ ≤ 1 * ‖g‖ := by
  rw [one_mul, Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  have hcoe :
      ((compOfQuasiMeasurePreservingTopₗ hqmp g : Lp ℝ ∞ (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
        g ∘ f :=
    AEEqFun.coeFn_compQuasiMeasurePreserving g.1 hqmp
  rw [eLpNorm_congr_ae hcoe,
    eLpNorm_exponent_top ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving hqmp),
    eLpNorm_exponent_top (Lp.aestronglyMeasurable g)]
  exact eLpNormEssSup_le_of_ae_eNorm_bound (hqmp.ae ae_le_eLpNormEssSup)

private def compOfQuasiMeasurePreservingTop {f : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ)) :
    Lp ℝ ∞ (volume : Measure ℝ) →L[ℝ] Lp ℝ ∞ (volume : Measure ℝ) :=
  (compOfQuasiMeasurePreservingTopₗ hqmp).mkContinuous 1
    (norm_compOfQuasiMeasurePreservingTopₗ_le hqmp)

private theorem coeFn_compOfQuasiMeasurePreservingTop {f : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ))
    (g : Lp ℝ ∞ (volume : Measure ℝ)) :
    (compOfQuasiMeasurePreservingTop hqmp g : ℝ → ℝ) =ᵐ[volume] g ∘ f :=
  AEEqFun.coeFn_compQuasiMeasurePreserving g.1 hqmp

private theorem norm_compOfQuasiMeasurePreservingTop_le {f : ℝ → ℝ}
    (hqmp : QuasiMeasurePreserving f (volume : Measure ℝ) (volume : Measure ℝ))
    (g : Lp ℝ ∞ (volume : Measure ℝ)) :
    ‖compOfQuasiMeasurePreservingTop hqmp g‖ ≤ ‖g‖ := by
  simpa [compOfQuasiMeasurePreservingTop] using
    norm_compOfQuasiMeasurePreservingTopₗ_le hqmp g

/-- Bounded linear inner superposition operator $(A x)(t) = \alpha x(\upsilon(t))$ on
$L_p(\mathbb{R})$ ($1 \le p \le \infty$) associated with a scalar $\alpha \in \mathbb{R}$ and a
continuous map $\upsilon : \mathbb{R} \to \mathbb{R}$ satisfying the exact admissibility condition
`IsInnerSuperpositionAdmissible p υ`. -/
def innerSuperpositionLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (υ : ℝ → ℝ)
    (hυ : Continuous υ) (hadm : IsInnerSuperpositionAdmissible p υ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  if hp : p = ∞ then
    hp ▸ (α • compOfQuasiMeasurePreservingTop hadm.1)
  else
    α • Lp.compOfMapLeSmul ℝ hυ.measurable ENNReal.coe_ne_top (hadm.2 hp).choose_spec

/-- Almost-everywhere pointwise formula for `innerSuperpositionLpOp`:
$(A x)(t) = \alpha x(\upsilon(t))$ for almost every $t \in \mathbb{R}$. -/
theorem coeFn_innerSuperpositionLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) {υ : ℝ → ℝ}
    (hυ : Continuous υ) (hadm : IsInnerSuperpositionAdmissible p υ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (innerSuperpositionLpOp p α υ hυ hadm x : ℝ → ℝ) =ᵐ[volume] fun t ↦ α * x (υ t) := by
  by_cases hp : p = ∞
  · subst hp
    simp only [innerSuperpositionLpOp, ↓reduceDIte, smul_apply]
    filter_upwards [Lp.coeFn_smul α (compOfQuasiMeasurePreservingTop hadm.1 x),
      coeFn_compOfQuasiMeasurePreservingTop hadm.1 x] with t hsmul hcomp
    rw [hsmul, Pi.smul_apply, hcomp, Function.comp_apply, smul_eq_mul]
  · simp only [innerSuperpositionLpOp, hp, ↓reduceDIte, smul_apply]
    filter_upwards [Lp.coeFn_smul α
        (Lp.compOfMapLeSmul ℝ hυ.measurable ENNReal.coe_ne_top (hadm.2 hp).choose_spec x),
      Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hυ.measurable ENNReal.coe_ne_top
        (hadm.2 hp).choose_spec x] with t hsmul hcomp
    rw [hsmul, Pi.smul_apply, hcomp, Function.comp_apply, smul_eq_mul]

/-- Unfolding identity identifying `innerSuperpositionLpOp` with `α • Lp.compOfMapLeSmul` whenever
a pushforward domination bound `Measure.map υ volume ≤ C • volume` is given. -/
theorem innerSuperpositionLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (υ : ℝ → ℝ)
    (hυ : Continuous υ) {C : ℝ≥0}
    (hmap : Measure.map υ (volume : Measure ℝ) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ)) :
    innerSuperpositionLpOp p α υ hυ (.of_map_le_smul hυ.measurable hmap) =
      α • Lp.compOfMapLeSmul ℝ hυ.measurable ENNReal.coe_ne_top hmap := by
  ext1 x
  refine Lp.ext ((coeFn_innerSuperpositionLpOp p α hυ (.of_map_le_smul hυ.measurable hmap) x).trans
    ?_)
  rw [smul_apply]
  filter_upwards [Lp.coeFn_smul α (Lp.compOfMapLeSmul ℝ hυ.measurable ENNReal.coe_ne_top hmap x),
    Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) hυ.measurable ENNReal.coe_ne_top hmap x] with t hsmul hcomp
  rw [hsmul, Pi.smul_apply, hcomp, Function.comp_apply, smul_eq_mul]

/-- The inner superposition operator vanishes when its scalar weight is zero. -/
@[simp, grind =]
theorem innerSuperpositionLpOp_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] (υ : ℝ → ℝ)
    (hυ : Continuous υ) (hadm : IsInnerSuperpositionAdmissible p υ) :
    innerSuperpositionLpOp p 0 υ hυ hadm = 0 := by
  ext1 x
  refine Lp.ext ?_
  filter_upwards [coeFn_innerSuperpositionLpOp p 0 hυ hadm x,
    Lp.coeFn_zero ℝ p (volume : Measure ℝ)] with t ht _
  simp [ht]

/-- `innerSuperpositionLpOp` depends only on the exponent $p$, scalar weight $\alpha$, and symbol
$\upsilon$, and is independent of the admissibility proof. -/
theorem innerSuperpositionLpOp_congr (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) (υ : ℝ → ℝ)
    (hυ₁ hυ₂ : Continuous υ) (hadm₁ hadm₂ : IsInnerSuperpositionAdmissible p υ) :
    innerSuperpositionLpOp p α υ hυ₁ hadm₁ = innerSuperpositionLpOp p α υ hυ₂ hadm₂ := by
  ext1 x
  exact Lp.ext ((coeFn_innerSuperpositionLpOp p α hυ₁ hadm₁ x).trans
    (coeFn_innerSuperpositionLpOp p α hυ₂ hadm₂ x).symm)

/-- Operator-norm bound for `innerSuperpositionLpOp` in terms of $|\alpha|$ and $C^{1/p}$ when
$\upsilon_* \mathrm{volume} \le C \cdot \mathrm{volume}$. -/
theorem norm_innerSuperpositionLpOp_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) {υ : ℝ → ℝ}
    (hυ : Continuous υ) {C : ℝ≥0}
    (hmap : Measure.map υ (volume : Measure ℝ) ≤ (C : ℝ≥0∞) • (volume : Measure ℝ))
    (x : Lp ℝ p (volume : Measure ℝ)) :
    ‖innerSuperpositionLpOp p α υ hυ (.of_map_le_smul hυ.measurable hmap) x‖ ≤
      |α| * ((C : ℝ≥0∞) ^ (1 / p).toReal).toReal * ‖x‖ := by
  rw [innerSuperpositionLpOp_def p α υ hυ hmap, smul_apply, norm_smul,
    Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Lp.norm_compOfMapLeSmul_le hυ.measurable ENNReal.coe_ne_top hmap x) (abs_nonneg α)

/-- Operator-norm bound for `innerSuperpositionLpOp` on $L_\infty(\mathbb{R})$ under
quasi-measure-preservation alone: $\|A x\|_\infty \le |\alpha| \|x\|_\infty$. -/
theorem norm_innerSuperpositionLpOp_top_apply_le (α : ℝ) {υ : ℝ → ℝ} (hυ : Continuous υ)
    (hqmp : QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ))
    (x : Lp ℝ ∞ (volume : Measure ℝ)) :
    ‖innerSuperpositionLpOp ∞ α υ hυ (.of_qmp_top hqmp) x‖ ≤ |α| * ‖x‖ := by
  simp only [innerSuperpositionLpOp, ↓reduceDIte, smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_compOfQuasiMeasurePreservingTop_le hqmp x) (abs_nonneg α)

/-- Almost-everywhere formula for the $m$-th power of an inner superposition operator:
$(A^m x)(t) = \alpha^m x(\upsilon^{\circ m}(t))$ for all $m \in \mathbb{N}$. -/
theorem coeFn_innerSuperpositionLpOp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℝ) {υ : ℝ → ℝ}
    (hυ : Continuous υ) (hadm : IsInnerSuperpositionAdmissible p υ)
    (m : ℕ) (x : Lp ℝ p (volume : Measure ℝ)) :
    ((innerSuperpositionLpOp p α υ hυ hadm ^ m) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ α ^ m * x (υ^[m] t) := by
  have hqmp : QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ) := hadm.qmp
  induction m with
  | zero =>
      rw [pow_zero, one_apply_eq_self]
      filter_upwards with t
      simp
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [coeFn_innerSuperpositionLpOp p α hυ hadm
          ((innerSuperpositionLpOp p α υ hυ hadm ^ m) x),
        hqmp.ae_eq_comp ih] with t hA hpow
      simp only [Function.comp_apply] at hpow
      rw [hA, hpow, pow_succ', Function.iterate_succ_apply]
      ring

/-- Almost-everywhere formula for the product $B A x$ of two inner superposition operators:
$(B A x)(t) = \alpha \beta x(\upsilon(\sigma(t)))$. -/
theorem coeFn_innerSuperpositionLpOp_mul_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β : ℝ)
    {υ σ : ℝ → ℝ} (hυ : Continuous υ) (hσ : Continuous σ)
    (hadm_υ : IsInnerSuperpositionAdmissible p υ) (hadm_σ : IsInnerSuperpositionAdmissible p σ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    ((innerSuperpositionLpOp p β σ hσ hadm_σ * innerSuperpositionLpOp p α υ hυ hadm_υ) x : ℝ → ℝ)
      =ᵐ[volume] fun t ↦ α * β * x (υ (σ t)) := by
  have hqmp_σ : QuasiMeasurePreserving σ (volume : Measure ℝ) (volume : Measure ℝ) := hadm_σ.qmp
  rw [mul_apply_eq_comp]
  filter_upwards [coeFn_innerSuperpositionLpOp p β hσ hadm_σ
      (innerSuperpositionLpOp p α υ hυ hadm_υ x),
    hqmp_σ.ae_eq_comp (coeFn_innerSuperpositionLpOp p α hυ hadm_υ x)] with t hB hA
  simp only [Function.comp_apply] at hA
  rw [hB, hA]
  ring

/-- Almost-everywhere formula for $(F(A) B x)(t)$ when $F(z) = \delta z^m$ is a monomial and
$A, B$ are inner superposition operators:
$(F(A) B x)(t) = \delta \alpha^m \beta x(\sigma(\upsilon^{\circ m}(t)))$. -/
theorem coeFn_aeval_monomial_innerSuperpositionLpOp_mul_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α β δ : ℝ) (m : ℕ) {υ σ : ℝ → ℝ} (hυ : Continuous υ) (hσ : Continuous σ)
    (hadm_υ : IsInnerSuperpositionAdmissible p υ) (hadm_σ : IsInnerSuperpositionAdmissible p σ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    ((Polynomial.aeval (innerSuperpositionLpOp p α υ hυ hadm_υ) (Polynomial.monomial m δ) *
        innerSuperpositionLpOp p β σ hσ hadm_σ) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ δ * α ^ m * β * x (σ (υ^[m] t)) := by
  set A := innerSuperpositionLpOp p α υ hυ hadm_υ
  set B := innerSuperpositionLpOp p β σ hσ hadm_σ
  have hqmp_iter : QuasiMeasurePreserving (υ^[m]) (volume : Measure ℝ) (volume : Measure ℝ) :=
    quasiMeasurePreserving_iterate hadm_υ.qmp m
  rw [aeval_monomial_eq_smul_pow, smul_mul_assoc, smul_apply, mul_apply_eq_comp]
  filter_upwards [Lp.coeFn_smul δ ((A ^ m) (B x)),
    coeFn_innerSuperpositionLpOp_pow p α hυ hadm_υ m (B x),
    hqmp_iter.ae_eq_comp (coeFn_innerSuperpositionLpOp p β hσ hadm_σ x)] with t hsmul hpow hB
  simp only [Function.comp_apply] at hB
  rw [hsmul, Pi.smul_apply, smul_eq_mul, hpow, hB]
  ring

/-- Abstract well-defined operator formulation of Proposition 4.2: for any bounded linear
operators $A, B : L_p(\mathbb{R}) \to_L L_p(\mathbb{R})$ ($1 \le p \le \infty$) acting by
$(A x)(t) = \alpha x(\upsilon(t))$ and $(B x)(t) = \beta x(\sigma(t))$ almost everywhere with
quasi-measure-preserving maps $\upsilon, \sigma$, $\alpha, \beta \ne 0$, and $F(z) = \delta z^m$
($m \ge 1$), $B A x = F(A) B x$ holds if and only if
$x(\upsilon(\sigma(t))) = \delta \alpha^{m - 1} x(\sigma(\upsilon^{\circ m}(t)))$ almost
everywhere. -/
theorem prop_innerSuperposition_monomial_comm_iff_of_op (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A B : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ))
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (δ : ℝ) {m : ℕ} (hm : 0 < m)
    {υ σ : ℝ → ℝ}
    (hqmp_υ : QuasiMeasurePreserving υ (volume : Measure ℝ) (volume : Measure ℝ))
    (hqmp_σ : QuasiMeasurePreserving σ (volume : Measure ℝ) (volume : Measure ℝ))
    (hA : ∀ x : Lp ℝ p (volume : Measure ℝ), (A x : ℝ → ℝ) =ᵐ[volume] fun t ↦ α * x (υ t))
    (hB : ∀ x : Lp ℝ p (volume : Measure ℝ), (B x : ℝ → ℝ) =ᵐ[volume] fun t ↦ β * x (σ t))
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (B * A) x = (Polynomial.aeval A (Polynomial.monomial m δ) * B) x ↔
      ∀ᵐ t ∂(volume : Measure ℝ), x (υ (σ t)) = δ * α ^ (m - 1) * x (σ (υ^[m] t)) := by
  have hApow : ∀ k : ℕ, ∀ y : Lp ℝ p (volume : Measure ℝ),
      ((A ^ k) y : ℝ → ℝ) =ᵐ[volume] fun t ↦ α ^ k * y (υ^[k] t) := by
    intro k y
    induction k with
    | zero =>
        rw [pow_zero, one_apply_eq_self]
        filter_upwards with t
        simp
    | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        filter_upwards [hA ((A ^ k) y), hqmp_υ.ae_eq_comp ih] with t hAt hpow
        simp only [Function.comp_apply] at hpow
        rw [hAt, hpow, pow_succ', Function.iterate_succ_apply]
        ring
  have hLHS : ((B * A) x : ℝ → ℝ) =ᵐ[volume] fun t ↦ α * β * x (υ (σ t)) := by
    rw [mul_apply_eq_comp]
    filter_upwards [hB (A x), hqmp_σ.ae_eq_comp (hA x)] with t hBt hAt
    simp only [Function.comp_apply] at hAt
    rw [hBt, hAt]
    ring
  have hRHS : ((Polynomial.aeval A (Polynomial.monomial m δ) * B) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ δ * α ^ m * β * x (σ (υ^[m] t)) := by
    have hqmp_iter := quasiMeasurePreserving_iterate hqmp_υ m
    rw [aeval_monomial_eq_smul_pow, smul_mul_assoc, smul_apply, mul_apply_eq_comp]
    filter_upwards [Lp.coeFn_smul δ ((A ^ m) (B x)), hApow m (B x),
      hqmp_iter.ae_eq_comp (hB x)] with t hsmul hpow hBt
    simp only [Function.comp_apply] at hBt
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hpow, hBt]
    ring
  rw [Lp.ext_iff]
  have hpow : α ^ m = α * α ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [pow_succ']
  have hαβ : α * β ≠ 0 := mul_ne_zero hα hβ
  constructor
  · intro h
    filter_upwards [hLHS.symm.trans (h.trans hRHS)] with t ht
    apply mul_left_cancel₀ hαβ
    calc
      α * β * x (υ (σ t)) = δ * α ^ m * β * x (σ (υ^[m] t)) := ht
      _ = α * β * (δ * α ^ (m - 1) * x (σ (υ^[m] t))) := by rw [hpow]; ring
  · intro h
    refine hLHS.trans (Filter.EventuallyEq.trans ?_ hRHS.symm)
    filter_upwards [h] with t ht
    calc
      α * β * x (υ (σ t)) = α * β * (δ * α ^ (m - 1) * x (σ (υ^[m] t))) := by rw [ht]
      _ = δ * α ^ m * β * x (σ (υ^[m] t)) := by rw [hpow]; ring

/-- For inner superposition operators $(A x)(t) = \alpha x(\upsilon(t))$ and
$(B x)(t) = \beta x(\sigma(t))$ on $L_p(\mathbb{R})$ ($1 \le p \le \infty$) with $\alpha \ne 0$,
$\beta \ne 0$, and a monomial $F(z) = \delta z^m$ with $m \ge 1$, the covariance relation
$B A x = F(A) B x$ holds in $L_p(\mathbb{R})$ if and only if
$x(\upsilon(\sigma(t))) = \delta \alpha^{m - 1} x(\sigma(\upsilon^{\circ m}(t)))$ for almost every
$t \in \mathbb{R}$. -/
theorem prop_innerSuperposition_monomial_comm_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (δ : ℝ) {m : ℕ} (hm : 0 < m)
    {υ σ : ℝ → ℝ} (hυ : Continuous υ) (hσ : Continuous σ)
    (hadm_υ : IsInnerSuperpositionAdmissible p υ) (hadm_σ : IsInnerSuperpositionAdmissible p σ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (innerSuperpositionLpOp p β σ hσ hadm_σ * innerSuperpositionLpOp p α υ hυ hadm_υ) x =
        (Polynomial.aeval (innerSuperpositionLpOp p α υ hυ hadm_υ) (Polynomial.monomial m δ) *
          innerSuperpositionLpOp p β σ hσ hadm_σ) x ↔
      ∀ᵐ t ∂(volume : Measure ℝ), x (υ (σ t)) = δ * α ^ (m - 1) * x (σ (υ^[m] t)) :=
  prop_innerSuperposition_monomial_comm_iff_of_op p
    (innerSuperpositionLpOp p α υ hυ hadm_υ) (innerSuperpositionLpOp p β σ hσ hadm_σ)
    hα hβ δ hm hadm_υ.qmp hadm_σ.qmp
    (coeFn_innerSuperpositionLpOp p α hυ hadm_υ) (coeFn_innerSuperpositionLpOp p β hσ hadm_σ) x

/-- Almost-everywhere pointwise formulation of `prop_innerSuperposition_monomial_comm_iff`:
$(B A x)(t) = (F(A) B x)(t)$ for almost every $t \in \mathbb{R}$ if and only if
$x(\upsilon(\sigma(t))) = \delta \alpha^{m - 1} x(\sigma(\upsilon^{\circ m}(t)))$ for almost every
$t \in \mathbb{R}$. -/
theorem prop_innerSuperposition_monomial_comm_ae_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {α β : ℝ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (δ : ℝ) {m : ℕ} (hm : 0 < m)
    {υ σ : ℝ → ℝ} (hυ : Continuous υ) (hσ : Continuous σ)
    (hadm_υ : IsInnerSuperpositionAdmissible p υ) (hadm_σ : IsInnerSuperpositionAdmissible p σ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (((innerSuperpositionLpOp p β σ hσ hadm_σ * innerSuperpositionLpOp p α υ hυ hadm_υ) x : ℝ → ℝ)
        =ᵐ[volume]
      ((Polynomial.aeval (innerSuperpositionLpOp p α υ hυ hadm_υ) (Polynomial.monomial m δ) *
          innerSuperpositionLpOp p β σ hσ hadm_σ) x : ℝ → ℝ)) ↔
      ∀ᵐ t ∂(volume : Measure ℝ), x (υ (σ t)) = δ * α ^ (m - 1) * x (σ (υ^[m] t)) := by
  rw [← Lp.ext_iff]
  exact prop_innerSuperposition_monomial_comm_iff p hα hβ δ hm hυ hσ hadm_υ hadm_σ x

end InnerSuperposition

/-! ### Translation, dilation, and wavelet covariance operators on $L_p(\mathbb{R})$ -/

section WaveletExample

/-- Pushforward domination bound for unit right-translation $t \mapsto t - 1$ on Lebesgue measure.
-/
theorem map_sub_one_le_volume :
    Measure.map (fun t : ℝ ↦ t - 1) (volume : Measure ℝ) ≤
      ((1 : ℝ≥0) : ℝ≥0∞) • (volume : Measure ℝ) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - 1) (volume : Measure ℝ) (volume : Measure ℝ) := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-1 : ℝ)
  rw [hmp.map_eq, ENNReal.coe_one, one_smul]

/-- Pushforward domination bound for positive scaling $t \mapsto \gamma t$ ($\gamma > 0$) on
Lebesgue measure. -/
theorem map_mul_left_le_smul_volume {γ : ℝ} (hγ : 0 < γ) :
    Measure.map (fun t : ℝ ↦ γ * t) (volume : Measure ℝ) ≤
      (Real.toNNReal γ⁻¹ : ℝ≥0∞) • (volume : Measure ℝ) := by
  have hsmul : (fun t : ℝ ↦ γ * t) = (γ • ·) := rfl
  rw [hsmul, Measure.map_addHaar_smul (volume : Measure ℝ) hγ.ne', Module.finrank_self, pow_one,
    abs_of_pos (inv_pos.mpr hγ), ENNReal.ofReal]

private theorem qmp_sub_const (c : ℝ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ t - c) (volume : Measure ℝ) (volume : Measure ℝ) := by
  have hmp : MeasurePreserving (fun t : ℝ ↦ t - c) (volume : Measure ℝ) (volume : Measure ℝ) := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-c)
  exact hmp.quasiMeasurePreserving

private theorem qmp_mul_left {γ : ℝ} (hγ : 0 < γ) :
    QuasiMeasurePreserving (fun t : ℝ ↦ γ * t) (volume : Measure ℝ) (volume : Measure ℝ) :=
  QuasiMeasurePreserving.of_map_le_smul (continuous_const_mul γ).measurable
    (map_mul_left_le_smul_volume hγ)

private theorem sub_one_iterate (m : ℕ) (t : ℝ) :
    (fun s : ℝ ↦ s - 1)^[m] t = t - (m : ℝ) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply, ih, Nat.cast_add, Nat.cast_one]
      ring

/-- Unit right-translation operator $(A x)(t) = x(t - 1)$ on $L_p(\mathbb{R})$
($1 \le p \le \infty$), realized as a special case of `innerSuperpositionLpOp`. -/
def waveletShiftLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  innerSuperpositionLpOp p 1 (fun t ↦ t - 1) (continuous_sub_right 1)
    (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume)

/-- Unfolding identity expressing `waveletShiftLpOp` via `innerSuperpositionLpOp`. -/
theorem waveletShiftLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    waveletShiftLpOp p =
      innerSuperpositionLpOp p 1 (fun t ↦ t - 1) (continuous_sub_right 1)
        (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume) :=
  by unfold waveletShiftLpOp; rfl

/-- Almost-everywhere pointwise formula for `waveletShiftLpOp`:
$(A x)(t) = x(t - 1)$ for almost every $t \in \mathbb{R}$. -/
theorem coeFn_waveletShiftLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (waveletShiftLpOp p x : ℝ → ℝ) =ᵐ[volume] fun t ↦ x (t - 1) := by
  rw [waveletShiftLpOp_def]
  filter_upwards [coeFn_innerSuperpositionLpOp p 1 (continuous_sub_right 1)
    (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume) x] with t ht
  rw [ht, one_mul]

/-- Almost-everywhere formula for the $m$-th power of `waveletShiftLpOp`:
$(A^m x)(t) = x(t - m)$ for all $m \in \mathbb{N}$. -/
theorem coeFn_waveletShiftLpOp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (m : ℕ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    ((waveletShiftLpOp p ^ m) x : ℝ → ℝ) =ᵐ[volume] fun t ↦ x (t - (m : ℝ)) := by
  rw [waveletShiftLpOp_def]
  filter_upwards [coeFn_innerSuperpositionLpOp_pow p 1 (continuous_sub_right 1)
    (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume) m x] with t ht
  rw [ht, one_pow, one_mul, sub_one_iterate]

/-- Weighted dilation operator $(B x)(t) = \beta x(\gamma t)$ on $L_p(\mathbb{R})$
($1 \le p \le \infty$) for $\beta \in \mathbb{R}$ and $\gamma > 0$, realized as a special case of
`innerSuperpositionLpOp`. -/
def dilationLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (β γ : ℝ) (hγ : 0 < γ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  innerSuperpositionLpOp p β (fun t ↦ γ * t) (continuous_const_mul γ)
    (.of_map_le_smul (continuous_const_mul γ).measurable (map_mul_left_le_smul_volume hγ))

/-- Unfolding identity expressing `dilationLpOp` via `innerSuperpositionLpOp`. -/
theorem dilationLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (β γ : ℝ) (hγ : 0 < γ) :
    dilationLpOp p β γ hγ =
      innerSuperpositionLpOp p β (fun t ↦ γ * t) (continuous_const_mul γ)
        (.of_map_le_smul (continuous_const_mul γ).measurable (map_mul_left_le_smul_volume hγ)) :=
  by unfold dilationLpOp; rfl

/-- Almost-everywhere pointwise formula for `dilationLpOp`:
$(B x)(t) = \beta x(\gamma t)$ for almost every $t \in \mathbb{R}$. -/
theorem coeFn_dilationLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (β γ : ℝ) (hγ : 0 < γ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (dilationLpOp p β γ hγ x : ℝ → ℝ) =ᵐ[volume] fun t ↦ β * x (γ * t) := by
  rw [dilationLpOp_def]
  exact coeFn_innerSuperpositionLpOp p β (continuous_const_mul γ)
    (.of_map_le_smul (continuous_const_mul γ).measurable (map_mul_left_le_smul_volume hγ)) x

/-- Dilation with zero scalar weight is the zero operator. -/
@[simp, grind =]
theorem dilationLpOp_zero_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ) (hγ : 0 < γ) :
    dilationLpOp p 0 γ hγ = 0 := by
  rw [dilationLpOp_def, innerSuperpositionLpOp_zero]

/-- Normalized wavelet dilation operator $(B x)(t) = \sqrt{\gamma}\, x(\gamma t)$ on
$L_p(\mathbb{R})$ ($1 \le p \le \infty$) for $\gamma > 0$. -/
def waveletDilateLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ) (hγ : 0 < γ) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  dilationLpOp p (Real.sqrt γ) γ hγ

/-- Unfolding identity for `waveletDilateLpOp`. -/
theorem waveletDilateLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ) (hγ : 0 < γ) :
    waveletDilateLpOp p γ hγ = dilationLpOp p (Real.sqrt γ) γ hγ := by
  unfold waveletDilateLpOp; rfl

/-- Almost-everywhere pointwise formula for `waveletDilateLpOp`:
$(B x)(t) = \sqrt{\gamma}\, x(\gamma t)$ for almost every $t \in \mathbb{R}$. -/
theorem coeFn_waveletDilateLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (γ : ℝ) (hγ : 0 < γ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (waveletDilateLpOp p γ hγ x : ℝ → ℝ) =ᵐ[volume] fun t ↦ Real.sqrt γ * x (γ * t) := by
  rw [waveletDilateLpOp_def]
  exact coeFn_dilationLpOp p (Real.sqrt γ) γ hγ x

/-- On $L_2(\mathbb{R})$, `waveletDilateLpOp` preserves the $L_2$-norm isometrically:
$\|B x\|_2 = \|x\|_2$ for every $\gamma > 0$ and $x \in L_2(\mathbb{R})$. -/
theorem norm_waveletDilateLpOp_two (γ : ℝ) (hγ : 0 < γ)
    (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖waveletDilateLpOp 2 γ hγ x‖ = ‖x‖ := by
  have hrel : waveletDilateLpOp 2 γ hγ x = Measure.dilateLp (volume : Measure ℝ) 2 γ⁻¹
      (inv_pos.mpr hγ) x := by
    apply Lp.ext
    filter_upwards [coeFn_waveletDilateLpOp 2 γ hγ x,
      Measure.coeFn_dilateLp (μ := (volume : Measure ℝ)) (p := 2) (inv_pos.mpr hγ) x] with t h₁ h₂
    rw [h₁, h₂, inv_inv, Module.finrank_self, Nat.cast_one, ENNReal.toReal_ofNat, smul_eq_mul,
      smul_eq_mul]
    congr 1
    rw [Real.inv_rpow hγ.le, Real.rpow_neg hγ.le, inv_inv, Real.sqrt_eq_rpow]
  rw [hrel, LinearIsometryEquiv.norm_map]

/-- For the translation operator $(A x)(t) = x(t - 1)$ and wavelet dilation operator
$(B x)(t) = \sqrt{\gamma}\, x(\gamma t)$ ($\gamma > 0$) on $L_p(\mathbb{R})$ ($1 \le p \le \infty$),
and any integer $m \ge 1$ and $\delta \in \mathbb{R}$, the covariance relation
$B A x = \delta A^m B x$ holds if and only if $x(\gamma t - 1) = \delta x(\gamma t - \gamma m)$
for almost every $t \in \mathbb{R}$. -/
theorem waveletDilate_mul_waveletShift_eq_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {γ : ℝ} (hγ : 0 < γ)
    (δ : ℝ) {m : ℕ} (hm : 0 < m) (x : Lp ℝ p (volume : Measure ℝ)) :
    (waveletDilateLpOp p γ hγ * waveletShiftLpOp p) x =
        δ • (waveletShiftLpOp p ^ m * waveletDilateLpOp p γ hγ) x ↔
      ∀ᵐ t ∂(volume : Measure ℝ), x (γ * t - 1) = δ * x (γ * t - γ * (m : ℝ)) := by
  have hsqrt : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
  have hcomm := prop_innerSuperposition_monomial_comm_iff p one_ne_zero hsqrt δ hm
    (continuous_sub_right 1) (continuous_const_mul γ)
    (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume)
    (.of_map_le_smul (continuous_const_mul γ).measurable (map_mul_left_le_smul_volume hγ)) x
  rw [← waveletShiftLpOp_def, ← dilationLpOp_def, ← waveletDilateLpOp_def,
    aeval_monomial_eq_smul_pow, smul_mul_assoc, smul_apply] at hcomm
  refine hcomm.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with t ht
    simpa [sub_one_iterate, mul_sub] using ht
  · filter_upwards [h] with t ht
    simpa [sub_one_iterate, mul_sub] using ht

/-- When $\gamma = 1 / m$ ($m \ge 1$) and $\delta = 1$, the translation operator
$(A x)(t) = x(t - 1)$ and normalized dilation operator $(B x)(t) = m^{-1/2} x(t / m)$ satisfy
$B A = A^m B$ on $L_p(\mathbb{R})$ for all $1 \le p \le \infty$. -/
theorem waveletDilate_one_div_mul_waveletShift (p : ℝ≥0∞) [Fact (1 ≤ p)] {m : ℕ} (hm : 0 < m) :
    waveletDilateLpOp p (1 / (m : ℝ)) (by positivity) * waveletShiftLpOp p =
      waveletShiftLpOp p ^ m * waveletDilateLpOp p (1 / (m : ℝ)) (by positivity) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  ext1 x
  have hiff := waveletDilate_mul_waveletShift_eq_iff p (γ := 1 / (m : ℝ)) (by positivity) 1 hm x
  rw [one_smul] at hiff
  refine hiff.mpr (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [one_mul, one_div_mul_cancel hm_ne]

/-- Dyadic wavelet covariance identity on $L_2(\mathbb{R})$: for $(A x)(t) = x(t - 1)$ and
$(B x)(t) = 2^{-1/2} x(t / 2)$, the relation $B A = A^2 B$ holds. -/
theorem waveletDilate_half_mul_waveletShift_two :
    waveletDilateLpOp 2 (1 / 2) (by norm_num) * waveletShiftLpOp 2 =
      waveletShiftLpOp 2 ^ 2 * waveletDilateLpOp 2 (1 / 2) (by norm_num) := by
  simpa using waveletDilate_one_div_mul_waveletShift 2 (m := 2) (by decide)

private def unitIccL2 (a b : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc a b))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (1 : ℝ)

private theorem coeFn_unitIccL2 (a b : ℝ) :
    (unitIccL2 a b : ℝ → ℝ) =ᵐ[volume] (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
  unfold unitIccL2
  exact indicatorConstLp_coeFn

/-- Non-vacuity check: the unit shift operator on $L_2(\mathbb{R})$ is nonzero. -/
theorem waveletShiftLpOp_two_ne_zero : waveletShiftLpOp 2 ≠ 0 := by
  intro h0
  have hx : waveletShiftLpOp 2 (unitIccL2 0 1) = 0 := by rw [h0, zero_apply]
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Icc (1 : ℝ) 2 := by
    filter_upwards [coeFn_waveletShiftLpOp 2 (unitIccL2 0 1),
      hx ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ℝ),
      (qmp_sub_const 1).ae_eq_comp (coeFn_unitIccL2 0 1)] with t hsh hzero hind ht
    simp only [Function.comp_apply] at hind
    have hmem : t - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hzero, Pi.zero_apply, hind, Set.indicator_of_mem hmem] at hsh
    exact zero_ne_one hsh
  have hnull : (volume : Measure ℝ) (Set.Icc (1 : ℝ) 2) = 0 := compl_mem_ae_iff.mp hae
  rw [Real.volume_Icc] at hnull
  norm_num at hnull

/-- Non-vacuity check: the dyadic wavelet dilation operator on $L_2(\mathbb{R})$ is nonzero. -/
theorem waveletDilateLpOp_two_half_ne_zero :
    waveletDilateLpOp 2 (1 / 2) (by norm_num) ≠ 0 := by
  intro h0
  have hnorm := norm_waveletDilateLpOp_two (1 / 2) (by norm_num) (unitIccL2 0 1)
  rw [h0, zero_apply, norm_zero, unitIccL2, norm_indicatorConstLp (by norm_num) (by norm_num),
    Real.volume_real_Icc_of_le zero_le_one] at hnorm
  norm_num at hnorm

/-- Non-commutativity check on $L_2(\mathbb{R})$: the dyadic wavelet operators satisfy
$B A = A^2 B$ while $A B \ne B A$. -/
theorem waveletShiftLpOp_mul_waveletDilateLpOp_ne_comm :
    waveletShiftLpOp 2 * waveletDilateLpOp 2 (1 / 2) (by norm_num) ≠
      waveletDilateLpOp 2 (1 / 2) (by norm_num) * waveletShiftLpOp 2 := by
  intro hcomm
  set x := unitIccL2 0 1
  have hx_eq := congr_arg
    (fun T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) ↦ T x) hcomm
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hLHS : ((waveletShiftLpOp 2 * waveletDilateLpOp 2 (1 / 2) hhalf) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ Real.sqrt (1 / 2) * x ((1 / 2) * (t - 1)) := by
    rw [waveletShiftLpOp_def, waveletDilateLpOp_def, dilationLpOp_def]
    simpa [one_mul] using coeFn_innerSuperpositionLpOp_mul_apply 2 (Real.sqrt (1 / 2)) 1
      (continuous_const_mul (1 / 2)) (continuous_sub_right 1)
      (.of_map_le_smul (continuous_const_mul (1 / 2)).measurable
        (map_mul_left_le_smul_volume hhalf))
      (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume) x
  have hRHS : ((waveletDilateLpOp 2 (1 / 2) hhalf * waveletShiftLpOp 2) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ Real.sqrt (1 / 2) * x ((1 / 2) * t - 1) := by
    rw [waveletShiftLpOp_def, waveletDilateLpOp_def, dilationLpOp_def]
    simpa [one_mul] using coeFn_innerSuperpositionLpOp_mul_apply 2 1 (Real.sqrt (1 / 2))
      (continuous_sub_right 1) (continuous_const_mul (1 / 2))
      (.of_map_le_smul (continuous_sub_right 1).measurable map_sub_one_le_volume)
      (.of_map_le_smul (continuous_const_mul (1 / 2)).measurable
        (map_mul_left_le_smul_volume hhalf)) x
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ico (1 : ℝ) 2 := by
    filter_upwards [hLHS.symm.trans ((Lp.ext_iff.mp hx_eq).trans hRHS),
      ((qmp_mul_left hhalf).comp (qmp_sub_const 1)).ae_eq_comp (coeFn_unitIccL2 0 1),
      ((qmp_sub_const 1).comp (qmp_mul_left hhalf)).ae_eq_comp (coeFn_unitIccL2 0 1)]
      with t heq hi₁ hi₂ ht
    simp only [Function.comp_apply] at hi₁ hi₂
    have hm₁ : (1 / 2 : ℝ) * (t - 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hm₂ : (1 / 2 : ℝ) * t - 1 ∉ Set.Icc (0 : ℝ) 1 := fun h ↦ by linarith [h.1, ht.2]
    rw [hi₁, hi₂, Set.indicator_of_mem hm₁, Set.indicator_of_notMem hm₂, mul_one, mul_zero] at heq
    exact (Real.sqrt_pos.mpr hhalf).ne' heq
  have hnull : (volume : Measure ℝ) (Set.Ico (1 : ℝ) 2) = 0 := compl_mem_ae_iff.mp hae
  rw [Real.volume_Ico] at hnull
  norm_num at hnull

end WaveletExample

/-! ### Countable piecewise shift operators and $1$-periodicity analysis -/

section PiecewiseShift

private theorem ae_unique_mem_of_pairwise_inter_null {G : ℤ → Set ℝ}
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ i j : ℤ, t ∈ G i → t ∈ G j → i = j := by
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ _ _ ↦ hij
  · have hnull : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ G i ∩ G j :=
      compl_mem_ae_iff.mpr (by simpa using hG_disj hij)
    filter_upwards [hnull] with t ht hi hj
    exact False.elim (ht ⟨hi, hj⟩)

/-- Countable piecewise weight function $w(t) = \sum_{i = -\infty}^{\infty} \alpha_i I_{G_i}(t)$
associated with a sequence $\alpha : \mathbb{Z} \to \mathbb{R}$ and a family of sets
$G : \mathbb{Z} \to \mathcal{P}(\mathbb{R})$. -/
def piecewiseWeight (α : ℤ → ℝ) (G : ℤ → Set ℝ) (t : ℝ) : ℝ :=
  ∑' i : ℤ, α i * (G i).indicator 1 t

/-- Unfolding identity for `piecewiseWeight`. -/
theorem piecewiseWeight_def (α : ℤ → ℝ) (G : ℤ → Set ℝ) (t : ℝ) :
    piecewiseWeight α G t = ∑' i : ℤ, α i * (G i).indicator 1 t := by
  unfold piecewiseWeight; rfl

/-- `piecewiseWeight` vanishes identically when $\alpha = 0$. -/
@[simp, grind =]
theorem piecewiseWeight_zero_left (G : ℤ → Set ℝ) :
    piecewiseWeight 0 G = 0 := by
  ext t
  simp [piecewiseWeight_def]

private theorem piecewiseWeight_eq_of_mem {α : ℤ → ℝ} {G : ℤ → Set ℝ} {t : ℝ}
    (ht : ∀ i j : ℤ, t ∈ G i → t ∈ G j → i = j) {k : ℤ} (hk : t ∈ G k) :
    piecewiseWeight α G t = α k := by
  rw [piecewiseWeight_def, tsum_eq_single k]
  · simp [Set.indicator_of_mem hk]
  · intro i hik
    have hnot : t ∉ G i := fun hi ↦ hik (ht i k hi hk)
    simp [Set.indicator_of_notMem hnot]

private theorem piecewiseWeight_eq_zero_of_forall_notMem {α : ℤ → ℝ} {G : ℤ → Set ℝ} {t : ℝ}
    (hnot : ∀ k : ℤ, t ∉ G k) :
    piecewiseWeight α G t = 0 := by
  rw [piecewiseWeight_def]
  simp [Set.indicator_of_notMem (hnot _)]

private theorem piecewiseWeight_pow_eq {α : ℤ → ℝ} {G : ℤ → Set ℝ} {t : ℝ}
    (ht : ∀ i j : ℤ, t ∈ G i → t ∈ G j → i = j) {m : ℕ} (hm : 0 < m) :
    piecewiseWeight α G t ^ m = piecewiseWeight (fun i ↦ α i ^ m) G t := by
  by_cases hex : ∃ k : ℤ, t ∈ G k
  · obtain ⟨k, hk⟩ := hex
    rw [piecewiseWeight_eq_of_mem ht hk,
      piecewiseWeight_eq_of_mem (α := fun i ↦ α i ^ m) ht hk]
  · push Not at hex
    rw [piecewiseWeight_eq_zero_of_forall_notMem hex,
      piecewiseWeight_eq_zero_of_forall_notMem (α := fun i ↦ α i ^ m) hex, zero_pow hm.ne']

private theorem ae_notMem_null_pieces {G : ℤ → Set ℝ} :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ i : ℤ, (volume : Measure ℝ) (G i) = 0 → t ∉ G i := by
  rw [ae_all_iff]
  intro i
  by_cases h0 : (volume : Measure ℝ) (G i) = 0
  · filter_upwards [compl_mem_ae_iff.mpr (by simpa using h0)] with t ht _
    exact ht
  · exact Filter.Eventually.of_forall fun _ hi ↦ False.elim (h0 hi)

/-- For a family of measurable sets $G : \mathbb{Z} \to \mathcal{P}(\mathbb{R})$ whose pairwise
intersections have Lebesgue measure zero, `piecewiseWeight α G` belongs to $L_\infty(\mathbb{R})$
whenever $\alpha$ is bounded on the indices with positive Lebesgue measure
$\mathrm{vol}(G_i) > 0$. -/
theorem memLp_top_piecewiseWeight {α : ℤ → ℝ} {G : ℤ → Set ℝ}
    (hα : BddAbove
      ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0) :
    MemLp (piecewiseWeight α G) ∞ (volume : Measure ℝ) := by
  obtain ⟨M, hM⟩ := hα
  let S : ℕ → ℝ → ℝ := fun n t ↦
    ∑ i ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), α i * (G i).indicator (1 : ℝ → ℝ) t
  have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S n) (volume : Measure ℝ) := fun n ↦
    Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      (((measurable_const : Measurable (1 : ℝ → ℝ)).indicator (hG i)).const_mul
        (α i)).aestronglyMeasurable
  have hS_tendsto : ∀ᵐ t ∂(volume : Measure ℝ),
      Filter.Tendsto (fun n ↦ S n t) Filter.atTop (nhds (piecewiseWeight α G t)) := by
    filter_upwards [ae_unique_mem_of_pairwise_inter_null hG_disj] with t ht
    by_cases hex : ∃ k : ℤ, t ∈ G k
    · obtain ⟨k, hk⟩ := hex
      rw [piecewiseWeight_eq_of_mem ht hk]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k.natAbs] with n hn
      have hk_mem : k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
        rw [Finset.mem_Icc]
        have habs : |k| ≤ (n : ℤ) := by
          rw [← Int.natCast_natAbs]
          exact Int.ofNat_le.mpr hn
        exact abs_le.mp habs
      symm
      dsimp only [S]
      rw [Finset.sum_eq_single k]
      · simp [Set.indicator_of_mem hk]
      · intro i _ hik
        simp [Set.indicator_of_notMem (fun hi ↦ hik (ht i k hi hk))]
      · intro hk_not
        exact False.elim (hk_not hk_mem)
    · push Not at hex
      rw [piecewiseWeight_eq_zero_of_forall_notMem hex]
      have hzero : (fun n ↦ S n t) = fun _ ↦ 0 := by
        ext n
        simp [S, Set.indicator_of_notMem (hex _)]
      rw [hzero]
      exact tendsto_const_nhds
  refine memLp_top_of_bound
    (aestronglyMeasurable_of_tendsto_ae Filter.atTop hS_meas hS_tendsto) (max M 0) ?_
  filter_upwards [ae_unique_mem_of_pairwise_inter_null hG_disj, ae_notMem_null_pieces]
    with t ht hnot_null
  rw [Real.norm_eq_abs]
  by_cases hex : ∃ k : ℤ, t ∈ G k
  · obtain ⟨k, hk⟩ := hex
    rw [piecewiseWeight_eq_of_mem ht hk]
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (G k) :=
      pos_iff_ne_zero.mpr fun h0 ↦ hnot_null k h0 hk
    exact (hM ⟨k, hpos, rfl⟩).trans (le_max_left M 0)
  · push Not at hex
    rw [piecewiseWeight_eq_zero_of_forall_notMem hex, abs_zero]
    exact le_max_right M 0

/-- Exact characterization of $L_\infty$-membership for `piecewiseWeight α G`: for measurable sets
$G_i$ with pairwise measure-zero intersections, `piecewiseWeight α G ∈ L_\infty(\mathbb{R})` if
and only if `|α i|` is bounded over those indices $i$ with $\mathrm{vol}(G_i) > 0$. -/
theorem memLp_top_piecewiseWeight_iff {α : ℤ → ℝ} {G : ℤ → Set ℝ}
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0) :
    MemLp (piecewiseWeight α G) ∞ (volume : Measure ℝ) ↔
      BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}) := by
  refine ⟨fun hmem ↦ ?_, fun hα ↦ memLp_top_piecewiseWeight hα hG hG_disj⟩
  let M : ℝ := (eLpNorm (piecewiseWeight α G) ∞ (volume : Measure ℝ)).toReal
  have hae_bd : ∀ᵐ t ∂(volume : Measure ℝ), |piecewiseWeight α G t| ≤ M := by
    have htop := hmem.eLpNorm_ne_top
    have hae_enorm : ∀ᵐ t ∂(volume : Measure ℝ),
        ‖piecewiseWeight α G t‖ₑ ≤ eLpNorm (piecewiseWeight α G) ∞ (volume : Measure ℝ) := by
      simpa [eLpNorm_exponent_top hmem.aestronglyMeasurable] using
        (ae_le_eLpNormEssSup (f := piecewiseWeight α G) (μ := (volume : Measure ℝ)))
    filter_upwards [hae_enorm] with t ht
    have htoReal := ENNReal.toReal_mono htop ht
    simpa [M, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using htoReal
  refine ⟨M, ?_⟩
  rintro _ ⟨i, hi_pos, rfl⟩
  by_contra! hgt
  have hsub : G i ⊆ {t | ¬ |piecewiseWeight α G t| ≤ M} ∪
      {t | ¬ ∀ i' j' : ℤ, t ∈ G i' → t ∈ G j' → i' = j'} := by
    intro t hti
    by_cases h1 : |piecewiseWeight α G t| ≤ M
    · right
      intro huniq
      rw [piecewiseWeight_eq_of_mem huniq hti] at h1
      linarith
    · left
      exact h1
  have hnull : (volume : Measure ℝ) (G i) = 0 :=
    measure_mono_null hsub (measure_union_null (ae_iff.mp hae_bd)
      (ae_iff.mp (ae_unique_mem_of_pairwise_inter_null hG_disj)))
  exact hi_pos.ne' hnull

/-- Bounded linear countable piecewise unit-shift operator
$(A x)(t) = \sum_{i = -\infty}^{\infty} \alpha_i I_{G_i}(t) x(t - 1)$ on $L_p(\mathbb{R})$
($1 \le p \le \infty$), defined for a measurable family
$G : \mathbb{Z} \to \mathcal{P}(\mathbb{R})$ with pairwise measure-zero intersections and a
sequence $\alpha : \mathbb{Z} \to \mathbb{R}$ bounded on $\{i \in \mathbb{Z} \mid
\mathrm{vol}(G_i) > 0\}$. -/
def piecewiseShiftLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℤ → ℝ)
    {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0) :
    Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL (volume : Measure ℝ) ∞ p p)
    ((memLp_top_piecewiseWeight hα hG hG_disj).toLp (piecewiseWeight α G))).comp
    (waveletShiftLpOp p)

/-- Unfolding identity for `piecewiseShiftLpOp`. -/
theorem piecewiseShiftLpOp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℤ → ℝ)
    {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0) :
    piecewiseShiftLpOp p α hα hG hG_disj =
      (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).holderL (volume : Measure ℝ) ∞ p p)
        ((memLp_top_piecewiseWeight hα hG hG_disj).toLp (piecewiseWeight α G))).comp
        (waveletShiftLpOp p) := by
  unfold piecewiseShiftLpOp; rfl

/-- Almost-everywhere evaluation of `piecewiseShiftLpOp` in terms of `piecewiseWeight`:
$(A x)(t) = w(t) x(t - 1)$ for almost every $t \in \mathbb{R}$. -/
theorem coeFn_piecewiseShiftLpOp_eq_weight_mul (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℤ → ℝ)
    {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (piecewiseShiftLpOp p α hα hG hG_disj x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ piecewiseWeight α G t * x (t - 1) := by
  set hw := memLp_top_piecewiseWeight hα hG hG_disj
  rw [piecewiseShiftLpOp_def, ContinuousLinearMap.comp_apply]
  have hmul := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).coeFn_holder (r := p)
    (hw.toLp (piecewiseWeight α G)) (waveletShiftLpOp p x)
  filter_upwards [hmul, hw.coeFn_toLp, coeFn_waveletShiftLpOp p x] with t hm hw_ae hsh
  simpa only [ContinuousLinearMap.holderL_apply_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, hw_ae, hsh] using hm

/-- Almost-everywhere series evaluation of `piecewiseShiftLpOp`:
$(A x)(t) = \sum_{i = -\infty}^{\infty} \alpha_i I_{G_i}(t) x(t - 1)$ for almost every
$t \in \mathbb{R}$. -/
theorem coeFn_piecewiseShiftLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℤ → ℝ)
    {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (piecewiseShiftLpOp p α hα hG hG_disj x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∑' i : ℤ, α i * (G i).indicator 1 t * x (t - 1) := by
  filter_upwards [coeFn_piecewiseShiftLpOp_eq_weight_mul p α hα hG hG_disj x] with t ht
  rw [ht, piecewiseWeight_def, ← tsum_mul_right]

/-- Exact $m$-fold power formula for `piecewiseShiftLpOp` without periodicity assumptions:
$(A^m x)(t) = \left(\prod_{k = 0}^{m - 1} w(t - k)\right) x(t - m)$ almost everywhere. -/
theorem coeFn_piecewiseShiftLpOp_pow (p : ℝ≥0∞) [Fact (1 ≤ p)] (α : ℤ → ℝ)
    {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    (m : ℕ) (x : Lp ℝ p (volume : Measure ℝ)) :
    ((piecewiseShiftLpOp p α hα hG hG_disj ^ m) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) * x (t - (m : ℝ)) := by
  set A := piecewiseShiftLpOp p α hα hG hG_disj
  induction m with
  | zero =>
      rw [pow_zero, one_apply_eq_self]
      filter_upwards with t
      simp
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      filter_upwards [coeFn_piecewiseShiftLpOp_eq_weight_mul p α hα hG hG_disj ((A ^ m) x),
        (qmp_sub_const 1).ae_eq_comp ih] with t hA hpow
      simp only [Function.comp_apply] at hpow
      rw [hA, hpow, Finset.prod_range_succ']
      have hshift_prod :
          (∏ k ∈ Finset.range m, piecewiseWeight α G (t - 1 - (k : ℝ))) =
            ∏ k ∈ Finset.range m, piecewiseWeight α G (t - ((k + 1 : ℕ) : ℝ)) :=
        Finset.prod_congr rfl fun k _ ↦ by congr 1; push_cast; ring
      have hshift_arg : t - 1 - (m : ℝ) = t - ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hshift_prod, hshift_arg, Nat.cast_zero, sub_zero]
      ring

/-- Exact general characterization of $B A x = F(A) B x$ for a countable piecewise unit-shift
operator $A$, dilation $(B x)(t) = \beta x(\gamma t)$ ($\beta \ne 0$, $\gamma > 0$), and monomial
$F(z) = \delta z^m$ without periodicity assumptions on $G_i$. -/
theorem prop_piecewiseShift_monomial_comm_iff_general (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α : ℤ → ℝ) {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    {β γ : ℝ} (hβ : β ≠ 0) (hγ : 0 < γ) (δ : ℝ) (m : ℕ)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (dilationLpOp p β γ hγ * piecewiseShiftLpOp p α hα hG hG_disj) x =
        (Polynomial.aeval (piecewiseShiftLpOp p α hα hG hG_disj) (Polynomial.monomial m δ) *
          dilationLpOp p β γ hγ) x ↔
      ∀ᵐ t ∂(volume : Measure ℝ),
        (∑' i : ℤ, α i * (G i).indicator 1 (γ * t) * x (γ * t - 1)) =
          δ * (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) *
            x (γ * t - γ * (m : ℝ)) := by
  set A := piecewiseShiftLpOp p α hα hG hG_disj
  set B := dilationLpOp p β γ hγ
  have hLHS : ((B * A) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ β * (∑' i : ℤ, α i * (G i).indicator 1 (γ * t) * x (γ * t - 1)) := by
    rw [mul_apply_eq_comp]
    filter_upwards [coeFn_dilationLpOp p β γ hγ (A x),
      (qmp_mul_left hγ).ae_eq_comp (coeFn_piecewiseShiftLpOp p α hα hG hG_disj x)] with t hB hA
    simp only [Function.comp_apply] at hA
    rw [hB, hA]
  have hRHS : ((Polynomial.aeval A (Polynomial.monomial m δ) * B) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ β * (δ * (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) *
        x (γ * t - γ * (m : ℝ))) := by
    rw [aeval_monomial_eq_smul_pow, smul_mul_assoc, smul_apply, mul_apply_eq_comp]
    filter_upwards [Lp.coeFn_smul δ ((A ^ m) (B x)),
      coeFn_piecewiseShiftLpOp_pow p α hα hG hG_disj m (B x),
      (qmp_sub_const (m : ℝ)).ae_eq_comp (coeFn_dilationLpOp p β γ hγ x)] with t hsm hpow hB
    simp only [Function.comp_apply] at hB
    rw [hsm, Pi.smul_apply, smul_eq_mul, hpow, hB]
    have hlin : γ * (t - (m : ℝ)) = γ * t - γ * (m : ℝ) := by ring
    rw [hlin]
    ring
  rw [Lp.ext_iff]
  constructor
  · intro h
    filter_upwards [hLHS.symm.trans (h.trans hRHS)] with t ht
    exact mul_left_cancel₀ hβ ht
  · intro h
    refine hLHS.trans (Filter.EventuallyEq.trans ?_ hRHS.symm)
    filter_upwards [h] with t ht
    rw [ht]

private theorem ae_piecewiseWeight_shift_nat_of_periodic (α : ℤ → ℝ) {G : ℤ → Set ℝ}
    (hG_per : ∀ i : ℤ, ∀ᵐ t ∂(volume : Measure ℝ), t - 1 ∈ G i ↔ t ∈ G i) :
    ∀ k : ℕ, ∀ᵐ t ∂(volume : Measure ℝ), piecewiseWeight α G (t - (k : ℝ)) = piecewiseWeight α G t
  | 0 => by filter_upwards with t; simp
  | k + 1 => by
      have hstep1 : ∀ᵐ t ∂(volume : Measure ℝ),
          piecewiseWeight α G (t - 1) = piecewiseWeight α G t := by
        filter_upwards [ae_all_iff.mpr hG_per] with t ht
        simp only [piecewiseWeight_def]
        congr 1 with i
        by_cases hi : t ∈ G i
        · simp [Set.indicator_of_mem hi, Set.indicator_of_mem ((ht i).mpr hi)]
        · simp [Set.indicator_of_notMem hi, Set.indicator_of_notMem (fun h ↦ hi ((ht i).mp h))]
      filter_upwards [(qmp_sub_const 1).ae_eq_comp
          (ae_piecewiseWeight_shift_nat_of_periodic α hG_per k), hstep1] with t hk h₁
      simp only [Function.comp_apply] at hk
      have harg : t - ((k + 1 : ℕ) : ℝ) = t - 1 - (k : ℝ) := by push_cast; ring
      rw [harg, hk, h₁]

/-- Under $1$-periodicity up to Lebesgue measure zero of each measurable piece $G_i$, the $m$-th
power of `piecewiseShiftLpOp` ($m \ge 1$) acts by
$(A^m x)(t) = \sum_{i = -\infty}^{\infty} \alpha_i^m I_{G_i}(t) x(t - m)$ almost everywhere. -/
theorem coeFn_piecewiseShiftLpOp_pow_of_periodic (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α : ℤ → ℝ) {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    (hG_per : ∀ i : ℤ, ∀ᵐ t ∂(volume : Measure ℝ), t - 1 ∈ G i ↔ t ∈ G i)
    {m : ℕ} (hm : 0 < m) (x : Lp ℝ p (volume : Measure ℝ)) :
    ((piecewiseShiftLpOp p α hα hG hG_disj ^ m) x : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ ∑' i : ℤ, α i ^ m * (G i).indicator 1 t * x (t - (m : ℝ)) := by
  filter_upwards [coeFn_piecewiseShiftLpOp_pow p α hα hG hG_disj m x,
    ae_all_iff.mpr (ae_piecewiseWeight_shift_nat_of_periodic α hG_per),
    ae_unique_mem_of_pairwise_inter_null hG_disj] with t hpow hper huniq
  have hprod : (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) =
      piecewiseWeight α G t ^ m := by
    calc
      (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) =
          ∏ _k ∈ Finset.range m, piecewiseWeight α G t := Finset.prod_congr rfl fun k _ ↦ hper k
      _ = piecewiseWeight α G t ^ m := by simp
  rw [hpow, hprod, piecewiseWeight_pow_eq huniq hm, piecewiseWeight_def, ← tsum_mul_right]

/-- When each measurable piece $G_i$ is $1$-periodic up to Lebesgue measure zero, for
$(A x)(t) = \sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(t) x(t - 1)$,
$(B x)(t) = \beta x(\gamma t)$ ($\beta \ne 0$, $\gamma > 0$), and $F(z) = \delta z^m$ ($m \ge 1$),
the covariance relation $B A x = F(A) B x$ holds in $L_p(\mathbb{R})$ if and only if
$\sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(\gamma t) x(\gamma t - 1) =
\delta \sum_{i \in \mathbb{Z}} \alpha_i^m I_{G_i}(t) x(\gamma t - \gamma m)$ almost everywhere. -/
theorem prop_piecewiseShift_monomial_comm_iff_of_periodic (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (α : ℤ → ℝ) {G : ℤ → Set ℝ}
    (hα : BddAbove ((fun i : ℤ ↦ |α i|) '' {i : ℤ | 0 < (volume : Measure ℝ) (G i)}))
    (hG : ∀ i : ℤ, MeasurableSet (G i))
    (hG_disj : Pairwise fun i j : ℤ ↦ (volume : Measure ℝ) (G i ∩ G j) = 0)
    (hG_per : ∀ i : ℤ, ∀ᵐ t ∂(volume : Measure ℝ), t - 1 ∈ G i ↔ t ∈ G i)
    {β γ : ℝ} (hβ : β ≠ 0) (hγ : 0 < γ) (δ : ℝ) {m : ℕ} (hm : 0 < m)
    (x : Lp ℝ p (volume : Measure ℝ)) :
    (dilationLpOp p β γ hγ * piecewiseShiftLpOp p α hα hG hG_disj) x =
        (Polynomial.aeval (piecewiseShiftLpOp p α hα hG hG_disj) (Polynomial.monomial m δ) *
          dilationLpOp p β γ hγ) x ↔
      ∀ᵐ t ∂(volume : Measure ℝ),
        (∑' i : ℤ, α i * (G i).indicator 1 (γ * t) * x (γ * t - 1)) =
          δ * (∑' i : ℤ, α i ^ m * (G i).indicator 1 t * x (γ * t - γ * (m : ℝ))) := by
  have hpoint : ∀ᵐ t ∂(volume : Measure ℝ),
      (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) * x (γ * t - γ * (m : ℝ)) =
        ∑' i : ℤ, α i ^ m * (G i).indicator 1 t * x (γ * t - γ * (m : ℝ)) := by
    filter_upwards [ae_all_iff.mpr (ae_piecewiseWeight_shift_nat_of_periodic α hG_per),
      ae_unique_mem_of_pairwise_inter_null hG_disj] with t hper huniq
    have hprod : (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) =
        piecewiseWeight α G t ^ m := by
      calc
        (∏ k ∈ Finset.range m, piecewiseWeight α G (t - (k : ℝ))) =
            ∏ _k ∈ Finset.range m, piecewiseWeight α G t := Finset.prod_congr rfl fun k _ ↦ hper k
        _ = piecewiseWeight α G t ^ m := by simp
    rw [hprod, piecewiseWeight_pow_eq huniq hm, piecewiseWeight_def, ← tsum_mul_right]
  refine (prop_piecewiseShift_monomial_comm_iff_general p α hα hG hG_disj hβ hγ δ m x).trans
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, hpoint] with t ht hpt
    rw [ht, mul_assoc, hpt]
  · filter_upwards [h, hpoint] with t ht hpt
    rw [ht, ← hpt, mul_assoc]

/-! ### Non-vacuity witness for $1$-periodic partitions and $L_2(\mathbb{R})$ counterexample -/

/-- Non-trivial $1$-periodic measurable partition of $\mathbb{R}$ into lower and upper fractional
half-intervals: $G_0 = \{t \mid \mathrm{fract}(t) < 1 / 2\}$,
$G_1 = \{t \mid 1 / 2 \le \mathrm{fract}(t)\}$, and $G_i = \emptyset$ for $i \notin \{0, 1\}$. -/
def periodicHalfUnitPartition (i : ℤ) : Set ℝ :=
  if i = 0 then {t : ℝ | Int.fract t < 1 / 2}
  else if i = 1 then {t : ℝ | 1 / 2 ≤ Int.fract t}
  else ∅

private theorem measurableSet_fract_lt_half : MeasurableSet {t : ℝ | Int.fract t < 1 / 2} := by
  have heq : {t : ℝ | Int.fract t < 1 / 2} = ⋃ n : ℤ, Set.Ico (n : ℝ) ((n : ℝ) + 1 / 2) := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_Ico]
    constructor
    · intro ht
      refine ⟨⌊t⌋, Int.floor_le t, ?_⟩
      have hfr : Int.fract t = t - (⌊t⌋ : ℝ) := rfl
      linarith
    · rintro ⟨n, hn₁, hn₂⟩
      have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨hn₁, by linarith⟩
      have hfr : Int.fract t = t - (⌊t⌋ : ℝ) := rfl
      rw [hfr, hfl]
      linarith
  rw [heq]
  exact MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

/-- Every set in `periodicHalfUnitPartition` is Lebesgue measurable. -/
theorem measurableSet_periodicHalfUnitPartition (i : ℤ) :
    MeasurableSet (periodicHalfUnitPartition i) := by
  unfold periodicHalfUnitPartition
  split_ifs
  · exact measurableSet_fract_lt_half
  · have hcompl : {t : ℝ | (1 / 2 : ℝ) ≤ Int.fract t} = {t : ℝ | Int.fract t < 1 / 2}ᶜ := by
      ext t; simp [Set.mem_ofPred_eq]
    rw [hcompl]
    exact measurableSet_fract_lt_half.compl
  · exact MeasurableSet.empty

/-- Pairwise intersections of distinct sets in `periodicHalfUnitPartition` have measure zero. -/
theorem pairwise_inter_null_periodicHalfUnitPartition :
    Pairwise fun i j : ℤ ↦
      (volume : Measure ℝ) (periodicHalfUnitPartition i ∩ periodicHalfUnitPartition j) = 0 := by
  intro i j hij
  have hempty : periodicHalfUnitPartition i ∩ periodicHalfUnitPartition j = ∅ := by
    ext t
    simp only [periodicHalfUnitPartition, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hi hj
    split_ifs at hi hj
    all_goals try omega
    all_goals simp only [Set.mem_ofPred_eq] at hi hj
    all_goals linarith
  rw [hempty, measure_empty]

/-- Every piece of `periodicHalfUnitPartition` is strictly $1$-periodic everywhere, hence almost
everywhere. -/
theorem ae_periodic_periodicHalfUnitPartition (i : ℤ) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      t - 1 ∈ periodicHalfUnitPartition i ↔ t ∈ periodicHalfUnitPartition i := by
  refine Filter.Eventually.of_forall fun t ↦ ?_
  unfold periodicHalfUnitPartition
  split_ifs <;> simp [Set.mem_ofPred_eq, Int.fract_sub_one]

/-- Both active pieces of `periodicHalfUnitPartition` have strictly positive Lebesgue measure. -/
theorem volume_periodicHalfUnitPartition_pos :
    0 < (volume : Measure ℝ) (periodicHalfUnitPartition 0) ∧
      0 < (volume : Measure ℝ) (periodicHalfUnitPartition 1) := by
  constructor
  · have hsub : Set.Ico (0 : ℝ) (1 / 2) ⊆ periodicHalfUnitPartition 0 := fun t ht ↦ by
      simp only [periodicHalfUnitPartition, ↓reduceIte, Set.mem_ofPred_eq]
      rw [Int.fract_eq_self.mpr ⟨ht.1, ht.2.trans_le (by norm_num)⟩]
      exact ht.2
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ico (0 : ℝ) (1 / 2)) := by
      rw [Real.volume_Ico]; norm_num
    exact hpos.trans_le (measure_mono hsub)
  · have hsub : Set.Ico (1 / 2 : ℝ) 1 ⊆ periodicHalfUnitPartition 1 := fun t ht ↦ by
      have h10 : (1 : ℤ) ≠ 0 := by decide
      simp only [periodicHalfUnitPartition, h10, ↓reduceIte, Set.mem_ofPred_eq]
      rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], ht.2⟩]
      exact ht.1
    have hpos : (0 : ℝ≥0∞) < (volume : Measure ℝ) (Set.Ico (1 / 2 : ℝ) 1) := by
      rw [Real.volume_Ico]; norm_num
    exact hpos.trans_le (measure_mono hsub)

/-- Non-vacuity benchmark instantiation of `prop_piecewiseShift_monomial_comm_iff_of_periodic` on
`periodicHalfUnitPartition` with distinct non-constant weights $\alpha_0 = 1$, $\alpha_1 = -1$,
dilation factor $\gamma = 1 / 3$, and cubic monomial $F(z) = z^3$: exhibits a nonzero vector
$x \in L_2(\mathbb{R})$ such that $(B A) x \ne 0$ and $(B A) x = (F(A) B) x$. -/
theorem periodicHalfUnitPartition_cubic_comm_witness :
    ∃ (α : ℤ → ℝ)
      (hα : BddAbove ((fun i : ℤ ↦ |α i|) ''
        {i : ℤ | 0 < (volume : Measure ℝ) (periodicHalfUnitPartition i)}))
      (x : Lp ℝ 2 (volume : Measure ℝ)),
      α 0 ≠ α 1 ∧
      (dilationLpOp 2 1 (1 / 3) (by norm_num) *
          piecewiseShiftLpOp 2 α hα measurableSet_periodicHalfUnitPartition
            pairwise_inter_null_periodicHalfUnitPartition) x ≠ 0 ∧
      (dilationLpOp 2 1 (1 / 3) (by norm_num) *
          piecewiseShiftLpOp 2 α hα measurableSet_periodicHalfUnitPartition
            pairwise_inter_null_periodicHalfUnitPartition) x =
        (Polynomial.aeval
            (piecewiseShiftLpOp 2 α hα measurableSet_periodicHalfUnitPartition
              pairwise_inter_null_periodicHalfUnitPartition)
            (Polynomial.monomial 3 (1 : ℝ)) *
          dilationLpOp 2 1 (1 / 3) (by norm_num)) x := by
  let α : ℤ → ℝ := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  have hα : BddAbove ((fun i : ℤ ↦ |α i|) ''
      {i : ℤ | 0 < (volume : Measure ℝ) (periodicHalfUnitPartition i)}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    dsimp only [α]
    split_ifs <;> norm_num
  have hmeas : MeasurableSet (Set.Ico (-1 : ℝ) (-5 / 6)) := measurableSet_Ico
  have hvol : (volume : Measure ℝ) (Set.Ico (-1 : ℝ) (-5 / 6)) ≠ ∞ := by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top
  let x := indicatorConstLp 2 hmeas hvol (1 : ℝ)
  have hthird : (0 : ℝ) < 1 / 3 := by norm_num
  set A := piecewiseShiftLpOp 2 α hα measurableSet_periodicHalfUnitPartition
    pairwise_inter_null_periodicHalfUnitPartition
  set B := dilationLpOp 2 1 (1 / 3) hthird
  have hqmp_γ := qmp_mul_left hthird
  have hqmp_aff := (qmp_sub_const 1).comp hqmp_γ
  have hind := indicatorConstLp_coeFn (p := 2) (hs := hmeas) (hμs := hvol) (c := (1 : ℝ))
  refine ⟨α, hα, x, by norm_num [α], ?_, ?_⟩
  · intro hBA0
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ico (0 : ℝ) (1 / 2) := by
      filter_upwards [coeFn_dilationLpOp 2 1 (1 / 3) hthird (A x),
        hqmp_γ.ae_eq_comp (coeFn_piecewiseShiftLpOp_eq_weight_mul 2 α hα
          measurableSet_periodicHalfUnitPartition pairwise_inter_null_periodicHalfUnitPartition x),
        hqmp_γ.tendsto_ae.eventually
          (ae_unique_mem_of_pairwise_inter_null pairwise_inter_null_periodicHalfUnitPartition),
        hqmp_aff.ae_eq_comp hind,
        hBA0 ▸ Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with t hB hA huniq hi hzero ht
      simp only [Function.comp_apply] at hA hi
      have ht_div : (1 / 3 : ℝ) * t ∈ periodicHalfUnitPartition 0 := by
        simp only [periodicHalfUnitPartition, ↓reduceIte, Set.mem_ofPred_eq]
        rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
        linarith [ht.2]
      have hmem : (1 / 3 : ℝ) * t - 1 ∈ Set.Ico (-1 : ℝ) (-5 / 6) :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hval : ((B * A) x : ℝ → ℝ) t = 1 := by
        rw [mul_apply_eq_comp, hB, one_mul, hA,
          piecewiseWeight_eq_of_mem huniq ht_div, hi, Set.indicator_of_mem hmem]
        simp [α]
      rw [hzero, Pi.zero_apply] at hval
      exact zero_ne_one hval
    have hnull : (volume : Measure ℝ) (Set.Ico (0 : ℝ) (1 / 2)) = 0 := compl_mem_ae_iff.mp hae
    rw [Real.volume_Ico] at hnull
    norm_num at hnull
  · refine (prop_piecewiseShift_monomial_comm_iff_of_periodic 2 α hα
      measurableSet_periodicHalfUnitPartition pairwise_inter_null_periodicHalfUnitPartition
      ae_periodic_periodicHalfUnitPartition one_ne_zero hthird 1 (m := 3) (by decide) x).mpr ?_
    filter_upwards [hqmp_aff.ae_eq_comp hind,
      ae_unique_mem_of_pairwise_inter_null pairwise_inter_null_periodicHalfUnitPartition,
      hqmp_γ.tendsto_ae.eventually
        (ae_unique_mem_of_pairwise_inter_null pairwise_inter_null_periodicHalfUnitPartition)]
      with t hi huniq huniq_γ
    simp only [Function.comp_apply] at hi
    have harg : (1 / 3 : ℝ) * t - (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = (1 / 3 : ℝ) * t - 1 := by
      norm_num
    rw [harg, one_mul, tsum_mul_right, tsum_mul_right, ← piecewiseWeight_def, ← piecewiseWeight_def,
      hi]
    by_cases hmem : (1 / 3 : ℝ) * t - 1 ∈ Set.Ico (-1 : ℝ) (-5 / 6)
    · have ht0 : t ∈ periodicHalfUnitPartition 0 := by
        simp only [periodicHalfUnitPartition, ↓reduceIte, Set.mem_ofPred_eq]
        rw [Int.fract_eq_self.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]
        linarith [hmem.2]
      have ht_div0 : (1 / 3 : ℝ) * t ∈ periodicHalfUnitPartition 0 := by
        simp only [periodicHalfUnitPartition, ↓reduceIte, Set.mem_ofPred_eq]
        rw [Int.fract_eq_self.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩]
        linarith [hmem.2]
      rw [Set.indicator_of_mem hmem, piecewiseWeight_eq_of_mem huniq_γ ht_div0,
        piecewiseWeight_eq_of_mem (α := fun i ↦ α i ^ 3) huniq ht0]
      simp [α]
    · rw [Set.indicator_of_notMem hmem, mul_zero, mul_zero]

/-- Non-periodic measurable family $G_0 = [0, \infty)$ and $G_i = \emptyset$ ($i \ne 0$) used to
demonstrate the necessity of $1$-periodicity in the unshifted power formula for
`piecewiseShiftLpOp`. -/
def halfLineSinglePiece (i : ℤ) : Set ℝ :=
  if i = 0 then Set.Ici 0 else ∅

/-- Every set in `halfLineSinglePiece` is Lebesgue measurable. -/
theorem measurableSet_halfLineSinglePiece (i : ℤ) :
    MeasurableSet (halfLineSinglePiece i) := by
  unfold halfLineSinglePiece
  split_ifs
  · exact measurableSet_Ici
  · exact MeasurableSet.empty

/-- Pairwise intersections of distinct sets in `halfLineSinglePiece` have measure zero. -/
theorem pairwise_inter_null_halfLineSinglePiece :
    Pairwise fun i j : ℤ ↦
      (volume : Measure ℝ) (halfLineSinglePiece i ∩ halfLineSinglePiece j) = 0 := by
  intro i j hij
  have hempty : halfLineSinglePiece i ∩ halfLineSinglePiece j = ∅ := by
    ext t
    simp only [halfLineSinglePiece, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
      not_and]
    intro hi hj
    by_cases hi0 : i = 0
    · subst hi0; simp [hij.symm] at hj
    · simp [hi0] at hi
  rw [hempty, measure_empty]

/-- Counterexample on $L_2(\mathbb{R})$ showing that without $1$-periodicity of the measurable sets
$G_i$, the unshifted condition
$\sum_{i \in \mathbb{Z}} \alpha_i I_{G_i}(\gamma t) x(\gamma t - 1) =
\delta \sum_{i \in \mathbb{Z}} \alpha_i^m I_{G_i}(t) x(\gamma t - \gamma m)$ does not imply
$B A x = F(A) B x$: for $G_0 = [0, \infty)$, $G_i = \emptyset$ ($i \ne 0$), $\alpha_0 = 1$,
$\alpha_i = 0$ ($i \ne 0$), $\beta = 1$, $\gamma = 1 / 2 > 0$, $\delta = 1 \ne 0$, $m = 2 > 0$, and
$x = I_{[-1, 0]} \in L_2(\mathbb{R})$, the unshifted equation holds almost everywhere (in fact
everywhere on $\mathbb{R}$), yet $(B A) x \ne (F(A) B) x$ in $L_2(\mathbb{R})$. -/
theorem counterexample_prop_piecewiseShift_without_periodicity :
    ∃ (α : ℤ → ℝ)
      (hα : BddAbove ((fun i : ℤ ↦ |α i|) ''
        {i : ℤ | 0 < (volume : Measure ℝ) (halfLineSinglePiece i)}))
      (x : Lp ℝ 2 (volume : Measure ℝ)),
      (∀ᵐ t ∂(volume : Measure ℝ),
        (∑' i : ℤ, α i * (halfLineSinglePiece i).indicator 1 ((1 / 2 : ℝ) * t) *
            x ((1 / 2 : ℝ) * t - 1)) =
          (1 : ℝ) * (∑' i : ℤ, α i ^ 2 * (halfLineSinglePiece i).indicator 1 t *
            x ((1 / 2 : ℝ) * t - (1 / 2 : ℝ) * ((2 : ℕ) : ℝ)))) ∧
      (dilationLpOp 2 1 (1 / 2) (by norm_num) *
          piecewiseShiftLpOp 2 α hα measurableSet_halfLineSinglePiece
            pairwise_inter_null_halfLineSinglePiece) x ≠
        (Polynomial.aeval
            (piecewiseShiftLpOp 2 α hα measurableSet_halfLineSinglePiece
              pairwise_inter_null_halfLineSinglePiece)
            (Polynomial.monomial 2 (1 : ℝ)) *
          dilationLpOp 2 1 (1 / 2) (by norm_num)) x := by
  let α : ℤ → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hα : BddAbove ((fun i : ℤ ↦ |α i|) ''
      {i : ℤ | 0 < (volume : Measure ℝ) (halfLineSinglePiece i)}) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, _, rfl⟩
    dsimp only [α]
    split_ifs <;> norm_num
  let x := unitIccL2 (-1) 0
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hweight : ∀ s : ℝ, piecewiseWeight α halfLineSinglePiece s =
      (Set.Ici (0 : ℝ)).indicator 1 s := fun s ↦ by
    rw [piecewiseWeight_def, tsum_eq_single 0]
    · simp [α, halfLineSinglePiece]
    · intro i hi0; simp [α, hi0]
  refine ⟨α, hα, x, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have harg : (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) * t - 1 := by
      norm_num
    rw [harg, one_mul, tsum_eq_single 0, tsum_eq_single 0]
    · simp only [α, halfLineSinglePiece, ↓reduceIte, one_pow, one_mul]
      by_cases ht : 0 ≤ t
      · have hm₁ : t ∈ Set.Ici (0 : ℝ) := ht
        have hm₂ : (2⁻¹ : ℝ) * t ∈ Set.Ici (0 : ℝ) := by
          simp only [Set.mem_Ici]; linarith
        simp [one_div, Set.indicator_of_mem hm₁, Set.indicator_of_mem hm₂]
      · have hm₁ : t ∉ Set.Ici (0 : ℝ) := ht
        have hm₂ : (2⁻¹ : ℝ) * t ∉ Set.Ici (0 : ℝ) := by
          simp only [Set.mem_Ici]; linarith
        simp [one_div, Set.indicator_of_notMem hm₁, Set.indicator_of_notMem hm₂]
    · intro i hi0; simp [α, hi0]
    · intro i hi0; simp [α, hi0]
  · intro heq
    have hgen := (prop_piecewiseShift_monomial_comm_iff_general 2 α hα
      measurableSet_halfLineSinglePiece pairwise_inter_null_halfLineSinglePiece
      one_ne_zero hhalf 1 2 x).mp heq
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Set.Ico (0 : ℝ) 1 := by
      filter_upwards [hgen,
        ((qmp_sub_const 1).comp (qmp_mul_left hhalf)).ae_eq_comp (coeFn_unitIccL2 (-1) 0)]
        with t hpt hi ht
      simp only [Function.comp_apply] at hi
      have harg : (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) * t - 1 := by
        norm_num
      have hmem : (1 / 2 : ℝ) * t - 1 ∈ Set.Icc (-1 : ℝ) 0 :=
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht_mem : t ∈ Set.Ici (0 : ℝ) := ht.1
      have ht2_mem : (1 / 2 : ℝ) * t ∈ Set.Ici (0 : ℝ) := by
        simp only [Set.mem_Ici]; linarith [ht.1]
      have ht1_not : (t - 1 : ℝ) ∉ Set.Ici (0 : ℝ) := by
        simp only [Set.mem_Ici]; linarith [ht.2]
      rw [tsum_mul_right, ← piecewiseWeight_def, hweight, harg, Finset.prod_range_succ,
        Finset.prod_range_one, Nat.cast_zero, sub_zero, Nat.cast_one, hweight t, hweight (t - 1),
        hi, Set.indicator_of_mem hmem, Set.indicator_of_mem ht_mem, Set.indicator_of_mem ht2_mem,
        Set.indicator_of_notMem ht1_not] at hpt
      norm_num at hpt
    have hnull : (volume : Measure ℝ) (Set.Ico (0 : ℝ) 1) = 0 := compl_mem_ae_iff.mp hae
    rw [Real.volume_Ico] at hnull
    norm_num at hnull

end PiecewiseShift

end Papers.arxiv_2305_10454
