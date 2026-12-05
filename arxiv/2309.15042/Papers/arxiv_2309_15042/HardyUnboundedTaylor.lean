module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Pandis, "Some results of topological
   genericity", arXiv:2309.15042v1, https://arxiv.org/abs/2309.15042v1, DOI:
   https://doi.org/10.1007/s00025-024-02200-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.IntersectionHardy
public import PaperLib.Analysis.Complex.DiskSpace.LocalizedIntersection
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2309_15042.SmirnovWitness

import PaperLib.Analysis.Complex.BorelCaratheodory
import PaperLib.Topology.Baire.SiskakiUnbounded

/-!
# Section 2 Preliminaries and Generic Unbounded Taylor Coefficients in Sub-Unit Hardy Spaces

This module formalizes, under standard Lean axioms, the preliminary theorems of Section 2
(`\label{sec:2}`, lines 348–497) and the sub-unit Hardy-space Taylor-coefficient genericity
results of Section 3 (`\label{sec:3}`, lines 501–580) of C. Pandis, *Some results of topological
genericity* (`main.tex`, `arXiv:2309.15042v1`):

1. **Section 2 preliminaries**:
   - **Proposition 2.1 (`\label{prop2.1}`, lines 348–354)**: complex polynomials are dense in
     $\bigcap_{p < a} H^p(\mathbb{D})$ (`DiskHardyFSpaceBelow a`) for every $0 < a \le +\infty$
     (`dense_span_monomial_diskHardyBelow`, `denseRange_polynomialToDiskHardyBelow`), proved via
     finite-prefix metric control, level monotonicity, and polynomial density in $H^{p_N}$.
   - **Borel–Carathéodory theorem (`thm*`, lines 435–441)**: closed-disc modulus bound by the
     closed-disc supremum of the real part for functions complex analytic on a neighborhood of
     `Metric.closedBall 0 R` (`sSup_norm_closedBall_le_borelCaratheodory_analytic`).
   - **Nestoridis–Thirios variation (lines 452–462) and Proposition 2.5 (`\label{prop2.5}`,
     lines 467–497)**: $G_\delta$ and density dichotomy for the unboundedness locus
     $S = \{f \in V : T(f) \text{ is unbounded on } X\}$ on a topological vector space under a
     positive subadditive difference constant $M > 0$ (`siskaki_variation_unbounded_dichotomy`,
     `nestoridis_thirios_unbounded_dichotomy`).
2. **Smirnov's witness across Hardy spaces**: `smirnovHardyBelow`, `smirnovLocalizedHardy`, and
   `smirnovLocalizedHardyBelow` realize $f(z) = (1 - z)^{-1}(-\log(1 - z))$ with harmonic-number
   Taylor coefficients $H_n = \sum_{k=0}^{n-1} (k + 1)^{-1} \notin \ell^\infty$.
3. **Theorem 3.1 ($\mathcal{A}$ in $\bigcap_{p < 1} H^p(\mathbb{D})$)**:
   `hardyBelowUnboundedTaylorSet` is invariant under polynomial translation
   (`add_polynomial_mem_hardyBelowUnboundedTaylorSet`), $G_\delta$, and dense in
   `DiskHardyFSpaceBelow 1`.
4. **Theorem 3.2 ($\mathcal{C}_n$ and $\bigcap_{n \in \mathbb{N}} \mathcal{C}_n$)**:
   for every $n \in \mathbb{N}$, `hardyBelowDerivUnboundedTaylorSet n` contains $\mathcal{A}$, is
   $G_\delta$ and dense in `DiskHardyFSpaceBelow 1`, and $\bigcap_{n \in \mathbb{N}} \mathcal{C}_n$
   is $G_\delta$, dense, and nonempty.
5. **Remark 3.3 ($H^p$, $H^p_{[A, B]}$, and $\bigcap_{p < 1} H^p_{[A, B]}$)**:
   analogous $G_\delta$ and density results hold in `DiskHardyFSpace p` ($0 < p < 1$),
   `LocalizedHardySpace (ENNReal.ofReal p) A B` ($0 < p < 1$, $A < B$), and
   `LocalizedHardySpaceBelow 1 A B` ($A < B$).
6. **Remark 3.4 (Primitive $F(f)$ has bounded Taylor coefficients)**:
   for every $f \in \bigcap_{p < 1} H^p(\mathbb{D})$, `hardyBelowPrimitiveFun f` agrees with
   `hardyPrimitiveFun (1 / 2)` on `f.toDiskHardy (1 / 2)`, hence $\beta(F(f)) \in \ell^\infty$
   (`bddAbove_taylorCoeff_hardyBelowPrimitiveFun`).

## Main declarations

- `dense_span_monomial_diskHardyBelow`, `denseRange_polynomialToDiskHardyBelow`,
  `sSup_norm_closedBall_le_borelCaratheodory_analytic`,
  `siskaki_variation_unbounded_dichotomy`, `nestoridis_thirios_unbounded_dichotomy`
- `smirnovHardyBelow`, `toDiskHardy_smirnovHardyBelow`, `taylorCoeffCLM_smirnovHardyBelow`,
  `not_bddAbove_taylorCoeffCLM_smirnovHardyBelow`
- `smirnovLocalizedHardy`, `taylorCoeffCLM_smirnovLocalizedHardy`,
  `not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardy`
- `smirnovLocalizedHardyBelow`, `toLocalizedHardy_smirnovLocalizedHardyBelow`,
  `taylorCoeffCLM_smirnovLocalizedHardyBelow`,
  `not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardyBelow`
- `hardyBelowUnboundedTaylorSet`, `taylorCoeffCLM_polynomialToDiskHardyBelow`,
  `add_polynomial_mem_hardyBelowUnboundedTaylorSet`, `isGδ_hardyBelowUnboundedTaylorSet`,
  `dense_hardyBelowUnboundedTaylorSet`, `isGδ_and_dense_hardyBelowUnboundedTaylorSet`
- `hardyBelowDerivUnboundedTaylorSet`, `hardyBelowUnboundedTaylorSet_subset_deriv`,
  `isGδ_hardyBelowDerivUnboundedTaylorSet`, `dense_hardyBelowDerivUnboundedTaylorSet`,
  `isGδ_and_dense_hardyBelowDerivUnboundedTaylorSet`,
  `isGδ_iInter_hardyBelowDerivUnboundedTaylorSet`,
  `dense_iInter_hardyBelowDerivUnboundedTaylorSet`,
  `nonempty_iInter_hardyBelowDerivUnboundedTaylorSet`
- `hardyUnboundedTaylorSet`, `hardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_hardyUnboundedTaylorSet`, `isGδ_and_dense_hardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_hardyDerivUnboundedTaylorSet`,
  `nonempty_iInter_hardyDerivUnboundedTaylorSet`
- `localizedHardyUnboundedTaylorSet`, `localizedHardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_localizedHardyDerivUnboundedTaylorSet`,
  `nonempty_iInter_localizedHardyDerivUnboundedTaylorSet`
- `localizedHardyBelowUnboundedTaylorSet`, `localizedHardyBelowDerivUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyBelowUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyBelowDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_localizedHardyBelowDerivUnboundedTaylorSet`,
  `nonempty_iInter_localizedHardyBelowDerivUnboundedTaylorSet`
- `hardyBelowPrimitiveFun`, `hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half`,
  `differentiableOn_hardyBelowPrimitiveFun`, `deriv_hardyBelowPrimitiveFun_eq`,
  `hardyBelowPrimitiveFun_zero`, `taylorCoeff_hardyBelowPrimitiveFun`,
  `norm_taylorCoeff_hardyBelowPrimitiveFun_le`, `bddAbove_taylorCoeff_hardyBelowPrimitiveFun`

## Source correspondence

In `main.tex` (`arXiv:2309.15042v1`):
- Section 2, Proposition 2.1 (`\label{prop2.1}`, lines 348–354):
  `dense_span_monomial_diskHardyBelow`, `denseRange_polynomialToDiskHardyBelow`.
- Section 2, Borel–Carathéodory Theorem (`thm*`, lines 435–441):
  `sSup_norm_closedBall_le_borelCaratheodory_analytic`.
- Section 2, Nestoridis–Thirios Variation Proposition (lines 452–462) and
  Proposition 2.5 (`\label{prop2.5}`, lines 467–497):
  `nestoridis_thirios_unbounded_dichotomy`, `siskaki_variation_unbounded_dichotomy`.
- Section 3, Terminology (lines 501–508): `taylorCoeffCLM` on
  `DiskHardyFSpaceBelow`, `DiskHardyFSpace`, `LocalizedHardySpace`, and
  `LocalizedHardySpaceBelow`.
- Section 3, Theorem 3.1 (lines 511–534): `smirnovHardyBelow`,
  `hardyBelowUnboundedTaylorSet`, `add_polynomial_mem_hardyBelowUnboundedTaylorSet`,
  `isGδ_hardyBelowUnboundedTaylorSet`, `dense_hardyBelowUnboundedTaylorSet`,
  `isGδ_and_dense_hardyBelowUnboundedTaylorSet`.
- Section 3, Theorem 3.2 (lines 538–562): `hardyBelowDerivUnboundedTaylorSet`,
  `hardyBelowUnboundedTaylorSet_subset_deriv`, `isGδ_hardyBelowDerivUnboundedTaylorSet`,
  `dense_hardyBelowDerivUnboundedTaylorSet`, `isGδ_and_dense_hardyBelowDerivUnboundedTaylorSet`,
  `isGδ_iInter_hardyBelowDerivUnboundedTaylorSet`,
  `dense_iInter_hardyBelowDerivUnboundedTaylorSet`,
  `nonempty_iInter_hardyBelowDerivUnboundedTaylorSet`.
- Section 3, Remark 3.3 (lines 566–569): `smirnovLocalizedHardy`,
  `smirnovLocalizedHardyBelow`, `hardyUnboundedTaylorSet`, `hardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_hardyUnboundedTaylorSet`, `isGδ_and_dense_hardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_hardyDerivUnboundedTaylorSet`, `localizedHardyUnboundedTaylorSet`,
  `localizedHardyDerivUnboundedTaylorSet`, `isGδ_and_dense_localizedHardyUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_localizedHardyDerivUnboundedTaylorSet`,
  `localizedHardyBelowUnboundedTaylorSet`, `localizedHardyBelowDerivUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyBelowUnboundedTaylorSet`,
  `isGδ_and_dense_localizedHardyBelowDerivUnboundedTaylorSet`,
  `isGδ_and_dense_iInter_localizedHardyBelowDerivUnboundedTaylorSet`.
- Section 3, Remark 3.4 (lines 574–579): `hardyBelowPrimitiveFun`,
  `hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half`, `differentiableOn_hardyBelowPrimitiveFun`,
  `deriv_hardyBelowPrimitiveFun_eq`, `hardyBelowPrimitiveFun_zero`,
  `taylorCoeff_hardyBelowPrimitiveFun`, `bddAbove_taylorCoeff_hardyBelowPrimitiveFun`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_15042

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Real Complex.LocalizedHardySpace

/-- Local `Fact (0 < (1 : ℝ≥0∞))` instance for $\bigcap_{p < 1} H^p(\mathbb{D})$ and
$\bigcap_{p < 1} H^p_{[A, B]}$. -/
local instance instFactZeroLtOneENNRealHardy : Fact (0 < (1 : ℝ≥0∞)) := ⟨zero_lt_one⟩

/-- Local `Fact (0 < (1 / 2 : ℝ))` instance for $H^{1/2}(\mathbb{D})$ operators. -/
local instance instFactZeroLtHalfRealHardy : Fact (0 < (1 / 2 : ℝ)) := ⟨by norm_num⟩

private lemma ofReal_half_lt_one : ENNReal.ofReal (1 / 2 : ℝ) < 1 :=
  ENNReal.ofReal_lt_one.mpr (by norm_num)

/-! ### Section 2 Preliminaries: Polynomial Density, Borel–Carathéodory, and Baire Dichotomy -/

section Section2Preliminaries

/-- For every `0 < a ≤ ∞`, the complex linear span of the analytic monomials
`Set.range (DiskHardyFSpaceBelow.monomial a)` is dense in `DiskHardyFSpaceBelow a`. -/
theorem dense_span_monomial_diskHardyBelow (a : ℝ≥0∞) [Fact (0 < a)] :
    Dense (Submodule.span ℂ (Set.range (DiskHardyFSpaceBelow.monomial a)) :
      Set (DiskHardyFSpaceBelow a)) := fun f ↦ by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN_pow⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  set pN : ℝ := cofinalHardyExp a N
  let _ : Fact (0 < pN) := ⟨cofinalHardyExp_pos N⟩
  have hpN : ENNReal.ofReal pN < a := ofReal_cofinalHardyExp_lt N
  have hex_δ : ∀ k ≤ N, ∃ δ > 0, ∀ g : DiskHardyFSpaceBelow a,
      DiskHardyFSpaceBelow.levelDist a pN g f < δ →
        ∀ n < k, DiskHardyFSpaceBelow.levelDist a (cofinalHardyExp a n) g f ≤ ε / 3 := by
    intro k hk
    induction k with
    | zero => exact ⟨1, one_pos, fun _ _ n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
    | succ k ih =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨δ₂, hδ₂, h₂⟩ := DiskHardyFSpaceBelow.levelDist_mono (cofinalHardyExp_pos k)
        (strictMono_cofinalHardyExp.monotone (Nat.le_of_succ_le hk)) hpN (by linarith : 0 < ε / 3)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact h₁ g (hg.trans_le (min_le_left _ _)) n hlt
      · exact (h₂ g f (hg.trans_le (min_le_right _ _))).le
  obtain ⟨δ, hδ, hδ_le⟩ := hex_δ N le_rfl
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (DiskHardyFSpace.dense_span_monomial pN (f.toDiskHardy pN hpN)) δ hδ
  have hlift : ∃ P ∈ Submodule.span ℂ (Set.range (DiskHardyFSpaceBelow.monomial a)),
      P.toDiskHardy pN hpN = q := by
    refine Submodule.span_induction (p := fun y _ ↦
      ∃ P ∈ Submodule.span ℂ (Set.range (DiskHardyFSpaceBelow.monomial a)),
        P.toDiskHardy pN hpN = y) ?_ ?_ ?_ ?_ hq_mem
    · rintro _ ⟨m, rfl⟩
      exact ⟨DiskHardyFSpaceBelow.monomial a m, Submodule.subset_span ⟨m, rfl⟩,
        DiskHardyFSpaceBelow.toDiskHardy_monomial a m pN hpN⟩
    · exact ⟨0, Submodule.zero_mem _, by
        rw [← DiskHardyFSpaceBelow.toDiskHardyCLM_apply, map_zero]⟩
    · rintro x y _ _ ⟨P₁, hP₁, rfl⟩ ⟨P₂, hP₂, rfl⟩
      exact ⟨P₁ + P₂, Submodule.add_mem _ hP₁ hP₂,
        by rw [← DiskHardyFSpaceBelow.toDiskHardyCLM_apply, map_add,
          DiskHardyFSpaceBelow.toDiskHardyCLM_apply, DiskHardyFSpaceBelow.toDiskHardyCLM_apply]⟩
    · rintro c x _ ⟨P, hP, rfl⟩
      exact ⟨c • P, Submodule.smul_mem _ c hP,
        DiskHardyFSpaceBelow.toDiskHardy_smul c P pN hpN⟩
  obtain ⟨P, hP_mem, hP_eq⟩ := hlift
  have hP_pN : DiskHardyFSpaceBelow.levelDist a pN P f < δ := by
    rw [DiskHardyFSpaceBelow.levelDist_eq hpN P f, hP_eq, dist_comm]
    exact hq_dist
  refine ⟨P, hP_mem, ?_⟩
  rw [dist_comm, DiskHardyFSpaceBelow.dist_def]
  have hbound := Metric.countableSumDist_le_add_pow
    (fun n ↦ DiskHardyFSpaceBelow.levelDist a (cofinalHardyExp a n))
    (fun n x y ↦ DiskHardyFSpaceBelow.levelDist_nonneg (cofinalHardyExp a n) x y)
    (N := N) (by positivity : 0 ≤ ε / 3) P f (hδ_le P hP_pN)
  linarith

/-- For every `0 < a ≤ ∞`, the evaluation map `DiskHardyFSpaceBelow.polynomialToDiskHardyBelow a`
from complex polynomials into `DiskHardyFSpaceBelow a` ($\bigcap_{p < a} H^p(\mathbb{D})$) has
dense range. -/
theorem denseRange_polynomialToDiskHardyBelow (a : ℝ≥0∞) [Fact (0 < a)] :
    DenseRange (DiskHardyFSpaceBelow.polynomialToDiskHardyBelow a) := by
  rw [DenseRange, DiskHardyFSpaceBelow.range_polynomialToDiskHardyBelow_eq_span_monomial]
  exact dense_span_monomial_diskHardyBelow a

/-- If `f : ℂ → ℂ` is complex analytic on a neighborhood of the closed disc
`Metric.closedBall 0 R` and `0 ≤ r < R`, then
`sup_{|z| ≤ r} ‖f z‖ ≤ (2 r / (R - r)) sup_{|z| ≤ R} Re(f z) + ((R + r) / (R - r)) ‖f 0‖`. -/
theorem sSup_norm_closedBall_le_borelCaratheodory_analytic {f : ℂ → ℂ} {r R : ℝ}
    (hr0 : 0 ≤ r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (Metric.closedBall 0 R)) :
    sSup ((fun z ↦ ‖f z‖) '' Metric.closedBall 0 r) ≤
      2 * r / (R - r) * sSup ((fun z ↦ (f z).re) '' Metric.closedBall 0 R) +
        (R + r) / (R - r) * ‖f 0‖ :=
  Complex.sSup_norm_closedBall_le_borelCaratheodory hr0 hrR hf.continuousOn
    (hf.mono Metric.ball_subset_closedBall).differentiableOn

/-- For a topological vector space `V` over a nontrivially normed field `𝕜` and a family of
complex-valued maps `T : V → X → ℂ` satisfying coordinatewise continuity, a uniform positive
difference bound `‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖)` (`0 < M`), and null-sequence scaling
preserving unboundedness on `X`, the unboundedness locus
`S = {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` is either empty or both $G_\delta$
and dense in `V`. -/
theorem siskaki_variation_unbounded_dichotomy {𝕜 V X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    (T : V → X → ℂ) {M : ℝ} (hM : 0 < M)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ M * (‖T f x‖ + ‖T g x‖))
    (hscale : ∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
      ∃ lam : ℕ → 𝕜, Tendsto lam atTop (𝓝 0) ∧
        ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖)) :
    {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} = ∅ ∨
      IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} ∧
        Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} := by
  let S : Set V := {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}
  rcases Set.eq_empty_or_nonempty S with hemp | ⟨f, hf⟩
  · exact Or.inl hemp
  · refine Or.inr ⟨isGδ_setOf_not_bddAbove_norm T hcont, ?_⟩
    by_contra hnot_dense
    have hex_not_mem : ∃ g : V, g ∉ closure S := by
      by_contra hall
      push Not at hall
      exact hnot_dense hall
    obtain ⟨g, hg_not_cl⟩ := hex_not_mem
    have hg_not_S : g ∉ S := fun hgS ↦ hg_not_cl (subset_closure hgS)
    obtain ⟨M₁, hM₁⟩ := not_not.mp hg_not_S
    obtain ⟨lam, hlam_zero, hlam_unbdd⟩ := hscale f hf
    have htend : Tendsto (fun n : ℕ ↦ g + lam n • f) atTop (𝓝 g) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := g)).add (hlam_zero.smul (tendsto_const_nhds (x := f)))
    have hmem_S : ∀ n : ℕ, g + lam n • f ∈ S := fun n ⟨D, hD⟩ ↦ hlam_unbdd n <| by
      refine ⟨M * D + M * M₁, ?_⟩
      rintro _ ⟨x, rfl⟩
      have hdiff : lam n • f = (g + lam n • f) - g := (add_sub_cancel_left g (lam n • f)).symm
      calc ‖T (lam n • f) x‖
          = ‖T ((g + lam n • f) - g) x‖ := congrArg (fun v ↦ ‖T v x‖) hdiff
        _ ≤ M * (‖T (g + lam n • f) x‖ + ‖T g x‖) := hsub (g + lam n • f) g x
        _ = M * ‖T (g + lam n • f) x‖ + M * ‖T g x‖ := mul_add M _ _
        _ ≤ M * D + M * M₁ := add_le_add
            (mul_le_mul_of_nonneg_left (hD (Set.mem_range_self x)) hM.le)
            (mul_le_mul_of_nonneg_left (hM₁ (Set.mem_range_self x)) hM.le)
    exact hg_not_cl (mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem_S))

/-- For a topological vector space `V` over a nontrivially normed field `𝕜` and a family of
complex-valued maps `T : V → X → ℂ` satisfying coordinatewise continuity, subadditivity of
differences `‖T (f - g) x‖ ≤ ‖T f x‖ + ‖T g x‖`, and null-sequence scaling preserving
unboundedness on `X`, the unboundedness locus
`S = {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)}` is either empty or both $G_\delta$
and dense in `V`. -/
theorem nestoridis_thirios_unbounded_dichotomy {𝕜 V X : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul 𝕜 V]
    (T : V → X → ℂ)
    (hcont : ∀ x : X, Continuous fun f : V ↦ T f x)
    (hsub : ∀ f g : V, ∀ x : X, ‖T (f - g) x‖ ≤ ‖T f x‖ + ‖T g x‖)
    (hscale : ∀ f : V, ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖) →
      ∃ lam : ℕ → 𝕜, Tendsto lam atTop (𝓝 0) ∧
        ∀ n : ℕ, ¬ BddAbove (Set.range fun x : X ↦ ‖T (lam n • f) x‖)) :
    {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} = ∅ ∨
      IsGδ {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} ∧
        Dense {f : V | ¬ BddAbove (Set.range fun x : X ↦ ‖T f x‖)} :=
  siskaki_variation_unbounded_dichotomy T one_pos hcont
    (fun f g x ↦ by simpa only [one_mul] using hsub f g x) hscale

end Section2Preliminaries

private lemma isGδ_and_dense_unbounded_of_clm {V : Type*} [AddCommGroup V] [Module ℂ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℂ V]
    (t : ℕ → V →L[ℂ] ℂ) {w : V}
    (hw : ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k w‖)) :
    IsGδ { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k f‖) } ∧
      Dense { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k f‖) } := by
  refine (nestoridis_thirios_unbounded_dichotomy (𝕜 := ℂ) (fun f k ↦ t k f)
    (fun k ↦ (t k).continuous)
    (fun f g k ↦ by rw [map_sub]; exact norm_sub_le _ _)
    (fun f hf ↦ ⟨fun n ↦ (1 / 2 : ℂ) ^ n,
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num),
      fun n ⟨C, hC⟩ ↦ hf ⟨(2 : ℝ) ^ n * C, ?_⟩⟩)).resolve_left
    (fun hemp ↦ by
      have hmem : w ∈ { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k f‖) } := hw
      rw [hemp] at hmem; exact hmem)
  rintro _ ⟨k, rfl⟩
  have hmem := hC (Set.mem_range_self k)
  rw [map_smul, smul_eq_mul, norm_mul, norm_pow, norm_div, norm_one,
    Complex.norm_ofNat] at hmem
  calc ‖t k f‖ = (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * ‖t k f‖) := by
        rw [← mul_assoc, ← mul_pow, mul_one_div_cancel (by positivity), one_pow, one_mul]
    _ ≤ (2 : ℝ) ^ n * C := mul_le_mul_of_nonneg_left hmem (by positivity)

private lemma unbounded_subset_deriv_of_shift {V : Type*} (eval : V → ℂ → ℂ)
    (t : ℕ → V → ℂ)
    (hshift : ∀ (f : V) (k n : ℕ),
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0 =
        (((k + n).descFactorial n : ℕ) : ℂ) * t (k + n) f)
    (n : ℕ) :
    { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k f‖) } ⊆
      { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) } := by
  intro f hf ⟨C, hC⟩
  apply hf
  let C₀ : ℝ := ∑ j ∈ Finset.range n, ‖t j f‖
  refine ⟨max C C₀, ?_⟩
  rintro _ ⟨m, rfl⟩
  by_cases hm : m < n
  · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (t j f))
      (Finset.mem_range.mpr hm)).trans (le_max_right _ _)
  · have hnm : n ≤ m := not_lt.mp hm
    let k : ℕ := m - n
    have hk : k + n = m := Nat.sub_add_cancel hnm
    have hdesc : (1 : ℝ) ≤ (((k + n).descFactorial n : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr (Nat.le_add_left n k)
    have hle : ‖t m f‖ ≤
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖ := by
      rw [← hk, hshift f k n, norm_mul, Complex.norm_natCast]
      exact le_mul_of_one_le_left (norm_nonneg _) hdesc
    exact (hle.trans (hC (Set.mem_range_self k))).trans (le_max_left _ _)

private lemma isGδ_deriv_unbounded_of_shift {V : Type*} [AddCommMonoid V] [Module ℂ V]
    [TopologicalSpace V] (eval : V → ℂ → ℂ) (t : ℕ → V →L[ℂ] ℂ)
    (hshift : ∀ (f : V) (k n : ℕ),
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0 =
        (((k + n).descFactorial n : ℕ) : ℂ) * t (k + n) f)
    (n : ℕ) :
    IsGδ { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) } := by
  refine isGδ_setOf_not_bddAbove_norm
    (fun f k ↦ ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0)
    fun k ↦ ?_
  have hfun : (fun f : V ↦
        ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0) =
      fun f : V ↦ (((k + n).descFactorial n : ℕ) : ℂ) * t (k + n) f :=
    funext fun f ↦ hshift f k n
  rw [hfun]
  exact continuous_const.mul (t (k + n)).continuous

private lemma isGδ_and_dense_iInter_deriv_of_shift {V : Type*} [AddCommMonoid V] [Module ℂ V]
    [TopologicalSpace V] [BaireSpace V]
    (eval : V → ℂ → ℂ) (t : ℕ → V →L[ℂ] ℂ)
    (hshift : ∀ (f : V) (k n : ℕ),
      ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0 =
        (((k + n).descFactorial n : ℕ) : ℂ) * t (k + n) f)
    (hdense_base : Dense { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖t k f‖) }) :
    IsGδ (⋂ n : ℕ, { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) }) ∧
      Dense (⋂ n : ℕ, { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) }) := by
  have hGδ : ∀ n : ℕ, IsGδ { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) } :=
    fun n ↦ isGδ_deriv_unbounded_of_shift eval t hshift n
  have hD : ∀ n : ℕ, Dense { f : V | ¬ BddAbove (Set.range fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n (eval f)) 0‖) } :=
    fun n ↦ hdense_base.mono (unbounded_subset_deriv_of_shift eval (fun k f ↦ t k f) hshift n)
  exact ⟨IsGδ.iInter hGδ, dense_iInter_of_Gδ hGδ hD⟩

/-! ### Section 1: Smirnov's Witness across Sub-Unit and Localized Hardy Spaces -/

section SmirnovInstances

/-- Smirnov's witness $f(z) = (1 - z)^{-1}(-\log(1 - z))$ bundled in
`DiskHardyFSpaceBelow 1` ($\bigcap_{p < 1} H^p(\mathbb{D})$). -/
noncomputable def smirnovHardyBelow : DiskHardyFSpaceBelow 1 :=
  DiskHardyFSpaceBelow.mkOfDifferentiableOn smirnovFun differentiableOn_smirnovFun
    fun p hp hp1 ↦ smirnovFun_satisfiesHardyBound p hp (ENNReal.ofReal_lt_one.mp hp1)

@[simp]
theorem smirnovHardyBelow_apply_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    smirnovHardyBelow z = smirnovFun z :=
  DiskHardyFSpaceBelow.mkOfDifferentiableOn_apply_of_mem differentiableOn_smirnovFun _ hz

@[simp]
theorem smirnovHardyBelow_apply_of_notMem {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    smirnovHardyBelow z = 0 :=
  DiskHardyFSpaceBelow.mkOfDifferentiableOn_apply_of_notMem differentiableOn_smirnovFun _ hz

/-- Levelwise identification of `smirnovHardyBelow` with `smirnovHardy p hp1` for `0 < p < 1`. -/
theorem toDiskHardy_smirnovHardyBelow (p : ℝ) [Fact (0 < p)] (hp1 : ENNReal.ofReal p < 1) :
    smirnovHardyBelow.toDiskHardy p hp1 = smirnovHardy p (ENNReal.ofReal_lt_one.mp hp1) :=
  DiskHardyFSpace.ext fun z hz ↦ by
    rw [DiskHardyFSpaceBelow.toDiskHardy_apply, smirnovHardyBelow_apply_of_mem hz,
      smirnovHardy_apply_of_mem p (ENNReal.ofReal_lt_one.mp hp1) hz]

private lemma taylorCoeffCLM_below_eq_toDiskHardy {a : ℝ≥0∞} [Fact (0 < a)]
    (f : DiskHardyFSpaceBelow a) (p : ℝ) [Fact (0 < p)] (hpa : ENNReal.ofReal p < a) (n : ℕ) :
    DiskHardyFSpaceBelow.taylorCoeffCLM a n f =
      DiskHardyFSpace.taylorCoeffCLM p n (f.toDiskHardy p hpa) := by
  have hev : (f : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] (f.toDiskHardy p hpa : ℂ → ℂ) :=
    Filter.Eventually.of_forall fun z ↦ (DiskHardyFSpaceBelow.toDiskHardy_apply f p hpa z).symm
  rw [DiskHardyFSpaceBelow.taylorCoeffCLM_eq_iteratedDeriv,
    DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n]

/-- The `n`-th Taylor coefficient of `smirnovHardyBelow` equals the `n`-th harmonic number
`∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹`. -/
theorem taylorCoeffCLM_smirnovHardyBelow (n : ℕ) :
    DiskHardyFSpaceBelow.taylorCoeffCLM 1 n smirnovHardyBelow =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
  rw [taylorCoeffCLM_below_eq_toDiskHardy smirnovHardyBelow (1 / 2) ofReal_half_lt_one n,
    toDiskHardy_smirnovHardyBelow (1 / 2) ofReal_half_lt_one,
    taylorCoeffCLM_smirnovHardy]

/-- The Taylor coefficients of `smirnovHardyBelow` are unbounded. -/
theorem not_bddAbove_taylorCoeffCLM_smirnovHardyBelow :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖DiskHardyFSpaceBelow.taylorCoeffCLM 1 n smirnovHardyBelow‖) := by
  simpa only [taylorCoeffCLM_smirnovHardyBelow] using not_bddAbove_taylorCoeff_smirnovFun

/-- Smirnov's witness bundled in the localized Hardy space
`LocalizedHardySpace (ENNReal.ofReal p) A B` for `0 < p < 1` and `A < B`. -/
noncomputable def smirnovLocalizedHardy (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (hp1 : p < 1) :
    LocalizedHardySpace (ENNReal.ofReal p) A B :=
  LocalizedHardySpace.ofDiskHardy p A B (smirnovHardy p hp1)

/-- Definitional formula for `smirnovLocalizedHardy`. -/
theorem smirnovLocalizedHardy_def (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] (hp1 : p < 1) :
    smirnovLocalizedHardy p A B hp1 = LocalizedHardySpace.ofDiskHardy p A B (smirnovHardy p hp1) :=
  Eq.refl _

@[simp]
theorem smirnovLocalizedHardy_apply_of_mem (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hp1 : p < 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    smirnovLocalizedHardy p A B hp1 z = smirnovFun z := by
  rw [smirnovLocalizedHardy_def, LocalizedHardySpace.ofDiskHardy_apply,
    smirnovHardy_apply_of_mem p hp1 hz]

@[simp]
theorem smirnovLocalizedHardy_apply_of_notMem (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hp1 : p < 1) {z : ℂ} (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    smirnovLocalizedHardy p A B hp1 z = 0 :=
  (smirnovLocalizedHardy p A B hp1).eq_zero_of_notMem hz

/-- The `n`-th Taylor coefficient of `smirnovLocalizedHardy p A B hp1` is the `n`-th harmonic
number `∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹`. -/
theorem taylorCoeffCLM_smirnovLocalizedHardy (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hp1 : p < 1) (n : ℕ) :
    LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B n
        (smirnovLocalizedHardy p A B hp1) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
  have hev : (smirnovLocalizedHardy p A B hp1 : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)] smirnovHardy p hp1 :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      fun z hz ↦ by
        rw [smirnovLocalizedHardy_apply_of_mem p A B hp1 hz, smirnovHardy_apply_of_mem p hp1 hz]
  rw [LocalizedHardySpace.taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n,
    ← DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_smirnovHardy]

/-- The Taylor coefficients of `smirnovLocalizedHardy p A B hp1` are unbounded. -/
theorem not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardy (p A B : ℝ) [Fact (0 < p)]
    [Fact (A < B)] (hp1 : p < 1) :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B n
        (smirnovLocalizedHardy p A B hp1)‖) := by
  simpa only [taylorCoeffCLM_smirnovLocalizedHardy] using not_bddAbove_taylorCoeff_smirnovFun

private lemma radialArcPoint_mem_ball_local {r : ℝ} (hr : r ∈ Set.Ico (0 : ℝ) 1) (θ : ℝ) :
    (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
    mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  exact hr.2

/-- Smirnov's witness bundled in the localized intersection Hardy space
`LocalizedHardySpaceBelow 1 A B` ($\bigcap_{p < 1} H^p_{[A, B]}$) for `A < B`. -/
noncomputable def smirnovLocalizedHardyBelow (A B : ℝ) [Fact (A < B)] :
    LocalizedHardySpaceBelow 1 A B :=
  LocalizedHardySpaceBelow.mkOfDifferentiableOn smirnovFun differentiableOn_smirnovFun
    fun p hp hp1 ↦ by
      let _ : Fact (0 < p) := ⟨hp⟩
      have hp1' : p < 1 := ENNReal.ofReal_lt_one.mp hp1
      have hbd := (smirnovLocalizedHardy p A B hp1').hardyBound
      rw [LocalizedHardySpace.satisfiesBound_of_ne_top_iff ENNReal.ofReal_ne_top] at hbd ⊢
      rcases hbd with ⟨M, hM⟩
      refine ⟨M, fun r hr ↦ ?_⟩
      have hcongr :
          (fun θ : ℝ ↦ ‖smirnovFun ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^
            (ENNReal.ofReal p).toReal) =
          fun θ : ℝ ↦ ‖smirnovLocalizedHardy p A B hp1'
            ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ (ENNReal.ofReal p).toReal :=
        funext fun θ ↦ by
          rw [smirnovLocalizedHardy_apply_of_mem p A B hp1' (radialArcPoint_mem_ball_local hr θ)]
      simpa only [arcMean_def, hcongr] using hM r hr

@[simp]
theorem smirnovLocalizedHardyBelow_apply_of_mem (A B : ℝ) [Fact (A < B)] {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    smirnovLocalizedHardyBelow A B z = smirnovFun z :=
  LocalizedHardySpaceBelow.mkOfDifferentiableOn_apply_of_mem differentiableOn_smirnovFun _ hz

@[simp]
theorem smirnovLocalizedHardyBelow_apply_of_notMem (A B : ℝ) [Fact (A < B)] {z : ℂ}
    (hz : z ∉ Metric.ball (0 : ℂ) 1) :
    smirnovLocalizedHardyBelow A B z = 0 :=
  LocalizedHardySpaceBelow.mkOfDifferentiableOn_apply_of_notMem differentiableOn_smirnovFun _ hz

/-- Levelwise identification of `smirnovLocalizedHardyBelow A B` with
`smirnovLocalizedHardy p A B` for `0 < p < 1`. -/
theorem toLocalizedHardy_smirnovLocalizedHardyBelow (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (hp1 : ENNReal.ofReal p < 1) :
    (smirnovLocalizedHardyBelow A B).toLocalizedHardy p hp1 =
      smirnovLocalizedHardy p A B (ENNReal.ofReal_lt_one.mp hp1) :=
  LocalizedHardySpace.ext fun z hz ↦ by
    rw [LocalizedHardySpaceBelow.toLocalizedHardy_apply,
      smirnovLocalizedHardyBelow_apply_of_mem A B hz,
      smirnovLocalizedHardy_apply_of_mem p A B (ENNReal.ofReal_lt_one.mp hp1) hz]

/-- The `n`-th Taylor coefficient of `smirnovLocalizedHardyBelow A B` is the `n`-th harmonic
number `∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹`. -/
theorem taylorCoeffCLM_smirnovLocalizedHardyBelow (A B : ℝ) [Fact (A < B)] (n : ℕ) :
    LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B n (smirnovLocalizedHardyBelow A B) =
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹ := by
  have hev : (smirnovLocalizedHardyBelow A B : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      smirnovHardyBelow :=
    Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      fun z hz ↦ by
        rw [smirnovLocalizedHardyBelow_apply_of_mem A B hz, smirnovHardyBelow_apply_of_mem hz]
  rw [LocalizedHardySpaceBelow.taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq n,
    ← DiskHardyFSpaceBelow.taylorCoeffCLM_eq_iteratedDeriv, taylorCoeffCLM_smirnovHardyBelow]

/-- The Taylor coefficients of `smirnovLocalizedHardyBelow A B` are unbounded. -/
theorem not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardyBelow (A B : ℝ) [Fact (A < B)] :
    ¬ BddAbove (Set.range fun n : ℕ ↦
      ‖LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B n (smirnovLocalizedHardyBelow A B)‖) := by
  simpa only [taylorCoeffCLM_smirnovLocalizedHardyBelow] using not_bddAbove_taylorCoeff_smirnovFun

end SmirnovInstances

/-! ### Section 2: Theorem 3.1 — Unbounded Taylor Coefficients in $\bigcap_{p < 1} H^p$ -/

section Theorem31

/-- The set $\mathcal{A} = \{f \in \bigcap_{p < 1} H^p(\mathbb{D}) : \beta(f) \notin \ell^\infty\}$
of functions in `DiskHardyFSpaceBelow 1` with unbounded Taylor coefficient sequence. -/
def hardyBelowUnboundedTaylorSet : Set (DiskHardyFSpaceBelow 1) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpaceBelow.taylorCoeffCLM 1 k f‖) }

/-- Definitional expansion of `hardyBelowUnboundedTaylorSet`. -/
theorem hardyBelowUnboundedTaylorSet_def :
    hardyBelowUnboundedTaylorSet =
      { f : DiskHardyFSpaceBelow 1 |
        ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpaceBelow.taylorCoeffCLM 1 k f‖) } :=
  Eq.refl _

@[simp, grind =]
theorem mem_hardyBelowUnboundedTaylorSet_iff {f : DiskHardyFSpaceBelow 1} :
    f ∈ hardyBelowUnboundedTaylorSet ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpaceBelow.taylorCoeffCLM 1 k f‖) :=
  ⟨id, id⟩

/-- `smirnovHardyBelow` belongs to `hardyBelowUnboundedTaylorSet` ($\mathcal{A} \neq \emptyset$). -/
theorem smirnovHardyBelow_mem_hardyBelowUnboundedTaylorSet :
    smirnovHardyBelow ∈ hardyBelowUnboundedTaylorSet :=
  not_bddAbove_taylorCoeffCLM_smirnovHardyBelow

/-- The `k`-th Taylor coefficient of the polynomial embedding `polynomialToDiskHardyBelow 1 P`
is `P.coeff k`. -/
@[simp, grind =]
theorem taylorCoeffCLM_polynomialToDiskHardyBelow (k : ℕ) (P : Polynomial ℂ) :
    DiskHardyFSpaceBelow.taylorCoeffCLM 1 k
        (DiskHardyFSpaceBelow.polynomialToDiskHardyBelow 1 P) =
      P.coeff k := by
  have hev : (DiskHardyFSpaceBelow.polynomialToDiskHardyBelow 1 P : ℂ → ℂ) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ ∑ m ∈ P.support, P.coeff m * z ^ m := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)] with z hz
    rw [DiskHardyFSpaceBelow.polynomialToDiskHardyBelow_apply_of_mem 1 P hz,
      Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [DiskHardyFSpaceBelow.taylorCoeffCLM_eq_iteratedDeriv, hev.iteratedDeriv_eq k,
    iteratedDeriv_fun_sum (fun m _ ↦ by fun_prop)]
  have hsum : ∑ m ∈ P.support, iteratedDeriv k (fun z : ℂ ↦ P.coeff m * z ^ m) 0 =
      P.coeff k * (k.factorial : ℂ) := by
    have hterm : ∀ m ∈ P.support, iteratedDeriv k (fun z : ℂ ↦ P.coeff m * z ^ m) 0 =
        if m = k then P.coeff k * (k.factorial : ℂ) else 0 := fun m _ ↦ by
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      by_cases hmk : m = k
      · subst hmk; simp
      · simp [hmk, Ne.symm hmk]
    rw [Finset.sum_congr rfl hterm]
    by_cases hk : k ∈ P.support
    · simp [hk]
    · have h0 : P.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [h0]
  rw [hsum]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk0]

/-- Adding a polynomial preserves membership in `hardyBelowUnboundedTaylorSet`:
if $f \in \mathcal{A}$ and $P \in \mathbb{C}[X]$, then $f + P \in \mathcal{A}$. -/
theorem add_polynomial_mem_hardyBelowUnboundedTaylorSet {f : DiskHardyFSpaceBelow 1}
    (hf : f ∈ hardyBelowUnboundedTaylorSet) (P : Polynomial ℂ) :
    f + DiskHardyFSpaceBelow.polynomialToDiskHardyBelow 1 P ∈ hardyBelowUnboundedTaylorSet := by
  intro ⟨C, hC⟩
  apply hf
  let C₀ : ℝ := ∑ j ∈ Finset.range (P.natDegree + 1), ‖DiskHardyFSpaceBelow.taylorCoeffCLM 1 j f‖
  refine ⟨max C C₀, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < P.natDegree + 1
  · exact (Finset.single_le_sum
      (fun j _ ↦ norm_nonneg (DiskHardyFSpaceBelow.taylorCoeffCLM 1 j f))
      (Finset.mem_range.mpr hk)).trans (le_max_right _ _)
  · have hdeg : P.natDegree < k := Nat.lt_of_succ_le (not_lt.mp hk)
    have hp0 : P.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
    have hmem := hC (Set.mem_range_self k)
    rw [map_add, taylorCoeffCLM_polynomialToDiskHardyBelow, hp0, add_zero] at hmem
    exact hmem.trans (le_max_left _ _)

/-- `hardyBelowUnboundedTaylorSet` ($\mathcal{A}$) is a $G_\delta$ subset of
`DiskHardyFSpaceBelow 1`. -/
theorem isGδ_hardyBelowUnboundedTaylorSet : IsGδ hardyBelowUnboundedTaylorSet :=
  isGδ_setOf_not_bddAbove_norm
    (fun f k ↦ DiskHardyFSpaceBelow.taylorCoeffCLM 1 k f)
    (fun k ↦ (DiskHardyFSpaceBelow.taylorCoeffCLM 1 k).continuous)

/-- `hardyBelowUnboundedTaylorSet` ($\mathcal{A}$) is dense in `DiskHardyFSpaceBelow 1`,
proved by translating `smirnovHardyBelow` by the dense subspace of complex polynomials. -/
theorem dense_hardyBelowUnboundedTaylorSet : Dense hardyBelowUnboundedTaylorSet := fun g ↦ by
  have hg_diff : g - smirnovHardyBelow ∈
      closure (Set.range (DiskHardyFSpaceBelow.polynomialToDiskHardyBelow 1)) :=
    denseRange_polynomialToDiskHardyBelow 1 (g - smirnovHardyBelow)
  have hcont : Continuous (fun h : DiskHardyFSpaceBelow 1 ↦ smirnovHardyBelow + h) :=
    continuous_const.add continuous_id
  have himg : g ∈ closure ((fun h ↦ smirnovHardyBelow + h) ''
      Set.range (DiskHardyFSpaceBelow.polynomialToDiskHardyBelow 1)) :=
    image_closure_subset_closure_image hcont
      ⟨g - smirnovHardyBelow, hg_diff, add_sub_cancel _ _⟩
  refine closure_mono ?_ himg
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
  exact add_polynomial_mem_hardyBelowUnboundedTaylorSet
    smirnovHardyBelow_mem_hardyBelowUnboundedTaylorSet P

/-- The set $\mathcal{A} = \{f \in \bigcap_{p < 1} H^p(\mathbb{D}) :
\beta(f) \notin \ell^\infty\}$ (`hardyBelowUnboundedTaylorSet`) is both $G_\delta$ and dense in
`DiskHardyFSpaceBelow 1`. -/
theorem isGδ_and_dense_hardyBelowUnboundedTaylorSet :
    IsGδ hardyBelowUnboundedTaylorSet ∧ Dense hardyBelowUnboundedTaylorSet :=
  ⟨isGδ_hardyBelowUnboundedTaylorSet, dense_hardyBelowUnboundedTaylorSet⟩

end Theorem31

/-! ### Section 3: Theorem 3.2 — Higher Derivatives and Simultaneous Baire Intersection -/

section Theorem32

/-- The set $\mathcal{C}_n = \{f \in \bigcap_{p < 1} H^p(\mathbb{D}) :
\beta(f^{(n)}) \notin \ell^\infty\}$ of functions in `DiskHardyFSpaceBelow 1` whose $n$-th
derivative has unbounded Taylor coefficients. -/
def hardyBelowDerivUnboundedTaylorSet (n : ℕ) : Set (DiskHardyFSpaceBelow 1) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) }

/-- Definitional expansion of `hardyBelowDerivUnboundedTaylorSet`. -/
theorem hardyBelowDerivUnboundedTaylorSet_def (n : ℕ) :
    hardyBelowDerivUnboundedTaylorSet n =
      { f : DiskHardyFSpaceBelow 1 |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) } :=
  Eq.refl _

@[simp, grind =]
theorem mem_hardyBelowDerivUnboundedTaylorSet_iff {n : ℕ} {f : DiskHardyFSpaceBelow 1} :
    f ∈ hardyBelowDerivUnboundedTaylorSet n ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) :=
  ⟨id, id⟩

/-- At order $n = 0$, `hardyBelowDerivUnboundedTaylorSet 0` coincides with
`hardyBelowUnboundedTaylorSet`. -/
theorem hardyBelowDerivUnboundedTaylorSet_zero :
    hardyBelowDerivUnboundedTaylorSet 0 = hardyBelowUnboundedTaylorSet := by
  ext f; simp [DiskHardyFSpaceBelow.taylorCoeffCLM_eq_iteratedDeriv]

/-- Inclusion $\mathcal{A} \subseteq \mathcal{C}_n$ for every $n \in \mathbb{N}$. -/
theorem hardyBelowUnboundedTaylorSet_subset_deriv (n : ℕ) :
    hardyBelowUnboundedTaylorSet ⊆ hardyBelowDerivUnboundedTaylorSet n :=
  unbounded_subset_deriv_of_shift (fun f : DiskHardyFSpaceBelow 1 ↦ (f : ℂ → ℂ))
    (fun k f ↦ DiskHardyFSpaceBelow.taylorCoeffCLM 1 k f)
    (fun f k n ↦ DiskHardyFSpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n

/-- `hardyBelowDerivUnboundedTaylorSet n` ($\mathcal{C}_n$) is $G_\delta$ in
`DiskHardyFSpaceBelow 1`. -/
theorem isGδ_hardyBelowDerivUnboundedTaylorSet (n : ℕ) :
    IsGδ (hardyBelowDerivUnboundedTaylorSet n) :=
  isGδ_deriv_unbounded_of_shift (fun f : DiskHardyFSpaceBelow 1 ↦ (f : ℂ → ℂ))
    (fun k ↦ DiskHardyFSpaceBelow.taylorCoeffCLM 1 k)
    (fun f k n ↦ DiskHardyFSpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n

/-- `hardyBelowDerivUnboundedTaylorSet n` ($\mathcal{C}_n$) is dense in
`DiskHardyFSpaceBelow 1`. -/
theorem dense_hardyBelowDerivUnboundedTaylorSet (n : ℕ) :
    Dense (hardyBelowDerivUnboundedTaylorSet n) :=
  dense_hardyBelowUnboundedTaylorSet.mono (hardyBelowUnboundedTaylorSet_subset_deriv n)

/-- For every $n \in \mathbb{N}$, `hardyBelowDerivUnboundedTaylorSet n` ($\mathcal{C}_n$) is both
$G_\delta$ and dense in `DiskHardyFSpaceBelow 1`. -/
theorem isGδ_and_dense_hardyBelowDerivUnboundedTaylorSet (n : ℕ) :
    IsGδ (hardyBelowDerivUnboundedTaylorSet n) ∧ Dense (hardyBelowDerivUnboundedTaylorSet n) :=
  ⟨isGδ_hardyBelowDerivUnboundedTaylorSet n, dense_hardyBelowDerivUnboundedTaylorSet n⟩

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \mathcal{C}_n$ is $G_\delta$ in
`DiskHardyFSpaceBelow 1`. -/
theorem isGδ_iInter_hardyBelowDerivUnboundedTaylorSet :
    IsGδ (⋂ n : ℕ, hardyBelowDerivUnboundedTaylorSet n) :=
  IsGδ.iInter isGδ_hardyBelowDerivUnboundedTaylorSet

/-- Simultaneous Baire-category genericity: $\bigcap_{n \in \mathbb{N}} \mathcal{C}_n$ is dense
in `DiskHardyFSpaceBelow 1`. -/
theorem dense_iInter_hardyBelowDerivUnboundedTaylorSet :
    Dense (⋂ n : ℕ, hardyBelowDerivUnboundedTaylorSet n) :=
  dense_iInter_of_Gδ isGδ_hardyBelowDerivUnboundedTaylorSet dense_hardyBelowDerivUnboundedTaylorSet

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \mathcal{C}_n$ is nonempty in
`DiskHardyFSpaceBelow 1`. -/
theorem nonempty_iInter_hardyBelowDerivUnboundedTaylorSet :
    (⋂ n : ℕ, hardyBelowDerivUnboundedTaylorSet n).Nonempty :=
  dense_iInter_hardyBelowDerivUnboundedTaylorSet.nonempty

end Theorem32

/-! ### Section 4: Remark 3.3 — Individual $H^p$ and Localized Spaces -/

section Remark33Hardy

/-- The set $\{f \in H^p(\mathbb{D}) : \beta(f) \notin \ell^\infty\}$ on `DiskHardyFSpace p`. -/
def hardyUnboundedTaylorSet (p : ℝ) [Fact (0 < p)] : Set (DiskHardyFSpace p) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpace.taylorCoeffCLM p k f‖) }

/-- Definitional expansion of `hardyUnboundedTaylorSet`. -/
theorem hardyUnboundedTaylorSet_def (p : ℝ) [Fact (0 < p)] :
    hardyUnboundedTaylorSet p =
      { f : DiskHardyFSpace p |
        ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpace.taylorCoeffCLM p k f‖) } :=
  Eq.refl _

@[simp, grind =]
theorem mem_hardyUnboundedTaylorSet_iff {p : ℝ} [Fact (0 < p)] {f : DiskHardyFSpace p} :
    f ∈ hardyUnboundedTaylorSet p ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦ ‖DiskHardyFSpace.taylorCoeffCLM p k f‖) :=
  ⟨id, id⟩

/-- The set $\{f \in H^p(\mathbb{D}) : \beta(f^{(n)}) \notin \ell^\infty\}$ on
`DiskHardyFSpace p`. -/
def hardyDerivUnboundedTaylorSet (p : ℝ) (n : ℕ) : Set (DiskHardyFSpace p) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) }

/-- Definitional expansion of `hardyDerivUnboundedTaylorSet`. -/
theorem hardyDerivUnboundedTaylorSet_def (p : ℝ) (n : ℕ) :
    hardyDerivUnboundedTaylorSet p n =
      { f : DiskHardyFSpace p |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) } :=
  Eq.refl _

@[simp, grind =]
theorem mem_hardyDerivUnboundedTaylorSet_iff {p : ℝ} {n : ℕ} {f : DiskHardyFSpace p} :
    f ∈ hardyDerivUnboundedTaylorSet p n ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) :=
  ⟨id, id⟩

/-- At order $n = 0$, `hardyDerivUnboundedTaylorSet p 0` equals `hardyUnboundedTaylorSet p`. -/
theorem hardyDerivUnboundedTaylorSet_zero (p : ℝ) [Fact (0 < p)] :
    hardyDerivUnboundedTaylorSet p 0 = hardyUnboundedTaylorSet p := by
  ext f; simp [DiskHardyFSpace.taylorCoeffCLM_eq_iteratedDeriv]

/-- Inclusion `{f ∈ H^p : β(f) ∉ ℓ^∞} ⊆ {f ∈ H^p : β(f^{(n)}) ∉ ℓ^∞}` for all `n : ℕ`. -/
theorem hardyUnboundedTaylorSet_subset_deriv (p : ℝ) [Fact (0 < p)] (n : ℕ) :
    hardyUnboundedTaylorSet p ⊆ hardyDerivUnboundedTaylorSet p n :=
  unbounded_subset_deriv_of_shift (fun f : DiskHardyFSpace p ↦ (f : ℂ → ℂ))
    (fun k f ↦ DiskHardyFSpace.taylorCoeffCLM p k f)
    (fun f k n ↦ DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n

/-- For every `0 < p < 1`, `hardyUnboundedTaylorSet p` is both $G_\delta$ and dense in
`DiskHardyFSpace p`. -/
theorem isGδ_and_dense_hardyUnboundedTaylorSet {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    IsGδ (hardyUnboundedTaylorSet p) ∧ Dense (hardyUnboundedTaylorSet p) :=
  isGδ_and_dense_unbounded_of_clm (DiskHardyFSpace.taylorCoeffCLM p)
    (not_bddAbove_taylorCoeffCLM_smirnovHardy p hp1)

/-- For every `0 < p < 1` and `n : ℕ`, `hardyDerivUnboundedTaylorSet p n` is both $G_\delta$
and dense in `DiskHardyFSpace p`. -/
theorem isGδ_and_dense_hardyDerivUnboundedTaylorSet {p : ℝ} [Fact (0 < p)] (hp1 : p < 1)
    (n : ℕ) :
    IsGδ (hardyDerivUnboundedTaylorSet p n) ∧ Dense (hardyDerivUnboundedTaylorSet p n) :=
  ⟨isGδ_deriv_unbounded_of_shift (fun f : DiskHardyFSpace p ↦ (f : ℂ → ℂ))
      (DiskHardyFSpace.taylorCoeffCLM p)
      (fun f k n ↦ DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n,
    (isGδ_and_dense_hardyUnboundedTaylorSet hp1).2.mono
      (hardyUnboundedTaylorSet_subset_deriv p n)⟩

/-- Simultaneous Baire-category genericity in `DiskHardyFSpace p` ($0 < p < 1$): the countable
intersection $\bigcap_{n \in \mathbb{N}} \{f \in H^p(\mathbb{D}) : \beta(f^{(n)}) \notin
\ell^\infty\}$ is both $G_\delta$ and dense. -/
theorem isGδ_and_dense_iInter_hardyDerivUnboundedTaylorSet {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    IsGδ (⋂ n : ℕ, hardyDerivUnboundedTaylorSet p n) ∧
      Dense (⋂ n : ℕ, hardyDerivUnboundedTaylorSet p n) :=
  isGδ_and_dense_iInter_deriv_of_shift (fun f : DiskHardyFSpace p ↦ (f : ℂ → ℂ))
    (DiskHardyFSpace.taylorCoeffCLM p)
    (fun f k n ↦ DiskHardyFSpace.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n)
    (isGδ_and_dense_hardyUnboundedTaylorSet hp1).2

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \{f \in H^p(\mathbb{D}) :
\beta(f^{(n)}) \notin \ell^\infty\}$ is nonempty for `0 < p < 1`. -/
theorem nonempty_iInter_hardyDerivUnboundedTaylorSet {p : ℝ} [Fact (0 < p)] (hp1 : p < 1) :
    (⋂ n : ℕ, hardyDerivUnboundedTaylorSet p n).Nonempty :=
  (isGδ_and_dense_iInter_hardyDerivUnboundedTaylorSet hp1).2.nonempty

end Remark33Hardy

section Remark33LocalizedHardy

private lemma localizedHardy_iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM
    {p : ℝ≥0∞} {A B : ℝ} [Fact (0 < p)] [Fact (A < B)]
    (f : LocalizedHardySpace p A B) (k n : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0 =
      (((k + n).descFactorial n : ℕ) : ℂ) * LocalizedHardySpace.taylorCoeffCLM p A B (k + n) f := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
    ← iteratedDeriv_eq_iterate, LocalizedHardySpace.taylorCoeffCLM_eq_iteratedDeriv]
  have hk0 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hkn0 : ((k + n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
  have hfac : (((k + n).descFactorial n : ℕ) : ℂ) * (k.factorial : ℂ) =
      ((k + n).factorial : ℂ) := by
    have h := Nat.factorial_mul_descFactorial (n := k + n) (k := n) (Nat.le_add_left n k)
    rw [Nat.add_sub_cancel, mul_comm] at h; exact_mod_cast h
  calc ((k.factorial : ℂ)⁻¹) * iteratedDeriv (k + n) f 0
      = (((k + n).descFactorial n : ℕ) : ℂ) * ((k + n).factorial : ℂ)⁻¹ *
          iteratedDeriv (k + n) f 0 := by rw [← hfac]; field_simp [hk0, hkn0]
    _ = (((k + n).descFactorial n : ℕ) : ℂ) *
          (((k + n).factorial : ℂ)⁻¹ * iteratedDeriv (k + n) f 0) := by ring

/-- The set $\{f \in H^p_{[A, B]} : \beta(f) \notin \ell^\infty\}$ on
`LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
def localizedHardyUnboundedTaylorSet (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    Set (LocalizedHardySpace (ENNReal.ofReal p) A B) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B k f‖) }

/-- Definitional expansion of `localizedHardyUnboundedTaylorSet`. -/
theorem localizedHardyUnboundedTaylorSet_def (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    localizedHardyUnboundedTaylorSet p A B =
      { f : LocalizedHardySpace (ENNReal.ofReal p) A B |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B k f‖) } := Eq.refl _

@[simp, grind =]
theorem mem_localizedHardyUnboundedTaylorSet_iff {p A B : ℝ} [Fact (0 < p)] [Fact (A < B)]
    {f : LocalizedHardySpace (ENNReal.ofReal p) A B} :
    f ∈ localizedHardyUnboundedTaylorSet p A B ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B k f‖) := ⟨id, id⟩

/-- The set $\{f \in H^p_{[A, B]} : \beta(f^{(n)}) \notin \ell^\infty\}$ on
`LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
def localizedHardyDerivUnboundedTaylorSet (p A B : ℝ) (n : ℕ) :
    Set (LocalizedHardySpace (ENNReal.ofReal p) A B) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) }

/-- Definitional expansion of `localizedHardyDerivUnboundedTaylorSet`. -/
theorem localizedHardyDerivUnboundedTaylorSet_def (p A B : ℝ) (n : ℕ) :
    localizedHardyDerivUnboundedTaylorSet p A B n =
      { f : LocalizedHardySpace (ENNReal.ofReal p) A B |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) } := Eq.refl _

@[simp, grind =]
theorem mem_localizedHardyDerivUnboundedTaylorSet_iff {p A B : ℝ} {n : ℕ}
    {f : LocalizedHardySpace (ENNReal.ofReal p) A B} :
    f ∈ localizedHardyDerivUnboundedTaylorSet p A B n ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) := ⟨id, id⟩

/-- At order $n = 0$, `localizedHardyDerivUnboundedTaylorSet p A B 0` equals
`localizedHardyUnboundedTaylorSet p A B`. -/
theorem localizedHardyDerivUnboundedTaylorSet_zero (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)] :
    localizedHardyDerivUnboundedTaylorSet p A B 0 = localizedHardyUnboundedTaylorSet p A B := by
  ext f; simp [LocalizedHardySpace.taylorCoeffCLM_eq_iteratedDeriv]

/-- Inclusion `{f ∈ H^p_{[A, B]} : β(f) ∉ ℓ^∞} ⊆ {f ∈ H^p_{[A, B]} : β(f^{(n)}) ∉ ℓ^∞}`
for all `n : ℕ`. -/
theorem localizedHardyUnboundedTaylorSet_subset_deriv (p A B : ℝ) [Fact (0 < p)] [Fact (A < B)]
    (n : ℕ) :
    localizedHardyUnboundedTaylorSet p A B ⊆ localizedHardyDerivUnboundedTaylorSet p A B n :=
  unbounded_subset_deriv_of_shift
    (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦ (f : ℂ → ℂ))
    (fun k f ↦ LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B k f)
    (fun f k n ↦ localizedHardy_iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n

/-- For every `0 < p < 1` and `A < B`, `localizedHardyUnboundedTaylorSet p A B` is both $G_\delta$
and dense in `LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
theorem isGδ_and_dense_localizedHardyUnboundedTaylorSet {p A B : ℝ} [Fact (0 < p)] [Fact (A < B)]
    (hp1 : p < 1) :
    IsGδ (localizedHardyUnboundedTaylorSet p A B) ∧
      Dense (localizedHardyUnboundedTaylorSet p A B) :=
  isGδ_and_dense_unbounded_of_clm (LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B)
    (not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardy p A B hp1)

/-- For every `0 < p < 1`, `A < B`, and `n : ℕ`, `localizedHardyDerivUnboundedTaylorSet p A B n`
is both $G_\delta$ and dense in `LocalizedHardySpace (ENNReal.ofReal p) A B`. -/
theorem isGδ_and_dense_localizedHardyDerivUnboundedTaylorSet {p A B : ℝ} [Fact (0 < p)]
    [Fact (A < B)] (hp1 : p < 1) (n : ℕ) :
    IsGδ (localizedHardyDerivUnboundedTaylorSet p A B n) ∧
      Dense (localizedHardyDerivUnboundedTaylorSet p A B n) :=
  ⟨isGδ_deriv_unbounded_of_shift
      (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦ (f : ℂ → ℂ))
      (LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B)
      (fun f k n ↦ localizedHardy_iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n,
    (isGδ_and_dense_localizedHardyUnboundedTaylorSet hp1).2.mono
      (localizedHardyUnboundedTaylorSet_subset_deriv p A B n)⟩

/-- Simultaneous Baire-category genericity in `LocalizedHardySpace (ENNReal.ofReal p) A B`
(`0 < p < 1`, `A < B`): $\bigcap_{n \in \mathbb{N}} \{f \in H^p_{[A, B]} :
\beta(f^{(n)}) \notin \ell^\infty\}$ is both $G_\delta$ and dense. -/
theorem isGδ_and_dense_iInter_localizedHardyDerivUnboundedTaylorSet {p A B : ℝ} [Fact (0 < p)]
    [Fact (A < B)] (hp1 : p < 1) :
    IsGδ (⋂ n : ℕ, localizedHardyDerivUnboundedTaylorSet p A B n) ∧
      Dense (⋂ n : ℕ, localizedHardyDerivUnboundedTaylorSet p A B n) :=
  isGδ_and_dense_iInter_deriv_of_shift
    (fun f : LocalizedHardySpace (ENNReal.ofReal p) A B ↦ (f : ℂ → ℂ))
    (LocalizedHardySpace.taylorCoeffCLM (ENNReal.ofReal p) A B)
    (fun f k n ↦ localizedHardy_iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n)
    (isGδ_and_dense_localizedHardyUnboundedTaylorSet hp1).2

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \{f \in H^p_{[A, B]} :
\beta(f^{(n)}) \notin \ell^\infty\}$ is nonempty for `0 < p < 1` and `A < B`. -/
theorem nonempty_iInter_localizedHardyDerivUnboundedTaylorSet {p A B : ℝ} [Fact (0 < p)]
    [Fact (A < B)] (hp1 : p < 1) :
    (⋂ n : ℕ, localizedHardyDerivUnboundedTaylorSet p A B n).Nonempty :=
  (isGδ_and_dense_iInter_localizedHardyDerivUnboundedTaylorSet hp1).2.nonempty

end Remark33LocalizedHardy

section Remark33LocalizedHardyBelow

/-- The set $\{f \in \bigcap_{p < 1} H^p_{[A, B]} : \beta(f) \notin \ell^\infty\}$ on
`LocalizedHardySpaceBelow 1 A B`. -/
def localizedHardyBelowUnboundedTaylorSet (A B : ℝ) [Fact (A < B)] :
    Set (LocalizedHardySpaceBelow 1 A B) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B k f‖) }

/-- Definitional expansion of `localizedHardyBelowUnboundedTaylorSet`. -/
theorem localizedHardyBelowUnboundedTaylorSet_def (A B : ℝ) [Fact (A < B)] :
    localizedHardyBelowUnboundedTaylorSet A B =
      { f : LocalizedHardySpaceBelow 1 A B |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B k f‖) } := Eq.refl _

@[simp, grind =]
theorem mem_localizedHardyBelowUnboundedTaylorSet_iff {A B : ℝ} [Fact (A < B)]
    {f : LocalizedHardySpaceBelow 1 A B} :
    f ∈ localizedHardyBelowUnboundedTaylorSet A B ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B k f‖) := ⟨id, id⟩

/-- The set $\{f \in \bigcap_{p < 1} H^p_{[A, B]} : \beta(f^{(n)}) \notin \ell^\infty\}$ on
`LocalizedHardySpaceBelow 1 A B`. -/
def localizedHardyBelowDerivUnboundedTaylorSet (A B : ℝ) (n : ℕ) :
    Set (LocalizedHardySpaceBelow 1 A B) :=
  { f | ¬ BddAbove (Set.range fun k : ℕ ↦
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) }

/-- Definitional expansion of `localizedHardyBelowDerivUnboundedTaylorSet`. -/
theorem localizedHardyBelowDerivUnboundedTaylorSet_def (A B : ℝ) (n : ℕ) :
    localizedHardyBelowDerivUnboundedTaylorSet A B n =
      { f : LocalizedHardySpaceBelow 1 A B |
        ¬ BddAbove (Set.range fun k : ℕ ↦
          ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) } := Eq.refl _

@[simp, grind =]
theorem mem_localizedHardyBelowDerivUnboundedTaylorSet_iff {A B : ℝ} {n : ℕ}
    {f : LocalizedHardySpaceBelow 1 A B} :
    f ∈ localizedHardyBelowDerivUnboundedTaylorSet A B n ↔
      ¬ BddAbove (Set.range fun k : ℕ ↦
        ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (iteratedDeriv n f) 0‖) := ⟨id, id⟩

/-- At order $n = 0$, `localizedHardyBelowDerivUnboundedTaylorSet A B 0` equals
`localizedHardyBelowUnboundedTaylorSet A B`. -/
theorem localizedHardyBelowDerivUnboundedTaylorSet_zero (A B : ℝ) [Fact (A < B)] :
    localizedHardyBelowDerivUnboundedTaylorSet A B 0 =
      localizedHardyBelowUnboundedTaylorSet A B := by
  ext f; simp [LocalizedHardySpaceBelow.taylorCoeffCLM_eq_iteratedDeriv]

/-- Inclusion on `LocalizedHardySpaceBelow 1 A B`: functions with unbounded Taylor coefficients
have unbounded Taylor coefficients for every `n`-th derivative. -/
theorem localizedHardyBelowUnboundedTaylorSet_subset_deriv (A B : ℝ) [Fact (A < B)] (n : ℕ) :
    localizedHardyBelowUnboundedTaylorSet A B ⊆
      localizedHardyBelowDerivUnboundedTaylorSet A B n :=
  unbounded_subset_deriv_of_shift (fun f : LocalizedHardySpaceBelow 1 A B ↦ (f : ℂ → ℂ))
    (fun k f ↦ LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B k f)
    (fun f k n ↦ LocalizedHardySpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n

/-- For every `A < B`, `localizedHardyBelowUnboundedTaylorSet A B` is both $G_\delta$ and dense in
`LocalizedHardySpaceBelow 1 A B`. -/
theorem isGδ_and_dense_localizedHardyBelowUnboundedTaylorSet (A B : ℝ) [Fact (A < B)] :
    IsGδ (localizedHardyBelowUnboundedTaylorSet A B) ∧
      Dense (localizedHardyBelowUnboundedTaylorSet A B) :=
  isGδ_and_dense_unbounded_of_clm (LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B)
    (not_bddAbove_taylorCoeffCLM_smirnovLocalizedHardyBelow A B)

/-- For every `A < B` and `n : ℕ`, `localizedHardyBelowDerivUnboundedTaylorSet A B n` is both
$G_\delta$ and dense in `LocalizedHardySpaceBelow 1 A B`. -/
theorem isGδ_and_dense_localizedHardyBelowDerivUnboundedTaylorSet (A B : ℝ) [Fact (A < B)]
    (n : ℕ) :
    IsGδ (localizedHardyBelowDerivUnboundedTaylorSet A B n) ∧
      Dense (localizedHardyBelowDerivUnboundedTaylorSet A B n) :=
  ⟨isGδ_deriv_unbounded_of_shift (fun f : LocalizedHardySpaceBelow 1 A B ↦ (f : ℂ → ℂ))
      (LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B)
      (fun f k n ↦ LocalizedHardySpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n) n,
    (isGδ_and_dense_localizedHardyBelowUnboundedTaylorSet A B).2.mono
      (localizedHardyBelowUnboundedTaylorSet_subset_deriv A B n)⟩

/-- Simultaneous Baire-category genericity in `LocalizedHardySpaceBelow 1 A B` (`A < B`):
$\bigcap_{n \in \mathbb{N}} \{f \in \bigcap_{p < 1} H^p_{[A, B]} :
\beta(f^{(n)}) \notin \ell^\infty\}$ is both $G_\delta$ and dense. -/
theorem isGδ_and_dense_iInter_localizedHardyBelowDerivUnboundedTaylorSet (A B : ℝ)
    [Fact (A < B)] :
    IsGδ (⋂ n : ℕ, localizedHardyBelowDerivUnboundedTaylorSet A B n) ∧
      Dense (⋂ n : ℕ, localizedHardyBelowDerivUnboundedTaylorSet A B n) :=
  isGδ_and_dense_iInter_deriv_of_shift (fun f : LocalizedHardySpaceBelow 1 A B ↦ (f : ℂ → ℂ))
    (LocalizedHardySpaceBelow.taylorCoeffCLM 1 A B)
    (fun f k n ↦ LocalizedHardySpaceBelow.iteratedDeriv_iteratedDeriv_eq_taylorCoeffCLM f k n)
    (isGδ_and_dense_localizedHardyBelowUnboundedTaylorSet A B).2

/-- The countable intersection $\bigcap_{n \in \mathbb{N}} \{f \in \bigcap_{p < 1} H^p_{[A, B]} :
\beta(f^{(n)}) \notin \ell^\infty\}$ is nonempty for `A < B`. -/
theorem nonempty_iInter_localizedHardyBelowDerivUnboundedTaylorSet (A B : ℝ) [Fact (A < B)] :
    (⋂ n : ℕ, localizedHardyBelowDerivUnboundedTaylorSet A B n).Nonempty :=
  (isGδ_and_dense_iInter_localizedHardyBelowDerivUnboundedTaylorSet A B).2.nonempty

end Remark33LocalizedHardyBelow

/-! ### Section 5: Remark 3.4 — Bounded Taylor Coefficients of Primitives -/

section Remark34

/-- The normalized primitive $F(f)(z) = \sum_{n=0}^{\infty} \frac{\beta_n(f)}{n + 1} z^{n + 1}$
of `f : DiskHardyFSpaceBelow 1`. -/
noncomputable def hardyBelowPrimitiveFun (f : DiskHardyFSpaceBelow 1) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (DiskHardyFSpaceBelow.taylorCoeffCLM 1 n f / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)

/-- Definitional formula for `hardyBelowPrimitiveFun`. -/
theorem hardyBelowPrimitiveFun_def (f : DiskHardyFSpaceBelow 1) (z : ℂ) :
    hardyBelowPrimitiveFun f z =
      ∑' n : ℕ, (DiskHardyFSpaceBelow.taylorCoeffCLM 1 n f / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1) :=
  Eq.refl _

/-- Identification of `hardyBelowPrimitiveFun f` with `hardyPrimitiveFun (1 / 2)` on the
$H^{1/2}$ inclusion of `f`. -/
theorem hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half (f : DiskHardyFSpaceBelow 1) :
    hardyBelowPrimitiveFun f =
      hardyPrimitiveFun (1 / 2)
        (f.toDiskHardy (1 / 2) (ENNReal.ofReal_lt_one.mpr (by norm_num))) := by
  ext z; rw [hardyBelowPrimitiveFun_def, hardyPrimitiveFun_def]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffCLM_below_eq_toDiskHardy f (1 / 2) ofReal_half_lt_one n]

/-- `hardyBelowPrimitiveFun f` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hardyBelowPrimitiveFun (f : DiskHardyFSpaceBelow 1) :
    DifferentiableOn ℂ (hardyBelowPrimitiveFun f) (Metric.ball (0 : ℂ) 1) := by
  rw [hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half]
  exact differentiableOn_hardyPrimitiveFun (1 / 2) (f.toDiskHardy (1 / 2) ofReal_half_lt_one)

/-- Termwise differentiation: `deriv (hardyBelowPrimitiveFun f) z = f z` on `ball 0 1`. -/
theorem deriv_hardyBelowPrimitiveFun_eq (f : DiskHardyFSpaceBelow 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv (hardyBelowPrimitiveFun f) z = f z := by
  rw [hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half]
  exact (deriv_hardyPrimitiveFun_eq (1 / 2)
    (f.toDiskHardy (1 / 2) ofReal_half_lt_one) hz).trans
    (DiskHardyFSpaceBelow.toDiskHardy_apply f (1 / 2) ofReal_half_lt_one z)

/-- `hardyBelowPrimitiveFun f` vanishes at `0`. -/
@[simp]
theorem hardyBelowPrimitiveFun_zero (f : DiskHardyFSpaceBelow 1) :
    hardyBelowPrimitiveFun f 0 = 0 := by
  rw [hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half]
  exact hardyPrimitiveFun_zero (1 / 2) (f.toDiskHardy (1 / 2) ofReal_half_lt_one)

/-- Taylor coefficients of `hardyBelowPrimitiveFun f` at `0` for all `k : ℕ`. -/
theorem taylorCoeff_hardyBelowPrimitiveFun (f : DiskHardyFSpaceBelow 1) (k : ℕ) :
    ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyBelowPrimitiveFun f) 0 =
      if k = 0 then 0 else DiskHardyFSpaceBelow.taylorCoeffCLM 1 (k - 1) f / (k : ℂ) := by
  rw [hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half, taylorCoeff_hardyPrimitiveFun]
  cases k with
  | zero => simp
  | succ k =>
    simp [taylorCoeffCLM_below_eq_toDiskHardy f (1 / 2) ofReal_half_lt_one k]

/-- Uniform bound on every Taylor coefficient of `hardyBelowPrimitiveFun f` by the $H^{1/2}$
quasi-norm of `f`. -/
theorem norm_taylorCoeff_hardyBelowPrimitiveFun_le (f : DiskHardyFSpaceBelow 1) (k : ℕ) :
    ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyBelowPrimitiveFun f) 0‖ ≤
      ‖f.toDiskHardy (1 / 2) (ENNReal.ofReal_lt_one.mpr (by norm_num))‖ := by
  rw [hardyBelowPrimitiveFun_eq_hardyPrimitiveFun_half]
  exact norm_taylorCoeff_hardyPrimitiveFun_le_of_half
    (f.toDiskHardy (1 / 2) ofReal_half_lt_one) k

/-- For every `f : DiskHardyFSpaceBelow 1` ($\bigcap_{p < 1} H^p(\mathbb{D})$), the
Taylor-coefficient sequence $\beta(F(f))$ of its normalized primitive `hardyBelowPrimitiveFun f`
is bounded. -/
theorem bddAbove_taylorCoeff_hardyBelowPrimitiveFun (f : DiskHardyFSpaceBelow 1) :
    BddAbove (Set.range fun k : ℕ ↦
      ‖((k.factorial : ℂ)⁻¹) * iteratedDeriv k (hardyBelowPrimitiveFun f) 0‖) :=
  ⟨‖f.toDiskHardy (1 / 2) ofReal_half_lt_one‖,
    Set.forall_mem_range.mpr (norm_taylorCoeff_hardyBelowPrimitiveFun_le f)⟩

end Remark34

end Papers.arxiv_2309_15042
