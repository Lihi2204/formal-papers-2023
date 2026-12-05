module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang,
"Minimum number-phase uncertainty states via weighted Bergman spaces",
arXiv:2307.07152 (v1), https://arxiv.org/abs/2307.07152.
Original paper copyright (c) 2023 Yi C. Huang, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2307_07152.AnalyticRepresentations

import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Weighted Bergman Minimum Number-Phase Uncertainty States

Formalizes Theorem 1.2, Section 2 (`Proof of Theorem \ref{thm:main}`), and
the $\lambda \to 1^+$ Hardy-space limit in Section 3 (`Conclusion`) of `arXiv:2307.07152v1` on the
weighted Bergman Hilbert spaces $\mathcal{H}_\lambda(\mathbb{D})$ (`WeightedBergmanHilbert lam`,
$\lambda > 1$):

1. **Normalization power series $I_{k,\lambda}(t)$ (`bergmanNormSeries`)**:
   $$I_{k,\lambda}(t) := \sum_{n=0}^\infty \frac{t^n}{(n!)^2} \frac{(n+k)!}{n!}
     \frac{\Gamma(n+\lambda)}{\Gamma(n+k+\lambda)} = \sum_{n=0}^\infty \frac{t^n}{(n!)^2}
     G_\lambda(n, k),$$
   together with its summability for all $t \in \mathbb{R}$, strict positivity for $t \ge 0$,
   specialization to $\sum_{n=0}^\infty \frac{t^n}{(n!)^2}$ at $k = 0$ or $\lambda = 1$, and
   convergence $\lim_{\lambda \to 1^+} I_{k,\lambda}(t) = \sum_{n=0}^\infty \frac{t^n}{(n!)^2}$.
2. **Weighted Bergman states $f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$
   (`bergmanPaperState`)**:
   establishes their pointwise and orthonormal-basis expansions, domain membership in
   $\mathcal{D}(N)$, exact unit-norm criterion $\|f_{w,k,c}\|_{\mathcal{H}_\lambda} = 1 \iff
   I_{k,\lambda}(|w|^2) = (\bar{c} c)^{-1}$, the expectation consistency identity
   $\langle N \rangle_{f_{w,k,c}} - w \overline{\langle \Phi_\lambda \rangle_{f_{w,k,c}}} = k$,
   the $\lambda \to 1^+$ convergence $f_{w,k,c}(z) \to c z^k e^{w z}$ on $\mathbb{D}$, the
   minimum-uncertainty property at $k = 0$, and an explicit counterexample at $\lambda = 2$,
   $w = 1$, $k = 1$ showing that $f_{w,k,c}$ is not a minimum uncertainty state for $k \ge 1$ and
   $w \neq 0$ because multiplication by $z^k$ introduces the factor $\sqrt{G_\lambda(n, k)}$
   absent from $(\Phi_\lambda^*)^k$.
3. **Exact minimum uncertainty states on $\mathcal{H}_\lambda(\mathbb{D})$
   (`bergmanCoherentState`)**:
   proves the complete classification `isMinUncertaintyState_bergman_iff` of minimum uncertainty
   states for $(N, \Phi_\lambda)$ on $\mathcal{H}_\lambda(\mathbb{D})$ as the normalized shifted
   coherent states $c (\Phi_\lambda^*)^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n =
   c \sum_{n=0}^\infty \frac{w^n}{n!} e_{n+k}$ with $\sum_{n=0}^\infty \frac{|w|^{2n}}{(n!)^2} =
   (\bar{c} c)^{-1}$, together with their interior power series and expectation consistency
   identity $\langle N \rangle_f - w \overline{\langle \Phi_\lambda \rangle_f} = k$.

## Main declarations

* `Papers.arxiv_2307_07152.bergmanNormSeries`,
  `Papers.arxiv_2307_07152.summable_bergmanNormSeries`,
  `Papers.arxiv_2307_07152.bergmanNormSeries_pos`,
  `Papers.arxiv_2307_07152.bergmanNormSeries_zero_right`,
  `Papers.arxiv_2307_07152.bergmanNormSeries_one_left`,
  `Papers.arxiv_2307_07152.tendsto_bergmanNormSeries_nhdsGT_one`: normalization series
  $I_{k,\lambda}(t)$ and its Hardy limit $\lambda \to 1^+$.
* `Papers.arxiv_2307_07152.bergmanPaperState`,
  `Papers.arxiv_2307_07152.bergmanPaperState_apply_of_mem`,
  `Papers.arxiv_2307_07152.hasSum_bergmanPaperState`,
  `Papers.arxiv_2307_07152.norm_bergmanPaperState_eq_one_iff`,
  `Papers.arxiv_2307_07152.expectation_bergmanPaperState_sub`,
  `Papers.arxiv_2307_07152.tendsto_bergmanPaperState_apply_nhdsGT_one`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_bergmanPaperState_zero`,
  `Papers.arxiv_2307_07152.not_isMinUncertaintyState_bergmanPaperState_two_one_one`:
  properties, unit-norm condition, consistency identity, Hardy limit, $k = 0$ optimality, and
  $k = 1$ non-optimality of $f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$.
* `Papers.arxiv_2307_07152.bergmanCoherentState`,
  `Papers.arxiv_2307_07152.bergmanCoherentState_apply_of_mem`,
  `Papers.arxiv_2307_07152.isMinUncertaintyState_bergman_iff`,
  `Papers.arxiv_2307_07152.expectation_bergmanCoherentState_sub`: exact weighted Bergman
  minimum uncertainty states, complete classification, and consistency identity.

## Source correspondence

* `arXiv:2307.07152v1`, Section 1, Theorem 1.2 & Section 2 (`Proof of
  Theorem \ref{thm:main}`):
  - Parametrization `\eqref{e:para}`: `bergmanPaperState`, `bergmanPaperState_apply_of_mem`,
    `bergmanCoherentState`, `bergmanCoherentState_apply_of_mem`,
    `isMinUncertaintyState_bergman_iff`.
  - Normalization series $I_{k,\lambda}(t)$ and unit-norm identity `\eqref{e:norma}`:
    `bergmanNormSeries`, `norm_sq_bergmanPaperState`, `norm_bergmanPaperState_eq_one_iff`.
  - Expectation consistency equation `\eqref{e:consist}`:
    `expectationUnbounded_bergmanNumberOp_bergmanPaperState`,
    `mul_conj_expectationBounded_bergmanPhaseOp_bergmanPaperState`,
    `expectation_bergmanPaperState_sub_zero`, `expectation_bergmanCoherentState_sub`.
* `arXiv:2307.07152v1`, Section 3 (`Conclusion`):
  - $\lambda \to 1^+$ Hardy-space limit $f_{w,k}(z) \to c z^k e^{w z}$:
    `tendsto_bergmanNormSeries_nhdsGT_one`, `tendsto_bergmanPaperState_apply_nhdsGT_one`.

## Formalization Notes

* `arXiv:2307.07152v1`, Section 1, Theorem 1.2 (`\label{thm:main}`,
  `\eqref{e:para}`–`\eqref{e:norma}`) and Section 2 (line 426): for $\lambda > 1$, the forward shift
  satisfies $\Phi_\lambda^* e_n = e_{n+1}$, whereas multiplication by $z$ satisfies
  $z e_n = \sqrt{G_\lambda(n, 1)}\, e_{n+1}$ with
  $G_\lambda(n, k) = \frac{(n+k)!}{n!}\frac{\Gamma(n+\lambda)}{\Gamma(n+k+\lambda)} < 1$ for
  $k \ge 1$. While `bergmanPaperState lam w k c` ($f_{w,k}(z) = c z^k \sum_{n=0}^\infty
  \frac{w^n}{n!} e_n(z)$) satisfies the stated unit-norm criterion $I_{k,\lambda}(|w|^2) =
  (\bar{c} c)^{-1}$ (`norm_bergmanPaperState_eq_one_iff`) and the $k = 0$ consistency identity
  $\langle N \rangle_{f_{w,0,c}} - w \overline{\langle \Phi_\lambda \rangle_{f_{w,0,c}}} = 0$
  (`expectation_bergmanPaperState_sub_zero`), it is not a minimum uncertainty state when $k \ge 1$
  and $w \neq 0$ (`not_isMinUncertaintyState_bergmanPaperState_two_one_one`). The exact minimum
  uncertainty states on $\mathcal{H}_\lambda(\mathbb{D})$ are `bergmanCoherentState lam w k c`
  ($c (\Phi_\lambda^*)^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n = c \sum_{n=0}^\infty \frac{w^n}{n!}
  e_{n+k}$) normalized by $\sum_{n=0}^\infty \frac{|w|^{2n}}{(n!)^2} = (\bar{c} c)^{-1}$
  (`isMinUncertaintyState_bergman_iff`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_07152

open Complex Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal LinearPMap Real

/-! ### 1. Normalization Series $I_{k,\lambda}(t)$ and Its $\lambda \to 1^+$ Limit -/

section BergmanNormSeries

/-- The normalization power series
$$I_{k,\lambda}(t) := \sum_{n=0}^\infty \frac{t^n}{(n!)^2} \frac{(n+k)!}{n!}
  \frac{\Gamma(n+\lambda)}{\Gamma(n+k+\lambda)} =
  \sum_{n=0}^\infty \frac{t^n}{(n!)^2} G_\lambda(n, k)$$
from Theorem 1.2 (`\eqref{e:norma}`) of `arXiv:2307.07152v1`. -/
def bergmanNormSeries (lam : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (t ^ n / (n.factorial : ℝ) ^ 2) * bergmanWeightFactor lam n k

/-- Definitional expansion of `bergmanNormSeries`. -/
theorem bergmanNormSeries_def (lam : ℝ) (k : ℕ) (t : ℝ) :
    bergmanNormSeries lam k t =
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ) ^ 2) * bergmanWeightFactor lam n k :=
  rfl

private lemma summable_abs_pow_div_factorial_sq (t : ℝ) :
    Summable (fun n : ℕ ↦ |t| ^ n / (n.factorial : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (Real.summable_pow_div_factorial |t|)
  have hfac1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- For every `1 ≤ lam`, `k : ℕ`, and `t : ℝ`, the defining series of `bergmanNormSeries lam k t`
is summable. -/
theorem summable_bergmanNormSeries {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ) ^ 2) * bergmanWeightFactor lam n k) := by
  have hlam0 : 0 < lam := by linarith
  refine Summable.of_norm_bounded (summable_abs_pow_div_factorial_sq t) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_sq,
    abs_of_pos (bergmanWeightFactor_pos hlam0 n k)]
  exact mul_le_of_le_one_right (by positivity) (bergmanWeightFactor_le_one hlam n k)

/-- For `1 ≤ lam` and `0 ≤ t`, `bergmanNormSeries lam k t` is strictly positive. -/
theorem bergmanNormSeries_pos {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 < bergmanNormSeries lam k t := by
  have hlam0 : 0 < lam := by linarith
  rw [bergmanNormSeries_def]
  refine (summable_bergmanNormSeries hlam k t).tsum_pos
    (fun n ↦ mul_nonneg (div_nonneg (pow_nonneg ht n) (sq_nonneg _))
      (bergmanWeightFactor_pos hlam0 n k).le) 0 ?_
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, div_one, one_mul]
  exact bergmanWeightFactor_pos hlam0 0 k

/-- At `k = 0`, `bergmanNormSeries lam 0 t` reduces to `∑' n : ℕ, t ^ n / (n!)²`. -/
@[simp]
theorem bergmanNormSeries_zero_right {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    bergmanNormSeries lam 0 t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) ^ 2 := by
  simp [bergmanNormSeries_def, bergmanWeightFactor_zero_right hlam]

/-- At `lam = 1`, `bergmanNormSeries 1 k t` reduces to `∑' n : ℕ, t ^ n / (n!)²`. -/
@[simp]
theorem bergmanNormSeries_one_left (k : ℕ) (t : ℝ) :
    bergmanNormSeries 1 k t = ∑' n : ℕ, t ^ n / (n.factorial : ℝ) ^ 2 := by
  simp [bergmanNormSeries_def, bergmanWeightFactor_one_left]

/-- As `lam → 1⁺`, `bergmanNormSeries lam k t` converges to the Hardy normalization series
`∑' n : ℕ, t ^ n / (n!)²`. -/
theorem tendsto_bergmanNormSeries_nhdsGT_one (k : ℕ) (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ bergmanNormSeries lam k t) (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, t ^ n / (n.factorial : ℝ) ^ 2)) := by
  refine tendsto_tsum_of_dominated_convergence (summable_abs_pow_div_factorial_sq t)
    (fun n ↦ ?_) ?_
  · simpa only [mul_one] using
      (tendsto_const_nhds (x := t ^ n / (n.factorial : ℝ) ^ 2)).mul
        (tendsto_bergmanWeightFactor_nhdsGT_one n k)
  · filter_upwards [self_mem_nhdsWithin] with lam hlam
    have hlam1 : 1 ≤ lam := le_of_lt hlam
    have hlam0 : 0 < lam := by linarith
    intro n
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_sq,
      abs_of_pos (bergmanWeightFactor_pos hlam0 n k)]
    exact mul_le_of_le_one_right (by positivity) (bergmanWeightFactor_le_one hlam1 n k)

end BergmanNormSeries

/-! ### 2. Weighted Bergman Family $f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$ -/

section BergmanPaperState

/-- The weighted Bergman state
$$f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$$
defined in equation `\eqref{e:para}` of `arXiv:2307.07152v1` on `WeightedBergmanHilbert lam`
($\lambda > 1$). -/
def bergmanPaperState (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    WeightedBergmanHilbert lam :=
  c • WeightedBergmanHilbert.mulPowCLM lam k (coherentBaseVec (bergmanBasis lam) w)

/-- Definitional expansion of `bergmanPaperState`. -/
theorem bergmanPaperState_def (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    bergmanPaperState lam w k c =
      c • WeightedBergmanHilbert.mulPowCLM lam k (coherentBaseVec (bergmanBasis lam) w) :=
  rfl

/-- Pointwise series formula
$f_{w,k,c}(z) = c z^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n(z)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem bergmanPaperState_apply_of_mem (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanPaperState lam w k c z =
      c * z ^ k * ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * bergmanBasis lam n z := by
  have h1 := ((hasSum_coherentBaseVec (bergmanBasis lam) w).mapL
    (WeightedBergmanHilbert.evalCLM lam z hz)).tsum_eq
  rw [WeightedBergmanHilbert.evalCLM_apply] at h1
  have hterm :
      (fun n : ℕ ↦ WeightedBergmanHilbert.evalCLM lam z hz
        ((w ^ n / (n.factorial : ℂ)) • bergmanBasis lam n)) =
      (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) * bergmanBasis lam n z) := by
    ext n; rfl
  rw [hterm] at h1
  rw [bergmanPaperState_def, WeightedBergmanHilbert.smul_apply,
    WeightedBergmanHilbert.mulPowCLM_apply_of_mem k _ hz, h1, mul_assoc]

/-- Norm-convergent orthonormal-basis expansion
$$f_{w,k,c} = \sum_{n=0}^\infty \left(c \frac{w^n}{n!} \sqrt{G_\lambda(n, k)}\right) e_{n+k}$$
in `WeightedBergmanHilbert lam`. -/
theorem hasSum_bergmanPaperState (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    HasSum
      (fun n : ℕ ↦
        (c * (w ^ n / (n.factorial : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam n k) : ℂ)) • bergmanBasis lam (n + k))
      (bergmanPaperState lam w k c) := by
  have h := (((WeightedBergmanHilbert.mulPowCLM lam k).hasSum
    (hasSum_coherentBaseVec (bergmanBasis lam) w)).const_smul c)
  rw [← bergmanPaperState_def] at h
  refine h.congr_fun fun n ↦ ?_
  rw [map_smul, WeightedBergmanHilbert.mulPowCLM_bergmanBasis, smul_smul, smul_smul, mul_assoc]

/-- Coordinates of `bergmanPaperState lam w k c` below index `k` vanish. -/
@[simp]
theorem repr_bergmanPaperState_of_lt (lam : ℝ) [Fact (1 < lam)] (w : ℂ) {k m : ℕ} (hmk : m < k)
    (c : ℂ) :
    (bergmanBasis lam).repr (bergmanPaperState lam w k c) m = 0 := by
  rw [(bergmanBasis lam).repr_apply_apply]
  have h := (hasSum_bergmanPaperState lam w k c).mapL (innerSL ℂ (bergmanBasis lam m))
  have hterm : ∀ n : ℕ,
      innerSL ℂ (bergmanBasis lam m)
        ((c * (w ^ n / (n.factorial : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam n k) : ℂ)) • bergmanBasis lam (n + k)) = 0 :=
    fun n ↦ by
      simp only [innerSL_apply_apply, inner_smul_right,
        (bergmanBasis lam).orthonormal.2 (by omega : m ≠ n + k), mul_zero]
  simp_rw [hterm] at h
  exact h.unique hasSum_zero

/-- Shifted coordinates `(n + k)` of `bergmanPaperState lam w k c` in `bergmanBasis lam`. -/
@[simp]
theorem repr_bergmanPaperState_add (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k n : ℕ) (c : ℂ) :
    (bergmanBasis lam).repr (bergmanPaperState lam w k c) (n + k) =
      c * (w ^ n / (n.factorial : ℂ)) * (Real.sqrt (bergmanWeightFactor lam n k) : ℂ) := by
  rw [(bergmanBasis lam).repr_apply_apply]
  have h := (hasSum_bergmanPaperState lam w k c).mapL (innerSL ℂ (bergmanBasis lam (n + k)))
  have hterm : ∀ j : ℕ,
      innerSL ℂ (bergmanBasis lam (n + k))
        ((c * (w ^ j / (j.factorial : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam j k) : ℂ)) • bergmanBasis lam (j + k)) =
      if j = n then
        c * (w ^ n / (n.factorial : ℂ)) * (Real.sqrt (bergmanWeightFactor lam n k) : ℂ)
      else 0 :=
    fun j ↦ by
      simp only [innerSL_apply_apply, inner_smul_right]
      by_cases hjn : j = n
      · subst hjn
        rw [inner_self_eq_norm_sq_to_K, (bergmanBasis lam).orthonormal.1]
        simp
      · rw [(bergmanBasis lam).orthonormal.2 (by omega : n + k ≠ j + k), mul_zero]
        simp [hjn]
  simp_rw [hterm] at h
  exact h.unique (hasSum_ite_eq n _)

/-- Every `bergmanPaperState lam w k c` belongs to `(bergmanNumberOp lam).domain`. -/
theorem bergmanPaperState_mem_numberOp_domain (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ)
    (c : ℂ) :
    bergmanPaperState lam w k c ∈ (bergmanNumberOp lam).domain := by
  have hlam1 : 1 ≤ lam := (Fact.out : 1 < lam).le
  have hlam0 : 0 < lam := by linarith
  rw [bergmanNumberOp_def, mem_numberOp_domain_iff, ← summable_nat_add_iff k]
  have hbase := (mem_numberOp_domain_iff (bergmanBasis lam)
    (coherentBaseVec (bergmanBasis lam) w)).mp
    (coherentBaseVec_mem_numberOp_domain (bergmanBasis lam) w)
  have hbase_le : Summable (fun n : ℕ ↦ ‖⟪bergmanBasis lam n,
      coherentBaseVec (bergmanBasis lam) w⟫_ℂ‖ ^ 2) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (bergmanBasis lam).repr_apply_apply] using
      (lp.memℓp ((bergmanBasis lam).repr (coherentBaseVec (bergmanBasis lam) w))).summable hp
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((hbase.mul_left (2 * ‖c‖ ^ 2)).add (hbase_le.mul_left (2 * (k : ℝ) ^ 2 * ‖c‖ ^ 2)))
  have hinner : ⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ =
      c * (w ^ n / (n.factorial : ℂ)) * (Real.sqrt (bergmanWeightFactor lam n k) : ℂ) := by
    simpa only [(bergmanBasis lam).repr_apply_apply] using repr_bergmanPaperState_add lam w k n c
  have hbase_inner : ⟪bergmanBasis lam n, coherentBaseVec (bergmanBasis lam) w⟫_ℂ =
      w ^ n / (n.factorial : ℂ) := by
    simpa only [(bergmanBasis lam).repr_apply_apply] using
      repr_coherentBaseVec (bergmanBasis lam) w n
  rw [hinner, hbase_inner, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow,
    Real.sq_sqrt (bergmanWeightFactor_pos hlam0 n k).le]
  have hG1 : bergmanWeightFactor lam n k ≤ 1 := bergmanWeightFactor_le_one hlam1 n k
  have hstep1 :
      (((n + k : ℕ) : ℝ) ^ 2 *
        ((‖c‖ * ‖w ^ n / (n.factorial : ℂ)‖) ^ 2 * bergmanWeightFactor lam n k)) ≤
      (((n + k : ℕ) : ℝ) * (‖c‖ * ‖w ^ n / (n.factorial : ℂ)‖)) ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hG1) (sq_nonneg _)
  refine hstep1.trans ?_
  rw [Nat.cast_add]
  set a : ℝ := (n : ℝ) * ‖w ^ n / (n.factorial : ℂ)‖
  set b : ℝ := ‖w ^ n / (n.factorial : ℂ)‖
  have hring : (((n : ℝ) + (k : ℝ)) * (‖c‖ * b)) ^ 2 = ‖c‖ ^ 2 * (a + (k : ℝ) * b) ^ 2 := by
    dsimp [a, b]; ring
  rw [hring]
  have hsq : (a + (k : ℝ) * b) ^ 2 ≤ 2 * a ^ 2 + 2 * ((k : ℝ) * b) ^ 2 := by
    nlinarith [sq_nonneg (a - (k : ℝ) * b)]
  have hring2 : 2 * ‖c‖ ^ 2 * a ^ 2 + 2 * (k : ℝ) ^ 2 * ‖c‖ ^ 2 * b ^ 2 =
      ‖c‖ ^ 2 * (2 * a ^ 2 + 2 * ((k : ℝ) * b) ^ 2) := by ring
  rw [hring2]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

/-- Squared norm formula
$\|f_{w,k,c}\|_{\mathcal{H}_\lambda}^2 = \|c\|^2 I_{k,\lambda}(\|w\|^2)$
from Section 2 (`Derivation of \eqref{e:norma}`) of `arXiv:2307.07152v1`. -/
theorem norm_sq_bergmanPaperState (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    ‖bergmanPaperState lam w k c‖ ^ 2 = ‖c‖ ^ 2 * bergmanNormSeries lam k (‖w‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm := lp.norm_rpow_eq_tsum hp ((bergmanBasis lam).repr (bergmanPaperState lam w k c))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at hnorm
  have hsum : Summable (fun m : ℕ ↦
      ‖(bergmanBasis lam).repr (bergmanPaperState lam w k c) m‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp ((bergmanBasis lam).repr (bergmanPaperState lam w k c))).summable hp
  rw [hnorm, ← hsum.sum_add_tsum_nat_add k]
  have hhead :
      ∑ m ∈ Finset.range k, ‖(bergmanBasis lam).repr (bergmanPaperState lam w k c) m‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [repr_bergmanPaperState_of_lt lam w (Finset.mem_range.mp hm) c, norm_zero, sq, zero_mul]
  rw [hhead, zero_add, bergmanNormSeries_def, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [repr_bergmanPaperState_add, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, norm_div, norm_pow,
    Complex.norm_natCast, div_pow, ← pow_mul, mul_comm n 2,
    Real.sq_sqrt (bergmanWeightFactor_pos hlam0 n k).le]
  ring

/-- Unit-norm normalization condition `\eqref{e:norma}`:
`‖bergmanPaperState lam w k c‖ = 1 ↔ I_{k,λ}(‖w‖²) = (conj c * c)⁻¹`. -/
theorem norm_bergmanPaperState_eq_one_iff (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    ‖bergmanPaperState lam w k c‖ = 1 ↔
      ((bergmanNormSeries lam k (‖w‖ ^ 2) : ℝ) : ℂ) = (starRingEnd ℂ c * c)⁻¹ := by
  have hlam1 : 1 ≤ lam := (Fact.out : 1 < lam).le
  have hpos : 0 < bergmanNormSeries lam k (‖w‖ ^ 2) :=
    bergmanNormSeries_pos hlam1 k (sq_nonneg _)
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_bergmanPaperState,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_inj]
  constructor
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h; exact zero_ne_one h
    exact eq_inv_of_mul_eq_one_right h
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0 ↦ by rw [h0, inv_zero] at h; exact hpos.ne' h
    rw [h, mul_inv_cancel₀ hc2]

private lemma summable_bergmanConsistTail {lam : ℝ} (hlam : 1 ≤ lam) (k : ℕ) (t : ℝ) :
    Summable (fun n : ℕ ↦
      ((t ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
        bergmanWeightFactor lam (n + 1) k : ℝ)) := by
  have hlam0 : 0 < lam := by linarith
  refine Summable.of_norm_bounded
    ((summable_abs_pow_div_factorial_sq t).mul_left |t|) fun n ↦ ?_
  have hden_pos : 0 < (n.factorial : ℝ) * ((n + 1).factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hden_pos,
    abs_of_pos (bergmanWeightFactor_pos hlam0 (n + 1) k), pow_succ']
  refine (mul_le_of_le_one_right (div_nonneg (by positivity) hden_pos.le)
    (bergmanWeightFactor_le_one hlam (n + 1) k)).trans ?_
  have hfac_le : (n.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  have hsq_pos : 0 < (n.factorial : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hden_le : (n.factorial : ℝ) ^ 2 ≤ (n.factorial : ℝ) * ((n + 1).factorial : ℝ) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) n) hsq_pos hden_le)
    (abs_nonneg t)

/-- Number-operator expectation series
$$\langle N \rangle_{f_{w,k,c}} = k + \bar{c} c \sum_{n=0}^\infty
  \frac{\|w\|^{2(n+1)}}{n!(n+1)!} G_\lambda(n + 1, k)$$
from Section 2 (`Derivation of \eqref{e:consist}`) of `arXiv:2307.07152v1`. -/
theorem expectationUnbounded_bergmanNumberOp_bergmanPaperState (lam : ℝ) [Fact (1 < lam)]
    (w : ℂ) (k : ℕ) {c : ℂ}
    (hc : ((bergmanNormSeries lam k (‖w‖ ^ 2) : ℝ) : ℂ) = (starRingEnd ℂ c * c)⁻¹) :
    expectationUnbounded (bergmanNumberOp lam) (bergmanPaperState lam w k c)
        (bergmanPaperState_mem_numberOp_domain lam w k c) =
      (k : ℂ) + (starRingEnd ℂ c * c) *
        ((∑' n : ℕ, ((‖w‖ ^ 2) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          bergmanWeightFactor lam (n + 1) k : ℝ) : ℂ) := by
  have hlam1 : 1 ≤ lam := (Fact.out : 1 < lam).le
  have hlam0 : 0 < lam := by linarith
  have hnorm1 : ‖bergmanPaperState lam w k c‖ = 1 :=
    (norm_bergmanPaperState_eq_one_iff lam w k c).mpr hc
  have hff : ⟪bergmanPaperState lam w k c, bergmanPaperState lam w k c⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm1]; simp
  rw [expectationUnbounded_def]
  change ⟪bergmanPaperState lam w k c,
      numberOp (bergmanBasis lam)
        ⟨bergmanPaperState lam w k c, bergmanPaperState_mem_numberOp_domain lam w k c⟩⟫_ℂ = _
  rw [inner_numberOp_self_eq_tsum (bergmanBasis lam)
      (bergmanPaperState_mem_numberOp_domain lam w k c)]
  have hsum_real : Summable (fun m : ℕ ↦
      (m : ℝ) * ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) :=
    summable_nat_mul_norm_inner_sq (bergmanBasis lam)
      (bergmanPaperState_mem_numberOp_domain lam w k c)
  have hcast :
      (∑' m : ℕ, (m : ℂ) * (‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 : ℝ)) =
      ((∑' m : ℕ, (m : ℝ) * ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 : ℝ) :
        ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun m ↦ by push_cast; rfl
  rw [hcast, ← hsum_real.sum_add_tsum_nat_add k]
  have hhead :
      ∑ m ∈ Finset.range k,
        (m : ℝ) * ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rw [← (bergmanBasis lam).repr_apply_apply,
        repr_bergmanPaperState_of_lt lam w (Finset.mem_range.mp hm) c, norm_zero, sq, mul_zero,
        mul_zero]
  rw [hhead, zero_add]
  have hterm :
      (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) *
        ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) =
      (fun n : ℕ ↦
        (k : ℝ) * ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 +
        (n : ℝ) * ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) := by
    ext n; push_cast; ring
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) := by
    refine ((summable_bergmanNormSeries hlam1 k (‖w‖ ^ 2)).mul_left (‖c‖ ^ 2)).congr fun n ↦ ?_
    rw [← (bergmanBasis lam).repr_apply_apply, repr_bergmanPaperState_add, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, norm_div,
      norm_pow, Complex.norm_natCast, div_pow, Real.sq_sqrt (bergmanWeightFactor_pos hlam0 n k).le,
      ← pow_mul ‖w‖ 2 n, ← pow_mul ‖w‖ n 2, mul_comm n 2]
    ring
  have hsum_lin : Summable (fun n : ℕ ↦
      (n : ℝ) * ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) := by
    have hsplit := hsum_real.comp_injective (add_left_injective k)
    rw [Function.comp_def, hterm] at hsplit
    exact (hsplit.sub (hsum_norm.mul_left (k : ℝ))).congr fun n ↦ add_sub_cancel_left _ _
  rw [hterm, (hsum_norm.mul_left (k : ℝ)).tsum_add hsum_lin, tsum_mul_left]
  have hk_part :
      ((k : ℝ) * ∑' n : ℕ, ‖⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 : ℝ) =
      (k : ℝ) := by
    have hparseval := (bergmanBasis lam).tsum_inner_mul_inner
      (bergmanPaperState lam w k c) (bergmanPaperState lam w k c)
    rw [hff] at hparseval
    have hreal_p :
        ∑' m : ℕ, ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 = 1 := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      have hn := lp.norm_rpow_eq_tsum hp
        ((bergmanBasis lam).repr (bergmanPaperState lam w k c))
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, hnorm1,
        one_pow, (bergmanBasis lam).repr_apply_apply] at hn
      exact hn.symm
    have hsum_all : Summable (fun m : ℕ ↦
        ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) := by
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (bergmanBasis lam).repr_apply_apply] using
        (lp.memℓp ((bergmanBasis lam).repr (bergmanPaperState lam w k c))).summable hp
    rw [← hsum_all.sum_add_tsum_nat_add k] at hreal_p
    have hz0 : ∑ m ∈ Finset.range k,
        ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        rw [← (bergmanBasis lam).repr_apply_apply,
          repr_bergmanPaperState_of_lt lam w (Finset.mem_range.mp hm) c, norm_zero, sq, mul_zero]
    rw [hz0, zero_add] at hreal_p
    rw [hreal_p, mul_one]
  rw [hk_part, Complex.ofReal_add, Complex.ofReal_natCast]
  congr 1
  rw [hsum_lin.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_add, Complex.conj_mul',
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_inj, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← (bergmanBasis lam).repr_apply_apply, repr_bergmanPaperState_add, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, mul_pow, norm_div,
    norm_pow, Complex.norm_natCast, div_pow, ← pow_mul, mul_comm (n + 1) 2,
    Real.sq_sqrt (bergmanWeightFactor_pos hlam0 (n + 1) k).le, Nat.factorial_succ n, Nat.cast_mul,
    ← pow_mul ‖w‖ 2 (n + 1)]
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [pow_succ']
  field_simp [hn1]

/-- Phase-operator expectation series
$$w \overline{\langle \Phi_\lambda \rangle_{f_{w,k,c}}} = \bar{c} c \sum_{n=0}^\infty
  \frac{\|w\|^{2(n+1)}}{n!(n+1)!} \sqrt{G_\lambda(n, k)\, G_\lambda(n + 1, k)}$$
on `WeightedBergmanHilbert lam`. -/
theorem mul_conj_expectationBounded_bergmanPhaseOp_bergmanPaperState (lam : ℝ) [Fact (1 < lam)]
    (w : ℂ) (k : ℕ) (c : ℂ) :
    w * starRingEnd ℂ (expectationBounded (bergmanPhaseOp lam) (bergmanPaperState lam w k c)) =
      (starRingEnd ℂ c * c) *
        ((∑' n : ℕ, ((‖w‖ ^ 2) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          Real.sqrt (bergmanWeightFactor lam (n + 1) k * bergmanWeightFactor lam n k) : ℝ) :
          ℂ) := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  rw [expectationBounded_def, bergmanPhaseOp_def, ← inner_conj_symm, starRingEnd_self_apply,
    ← (bergmanBasis lam).tsum_inner_mul_inner
      (phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c))
      (bergmanPaperState lam w k c)]
  have htsum_eq :
      (∑' i : ℕ,
        ⟪phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c), bergmanBasis lam i⟫_ℂ *
        ⟪bergmanBasis lam i, bergmanPaperState lam w k c⟫_ℂ) =
      (∑' i : ℕ, starRingEnd ℂ ⟪bergmanBasis lam i,
          phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)⟫_ℂ *
        ⟪bergmanBasis lam i, bergmanPaperState lam w k c⟫_ℂ) :=
    tsum_congr fun i ↦
      congrArg (· * ⟪bergmanBasis lam i, bergmanPaperState lam w k c⟫_ℂ)
        (inner_conj_symm
          (phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c))
          (bergmanBasis lam i)).symm
  rw [htsum_eq]
  have hsum_all : Summable (fun m : ℕ ↦
      starRingEnd ℂ ⟪bergmanBasis lam m,
        phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)⟫_ℂ *
      ⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hu : Summable (fun m : ℕ ↦
        ‖⟪bergmanBasis lam m,
          phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)⟫_ℂ‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (bergmanBasis lam).repr_apply_apply] using
        (lp.memℓp ((bergmanBasis lam).repr
          (phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)))).summable hp
    have hv : Summable (fun m : ℕ ↦
        ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, (bergmanBasis lam).repr_apply_apply] using
        (lp.memℓp ((bergmanBasis lam).repr (bergmanPaperState lam w k c))).summable hp
    refine Summable.of_norm_bounded ((hu.add hv).div_const 2) fun m ↦ ?_
    rw [norm_mul, starRingEnd_apply, norm_star]
    nlinarith [sq_nonneg (‖⟪bergmanBasis lam m,
        phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)⟫_ℂ‖ -
      ‖⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ‖)]
  rw [← hsum_all.sum_add_tsum_nat_add k]
  have hhead :
      ∑ m ∈ Finset.range k,
        starRingEnd ℂ ⟪bergmanBasis lam m,
          phaseOp (bergmanBasis lam) (bergmanPaperState lam w k c)⟫_ℂ *
        ⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hm0 : ⟪bergmanBasis lam m, bergmanPaperState lam w k c⟫_ℂ = 0 := by
        simpa only [(bergmanBasis lam).repr_apply_apply] using
          repr_bergmanPaperState_of_lt lam w (Finset.mem_range.mp hm) c
      rw [hm0, mul_zero]
  rw [hhead, zero_add, ← tsum_mul_left, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hc1 : ⟪bergmanBasis lam (n + k + 1), bergmanPaperState lam w k c⟫_ℂ =
      c * (w ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) *
        (Real.sqrt (bergmanWeightFactor lam (n + 1) k) : ℂ) := by
    rw [show n + k + 1 = (n + 1) + k by omega]
    simpa only [(bergmanBasis lam).repr_apply_apply] using
      repr_bergmanPaperState_add lam w k (n + 1) c
  have hc0 : ⟪bergmanBasis lam (n + k), bergmanPaperState lam w k c⟫_ℂ =
      c * (w ^ n / (n.factorial : ℂ)) * (Real.sqrt (bergmanWeightFactor lam n k) : ℂ) := by
    simpa only [(bergmanBasis lam).repr_apply_apply] using
      repr_bergmanPaperState_add lam w k n c
  rw [inner_basis_phaseOp, hc1, hc0, map_mul, map_mul, map_div₀, map_pow,
    Complex.conj_natCast, Complex.conj_ofReal]
  have hsqrt :
      ((Real.sqrt (bergmanWeightFactor lam (n + 1) k) : ℝ) : ℂ) *
        ((Real.sqrt (bergmanWeightFactor lam n k) : ℝ) : ℂ) =
      (Real.sqrt (bergmanWeightFactor lam (n + 1) k * bergmanWeightFactor lam n k) : ℂ) := by
    rw [← Complex.ofReal_mul,
      Real.sqrt_mul (bergmanWeightFactor_pos hlam0 (n + 1) k).le]
  calc
    w * ((starRingEnd ℂ c * (starRingEnd ℂ w ^ (n + 1) / (((n + 1).factorial : ℕ) : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam (n + 1) k) : ℂ)) *
        (c * (w ^ n / (n.factorial : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam n k) : ℂ))) =
      (starRingEnd ℂ c * c) * ((w * starRingEnd ℂ w ^ (n + 1)) * w ^ n) /
        ((((n + 1).factorial : ℕ) : ℂ) * (n.factorial : ℂ)) *
        (((Real.sqrt (bergmanWeightFactor lam (n + 1) k) : ℝ) : ℂ) *
          ((Real.sqrt (bergmanWeightFactor lam n k) : ℝ) : ℂ)) := by ring
    _ = (starRingEnd ℂ c * c) * ((w * starRingEnd ℂ w) ^ (n + 1)) /
          ((((n + 1).factorial : ℕ) : ℂ) * (n.factorial : ℂ)) *
          (Real.sqrt (bergmanWeightFactor lam (n + 1) k * bergmanWeightFactor lam n k) : ℂ) := by
          rw [hsqrt]; congr 2; rw [mul_pow]; ring
    _ = ((‖c‖ ^ 2 * ((‖w‖ ^ 2) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
          Real.sqrt (bergmanWeightFactor lam (n + 1) k * bergmanWeightFactor lam n k) : ℝ) :
          ℂ) := by
          rw [Complex.mul_conj', Complex.conj_mul', ← Complex.ofReal_pow]
          push_cast; ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) *
          (((‖w‖ ^ 2) ^ (n + 1) / ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))) *
            Real.sqrt (bergmanWeightFactor lam (n + 1) k * bergmanWeightFactor lam n k) : ℝ) := by
          rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul]

/-- At `k = 0`, `bergmanPaperState lam w 0 c` satisfies the consistency equation
$\langle N \rangle_{f_{w,0,c}} - w \overline{\langle \Phi_\lambda \rangle_{f_{w,0,c}}} = 0$. -/
theorem expectation_bergmanPaperState_sub_zero (lam : ℝ) [Fact (1 < lam)] (w : ℂ) {c : ℂ}
    (hc : ((bergmanNormSeries lam 0 (‖w‖ ^ 2) : ℝ) : ℂ) = (starRingEnd ℂ c * c)⁻¹) :
    expectationUnbounded (bergmanNumberOp lam) (bergmanPaperState lam w 0 c)
        (bergmanPaperState_mem_numberOp_domain lam w 0 c) -
      w * starRingEnd ℂ
        (expectationBounded (bergmanPhaseOp lam) (bergmanPaperState lam w 0 c)) = 0 := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  rw [expectationUnbounded_bergmanNumberOp_bergmanPaperState lam w 0 hc,
    mul_conj_expectationBounded_bergmanPhaseOp_bergmanPaperState]
  simp [bergmanWeightFactor_zero_right hlam0]

private lemma bergmanBasisCoeff_le_nat_add_one {lam : ℝ} (hlam1 : 1 ≤ lam) (hlam2 : lam ≤ 2)
    (n : ℕ) :
    bergmanBasisCoeff lam n ≤ (n + 1 : ℝ) := by
  have hlam0 : 0 < lam := by linarith
  rw [bergmanBasisCoeff_def]
  have hdiv_le : Real.Gamma ((n : ℝ) + lam) / ((n.factorial : ℝ) * Real.Gamma lam) ≤
      (n + 1 : ℝ) := by
    have hGamma_le : Real.Gamma ((n : ℝ) + lam) ≤ ((n + 1).factorial : ℝ) * Real.Gamma lam := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hpos : 0 < (n : ℝ) + lam := by positivity
        rw [show ((n + 1 : ℕ) : ℝ) + lam = ((n : ℝ) + lam) + 1 by push_cast; ring,
          Real.Gamma_add_one hpos.ne', Nat.factorial_succ (n + 1), Nat.cast_mul]
        have hstep : (n : ℝ) + lam ≤ ((n + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
        calc ((n : ℝ) + lam) * Real.Gamma ((n : ℝ) + lam)
            ≤ ((n + 1 + 1 : ℕ) : ℝ) * (((n + 1).factorial : ℝ) * Real.Gamma lam) :=
              mul_le_mul hstep ih (Real.Gamma_pos_of_pos (by positivity)).le (by positivity)
          _ = ((n + 1 + 1 : ℕ) : ℝ) * ((n + 1).factorial : ℝ) * Real.Gamma lam := by ring
    have hden : 0 < (n.factorial : ℝ) * Real.Gamma lam :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (Real.Gamma_pos_of_pos hlam0)
    rw [div_le_iff₀ hden]
    rw [Nat.factorial_succ n, Nat.cast_mul] at hGamma_le
    push_cast at hGamma_le ⊢
    calc Real.Gamma ((n : ℝ) + lam)
        ≤ ((n : ℝ) + 1) * (n.factorial : ℝ) * Real.Gamma lam := hGamma_le
      _ = ((n : ℝ) + 1) * ((n.factorial : ℝ) * Real.Gamma lam) := by ring
  refine (Real.sqrt_le_sqrt hdiv_le).trans ?_
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private lemma summable_nat_add_one_mul_pow_div_factorial (r : ℝ) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℝ) * (|r| ^ n / (n.factorial : ℝ)))) := by
  let prev : ℕ → ℝ
    | 0 => 0
    | n + 1 => |r| * (|r| ^ n / (n.factorial : ℝ))
  have hprev : Summable prev := by
    rw [← summable_nat_add_iff 1]
    exact (Real.summable_pow_div_factorial |r|).mul_left |r|
  have h2 := Real.summable_pow_div_factorial |r|
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) (hprev.add h2)
  rcases n with _ | n
  · simp [prev]
  · simp only [prev, Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.cast_mul, pow_succ']
    have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hn1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h1' : ((n : ℝ) + 1 + 1) * (|r| * |r| ^ n / (((n : ℝ) + 1) * (n.factorial : ℝ))) =
        |r| * (|r| ^ n / (n.factorial : ℝ)) +
          |r| * |r| ^ n / (((n : ℝ) + 1) * (n.factorial : ℝ)) := by
      push_cast at hn1 ⊢
      field_simp [hfac.ne', hn1.ne']
    exact h1'.le

/-- **Hardy-space $\lambda \to 1^+$ limit (Section 3, Conclusion)**: for every `w : ℂ`, `k : ℕ`,
`c : ℂ`, and `z ∈ Metric.ball (0 : ℂ) 1`, as `lam → 1⁺`,
`bergmanPaperState lam w k c z` converges to `c * z ^ k * Complex.exp (w * z)`. -/
theorem tendsto_bergmanPaperState_apply_nhdsGT_one (w : ℂ) (k : ℕ) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto
      (fun lam : ℝ ↦ if h : 1 < lam then @bergmanPaperState lam ⟨h⟩ w k c z else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 (c * z ^ k * Complex.exp (w * z))) := by
  have hexp : HasSum (fun n : ℕ ↦ (w ^ n / (n.factorial : ℂ)) * z ^ n) (Complex.exp (w * z)) := by
    rw [Complex.exp_eq_exp_ℂ]
    refine (NormedSpace.expSeries_div_hasSum_exp (w * z)).congr_fun fun n ↦ ?_
    rw [mul_pow, div_mul_eq_mul_div]
  have htsum_lim :
      Tendsto
        (fun lam : ℝ ↦
          ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * (bergmanBasisCoeff lam n : ℂ) * z ^ n)
        (𝓝[>] (1 : ℝ)) (𝓝 (Complex.exp (w * z))) := by
    rw [← hexp.tsum_eq]
    refine tendsto_tsum_of_dominated_convergence
      (summable_nat_add_one_mul_pow_div_factorial (‖w‖ * ‖z‖)) (fun n ↦ ?_) ?_
    · have hcoeff : Tendsto (fun lam : ℝ ↦ (bergmanBasisCoeff lam n : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp
          (tendsto_bergmanBasisCoeff_nhdsGT_one n)
      simpa using
        ((tendsto_const_nhds (x := w ^ n / (n.factorial : ℂ))).mul hcoeff).mul_const (z ^ n)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with lam hlam n
      rw [norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg (bergmanBasisCoeff_pos (by linarith [hlam.1]) n).le]
      calc (‖w‖ ^ n / (n.factorial : ℝ)) * bergmanBasisCoeff lam n * ‖z‖ ^ n
          = bergmanBasisCoeff lam n * ((‖w‖ * ‖z‖) ^ n / (n.factorial : ℝ)) := by
            rw [mul_pow]; ring
        _ ≤ (n + 1 : ℝ) * (|‖w‖ * ‖z‖| ^ n / (n.factorial : ℝ)) := by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_right
              (bergmanBasisCoeff_le_nat_add_one hlam.1.le hlam.2.le n) (by positivity)
  have hprod := (tendsto_const_nhds (x := c * z ^ k)).mul htsum_lim
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  have : Fact (1 < lam) := ⟨hlam⟩
  split_ifs with h1
  · rw [bergmanPaperState_apply_of_mem lam w k c hz]
    refine congrArg ((c * z ^ k) * ·) (tsum_congr fun n ↦ ?_)
    rw [bergmanBasis_apply_of_mem lam n hz, mul_assoc]
  · exact absurd (show 1 < lam from hlam) h1

/-- At `k = 0`, `bergmanPaperState lam w 0 c` coincides with `shiftedCoherentState (bergmanBasis
lam) w 0 c` and is a minimum uncertainty state whenever
`I_{0,λ}(‖w‖²) = (conj c * c)⁻¹`. -/
theorem isMinUncertaintyState_bergmanPaperState_zero (lam : ℝ) [Fact (1 < lam)] (w : ℂ) {c : ℂ}
    (hc : ((bergmanNormSeries lam 0 (‖w‖ ^ 2) : ℝ) : ℂ) = (starRingEnd ℂ c * c)⁻¹) :
    IsMinUncertaintyState (bergmanBasis lam) (bergmanPaperState lam w 0 c) := by
  have hlam0 : 0 < lam := by linarith [(Fact.out : 1 < lam)]
  have heq : bergmanPaperState lam w 0 c = shiftedCoherentState (bergmanBasis lam) w 0 c := by
    apply (bergmanBasis lam).repr.injective; ext n
    have h1 : (bergmanBasis lam).repr (bergmanPaperState lam w 0 c) (n + 0) =
        c * (w ^ n / (n.factorial : ℂ)) * (Real.sqrt (bergmanWeightFactor lam n 0) : ℂ) :=
      repr_bergmanPaperState_add lam w 0 n c
    rw [add_zero, bergmanWeightFactor_zero_right hlam0, Real.sqrt_one, Complex.ofReal_one,
      mul_one, (bergmanBasis lam).repr_apply_apply] at h1
    rw [(bergmanBasis lam).repr_apply_apply, (bergmanBasis lam).repr_apply_apply]
    have h2 := (hasSum_shiftedCoherentState (bergmanBasis lam) w 0 c).mapL
      (innerSL ℂ (bergmanBasis lam n))
    have hterm : ∀ j : ℕ,
        innerSL ℂ (bergmanBasis lam n)
          ((c * (w ^ j / (j.factorial : ℂ))) • bergmanBasis lam (j + 0)) =
        if j = n then c * (w ^ n / (n.factorial : ℂ)) else 0 := fun j ↦ by
      simp only [innerSL_apply_apply, inner_smul_right, add_zero]
      by_cases hjn : j = n
      · subst hjn
        rw [inner_self_eq_norm_sq_to_K, (bergmanBasis lam).orthonormal.1]
        simp
      · rw [(bergmanBasis lam).orthonormal.2 (Ne.symm hjn), mul_zero]
        simp [hjn]
    simp_rw [hterm] at h2
    exact h1.trans (h2.unique (hasSum_ite_eq n _)).symm
  rw [heq, isMinUncertaintyState_iff_shiftedCoherentState]
  refine ⟨w, 0, c, ?_, rfl⟩
  have hnorm1 : ‖shiftedCoherentState (bergmanBasis lam) w 0 c‖ ^ 2 = 1 := by
    rw [← heq, (norm_bergmanPaperState_eq_one_iff lam w 0 c).mpr hc, one_pow]
  simpa [norm_sq_shiftedCoherentState] using hnorm1

/-- **Counterexample for `k ≥ 1`, `w ≠ 0`, `λ > 1` (`arXiv:2307.07152v1`, Theorem 1.2
`\eqref{e:para}`)**: at `lam = 2 > 1`, `w = 1`, `k = 1`, and
`c = (Real.sqrt (bergmanNormSeries 2 1 1))⁻¹`, `bergmanPaperState 2 1 1 c` has unit norm in
`WeightedBergmanHilbert 2` (satisfying `I_{1,2}(‖1‖²) = (conj c * c)⁻¹`), yet is **not** a
minimum uncertainty state for `(bergmanNumberOp 2, bergmanPhaseOp 2)`. -/
theorem not_isMinUncertaintyState_bergmanPaperState_two_one_one :
    let : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
    let c : ℂ := (((Real.sqrt (bergmanNormSeries 2 1 1))⁻¹ : ℝ) : ℂ)
    ‖bergmanPaperState 2 1 1 c‖ = 1 ∧
      ¬ IsMinUncertaintyState (bergmanBasis 2) (bergmanPaperState 2 1 1 c) := by
  let : Fact (1 < (2 : ℝ)) := ⟨by norm_num⟩
  let r : ℝ := (Real.sqrt (bergmanNormSeries 2 1 1))⁻¹
  let c : ℂ := (r : ℂ)
  have hI_pos : 0 < bergmanNormSeries 2 1 1 :=
    bergmanNormSeries_pos (by norm_num) 1 zero_le_one
  have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hI_pos)
  have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hnorm1 : ‖bergmanPaperState 2 1 1 c‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [one_pow, norm_sq_bergmanPaperState]
    change ‖(r : ℂ)‖ ^ 2 * bergmanNormSeries 2 1 (‖(1 : ℂ)‖ ^ 2) = 1
    rw [norm_one, one_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hI_pos.le, inv_mul_cancel₀ hI_pos.ne']
  refine ⟨hnorm1, fun hmin ↦ ?_⟩
  rcases (isMinUncertaintyState_iff_exists_eq (bergmanBasis 2) (bergmanPaperState 2 1 1 c)).mp hmin
    with ⟨_, hf_dom, w', κ, heq⟩
  have hG0 : bergmanWeightFactor 2 0 1 = 1 / 2 := by
    rw [bergmanWeightFactor_def]
    simp only [Nat.cast_zero, zero_add]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG3 : Real.Gamma (((0 + 1 : ℕ) : ℝ) + 2) = 2 := by
      rw [show (((0 + 1 : ℕ) : ℝ) + 2) = ((2 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG2, hG3]; norm_num
  have hG1 : bergmanWeightFactor 2 1 1 = 2 / 3 := by
    rw [bergmanWeightFactor_def]
    simp only [Nat.cast_one]
    have hG3 : Real.Gamma (1 + 2 : ℝ) = 2 := by
      rw [show (1 + 2 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG4 : Real.Gamma (((1 + 1 : ℕ) : ℝ) + 2) = 6 := by
      rw [show (((1 + 1 : ℕ) : ℝ) + 2) = ((3 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG3, hG4]; norm_num
  have hG2 : bergmanWeightFactor 2 2 1 = 3 / 4 := by
    rw [bergmanWeightFactor_def]
    simp only [Nat.cast_ofNat]
    have hG4 : Real.Gamma (2 + 2 : ℝ) = 6 := by
      rw [show (2 + 2 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    have hG5 : Real.Gamma (((2 + 1 : ℕ) : ℝ) + 2) = 24 := by
      rw [show (((2 + 1 : ℕ) : ℝ) + 2) = ((4 : ℕ) : ℝ) + 1 by norm_num,
        Real.Gamma_nat_eq_factorial]
      norm_num
    rw [hG4, hG5]; norm_num
  have hr1 : (bergmanBasis 2).repr (bergmanPaperState 2 1 1 c) 1 =
      c * (Real.sqrt (1 / 2) : ℂ) := by
    simpa [hG0] using repr_bergmanPaperState_add 2 1 1 0 c
  have hr2 : (bergmanBasis 2).repr (bergmanPaperState 2 1 1 c) 2 =
      c * (Real.sqrt (2 / 3) : ℂ) := by
    simpa [hG1] using repr_bergmanPaperState_add 2 1 1 1 c
  have hr3 : (bergmanBasis 2).repr (bergmanPaperState 2 1 1 c) 3 =
      c * ((1 / 2 : ℂ) * (Real.sqrt (3 / 4) : ℂ)) := by
    have h := repr_bergmanPaperState_add 2 1 1 2 c
    simp only [hG2, one_pow, Nat.factorial_two, Nat.cast_ofNat] at h
    simpa [mul_assoc] using h
  have h1 := congrArg (fun u : WeightedBergmanHilbert 2 ↦ (bergmanBasis 2).repr u 1) heq
  change (bergmanBasis 2).repr (numberOp (bergmanBasis 2) ⟨bergmanPaperState 2 1 1 c, hf_dom⟩) 1 =
    (bergmanBasis 2).repr
      (w' • (phaseOp (bergmanBasis 2)).adjoint (bergmanPaperState 2 1 1 c) +
        κ • bergmanPaperState 2 1 1 c) 1 at h1
  simp only [repr_numberOp, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_succ,
    repr_bergmanPaperState_of_lt 2 1 (by omega : 0 < 1) c, mul_zero, zero_add,
    Nat.cast_one, one_mul] at h1
  rw [hr1] at h1
  have hs0_ne : (Real.sqrt (1 / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hκ : κ = 1 :=
    mul_left_cancel₀ (mul_ne_zero hc_ne hs0_ne) (by linear_combination -h1)
  have h2 := congrArg (fun u : WeightedBergmanHilbert 2 ↦ (bergmanBasis 2).repr u 2) heq
  change (bergmanBasis 2).repr (numberOp (bergmanBasis 2) ⟨bergmanPaperState 2 1 1 c, hf_dom⟩) 2 =
    (bergmanBasis 2).repr
      (w' • (phaseOp (bergmanBasis 2)).adjoint (bergmanPaperState 2 1 1 c) +
        κ • bergmanPaperState 2 1 1 c) 2 at h2
  simp only [repr_numberOp, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_succ, hκ, one_mul,
    Nat.cast_ofNat] at h2
  rw [hr1, hr2] at h2
  have hw'1 : w' * (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt (2 / 3) : ℂ) :=
    mul_left_cancel₀ hc_ne (by linear_combination -h2)
  have h3 := congrArg (fun u : WeightedBergmanHilbert 2 ↦ (bergmanBasis 2).repr u 3) heq
  change (bergmanBasis 2).repr (numberOp (bergmanBasis 2) ⟨bergmanPaperState 2 1 1 c, hf_dom⟩) 3 =
    (bergmanBasis 2).repr
      (w' • (phaseOp (bergmanBasis 2)).adjoint (bergmanPaperState 2 1 1 c) +
        κ • bergmanPaperState 2 1 1 c) 3 at h3
  simp only [repr_numberOp, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, repr_phaseOp_adjoint_succ, hκ, one_mul,
    Nat.cast_ofNat] at h3
  rw [hr2, hr3] at h3
  have hw'2 : w' * (Real.sqrt (2 / 3) : ℂ) = (Real.sqrt (3 / 4) : ℂ) :=
    mul_left_cancel₀ hc_ne (by linear_combination -h3)
  have hcross :
      ((Real.sqrt (2 / 3) : ℂ)) ^ 2 =
      (Real.sqrt (3 / 4) : ℂ) * (Real.sqrt (1 / 2) : ℂ) := by
    calc ((Real.sqrt (2 / 3) : ℂ)) ^ 2
        = (w' * (Real.sqrt (1 / 2) : ℂ)) * (Real.sqrt (2 / 3) : ℂ) := by rw [hw'1, sq]
      _ = (w' * (Real.sqrt (2 / 3) : ℂ)) * (Real.sqrt (1 / 2) : ℂ) := by ring
      _ = (Real.sqrt (3 / 4) : ℂ) * (Real.sqrt (1 / 2) : ℂ) := by rw [hw'2]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by norm_num), Complex.ofReal_inj] at hcross
  have hsq_eq := congrArg (fun x : ℝ ↦ x ^ 2) hcross
  rw [Real.sq_sqrt (by norm_num)] at hsq_eq
  norm_num at hsq_eq

end BergmanPaperState

/-! ### 3. Repaired Theorem 1.2: Exact Minimum Uncertainty States on $\mathcal{H}_\lambda$ -/

section BergmanMinimumUncertainty

/-- The exact weighted Bergman minimum uncertainty coherent state
$$\tilde{f}_{w,k,c} = c (\Phi_\lambda^*)^k \sum_{n=0}^\infty \frac{w^n}{n!} e_n =
  c \sum_{n=0}^\infty \frac{w^n}{n!} e_{n+k}$$
in `WeightedBergmanHilbert lam` ($\lambda > 1$). -/
def bergmanCoherentState (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    WeightedBergmanHilbert lam :=
  shiftedCoherentState (bergmanBasis lam) w k c

/-- Definitional expansion of `bergmanCoherentState`. -/
theorem bergmanCoherentState_def (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ) :
    bergmanCoherentState lam w k c = shiftedCoherentState (bergmanBasis lam) w k c :=
  rfl

/-- Interior series representation
$\tilde{f}_{w,k,c}(z) = c \sum_{n=0}^\infty \frac{w^n}{n!} e_{n+k}(z)$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem bergmanCoherentState_apply_of_mem (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) (c : ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bergmanCoherentState lam w k c z =
      c * ∑' n : ℕ, (w ^ n / (n.factorial : ℂ)) * bergmanBasis lam (n + k) z := by
  have h1 := ((hasSum_shiftedCoherentState (bergmanBasis lam) w k c).mapL
    (WeightedBergmanHilbert.evalCLM lam z hz)).tsum_eq
  rw [WeightedBergmanHilbert.evalCLM_apply, ← bergmanCoherentState_def] at h1
  have hterm :
      (fun n : ℕ ↦ WeightedBergmanHilbert.evalCLM lam z hz
        ((c * (w ^ n / (n.factorial : ℂ))) • bergmanBasis lam (n + k))) =
      (fun n : ℕ ↦ c * ((w ^ n / (n.factorial : ℂ)) * bergmanBasis lam (n + k) z)) := by
    ext n
    rw [WeightedBergmanHilbert.evalCLM_apply, WeightedBergmanHilbert.smul_apply, mul_assoc]
  rw [hterm, tsum_mul_left] at h1
  exact h1.symm

private lemma bergman_norm_sq_mul_tsum_eq_one_iff (lam : ℝ) [Fact (1 < lam)] (w c : ℂ) :
    ‖c‖ ^ 2 * (∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2) = 1 ↔
      ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
        (starRingEnd ℂ c * c)⁻¹ := by
  let b := bergmanBasis lam
  set S : ℝ := ∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2
  have h0 : b.repr (coherentBaseVec b w) 0 = 1 := by simp
  have hne : coherentBaseVec b w ≠ 0 := fun h ↦ by simp [h] at h0
  have hS_pos : 0 < S := by
    dsimp only [S]
    rw [← norm_sq_coherentBaseVec b w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_inj]
  constructor
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0' ↦ by rw [h0', zero_mul] at h; exact zero_ne_one h
    exact eq_inv_of_mul_eq_one_right h
  · intro h
    have hc2 : ‖c‖ ^ 2 ≠ 0 := fun h0' ↦ by rw [h0', inv_zero] at h; exact hS_pos.ne' h
    rw [h, mul_inv_cancel₀ hc2]

/-- **Complete classification of minimum number-phase uncertainty states on
$\mathcal{H}_\lambda(\mathbb{D})$ (`arXiv:2307.07152v1`, Theorem 1.2 repaired)** for $\lambda > 1$:
`f : WeightedBergmanHilbert lam` is a minimum uncertainty state for
`(bergmanNumberOp lam, bergmanPhaseOp lam)` if and only if
`f = bergmanCoherentState lam w k c` for some `w : ℂ`, `k : ℕ`, and `c : ℂ` satisfying
`∑'_{n=0}^∞ ‖w‖^(2n) / (n!)² = (conj c * c)⁻¹`. -/
theorem isMinUncertaintyState_bergman_iff (lam : ℝ) [Fact (1 < lam)]
    (f : WeightedBergmanHilbert lam) :
    IsMinUncertaintyState (bergmanBasis lam) f ↔
      ∃ (w : ℂ) (k : ℕ) (c : ℂ),
        ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
          (starRingEnd ℂ c * c)⁻¹ ∧
        f = bergmanCoherentState lam w k c := by
  rw [isMinUncertaintyState_iff_shiftedCoherentState]
  refine exists_congr fun w ↦ exists_congr fun k ↦ exists_congr fun c ↦ ?_
  rw [bergman_norm_sq_mul_tsum_eq_one_iff lam w c, bergmanCoherentState_def]

/-- **Expectation consistency identity on $\mathcal{H}_\lambda(\mathbb{D})$**: for every
normalized weighted Bergman minimum uncertainty state `f = bergmanCoherentState lam w k c`,
$\langle N \rangle_f - w \overline{\langle \Phi_\lambda \rangle_f} = k$. -/
theorem expectation_bergmanCoherentState_sub (lam : ℝ) [Fact (1 < lam)] (w : ℂ) (k : ℕ) {c : ℂ}
    (hc : ((∑' n : ℕ, ‖w‖ ^ (2 * n) / (n.factorial : ℝ) ^ 2 : ℝ) : ℂ) =
      (starRingEnd ℂ c * c)⁻¹) :
    expectationUnbounded (bergmanNumberOp lam) (bergmanCoherentState lam w k c)
        (shiftedCoherentState_mem_numberOp_domain _ w k c) -
      w * starRingEnd ℂ
        (expectationBounded (bergmanPhaseOp lam) (bergmanCoherentState lam w k c)) =
      (k : ℂ) :=
  expectation_shiftedCoherentState_sub (bergmanBasis lam) w k
    ((bergman_norm_sq_mul_tsum_eq_one_iff lam w c).mpr hc)

end BergmanMinimumUncertainty

end Papers.arxiv_2307_07152

end
