module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nourredine Houari and Faouzi Haddouchi,
   "Solvability of a sixth-order boundary value problem with multi-point and multi-term
   integral boundary conditions", arXiv:2311.02755 (v2), https://arxiv.org/abs/2311.02755.
   Original paper copyright (c) 2023 Nourredine Houari and Faouzi Haddouchi, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.IntegralOperator.CompactKernel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Sixth-Order Boundary Value Problem and Green's Function

Defines the standing parameters for the nonlocal multi-point and multi-term integral sixth-order
boundary value problem from Houari and Haddouchi (`arXiv:2311.02755v2`), the Green's kernel $G$,
its antiderivative $K$, the full boundary-value kernel $H$, authentic $C^6$ boundary-value
solution predicates (`IsLinearBVP6Sol`, `IsBVP6Sol`), Lemma 2.7 on positivity and two-sided
bounds for $G$ and $K$, the closed-form integral $\int_0^1 G(1, s)\,\mathrm{d}s = \frac{1}{1440}$,
$L^1$-continuity of $H$ on `[0, 1]`, and the kernel bound $|H(t, s)| \le C G(1, s)$.

## Main declarations

- `Papers.arxiv_2311_02755.NonlocalBVP6`, `Papers.arxiv_2311_02755.NonlocalBVP6.leftIdx`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.rightIdx`, `Papers.arxiv_2311_02755.NonlocalBVP6.mu`:
  standing multi-point / multi-term integral parameters $(m \ge 2, \alpha_i, \beta_i, \eta_i)$ and
  resonance denominator $\mu$.
- `Papers.arxiv_2311_02755.greenKernel`, `Papers.arxiv_2311_02755.antiderivGreenKernel`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.fullGreenKernel`: Green's function $G(t, s)$,
  antiderivative $K(t, s)$, and full kernel $H(t, s)$.
- `Papers.arxiv_2311_02755.NonlocalBVP6.linearSol`, `Papers.arxiv_2311_02755.IsLinearBVP6Sol`,
  `Papers.arxiv_2311_02755.IsBVP6Sol`: linear integral solution operator and authentic
  $C^6([0, 1])$ linear and nonlinear BVP solution predicates.
- `Papers.arxiv_2311_02755.greenKernel_nonneg`,
  `Papers.arxiv_2311_02755.antiderivGreenKernel_nonneg`,
  `Papers.arxiv_2311_02755.pow_mul_greenKernel_one_le`,
  `Papers.arxiv_2311_02755.greenKernel_le_one`,
  `Papers.arxiv_2311_02755.pow_mul_antiderivGreenKernel_one_le`,
  `Papers.arxiv_2311_02755.antiderivGreenKernel_le_one`: positivity and two-sided bounds for $G$
  and $K$ (Lemma 2.7).
- `Papers.arxiv_2311_02755.integral_greenKernel_one`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.isL1ContinuousKernel_fullGreenKernel`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.abs_fullGreenKernel_le`: closed-form integral
  $\frac{1}{1440}$, $L^1$-continuity, and uniform kernel domination on `[0, 1]`.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2311.02755v2`):
- Section 1, `\eqref{eq001}`–`\eqref{eq002}` (`(H2)`):
  `Papers.arxiv_2311_02755.NonlocalBVP6`, `Papers.arxiv_2311_02755.IsLinearBVP6Sol`,
  `Papers.arxiv_2311_02755.IsBVP6Sol`
- Section 2, `\mu` (line 152), `\eqref{eqsol}`, `\eqref{eq004}`, `\eqref{eq004(2)}`:
  `Papers.arxiv_2311_02755.NonlocalBVP6.mu`, `Papers.arxiv_2311_02755.greenKernel`,
  `Papers.arxiv_2311_02755.antiderivGreenKernel`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.fullGreenKernel`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.linearSol`
- Section 2, Lemma 2.7: `Papers.arxiv_2311_02755.greenKernel_nonneg`,
  `Papers.arxiv_2311_02755.antiderivGreenKernel_nonneg`,
  `Papers.arxiv_2311_02755.pow_mul_greenKernel_one_le`,
  `Papers.arxiv_2311_02755.greenKernel_le_one`,
  `Papers.arxiv_2311_02755.pow_mul_antiderivGreenKernel_one_le`,
  `Papers.arxiv_2311_02755.antiderivGreenKernel_le_one`
- Section 3, `\int_0^1 G(1, s) ds` and full-kernel continuity/bound:
  `Papers.arxiv_2311_02755.integral_greenKernel_one`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.isL1ContinuousKernel_fullGreenKernel`,
  `Papers.arxiv_2311_02755.NonlocalBVP6.abs_fullGreenKernel_le`

## Formalization Notes

None for the statements formalized in this file.
-/

public section

namespace Papers.arxiv_2311_02755

open MeasureTheory Set Filter
open scoped BigOperators Topology

/-- Standing parameters for the sixth-order multi-point and multi-term integral boundary value
problem: integer node count $m \ge 2$, integral weights $\alpha_1, \ldots, \alpha_{m-1}$, point
weights $\beta_1, \ldots, \beta_m$, and strictly increasing interior nodes
$0 < \eta_1 < \dots < \eta_m \le 1$. -/
@[ext]
structure NonlocalBVP6 where
  /-- Number of boundary nodes $m \ge 2$. -/
  m : ℕ
  /-- Lower bound $2 \le m$. -/
  hm : 2 ≤ m
  /-- Coefficients $\alpha_i$ of the integral boundary terms on $[\eta_i, \eta_{i+1}]$. -/
  α : Fin (m - 1) → ℝ
  /-- Coefficients $\beta_i$ of the multi-point boundary terms at $\eta_i$. -/
  β : Fin m → ℝ
  /-- Boundary nodes $\eta_1, \ldots, \eta_m \in (0, 1]$. -/
  η : Fin m → ℝ
  /-- Strict positivity of the first node $0 < \eta_1$. -/
  η_pos : 0 < η ⟨0, Nat.lt_of_lt_of_le (by norm_num) hm⟩
  /-- Strict monotonicity $\eta_1 < \dots < \eta_m$. -/
  η_strictMono : StrictMono η
  /-- Upper bound $\eta_m \le 1$. -/
  η_le_one : η ⟨m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by norm_num) hm) Nat.one_pos⟩ ≤ 1

namespace NonlocalBVP6

/-- Lower node index embedding `Fin (P.m - 1) ↪ Fin P.m` sending `i` to `i`. -/
def leftIdx (P : NonlocalBVP6) (i : Fin (P.m - 1)) : Fin P.m :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le P.m 1)⟩

/-- Upper node index embedding `Fin (P.m - 1) ↪ Fin P.m` sending `i` to `i + 1`. -/
def rightIdx (P : NonlocalBVP6) (i : Fin (P.m - 1)) : Fin P.m :=
  ⟨i.1 + 1, by have := i.2; omega⟩

/-- Value formula for `NonlocalBVP6.leftIdx`. -/
@[simp]
lemma leftIdx_val (P : NonlocalBVP6) (i : Fin (P.m - 1)) : (P.leftIdx i).1 = i.1 := by
  rfl

/-- Value formula for `NonlocalBVP6.rightIdx`. -/
@[simp]
lemma rightIdx_val (P : NonlocalBVP6) (i : Fin (P.m - 1)) : (P.rightIdx i).1 = i.1 + 1 := by
  rfl

/-- Rewriting `P.η (P.leftIdx i)` to a matching `Fin P.m` index `j`. -/
lemma eta_leftIdx (P : NonlocalBVP6) {i : Fin (P.m - 1)} {j : Fin P.m} (h : i.1 = j.1) :
    P.η (P.leftIdx i) = P.η j :=
  congrArg P.η (Fin.ext (by rw [leftIdx_val, h]))

/-- Rewriting `P.η (P.rightIdx i)` to a matching `Fin P.m` index `j`. -/
lemma eta_rightIdx (P : NonlocalBVP6) {i : Fin (P.m - 1)} {j : Fin P.m} (h : i.1 + 1 = j.1) :
    P.η (P.rightIdx i) = P.η j :=
  congrArg P.η (Fin.ext (by rw [rightIdx_val, h]))

/-- Every node $\eta_j$ belongs to $(0, 1]$. -/
lemma η_mem_Ioc (P : NonlocalBVP6) (j : Fin P.m) : P.η j ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have hj0 : (⟨0, Nat.lt_of_lt_of_le (by norm_num) P.hm⟩ : Fin P.m) ≤ j :=
      Fin.le_def.mpr (Nat.zero_le j.1)
    exact lt_of_lt_of_le P.η_pos (P.η_strictMono.monotone hj0)
  · have hjm : j ≤ ⟨P.m - 1, Nat.sub_lt (Nat.lt_of_lt_of_le (by norm_num) P.hm) Nat.one_pos⟩ :=
      Fin.le_def.mpr (Nat.le_pred_of_lt j.2)
    exact (P.η_strictMono.monotone hjm).trans P.η_le_one

/-- Every node $\eta_j$ belongs to $[0, 1]$. -/
lemma η_mem_Icc (P : NonlocalBVP6) (j : Fin P.m) : P.η j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (P.η_mem_Ioc j)

/-- Strictly increasing consecutive nodes: $\eta_i < \eta_{i+1}$. -/
lemma η_left_lt_right (P : NonlocalBVP6) (i : Fin (P.m - 1)) :
    P.η (P.leftIdx i) < P.η (P.rightIdx i) :=
  P.η_strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))

/-- Resonance denominator $\mu = 1 - \bigl(\sum_{i=1}^{m-1} \alpha_i (\eta_{i+1} - \eta_i) +
\sum_{i=1}^m \beta_i\bigr)$. -/
noncomputable def mu (P : NonlocalBVP6) : ℝ :=
  1 - (∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
    ∑ j : Fin P.m, P.β j)

/-- Explicit unfolding formula for `NonlocalBVP6.mu`. -/
lemma mu_def (P : NonlocalBVP6) :
    P.mu = 1 - (∑ i : Fin (P.m - 1), P.α i * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
      ∑ j : Fin P.m, P.β j) := by
  rfl

end NonlocalBVP6

/-- Green's function $G(t, s)$ for the homogeneous sixth-order problem
$u^{(6)} + h = 0$ with $u'(0) = u''(0) = u'''(0) = u^{(4)}(0) = u''(1) = 0$ and $u(0) = 0$:
$$G(t, s) = \frac{1}{5!}\begin{cases} t^5(1 - s)^3 - (t - s)^5, & s \le t, \\
t^5(1 - s)^3, & t < s.\end{cases}$$ -/
noncomputable def greenKernel (t s : ℝ) : ℝ :=
  (1 / 120 : ℝ) * (if s ≤ t then t ^ 5 * (1 - s) ^ 3 - (t - s) ^ 5 else t ^ 5 * (1 - s) ^ 3)

/-- Explicit unfolding formula for `greenKernel`. -/
lemma greenKernel_def (t s : ℝ) :
    greenKernel t s =
      (1 / 120 : ℝ) *
        (if s ≤ t then t ^ 5 * (1 - s) ^ 3 - (t - s) ^ 5 else t ^ 5 * (1 - s) ^ 3) := by
  rfl

/-- Antiderivative $K(t, s) = \int_0^t G(\tau, s)\,\mathrm{d}\tau$ of the Green's kernel:
$$K(t, s) = \frac{1}{6!}\begin{cases} t^6(1 - s)^3 - (t - s)^6, & s \le t, \\
t^6(1 - s)^3, & t < s.\end{cases}$$ -/
noncomputable def antiderivGreenKernel (t s : ℝ) : ℝ :=
  (1 / 720 : ℝ) * (if s ≤ t then t ^ 6 * (1 - s) ^ 3 - (t - s) ^ 6 else t ^ 6 * (1 - s) ^ 3)

/-- Explicit unfolding formula for `antiderivGreenKernel`. -/
lemma antiderivGreenKernel_def (t s : ℝ) :
    antiderivGreenKernel t s =
      (1 / 720 : ℝ) *
        (if s ≤ t then t ^ 6 * (1 - s) ^ 3 - (t - s) ^ 6 else t ^ 6 * (1 - s) ^ 3) := by
  rfl

/-- Evaluation of `greenKernel` when $s \le t$. -/
lemma greenKernel_of_le {t s : ℝ} (hst : s ≤ t) :
    greenKernel t s = (1 / 120 : ℝ) * (t ^ 5 * (1 - s) ^ 3 - (t - s) ^ 5) := by
  simp only [greenKernel_def, hst, ↓reduceIte]

/-- Evaluation of `greenKernel` when $t \le s$. -/
lemma greenKernel_of_ge {t s : ℝ} (hts : t ≤ s) :
    greenKernel t s = (1 / 120 : ℝ) * (t ^ 5 * (1 - s) ^ 3) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rw [greenKernel_of_le le_rfl]; ring
  · simp only [greenKernel_def, not_le.mpr hlt, ↓reduceIte]

/-- Evaluation of `antiderivGreenKernel` when $s \le t$. -/
lemma antiderivGreenKernel_of_le {t s : ℝ} (hst : s ≤ t) :
    antiderivGreenKernel t s = (1 / 720 : ℝ) * (t ^ 6 * (1 - s) ^ 3 - (t - s) ^ 6) := by
  simp only [antiderivGreenKernel_def, hst, ↓reduceIte]

/-- Evaluation of `antiderivGreenKernel` when $t \le s$. -/
lemma antiderivGreenKernel_of_ge {t s : ℝ} (hts : t ≤ s) :
    antiderivGreenKernel t s = (1 / 720 : ℝ) * (t ^ 6 * (1 - s) ^ 3) := by
  rcases eq_or_lt_of_le hts with rfl | hlt
  · rw [antiderivGreenKernel_of_le le_rfl]; ring
  · simp only [antiderivGreenKernel_def, not_le.mpr hlt, ↓reduceIte]

/-- Boundary value of `greenKernel` at $t = 0$ for $0 \le s$. -/
@[simp]
lemma greenKernel_zero_left {s : ℝ} (hs : 0 ≤ s) : greenKernel 0 s = 0 := by
  rw [greenKernel_of_ge hs]; ring

/-- Boundary value of `antiderivGreenKernel` at $t = 0$ for $0 \le s$. -/
@[simp]
lemma antiderivGreenKernel_zero_left {s : ℝ} (hs : 0 ≤ s) : antiderivGreenKernel 0 s = 0 := by
  rw [antiderivGreenKernel_of_ge hs]; ring

/-- Evaluation of `greenKernel 1 s` for $s \le 1$. -/
lemma greenKernel_one_of_le_one {s : ℝ} (hs : s ≤ 1) :
    greenKernel 1 s = (1 / 120 : ℝ) * ((1 - s) ^ 3 - (1 - s) ^ 5) := by
  rw [greenKernel_of_le hs, one_pow, one_mul]

/-- Evaluation of `antiderivGreenKernel 1 s` for $s \le 1$. -/
lemma antiderivGreenKernel_one_of_le_one {s : ℝ} (hs : s ≤ 1) :
    antiderivGreenKernel 1 s = (1 / 720 : ℝ) * ((1 - s) ^ 3 - (1 - s) ^ 6) := by
  rw [antiderivGreenKernel_of_le hs, one_pow, one_mul]

/-- Joint continuity of `greenKernel` on $\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_greenKernel : Continuous (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) = fun p : ℝ × ℝ ↦
      (1 / 120 : ℝ) * (p.1 ^ 5 * (1 - p.2) ^ 3 - max 0 (p.1 - p.2) ^ 5) := by
    ext ⟨t, s⟩
    rw [greenKernel_def]
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring
  rw [heq]
  fun_prop

/-- Joint continuity of `antiderivGreenKernel` on $\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_antiderivGreenKernel :
    Continuous (fun p : ℝ × ℝ ↦ antiderivGreenKernel p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ antiderivGreenKernel p.1 p.2) = fun p : ℝ × ℝ ↦
      (1 / 720 : ℝ) * (p.1 ^ 6 * (1 - p.2) ^ 3 - max 0 (p.1 - p.2) ^ 6) := by
    ext ⟨t, s⟩
    rw [antiderivGreenKernel_def]
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring
  rw [heq]
  fun_prop

private lemma hasDerivAt_max_zero_sub_pow (k : ℕ) (hk : 2 ≤ k) (t s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ max 0 (τ - s) ^ k)
      (if s ≤ t then (k : ℝ) * (t - s) ^ (k - 1) else 0) t := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · simp only [hst.le, ↓reduceIte]
    have hd : HasDerivAt (fun τ : ℝ ↦ (τ - s) ^ k) ((k : ℝ) * (t - s) ^ (k - 1)) t := by
      have hc : HasDerivAt (fun τ : ℝ ↦ (τ - s) ^ k) ((k : ℝ) * (t - s) ^ (k - 1) * 1) t :=
        (hasDerivAt_pow k (t - s)).comp t ((hasDerivAt_id t).sub_const s)
      simpa using hc
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hst] with τ (hτ : s < τ)
    rw [max_eq_right (sub_nonneg.mpr hτ.le)]
  · simp only [le_refl, ↓reduceIte, sub_self, zero_pow (by omega : k - 1 ≠ 0), mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ᶠ x : ℝ in 𝓝[≠] 0,
        ‖x⁻¹ • (max 0 (s + x - s) ^ k - max 0 (s - s) ^ k)‖ ≤ |x| ^ (k - 1) := by
      refine eventually_nhdsWithin_of_forall fun x hx ↦ ?_
      have hxpos : 0 ≤ max 0 x := le_max_left 0 x
      have hmx : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
      have hk_le : max 0 x ^ k ≤ |x| ^ k := pow_le_pow_left₀ hxpos hmx k
      rw [add_sub_cancel_left, sub_self, max_eq_left le_rfl, zero_pow (by omega), sub_zero,
        smul_eq_mul, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hxpos k)]
      calc |x|⁻¹ * max 0 x ^ k ≤ |x|⁻¹ * |x| ^ k :=
            mul_le_mul_of_nonneg_left hk_le (inv_nonneg.mpr (abs_nonneg x))
        _ = |x| ^ (k - 1) := by
            have hne : |x| ≠ 0 := abs_ne_zero.mpr hx
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq, pow_succ]
            field_simp [hne]
    refine squeeze_zero_norm' hbd ?_
    have hc : Continuous (fun x : ℝ ↦ |x| ^ (k - 1)) := by fun_prop
    simpa [abs_zero, zero_pow (by omega : k - 1 ≠ 0)] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  · simp only [not_le.mpr hts, ↓reduceIte]
    have hd : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hts] with τ (hτ : τ < s)
    rw [max_eq_left (sub_nonpos.mpr hτ.le), zero_pow (by omega)]

/-- Fundamental theorem relationship: $\frac{\mathrm{d}}{\mathrm{d}t} K(t, s) = G(t, s)$ for all
$t, s \in \mathbb{R}$. -/
lemma hasDerivAt_antiderivGreenKernel (t s : ℝ) :
    HasDerivAt (fun τ ↦ antiderivGreenKernel τ s) (greenKernel t s) t := by
  have heq : (fun τ ↦ antiderivGreenKernel τ s) = fun τ ↦
      (1 / 720 : ℝ) * (τ ^ 6 * (1 - s) ^ 3 - max 0 (τ - s) ^ 6) := by
    ext τ
    rw [antiderivGreenKernel_def]
    split_ifs with h
    · rw [max_eq_right (sub_nonneg.mpr h)]
    · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring
  rw [heq]
  have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 6 * (1 - s) ^ 3)
      (6 * t ^ 5 * (1 - s) ^ 3) t := by
    simpa [mul_assoc] using (hasDerivAt_pow 6 t).mul_const ((1 - s) ^ 3)
  have h2 := hasDerivAt_max_zero_sub_pow 6 (by norm_num) t s
  refine ((h1.sub h2).const_mul (1 / 720 : ℝ)).congr_deriv ?_
  rw [greenKernel_def]
  split_ifs <;> norm_num <;> ring

/-- Integral identity $\int_a^b G(\tau, s)\,\mathrm{d}\tau = K(b, s) - K(a, s)$. -/
lemma intervalIntegral_greenKernel (a b s : ℝ) :
    ∫ τ in a..b, greenKernel τ s = antiderivGreenKernel b s - antiderivGreenKernel a s :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_antiderivGreenKernel τ s)
    ((continuous_greenKernel.comp (continuous_id.prodMk continuous_const)).intervalIntegrable a b)

/-- Nonnegativity of `greenKernel`: $G(t, s) \ge 0$ for all $t, s \in [0, 1]$. -/
lemma greenKernel_nonneg {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ greenKernel t s := by
  rw [greenKernel_def]
  refine mul_nonneg (by norm_num) ?_
  split_ifs with hst
  · have hstep : (t - s) ^ 5 ≤ t ^ 5 * (1 - s) ^ 3 := by
      have h1 : t - s ≤ t * (1 - s) := by nlinarith [ht.2, hs.1]
      have h2 : 0 ≤ t - s := sub_nonneg.mpr hst
      have h3 : (t - s) ^ 5 ≤ (t * (1 - s)) ^ 5 := pow_le_pow_left₀ h2 h1 5
      have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have h4 : (t * (1 - s)) ^ 5 = t ^ 5 * ((1 - s) ^ 3 * (1 - s) ^ 2) := by ring
      have h5 : (1 - s) ^ 2 ≤ 1 := by nlinarith [h1s.1, h1s.2]
      calc (t - s) ^ 5 ≤ (t * (1 - s)) ^ 5 := h3
        _ = t ^ 5 * ((1 - s) ^ 3 * (1 - s) ^ 2) := h4
        _ ≤ t ^ 5 * ((1 - s) ^ 3 * 1) := by
          gcongr
          · exact pow_nonneg ht.1 5
          · exact pow_nonneg h1s.1 3
        _ = t ^ 5 * (1 - s) ^ 3 := by ring
    linarith
  · exact mul_nonneg (pow_nonneg ht.1 5) (pow_nonneg (sub_nonneg.mpr hs.2) 3)

/-- Nonnegativity of `antiderivGreenKernel`: $K(t, s) \ge 0$ for all $t, s \in [0, 1]$. -/
lemma antiderivGreenKernel_nonneg {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ antiderivGreenKernel t s := by
  have h0 : antiderivGreenKernel t s = ∫ τ in (0 : ℝ)..t, greenKernel τ s := by
    rw [intervalIntegral_greenKernel, antiderivGreenKernel_zero_left hs.1, sub_zero]
  rw [h0]
  exact intervalIntegral.integral_nonneg ht.1 fun τ hτ ↦
    greenKernel_nonneg ⟨hτ.1, hτ.2.trans ht.2⟩ hs

/-- Polynomial lower bound $t^5 G(1, s) \le G(t, s)$ for all $t, s \in [0, 1]$. -/
lemma pow_mul_greenKernel_one_le {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : t ^ 5 * greenKernel 1 s ≤ greenKernel t s := by
  rw [greenKernel_one_of_le_one hs.2, greenKernel_def]
  split_ifs with hst
  · have h1 : t * (1 - s) ≥ t - s := by nlinarith [ht.2, hs.1]
    have h2 : (t - s) ^ 5 ≤ (t * (1 - s)) ^ 5 := pow_le_pow_left₀ (sub_nonneg.mpr hst) h1 5
    have h3 : (t * (1 - s)) ^ 5 = t ^ 5 * (1 - s) ^ 5 := mul_pow t (1 - s) 5
    linarith
  · have hnn : 0 ≤ t ^ 5 * (1 - s) ^ 5 :=
      mul_nonneg (pow_nonneg ht.1 5) (pow_nonneg (sub_nonneg.mpr hs.2) 5)
    linarith

/-- Monotonicity of $t \mapsto G(t, s)$ on $[0, 1]$. -/
lemma greenKernel_mono_left {t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hle : t₁ ≤ t₂) :
    greenKernel t₁ s ≤ greenKernel t₂ s := by
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun τ ↦ greenKernel τ s)
        ((1 / 24 : ℝ) * (if s ≤ t then t ^ 4 * (1 - s) ^ 3 - (t - s) ^ 4
          else t ^ 4 * (1 - s) ^ 3)) t := by
    intro t _
    have heq : (fun τ ↦ greenKernel τ s) = fun τ ↦
        (1 / 120 : ℝ) * (τ ^ 5 * (1 - s) ^ 3 - max 0 (τ - s) ^ 5) := by
      ext τ
      rw [greenKernel_def]
      split_ifs with h
      · rw [max_eq_right (sub_nonneg.mpr h)]
      · rw [max_eq_left (sub_nonpos.mpr (le_of_not_ge h))]; ring
    rw [heq]
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ ^ 5 * (1 - s) ^ 3)
        (5 * t ^ 4 * (1 - s) ^ 3) t := by
      simpa [mul_assoc] using (hasDerivAt_pow 5 t).mul_const ((1 - s) ^ 3)
    have h2 := hasDerivAt_max_zero_sub_pow 5 (by norm_num) t s
    refine ((h1.sub h2).const_mul (1 / 120 : ℝ)).congr_deriv ?_
    split_ifs <;> norm_num <;> ring
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_greenKernel.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ht₁ ht₂ hle
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := interior_subset ht
  change 0 ≤ deriv (fun τ ↦ greenKernel τ s) t
  rw [(hd t htIcc).deriv]
  refine mul_nonneg (by norm_num) ?_
  split_ifs with hst
  · have h1 : t - s ≤ t * (1 - s) := by nlinarith [htIcc.2, hs.1]
    have h2 : (t - s) ^ 4 ≤ (t * (1 - s)) ^ 4 := pow_le_pow_left₀ (sub_nonneg.mpr hst) h1 4
    have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have h3 : (t * (1 - s)) ^ 4 = t ^ 4 * ((1 - s) ^ 3 * (1 - s)) := by ring
    have h4 : t ^ 4 * ((1 - s) ^ 3 * (1 - s)) ≤ t ^ 4 * ((1 - s) ^ 3 * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1s.2 (pow_nonneg h1s.1 3)) (pow_nonneg htIcc.1 4)
    linarith
  · exact mul_nonneg (pow_nonneg htIcc.1 4) (pow_nonneg (sub_nonneg.mpr hs.2) 3)

/-- Uniform upper bound $G(t, s) \le G(1, s)$ for all $t, s \in [0, 1]$. -/
lemma greenKernel_le_one {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    greenKernel t s ≤ greenKernel 1 s :=
  greenKernel_mono_left ht ⟨zero_le_one, le_rfl⟩ hs ht.2

/-- Polynomial lower bound $t^6 K(1, s) \le K(t, s)$ for all $t, s \in [0, 1]$. -/
lemma pow_mul_antiderivGreenKernel_one_le {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    t ^ 6 * antiderivGreenKernel 1 s ≤ antiderivGreenKernel t s := by
  rw [antiderivGreenKernel_one_of_le_one hs.2, antiderivGreenKernel_def]
  split_ifs with hst
  · have h1 : t - s ≤ t * (1 - s) := by nlinarith [ht.2, hs.1]
    have h2 : (t - s) ^ 6 ≤ (t * (1 - s)) ^ 6 := pow_le_pow_left₀ (sub_nonneg.mpr hst) h1 6
    have h3 : (t * (1 - s)) ^ 6 = t ^ 6 * (1 - s) ^ 6 := mul_pow t (1 - s) 6
    linarith
  · have hnn : 0 ≤ t ^ 6 * (1 - s) ^ 6 :=
      mul_nonneg (pow_nonneg ht.1 6) (pow_nonneg (sub_nonneg.mpr hs.2) 6)
    linarith

/-- Monotonicity of $t \mapsto K(t, s)$ on $[0, 1]$. -/
lemma antiderivGreenKernel_mono_left {t₁ t₂ s : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1)
    (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hle : t₁ ≤ t₂) :
    antiderivGreenKernel t₁ s ≤ antiderivGreenKernel t₂ s := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (continuous_antiderivGreenKernel.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun t _ ↦ (hasDerivAt_antiderivGreenKernel t s).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ ?_) ht₁ ht₂ hle
  change 0 ≤ deriv (fun τ ↦ antiderivGreenKernel τ s) t
  rw [(hasDerivAt_antiderivGreenKernel t s).deriv]
  exact greenKernel_nonneg (interior_subset ht) hs

/-- Uniform upper bound $K(t, s) \le K(1, s)$ for all $t, s \in [0, 1]$. -/
lemma antiderivGreenKernel_le_one {t s : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : antiderivGreenKernel t s ≤ antiderivGreenKernel 1 s :=
  antiderivGreenKernel_mono_left ht ⟨zero_le_one, le_rfl⟩ hs ht.2

/-- Exact closed-form integral $\int_0^1 G(1, s)\,\mathrm{d}s = \frac{1}{1440}$. -/
lemma integral_greenKernel_one : ∫ s in (0 : ℝ)..1, greenKernel 1 s = 1 / 1440 := by
  have heq : Set.EqOn (fun s ↦ greenKernel 1 s)
      (fun s ↦ (1 / 120 : ℝ) * ((1 - s) ^ 3 - (1 - s) ^ 5)) (Set.uIcc 0 1) := fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact greenKernel_one_of_le_one hs.2
  rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const_mul]
  have hsub : ∀ n : ℕ, ∫ s in (0 : ℝ)..1, (1 - s) ^ n = 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) (1 : ℝ) (a := 0) (b := 1)
    rw [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_pow]
    simp
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable (by fun_prop) 0 1), hsub 3, hsub 5]
  norm_num

namespace NonlocalBVP6

/-- Full Green's kernel $H(t, s)$ incorporating the multi-point and multi-term integral boundary
terms:
$$H(t, s) = G(t, s) + \frac{1}{\mu}\sum_{i=1}^{m-1} \alpha_i \bigl(K(\eta_{i+1}, s) -
K(\eta_i, s)\bigr) + \frac{1}{\mu}\sum_{j=1}^m \beta_j G(\eta_j, s).$$ -/
noncomputable def fullGreenKernel (P : NonlocalBVP6) (t s : ℝ) : ℝ :=
  greenKernel t s +
    (1 / P.mu) * ∑ i : Fin (P.m - 1),
      P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
        antiderivGreenKernel (P.η (P.leftIdx i)) s) +
    (1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s

/-- Explicit unfolding formula for `NonlocalBVP6.fullGreenKernel`. -/
lemma fullGreenKernel_def (P : NonlocalBVP6) (t s : ℝ) :
    P.fullGreenKernel t s =
      greenKernel t s +
        (1 / P.mu) * ∑ i : Fin (P.m - 1),
          P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s) +
        (1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s := by
  rfl

/-- Joint continuity of `P.fullGreenKernel` on $\mathbb{R} \times \mathbb{R}$. -/
lemma continuous_fullGreenKernel (P : NonlocalBVP6) :
    Continuous (fun p : ℝ × ℝ ↦ P.fullGreenKernel p.1 p.2) := by
  simp_rw [fullGreenKernel_def]
  have h1 : Continuous (fun p : ℝ × ℝ ↦ greenKernel p.1 p.2) := continuous_greenKernel
  have h2 : Continuous (fun p : ℝ × ℝ ↦ ∑ i : Fin (P.m - 1),
      P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) p.2 -
        antiderivGreenKernel (P.η (P.leftIdx i)) p.2)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_snd)).sub
        (continuous_antiderivGreenKernel.comp (continuous_const.prodMk continuous_snd)))
  have h3 : Continuous (fun p : ℝ × ℝ ↦ ∑ j : Fin P.m, P.β j * greenKernel (P.η j) p.2) :=
    continuous_finsetSum _ fun j _ ↦
      continuous_const.mul (continuous_greenKernel.comp (continuous_const.prodMk continuous_snd))
  exact (h1.add (continuous_const.mul h2)).add (continuous_const.mul h3)

/-- Restriction of `P.fullGreenKernel` to `Set.Icc (0 : ℝ) 1` is an `L¹`-continuous kernel with
respect to Lebesgue measure on `[0, 1]`. -/
lemma isL1ContinuousKernel_fullGreenKernel (P : NonlocalBVP6) :
    IsL1ContinuousKernel
      ((volume : Measure ℝ).comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
      (fun t s ↦ P.fullGreenKernel t s) := by
  let Ω := Set.Icc (0 : ℝ) 1
  let μ : Measure Ω := (volume : Measure ℝ).comap Subtype.val
  have hemb := MeasurableEmbedding.subtype_coe (s := Ω) measurableSet_Icc
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.comap_apply _ Subtype.val_injective (fun _ hs ↦ hemb.measurableSet_image.mpr hs)
      _ MeasurableSet.univ, Set.image_univ, Subtype.range_coe, Real.volume_Icc]
    norm_num
  have hfin : IsFiniteMeasure μ := ⟨by rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  let w : C(Ω × Ω, ℝ) :=
    ⟨fun p ↦ P.fullGreenKernel p.1.1 p.2.1,
      P.continuous_fullGreenKernel.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
  exact IsL1ContinuousKernel.continuous μ w

/-- Pointwise bound on $|H(t, s)|$ by
$\bigl(1 + \frac{1}{|\mu|} \sum \lvert\alpha_i\rvert (\eta_{i+1} - \eta_i) +
\frac{1}{|\mu|} \sum \lvert\beta_j\rvert\bigr) G(1, s)$ for all $t, s \in [0, 1]$. -/
lemma abs_fullGreenKernel_le (P : NonlocalBVP6) {t s : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |P.fullGreenKernel t s| ≤
      (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
          |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
        (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) * greenKernel 1 s := by
  rw [fullGreenKernel_def]
  have hG1 : 0 ≤ greenKernel t s := greenKernel_nonneg ht hs
  have hG2 : greenKernel t s ≤ greenKernel 1 s := greenKernel_le_one ht hs
  have hG_abs : |greenKernel t s| ≤ greenKernel 1 s := by rwa [abs_of_nonneg hG1]
  have hK_le : ∀ i : Fin (P.m - 1),
      |antiderivGreenKernel (P.η (P.rightIdx i)) s -
        antiderivGreenKernel (P.η (P.leftIdx i)) s| ≤
        (P.η (P.rightIdx i) - P.η (P.leftIdx i)) * greenKernel 1 s := fun i ↦ by
    have ha : P.η (P.leftIdx i) ≤ P.η (P.rightIdx i) := (P.η_left_lt_right i).le
    have hnonneg : 0 ≤ antiderivGreenKernel (P.η (P.rightIdx i)) s -
        antiderivGreenKernel (P.η (P.leftIdx i)) s :=
      sub_nonneg.mpr (antiderivGreenKernel_mono_left (P.η_mem_Icc _) (P.η_mem_Icc _) hs ha)
    rw [abs_of_nonneg hnonneg, ← intervalIntegral_greenKernel (P.η (P.leftIdx i))
      (P.η (P.rightIdx i)) s]
    calc ∫ τ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel τ s
        ≤ ∫ _ in P.η (P.leftIdx i)..P.η (P.rightIdx i), greenKernel 1 s := by
          refine intervalIntegral.integral_mono_on ha
            ((continuous_greenKernel.comp
              (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ ↦ ?_
          exact greenKernel_le_one
            ⟨(P.η_mem_Icc _).1.trans hτ.1, hτ.2.trans (P.η_mem_Icc _).2⟩ hs
      _ = (P.η (P.rightIdx i) - P.η (P.leftIdx i)) * greenKernel 1 s := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  have hsum1 : |∑ i : Fin (P.m - 1),
      P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
        antiderivGreenKernel (P.η (P.leftIdx i)) s)| ≤
      (∑ i : Fin (P.m - 1), |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) *
        greenKernel 1 s := by
    calc |∑ i : Fin (P.m - 1), _|
        ≤ ∑ i : Fin (P.m - 1), |P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (P.m - 1), |P.α i| * |antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : Fin (P.m - 1), |P.α i| * ((P.η (P.rightIdx i) - P.η (P.leftIdx i)) *
            greenKernel 1 s) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hK_le i) (abs_nonneg _)
      _ = (∑ i : Fin (P.m - 1), |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) *
            greenKernel 1 s := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum2 : |∑ j : Fin P.m, P.β j * greenKernel (P.η j) s| ≤
      (∑ j : Fin P.m, |P.β j|) * greenKernel 1 s := by
    calc |∑ j : Fin P.m, P.β j * greenKernel (P.η j) s|
        ≤ ∑ j : Fin P.m, |P.β j * greenKernel (P.η j) s| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin P.m, |P.β j| * |greenKernel (P.η j) s| :=
          Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin P.m, |P.β j| * greenKernel 1 s := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (greenKernel_nonneg (P.η_mem_Icc j) hs)]
          exact greenKernel_le_one (P.η_mem_Icc j) hs
      _ = (∑ j : Fin P.m, |P.β j|) * greenKernel 1 s := (Finset.sum_mul _ _ _).symm
  have hμ_inv : 0 ≤ 1 / |P.mu| := by positivity
  calc |greenKernel t s +
        (1 / P.mu) * ∑ i : Fin (P.m - 1),
          P.α i * (antiderivGreenKernel (P.η (P.rightIdx i)) s -
            antiderivGreenKernel (P.η (P.leftIdx i)) s) +
        (1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s|
      ≤ |greenKernel t s| +
          |(1 / P.mu) * ∑ i : Fin (P.m - 1), _| +
          |(1 / P.mu) * ∑ j : Fin P.m, P.β j * greenKernel (P.η j) s| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |greenKernel t s| +
          (1 / |P.mu|) * |∑ i : Fin (P.m - 1), _| +
          (1 / |P.mu|) * |∑ j : Fin P.m, P.β j * greenKernel (P.η j) s| := by
        rw [abs_mul, abs_mul, one_div, one_div, abs_inv, ← one_div]
    _ ≤ greenKernel 1 s +
          (1 / |P.mu|) * ((∑ i : Fin (P.m - 1),
            |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i))) * greenKernel 1 s) +
          (1 / |P.mu|) * ((∑ j : Fin P.m, |P.β j|) * greenKernel 1 s) := by
        gcongr
    _ = (1 + (1 / |P.mu|) * ∑ i : Fin (P.m - 1),
            |P.α i| * (P.η (P.rightIdx i) - P.η (P.leftIdx i)) +
          (1 / |P.mu|) * ∑ j : Fin P.m, |P.β j|) * greenKernel 1 s := by ring

/-- Integral representation formula for the linear BVP $u^{(6)} + h = 0$. -/
noncomputable def linearSol (P : NonlocalBVP6) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * h s

/-- Explicit unfolding formula for `NonlocalBVP6.linearSol`. -/
lemma linearSol_def (P : NonlocalBVP6) (h : ℝ → ℝ) (t : ℝ) :
    P.linearSol h t = ∫ s in (0 : ℝ)..1, P.fullGreenKernel t s * h s := by
  rfl

end NonlocalBVP6

/-- Authentic solution predicate for the linear sixth-order boundary value problem:
$u \in C^6([0, 1])$, $u^{(6)}(t) + h(t) = 0$ on $(0, 1)$, and
$u'(0) = u''(0) = u'''(0) = u^{(4)}(0) = u''(1) = 0$ together with the nonlocal integral and
multi-point condition at $u(0)$. -/
def IsLinearBVP6Sol (P : NonlocalBVP6) (h : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 6 u (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDerivWithin 6 u (Set.Icc 0 1) t + h t = 0) ∧
    (∀ j ∈ Set.Icc (1 : ℕ) 4, iteratedDerivWithin j u (Set.Icc 0 1) 0 = 0) ∧
    iteratedDerivWithin 2 u (Set.Icc 0 1) 1 = 0 ∧
    u 0 =
      (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), u s)) +
        ∑ j : Fin P.m, P.β j * u (P.η j)

/-- Explicit unfolding of `IsLinearBVP6Sol`. -/
lemma isLinearBVP6Sol_def (P : NonlocalBVP6) (h : ℝ → ℝ) (u : ℝ → ℝ) :
    IsLinearBVP6Sol P h u =
      (ContDiffOn ℝ 6 u (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDerivWithin 6 u (Set.Icc 0 1) t + h t = 0) ∧
        (∀ j ∈ Set.Icc (1 : ℕ) 4, iteratedDerivWithin j u (Set.Icc 0 1) 0 = 0) ∧
        iteratedDerivWithin 2 u (Set.Icc 0 1) 1 = 0 ∧
        u 0 =
          (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), u s)) +
            ∑ j : Fin P.m, P.β j * u (P.η j)) := by
  rfl

/-- Unfolding characterization of `IsLinearBVP6Sol`. -/
@[simp, grind =]
lemma isLinearBVP6Sol_iff (P : NonlocalBVP6) (h : ℝ → ℝ) (u : ℝ → ℝ) :
    IsLinearBVP6Sol P h u ↔
      ContDiffOn ℝ 6 u (Set.Icc 0 1) ∧
        (∀ t ∈ Set.Ioo (0 : ℝ) 1, iteratedDerivWithin 6 u (Set.Icc 0 1) t + h t = 0) ∧
        (∀ j ∈ Set.Icc (1 : ℕ) 4, iteratedDerivWithin j u (Set.Icc 0 1) 0 = 0) ∧
        iteratedDerivWithin 2 u (Set.Icc 0 1) 1 = 0 ∧
        u 0 =
          (∑ i : Fin (P.m - 1), P.α i * (∫ s in P.η (P.leftIdx i)..P.η (P.rightIdx i), u s)) +
            ∑ j : Fin P.m, P.β j * u (P.η j) :=
  Iff.rfl

/-- Authentic solution predicate for the nonlinear sixth-order boundary value problem:
$u \in C^6([0, 1])$, $u^{(6)}(t) + f(t, u(t)) = 0$ on $(0, 1)$, and $u$ satisfies the homogeneous
derivative and nonlocal integral/multi-point boundary conditions. -/
def IsBVP6Sol (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  IsLinearBVP6Sol P (fun t ↦ f t (u t)) u

/-- Explicit unfolding of `IsBVP6Sol`. -/
lemma isBVP6Sol_def (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsBVP6Sol P f u = IsLinearBVP6Sol P (fun t ↦ f t (u t)) u := by
  rfl

/-- Unfolding characterization of `IsBVP6Sol`. -/
@[simp, grind =]
lemma isBVP6Sol_iff (P : NonlocalBVP6) (f : ℝ → ℝ → ℝ) (u : ℝ → ℝ) :
    IsBVP6Sol P f u ↔ IsLinearBVP6Sol P (fun t ↦ f t (u t)) u :=
  Iff.rfl

end Papers.arxiv_2311_02755
