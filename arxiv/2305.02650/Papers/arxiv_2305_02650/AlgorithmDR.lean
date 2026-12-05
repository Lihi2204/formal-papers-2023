module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyi Chen, Shitong Wu, Wenhao Ye, Huihui
   Wu, Wenyi Zhang, Hao Wu, Bo Bai, "A Constrained BA Algorithm for Rate-Distortion and
   Distortion-Rate Functions", arXiv:2305.02650 (v1), https://arxiv.org/abs/2305.02650. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02650.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Constrained Blahut-Arimoto Algorithm for the Distortion-Rate Function

This module formalizes Section 2.2, Algorithm 2,
and the Lagrange multiplier lower bound of Section 3.2 from Chen et al.
(`arXiv:2305.02650v1`).

## Main declarations

- `Papers.arxiv_2305_02650.drRootFn`: the univariate root-finding function $G_D(\lambda)$
  determining the inverse Lagrange multiplier $\lambda = 1/\zeta > 0$ at fixed output marginal
  $\mathbf{r}$.
- `Papers.arxiv_2305_02650.drRootFn_eq_rdObjective_sub`: the identity
  $G_D(\lambda) = f_R(\tilde{\mathbf{w}}(\mathbf{r}, \lambda), \mathbf{r}) - R$.
- `Papers.arxiv_2305_02650.hasDerivAt_drRootFn`, `Papers.arxiv_2305_02650.monotoneOn_drRootFn`,
  `Papers.arxiv_2305_02650.strictMonoOn_drRootFn`,
  `Papers.arxiv_2305_02650.unique_drRootFn_eq_zero`,
  `Papers.arxiv_2305_02650.tendsto_drRootFn_atTop`,
  `Papers.arxiv_2305_02650.existsUnique_drRootFn_eq_zero`: closed-form derivative $G_D'(\lambda)$,
  nonnegativity via Cauchy-Schwarz, strict monotonicity on $(0, \infty)$ when $D_{\min} < D_{\max}$,
  asymptotic limit as $\lambda \to +\infty$, and existence and uniqueness of the positive root
  $\lambda > 0$ for $0 < R < R(D_{\min})$.
- `Papers.arxiv_2305_02650.sub_le_mul_sum_sup_of_abs_drRootFn_le`,
  `Papers.arxiv_2305_02650.div_sum_sup_le_of_drRootFn_eq_zero`: uniform positive lower bounds on
  approximate and exact roots $\lambda$ of $G_D(\lambda) = 0$.
- `Papers.arxiv_2305_02650.drMultiplierF`, `Papers.arxiv_2305_02650.drMultiplierF_eq_zero_iff`:
  dual normalization function $F_D(\eta)$ for the marginal update
  $\mathbf{r} = \mathbf{p}\mathbf{w}$ and uniqueness of its root $\eta = \zeta$.
- `Papers.arxiv_2305_02650.cbaDRMarginal`, `Papers.arxiv_2305_02650.cbaDRChannel`,
  `Papers.arxiv_2305_02650.cbaDRMultiplier`: the exact CBA iteration sequence for the DR problem
  initialized at the uniform distribution $r^{(1)}_y = 1/|Y|$, together with its inductive
  simplex, strict positivity, root-finding, and rate-feasibility invariants.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Eq. `(14)` (`\label{DR_def_G_D}`, line 564) & line 664: `drRootFn`, `drRootFn_zero`,
  `continuous_drRootFn`, `drRootFn_eq_rdObjective_sub`, `hasDerivAt_drRootFn`,
  `drRootFn_deriv_nonneg`, `monotoneOn_drRootFn`, `strictMonoOn_drRootFn`,
  `unique_drRootFn_eq_zero`, `tendsto_drRootFn_atTop`, `existsUnique_drRootFn_eq_zero`,
  `drExactMultiplier`.
- Eq. `(15)` (`\label{DR_eq_w}`, line 572), Eq. `(16)` (`\label{DR_eq_r}`, line 581), &
  Algorithm 2 (`\label{alg:OT_DR}`, lines 591–605): `cbaDRMarginal`, `cbaDRChannel`,
  `cbaDRMultiplier`, and their invariant theorems.
- Line 704 (`F_D(\eta)`): `drMultiplierF`, `drMultiplierF_eq_zero_iff`.
- Section 3.2 (`\label{subsec_3_DR}`, lines 1180–1193):
  `sub_le_mul_sum_sup_of_abs_drRootFn_le`, `div_sum_sup_le_of_abs_drRootFn_le`,
  `div_sum_sup_le_of_drRootFn_eq_zero`.

## Formalization notes

None for the results formalized in this module.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open ProbabilityTheory Finset Set Filter Topology

namespace Papers.arxiv_2305_02650

section GibbsHelpers

private lemma hasDerivAt_gibbsTerm (c w lam : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t * c) * w) (-c * Real.exp (-lam * c) * w) lam := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -t * c) (-c) lam := by
    simpa using (hasDerivAt_id lam).neg.mul_const c
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * c)) (Real.exp (-lam * c) * (-c)) lam :=
    (Real.hasDerivAt_exp _).comp lam h1
  convert h2.mul_const w using 1
  ring

private lemma hasDerivAt_gibbsDenom {X Y : Type*} [Fintype Y]
    (d : X → Y → ℝ) (r : Y → ℝ) (lam : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ ∑ y : Y, Real.exp (-t * d x y) * r y)
      (-∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) lam := by
  convert HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_gibbsTerm (d x y) (r y) lam using 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ by ring

private lemma hasDerivAt_gibbsNumer {X Y : Type*} [Fintype Y]
    (d : X → Y → ℝ) (r : Y → ℝ) (lam : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ ∑ y : Y, d x y * Real.exp (-t * d x y) * r y)
      (-∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) lam := by
  have hterm : ∀ y : Y, HasDerivAt (fun t : ℝ ↦ d x y * Real.exp (-t * d x y) * r y)
      (-((d x y) ^ 2 * Real.exp (-lam * d x y) * r y)) lam := by
    intro y
    have h1 := (hasDerivAt_gibbsTerm (d x y) (r y) lam).const_mul (d x y)
    convert h1 using 1 <;> [ext t; skip] <;> ring
  convert HasDerivAt.fun_sum fun y _ ↦ hterm y using 1
  rw [← Finset.sum_neg_distrib]

private lemma gibbsVariance_nonneg {X Y : Type*} [Fintype Y]
    (d : X → Y → ℝ) {r : Y → ℝ} (hr : IsProbDist r) (lam : ℝ) (x : X) :
    0 ≤ ((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
      (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2 := by
  refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  let a : Y → ℝ := fun y ↦ Real.sqrt (Real.exp (-lam * d x y) * r y)
  let b : Y → ℝ := fun y ↦ d x y * Real.sqrt (Real.exp (-lam * d x y) * r y)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Y) a b
  have hab : (∑ y : Y, a y * b y) = ∑ y : Y, d x y * Real.exp (-lam * d x y) * r y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hnn : 0 ≤ Real.exp (-lam * d x y) * r y :=
      mul_nonneg (Real.exp_pos _).le (hr.nonneg y)
    calc a y * b y = d x y * (Real.sqrt (Real.exp (-lam * d x y) * r y)) ^ 2 := by
          dsimp only [a, b]; ring
      _ = d x y * Real.exp (-lam * d x y) * r y := by
          rw [Real.sq_sqrt hnn, mul_assoc]
  have ha2 : (∑ y : Y, a y ^ 2) = ∑ y : Y, Real.exp (-lam * d x y) * r y := by
    refine Finset.sum_congr rfl fun y _ ↦ Real.sq_sqrt
      (mul_nonneg (Real.exp_pos _).le (hr.nonneg y))
  have hb2 : (∑ y : Y, b y ^ 2) = ∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hnn : 0 ≤ Real.exp (-lam * d x y) * r y :=
      mul_nonneg (Real.exp_pos _).le (hr.nonneg y)
    calc b y ^ 2 = (d x y) ^ 2 * (Real.sqrt (Real.exp (-lam * d x y) * r y)) ^ 2 := by
          dsimp only [b]; ring
      _ = (d x y) ^ 2 * Real.exp (-lam * d x y) * r y := by
          rw [Real.sq_sqrt hnn, mul_assoc]
  rw [hab, ha2, hb2, mul_comm] at hcs
  exact hcs

private lemma gibbsVariance_pos {X Y : Type*} [Fintype Y]
    {d : X → Y → ℝ} {r : Y → ℝ} (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y) (lam : ℝ)
    {x : X} {y₁ y₂ : Y} (hd : d x y₁ ≠ d x y₂) :
    0 < ((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
      (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2 := by
  have hZ_pos : 0 < ∑ y : Y, Real.exp (-lam * d x y) * r y := gibbsDenom_pos hr d lam x
  refine div_pos ?_ (sq_pos_of_pos hZ_pos)
  set Z : ℝ := ∑ y : Y, Real.exp (-lam * d x y) * r y
  set N : ℝ := ∑ y : Y, d x y * Real.exp (-lam * d x y) * r y
  set S : ℝ := ∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y
  let q : Y → ℝ := gibbsChannel r d lam x
  set mu : ℝ := N / Z
  have hq_pos : ∀ y : Y, 0 < q y := fun y ↦ gibbsChannel_pos hr d lam x (hr_pos y)
  have hq_sum : (∑ y : Y, q y) = 1 := (isCondChannel_gibbsChannel hr d lam x).sum_eq_one
  have hq_d : (∑ y : Y, q y * d x y) = mu := by
    simp only [q, gibbsChannel_apply, mu, N, Z, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hq_d2 : (∑ y : Y, q y * (d x y) ^ 2) = S / Z := by
    simp only [q, gibbsChannel_apply, S, Z, Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hvar : (∑ y : Y, q y * (d x y - mu) ^ 2) = (S * Z - N ^ 2) / Z ^ 2 := by
    have hexp : ∀ y : Y,
        q y * (d x y - mu) ^ 2 = q y * (d x y) ^ 2 - 2 * mu * (q y * d x y) + mu ^ 2 * q y :=
      fun y ↦ by ring
    rw [Finset.sum_congr rfl fun y _ ↦ hexp y, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hq_d2, hq_d, hq_sum]
    have hZ_ne : Z ≠ 0 := hZ_pos.ne'
    dsimp only [mu]
    field_simp [hZ_ne]
    ring
  have hvar_pos : 0 < ∑ y : Y, q y * (d x y - mu) ^ 2 := by
    by_contra hle
    push Not at hle
    have hzero : ∀ y ∈ (Finset.univ : Finset Y), q y * (d x y - mu) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        mul_nonneg (hq_pos y).le (sq_nonneg _)).mp
        (le_antisymm hle (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hq_pos y).le (sq_nonneg _)))
    have hy₁ : d x y₁ = mu := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hzero y₁ (Finset.mem_univ y₁))).resolve_left (hq_pos y₁).ne'))
    have hy₂ : d x y₂ = mu := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hzero y₂ (Finset.mem_univ y₂))).resolve_left (hq_pos y₂).ne'))
    exact hd (hy₁.trans hy₂.symm)
  rw [hvar] at hvar_pos
  exact (div_pos_iff_of_pos_right (sq_pos_of_pos hZ_pos)).mp hvar_pos

end GibbsHelpers

section DRRootFunction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Univariate root-finding function $G_D(\lambda)$ of Eq. (14) whose positive root determines the
inverse Lagrange multiplier $\lambda = 1/\zeta > 0$ at fixed output marginal $\mathbf{r}$. -/
def drRootFn (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (r : Y → ℝ) (lam : ℝ) : ℝ :=
  -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) -
    lam * expectedDistortion p (gibbsChannel r d lam) d - R

/-- Definitional unfolding of `drRootFn`. -/
lemma drRootFn_def (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) (r : Y → ℝ) (lam : ℝ) :
    drRootFn p d R r lam =
      -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) -
        lam * expectedDistortion p (gibbsChannel r d lam) d - R :=
  rfl

/-- Evaluation of `drRootFn` at $\lambda = 0$: $G_D(0) = -R$. -/
lemma drRootFn_zero (d : X → Y → ℝ) (R : ℝ) {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) :
    drRootFn p d R r 0 = -R := by
  calc drRootFn p d R r 0
      = -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-0 * d x y)) -
          0 * expectedDistortion p (gibbsChannel r d 0) d - R * ∑ x : X, p x := by
        rw [drRootFn_def, hp.sum_eq_one, mul_one]
    _ = -R := by simp [hr.sum_eq_one, hp.sum_eq_one]

/-- Continuity of `drRootFn p d R r` in `lam` whenever `r` is a probability distribution. -/
lemma continuous_drRootFn (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) {r : Y → ℝ} (hr : IsProbDist r) :
    Continuous (drRootFn p d R r) := by
  have hdef : drRootFn p d R r = fun lam ↦
      -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) -
        lam * ∑ x : X, ∑ y : Y, p x * (Real.exp (-lam * d x y) * r y /
          ∑ k : Y, Real.exp (-lam * d x k) * r k) * d x y - R := by
    ext lam
    simp only [drRootFn_def, expectedDistortion_def, gibbsChannel_apply]
  rw [hdef]
  have hden_pos : ∀ (lam : ℝ) (x : X), 0 < ∑ y : Y, r y * Real.exp (-lam * d x y) := by
    intro lam x
    have h := gibbsDenom_pos hr d lam x
    simpa only [mul_comm] using h
  have hden_cont : ∀ x : X, Continuous fun lam : ℝ ↦ ∑ y : Y, r y * Real.exp (-lam * d x y) :=
    fun x ↦ by fun_prop
  have hlog_x : ∀ x : X,
      Continuous fun lam : ℝ ↦ p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) :=
    fun x ↦ continuous_const.mul ((hden_cont x).log fun lam ↦ (hden_pos lam x).ne')
  have hlog_cont : Continuous fun lam : ℝ ↦
      ∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) := by fun_prop
  have hquot : ∀ (x : X) (y : Y), Continuous fun lam : ℝ ↦
      Real.exp (-lam * d x y) * r y / ∑ k : Y, Real.exp (-lam * d x k) * r k :=
    fun x y ↦ Continuous.div (by fun_prop) (by fun_prop) fun lam ↦ (gibbsDenom_pos hr d lam x).ne'
  have hdist_cont : Continuous fun lam : ℝ ↦
      ∑ x : X, ∑ y : Y, p x * (Real.exp (-lam * d x y) * r y /
        ∑ k : Y, Real.exp (-lam * d x k) * r k) * d x y := by fun_prop
  exact (hlog_cont.neg.sub (continuous_id.mul hdist_cont)).sub continuous_const

/-- Identity $G_D(\lambda) = f_R(\tilde{\mathbf{w}}(\mathbf{r}, \lambda), \mathbf{r}) - R$
connecting `drRootFn` to the rate-distortion objective on the Gibbs channel. -/
lemma drRootFn_eq_rdObjective_sub (d : X → Y → ℝ) (R : ℝ) {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y) (lam : ℝ) :
    drRootFn p d R r lam = rdObjective p (gibbsChannel r d lam) r - R := by
  have hsum_x :
      (-∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) -
        lam * ∑ x : X, ∑ y : Y, p x * gibbsChannel r d lam x y * d x y) =
      ∑ x : X, ∑ y : Y, gibbsChannel r d lam x y * p x *
        (Real.log (gibbsChannel r d lam x y) - Real.log (r y)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hden_pos : 0 < ∑ k : Y, Real.exp (-lam * d x k) * r k := gibbsDenom_pos hr d lam x
    have hden_eq : (∑ y : Y, r y * Real.exp (-lam * d x y)) =
        ∑ k : Y, Real.exp (-lam * d x k) * r k :=
      Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    have hrow_sum : (∑ y : Y, gibbsChannel r d lam x y) = 1 :=
      (isCondChannel_gibbsChannel hr d lam x).sum_eq_one
    have hterm : ∀ y : Y,
        gibbsChannel r d lam x y * p x *
          (Real.log (gibbsChannel r d lam x y) - Real.log (r y)) =
        -p x * Real.log (∑ k : Y, Real.exp (-lam * d x k) * r k) * gibbsChannel r d lam x y -
          lam * (p x * gibbsChannel r d lam x y * d x y) := by
      intro y
      rw [gibbsChannel_apply]
      have hnum_pos : 0 < Real.exp (-lam * d x y) * r y :=
        mul_pos (Real.exp_pos _) (hr_pos y)
      rw [Real.log_div hnum_pos.ne' hden_pos.ne',
        Real.log_mul (Real.exp_pos _).ne' (hr_pos y).ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hrow_sum, hden_eq]
    ring
  calc drRootFn p d R r lam
      = -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) -
          lam * ∑ x : X, ∑ y : Y, p x * gibbsChannel r d lam x y * d x y - R * ∑ x : X, p x := by
        rw [drRootFn_def, expectedDistortion_def, hp.sum_eq_one, mul_one]
    _ = rdObjective p (gibbsChannel r d lam) r - R := by
        rw [rdObjective_def, hsum_x, hp.sum_eq_one, mul_one]

/-- Closed-form derivative $G_D'(\lambda)$ of Eq. (14) (line 664 of `csiam_main.tex`). -/
theorem hasDerivAt_drRootFn (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) {r : Y → ℝ}
    (hr : IsProbDist r) (lam : ℝ) :
    HasDerivAt (drRootFn p d R r)
      (lam * ∑ x : X, p x *
        (((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
            (∑ y : Y, Real.exp (-lam * d x y) * r y) -
          (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
        (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2)) lam := by
  have hfn : drRootFn p d R r = fun t : ℝ ↦
      (∑ x : X, p x * (-Real.log (∑ y : Y, Real.exp (-t * d x y) * r y) -
        t * ((∑ y : Y, d x y * Real.exp (-t * d x y) * r y) /
          (∑ y : Y, Real.exp (-t * d x y) * r y)))) - R := by
    ext t
    rw [drRootFn_def, expectedDistortion_def, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hden_eq : (∑ y : Y, r y * Real.exp (-t * d x y)) =
        ∑ y : Y, Real.exp (-t * d x y) * r y :=
      Finset.sum_congr rfl fun y _ ↦ mul_comm _ _
    have hnum_eq : (∑ y : Y, p x * gibbsChannel r d t x y * d x y) =
        p x * ((∑ y : Y, d x y * Real.exp (-t * d x y) * r y) /
          (∑ y : Y, Real.exp (-t * d x y) * r y)) := by
      rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [gibbsChannel_apply]
      ring
    rw [hden_eq, hnum_eq]
    ring
  rw [hfn]
  have hx_deriv : ∀ x : X,
      HasDerivAt (fun t : ℝ ↦ -Real.log (∑ y : Y, Real.exp (-t * d x y) * r y) -
          t * ((∑ y : Y, d x y * Real.exp (-t * d x y) * r y) /
            (∑ y : Y, Real.exp (-t * d x y) * r y)))
        (lam * (((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
            (∑ y : Y, Real.exp (-lam * d x y) * r y) -
          (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
        (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2)) lam := by
    intro x
    set Z : ℝ → ℝ := fun t ↦ ∑ y : Y, Real.exp (-t * d x y) * r y
    set N : ℝ → ℝ := fun t ↦ ∑ y : Y, d x y * Real.exp (-t * d x y) * r y
    set S : ℝ := ∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y
    have hZ_pos : 0 < Z lam := gibbsDenom_pos hr d lam x
    have hZ : HasDerivAt Z (-N lam) lam := hasDerivAt_gibbsDenom d r lam x
    have hN : HasDerivAt N (-S) lam := hasDerivAt_gibbsNumer d r lam x
    have hlog : HasDerivAt (fun t ↦ -Real.log (Z t)) (-(-N lam / Z lam)) lam :=
      (hZ.log hZ_pos.ne').neg
    have hquot : HasDerivAt (fun t ↦ N t / Z t)
        ((-S * Z lam - N lam * -N lam) / (Z lam) ^ 2) lam :=
      hN.div hZ hZ_pos.ne'
    have hprod : HasDerivAt (fun t ↦ t * (N t / Z t))
        (1 * (N lam / Z lam) + lam * ((-S * Z lam - N lam * -N lam) / (Z lam) ^ 2)) lam :=
      (hasDerivAt_id lam).mul hquot
    convert hlog.sub hprod using 1
    have hZ_ne : Z lam ≠ 0 := hZ_pos.ne'
    dsimp only [Z, N]
    field_simp [hZ_ne]
    ring
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ x : X, p x * (-Real.log (∑ y : Y, Real.exp (-t * d x y) * r y) -
        t * ((∑ y : Y, d x y * Real.exp (-t * d x y) * r y) /
          (∑ y : Y, Real.exp (-t * d x y) * r y))))
      (∑ x : X, p x * (lam * (((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
      (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2))) lam :=
    HasDerivAt.fun_sum fun x _ ↦ (hx_deriv x).const_mul (p x)
  convert hsum.sub_const R using 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Nonnegativity of $G_D'(\lambda)$ for $\lambda \ge 0$ via Cauchy-Schwarz (line 664). -/
lemma drRootFn_deriv_nonneg {p : X → ℝ} (d : X → Y → ℝ) {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ lam * ∑ x : X, p x *
      (((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
      (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2) :=
  mul_nonneg hlam (Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hp.nonneg x) (gibbsVariance_nonneg d hr lam x))

/-- Monotonicity of `drRootFn p d R r` on $[0, \infty)$. -/
theorem monotoneOn_drRootFn {p : X → ℝ} (d : X → Y → ℝ) (R : ℝ) {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) :
    MonotoneOn (drRootFn p d R r) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (continuous_drRootFn p d R hr).continuousOn
    (fun x _ ↦ (hasDerivAt_drRootFn p d R hr x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_drRootFn p d R hr x).deriv]
  exact drRootFn_deriv_nonneg d hp hr hx.le

private lemma exists_pos_prob_nonconst_distortion [Nonempty Y]
    {p : X → ℝ} {d : X → Y → ℝ} (hp : IsProbDist p)
    (hdist : minDistortion p d < maxDistortion p d) :
    ∃ x : X, 0 < p x ∧ ∃ y₁ y₂ : Y, d x y₁ ≠ d x y₂ := by
  by_contra h
  push Not at h
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hmin_eq : minDistortion p d = ∑ x : X, p x * d x y₀ := by
    rw [minDistortion_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
    · simp [← hp0]
    · have hconst : ∀ y ∈ (Finset.univ : Finset Y), d x y = d x y₀ := fun y _ ↦ h x hpx y y₀
      have hinf : Finset.univ.inf' Finset.univ_nonempty (d x) = d x y₀ := by
        refine le_antisymm (Finset.inf'_le (d x) (Finset.mem_univ y₀)) ?_
        rw [Finset.le_inf'_iff]
        exact fun y hy ↦ (hconst y hy).ge
      rw [hinf]
  have hmax_le : maxDistortion p d ≤ ∑ x : X, p x * d x y₀ :=
    Finset.inf'_le (fun y : Y ↦ ∑ x : X, p x * d x y) (Finset.mem_univ y₀)
  linarith

/-- Strict monotonicity of `drRootFn p d R r` on $(0, \infty)$ when $D_{\min} < D_{\max}$ and
`r` is entrywise positive. -/
theorem strictMonoOn_drRootFn [Nonempty Y] {p : X → ℝ} {d : X → Y → ℝ} (R : ℝ) {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    (hdist : minDistortion p d < maxDistortion p d) :
    StrictMonoOn (drRootFn p d R r) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (continuous_drRootFn p d R hr).continuousOn ?_
  intro lam hlam
  rw [interior_Ioi] at hlam
  rw [(hasDerivAt_drRootFn p d R hr lam).deriv]
  obtain ⟨x₀, hpx₀, y₁, y₂, hd⟩ := exists_pos_prob_nonconst_distortion hp hdist
  have hsum_pos : 0 < ∑ x : X, p x *
      (((∑ y : Y, (d x y) ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
      (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2) :=
    lt_of_lt_of_le (mul_pos hpx₀ (gibbsVariance_pos hr hr_pos lam hd))
      (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hp.nonneg x) (gibbsVariance_nonneg d hr lam x))
        (Finset.mem_univ x₀))
  exact mul_pos hlam hsum_pos

/-- Uniqueness of the positive root $\lambda > 0$ of $G_D(\lambda) = 0$ (line 668). -/
theorem unique_drRootFn_eq_zero [Nonempty Y] {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    (hdist : minDistortion p d < maxDistortion p d)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (h₁ : drRootFn p d R r lam₁ = 0) (h₂ : drRootFn p d R r lam₂ = 0) :
    lam₁ = lam₂ :=
  (strictMonoOn_drRootFn R hp hr hr_pos hdist).injOn hlam₁ hlam₂ (h₁.trans h₂.symm)

/-- When $0 < R < R(D_{\min})$, the distortion thresholds satisfy $D_{\min} < D_{\max}$. -/
lemma minDistortion_lt_maxDistortion_of_lt_rateDistortionFn_min [Nonempty Y]
    {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ}
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    minDistortion p d < maxDistortion p d := by
  classical
  by_contra hle
  push Not at hle
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun y : Y ↦ ∑ x : X, p x * d x y)
  let w₀ : X → Y → ℝ := fun _ y ↦ if y = y₀ then 1 else 0
  have hw₀ : IsCondChannel w₀ := by
    intro x
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · by_cases hy : y = y₀ <;> simp [w₀, hy]
    · simp [w₀]
  have hdist₀ : expectedDistortion p w₀ d ≤ minDistortion p d := by
    have heq : expectedDistortion p w₀ d = ∑ x : X, p x * d x y₀ := by
      rw [expectedDistortion_def]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [w₀]
    rw [heq, ← hy₀, ← maxDistortion_def]
    exact hle
  have hmarg₀ : marginalOutput p w₀ = fun y ↦ if y = y₀ then 1 else 0 := by
    ext y
    rw [marginalOutput_apply]
    by_cases hy : y = y₀
    · simp [w₀, hy, hp.sum_eq_one]
    · simp [w₀, hy]
  have hrate₀ : rdObjective p w₀ (marginalOutput p w₀) = 0 := by
    rw [rdObjective_def, hmarg₀]
    refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = y₀ <;> simp [w₀, hy]
  have hR_le : rateDistortionFn p d (minDistortion p d) ≤ 0 := by
    calc rateDistortionFn p d (minDistortion p d)
        ≤ rdObjective p w₀ (marginalOutput p w₀) :=
          rateDistortionFn_le_of_feasible hp hw₀ hdist₀
      _ = 0 := hrate₀
  linarith

/-- Asymptotic limit $\lim_{\lambda \to +\infty} G_D(\lambda) = -\sum_{x \in X} p(x) \log S_x - R$,
where $S_x = \sum_{y : d(x, y) = \min_{y'} d(x, y')} r(y)$. -/
theorem tendsto_drRootFn_atTop [Nonempty Y] {r : Y → ℝ} (hr : IsProbDist r)
    (hr_pos : ∀ y : Y, 0 < r y) (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ) :
    Tendsto (drRootFn p d R r) atTop
      (𝓝 ((-∑ x : X, p x * Real.log (∑ y ∈ Finset.univ.filter (fun y ↦
        d x y = Finset.univ.inf' Finset.univ_nonempty (d x)), r y)) - R)) := by
  have hfin_sum_X : ∀ (s : Finset X) (f : X → ℝ → ℝ) (a : X → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) →
      Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
    intro s f a hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hfin_sum_Y : ∀ (s : Finset Y) (f : Y → ℝ → ℝ) (a : Y → ℝ),
      (∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) →
      Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (𝓝 (∑ i ∈ s, a i)) := by
    intro s f a hf
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
  have hrew : drRootFn p d R r = fun lam : ℝ ↦
      (∑ x : X, p x *
        (-Real.log (∑ y : Y,
            Real.exp (-lam * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) * r y) -
          (∑ y : Y, (lam * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) *
            Real.exp (-lam * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) * r y) /
          (∑ y : Y,
            Real.exp (-lam * (d x y - Finset.univ.inf' Finset.univ_nonempty (d x))) *
              r y))) - R := by
    ext lam
    rw [drRootFn_def, expectedDistortion_def, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    set mx : ℝ := Finset.univ.inf' Finset.univ_nonempty (d x)
    set Z0 : ℝ := ∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y
    have hZ0_pos : 0 < Z0 :=
      Finset.sum_pos (fun y _ ↦ mul_pos (Real.exp_pos _) (hr_pos y)) Finset.univ_nonempty
    have hexp_fac : ∀ y : Y,
        Real.exp (-lam * d x y) = Real.exp (-lam * mx) * Real.exp (-lam * (d x y - mx)) := by
      intro y
      rw [← Real.exp_add]
      ring_nf
    have hden1 : (∑ y : Y, r y * Real.exp (-lam * d x y)) = Real.exp (-lam * mx) * Z0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hexp_fac y]
      ring
    have hden2 : (∑ k : Y, Real.exp (-lam * d x k) * r k) = Real.exp (-lam * mx) * Z0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hexp_fac y]
      ring
    have hlog_eq : Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) = -lam * mx + Real.log Z0 := by
      rw [hden1, Real.log_mul (Real.exp_pos _).ne' hZ0_pos.ne', Real.log_exp]
    have hrow_one : (∑ y : Y, gibbsChannel r d lam x y) = 1 :=
      (isCondChannel_gibbsChannel hr d lam x).sum_eq_one
    have hdist_eq :
        lam * ∑ y : Y, p x * gibbsChannel r d lam x y * d x y =
          p x * (lam * mx +
            (∑ y : Y, (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) / Z0) := by
      have hsplit :
          (∑ y : Y, p x * gibbsChannel r d lam x y * d x y) * lam =
            p x * ((∑ y : Y, gibbsChannel r d lam x y) * (lam * mx) +
              ∑ y : Y, gibbsChannel r d lam x y * (lam * (d x y - mx))) := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ by ring
      have hquot_sum :
          (∑ y : Y, gibbsChannel r d lam x y * (lam * (d x y - mx))) =
            (∑ y : Y, (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) / Z0 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [gibbsChannel_apply, hden2, hexp_fac y]
        have heq_num :
            Real.exp (-lam * mx) * Real.exp (-lam * (d x y - mx)) * r y /
              (Real.exp (-lam * mx) * Z0) * (lam * (d x y - mx)) =
            (Real.exp (-lam * mx) *
              ((lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y)) /
              (Real.exp (-lam * mx) * Z0) := by ring
        rw [heq_num, mul_div_mul_left _ _ (Real.exp_pos _).ne']
      rw [mul_comm lam _, hsplit, hrow_one, one_mul, hquot_sum]
    rw [hlog_eq, hdist_eq]
    ring
  rw [hrew, ← Finset.sum_neg_distrib]
  refine (hfin_sum_X Finset.univ _ _ fun x _ ↦ ?_).sub_const R
  set mx : ℝ := Finset.univ.inf' Finset.univ_nonempty (d x)
  let Jx : Finset Y := Finset.univ.filter fun y ↦ d x y = mx
  have hJx_nonempty : Jx.Nonempty := by
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
    exact ⟨y₀, Finset.mem_filter.mpr ⟨mem_univ y₀, hy₀.symm⟩⟩
  set Sx : ℝ := ∑ y ∈ Jx, r y
  have hSx_pos : 0 < Sx := Finset.sum_pos (fun y _ ↦ hr_pos y) hJx_nonempty
  have hden_term_lim : ∀ y : Y,
      Tendsto (fun lam : ℝ ↦ Real.exp (-lam * (d x y - mx)) * r y) atTop
        (𝓝 (if d x y = mx then r y else 0)) := by
    intro y
    by_cases hy : d x y = mx
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      have hdiff_pos : 0 < d x y - mx :=
        sub_pos.mpr (lt_of_le_of_ne (Finset.inf'_le (d x) (mem_univ y)) (Ne.symm hy))
      have hneg : Tendsto (fun lam : ℝ ↦ -lam * (d x y - mx)) atTop atBot :=
        (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hdiff_pos) tendsto_id).congr fun lam ↦ by
          simp only [id_eq]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (r y)
  have hden_lim :
      Tendsto (fun lam : ℝ ↦ ∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y) atTop (𝓝 Sx) := by
    have h1 := hfin_sum_Y Finset.univ
      (fun y lam ↦ Real.exp (-lam * (d x y - mx)) * r y)
      (fun y ↦ if d x y = mx then r y else 0) fun y _ ↦ hden_term_lim y
    convert h1 using 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx),
        if d x y = mx then r y else 0) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  have hnum_term_lim : ∀ y : Y,
      Tendsto (fun lam : ℝ ↦ (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) atTop
        (𝓝 0) := by
    intro y
    by_cases hy : d x y = mx
    · simp [hy]
    · have hdiff_pos : 0 < d x y - mx :=
        sub_pos.mpr (lt_of_le_of_ne (Finset.inf'_le (d x) (mem_univ y)) (Ne.symm hy))
      have hstd : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr fun u ↦ by simp [pow_one]
      have hlin : Tendsto (fun lam : ℝ ↦ lam * (d x y - mx)) atTop atTop :=
        tendsto_id.atTop_mul_const hdiff_pos
      have hcomp : Tendsto (fun lam : ℝ ↦
          (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) atTop (𝓝 (0 * r y)) :=
        ((hstd.comp hlin).mul_const (r y)).congr fun lam ↦ by
          dsimp only [Function.comp_apply]
          ring_nf
      simpa using hcomp
  have hnum_lim :
      Tendsto (fun lam : ℝ ↦ ∑ y : Y,
        (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) atTop (𝓝 0) := by
    have h1 := hfin_sum_Y Finset.univ
      (fun y lam ↦ (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y)
      (fun _ ↦ (0 : ℝ)) fun y _ ↦ hnum_term_lim y
    simpa using h1
  have hlog_lim :
      Tendsto (fun lam : ℝ ↦ -Real.log (∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y)) atTop
        (𝓝 (-Real.log Sx)) :=
    (hden_lim.log hSx_pos.ne').neg
  have hquot_lim :
      Tendsto (fun lam : ℝ ↦
        (∑ y : Y, (lam * (d x y - mx)) * Real.exp (-lam * (d x y - mx)) * r y) /
          (∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y)) atTop (𝓝 0) := by
    convert hnum_lim.div hden_lim hSx_pos.ne' using 2
    exact (zero_div Sx).symm
  have hmul_lim := (hlog_lim.sub hquot_lim).const_mul (p x)
  convert hmul_lim using 2
  ring

/-- Upper bound $R(D_{\min}) \le -\sum_{x \in X} p(x) \log S_x$ witnessed by concentrating each
row $x$ on its minimum-distortion support $J_x = \{y : d(x, y) = \min_{y'} d(x, y')\}$ with
weights proportional to $r(y)$. -/
lemma rateDistortionFn_min_le_neg_sum_log [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y) (d : X → Y → ℝ) :
    rateDistortionFn p d (minDistortion p d) ≤
      -∑ x : X, p x * Real.log (∑ y ∈ Finset.univ.filter (fun y ↦
        d x y = Finset.univ.inf' Finset.univ_nonempty (d x)), r y) := by
  let mx : X → ℝ := fun x ↦ Finset.univ.inf' Finset.univ_nonempty (d x)
  let Jx : X → Finset Y := fun x ↦ Finset.univ.filter fun y ↦ d x y = mx x
  let Sx : X → ℝ := fun x ↦ ∑ y ∈ Jx x, r y
  have hJx_ne : ∀ x : X, (Jx x).Nonempty := by
    intro x
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
    exact ⟨y₀, Finset.mem_filter.mpr ⟨mem_univ y₀, hy₀.symm⟩⟩
  have hSx_pos : ∀ x : X, 0 < Sx x := fun x ↦ Finset.sum_pos (fun y _ ↦ hr_pos y) (hJx_ne x)
  let wMin : X → Y → ℝ := fun x y ↦ if d x y = mx x then r y / Sx x else 0
  have hwMin : IsCondChannel wMin := by
    intro x
    rw [isProbDist_iff]
    refine ⟨fun y ↦ ?_, ?_⟩
    · dsimp only [wMin]
      split_ifs
      · exact div_nonneg (hr.nonneg y) (hSx_pos x).le
      · exact le_rfl
    · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx x)]
      have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx x), wMin x y) = 0 :=
        Finset.sum_eq_zero fun y hy ↦ by simp [wMin, (Finset.mem_filter.mp hy).2]
      have hsupp_sum : (∑ y ∈ Jx x, wMin x y) = 1 := by
        have heq : (∑ y ∈ Jx x, wMin x y) = ∑ y ∈ Jx x, r y / Sx x :=
          Finset.sum_congr rfl fun y hy ↦ by simp [wMin, (Finset.mem_filter.mp hy).2]
        rw [heq, ← Finset.sum_div]
        exact div_self (hSx_pos x).ne'
      rw [hzero, add_zero]
      exact hsupp_sum
  have hdist_eq : expectedDistortion p wMin d = minDistortion p d := by
    rw [expectedDistortion_def, minDistortion_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx x)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx x),
        p x * wMin x y * d x y) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [wMin, (Finset.mem_filter.mp hy).2]
    have hsupp_sum : (∑ y ∈ Jx x, p x * wMin x y * d x y) = p x * mx x := by
      have heq : (∑ y ∈ Jx x, p x * wMin x y * d x y) =
          ∑ y ∈ Jx x, (r y / Sx x) * (p x * mx x) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hym : d x y = mx x := (Finset.mem_filter.mp hy).2
        simp only [wMin, hym, ↓reduceIte]
        ring
      rw [heq, ← Finset.sum_mul, ← Finset.sum_div, div_self (hSx_pos x).ne', one_mul]
    rw [hzero, add_zero]
    exact hsupp_sum
  have hrd_r : rdObjective p wMin r = -∑ x : X, p x * Real.log (Sx x) := by
    rw [rdObjective_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx x)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx x),
        wMin x y * p x * (Real.log (wMin x y) - Real.log (r y))) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [wMin, (Finset.mem_filter.mp hy).2]
    have hsupp_sum :
        (∑ y ∈ Jx x, wMin x y * p x * (Real.log (wMin x y) - Real.log (r y))) =
          -(p x * Real.log (Sx x)) := by
      have heq :
          (∑ y ∈ Jx x, wMin x y * p x * (Real.log (wMin x y) - Real.log (r y))) =
            ∑ y ∈ Jx x, (r y / Sx x) * (-(p x * Real.log (Sx x))) := by
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hym : d x y = mx x := (Finset.mem_filter.mp hy).2
        simp only [wMin, hym, ↓reduceIte]
        rw [Real.log_div (hr_pos y).ne' (hSx_pos x).ne']
        ring
      rw [heq, ← Finset.sum_mul, ← Finset.sum_div, div_self (hSx_pos x).ne', one_mul]
    rw [hzero, add_zero]
    exact hsupp_sum
  have hrd_marg_le : rdObjective p wMin (marginalOutput p wMin) ≤ rdObjective p wMin r := by
    have hdiff : rdObjective p wMin r - rdObjective p wMin (marginalOutput p wMin) =
        InformationTheory.discreteKLDiv (marginalOutput p wMin) r := by
      rw [rdObjective_def, rdObjective_def, ← Finset.sum_sub_distrib]
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm, InformationTheory.discreteKLDiv_eq_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hrow :
          (∑ x : X, (wMin x y * p x * (Real.log (wMin x y) - Real.log (r y)) -
            wMin x y * p x * (Real.log (wMin x y) - Real.log (marginalOutput p wMin y)))) =
            marginalOutput p wMin y * (Real.log (marginalOutput p wMin y) - Real.log (r y)) := by
        have hterm : ∀ x : X,
            wMin x y * p x * (Real.log (wMin x y) - Real.log (r y)) -
              wMin x y * p x * (Real.log (wMin x y) - Real.log (marginalOutput p wMin y)) =
              wMin x y * p x * (Real.log (marginalOutput p wMin y) - Real.log (r y)) :=
          fun x ↦ by ring
        simp_rw [hterm, ← Finset.sum_mul, marginalOutput_apply]
      rw [hrow]
      by_cases hmarg : marginalOutput p wMin y = 0
      · rw [hmarg]; simp
      · rw [Real.log_div hmarg (hr_pos y).ne']
    have hmarg_prob := isProbDist_marginalOutput hp hwMin
    have hkl_nn : 0 ≤ InformationTheory.discreteKLDiv (marginalOutput p wMin) r :=
      InformationTheory.discreteKLDiv_nonneg hmarg_prob.nonneg hr.nonneg
        hmarg_prob.sum_eq_one hr.sum_eq_one fun y hy0 ↦ absurd hy0 (hr_pos y).ne'
    linarith
  calc rateDistortionFn p d (minDistortion p d)
      ≤ rdObjective p wMin (marginalOutput p wMin) :=
        rateDistortionFn_le_of_feasible hp hwMin hdist_eq.le
    _ ≤ rdObjective p wMin r := hrd_marg_le
    _ = -∑ x : X, p x * Real.log (Sx x) := hrd_r

/-- Existence and uniqueness of a positive multiplier $\lambda \in (0, \infty)$ solving
$G_D(\lambda) = 0$ for any $0 < R < R(D_{\min})$ and positive marginal `r` (Section 2.2,
line 668). -/
theorem existsUnique_drRootFn_eq_zero [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    {d : X → Y → ℝ} {R : ℝ} (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    ∃! lam : ℝ, 0 < lam ∧ drRootFn p d R r lam = 0 := by
  have h0_neg : drRootFn p d R r 0 < 0 := by
    rw [drRootFn_zero d R hp hr]
    linarith
  have hlim_pos :
      0 < (-∑ x : X, p x * Real.log (∑ y ∈ Finset.univ.filter (fun y ↦
        d x y = Finset.univ.inf' Finset.univ_nonempty (d x)), r y)) - R := by
    linarith [rateDistortionFn_min_le_neg_sum_log hp hr hr_pos d]
  have hlim := tendsto_drRootFn_atTop hr hr_pos p d R
  have hev : ∀ᶠ lam in atTop, 0 < drRootFn p d R r lam :=
    hlim.eventually (lt_mem_nhds hlim_pos)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  let b : ℝ := max 1 B
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hb_gt : 0 < drRootFn p d R r b := hB b (le_max_right 1 B)
  have hivt := intermediate_value_Icc hb_pos.le (continuous_drRootFn p d R hr).continuousOn
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := hivt ⟨h0_neg.le, hb_gt.le⟩
  have hlam_pos : 0 < lam := by
    rcases hlam_mem.1.eq_or_lt with rfl | hpos
    · linarith
    · exact hpos
  have hdist := minDistortion_lt_maxDistortion_of_lt_rateDistortionFn_min hp hR_pos hR_max
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ ?_⟩
  exact unique_drRootFn_eq_zero hp hr hr_pos hdist hlam'_pos hlam_pos hlam'_eq hlam_eq

/-- The exact multiplier $\lambda(\mathbf{r}) > 0$ solving $G_D(\lambda) = 0$ when
$0 < R < R(D_{\min})$ and $\mathbf{r} > 0$. -/
def drExactMultiplier [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    {d : X → Y → ℝ} {R : ℝ} (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    ℝ :=
  Classical.choose (existsUnique_drRootFn_eq_zero hp hr hr_pos hR_pos hR_max).exists

/-- Positivity of `drExactMultiplier`. -/
lemma drExactMultiplier_pos [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    {d : X → Y → ℝ} {R : ℝ} (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    0 < drExactMultiplier hp hr hr_pos hR_pos hR_max :=
  (Classical.choose_spec (existsUnique_drRootFn_eq_zero hp hr hr_pos hR_pos hR_max).exists).1

/-- Root property `drRootFn p d R r (drExactMultiplier ...) = 0`. -/
lemma drRootFn_drExactMultiplier_eq_zero [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y : Y, 0 < r y)
    {d : X → Y → ℝ} {R : ℝ} (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    drRootFn p d R r (drExactMultiplier hp hr hr_pos hR_pos hR_max) = 0 :=
  (Classical.choose_spec (existsUnique_drRootFn_eq_zero hp hr hr_pos hR_pos hR_max).exists).2

/-- Uniform lower bound $R - \delta \le \lambda \sum_{x \in X} p(x) \max_{y \in Y} d(x, y)$ for
any approximate root $|G_D(\lambda)| \le \delta$ with $\lambda \ge 0$ (Section 3.2, line 1190). -/
theorem sub_le_mul_sum_sup_of_abs_drRootFn_le [Nonempty Y]
    {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hd : ∀ x y, 0 ≤ d x y)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (happrox : |drRootFn p d R r lam| ≤ δ) :
    R - δ ≤ lam * ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) := by
  have hneg : -δ ≤ drRootFn p d R r lam := (abs_le.mp happrox).1
  have hdist_nn : 0 ≤ lam * expectedDistortion p (gibbsChannel r d lam) d :=
    mul_nonneg hlam (expectedDistortion_nonneg hp (isCondChannel_gibbsChannel hr d lam) hd)
  have hlog_le : -∑ x : X, p x * Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) ≤
      lam * ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    set dmax : ℝ := Finset.univ.sup' Finset.univ_nonempty (d x)
    have hsum_ge : Real.exp (-lam * dmax) ≤ ∑ y : Y, r y * Real.exp (-lam * d x y) := by
      calc Real.exp (-lam * dmax)
          = (∑ y : Y, r y) * Real.exp (-lam * dmax) := by rw [hr.sum_eq_one, one_mul]
        _ = ∑ y : Y, r y * Real.exp (-lam * dmax) := Finset.sum_mul ..
        _ ≤ ∑ y : Y, r y * Real.exp (-lam * d x y) := by
            refine Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left ?_ (hr.nonneg y)
            exact Real.exp_le_exp.mpr (by nlinarith [Finset.le_sup' (d x) (Finset.mem_univ y)])
    have hlog_x : -lam * dmax ≤ Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) := by
      calc -lam * dmax = Real.log (Real.exp (-lam * dmax)) := (Real.log_exp _).symm
        _ ≤ Real.log (∑ y : Y, r y * Real.exp (-lam * d x y)) :=
            Real.log_le_log (Real.exp_pos _) hsum_ge
    nlinarith [hp.nonneg x]
  rw [drRootFn_def] at hneg
  linarith

/-- Uniform positive lower bound $(R - \delta) / \sum_{x \in X} p(x) \max_{y \in Y} d(x, y) \le
\lambda$ for any approximate root $|G_D(\lambda)| \le \delta$ with $0 \le \delta < R$. -/
theorem div_sum_sup_le_of_abs_drRootFn_le [Nonempty Y]
    {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hd : ∀ x y, 0 ≤ d x y)
    {lam δ : ℝ} (hlam : 0 ≤ lam) (hδR : δ < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    (happrox : |drRootFn p d R r lam| ≤ δ) :
    (R - δ) / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) ≤ lam := by
  have hpos : 0 < R - δ := sub_pos.mpr hδR
  have hmul := sub_le_mul_sum_sup_of_abs_drRootFn_le hp hr hd hlam happrox
  exact (div_le_iff₀ hdmax).mpr (by linarith [hpos])

/-- Exact-root specialization ($\delta = 0$) of the uniform positive lower bound
$\lambda \ge R / \sum_{x \in X} p(x) \max_{y \in Y} d(x, y)$ (line 1190). -/
theorem div_sum_sup_le_of_drRootFn_eq_zero [Nonempty Y]
    {p : X → ℝ} {d : X → Y → ℝ} {R : ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hd : ∀ x y, 0 ≤ d x y)
    {lam : ℝ} (hlam : 0 ≤ lam) (hR : 0 < R)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    (hroot : drRootFn p d R r lam = 0) :
    R / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) ≤ lam := by
  have happrox : |drRootFn p d R r lam| ≤ 0 := by simp [hroot]
  simpa using div_sum_sup_le_of_abs_drRootFn_le hp hr hd hlam hR hdmax happrox

end DRRootFunction

section DualNormalization

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Dual normalization function
$F_D(\eta) = \sum_{y \in Y} \zeta \left(\sum_{x \in X} w(x, y) p(x)\right) / \eta - 1$
governing the marginal update in Section 2.2 (line 704). -/
def drMultiplierF (p : X → ℝ) (w : X → Y → ℝ) (zeta eta : ℝ) : ℝ :=
  (∑ y : Y, zeta * (∑ x : X, w x y * p x) / eta) - 1

/-- Definitional unfolding of `drMultiplierF`. -/
lemma drMultiplierF_def (p : X → ℝ) (w : X → Y → ℝ) (zeta eta : ℝ) :
    drMultiplierF p w zeta eta = (∑ y : Y, zeta * (∑ x : X, w x y * p x) / eta) - 1 :=
  rfl

/-- Characterization of the root of $F_D(\eta) = 0$: for $\eta \ne 0$, $F_D(\eta) = 0$ if and
only if $\eta = \zeta$ (line 708). -/
theorem drMultiplierF_eq_zero_iff {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (zeta : ℝ) {eta : ℝ} (heta : eta ≠ 0) :
    drMultiplierF p w zeta eta = 0 ↔ eta = zeta := by
  have hsum_one : (∑ y : Y, ∑ x : X, w x y * p x) = 1 :=
    (isProbDist_marginalOutput hp hw).sum_eq_one
  have hval : drMultiplierF p w zeta eta = zeta / eta - 1 := by
    rw [drMultiplierF_def, ← Finset.sum_div, ← Finset.mul_sum, hsum_one, mul_one]
  rw [hval, sub_eq_zero, div_eq_one_iff_eq heta, eq_comm]

end DualNormalization

section CBAIteration

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Bundled state of the CBA DR iteration carrying the output marginal $\mathbf{r}^{(n)}$
together with its simplex and strict-positivity proofs. -/
def cbaDRState [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d)) :
    ℕ → { r : Y → ℝ // IsProbDist r ∧ ∀ y : Y, 0 < r y }
  | 0 =>
    ⟨fun _ ↦ (1 : ℝ) / Fintype.card Y,
      by
        have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
        rw [isProbDist_iff]
        exact ⟨fun _ ↦ div_nonneg zero_le_one hcard.le, by simp [hcard.ne']⟩,
      fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)⟩
  | 1 =>
    ⟨fun _ ↦ (1 : ℝ) / Fintype.card Y,
      by
        have hcard : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
        rw [isProbDist_iff]
        exact ⟨fun _ ↦ div_nonneg zero_le_one hcard.le, by simp [hcard.ne']⟩,
      fun _ ↦ div_pos zero_lt_one (Nat.cast_pos.mpr Fintype.card_pos)⟩
  | n + 2 =>
    let s := cbaDRState p d R hp hR_pos hR_max (n + 1)
    let lam := drExactMultiplier hp s.2.1 s.2.2 hR_pos hR_max
    let w := gibbsChannel s.1 d lam
    ⟨marginalOutput p w,
      isProbDist_marginalOutput hp (isCondChannel_gibbsChannel s.2.1 d lam),
      marginalOutput_pos_of_pos hp fun x y ↦ gibbsChannel_pos s.2.1 d lam x (s.2.2 y)⟩

/-- Output marginal sequence $\mathbf{r}^{(n)}$ of Algorithm 2,
initialized at the uniform distribution $r^{(1)}_y = 1/|Y|$ and updated by
$\mathbf{r}^{(n+1)} = \mathbf{p} \mathbf{w}^{(n)}$ for $n \ge 1$. -/
def cbaDRMarginal [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (n : ℕ) : Y → ℝ :=
  (cbaDRState p d R hp hR_pos hR_max n).1

/-- Inverse Lagrange multiplier sequence $\lambda^{(n)} > 0$ solving
$G_D^{(n)}(\lambda^{(n)}) = 0$ at step $n$ of Algorithm 2. -/
def cbaDRMultiplier [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (n : ℕ) : ℝ :=
  drExactMultiplier hp (cbaDRState p d R hp hR_pos hR_max n).2.1
    (cbaDRState p d R hp hR_pos hR_max n).2.2 hR_pos hR_max

/-- Conditional channel sequence $\mathbf{w}^{(n)} = \tilde{\mathbf{w}}(\mathbf{r}^{(n)},
\lambda^{(n)})$ of Algorithm 2. -/
def cbaDRChannel [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (n : ℕ) : X → Y → ℝ :=
  gibbsChannel (cbaDRMarginal p d R hp hR_pos hR_max n) d
    (cbaDRMultiplier p d R hp hR_pos hR_max n)

/-- Uniform initialization $r^{(1)}_y = 1/|Y|$ of Algorithm 2. -/
lemma cbaDRMarginal_one [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (y : Y) :
    cbaDRMarginal p d R hp hR_pos hR_max 1 y = 1 / Fintype.card Y :=
  rfl

/-- Channel update equation $\mathbf{w}^{(n)} = \tilde{\mathbf{w}}(\mathbf{r}^{(n)},
\lambda^{(n)})$ of Algorithm 2. -/
lemma cbaDRChannel_eq [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    (n : ℕ) :
    cbaDRChannel p d R hp hR_pos hR_max n =
      gibbsChannel (cbaDRMarginal p d R hp hR_pos hR_max n) d
        (cbaDRMultiplier p d R hp hR_pos hR_max n) :=
  rfl

/-- Marginal update equation $\mathbf{r}^{(n+1)} = \mathbf{p} \mathbf{w}^{(n)}$ for all
$n \ge 1$ in Algorithm 2. -/
lemma cbaDRMarginal_succ [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    cbaDRMarginal p d R hp hR_pos hR_max (n + 1) =
      marginalOutput p (cbaDRChannel p d R hp hR_pos hR_max n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  dsimp [cbaDRMarginal, cbaDRChannel, cbaDRMultiplier, cbaDRState]

/-- Every iterate $\mathbf{r}^{(n)}$ ($n \ge 1$) lies in the probability simplex. -/
lemma isProbDist_cbaDRMarginal [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    IsProbDist (cbaDRMarginal p d R hp hR_pos hR_max n) := by
  rw [← Nat.sub_add_cancel hn]
  exact (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.1

/-- Every iterate $\mathbf{r}^{(n)}$ ($n \ge 1$) is entrywise strictly positive. -/
lemma cbaDRMarginal_pos [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) (y : Y) :
    0 < cbaDRMarginal p d R hp hR_pos hR_max n y := by
  rw [← Nat.sub_add_cancel hn]
  exact (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.2 y

/-- Every iterate $\mathbf{w}^{(n)}$ ($n \ge 1$) is a valid conditional channel. -/
lemma isCondChannel_cbaDRChannel [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    IsCondChannel (cbaDRChannel p d R hp hR_pos hR_max n) :=
  isCondChannel_gibbsChannel (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn) d _

/-- Every iterate $\mathbf{w}^{(n)}$ ($n \ge 1$) is entrywise strictly positive. -/
lemma cbaDRChannel_pos [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) (x : X) (y : Y) :
    0 < cbaDRChannel p d R hp hR_pos hR_max n x y :=
  gibbsChannel_pos (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn) d _ x
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn y)

/-- Every multiplier iterate $\lambda^{(n)}$ ($n \ge 1$) is strictly positive. -/
lemma cbaDRMultiplier_pos [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    0 < cbaDRMultiplier p d R hp hR_pos hR_max n := by
  rw [← Nat.sub_add_cancel hn]
  exact drExactMultiplier_pos hp (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.1
    (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.2 hR_pos hR_max

/-- Every multiplier iterate $\lambda^{(n)}$ ($n \ge 1$) solves $G_D^{(n)}(\lambda^{(n)}) = 0$. -/
lemma drRootFn_cbaDRMultiplier [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    drRootFn p d R (cbaDRMarginal p d R hp hR_pos hR_max n)
      (cbaDRMultiplier p d R hp hR_pos hR_max n) = 0 := by
  rw [← Nat.sub_add_cancel hn]
  exact drRootFn_drExactMultiplier_eq_zero hp
    (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.1
    (cbaDRState p d R hp hR_pos hR_max (n - 1 + 1)).2.2 hR_pos hR_max

/-- Every iterate $(\mathbf{w}^{(n)}, \mathbf{r}^{(n)})$ ($n \ge 1$) satisfies the exact rate
constraint $f_R(\mathbf{w}^{(n)}, \mathbf{r}^{(n)}) = R$. -/
theorem rdObjective_cbaDRChannel [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hR_pos : 0 < R)
    (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    rdObjective p (cbaDRChannel p d R hp hR_pos hR_max n)
      (cbaDRMarginal p d R hp hR_pos hR_max n) = R := by
  have hroot := drRootFn_cbaDRMultiplier p d R hp hR_pos hR_max hn
  rw [drRootFn_eq_rdObjective_sub d R hp (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn)
    (cbaDRMarginal_pos p d R hp hR_pos hR_max hn)] at hroot
  exact sub_eq_zero.mp hroot

/-- Uniform upper bound $(\lambda^{(n)})^{-1} \le (\sum_x p(x) \max_y d(x, y)) / R$ on the
inverse multiplier sequence for all $n \ge 1$ (Section 3.2, line 1178). -/
theorem inv_cbaDRMultiplier_le [Nonempty Y] (p : X → ℝ) (d : X → Y → ℝ) (R : ℝ)
    (hp : IsProbDist p) (hd : ∀ x y, 0 ≤ d x y)
    (hdmax : 0 < ∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x))
    (hR_pos : 0 < R) (hR_max : R < rateDistortionFn p d (minDistortion p d))
    {n : ℕ} (hn : 1 ≤ n) :
    (cbaDRMultiplier p d R hp hR_pos hR_max n)⁻¹ ≤
      (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R := by
  have hlb := div_sum_sup_le_of_drRootFn_eq_zero hp
    (isProbDist_cbaDRMarginal p d R hp hR_pos hR_max hn) hd
    (cbaDRMultiplier_pos p d R hp hR_pos hR_max hn).le hR_pos hdmax
    (drRootFn_cbaDRMultiplier p d R hp hR_pos hR_max hn)
  have hdiv_pos : 0 < R / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) :=
    div_pos hR_pos hdmax
  calc (cbaDRMultiplier p d R hp hR_pos hR_max n)⁻¹
      ≤ (R / (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)))⁻¹ :=
        inv_anti₀ hdiv_pos hlb
    _ = (∑ x : X, p x * Finset.univ.sup' Finset.univ_nonempty (d x)) / R :=
        inv_div _ _

end CBAIteration

end Papers.arxiv_2305_02650

end

