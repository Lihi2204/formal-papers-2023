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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constrained Blahut-Arimoto Algorithm for the Rate-Distortion Function

This module formalizes Section 2.1 and Algorithm 1
of Chen et al. (`arXiv:2305.02650v1`): the univariate root-finding function $G_R(\lambda)$, its
continuity, derivative formula, Cauchy-Schwarz antitonicity, asymptotic limits as $\lambda \to
+\infty$, existence and uniqueness of the Lagrange multiplier $\lambda \in (0, \infty)$ for
$D \in (D_{\min}, D_{\max})$, dual normalization $F_R(\eta)$, and the exact CBA iteration
sequence $(\mathbf{w}^{(n)}, \mathbf{r}^{(n)})$.

## Main declarations

- `Papers.arxiv_2305_02650.rdRootFn`: the univariate root-finding function $G_R(\lambda)$
  measuring expected distortion minus target distortion $D$.
- `Papers.arxiv_2305_02650.hasDerivAt_rdRootFn`, `Papers.arxiv_2305_02650.antitone_rdRootFn`,
  `Papers.arxiv_2305_02650.strictAnti_rdRootFn`: derivative formula $G_R'(\lambda) \le 0$ via
  Cauchy-Schwarz and strict antitonicity on non-degenerate problems.
- `Papers.arxiv_2305_02650.tendsto_rdRootFn_atTop`,
  `Papers.arxiv_2305_02650.existsUnique_rdRootFn_eq_zero`,
  `Papers.arxiv_2305_02650.rdExactMultiplier`: asymptotic limit $D_{\min} - D$, existence and
  uniqueness of the root $\lambda > 0$ for $D \in (D_{\min}, D_{\max})$, and the exact multiplier
  map.
- `Papers.arxiv_2305_02650.rdMultiplierF`, `Papers.arxiv_2305_02650.cbaRDMarginal`,
  `Papers.arxiv_2305_02650.cbaRDChannel`: dual normalization $F_R(\eta)$ and the exact CBA
  iteration sequence for the RD problem, together with its inductive simplex, positivity, and
  active-distortion invariants.

## Source correspondence

In `csiam_main.tex` (`arXiv:2305.02650v1`):
- Eq. `(7)`: `rdRootFn`, `rdRootFn_def`.
- Eq. `(8)` & Eq. `(9)`, Algorithm 1:
  `cbaRDChannel`, `cbaRDMarginal`, `expectedDistortion_cbaRDChannel`.
- Section 2.1 (lines 463–485): `rdRootFn_zero`, `maxDistortion_sub_le_rdRootFn_zero`,
  `tendsto_rdRootFn_atTop`, `hasDerivAt_rdRootFn`, `antitone_rdRootFn`, `strictAnti_rdRootFn`,
  `existsUnique_rdRootFn_eq_zero`.
- Section 2.1 (line 522): `rdMultiplierF`, `rdMultiplierF_eq_zero_iff`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2305_02650/README.md`:
`existsUnique_rdRootFn_eq_zero` uses the minimal achievable expected distortion `minDistortion p d`
($\sum_x p(x) \min_y d(x, y)$) rather than $\min_{x, y} d(x, y)$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open ProbabilityTheory InformationTheory Set Finset Filter

namespace Papers.arxiv_2305_02650

section VarianceIdentity

variable {Y : Type*} [Fintype Y]

/-- Lagrange double-sum variance identity:
$2\bigl((\sum_y d_y^2 a_y)(\sum_y a_y) - (\sum_y d_y a_y)^2\bigr) =
\sum_{y_1} \sum_{y_2} a_{y_1} a_{y_2} (d_{y_1} - d_{y_2})^2$. -/
lemma two_mul_weighted_var_eq_sum_sq (a d : Y → ℝ) :
    2 * ((∑ y : Y, d y ^ 2 * a y) * (∑ y : Y, a y) - (∑ y : Y, d y * a y) ^ 2) =
      ∑ y₁ : Y, ∑ y₂ : Y, a y₁ * a y₂ * (d y₁ - d y₂) ^ 2 := by
  have hexp : ∀ y₁ y₂ : Y,
      a y₁ * a y₂ * (d y₁ - d y₂) ^ 2 =
        (d y₁ ^ 2 * a y₁) * a y₂ + a y₁ * (d y₂ ^ 2 * a y₂) -
          2 * ((d y₁ * a y₁) * (d y₂ * a y₂)) := fun y₁ y₂ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- Nonnegativity of each row's Cauchy-Schwarz variance numerator in `G_R'(λ)` and `G_D'(λ)`. -/
lemma row_cauchy_schwarz_nonneg {r : Y → ℝ} (hr : IsProbDist r) (d : Y → ℝ) (lam : ℝ) :
    0 ≤ (∑ y : Y, d y ^ 2 * Real.exp (-lam * d y) * r y) *
          (∑ y : Y, Real.exp (-lam * d y) * r y) -
        (∑ y : Y, d y * Real.exp (-lam * d y) * r y) ^ 2 := by
  let a : Y → ℝ := fun y ↦ Real.exp (-lam * d y) * r y
  have ha : ∀ y, 0 ≤ a y := fun y ↦ mul_nonneg (Real.exp_pos _).le (hr.nonneg y)
  have h1 : (∑ y : Y, d y ^ 2 * Real.exp (-lam * d y) * r y) = ∑ y : Y, d y ^ 2 * a y :=
    Finset.sum_congr rfl fun y _ ↦ by dsimp [a]; ring
  have h2 : (∑ y : Y, Real.exp (-lam * d y) * r y) = ∑ y : Y, a y := rfl
  have h3 : (∑ y : Y, d y * Real.exp (-lam * d y) * r y) = ∑ y : Y, d y * a y :=
    Finset.sum_congr rfl fun y _ ↦ by dsimp [a]; ring
  rw [h1, h2, h3]
  have hid := two_mul_weighted_var_eq_sum_sq a d
  have hsum_nn : 0 ≤ ∑ y₁ : Y, ∑ y₂ : Y, a y₁ * a y₂ * (d y₁ - d y₂) ^ 2 :=
    Finset.sum_nonneg fun y₁ _ ↦ Finset.sum_nonneg fun y₂ _ ↦
      mul_nonneg (mul_nonneg (ha y₁) (ha y₂)) (sq_nonneg _)
  linarith

end VarianceIdentity

section RDRootFunction

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Univariate root-finding function for the RD problem:
$G_R(\lambda) = \sum_{x \in X} \sum_{y \in Y} d(x, y) p(x)
\frac{e^{-\lambda d(x, y)} r(y)}{\sum_{k \in Y} e^{-\lambda d(x, k)} r(k)} - D$. -/
def rdRootFn (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (r : Y → ℝ) (lam : ℝ) : ℝ :=
  expectedDistortion p (gibbsChannel r d lam) d - D

/-- Definitional unfolding of `rdRootFn`. -/
lemma rdRootFn_def (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (r : Y → ℝ) (lam : ℝ) :
    rdRootFn p d D r lam = expectedDistortion p (gibbsChannel r d lam) d - D :=
  rfl

/-- Explicit double-sum expansion of `rdRootFn`. -/
lemma rdRootFn_eq_sum (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) (r : Y → ℝ) (lam : ℝ) :
    rdRootFn p d D r lam =
      (∑ x : X, ∑ y : Y, d x y * p x *
        (Real.exp (-lam * d x y) * r y / ∑ k : Y, Real.exp (-lam * d x k) * r k)) - D := by
  rw [rdRootFn_def, expectedDistortion_def, gibbsChannel_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

/-- Evaluation of `rdRootFn` at `λ = 0` equals `expectedDistortion p (fun _ ↦ r) d - D`. -/
lemma rdRootFn_zero {p : X → ℝ} {r : Y → ℝ} (hr : IsProbDist r) (d : X → Y → ℝ) (D : ℝ) :
    rdRootFn p d D r 0 = expectedDistortion p (fun _ ↦ r) d - D := by
  rw [rdRootFn_def, expectedDistortion_def, expectedDistortion_def]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  simp [gibbsChannel_apply, hr.sum_eq_one]

/-- At `λ = 0`, `maxDistortion p d - D ≤ rdRootFn p d D r 0`. -/
lemma maxDistortion_sub_le_rdRootFn_zero [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hr : IsProbDist r) (d : X → Y → ℝ) (D : ℝ) :
    maxDistortion p d - D ≤ rdRootFn p d D r 0 := by
  rw [rdRootFn_zero hr d D]
  linarith [maxDistortion_le_expectedDistortion_const (p := p) (d := d) hr]

/-- Derivative of `rdRootFn p d D r` with respect to `λ`:
$G_R'(\lambda) = -\sum_{x \in X} p(x) \frac{(\sum_y d_{xy}^2 e^{-\lambda d_{xy}} r_y)
(\sum_y e^{-\lambda d_{xy}} r_y) - (\sum_y d_{xy} e^{-\lambda d_{xy}} r_y)^2}
{(\sum_y e^{-\lambda d_{xy}} r_y)^2}$. -/
theorem hasDerivAt_rdRootFn (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) {r : Y → ℝ}
    (hr : IsProbDist r) (lam : ℝ) :
    HasDerivAt (rdRootFn p d D r)
      (-∑ x : X, p x *
        (((∑ y : Y, d x y ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
          (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
          (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2)) lam := by
  have hrew : rdRootFn p d D r = fun t ↦
      (∑ x : X, p x *
        ((∑ y : Y, d x y * (Real.exp (-t * d x y) * r y)) /
          (∑ y : Y, Real.exp (-t * d x y) * r y))) - D := by
    funext t
    rw [rdRootFn_def, expectedDistortion_def]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (∑ y : Y, p x * gibbsChannel r d t x y * d x y)
        = ∑ y : Y, p x * (d x y * (Real.exp (-t * d x y) * r y) /
            ∑ k : Y, Real.exp (-t * d x k) * r k) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [gibbsChannel_apply]; ring
      _ = p x * ((∑ y : Y, d x y * (Real.exp (-t * d x y) * r y)) /
            ∑ k : Y, Real.exp (-t * d x k) * r k) := by
          rw [← Finset.mul_sum, ← Finset.sum_div]
  rw [hrew]
  refine HasDerivAt.sub_const D ?_
  have hsum_neg :
      (-∑ x : X, p x *
        (((∑ y : Y, d x y ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
          (∑ y : Y, d x y * Real.exp (-lam * d x y) * r y) ^ 2) /
          (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2)) =
      ∑ x : X, p x *
        (((-∑ y : Y, d x y ^ 2 * Real.exp (-lam * d x y) * r y) *
          (∑ y : Y, Real.exp (-lam * d x y) * r y) -
          (∑ y : Y, d x y * (Real.exp (-lam * d x y) * r y)) *
            (-∑ y : Y, d x y * (Real.exp (-lam * d x y) * r y))) /
          (∑ y : Y, Real.exp (-lam * d x y) * r y) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hmul : ∀ y : Y, d x y * (Real.exp (-lam * d x y) * r y) =
        d x y * Real.exp (-lam * d x y) * r y := fun y ↦ by ring
    simp_rw [hmul]
    ring
  rw [hsum_neg]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun x _ ↦ ?_
  refine HasDerivAt.const_mul (p x) ?_
  have hterm : ∀ y : Y,
      HasDerivAt (fun t ↦ Real.exp (-t * d x y) * r y)
        (-(d x y * (Real.exp (-lam * d x y) * r y))) lam := fun y ↦ by
    have hlin : HasDerivAt (fun t ↦ -t * d x y) (-d x y) lam := by
      simpa using (hasDerivAt_id lam).neg.mul_const (d x y)
    have hexp := ((Real.hasDerivAt_exp (-lam * d x y)).comp lam hlin).mul_const (r y)
    have hfn : (fun t ↦ Real.exp (-t * d x y) * r y) =
        (fun t ↦ (Real.exp ∘ fun s ↦ -s * d x y) t * r y) := rfl
    rw [hfn]
    convert hexp using 1
    ring
  have hnum :
      HasDerivAt (fun t ↦ ∑ y : Y, d x y * (Real.exp (-t * d x y) * r y))
        (-∑ y : Y, d x y ^ 2 * Real.exp (-lam * d x y) * r y) lam := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ (hterm y).const_mul (d x y)
    convert h1 using 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hden :
      HasDerivAt (fun t ↦ ∑ y : Y, Real.exp (-t * d x y) * r y)
        (-∑ y : Y, d x y * (Real.exp (-lam * d x y) * r y)) lam := by
    have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ hterm y
    convert h1 using 1
    rw [← Finset.sum_neg_distrib]
  exact hnum.div hden (gibbsDenom_pos hr d lam x).ne'

/-- Continuity of `rdRootFn p d D r` in `λ` whenever `IsProbDist r`. -/
lemma continuous_rdRootFn (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) {r : Y → ℝ} (hr : IsProbDist r) :
    Continuous (rdRootFn p d D r) :=
  continuous_iff_continuousAt.mpr fun lam ↦ (hasDerivAt_rdRootFn p d D hr lam).continuousAt

/-- `rdRootFn p d D r` is monotonically non-increasing (`Antitone`) on `ℝ` whenever `IsProbDist p`
and `IsProbDist r`. -/
theorem antitone_rdRootFn {p : X → ℝ} {r : Y → ℝ} (hp : IsProbDist p) (hr : IsProbDist r)
    (d : X → Y → ℝ) (D : ℝ) :
    Antitone (rdRootFn p d D r) := by
  refine antitone_of_deriv_nonpos (fun lam ↦ (hasDerivAt_rdRootFn p d D hr lam).differentiableAt)
    fun lam ↦ ?_
  rw [(hasDerivAt_rdRootFn p d D hr lam).deriv]
  refine neg_nonpos.mpr (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.nonneg x) ?_)
  exact div_nonneg (row_cauchy_schwarz_nonneg hr (d x) lam) (sq_nonneg _)

/-- When `minDistortion p d < maxDistortion p d`, `IsProbDist p`, `IsProbDist r`, and
`∀ y, 0 < r y`, `rdRootFn p d D r` is strictly antitone on `ℝ`. -/
theorem strictAnti_rdRootFn [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} (hdist_lt : minDistortion p d < maxDistortion p d) (D : ℝ) :
    StrictAnti (rdRootFn p d D r) := by
  intro lam1 lam2 hlt
  refine lt_of_le_of_ne (antitone_rdRootFn hp hr d D hlt.le) fun heq ↦ ?_
  have hconst : ∀ t ∈ Icc lam1 lam2, rdRootFn p d D r t = rdRootFn p d D r lam1 := by
    intro t ht
    exact le_antisymm (antitone_rdRootFn hp hr d D ht.1)
      (heq ▸ antitone_rdRootFn hp hr d D ht.2)
  let lam0 : ℝ := (lam1 + lam2) / 2
  have hlam0_mem : lam0 ∈ Ioo lam1 lam2 := by
    dsimp [lam0]; exact ⟨by linarith, by linarith⟩
  have hderiv0 : deriv (rdRootFn p d D r) lam0 = 0 := by
    have hcongr : rdRootFn p d D r =ᶠ[𝓝 lam0] fun _ ↦ rdRootFn p d D r lam1 := by
      filter_upwards [Icc_mem_nhds hlam0_mem.1 hlam0_mem.2] with t ht
      exact hconst t ht
    rw [hcongr.deriv_eq, deriv_const]
  rw [(hasDerivAt_rdRootFn p d D hr lam0).deriv, neg_eq_zero] at hderiv0
  have hrow0 : ∀ x ∈ Finset.univ,
      p x * (((∑ y : Y, d x y ^ 2 * Real.exp (-lam0 * d x y) * r y) *
        (∑ y : Y, Real.exp (-lam0 * d x y) * r y) -
        (∑ y : Y, d x y * Real.exp (-lam0 * d x y) * r y) ^ 2) /
        (∑ y : Y, Real.exp (-lam0 * d x y) * r y) ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hp.nonneg x)
        (div_nonneg (row_cauchy_schwarz_nonneg hr (d x) lam0) (sq_nonneg _))).mp hderiv0
  have hd_const : ∀ x : X, 0 < p x → ∀ y₁ y₂ : Y, d x y₁ = d x y₂ := by
    intro x hpx y₁ y₂
    have hx0 := hrow0 x (mem_univ x)
    rw [mul_eq_zero, or_iff_right hpx.ne',
      div_eq_zero_iff, or_iff_left (sq_pos_of_pos (gibbsDenom_pos hr d lam0 x)).ne'] at hx0
    let a : Y → ℝ := fun y ↦ Real.exp (-lam0 * d x y) * r y
    have ha_pos : ∀ y, 0 < a y := fun y ↦ mul_pos (Real.exp_pos _) (hr_pos y)
    have h1 : (∑ y : Y, d x y ^ 2 * Real.exp (-lam0 * d x y) * r y) = ∑ y : Y, d x y ^ 2 * a y :=
      Finset.sum_congr rfl fun y _ ↦ by dsimp [a]; ring
    have h2 : (∑ y : Y, Real.exp (-lam0 * d x y) * r y) = ∑ y : Y, a y := rfl
    have h3 : (∑ y : Y, d x y * Real.exp (-lam0 * d x y) * r y) = ∑ y : Y, d x y * a y :=
      Finset.sum_congr rfl fun y _ ↦ by dsimp [a]; ring
    rw [h1, h2, h3] at hx0
    have hsum0 : (∑ u : Y, ∑ v : Y, a u * a v * (d x u - d x v) ^ 2) = 0 := by
      rw [← two_mul_weighted_var_eq_sum_sq a (d x), hx0, mul_zero]
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦
        mul_nonneg (mul_nonneg (ha_pos u).le (ha_pos v).le) (sq_nonneg _)).mp hsum0 y₁
      (mem_univ y₁)
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (ha_pos y₁).le (ha_pos v).le) (sq_nonneg _)).mp houter y₂
      (mem_univ y₂)
    rw [mul_eq_zero, or_iff_right (mul_pos (ha_pos y₁) (ha_pos y₂)).ne',
      sq_eq_zero_iff, sub_eq_zero] at hinner
    exact hinner
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hge : maxDistortion p d ≤ minDistortion p d := by
    calc maxDistortion p d
        ≤ ∑ x : X, p x * d x y₀ := Finset.inf'_le _ (mem_univ y₀)
      _ = ∑ x : X, p x * Finset.univ.inf' Finset.univ_nonempty (d x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rcases (hp.nonneg x).eq_or_lt with hp0 | hpx
          · simp [← hp0]
          · congr 1
            refine le_antisymm ?_ (Finset.inf'_le (d x) (mem_univ y₀))
            rw [Finset.le_inf'_iff]
            exact fun y _ ↦ (hd_const x hpx y₀ y).le
      _ = minDistortion p d := rfl
  linarith

/-- Asymptotic limit $\lim_{\lambda \to +\infty} G_R(\lambda) = D_{\min} - D$ when
`∀ y, 0 < r y`. -/
theorem tendsto_rdRootFn_atTop [Nonempty Y] {r : Y → ℝ} (hr_pos : ∀ y, 0 < r y)
    (p : X → ℝ) (d : X → Y → ℝ) (D : ℝ) :
    Tendsto (rdRootFn p d D r) atTop (𝓝 (minDistortion p d - D)) := by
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
  have hrew : rdRootFn p d D r = fun lam ↦
      (∑ x : X, ∑ y : Y, p x * gibbsChannel r d lam x y * d x y) - D := by
    funext lam; rfl
  rw [hrew, minDistortion_def]
  refine (hfin_sum_X Finset.univ
    (fun x lam ↦ ∑ y : Y, p x * gibbsChannel r d lam x y * d x y)
    (fun x ↦ p x * Finset.univ.inf' Finset.univ_nonempty (d x))
    fun x _ ↦ ?_).sub_const D
  let mx : ℝ := Finset.univ.inf' Finset.univ_nonempty (d x)
  have hrow_eq : (fun lam ↦ ∑ y : Y, p x * gibbsChannel r d lam x y * d x y) =
      fun lam ↦ p x * ((∑ y : Y, d x y * Real.exp (-lam * (d x y - mx)) * r y) /
        (∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y)) := by
    funext lam
    rw [Finset.sum_congr rfl fun y _ ↦ mul_assoc (p x) _ _, ← Finset.mul_sum]
    congr 1
    simp only [gibbsChannel_apply]
    have hfactor_num : (∑ y : Y, Real.exp (-lam * d x y) * r y /
        (∑ k : Y, Real.exp (-lam * d x k) * r k) * d x y) =
        (Real.exp (-lam * mx) * ∑ y : Y, d x y * Real.exp (-lam * (d x y - mx)) * r y) /
          (∑ k : Y, Real.exp (-lam * d x k) * r k) := by
      rw [Finset.sum_congr rfl fun y _ ↦ div_mul_eq_mul_div _ _ _, ← Finset.sum_div, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hexp : Real.exp (-lam * d x y) =
          Real.exp (-lam * mx) * Real.exp (-lam * (d x y - mx)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    have hfactor_den : (∑ k : Y, Real.exp (-lam * d x k) * r k) =
        Real.exp (-lam * mx) * ∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hexp : Real.exp (-lam * d x y) =
          Real.exp (-lam * mx) * Real.exp (-lam * (d x y - mx)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]; ring
    rw [hfactor_num, hfactor_den, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rw [hrow_eq]
  refine Tendsto.const_mul (p x) ?_
  let Jx : Finset Y := Finset.univ.filter fun y ↦ d x y = mx
  have hJx_nonempty : Jx.Nonempty := by
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (d x)
    exact ⟨y₀, Finset.mem_filter.mpr ⟨mem_univ y₀, hy₀.symm⟩⟩
  let Sx : ℝ := ∑ y ∈ Jx, r y
  have hSx_pos : 0 < Sx := Finset.sum_pos (fun y _ ↦ hr_pos y) hJx_nonempty
  have hterm_lim : ∀ y : Y,
      Tendsto (fun lam ↦ Real.exp (-lam * (d x y - mx)) * r y) atTop
        (𝓝 (if d x y = mx then r y else 0)) := by
    intro y
    by_cases hy : d x y = mx
    · simp [hy]
    · simp only [hy, ↓reduceIte]
      have hdiff_pos : 0 < d x y - mx :=
        sub_pos.mpr (lt_of_le_of_ne (Finset.inf'_le (d x) (mem_univ y)) (Ne.symm hy))
      have hneg : Tendsto (fun lam ↦ -lam * (d x y - mx)) atTop atBot :=
        (Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hdiff_pos) tendsto_id).congr fun lam ↦ by
          simp only [id_eq]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg).mul_const (r y)
  have hnum_lim :
      Tendsto (fun lam ↦ ∑ y : Y, d x y * Real.exp (-lam * (d x y - mx)) * r y) atTop
        (𝓝 (mx * Sx)) := by
    have h1 := hfin_sum_Y Finset.univ
      (fun y lam ↦ d x y * (Real.exp (-lam * (d x y - mx)) * r y))
      (fun y ↦ d x y * if d x y = mx then r y else 0) fun y _ ↦
      (hterm_lim y).const_mul (d x y)
    have hfun_eq : (fun lam ↦ ∑ y : Y, d x y * Real.exp (-lam * (d x y - mx)) * r y) =
        fun lam ↦ ∑ y : Y, d x y * (Real.exp (-lam * (d x y - mx)) * r y) := by
      ext lam; exact Finset.sum_congr rfl fun y _ ↦ by ring
    rw [hfun_eq]
    convert h1 using 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx),
        d x y * if d x y = mx then r y else 0) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    have heq : (∑ y ∈ Jx, d x y * if d x y = mx then r y else 0) = ∑ y ∈ Jx, mx * r y :=
      Finset.sum_congr rfl fun y hy ↦ by
        have hym := (Finset.mem_filter.mp hy).2
        simp [hym]
    rw [heq, ← Finset.mul_sum]
  have hden_lim :
      Tendsto (fun lam ↦ ∑ y : Y, Real.exp (-lam * (d x y - mx)) * r y) atTop (𝓝 Sx) := by
    have h1 := hfin_sum_Y Finset.univ
      (fun y lam ↦ Real.exp (-lam * (d x y - mx)) * r y)
      (fun y ↦ if d x y = mx then r y else 0) fun y _ ↦ hterm_lim y
    convert h1 using 2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ d x y = mx)]
    have hzero : (∑ y ∈ Finset.univ.filter (fun y ↦ ¬ d x y = mx),
        if d x y = mx then r y else 0) = 0 :=
      Finset.sum_eq_zero fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2]
  have hdiv := hnum_lim.div hden_lim hSx_pos.ne'
  rwa [mul_div_cancel_right₀ _ hSx_pos.ne'] at hdiv

/-- Existence and uniqueness of a positive multiplier $\lambda \in (0, \infty)$ solving
$G_R(\lambda) = 0$ for any $D \in (D_{\min}, D_{\max})$ and positive marginal `r`. -/
theorem existsUnique_rdRootFn_eq_zero [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    ∃! lam : ℝ, 0 < lam ∧ rdRootFn p d D r lam = 0 := by
  have h0_pos : 0 < rdRootFn p d D r 0 := by
    linarith [maxDistortion_sub_le_rdRootFn_zero (p := p) hr d D]
  have hlim := tendsto_rdRootFn_atTop hr_pos p d D
  have hev : ∀ᶠ lam in atTop, rdRootFn p d D r lam < 0 :=
    hlim.eventually (gt_mem_nhds (sub_neg.mpr hD_min))
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  let b : ℝ := max 1 B
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
  have hb_neg : rdRootFn p d D r b < 0 := hB b (le_max_right 1 B)
  have hivt := intermediate_value_Icc' hb_pos.le (continuous_rdRootFn p d D hr).continuousOn
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := hivt ⟨hb_neg.le, h0_pos.le⟩
  have hlam_pos : 0 < lam := by
    rcases hlam_mem.1.eq_or_lt with rfl | hpos
    · linarith
    · exact hpos
  have hanti := strictAnti_rdRootFn hp hr hr_pos (hD_min.trans hD_max) D
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨_, hlam'_eq⟩ ↦ ?_⟩
  exact hanti.injective (hlam'_eq.trans hlam_eq.symm)

/-- The exact multiplier $\lambda(\mathbf{r}) > 0$ solving $G_R(\lambda) = 0$ when
$D \in (D_{\min}, D_{\max})$ and $\mathbf{r} > 0$. -/
def rdExactMultiplier [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    ℝ :=
  Classical.choose (existsUnique_rdRootFn_eq_zero hp hr hr_pos hD_min hD_max).exists

/-- Positivity of `rdExactMultiplier`. -/
lemma rdExactMultiplier_pos [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    0 < rdExactMultiplier hp hr hr_pos hD_min hD_max :=
  (Classical.choose_spec (existsUnique_rdRootFn_eq_zero hp hr hr_pos hD_min hD_max).exists).1

/-- Root property `rdRootFn p d D r (rdExactMultiplier ...) = 0`. -/
lemma rdRootFn_rdExactMultiplier_eq_zero [Nonempty Y] {p : X → ℝ} {r : Y → ℝ}
    (hp : IsProbDist p) (hr : IsProbDist r) (hr_pos : ∀ y, 0 < r y)
    {d : X → Y → ℝ} {D : ℝ} (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    rdRootFn p d D r (rdExactMultiplier hp hr hr_pos hD_min hD_max) = 0 :=
  (Classical.choose_spec (existsUnique_rdRootFn_eq_zero hp hr hr_pos hD_min hD_max).exists).2

/-- Dual normalization function $F_R(\eta) = \sum_{y \in Y} \frac{\sum_{x \in X} w(y \mid x) p(x)}
{\eta} - 1$ for the simplex multiplier $\eta$ in the RD problem. -/
def rdMultiplierF (p : X → ℝ) (w : X → Y → ℝ) (eta : ℝ) : ℝ :=
  (∑ y : Y, marginalOutput p w y / eta) - 1

/-- Definitional unfolding of `rdMultiplierF`. -/
lemma rdMultiplierF_def (p : X → ℝ) (w : X → Y → ℝ) (eta : ℝ) :
    rdMultiplierF p w eta = (∑ y : Y, marginalOutput p w y / eta) - 1 :=
  rfl

/-- Unique root $\eta = 1$ of $F_R(\eta) = 0$ for any probability distribution `p` and conditional
channel `w`. -/
lemma rdMultiplierF_eq_zero_iff {p : X → ℝ} {w : X → Y → ℝ}
    (hp : IsProbDist p) (hw : IsCondChannel w) (eta : ℝ) :
    rdMultiplierF p w eta = 0 ↔ eta = 1 := by
  rw [rdMultiplierF_def, ← Finset.sum_div, (isProbDist_marginalOutput hp hw).sum_eq_one,
    sub_eq_zero, one_div, inv_eq_one]

end RDRootFunction

section CBAIterationRD

variable {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]

/-- Inductive state `(r^{(n)}, w^{(n)}, λ^{(n)})` of the exact CBA algorithm for the RD function
(Algorithm 1), indexed by `n : ℕ` (with `n = 0` corresponding to step
`1` initialized at uniform `r^{(1)}_y = 1 / |Y|`). -/
def cbaRDState {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) :
    ℕ → { r : Y → ℝ // IsProbDist r ∧ ∀ y, 0 < r y }
  | 0 =>
    ⟨fun _ : Y ↦ (1 : ℝ) / Fintype.card Y, by
      have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
      refine ⟨isProbDist_iff.mpr ⟨fun _ ↦ div_nonneg zero_le_one hcard_pos.le, ?_⟩,
        fun _ ↦ div_pos zero_lt_one hcard_pos⟩
      simp [hcard_pos.ne']⟩
  | n + 1 =>
    let st := cbaRDState hp hD_min hD_max n
    let lam := rdExactMultiplier hp st.2.1 st.2.2 hD_min hD_max
    let w := gibbsChannel st.1 d lam
    ⟨marginalOutput p w,
      isProbDist_marginalOutput hp (isCondChannel_gibbsChannel st.2.1 d lam),
      marginalOutput_pos_of_pos hp fun x y ↦ gibbsChannel_pos st.2.1 d lam x (st.2.2 y)⟩

/-- Marginal distribution $\mathbf{r}^{(n)}$ at iteration `n` (`n = 0` is the initial uniform
marginal $\mathbf{r}^{(1)}$) of the exact CBA algorithm for RD. -/
def cbaRDMarginal {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) : Y → ℝ :=
  (cbaRDState hp hD_min hD_max n).1

/-- Multiplier $\lambda^{(n)}$ at iteration `n` of the exact CBA algorithm for RD. -/
def cbaRDMultiplier {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) : ℝ :=
  let st := cbaRDState hp hD_min hD_max n
  rdExactMultiplier hp st.2.1 st.2.2 hD_min hD_max

/-- Conditional transition kernel $\mathbf{w}^{(n)} = \tilde{\mathbf{w}}(\mathbf{r}^{(n)})$
at iteration `n` of the exact CBA algorithm for RD. -/
def cbaRDChannel {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) : X → Y → ℝ :=
  gibbsChannel (cbaRDMarginal hp hD_min hD_max n) d (cbaRDMultiplier hp hD_min hD_max n)

/-- Initial marginal `cbaRDMarginal ... 0` is uniform `1 / |Y|`. -/
lemma cbaRDMarginal_zero {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (y : Y) :
    cbaRDMarginal hp hD_min hD_max 0 y = (1 : ℝ) / Fintype.card Y :=
  rfl

/-- Recurrence `cbaRDMarginal ... (n + 1) = marginalOutput p (cbaRDChannel ... n)`. -/
lemma cbaRDMarginal_succ {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    cbaRDMarginal hp hD_min hD_max (n + 1) =
      marginalOutput p (cbaRDChannel hp hD_min hD_max n) :=
  rfl

/-- Every iterate `cbaRDMarginal ... n` is a probability distribution on `Y`. -/
lemma isProbDist_cbaRDMarginal {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    IsProbDist (cbaRDMarginal hp hD_min hD_max n) :=
  (cbaRDState hp hD_min hD_max n).2.1

/-- Every iterate `cbaRDMarginal ... n` is entrywise strictly positive. -/
lemma cbaRDMarginal_pos {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) (y : Y) :
    0 < cbaRDMarginal hp hD_min hD_max n y :=
  (cbaRDState hp hD_min hD_max n).2.2 y

/-- Every iterate `cbaRDChannel ... n` is a valid conditional channel. -/
lemma isCondChannel_cbaRDChannel {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    IsCondChannel (cbaRDChannel hp hD_min hD_max n) :=
  isCondChannel_gibbsChannel (isProbDist_cbaRDMarginal hp hD_min hD_max n) d _

/-- Every iterate `cbaRDChannel ... n` is entrywise strictly positive. -/
lemma cbaRDChannel_pos {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) (x : X) (y : Y) :
    0 < cbaRDChannel hp hD_min hD_max n x y :=
  gibbsChannel_pos (isProbDist_cbaRDMarginal hp hD_min hD_max n) d _ x
    (cbaRDMarginal_pos hp hD_min hD_max n y)

/-- Every iterate multiplier `cbaRDMultiplier ... n` is strictly positive. -/
lemma cbaRDMultiplier_pos {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    0 < cbaRDMultiplier hp hD_min hD_max n := by
  let st := cbaRDState hp hD_min hD_max n
  exact rdExactMultiplier_pos hp st.2.1 st.2.2 hD_min hD_max

/-- Every iterate `cbaRDChannel ... n` satisfies the active distortion constraint
$\mathbb{E}_{P_{XY}}[d(X, Y)] = D$. -/
lemma expectedDistortion_cbaRDChannel {p : X → ℝ} (hp : IsProbDist p) {d : X → Y → ℝ} {D : ℝ}
    (hD_min : minDistortion p d < D) (hD_max : D < maxDistortion p d) (n : ℕ) :
    expectedDistortion p (cbaRDChannel hp hD_min hD_max n) d = D := by
  have hroot := rdRootFn_rdExactMultiplier_eq_zero hp
    (isProbDist_cbaRDMarginal hp hD_min hD_max n)
    (cbaRDMarginal_pos hp hD_min hD_max n) hD_min hD_max
  rw [rdRootFn_def, sub_eq_zero] at hroot
  exact hroot

end CBAIterationRD

end Papers.arxiv_2305_02650

end
