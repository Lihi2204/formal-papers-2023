module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Benslimane, Nazih Abderrazzak Gadhi,
   "Comments on "Necessary optimality conditions of an optimization problem governed by a double
   phase PDE"", arXiv:2312.09142, https://arxiv.org/abs/2312.09142. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2312_09142.EnergyFunctional
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic

/-!
# Pseudo-Double Phase Weak Formulations and Gâteaux Euler--Lagrange Identity

This module formalizes the signed power nonlinearity, weak formulations, and Gâteaux
differentiability of the energy functional `\mathcal{J}` from `arXiv:2312.09142` (Section 1,
lines 122--189, and Section 2, lines 231--248):

1. **Signed power nonlinearity `signedRpow`**: `t \mapsto |t|^{r-2} t` (with value `0` at `t = 0`),
   its differentiability `d/dt(|t|^r) = r |t|^{r-2} t` for `r > 1`, and domination bounds for
   differentiation under the integral sign.
2. **Weak formulations (`\eqref{33}` / `\eqref{bbg}` vs `\eqref{12}`)**:
   `IsWeakPseudoDoublePhaseSol` (the coordinate-wise pseudo-double phase weak formulation
   `\eqref{33}`), the nontrivial solution set `pseudoDoublePhaseSolSet` (`\psi(f)`), and
   `IsWeakStandardDoublePhaseSol` (the isotropic double-phase weak formulation `\eqref{12}`).
3. **Gâteaux derivative of `\mathcal{J}` and Euler--Lagrange equivalence**: for `1 < q \le p` and
   `0 \le \mu(x) \le \mu_1` on bounded `\Omega`, the directional derivative of `\mathcal{J}` at
   `u` in direction `\varphi \in \mathcal{W}_0^{1,p}(\Omega)` equals the residual of `\eqref{33}`,
   so critical points (and in particular minimizers) of `\mathcal{J}` solve the pseudo-double
   phase problem `\eqref{bbg}`.

## Main declarations

- `Papers.arxiv_2312_09142.signedRpow`,
  `Papers.arxiv_2312_09142.signedRpow_def`,
  `Papers.arxiv_2312_09142.hasDerivAt_abs_rpow`,
  `Papers.arxiv_2312_09142.hasDerivAt_inv_mul_abs_rpow_linear`,
  `Papers.arxiv_2312_09142.abs_signedRpow_linear_mul_le`
- `Papers.arxiv_2312_09142.IsWeakPseudoDoublePhaseSol`,
  `Papers.arxiv_2312_09142.pseudoDoublePhaseSolSet`,
  `Papers.arxiv_2312_09142.IsWeakStandardDoublePhaseSol`
- `Papers.arxiv_2312_09142.hasDerivAt_doublePhaseEnergy`,
  `Papers.arxiv_2312_09142.gateauxDeriv_doublePhaseEnergy_eq_zero_iff`,
  `Papers.arxiv_2312_09142.isWeakPseudoDoublePhaseSol_of_isMinOn`

## Source correspondence

- `main.tex`:
  - Lines 122--132: `pseudoDoublePhaseSolSet`, `IsWeakStandardDoublePhaseSol` (`\eqref{12}`).
  - Lines 149--160, 231--245: `IsWeakPseudoDoublePhaseSol` (`\eqref{33}`, `\eqref{bbg}`).
  - Lines 161--189, 246--248: `hasDerivAt_doublePhaseEnergy`,
    `gateauxDeriv_doublePhaseEnergy_eq_zero_iff`, `isWeakPseudoDoublePhaseSol_of_isMinOn`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Signed Power Nonlinearity `|t|^{r-2} t` and Differentiability -/

section SignedPower

/-- The signed power nonlinearity `t \mapsto |t|^{r-2} t` (with value `0` at `t = 0`), appearing
in the pseudo-`p`-Laplacian `\widetilde{\Delta}_p` (`main.tex` lines 153, 238, 252). -/
def signedRpow (r t : ℝ) : ℝ :=
  |t| ^ (r - 2) * t

theorem signedRpow_def (r t : ℝ) : signedRpow r t = |t| ^ (r - 2) * t := by
  unfold signedRpow
  rfl

@[simp]
theorem signedRpow_zero (r : ℝ) : signedRpow r 0 = 0 := by
  simp [signedRpow_def]

@[simp]
theorem signedRpow_two (t : ℝ) : signedRpow 2 t = t := by
  simp [signedRpow_def]

theorem signedRpow_of_pos {r t : ℝ} (ht : 0 < t) : signedRpow r t = t ^ (r - 1) := by
  rw [signedRpow_def, abs_of_pos ht]
  calc
    t ^ (r - 2) * t = t ^ (r - 2) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ (r - 2 + 1) := (Real.rpow_add ht _ _).symm
    _ = t ^ (r - 1) := by ring_nf

theorem signedRpow_neg (r t : ℝ) : signedRpow r (-t) = -signedRpow r t := by
  simp [signedRpow_def, abs_neg]

theorem signedRpow_of_neg {r t : ℝ} (ht : t < 0) : signedRpow r t = -((-t) ^ (r - 1)) := by
  have h := signedRpow_of_pos (r := r) (neg_pos.mpr ht)
  rw [signedRpow_neg] at h
  linarith

theorem abs_signedRpow_le (r t : ℝ) :
    |signedRpow r t| ≤ |t| ^ (r - 1) := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [signedRpow_of_neg ht, abs_neg, abs_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr ht) _),
      abs_of_neg ht]
  · simp [Real.rpow_nonneg]
  · rw [signedRpow_of_pos ht, abs_of_pos (Real.rpow_pos_of_pos ht _), abs_of_pos ht]

/-- Derivative of `s \mapsto |s|^r` for `r > 1`: `d/ds (|s|^r) = r |s|^{r-2} s` everywhere on
`\mathbb{R}` (including at `s = 0`). -/
theorem hasDerivAt_abs_rpow {r : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ r) (r * signedRpow r t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hsub : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := (hasDerivAt_id t).neg
    have hpow : HasDerivAt (fun s : ℝ ↦ (-s) ^ r) (r * (-t) ^ (r - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (p := r) (Or.inl (neg_pos.mpr ht).ne')).comp t hsub
    have hev : (fun s : ℝ ↦ |s| ^ r) =ᶠ[nhds t] (fun s : ℝ ↦ (-s) ^ r) := by
      filter_upwards [eventually_lt_nhds ht] with s hs
      rw [abs_of_neg hs]
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedRpow_of_neg ht]
    ring
  · rw [signedRpow_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (|h| ^ r - |(0 : ℝ)| ^ r)‖) (𝓝[≠] 0) (nhds 0) := by
      have hr0 : 0 < r := by linarith
      have hr1 : 0 < r - 1 := by linarith
      have hpow0 : Tendsto (fun h : ℝ ↦ |h| ^ (r - 1)) (𝓝[≠] 0) (nhds 0) := by
        have hcont : Continuous (fun h : ℝ ↦ |h| ^ (r - 1)) :=
          continuous_abs.rpow_const fun _ ↦ Or.inr hr1.le
        simpa [Real.zero_rpow hr1.ne'] using
          hcont.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
      refine hpow0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [abs_zero, Real.zero_rpow hr0.ne', sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) r)]
      calc
        |h| ^ (r - 1) = |h| ^ (-1 : ℝ) * |h| ^ r := by
          rw [← Real.rpow_add (abs_pos.mpr hh)]
          ring_nf
        _ = |h|⁻¹ * |h| ^ r := by rw [Real.rpow_neg_one]
    simp only [zero_add]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  · have hpow : HasDerivAt (fun s : ℝ ↦ s ^ r) (r * t ^ (r - 1)) t :=
      Real.hasDerivAt_rpow_const (p := r) (Or.inl ht.ne')
    have hev : (fun s : ℝ ↦ |s| ^ r) =ᶠ[nhds t] (fun s : ℝ ↦ s ^ r) := by
      filter_upwards [eventually_gt_nhds ht] with s hs
      rw [abs_of_pos hs]
    refine (hpow.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [signedRpow_of_pos ht]

/-- Chain-rule derivative of `s \mapsto (1 / r) |a + s b|^r` for `r > 1`. -/
theorem hasDerivAt_inv_mul_abs_rpow_linear {r : ℝ} (hr : 1 < r) (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 / r) * |a + s * b| ^ r) (signedRpow r (a + t * b) * b) t := by
  have hr0 : r ≠ 0 := by linarith
  have hlin : HasDerivAt (fun s : ℝ ↦ a + s * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  have hcomp := ((hasDerivAt_abs_rpow hr (a + t * b)).comp t hlin).const_mul (1 / r)
  refine hcomp.congr_deriv ?_
  field_simp [hr0]

/-- Uniform domination bound for `|t| \le 1` and `r > 1`:
`|\text{signedRpow}(r, a + t b) \cdot b| \le (|a| + |b|)^{r-1} |b|`. -/
theorem abs_signedRpow_linear_mul_le {r : ℝ} (hr : 1 < r) (a b : ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    |signedRpow r (a + t * b) * b| ≤ (|a| + |b|) ^ (r - 1) * |b| := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg b)
  refine (abs_signedRpow_le r (a + t * b)).trans ?_
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
  calc
    |a + t * b| ≤ |a| + |t * b| := abs_add_le a (t * b)
    _ = |a| + |t| * |b| := by rw [abs_mul]
    _ ≤ |a| + 1 * |b| := by gcongr
    _ = |a| + |b| := by ring

end SignedPower

/-! ### Weak Formulations: Pseudo-Double Phase (`\eqref{33}`) vs Standard (`\eqref{12}`) -/

section WeakFormulations

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- Weak formulation `\eqref{33}` / `\eqref{bbg}` of the pseudo-double phase problem
(`main.tex` lines 151--158 and lines 234--245):
`\sum_{i=1}^n \int_\Omega (|\partial_{x_i} u|^{p-2}\partial_{x_i} u +`
`\mu(x)|\partial_{x_i} u|^{q-2}\partial_{x_i} u)\partial_{x_i}\varphi \, dx =`
`\int_\Omega f(x)\varphi(x)\,dx` for all `\varphi \in \mathcal{W}_0^{1,p}(\Omega)`. -/
def IsWeakPseudoDoublePhaseSol (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) : Prop :=
  ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p),
    (∑ i : Fin n, ∫ x in Omega,
      (signedRpow p (weakPartialDeriv u i x) +
        μ x * signedRpow q (weakPartialDeriv u i x)) *
        weakPartialDeriv φ i x) =
    ∫ x in Omega,
      f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x

/-- The set `\psi(f)` of all nontrivial weak solutions
`u \in \mathcal{W}_0^{1,p}(\Omega) \setminus \{0\}` of the pseudo-double phase problem
`\eqref{bbg}` (`main.tex` lines 122--123, 231--233). -/
def pseudoDoublePhaseSolSet (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :=
  {u | u ≠ 0 ∧ IsWeakPseudoDoublePhaseSol p q μ f u}

theorem pseudoDoublePhaseSolSet_def (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ) :
    pseudoDoublePhaseSolSet (Omega := Omega) p q μ f =
      {u | u ≠ 0 ∧ IsWeakPseudoDoublePhaseSol p q μ f u} := by
  unfold pseudoDoublePhaseSolSet
  rfl

/-- Weak formulation of the isotropic standard double-phase problem `\eqref{12}`
(`main.tex` lines 124--132):
`-\mathrm{div}(|\nabla u|^{p-2}\nabla u + \mu(x)|\nabla u|^{q-2}\nabla u) = f`,
tested against `\varphi \in \mathcal{W}_0^{1,p}(\Omega)`. -/
def IsWeakStandardDoublePhaseSol (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) : Prop :=
  ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p),
    (∑ i : Fin n, ∫ x in Omega,
      (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (p - 2) *
          weakPartialDeriv u i x +
        μ x *
          ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (q - 2) *
          weakPartialDeriv u i x) *
        weakPartialDeriv φ i x) =
    ∫ x in Omega,
      f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x

theorem isWeakPseudoDoublePhaseSol_def (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    IsWeakPseudoDoublePhaseSol p q μ f u ↔
      ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p),
        (∑ i : Fin n, ∫ x in Omega,
          (signedRpow p (weakPartialDeriv u i x) +
            μ x * signedRpow q (weakPartialDeriv u i x)) *
            weakPartialDeriv φ i x) =
        ∫ x in Omega,
          f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x := by
  unfold IsWeakPseudoDoublePhaseSol
  rfl

theorem isWeakStandardDoublePhaseSol_def (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    IsWeakStandardDoublePhaseSol p q μ f u ↔
      ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p),
        (∑ i : Fin n, ∫ x in Omega,
          (‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (p - 2) *
              weakPartialDeriv u i x +
            μ x *
              ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x‖ ^ (q - 2) *
              weakPartialDeriv u i x) *
            weakPartialDeriv φ i x) =
        ∫ x in Omega,
          f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x := by
  unfold IsWeakStandardDoublePhaseSol
  rfl

end WeakFormulations

/-! ### Gâteaux Differentiability of `\mathcal{J}` and Euler--Lagrange Equivalence -/

section GateauxEulerLagrange

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

private lemma aestronglyMeasurable_weakPartialDeriv {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume Omega p) (i : Fin n) :
    AEStronglyMeasurable (weakPartialDeriv u i) (volume.restrict Omega) := by
  have hgrad := Lp.aestronglyMeasurable
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
  have hproj : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ (WithLp.ofLp v) i) :=
    (continuous_apply i).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).continuous
  have hcomp : (fun x ↦ (WithLp.ofLp
      (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) x)) i) =
      weakPartialDeriv u i := by
    ext x
    rw [weakPartialDeriv_def]
  rw [← hcomp]
  exact hproj.comp_aestronglyMeasurable hgrad

private lemma integrable_rpow_add_abs_weakPartialDeriv {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable
      (fun x ↦ (|weakPartialDeriv u i x| + |weakPartialDeriv φ i x|) ^ p)
      (volume.restrict Omega) := by
  have hp0 : 0 < p := by linarith
  have hu_meas := aestronglyMeasurable_weakPartialDeriv u i
  have hφ_meas := aestronglyMeasurable_weakPartialDeriv φ i
  have hu := integrable_abs_weakPartialDeriv_rpow hp u i
  have hφ := integrable_abs_weakPartialDeriv_rpow hp φ i
  refine ((hu.add hφ).const_mul ((2 : ℝ) ^ p)).mono' ?_ ?_
  · exact ((hu_meas.norm.add hφ_meas.norm).aemeasurable.pow_const p).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have ha : 0 ≤ |weakPartialDeriv u i x| := abs_nonneg _
    have hb : 0 ≤ |weakPartialDeriv φ i x| := abs_nonneg _
    have hsum_nn : 0 ≤ |weakPartialDeriv u i x| + |weakPartialDeriv φ i x| := add_nonneg ha hb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsum_nn p)]
    have hmax : |weakPartialDeriv u i x| + |weakPartialDeriv φ i x| ≤
        2 * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) := by
      have := le_max_left (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)
      have := le_max_right (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)
      linarith
    calc
      (|weakPartialDeriv u i x| + |weakPartialDeriv φ i x|) ^ p ≤
          (2 * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)) ^ p :=
        Real.rpow_le_rpow hsum_nn hmax hp0.le
      _ = (2 : ℝ) ^ p * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left ha)
      _ ≤ (2 : ℝ) ^ p * (|weakPartialDeriv u i x| ^ p + |weakPartialDeriv φ i x| ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two p)
        rcases le_total (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left hle]
          linarith [Real.rpow_nonneg hb p]

private lemma integrable_dom_rpow_linear {r : ℝ} (hr : 1 < r)
    {g h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict Omega))
    (hh : AEStronglyMeasurable h (volume.restrict Omega))
    (hdom : Integrable (fun x ↦ (|g x| + |h x|) ^ r) (volume.restrict Omega)) :
    Integrable (fun x ↦ (|g x| + |h x|) ^ (r - 1) * |h x|) (volume.restrict Omega) := by
  refine hdom.mono' ?_ ?_
  · exact (((hg.norm.add hh.norm).aemeasurable.pow_const (r - 1)).mul
      hh.norm.aemeasurable).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have hs : 0 ≤ |g x| + |h x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs _) (abs_nonneg _))]
    calc
      (|g x| + |h x|) ^ (r - 1) * |h x| ≤
          (|g x| + |h x|) ^ (r - 1) * (|g x| + |h x|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) (Real.rpow_nonneg hs _)
      _ = (|g x| + |h x|) ^ r := by
        rcases eq_or_lt_of_le hs with h0 | hpos
        · rw [← h0, Real.zero_rpow (by linarith : r ≠ 0), mul_zero]
        · calc
            (|g x| + |h x|) ^ (r - 1) * (|g x| + |h x|) =
                (|g x| + |h x|) ^ (r - 1) * (|g x| + |h x|) ^ (1 : ℝ) := by rw [Real.rpow_one]
            _ = (|g x| + |h x|) ^ (r - 1 + 1) := (Real.rpow_add hpos _ _).symm
            _ = (|g x| + |h x|) ^ r := by ring_nf

private lemma integrable_rpow_add_abs_weakPartialDeriv_of_le
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q : ℝ} (hq0 : 0 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable
      (fun x ↦ (|weakPartialDeriv u i x| + |weakPartialDeriv φ i x|) ^ q)
      (volume.restrict Omega) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  have hu_meas := aestronglyMeasurable_weakPartialDeriv u i
  have hφ_meas := aestronglyMeasurable_weakPartialDeriv φ i
  have hu_q : MemLp (weakPartialDeriv u i) (ENNReal.ofReal q) (volume.restrict Omega) :=
    (memLp_weakPartialDeriv u i).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hφ_q : MemLp (weakPartialDeriv φ i) (ENNReal.ofReal q) (volume.restrict Omega) :=
    (memLp_weakPartialDeriv φ i).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hu_int : Integrable (fun x ↦ |weakPartialDeriv u i x| ^ q) (volume.restrict Omega) := by
    have := hu_q.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le] using this
  have hφ_int : Integrable (fun x ↦ |weakPartialDeriv φ i x| ^ q) (volume.restrict Omega) := by
    have := hφ_q.integrable_norm_rpow (by positivity) ENNReal.ofReal_ne_top
    simpa [ENNReal.toReal_ofReal hq0.le] using this
  refine ((hu_int.add hφ_int).const_mul ((2 : ℝ) ^ q)).mono' ?_ ?_
  · exact ((hu_meas.norm.add hφ_meas.norm).aemeasurable.pow_const q).aestronglyMeasurable
  · refine ae_of_all _ fun x ↦ ?_
    have ha : 0 ≤ |weakPartialDeriv u i x| := abs_nonneg _
    have hb : 0 ≤ |weakPartialDeriv φ i x| := abs_nonneg _
    have hsum_nn : 0 ≤ |weakPartialDeriv u i x| + |weakPartialDeriv φ i x| := add_nonneg ha hb
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsum_nn q)]
    have hmax : |weakPartialDeriv u i x| + |weakPartialDeriv φ i x| ≤
        2 * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) := by
      have := le_max_left (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)
      have := le_max_right (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)
      linarith
    calc
      (|weakPartialDeriv u i x| + |weakPartialDeriv φ i x|) ^ q ≤
          (2 * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|)) ^ q :=
        Real.rpow_le_rpow hsum_nn hmax hq0.le
      _ = (2 : ℝ) ^ q * max (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) ^ q :=
        Real.mul_rpow zero_le_two (le_max_of_le_left ha)
      _ ≤ (2 : ℝ) ^ q * (|weakPartialDeriv u i x| ^ q + |weakPartialDeriv φ i x| ^ q) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two q)
        rcases le_total (|weakPartialDeriv u i x|) (|weakPartialDeriv φ i x|) with hle | hle
        · rw [max_eq_right hle]
          linarith [Real.rpow_nonneg ha q]
        · rw [max_eq_left hle]
          linarith [Real.rpow_nonneg hb q]

private lemma integrable_and_hasDerivAt_coord_p_term {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable
      (fun x ↦ signedRpow p (weakPartialDeriv u i x) * weakPartialDeriv φ i x)
      (volume.restrict Omega) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Omega, (1 / p) * |weakPartialDeriv (u + t • φ) i x| ^ p)
      (∫ x in Omega, signedRpow p (weakPartialDeriv u i x) * weakPartialDeriv φ i x)
      0 := by
  have hu_meas := aestronglyMeasurable_weakPartialDeriv u i
  have hφ_meas := aestronglyMeasurable_weakPartialDeriv φ i
  have hdom := integrable_dom_rpow_linear hp1 hu_meas hφ_meas
    (integrable_rpow_add_abs_weakPartialDeriv hp1.le u φ i)
  have h_eq :
      (fun t : ℝ ↦ ∫ x in Omega, (1 / p) * |weakPartialDeriv (u + t • φ) i x| ^ p) =
      fun t : ℝ ↦ ∫ x in Omega,
        (1 / p) * |weakPartialDeriv u i x + t * weakPartialDeriv φ i x| ^ p := by
    ext t
    refine integral_congr_ae ?_
    filter_upwards [weakPartialDeriv_add_smul_ae u φ t i] with x hx
    rw [hx]
  rw [h_eq]
  have hF0_meas : AEStronglyMeasurable
      (fun x ↦ signedRpow p (weakPartialDeriv u i x + 0 * weakPartialDeriv φ i x) *
        weakPartialDeriv φ i x)
      (volume.restrict Omega) := by
    refine ((((hu_meas.norm.aemeasurable.pow_const (p - 2)).mul hu_meas.aemeasurable).mul
      hφ_meas.aemeasurable).aestronglyMeasurable).congr (ae_of_all _ fun x ↦ ?_)
    simp [signedRpow_def]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (1 / p) * |weakPartialDeriv u i x + t * weakPartialDeriv φ i x| ^ p)
    (F' := fun t x ↦
      signedRpow p (weakPartialDeriv u i x + t * weakPartialDeriv φ i x) * weakPartialDeriv φ i x)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      ((((hu_meas.add (hφ_meas.const_mul t)).norm.aemeasurable.pow_const p).const_mul
        (1 / p))).aestronglyMeasurable)
    (by
      simpa using (integrable_abs_weakPartialDeriv_rpow hp1.le u i).const_mul (1 / p))
    hF0_meas
    (ae_of_all _ fun x t (ht : dist t 0 < 1) ↦ by
      have ht1 : |t| ≤ 1 := by
        rw [Real.dist_eq, sub_zero] at ht
        exact ht.le
      rw [Real.norm_eq_abs]
      exact abs_signedRpow_linear_mul_le hp1 _ _ ht1)
    hdom
    (ae_of_all _ fun x t _ ↦ hasDerivAt_inv_mul_abs_rpow_linear hp1 _ _ t)
  refine ⟨?_, ?_⟩
  · simpa using hmain.1
  · simpa using hmain.2

private lemma integrable_and_hasDerivAt_coord_q_term
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable
      (fun x ↦ (μ x * signedRpow q (weakPartialDeriv u i x)) * weakPartialDeriv φ i x)
      (volume.restrict Omega) ∧
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Omega, (1 / q) * (μ x * |weakPartialDeriv (u + t • φ) i x| ^ q))
      (∫ x in Omega, (μ x * signedRpow q (weakPartialDeriv u i x)) * weakPartialDeriv φ i x)
      0 := by
  have hq0 : 0 < q := by linarith
  have hu_meas := aestronglyMeasurable_weakPartialDeriv u i
  have hφ_meas := aestronglyMeasurable_weakPartialDeriv φ i
  have hsum_q := integrable_rpow_add_abs_weakPartialDeriv_of_le hOmega hq0 hqp u φ i
  have hdom : Integrable
      (fun x ↦ μ₁ * ((|weakPartialDeriv u i x| + |weakPartialDeriv φ i x|) ^ (q - 1) *
        |weakPartialDeriv φ i x|))
      (volume.restrict Omega) :=
    (integrable_dom_rpow_linear hq1 hu_meas hφ_meas hsum_q).const_mul μ₁
  have h_eq :
      (fun t : ℝ ↦ ∫ x in Omega, (1 / q) * (μ x * |weakPartialDeriv (u + t • φ) i x| ^ q)) =
      fun t : ℝ ↦ ∫ x in Omega,
        μ x * ((1 / q) * |weakPartialDeriv u i x + t * weakPartialDeriv φ i x| ^ q) := by
    ext t
    refine integral_congr_ae ?_
    filter_upwards [weakPartialDeriv_add_smul_ae u φ t i] with x hx
    rw [hx]
    ring
  rw [h_eq]
  have hμ_bounds : ∀ᵐ x ∂volume.restrict Omega, 0 ≤ μ x ∧ μ x ≤ μ₁ := by
    rw [ae_restrict_iff' Omega.isOpen.measurableSet]
    exact ae_of_all _ fun x hx ↦ ⟨hμ.nonneg hx, hμ.le_upper hx⟩
  have hF0_meas : AEStronglyMeasurable
      (fun x ↦ μ x * (signedRpow q (weakPartialDeriv u i x + 0 * weakPartialDeriv φ i x) *
        weakPartialDeriv φ i x))
      (volume.restrict Omega) := by
    refine (hμ_meas.mul
      ((((hu_meas.norm.aemeasurable.pow_const (q - 2)).mul hu_meas.aemeasurable).mul
        hφ_meas.aemeasurable).aestronglyMeasurable)).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, signedRpow_def, zero_mul, add_zero]
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ μ x * ((1 / q) * |weakPartialDeriv u i x + t * weakPartialDeriv φ i x| ^ q))
    (F' := fun t x ↦
      μ x * (signedRpow q (weakPartialDeriv u i x + t * weakPartialDeriv φ i x) *
        weakPartialDeriv φ i x))
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun t ↦
      (hμ_meas.mul
        ((((hu_meas.add (hφ_meas.const_mul t)).norm.aemeasurable.pow_const q).const_mul
          (1 / q))).aestronglyMeasurable))
    (by
      have hint_u :=
        (integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1.le hqp hμ_meas hμ u i).const_mul
          (1 / q)
      refine hint_u.congr (ae_of_all _ fun x ↦ ?_)
      simp only [zero_mul, add_zero]
      ring)
    hF0_meas
    (by
      filter_upwards [hμ_bounds] with x hx t (ht : dist t 0 < 1)
      have ht1 : |t| ≤ 1 := by
        rw [Real.dist_eq, sub_zero] at ht
        exact ht.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
      exact mul_le_mul hx.2 (abs_signedRpow_linear_mul_le hq1 _ _ ht1) (abs_nonneg _)
        hμ.pos_upper.le)
    hdom
    (ae_of_all _ fun x t _ ↦ (hasDerivAt_inv_mul_abs_rpow_linear hq1 _ _ t).const_mul (μ x))
  refine ⟨?_, ?_⟩
  · refine hmain.1.congr (ae_of_all _ fun x ↦ ?_)
    simp only [zero_mul, add_zero]
    ring
  · refine hmain.2.congr_deriv ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [zero_mul, add_zero]
    ring

private lemma hasDerivAt_source_term {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hfu : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (hfφ : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega)) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Omega,
        f x * TauCeti.W1p.value
          ((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
            TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (∫ x in Omega,
        f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      0 := by
  have hlin :
      (fun t : ℝ ↦ ∫ x in Omega,
        f x * TauCeti.W1p.value
          ((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
            TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) =
      fun t : ℝ ↦
        (∫ x in Omega,
          f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) +
        t * (∫ x in Omega,
          f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) := by
    ext t
    have hval : TauCeti.W1p.value
        (((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
          TauCeti.W1p volume Omega (ENNReal.ofReal p))) =
        TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) +
          t • TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) := by
      simp only [← TauCeti.W1p.valueL_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
        map_smul]
    have hadd := Lp.coeFn_add
      (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
      (t • TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
    have hsmul := Lp.coeFn_smul t
      (TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)))
    have hae : (fun x ↦ f x *
        TauCeti.W1p.value ((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
          TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) =ᵐ[volume.restrict Omega]
        fun x ↦ (f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) +
          t * (f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x) := by
      filter_upwards [hadd, hsmul] with x hx1 hx2
      rw [hval, hx1]
      simp only [Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
      ring
    rw [integral_congr_ae hae, integral_add hfu (hfφ.const_mul t), integral_const_mul]
  rw [hlin]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
    (∫ x in Omega,
      f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)).const_add
    (∫ x in Omega,
      f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)

/-- Gâteaux directional derivative of the double-phase energy functional `\mathcal{J}` at `u` in
direction `\varphi \in \mathcal{W}_0^{1,p}(\Omega)` (`main.tex` lines 161--189, 246--248):
under `1 < q \le p` and `0 \le \mu(x) \le \mu_1` on bounded `\Omega`, the directional derivative
`d/dt|_{t=0} \mathcal{J}(u + t\varphi)` equals the residual of `\eqref{33}`. -/
theorem hasDerivAt_doublePhaseEnergy
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hfu : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega))
    (hfφ : Integrable
      (fun x ↦ f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega)) :
    HasDerivAt
      (fun t : ℝ ↦ doublePhaseEnergy p q μ f (u + t • φ))
      ((∑ i : Fin n, ∫ x in Omega,
        (signedRpow p (weakPartialDeriv u i x) +
          μ x * signedRpow q (weakPartialDeriv u i x)) *
          weakPartialDeriv φ i x) -
        ∫ x in Omega,
          f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      0 := by
  have hp1 : 1 < p := lt_of_lt_of_le hq1 hqp
  have hp_sum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin n, ∫ x in Omega, (1 / p) * |weakPartialDeriv (u + t • φ) i x| ^ p)
      (∑ i : Fin n, ∫ x in Omega, signedRpow p (weakPartialDeriv u i x) * weakPartialDeriv φ i x)
      0 :=
    HasDerivAt.fun_sum fun i _ ↦ (integrable_and_hasDerivAt_coord_p_term hp1 u φ i).2
  have hq_sum : HasDerivAt
      (fun t : ℝ ↦
        ∑ i : Fin n, ∫ x in Omega, (1 / q) * (μ x * |weakPartialDeriv (u + t • φ) i x| ^ q))
      (∑ i : Fin n, ∫ x in Omega,
        (μ x * signedRpow q (weakPartialDeriv u i x)) * weakPartialDeriv φ i x)
      0 :=
    HasDerivAt.fun_sum fun i _ ↦
      (integrable_and_hasDerivAt_coord_q_term hOmega hq1 hqp hμ_meas hμ u φ i).2
  have hsrc := hasDerivAt_source_term u φ hfu hfφ
  have hcomb : HasDerivAt
      (fun t : ℝ ↦ doublePhaseEnergy p q μ f (u + t • φ))
      (((∑ i : Fin n,
          ∫ x in Omega, signedRpow p (weakPartialDeriv u i x) * weakPartialDeriv φ i x) +
        ∑ i : Fin n, ∫ x in Omega,
          (μ x * signedRpow q (weakPartialDeriv u i x)) * weakPartialDeriv φ i x) -
        ∫ x in Omega,
          f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      0 :=
    ((hp_sum.add hq_sum).sub hsrc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [Pi.add_apply, Pi.sub_apply]
        calc
          doublePhaseEnergy p q μ f (u + t • φ) =
              (1 / p) * (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv (u + t • φ) i x| ^ p) +
                (1 / q) *
                  (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv (u + t • φ) i x| ^ q) -
                ∫ x in Omega, f x *
                  TauCeti.W1p.value ((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
                    TauCeti.W1p volume Omega (ENNReal.ofReal p)) x :=
            @doublePhaseEnergy_def _ _ p q _ μ f (u + t • φ)
          _ = (∑ i : Fin n, ∫ x in Omega, (1 / p) * |weakPartialDeriv (u + t • φ) i x| ^ p) +
              (∑ i : Fin n, ∫ x in Omega,
                (1 / q) * (μ x * |weakPartialDeriv (u + t • φ) i x| ^ q)) -
              ∫ x in Omega, f x *
                TauCeti.W1p.value ((u + t • φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
                  TauCeti.W1p volume Omega (ENNReal.ofReal p)) x := by
            simp only [Finset.mul_sum, integral_const_mul])
  refine hcomb.congr_deriv ?_
  rw [← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hint_p := (integrable_and_hasDerivAt_coord_p_term hp1 u φ i).1
  have hint_q := (integrable_and_hasDerivAt_coord_q_term hOmega hq1 hqp hμ_meas hμ u φ i).1
  rw [← integral_add hint_p hint_q]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  ring

/-- Euler--Lagrange equivalence (`main.tex` lines 246--248): the Gâteaux derivative of
`\mathcal{J}` at `u` vanishes in every direction `\varphi \in \mathcal{W}_0^{1,p}(\Omega)` if
and only if `u` satisfies the weak pseudo-double phase equation `\eqref{33}` / `\eqref{bbg}`. -/
theorem gateauxDeriv_doublePhaseEnergy_eq_zero_iff
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p))
    (hf : ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p), Integrable
      (fun x ↦ f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega)) :
    (∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p),
      deriv (fun t : ℝ ↦ doublePhaseEnergy p q μ f (u + t • φ)) 0 = 0) ↔
      IsWeakPseudoDoublePhaseSol p q μ f u := by
  refine ⟨fun hcrit φ ↦ ?_, fun hsol φ ↦ ?_⟩
  · have hd := (hasDerivAt_doublePhaseEnergy hOmega hq1 hqp hμ_meas hμ u φ (hf u) (hf φ)).deriv
    have h0 := hcrit φ
    rw [hd, sub_eq_zero] at h0
    exact h0
  · have hd := (hasDerivAt_doublePhaseEnergy hOmega hq1 hqp hμ_meas hμ u φ (hf u) (hf φ)).deriv
    rw [hd, hsol φ, sub_self]

/-- Any global minimizer of `\mathcal{J}` on `\mathcal{W}_0^{1,p}(\Omega)` is a weak solution of
the pseudo-double phase problem `\eqref{bbg}` (`main.tex` lines 161--189, 246--248). -/
theorem isWeakPseudoDoublePhaseSol_of_isMinOn
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    {u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)}
    (hmin : IsMinOn (doublePhaseEnergy p q μ f) Set.univ u)
    (hf : ∀ φ : TauCeti.W1p0 volume Omega (ENNReal.ofReal p), Integrable
      (fun x ↦ f x * TauCeti.W1p.value (φ : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega)) :
    IsWeakPseudoDoublePhaseSol p q μ f u := by
  rw [← gateauxDeriv_doublePhaseEnergy_eq_zero_iff hOmega hq1 hqp hμ_meas hμ u hf]
  intro φ
  have hmin0 : IsLocalMin (fun t : ℝ ↦ doublePhaseEnergy p q μ f (u + t • φ)) 0 :=
    (Filter.Eventually.of_forall fun t ↦ by
      simpa using hmin (Set.mem_univ (u + t • φ)))
  exact hmin0.deriv_eq_zero

end GateauxEulerLagrange

end Papers.arxiv_2312_09142
