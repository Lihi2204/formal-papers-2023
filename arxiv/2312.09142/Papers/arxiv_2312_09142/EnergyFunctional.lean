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
public import Papers.arxiv_2312_09142.Hyperconvexity
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic
import TauCeti.Analysis.Sobolev.Embedding
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Double-Phase Energy Functional and Sobolev Well-Definedness

This module formalizes the function-space setup, energy functional `\mathcal{J}`, and exponent
conditions from `arXiv:2312.09142` (Section 1, lines 95--170, and Section 2, lines 193--200):

1. **Canonical Sobolev and Lebesgue carriers**: on an open bounded domain
   `\Omega \subseteq \mathbb{R}^n` (`Opens (EuclideanSpace ℝ (Fin n))`), we use `TauCeti.W1p0`
   for `\mathcal{W}_0^{1,p}(\Omega)` and `MeasureTheory.Lp` for `L^q(\Omega)`, defining the
   weak partial derivatives `weakPartialDeriv` and the homogeneous gradient norm
   `sobolevW1p0GradNorm` (`[\sum_{i=1}^n \int_\Omega |\partial_{x_i} u|^p \, dx]^{1/p}`),
   whose definiteness on bounded domains follows from Poincaré's inequality.
2. **Well-definedness of the energy functional `\mathcal{J}`**: replacing `p < q` and
   `1/q = 1/p - 1/n` with `q < p` and `1/p = 1/q - 1/n` (in the regime `1 < q < n`,
   `2n/(n+2) \le q`) yields `L^p(\Omega) \hookrightarrow L^q(\Omega)` on bounded `\Omega` and
   `f \cdot u \in L^1(\Omega)` via Hölder's inequality together with the Sobolev/Morrey
   embeddings on `\mathcal{W}_0^{1,p}(\Omega)`, guaranteeing Bochner integrability of all three
   terms of `\mathcal{J}(u)` for every `u \in \mathcal{W}_0^{1,p}(\Omega)`.
3. **Failure of `L^q` integrability when `p < q`**: explicit singular power functions on `(0, 1)`
   show that `L^p(0, 1) \not\subseteq L^q(0, 1)` when `p < q`
   (`exists_memLp_not_memLp_unitInterval_of_lt`), demonstrating why the order `q < p` is essential.

## Main declarations

- `Papers.arxiv_2312_09142.weakPartialDeriv`,
  `Papers.arxiv_2312_09142.memLp_weakPartialDeriv`,
  `Papers.arxiv_2312_09142.integrable_abs_weakPartialDeriv_rpow`
- `Papers.arxiv_2312_09142.sobolevW1p0GradNorm`,
  `Papers.arxiv_2312_09142.sobolevW1p0GradNorm_nonneg`,
  `Papers.arxiv_2312_09142.sobolevW1p0GradNorm_eq_zero_iff`
- `Papers.arxiv_2312_09142.doublePhaseEnergy`, `Papers.arxiv_2312_09142.doublePhaseEnergy_def`
- `Papers.arxiv_2312_09142.integrable_weighted_weakPartialDeriv_rpow_of_le`,
  `Papers.arxiv_2312_09142.integrable_source_mul_value_of_inv_add_le_one`,
  `Papers.arxiv_2312_09142.doublePhaseEnergy_well_defined_of_inv_add_le_one`,
  `Papers.arxiv_2312_09142.doublePhaseEnergy_well_defined_of_sobolevExponent`
- `Papers.arxiv_2312_09142.exists_memLp_not_memLp_unitInterval_of_lt`

## Source correspondence

- `main.tex`:
  - Lines 95--148: `weakPartialDeriv`, `sobolevW1p0GradNorm`, `sobolevW1p0GradNorm_eq_zero_iff`.
  - Lines 165--170: `doublePhaseEnergy`.
  - Lines 193--200: `integrable_weighted_weakPartialDeriv_rpow_of_le`,
    `doublePhaseEnergy_well_defined_of_inv_add_le_one`,
    `doublePhaseEnergy_well_defined_of_sobolevExponent`,
    `exists_memLp_not_memLp_unitInterval_of_lt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_09142

open Bornology MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal

/-! ### Weak Partial Derivatives and Homogeneous `\mathcal{W}_0^{1,p}(\Omega)` Norm -/

section SobolevNorm

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- The `i`-th weak partial derivative `\partial u / \partial x_i` of
`u \in \mathcal{W}_0^{1,p}(\Omega)`, extracted as the `i`-th coordinate of the weak gradient. -/
def weakPartialDeriv {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume Omega p) (i : Fin n) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) x i

theorem weakPartialDeriv_def {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume Omega p) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    weakPartialDeriv u i x = TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) x i := by
  unfold weakPartialDeriv
  rfl

/-- Every weak partial derivative of `u \in \mathcal{W}_0^{1,p}(\Omega)` belongs to
`L^p(\Omega)`. -/
theorem memLp_weakPartialDeriv {p : ENNReal} [Fact (1 ≤ p)]
    (u : TauCeti.W1p0 volume Omega p) (i : Fin n) :
    MemLp (weakPartialDeriv u i) p (volume.restrict Omega) := by
  have hgrad := Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
  have hmeas : AEStronglyMeasurable (weakPartialDeriv u i) (volume.restrict Omega) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp_aestronglyMeasurable
      hgrad.aestronglyMeasurable
  refine hgrad.norm.mono' hmeas (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, weakPartialDeriv_def]
  exact PiLp.norm_apply_le (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) x) i

/-- For finite `p \ge 1`, `|\partial_{x_i} u|^p` is Bochner integrable on `\Omega`. -/
theorem integrable_abs_weakPartialDeriv_rpow {p : ℝ} (hp : 1 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable (fun x ↦ |weakPartialDeriv u i x| ^ p) (volume.restrict Omega) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have h := (memLp_weakPartialDeriv u i).integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using h

/-- Linearity of weak partial derivatives under convex combinations in
`\mathcal{W}_0^{1,p}(\Omega)`. -/
theorem weakPartialDeriv_comb_ae {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p0 volume Omega p) (θ : ℝ) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict Omega,
      weakPartialDeriv (θ • u + (1 - θ) • v) i x =
        θ * weakPartialDeriv u i x + (1 - θ) * weakPartialDeriv v i x := by
  have hgrad_comb : TauCeti.W1p.gradient
      (((θ • u + (1 - θ) • v : TauCeti.W1p0 volume Omega p) :
        TauCeti.W1p volume Omega p)) =
      θ • TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) +
        (1 - θ) • TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p) := by
    simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul]
  have hcoe_add := Lp.coeFn_add
    (θ • TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
    ((1 - θ) • TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p))
  have hcoe_s1 := Lp.coeFn_smul θ (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
  have hcoe_s2 := Lp.coeFn_smul (1 - θ) (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p))
  filter_upwards [hcoe_add, hcoe_s1, hcoe_s2] with x hx1 hx2 hx3
  rw [weakPartialDeriv_def, hgrad_comb, hx1]
  simp only [Pi.add_apply, hx2, hx3, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    weakPartialDeriv_def]

/-- Difference of weak partial derivatives `weakPartialDeriv (u - v) i` agrees almost everywhere
with `weakPartialDeriv u i - weakPartialDeriv v i`. -/
theorem weakPartialDeriv_sub_ae {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p0 volume Omega p) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict Omega,
      weakPartialDeriv (u - v) i x = weakPartialDeriv u i x - weakPartialDeriv v i x := by
  have hgrad_sub : TauCeti.W1p.gradient
      (((u - v : TauCeti.W1p0 volume Omega p) : TauCeti.W1p volume Omega p)) =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) -
        TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p) := by
    simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_sub, map_sub]
  have hcoe_sub := Lp.coeFn_sub
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
    (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p))
  filter_upwards [hcoe_sub] with x hx
  rw [weakPartialDeriv_def, hgrad_sub, hx]
  simp only [Pi.sub_apply, PiLp.sub_apply, weakPartialDeriv_def]

/-- Addition of weak partial derivatives `weakPartialDeriv (u + t • v) i` agrees almost everywhere
with `weakPartialDeriv u i + t * weakPartialDeriv v i`. -/
theorem weakPartialDeriv_add_smul_ae {p : ENNReal} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p0 volume Omega p) (t : ℝ) (i : Fin n) :
    ∀ᵐ x ∂volume.restrict Omega,
      weakPartialDeriv (u + t • v) i x = weakPartialDeriv u i x + t * weakPartialDeriv v i x := by
  have hgrad : TauCeti.W1p.gradient
      (((u + t • v : TauCeti.W1p0 volume Omega p) : TauCeti.W1p volume Omega p)) =
      TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p) +
        t • TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p) := by
    simp only [← TauCeti.W1p.gradientL_apply, Submodule.coe_add, Submodule.coe_smul, map_add,
      map_smul]
  have hcoe_add := Lp.coeFn_add
    (TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega p))
    (t • TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p))
  have hcoe_s := Lp.coeFn_smul t (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega p))
  filter_upwards [hcoe_add, hcoe_s] with x hx1 hx2
  rw [weakPartialDeriv_def, hgrad, hx1]
  simp only [Pi.add_apply, hx2, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    weakPartialDeriv_def]

/-- The homogeneous gradient norm on `\mathcal{W}_0^{1,p}(\Omega)` (`main.tex` lines 144--147):
`\|u\|_{\mathcal{W}_0^{1,p}(\Omega)} = [\sum_{i=1}^n \int_\Omega |\partial_{x_i} u(x)|^p dx]^{1/p}`.
-/
def sobolevW1p0GradNorm (Omega : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) : ℝ :=
  (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) ^ (1 / p)

theorem sobolevW1p0GradNorm_def (Omega : Opens (EuclideanSpace ℝ (Fin n))) (p : ℝ)
    [Fact (1 ≤ ENNReal.ofReal p)] (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    sobolevW1p0GradNorm Omega p u =
      (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) ^ (1 / p) := by
  unfold sobolevW1p0GradNorm
  rfl

/-- The homogeneous `\mathcal{W}_0^{1,p}(\Omega)` gradient norm is always nonnegative. -/
theorem sobolevW1p0GradNorm_nonneg (p : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    0 ≤ sobolevW1p0GradNorm Omega p u := by
  refine Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) _
  exact integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p

/-- Raising `sobolevW1p0GradNorm Omega p u` to the power `p > 0` recovers the sum of coordinate
`L^p` gradient integrals. -/
theorem sobolevW1p0GradNorm_rpow {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    sobolevW1p0GradNorm Omega p u ^ p =
      ∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p := by
  have hnonneg : 0 ≤ ∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p :=
    Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [sobolevW1p0GradNorm_def, ← Real.rpow_mul hnonneg, one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The homogeneous gradient norm of `0` vanishes for `p > 0`. -/
@[simp]
theorem sobolevW1p0GradNorm_zero {p : ℝ} (hp : 0 < p) [Fact (1 ≤ ENNReal.ofReal p)] :
    sobolevW1p0GradNorm Omega p 0 = 0 := by
  have hgrad0 : TauCeti.W1p.gradient
      (((0 : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
        TauCeti.W1p volume Omega (ENNReal.ofReal p))) = 0 := by
    simp only [← TauCeti.W1p.gradientL_apply, ZeroMemClass.coe_zero, map_zero]
  have h0_ae : (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) =ᵐ[volume.restrict Omega] 0 :=
    Lp.coeFn_zero _ _ _
  have hzero : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict Omega, weakPartialDeriv (0 :
      TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) i x = 0 := fun i ↦ by
    filter_upwards [h0_ae] with x hx
    rw [weakPartialDeriv_def, hgrad0, hx]
    rfl
  have hsum : (∑ i : Fin n, ∫ x in Omega,
      |weakPartialDeriv (0 : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) i x| ^ p) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hzero i] with x hx
    simp [hx, hp.ne']
  rw [sobolevW1p0GradNorm_def, hsum, Real.zero_rpow (by positivity)]

/-- Definiteness of `sobolevW1p0GradNorm` on bounded open sets `\Omega \subseteq \mathbb{R}^n`
(`n \ge 1`, `p \ge 1`): `\|u\|_{\mathcal{W}_0^{1,p}(\Omega)} = 0` if and only if `u = 0`. -/
theorem sobolevW1p0GradNorm_eq_zero_iff (hn : 1 ≤ n)
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p : ℝ} (hp : 1 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    sobolevW1p0GradNorm Omega p u = 0 ↔ u = 0 := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun hnorm ↦ ?_, fun hu ↦ hu ▸ sobolevW1p0GradNorm_zero hp0⟩
  have hsum0 : (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) = 0 := by
    by_contra hne
    have hpos : 0 < ∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun x ↦
        Real.rpow_nonneg (abs_nonneg _) p) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos (1 / p)).ne' hnorm
  have hint0 : ∀ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p = 0 := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ integral_nonneg fun x ↦
      Real.rpow_nonneg (abs_nonneg _) p] at hsum0
    exact fun i ↦ hsum0 i (Finset.mem_univ i)
  have hae0 : ∀ i : Fin n, ∀ᵐ x ∂volume.restrict Omega, weakPartialDeriv u i x = 0 := fun i ↦ by
    have hnonneg : 0 ≤ᶠ[ae (volume.restrict Omega)] fun x ↦ |weakPartialDeriv u i x| ^ p :=
      ae_of_all _ fun x ↦ Real.rpow_nonneg (abs_nonneg _) p
    have hae_rpow := (integral_eq_zero_iff_of_nonneg_ae hnonneg
      (integrable_abs_weakPartialDeriv_rpow hp u i)).mp (hint0 i)
    filter_upwards [hae_rpow] with x hx
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hp0.ne').mp hx)
  have h0_ae : (0 : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n))))) =ᵐ[volume.restrict Omega] 0 :=
    Lp.coeFn_zero _ _ _
  have hgrad0 : TauCeti.W1p.gradient (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) = 0 := by
    apply Lp.ext
    have hall : ∀ᵐ x ∂volume.restrict Omega, ∀ i : Fin n, weakPartialDeriv u i x = 0 :=
      ae_all_iff.mpr hae0
    filter_upwards [hall, h0_ae] with x hx h0
    rw [h0]
    ext i
    exact hx i
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
  have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (p := ENNReal.ofReal p) (c := 0) (R := R) hR
    ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
  rw [hgrad0, norm_zero, mul_zero] at hpoinc
  have hval0 : TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) = 0 :=
    norm_le_zero_iff.mp hpoinc
  have hval0_0 : TauCeti.W1p.value ((0 : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
      TauCeti.W1p volume Omega (ENNReal.ofReal p)) = 0 := by
    simp only [← TauCeti.W1p.valueL_apply, ZeroMemClass.coe_zero, map_zero]
  have hgrad0_0 : TauCeti.W1p.gradient ((0 : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
      TauCeti.W1p volume Omega (ENNReal.ofReal p)) = 0 := by
    simp only [← TauCeti.W1p.gradientL_apply, ZeroMemClass.coe_zero, map_zero]
  exact Subtype.ext (TauCeti.W1p.ext (hval0.trans hval0_0.symm) (hgrad0.trans hgrad0_0.symm))

end SobolevNorm

/-! ### Double-Phase Energy Functional `\mathcal{J}` and Well-Definedness (`q < p`) -/

section EnergyWellDefinedness

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin n))}

/-- The double-phase energy functional `\mathcal{J} : \mathcal{W}_0^{1,p}(\Omega) \to \mathbb{R}`
(`main.tex` lines 165--169):
`\mathcal{J}(u) = \frac{1}{p}\sum_{i=1}^n \int_\Omega |\partial_{x_i} u|^p \, dx +`
`\frac{1}{q}\sum_{i=1}^n \int_\Omega \mu(x) |\partial_{x_i} u|^q \, dx -`
`\int_\Omega f(x) u(x) \, dx`. -/
def doublePhaseEnergy (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) : ℝ :=
  (1 / p) * (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) +
    (1 / q) * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) -
    ∫ x in Omega, f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x

theorem doublePhaseEnergy_def (p q : ℝ) [Fact (1 ≤ ENNReal.ofReal p)]
    (μ f : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    doublePhaseEnergy p q μ f u =
      (1 / p) * (∑ i : Fin n, ∫ x in Omega, |weakPartialDeriv u i x| ^ p) +
        (1 / q) * (∑ i : Fin n, ∫ x in Omega, μ x * |weakPartialDeriv u i x| ^ q) -
        ∫ x in Omega, f x *
          TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x := by
  unfold doublePhaseEnergy
  rfl

/-- A bounded subset of `\mathbb{R}^n` has finite Lebesgue measure. -/
theorem isFiniteMeasure_restrict_of_isBounded
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  exact (measure_mono hR).trans_lt measure_ball_lt_top

/-- When `\Omega` is bounded, `1 \le q \le p`, and `0 \le \mu(x) \le \mu_1` is measurable on
`\Omega`, the weighted `q`-gradient energy `\mu(x) |\partial_{x_i} u(x)|^q` is Bochner
integrable on `\Omega` for every `u \in \mathcal{W}_0^{1,p}(\Omega)`. -/
theorem integrable_weighted_weakPartialDeriv_rpow_of_le
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) (i : Fin n) :
    Integrable (fun x ↦ μ x * |weakPartialDeriv u i x| ^ q) (volume.restrict Omega) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  have hmem_q : MemLp (weakPartialDeriv u i) (ENNReal.ofReal q) (volume.restrict Omega) :=
    (memLp_weakPartialDeriv u i).mono_exponent (ENNReal.ofReal_le_ofReal hqp)
  have hq0 : ENNReal.ofReal q ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hint_q : Integrable (fun x ↦ |weakPartialDeriv u i x| ^ q) (volume.restrict Omega) := by
    have h := hmem_q.integrable_norm_rpow hq0 ENNReal.ofReal_ne_top
    simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ q)] using h
  refine (hint_q.const_mul μ₁).mono'
    (hμ_meas.mul hint_q.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' Omega.isOpen.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  have hμx := ((doublePhaseWeightBound_iff _ _ _).mp hμ).2 x hx
  have hrpow_nn : 0 ≤ |weakPartialDeriv u i x| ^ q := Real.rpow_nonneg (abs_nonneg _) q
  rw [Real.norm_of_nonneg (mul_nonneg hμx.1 hrpow_nn)]
  exact mul_le_mul_of_nonneg_right hμx.2 hrpow_nn

/-- When `\Omega` is bounded, `f \in L^q(\Omega)`, and `1/p + 1/q \le 1`, the source pairing
`f(x) u(x)` is Bochner integrable on `\Omega` for every `u \in \mathcal{W}_0^{1,p}(\Omega)`. -/
theorem integrable_source_mul_value_of_inv_add_le_one
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hinv : 1 / p + 1 / q ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Omega))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hu_mem : MemLp
      (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal p) (volume.restrict Omega) :=
    Lp.memLp _
  let r : ℝ≥0∞ := ((ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal p)⁻¹)⁻¹
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal p) r :=
    ENNReal.HolderTriple.of _ _
  have hprod : MemLp
      (f * (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin n) → ℝ))
      r (volume.restrict Omega) :=
    hf.mul hu_mem
  have hr1 : 1 ≤ r := by
    dsimp [r]
    rw [ENNReal.one_le_inv, ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_inv_of_pos hp0,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_one]
    simpa [one_div, add_comm] using hinv
  exact memLp_one_iff_integrable.mp (hprod.mono_exponent hr1)

/-- Source-value integrability on bounded open sets `\Omega \subseteq \mathbb{R}^n` under the
corrected exponent relation `1/p = 1/q - 1/n` (`main.tex` lines 198--200) across the entire dual
Sobolev range `2n/(n+2) \le q < n` (`q > 1`): when `p < n`, `u \in \mathcal{W}_0^{1,p}(\Omega)`
embeds into `L^{q'}(\Omega)` (`1/q + 1/q' = 1`) via Gagliardo--Nirenberg--Sobolev since
`1/p - 1/n = 1/q - 2/n \le 1 - 1/q = 1/q'`, and when `p \ge n`, an intermediate exponent
`r \in (1, n)` with `1 \le r \le p` embeds `W^{1,p}(\Omega) \subseteq W^{1,r}(\Omega)` into
`L^{q'}(\Omega)` on bounded `\Omega`. -/
theorem integrable_source_mul_value_of_sobolevExponent
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q : ℝ} (hq1 : 1 < q) (hq_dual : 2 * (n : ℝ) / ((n : ℝ) + 2) ≤ q) (hqn : q < n)
    (hexp : 1 / p = 1 / q - 1 / (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Omega))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    Integrable
      (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
      (volume.restrict Omega) := by
  have : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin n)))) :=
    isFiniteMeasure_restrict_of_isBounded hOmega
  have hq_pos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < n := hq_pos.trans hqn
  have hn_ge_two : 2 ≤ n := by
    have : 1 < (n : ℝ) := hq1.trans hqn
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this : 1 < n)
  have hn_ge_two_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_ge_two
  have hinv_p_pos : 0 < 1 / p := by
    rw [hexp, sub_pos]
    exact one_div_lt_one_div_of_lt hq_pos hqn
  have hp_pos : 0 < p := one_div_pos.mp hinv_p_pos
  have hqp : q < p := by
    have hlt : 1 / p < 1 / q := by rw [hexp]; linarith [one_div_pos.mpr hn_pos]
    exact (one_div_lt_one_div hp_pos hq_pos).mp hlt
  have hp1 : 1 < p := hq1.trans hqp
  let qconj : ℝ := q / (q - 1)
  have hqconj_pos : 0 < qconj := div_pos hq_pos (by linarith)
  have hqconj_inv : 1 / q + 1 / qconj = 1 := by
    dsimp [qconj]
    have hq1_ne : q - 1 ≠ 0 := (sub_pos.mpr hq1).ne'
    calc 1 / q + 1 / (q / (q - 1)) = 1 / q + (q - 1) / q := by rw [one_div_div]
      _ = (1 + (q - 1)) / q := (add_div 1 (q - 1) q).symm
      _ = q / q := by ring_nf
      _ = 1 := div_self hq_pos.ne'
  have hdual_ineq : 2 / q ≤ 1 + 2 / (n : ℝ) := by
    have hq_bound := (div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) + 2)).mp hq_dual
    have h1 : 2 / q ≤ ((n : ℝ) + 2) / n := by
      rw [div_le_div_iff₀ hq_pos hn_pos]
      linarith
    have h2 : ((n : ℝ) + 2) / n = 1 + 2 / (n : ℝ) := by
      rw [add_div, div_self hn_pos.ne']
    rwa [h2] at h1
  let qnn : ℝ≥0 := ⟨qconj, hqconj_pos.le⟩
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) = n := by simp
  have hu_qconj : MemLp
      (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (ENNReal.ofReal qconj) (volume.restrict Omega) := by
    have h_ofReal_qnn : ENNReal.ofReal qconj = (qnn : ℝ≥0∞) :=
      ENNReal.ofReal_eq_coe_nnreal hqconj_pos.le
    rw [h_ofReal_qnn]
    rcases lt_or_ge p (n : ℝ) with hpn | hnp
    · have hp_lt_fin :
          ENNReal.ofReal p < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) := by
        rw [finrank_euclideanSpace, Fintype.card_fin, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr hpn
      have hpq_le : ((ENNReal.ofReal p).toReal)⁻¹ -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ ≤ (qnn : ℝ)⁻¹ := by
        rw [ENNReal.toReal_ofReal hp_pos.le, hfin]
        change p⁻¹ - (n : ℝ)⁻¹ ≤ qconj⁻¹
        have h1 : p⁻¹ - (n : ℝ)⁻¹ = 1 / q - 2 / (n : ℝ) := by
          have : p⁻¹ = 1 / q - 1 / (n : ℝ) := by simpa [one_div] using hexp
          rw [this]
          ring
        have h2 : qconj⁻¹ = 1 - 1 / q := by
          linarith [show 1 / qconj = qconj⁻¹ from one_div qconj]
        rw [h1, h2]
        have h2q : 2 / q = 1 / q + 1 / q := by ring
        linarith
      have hest := TauCeti.W1p.eLpNorm_value_le_mul_enorm_gradient_of_isBounded
        (q := qnn) hp_lt_fin hpq_le hOmega ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
      exact hest.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
    · let r : ℝ := (n : ℝ) * qconj / ((n : ℝ) + qconj)
      have hr_pos : 0 < r := div_pos (mul_pos hn_pos hqconj_pos) (by linarith)
      have hr_inv : r⁻¹ = (n : ℝ)⁻¹ + qconj⁻¹ := by
        dsimp [r]
        rw [inv_div, add_div, div_mul_cancel_left₀ hn_pos.ne',
          div_mul_cancel_right₀ hqconj_pos.ne', add_comm]
      have hr_ge_one : 1 ≤ r := by
        have hinv_le_one : r⁻¹ ≤ 1 := by
          rw [hr_inv]
          have hqconj_inv_eq : qconj⁻¹ = 1 - 1 / q := by
            linarith [show 1 / qconj = qconj⁻¹ from one_div qconj]
          have hqn_inv : (n : ℝ)⁻¹ ≤ 1 / q := by
            simpa [one_div] using (one_div_lt_one_div_of_lt hq_pos hqn).le
          linarith
        exact (inv_le_one₀ hr_pos).mp hinv_le_one
      have hr_lt_n : r < n := by
        have hn_inv_lt : (n : ℝ)⁻¹ < r⁻¹ := by
          rw [hr_inv]
          linarith [inv_pos.mpr hqconj_pos]
        exact (inv_lt_inv₀ hn_pos hr_pos).mp hn_inv_lt
      have hr_le_p : r ≤ p := hr_lt_n.le.trans hnp
      have hr_fact : Fact (1 ≤ ENNReal.ofReal r) := ⟨ENNReal.one_le_ofReal.mpr hr_ge_one⟩
      have hr_lt_fin :
          ENNReal.ofReal r < (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0∞) := by
        rw [finrank_euclideanSpace, Fintype.card_fin, ← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff hn_pos).mpr hr_lt_n
      have hrq_le : ((ENNReal.ofReal r).toReal)⁻¹ -
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ)⁻¹ ≤ (qnn : ℝ)⁻¹ := by
        rw [ENNReal.toReal_ofReal hr_pos.le, hfin]
        change r⁻¹ - (n : ℝ)⁻¹ ≤ qconj⁻¹
        linarith
      have hsub_r : ∀ phi : 𝓓(Omega, ℝ),
          eLpNorm (phi : EuclideanSpace ℝ (Fin n) → ℝ) (qnn : ℝ≥0∞) volume ≤
            eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
              (ENNReal.ofReal r).toNNReal qnn *
            eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ)) (ENNReal.ofReal r) volume := by
        intro phi
        have hr1 : (1 : ℝ≥0) ≤ (ENNReal.ofReal r).toNNReal := by
          rw [← ENNReal.coe_le_coe, ENNReal.coe_one, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
          exact hr_fact.out
        have h2r : (ENNReal.ofReal r).toNNReal <
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ≥0) := by
          rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top,
            ENNReal.coe_natCast]
          exact hr_lt_fin
        have hphi := eLpNorm_le_eLpNorm_fderiv_of_le (F := ℝ) (q := qnn) volume
          (phi.contDiff.of_le (by simp)) ((subset_tsupport _).trans phi.tsupport_subset)
          hr1 h2r (by rwa [NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal]) hOmega
        rwa [ENNReal.coe_toNNReal ENNReal.ofReal_ne_top] at hphi
      let mOmega : ℝ≥0∞ := volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
      have hmOmega_lt : mOmega < ∞ := by
        dsimp [mOmega]
        obtain ⟨R, hR⟩ := hOmega.subset_ball (0 : EuclideanSpace ℝ (Fin n))
        exact (measure_mono hR).trans_lt measure_ball_lt_top
      let Cfactor : ℝ≥0 :=
        (mOmega ^ (1 / r - 1 / p)).toNNReal
      have h_of_test : ∀ phi : 𝓓(Omega, ℝ),
          eLpNorm (phi : EuclideanSpace ℝ (Fin n) → ℝ) (qnn : ℝ≥0∞) volume ≤
            (eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
              (ENNReal.ofReal r).toNNReal qnn * Cfactor) *
            eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ)) (ENNReal.ofReal p) volume := by
        intro phi
        have hsupp : Function.support (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆
            (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
          (subset_tsupport _).trans ((tsupport_fderiv_subset ℝ).trans phi.tsupport_subset)
        have hmeas_fderiv : AEStronglyMeasurable
            (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ)) volume :=
          (phi.contDiff.continuous_fderiv (by simp)).aestronglyMeasurable
        have hind : (Omega : Set (EuclideanSpace ℝ (Fin n))).indicator
            (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ)) =
            fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ) :=
          Set.indicator_eq_self.mpr hsupp
        have hrestr_r : eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            (ENNReal.ofReal r) volume =
            eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            (ENNReal.ofReal r) (volume.restrict Omega) := by
          conv_lhs => rw [← hind]
          exact eLpNorm_indicator_eq_eLpNorm_restrict
            (f := fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            Omega.isOpen.measurableSet.nullMeasurableSet
        have hrestr_p : eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            (ENNReal.ofReal p) volume =
            eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            (ENNReal.ofReal p) (volume.restrict Omega) := by
          conv_lhs => rw [← hind]
          exact eLpNorm_indicator_eq_eLpNorm_restrict
            (f := fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
            Omega.isOpen.measurableSet.nullMeasurableSet
        have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (ENNReal.ofReal_le_ofReal hr_le_p)
          (hmeas_fderiv.restrict (s := (Omega : Set (EuclideanSpace ℝ (Fin n)))))
        rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hr_pos.le,
          ENNReal.toReal_ofReal hp_pos.le] at hcomp
        have hexp_nn : 0 ≤ 1 / r - 1 / p :=
          sub_nonneg.mpr (one_div_le_one_div_of_le hr_pos hr_le_p)
        have hpow_lt : mOmega ^ (1 / r - 1 / p) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg hexp_nn hmOmega_lt.ne
        have hcoe_cf : (Cfactor : ℝ≥0∞) = mOmega ^ (1 / r - 1 / p) :=
          ENNReal.coe_toNNReal hpow_lt
        calc eLpNorm (phi : EuclideanSpace ℝ (Fin n) → ℝ) (qnn : ℝ≥0∞) volume
            ≤ eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
                (ENNReal.ofReal r).toNNReal qnn *
              eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
                (ENNReal.ofReal r) volume := hsub_r phi
          _ = eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
                (ENNReal.ofReal r).toNNReal qnn *
              eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
                (ENNReal.ofReal r) (volume.restrict Omega) := by rw [hrestr_r]
          _ ≤ eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
                (ENNReal.ofReal r).toNNReal qnn *
              (eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
                (ENNReal.ofReal p) (volume.restrict Omega) * mOmega ^ (1 / r - 1 / p)) := by
              gcongr
          _ = (eLpNormLESNormFDerivOfLeConst ℝ volume (Omega : Set (EuclideanSpace ℝ (Fin n)))
                (ENNReal.ofReal r).toNNReal qnn * Cfactor) *
              eLpNorm (fderiv ℝ (phi : EuclideanSpace ℝ (Fin n) → ℝ))
                (ENNReal.ofReal p) volume := by
              rw [← hrestr_p, ← hcoe_cf]
              ring
      have hest := TauCeti.W1p.eLpNorm_value_le_of_forall_testFunction h_of_test
        ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 u.2)
      exact hest.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)
  let r_prod : ℝ≥0∞ := ((ENNReal.ofReal q)⁻¹ + (ENNReal.ofReal qconj)⁻¹)⁻¹
  have : ENNReal.HolderTriple (ENNReal.ofReal q) (ENNReal.ofReal qconj) r_prod :=
    ENNReal.HolderTriple.of _ _
  have hprod : MemLp
      (f * (TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) :
        EuclideanSpace ℝ (Fin n) → ℝ))
      r_prod (volume.restrict Omega) :=
    hf.mul hu_qconj
  have hr1 : 1 ≤ r_prod := by
    dsimp [r_prod]
    rw [ENNReal.one_le_inv, ← ENNReal.ofReal_inv_of_pos hq_pos,
      ← ENNReal.ofReal_inv_of_pos hqconj_pos,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_one]
    linarith [show q⁻¹ + qconj⁻¹ = 1 / q + 1 / qconj by simp [one_div]]
  exact memLp_one_iff_integrable.mp (hprod.mono_exponent hr1)

/-- Full well-definedness theorem for the energy functional `\mathcal{J}` under the corrected
exponent relation `1/p = 1/q - 1/n` (`main.tex` lines 198--200) across the dual Sobolev regime
`1 < q < n`, `2n/(n+2) \le q`: then `q < p` and every integral term in `\mathcal{J}(u)` is
Bochner integrable on `\Omega` for all `u \in \mathcal{W}_0^{1,p}(\Omega)`. -/
theorem doublePhaseEnergy_well_defined_of_sobolevExponent
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 < q) (hq_lower : 2 * (n : ℝ) / ((n : ℝ) + 2) ≤ q) (hqn : q < n)
    (hexp : 1 / p = 1 / q - 1 / (n : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Omega))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    (∀ i : Fin n, Integrable (fun x ↦ |weakPartialDeriv u i x| ^ p) (volume.restrict Omega)) ∧
      (∀ i : Fin n, Integrable (fun x ↦ μ x * |weakPartialDeriv u i x| ^ q)
        (volume.restrict Omega)) ∧
      Integrable
        (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
        (volume.restrict Omega) := by
  have hq_pos : 0 < q := by linarith
  have hn_pos : (0 : ℝ) < n := hq_pos.trans hqn
  have hinv_p_pos : 0 < 1 / p := by
    rw [hexp, sub_pos]
    exact one_div_lt_one_div_of_lt hq_pos hqn
  have hp_pos : 0 < p := one_div_pos.mp hinv_p_pos
  have hqp : q < p := by
    have hlt : 1 / p < 1 / q := by rw [hexp]; linarith [one_div_pos.mpr hn_pos]
    exact (one_div_lt_one_div hp_pos hq_pos).mp hlt
  refine ⟨fun i ↦ integrable_abs_weakPartialDeriv_rpow (by linarith) u i,
    fun i ↦ integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1.le hqp.le hμ_meas hμ u i,
    integrable_source_mul_value_of_sobolevExponent hOmega hq1 hq_lower hqn hexp hf u⟩

/-- General well-definedness criterion for `\mathcal{J}` when `1 \le q \le p` and
`1/p + 1/q \le 1` (without dimensional restriction). -/
theorem doublePhaseEnergy_well_defined_of_inv_add_le_one
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {p q μ₁ : ℝ} (hq1 : 1 ≤ q) (hqp : q ≤ p) (hinv : 1 / p + 1 / q ≤ 1)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {μ f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hμ_meas : AEStronglyMeasurable μ (volume.restrict Omega))
    (hμ : DoublePhaseWeightBound (Omega : Set (EuclideanSpace ℝ (Fin n))) μ μ₁)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Omega))
    (u : TauCeti.W1p0 volume Omega (ENNReal.ofReal p)) :
    (∀ i : Fin n, Integrable (fun x ↦ |weakPartialDeriv u i x| ^ p) (volume.restrict Omega)) ∧
      (∀ i : Fin n, Integrable (fun x ↦ μ x * |weakPartialDeriv u i x| ^ q)
        (volume.restrict Omega)) ∧
      Integrable
        (fun x ↦ f x * TauCeti.W1p.value (u : TauCeti.W1p volume Omega (ENNReal.ofReal p)) x)
        (volume.restrict Omega) :=
  ⟨fun i ↦ integrable_abs_weakPartialDeriv_rpow (hq1.trans hqp) u i,
    fun i ↦ integrable_weighted_weakPartialDeriv_rpow_of_le hOmega hq1 hqp hμ_meas hμ u i,
    integrable_source_mul_value_of_inv_add_le_one hOmega (hq1.trans hqp) hq1 hinv hf u⟩

/-- Necessity of `q < p`: on the bounded open interval `(0, 1) \subset \mathbb{R}`, for any
`1 \le p < q`, the power function `x \mapsto x^{-\alpha}` with `\alpha = (1/p + 1/q)/2` belongs
to `L^p(0, 1)` but fails to belong to `L^q(0, 1)`. Thus `p < q` cannot guarantee
`L^q`-integrability of partial derivatives in `\mathcal{W}_0^{1,p}(\Omega)`. -/
theorem exists_memLp_not_memLp_unitInterval_of_lt {p q : ℝ} (hp : 1 ≤ p) (hpq : p < q) :
    ∃ g : ℝ → ℝ, MemLp g (ENNReal.ofReal p) (volume.restrict (Ioo (0 : ℝ) 1)) ∧
      ¬ MemLp g (ENNReal.ofReal q) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let α : ℝ := (1 / p + 1 / q) / 2
  have hαp : -1 < -α * p := by
    have h1 : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
    dsimp [α]
    have hlt_one : ((1 / p + 1 / q) / 2) * p < 1 := by
      have hsame : ((1 / p + 1 / p) / 2) * p = 1 := by
        rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero, one_div_mul_cancel hp0.ne']
      nlinarith
    linarith
  have hαq : -α * q ≤ -1 := by
    have h1 : 1 / q < 1 / p := one_div_lt_one_div_of_lt hp0 hpq
    dsimp [α]
    have hge_one : 1 ≤ ((1 / p + 1 / q) / 2) * q := by
      have hsame : ((1 / q + 1 / q) / 2) * q = 1 := by
        rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero, one_div_mul_cancel hq0.ne']
      nlinarith
    linarith
  refine ⟨fun x ↦ x ^ (-α), ?_, ?_⟩
  · have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-α)) (volume.restrict (Ioo 0 1)) :=
      (measurable_id.pow_const (-α)).aestronglyMeasurable.restrict
    have hint_p : IntegrableOn (fun x : ℝ ↦ x ^ (-α * p)) (Ioo 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' hαp
    have hint_norm : Integrable (fun x : ℝ ↦ ‖x ^ (-α)‖ ^ p) (volume.restrict (Ioo 0 1)) := by
      refine hint_p.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
    have hp_ne : ENNReal.ofReal p ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    rw [← integrable_norm_rpow_iff hmeas hp_ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp0.le]
    exact hint_norm
  · intro hmem_q
    have hq_ne : ENNReal.ofReal q ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]
      linarith
    have hint_norm_q : Integrable (fun x : ℝ ↦ ‖x ^ (-α)‖ ^ q) (volume.restrict (Ioo 0 1)) := by
      have h := hmem_q.integrable_norm_rpow hq_ne ENNReal.ofReal_ne_top
      simpa [ENNReal.toReal_ofReal hq0.le] using h
    have hint_q : IntegrableOn (fun x : ℝ ↦ x ^ (-α * q)) (Ioo 0 1) volume := by
      refine hint_norm_q.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le]
    have hinv_le : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioo 0 1) volume := by
      refine hint_q.mono' measurable_inv.aestronglyMeasurable.restrict ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine ae_of_all _ fun x hx ↦ ?_
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le), ← Real.rpow_neg_one x]
      exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le hαq
    have hinterval : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 := by
      rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    simp [intervalIntegrable_inv_iff] at hinterval

end EnergyWellDefinedness

end Papers.arxiv_2312_09142
