module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rodrigo López Pouso,
"Fourier series for nonperiodic functions",
arXiv:2307.12611 (v1), https://arxiv.org/abs/2307.12611.
Original paper copyright (c) 2023 Rodrigo López Pouso, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements, definitions, and proofs translated
and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.JordanTest.Interval
public import Papers.arxiv_2307_12611.Defs
public import Papers.arxiv_2307_12611.SeparationOfVariables

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Convergence Theorems, Jordan's Test, and Heat-Series Solutions for Antiperiodic Fourier Series

Formalizes the classical and antiperiodic Fourier convergence theorems, sufficient regularity
criteria, Jordan's convergence test (together with a boundary counterexample for the literal
`2L`-periodic statement), worked examples, and the separation-of-variables series solution for the
antiperiodic heat equation from Sections 1--3 of Rodrigo López Pouso, *Fourier series for
nonperiodic functions* (`arXiv:2307.12611v1`).

## Main declarations

* **Classical convergence and regularity criteria (Section 1)**:
  `FourierSeries.tendstoUniformlyOn_symmFourierPartialSum_of_periodic`,
  `FourierSeries.tendstoUniformlyOn_symmFourierPartialSum_pi_of_periodic`,
  `FourierSeries.symmFourierSeries_pi_eq_of_periodic`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_absolutelyContinuous`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_lipschitzOnWith`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_piecewise_contDiffOn`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_contDiffOn`,
  `FourierSeries.not_tendstoUniformlyOn_symmFourierPartialSum_pi_id`,
  `FourierSeries.tendsto_symmFourierPartialSum_pi_id_of_mem_Ioo`,
  `FourierSeries.tendsto_symmFourierPartialSum_pi_id_endpoints`.
* **Antiperiodic and nonperiodic uniform convergence (Section 2)**:
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_pi_of_antiperiodic`,
  `FourierSeries.antiperiodicSeries_pi_eq_of_antiperiodic`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum`,
  `FourierSeries.tendsto_antiperiodicPartialSum`,
  `FourierSeries.antiperiodicSeries_eq`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_pi`,
  `FourierSeries.antiperiodicSeries_pi_eq`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_pi_id`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_one_quadExample`,
  `FourierSeries.not_tendstoUniformlyOn_symmFourierPartialSum_one_quadExample`.
* **Jordan's convergence test and boundary counterexample (Section 2)**:
  `FourierSeries.tendsto_antiperiodicPartialSum_of_ae_antiperiodic`,
  `FourierSeries.tendsto_antiperiodicPartialSum_of_ae_periodic_of_mem_Ioo`,
  `FourierSeries.literal_jordan_periodic_extension_fails_at_endpoint`,
  `FourierSeries.exists_Icc_of_punctured_differentiableAt_real`.
* **Heat-equation superposition series and long-time asymptotics (Section 3)**:
  `FourierSeries.heatAntiperiodicSeriesSolution`,
  `FourierSeries.heatAntiperiodicSeriesSolution_zero_right`,
  `FourierSeries.heatAntiperiodicSeriesSolution_heat_eq`,
  `FourierSeries.heatAntiperiodicSeriesSolution_boundary_sum`,
  `FourierSeries.tendstoUniformlyOn_heatAntiperiodicSeriesSolution_atTop`,
  `FourierSeries.heatAntiperiodicSeriesSolution_parabolaInit`.

## Source correspondence

In `Fourier_antiperiodic-arxiv.tex` (`arXiv:2307.12611v1`):
* Theorem 1.1 (`\label{tu}`, lines 124--129), regularity conditions (i)--(iv) (lines 133--140),
  and example `f(x) = x` (lines 101--104):
  `FourierSeries.tendstoUniformlyOn_symmFourierPartialSum_pi_of_periodic`,
  `FourierSeries.symmFourierSeries_pi_eq_of_periodic`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_absolutelyContinuous`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_lipschitzOnWith`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_piecewise_contDiffOn`,
  `FourierSeries.continuousOn_and_boundedVariationOn_of_contDiffOn`,
  `FourierSeries.not_tendstoUniformlyOn_symmFourierPartialSum_pi_id`,
  `FourierSeries.tendsto_symmFourierPartialSum_pi_id_of_mem_Ioo`,
  `FourierSeries.tendsto_symmFourierPartialSum_pi_id_endpoints`.
* Theorem 2.1 (`\label{t1}`, lines 242--248), Theorem 2.3 (`\label{t1}`, lines 292--297),
  and worked examples `x` and `x^2 + 2x + 1` (lines 250--252, 299--303):
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_pi_of_antiperiodic`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum`,
  `FourierSeries.antiperiodicSeries_eq`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_pi_id`,
  `FourierSeries.tendstoUniformlyOn_antiperiodicPartialSum_one_quadExample`,
  `FourierSeries.not_tendstoUniformlyOn_symmFourierPartialSum_one_quadExample`.
* Jordan's convergence test (lines 320--343) and Remark 2.5 (lines 345--349):
  `FourierSeries.tendsto_antiperiodicPartialSum_of_ae_antiperiodic`,
  `FourierSeries.tendsto_antiperiodicPartialSum_of_ae_periodic_of_mem_Ioo`,
  `FourierSeries.literal_jordan_periodic_extension_fails_at_endpoint`,
  `FourierSeries.exists_Icc_of_punctured_differentiableAt_real`.
* Superposition series and example `f(x) = (x / \pi)^2` in Section 3 (lines 419--431):
  `FourierSeries.heatAntiperiodicSeriesSolution`,
  `FourierSeries.heatAntiperiodicSeriesSolution_zero_right`,
  `FourierSeries.heatAntiperiodicSeriesSolution_heat_eq`,
  `FourierSeries.heatAntiperiodicSeriesSolution_boundary_sum`,
  `FourierSeries.tendstoUniformlyOn_heatAntiperiodicSeriesSolution_atTop`,
  `FourierSeries.heatAntiperiodicSeriesSolution_parabolaInit`.

## Formalization Notes

* Section 2, Theorem (Jordan's convergence test, lines 320--343) states that for `f ∈ L^1(-L, L)`
  with `2L`-periodic extension `\bar f`, `AS f(x_0) = (\bar f(x_0^+) + \bar f(x_0^-)) / 2` holds at
  every `x_0 ∈ ℝ` where `\bar f` has local bounded variation, assuming without loss of generality
  that `f` is antiperiodic (`\gamma = 0`). Shifting `f` by `\gamma` instead produces a
  `2L`-antiperiodic extension `\widetilde F(x + 2L) = -\widetilde F(x)`; for `f(x) = x` on
  `[-\pi, \pi]` (`\gamma = 0`), the `2\pi`-periodic extension `\bar f` satisfies
  `(\bar f(\pi^+) + \bar f(\pi^-)) / 2 = 0` whereas `AS f(\pi) = \pi`
  (`FourierSeries.literal_jordan_periodic_extension_fails_at_endpoint`).
* Section 3, line 426 prints `\cos(nx + x/2)` instead of `\sin(nx + x/2)` in the integral formula
  for `B_n` (corrected in `FourierSeries.antiperiodicSinCoeff` and
  `FourierSeries.heatAntiperiodicSeriesSolution`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2307_12611.FourierSeries

/-! ### 1. Classical Dirichlet--Jordan Convergence and Regularity Criteria -/

/-- Definitional identification between `FourierSeries.symmFourierPartialSum` and
`AddCircle.symmetricFourierPartialSum`. -/
theorem symmFourierPartialSum_eq_addCircle (L : ℝ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    symmFourierPartialSum L f N x = AddCircle.symmetricFourierPartialSum L f N x := by
  simp only [symmFourierPartialSum_def, AddCircle.symmetricFourierPartialSum_def,
    symmFourierCosCoeff_def, symmFourierSinCoeff_def,
    AddCircle.symmetricFourierCosCoeff_def, AddCircle.symmetricFourierSinCoeff_def]

private lemma symmFourierPartialSum_fun_eq (L : ℝ) (f : ℝ → ℝ) :
    symmFourierPartialSum L f = AddCircle.symmetricFourierPartialSum L f :=
  funext fun N ↦ funext fun x ↦ symmFourierPartialSum_eq_addCircle L f N x

/-- **Classical Dirichlet--Jordan uniform convergence on `[-L, L]` (`0 < L`)**: if `f` is
continuous and of bounded variation on `[-L, L]` with `f (-L) = f L`, then
`symmFourierPartialSum L f N` converges uniformly to `f` on `[-L, L]`. -/
theorem tendstoUniformlyOn_symmFourierPartialSum_of_periodic {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf_per : f (-L) = f L) (hf_cont : ContinuousOn f (Icc (-L) L))
    (hf_bv : BoundedVariationOn f (Icc (-L) L)) :
    TendstoUniformlyOn (symmFourierPartialSum L f) f atTop (Icc (-L) L) := by
  rw [symmFourierPartialSum_fun_eq]
  exact AddCircle.tendstoUniformlyOn_symmetricFourierPartialSum_of_boundedVariationOn
    hL hf_per hf_cont hf_bv

/-- Pointwise convergence of `symmFourierPartialSum L f N x` to `f x` for all `x ∈ [-L, L]` under
periodic endpoints, continuity, and bounded variation. -/
theorem tendsto_symmFourierPartialSum_of_periodic {L : ℝ} (hL : 0 < L)
    {f : ℝ → ℝ} (hf_per : f (-L) = f L) (hf_cont : ContinuousOn f (Icc (-L) L))
    (hf_bv : BoundedVariationOn f (Icc (-L) L)) {x : ℝ} (hx : x ∈ Icc (-L) L) :
    Tendsto (fun N : ℕ ↦ symmFourierPartialSum L f N x) atTop (𝓝 (f x)) :=
  (tendstoUniformlyOn_symmFourierPartialSum_of_periodic hL hf_per hf_cont hf_bv).tendsto_at hx

/-- **Theorem 1.1**: if `f : ℝ → ℝ` satisfies `f (-π) = f π`, is continuous on
`[-π, π]`, and has bounded variation on `[-π, π]`, then `symmFourierPartialSum Real.pi f N`
converges uniformly to `f` on `[-π, π]`. -/
theorem tendstoUniformlyOn_symmFourierPartialSum_pi_of_periodic {f : ℝ → ℝ}
    (hf_per : f (-Real.pi) = f Real.pi)
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi)) :
    TendstoUniformlyOn (symmFourierPartialSum Real.pi f) f atTop (Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_symmFourierPartialSum_of_periodic Real.pi_pos hf_per hf_cont hf_bv

/-- Pointwise equality `Sf(x) = f(x)` for all `x ∈ [-π, π]` in Theorem 1.1 whenever
the harmonic series is summable. -/
theorem symmFourierSeries_pi_eq_of_periodic {f : ℝ → ℝ}
    (hf_per : f (-Real.pi) = f Real.pi)
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi))
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hsum : Summable fun n : ℕ ↦
      symmFourierCosCoeff Real.pi f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) +
        symmFourierSinCoeff Real.pi f (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * x)) :
    symmFourierSeries Real.pi f x = f x := by
  have hsum' : Summable fun n : ℕ ↦
      symmFourierCosCoeff Real.pi f (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * x / Real.pi) +
        symmFourierSinCoeff Real.pi f (n + 1) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x / Real.pi) := by
    refine hsum.congr fun n ↦ ?_
    have harg : ((n + 1 : ℕ) : ℝ) * Real.pi * x / Real.pi = ((n + 1 : ℕ) : ℝ) * x := by
      field_simp [Real.pi_ne_zero]
    rw [harg]
  exact symmFourierSeries_eq_of_tendsto_of_summable hsum'
    ((tendstoUniformlyOn_symmFourierPartialSum_pi_of_periodic hf_per hf_cont hf_bv).tendsto_at hx)

/-- **Regularity criterion (i)**: an absolutely continuous function on `[-L, L]` (`0 ≤ L`) is
continuous and of bounded variation on `[-L, L]`. -/
theorem continuousOn_and_boundedVariationOn_of_absolutelyContinuous {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f (-L) L) :
    ContinuousOn f (Icc (-L) L) ∧ BoundedVariationOn f (Icc (-L) L) :=
  hf.continuousOn_and_boundedVariationOn_Icc (by linarith)

/-- **Regularity criterion (ii)**: a Lipschitz function on `[-L, L]` is continuous and of bounded
variation on `[-L, L]`. -/
theorem continuousOn_and_boundedVariationOn_of_lipschitzOnWith {L : ℝ} {K : ℝ≥0}
    {f : ℝ → ℝ} (hf : LipschitzOnWith K f (Icc (-L) L)) :
    ContinuousOn f (Icc (-L) L) ∧ BoundedVariationOn f (Icc (-L) L) :=
  hf.continuousOn_and_boundedVariationOn_Icc

/-- **Regularity criterion (iii)**: a function that is `C^1` on each closed subinterval of a finite
partition `-L = x 0 ≤ x 1 ≤ ... ≤ x p = L` is continuous and of bounded variation on `[-L, L]`. -/
theorem continuousOn_and_boundedVariationOn_of_piecewise_contDiffOn {L : ℝ} {p : ℕ}
    {x : Fin (p + 1) → ℝ} {f : ℝ → ℝ} (hx0 : x 0 = -L) (hxp : x (Fin.last p) = L)
    (hmono : Monotone x)
    (hpiece : ∀ k : Fin p, ContDiffOn ℝ 1 f (Icc (x k.castSucc) (x k.succ))) :
    ContinuousOn f (Icc (-L) L) ∧ BoundedVariationOn f (Icc (-L) L) :=
  BoundedVariationOn.continuousOn_and_of_piecewise_contDiffOn_Icc hx0 hxp hmono hpiece

/-- **Regularity criterion (iv)**: a `C^1` function on `[-L, L]` (`0 ≤ L`) is continuous and of
bounded variation on `[-L, L]`. -/
theorem continuousOn_and_boundedVariationOn_of_contDiffOn {L : ℝ} (hL : 0 ≤ L)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc (-L) L)) :
    ContinuousOn f (Icc (-L) L) ∧ BoundedVariationOn f (Icc (-L) L) :=
  hf.continuousOn_and_boundedVariationOn_Icc (by linarith)

/-- The classical Fourier series of `f(x) = x` on `[-π, π]` fails to converge uniformly on
`[-π, π]`. -/
theorem not_tendstoUniformlyOn_symmFourierPartialSum_pi_id :
    ¬ TendstoUniformlyOn (symmFourierPartialSum Real.pi id) id atTop (Icc (-Real.pi) Real.pi) := by
  rw [symmFourierPartialSum_fun_eq]
  exact AddCircle.not_tendstoUniformlyOn_symmetricFourierPartialSum_id Real.pi_pos

/-- For every interior point `x ∈ (-π, π)`, the classical Fourier series of `f(x) = x` converges
to `x`. -/
theorem tendsto_symmFourierPartialSum_pi_id_of_mem_Ioo {x : ℝ}
    (hx : x ∈ Ioo (-Real.pi) Real.pi) :
    Tendsto (fun N : ℕ ↦ symmFourierPartialSum Real.pi id N x) atTop (𝓝 x) := by
  simp_rw [symmFourierPartialSum_eq_addCircle]
  exact AddCircle.tendsto_symmetricFourierPartialSum_id_of_mem_Ioo Real.pi_pos hx

/-- At the endpoints `± π`, the classical Fourier series of `f(x) = x` converges to `0 ≠ ± π`. -/
theorem tendsto_symmFourierPartialSum_pi_id_endpoints :
    Tendsto (fun N : ℕ ↦ symmFourierPartialSum Real.pi id N Real.pi) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ symmFourierPartialSum Real.pi id N (-Real.pi)) atTop (𝓝 0) := by
  simp_rw [symmFourierPartialSum_eq_addCircle]
  exact AddCircle.tendsto_symmetricFourierPartialSum_id_endpoints Real.pi_pos

/-! ### 2. Antiperiodic and Nonperiodic Convergence Theorems (Theorems 2.1 and 2.3) -/

private lemma abs_le_of_boundedVariationOn_Icc {a b x : ℝ} {f : ℝ → ℝ}
    (hf_bv : BoundedVariationOn f (Icc a b)) (hx : x ∈ Icc a b) :
    |f x| ≤ |f a| + (eVariationOn f (Icc a b)).toReal := by
  have hdist : dist (f x) (f a) ≤ (eVariationOn f (Icc a b)).toReal :=
    hf_bv.dist_le hx ⟨le_rfl, hx.1.trans hx.2⟩
  rw [Real.dist_eq] at hdist
  linarith [abs_sub_abs_le_abs_sub (f x) (f a)]

private lemma boundedVariationOn_mul_of_Icc {a b : ℝ} {f g : ℝ → ℝ}
    (hf_bv : BoundedVariationOn f (Icc a b)) (hg_bv : BoundedVariationOn g (Icc a b)) :
    BoundedVariationOn (fun x ↦ f x * g x) (Icc a b) := by
  rcases lt_or_ge b a with hba | hab
  · rw [Icc_eq_empty hba.not_ge]
    simp [BoundedVariationOn]
  · set Mf : ℝ := |f a| + (eVariationOn f (Icc a b)).toReal
    set Mg : ℝ := |g a| + (eVariationOn g (Icc a b)).toReal
    have hMf0 : 0 ≤ Mf := add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg
    set C : ℝ≥0 := ⟨max Mf Mg, le_max_of_le_left hMf0⟩
    suffices hle : eVariationOn (fun x ↦ f x * g x) (Icc a b) ≤
        C * (eVariationOn f (Icc a b) + eVariationOn g (Icc a b)) from
      ne_top_of_le_ne_top (by finiteness) hle
    refine iSup_le ?_
    rintro ⟨n, u, hu_mono, hu_mem⟩
    have hstep (i : ℕ) (hi : i ∈ Finset.range n) :
        edist (f (u (i + 1)) * g (u (i + 1))) (f (u i) * g (u i)) ≤
          C * (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) := by
      have hfu1 : |f (u (i + 1))| ≤ C :=
        (abs_le_of_boundedVariationOn_Icc hf_bv (hu_mem (i + 1))).trans (le_max_left Mf Mg)
      have hgu : |g (u i)| ≤ C :=
        (abs_le_of_boundedVariationOn_Icc hg_bv (hu_mem i)).trans (le_max_right Mf Mg)
      rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
        ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (NNReal.coe_nonneg C)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        |f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i)|
            = |f (u (i + 1)) * (g (u (i + 1)) - g (u i)) +
                (f (u (i + 1)) - f (u i)) * g (u i)| := by congr 1; ring
        _ ≤ |f (u (i + 1))| * |g (u (i + 1)) - g (u i)| +
              |f (u (i + 1)) - f (u i)| * |g (u i)| := by
            simpa only [abs_mul] using
              abs_add_le (f (u (i + 1)) * (g (u (i + 1)) - g (u i)))
                ((f (u (i + 1)) - f (u i)) * g (u i))
        _ ≤ (C : ℝ) * |g (u (i + 1)) - g (u i)| +
              |f (u (i + 1)) - f (u i)| * (C : ℝ) := by gcongr
        _ = (C : ℝ) * (|f (u (i + 1)) - f (u i)| + |g (u (i + 1)) - g (u i)|) := by ring
    calc
      ∑ i ∈ Finset.range n, edist (f (u (i + 1)) * g (u (i + 1))) (f (u i) * g (u i))
          ≤ ∑ i ∈ Finset.range n,
              (C : ℝ≥0∞) *
                (edist (f (u (i + 1))) (f (u i)) + edist (g (u (i + 1))) (g (u i))) :=
            Finset.sum_le_sum hstep
      _ = (C : ℝ≥0∞) *
            ((∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) +
              ∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ (C : ℝ≥0∞) * (eVariationOn f (Icc a b) + eVariationOn g (Icc a b)) := by
            gcongr
            · exact eVariationOn.sum_le hu_mono hu_mem
            · exact eVariationOn.sum_le hu_mono hu_mem

private lemma boundedVariationOn_sub_const_Icc {a b c : ℝ} {f : ℝ → ℝ}
    (hf : BoundedVariationOn f (Icc a b)) :
    BoundedVariationOn (fun x ↦ f x - c) (Icc a b) := by
  have heq : eVariationOn (fun x ↦ f x - c) (Icc a b) = eVariationOn f (Icc a b) := by
    simp [eVariationOn, edist_sub_right]
  rwa [BoundedVariationOn, heq]

/-- If `f` is continuous and has bounded variation on `[-L, L]` (`0 ≤ L`), then the auxiliary
cosine-modulated function `auxCosFun L f` is also continuous and of bounded variation on `[-L, L]`.
-/
theorem continuousOn_and_boundedVariationOn_auxCosFun {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L)) :
    ContinuousOn (auxCosFun L f) (Icc (-L) L) ∧
      BoundedVariationOn (auxCosFun L f) (Icc (-L) L) := by
  have hcos_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.cos (Real.pi * x / (2 * L))) (Icc (-L) L) :=
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const (2 * L))).contDiffOn
  obtain ⟨hcos_cont, hcos_bv⟩ := continuousOn_and_boundedVariationOn_of_contDiffOn hL hcos_c1
  have hshift_cont : ContinuousOn (fun x ↦ f x - endpointMean L f) (Icc (-L) L) :=
    hf_cont.sub continuousOn_const
  have hshift_bv : BoundedVariationOn (fun x ↦ f x - endpointMean L f) (Icc (-L) L) :=
    boundedVariationOn_sub_const_Icc hf_bv
  have heq : auxCosFun L f =
      fun x ↦ (f x - endpointMean L f) * Real.cos (Real.pi * x / (2 * L)) :=
    funext (auxCosFun_def L f)
  rw [heq]
  exact ⟨hshift_cont.mul hcos_cont, boundedVariationOn_mul_of_Icc hshift_bv hcos_bv⟩

/-- If `f` is continuous and has bounded variation on `[-L, L]` (`0 ≤ L`), then the auxiliary
sine-modulated function `auxSinFun L f` is also continuous and of bounded variation on `[-L, L]`. -/
theorem continuousOn_and_boundedVariationOn_auxSinFun {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L)) :
    ContinuousOn (auxSinFun L f) (Icc (-L) L) ∧
      BoundedVariationOn (auxSinFun L f) (Icc (-L) L) := by
  have hsin_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi * x / (2 * L))) (Icc (-L) L) :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const (2 * L))).contDiffOn
  obtain ⟨hsin_cont, hsin_bv⟩ := continuousOn_and_boundedVariationOn_of_contDiffOn hL hsin_c1
  have hshift_cont : ContinuousOn (fun x ↦ f x - endpointMean L f) (Icc (-L) L) :=
    hf_cont.sub continuousOn_const
  have hshift_bv : BoundedVariationOn (fun x ↦ f x - endpointMean L f) (Icc (-L) L) :=
    boundedVariationOn_sub_const_Icc hf_bv
  have heq : auxSinFun L f =
      fun x ↦ (f x - endpointMean L f) * Real.sin (Real.pi * x / (2 * L)) :=
    funext (auxSinFun_def L f)
  rw [heq]
  exact ⟨hshift_cont.mul hsin_cont, boundedVariationOn_mul_of_Icc hshift_bv hsin_bv⟩

/-- **Theorem 2.3 (`\label{t1}` on `[-L, L]`)**: if `f : ℝ → ℝ` is continuous and has bounded
variation on `[-L, L]` (`0 < L`) without any endpoint periodicity assumption, then
`antiperiodicPartialSum L f N` converges uniformly to `f` on `[-L, L]`. -/
theorem tendstoUniformlyOn_antiperiodicPartialSum {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L)) :
    TendstoUniformlyOn (antiperiodicPartialSum L f) f atTop (Icc (-L) L) := by
  obtain ⟨hfc_cont, hfc_bv⟩ := continuousOn_and_boundedVariationOn_auxCosFun hL.le hf_cont hf_bv
  obtain ⟨hfs_cont, hfs_bv⟩ := continuousOn_and_boundedVariationOn_auxSinFun hL.le hf_cont hf_bv
  have hfc_unif := tendstoUniformlyOn_symmFourierPartialSum_of_periodic hL
    (auxCosFun_endpoint_eq hL f) hfc_cont hfc_bv
  have hfs_unif := tendstoUniformlyOn_symmFourierPartialSum_of_periodic hL
    (auxSinFun_endpoint_eq hL f) hfs_cont hfs_bv
  exact tendstoUniformlyOn_antiperiodicPartialSum_of_aux hL
    (hf_cont.intervalIntegrable_of_Icc (by linarith)) hfc_unif hfs_unif

/-- Pointwise convergence `antiperiodicPartialSum L f N x → f x` for every `x ∈ [-L, L]` (`0 < L`)
whenever `f` is continuous and has bounded variation on `[-L, L]`. -/
theorem tendsto_antiperiodicPartialSum {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L))
    {x : ℝ} (hx : x ∈ Icc (-L) L) :
    Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x) atTop (𝓝 (f x)) :=
  (tendstoUniformlyOn_antiperiodicPartialSum hL hf_cont hf_bv).tendsto_at hx

/-- Series equality `AS f(x) = f(x)` for every `x ∈ [-L, L]` (`0 < L`) in Theorem 2.3 whenever the
antiperiodic harmonic series is summable. -/
theorem antiperiodicSeries_eq {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-L) L)) (hf_bv : BoundedVariationOn f (Icc (-L) L))
    {x : ℝ} (hx : x ∈ Icc (-L) L)
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff L f n * Real.cos ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L)) +
        antiperiodicSinCoeff L f n * Real.sin ((n : ℝ) * Real.pi * x / L + Real.pi * x / (2 * L))) :
    antiperiodicSeries L f x = f x :=
  antiperiodicSeries_eq_of_tendsto_of_summable hsum
    (tendsto_antiperiodicPartialSum hL hf_cont hf_bv hx)

/-- **Theorem 2.1 (`\label{t1}` on `[-π, π]` for antiperiodic functions)**: if `f : ℝ → ℝ`
satisfies `f (-π) = -f π`, is continuous on `[-π, π]`, and has bounded variation on `[-π, π]`,
then `antiperiodicPartialSum Real.pi f N` converges uniformly to `f` on `[-π, π]`. -/
theorem tendstoUniformlyOn_antiperiodicPartialSum_pi_of_antiperiodic {f : ℝ → ℝ}
    (_hf_anti : f (-Real.pi) = -f Real.pi)
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi)) :
    TendstoUniformlyOn (antiperiodicPartialSum Real.pi f) f atTop (Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_antiperiodicPartialSum Real.pi_pos hf_cont hf_bv

/-- Specialization of Theorem 2.3 to `[-π, π]` for arbitrary continuous bounded-variation
functions. -/
theorem tendstoUniformlyOn_antiperiodicPartialSum_pi {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi)) :
    TendstoUniformlyOn (antiperiodicPartialSum Real.pi f) f atTop (Icc (-Real.pi) Real.pi) :=
  tendstoUniformlyOn_antiperiodicPartialSum Real.pi_pos hf_cont hf_bv

/-- Series equality `AS f(x) = f(x)` for every `x ∈ [-π, π]` and any continuous bounded-variation
function `f` whenever the antiperiodic harmonic series is summable. -/
theorem antiperiodicSeries_pi_eq {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi))
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x + x / 2) +
        antiperiodicSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x + x / 2)) :
    antiperiodicSeries Real.pi f x = f x := by
  have hsum' : Summable fun n : ℕ ↦
      antiperiodicCosCoeff Real.pi f n *
          Real.cos ((n : ℝ) * Real.pi * x / Real.pi + Real.pi * x / (2 * Real.pi)) +
        antiperiodicSinCoeff Real.pi f n *
          Real.sin ((n : ℝ) * Real.pi * x / Real.pi + Real.pi * x / (2 * Real.pi)) := by
    refine hsum.congr fun n ↦ ?_
    have harg : (n : ℝ) * Real.pi * x / Real.pi + Real.pi * x / (2 * Real.pi) =
        (n : ℝ) * x + x / 2 := by field_simp [Real.pi_ne_zero]
    rw [harg]
  exact antiperiodicSeries_eq Real.pi_pos hf_cont hf_bv hx hsum'

/-- Series equality `AS f(x) = f(x)` for every `x ∈ [-π, π]` in Theorem 2.1 whenever the
antiperiodic harmonic series is summable. -/
theorem antiperiodicSeries_pi_eq_of_antiperiodic {f : ℝ → ℝ}
    (_hf_anti : f (-Real.pi) = -f Real.pi)
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi))
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x + x / 2) +
        antiperiodicSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x + x / 2)) :
    antiperiodicSeries Real.pi f x = f x :=
  antiperiodicSeries_pi_eq hf_cont hf_bv hx hsum

/-! ### 3. Worked Examples from Section 2 -/

/-- For `f(x) = x` on `[-π, π]`, the antiperiodic Fourier series converges uniformly to `x` on
`[-π, π]` (including at both endpoints `± π`). -/
theorem tendstoUniformlyOn_antiperiodicPartialSum_pi_id :
    TendstoUniformlyOn (antiperiodicPartialSum Real.pi id) id atTop (Icc (-Real.pi) Real.pi) := by
  obtain ⟨hc, hbv⟩ := continuousOn_and_boundedVariationOn_of_contDiffOn Real.pi_pos.le
    (contDiff_id.contDiffOn (s := Icc (-Real.pi) Real.pi))
  exact tendstoUniformlyOn_antiperiodicPartialSum_pi hc hbv

/-- For the nonperiodic quadratic `quadExample(x) = x^2 + 2x + 1` on `[-1, 1]`, the antiperiodic
Fourier series converges uniformly to `quadExample` on `[-1, 1]`. -/
theorem tendstoUniformlyOn_antiperiodicPartialSum_one_quadExample :
    TendstoUniformlyOn (antiperiodicPartialSum 1 quadExample) quadExample atTop (Icc (-1) 1) := by
  have hlip : LipschitzOnWith 4 quadExample (Icc (-1) 1) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.dist_eq, Real.dist_eq, quadExample_def, quadExample_def]
      have hfac : x ^ 2 + 2 * x + 1 - (y ^ 2 + 2 * y + 1) = (x + y + 2) * (x - y) := by ring
      rw [hfac, abs_mul]
      have hb : |x + y + 2| ≤ (4 : ℝ) := by
        rw [abs_le]
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  obtain ⟨hc, hbv⟩ := continuousOn_and_boundedVariationOn_of_lipschitzOnWith hlip
  exact tendstoUniformlyOn_antiperiodicPartialSum zero_lt_one hc hbv

/-- By contrast, the classical Fourier series of `quadExample(x) = x^2 + 2x + 1` on `[-1, 1]`
does not converge uniformly on `[-1, 1]` because `quadExample (-1) = 0 ≠ 4 = quadExample 1`. -/
theorem not_tendstoUniformlyOn_symmFourierPartialSum_one_quadExample :
    ¬ TendstoUniformlyOn (symmFourierPartialSum 1 quadExample) quadExample atTop (Icc (-1) 1) := by
  rw [symmFourierPartialSum_fun_eq]
  exact AddCircle.not_tendstoUniformlyOn_symmetricFourierPartialSum_of_endpoint_ne zero_lt_one (by
    rw [quadExample_def, quadExample_def]; norm_num)

/-! ### 4. Jordan's Convergence Test, Boundary Counterexample, and Remark 2.5 -/

/-- **Jordan's convergence test for antiperiodic Fourier series (repaired general form)**: let
`0 < L`, `f : ℝ → ℝ` be integrable on `(-L, L)`, and let `Ftilde : ℝ → ℝ` be the `2L`-antiperiodic
extension of `f - γ` (`γ = endpointMean L f`), i.e., `Ftilde = f - γ` a.e. on `(-L, L)` and
`Ftilde (x + 2 * L) = -Ftilde x` for a.e. `x ∈ ℝ`. If `Ftilde` has bounded variation on
`[x₀ - δ, x₀ + δ]` (`0 < δ`), then `antiperiodicPartialSum L f N x₀` converges to
`γ + (Function.rightLim Ftilde x₀ + Function.leftLim Ftilde x₀) / 2`. -/
theorem tendsto_antiperiodicPartialSum_of_ae_antiperiodic {L : ℝ} (hL : 0 < L)
    {f Ftilde : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo (-L) L) volume)
    (hfF : Ftilde =ᵐ[volume.restrict (Ioo (-L) L)] fun x ↦ f x - endpointMean L f)
    (hanti : ∀ᵐ x : ℝ ∂volume, Ftilde (x + 2 * L) = -Ftilde x)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hF_bv : BoundedVariationOn Ftilde (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x₀) atTop
      (𝓝 (endpointMean L f + (Function.rightLim Ftilde x₀ + Function.leftLim Ftilde x₀) / 2)) := by
  set Fc : ℝ → ℝ := fun x ↦ Ftilde x * Real.cos (Real.pi * x / (2 * L))
  set Fs : ℝ → ℝ := fun x ↦ Ftilde x * Real.sin (Real.pi * x / (2 * L))
  have hf_ivl : IntervalIntegrable f volume (-L) L :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mpr hf_int
  have hfc_int : IntegrableOn (auxCosFun L f) (Ioo (-L) L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
      (intervalIntegrable_auxCosFun hf_ivl)
  have hfs_int : IntegrableOn (auxSinFun L f) (Ioo (-L) L) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith)).mp
      (intervalIntegrable_auxSinFun hf_ivl)
  have hFc_ae : Fc =ᵐ[volume.restrict (Ioo (-L) L)] auxCosFun L f := by
    filter_upwards [hfF] with x hx
    dsimp [Fc]
    rw [auxCosFun_def, hx]
  have hFs_ae : Fs =ᵐ[volume.restrict (Ioo (-L) L)] auxSinFun L f := by
    filter_upwards [hfF] with x hx
    dsimp [Fs]
    rw [auxSinFun_def, hx]
  have hFc_per : ∀ᵐ x : ℝ ∂volume, Fc (x + 2 * L) = Fc x := by
    filter_upwards [hanti] with x hx
    dsimp [Fc]
    have harg : Real.pi * (x + 2 * L) / (2 * L) = Real.pi * x / (2 * L) + Real.pi := by
      field_simp [hL.ne']
    rw [hx, harg, Real.cos_add_pi]; ring
  have hFs_per : ∀ᵐ x : ℝ ∂volume, Fs (x + 2 * L) = Fs x := by
    filter_upwards [hanti] with x hx
    dsimp [Fs]
    have harg : Real.pi * (x + 2 * L) / (2 * L) = Real.pi * x / (2 * L) + Real.pi := by
      field_simp [hL.ne']
    rw [hx, harg, Real.sin_add_pi]; ring
  have hcos_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.cos (Real.pi * x / (2 * L)))
      (Icc (x₀ - δ) (x₀ + δ)) :=
    (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).div_const (2 * L))).contDiffOn
  have hsin_c1 : ContDiffOn ℝ 1 (fun x : ℝ ↦ Real.sin (Real.pi * x / (2 * L)))
      (Icc (x₀ - δ) (x₀ + δ)) :=
    (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const (2 * L))).contDiffOn
  obtain ⟨_, hcos_bv⟩ := hcos_c1.continuousOn_and_boundedVariationOn_Icc (by linarith)
  obtain ⟨_, hsin_bv⟩ := hsin_c1.continuousOn_and_boundedVariationOn_Icc (by linarith)
  have hFc_bv : BoundedVariationOn Fc (Icc (x₀ - δ) (x₀ + δ)) :=
    boundedVariationOn_mul_of_Icc hF_bv hcos_bv
  have hFs_bv : BoundedVariationOn Fs (Icc (x₀ - δ) (x₀ + δ)) :=
    boundedVariationOn_mul_of_Icc hF_bv hsin_bv
  have hlim_c : Tendsto (fun m : ℕ ↦ symmFourierPartialSum L (auxCosFun L f) m x₀) atTop
      (𝓝 ((Function.rightLim Fc x₀ + Function.leftLim Fc x₀) / 2)) := by
    simp_rw [symmFourierPartialSum_eq_addCircle]
    exact AddCircle.tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn hL
      hfc_int hFc_ae hFc_per hδ hFc_bv
  have hlim_s : Tendsto (fun m : ℕ ↦ symmFourierPartialSum L (auxSinFun L f) m x₀) atTop
      (𝓝 ((Function.rightLim Fs x₀ + Function.leftLim Fs x₀) / 2)) := by
    simp_rw [symmFourierPartialSum_eq_addCircle]
    exact AddCircle.tendsto_symmetricFourierPartialSum_of_ae_periodic_of_boundedVariationOn hL
      hfs_int hFs_ae hFs_per hδ hFs_bv
  have hcos_cont : ContinuousAt (fun x : ℝ ↦ Real.cos (Real.pi * x / (2 * L))) x₀ := by
    fun_prop
  have hsin_cont : ContinuousAt (fun x : ℝ ↦ Real.sin (Real.pi * x / (2 * L))) x₀ := by
    fun_prop
  have hr_c : Function.rightLim Fc x₀ =
      Function.rightLim Ftilde x₀ * Real.cos (Real.pi * x₀ / (2 * L)) :=
    hF_bv.rightLim_mul_of_continuousAt_of_Icc hδ hcos_cont
  have hl_c : Function.leftLim Fc x₀ =
      Function.leftLim Ftilde x₀ * Real.cos (Real.pi * x₀ / (2 * L)) :=
    hF_bv.leftLim_mul_of_continuousAt_of_Icc hδ hcos_cont
  have hr_s : Function.rightLim Fs x₀ =
      Function.rightLim Ftilde x₀ * Real.sin (Real.pi * x₀ / (2 * L)) :=
    hF_bv.rightLim_mul_of_continuousAt_of_Icc hδ hsin_cont
  have hl_s : Function.leftLim Fs x₀ =
      Function.leftLim Ftilde x₀ * Real.sin (Real.pi * x₀ / (2 * L)) :=
    hF_bv.leftLim_mul_of_continuousAt_of_Icc hδ hsin_cont
  have ht := tendsto_antiperiodicPartialSum_of_aux hL hf_ivl hlim_c hlim_s
  rw [hr_c, hl_c, hr_s, hl_s] at ht
  have hid : endpointMean L f +
      (Function.rightLim Ftilde x₀ * Real.cos (Real.pi * x₀ / (2 * L)) +
        Function.leftLim Ftilde x₀ * Real.cos (Real.pi * x₀ / (2 * L))) / 2 *
          Real.cos (Real.pi * x₀ / (2 * L)) +
      (Function.rightLim Ftilde x₀ * Real.sin (Real.pi * x₀ / (2 * L)) +
        Function.leftLim Ftilde x₀ * Real.sin (Real.pi * x₀ / (2 * L))) / 2 *
          Real.sin (Real.pi * x₀ / (2 * L)) =
      endpointMean L f + (Function.rightLim Ftilde x₀ + Function.leftLim Ftilde x₀) / 2 := by
    linear_combination
      ((Function.rightLim Ftilde x₀ + Function.leftLim Ftilde x₀) / 2) *
        Real.cos_sq_add_sin_sq (Real.pi * x₀ / (2 * L))
  rwa [hid] at ht

/-- **Interior Jordan convergence test using the `2L`-periodic extension**: for every interior
point `x₀ ∈ (-L, L)` (`0 < L`), if `f : ℝ → ℝ` is integrable on `(-L, L)` and its `2L`-periodic
extension `fbar` (`fbar = f` a.e. on `(-L, L)`, `fbar (x + 2 * L) = fbar x` a.e.) has bounded
variation on `[x₀ - δ, x₀ + δ]` (`0 < δ`), then
`antiperiodicPartialSum L f N x₀ → (Function.rightLim fbar x₀ + Function.leftLim fbar x₀) / 2`. -/
theorem tendsto_antiperiodicPartialSum_of_ae_periodic_of_mem_Ioo {L : ℝ} (hL : 0 < L)
    {f fbar : ℝ → ℝ} (hf_int : IntegrableOn f (Ioo (-L) L) volume)
    (hffbar : fbar =ᵐ[volume.restrict (Ioo (-L) L)] f)
    (_hper : ∀ᵐ x : ℝ ∂volume, fbar (x + 2 * L) = fbar x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-L) L)
    {δ : ℝ} (hδ : 0 < δ) (hfbar_bv : BoundedVariationOn fbar (Icc (x₀ - δ) (x₀ + δ))) :
    Tendsto (fun N : ℕ ↦ antiperiodicPartialSum L f N x₀) atTop
      (𝓝 ((Function.rightLim fbar x₀ + Function.leftLim fbar x₀) / 2)) := by
  set γ : ℝ := endpointMean L f
  set Ftilde : ℝ → ℝ := fun x ↦
    let m : ℤ := ⌊(x + L) / (2 * L)⌋
    (-1 : ℝ) ^ m * (fbar (x - (m : ℝ) * (2 * L)) - γ)
  have hF_Ioo : ∀ x ∈ Ioo (-L) L, Ftilde x = fbar x - γ := by
    intro x hx
    have hdiv_nonneg : 0 ≤ (x + L) / (2 * L) := div_nonneg (by linarith [hx.1]) (by positivity)
    have hdiv_lt : (x + L) / (2 * L) < 1 := (div_lt_one (by positivity)).mpr (by linarith [hx.2])
    have hm0 : ⌊(x + L) / (2 * L)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv_nonneg, hdiv_lt⟩
    dsimp only [Ftilde]
    rw [hm0, zpow_zero, one_mul, Int.cast_zero, zero_mul, sub_zero]
  have hfF : Ftilde =ᵐ[volume.restrict (Ioo (-L) L)] fun x ↦ f x - γ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hffbar] with x hx hfx
    rw [hF_Ioo x hx, hfx]
  have hanti : ∀ᵐ x : ℝ ∂volume, Ftilde (x + 2 * L) = -Ftilde x := by
    refine Eventually.of_forall fun x ↦ ?_
    have hshift : (x + 2 * L + L) / (2 * L) = (x + L) / (2 * L) + 1 := by
      field_simp [hL.ne']; ring
    have hm1 : ⌊(x + 2 * L + L) / (2 * L)⌋ = ⌊(x + L) / (2 * L)⌋ + 1 := by
      rw [hshift, Int.floor_add_one]
    have hsub : x + 2 * L - ((⌊(x + L) / (2 * L)⌋ + 1 : ℤ) : ℝ) * (2 * L) =
        x - (⌊(x + L) / (2 * L)⌋ : ℝ) * (2 * L) := by push_cast; ring
    dsimp only [Ftilde]
    rw [hm1, zpow_add₀ (by norm_num), zpow_one, hsub]
    ring
  set δ₁ : ℝ := min δ (min (x₀ - (-L)) (L - x₀) / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ (half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)))
  have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
  have hsub_Ioo : Icc (x₀ - δ₁) (x₀ + δ₁) ⊆ Ioo (-L) L := fun t ht ↦ by
    have h1 : δ₁ ≤ (x₀ - (-L)) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
    have h2 : δ₁ ≤ (L - x₀) / 2 :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
    exact ⟨by linarith [ht.1, hx₀.1], by linarith [ht.2, hx₀.2]⟩
  have heq_sub : EqOn Ftilde (fun x ↦ fbar x - γ) (Icc (x₀ - δ₁) (x₀ + δ₁)) :=
    fun t ht ↦ hF_Ioo t (hsub_Ioo ht)
  have hF_bv : BoundedVariationOn Ftilde (Icc (x₀ - δ₁) (x₀ + δ₁)) := by
    have hbv_sub : BoundedVariationOn (fun x ↦ fbar x - γ) (Icc (x₀ - δ₁) (x₀ + δ₁)) :=
      boundedVariationOn_sub_const_Icc
        (hfbar_bv.mono (Icc_subset_Icc (by linarith) (by linarith)))
    exact ne_top_of_le_ne_top hbv_sub (le_of_eq (eVariationOn.congr heq_sub))
  have hr_eq : Function.rightLim Ftilde x₀ = Function.rightLim fbar x₀ - γ := by
    have ht_lim : Tendsto Ftilde (𝓝[>] x₀) (𝓝 (Function.rightLim fbar x₀ - γ)) := by
      have hfbar_bv₁ : BoundedVariationOn fbar (Icc (x₀ - δ₁) (x₀ + δ₁)) :=
        hfbar_bv.mono (Icc_subset_Icc (by linarith) (by linarith))
      refine ((hfbar_bv₁.tendsto_rightLim_of_Icc hδ₁_pos).sub tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show x₀ < x₀ + δ₁ by linarith)] with t ht
      exact (heq_sub ⟨by linarith [ht.1], ht.2.le⟩).symm
    exact rightLim_eq_of_tendsto ht_lim
  have hl_eq : Function.leftLim Ftilde x₀ = Function.leftLim fbar x₀ - γ := by
    have ht_lim : Tendsto Ftilde (𝓝[<] x₀) (𝓝 (Function.leftLim fbar x₀ - γ)) := by
      have hfbar_bv₁ : BoundedVariationOn fbar (Icc (x₀ - δ₁) (x₀ + δ₁)) :=
        hfbar_bv.mono (Icc_subset_Icc (by linarith) (by linarith))
      refine ((hfbar_bv₁.tendsto_leftLim_of_Icc hδ₁_pos).sub tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show x₀ - δ₁ < x₀ by linarith)] with t ht
      exact (heq_sub ⟨ht.1.le, by linarith [ht.2]⟩).symm
    exact leftLim_eq_of_tendsto ht_lim
  have ht := tendsto_antiperiodicPartialSum_of_ae_antiperiodic hL hf_int hfF hanti hδ₁_pos hF_bv
  rw [hr_eq, hl_eq] at ht
  have hlim_simpl : γ + (Function.rightLim fbar x₀ - γ + (Function.leftLim fbar x₀ - γ)) / 2 =
      (Function.rightLim fbar x₀ + Function.leftLim fbar x₀) / 2 := by ring
  rwa [hlim_simpl] at ht

/-- **Counterexample to the literal `2L`-periodic Jordan statement at an endpoint**: for
`f(x) = x` on `[-π, π]` (which is antiperiodic with `endpointMean Real.pi id = 0` and smooth), its
`2π`-periodic extension `fbar` has bounded variation on `[π - 1, π + 1]` and satisfies
`(rightLim fbar π + leftLim fbar π) / 2 = 0`, whereas `antiperiodicPartialSum Real.pi id N π`
converges to `π ≠ 0`. -/
theorem literal_jordan_periodic_extension_fails_at_endpoint :
    let _h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
    let fbar : ℝ → ℝ := fun t ↦
      AddCircle.liftIco (2 * Real.pi) (-Real.pi) id (t : AddCircle (2 * Real.pi))
    endpointMean Real.pi id = 0 ∧
      IntegrableOn (id : ℝ → ℝ) (Ioo (-Real.pi) Real.pi) volume ∧
      (fbar =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] id) ∧
      (∀ t : ℝ, fbar (t + 2 * Real.pi) = fbar t) ∧
      BoundedVariationOn fbar (Icc (Real.pi - 1) (Real.pi + 1)) ∧
      (Function.rightLim fbar Real.pi + Function.leftLim fbar Real.pi) / 2 = 0 ∧
      Tendsto (fun N : ℕ ↦ antiperiodicPartialSum Real.pi id N Real.pi) atTop (𝓝 Real.pi) ∧
      (0 : ℝ) ≠ Real.pi := by
  let h2pi : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  set fbar : ℝ → ℝ := fun t ↦
    AddCircle.liftIco (2 * Real.pi) (-Real.pi) id (t : AddCircle (2 * Real.pi))
  have hid_int : IntegrableOn (id : ℝ → ℝ) (Ioo (-Real.pi) Real.pi) volume :=
    ((continuous_id.intervalIntegrable (-Real.pi) Real.pi).1).mono_set Ioo_subset_Ioc_self
  have hffbar : fbar =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    dsimp [fbar]
    exact AddCircle.liftIco_coe_apply ⟨ht.1.le, by linarith [ht.2]⟩
  have hper : ∀ t : ℝ, fbar (t + 2 * Real.pi) = fbar t := fun t ↦ by
    simp only [fbar, AddCircle.coe_add_period]
  have hfbar_left : ∀ t ∈ Ico (Real.pi - 1) Real.pi, fbar t = t := fun t ht ↦ by
    dsimp [fbar]
    exact AddCircle.liftIco_coe_apply ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2]⟩
  have hfbar_right : ∀ t ∈ Icc Real.pi (Real.pi + 1), fbar t = t - 2 * Real.pi := fun t ht ↦ by
    dsimp [fbar]
    have hcoe : (t : AddCircle (2 * Real.pi)) =
        ((t - 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) := by
      have hp := AddCircle.coe_add_period (2 * Real.pi) (t - 2 * Real.pi)
      rwa [sub_add_cancel] at hp
    rw [hcoe]
    exact AddCircle.liftIco_coe_apply
      ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩
  have hbv_left : BoundedVariationOn fbar (Icc (Real.pi - 1) Real.pi) :=
    BoundedVariationOn.of_eqOn_compl_singleton Real.pi
      (BoundedVariationOn.id_Icc (Real.pi - 1) Real.pi) fun t ht hne ↦
        hfbar_left t ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
  have hbv_right : BoundedVariationOn fbar (Icc Real.pi (Real.pi + 1)) := by
    have hsub := boundedVariationOn_sub_const_Icc (c := 2 * Real.pi)
      (BoundedVariationOn.id_Icc Real.pi (Real.pi + 1))
    exact ne_top_of_le_ne_top hsub (le_of_eq (eVariationOn.congr fun t ht ↦ hfbar_right t ht))
  have hfbar_bv : BoundedVariationOn fbar (Icc (Real.pi - 1) (Real.pi + 1)) := by
    have hadd := eVariationOn.Icc_add_Icc fbar (s := univ)
      (a := Real.pi - 1) (b := Real.pi) (c := Real.pi + 1) (by linarith) (by linarith) (mem_univ _)
    simp only [univ_inter] at hadd
    rw [BoundedVariationOn, ← hadd]
    exact ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩
  have hr : Function.rightLim fbar Real.pi = -Real.pi := by
    apply rightLim_eq_of_tendsto
    have hcont : Continuous (fun t : ℝ ↦ t - 2 * Real.pi) := continuous_id.sub continuous_const
    have ht0 : Tendsto (fun t : ℝ ↦ t - 2 * Real.pi) (𝓝[>] Real.pi) (𝓝 (Real.pi - 2 * Real.pi)) :=
      (hcont.continuousAt (x := Real.pi)).tendsto.mono_left nhdsWithin_le_nhds
    rw [show Real.pi - 2 * Real.pi = -Real.pi by ring] at ht0
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show Real.pi < Real.pi + 1 by linarith)] with t ht
    exact (hfbar_right t ⟨ht.1.le, ht.2.le⟩).symm
  have hl : Function.leftLim fbar Real.pi = Real.pi := by
    apply leftLim_eq_of_tendsto
    have ht0 : Tendsto (id : ℝ → ℝ) (𝓝[<] Real.pi) (𝓝 Real.pi) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show Real.pi - 1 < Real.pi by linarith)] with t ht
    exact (hfbar_left t ⟨ht.1.le, ht.2⟩).symm
  refine ⟨endpointMean_id Real.pi, hid_int, hffbar, hper, hfbar_bv,
    by rw [hr, hl]; ring, ?_, Real.pi_ne_zero.symm⟩
  simpa using tendstoUniformlyOn_antiperiodicPartialSum_pi_id.tendsto_at
    ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- **Remark 2.5 (lines 345--349)**: if `g : ℝ → ℝ` is differentiable on
`(x₀ - r, x₀) ∪ (x₀, x₀ + r)` (`0 < r`) and admits finite one-sided derivative limits as
`x → x₀⁻` and `x → x₀⁺`, then `g` has bounded variation on `[x₀ - δ, x₀ + δ]` for some
`δ ∈ (0, r)`. -/
theorem exists_Icc_of_punctured_differentiableAt_real {g : ℝ → ℝ} {x₀ r : ℝ} (hr : 0 < r)
    (hdiff_left : ∀ x ∈ Ioo (x₀ - r) x₀, DifferentiableAt ℝ g x)
    (hdiff_right : ∀ x ∈ Ioo x₀ (x₀ + r), DifferentiableAt ℝ g x)
    {L₁ L₂ : ℝ} (hlim_left : Tendsto (deriv g) (𝓝[<] x₀) (𝓝 L₁))
    (hlim_right : Tendsto (deriv g) (𝓝[>] x₀) (𝓝 L₂)) :
    ∃ δ ∈ Ioo 0 r, BoundedVariationOn g (Icc (x₀ - δ) (x₀ + δ)) :=
  BoundedVariationOn.exists_Icc_of_punctured_differentiableAt hr hdiff_left hdiff_right
    hlim_left hlim_right

/-! ### 5. Separation-of-Variables Series Solution for the Antiperiodic Heat IBVP -/

/-- Superposition series solution
`u(x, t) = 1 + ∑_{n=0}^∞ e^{-(n+1/2)^2 k t} (A_n X_n(x) + B_n \tilde X_n(x))` for the inhomogeneous
antiperiodic heat problem on `[-\pi, \pi] \times [0, \infty)` (Section 3, lines 420--428). -/
def heatAntiperiodicSeriesSolution (k : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  1 + ∑' n : ℕ, temporalMode k n t *
    (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
      antiperiodicSinCoeff Real.pi f n * spatialSinMode n x)

theorem heatAntiperiodicSeriesSolution_def (k : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    heatAntiperiodicSeriesSolution k f x t =
      1 + ∑' n : ℕ, temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x) := by rfl

private lemma abs_antiperiodicCoeff_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) (n : ℕ) :
    |antiperiodicCosCoeff Real.pi f n| ≤
        (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, |f x - endpointMean Real.pi f| ∧
      |antiperiodicSinCoeff Real.pi f n| ≤
        (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi, |f x - endpointMean Real.pi f| := by
  have hint : IntervalIntegrable (fun x ↦ |f x - endpointMean Real.pi f|) volume
      (-Real.pi) Real.pi :=
    (hf.sub intervalIntegrable_const).abs
  refine ⟨?_, ?_⟩
  · rw [antiperiodicCosCoeff_def, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos]) |>.trans
        (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hf.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)).abs hint
          fun x _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [antiperiodicSinCoeff_def, abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos]) |>.trans
        (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          ((hf.sub intervalIntegrable_const).mul_continuousOn (by fun_prop)).abs hint
          fun x _ ↦ ?_)) (by positivity)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma temporalMode_le_geom {k t₀ t : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (n : ℕ) :
    temporalMode k n t ≤ (Real.exp (-(k * t₀))) ^ n := by
  rw [temporalMode_def, ← Real.exp_nat_mul, Real.exp_le_exp]
  have hsq : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : (n : ℝ) * (k * t₀) ≤ ((n : ℝ) + 1 / 2) ^ 2 * (k * t₀) :=
    mul_le_mul_of_nonneg_right hsq (by positivity)
  have h2 : ((n : ℝ) + 1 / 2) ^ 2 * (k * t₀) ≤ ((n : ℝ) + 1 / 2) ^ 2 * (k * t) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hk.le) (sq_nonneg _)
  linarith

private lemma summable_poly_mul_temporalMode {k t₀ : ℝ} (hk : 0 < k) (ht₀ : 0 < t₀) (C : ℝ) :
    Summable fun n : ℕ ↦ C * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ := by
  set a : ℝ := k * t₀ / 2
  have ha : 0 < a := by positivity
  have hr_nonneg : 0 ≤ Real.exp (-a) := Real.exp_nonneg _
  have hr_lt_one : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (|C| * (1 / a + 1)) * (Real.exp (-a)) ^ n :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left _
  refine Summable.of_norm_bounded hgeom fun n ↦ ?_
  set u : ℝ := ((n : ℝ) + 1 / 2) ^ 2 * a
  have hu_nonneg : 0 ≤ u := by positivity
  have hexp_u : u + 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have htm_pos : 0 < temporalMode k n t₀ := by rw [temporalMode_def]; exact Real.exp_pos _
  have hmode_eq : temporalMode k n t₀ = Real.exp (-u) * Real.exp (-u) := by
    rw [temporalMode_def, ← Real.exp_add]
    congr 1; dsimp only [u, a]; ring
  have hpoly_le : (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ ≤
      (1 / a + 1) * (Real.exp (-a)) ^ n := by
    have h1 : (((n : ℝ) + 1 / 2) ^ 2 + 1) ≤ (1 / a + 1) * (u + 1) := by
      have ha_ne : a ≠ 0 := ha.ne'
      have hsq_nonneg : 0 ≤ ((n : ℝ) + 1 / 2) ^ 2 := sq_nonneg _
      calc
        ((n : ℝ) + 1 / 2) ^ 2 + 1
            = (1 / a) * u + 1 := by dsimp [u]; field_simp [ha_ne]
        _ ≤ (1 / a) * u + (1 / a) * 1 + 1 * u + 1 := by nlinarith [one_div_pos.mpr ha]
        _ = (1 / a + 1) * (u + 1) := by ring
    have h2 : (u + 1) * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg]
      exact (mul_inv_le_iff₀ (Real.exp_pos u)).mpr (by linarith)
    have h3 : Real.exp (-u) ≤ (Real.exp (-a)) ^ n := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hsq_ge : (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      dsimp only [u]
      nlinarith
    calc
      (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀
          = ((((n : ℝ) + 1 / 2) ^ 2 + 1) * Real.exp (-u)) * Real.exp (-u) := by
              rw [hmode_eq]; ring
      _ ≤ (((1 / a + 1) * (u + 1)) * Real.exp (-u)) * (Real.exp (-a)) ^ n := by
            gcongr
      _ = (1 / a + 1) * ((u + 1) * Real.exp (-u)) * (Real.exp (-a)) ^ n := by ring
      _ ≤ (1 / a + 1) * 1 * (Real.exp (-a)) ^ n := by gcongr
      _ = (1 / a + 1) * (Real.exp (-a)) ^ n := by ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1 / 2) ^ 2 + 1), abs_of_pos htm_pos]
  calc
    |C| * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀
        = |C| * ((((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀) := by ring
    _ ≤ |C| * ((1 / a + 1) * (Real.exp (-a)) ^ n) := by gcongr
    _ = (|C| * (1 / a + 1)) * (Real.exp (-a)) ^ n := by ring

private lemma tendstoUniformlyOn_tsum_of_norm_bounded {α : Type*} {s : Set α}
    {g : ℕ → α → ℝ} {M : ℕ → ℝ} (hM : Summable M)
    (hg : ∀ n : ℕ, ∀ x ∈ s, |g n x| ≤ M n) :
    TendstoUniformlyOn (fun N : ℕ ↦ fun x : α ↦ ∑ n ∈ Finset.range N, g n x)
      (fun x : α ↦ ∑' n : ℕ, g n x) atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' n : ℕ, M (n + N)) atTop (𝓝 0) := by
    have h1 := hM.hasSum.tendsto_sum_nat
    have h2 : ∀ N : ℕ, ∑' n : ℕ, M (n + N) = (∑' n : ℕ, M n) - ∑ n ∈ Finset.range N, M n :=
      fun N ↦ eq_sub_of_add_eq' (hM.sum_add_tsum_nat_add N)
    simp_rw [h2]
    simpa using (tendsto_const_nhds (x := ∑' n : ℕ, M n)).sub h1
  filter_upwards [(Metric.tendsto_nhds.mp htail) ε hε] with N hN x hx
  have hsum_x : Summable fun n : ℕ ↦ g n x :=
    Summable.of_norm_bounded hM fun n ↦ by simpa [Real.norm_eq_abs] using hg n x hx
  have hdiff : (∑' n : ℕ, g n x) - ∑ n ∈ Finset.range N, g n x = ∑' n : ℕ, g (n + N) x :=
    (eq_sub_of_add_eq' (hsum_x.sum_add_tsum_nat_add N)).symm
  rw [Real.dist_eq, hdiff]
  have hle : |∑' n : ℕ, g (n + N) x| ≤ ∑' n : ℕ, M (n + N) := by
    have hnorm := tsum_of_norm_bounded (f := fun n : ℕ ↦ g (n + N) x)
      ((summable_nat_add_iff N).mpr hM).hasSum fun n ↦ by
        simpa [Real.norm_eq_abs] using hg (n + N) x hx
    simpa [Real.norm_eq_abs] using hnorm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n ↦
    (abs_nonneg (g (n + N) x)).trans (hg (n + N) x hx))] at hN
  exact hle.trans_lt hN

private lemma deriv_tsum_of_norm_bounded {s : Set ℝ} (hs : IsOpen s)
    {g g' : ℕ → ℝ → ℝ} {M M' : ℕ → ℝ} (hM : Summable M) (hM' : Summable M')
    (hderiv : ∀ n : ℕ, ∀ x ∈ s, HasDerivAt (g n) (g' n x) x)
    (hg : ∀ n : ℕ, ∀ x ∈ s, |g n x| ≤ M n)
    (hg' : ∀ n : ℕ, ∀ x ∈ s, |g' n x| ≤ M' n) {x : ℝ} (hx : x ∈ s) :
    deriv (fun y : ℝ ↦ ∑' n : ℕ, g n y) x = ∑' n : ℕ, g' n x := by
  have hS_deriv : ∀ N : ℕ, ∀ y ∈ s,
      HasDerivAt (fun z : ℝ ↦ ∑ n ∈ Finset.range N, g n z)
        (∑ n ∈ Finset.range N, g' n y) y :=
    fun N y hy ↦ HasDerivAt.fun_sum fun n _ ↦ hderiv n y hy
  have hS_pt : ∀ y ∈ s,
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, g n y) atTop (𝓝 (∑' n : ℕ, g n y)) :=
    fun y hy ↦ (Summable.of_norm_bounded hM fun n ↦ by
      simpa [Real.norm_eq_abs] using hg n y hy).hasSum.tendsto_sum_nat
  have hS'_unif : TendstoLocallyUniformlyOn
      (fun N : ℕ ↦ fun y : ℝ ↦ ∑ n ∈ Finset.range N, g' n y)
      (fun y : ℝ ↦ ∑' n : ℕ, g' n y) atTop s :=
    (tendstoUniformlyOn_tsum_of_norm_bounded hM' hg').tendstoLocallyUniformlyOn
  exact (hasDerivAt_of_tendstoLocallyUniformlyOn hs hS'_unif
    (Eventually.of_forall hS_deriv) hS_pt hx).deriv

/-- **Initial-value identity `u(x, 0) = f(x)`** for the separation-of-variables series solution
when `f` is continuous, of bounded variation on `[-π, π]`, and satisfies `f (-π) + f π = 2`. -/
theorem heatAntiperiodicSeriesSolution_zero_right (k : ℝ) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc (-Real.pi) Real.pi))
    (hf_bv : BoundedVariationOn f (Icc (-Real.pi) Real.pi))
    (hf_bc : f (-Real.pi) + f Real.pi = 2)
    {x : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hsum : Summable fun n : ℕ ↦
      antiperiodicCosCoeff Real.pi f n * Real.cos ((n : ℝ) * x + x / 2) +
        antiperiodicSinCoeff Real.pi f n * Real.sin ((n : ℝ) * x + x / 2)) :
    heatAntiperiodicSeriesSolution k f x 0 = f x := by
  have hmean : endpointMean Real.pi f = 1 := by rw [endpointMean_def, hf_bc]; norm_num
  have hser := antiperiodicSeries_pi_eq hf_cont hf_bv hx hsum
  rw [antiperiodicSeries_pi, hmean] at hser
  rw [heatAntiperiodicSeriesSolution_def]
  simpa [temporalMode_zero_right, spatialCosMode_def, spatialSinMode_def] using hser

/-- **Heat equation `u_t - k u_{xx} = 0`** on `(-π, π) × (0, ∞)` for the superposition series
`heatAntiperiodicSeriesSolution k f` (`0 < k`, `f ∈ L^1(-π, π)`). -/
theorem heatAntiperiodicSeriesSolution_heat_eq {k : ℝ} (hk : 0 < k) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-Real.pi) Real.pi)
    {x : ℝ} (_hx : x ∈ Ioo (-Real.pi) Real.pi) {t : ℝ} (ht : 0 < t) :
    deriv (fun s ↦ heatAntiperiodicSeriesSolution k f x s) t -
      k * deriv (deriv (fun y ↦ heatAntiperiodicSeriesSolution k f y t)) x = 0 := by
  set C0 : ℝ := (1 / Real.pi) * ∫ z in (-Real.pi)..Real.pi, |f z - endpointMean Real.pi f|
  have hC0_nonneg : 0 ≤ C0 := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ abs_nonneg _)
  set t₀ : ℝ := t / 2
  have ht₀ : 0 < t₀ := half_pos ht
  have htm_pos (n : ℕ) (s : ℝ) : 0 < temporalMode k n s := by
    rw [temporalMode_def]; exact Real.exp_pos _
  have hcoeff (n : ℕ) : |antiperiodicCosCoeff Real.pi f n| ≤ C0 ∧
      |antiperiodicSinCoeff Real.pi f n| ≤ C0 := abs_antiperiodicCoeff_le hf n
  have hmode_le (n : ℕ) {s : ℝ} (hs : s ∈ Ioi t₀) : temporalMode k n s ≤ temporalMode k n t₀ := by
    rw [temporalMode_def, temporalMode_def, Real.exp_le_exp]
    have hs_ge : t₀ ≤ s := (Set.mem_Ioi.mp hs).le
    have hmul : ((n : ℝ) + 1 / 2) ^ 2 * k * t₀ ≤ ((n : ℝ) + 1 / 2) ^ 2 * k * s := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_ge hk.le) (sq_nonneg _)
    linarith
  have hspatial_le (n : ℕ) (y : ℝ) :
      |antiperiodicCosCoeff Real.pi f n * spatialCosMode n y +
        antiperiodicSinCoeff Real.pi f n * spatialSinMode n y| ≤ 2 * C0 := by
    calc
      |antiperiodicCosCoeff Real.pi f n * spatialCosMode n y +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n y|
          ≤ |antiperiodicCosCoeff Real.pi f n| * |spatialCosMode n y| +
              |antiperiodicSinCoeff Real.pi f n| * |spatialSinMode n y| := by
            simpa only [abs_mul] using
              abs_add_le (antiperiodicCosCoeff Real.pi f n * spatialCosMode n y)
                (antiperiodicSinCoeff Real.pi f n * spatialSinMode n y)
      _ ≤ C0 * 1 + C0 * 1 := by
            gcongr
            · exact (hcoeff n).1
            · exact Real.abs_cos_le_one _
            · exact (hcoeff n).2
            · exact Real.abs_sin_le_one _
      _ = 2 * C0 := by ring
  -- Time derivative at `t` on `Ioi t₀`
  have hdt : deriv (fun s ↦ heatAntiperiodicSeriesSolution k f x s) t =
      ∑' n : ℕ, ((k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n t) *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x) := by
    have hadd : (fun s ↦ heatAntiperiodicSeriesSolution k f x s) =
        fun s ↦ (1 : ℝ) + ∑' n : ℕ, temporalMode k n s *
          (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
            antiperiodicSinCoeff Real.pi f n * spatialSinMode n x) := rfl
    rw [hadd, deriv_const_add]
    refine deriv_tsum_of_norm_bounded isOpen_Ioi
      (summable_poly_mul_temporalMode hk ht₀ (2 * C0))
      (summable_poly_mul_temporalMode hk ht₀ (k * (2 * C0)))
      (fun n s _ ↦ (hasDerivAt_temporalMode k n s).mul_const _)
      (fun n s hs ↦ ?_) (fun n s hs ↦ ?_) (Set.mem_Ioi.mpr (half_lt_self ht))
    · rw [abs_mul, abs_of_pos (htm_pos n s)]
      have h1 : temporalMode k n s * (2 * C0) ≤
          (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ := by
        calc
          temporalMode k n s * (2 * C0)
              ≤ temporalMode k n t₀ * (2 * C0) :=
                mul_le_mul_of_nonneg_right (hmode_le n hs) (by positivity)
          _ ≤ temporalMode k n t₀ * ((2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1)) := by
                refine mul_le_mul_of_nonneg_left ?_ (htm_pos n t₀).le
                nlinarith [sq_nonneg ((n : ℝ) + 1 / 2)]
          _ = (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ := by ring
      exact (mul_le_mul_of_nonneg_left (hspatial_le n x) (htm_pos n s).le).trans h1
    · rw [abs_mul, abs_mul,
        abs_of_neg (mul_neg_of_pos_of_neg hk
          (neg_lt_zero.mpr (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2))),
        abs_of_pos (htm_pos n s)]
      have h1 : -(k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n s * (2 * C0) ≤
          k * (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ := by
        have hsq_le : ((n : ℝ) + 1 / 2) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 + 1 := by linarith
        calc
          -(k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n s * (2 * C0)
              = k * (2 * C0) * ((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n s := by ring
          _ ≤ k * (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t₀ := by
                have hA : k * (2 * C0) * ((n : ℝ) + 1 / 2) ^ 2 ≤
                    k * (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) :=
                  mul_le_mul_of_nonneg_left hsq_le (by positivity)
                exact mul_le_mul hA (hmode_le n hs) (htm_pos n s).le (by positivity)
      have hcoeff_nonneg : 0 ≤ -(k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n s := by
        have h1' : 0 ≤ -(k * -((n : ℝ) + 1 / 2) ^ 2) := by
          rw [mul_neg, neg_neg]
          exact mul_nonneg hk.le (sq_nonneg _)
        exact mul_nonneg h1' (htm_pos n s).le
      exact (mul_le_mul_of_nonneg_left (hspatial_le n x) hcoeff_nonneg).trans h1
  -- First spatial derivative on `univ` at fixed `t > 0`
  set dxMode : ℕ → ℝ → ℝ := fun n y ↦
    ((n : ℝ) + 1 / 2) * (-antiperiodicCosCoeff Real.pi f n * spatialSinMode n y +
      antiperiodicSinCoeff Real.pi f n * spatialCosMode n y)
  have hdx_has (n : ℕ) (y : ℝ) :
      HasDerivAt (fun z ↦ temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n z +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n z))
        (temporalMode k n t * dxMode n y) y := by
    have hc : HasDerivAt (spatialCosMode n) (-((n : ℝ) + 1 / 2) * spatialSinMode n y) y := by
      have hd := (Real.hasDerivAt_cos ((n : ℝ) * y + y / 2)).comp y
        (((hasDerivAt_id y).const_mul (n : ℝ)).add ((hasDerivAt_id y).div_const 2))
      exact hd.congr_deriv (by rw [spatialSinMode_def]; ring)
    have hs : HasDerivAt (spatialSinMode n) (((n : ℝ) + 1 / 2) * spatialCosMode n y) y := by
      have hd := (Real.hasDerivAt_sin ((n : ℝ) * y + y / 2)).comp y
        (((hasDerivAt_id y).const_mul (n : ℝ)).add ((hasDerivAt_id y).div_const 2))
      exact hd.congr_deriv (by rw [spatialCosMode_def]; ring)
    exact (((hc.const_mul _).add (hs.const_mul _)).const_mul (temporalMode k n t)).congr_deriv
      (by simp only [dxMode]; ring)
  have hdx_bound (n : ℕ) (y : ℝ) : |temporalMode k n t * dxMode n y| ≤
      (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by
    rw [abs_mul, abs_of_pos (htm_pos n t)]
    have hdx_le : |dxMode n y| ≤ ((n : ℝ) + 1 / 2) * (2 * C0) := by
      simp only [dxMode]
      rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) + 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc
        |-antiperiodicCosCoeff Real.pi f n * spatialSinMode n y +
            antiperiodicSinCoeff Real.pi f n * spatialCosMode n y|
            ≤ |antiperiodicCosCoeff Real.pi f n| * |spatialSinMode n y| +
                |antiperiodicSinCoeff Real.pi f n| * |spatialCosMode n y| := by
              simpa only [abs_neg, abs_mul] using
                abs_add_le (-antiperiodicCosCoeff Real.pi f n * spatialSinMode n y)
                  (antiperiodicSinCoeff Real.pi f n * spatialCosMode n y)
        _ ≤ C0 * 1 + C0 * 1 := by
              gcongr
              · exact (hcoeff n).1
              · exact Real.abs_sin_le_one _
              · exact (hcoeff n).2
              · exact Real.abs_cos_le_one _
        _ = 2 * C0 := by ring
    have hw_le : (n : ℝ) + 1 / 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((n : ℝ) + 1 / 2 - 1 / 2)]
    calc
      temporalMode k n t * |dxMode n y| ≤ temporalMode k n t * (((n : ℝ) + 1 / 2) * (2 * C0)) :=
        mul_le_mul_of_nonneg_left hdx_le (htm_pos n t).le
      _ ≤ temporalMode k n t * ((((n : ℝ) + 1 / 2) ^ 2 + 1) * (2 * C0)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hw_le (by positivity)) (htm_pos n t).le
      _ = (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by ring
  have hdx_eq : (deriv fun y ↦ heatAntiperiodicSeriesSolution k f y t) =
      fun y ↦ ∑' n : ℕ, temporalMode k n t * dxMode n y := by
    ext y
    have hadd : (fun z ↦ heatAntiperiodicSeriesSolution k f z t) =
        fun z ↦ (1 : ℝ) + ∑' n : ℕ, temporalMode k n t *
          (antiperiodicCosCoeff Real.pi f n * spatialCosMode n z +
            antiperiodicSinCoeff Real.pi f n * spatialSinMode n z) := rfl
    rw [hadd, deriv_const_add]
    refine deriv_tsum_of_norm_bounded isOpen_univ
      (summable_poly_mul_temporalMode hk ht (2 * C0))
      (summable_poly_mul_temporalMode hk ht (2 * C0))
      (fun n z _ ↦ hdx_has n z) (fun n z _ ↦ ?_) (fun n z _ ↦ hdx_bound n z) (mem_univ y)
    rw [abs_mul, abs_of_pos (htm_pos n t)]
    have h1 : temporalMode k n t * (2 * C0) ≤
        (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by
      calc
        temporalMode k n t * (2 * C0)
            ≤ temporalMode k n t * ((2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (htm_pos n t).le
              nlinarith [sq_nonneg ((n : ℝ) + 1 / 2)]
        _ = (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by ring
    exact (mul_le_mul_of_nonneg_left (hspatial_le n z) (htm_pos n t).le).trans h1
  -- Second spatial derivative at `x`
  have hdxx_has (n : ℕ) (y : ℝ) :
      HasDerivAt (fun z ↦ temporalMode k n t * dxMode n z)
        (-((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t *
          (antiperiodicCosCoeff Real.pi f n * spatialCosMode n y +
            antiperiodicSinCoeff Real.pi f n * spatialSinMode n y)) y := by
    have hc : HasDerivAt (spatialCosMode n) (-((n : ℝ) + 1 / 2) * spatialSinMode n y) y := by
      have hd := (Real.hasDerivAt_cos ((n : ℝ) * y + y / 2)).comp y
        (((hasDerivAt_id y).const_mul (n : ℝ)).add ((hasDerivAt_id y).div_const 2))
      exact hd.congr_deriv (by rw [spatialSinMode_def]; ring)
    have hs : HasDerivAt (spatialSinMode n) (((n : ℝ) + 1 / 2) * spatialCosMode n y) y := by
      have hd := (Real.hasDerivAt_sin ((n : ℝ) * y + y / 2)).comp y
        (((hasDerivAt_id y).const_mul (n : ℝ)).add ((hasDerivAt_id y).div_const 2))
      exact hd.congr_deriv (by rw [spatialCosMode_def]; ring)
    exact ((((hs.const_mul _).add (hc.const_mul _)).const_mul ((n : ℝ) + 1 / 2)).const_mul
      (temporalMode k n t)).congr_deriv (by ring)
  have hdxx : deriv (deriv fun y ↦ heatAntiperiodicSeriesSolution k f y t) x =
      ∑' n : ℕ, -((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x) := by
    rw [hdx_eq]
    refine deriv_tsum_of_norm_bounded isOpen_univ
      (summable_poly_mul_temporalMode hk ht (2 * C0))
      (summable_poly_mul_temporalMode hk ht (2 * C0))
      (fun n z _ ↦ hdxx_has n z) (fun n z _ ↦ hdx_bound n z) (fun n z _ ↦ ?_) (mem_univ x)
    rw [abs_mul, abs_mul,
      abs_of_neg (neg_lt_zero.mpr (by positivity : 0 < ((n : ℝ) + 1 / 2) ^ 2)),
      neg_neg, abs_of_pos (htm_pos n t)]
    have h1 : ((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t * (2 * C0) ≤
        (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by
      calc
        ((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t * (2 * C0)
            ≤ (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t * (2 * C0) := by
              have hsq_le : ((n : ℝ) + 1 / 2) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 + 1 := by linarith
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hsq_le (htm_pos n t).le) (by positivity)
        _ = (2 * C0) * (((n : ℝ) + 1 / 2) ^ 2 + 1) * temporalMode k n t := by ring
    have hcoeff_nonneg : 0 ≤ ((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t :=
      mul_nonneg (sq_nonneg _) (htm_pos n t).le
    exact (mul_le_mul_of_nonneg_left (hspatial_le n z) hcoeff_nonneg).trans h1
  rw [hdt, hdxx, ← tsum_mul_left]
  have hzero : (∑' n : ℕ, ((k * -((n : ℝ) + 1 / 2) ^ 2) * temporalMode k n t) *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x)) -
      (∑' n : ℕ, k * (-((n : ℝ) + 1 / 2) ^ 2 * temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x))) = 0 := by
    refine sub_eq_zero.mpr (tsum_congr fun n ↦ ?_)
    ring
  exact hzero

/-- **Inhomogeneous boundary condition `u(-π, t) + u(π, t) = 2`** for all `t : ℝ` (without any
summability assumption, since each mode is antiperiodic on `[-π, π]`). -/
theorem heatAntiperiodicSeriesSolution_boundary_sum (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    heatAntiperiodicSeriesSolution k f (-Real.pi) t +
      heatAntiperiodicSeriesSolution k f Real.pi t = 2 := by
  have hanti_n (n : ℕ) :
      temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n (-Real.pi) +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n (-Real.pi)) =
      -(temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n Real.pi +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n Real.pi)) := by
    have hc : spatialCosMode n (-Real.pi) = -spatialCosMode n Real.pi :=
      (isSpatialEigenmode_spatialCosMode n).boundary_antiperiodic
    have hs : spatialSinMode n (-Real.pi) = -spatialSinMode n Real.pi :=
      (isSpatialEigenmode_spatialSinMode n).boundary_antiperiodic
    rw [hc, hs]; ring
  rw [heatAntiperiodicSeriesSolution_def, heatAntiperiodicSeriesSolution_def]
  simp_rw [hanti_n, tsum_neg]
  ring

/-- **Uniform convergence to steady state `u(x, t) → 1` as `t → ∞`** on `[-π, π]` (`0 < k`). -/
theorem tendstoUniformlyOn_heatAntiperiodicSeriesSolution_atTop {k : ℝ} (hk : 0 < k)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-Real.pi) Real.pi) :
    TendstoUniformlyOn (fun t : ℝ ↦ fun x : ℝ ↦ heatAntiperiodicSeriesSolution k f x t)
      (fun _ ↦ (1 : ℝ)) atTop (Icc (-Real.pi) Real.pi) := by
  set C0 : ℝ := (1 / Real.pi) * ∫ z in (-Real.pi)..Real.pi, |f z - endpointMean Real.pi f|
  have hC0_nonneg : 0 ≤ C0 := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ abs_nonneg _)
  have hcoeff (n : ℕ) : |antiperiodicCosCoeff Real.pi f n| ≤ C0 ∧
      |antiperiodicSinCoeff Real.pi f n| ≤ C0 := abs_antiperiodicCoeff_le hf n
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim_t : Tendsto (fun t : ℝ ↦
      Real.exp (-(1 / 4 : ℝ) * k * t) * ((2 * C0) / (1 - Real.exp (-k)))) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * k * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(1 / 4 : ℝ) * k < 0))
    simpa using hexp.mul_const ((2 * C0) / (1 - Real.exp (-k)))
  filter_upwards [Ioi_mem_atTop (1 : ℝ), (Metric.tendsto_nhds.mp hlim_t) ε hε] with t ht1 ht_eps x _
  have ht_pos : 0 < t := zero_lt_one.trans ht1
  have hr_nonneg : 0 ≤ Real.exp (-k) := Real.exp_nonneg _
  have hr_lt_one : Real.exp (-k) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ ↦
      (Real.exp (-(1 / 4 : ℝ) * k * t) * (2 * C0)) * (Real.exp (-k)) ^ n)
      (Real.exp (-(1 / 4 : ℝ) * k * t) * ((2 * C0) / (1 - Real.exp (-k)))) := by
    have hg := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left
      (Real.exp (-(1 / 4 : ℝ) * k * t) * (2 * C0))
    convert hg using 1; ring
  have hbound : |heatAntiperiodicSeriesSolution k f x t - 1| ≤
      Real.exp (-(1 / 4 : ℝ) * k * t) * ((2 * C0) / (1 - Real.exp (-k))) := by
    rw [heatAntiperiodicSeriesSolution_def, add_sub_cancel_left]
    have hnorm := tsum_of_norm_bounded
      (f := fun n : ℕ ↦ temporalMode k n t *
        (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
          antiperiodicSinCoeff Real.pi f n * spatialSinMode n x))
      hgeom fun n ↦ ?_
    · simpa [Real.norm_eq_abs] using hnorm
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by rw [temporalMode_def]; exact Real.exp_pos _)]
    have hmode : temporalMode k n t ≤
        Real.exp (-(1 / 4 : ℝ) * k * t) * (Real.exp (-k)) ^ n := by
      rw [temporalMode_def, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hsq : (1 / 4 : ℝ) + (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hkt : k ≤ k * t := by
        simpa using mul_le_mul_of_nonneg_left (Set.mem_Ioi.mp ht1).le hk.le
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsp : |antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
        antiperiodicSinCoeff Real.pi f n * spatialSinMode n x| ≤ 2 * C0 := by
      calc
        |antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
            antiperiodicSinCoeff Real.pi f n * spatialSinMode n x|
            ≤ |antiperiodicCosCoeff Real.pi f n| * |spatialCosMode n x| +
                |antiperiodicSinCoeff Real.pi f n| * |spatialSinMode n x| := by
              simpa only [abs_mul] using
                abs_add_le (antiperiodicCosCoeff Real.pi f n * spatialCosMode n x)
                  (antiperiodicSinCoeff Real.pi f n * spatialSinMode n x)
        _ ≤ C0 * 1 + C0 * 1 := by
              gcongr
              · exact (hcoeff n).1
              · exact Real.abs_cos_le_one _
              · exact (hcoeff n).2
              · exact Real.abs_sin_le_one _
        _ = 2 * C0 := by ring
    calc
      temporalMode k n t *
          |antiperiodicCosCoeff Real.pi f n * spatialCosMode n x +
            antiperiodicSinCoeff Real.pi f n * spatialSinMode n x|
          ≤ (Real.exp (-(1 / 4 : ℝ) * k * t) * (Real.exp (-k)) ^ n) * (2 * C0) :=
            mul_le_mul hmode hsp (abs_nonneg _) (by positivity)
      _ = (Real.exp (-(1 / 4 : ℝ) * k * t) * (2 * C0)) * (Real.exp (-k)) ^ n := by ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht_eps
  rw [Real.dist_eq, abs_sub_comm]
  exact hbound.trans_lt ht_eps

/-- **Closed-form series solution for `k = 1` and `f(x) = (x / π)^2`** (Section 3, line 430). -/
theorem heatAntiperiodicSeriesSolution_parabolaInit (x t : ℝ) :
    heatAntiperiodicSeriesSolution 1 parabolaInit x t =
      1 - (32 / Real.pi ^ 3) * ∑' n : ℕ,
        ((-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 3) *
          Real.exp (-((n : ℝ) + 1 / 2) ^ 2 * t) *
          Real.cos ((n : ℝ) * x + x / 2) := by
  rw [heatAntiperiodicSeriesSolution_def, sub_eq_add_neg, ← neg_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [antiperiodicCosCoeff_pi_parabolaInit, antiperiodicSinCoeff_pi_parabolaInit,
    temporalMode_def, spatialCosMode_def]
  simp only [mul_one]
  ring

end Papers.arxiv_2307_12611.FourierSeries

end
end
