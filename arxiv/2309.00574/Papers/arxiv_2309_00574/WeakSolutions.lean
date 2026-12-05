module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Kon'kov, A. E. Shishkov, "On blow-up
   conditions for nonlinear higher order evolution inequalities", arXiv:2309.00574,
   https://arxiv.org/abs/2309.00574, DOI: https://doi.org/10.1007/s00028-024-01027-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00574.Defs

import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory

/-!
# Carathéodory Operators, Weak Solutions, and Blow-Up Integral Functionals

Carathéodory operator growth predicates, admissible convex nonlinearities, weak formulations of
higher-order evolution inequalities and equations, and Kiguradze–Kvinikadze / Kato improper
integral functionals under standard Lean axioms for A. A. Kon'kov and A. E. Shishkov, *On blow-up
conditions for nonlinear higher order evolution inequalities*
(`sn-konkov-shishkov.tex`, `arXiv:2309.00574`).

## Main declarations

- **Carathéodory operators, admissible nonlinearities, and weak solutions**:
  `IsAdmissibleOperator`, `IsAdmissibleNonlinearity`, `IsGlobalWeakSolution`,
  `IsGlobalWeakEquationSolution`, `IsTrivialOnHalfSpace`.
- **Improper integral conditions, Kiguradze tail, cylinder energy, wave & log specializations**:
  `HasFiniteUpperTimeIntegral`, `HasFiniteUpperSpaceIntegral`, `criticalExponent`,
  `HasInfiniteLowerIntegral`, `HasSubcriticalLowerLimit`, `kiguradzeTail`, `cylinderEnergy`,
  `waveCoeff`, `HasFiniteWaveUpperIntegral`, `HasInfiniteWaveLowerIntegral`,
  `criticalLogNonlinearity`.

## Source correspondence

- `sn-konkov-shishkov.tex`:
  - Section 1 (`\label{sec1}`, lines 186–375): `IsAdmissibleOperator`, `IsAdmissibleNonlinearity`,
    `IsGlobalWeakSolution`, `IsGlobalWeakEquationSolution`,
    `IsGlobalWeakEquationSolution.isGlobalWeakSolution`, `IsTrivialOnHalfSpace`.
  - Section 2 (`\label{main}`, lines 470–746): `HasFiniteUpperTimeIntegral`,
    `HasFiniteUpperSpaceIntegral`, `criticalExponent`, `HasInfiniteLowerIntegral`,
    `HasSubcriticalLowerLimit`, `waveCoeff`, `isAdmissibleOperator_waveCoeff`,
    `HasFiniteWaveUpperIntegral`, `HasInfiniteWaveLowerIntegral`, `criticalLogNonlinearity`.
  - Section 3 (`\label{preliminaries}`, lines 748–777 and 2344–2354):
    `kiguradzeTail`, `integrableOn_timeUpper_of_pos`, `integrableOn_spaceUpper_of_pos`,
    `antitoneOn_kiguradzeTail`, `tendsto_kiguradzeTail_atTop`, `cylinderEnergy`,
    `cylinderEnergy_mono`, `cylinderEnergy_sub_eq_setIntegral_sdiff`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ContDiff

namespace Papers.arxiv_2309_00574

/-! ### 1. Carathéodory Operators, Admissible Nonlinearities, and Weak Solutions -/

section WeakSolutions

/-- Admissibility of the $m$-th order Carathéodory operator coefficients $a_\alpha$
($|\alpha| = m$): measurability in $(x, t)$, a.e. continuity in $\zeta$, and power growth
$|a_\alpha(x, t, \zeta)| \le A |\zeta|^p$ a.e. on $\mathbb{R}_+^{n+1}$. -/
def IsAdmissibleOperator (n m : ℕ) (A p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ) : Prop :=
  ∀ α ∈ multiIndexFinset n m,
    (∀ ζ : ℝ, AEStronglyMeasurable (fun z ↦ a α z ζ) (volume.restrict (upperHalfSpace n))) ∧
    (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), Continuous (a α z)) ∧
    (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), ∀ ζ : ℝ, |a α z ζ| ≤ A * |ζ| ^ p)

lemma isAdmissibleOperator_def (n m : ℕ) (A p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ) :
    IsAdmissibleOperator n m A p a =
      (∀ α ∈ multiIndexFinset n m,
        (∀ ζ : ℝ, AEStronglyMeasurable (fun z ↦ a α z ζ) (volume.restrict (upperHalfSpace n))) ∧
        (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), Continuous (a α z)) ∧
        (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), ∀ ζ : ℝ, |a α z ζ| ≤ A * |ζ| ^ p)) := by rfl

@[simp, grind =]
lemma isAdmissibleOperator_iff {n m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ} :
    IsAdmissibleOperator n m A p a ↔
      ∀ α ∈ multiIndexFinset n m,
        (∀ ζ : ℝ, AEStronglyMeasurable (fun z ↦ a α z ζ) (volume.restrict (upperHalfSpace n))) ∧
        (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), Continuous (a α z)) ∧
        (∀ᵐ z ∂(volume.restrict (upperHalfSpace n)), ∀ ζ : ℝ, |a α z ζ| ≤ A * |ζ| ^ p) := by rfl

/-- Carathéodory superposition measurability for $z \mapsto a_\alpha(z, u(z))$ on
$\mathbb{R}_+^{n+1}$. -/
lemma IsAdmissibleOperator.aestronglyMeasurable_comp {n m : ℕ} {A p : ℝ} {q : ℝ≥0∞}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {α : Fin n → ℕ}
    (ha : IsAdmissibleOperator n m A p a) (hα : α ∈ multiIndexFinset n m)
    (hu : MemLocLpHalfSpace n q u) :
    AEStronglyMeasurable (fun z ↦ a α z (u z)) (volume.restrict (upperHalfSpace n)) := by
  rcases isAdmissibleOperator_iff.mp ha α hα with ⟨hmeas, hcont, _⟩
  refine hu.aestronglyMeasurable.apply_of_forall_of_continuousAt hmeas ?_
  filter_upwards [hcont] with z hz using hz.continuousAt

/-- For $p > 0$, an admissible operator $a$, and $u \in L_{p,\mathrm{loc}}(\mathbb{R}_+^{n+1})$,
each $z \mapsto a_\alpha(z, u(z))$ ($|\alpha| = m$) belongs to
$L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1})$. -/
lemma IsAdmissibleOperator.memLocLpHalfSpace_one_comp {n m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {α : Fin n → ℕ}
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a) (hα : α ∈ multiIndexFinset n m)
    (hu : MemLocLpHalfSpace n (ENNReal.ofReal p) u) :
    MemLocLpHalfSpace n 1 (fun z ↦ a α z (u z)) := by
  have hmeas_half := ha.aestronglyMeasurable_comp hα hu
  rcases isAdmissibleOperator_iff.mp ha α hα with ⟨_, _, hbound⟩
  rw [memLocLpHalfSpace_one_iff_integrableOn]; intro r _
  have hres : (volume.restrict (upperHalfSpace n)).restrict (scaledCylinder n r 1) =
      volume.restrict (scaledCylinder n r 1) :=
    Measure.restrict_restrict_of_subset (scaledCylinder_subset_upperHalfSpace n r 1)
  have hmeas_cyl : AEStronglyMeasurable (fun z ↦ a α z (u z))
      (volume.restrict (scaledCylinder n r 1)) := hres ▸ hmeas_half.restrict
  have hbound_cyl : ∀ᵐ z ∂(volume.restrict (scaledCylinder n r 1)),
      ‖a α z (u z)‖ ≤ A * |u z| ^ p := by
    rw [← hres]
    filter_upwards [ae_restrict_of_ae hbound] with z hz
    simpa only [Real.norm_eq_abs] using hz (u z)
  exact ((hu.integrableOn_abs_rpow_scaledCylinder hp r 1).const_mul A).mono' hmeas_cyl hbound_cyl

/-- Integrability of $z \mapsto a_\alpha(z, u(z)) \varphi(z)$ over $\mathbb{R}_+^{n+1}$ for any
continuous compactly supported $\varphi$. -/
lemma IsAdmissibleOperator.integrableOn_mul_of_hasCompactSupport {n m : ℕ} {A p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {u φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {α : Fin n → ℕ}
    (hp : 0 < p) (ha : IsAdmissibleOperator n m A p a) (hα : α ∈ multiIndexFinset n m)
    (hu : MemLocLpHalfSpace n (ENNReal.ofReal p) u)
    (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    IntegrableOn (fun z ↦ a α z (u z) * φ z) (upperHalfSpace n) volume :=
  (ha.memLocLpHalfSpace_one_comp hp hα hu).integrableOn_mul_of_hasCompactSupport hφ_cont hφ_supp

/-- Admissibility of $f : \mathbb{R} \to \mathbb{R}$ with exponent $p$: both $f(\zeta)$ and
$f(\zeta^{1/p})$ are nondecreasing and convex on $[0, \infty)$, with $f(\zeta) > 0$ for
$\zeta > 0$. -/
def IsAdmissibleNonlinearity (p : ℝ) (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) f ∧
  MonotoneOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0) ∧
  ConvexOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) ∧ ∀ ζ : ℝ, 0 < ζ → 0 < f ζ

lemma isAdmissibleNonlinearity_def (p : ℝ) (f : ℝ → ℝ) :
    IsAdmissibleNonlinearity p f = (MonotoneOn f (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) f ∧
      MonotoneOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) ∧ ∀ ζ : ℝ, 0 < ζ → 0 < f ζ) := by rfl

@[simp, grind =]
lemma isAdmissibleNonlinearity_iff {p : ℝ} {f : ℝ → ℝ} :
    IsAdmissibleNonlinearity p f ↔ MonotoneOn f (Set.Ici 0) ∧ ConvexOn ℝ (Set.Ici 0) f ∧
      MonotoneOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) ∧ ∀ ζ : ℝ, 0 < ζ → 0 < f ζ := by rfl

lemma IsAdmissibleNonlinearity.monotoneOn {p : ℝ} {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity p f) :
    MonotoneOn f (Set.Ici 0) := hf.1
lemma IsAdmissibleNonlinearity.convexOn {p : ℝ} {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity p f) :
    ConvexOn ℝ (Set.Ici 0) f := hf.2.1
lemma IsAdmissibleNonlinearity.monotoneOn_rpow {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    MonotoneOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0) := hf.2.2.1
lemma IsAdmissibleNonlinearity.convexOn_rpow {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) :
    ConvexOn ℝ (Set.Ici 0) (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) := hf.2.2.2.1
lemma IsAdmissibleNonlinearity.pos {p : ℝ} {f : ℝ → ℝ} (hf : IsAdmissibleNonlinearity p f)
    {ζ : ℝ} (hζ : 0 < ζ) : 0 < f ζ := hf.2.2.2.2 ζ hζ

/-- Every admissible nonlinearity satisfies $f(0) \ge 0$. -/
lemma IsAdmissibleNonlinearity.nonneg_zero {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) : 0 ≤ f 0 := by
  by_contra! hf0
  have hf1 : 0 < f 1 := hf.pos zero_lt_one
  let D : ℝ := -f 0 + f 1 + 1
  have hD : 0 < D := by linarith
  let t : ℝ := (-f 0) / D
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hf0) hD
  have h1t_nonneg : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hD]; linarith
  have hconv := hf.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
    h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hconv
  have hlin : (1 - t) * f 0 + t * f 1 = f 0 / D := by
    dsimp [t]; rw [eq_div_iff hD.ne']
    calc ((1 - -f 0 / D) * f 0 + -f 0 / D * f 1) * D
      _ = (D - (-f 0 / D * D)) * f 0 + (-f 0 / D * D) * f 1 := by ring
      _ = (D - -f 0) * f 0 + -f 0 * f 1 := by rw [div_mul_cancel₀ _ hD.ne']
      _ = f 0 := by dsimp [D]; ring
  exact (hf.pos ht_pos).not_gt (hconv.trans_lt (hlin ▸ div_neg_of_neg_of_pos hf0 hD))

/-- Every admissible nonlinearity is nonnegative on $[0, \infty)$. -/
lemma IsAdmissibleNonlinearity.nonneg {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) {ζ : ℝ} (hζ : 0 ≤ ζ) : 0 ≤ f ζ :=
  hf.nonneg_zero.trans (hf.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hζ hζ)

/-- Every admissible nonlinearity is continuous on $[0, \infty)$. -/
lemma IsAdmissibleNonlinearity.continuousOn {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) : ContinuousOn f (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hx_pos
  · have hupper : Tendsto (fun y : ℝ ↦ (1 - y) * f 0 + y * f 1) (𝓝[Set.Ici 0] 0) (𝓝 (f 0)) := by
      have hc : Continuous (fun y : ℝ ↦ (1 - y) * f 0 + y * f 1) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ici 0)).tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact hf.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with y hy0 hy1
      have hconv := hf.convexOn.2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
        (show (1 : ℝ) ∈ Set.Ici 0 by norm_num)
        (by linarith [Set.mem_Iio.mp hy1]) hy0 (sub_add_cancel 1 y)
      simpa only [smul_eq_mul, mul_zero, zero_add, mul_one] using hconv
  · have hint : ContinuousOn f (Set.Ioi 0) := by
      simpa only [interior_Ici] using hf.convexOn.continuousOn_interior
    exact (hint.continuousAt (Ioi_mem_nhds hx_pos)).continuousWithinAt

/-- For $p > 0$, $\zeta \mapsto f(\zeta^{1/p})$ is continuous on $[0, \infty)$ for every admissible
nonlinearity $f$. -/
lemma IsAdmissibleNonlinearity.continuousOn_rpow {p : ℝ} {f : ℝ → ℝ}
    (hp : 0 < p) (hf : IsAdmissibleNonlinearity p f) :
    ContinuousOn (fun ζ : ℝ ↦ f (ζ ^ (1 / p))) (Set.Ici 0) :=
  hf.continuousOn.comp (Real.continuous_rpow_const (one_div_nonneg.mpr hp.le)).continuousOn
    fun _ hζ ↦ Real.rpow_nonneg hζ (1 / p)

/-- Global weak solution $u \in L_{1,\mathrm{loc}}(\mathbb{R}_+^{n+1}) \cap
L_{p,\mathrm{loc}}(\mathbb{R}_+^{n+1})$ of the higher-order evolution inequality
$\partial_t^k u - \sum_{|\alpha|=m} \partial^\alpha a_\alpha(x, t, u) \ge f(|u|)$ in
$\mathbb{R}_+^{n+1}$ with initial traces $\partial_t^i u(x, 0) = u_i(x)$ ($0 \le i < k$). -/
def IsGlobalWeakSolution (n k m : ℕ) (p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
  MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧
  ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
      (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
        (∫ z in upperHalfSpace n,
          ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) ≥
      (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
        (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
          timeIteratedDeriv (i : ℕ) φ (x, 0)) + (∫ z in upperHalfSpace n, f |u z| * φ z)

lemma isGlobalWeakSolution_def (n k m : ℕ) (p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : IsGlobalWeakSolution n k m p a uInit f u =
      (MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
        MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧ ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
            (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
              (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) ≥
            (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
              uInit ⟨k - 1 - (i : ℕ), by omega⟩ x * timeIteratedDeriv (i : ℕ) φ (x, 0)) +
              (∫ z in upperHalfSpace n, f |u z| * φ z)) := by rfl

@[simp, grind =] lemma isGlobalWeakSolution_iff {n k m : ℕ} {p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} : IsGlobalWeakSolution n k m p a uInit f u ↔
      MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
        MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧ ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ z, 0 ≤ φ z) →
            (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
              (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) ≥
            (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
              uInit ⟨k - 1 - (i : ℕ), by omega⟩ x * timeIteratedDeriv (i : ℕ) φ (x, 0)) +
              (∫ z in upperHalfSpace n, f |u z| * φ z) := by rfl

/-- Global weak solution of the higher-order evolution equation
$\partial_t^k u - \sum_{|\alpha|=m} \partial^\alpha a_\alpha(x, t, u) = f(|u|)$ in
$\mathbb{R}_+^{n+1}$. -/
def IsGlobalWeakEquationSolution (n k m : ℕ) (p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
  MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧ ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
        (∫ z in upperHalfSpace n,
          ∑ α ∈ multiIndexFinset n m, (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) =
      (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k,
        (-1 : ℝ) ^ (i : ℕ) * uInit ⟨k - 1 - (i : ℕ), by omega⟩ x *
          timeIteratedDeriv (i : ℕ) φ (x, 0)) + (∫ z in upperHalfSpace n, f |u z| * φ z)

lemma isGlobalWeakEquationSolution_def (n k m : ℕ) (p : ℝ)
    (a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ)
    (uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : IsGlobalWeakEquationSolution n k m p a uInit f u =
      (MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
        MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧ ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
              (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) =
            (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
              uInit ⟨k - 1 - (i : ℕ), by omega⟩ x * timeIteratedDeriv (i : ℕ) φ (x, 0)) +
              (∫ z in upperHalfSpace n, f |u z| * φ z)) := by rfl

@[simp, grind =] lemma isGlobalWeakEquationSolution_iff {n k m : ℕ} {p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} : IsGlobalWeakEquationSolution n k m p a uInit f u ↔
      MemLocLpHalfSpace n 1 u ∧ MemLocLpHalfSpace n (ENNReal.ofReal p) u ∧
        MemLocLpHalfSpace n 1 (fun z ↦ f |u z|) ∧ ∀ φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
            (∫ z in upperHalfSpace n, (-1 : ℝ) ^ k * u z * timeIteratedDeriv k φ z) -
              (∫ z in upperHalfSpace n, ∑ α ∈ multiIndexFinset n m,
                (-1 : ℝ) ^ m * a α z (u z) * spatialMultiDeriv α φ z) =
            (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin k, (-1 : ℝ) ^ (i : ℕ) *
              uInit ⟨k - 1 - (i : ℕ), by omega⟩ x * timeIteratedDeriv (i : ℕ) φ (x, 0)) +
              (∫ z in upperHalfSpace n, f |u z| * φ z) := by rfl

/-- Every global weak solution of the evolution equation is also a global weak solution of the
corresponding evolution inequality. -/
lemma IsGlobalWeakEquationSolution.isGlobalWeakSolution {n k m : ℕ} {p : ℝ}
    {a : (Fin n → ℕ) → (EuclideanSpace ℝ (Fin n) × ℝ) → ℝ → ℝ}
    {uInit : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu : IsGlobalWeakEquationSolution n k m p a uInit f u) :
    IsGlobalWeakSolution n k m p a uInit f u :=
  ⟨hu.1, hu.2.1, hu.2.2.1, fun φ hφ_cd hφ_supp _ ↦ (hu.2.2.2 φ hφ_cd hφ_supp).ge⟩

/-- Almost-everywhere triviality of $u$ on $\mathbb{R}_+^{n+1}$. -/
def IsTrivialOnHalfSpace (n : ℕ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) : Prop :=
  u =ᵐ[volume.restrict (upperHalfSpace n)] 0

lemma isTrivialOnHalfSpace_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    IsTrivialOnHalfSpace n u = (u =ᵐ[volume.restrict (upperHalfSpace n)] 0) := by rfl
@[simp, grind =] lemma isTrivialOnHalfSpace_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} :
    IsTrivialOnHalfSpace n u ↔ u =ᵐ[volume.restrict (upperHalfSpace n)] 0 := by rfl

end WeakSolutions

/-! ### 2. Improper Integrals, Kiguradze Tail, Cylinder Energy, Wave & Log Nonlinearities -/

section BlowUpFunctionals

/-- Convergence of $\int_1^\infty \zeta^{1/k - 1} f(\zeta)^{-1/k} \, d\zeta < \infty$. -/
def HasFiniteUpperTimeIntegral (k : ℕ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k))) < ⊤

lemma hasFiniteUpperTimeIntegral_def (k : ℕ) (f : ℝ → ℝ) : HasFiniteUpperTimeIntegral k f =
    ((∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k))) <
      ⊤) := by rfl
@[simp, grind =] lemma hasFiniteUpperTimeIntegral_iff {k : ℕ} {f : ℝ → ℝ} :
    HasFiniteUpperTimeIntegral k f ↔ (∫⁻ ζ in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k))) < ⊤ := by rfl

/-- Convergence of $\int_1^\infty \zeta^{p/m - 1} f(\zeta)^{-1/m} \, d\zeta < \infty$. -/
def HasFiniteUpperSpaceIntegral (m : ℕ) (p : ℝ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))) < ⊤

lemma hasFiniteUpperSpaceIntegral_def (m : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    HasFiniteUpperSpaceIntegral m p f = ((∫⁻ ζ in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))) < ⊤) := by rfl
@[simp, grind =] lemma hasFiniteUpperSpaceIntegral_iff {m : ℕ} {p : ℝ} {f : ℝ → ℝ} :
    HasFiniteUpperSpaceIntegral m p f ↔ (∫⁻ ζ in Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))) < ⊤ := by rfl

/-- The critical blow-up exponent $\gamma = \frac{n p + m / k}{n - (1 - 1 / k) m}$. -/
noncomputable def criticalExponent (n k m : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) * p + (m : ℝ) / k) / ((n : ℝ) - (1 - 1 / (k : ℝ)) * m)

lemma criticalExponent_def (n k m : ℕ) (p : ℝ) : criticalExponent n k m p =
    ((n : ℝ) * p + (m : ℝ) / k) / ((n : ℝ) - (1 - 1 / (k : ℝ)) * m) := by rfl

/-- Divergence of the lower integral $\int_0^1 f(r) \, r^{-(1 + \gamma)} \, dr = \infty$. -/
def HasInfiniteLowerIntegral (γ : ℝ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r / r ^ (1 + γ))) = ⊤

lemma hasInfiniteLowerIntegral_def (γ : ℝ) (f : ℝ → ℝ) : HasInfiniteLowerIntegral γ f =
    ((∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r / r ^ (1 + γ))) = ⊤) := by rfl
@[simp, grind =] lemma hasInfiniteLowerIntegral_iff {γ : ℝ} {f : ℝ → ℝ} :
    HasInfiniteLowerIntegral γ f ↔
      (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r / r ^ (1 + γ))) = ⊤ := by rfl

/-- Subcritical fast-diffusion lower limit condition: $\exists \mu < p / (1 - m / n)$,
$\lim_{r \to 0^+} f(r) / r^\mu = +\infty$. -/
def HasSubcriticalLowerLimit (n m : ℕ) (p : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ μ < p / (1 - (m : ℝ) / n),
    Filter.Tendsto (fun r : ℝ ↦ f r / r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop

lemma hasSubcriticalLowerLimit_def (n m : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    HasSubcriticalLowerLimit n m p f = (∃ μ < p / (1 - (m : ℝ) / n),
      Filter.Tendsto (fun r : ℝ ↦ f r / r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop) := by rfl
@[simp, grind =] lemma hasSubcriticalLowerLimit_iff {n m : ℕ} {p : ℝ} {f : ℝ → ℝ} :
    HasSubcriticalLowerLimit n m p f ↔ ∃ μ < p / (1 - (m : ℝ) / n),
      Filter.Tendsto (fun r : ℝ ↦ f r / r ^ μ) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by rfl

/-- The combined Kiguradze–Kvinikadze upper tail functional
$F_\varkappa(s) = \left(\int_s^\infty \zeta^{1/k - 1} f(\zeta)^{-1/k} \, d\zeta\right)^{1/\varkappa}
+ \int_s^\infty \zeta^{p/m - 1} f(\zeta)^{-1/m} \, d\zeta$. -/
noncomputable def kiguradzeTail (k m : ℕ) (p κ : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((∫ ζ in Set.Ioi s, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k)) ^ (1 / κ)) +
    (∫ ζ in Set.Ioi s, ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))

lemma kiguradzeTail_def (k m : ℕ) (p κ : ℝ) (f : ℝ → ℝ) : kiguradzeTail k m p κ f = fun s ↦
    ((∫ ζ in Set.Ioi s, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k)) ^ (1 / κ)) +
      (∫ ζ in Set.Ioi s, ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m)) := by rfl
lemma kiguradzeTail_apply (k m : ℕ) (p κ : ℝ) (f : ℝ → ℝ) (s : ℝ) : kiguradzeTail k m p κ f s =
    ((∫ ζ in Set.Ioi s, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k)) ^ (1 / κ)) +
      (∫ ζ in Set.Ioi s, ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m)) := by rfl

private lemma continuousOn_upperIntegrand {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (a b : ℝ) :
    ContinuousOn (fun ζ : ℝ ↦ ζ ^ a / (f ζ) ^ b) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun ζ : ℝ ↦ ζ ^ a) (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hζ ↦ Or.inl (Set.mem_Ioi.mp hζ).ne'
  have h2 : ContinuousOn (fun ζ : ℝ ↦ (f ζ) ^ b) (Set.Ioi 0) :=
    (hf.continuousOn.mono Set.Ioi_subset_Ici_self).rpow_const fun _ hζ ↦
      Or.inl (hf.pos (Set.mem_Ioi.mp hζ)).ne'
  exact h1.div h2 fun _ hζ ↦ (Real.rpow_pos_of_pos (hf.pos (Set.mem_Ioi.mp hζ)) b).ne'

private lemma upperIntegrand_nonneg {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (a b : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    0 ≤ ζ ^ a / (f ζ) ^ b :=
  div_nonneg (Real.rpow_nonneg hζ.le a) (Real.rpow_nonneg (hf.pos hζ).le b)

private lemma integrableOn_upperIntegrand_of_lintegral_lt_top {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) {a b : ℝ}
    (hfin : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ a / (f ζ) ^ b)) < ⊤)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ζ : ℝ ↦ ζ ^ a / (f ζ) ^ b) (Set.Ioi s) volume := by
  let g : ℝ → ℝ := fun ζ ↦ ζ ^ a / (f ζ) ^ b
  have hg_cont : ContinuousOn g (Set.Ioi 0) := continuousOn_upperIntegrand hf a b
  have hg_int1 : IntegrableOn g (Set.Ioi 1) volume :=
    ⟨(hg_cont.mono (Set.Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable measurableSet_Ioi,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hζ ↦
        upperIntegrand_nonneg hf a b (zero_lt_one.trans (Set.mem_Ioi.mp hζ)))).mpr hfin⟩
  rcases le_or_gt 1 s with hs1 | hs1
  · exact hg_int1.mono_set (Set.Ioi_subset_Ioi hs1)
  · have hsub : Set.Ioi s ⊆ Set.Icc s 1 ∪ Set.Ioi 1 := fun ζ hζ ↦
      (le_or_gt ζ 1).imp (fun h1 ↦ ⟨(Set.mem_Ioi.mp hζ).le, h1⟩) id
    have hcpt : IntegrableOn g (Set.Icc s 1) volume :=
      (hg_cont.mono fun _ hζ ↦ hs.trans_le (Set.mem_Icc.mp hζ).1).integrableOn_compact isCompact_Icc
    exact (hcpt.union hg_int1).mono_set hsub

private lemma tendsto_upperIntegral_atTop {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) {a b : ℝ}
    (hfin : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ a / (f ζ) ^ b)) < ⊤) :
    Tendsto (fun s : ℝ ↦ ∫ ζ in Set.Ioi s, ζ ^ a / (f ζ) ^ b) Filter.atTop (𝓝 0) := by
  let g : ℝ → ℝ := fun ζ ↦ ζ ^ a / (f ζ) ^ b
  have hg1 := integrableOn_upperIntegrand_of_lintegral_lt_top hf hfin zero_lt_one
  have heq : (fun s : ℝ ↦ ∫ ζ in Set.Ioi s, g ζ) =ᶠ[Filter.atTop]
      fun s : ℝ ↦ ∫ ζ in Set.Ioi (1 : ℝ), (Set.Ioi s).indicator g ζ := by
    filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with s hs
    rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi hs)]
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∫ _ : ℝ in Set.Ioi (1 : ℝ), (0 : ℝ) by simp]
  exact tendsto_integral_filter_of_dominated_convergence (F := fun s ζ ↦ (Set.Ioi s).indicator g ζ)
    (fun ζ ↦ ‖g ζ‖)
    (Eventually.of_forall fun _ ↦ hg1.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
    hg1.norm
    (Eventually.of_forall fun ζ ↦ tendsto_const_nhds.congr' (by
      filter_upwards [Filter.Ici_mem_atTop ζ] with s hs
      exact (Set.indicator_of_notMem (not_lt.mpr hs) g).symm))

/-- Bochner integrability of $\zeta^{1/k - 1} f(\zeta)^{-1/k}$ on $(s, \infty)$ for $s > 0$. -/
lemma integrableOn_timeUpper_of_pos {k : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (ht : HasFiniteUpperTimeIntegral k f)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ζ : ℝ ↦ ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k))
      (Set.Ioi s) volume :=
  integrableOn_upperIntegrand_of_lintegral_lt_top hf ht hs

/-- Bochner integrability of $\zeta^{p/m - 1} f(\zeta)^{-1/m}$ on $(s, \infty)$ for $s > 0$. -/
lemma integrableOn_spaceUpper_of_pos {m : ℕ} {p : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (hsp : HasFiniteUpperSpaceIntegral m p f)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun ζ : ℝ ↦ ζ ^ (p / m - 1) / (f ζ) ^ ((1 : ℝ) / m))
      (Set.Ioi s) volume :=
  integrableOn_upperIntegrand_of_lintegral_lt_top hf hsp hs

/-- Nonnegativity of `kiguradzeTail` on $(0, \infty)$. -/
lemma kiguradzeTail_nonneg {k m : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) {s : ℝ} (hs : 0 < s) :
    0 ≤ kiguradzeTail k m p κ f s := by
  rw [kiguradzeTail_apply]
  refine add_nonneg (Real.rpow_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ hζ ↦
    upperIntegrand_nonneg hf _ _ (hs.trans (Set.mem_Ioi.mp hζ))) _)
    (setIntegral_nonneg measurableSet_Ioi fun _ hζ ↦
      upperIntegrand_nonneg hf _ _ (hs.trans (Set.mem_Ioi.mp hζ)))

/-- Antitonicity of `kiguradzeTail` on $(0, \infty)$ for $\varkappa > 0$. -/
lemma antitoneOn_kiguradzeTail {k m : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f) (hsp : HasFiniteUpperSpaceIntegral m p f) :
    AntitoneOn (kiguradzeTail k m p κ f) (Set.Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  have hs₁_pos : 0 < s₁ := Set.mem_Ioi.mp hs₁
  have hs₂_pos : 0 < s₂ := Set.mem_Ioi.mp hs₂
  have hsub : Set.Ioi s₂ ⊆ Set.Ioi s₁ := Set.Ioi_subset_Ioi hs
  have hnn1 := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi fun _ hζ ↦
    upperIntegrand_nonneg hf ((1 : ℝ) / k - 1) ((1 : ℝ) / k) (hs₁_pos.trans (Set.mem_Ioi.mp hζ))
  have hnn2 := ae_restrict_of_forall_mem (μ := volume) measurableSet_Ioi fun _ hζ ↦
    upperIntegrand_nonneg hf (p / m - 1) ((1 : ℝ) / m) (hs₁_pos.trans (Set.mem_Ioi.mp hζ))
  have hmono1 := setIntegral_mono_set (integrableOn_timeUpper_of_pos hf ht hs₁_pos) hnn1
    (Eventually.of_forall hsub)
  have hmono2 := setIntegral_mono_set (integrableOn_spaceUpper_of_pos hf hsp hs₁_pos) hnn2
    (Eventually.of_forall hsub)
  have hpos1 : 0 ≤ ∫ ζ in Set.Ioi s₂, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k) :=
    setIntegral_nonneg measurableSet_Ioi fun _ hζ ↦
      upperIntegrand_nonneg hf _ _ (hs₂_pos.trans (Set.mem_Ioi.mp hζ))
  rw [kiguradzeTail_apply, kiguradzeTail_apply]
  exact add_le_add (Real.rpow_le_rpow hpos1 hmono1 (one_div_pos.mpr hκ).le) hmono2

/-- Vanishing of `kiguradzeTail` at $+\infty$ for $\varkappa > 0$. -/
lemma tendsto_kiguradzeTail_atTop {k m : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (ht : HasFiniteUpperTimeIntegral k f) (hsp : HasFiniteUpperSpaceIntegral m p f) :
    Tendsto (kiguradzeTail k m p κ f) Filter.atTop (𝓝 0) := by
  have hκ_inv : 0 < 1 / κ := one_div_pos.mpr hκ
  have hrpow : Tendsto (fun s : ℝ ↦
      (∫ ζ in Set.Ioi s, ζ ^ ((1 : ℝ) / k - 1) / (f ζ) ^ ((1 : ℝ) / k)) ^ (1 / κ))
      Filter.atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hκ_inv.ne'] using
      (tendsto_upperIntegral_atTop hf ht).rpow_const (Or.inr hκ_inv.le)
  simpa only [kiguradzeTail_def, add_zero] using hrpow.add (tendsto_upperIntegral_atTop hf hsp)

/-- The scaled cylinder nonlinear energy functional
$E(r) = \int_{Q_r^\varkappa} f(|u(x, t)|) \, dx \, dt$. -/
noncomputable def cylinderEnergy (n : ℕ) (κ : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z in scaledCylinder n r κ, f |u z|

lemma cylinderEnergy_def (n : ℕ) (κ : ℝ) (f : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    cylinderEnergy n κ f u = fun r ↦ ∫ z in scaledCylinder n r κ, f |u z| := by rfl

lemma cylinderEnergy_apply (n : ℕ) (κ : ℝ) (f : ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) (r : ℝ) :
    cylinderEnergy n κ f u r = ∫ z in scaledCylinder n r κ, f |u z| := by rfl

/-- Nonnegativity of `cylinderEnergy` for an admissible nonlinearity $f$. -/
lemma cylinderEnergy_nonneg {n : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (hf : IsAdmissibleNonlinearity p f) (r : ℝ) :
    0 ≤ cylinderEnergy n κ f u r :=
  setIntegral_nonneg (measurableSet_scaledCylinder n r κ) fun z _ ↦ hf.nonneg (abs_nonneg (u z))

/-- Set-difference additivity of `cylinderEnergy` for $0 < r_1 \le r_2$ and
$\varkappa > 0$. -/
lemma cylinderEnergy_sub_eq_setIntegral_sdiff {n : ℕ} {κ r₁ r₂ : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hκ : 0 < κ) :
    cylinderEnergy n κ f u r₂ - cylinderEnergy n κ f u r₁ =
      ∫ z in scaledCylinder n r₂ κ \ scaledCylinder n r₁ κ, f |u z| :=
  (setIntegral_sdiff (measurableSet_scaledCylinder n r₁ κ)
    (huf.integrableOn_scaledCylinder r₂ κ)
    (scaledCylinder_subset_scaledCylinder hr hr₁ hκ)).symm

/-- Monotonicity of `cylinderEnergy` in $r$ for $0 < r_1 \le r_2$ and
$\varkappa > 0$. -/
lemma cylinderEnergy_mono {n : ℕ} {p κ r₁ r₂ : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hκ : 0 < κ) :
    cylinderEnergy n κ f u r₁ ≤ cylinderEnergy n κ f u r₂ := by
  rw [← sub_nonneg, cylinderEnergy_sub_eq_setIntegral_sdiff huf hr₁ hr hκ]
  exact setIntegral_nonneg
    ((measurableSet_scaledCylinder n r₂ κ).diff (measurableSet_scaledCylinder n r₁ κ))
    fun z _ ↦ hf.nonneg (abs_nonneg (u z))

/-- If $E(r) \le 0$ for an admissible nonlinearity $f$, then $u = 0$ a.e. on $Q_r^\varkappa$. -/
lemma ae_eq_zero_on_scaledCylinder_of_cylinderEnergy_le_zero {n : ℕ} {p κ r : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hf : IsAdmissibleNonlinearity p f) (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (hE : cylinderEnergy n κ f u r ≤ 0) :
    u =ᵐ[volume.restrict (scaledCylinder n r κ)] 0 := by
  have hE_eq : ∫ z in scaledCylinder n r κ, f |u z| = 0 :=
    le_antisymm hE (cylinderEnergy_nonneg hf r)
  have hf_zero : (fun z ↦ f |u z|) =ᵐ[volume.restrict (scaledCylinder n r κ)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z ↦ hf.nonneg (abs_nonneg (u z)))
      (huf.integrableOn_scaledCylinder r κ)).mp hE_eq
  filter_upwards [hf_zero] with z hz
  change u z = 0
  by_contra huz
  exact (hf.pos (abs_pos.mpr huz)).ne' hz

/-- If $\lim_{r \to \infty} E(r) = 0$ for some $\varkappa > 0$, then $u$ is trivial on
$\mathbb{R}_+^{n+1}$. -/
lemma isTrivialOnHalfSpace_of_tendsto_cylinderEnergy_zero {n : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (htend : Tendsto (cylinderEnergy n κ f u) Filter.atTop (𝓝 0)) :
    IsTrivialOnHalfSpace n u := by
  have hzero_r : ∀ r : ℝ, 0 < r → cylinderEnergy n κ f u r ≤ 0 := fun r hr ↦
    ge_of_tendsto htend (by
      filter_upwards [Filter.Ici_mem_atTop r] with s hs
      exact cylinderEnergy_mono hf huf hr hs hκ)
  rw [isTrivialOnHalfSpace_iff, Filter.EventuallyEq, iUnion_nat_scaledCylinder n,
    ae_restrict_iUnion_iff]; intro j
  let R : ℝ := max ((j : ℝ) + 1) (((j : ℝ) + 1) ^ (1 / κ))
  have hj_pos : 0 < (j : ℝ) + 1 := by positivity
  have hsub : scaledCylinder n ((j : ℝ) + 1) 1 ⊆ scaledCylinder n R κ := fun _ hz ↦ by
    rcases mem_scaledCylinder.mp hz with ⟨hz1, hz2_pos, hz2_lt⟩
    rw [Real.rpow_one] at hz2_lt
    refine mem_scaledCylinder.mpr ⟨hz1.trans_le (le_max_left _ _), hz2_pos, hz2_lt.trans_le ?_⟩
    calc
      (j : ℝ) + 1 = (((j : ℝ) + 1) ^ (1 / κ)) ^ κ := by
        rw [← Real.rpow_mul hj_pos.le, one_div_mul_cancel hκ.ne', Real.rpow_one]
      _ ≤ R ^ κ := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hκ.le
  exact ae_restrict_of_ae_restrict_of_subset hsub
    (ae_eq_zero_on_scaledCylinder_of_cylinderEnergy_le_zero hf huf
      (hzero_r R (hj_pos.trans_le (le_max_left _ _))))

/-- If $u$ is not trivial on $\mathbb{R}_+^{n+1}$, then for every $\varkappa > 0$ there exists
$R_0 > 0$ such that $E(r) > 0$ for all $r \ge R_0$. -/
lemma exists_cylinderEnergy_pos_of_not_isTrivialOnHalfSpace {n : ℕ} {p κ : ℝ} {f : ℝ → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hκ : 0 < κ) (hf : IsAdmissibleNonlinearity p f)
    (huf : MemLocLpHalfSpace n 1 (fun z ↦ f |u z|))
    (hnt : ¬ IsTrivialOnHalfSpace n u) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ r : ℝ, R₀ ≤ r → 0 < cylinderEnergy n κ f u r := by
  by_contra! hall
  refine hnt (isTrivialOnHalfSpace_of_tendsto_cylinderEnergy_zero hκ hf huf ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.Ioi_mem_atTop (0 : ℝ)] with r hr
  obtain ⟨s, hrs, hs_le⟩ := hall r (Set.mem_Ioi.mp hr)
  exact (le_antisymm ((cylinderEnergy_mono hf huf hr hrs hκ).trans hs_le)
    (cylinderEnergy_nonneg hf r)).symm

/-- Spatial Laplacian coefficient $a_\alpha(x, t, \zeta)$ of order $m = 2$ for the semilinear wave
inequality $u_{tt} - \Delta u \ge f(|u|)$. -/
def waveCoeff (n : ℕ) (α : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) × ℝ → ℝ → ℝ :=
  fun _ ζ ↦ if ∃ j : Fin n, α = Pi.single j 2 then ζ else 0

lemma waveCoeff_def (n : ℕ) (α : Fin n → ℕ) :
    waveCoeff n α = fun _ ζ ↦ if ∃ j : Fin n, α = Pi.single j 2 then ζ else 0 := by rfl

@[grind =]
lemma waveCoeff_apply (n : ℕ) (α : Fin n → ℕ) (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    waveCoeff n α z ζ = if ∃ j : Fin n, α = Pi.single j 2 then ζ else 0 := by rfl

@[simp, grind =]
lemma waveCoeff_single_two {n : ℕ} (j : Fin n) (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ) :
    waveCoeff n (Pi.single j 2) z ζ = ζ := by
  have hex : ∃ i : Fin n, (Pi.single j 2 : Fin n → ℕ) = Pi.single i 2 := ⟨j, rfl⟩
  rw [waveCoeff_apply]; simp [hex]

/-- `waveCoeff` is an admissible second-order Carathéodory operator with constants
$A = 1$ and $p = 1$. -/
lemma isAdmissibleOperator_waveCoeff (n : ℕ) : IsAdmissibleOperator n 2 1 1 (waveCoeff n) := by
  rw [isAdmissibleOperator_iff]; intro α _
  refine ⟨fun _ ↦ aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ ?_,
    Eventually.of_forall fun _ ζ ↦ ?_⟩
  · by_cases h : ∃ j : Fin n, α = Pi.single j 2 <;>
      simp [waveCoeff_def, h, continuous_id', continuous_const]
  · rw [one_mul, Real.rpow_one, waveCoeff_apply]
    by_cases h : ∃ j : Fin n, α = Pi.single j 2 <;> simp [h]

/-- Summing `waveCoeff` over $|\alpha| = 2$ collapses to
$\sum_{j=1}^n \zeta \, \partial_{x_j}^2 \varphi(z)$. -/
lemma sum_multiIndexFinset_waveCoeff {n : ℕ} (z : EuclideanSpace ℝ (Fin n) × ℝ) (ζ : ℝ)
    (φ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ) :
    ∑ α ∈ multiIndexFinset n 2,
        (-1 : ℝ) ^ 2 * waveCoeff n α z ζ * spatialMultiDeriv α φ z =
      ∑ j : Fin n, ζ * spatialMultiDeriv (Pi.single j 2) φ z := by
  classical
  have hsub : (Finset.univ.image fun j : Fin n ↦ (Pi.single j 2 : Fin n → ℕ)) ⊆
      multiIndexFinset n 2 := fun α hα ↦ by
    rcases Finset.mem_image.mp hα with ⟨j, _, rfl⟩; exact single_mem_multiIndexFinset j 2
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [waveCoeff_single_two]; ring
    · intro i _ j _ hij; by_contra hne; have hval := congr_fun hij i; simp [hne] at hval
  · intro α _ hnot
    have hno : ¬ ∃ j : Fin n, α = Pi.single j 2 := fun ⟨j, hj⟩ ↦
      hnot (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [waveCoeff_apply, hno]

/-- Convergence of the upper wave integral
$\int_1^\infty (f(\zeta) \zeta)^{-1/2} \, d\zeta < \infty$. -/
def HasFiniteWaveUpperIntegral (f : ℝ → ℝ) : Prop :=
  (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal ((f ζ * ζ) ^ (-(1 / 2 : ℝ)))) < ⊤

lemma hasFiniteWaveUpperIntegral_def (f : ℝ → ℝ) : HasFiniteWaveUpperIntegral f =
    ((∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal ((f ζ * ζ) ^ (-(1 / 2 : ℝ)))) < ⊤) := by rfl

@[simp, grind =] lemma hasFiniteWaveUpperIntegral_iff {f : ℝ → ℝ} : HasFiniteWaveUpperIntegral f ↔
    (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal ((f ζ * ζ) ^ (-(1 / 2 : ℝ)))) < ⊤ := by rfl

/-- Equivalence between `HasFiniteWaveUpperIntegral` and the $k = m = 2$, $p = 1$ specialization of
`HasFiniteUpperTimeIntegral` and `HasFiniteUpperSpaceIntegral` when $f \ge 0$ on $(1, \infty)$. -/
lemma hasFiniteWaveUpperIntegral_iff_time_and_space {f : ℝ → ℝ} (hf : ∀ ζ : ℝ, 1 < ζ → 0 ≤ f ζ) :
    HasFiniteWaveUpperIntegral f ↔
      HasFiniteUpperTimeIntegral 2 f ∧ HasFiniteUpperSpaceIntegral 2 1 f := by
  have hlint : (∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal ((f ζ * ζ) ^ (-(1 / 2 : ℝ)))) =
      ∫⁻ ζ in Set.Ioi (1 : ℝ), ENNReal.ofReal (ζ ^ ((1 : ℝ) / 2 - 1) / (f ζ) ^ ((1 : ℝ) / 2)) :=
    setLIntegral_congr_fun measurableSet_Ioi fun ζ hζ ↦ by
      have hζ1 : 1 < ζ := Set.mem_Ioi.mp hζ
      have hf_nn : 0 ≤ f ζ := hf ζ hζ1
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num,
        Real.mul_rpow hf_nn (zero_lt_one.trans hζ1).le, Real.rpow_neg hf_nn, mul_comm,
        ← div_eq_mul_inv]
  simp only [hasFiniteWaveUpperIntegral_iff, hasFiniteUpperTimeIntegral_iff,
    hasFiniteUpperSpaceIntegral_iff, Nat.cast_ofNat, hlint, and_self]

/-- Divergence of the lower Kato-type wave integral
$\int_0^1 f(r) \, r^{-(2 + 2 / (n - 1))} \, dr = \infty$. -/
def HasInfiniteWaveLowerIntegral (n : ℕ) (f : ℝ → ℝ) : Prop :=
  (∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (f r / r ^ (2 + 2 / ((n : ℝ) - 1)))) = ⊤

lemma hasInfiniteWaveLowerIntegral_def (n : ℕ) (f : ℝ → ℝ) :
    HasInfiniteWaveLowerIntegral n f = ((∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (f r / r ^ (2 + 2 / ((n : ℝ) - 1)))) = ⊤) := by rfl

@[simp, grind =] lemma hasInfiniteWaveLowerIntegral_iff {n : ℕ} {f : ℝ → ℝ} :
    HasInfiniteWaveLowerIntegral n f ↔ (∫⁻ r in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (f r / r ^ (2 + 2 / ((n : ℝ) - 1)))) = ⊤ := by rfl

/-- For $n \ge 2$, `criticalExponent n 2 2 1` equals $1 + 2 / (n - 1)$. -/
lemma criticalExponent_wave {n : ℕ} (hn : 2 ≤ n) :
    criticalExponent n 2 2 1 = 1 + 2 / ((n : ℝ) - 1) := by
  have hden : (n : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
  rw [criticalExponent_def]; push_cast
  rw [show (n : ℝ) - (1 - 1 / 2) * 2 = (n : ℝ) - 1 by ring, div_eq_iff hden]
  field_simp [hden]; ring

/-- For $n \ge 2$, `HasInfiniteWaveLowerIntegral n f` is equivalent to
`HasInfiniteLowerIntegral (criticalExponent n 2 2 1) f`. -/
lemma hasInfiniteWaveLowerIntegral_iff_critical {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ} :
    HasInfiniteWaveLowerIntegral n f ↔ HasInfiniteLowerIntegral (criticalExponent n 2 2 1) f := by
  have h1 : 1 + criticalExponent n 2 2 1 = 2 + 2 / ((n : ℝ) - 1) := by
    rw [criticalExponent_wave hn]; ring
  rw [hasInfiniteWaveLowerIntegral_iff, hasInfiniteLowerIntegral_iff, h1]

/-- Critical logarithmic nonlinearity
$f(\zeta) = \zeta^{p + m / n} \log^\mu(e + 1 / \zeta)$ for $\zeta > 0$, extended by $0$ on
$(-\infty, 0]$. -/
noncomputable def criticalLogNonlinearity (n m : ℕ) (p μ : ℝ) (ζ : ℝ) : ℝ :=
  if 0 < ζ then ζ ^ (p + (m : ℝ) / n) * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ else 0

lemma criticalLogNonlinearity_def (n m : ℕ) (p μ : ℝ) : criticalLogNonlinearity n m p μ =
    fun ζ ↦ if 0 < ζ then ζ ^ (p + (m : ℝ) / n) * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ else 0 :=
  by rfl

lemma criticalLogNonlinearity_apply (n m : ℕ) (p μ ζ : ℝ) : criticalLogNonlinearity n m p μ ζ =
    if 0 < ζ then ζ ^ (p + (m : ℝ) / n) * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ else 0 := by rfl

/-- Evaluation of `criticalLogNonlinearity` on $(0, \infty)$. -/
lemma criticalLogNonlinearity_of_pos {n m : ℕ} {p μ ζ : ℝ} (hζ : 0 < ζ) :
    criticalLogNonlinearity n m p μ ζ =
      ζ ^ (p + (m : ℝ) / n) * (Real.log (Real.exp 1 + 1 / ζ)) ^ μ := by
  simp [criticalLogNonlinearity, hζ]

/-- Vanishing of `criticalLogNonlinearity` on $(-\infty, 0]$. -/
lemma criticalLogNonlinearity_of_nonpos {n m : ℕ} {p μ ζ : ℝ} (hζ : ζ ≤ 0) :
    criticalLogNonlinearity n m p μ ζ = 0 := by simp [criticalLogNonlinearity, not_lt.mpr hζ]

@[simp, grind =] lemma criticalLogNonlinearity_zero (n m : ℕ) (p μ : ℝ) :
    criticalLogNonlinearity n m p μ 0 = 0 := by simp [criticalLogNonlinearity]

/-- Strict positivity of `criticalLogNonlinearity` for $\zeta > 0$. -/
lemma criticalLogNonlinearity_pos {n m : ℕ} {p μ ζ : ℝ} (hζ : 0 < ζ) :
    0 < criticalLogNonlinearity n m p μ ζ := by
  rw [criticalLogNonlinearity_of_pos hζ]
  have hlog_gt : 1 < Real.log (Real.exp 1 + 1 / ζ) := by
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 1) (lt_add_of_pos_right _ (one_div_pos.mpr hζ))
  exact mul_pos (Real.rpow_pos_of_pos hζ _) (Real.rpow_pos_of_pos (zero_lt_one.trans hlog_gt) _)

end BlowUpFunctionals

end Papers.arxiv_2309_00574
