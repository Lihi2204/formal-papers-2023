module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas L. Athey, Daniel J. Tward, Ulrich
   Mueller, Laurent Younes, Joshua T. Vogelstein, Michael I. Miller, "Preserving Derivative
   Information while Transforming Neuronal Curves", arXiv:2303.09649 (v2),
   https://arxiv.org/abs/2303.09649. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09649.FirstOrderSpline

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact

/-!
# Comparable Error Bounds for Zeroth and First Order Neuronal Curve Mapping

This module formalizes Proposition 2 (`[Comparable Bounds for Zeroth and First Order Mapping]`,
`\label{eq:compare0}` and `\label{eq:compare1}` in `2-erroranalysis.tex`, and
`\label{sup-eq:compare0}` and `\label{sup-eq:compare1}` in `supplement.tex`) of Athey et al.,
*Preserving Derivative Information while Transforming Neuronal Curves* (`arXiv:2303.09649v2`),
in full **continuous, piecewise $C^4$** generality (`IsPiecewiseC4`) together with its global
$C^4$ specialization and simultaneous exact attainment witness (`supplement.tex`, line 257).

## Main declarations

- `Papers.arxiv_2303_09649.IsPiecewiseC4`,
  `Papers.arxiv_2303_09649.isPiecewiseC4_of_contDiffOn`,
  `Papers.arxiv_2303_09649.isPiecewiseC4_of_contDiff`,
  `Papers.arxiv_2303_09649.IsPiecewiseLinear.isPiecewiseC4`
- `Papers.arxiv_2303_09649.maxPiecewiseCoordFourthDeriv`,
  `Papers.arxiv_2303_09649.maxPiecewiseKnotCoordDeriv`,
  `Papers.arxiv_2303_09649.comparablePiecewiseZerothOrderBound`,
  `Papers.arxiv_2303_09649.comparablePiecewiseFirstOrderBound`
- `Papers.arxiv_2303_09649.comparablePiecewiseFirstOrder_le_zerothOrder`,
  `Papers.arxiv_2303_09649.norm_sub_zerothOrderSpline_le_piecewiseBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_zerothOrderSpline_le_piecewiseBound`,
  `Papers.arxiv_2303_09649.norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound`,
  `Papers.arxiv_2303_09649.comparablePiecewiseBounds_of_diff3`,
  `Papers.arxiv_2303_09649.exists_nonsmooth_piecewiseC4_comparableBounds_witness`
- `Papers.arxiv_2303_09649.maxCoordFourthDeriv`,
  `Papers.arxiv_2303_09649.maxKnotCoordDeriv`,
  `Papers.arxiv_2303_09649.comparableZerothOrderBound`,
  `Papers.arxiv_2303_09649.comparableFirstOrderBound`,
  `Papers.arxiv_2303_09649.comparableFirstOrderBound_le_comparableZerothOrderBound`,
  `Papers.arxiv_2303_09649.norm_sub_zerothOrderSpline_le_comparableZerothOrderBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_zerothOrderSpline_le_comparableZerothOrderBound`,
  `Papers.arxiv_2303_09649.norm_sub_firstOrderSpline_le_comparableFirstOrderBound`,
  `Papers.arxiv_2303_09649.csSup_norm_sub_firstOrderSpline_le_comparableFirstOrderBound`,
  `Papers.arxiv_2303_09649.comparableBounds_of_diff3`
- `Papers.arxiv_2303_09649.comparableBoundsWitnessCurve`,
  `Papers.arxiv_2303_09649.exists_curve_achieving_comparableBounds_exactly`
-/

public section

open Filter Function PaperLib Polynomial Set Topology
open scoped ContDiff Manifold Polynomial Topology

namespace Papers.arxiv_2303_09649

/-! ### 1. Continuous, Piecewise $C^4$ Curves -/

/-- A curve $c : \mathbb{R} \to \mathbb{R}^3$ is a continuous, piecewise $C^4$ curve on $[a, b]$
with knots $s : \mathrm{Fin}\ (N + 2) \to \mathbb{R}$ (`2-erroranalysis.tex` line 34,
`supplement.tex` line 163) if $s$ is a strict interval subdivision of $[a, b]$, $c$ is continuous
on $[a, b]$, and $c$ is $C^4$ on every closed panel $[s(i), s(i+1)]$. -/
def IsPiecewiseC4 {N : ℕ} (s : Fin (N + 2) → ℝ) (a b : ℝ) (c : ℝ → Vec3) : Prop :=
  Order.IsStrictIntervalSubdivision s a b ∧
    ContinuousOn c (Set.Icc a b) ∧
    ∀ i : Fin (N + 1), ContDiffOn ℝ 4 c (Set.Icc (s i.castSucc) (s i.succ))

/-- Definitional expansion of `IsPiecewiseC4`. -/
theorem isPiecewiseC4_def {N : ℕ} (s : Fin (N + 2) → ℝ) (a b : ℝ) (c : ℝ → Vec3) :
    IsPiecewiseC4 s a b c =
      (Order.IsStrictIntervalSubdivision s a b ∧
        ContinuousOn c (Set.Icc a b) ∧
        ∀ i : Fin (N + 1), ContDiffOn ℝ 4 c (Set.Icc (s i.castSucc) (s i.succ))) := by
  rfl

@[simp, grind =]
theorem isPiecewiseC4_iff {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} :
    IsPiecewiseC4 s a b c ↔
      Order.IsStrictIntervalSubdivision s a b ∧
        ContinuousOn c (Set.Icc a b) ∧
        ∀ i : Fin (N + 1), ContDiffOn ℝ 4 c (Set.Icc (s i.castSucc) (s i.succ)) :=
  Iff.rfl

/-- Any curve $c$ that is $C^4$ on $[a, b]$ is continuous and piecewise $C^4$ on every strict knot
subdivision of $[a, b]$. -/
theorem isPiecewiseC4_of_contDiffOn {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiffOn ℝ 4 c (Set.Icc a b)) :
    IsPiecewiseC4 s a b c :=
  ⟨hs, hc.continuousOn, fun i ↦
    hc.mono (Set.Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
      (hs.isIntervalSubdivision.mem_Icc i.succ).2)⟩

/-- Any globally $C^4$ curve $c : \mathbb{R} \to \mathbb{R}^3$ is continuous and piecewise $C^4$ on
every strict knot subdivision of $[a, b]$. -/
theorem isPiecewiseC4_of_contDiff {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) :
    IsPiecewiseC4 s a b c :=
  isPiecewiseC4_of_contDiffOn hs hc.contDiffOn

/-- Every piecewise-linear curve on $[a, b]$ with knots $s$ is continuous and piecewise $C^4$
(being affine, hence $C^\infty$, on each closed panel). -/
theorem IsPiecewiseLinear.isPiecewiseC4 {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3}
    (hc : IsPiecewiseLinear s a b c) : IsPiecewiseC4 s a b c := by
  have hcont : ContinuousOn c (Set.Icc a b) := by
    refine (TauCeti.continuous_polygonalInterp hc.1.strictMono (c ∘ s)).continuousOn.congr ?_
    intro t ht
    rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
      Set.mem_iUnion] at ht
    obtain ⟨i, hi⟩ := ht
    rw [hc.2 i t hi, TauCeti.polygonalInterp_eq_secantAffineMap hc.1.strictMono (c ∘ s) i hi]
  refine ⟨hc.1, hcont, fun i ↦ ?_⟩
  have haff : ContDiff ℝ 4 (fun t : ℝ ↦ TauCeti.secantAffineMap s (c ∘ s) i t) := by
    have hfun : (fun t : ℝ ↦ TauCeti.secantAffineMap s (c ∘ s) i t) =
        fun t : ℝ ↦ c (s i.castSucc) +
          ((s i.succ - s i.castSucc)⁻¹ * (t - s i.castSucc)) •
            (c (s i.succ) - c (s i.castSucc)) := by
      funext t
      exact TauCeti.secantAffineMap_apply s (c ∘ s) i t
    rw [hfun]
    exact contDiff_const.add
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).smul contDiff_const)
  exact haff.contDiffOn.congr fun t ht ↦ hc.2 i t ht

/-! ### 2. Piecewise Derivative Suprema and Proposition 2 in Full Piecewise $C^4$ Generality -/

/-- Maximum fourth within-panel derivative across all panels $i \in \mathrm{Fin}\ (N + 1)$,
all coordinates $j \in \{0, 1, 2\}$, and all $t \in [s(i), s(i+1)]$:
$\max_{i,\, j,\, t \in [s(i), s(i+1)]} |\partial_{t, [s(i), s(i+1)]}^{(4)} f^j(t)|$. -/
noncomputable def maxPiecewiseCoordFourthDeriv {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Finset.univ : Finset (Fin (N + 1) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
    sSup ((fun t ↦
      |iteratedDerivWithin 4 (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ)) t|) ''
      Set.Icc (s p.1.castSucc) (s p.1.succ))

/-- Definitional expansion of `maxPiecewiseCoordFourthDeriv`. -/
theorem maxPiecewiseCoordFourthDeriv_def {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    maxPiecewiseCoordFourthDeriv s f =
      (Finset.univ : Finset (Fin (N + 1) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
        sSup ((fun t ↦
          |iteratedDerivWithin 4 (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ)) t|) ''
          Set.Icc (s p.1.castSucc) (s p.1.succ)) := by
  rfl

/-- Under `StrictMono s`, `maxPiecewiseCoordFourthDeriv s f` is nonnegative. -/
theorem maxPiecewiseCoordFourthDeriv_nonneg {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : StrictMono s)
    (f : ℝ → Vec3) : 0 ≤ maxPiecewiseCoordFourthDeriv s f := by
  have hle : s (0 : Fin (N + 1)).castSucc ≤ s (0 : Fin (N + 1)).succ :=
    (hs (0 : Fin (N + 1)).castSucc_lt_succ).le
  have h0 : 0 ≤ sSup ((fun t ↦
      |iteratedDerivWithin 4 (fun u ↦ f u 0)
        (Set.Icc (s (0 : Fin (N + 1)).castSucc) (s (0 : Fin (N + 1)).succ)) t|) ''
      Set.Icc (s (0 : Fin (N + 1)).castSucc) (s (0 : Fin (N + 1)).succ)) :=
    Real.sSup_nonneg' ⟨_, ⟨s (0 : Fin (N + 1)).castSucc, left_mem_Icc.mpr hle, rfl⟩, abs_nonneg _⟩
  exact h0.trans (Finset.le_sup'
    (fun p : Fin (N + 1) × Fin 3 ↦ sSup ((fun t ↦
      |iteratedDerivWithin 4 (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ)) t|) ''
      Set.Icc (s p.1.castSucc) (s p.1.succ)))
    (Finset.mem_univ ((0 : Fin (N + 1)), (0 : Fin 3))))

/-- Maximum one-sided $k$-th knot derivative across all panels $i \in \mathrm{Fin}\ (N + 1)$,
both panel endpoints $s(i)$ and $s(i+1)$, and all coordinates $j \in \{0, 1, 2\}$. -/
noncomputable def maxPiecewiseKnotCoordDeriv (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Finset.univ : Finset (Fin (N + 1) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
    max
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.castSucc)|
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.succ)|

/-- Definitional expansion of `maxPiecewiseKnotCoordDeriv`. -/
theorem maxPiecewiseKnotCoordDeriv_def (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    maxPiecewiseKnotCoordDeriv k s f =
      (Finset.univ : Finset (Fin (N + 1) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
        max
          |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
            (s p.1.castSucc)|
          |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
            (s p.1.succ)| := by
  rfl

/-- Left-endpoint within-panel $k$-th derivative bound by `maxPiecewiseKnotCoordDeriv`. -/
theorem abs_iteratedDerivWithin_left_le_maxPiecewiseKnotCoordDeriv (k : ℕ) {N : ℕ}
    (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) (i : Fin (N + 1)) (j : Fin 3) :
    |iteratedDerivWithin k (fun u ↦ f u j) (Set.Icc (s i.castSucc) (s i.succ)) (s i.castSucc)| ≤
      maxPiecewiseKnotCoordDeriv k s f :=
  (le_max_left _ _).trans (Finset.le_sup' (f := fun p : Fin (N + 1) × Fin 3 ↦
    max
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.castSucc)|
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.succ)|)
    (Finset.mem_univ (i, j)))

/-- Right-endpoint within-panel $k$-th derivative bound by `maxPiecewiseKnotCoordDeriv`. -/
theorem abs_iteratedDerivWithin_right_le_maxPiecewiseKnotCoordDeriv (k : ℕ) {N : ℕ}
    (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) (i : Fin (N + 1)) (j : Fin 3) :
    |iteratedDerivWithin k (fun u ↦ f u j) (Set.Icc (s i.castSucc) (s i.succ)) (s i.succ)| ≤
      maxPiecewiseKnotCoordDeriv k s f :=
  (le_max_right _ _).trans (Finset.le_sup' (f := fun p : Fin (N + 1) × Fin 3 ↦
    max
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.castSucc)|
      |iteratedDerivWithin k (fun u ↦ f u p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ))
        (s p.1.succ)|)
    (Finset.mem_univ (i, j)))

/-- `maxPiecewiseKnotCoordDeriv k s f` is always nonnegative. -/
theorem maxPiecewiseKnotCoordDeriv_nonneg (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    0 ≤ maxPiecewiseKnotCoordDeriv k s f :=
  (abs_nonneg _).trans (abs_iteratedDerivWithin_left_le_maxPiecewiseKnotCoordDeriv k s f 0 0)

/-- The Proposition 2 zeroth-order mapping error bound (RHS of Eq. (3), `\label{eq:compare0}` and
`\label{sup-eq:compare0}`) for a continuous, piecewise $C^4$ curve. -/
noncomputable def comparablePiecewiseZerothOrderBound {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Real.sqrt 3 / 4) * maxPiecewiseCoordFourthDeriv s f * (maxKnotSpacing s / 2) ^ 4 +
    (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxPiecewiseKnotCoordDeriv 3 s f *
      (maxKnotSpacing s / 2) +
    (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxPiecewiseKnotCoordDeriv 2 s f

/-- Definitional expansion of `comparablePiecewiseZerothOrderBound`. -/
theorem comparablePiecewiseZerothOrderBound_def {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    comparablePiecewiseZerothOrderBound s f =
      (Real.sqrt 3 / 4) * maxPiecewiseCoordFourthDeriv s f * (maxKnotSpacing s / 2) ^ 4 +
        (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxPiecewiseKnotCoordDeriv 3 s f *
          (maxKnotSpacing s / 2) +
        (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxPiecewiseKnotCoordDeriv 2 s f := by
  rfl

/-- The Proposition 2 first-order mapping error bound (RHS of Eq. (4), `\label{eq:compare1}` and
`\label{sup-eq:compare1}`) for a continuous, piecewise $C^4$ curve. -/
noncomputable def comparablePiecewiseFirstOrderBound {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Real.sqrt 3 / (Nat.factorial 4 : ℝ)) * maxPiecewiseCoordFourthDeriv s f *
    (maxKnotSpacing s / 2) ^ 4

/-- Definitional expansion of `comparablePiecewiseFirstOrderBound`. -/
theorem comparablePiecewiseFirstOrderBound_def {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    comparablePiecewiseFirstOrderBound s f =
      (Real.sqrt 3 / (Nat.factorial 4 : ℝ)) * maxPiecewiseCoordFourthDeriv s f *
        (maxKnotSpacing s / 2) ^ 4 := by
  rfl

/-- **Proposition 2 Tightness Comparison (Piecewise $C^4$ version, `2-erroranalysis.tex` line 51,
`supplement.tex` line 180)**: the first-order bound (4) is unconditionally tighter ($\le$) than
the zeroth-order bound (3). -/
theorem comparablePiecewiseFirstOrder_le_zerothOrder {N : ℕ}
    {s : Fin (N + 2) → ℝ} (hs : StrictMono s) (f : ℝ → Vec3) :
    comparablePiecewiseFirstOrderBound s f ≤ comparablePiecewiseZerothOrderBound s f := by
  rw [comparablePiecewiseFirstOrderBound_def, comparablePiecewiseZerothOrderBound_def]
  have hM₄ : 0 ≤ maxPiecewiseCoordFourthDeriv s f := maxPiecewiseCoordFourthDeriv_nonneg hs f
  have hK₃ : 0 ≤ maxPiecewiseKnotCoordDeriv 3 s f := maxPiecewiseKnotCoordDeriv_nonneg 3 s f
  have hK₂ : 0 ≤ maxPiecewiseKnotCoordDeriv 2 s f := maxPiecewiseKnotCoordDeriv_nonneg 2 s f
  have hδ : 0 ≤ maxKnotSpacing s / 2 := div_nonneg (maxKnotSpacing_nonneg s) zero_le_two
  have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact]
  have hterm1 : (Real.sqrt 3 / 24) * maxPiecewiseCoordFourthDeriv s f * (maxKnotSpacing s / 2) ^ 4 ≤
      (Real.sqrt 3 / 4) * maxPiecewiseCoordFourthDeriv s f * (maxKnotSpacing s / 2) ^ 4 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM₄) (pow_nonneg hδ 4)
    linarith
  have hterm2 : 0 ≤ (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 *
      maxPiecewiseKnotCoordDeriv 3 s f * (maxKnotSpacing s / 2) := by positivity
  have hterm3 : 0 ≤ (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 *
      maxPiecewiseKnotCoordDeriv 2 s f := by positivity
  linarith

private lemma abs_iteratedDerivWithin_four_le_maxPiecewiseCoordFourthDeriv {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsPiecewiseC4 s a b c) (hφ : ContDiff ℝ 4 φ)
    (i : Fin (N + 1)) (j : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (s i.castSucc) (s i.succ)) :
    |iteratedDerivWithin 4 (fun u ↦ (φ (c u)) j) (Set.Icc (s i.castSucc) (s i.succ)) t| ≤
      maxPiecewiseCoordFourthDeriv s (φ ∘ c) := by
  have hlt : s i.castSucc < s i.succ := hc.1.apply_castSucc_lt_succ i
  have huniq : UniqueDiffOn ℝ (Set.Icc (s i.castSucc) (s i.succ)) := uniqueDiffOn_Icc hlt
  have hcoord : ContDiffOn ℝ 4 (fun u ↦ (φ (c u)) j) (Set.Icc (s i.castSucc) (s i.succ)) :=
    (contDiff_vec3_coord j).comp_contDiffOn (hφ.comp_contDiffOn (hc.2.2 i))
  have hcont4 : ContinuousOn
      (fun u ↦ |iteratedDerivWithin 4 (fun v ↦ (φ (c v)) j)
        (Set.Icc (s i.castSucc) (s i.succ)) u|)
      (Set.Icc (s i.castSucc) (s i.succ)) :=
    (hcoord.continuousOn_iteratedDerivWithin le_rfl huniq).abs
  have hbdd : BddAbove ((fun u ↦
      |iteratedDerivWithin 4 (fun v ↦ (φ (c v)) j) (Set.Icc (s i.castSucc) (s i.succ)) u|) ''
      Set.Icc (s i.castSucc) (s i.succ)) :=
    (isCompact_Icc.image_of_continuousOn hcont4).bddAbove
  refine (le_csSup hbdd ⟨t, ht, rfl⟩).trans ?_
  exact Finset.le_sup'
    (fun p : Fin (N + 1) × Fin 3 ↦ sSup ((fun u ↦
      |iteratedDerivWithin 4 (fun v ↦ (φ (c v)) p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ)) u|) ''
      Set.Icc (s p.1.castSucc) (s p.1.succ)))
    (Finset.mem_univ (i, j))

/-- **Pointwise Proposition 2 Part 1 in Full Piecewise $C^4$ Generality (Eq. (3))**:
For any $C^4$ transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$, any continuous piecewise
$C^4$ curve $c : [a, b] \to \mathbb{R}^3$ with knots $s$, and any $t \in [a, b]$,
$\|(\phi \circ c)(t) - g_0(t)\| \le
  \mathrm{comparablePiecewiseZerothOrderBound}\ s\ (\phi \circ c)$. -/
theorem norm_sub_zerothOrderSpline_le_piecewiseBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsPiecewiseC4 s a b c) (hφ : ContDiff ℝ 4 φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖φ (c t) - zerothOrderSpline s φ c t‖ ≤ comparablePiecewiseZerothOrderBound s (φ ∘ c) := by
  rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [zerothOrderSpline_eq_panel hc.1.strictMono φ c i hi]
  set t₀ := s i.castSucc
  set t₁ := s i.succ
  have hlt : t₀ < t₁ := hc.1.apply_castSucc_lt_succ i
  set M₄ := maxPiecewiseCoordFourthDeriv s (φ ∘ c)
  set K₃ := maxPiecewiseKnotCoordDeriv 3 s (φ ∘ c)
  set K₂ := maxPiecewiseKnotCoordDeriv 2 s (φ ∘ c)
  set δ := maxKnotSpacing s
  have hM₄_nn : 0 ≤ M₄ := maxPiecewiseCoordFourthDeriv_nonneg hc.1.strictMono (φ ∘ c)
  have hK₃_nn : 0 ≤ K₃ := maxPiecewiseKnotCoordDeriv_nonneg 3 s (φ ∘ c)
  have hK₂_nn : 0 ≤ K₂ := maxPiecewiseKnotCoordDeriv_nonneg 2 s (φ ∘ c)
  have hδ_nn : 0 ≤ δ / 2 := div_nonneg (maxKnotSpacing_nonneg s) zero_le_two
  have hdt_nn : 0 ≤ (t₁ - t₀) / 2 := div_nonneg (sub_nonneg.mpr hlt.le) zero_le_two
  have hdt_le : (t₁ - t₀) / 2 ≤ δ / 2 :=
    div_le_div_of_nonneg_right (sub_le_maxKnotSpacing hc.1.strictMono i) zero_le_two
  let B : ℝ := (1 / 4 : ℝ) * M₄ * (δ / 2) ^ 4 +
    (1 / 2 : ℝ) * (δ / 2) ^ 2 * K₃ * (δ / 2) +
    (1 / 2 : ℝ) * (δ / 2) ^ 2 * K₂
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hcoord : ∀ j : Fin 3, |((φ (c t) - zerothOrderPanelSpline s φ c i t) j)| ≤ B := by
    intro j
    let hj : ℝ → ℝ := fun u ↦ (φ (c u)) j
    have hhj_on : ContDiffOn ℝ 4 hj (Set.Icc t₀ t₁) :=
      (contDiff_vec3_coord j).comp_contDiffOn (hφ.comp_contDiffOn (hc.2.2 i))
    have h1d := abs_sub_linearInterp_le_c4_bound (h := hj) (M₄ := M₄) (K₃ := K₃) (K₂ := K₂)
      hlt hhj_on
      (fun u hu ↦ abs_iteratedDerivWithin_four_le_maxPiecewiseCoordFourthDeriv hc hφ i j hu)
      (abs_iteratedDerivWithin_left_le_maxPiecewiseKnotCoordDeriv 3 s (φ ∘ c) i j)
      (abs_iteratedDerivWithin_right_le_maxPiecewiseKnotCoordDeriv 3 s (φ ∘ c) i j)
      (abs_iteratedDerivWithin_left_le_maxPiecewiseKnotCoordDeriv 2 s (φ ∘ c) i j)
      (abs_iteratedDerivWithin_right_le_maxPiecewiseKnotCoordDeriv 2 s (φ ∘ c) i j)
      hi
    have heval : (φ (c t) - zerothOrderPanelSpline s φ c i t) j =
        hj t - (hj t₀ + (t₁ - t₀)⁻¹ * (t - t₀) * (hj t₁ - hj t₀)) := by
      simp [zerothOrderPanelSpline_apply, hj, t₀, t₁]
    rw [heval]
    refine h1d.trans ?_
    dsimp [B]
    have hp4 : ((t₁ - t₀) / 2) ^ 4 ≤ (δ / 2) ^ 4 := pow_le_pow_left₀ hdt_nn hdt_le 4
    have hp2 : ((t₁ - t₀) / 2) ^ 2 ≤ (δ / 2) ^ 2 := pow_le_pow_left₀ hdt_nn hdt_le 2
    have ht1 : (1 / 4 : ℝ) * M₄ * ((t₁ - t₀) / 2) ^ 4 ≤ (1 / 4 : ℝ) * M₄ * (δ / 2) ^ 4 :=
      mul_le_mul_of_nonneg_left hp4 (by positivity)
    have ht2 : (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * K₃ * ((t₁ - t₀) / 2) ≤
        (1 / 2 : ℝ) * (δ / 2) ^ 2 * K₃ * (δ / 2) := by
      refine mul_le_mul ?_ hdt_le hdt_nn (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hK₃_nn
    have ht3 : (1 / 2 : ℝ) * ((t₁ - t₀) / 2) ^ 2 * K₂ ≤ (1 / 2 : ℝ) * (δ / 2) ^ 2 * K₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp2 (by norm_num)) hK₂_nn
    linarith
  calc ‖φ (c t) - zerothOrderPanelSpline s φ c i t‖
      ≤ Real.sqrt 3 * B := norm_vec3_le_sqrt_three_mul_of_coord_le hB_nn hcoord
    _ = comparablePiecewiseZerothOrderBound s (φ ∘ c) := by
        dsimp [B, comparablePiecewiseZerothOrderBound, M₄, K₃, K₂, δ]
        ring

/-- **Proposition 2 Part 1 in Full Piecewise $C^4$ Generality (Eq. (3), `\label{eq:compare0}` and
`\label{sup-eq:compare0}`)**: supremum bound over $[a, b]$. -/
theorem csSup_norm_sub_zerothOrderSpline_le_piecewiseBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsPiecewiseC4 s a b c) (hφ : ContDiff ℝ 4 φ) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc a b) ≤
      comparablePiecewiseZerothOrderBound s (φ ∘ c) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hc.1.isIntervalSubdivision.le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_sub_zerothOrderSpline_le_piecewiseBound hc hφ ht

/-- **Pointwise Proposition 2 Part 2 in Full Piecewise $C^4$ Generality (Eq. (4))**:
For any $C^4$ transformation $\phi : \mathbb{R}^3 \to \mathbb{R}^3$, any continuous piecewise
$C^4$ curve $c : [a, b] \to \mathbb{R}^3$ with knots $s$, and any $t \in [a, b]$,
the one-sided cubic Hermite first-order spline $g_1$ (`piecewiseFirstOrderSpline`) satisfies
$\|(\phi \circ c)(t) - g_1(t)\| \le \mathrm{comparablePiecewiseFirstOrderBound}\ s\ (\phi \circ c)$.
-/
theorem norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsPiecewiseC4 s a b c) (hφ : ContDiff ℝ 4 φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖φ (c t) - piecewiseFirstOrderSpline s φ c t‖ ≤
      comparablePiecewiseFirstOrderBound s (φ ∘ c) := by
  rw [← hc.1.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
    Set.mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  rw [piecewiseFirstOrderSpline_eq_panel hc.1.strictMono φ c i hi]
  set t₀ := s i.castSucc
  set t₁ := s i.succ
  have hlt : t₀ < t₁ := hc.1.apply_castSucc_lt_succ i
  have huniq : UniqueDiffOn ℝ (Set.Icc t₀ t₁) := uniqueDiffOn_Icc hlt
  set M₄ := maxPiecewiseCoordFourthDeriv s (φ ∘ c)
  set δ := maxKnotSpacing s
  have hM₄_nn : 0 ≤ M₄ := maxPiecewiseCoordFourthDeriv_nonneg hc.1.strictMono (φ ∘ c)
  have hdt_nn : 0 ≤ t₁ - t₀ := sub_nonneg.mpr hlt.le
  have hdt_le : t₁ - t₀ ≤ δ := sub_le_maxKnotSpacing hc.1.strictMono i
  let B : ℝ := (1 / (Nat.factorial 4 : ℝ)) * M₄ * (δ / 2) ^ 4
  have hB_nn : 0 ≤ B := by
    dsimp [B]
    have hδ : 0 ≤ δ / 2 := div_nonneg (maxKnotSpacing_nonneg s) zero_le_two
    positivity
  have hcoord : ∀ j : Fin 3, |((φ (c t) - piecewiseFirstOrderPanelSpline s φ c i t) j)| ≤ B := by
    intro j
    let hj : ℝ → ℝ := fun u ↦ (φ (c u)) j
    have hhj_on : ContDiffOn ℝ 4 hj (Set.Icc t₀ t₁) :=
      (contDiff_vec3_coord j).comp_contDiffOn (hφ.comp_contDiffOn (hc.2.2 i))
    have hderiv_within : ∀ u ∈ Set.Icc t₀ t₁,
        derivWithin hj (Set.Icc t₀ t₁) u =
          (fderiv ℝ φ (c u) (derivWithin c (Set.Icc t₀ t₁) u)) j := by
      intro u hu
      have hdc : HasDerivWithinAt c (derivWithin c (Set.Icc t₀ t₁) u) (Set.Icc t₀ t₁) u :=
        ((hc.2.2 i).differentiableOn (by norm_num) u hu).hasDerivWithinAt
      have hdφ : HasFDerivAt φ (fderiv ℝ φ (c u)) (c u) :=
        (hφ.differentiable (by norm_num) (c u)).hasFDerivAt
      have hcomp : HasDerivWithinAt (φ ∘ c)
          (fderiv ℝ φ (c u) (derivWithin c (Set.Icc t₀ t₁) u)) (Set.Icc t₀ t₁) u :=
        hdφ.comp_hasDerivWithinAt u hdc
      have hcoord_d : HasDerivWithinAt hj
          ((fderiv ℝ φ (c u) (derivWithin c (Set.Icc t₀ t₁) u)) j) (Set.Icc t₀ t₁) u :=
        (PiLp.proj (p := 2) (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp_hasDerivWithinAt u hcomp
      exact hcoord_d.derivWithin (huniq u hu)
    have hherm := CubicSpline.abs_sub_eval_hermitePoly_le_max hlt hhj_on
      (fun u hu ↦ abs_iteratedDerivWithin_four_le_maxPiecewiseCoordFourthDeriv hc hφ i j hu) hi
    rw [hderiv_within t₀ (left_mem_Icc.mpr hlt.le),
      hderiv_within t₁ (right_mem_Icc.mpr hlt.le)] at hherm
    have heval : (φ (c t) - piecewiseFirstOrderPanelSpline s φ c i t) j =
        hj t - (CubicSpline.hermitePoly t₀ t₁ (hj t₀) (hj t₁)
          ((fderiv ℝ φ (c t₀) (derivWithin c (Set.Icc t₀ t₁) t₀)) j)
          ((fderiv ℝ φ (c t₁) (derivWithin c (Set.Icc t₀ t₁) t₁)) j)).eval t := by
      simp [piecewiseFirstOrderPanelSpline_def, oneSidedFirstOrderPanelSpline_def, hj, t₀, t₁]
    rw [heval]
    refine hherm.trans ?_
    dsimp [B]
    have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [hfact]
    have hp4 : (t₁ - t₀) ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hdt_nn hdt_le 4
    calc M₄ / 384 * (t₁ - t₀) ^ 4
        ≤ M₄ / 384 * δ ^ 4 := mul_le_mul_of_nonneg_left hp4 (by positivity)
      _ = 1 / 24 * M₄ * (δ / 2) ^ 4 := by ring
  calc ‖φ (c t) - piecewiseFirstOrderPanelSpline s φ c i t‖
      ≤ Real.sqrt 3 * B := norm_vec3_le_sqrt_three_mul_of_coord_le hB_nn hcoord
    _ = comparablePiecewiseFirstOrderBound s (φ ∘ c) := by
        dsimp [B, comparablePiecewiseFirstOrderBound, M₄, δ]
        ring

/-- **Proposition 2 Part 2 in Full Piecewise $C^4$ Generality (Eq. (4), `\label{eq:compare1}` and
`\label{sup-eq:compare1}`)**: supremum bound over $[a, b]$. -/
theorem csSup_norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hc : IsPiecewiseC4 s a b c) (hφ : ContDiff ℝ 4 φ) :
    sSup ((fun t ↦ ‖φ (c t) - piecewiseFirstOrderSpline s φ c t‖) '' Set.Icc a b) ≤
      comparablePiecewiseFirstOrderBound s (φ ∘ c) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hc.1.isIntervalSubdivision.le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound hc hφ ht

/-- **Proposition 2 in Full Piecewise $C^4$ Generality for a $C^4$ Self-Diffeomorphism
$\phi \in \mathrm{Diff}^4(\mathbb{R}^3)$**: combines Eq. (3), Eq. (4), and the tightness
inequality $\text{bound}_{(4)} \le \text{bound}_{(3)}$ for any continuous, piecewise $C^4$ curve
`c` and any `φ : Diff3 (4 : ℕ)`. -/
theorem comparablePiecewiseBounds_of_diff3 {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3}
    (hc : IsPiecewiseC4 s a b c) (φ : Diff3 (4 : ℕ)) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc a b) ≤
        comparablePiecewiseZerothOrderBound s (φ ∘ c) ∧
      sSup ((fun t ↦ ‖φ (c t) - piecewiseFirstOrderSpline s φ c t‖) '' Set.Icc a b) ≤
        comparablePiecewiseFirstOrderBound s (φ ∘ c) ∧
      comparablePiecewiseFirstOrderBound s (φ ∘ c) ≤
        comparablePiecewiseZerothOrderBound s (φ ∘ c) :=
  ⟨csSup_norm_sub_zerothOrderSpline_le_piecewiseBound hc (contDiff_of_diff3 φ),
    csSup_norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound hc (contDiff_of_diff3 φ),
    comparablePiecewiseFirstOrder_le_zerothOrder hc.1.strictMono (φ ∘ c)⟩

/-- Intended-domain non-vacuity witness for piecewise $C^4$ Proposition 2 on a genuinely
non-smooth curve: the L-shaped neuronal trace $c : [0, 2] \to \mathbb{R}^3$ with knots
$s = (0, 1, 2)$ and corner at $t = 1$ satisfies `IsPiecewiseC4 s 0 2 c` and
`¬ DifferentiableAt ℝ c 1`, and under the nonlinear $C^4$ diffeomorphism `quadraticShearDiff3 4`,
the Proposition 2 bounds hold with `zerothOrderSpline` incurring strictly positive error $1/4$
at $t = 1/2$. -/
theorem exists_nonsmooth_piecewiseC4_comparableBounds_witness :
    let s : Fin 3 → ℝ := ![0, 1, 2]
    let v : Fin 3 → Vec3 :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 1]]
    let c : ℝ → Vec3 := TauCeti.polygonalInterp s v
    let φ : Diff3 (4 : ℕ) := quadraticShearDiff3 (4 : ℕ)
    IsPiecewiseC4 s 0 2 c ∧
      ¬ DifferentiableAt ℝ c 1 ∧
      ‖φ (c (1 / 2 : ℝ)) - zerothOrderSpline s φ c (1 / 2 : ℝ)‖ = (1 / 4 : ℝ) ∧
      sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc 0 2) ≤
        comparablePiecewiseZerothOrderBound s (φ ∘ c) ∧
      sSup ((fun t ↦ ‖φ (c t) - piecewiseFirstOrderSpline s φ c t‖) '' Set.Icc 0 2) ≤
        comparablePiecewiseFirstOrderBound s (φ ∘ c) := by
  let s : Fin 3 → ℝ := ![0, 1, 2]
  let v : Fin 3 → Vec3 :=
    ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 1, 1]]
  let c : ℝ → Vec3 := TauCeti.polygonalInterp s v
  let φ : Diff3 (4 : ℕ) := quadraticShearDiff3 (4 : ℕ)
  have hs_mono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hs_sub : Order.IsStrictIntervalSubdivision s 0 2 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs_mono, rfl, rfl⟩
  have hcs : c ∘ s = v := funext fun j ↦ TauCeti.polygonalInterp_node hs_mono v j
  have hpl : IsPiecewiseLinear s 0 2 c :=
    ⟨hs_sub, fun i t ht ↦ by
      rw [hcs]
      exact TauCeti.polygonalInterp_eq_secantAffineMap hs_mono v i ht⟩
  have hpc4 : IsPiecewiseC4 s 0 2 c := hpl.isPiecewiseC4
  have hnot_diff : ¬ DifferentiableAt ℝ c 1 := by
    intro hdiff
    let g : ℝ → ℝ := fun t ↦ c t 1
    have hg_diff : DifferentiableAt ℝ g 1 :=
      ((contDiff_vec3_coord (n := 1) (1 : Fin 3)).differentiable one_ne_zero _).comp 1 hdiff
    have hleft_val : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = t := by
      intro t ht
      change (c t) 1 = t
      rw [hpl.2 0 t ht, hcs, TauCeti.secantAffineMap_apply]
      simp [s, v]
    have hright_val : ∀ t ∈ Set.Icc (1 : ℝ) 2, g t = 1 := by
      intro t ht
      change (c t) 1 = 1
      rw [hpl.2 1 t ht, hcs, TauCeti.secantAffineMap_apply]
      simp [s, v]
    have hleft : HasDerivWithinAt g 1 (Set.Icc 0 1) 1 :=
      (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr hleft_val (hleft_val 1 ⟨zero_le_one, le_rfl⟩)
    have hright : HasDerivWithinAt g 0 (Set.Icc 1 2) 1 :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr hright_val
        (hright_val 1 ⟨le_rfl, one_lt_two.le⟩)
    have huL := uniqueDiffOn_Icc zero_lt_one 1 ⟨zero_le_one, le_rfl⟩
    have huR := uniqueDiffOn_Icc one_lt_two 1 ⟨le_rfl, one_lt_two.le⟩
    have hd1 : deriv g 1 = 1 := by
      rw [← hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin huL, hleft.derivWithin huL]
    have hd0 : deriv g 1 = 0 := by
      rw [← hg_diff.hasDerivAt.hasDerivWithinAt.derivWithin huR, hright.derivWithin huR]
    linarith
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Icc (s (0 : Fin 2).castSucc) (s (0 : Fin 2).succ) := by
    change (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1
    constructor <;> norm_num
  have hc_half : c (1 / 2 : ℝ) = WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0] := by
    rw [hpl.2 0 (1 / 2 : ℝ) hmem_half, hcs, TauCeti.secantAffineMap_apply]
    ext k
    fin_cases k <;> simp [s, v]
  have hg_half : zerothOrderSpline s φ c (1 / 2 : ℝ) =
      WithLp.toLp 2 ![(1 / 2 : ℝ), (1 / 2 : ℝ), 0] := by
    rw [zerothOrderSpline_eq_panel hs_mono φ c 0 hmem_half, zerothOrderPanelSpline_apply,
      show c (s (0 : Fin 2).castSucc) = (c ∘ s) 0 from rfl,
      show c (s (0 : Fin 2).succ) = (c ∘ s) 1 from rfl, hcs]
    ext k
    fin_cases k <;> simp [s, v, φ, quadraticShearMap_def]
  have hφc_half : φ (c (1 / 2 : ℝ)) = WithLp.toLp 2 ![(1 / 4 : ℝ), (1 / 2 : ℝ), 0] := by
    rw [hc_half]
    ext k
    fin_cases k <;> simp [φ, quadraticShearMap_def]; norm_num
  have herr_half : ‖φ (c (1 / 2 : ℝ)) - zerothOrderSpline s φ c (1 / 2 : ℝ)‖ = (1 / 4 : ℝ) := by
    rw [hφc_half, hg_half, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, PiLp.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Real.norm_eq_abs]
    rw [show |(1 / 4 : ℝ) - 1 / 2| ^ 2 + |(1 / 2 : ℝ) - 1 / 2| ^ 2 + |(0 : ℝ) - 0| ^ 2 =
      (1 / 4 : ℝ) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hbounds := comparablePiecewiseBounds_of_diff3 hpc4 φ
  exact ⟨hpc4, hnot_diff, herr_half, hbounds.1, hbounds.2.1⟩

/-! ### 3. Global $C^4$ Specialization of Proposition 2 -/

/-- Maximum fourth derivative across all three coordinates $j \in \{0, 1, 2\}$ and all
$t \in [a, b]$:
$\max_{t \in [a, b],\, j \in \{0, 1, 2\}} |\partial_t^{(4)} f^j(t)|$ (`2-erroranalysis.tex`,
lines 37 and 46). -/
noncomputable def maxCoordFourthDeriv (a b : ℝ) (f : ℝ → Vec3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦
    sSup ((fun t ↦ |iteratedDeriv 4 (fun u ↦ f u j) t|) '' Set.Icc a b)

/-- Definitional expansion of `maxCoordFourthDeriv`. -/
theorem maxCoordFourthDeriv_def (a b : ℝ) (f : ℝ → Vec3) :
    maxCoordFourthDeriv a b f =
      Finset.univ.sup' Finset.univ_nonempty fun j : Fin 3 ↦
        sSup ((fun t ↦ |iteratedDeriv 4 (fun u ↦ f u j) t|) '' Set.Icc a b) := by
  rfl

/-- For $a \le b$, `maxCoordFourthDeriv a b f` is nonnegative. -/
theorem maxCoordFourthDeriv_nonneg {a b : ℝ} (hab : a ≤ b) (f : ℝ → Vec3) :
    0 ≤ maxCoordFourthDeriv a b f := by
  have h0 : 0 ≤ sSup ((fun t ↦ |iteratedDeriv 4 (fun u ↦ f u 0) t|) '' Set.Icc a b) :=
    Real.sSup_nonneg' ⟨_, ⟨a, left_mem_Icc.mpr hab, rfl⟩, abs_nonneg _⟩
  exact h0.trans (Finset.le_sup'
    (fun j : Fin 3 ↦ sSup ((fun t ↦ |iteratedDeriv 4 (fun u ↦ f u j) t|) '' Set.Icc a b))
    (Finset.mem_univ (0 : Fin 3)))

/-- Maximum $k$-th derivative across all knots $t_i$ ($i \in \mathrm{Fin}\ (N + 2)$) and all
coordinates $j \in \{0, 1, 2\}$:
$\max_{i \in \{1, \dots, n\},\, j \in \{0, 1, 2\}} |\partial_t^{(k)} f^j(t_i)|$
(`2-erroranalysis.tex`, lines 38--39). -/
noncomputable def maxKnotCoordDeriv (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) : ℝ :=
  (Finset.univ : Finset (Fin (N + 2) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
    |iteratedDeriv k (fun u ↦ f u p.2) (s p.1)|

/-- Definitional expansion of `maxKnotCoordDeriv`. -/
theorem maxKnotCoordDeriv_def (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    maxKnotCoordDeriv k s f =
      (Finset.univ : Finset (Fin (N + 2) × Fin 3)).sup' Finset.univ_nonempty fun p ↦
        |iteratedDeriv k (fun u ↦ f u p.2) (s p.1)| := by
  rfl

/-- At every knot $s(i)$ and coordinate $j$, $|\partial_t^{(k)} f^j(s(i))|$ is bounded above by
`maxKnotCoordDeriv k s f`. -/
theorem abs_iteratedDeriv_knot_le_maxKnotCoordDeriv (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) (i : Fin (N + 2)) (j : Fin 3) :
    |iteratedDeriv k (fun u ↦ f u j) (s i)| ≤ maxKnotCoordDeriv k s f :=
  Finset.le_sup' (fun p : Fin (N + 2) × Fin 3 ↦ |iteratedDeriv k (fun u ↦ f u p.2) (s p.1)|)
    (Finset.mem_univ (i, j))

/-- `maxKnotCoordDeriv k s f` is always nonnegative. -/
theorem maxKnotCoordDeriv_nonneg (k : ℕ) {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    0 ≤ maxKnotCoordDeriv k s f :=
  (abs_nonneg _).trans (abs_iteratedDeriv_knot_le_maxKnotCoordDeriv k s f 0 0)

/-- The Proposition 2 zeroth-order mapping error bound (RHS of Eq. (3), `\label{eq:compare0}` and
`\label{sup-eq:compare0}`). -/
noncomputable def comparableZerothOrderBound (a b : ℝ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Real.sqrt 3 / 4) * maxCoordFourthDeriv a b f * (maxKnotSpacing s / 2) ^ 4 +
    (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 3 s f *
      (maxKnotSpacing s / 2) +
    (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 2 s f

/-- Definitional expansion of `comparableZerothOrderBound`. -/
theorem comparableZerothOrderBound_def (a b : ℝ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) :
    comparableZerothOrderBound a b s f =
      (Real.sqrt 3 / 4) * maxCoordFourthDeriv a b f * (maxKnotSpacing s / 2) ^ 4 +
        (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 3 s f *
          (maxKnotSpacing s / 2) +
        (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 2 s f := by
  rfl

/-- The Proposition 2 first-order mapping error bound (RHS of Eq. (4), `\label{eq:compare1}` and
`\label{sup-eq:compare1}`). -/
noncomputable def comparableFirstOrderBound (a b : ℝ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) : ℝ :=
  (Real.sqrt 3 / (Nat.factorial 4 : ℝ)) * maxCoordFourthDeriv a b f * (maxKnotSpacing s / 2) ^ 4

/-- Definitional expansion of `comparableFirstOrderBound`. -/
theorem comparableFirstOrderBound_def (a b : ℝ) {N : ℕ} (s : Fin (N + 2) → ℝ)
    (f : ℝ → Vec3) :
    comparableFirstOrderBound a b s f =
      (Real.sqrt 3 / (Nat.factorial 4 : ℝ)) * maxCoordFourthDeriv a b f *
        (maxKnotSpacing s / 2) ^ 4 := by
  rfl

/-- For any globally $C^4$ transformed curve $f$, `maxPiecewiseCoordFourthDeriv s f` equals
`maxCoordFourthDeriv a b f`. -/
theorem maxPiecewiseCoordFourthDeriv_eq_maxCoordFourthDeriv {N : ℕ} {s : Fin (N + 2) → ℝ}
    {a b : ℝ} {f : ℝ → Vec3} (hs : Order.IsStrictIntervalSubdivision s a b)
    (hf : ContDiff ℝ 4 f) :
    maxPiecewiseCoordFourthDeriv s f = maxCoordFourthDeriv a b f := by
  apply le_antisymm
  · rw [maxPiecewiseCoordFourthDeriv_def, Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    have hlt : s i.castSucc < s i.succ := hs.apply_castSucc_lt_succ i
    have huniq : UniqueDiffOn ℝ (Set.Icc (s i.castSucc) (s i.succ)) := uniqueDiffOn_Icc hlt
    have hcoord : ContDiff ℝ 4 (fun u ↦ f u j) := (contDiff_vec3_coord j).comp hf
    have hcont4 : Continuous (fun u ↦ |iteratedDeriv 4 (fun v ↦ f v j) u|) :=
      (hcoord.continuous_iteratedDeriv 4 le_rfl).abs
    have hbdd : BddAbove ((fun u ↦ |iteratedDeriv 4 (fun v ↦ f v j) u|) '' Set.Icc a b) :=
      (isCompact_Icc.image hcont4).bddAbove
    have hne : (Set.Icc (s i.castSucc) (s i.succ)).Nonempty := Set.nonempty_Icc.mpr hlt.le
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only at ht ⊢
    rw [iteratedDerivWithin_eq_iteratedDeriv huniq hcoord.contDiffAt ht]
    have htab : t ∈ Set.Icc a b :=
      Set.Icc_subset_Icc (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
        (hs.isIntervalSubdivision.mem_Icc i.succ).2 ht
    exact (le_csSup hbdd ⟨t, htab, rfl⟩).trans (Finset.le_sup'
      (fun r : Fin 3 ↦ sSup ((fun u ↦ |iteratedDeriv 4 (fun v ↦ f v r) u|) '' Set.Icc a b))
      (Finset.mem_univ j))
  · rw [maxCoordFourthDeriv_def, Finset.sup'_le_iff]
    intro j _
    have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hs.isIntervalSubdivision.le
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨t, ht, rfl⟩
    dsimp only
    rw [← hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
      Set.mem_iUnion] at ht
    obtain ⟨i, hi⟩ := ht
    have hlt : s i.castSucc < s i.succ := hs.apply_castSucc_lt_succ i
    have huniq : UniqueDiffOn ℝ (Set.Icc (s i.castSucc) (s i.succ)) := uniqueDiffOn_Icc hlt
    have hcoord : ContDiff ℝ 4 (fun u ↦ f u j) := (contDiff_vec3_coord j).comp hf
    rw [← iteratedDerivWithin_eq_iteratedDeriv huniq hcoord.contDiffAt hi]
    have hcont4 : ContinuousOn
        (fun u ↦ |iteratedDerivWithin 4 (fun v ↦ f v j) (Set.Icc (s i.castSucc) (s i.succ)) u|)
        (Set.Icc (s i.castSucc) (s i.succ)) :=
      (hcoord.contDiffOn.continuousOn_iteratedDerivWithin le_rfl huniq).abs
    have hbdd : BddAbove ((fun u ↦
        |iteratedDerivWithin 4 (fun v ↦ f v j) (Set.Icc (s i.castSucc) (s i.succ)) u|) ''
        Set.Icc (s i.castSucc) (s i.succ)) :=
      (isCompact_Icc.image_of_continuousOn hcont4).bddAbove
    exact (le_csSup hbdd ⟨t, hi, rfl⟩).trans (Finset.le_sup'
      (fun p : Fin (N + 1) × Fin 3 ↦ sSup ((fun u ↦
        |iteratedDerivWithin 4 (fun v ↦ f v p.2) (Set.Icc (s p.1.castSucc) (s p.1.succ)) u|) ''
        Set.Icc (s p.1.castSucc) (s p.1.succ)))
      (Finset.mem_univ (i, j)))

/-- For any globally $C^4$ transformed curve $f$ and $k \le 4$,
`maxPiecewiseKnotCoordDeriv k s f` equals `maxKnotCoordDeriv k s f`. -/
theorem maxPiecewiseKnotCoordDeriv_eq_maxKnotCoordDeriv {k : ℕ} (hk : k ≤ 4) {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {f : ℝ → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hf : ContDiff ℝ 4 f) :
    maxPiecewiseKnotCoordDeriv k s f = maxKnotCoordDeriv k s f := by
  have heq_left : ∀ (i : Fin (N + 1)) (j : Fin 3),
      iteratedDerivWithin k (fun u ↦ f u j) (Set.Icc (s i.castSucc) (s i.succ)) (s i.castSucc) =
        iteratedDeriv k (fun u ↦ f u j) (s i.castSucc) := fun i j ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hs.apply_castSucc_lt_succ i))
      (((contDiff_vec3_coord j).comp hf).contDiffAt.of_le (by exact_mod_cast hk))
      (left_mem_Icc.mpr (hs.apply_castSucc_lt_succ i).le)
  have heq_right : ∀ (i : Fin (N + 1)) (j : Fin 3),
      iteratedDerivWithin k (fun u ↦ f u j) (Set.Icc (s i.castSucc) (s i.succ)) (s i.succ) =
        iteratedDeriv k (fun u ↦ f u j) (s i.succ) := fun i j ↦
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (hs.apply_castSucc_lt_succ i))
      (((contDiff_vec3_coord j).comp hf).contDiffAt.of_le (by exact_mod_cast hk))
      (right_mem_Icc.mpr (hs.apply_castSucc_lt_succ i).le)
  apply le_antisymm
  · rw [maxPiecewiseKnotCoordDeriv_def, Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    rw [heq_left i j, heq_right i j]
    exact max_le (abs_iteratedDeriv_knot_le_maxKnotCoordDeriv k s f i.castSucc j)
      (abs_iteratedDeriv_knot_le_maxKnotCoordDeriv k s f i.succ j)
  · rw [maxKnotCoordDeriv_def, Finset.sup'_le_iff]
    rintro ⟨m, j⟩ _
    by_cases hm : (m : ℕ) < N + 1
    · let i : Fin (N + 1) := ⟨m, hm⟩
      have hi : i.castSucc = m := Fin.ext rfl
      rw [← hi, ← heq_left i j]
      exact abs_iteratedDerivWithin_left_le_maxPiecewiseKnotCoordDeriv k s f i j
    · have hm_last : m = (Fin.last N).succ := Fin.ext (by simp [Fin.last]; omega)
      rw [hm_last, ← heq_right (Fin.last N) j]
      exact abs_iteratedDerivWithin_right_le_maxPiecewiseKnotCoordDeriv k s f (Fin.last N) j

/-- For globally $C^4$ curves, `comparablePiecewiseZerothOrderBound` equals
`comparableZerothOrderBound`. -/
theorem comparablePiecewiseZerothOrderBound_eq {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ}
    {f : ℝ → Vec3} (hs : Order.IsStrictIntervalSubdivision s a b) (hf : ContDiff ℝ 4 f) :
    comparablePiecewiseZerothOrderBound s f = comparableZerothOrderBound a b s f := by
  rw [comparablePiecewiseZerothOrderBound_def, comparableZerothOrderBound_def,
    maxPiecewiseCoordFourthDeriv_eq_maxCoordFourthDeriv hs hf,
    maxPiecewiseKnotCoordDeriv_eq_maxKnotCoordDeriv (by omega) hs hf,
    maxPiecewiseKnotCoordDeriv_eq_maxKnotCoordDeriv (by omega) hs hf]

/-- For globally $C^4$ curves, `comparablePiecewiseFirstOrderBound` equals
`comparableFirstOrderBound`. -/
theorem comparablePiecewiseFirstOrderBound_eq {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ}
    {f : ℝ → Vec3} (hs : Order.IsStrictIntervalSubdivision s a b) (hf : ContDiff ℝ 4 f) :
    comparablePiecewiseFirstOrderBound s f = comparableFirstOrderBound a b s f := by
  rw [comparablePiecewiseFirstOrderBound_def, comparableFirstOrderBound_def,
    maxPiecewiseCoordFourthDeriv_eq_maxCoordFourthDeriv hs hf]

/-- **Proposition 2 Tightness Comparison (`2-erroranalysis.tex` line 51, `supplement.tex`
line 180)**: the first-order bound (4) is unconditionally tighter ($\le$) than the zeroth-order
bound (3). -/
theorem comparableFirstOrderBound_le_comparableZerothOrderBound {a b : ℝ} (hab : a ≤ b)
    {N : ℕ} (s : Fin (N + 2) → ℝ) (f : ℝ → Vec3) :
    comparableFirstOrderBound a b s f ≤ comparableZerothOrderBound a b s f := by
  rw [comparableFirstOrderBound_def, comparableZerothOrderBound_def]
  have hM₄ : 0 ≤ maxCoordFourthDeriv a b f := maxCoordFourthDeriv_nonneg hab f
  have hK₃ : 0 ≤ maxKnotCoordDeriv 3 s f := maxKnotCoordDeriv_nonneg 3 s f
  have hK₂ : 0 ≤ maxKnotCoordDeriv 2 s f := maxKnotCoordDeriv_nonneg 2 s f
  have hδ : 0 ≤ maxKnotSpacing s / 2 := div_nonneg (maxKnotSpacing_nonneg s) zero_le_two
  have hsqrt : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hfact : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfact]
  have hterm1 : (Real.sqrt 3 / 24) * maxCoordFourthDeriv a b f * (maxKnotSpacing s / 2) ^ 4 ≤
      (Real.sqrt 3 / 4) * maxCoordFourthDeriv a b f * (maxKnotSpacing s / 2) ^ 4 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hM₄) (pow_nonneg hδ 4)
    linarith
  have hterm2 : 0 ≤ (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 3 s f *
      (maxKnotSpacing s / 2) := by positivity
  have hterm3 : 0 ≤ (Real.sqrt 3 / 2) * (maxKnotSpacing s / 2) ^ 2 * maxKnotCoordDeriv 2 s f := by
    positivity
  linarith

/-- **Pointwise Proposition 2 Part 1 (Global $C^4$ Specialization, Eq. (3))**. -/
theorem norm_sub_zerothOrderSpline_le_comparableZerothOrderBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) (hφ : ContDiff ℝ 4 φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖φ (c t) - zerothOrderSpline s φ c t‖ ≤ comparableZerothOrderBound a b s (φ ∘ c) := by
  rw [← comparablePiecewiseZerothOrderBound_eq hs (hφ.comp hc)]
  exact norm_sub_zerothOrderSpline_le_piecewiseBound (isPiecewiseC4_of_contDiff hs hc) hφ ht

/-- **Proposition 2 Part 1 (Global $C^4$ Specialization, Eq. (3))**. -/
theorem csSup_norm_sub_zerothOrderSpline_le_comparableZerothOrderBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) (hφ : ContDiff ℝ 4 φ) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc a b) ≤
      comparableZerothOrderBound a b s (φ ∘ c) := by
  rw [← comparablePiecewiseZerothOrderBound_eq hs (hφ.comp hc)]
  exact csSup_norm_sub_zerothOrderSpline_le_piecewiseBound (isPiecewiseC4_of_contDiff hs hc) hφ

/-- **Pointwise Proposition 2 Part 2 (Global $C^4$ Specialization, Eq. (4))**. -/
theorem norm_sub_firstOrderSpline_le_comparableFirstOrderBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) (hφ : ContDiff ℝ 4 φ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖φ (c t) - firstOrderSpline s φ c t‖ ≤ comparableFirstOrderBound a b s (φ ∘ c) := by
  have ht_s : t ∈ Set.Icc (s 0) (s (Fin.last (N + 1))) := by
    rw [hs.isIntervalSubdivision.apply_zero, hs.isIntervalSubdivision.apply_last]
    exact ht
  rw [← piecewiseFirstOrderSpline_eq_firstOrderSpline hs.strictMono φ
    (fun m ↦ hc.differentiable (by norm_num) (s m)) ht_s,
    ← comparablePiecewiseFirstOrderBound_eq hs (hφ.comp hc)]
  exact norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound
    (isPiecewiseC4_of_contDiff hs hc) hφ ht

/-- **Proposition 2 Part 2 (Global $C^4$ Specialization, Eq. (4))**. -/
theorem csSup_norm_sub_firstOrderSpline_le_comparableFirstOrderBound {N : ℕ}
    {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3} {φ : Vec3 → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) (hφ : ContDiff ℝ 4 φ) :
    sSup ((fun t ↦ ‖φ (c t) - firstOrderSpline s φ c t‖) '' Set.Icc a b) ≤
      comparableFirstOrderBound a b s (φ ∘ c) := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hs.isIntervalSubdivision.le
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_sub_firstOrderSpline_le_comparableFirstOrderBound hs hc hφ ht

/-- **Proposition 2 (Global $C^4$ Specialization) for a $C^4$ Self-Diffeomorphism
$\phi \in \mathrm{Diff}^4(\mathbb{R}^3)$**. -/
theorem comparableBounds_of_diff3 {N : ℕ} {s : Fin (N + 2) → ℝ} {a b : ℝ} {c : ℝ → Vec3}
    (hs : Order.IsStrictIntervalSubdivision s a b) (hc : ContDiff ℝ 4 c) (φ : Diff3 (4 : ℕ)) :
    sSup ((fun t ↦ ‖φ (c t) - zerothOrderSpline s φ c t‖) '' Set.Icc a b) ≤
        comparableZerothOrderBound a b s (φ ∘ c) ∧
      sSup ((fun t ↦ ‖φ (c t) - firstOrderSpline s φ c t‖) '' Set.Icc a b) ≤
        comparableFirstOrderBound a b s (φ ∘ c) ∧
      comparableFirstOrderBound a b s (φ ∘ c) ≤
        comparableZerothOrderBound a b s (φ ∘ c) :=
  ⟨csSup_norm_sub_zerothOrderSpline_le_comparableZerothOrderBound hs hc (contDiff_of_diff3 φ),
    csSup_norm_sub_firstOrderSpline_le_comparableFirstOrderBound hs hc (contDiff_of_diff3 φ),
    comparableFirstOrderBound_le_comparableZerothOrderBound hs.isIntervalSubdivision.le s (φ ∘ c)⟩

/-! ### 4. Exact Attainment of Both Comparable Bounds (`supplement.tex`, line 257) -/

/-- The witness curve $f(t) = (1 - t^2, 1 - t^2, 1 - t^2)^T$ on $[-1, 1]$ from the end of the
proof of Proposition 2 (`supplement.tex`, line 257). -/
noncomputable def comparableBoundsWitnessCurve (t : ℝ) : Vec3 :=
  WithLp.toLp 2 ![1 - t ^ 2, 1 - t ^ 2, 1 - t ^ 2]

/-- Definitional expansion of `comparableBoundsWitnessCurve`. -/
theorem comparableBoundsWitnessCurve_def (t : ℝ) :
    comparableBoundsWitnessCurve t = WithLp.toLp 2 ![1 - t ^ 2, 1 - t ^ 2, 1 - t ^ 2] := by
  rfl

/-- `comparableBoundsWitnessCurve` is $C^\infty$ on $\mathbb{R}$. -/
@[fun_prop]
theorem contDiff_comparableBoundsWitnessCurve {n : ℕ∞ω} :
    ContDiff ℝ n comparableBoundsWitnessCurve := by
  rw [contDiff_vec3_iff]
  intro j
  fin_cases j <;>
    simpa [comparableBoundsWitnessCurve] using contDiff_const.sub (contDiff_id.pow 2)

private lemma coord_comparableBoundsWitnessCurve (j : Fin 3) :
    (fun t : ℝ ↦ comparableBoundsWitnessCurve t j) = fun t : ℝ ↦ 1 - t ^ 2 := by
  ext t
  fin_cases j <;> rfl

private lemma deriv_one_sub_sq :
    deriv (fun t : ℝ ↦ 1 - t ^ 2) = fun t : ℝ ↦ -2 * t := by
  ext t
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
    have h1 := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_pow 2 t)
    exact h1.congr_deriv (by ring)
  exact hd.deriv

private lemma iteratedDeriv_two_one_sub_sq :
    iteratedDeriv 2 (fun t : ℝ ↦ 1 - t ^ 2) = fun _ : ℝ ↦ -2 := by
  ext t
  rw [iteratedDeriv_succ, iteratedDeriv_one, deriv_one_sub_sq]
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t := by
    simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
  exact hd.deriv

private lemma iteratedDeriv_three_one_sub_sq :
    iteratedDeriv 3 (fun t : ℝ ↦ 1 - t ^ 2) = fun _ : ℝ ↦ 0 := by
  ext t
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_one_sub_sq,
    deriv_const]

private lemma iteratedDeriv_four_one_sub_sq :
    iteratedDeriv 4 (fun t : ℝ ↦ 1 - t ^ 2) = fun _ : ℝ ↦ 0 := by
  ext t
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_three_one_sub_sq,
    deriv_const]

/-- **Proposition 2 Exact Attainment Theorem (`2-erroranalysis.tex` line 52, `supplement.tex`
lines 181 and 257)**:
For the $C^4$ transformed curve $f = \phi \circ c$ with $\phi = 1 \in
\mathrm{Diff}^4(\mathbb{R}^3)$, $c(t) = (1 - t^2, 1 - t^2, 1 - t^2)^T$ on $[-1, 1]$, and the
two knots $s = (-1, 1)$:
1. $s$ is a strict interval subdivision of $[-1, 1]$ with $\delta = 2$,
2. $g_0$ vanishes identically on $[-1, 1]$ and achieves both `comparableZerothOrderBound` and
   `comparablePiecewiseZerothOrderBound` ($\sqrt{3}$) with exact equality (attained at $t = 0$),
3. $g_1$ coincides with $f$ on $[-1, 1]$ and achieves both `comparableFirstOrderBound` and
   `comparablePiecewiseFirstOrderBound` ($0$) with exact equality. -/
theorem exists_curve_achieving_comparableBounds_exactly :
    let s : Fin 2 → ℝ := ![-1, 1]
    let φ : Diff3 (4 : ℕ) := 1
    let c : ℝ → Vec3 := comparableBoundsWitnessCurve
    let f : ℝ → Vec3 := φ ∘ c
    Order.IsStrictIntervalSubdivision s (-1) 1 ∧
      ContDiff ℝ 4 c ∧
      maxKnotSpacing s = 2 ∧
      comparableZerothOrderBound (-1) 1 s f = Real.sqrt 3 ∧
      comparablePiecewiseZerothOrderBound s f = Real.sqrt 3 ∧
      sSup ((fun t ↦ ‖f t - zerothOrderSpline s φ c t‖) '' Set.Icc (-1) 1) =
        comparableZerothOrderBound (-1) 1 s f ∧
      ‖f 0 - zerothOrderSpline s φ c 0‖ = comparableZerothOrderBound (-1) 1 s f ∧
      comparableFirstOrderBound (-1) 1 s f = 0 ∧
      comparablePiecewiseFirstOrderBound s f = 0 ∧
      sSup ((fun t ↦ ‖f t - firstOrderSpline s φ c t‖) '' Set.Icc (-1) 1) =
        comparableFirstOrderBound (-1) 1 s f ∧
      sSup ((fun t ↦ ‖f t - piecewiseFirstOrderSpline s φ c t‖) '' Set.Icc (-1) 1) =
        comparablePiecewiseFirstOrderBound s f := by
  let s : Fin 2 → ℝ := ![-1, 1]
  let φ : Diff3 (4 : ℕ) := 1
  let c : ℝ → Vec3 := comparableBoundsWitnessCurve
  let f : ℝ → Vec3 := φ ∘ c
  have hs_mono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hs_sub : Order.IsStrictIntervalSubdivision s (-1) 1 :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hs_mono, rfl, rfl⟩
  have hf_eq_c : f = c := rfl
  have hf_c4 : ContDiff ℝ 4 f := (contDiff_of_diff3 φ).comp contDiff_comparableBoundsWitnessCurve
  have hδ : maxKnotSpacing s = 2 := by
    rw [maxKnotSpacing_def, Finset.sup'_univ_eq_ciSup]
    have h0 : ∀ i : Fin 1, |s i.succ - s i.castSucc| = 2 := by
      intro i
      fin_cases i
      change |(1 : ℝ) - (-1)| = 2
      norm_num
    simp [h0]
  have hM₄ : maxCoordFourthDeriv (-1) 1 f = 0 := by
    have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
    have hj0 : ∀ j : Fin 3,
        sSup ((fun t ↦ |iteratedDeriv 4 (fun u ↦ f u j) t|) '' Set.Icc (-1) 1) = 0 := by
      intro j
      rw [hf_eq_c, coord_comparableBoundsWitnessCurve j, iteratedDeriv_four_one_sub_sq]
      simp [hne, csSup_singleton]
    simp [maxCoordFourthDeriv_def, hj0]
  have hK₃ : maxKnotCoordDeriv 3 s f = 0 := by
    have hp0 : ∀ p : Fin 2 × Fin 3,
        |iteratedDeriv 3 (fun u ↦ f u p.2) (s p.1)| = 0 := by
      intro p
      rw [hf_eq_c, coord_comparableBoundsWitnessCurve p.2, iteratedDeriv_three_one_sub_sq]
      simp
    simp [maxKnotCoordDeriv_def, hp0]
  have hK₂ : maxKnotCoordDeriv 2 s f = 2 := by
    have hp2 : ∀ p : Fin 2 × Fin 3,
        |iteratedDeriv 2 (fun u ↦ f u p.2) (s p.1)| = 2 := by
      intro p
      rw [hf_eq_c, coord_comparableBoundsWitnessCurve p.2, iteratedDeriv_two_one_sub_sq]
      norm_num
    simp [maxKnotCoordDeriv_def, hp2]
  have hbound0 : comparableZerothOrderBound (-1) 1 s f = Real.sqrt 3 := by
    rw [comparableZerothOrderBound_def, hM₄, hK₃, hK₂, hδ]
    ring
  have hbound0_pw : comparablePiecewiseZerothOrderBound s f = Real.sqrt 3 := by
    rw [comparablePiecewiseZerothOrderBound_eq hs_sub hf_c4, hbound0]
  have hbound1 : comparableFirstOrderBound (-1) 1 s f = 0 := by
    rw [comparableFirstOrderBound_def, hM₄]
    ring
  have hbound1_pw : comparablePiecewiseFirstOrderBound s f = 0 := by
    rw [comparablePiecewiseFirstOrderBound_eq hs_sub hf_c4, hbound1]
  have hc_m1 : c (-1) = 0 := by
    ext j
    fin_cases j <;> simp [c, comparableBoundsWitnessCurve]
  have hc_1 : c 1 = 0 := by
    ext j
    fin_cases j <;> simp [c, comparableBoundsWitnessCurve]
  have hg0_zero : ∀ t ∈ Set.Icc (-1 : ℝ) 1, zerothOrderSpline s φ c t = 0 := by
    intro t ht
    have ht_panel : t ∈ Set.Icc (s (0 : Fin 1).castSucc) (s (0 : Fin 1).succ) := ht
    rw [zerothOrderSpline_eq_panel hs_mono φ c 0 ht_panel, zerothOrderPanelSpline_apply]
    change c (-1) + ((1 - (-1))⁻¹ * (t - (-1))) • (c 1 - c (-1)) = 0
    rw [hc_m1, hc_1]
    simp
  have herr0_zero : ‖f 0 - zerothOrderSpline s φ c 0‖ = Real.sqrt 3 := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
    rw [hg0_zero 0 h0_mem, sub_zero, hf_eq_c, EuclideanSpace.norm_eq]
    simp [c, comparableBoundsWitnessCurve, Fin.sum_univ_three]
    norm_num
  have hsup0 : sSup ((fun t ↦ ‖f t - zerothOrderSpline s φ c t‖) '' Set.Icc (-1) 1) =
      Real.sqrt 3 := by
    apply le_antisymm
    · rw [← hbound0]
      exact csSup_norm_sub_zerothOrderSpline_le_comparableZerothOrderBound hs_sub
        contDiff_comparableBoundsWitnessCurve (contDiff_of_diff3 φ)
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num
      have hcont : ContinuousOn (fun t ↦ ‖f t - zerothOrderSpline s φ c t‖) (Set.Icc (-1) 1) :=
        ((contDiff_comparableBoundsWitnessCurve (n := 0)).continuous.sub
          (continuous_zerothOrderSpline hs_mono φ c)).norm.continuousOn
      have hbdd : BddAbove ((fun t ↦ ‖f t - zerothOrderSpline s φ c t‖) '' Set.Icc (-1) 1) :=
        (isCompact_Icc.image_of_continuousOn hcont).bddAbove
      rw [← herr0_zero]
      exact le_csSup hbdd ⟨0, h0_mem, rfl⟩
  have hsup1 : sSup ((fun t ↦ ‖f t - firstOrderSpline s φ c t‖) '' Set.Icc (-1) 1) = 0 := by
    apply le_antisymm
    · rw [← hbound1]
      exact csSup_norm_sub_firstOrderSpline_le_comparableFirstOrderBound hs_sub
        contDiff_comparableBoundsWitnessCurve (contDiff_of_diff3 φ)
    · exact Real.sSup_nonneg' ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, norm_nonneg _⟩
  have hsup1_pw :
      sSup ((fun t ↦ ‖f t - piecewiseFirstOrderSpline s φ c t‖) '' Set.Icc (-1) 1) = 0 := by
    apply le_antisymm
    · rw [← hbound1_pw]
      exact csSup_norm_sub_piecewiseFirstOrderSpline_le_piecewiseBound
        (isPiecewiseC4_of_contDiff hs_sub contDiff_comparableBoundsWitnessCurve)
        (contDiff_of_diff3 φ)
    · exact Real.sSup_nonneg' ⟨_, ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩, norm_nonneg _⟩
  refine ⟨hs_sub, contDiff_comparableBoundsWitnessCurve, hδ, hbound0, hbound0_pw, ?_, ?_,
    hbound1, hbound1_pw, ?_, ?_⟩
  · rw [hsup0, hbound0]
  · rw [herr0_zero, hbound0]
  · rw [hsup1, hbound1]
  · rw [hsup1_pw, hbound1_pw]

end Papers.arxiv_2303_09649
