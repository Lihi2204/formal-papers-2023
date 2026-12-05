module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.Defs
public import Papers.arxiv_2303_15992.DensityWindows
public import Papers.arxiv_2303_15992.DiscontinuousBlock
public import PaperLib.Algebra.GeneralisedGaussKuzmin.DiamondVaaler

import PaperLib.Algebra.ContinuedFractions.BorelBernstein
import PaperLib.Algebra.GeneralisedGaussKuzmin.KhintchineLevy

/-!
# Symmetric Rational-Interval Counterexamples to Upper Natural Density `1` (Proposition 3.5)

This module formalizes **Proposition 3.5** (`\label{counterex_density1}`) of Frühwirth and Hauke,
showing that symmetric rational-interval indicator differences fail to achieve upper natural
density `1` along divergent Khintchine-type thresholds:

- **Observable and Definition 1.1 membership (`symRatIntervalDiff`)**: for `1 ≤ u < v` and
  `2 * v < w`, `f(x) = 1_{[u / w, v / w]}({x}) - 1_{[1 - v / w, 1 - u / w]}({x})` has integral `0`
  on `[0, 1)`, total variation at most `4` on `[0, 1]`, and an explicit `4`-breakpoint witness
  (`symRatBreakPts`, `hasRatBreakDecomp_symRatIntervalDiff`,
  `isPiecewiseSmoothRatDisc_symRatIntervalDiff`) with vanishing total jump and tail-jump moment.
- **Ostrowski three-part split and shifted middle-block cancellation**: splitting
  `N = N' + b * q₀ + N''` around a maximizing partial-quotient index `K₀ ∈ Icc 1 K` bounds both
  outer pieces by `4 * trimmedPartQuotSum α K`, while for `b ≤ a_{K₀} / (8 * w)` every shifted
  block `2 ≤ j < b` cancels identically to `0`, giving `|S_{b * q₀}(f, α, N' * α)| ≤ 8`.
- **Ostrowski digit-modulo counting and Proposition 3.5**: reducing the `(K₀ - 1)`-st Ostrowski
  digit modulo `a_{K₀} / (8 * w) + 1` yields proportion `≥ 1 / (16 * w)` of `N ∈ [√q_{K - 1}, M]`
  with `b_{K₀ - 1}(N) ≤ a_{K₀} / (8 * w)`, giving upper density `≤ 1 - 1 / (16 * w)` along
  `prop35Psi` (`exists_psi_upperNaturalDensity_symRatIntervalDiff_le`).

## Source correspondence

- `main.tex` (`arXiv:2303.15992`):
  - `\label{counterex_density1}` (Proposition 3.5, lines 486–495; Appendix proof, lines 1469–1522).

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open PaperLib.Dynamics
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Symmetric Two-Interval Observable and Definition 1.1 Membership -/

section ObservableAndBreakpoints

/-- Symmetric difference of rational-interval indicators on the circle:
`f(x) = 1_{[u / w, v / w]}({x}) - 1_{[1 - v / w, 1 - u / w]}({x})`. -/
noncomputable def symRatIntervalDiff (u v w : ℕ) (x : ℝ) : ℝ :=
  (Set.Icc ((u : ℝ) / w) ((v : ℝ) / w)).indicator 1 (Int.fract x) -
    (Set.Icc (1 - (v : ℝ) / w) (1 - (u : ℝ) / w)).indicator 1 (Int.fract x)

/-- Definitional unfolding of `symRatIntervalDiff`. -/
lemma symRatIntervalDiff_def (u v w : ℕ) (x : ℝ) :
    symRatIntervalDiff u v w x =
      (Set.Icc ((u : ℝ) / w) ((v : ℝ) / w)).indicator 1 (Int.fract x) -
        (Set.Icc (1 - (v : ℝ) / w) (1 - (u : ℝ) / w)).indicator 1 (Int.fract x) := rfl

/-- `symRatIntervalDiff u v w` is `1`-periodic. -/
theorem periodic_symRatIntervalDiff (u v w : ℕ) :
    Function.Periodic (symRatIntervalDiff u v w) 1 := fun x ↦ by
  simp only [symRatIntervalDiff_def, Int.fract_add_one]

/-- The four rational breakpoints `(u / w, v / w, 1 - v / w, 1 - u / w)` in `[0, 1)`. -/
def symRatBreakPts (u v w : ℕ) : Fin 4 → ℚ
  | ⟨0, _⟩ => (u : ℚ) / w
  | ⟨1, _⟩ => (v : ℚ) / w
  | ⟨2, _⟩ => 1 - (v : ℚ) / w
  | ⟨3, _⟩ => 1 - (u : ℚ) / w

/-- Definitional unfolding of `symRatBreakPts` on indices `0, 1, 2, 3`. -/
lemma symRatBreakPts_apply (u v w : ℕ) :
    symRatBreakPts u v w 0 = (u : ℚ) / w ∧ symRatBreakPts u v w 1 = (v : ℚ) / w ∧
      symRatBreakPts u v w 2 = 1 - (v : ℚ) / w ∧ symRatBreakPts u v w 3 = 1 - (u : ℚ) / w :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma symRatBreakPts_cast (u v w : ℕ) :
    ((symRatBreakPts u v w 0 : ℚ) : ℝ) = (u : ℝ) / w ∧
      ((symRatBreakPts u v w 1 : ℚ) : ℝ) = (v : ℝ) / w ∧
      ((symRatBreakPts u v w 2 : ℚ) : ℝ) = 1 - (v : ℝ) / w ∧
      ((symRatBreakPts u v w 3 : ℚ) : ℝ) = 1 - (u : ℝ) / w := by simp [symRatBreakPts]

private lemma breakJump_eq (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    breakJump f x i = jumpAt f (x i : ℝ) := rfl

private lemma totalBreakJump_eq (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) :
    totalBreakJump f x = ∑ i : Fin ν, breakJump f x i := rfl

private lemma endpoint_bounds {u v w : ℕ} (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    0 < (u : ℝ) / w ∧ (u : ℝ) / w < (v : ℝ) / w ∧ (v : ℝ) / w < 1 / 2 ∧
      1 / 2 < 1 - (v : ℝ) / w ∧ 1 - (v : ℝ) / w < 1 - (u : ℝ) / w ∧ 1 - (u : ℝ) / w < 1 := by
  have hw : 0 < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have huvR : (u : ℝ) < v := by exact_mod_cast huv
  have hvwR : 2 * (v : ℝ) < w := by exact_mod_cast hvw
  have h1 : 0 < (u : ℝ) / w := div_pos (by linarith) hw
  have h2 : (u : ℝ) / w < (v : ℝ) / w := div_lt_div_of_pos_right huvR hw
  have h3 : (v : ℝ) / w < 1 / 2 := by rw [div_lt_div_iff₀ hw two_pos]; linarith
  exact ⟨h1, h2, h3, by linarith, by linarith, by linarith⟩

/-- For `1 ≤ u < v` and `2 * v < w`, `symRatIntervalDiff u v w` has integral `0` on `[0, 1)`. -/
theorem setIntegral_symRatIntervalDiff_Ico {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    ∫ x in Set.Ico (0 : ℝ) 1, symRatIntervalDiff u v w x = 0 := by
  obtain ⟨h0, h12, _, _, h34, h41⟩ := endpoint_bounds hu huv hvw
  have hint : ∀ a b : ℝ, IntegrableOn
      (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x)) (Set.Ico (0 : ℝ) 1) := by
    intro a b
    have heq : Set.EqOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
        ((Set.Icc a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
      dsimp only; rw [Int.fract_eq_self.mpr hx]
    exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Icc).congr_fun
      heq.symm measurableSet_Ico
  change ∫ x in Set.Ico (0 : ℝ) 1,
      ((Set.Icc ((u : ℝ) / w) ((v : ℝ) / w)).indicator (1 : ℝ → ℝ) (Int.fract x) -
        (Set.Icc (1 - (v : ℝ) / w) (1 - (u : ℝ) / w)).indicator (1 : ℝ → ℝ) (Int.fract x)) = 0
  rw [MeasureTheory.integral_sub (hint _ _) (hint _ _),
    integral_indicator_Icc_fract_Ico h0.le h12.le (by linarith),
    integral_indicator_Icc_fract_Ico (by linarith) h34.le h41.le]; ring

private lemma eVariationOn_indicator_Icc_fract_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb : b < 1) :
    eVariationOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x))
        (Set.Icc (0 : ℝ) 1) ≤ 2 := by
  let g : ℝ → ℝ := (Set.Icc a b).indicator (1 : ℝ → ℝ)
  have hcongr : Set.EqOn (fun x : ℝ ↦ (Set.Icc a b).indicator (1 : ℝ → ℝ) (Int.fract x)) g
      (Set.Icc (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [g]
    rcases (Set.mem_Icc.mp hx).2.lt_or_eq with hlt | rfl
    · rw [Int.fract_eq_self.mpr ⟨(Set.mem_Icc.mp hx).1, hlt⟩]
    · rw [Int.fract_one, Set.indicator_of_notMem (fun h ↦ not_le_of_gt ha (Set.mem_Icc.mp h).1),
        Set.indicator_of_notMem (fun h ↦ not_le_of_gt hb (Set.mem_Icc.mp h).2)]
  rw [eVariationOn.congr hcongr]
  have hsplit := eVariationOn.Icc_add_Icc g (s := Set.univ) (a := 0) (b := b) (c := 1)
    (ha.le.trans hab) hb.le (Set.mem_univ b)
  simp only [Set.univ_inter] at hsplit; rw [← hsplit]
  have hm1 : MonotoneOn g (Set.Icc 0 b) := fun x _ y hy hxy ↦ by
    dsimp only [g]
    by_cases hxm : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem
        (Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp hxm).1.trans hxy, (Set.mem_Icc.mp hy).2⟩),
        Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem hxm]
      by_cases hym : y ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hym]; exact zero_le_one
      · rw [Set.indicator_of_notMem hym]
  have hm2 : MonotoneOn (fun x ↦ 1 - g x) (Set.Icc b 1) := fun x hx y hy hxy ↦ by
    dsimp only [g]
    by_cases hym : y ∈ Set.Icc a b
    · have hxb : x = b := le_antisymm (hxy.trans (Set.mem_Icc.mp hym).2) (Set.mem_Icc.mp hx).1
      have hyb : y = b := le_antisymm (Set.mem_Icc.mp hym).2 (Set.mem_Icc.mp hy).1
      rw [hxb, hyb]
    · rw [Set.indicator_of_notMem hym, sub_zero]
      by_cases hxm : x ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hxm, Pi.one_apply, sub_self]; exact zero_le_one
      · rw [Set.indicator_of_notMem hxm, sub_zero]
  have hv1 : eVariationOn g (Set.Icc 0 b) ≤ 1 := by
    have heq := hm1.eVariationOn_eq (Set.mem_Icc.mpr ⟨le_rfl, ha.le.trans hab⟩)
      (Set.mem_Icc.mpr ⟨ha.le.trans hab, le_rfl⟩)
    rw [Set.inter_self] at heq
    rw [heq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]
    rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hab, le_rfl⟩),
      Set.indicator_of_notMem (fun h ↦ not_le_of_gt ha (Set.mem_Icc.mp h).1),
      Pi.one_apply, sub_zero]
  have hv2 : eVariationOn g (Set.Icc b 1) ≤ 1 := by
    have heq := hm2.eVariationOn_eq (Set.mem_Icc.mpr ⟨le_rfl, hb.le⟩)
      (Set.mem_Icc.mpr ⟨hb.le, le_rfl⟩)
    rw [Set.inter_self] at heq
    have hed : eVariationOn g (Set.Icc b 1) = eVariationOn (fun x ↦ 1 - g x) (Set.Icc b 1) := by
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
        show (1 - g (p.2.1 (i + 1))) - (1 - g (p.2.1 i)) = -(g (p.2.1 (i + 1)) - g (p.2.1 i))
          by ring, abs_neg]
    rw [hed, heq, show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp only [g]
    rw [Set.indicator_of_notMem (fun h ↦ not_le_of_gt hb (Set.mem_Icc.mp h).2),
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hab, le_rfl⟩), Pi.one_apply]
    norm_num
  exact (add_le_add hv1 hv2).trans (by norm_num)

/-- Circle total variation bound `eVariationOn (symRatIntervalDiff u v w) (Icc 0 1) ≤ 4`. -/
theorem eVariationOn_symRatIntervalDiff_Icc_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    eVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1) ≤ 4 := by
  obtain ⟨h0, h12, _, _, h34, h41⟩ := endpoint_bounds hu huv hvw
  let g₁ : ℝ → ℝ := fun x ↦ (Set.Icc ((u : ℝ) / w) ((v : ℝ) / w)).indicator 1 (Int.fract x)
  let g₂ : ℝ → ℝ :=
    fun x ↦ (Set.Icc (1 - (v : ℝ) / w) (1 - (u : ℝ) / w)).indicator 1 (Int.fract x)
  have hsub : eVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1) ≤
      eVariationOn g₁ (Set.Icc (0 : ℝ) 1) + eVariationOn g₂ (Set.Icc (0 : ℝ) 1) := by
    refine iSup_le fun ⟨n, p, hp, hps⟩ ↦ ?_
    calc ∑ i ∈ Finset.range n,
            edist (symRatIntervalDiff u v w (p (i + 1))) (symRatIntervalDiff u v w (p i))
        ≤ ∑ i ∈ Finset.range n,
            (edist (g₁ (p (i + 1))) (g₁ (p i)) + edist (g₂ (p (i + 1))) (g₂ (p i))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [edist_dist, edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, Real.dist_eq,
            symRatIntervalDiff_def, symRatIntervalDiff_def,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [show (g₁ (p (i + 1)) - g₂ (p (i + 1))) - (g₁ (p i) - g₂ (p i)) =
            (g₁ (p (i + 1)) - g₁ (p i)) + -(g₂ (p (i + 1)) - g₂ (p i)) by ring]
          exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ = (∑ i ∈ Finset.range n, edist (g₁ (p (i + 1))) (g₁ (p i))) +
            ∑ i ∈ Finset.range n, edist (g₂ (p (i + 1))) (g₂ (p i)) := Finset.sum_add_distrib
      _ ≤ eVariationOn g₁ (Set.Icc (0 : ℝ) 1) + eVariationOn g₂ (Set.Icc (0 : ℝ) 1) :=
          add_le_add (eVariationOn.sum_le hp hps) (eVariationOn.sum_le hp hps)
  exact hsub.trans ((add_le_add
    (eVariationOn_indicator_Icc_fract_le h0 h12.le (by linarith))
    (eVariationOn_indicator_Icc_fract_le (by linarith) h34.le h41)).trans (by norm_num))

/-- `symRatIntervalDiff u v w` has bounded variation on `[0, 1]` with real variation at most `4`. -/
theorem boundedVariationOn_symRatIntervalDiff_Icc {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    BoundedVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1) ∧
      (eVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1)).toReal ≤ 4 := by
  have hle := eVariationOn_symRatIntervalDiff_Icc_le hu huv hvw
  exact ⟨ne_top_of_le_ne_top (by simp) hle,
    by simpa using ENNReal.toReal_mono (by simp : (4 : ℝ≥0∞) ≠ ⊤) hle⟩

private lemma symRatIntervalDiff_eq_on_intervals {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    (∀ y ∈ Set.Ioo (-((u : ℝ) / w)) ((u : ℝ) / w), symRatIntervalDiff u v w y = 0) ∧
    (∀ y ∈ Set.Ioo ((u : ℝ) / w) ((v : ℝ) / w), symRatIntervalDiff u v w y = 1) ∧
    (∀ y ∈ Set.Ioo ((v : ℝ) / w) (1 - (v : ℝ) / w), symRatIntervalDiff u v w y = 0) ∧
    (∀ y ∈ Set.Ioo (1 - (v : ℝ) / w) (1 - (u : ℝ) / w), symRatIntervalDiff u v w y = -1) ∧
    (∀ y ∈ Set.Ioo (1 - (u : ℝ) / w) 1, symRatIntervalDiff u v w y = 0) := by
  obtain ⟨h0, h12, h2h, hh3, h34, h41⟩ := endpoint_bounds hu huv hvw
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨hy1, hy2⟩ := Set.mem_Ioo.mp hy
    rw [symRatIntervalDiff_def]
    rcases lt_or_ge y 0 with hyn | hy0
    · have hfr : Int.fract y = y + 1 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨-1, by push_cast; ring⟩⟩
      rw [hfr, Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]),
        Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]), sub_zero]
    · rw [Int.fract_eq_self.mpr ⟨hy0, by linarith⟩,
        Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1]),
        Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1]), sub_zero]
  · obtain ⟨hy1, hy2⟩ := Set.mem_Ioo.mp hy
    rw [symRatIntervalDiff_def, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy1.le, hy2.le⟩),
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1]), Pi.one_apply, sub_zero]
  · obtain ⟨hy1, hy2⟩ := Set.mem_Ioo.mp hy
    rw [symRatIntervalDiff_def, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]),
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1]), sub_zero]
  · obtain ⟨hy1, hy2⟩ := Set.mem_Ioo.mp hy
    rw [symRatIntervalDiff_def, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩,
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]),
      Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hy1.le, hy2.le⟩), Pi.one_apply, zero_sub]
  · obtain ⟨hy1, hy2⟩ := Set.mem_Ioo.mp hy
    rw [symRatIntervalDiff_def, Int.fract_eq_self.mpr ⟨by linarith, hy2⟩,
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]),
      Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).2]), sub_zero]

private lemma tendsto_const_nhdsWithin_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (h : ∀ y ∈ Set.Ioo a b, f y = c) :
    Tendsto f (𝓝[<] b) (𝓝 c) ∧ Tendsto f (𝓝[>] a) (𝓝 c) :=
  ⟨tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun y hy ↦ (h y hy).symm),
    tendsto_const_nhds.congr'
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hab) fun y hy ↦ (h y hy).symm)⟩

/-- Explicit `4`-breakpoint decomposition witness `HasRatBreakDecomp` for
`symRatIntervalDiff u v w` with zero derivative extension `h = 0`. -/
theorem hasRatBreakDecomp_symRatIntervalDiff {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    HasRatBreakDecomp (symRatIntervalDiff u v w) (symRatBreakPts u v w) (fun _ ↦ 0) := by
  obtain ⟨h0, h12, h2h, hh3, h34, h41⟩ := endpoint_bounds hu huv hvw
  obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := symRatIntervalDiff_eq_on_intervals hu huv hvw
  have hcast := symRatBreakPts_cast u v w
  have hsmono : StrictMono (symRatBreakPts u v w) := fun i j hij ↦ by
    rw [← Rat.cast_lt (K := ℝ)]
    fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.reduceFinMk] at hij ⊢
    all_goals try omega
    · rw [hcast.1, hcast.2.1]; exact h12
    · rw [hcast.1, hcast.2.2.1]; linarith
    · rw [hcast.1, hcast.2.2.2]; linarith
    · rw [hcast.2.1, hcast.2.2.1]; linarith
    · rw [hcast.2.1, hcast.2.2.2]; linarith
    · rw [hcast.2.2.1, hcast.2.2.2]; exact h34
  have hmem01 : ∀ i : Fin 4, (0 : ℝ) ≤ (symRatBreakPts u v w i : ℝ) ∧
      (symRatBreakPts u v w i : ℝ) < 1 := fun i ↦ by
    fin_cases i <;> simp only [Fin.mk_zero, Fin.reduceFinMk]
    · rw [hcast.1]; exact ⟨h0.le, by linarith⟩
    · rw [hcast.2.1]; exact ⟨by linarith, by linarith⟩
    · rw [hcast.2.2.1]; exact ⟨by linarith, by linarith⟩
    · rw [hcast.2.2.2]; exact ⟨by linarith, h41⟩
  have hloc_const : ∀ t ∈ Set.Ico (0 : ℝ) 1, (∀ i : Fin 4, t ≠ (symRatBreakPts u v w i : ℝ)) →
      HasDerivAt (symRatIntervalDiff u v w) 0 t := fun t ht hne ↦ by
    obtain ⟨ht0_ge, ht1_lt⟩ := Set.mem_Ico.mp ht
    have hne0 : t ≠ (u : ℝ) / w := by rw [← hcast.1]; exact hne 0
    have hne1 : t ≠ (v : ℝ) / w := by rw [← hcast.2.1]; exact hne 1
    have hne2 : t ≠ 1 - (v : ℝ) / w := by rw [← hcast.2.2.1]; exact hne 2
    have hne3 : t ≠ 1 - (u : ℝ) / w := by rw [← hcast.2.2.2]; exact hne 3
    have hev : ∃ c : ℝ, symRatIntervalDiff u v w =ᶠ[𝓝 t] fun _ ↦ c := by
      rcases lt_or_gt_of_ne hne0 with ht0 | ht0
      · exact ⟨0, Filter.eventually_of_mem (Ioo_mem_nhds (by linarith) ht0) hI0⟩
      · rcases lt_or_gt_of_ne hne1 with ht1 | ht1
        · exact ⟨1, Filter.eventually_of_mem (Ioo_mem_nhds ht0 ht1) hI1⟩
        · rcases lt_or_gt_of_ne hne2 with ht2 | ht2
          · exact ⟨0, Filter.eventually_of_mem (Ioo_mem_nhds ht1 ht2) hI2⟩
          · rcases lt_or_gt_of_ne hne3 with ht3 | ht3
            · exact ⟨-1, Filter.eventually_of_mem (Ioo_mem_nhds ht2 ht3) hI3⟩
            · exact ⟨0, Filter.eventually_of_mem (Ioo_mem_nhds ht3 ht1_lt) hI4⟩
    obtain ⟨c, hc⟩ := hev
    exact (hasDerivAt_const t c).congr_of_eventuallyEq hc
  refine ⟨periodic_symRatIntervalDiff u v w, by omega, hsmono, hmem01,
    fun t ht hne ↦ (hloc_const t ht hne).differentiableAt, ?_,
    fun t ht hne ↦ (hloc_const t ht hne).deriv, ?_⟩
  · refine ne_top_of_le_ne_top ENNReal.zero_ne_top (iSup_le fun p ↦ ?_)
    simp
  · refine ⟨0, 0, 1, ?_, ?_, by norm_num⟩
    · rw [hcast.1]; exact (tendsto_const_nhdsWithin_Ioo (by linarith) hI0).1
    · rw [hcast.1]; exact (tendsto_const_nhdsWithin_Ioo h12 hI1).2

/-- `symRatIntervalDiff u v w` satisfies `IsPiecewiseSmoothRatDisc`. -/
theorem isPiecewiseSmoothRatDisc_symRatIntervalDiff {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    IsPiecewiseSmoothRatDisc (symRatIntervalDiff u v w) :=
  ⟨4, symRatBreakPts u v w, fun _ ↦ 0, hasRatBreakDecomp_symRatIntervalDiff hu huv hvw⟩

/-- Exact jump heights `(-1, 1, 1, -1)` of `symRatIntervalDiff u v w` at `symRatBreakPts u v w`. -/
theorem breakJump_symRatIntervalDiff {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) 0 = -1 ∧
      breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) 1 = 1 ∧
      breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) 2 = 1 ∧
      breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) 3 = -1 := by
  obtain ⟨h0, h12, h2h, hh3, h34, h41⟩ := endpoint_bounds hu huv hvw
  obtain ⟨hI0, hI1, hI2, hI3, hI4⟩ := symRatIntervalDiff_eq_on_intervals hu huv hvw
  have hcast := symRatBreakPts_cast u v w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [breakJump_eq, hcast.1, jumpAt_eq_of_tendsto
      (tendsto_const_nhdsWithin_Ioo (by linarith) hI0).1
      (tendsto_const_nhdsWithin_Ioo h12 hI1).2]; ring
  · rw [breakJump_eq, hcast.2.1, jumpAt_eq_of_tendsto
      (tendsto_const_nhdsWithin_Ioo h12 hI1).1
      (tendsto_const_nhdsWithin_Ioo (by linarith) hI2).2]; ring
  · rw [breakJump_eq, hcast.2.2.1, jumpAt_eq_of_tendsto
      (tendsto_const_nhdsWithin_Ioo (by linarith) hI2).1
      (tendsto_const_nhdsWithin_Ioo h34 hI3).2]; ring
  · rw [breakJump_eq, hcast.2.2.2, jumpAt_eq_of_tendsto
      (tendsto_const_nhdsWithin_Ioo h34 hI3).1
      (tendsto_const_nhdsWithin_Ioo h41 hI4).2]; ring

/-- Total jump `∑ A_i = 0` for `symRatIntervalDiff u v w` on `symRatBreakPts u v w`. -/
theorem totalBreakJump_symRatIntervalDiff {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    totalBreakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) = 0 := by
  obtain ⟨hj0, hj1, hj2, hj3⟩ := breakJump_symRatIntervalDiff hu huv hvw
  rw [totalBreakJump_eq, Fin.sum_univ_four, hj0, hj1, hj2, hj3]
  ring

/-- Vanishing of the weighted jump moment `∑ A_i * x_i = 0` and tail-jump moment
`∑_{i=0}^3 (∑_{j ≥ i} A_j) * (x_i - x_{i-1}) = 0` for `symRatIntervalDiff u v w`. -/
theorem sum_tailBreakJump_mul_sub_symRatIntervalDiff {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) :
    (∑ i : Fin 4,
        breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) i *
          (symRatBreakPts u v w i : ℝ)) = 0 ∧
      (∑ i : Fin 4,
        (∑ j ∈ Finset.univ.filter (i ≤ ·),
          breakJump (symRatIntervalDiff u v w) (symRatBreakPts u v w) j) *
        ((symRatBreakPts u v w i : ℝ) -
          if _h : i.1 = 0 then (0 : ℝ)
          else (symRatBreakPts u v w ⟨i.1 - 1, by omega⟩ : ℝ))) = 0 := by
  obtain ⟨hj0, hj1, hj2, hj3⟩ := breakJump_symRatIntervalDiff hu huv hvw
  have hcast := symRatBreakPts_cast u v w
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_four, hj0, hj1, hj2, hj3, hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
    ring
  · have hf0 : Finset.univ.filter ((0 : Fin 4) ≤ ·) = {0, 1, 2, 3} := by decide
    have hf1 : Finset.univ.filter ((1 : Fin 4) ≤ ·) = {1, 2, 3} := by decide
    have hf2 : Finset.univ.filter ((2 : Fin 4) ≤ ·) = {2, 3} := by decide
    have hf3 : Finset.univ.filter ((3 : Fin 4) ≤ ·) = {3} := by decide
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, ↓reduceDIte, sub_zero, Fin.val_one, one_ne_zero,
      show (1 : ℕ) - 1 = 0 from rfl, Fin.mk_zero, Fin.val_two, OfNat.ofNat_ne_zero,
      show (2 : ℕ) - 1 = 1 from rfl, show (⟨1, _⟩ : Fin 4) = 1 from rfl,
      show (3 : Fin 4).1 = 3 from rfl, show (3 : ℕ) - 1 = 2 from rfl,
      show (⟨2, _⟩ : Fin 4) = 2 from rfl, hf0, hf1, hf2, hf3]
    simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))),
      Finset.sum_singleton, hj0, hj1, hj2, hj3, hcast.1, hcast.2.1, hcast.2.2.1, hcast.2.2.2]
    ring

end ObservableAndBreakpoints

/-! ### 2. Ostrowski Three-Part Split and Shifted Middle-Block Cancellation -/

section ShiftedMiddleBlock

private lemma abs_periodicBirkhoffSum_mul_convDen_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) (ℓ m : ℕ) (q : ℝ) :
    |periodicBirkhoffSum f α q (m * convDen α ℓ)| ≤
      (m : ℝ) * (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, periodicBirkhoffSum_add]
    calc |periodicBirkhoffSum f α q (m * convDen α ℓ) +
            periodicBirkhoffSum f α (q + ((m * convDen α ℓ : ℕ) : ℝ) * α) (convDen α ℓ)|
        ≤ |periodicBirkhoffSum f α q (m * convDen α ℓ)| +
            |periodicBirkhoffSum f α (q + ((m * convDen α ℓ : ℕ) : ℝ) * α) (convDen α ℓ)| :=
          abs_add_le _ _
      _ ≤ (m : ℝ) * (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal +
            (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal :=
          add_le_add ih (abs_periodicBirkhoffSum_convDen_le hf_per hf_bv hα ℓ _)
      _ = ((m + 1 : ℕ) : ℝ) * (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal := by push_cast; ring

private lemma abs_periodicBirkhoffSum_sum_mul_convDen_le {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_bv : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {α : ℝ} (hα : Irrational α) (s : Finset ℕ) (d : ℕ → ℕ) (q : ℝ) :
    |periodicBirkhoffSum f α q (∑ ℓ ∈ s, d ℓ * convDen α ℓ)| ≤
      (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal * ∑ ℓ ∈ s, (d ℓ : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm (d a * convDen α a),
      periodicBirkhoffSum_add]
    calc |periodicBirkhoffSum f α q (∑ ℓ ∈ s, d ℓ * convDen α ℓ) +
            periodicBirkhoffSum f α (q + ((∑ ℓ ∈ s, d ℓ * convDen α ℓ : ℕ) : ℝ) * α)
              (d a * convDen α a)|
        ≤ |periodicBirkhoffSum f α q (∑ ℓ ∈ s, d ℓ * convDen α ℓ)| +
            |periodicBirkhoffSum f α (q + ((∑ ℓ ∈ s, d ℓ * convDen α ℓ : ℕ) : ℝ) * α)
              (d a * convDen α a)| := abs_add_le _ _
      _ ≤ (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal * (∑ ℓ ∈ s, (d ℓ : ℝ)) +
            (d a : ℝ) * (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal :=
          add_le_add ih (abs_periodicBirkhoffSum_mul_convDen_le hf_per hf_bv hα a (d a) _)
      _ = (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal *
            ((d a : ℝ) + ∑ ℓ ∈ s, (d ℓ : ℝ)) := by ring

private lemma sum_ostrowskiDigit_le_trimmedPartQuotSum {α : ℝ} (hα : Irrational α)
    {K N K₀ : ℕ} (hN : N < convDen α K) (hK₀ : K₀ ∈ Finset.Icc 1 K)
    (hmax : ∀ i ∈ Finset.Icc 1 K, cfPartQuotNat α i ≤ cfPartQuotNat α K₀)
    {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ < K ∧ ℓ + 1 ≠ K₀) :
    (∑ ℓ ∈ s, (ostrowskiDigit α N ℓ : ℝ)) ≤ (GenContFract.trimmedPartQuotSum α K : ℝ) := by
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN
  have hsup : (Finset.Icc 1 K).sup (cfPartQuotNat α) = cfPartQuotNat α K₀ :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup hK₀)
  have htrim : GenContFract.trimmedPartQuotSum α K =
      ∑ i ∈ (Finset.Icc 1 K).erase K₀, cfPartQuotNat α i := by
    rw [GenContFract.trimmedPartQuotSum_def, hsup,
      ← Finset.sum_erase_add (Finset.Icc 1 K) (cfPartQuotNat α) hK₀, Nat.add_sub_cancel]
  have himg : ∑ ℓ ∈ s, cfPartQuotNat α (ℓ + 1) =
      ∑ i ∈ s.image (fun x ↦ x + 1), cfPartQuotNat α i :=
    (Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)).symm
  have hsub : s.image (fun x ↦ x + 1) ⊆ (Finset.Icc 1 K).erase K₀ := fun i hi ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h1, h2⟩ := hs ℓ hℓ
    exact Finset.mem_erase.mpr ⟨h2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  rw [htrim]
  exact_mod_cast (Finset.sum_le_sum fun ℓ hℓ ↦ hadm.2.1 ℓ (hs ℓ hℓ).1).trans
    (himg.trans_le (Finset.sum_le_sum_of_subset hsub))

/-- Denjoy–Koksma bound on the upper Ostrowski piece `N' = ∑ ℓ ∈ Ico K₀ K, b_ℓ(N) * q_ℓ`:
`|S_{N'}(f, α, q)| ≤ 4 * trimmedPartQuotSum α K`. -/
theorem abs_periodicBirkhoffSum_symRatIntervalDiff_ostrowskiUpper_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) {α : ℝ} (hα : Irrational α)
    {K N K₀ : ℕ} (hN : N < convDen α K) (hK₀ : K₀ ∈ Finset.Icc 1 K)
    (hmax : ∀ i ∈ Finset.Icc 1 K, cfPartQuotNat α i ≤ cfPartQuotNat α K₀) (q : ℝ) :
    |periodicBirkhoffSum (symRatIntervalDiff u v w) α q
        (∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ)| ≤
      4 * (GenContFract.trimmedPartQuotSum α K : ℝ) := by
  obtain ⟨hbv, hvar⟩ := boundedVariationOn_symRatIntervalDiff_Icc hu huv hvw
  have hdig := sum_ostrowskiDigit_le_trimmedPartQuotSum hα hN hK₀ hmax
    (s := Finset.Ico K₀ K) fun ℓ hℓ ↦ by have := Finset.mem_Ico.mp hℓ; omega
  exact (abs_periodicBirkhoffSum_sum_mul_convDen_le (periodic_symRatIntervalDiff u v w)
    hbv hα _ _ q).trans
    (mul_le_mul hvar hdig (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))

/-- Denjoy–Koksma bound on the lower Ostrowski piece `N'' = ∑ ℓ ∈ range (K₀ - 1), b_ℓ(N) * q_ℓ`:
`|S_{N''}(f, α, q)| ≤ 4 * trimmedPartQuotSum α K`. -/
theorem abs_periodicBirkhoffSum_symRatIntervalDiff_ostrowskiLower_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w) {α : ℝ} (hα : Irrational α)
    {K N K₀ : ℕ} (hN : N < convDen α K) (hK₀ : K₀ ∈ Finset.Icc 1 K)
    (hmax : ∀ i ∈ Finset.Icc 1 K, cfPartQuotNat α i ≤ cfPartQuotNat α K₀) (q : ℝ) :
    |periodicBirkhoffSum (symRatIntervalDiff u v w) α q
        (∑ ℓ ∈ Finset.range (K₀ - 1), ostrowskiDigit α N ℓ * convDen α ℓ)| ≤
      4 * (GenContFract.trimmedPartQuotSum α K : ℝ) := by
  obtain ⟨hbv, hvar⟩ := boundedVariationOn_symRatIntervalDiff_Icc hu huv hvw
  have hK₀_le : K₀ ≤ K := (Finset.mem_Icc.mp hK₀).2
  have hdig := sum_ostrowskiDigit_le_trimmedPartQuotSum hα hN hK₀ hmax
    (s := Finset.range (K₀ - 1)) fun ℓ hℓ ↦ by have := Finset.mem_range.mp hℓ; omega
  exact (abs_periodicBirkhoffSum_sum_mul_convDen_le (periodic_symRatIntervalDiff u v w)
    hbv hα _ _ q).trans
    (mul_le_mul hvar hdig (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (by positivity))

private lemma abs_upper_ostrowski_shift_lt {α : ℝ} (hα : Irrational α) {K N k₀ : ℕ}
    (hN : N < convDen α K) :
    |((∑ ℓ ∈ Finset.Ico (k₀ + 1) K, ostrowskiDigit α N ℓ * convDen α ℓ : ℕ) : ℝ) * α -
        ((∑ ℓ ∈ Finset.Ico (k₀ + 1) K, (ostrowskiDigit α N ℓ : ℤ) * convNum α ℓ : ℤ) : ℝ)| <
      2 * cfApproxDist α k₀ := by
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN
  have hrew : ((∑ ℓ ∈ Finset.Ico (k₀ + 1) K, ostrowskiDigit α N ℓ * convDen α ℓ : ℕ) : ℝ) * α -
      ((∑ ℓ ∈ Finset.Ico (k₀ + 1) K, (ostrowskiDigit α N ℓ : ℤ) * convNum α ℓ : ℤ) : ℝ) =
      ∑ ℓ ∈ Finset.Ico (k₀ + 1) K,
        (ostrowskiDigit α N ℓ : ℝ) * ((convDen α ℓ : ℝ) * α - (convNum α ℓ : ℝ)) := by
    push_cast; rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew]
  have htri : |∑ ℓ ∈ Finset.Ico (k₀ + 1) K,
        (ostrowskiDigit α N ℓ : ℝ) * ((convDen α ℓ : ℝ) * α - (convNum α ℓ : ℝ))| ≤
      ∑ ℓ ∈ Finset.Ico (k₀ + 1) K, (cfPartQuotNat α (ℓ + 1) : ℝ) * cfApproxDist α ℓ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← cfApproxDist_def]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hadm.2.1 ℓ (Finset.mem_Ico.mp hℓ).2)) (cfApproxDist_nonneg α ℓ)
  refine htri.trans_lt ?_
  by_cases hlt : k₀ + 1 < K
  · set M : ℕ := K - (k₀ + 1)
    have hbij : (∑ ℓ ∈ Finset.Ico (k₀ + 1) K, (cfPartQuotNat α (ℓ + 1) : ℝ) * cfApproxDist α ℓ) =
        ∑ r ∈ Finset.range M,
          ((cfApproxDist α (k₀ + r) - cfApproxDist α (k₀ + (r + 1))) +
            (cfApproxDist α (k₀ + 1 + r) - cfApproxDist α (k₀ + 1 + (r + 1)))) := by
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - (k₀ + 1))
        (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hℓ; omega))
        (fun ℓ₁ h1 ℓ₂ h2 h ↦ by
          have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
        (fun r hr ↦ ⟨k₀ + 1 + r,
          Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩, by omega⟩)
        (fun ℓ hℓ ↦ ?_)
      have hℓ1 : k₀ + 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      set r : ℕ := ℓ - (k₀ + 1)
      have hrec := cfApproxDist_add_two_add_mul_eq hα (k₀ + r)
      rw [show ℓ = k₀ + r + 1 by omega, show k₀ + r + 1 + 1 = k₀ + r + 2 by omega,
        show k₀ + (r + 1) = k₀ + 1 + r by omega, show k₀ + 1 + (r + 1) = k₀ + r + 2 by omega]
      linarith
    rw [hbij, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun r ↦ cfApproxDist α (k₀ + r)) M,
      Finset.sum_range_sub' (fun r ↦ cfApproxDist α (k₀ + 1 + r)) M]
    simp only [Nat.add_zero]
    linarith [cfApproxDist_pos hα (k₀ + M), cfApproxDist_pos hα (k₀ + 1 + M),
      cfApproxDist_succ_lt hα k₀]
  · rw [Finset.Ico_eq_empty hlt, Finset.sum_empty]
    exact mul_pos two_pos (cfApproxDist_pos hα k₀)

private lemma sum_range_ite_lt_nat {m K : ℕ} (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if i < K then (1 : ℝ) else 0) = (K : ℝ) := by
  have hsub : (Finset.range m).filter (· < K) = Finset.range K := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [← Finset.sum_filter, hsub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma sum_range_ite_wrap_le_nat {m K : ℕ} (hm : 1 ≤ m) (hKm : K ≤ m) :
    ∑ i ∈ Finset.range m, (if (if i = 0 then m else i) ≤ K then (1 : ℝ) else 0) = (K : ℝ) := by
  rcases eq_or_lt_of_le hKm with rfl | hlt
  · have hall : ∀ i ∈ Finset.range K,
        (if (if i = 0 then K else i) ≤ K then (1 : ℝ) else 0) = 1 := fun i hi ↦ by
      have := Finset.mem_range.mp hi; exact ite_eq_left (by split_ifs <;> omega)
    rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hsub : (Finset.range m).filter (fun i ↦ (if i = 0 then m else i) ≤ K) =
        Finset.Icc 1 K := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; split_ifs <;> omega
    rw [← Finset.sum_filter, hsub, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one]

private lemma sum_grid_fract_lt_rat_local {m r s ℓ : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s)
    (hcop : Nat.Coprime r s) (hrs : r ≤ s) {η : ℕ → ℝ}
    (hη : ∀ i < m, 0 < η i ∧ η i < 1 / (s : ℝ)) :
    (∑ i ∈ Finset.range m,
        (if Int.fract (((i : ℝ) + (-1 : ℝ) ^ ℓ * η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ)
          then (1 : ℝ) else 0)) =
      (m : ℝ) * ((r : ℝ) / (s : ℝ)) + (if Odd (ℓ + 1) then 1 else 0) -
        Int.fract (((r : ℝ) / (s : ℝ)) * (m : ℝ)) -
        (if Odd (ℓ + 1) ∧ s ∣ m then 1 else 0) := by
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have h1s_le : 1 / (s : ℝ) ≤ 1 := (div_le_one hsR).mpr (by exact_mod_cast hs)
  set q : ℕ := (r * m) / s; set rem : ℕ := (r * m) % s
  have hdiv_nat : s * q + rem = r * m := Nat.div_add_mod (r * m) s
  have hrem_lt : rem < s := Nat.mod_lt (r * m) hs
  have hrem_div_lt : (rem : ℝ) / (s : ℝ) < 1 := (div_lt_one hsR).mpr (by exact_mod_cast hrem_lt)
  have hrm_eq : ((r : ℝ) / (s : ℝ)) * (m : ℝ) = (q : ℝ) + (rem : ℝ) / (s : ℝ) := by
    have hcast : (s : ℝ) * (q : ℝ) + (rem : ℝ) = (r : ℝ) * (m : ℝ) := by exact_mod_cast hdiv_nat
    field_simp [hsR.ne']; linarith
  have hfract_rm : Int.fract (((r : ℝ) / (s : ℝ)) * (m : ℝ)) = (rem : ℝ) / (s : ℝ) := by
    rw [hrm_eq, show (q : ℝ) = ((q : ℤ) : ℝ) by simp, Int.fract_intCast_add,
      Int.fract_eq_self.mpr ⟨by positivity, hrem_div_lt⟩]
  have hdvd_iff : rem = 0 ↔ s ∣ m := by
    rw [Nat.dvd_iff_mod_eq_zero.symm]
    exact ⟨fun h ↦ hcop.symm.dvd_of_dvd_mul_left h, fun h ↦ dvd_mul_of_dvd_right h r⟩
  have hrm_le : r * m ≤ s * m := Nat.mul_le_mul_right m hrs
  have hq_le_m : q ≤ m := Nat.le_of_mul_le_mul_left (by omega : s * q ≤ s * m) hs
  rw [hfract_rm, show (m : ℝ) * ((r : ℝ) / (s : ℝ)) = ((r : ℝ) / (s : ℝ)) * (m : ℝ) by ring,
    hrm_eq]
  rcases Nat.even_or_odd ℓ with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hodd : Odd (t + t + 1) := ⟨t, by ring⟩
    have hpow : (-1 : ℝ) ^ (t + t) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simp only [hodd, true_and, ↓reduceIte, hpow, one_mul]
    have hpt_fract : ∀ i < m, Int.fract (((i : ℝ) + η i) / (m : ℝ)) =
        ((i : ℝ) + η i) / (m : ℝ) := fun i hi ↦ by
      obtain ⟨h0, h1⟩ := hη i hi; have hi_le : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hi
      exact Int.fract_eq_self.mpr ⟨by positivity, (div_lt_one hmR).mpr (by linarith)⟩
    set K_bd : ℕ := if s ∣ m then q else q + 1
    have hK_le : K_bd ≤ m := by
      dsimp only [K_bd]; split_ifs with hdvd
      · exact hq_le_m
      · have : 1 ≤ rem := Nat.pos_of_ne_zero (mt hdvd_iff.mp hdvd)
        exact Nat.lt_of_mul_lt_mul_left (by omega : s * q < s * m)
    have hcongr : ∀ i ∈ Finset.range m,
        (if Int.fract (((i : ℝ) + η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0) =
          if i < K_bd then 1 else 0 := fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi
      obtain ⟨h0, h1⟩ := hη i hi_lt; rw [hpt_fract i hi_lt]
      by_cases hdvd : s ∣ m
      · have hrem0 : rem = 0 := hdvd_iff.mpr hdvd
        have hK_eq : K_bd = q := ite_eq_left hdvd
        rw [hK_eq]
        by_cases hiq : i < q
        · have : (i : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hiq
          rw [ite_eq_left (by rw [div_lt_iff₀ hmR, hrm_eq, hrem0]; norm_num; linarith),
            ite_eq_left hiq]
        · have : (q : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_not_lt hiq
          rw [ite_eq_right (by rw [div_lt_iff₀ hmR, hrm_eq, hrem0]; norm_num; linarith),
            ite_eq_right hiq]
      · have h1s_le_rem : 1 / (s : ℝ) ≤ (rem : ℝ) / (s : ℝ) :=
          div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.pos_of_ne_zero (mt hdvd_iff.mp hdvd)) hsR.le
        have hK_eq : K_bd = q + 1 := ite_eq_right hdvd
        rw [hK_eq]
        by_cases hiq : i < q + 1
        · have : (i : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp hiq
          rw [ite_eq_left (by rw [div_lt_iff₀ hmR, hrm_eq]; linarith), ite_eq_left hiq]
        · have : (q : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ i)
          rw [ite_eq_right (by rw [div_lt_iff₀ hmR, hrm_eq]; linarith), ite_eq_right hiq]
    rw [Finset.sum_congr rfl hcongr, sum_range_ite_lt_nat hK_le]
    dsimp only [K_bd]; split_ifs with hdvd <;> push_cast <;> ring
  · have hnot_odd : ¬ Odd (2 * t + 1 + 1) := by
      rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, Nat.not_odd_iff_even]; exact even_two_mul _
    have hpow : (-1 : ℝ) ^ (2 * t + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [hnot_odd, false_and, ↓reduceIte, hpow, neg_one_mul, ← sub_eq_add_neg]
    have hrem_bound : (rem : ℝ) / (s : ℝ) ≤ 1 - 1 / (s : ℝ) := by
      have hle : (rem : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hrem_lt
      rw [← show ((s : ℝ) - 1) / (s : ℝ) = 1 - 1 / (s : ℝ) by field_simp [hsR.ne']]
      exact div_le_div_of_nonneg_right (by linarith) hsR.le
    have hcongr : ∀ i ∈ Finset.range m,
        (if Int.fract (((i : ℝ) - η i) / (m : ℝ)) < (r : ℝ) / (s : ℝ) then (1 : ℝ) else 0) =
          if (if i = 0 then m else i) ≤ q then 1 else 0 := fun i hi ↦ by
      have hi_lt : i < m := Finset.mem_range.mp hi; obtain ⟨h0, h1⟩ := hη i hi_lt
      have hfr : Int.fract (((i : ℝ) - η i) / (m : ℝ)) =
          (((if i = 0 then m else i : ℕ) : ℝ) - η i) / (m : ℝ) := by
        by_cases hi0 : i = 0
        · subst hi0; simp only [↓reduceIte, Nat.cast_zero, zero_sub]
          have hrew : -η 0 / (m : ℝ) = ((-1 : ℤ) : ℝ) + ((m : ℝ) - η 0) / (m : ℝ) := by
            push_cast; field_simp [hmR.ne']; ring
          rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hmR.le,
            (div_lt_one hmR).mpr (by linarith)⟩]
        · simp only [hi0, ↓reduceIte]
          have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
          have him : (i : ℝ) < (m : ℝ) := by exact_mod_cast hi_lt
          exact Int.fract_eq_self.mpr ⟨div_nonneg (by linarith) hmR.le,
            (div_lt_one hmR).mpr (by linarith)⟩
      rw [hfr]; set ti : ℕ := if i = 0 then m else i
      by_cases hti : ti ≤ q
      · have : (ti : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hti
        rw [ite_eq_left (by
          rw [div_lt_iff₀ hmR, hrm_eq]; linarith [show 0 ≤ (rem : ℝ) / s by positivity]),
          ite_eq_left hti]
      · have : (q : ℝ) + 1 ≤ (ti : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ ti)
        rw [ite_eq_right (by rw [div_lt_iff₀ hmR, hrm_eq]; linarith), ite_eq_right hti]
    rw [Finset.sum_congr rfl hcongr, sum_range_ite_wrap_le_nat hm hq_le_m]; ring

private lemma fract_add_fract_complement {r w m : ℕ} (hw : 1 ≤ w) (hrw : r ≤ w)
    (hcop : Nat.Coprime r w) :
    Int.fract (((r : ℝ) / w) * m) + Int.fract ((((w - r : ℕ) : ℝ) / w) * m) =
      if w ∣ m then 0 else 1 := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hcomp : (((w - r : ℕ) : ℝ) / w) * (m : ℝ) = ((m : ℤ) : ℝ) + (-(((r : ℝ) / w) * m)) := by
    rw [Nat.cast_sub hrw, Int.cast_natCast]; field_simp [hwR.ne']; ring
  rw [hcomp, Int.fract_intCast_add]
  by_cases hdvd : w ∣ m
  · obtain ⟨d, rfl⟩ := hdvd
    have hval : ((r : ℝ) / w) * ((w * d : ℕ) : ℝ) = ((r * d : ℤ) : ℝ) := by
      push_cast; field_simp [hwR.ne']
    rw [ite_eq_left ⟨d, rfl⟩, hval, ← Int.cast_neg, Int.fract_intCast, Int.fract_intCast, add_zero]
  · rw [ite_eq_right hdvd]
    have hfr_ne : Int.fract (((r : ℝ) / w) * m) ≠ 0 := fun h0 ↦ by
      obtain ⟨z, hz⟩ := Int.fract_eq_zero_iff.mp h0
      have hmul : (r : ℝ) * (m : ℝ) = (z : ℝ) * (w : ℝ) := by field_simp [hwR.ne'] at hz; linarith
      have hz_nn : 0 ≤ z := by
        have : (0 : ℝ) ≤ (z : ℝ) * (w : ℝ) := hmul ▸ by positivity
        exact_mod_cast nonneg_of_mul_nonneg_left this hwR
      lift z to ℕ using hz_nn
      have hnat : r * m = z * w := by exact_mod_cast hmul
      exact hdvd (hcop.symm.dvd_of_dvd_mul_left ⟨z, by linarith⟩)
    rw [Int.fract_neg hfr_ne]; ring

private lemma coprime_sub_self_right {r w : ℕ} (hrw : r ≤ w) (hcop : Nat.Coprime r w) :
    Nat.Coprime (w - r) w := by
  refine Nat.dvd_one.mp ?_
  have hd1 : Nat.gcd (w - r) w ∣ w - r := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd (w - r) w ∣ w := Nat.gcd_dvd_right _ _
  have hdr : Nat.gcd (w - r) w ∣ r := by
    have := Nat.dvd_sub hd2 hd1; rwa [Nat.sub_sub_self hrw] at this
  exact hcop.gcd_eq_one ▸ Nat.dvd_gcd hdr hd2

private lemma sum_shifted_single_block_symRatIntervalDiff_eq_zero {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w)
    (hcu : Nat.Coprime u w) (hcv : Nat.Coprime v w)
    {α : ℝ} (hα : Irrational α) {k₀ N' : ℕ} {P' : ℤ}
    (hΔ : |(N' : ℝ) * α - (P' : ℝ)| < 2 * cfApproxDist α k₀)
    {b j : ℕ} (hj2 : 2 ≤ j) (hjb : j < b)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α (k₀ + 1) : ℝ) / (8 * (w : ℝ))) :
    ∑ n ∈ Finset.Icc 1 (convDen α k₀),
      symRatIntervalDiff u v w (((j * convDen α k₀ + n : ℕ) : ℝ) * α + (N' : ℝ) * α) = 0 := by
  classical
  set m : ℕ := convDen α k₀
  set p : ℤ := convNum α k₀
  set a₀ : ℕ := cfPartQuotNat α (k₀ + 1)
  have hm : 1 ≤ m := one_le_convDen hα k₀
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hw : 1 ≤ w := by omega
  have hwR : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  have ha₀_pos : (0 : ℝ) < (a₀ : ℝ) := Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα k₀)
  let res : ℕ → ℕ := fun n ↦ (((n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = ((n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos ((n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : ((n₁ : ℤ) * p) % (m : ℤ) = ((n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      have hsub : (n₁ : ℤ) * p - (n₂ : ℤ) * p = ((n₁ : ℤ) - (n₂ : ℤ)) * p := by ring
      rw [← hsub, Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ := (isCoprime_convNum_convDen_of_le_cfLength α k₀).symm.dvd_of_dvd_mul_right
      hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  set Δ' : ℝ := (N' : ℝ) * α - (P' : ℝ)
  let η : ℕ → ℝ :=
    fun i ↦ (m : ℝ) * ((-1 : ℝ) ^ k₀ * Δ') + ((j * m + g i : ℕ) : ℝ) * cfApproxDist α k₀
  have hη : ∀ i < m, 0 < η i ∧ η i < 1 / (w : ℝ) := fun i hi ↦ by
    obtain ⟨hg1, hgm⟩ := Finset.mem_Icc.mp (hg_mem i hi)
    have hD_pos : 0 < cfApproxDist α k₀ := cfApproxDist_pos hα k₀
    have habs_s : |(-1 : ℝ) ^ k₀ * Δ'| < 2 * cfApproxDist α k₀ := by
      rwa [abs_mul, abs_neg_one_pow, one_mul]
    have hlo_s : -(2 * (m : ℝ) * cfApproxDist α k₀) < (m : ℝ) * ((-1 : ℝ) ^ k₀ * Δ') := by
      nlinarith [neg_abs_le ((-1 : ℝ) ^ k₀ * Δ')]
    have hhi_s : (m : ℝ) * ((-1 : ℝ) ^ k₀ * Δ') < 2 * (m : ℝ) * cfApproxDist α k₀ := by
      nlinarith [le_abs_self ((-1 : ℝ) ^ k₀ * Δ')]
    have hgt2m : 2 * (m : ℝ) < ((j * m + g i : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 2 * m < j * m + g i)
    have hpos : 0 < η i := by
      dsimp only [η]; linarith [mul_lt_mul_of_pos_right hgt2m hD_pos]
    have hle_bm : ((j * m + g i : ℕ) : ℝ) ≤ (b : ℝ) * (m : ℝ) := by
      have hjm : (j + 1) * m ≤ b * m := Nat.mul_le_mul_right m hjb
      exact_mod_cast (by nlinarith : j * m + g i ≤ b * m)
    have hmD_lt : (m : ℝ) * cfApproxDist α k₀ < 1 / (a₀ : ℝ) := by
      have hq_succ : (a₀ : ℝ) * (m : ℝ) ≤ (convDen α (k₀ + 1) : ℝ) := by
        rw [convDen_succ_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (convDenPred α k₀)]
      have hD1 : cfApproxDist α k₀ < 1 / ((a₀ : ℝ) * (m : ℝ)) :=
        (cfApproxDist_lt_one_div_convDen hα k₀).trans_le
          (one_div_le_one_div_of_le (mul_pos ha₀_pos hmR) hq_succ)
      calc (m : ℝ) * cfApproxDist α k₀
          < (m : ℝ) * (1 / ((a₀ : ℝ) * (m : ℝ))) := mul_lt_mul_of_pos_left hD1 hmR
        _ = 1 / (a₀ : ℝ) := by field_simp [ha₀_pos.ne', hmR.ne']
    have hb_ge3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 3 ≤ b)
    have h2b_le : (2 + (b : ℝ)) / (a₀ : ℝ) ≤ 1 / (w : ℝ) := by
      rw [div_le_div_iff₀ ha₀_pos hwR, one_mul]
      have h8 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * w)).mp hb
      nlinarith
    refine ⟨hpos, ?_⟩
    calc η i < 2 * (m : ℝ) * cfApproxDist α k₀ + ((b : ℝ) * (m : ℝ)) * cfApproxDist α k₀ := by
            dsimp only [η]; linarith [mul_le_mul_of_nonneg_right hle_bm hD_pos.le]
      _ = (2 + (b : ℝ)) * ((m : ℝ) * cfApproxDist α k₀) := by ring
      _ < (2 + (b : ℝ)) * (1 / (a₀ : ℝ)) := mul_lt_mul_of_pos_left hmD_lt (by positivity)
      _ ≤ 1 / (w : ℝ) := by rw [mul_one_div]; exact h2b_le
  have herr : (m : ℝ) * α - (p : ℝ) = (-1 : ℝ) ^ k₀ * cfApproxDist α k₀ := by
    have hmul := congrArg ((-1 : ℝ) ^ k₀ * ·) (cfApproxDist_eq_neg_one_pow_mul hα k₀)
    rw [← mul_assoc, ← mul_pow] at hmul; norm_num at hmul; exact hmul.symm
  have hα_eq : α = (p : ℝ) / (m : ℝ) + (-1 : ℝ) ^ k₀ * cfApproxDist α k₀ / (m : ℝ) := by
    field_simp [hmR.ne']; linarith
  have hfract_arg : ∀ i < m,
      Int.fract (((j * m + g i : ℕ) : ℝ) * α + (N' : ℝ) * α) =
        Int.fract (((i : ℝ) + (-1 : ℝ) ^ k₀ * η i) / (m : ℝ)) := fun i hi ↦ by
    set c : ℤ := ((g i : ℤ) * p) / (m : ℤ)
    have hdiv_int : (g i : ℤ) * p = (m : ℤ) * c + (i : ℤ) := by
      have h := (Int.mul_ediv_add_emod ((g i : ℤ) * p) (m : ℤ)).symm
      rwa [← hres_cast (g i), hg_res i hi] at h
    have hdiv_real : (g i : ℝ) * (p : ℝ) = (m : ℝ) * (c : ℝ) + (i : ℝ) := by
      exact_mod_cast hdiv_int
    have hN'_eq : (N' : ℝ) * α = (P' : ℝ) + Δ' := by dsimp only [Δ']; ring
    have hpow2 : (-1 : ℝ) ^ k₀ * (-1 : ℝ) ^ k₀ = 1 := by rw [← mul_pow]; norm_num
    have harg : ((j * m + g i : ℕ) : ℝ) * α + (N' : ℝ) * α =
        (((P' + (j : ℤ) * p + c : ℤ) : ℝ) + ((i : ℝ) + (-1 : ℝ) ^ k₀ * η i) / (m : ℝ)) := by
      rw [congrArg (((j * m + g i : ℕ) : ℝ) * ·) hα_eq, hN'_eq]; dsimp only [η]
      have hη_exp : (-1 : ℝ) ^ k₀ *
          ((m : ℝ) * ((-1 : ℝ) ^ k₀ * Δ') + ((j * m + g i : ℕ) : ℝ) * cfApproxDist α k₀) =
          (m : ℝ) * Δ' + (-1 : ℝ) ^ k₀ * (((j * m + g i : ℕ) : ℝ) * cfApproxDist α k₀) := by
        linear_combination (m : ℝ) * Δ' * hpow2
      rw [hη_exp]; push_cast; field_simp [hmR.ne']; linarith
    rw [harg, Int.fract_intCast_add]
  have hind_eq : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ →
      (∑ n ∈ Finset.Icc 1 m,
          (Set.Icc ((r₁ : ℝ) / w) ((r₂ : ℝ) / w)).indicator (1 : ℝ → ℝ)
            (Int.fract (((j * m + n : ℕ) : ℝ) * α + (N' : ℝ) * α))) =
        (∑ i ∈ Finset.range m,
            if Int.fract (((i : ℝ) + (-1 : ℝ) ^ k₀ * η i) / (m : ℝ)) < (r₂ : ℝ) / w
              then (1 : ℝ) else 0) -
          ∑ i ∈ Finset.range m,
            if Int.fract (((i : ℝ) + (-1 : ℝ) ^ k₀ * η i) / (m : ℝ)) < (r₁ : ℝ) / w
              then (1 : ℝ) else 0 := by
    intro r₁ r₂ hr12
    have hle_r : (r₁ : ℝ) / w ≤ (r₂ : ℝ) / w :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hr12) hwR.le
    rw [← Finset.sum_bij (fun i _ ↦ g i)
      (fun i hi ↦ hg_mem i (Finset.mem_range.mp hi))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        rw [← hg_res i₁ (Finset.mem_range.mp hi₁), ← hg_res i₂ (Finset.mem_range.mp hi₂), h])
      (fun n hn ↦ ⟨res n, Finset.mem_range.mpr (hres_lt n),
        hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩)
      (fun _ _ ↦ rfl), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hgi1 : 1 ≤ g i := (Finset.mem_Icc.mp (hg_mem i hi_lt)).1
    have hirr : Irrational (Int.fract (((j * m + g i : ℕ) : ℝ) * α + (N' : ℝ) * α)) := by
      have htot : ((j * m + g i : ℕ) : ℝ) * α + (N' : ℝ) * α =
          (((N' + (j * m + g i) : ℕ) : ℚ) : ℝ) * α := by push_cast; ring
      rw [htot, Int.fract]
      exact (hα.ratCast_mul (by exact_mod_cast (by omega : N' + (j * m + g i) ≠ 0))).sub_intCast _
    rw [hfract_arg i hi_lt] at hirr ⊢
    set z : ℝ := Int.fract (((i : ℝ) + (-1 : ℝ) ^ k₀ * η i) / (m : ℝ))
    have hne1 : z ≠ (r₁ : ℝ) / w := fun heq ↦
      hirr ⟨(r₁ : ℚ) / (w : ℚ), by simpa only [Rat.cast_div, Rat.cast_natCast] using heq.symm⟩
    have hne2 : z ≠ (r₂ : ℝ) / w := fun heq ↦
      hirr ⟨(r₂ : ℚ) / (w : ℚ), by simpa only [Rat.cast_div, Rat.cast_natCast] using heq.symm⟩
    by_cases hlt1 : z < (r₁ : ℝ) / w
    · have hlt2 : z < (r₂ : ℝ) / w := hlt1.trans_le hle_r
      rw [Set.indicator_of_notMem (fun h ↦ not_le_of_gt hlt1 (Set.mem_Icc.mp h).1),
        ite_eq_left hlt2, ite_eq_left hlt1, sub_self]
    · have hgt1 : (r₁ : ℝ) / w < z := lt_of_le_of_ne (not_lt.mp hlt1) hne1.symm
      by_cases hlt2 : z < (r₂ : ℝ) / w
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hgt1.le, hlt2.le⟩), Pi.one_apply,
          ite_eq_left hlt2, ite_eq_right hlt1, sub_zero]
      · have hgt2 : (r₂ : ℝ) / w < z := lt_of_le_of_ne (not_lt.mp hlt2) hne2.symm
        rw [Set.indicator_of_notMem (fun h ↦ not_le_of_gt hgt2 (Set.mem_Icc.mp h).2),
          ite_eq_right hlt2, ite_eq_right hlt1, sub_self]
  have hu_le : u ≤ w := by omega
  have hv_le : v ≤ w := by omega
  have hsub_u : 1 - (u : ℝ) / w = ((w - u : ℕ) : ℝ) / w := by
    rw [Nat.cast_sub hu_le]; field_simp [hwR.ne']
  have hsub_v : 1 - (v : ℝ) / w = ((w - v : ℕ) : ℝ) / w := by
    rw [Nat.cast_sub hv_le]; field_simp [hwR.ne']
  simp_rw [symRatIntervalDiff_def, hsub_v, hsub_u, Finset.sum_sub_distrib]
  rw [hind_eq u v huv.le, hind_eq (w - v) (w - u) (by omega),
    sum_grid_fract_lt_rat_local hm hw hcv hv_le hη,
    sum_grid_fract_lt_rat_local hm hw hcu hu_le hη,
    sum_grid_fract_lt_rat_local hm hw (coprime_sub_self_right hu_le hcu) (by omega) hη,
    sum_grid_fract_lt_rat_local hm hw (coprime_sub_self_right hv_le hcv) (by omega) hη]
  have hcomp_u := fract_add_fract_complement hw hu_le hcu (m := m)
  have hcomp_v := fract_add_fract_complement hw hv_le hcv (m := m)
  have hlen_eq : (((w - u : ℕ) : ℝ) / w) - (((w - v : ℕ) : ℝ) / w) =
      ((v : ℝ) / w) - ((u : ℝ) / w) := by
    rw [Nat.cast_sub hu_le, Nat.cast_sub hv_le]; ring
  linear_combination (m : ℝ) * (-hlen_eq) + hcomp_u - hcomp_v

/-- Shifted middle-block bound: for `K₀ ∈ Icc 1 K` and `b ≤ cfPartQuotNat α K₀ / (8 * w)`,
`|S_{b * q_{K₀ - 1}}(f, α, N' * α)| ≤ 8` (at most `2` transition blocks of variation `≤ 4`, with
all blocks `2 ≤ j < b` summing identically to `0`). -/
theorem abs_periodicBirkhoffSum_symRatIntervalDiff_middleBlock_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w)
    (hcu : Nat.Coprime u w) (hcv : Nat.Coprime v w)
    {α : ℝ} (hα : Irrational α) {K N K₀ b : ℕ}
    (hN : N < convDen α K) (hK₀ : K₀ ∈ Finset.Icc 1 K)
    (hb : (b : ℝ) ≤ (cfPartQuotNat α K₀ : ℝ) / (8 * (w : ℝ))) :
    let N' : ℕ := ∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ
    |periodicBirkhoffSum (symRatIntervalDiff u v w) α ((N' : ℝ) * α)
        (b * convDen α (K₀ - 1))| ≤ 8 := by
  intro N'
  obtain ⟨hbv, hvar⟩ := boundedVariationOn_symRatIntervalDiff_Icc hu huv hvw
  obtain ⟨k₀, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hK₀).1
  rw [Nat.add_sub_cancel]
  set q₀ : ℕ := convDen α k₀
  by_cases hb2 : b ≤ 2
  · calc |periodicBirkhoffSum (symRatIntervalDiff u v w) α ((N' : ℝ) * α) (b * q₀)|
        ≤ (b : ℝ) * (eVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1)).toReal :=
          abs_periodicBirkhoffSum_mul_convDen_le (periodic_symRatIntervalDiff u v w) hbv hα k₀ b _
      _ ≤ 2 * 4 := mul_le_mul (by exact_mod_cast hb2) hvar ENNReal.toReal_nonneg two_pos.le
      _ = 8 := by norm_num
  · set r : ℕ := b - 2
    have hb_eq : b * q₀ = 2 * q₀ + r * q₀ := by rw [← Nat.add_mul, show 2 + r = b by omega]
    rw [hb_eq, periodicBirkhoffSum_add]
    have htail0 : periodicBirkhoffSum (symRatIntervalDiff u v w) α
        ((N' : ℝ) * α + ((2 * q₀ : ℕ) : ℝ) * α) (r * q₀) = 0 := by
      have hzero : ∀ d ≤ r, periodicBirkhoffSum (symRatIntervalDiff u v w) α
          ((N' : ℝ) * α + ((2 * q₀ : ℕ) : ℝ) * α) (d * q₀) = 0 := fun d hd ↦ by
        induction d with
        | zero => simp
        | succ d ih =>
          rw [show (d + 1) * q₀ = d * q₀ + q₀ from Nat.succ_mul d q₀,
            periodicBirkhoffSum_add, ih (by omega), zero_add, periodicBirkhoffSum_def,
            setIntegral_symRatIntervalDiff_Ico hu huv hvw, mul_zero, sub_zero]
          have hcongr : (∑ n ∈ Finset.Icc 1 q₀,
                symRatIntervalDiff u v w
                  ((n : ℝ) * α + (((N' : ℝ) * α + ((2 * q₀ : ℕ) : ℝ) * α) +
                    ((d * q₀ : ℕ) : ℝ) * α))) =
              ∑ n ∈ Finset.Icc 1 q₀,
                symRatIntervalDiff u v w ((((2 + d) * q₀ + n : ℕ) : ℝ) * α + (N' : ℝ) * α) :=
            Finset.sum_congr rfl fun n _ ↦ by congr 1; push_cast; ring
          rw [hcongr]
          exact sum_shifted_single_block_symRatIntervalDiff_eq_zero hu huv hvw hcu hcv hα
            (abs_upper_ostrowski_shift_lt hα hN) (j := 2 + d) (by omega) (by omega) hb
      exact hzero r le_rfl
    rw [htail0, add_zero]
    calc |periodicBirkhoffSum (symRatIntervalDiff u v w) α ((N' : ℝ) * α) (2 * q₀)|
        ≤ ((2 : ℕ) : ℝ) * (eVariationOn (symRatIntervalDiff u v w) (Set.Icc (0 : ℝ) 1)).toReal :=
          abs_periodicBirkhoffSum_mul_convDen_le (periodic_symRatIntervalDiff u v w) hbv hα k₀ 2 _
      _ ≤ 2 * 4 := by push_cast; linarith
      _ = 8 := by norm_num

/-- Full three-part Ostrowski bound: if `K₀ ∈ Icc 1 K` maximizes `cfPartQuotNat α` on `1..K` and
`b_{K₀ - 1}(N) ≤ a_{K₀} / (8 * w)`, then
`|S_N(symRatIntervalDiff u v w, α, 0)| ≤ 8 * trimmedPartQuotSum α K + 8`. -/
theorem abs_periodicBirkhoffSum_symRatIntervalDiff_le_of_ostrowskiDigit_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w)
    (hcu : Nat.Coprime u w) (hcv : Nat.Coprime v w)
    {α : ℝ} (hα : Irrational α) {K N K₀ : ℕ}
    (hN : N < convDen α K) (hK₀ : K₀ ∈ Finset.Icc 1 K)
    (hmax : ∀ i ∈ Finset.Icc 1 K, cfPartQuotNat α i ≤ cfPartQuotNat α K₀)
    (hb : (ostrowskiDigit α N (K₀ - 1) : ℝ) ≤ (cfPartQuotNat α K₀ : ℝ) / (8 * (w : ℝ))) :
    |periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N| ≤
      8 * (GenContFract.trimmedPartQuotSum α K : ℝ) + 8 := by
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀
  set N' : ℕ := ∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ
  set b : ℕ := ostrowskiDigit α N (K₀ - 1); set q₀ : ℕ := convDen α (K₀ - 1)
  set N'' : ℕ := ∑ ℓ ∈ Finset.range (K₀ - 1), ostrowskiDigit α N ℓ * convDen α ℓ
  have hN_split : N = N' + b * q₀ + N'' := by
    have hrec := (sum_ostrowskiDigit_mul_convDen_eq hKL hN).symm
    have hpart : Finset.range K = Finset.range K₀ ∪ Finset.Ico K₀ K := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K₀) (Finset.Ico K₀ K) := by
      rw [Finset.disjoint_left]; intro ℓ h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hsum_K₀ : ∑ ℓ ∈ Finset.range K₀, ostrowskiDigit α N ℓ * convDen α ℓ = N'' + b * q₀ := by
      conv_lhs => rw [show K₀ = (K₀ - 1) + 1 by omega]
      exact Finset.sum_range_succ _ (K₀ - 1)
    rw [hrec, hpart, Finset.sum_union hdisj, hsum_K₀]; dsimp only [N']; omega
  rw [hN_split, periodicBirkhoffSum_add, periodicBirkhoffSum_add, zero_add, zero_add]
  have h1 := abs_periodicBirkhoffSum_symRatIntervalDiff_ostrowskiUpper_le hu huv hvw hα
    hN hK₀ hmax 0
  have h2 := abs_periodicBirkhoffSum_symRatIntervalDiff_middleBlock_le hu huv hvw hcu hcv hα hN hK₀
    hb
  have h3 := abs_periodicBirkhoffSum_symRatIntervalDiff_ostrowskiLower_le hu huv hvw hα hN hK₀ hmax
    (((N' + b * q₀ : ℕ) : ℝ) * α)
  linarith [abs_add_le
    (periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N' +
      periodicBirkhoffSum (symRatIntervalDiff u v w) α ((N' : ℝ) * α) (b * q₀))
    (periodicBirkhoffSum (symRatIntervalDiff u v w) α (((N' + b * q₀ : ℕ) : ℝ) * α) N''),
    abs_add_le (periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N')
      (periodicBirkhoffSum (symRatIntervalDiff u v w) α ((N' : ℝ) * α) (b * q₀))]

end ShiftedMiddleBlock

/-! ### 3. Ostrowski Digit-Modulo Fiber Counting -/

section OstrowskiDigitModulo

private lemma isOstrowskiAdmissible_of_le_ostrowskiDigit {α : ℝ} {K N : ℕ}
    (hK : (K : ℕ∞) ≤ cfLength α) (hN : N < convDen α K) {d : ℕ → ℕ}
    (hd : ∀ ℓ < K, d ℓ ≤ ostrowskiDigit α N ℓ) : IsOstrowskiAdmissible α K d := by
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hK hN
  refine ⟨fun h0 ↦ (hd 0 h0).trans_lt (hadm.1 h0),
    fun ℓ hℓ ↦ (hd ℓ hℓ).trans (hadm.2.1 ℓ hℓ), fun ℓ hℓ heq ↦ ?_⟩
  have hle1 : d (ℓ + 1) ≤ ostrowskiDigit α N (ℓ + 1) := hd (ℓ + 1) hℓ
  have hle2 : ostrowskiDigit α N (ℓ + 1) ≤ cfPartQuotNat α (ℓ + 2) := hadm.2.1 (ℓ + 1) hℓ
  have h0 := hadm.2.2 ℓ hℓ (by omega)
  have hle0 := hd ℓ (by omega); omega

/-- Uniform Ostrowski digit-modulo counting bound on `{0, …, M}`: reducing the `k₀`-th Ostrowski
digit modulo `a_{k₀ + 1} / W + 1` has fiber size at most `W`. -/
theorem card_ostrowskiDigit_le_div_ge {α : ℝ} (hα : Irrational α) {K M k₀ W : ℕ}
    (hM : M < convDen α K) (hk₀ : k₀ < K) (hW : 1 ≤ W) :
    M + 1 ≤ ((Finset.range (M + 1)).filter fun N ↦
      ostrowskiDigit α N k₀ ≤ cfPartQuotNat α (k₀ + 1) / W).card * W := by
  classical
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  set a₀ : ℕ := cfPartQuotNat α (k₀ + 1); set L : ℕ := a₀ / W + 1
  have hL_pos : 0 < L := Nat.succ_pos _
  let d' : ℕ → ℕ → ℕ :=
    fun N ℓ ↦ if ℓ = k₀ then ostrowskiDigit α N k₀ % L else ostrowskiDigit α N ℓ
  let Φ : ℕ → ℕ := fun N ↦ ∑ ℓ ∈ Finset.range K, d' N ℓ * convDen α ℓ
  have hd'_le : ∀ N ℓ, d' N ℓ ≤ ostrowskiDigit α N ℓ := fun N ℓ ↦ by
    dsimp only [d']; split_ifs with h; · subst h; exact Nat.mod_le _ _
    · exact le_rfl
  have hΦ_spec : ∀ N ≤ M, Φ N ≤ N ∧ (∀ ℓ < K, ostrowskiDigit α (Φ N) ℓ = d' N ℓ) := fun N hNM ↦ by
    have hNK : N < convDen α K := lt_of_le_of_lt hNM hM
    have hadm := isOstrowskiAdmissible_of_le_ostrowskiDigit hKL hNK fun ℓ _ ↦ hd'_le N ℓ
    have hle_N : Φ N ≤ N :=
      (Finset.sum_le_sum fun ℓ _ ↦ Nat.mul_le_mul_right _ (hd'_le N ℓ)).trans_eq
        (sum_ostrowskiDigit_mul_convDen_eq hKL hNK)
    exact ⟨hle_N, fun ℓ hℓ ↦ (ostrowskiDigit_unique hKL hadm rfl ℓ hℓ).symm⟩
  set G₀ : Finset ℕ := (Finset.range (M + 1)).filter fun y ↦ ostrowskiDigit α y k₀ ≤ a₀ / W
  have hmaps : ∀ N ∈ Finset.range (M + 1), Φ N ∈ G₀ := fun N hN ↦ by
    have hNM : N ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    obtain ⟨hle_N, hdig⟩ := hΦ_spec N hNM
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [hdig k₀ hk₀]; dsimp only [d']; rw [ite_eq_left rfl]
    have := Nat.mod_lt (ostrowskiDigit α N k₀) hL_pos; omega
  have hpart := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := Finset.range (M + 1)) (t := G₀)
    hmaps
  rw [Finset.card_range] at hpart
  have hdiv_lt : a₀ / L < W := by
    rw [Nat.div_lt_iff_lt_mul hL_pos]; dsimp only [L]
    nlinarith [Nat.div_add_mod a₀ W, Nat.mod_lt a₀ hW]
  have hfiber : ∀ y ∈ G₀, ((Finset.range (M + 1)).filter fun N ↦ Φ N = y).card ≤ W := fun y _ ↦ by
    let quotMap : ℕ → ℕ := fun N ↦ ostrowskiDigit α N k₀ / L
    have hinj : Set.InjOn quotMap ((Finset.range (M + 1)).filter fun N ↦ Φ N = y) := by
      intro N₁ h₁ N₂ h₂ hqeq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at h₁ h₂
      have hN₁K : N₁ < convDen α K := lt_of_le_of_lt (Nat.lt_succ_iff.mp h₁.1) hM
      have hN₂K : N₂ < convDen α K := lt_of_le_of_lt (Nat.lt_succ_iff.mp h₂.1) hM
      obtain ⟨_, hd₁⟩ := hΦ_spec N₁ (Nat.lt_succ_iff.mp h₁.1)
      obtain ⟨_, hd₂⟩ := hΦ_spec N₂ (Nat.lt_succ_iff.mp h₂.1)
      rw [← sum_ostrowskiDigit_mul_convDen_eq hKL hN₁K,
        ← sum_ostrowskiDigit_mul_convDen_eq hKL hN₂K]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓK : ℓ < K := Finset.mem_range.mp hℓ
      have heq_d : d' N₁ ℓ = d' N₂ ℓ := by rw [← hd₁ ℓ hℓK, ← hd₂ ℓ hℓK, h₁.2, h₂.2]
      dsimp only [d'] at heq_d
      by_cases hk : ℓ = k₀
      · subst hk; simp only [↓reduceIte] at heq_d; dsimp only [quotMap] at hqeq
        rw [← Nat.div_add_mod (ostrowskiDigit α N₁ ℓ) L,
          ← Nat.div_add_mod (ostrowskiDigit α N₂ ℓ) L, hqeq, heq_d]
      · simp only [hk, ↓reduceIte] at heq_d; rw [heq_d]
    have hsub_q : ((Finset.range (M + 1)).filter fun N ↦ Φ N = y).image quotMap ⊆
        Finset.range W := fun q hq ↦ by
      obtain ⟨N, hN, rfl⟩ := Finset.mem_image.mp hq
      have hNM : N ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hN).1)
      have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL (lt_of_le_of_lt hNM hM)
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_div_right (hadm.2.1 k₀ hk₀)) hdiv_lt)
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hsub_q).trans_eq (Finset.card_range W)
  calc M + 1 = ∑ y ∈ G₀, ((Finset.range (M + 1)).filter fun N ↦ Φ N = y).card := hpart
    _ ≤ ∑ _y ∈ G₀, W := Finset.sum_le_sum hfiber
    _ = G₀.card * W := by simp only [Finset.sum_const, smul_eq_mul]

/-- Uniform lower bound `1 / (16 * w)` on the proportion of `N ∈ Icc 1 M` satisfying both
`√q_{K - 1} ≤ N` and `b_{K₀ - 1}(N) ≤ a_{K₀} / (8 * w)` whenever `(32 * w) ^ 2 ≤ M`. -/
theorem card_Icc_sqrt_convDen_ostrowskiDigit_le_div_ge {α : ℝ} (hα : Irrational α)
    {w M K₀ : ℕ} (hw : 1 ≤ w) (hM_large : (32 * (w : ℝ)) ^ 2 ≤ (M : ℝ))
    (hK₀ : K₀ ∈ Finset.Icc 1 (cfScaleIndex α M)) :
    let K : ℕ := cfScaleIndex α M
    1 / (16 * (w : ℝ)) ≤
      (((Finset.Icc 1 M).filter fun N : ℕ ↦
        Real.sqrt (convDen α (K - 1) : ℝ) ≤ (N : ℝ) ∧
          (ostrowskiDigit α N (K₀ - 1) : ℝ) ≤
            (cfPartQuotNat α K₀ : ℝ) / (8 * (w : ℝ))).card : ℝ) / (M : ℝ) := by
  classical
  intro K
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hM_ge1024 : (1024 : ℝ) ≤ (M : ℝ) := by nlinarith
  have hM1 : 1 ≤ M := Nat.one_le_cast.mp (by linarith : (1 : ℝ) ≤ (M : ℝ))
  have hMR_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  obtain ⟨hK1, hq_le_M, hM_lt_q⟩ := cfScaleIndex_spec hα hM1
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀
  have hcount := card_ostrowskiDigit_le_div_ge hα hM_lt_q (by omega : K₀ - 1 < K) (W := 8 * w)
    (by omega)
  rw [show K₀ - 1 + 1 = K₀ by omega] at hcount
  set G₀ : Finset ℕ := (Finset.range (M + 1)).filter fun N ↦
    ostrowskiDigit α N (K₀ - 1) ≤ cfPartQuotNat α K₀ / (8 * w)
  set S_M : Finset ℕ := (Finset.Icc 1 M).filter fun N : ℕ ↦
    Real.sqrt (convDen α (K - 1) : ℝ) ≤ (N : ℝ) ∧
      (ostrowskiDigit α N (K₀ - 1) : ℝ) ≤ (cfPartQuotNat α K₀ : ℝ) / (8 * (w : ℝ))
  set C : ℕ := ⌈Real.sqrt (convDen α (K - 1) : ℝ)⌉₊
  have hq_ge1 : (1 : ℝ) ≤ (convDen α (K - 1) : ℝ) := by exact_mod_cast one_le_convDen hα (K - 1)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt (convDen α (K - 1) : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hcov : G₀ ⊆ S_M ∪ Finset.range C := fun N hN ↦ by
    obtain ⟨hNr, hdig⟩ := Finset.mem_filter.mp hN
    have hNM : N ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hNr)
    by_cases hsq : Real.sqrt (convDen α (K - 1) : ℝ) ≤ (N : ℝ)
    · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, hNM⟩, hsq, ?_⟩)
      · exact Nat.succ_le_of_lt (Nat.cast_pos.mp (hsqrt_pos.trans_le hsq))
      · have hdiv : ((cfPartQuotNat α K₀ / (8 * w) : ℕ) : ℝ) ≤
            (cfPartQuotNat α K₀ : ℝ) / ((8 * w : ℕ) : ℝ) := Nat.cast_div_le
        rw [Nat.cast_mul, Nat.cast_ofNat] at hdiv; exact (Nat.cast_le.mpr hdig).trans hdiv
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (Nat.lt_ceil.mpr (lt_of_not_ge hsq)))
  have hcard_cov : G₀.card ≤ S_M.card + C :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_range]))
  have hG₀_real : ((M : ℝ) + 1) / (8 * (w : ℝ)) ≤ (G₀.card : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hcast : ((M + 1 : ℕ) : ℝ) ≤ ((G₀.card * (8 * w) : ℕ) : ℝ) := Nat.cast_le.mpr hcount
    push_cast at hcast; linarith
  have hC_le : (C : ℝ) ≤ Real.sqrt (M : ℝ) + 1 := by
    linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (convDen α (K - 1) : ℝ)),
      Real.sqrt_le_sqrt (Nat.cast_le.mpr hq_le_M : (convDen α (K - 1) : ℝ) ≤ (M : ℝ))]
  have hsqrtM_ge : 32 * (w : ℝ) ≤ Real.sqrt (M : ℝ) := by
    have := Real.sqrt_le_sqrt hM_large; rwa [Real.sqrt_sq (by positivity)] at this
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := by linarith
  have herr_le : (Real.sqrt (M : ℝ) + 1) / (M : ℝ) ≤ 1 / (16 * (w : ℝ)) := by
    calc (Real.sqrt (M : ℝ) + 1) / (M : ℝ)
        ≤ (2 * Real.sqrt (M : ℝ)) / (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by
          rw [Real.mul_self_sqrt hMR_pos.le]
          exact div_le_div_of_nonneg_right (by linarith) hMR_pos.le
      _ = 2 / Real.sqrt (M : ℝ) := by field_simp [hsqrtM_pos.ne']
      _ ≤ 2 / (32 * (w : ℝ)) := div_le_div_of_nonneg_left two_pos.le (by positivity) hsqrtM_ge
      _ = 1 / (16 * (w : ℝ)) := by field_simp; ring
  have hS_ge : ((M : ℝ) + 1) / (8 * (w : ℝ)) - (Real.sqrt (M : ℝ) + 1) ≤ (S_M.card : ℝ) := by
    have hcast : (G₀.card : ℝ) ≤ (S_M.card : ℝ) + (C : ℝ) := by exact_mod_cast hcard_cov
    linarith
  calc 1 / (16 * (w : ℝ)) = 1 / (8 * (w : ℝ)) - 1 / (16 * (w : ℝ)) := by field_simp; ring
    _ ≤ ((M : ℝ) + 1) / ((8 * (w : ℝ)) * (M : ℝ)) - (Real.sqrt (M : ℝ) + 1) / (M : ℝ) := by
        have h1 : 1 / (8 * (w : ℝ)) ≤ ((M : ℝ) + 1) / ((8 * (w : ℝ)) * (M : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
    _ = (((M : ℝ) + 1) / (8 * (w : ℝ)) - (Real.sqrt (M : ℝ) + 1)) / (M : ℝ) := by
        rw [sub_div, div_div]
    _ ≤ (S_M.card : ℝ) / (M : ℝ) := div_le_div_of_nonneg_right hS_ge hMR_pos.le

end OstrowskiDigitModulo

/-! ### 4. Threshold Function `prop35Psi` and Proof of Proposition 3.5 -/

section Proposition35

/-- Explicit monotone divergent threshold function
`ψ(x) = max(x, 0) * log(max(x, 0) + 2) * log(log(max(x, 0) + 16))`. -/
noncomputable def prop35Psi (x : ℝ) : ℝ :=
  max x 0 * Real.log (max x 0 + 2) * Real.log (Real.log (max x 0 + 16))

/-- Definitional unfolding of `prop35Psi`. -/
lemma prop35Psi_def (x : ℝ) :
    prop35Psi x = max x 0 * Real.log (max x 0 + 2) * Real.log (Real.log (max x 0 + 16)) := rfl

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact inv_le_of_inv_le₀ two_pos (by linarith)
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma one_lt_log_max_add_sixteen (x : ℝ) : 1 < Real.log (max x 0 + 16) := by
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
    (lt_of_le_of_lt exp_one_le_four (by linarith [le_max_right x 0]))

/-- `prop35Psi` is monotone on `ℝ`. -/
theorem monotone_prop35Psi : Monotone prop35Psi := fun x y hxy ↦ by
  rw [prop35Psi_def, prop35Psi_def]
  have hm : max x 0 ≤ max y 0 := max_le_max_right 0 hxy
  have hx0 : 0 ≤ max x 0 := le_max_right x 0
  have hl1_pos : 0 < Real.log (max x 0 + 2) := Real.log_pos (by linarith)
  have hl1_le : Real.log (max x 0 + 2) ≤ Real.log (max y 0 + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl2_x : 1 < Real.log (max x 0 + 16) := one_lt_log_max_add_sixteen x
  have hl2_le : Real.log (Real.log (max x 0 + 16)) ≤ Real.log (Real.log (max y 0 + 16)) :=
    Real.log_le_log (zero_lt_one.trans hl2_x) (Real.log_le_log (by linarith) (by linarith))
  exact mul_le_mul (mul_le_mul hm hl1_le hl1_pos.le (le_max_right y 0)) hl2_le
    (Real.log_pos hl2_x).le (mul_nonneg (le_max_right y 0) (hl1_pos.le.trans hl1_le))

/-- `prop35Psi x > 0` for all `x > 0`. -/
theorem prop35Psi_pos {x : ℝ} (hx : 0 < x) : 0 < prop35Psi x := by
  have hl2 : 0 < Real.log (Real.log (x + 16)) := by
    have := one_lt_log_max_add_sixteen x; rw [max_eq_left hx.le] at this; exact Real.log_pos this
  rw [prop35Psi_def, max_eq_left hx.le]
  exact mul_pos (mul_pos hx (Real.log_pos (by linarith))) hl2

/-- Divergence `∑_{k=0}^∞ 1 / prop35Psi (k + 1) = ∞` (`¬ Summable`). -/
theorem not_summable_one_div_prop35Psi_succ :
    ¬ Summable (fun k : ℕ ↦ 1 / prop35Psi (k + 1)) := by
  intro hs
  have hs_shift : Summable (fun j : ℕ ↦ 1 / prop35Psi (((j + 300 : ℕ) : ℝ) + 1)) :=
    (_root_.summable_nat_add_iff 300).mpr hs
  let u : ℕ → ℝ := fun j ↦ ((j + 300 : ℕ) : ℝ) + 17
  let L₁ : ℕ → ℝ := fun j ↦ Real.log (u j)
  let L₂ : ℕ → ℝ := fun j ↦ Real.log (L₁ j)
  let L₃ : ℕ → ℝ := fun j ↦ Real.log (L₂ j)
  have hu_ge : ∀ j, 317 ≤ u j := fun j ↦ by dsimp only [u]; push_cast; linarith
  have hL₁_gt4 : ∀ j, 4 < L₁ j := fun j ↦ by
    have he4 : Real.exp 4 ≤ 256 := by
      rw [show Real.exp 4 = (Real.exp 1) ^ 4 by rw [← Real.exp_nat_mul]; norm_num]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_le_four 4).trans (by norm_num)
    dsimp only [L₁]
    simpa only [Real.log_exp] using
      Real.log_lt_log (Real.exp_pos 4) (lt_of_le_of_lt he4 (by linarith [hu_ge j]))
  have hL₂_pos : ∀ j, 0 < L₂ j := fun j ↦ Real.log_pos (by linarith [hL₁_gt4 j])
  have hstep : ∀ j, L₃ (j + 1) - L₃ j ≤ 1 / prop35Psi (((j + 300 : ℕ) : ℝ) + 1) := fun j ↦ by
    have hu_pos : 0 < u j := by linarith [hu_ge j]
    have hu1_pos : 0 < u (j + 1) := by linarith [hu_ge (j + 1)]
    have hL₁_pos : 0 < L₁ j := by linarith [hL₁_gt4 j]
    have hL₁1_pos : 0 < L₁ (j + 1) := by linarith [hL₁_gt4 (j + 1)]
    have hd_u : u (j + 1) - u j = 1 := by dsimp only [u]; push_cast; ring
    have hd_L₁ : L₁ (j + 1) - L₁ j ≤ 1 / u j := by
      dsimp only [L₁]; rw [← Real.log_div hu1_pos.ne' hu_pos.ne']
      exact (Real.log_le_sub_one_of_pos (div_pos hu1_pos hu_pos)).trans_eq
        (by field_simp [hu_pos.ne']; linarith)
    have hd_L₂ : L₂ (j + 1) - L₂ j ≤ 1 / (u j * L₁ j) := by
      dsimp only [L₂]; rw [← Real.log_div hL₁1_pos.ne' hL₁_pos.ne']
      calc Real.log (L₁ (j + 1) / L₁ j)
          ≤ (L₁ (j + 1) - L₁ j) / L₁ j :=
            (Real.log_le_sub_one_of_pos (div_pos hL₁1_pos hL₁_pos)).trans_eq
              (by field_simp [hL₁_pos.ne'])
        _ ≤ (1 / u j) / L₁ j := div_le_div_of_nonneg_right hd_L₁ hL₁_pos.le
        _ = 1 / (u j * L₁ j) := by rw [div_div]
    have hd_L₃ : L₃ (j + 1) - L₃ j ≤ 1 / (u j * L₁ j * L₂ j) := by
      dsimp only [L₃]; rw [← Real.log_div (hL₂_pos (j + 1)).ne' (hL₂_pos j).ne']
      calc Real.log (L₂ (j + 1) / L₂ j)
          ≤ (L₂ (j + 1) - L₂ j) / L₂ j :=
            (Real.log_le_sub_one_of_pos (div_pos (hL₂_pos (j + 1)) (hL₂_pos j))).trans_eq
              (by field_simp [(hL₂_pos j).ne'])
        _ ≤ (1 / (u j * L₁ j)) / L₂ j := div_le_div_of_nonneg_right hd_L₂ (hL₂_pos j).le
        _ = 1 / (u j * L₁ j * L₂ j) := by rw [div_div]
    refine hd_L₃.trans (one_div_le_one_div_of_le
      (prop35Psi_pos (by positivity : (0 : ℝ) < ((j + 300 : ℕ) : ℝ) + 1)) ?_)
    rw [prop35Psi_def, max_eq_left (by positivity : (0 : ℝ) ≤ ((j + 300 : ℕ) : ℝ) + 1),
      show ((j + 300 : ℕ) : ℝ) + 1 + 16 = u j by dsimp only [u]; ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by dsimp only [u]; linarith)
        (Real.log_le_log (by positivity) (by dsimp only [u]; linarith))
        (Real.log_nonneg (by linarith)) hu_pos.le) (hL₂_pos j).le
  have htend_top : Tendsto
      (fun N : ℕ ↦ ∑ j ∈ Finset.range N, 1 / prop35Psi (((j + 300 : ℕ) : ℝ) + 1))
      atTop atTop := by
    refine tendsto_atTop_mono (f := fun N : ℕ ↦ L₃ N - L₃ 0) (fun N ↦ ?_) ?_
    · rw [← Finset.sum_range_sub L₃ N]; exact Finset.sum_le_sum fun j _ ↦ hstep j
    · have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono (f := fun N : ℕ ↦ (N : ℝ))
        (fun N ↦ by dsimp only [u]; push_cast; linarith) tendsto_natCast_atTop_atTop
      exact (Real.tendsto_log_atTop.comp
        (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hu_top))).atTop_add
        tendsto_const_nhds
  exact not_tendsto_nhds_of_tendsto_atTop htend_top _ hs_shift.hasSum.tendsto_sum_nat

private lemma tendsto_cfScaleIndex_atTop {α : ℝ} (hα : Irrational α) :
    Tendsto (cfScaleIndex α) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro K₁; refine ⟨max 1 (convDen α K₁), fun M hM ↦ ?_⟩
  obtain ⟨_, _, hlt⟩ := cfScaleIndex_spec hα ((le_max_left 1 _).trans hM)
  have hMq : convDen α K₁ ≤ M := (le_max_right 1 _).trans hM
  by_contra hnot
  have hK₁L : (K₁ : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hq_mono := convDen_mono_of_le_cfLength (Nat.lt_of_not_ge hnot).le hK₁L
  omega

private lemma ae_restrict_Ico_irrational :
    ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)), Irrational α := by
  rw [ae_restrict_iff' measurableSet_Ico, ae_iff]
  have hsub : {α : ℝ | ¬ (α ∈ Set.Ico (0 : ℝ) 1 → Irrational α)} ⊆
      Set.range (Rat.cast : ℚ → ℝ) := fun α hα ↦ by
    push Not at hα; obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hα.2; exact ⟨q, hq.symm⟩
  exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)

private lemma eight_mul_trimmed_add_eight_lt_prop35Psi {K N : ℕ}
    (hK2 : 2 ≤ K) (hN_large : Real.exp (Real.exp (Real.exp 260)) ≤ (N : ℝ))
    (hK_log : (K : ℝ) ≤ 4 * Real.log (N : ℝ))
    {T : ℝ} (hT : T ≤ 4 * (K : ℝ) * Real.log (K : ℝ)) :
    8 * T + 8 < prop35Psi (Real.log (N : ℝ)) := by
  set x : ℝ := Real.log (N : ℝ)
  have he260_ge : (261 : ℝ) ≤ Real.exp 260 := by linarith [Real.add_one_le_exp (260 : ℝ)]
  have hee260_ge : (262 : ℝ) ≤ Real.exp (Real.exp 260) := by
    linarith [Real.add_one_le_exp (Real.exp 260)]
  have hx_ge : Real.exp (Real.exp 260) ≤ x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hN_large
  have hx_262 : (262 : ℝ) ≤ x := hee260_ge.trans hx_ge
  have hx_pos : 0 < x := by linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogK_le : Real.log (K : ℝ) ≤ 2 * Real.log (x + 2) := by
    calc Real.log (K : ℝ) ≤ Real.log ((x + 2) ^ 2) :=
          Real.log_le_log hK_pos (hK_log.trans (by nlinarith : 4 * x ≤ (x + 2) ^ 2))
      _ = 2 * Real.log (x + 2) := by rw [Real.log_pow]; norm_num
  have hlog_x2_ge1 : 1 ≤ Real.log (x + 2) := by
    simpa only [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (exp_one_le_four.trans (by linarith))
  have hlhs_le : 8 * T + 8 ≤ 257 * x * Real.log (x + 2) := by
    have hlogK_nn : 0 ≤ Real.log (K : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
    have := mul_le_mul hK_log hlogK_le hlogK_nn (by positivity); nlinarith
  have hll_gt : 260 < Real.log (Real.log (x + 16)) := by
    have h2 : Real.exp 260 < Real.log (x + 16) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) (by linarith)
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 260) h2
  rw [prop35Psi_def, max_eq_left hx_pos.le]
  have hprod_pos : 0 < x * Real.log (x + 2) := mul_pos hx_pos (by linarith)
  nlinarith

/-- **Quantitative upper-density bound `< 1` for symmetric rational-interval differences**: for any
positive integers `u < v` with `2 * v < w`, `Nat.Coprime u w`, and `Nat.Coprime v w`, there exists
`δ ∈ (0, 1)` (`δ = 1 / (16 * w)`) such that for Lebesgue-almost every `α ∈ [0, 1)`,
`{N ≥ 1 | prop35Psi (log N) ≤ |S_N(symRatIntervalDiff u v w, α, 0)|}` — and hence both
`birkhoffPosGeSet` and `birkhoffNegLeSet` at `prop35Psi ∘ log` — have upper natural density at
most `1 - δ`. -/
theorem ae_restrict_Ico_upperNaturalDensity_symRatIntervalDiff_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w)
    (hcu : Nat.Coprime u w) (hcv : Nat.Coprime v w) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
        upperNaturalDensity
          {N : ℕ | 1 ≤ N ∧
            prop35Psi (Real.log (N : ℝ)) ≤
              |periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N|} ≤ 1 - δ ∧
        upperNaturalDensity
          (birkhoffPosGeSet (symRatIntervalDiff u v w) α 0
            (fun N : ℕ ↦ prop35Psi (Real.log (N : ℝ)))) ≤ 1 - δ ∧
        upperNaturalDensity
          (birkhoffNegLeSet (symRatIntervalDiff u v w) α 0
            (fun N : ℕ ↦ prop35Psi (Real.log (N : ℝ)))) ≤ 1 - δ := by
  have hw : 1 ≤ w := by omega
  have hwR : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  let δ : ℝ := 1 / (16 * (w : ℝ))
  refine ⟨δ, ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  filter_upwards [ae_restrict_Ico_irrational,
    GenContFract.ae_restrict_Ico_tendsto_log_convDen_div,
    GenContFract.ae_restrict_Ico_tendsto_trimmedPartQuotSum_div] with α hα hkl hdv
  let Bad : Set ℕ :=
    {N : ℕ | 1 ≤ N ∧
      prop35Psi (Real.log (N : ℝ)) ≤
        |periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N|}
  have hkl_ev : ∀ᶠ k : ℕ in atTop, 1 ≤ Real.log (convDen α k : ℝ) / (k : ℝ) :=
    (hkl.eventually (lt_mem_nhds GenContFract.one_lt_khintchineLevyConst)).mono fun _ h ↦ h.le
  have hdv_ev : ∀ᶠ K : ℕ in atTop,
      (GenContFract.trimmedPartQuotSum α K : ℝ) ≤ 4 * (K : ℝ) * Real.log (K : ℝ) := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at h; linarith
    have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) hlog2_ge
    refine ((hdv.eventually (gt_mem_nhds one_lt_two)).and (eventually_ge_atTop 2)).mono
      fun K ⟨h2, hK2⟩ ↦ ?_
    have hden_pos : 0 < (K : ℝ) * Real.log (K : ℝ) / Real.log 2 :=
      div_pos (mul_pos (Nat.cast_pos.mpr (by omega)) (Real.log_pos (by exact_mod_cast hK2)))
        hlog2_pos
    have hlt := (div_lt_iff₀ hden_pos).mp h2
    have h2div : 2 / Real.log 2 ≤ 4 := by rw [div_le_iff₀ hlog2_pos]; linarith
    have hKL_nn : 0 ≤ (K : ℝ) * Real.log (K : ℝ) :=
      mul_nonneg (Nat.cast_nonneg K) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K)))
    calc (GenContFract.trimmedPartQuotSum α K : ℝ)
        ≤ (2 / Real.log 2) * ((K : ℝ) * Real.log (K : ℝ)) := by
          linarith [show 2 * ((K : ℝ) * Real.log (K : ℝ) / Real.log 2) =
            (2 / Real.log 2) * ((K : ℝ) * Real.log (K : ℝ)) by ring]
      _ ≤ 4 * ((K : ℝ) * Real.log (K : ℝ)) := mul_le_mul_of_nonneg_right h2div hKL_nn
      _ = 4 * (K : ℝ) * Real.log (K : ℝ) := by ring
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp hkl_ev
  obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp hdv_ev
  let K_min : ℕ := max 2 (max (k₁ + 1) (max K₂ (⌈(Real.exp (Real.exp (Real.exp 260))) ^ 2⌉₊ + 1)))
  have hK_ev : ∀ᶠ M : ℕ in atTop, K_min ≤ cfScaleIndex α M :=
    (tendsto_cfScaleIndex_atTop hα).eventually_ge_atTop K_min
  have hBad_dens : upperNaturalDensity Bad ≤ 1 - δ := by
    refine upperNaturalDensity_le_of_eventually_le_const_Icc ?_
    filter_upwards [hK_ev, eventually_ge_atTop ⌈(32 * (w : ℝ)) ^ 2⌉₊] with M hKM hM_sq
    have hM_large : (32 * (w : ℝ)) ^ 2 ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_sq)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by nlinarith
    set K : ℕ := cfScaleIndex α M
    have hK2 : 2 ≤ K := (le_max_left 2 _).trans hKM
    have hk₁_le : k₁ ≤ K - 1 := by
      have : k₁ + 1 ≤ K := ((le_max_left _ _).trans (le_max_right 2 _)).trans hKM; omega
    have hK₂_le : K₂ ≤ K :=
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))).trans hKM
    have hK_exp : ⌈(Real.exp (Real.exp (Real.exp 260))) ^ 2⌉₊ ≤ K - 1 := by
      have : ⌈(Real.exp (Real.exp (Real.exp 260))) ^ 2⌉₊ + 1 ≤ K :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 2 _))).trans hKM
      omega
    obtain ⟨K₀, hK₀, hmax, _⟩ :=
      GenContFract.exists_mem_Icc_trimmedPartQuotSum_eq_sum_erase α (by omega : 1 ≤ K)
    have hcard_good := card_Icc_sqrt_convDen_ostrowskiDigit_le_div_ge hα hw hM_large hK₀
    set S_M : Finset ℕ := (Finset.Icc 1 M).filter fun N : ℕ ↦
      Real.sqrt (convDen α (K - 1) : ℝ) ≤ (N : ℝ) ∧
        (ostrowskiDigit α N (K₀ - 1) : ℝ) ≤ (cfPartQuotNat α K₀ : ℝ) / (8 * (w : ℝ))
    obtain ⟨_, _, hM_lt_q⟩ := cfScaleIndex_spec hα (Nat.cast_pos.mp hM_pos)
    have hdisj : Disjoint (Bad ∩ Set.Icc 1 M) (S_M : Set ℕ) := by
      rw [Set.disjoint_left]
      intro N ⟨hNBad, _⟩ hNS
      rw [Finset.mem_coe, Finset.mem_filter] at hNS
      obtain ⟨hNIcc, hN_sqrt, hN_dig⟩ := hNS
      have hNK : N < convDen α K := lt_of_le_of_lt (Finset.mem_Icc.mp hNIcc).2 hM_lt_q
      have hbirk_le := abs_periodicBirkhoffSum_symRatIntervalDiff_le_of_ostrowskiDigit_le
        hu huv hvw hcu hcv hα hNK hK₀ hmax hN_dig
      have hKL1 : ((K - 1 : ℕ) : ℕ∞) ≤ cfLength α := by
        rw [cfLength_eq_top_iff.mpr hα]; exact le_top
      have hq_ge_K : ((K - 1 : ℕ) : ℝ) ≤ (convDen α (K - 1) : ℝ) :=
        Nat.cast_le.mpr (le_convDen_of_le_cfLength hKL1)
      have hN_exp : Real.exp (Real.exp (Real.exp 260)) ≤ (N : ℝ) := by
        have h1 := Real.sqrt_le_sqrt
          ((Nat.le_ceil _).trans ((Nat.cast_le.mpr hK_exp).trans hq_ge_K))
        rw [Real.sqrt_sq (Real.exp_pos _).le] at h1; exact h1.trans hN_sqrt
      have hK_log : (K : ℝ) ≤ 4 * Real.log (N : ℝ) := by
        have hkm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hkl_k := (le_div_iff₀ hkm1_pos).mp (hk₁ (K - 1) hk₁_le)
        have hq_pos : (0 : ℝ) < (convDen α (K - 1) : ℝ) :=
          Nat.cast_pos.mpr (one_le_convDen hα (K - 1))
        have hlog_sqrt : Real.log (convDen α (K - 1) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
          have h1 := Real.log_le_log (Real.sqrt_pos.mpr hq_pos) hN_sqrt
          rw [Real.log_sqrt hq_pos.le] at h1; linarith
        have hK_le2 : (K : ℝ) ≤ 2 * ((K - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K ≤ 2 * (K - 1))
        linarith
      exact not_le_of_gt
        (hbirk_le.trans_lt
          (eight_mul_trimmed_add_eight_lt_prop35Psi hK2 hN_exp hK_log (hK₂ K hK₂_le)))
        hNBad.2
    have hunion_sub : (Bad ∩ Set.Icc 1 M) ∪ (S_M : Set ℕ) ⊆ Set.Icc 1 M := by
      rintro N (h1 | h2)
      · exact h1.2
      · exact Finset.coe_Icc 1 M ▸ Finset.mem_coe.mpr (Finset.mem_filter.mp h2).1
    have hncard_le : prefixCardIcc Bad M + S_M.card ≤ M := by
      have h1 := Set.ncard_union_eq hdisj
        ((Set.finite_Icc 1 M).subset Set.inter_subset_right) S_M.finite_toSet
      rw [Set.ncard_coe_finset, ← prefixCardIcc_def] at h1
      have h2 := Set.ncard_le_ncard hunion_sub (Set.finite_Icc 1 M)
      have h3 : (Set.Icc 1 M).ncard = M := by
        rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
      omega
    have hdiv_add : (prefixCardIcc Bad M : ℝ) / (M : ℝ) + (S_M.card : ℝ) / (M : ℝ) ≤ 1 := by
      rw [← add_div]; exact (div_le_one hM_pos).mpr (by exact_mod_cast hncard_le)
    change (prefixCardIcc Bad M : ℝ) / (M : ℝ) ≤ 1 - 1 / (16 * (w : ℝ)); linarith [hcard_good]
  have hpos_sub : birkhoffPosGeSet (symRatIntervalDiff u v w) α 0
      (fun N : ℕ ↦ prop35Psi (Real.log (N : ℝ))) ⊆ Bad :=
    fun N ⟨h1, hge⟩ ↦ ⟨h1, hge.trans (le_abs_self _)⟩
  have hneg_sub : birkhoffNegLeSet (symRatIntervalDiff u v w) α 0
      (fun N : ℕ ↦ prop35Psi (Real.log (N : ℝ))) ⊆ Bad :=
    fun N ⟨h1, hle⟩ ↦ ⟨h1, (by linarith : prop35Psi (Real.log (N : ℝ)) ≤
      -periodicBirkhoffSum (symRatIntervalDiff u v w) α 0 N).trans (neg_le_abs _)⟩
  exact ⟨hBad_dens, (upperNaturalDensity_mono hpos_sub).trans hBad_dens,
    (upperNaturalDensity_mono hneg_sub).trans hBad_dens⟩

/-- **Existence of a monotone divergent threshold with upper density `< 1` for symmetric
rational-interval differences**: for any positive integers `u < v` with `2 * v < w`,
`Nat.Coprime u w`, and `Nat.Coprime v w`, there exist a monotone function `ψ : ℝ → ℝ` with
`ψ(x) > 0` for `x > 0` and `∑_{k=0}^∞ 1 / ψ(k + 1) = ∞` and a constant `δ ∈ (0, 1)` such that for
Lebesgue-almost every `α ∈ [0, 1)`, `{N ≥ 1 | S_N(symRatIntervalDiff u v w, α, 0) ≥ ψ(log N)}` has
upper natural density at most `1 - δ`. -/
theorem exists_psi_upperNaturalDensity_symRatIntervalDiff_le {u v w : ℕ}
    (hu : 1 ≤ u) (huv : u < v) (hvw : 2 * v < w)
    (hcu : Nat.Coprime u w) (hcv : Nat.Coprime v w) :
    ∃ ψ : ℝ → ℝ, Monotone ψ ∧ (∀ x, 0 < x → 0 < ψ x) ∧
      ¬ Summable (fun k : ℕ ↦ 1 / ψ (k + 1)) ∧
      ∃ δ ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᵐ α ∂(volume.restrict (Set.Ico (0 : ℝ) 1)),
          upperNaturalDensity
            (birkhoffPosGeSet (symRatIntervalDiff u v w) α 0
              (fun N : ℕ ↦ ψ (Real.log (N : ℝ)))) ≤ 1 - δ := by
  obtain ⟨δ, hδ, hae⟩ :=
    ae_restrict_Ico_upperNaturalDensity_symRatIntervalDiff_le hu huv hvw hcu hcv
  exact ⟨prop35Psi, monotone_prop35Psi, fun _ hx ↦ prop35Psi_pos hx,
    not_summable_one_div_prop35Psi_succ, δ, hδ, hae.mono fun _ h ↦ h.2.1⟩

end Proposition35

end Papers.arxiv_2303_15992
