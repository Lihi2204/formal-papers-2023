module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takiko Sasaki, Shu Takamatsu, Hiroyuki
   Takamura, "The lifespan of classical solutions of one dimensional wave equations with
   semilinear terms of the spatial derivative", arXiv:2306.07070 (v1),
   https://arxiv.org/abs/2306.07070, DOI: https://doi.org/10.3934/math.20231300. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07070.DuhamelTimeDeriv
public import Papers.arxiv_2306_07070.IntegralSystem

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Small-Data Lower Bound on the Lifespan (Theorem 2.1 / Section 3)

Picard iteration scheme `(picardW, picardVt)` for the spatial-derivative integral equation
$w = \varepsilon u_x^0 + \overline{L'}(|w|^p)$, uniform $L^\infty$ bounds and geometric contraction
of $\{w_n\}$ and $\{\partial_t w_n\}$ on `slab T`, convergence to a $C^1(\mathrm{slab}\ T)$ fixed
point, reconstruction of a classical $C^2(\mathbb{R} \times [0, T])$ solution via Proposition 2.1,
and the lifespan lower bound $T \ge C_1 \varepsilon^{-(p - 1)}$ for
$0 < \varepsilon \le \varepsilon_1$ (Theorem 2.1), following Section 3 of `arXiv:2306.07070v1`.

## Main declarations

- `initialDataNorm`, `initialDataNorm_def`, `initialDataNorm_nonneg`,
  `abs_deriv_le_initialDataNorm`, `abs_freeWaveX_le_initialDataNorm`,
  `abs_freeWaveXT_le_initialDataNorm`: initial-data norm $M$ (line 429).
- `picardPair`, `picardW`, `picardVt`: Picard iteration sequences $\{w_n\}$ and
  $\{\partial_t^{[0, T]} w_n\}$ (eqs. 3.1 and 3.2 corrected with initial boundary trace).
- `picard_reg`, `picard_cone`, `picard_bounds`, `picard_w_diff`, `picard_vt_diff`: regularity,
  cone support, uniform bounds (eq. 3.4), and geometric contraction under smallness conditions
  (eqs. 3.5–3.8).
- `exists_classicalSolution_of_smallness`: local existence under
  $2^{p + 2} p (2 M)^{p - 1} \varepsilon^{p - 1} (T + R) \le 1$.
- `exists_classicalSolution_lower_bound`: **Theorem 2.1** (`\label{thm:lower-bound}`, eq. 2.14).

## Source correspondence

- `\label{w_j}`, `\label{w_j_t}` (eqs. 3.1–3.2): `picardPair`, `picardW`, `picardVt`, `picard_reg`.
- `\label{bound_w}`, `\label{condi1}`–`\label{condi4}` (eqs. 3.4–3.8): `picard_bounds`,
  `picard_w_diff`, `picard_vt_diff`.
- `\label{thm:lower-bound}` (Theorem 2.1, eq. 2.14): `exists_classicalSolution_lower_bound`.

## Formalization Notes

In `arXiv:2306.07070v1`, eq. (3.2) omits the initial trace
$\frac{\varepsilon^p}{2}(|f'(x+t)|^p - |f'(x-t)|^p)$ and writes $L'$ in place of $\overline{L'}$;
`picardVt` uses the exact temporal derivative identity from `DuhamelTimeDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_07070

open Set Function MeasureTheory Filter
open scoped Topology ContDiff

/-! ### 1. Initial-data norm and free-wave bounds -/

section InitialDataNorm

/-- Initial-data $C^2 \times C^1$ supremum norm
$M := \sum_{\alpha=0}^2 \|f^{(\alpha)}\|_{L^\infty(\mathbb{R})} +
\sum_{\beta=0}^1 \|g^{(\beta)}\|_{L^\infty(\mathbb{R})}$ (line 429). -/
def initialDataNorm (f g : ℝ → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |f x|) + sSup (Set.range fun x ↦ |deriv f x|) +
    sSup (Set.range fun x ↦ |deriv (deriv f) x|) +
    sSup (Set.range fun x ↦ |g x|) + sSup (Set.range fun x ↦ |deriv g x|)

/-- Definitional formula for `initialDataNorm`. -/
theorem initialDataNorm_def (f g : ℝ → ℝ) :
    initialDataNorm f g =
      sSup (Set.range fun x ↦ |f x|) + sSup (Set.range fun x ↦ |deriv f x|) +
        sSup (Set.range fun x ↦ |deriv (deriv f) x|) +
        sSup (Set.range fun x ↦ |g x|) + sSup (Set.range fun x ↦ |deriv g x|) :=
  rfl

private lemma sSup_abs_range_nonneg (h : ℝ → ℝ) : 0 ≤ sSup (Set.range fun x ↦ |h x|) := by
  by_cases hbdd : BddAbove (Set.range fun x ↦ |h x|)
  · exact (abs_nonneg (h 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Nonnegativity of `initialDataNorm f g`. -/
theorem initialDataNorm_nonneg (f g : ℝ → ℝ) : 0 ≤ initialDataNorm f g := by
  rw [initialDataNorm_def]
  linarith [sSup_abs_range_nonneg f, sSup_abs_range_nonneg (deriv f),
    sSup_abs_range_nonneg (deriv (deriv f)), sSup_abs_range_nonneg g,
    sSup_abs_range_nonneg (deriv g)]

/-- Pointwise bound `|h x| ≤ sSup (Set.range fun z ↦ |h z|)` for continuous `h` supported in
`[-R, R]`. -/
theorem abs_le_sSup_range_of_support {h : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hcont : Continuous h) (hsupp : tsupport h ⊆ {z : ℝ | |z| ≤ R}) (x : ℝ) :
    |h x| ≤ sSup (Set.range fun z ↦ |h z|) := by
  have hK : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn ⟨0, ⟨by linarith, by linarith⟩⟩
    (continuous_norm.comp hcont).continuousOn
  set B : ℝ := max 0 |h z₀|
  have hbdd : BddAbove (Set.range fun z ↦ |h z|) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    dsimp only
    by_cases hz : |z| ≤ R
    · exact (isMaxOn_iff.mp hz₀ z (abs_le.mp hz)).trans (le_max_right 0 _)
    · rw [tsupport_subset_abs_le_iff.mp hsupp z (lt_of_not_ge hz), abs_zero]
      exact le_max_left 0 _
  exact le_csSup hbdd ⟨x, rfl⟩

/-- Pointwise bound `|deriv f x| ≤ initialDataNorm f g`. -/
theorem abs_deriv_le_initialDataNorm {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (x : ℝ) :
    |deriv f x| ≤ initialDataNorm f g := by
  have hf1 : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous
  have h1 := abs_le_sSup_range_of_support hR hf1 (tsupport_deriv_subset_abs_le hf_supp) x
  rw [initialDataNorm_def]
  linarith [sSup_abs_range_nonneg f, sSup_abs_range_nonneg (deriv (deriv f)),
    sSup_abs_range_nonneg g, sSup_abs_range_nonneg (deriv g)]

/-- Pointwise bound `|freeWaveX f g x t| ≤ initialDataNorm f g`. -/
theorem abs_freeWaveX_le_initialDataNorm {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (x t : ℝ) :
    |freeWaveX f g x t| ≤ initialDataNorm f g := by
  have hf1 : Continuous (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous
  have h1 := abs_le_sSup_range_of_support hR hf1 (tsupport_deriv_subset_abs_le hf_supp) (x + t)
  have h2 := abs_le_sSup_range_of_support hR hf1 (tsupport_deriv_subset_abs_le hf_supp) (x - t)
  have h3 := abs_le_sSup_range_of_support hR hg.continuous hg_supp (x + t)
  have h4 := abs_le_sSup_range_of_support hR hg.continuous hg_supp (x - t)
  rw [freeWaveX_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), initialDataNorm_def]
  have htri : |deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)| ≤
      |deriv f (x + t)| + |deriv f (x - t)| + |g (x + t)| + |g (x - t)| := by
    calc |deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)|
        ≤ |deriv f (x + t) + deriv f (x - t) + g (x + t)| + |g (x - t)| := abs_sub _ _
      _ ≤ |deriv f (x + t) + deriv f (x - t)| + |g (x + t)| + |g (x - t)| := by
          linarith [abs_add_le (deriv f (x + t) + deriv f (x - t)) (g (x + t))]
      _ ≤ |deriv f (x + t)| + |deriv f (x - t)| + |g (x + t)| + |g (x - t)| := by
          linarith [abs_add_le (deriv f (x + t)) (deriv f (x - t))]
  linarith [sSup_abs_range_nonneg f, sSup_abs_range_nonneg (deriv (deriv f)),
    sSup_abs_range_nonneg (deriv g)]

/-- Pointwise bound `|freeWaveXT f g x t| ≤ initialDataNorm f g`. -/
theorem abs_freeWaveXT_le_initialDataNorm {f g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (x t : ℝ) :
    |freeWaveXT f g x t| ≤ initialDataNorm f g := by
  have hf2 : Continuous (deriv (deriv f)) :=
    ((contDiff_succ_iff_deriv (n := 0)).mp
      ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous
  have hg1 : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
  have h1 := abs_le_sSup_range_of_support hR hf2
    (tsupport_deriv_subset_abs_le (tsupport_deriv_subset_abs_le hf_supp)) (x + t)
  have h2 := abs_le_sSup_range_of_support hR hf2
    (tsupport_deriv_subset_abs_le (tsupport_deriv_subset_abs_le hf_supp)) (x - t)
  have h3 := abs_le_sSup_range_of_support hR hg1 (tsupport_deriv_subset_abs_le hg_supp) (x + t)
  have h4 := abs_le_sSup_range_of_support hR hg1 (tsupport_deriv_subset_abs_le hg_supp) (x - t)
  rw [freeWaveXT_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), initialDataNorm_def]
  have htri : |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) +
      deriv g (x - t)| ≤
      |deriv (deriv f) (x + t)| + |deriv (deriv f) (x - t)| +
        |deriv g (x + t)| + |deriv g (x - t)| := by
    calc |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t)|
        ≤ |deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t)| +
            |deriv g (x - t)| := abs_add_le _ _
      _ ≤ |deriv (deriv f) (x + t) - deriv (deriv f) (x - t)| + |deriv g (x + t)| +
            |deriv g (x - t)| := by
          linarith [abs_add_le (deriv (deriv f) (x + t) - deriv (deriv f) (x - t))
            (deriv g (x + t))]
      _ ≤ |deriv (deriv f) (x + t)| + |deriv (deriv f) (x - t)| +
            |deriv g (x + t)| + |deriv g (x - t)| := by
          linarith [abs_sub (deriv (deriv f) (x + t)) (deriv (deriv f) (x - t))]
  linarith [sSup_abs_range_nonneg f, sSup_abs_range_nonneg (deriv f), sSup_abs_range_nonneg g]

end InitialDataNorm

/-! ### 2. Picard iteration sequence and contraction estimates -/

section PicardIteration

/-- Coupled Picard iteration `(w_n, (w_n)_t)` (eqs. 3.1 and 3.2 corrected with the exact initial
boundary trace $\frac{1}{2}(|\varepsilon f'(x+t)|^p - |\varepsilon f'(x-t)|^p)$). -/
def picardPair (f g : ℝ → ℝ) (p ε : ℝ) : ℕ → (ℝ → ℝ → ℝ) × (ℝ → ℝ → ℝ)
  | 0 => (fun x t ↦ ε * freeWaveX f g x t, fun x t ↦ ε * freeWaveXT f g x t)
  | n + 1 =>
    let w := (picardPair f g p ε n).1
    let vt := (picardPair f g p ε n).2
    (fun x t ↦ ε * freeWaveX f g x t + duhamelConjDerivOp (fun y s ↦ |w y s| ^ p) x t,
     fun x t ↦ ε * freeWaveXT f g x t +
       (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p) +
       duhamelConjDerivOp (fun y s ↦ p * |w y s| ^ (p - 2) * w y s * vt y s) x t)

/-- The $n$-th Picard iterate $w_n$ for $u_x$. -/
def picardW (f g : ℝ → ℝ) (p ε : ℝ) (n : ℕ) : ℝ → ℝ → ℝ :=
  (picardPair f g p ε n).1

/-- The $n$-th Picard time-derivative iterate $\partial_t^{[0, T]} w_n$. -/
def picardVt (f g : ℝ → ℝ) (p ε : ℝ) (n : ℕ) : ℝ → ℝ → ℝ :=
  (picardPair f g p ε n).2

/-- Regularity, exact temporal derivative, and initial value $w_n(y, 0) = \varepsilon f'(y)$
for every Picard iterate $n \in \mathbb{N}$. -/
theorem picard_reg {f g : ℝ → ℝ} {p ε T : ℝ} (hp : 1 < p) (hT : 0 < T)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (n : ℕ) :
    ContDiffOn ℝ 1 (Function.uncurry (picardW f g p ε n)) (slab T) ∧
      ContinuousOn (Function.uncurry (picardVt f g p ε n)) (slab T) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ picardW f g p ε n x r) (picardVt f g p ε n x t)
          (Set.Icc 0 T) t) ∧
      (∀ y : ℝ, picardW f g p ε n y 0 = ε * deriv f y) := by
  induction n with
  | zero =>
    refine ⟨(contDiffOn_const.mul (contDiff_freeWaveX hf hg).contDiffOn),
      continuousOn_const.mul (continuous_freeWaveXT hf hg).continuousOn, ?_, ?_⟩
    · intro x t _
      exact ((hasDerivAt_freeWaveX_time hf hg x t).const_mul ε).hasDerivWithinAt
    · intro y
      change ε * freeWaveX f g y 0 = ε * deriv f y
      rw [freeWaveX_apply]
      simp only [add_zero, sub_zero]
      ring
  | succ n ih =>
    obtain ⟨hw_c1, hvt_cont, hdt, hw0⟩ := ih
    let w := picardW f g p ε n
    let vt := picardVt f g p ε n
    let nl : ℝ → ℝ → ℝ := fun y s ↦ |w y s| ^ p
    let dnl : ℝ → ℝ → ℝ := fun y s ↦ p * |w y s| ^ (p - 2) * w y s * vt y s
    have hnl_c1 : ContDiffOn ℝ 1 (Function.uncurry nl) (slab T) :=
      (contDiff_one_abs_rpow hp).comp_contDiffOn hw_c1
    let nl_x : ℝ → ℝ → ℝ := fun y s ↦ deriv (fun z ↦ nl z s) y
    have hnlx_cont : ContinuousOn (Function.uncurry nl_x) (slab T) :=
      continuousOn_deriv_space_of_contDiffOn_one_slab hT hnl_c1
    have hnl_dx : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ nl z s) (nl_x y s) y :=
      fun _ _ hs ↦ hasDerivAt_space_of_contDiffOn_one_slab hnl_c1 hs
    have hdnl_cont : ContinuousOn (Function.uncurry dnl) (slab T) :=
      ((continuous_mul_abs_rpow_sub_two hp).comp_continuousOn hw_c1.continuousOn).mul hvt_cont
    have hnl_dt : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ nl y r) (dnl y s) (Set.Icc 0 T) s := by
      intro y s hs
      exact ((hasDerivAt_abs_rpow hp (w y s)).comp_hasDerivWithinAt s (hdt y s hs))
    have hdt_succ : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ picardW f g p ε (n + 1) x r)
          (picardVt f g p ε (n + 1) x t) (Set.Icc 0 T) t := by
      intro x t ht
      have hd0 := ((hasDerivAt_freeWaveX_time hf hg x t).const_mul ε).hasDerivWithinAt
        (s := Set.Icc 0 T)
      have hdL := hasDerivWithinAt_duhamelConjDerivOp_time_eq_vt hT hnl_c1.continuousOn
        hdnl_cont hnl_dt ht (x := x)
      refine (hd0.add hdL).congr_deriv ?_
      change ε * freeWaveXT f g x t +
          ((1 / 2 : ℝ) * (|w (x + t) 0| ^ p - |w (x - t) 0| ^ p) +
            duhamelConjDerivOp dnl x t) =
        ε * freeWaveXT f g x t +
          (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p) +
          duhamelConjDerivOp dnl x t
      dsimp [w]
      rw [hw0 (x + t), hw0 (x - t)]
      ring
    have hvt_succ_cont : ContinuousOn (Function.uncurry (picardVt f g p ε (n + 1))) (slab T) := by
      have hf1 : Continuous (deriv f) :=
        ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2.continuous
      have hp0 : 0 ≤ p := zero_le_one.trans hp.le
      have htr : Continuous (fun q : ℝ × ℝ ↦
          (1 / 2 : ℝ) * (|ε * deriv f (q.1 + q.2)| ^ p - |ε * deriv f (q.1 - q.2)| ^ p)) :=
        continuous_const.mul
          (((continuous_abs.comp (continuous_const.mul
            (hf1.comp (continuous_fst.add continuous_snd)))).rpow_const fun _ ↦ Or.inr hp0).sub
          ((continuous_abs.comp (continuous_const.mul
            (hf1.comp (continuous_fst.sub continuous_snd)))).rpow_const fun _ ↦ Or.inr hp0))
      exact ((continuousOn_const.mul (continuous_freeWaveXT hf hg).continuousOn).add
        htr.continuousOn).add (continuousOn_duhamelConjDerivOp hdnl_cont)
    have hdx_succ : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivAt (fun y ↦ picardW f g p ε (n + 1) y t)
          (ε * freeWaveXX f g x t + duhamelConjDerivOp nl_x x t) x := by
      intro x t ht
      exact ((hasDerivAt_freeWaveX_space hf hg x t).const_mul ε).add
        (hasDerivAt_duhamelConjDerivOp_space_of_space_deriv hnl_c1.continuousOn hnlx_cont
          hnl_dx ht)
    have hwx_succ_cont : ContinuousOn
        (Function.uncurry fun x t ↦ ε * freeWaveXX f g x t + duhamelConjDerivOp nl_x x t)
        (slab T) := by
      have hf2 : Continuous (deriv (deriv f)) :=
        ((contDiff_succ_iff_deriv (n := 0)).mp
          ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2).2.2.continuous
      have hg1 : Continuous (deriv g) := ((contDiff_succ_iff_deriv (n := 0)).mp hg).2.2.continuous
      have h0_xx : Continuous (Function.uncurry (freeWaveXX f g)) := by
        change Continuous fun q : ℝ × ℝ ↦ (1 / 2 : ℝ) *
          (deriv (deriv f) (q.1 + q.2) + deriv (deriv f) (q.1 - q.2) +
            deriv g (q.1 + q.2) - deriv g (q.1 - q.2))
        exact continuous_const.mul
          ((((hf2.comp (continuous_fst.add continuous_snd)).add
            (hf2.comp (continuous_fst.sub continuous_snd))).add
            (hg1.comp (continuous_fst.add continuous_snd))).sub
            (hg1.comp (continuous_fst.sub continuous_snd)))
      exact (continuousOn_const.mul h0_xx.continuousOn).add
        (continuousOn_duhamelConjDerivOp hnlx_cont)
    refine ⟨contDiffOn_one_slab_of_partials hT hwx_succ_cont hvt_succ_cont hdx_succ hdt_succ,
      hvt_succ_cont, hdt_succ, ?_⟩
    intro y
    change ε * freeWaveX f g y 0 + duhamelConjDerivOp nl y 0 = ε * deriv f y
    rw [freeWaveX_apply]
    simp only [duhamelConjDerivOp_apply, intervalIntegral.integral_same, mul_zero, add_zero,
      sub_zero]
    ring

/-- Wave-cone support propagation for every Picard iterate $w_n$ (lines 402–405). -/
theorem picard_cone {f g : ℝ → ℝ} {p ε T R : ℝ} (hp : 1 < p)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (n : ℕ) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → picardW f g p ε n x t = 0 := by
  induction n with
  | zero =>
    intro x t ht hx
    change ε * freeWaveX f g x t = 0
    rw [freeWaveX_eq_zero_of_outside_waveCone hf_supp hg_supp ht.1 hx, mul_zero]
  | succ n ih =>
    intro x t ht hx
    change ε * freeWaveX f g x t +
      duhamelConjDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t = 0
    rw [freeWaveX_eq_zero_of_outside_waveCone hf_supp hg_supp ht.1 hx,
      duhamelConjDerivOp_eq_zero_of_outside_waveCone (fun y s hs hy ↦ by
        rw [ih y s hs hy, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne']) ht hx]
    ring

/-- Uniform $L^\infty$ bounds $\|w_n\| \le 2 M \varepsilon$ and $\|(w_n)_t\| \le 4 M \varepsilon$
under the smallness condition $2^{p+2} p (2 M)^{p-1} \varepsilon^{p-1} (T + R) \le 1$. -/
theorem picard_bounds {f g : ℝ → ℝ} {p ε T R : ℝ} (hp : 1 < p) (hT : 0 < T) (hR : 1 ≤ R)
    (hε : 0 < ε) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ {z : ℝ | |z| ≤ R}) (hg_supp : tsupport g ⊆ {z : ℝ | |z| ≤ R})
    (hM : 0 < initialDataNorm f g)
    (hsmall : 2 ^ (p + 2) * p * (2 * initialDataNorm f g) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1)
    (n : ℕ) :
    (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |picardW f g p ε n x t| ≤ 2 * initialDataNorm f g * ε) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |picardVt f g p ε n x t| ≤ 4 * initialDataNorm f g * ε) := by
  set M := initialDataNorm f g
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h2Me_pos : 0 < 2 * M * ε := by positivity
  have h2Me_pow : (2 * M * ε) ^ p = (2 * M) ^ (p - 1) * ε ^ (p - 1) * (2 * M * ε) := by
    have h1 : (2 * M * ε) ^ p = (2 * M * ε) ^ (p - 1) * (2 * M * ε) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring, Real.rpow_add_one h2Me_pos.ne']
    rw [h1, Real.mul_rpow (by positivity) hε.le]
  have hp_ge1 : (1 : ℝ) ≤ p := hp.le
  have h2p2_ge4 : (4 : ℝ) ≤ 2 ^ (p + 2) := by
    calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
      _ ≤ 2 ^ (p + 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have h_coeff_le : p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1 / 4 := by
    have h1 : 4 * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) ≤
        2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by
      have hnn : 0 ≤ p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by positivity
      calc 4 * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R))
          ≤ 2 ^ (p + 2) * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) :=
            mul_le_mul_of_nonneg_right h2p2_ge4 hnn
        _ = 2 ^ (p + 2) * p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by ring
    linarith
  have h_condi1 : (2 * M * ε) ^ p * (T + R) ≤ M * ε := by
    have hnn : 0 ≤ (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by positivity
    calc (2 * M * ε) ^ p * (T + R)
        = (2 * M * ε) * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) := by rw [h2Me_pow]; ring
      _ ≤ (2 * M * ε) * (p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) := by
          refine mul_le_mul_of_nonneg_left ?_ h2Me_pos.le
          calc (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)
              = 1 * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) := (one_mul _).symm
            _ ≤ p * ((2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R)) :=
                mul_le_mul_of_nonneg_right hp_ge1 hnn
            _ = p * (2 * M) ^ (p - 1) * ε ^ (p - 1) * (T + R) := by ring
      _ ≤ (2 * M * ε) * (1 / 4) := mul_le_mul_of_nonneg_left h_coeff_le h2Me_pos.le
      _ ≤ M * ε := by linarith
  have h_trace_le : (ε * M) ^ p ≤ M * ε := by
    calc (ε * M) ^ p
        ≤ (2 * M * ε) ^ p := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = (2 * M * ε) ^ p * 1 := (mul_one _).symm
      _ ≤ (2 * M * ε) ^ p * (T + R) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg h2Me_pos.le p)
      _ ≤ M * ε := h_condi1
  have h_condi4 : p * (2 * M * ε) ^ (p - 1) * (T + R) ≤ 1 / 2 := by
    rw [Real.mul_rpow (by positivity) hε.le]
    linarith
  induction n with
  | zero =>
    refine ⟨fun x t _ ↦ ?_, fun x t _ ↦ ?_⟩
    · simp only [picardW, picardPair, abs_mul, abs_of_pos hε]
      have h1 := abs_freeWaveX_le_initialDataNorm (g := g) hR0 hf hg hf_supp hg_supp x t
      nlinarith
    · simp only [picardVt, picardPair, abs_mul, abs_of_pos hε]
      have h1 := abs_freeWaveXT_le_initialDataNorm hR0 hf hg hf_supp hg_supp x t
      nlinarith
  | succ n ih =>
    obtain ⟨hw_bdd, hvt_bdd⟩ := ih
    obtain ⟨hw_c1, hvt_cont, _, _⟩ := picard_reg hp hT hf hg n
    refine ⟨fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
    · change |ε * freeWaveX f g x t +
        duhamelConjDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t| ≤ 2 * M * ε
      have hcont_nl : ContinuousOn (Function.uncurry fun y s ↦ |picardW f g p ε n y s| ^ p)
          (slab T) :=
        (Real.continuous_rpow_const (zero_le_one.trans hp.le)).comp_continuousOn
          (continuous_abs.comp_continuousOn hw_c1.continuousOn)
      have h0 : |ε * freeWaveX f g x t| ≤ M * ε := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [abs_freeWaveX_le_initialDataNorm (g := g) hR0 hf hg hf_supp hg_supp x t]
      have h1 : |duhamelConjDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t| ≤
          duhamelDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t := by
        have h := abs_duhamelConjDerivOp_le hcont_nl ht (x := x)
        refine h.trans_eq ?_
        congr 1
        ext y s
        exact abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
      have h2 := duhamelDerivOp_abs_rpow_le hp hR h2Me_pos.le hw_c1.continuousOn hw_bdd ht (x := x)
      linarith [abs_add_le (ε * freeWaveX f g x t)
        (duhamelConjDerivOp (fun y s ↦ |picardW f g p ε n y s| ^ p) x t)]
    · change |ε * freeWaveXT f g x t +
        (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p) +
        duhamelConjDerivOp (fun y s ↦ p * |picardW f g p ε n y s| ^ (p - 2) *
          picardW f g p ε n y s * picardVt f g p ε n y s) x t| ≤ 4 * M * ε
      have h0 : |ε * freeWaveXT f g x t| ≤ M * ε := by
        rw [abs_mul, abs_of_pos hε]
        nlinarith [abs_freeWaveXT_le_initialDataNorm hR0 hf hg hf_supp hg_supp x t]
      have htr : |(1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p)| ≤
          M * ε := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hp_plus : |ε * deriv f (x + t)| ^ p ≤ (ε * M) ^ p := by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_le_one.trans hp.le)
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left
            (abs_deriv_le_initialDataNorm (g := g) hR0 hf hf_supp (x + t)) hε.le
        have hp_minus : |ε * deriv f (x - t)| ^ p ≤ (ε * M) ^ p := by
          refine Real.rpow_le_rpow (abs_nonneg _) ?_ (zero_le_one.trans hp.le)
          rw [abs_mul, abs_of_pos hε]
          exact mul_le_mul_of_nonneg_left
            (abs_deriv_le_initialDataNorm (g := g) hR0 hf hf_supp (x - t)) hε.le
        have hsub : |(|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p)| ≤
            2 * (ε * M) ^ p := by
          have := abs_sub (|ε * deriv f (x + t)| ^ p) (|ε * deriv f (x - t)| ^ p)
          linarith [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (ε * deriv f (x + t))) p),
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (ε * deriv f (x - t))) p)]
        linarith
      let dnl : ℝ → ℝ → ℝ := fun y s ↦ p * |picardW f g p ε n y s| ^ (p - 2) *
        picardW f g p ε n y s * picardVt f g p ε n y s
      have hdnl_cont : ContinuousOn (Function.uncurry dnl) (slab T) :=
        ((continuous_mul_abs_rpow_sub_two hp).comp_continuousOn hw_c1.continuousOn).mul hvt_cont
      have habs_dnl_cont : ContinuousOn (Function.uncurry fun y s ↦ |dnl y s|) (slab T) :=
        continuous_abs.comp_continuousOn hdnl_cont
      have hdom_cont : ContinuousOn (Function.uncurry fun y s ↦
          p * (2 * M * ε) ^ (p - 1) * (4 * M * ε)) (slab T) := continuousOn_const
      have hdom_le : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
          |dnl y s| ≤ p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) := by
        intro y s hs
        dsimp [dnl]
        rw [abs_mul, abs_mul_abs_rpow_sub_two_mul hp]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (abs_nonneg _) (hw_bdd y s hs) (sub_nonneg.mpr hp.le))
            (zero_le_one.trans hp.le))
          (hvt_bdd y s hs) (abs_nonneg _) (by positivity)
      have h2 : |duhamelConjDerivOp dnl x t| ≤
          p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R) := by
        refine (abs_duhamelConjDerivOp_le hdnl_cont ht).trans ?_
        refine (duhamelDerivOp_mono habs_dnl_cont hdom_cont hdom_le ht).trans ?_
        rw [duhamelDerivOp_apply]
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have hnn : 0 ≤ p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) := by positivity
        calc (1 / 2 : ℝ) * (t * (p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) +
              p * (2 * M * ε) ^ (p - 1) * (4 * M * ε)))
            = p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * t := by ring
          _ ≤ p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R) :=
              mul_le_mul_of_nonneg_left (by linarith [ht.2]) hnn
      have h3 : p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R) ≤ 2 * M * ε := by
        calc p * (2 * M * ε) ^ (p - 1) * (4 * M * ε) * (T + R)
            = (p * (2 * M * ε) ^ (p - 1) * (T + R)) * (4 * M * ε) := by ring
          _ ≤ (1 / 2) * (4 * M * ε) := mul_le_mul_of_nonneg_right h_condi4 (by positivity)
          _ = 2 * M * ε := by ring
      have htri := abs_add_le
        (ε * freeWaveXT f g x t +
          (1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p))
        (duhamelConjDerivOp dnl x t)
      have htri2 := abs_add_le (ε * freeWaveXT f g x t)
        ((1 / 2 : ℝ) * (|ε * deriv f (x + t)| ^ p - |ε * deriv f (x - t)| ^ p))
      linarith

end PicardIteration

end Papers.arxiv_2306_07070
