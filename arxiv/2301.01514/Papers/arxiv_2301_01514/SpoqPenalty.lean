module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Zheng, Emilie Chouzenoux, Laurent
   Duval, "PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse
   Spikes", arXiv:2301.01514 (v1), https://arxiv.org/abs/2301.01514v1, DOI:
   https://doi.org/10.1109/LSP.2023.3251891. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# SPOQ / SOOT Norm-Ratio Penalty, Smoothness, Majorization, and Trust-Region Bounds

Formalization of the Smoothed $p$-Over-$q$ (SPOQ) and Smoothed One-Over-Two (SOOT) norm-ratio
sparsity penalties, their differential regularity, local minimality at the origin, trust-region
majorization-minimization (MM) quadratic bounds, and trust-region radius domain analysis from
Zheng, Chouzenoux, and Duval (`arXiv:2301.01514v1`).

## Main declarations

- **SPOQ / SOOT penalty & parameter condition**:
  `Papers.arxiv_2301_01514.ellPAlphaPow`, `Papers.arxiv_2301_01514.ellPAlpha`,
  `Papers.arxiv_2301_01514.ellQEtaPow`, `Papers.arxiv_2301_01514.ellQEta`,
  `Papers.arxiv_2301_01514.spoqPenalty`, `Papers.arxiv_2301_01514.spoqPenalty_eq_sub_log`,
  `Papers.arxiv_2301_01514.SpoqCondition`, `Papers.arxiv_2301_01514.spoqCondition_soot`,
  `Papers.arxiv_2301_01514.spoqCondition_threeQuarters`.
- **Trust-region $\ell_q$-ball complement & MM metric**:
  `Papers.arxiv_2301_01514.closedBallComplement`,
  `Papers.arxiv_2301_01514.closedBallComplement_zero`, `Papers.arxiv_2301_01514.chiQ`,
  `Papers.arxiv_2301_01514.mmDiagWeight`, `Papers.arxiv_2301_01514.mmMetricOp`,
  `Papers.arxiv_2301_01514.loewner_mmMetricOp`, `Papers.arxiv_2301_01514.mmNormSq`,
  `Papers.arxiv_2301_01514.mmNorm`.
- **Smoothness & global Lipschitz gradient**:
  `Papers.arxiv_2301_01514.gradSpoqPenalty`,
  `Papers.arxiv_2301_01514.hasGradientAt_spoqPenalty`,
  `Papers.arxiv_2301_01514.exists_lipschitzWith_gradSpoqPenalty`,
  `Papers.arxiv_2301_01514.hasLipschitzGrad_spoqPenalty`,
  `Papers.arxiv_2301_01514.continuous_gradSpoqPenalty`,
  `Papers.arxiv_2301_01514.contDiff_spoqPenalty`.
- **Strict local minimality of $\bm{0}_N$**:
  `Papers.arxiv_2301_01514.isStrictLocalMin_spoqPenalty_zero`,
  `Papers.arxiv_2301_01514.isLocalMin_spoqPenalty_zero`.
- **Trust-region majorization & unguarded counterexample**:
  `Papers.arxiv_2301_01514.spoqPenalty_majorant_on_closedBallComplement`,
  `Papers.arxiv_2301_01514.composite_majorant_on_closedBallComplement`,
  `Papers.arxiv_2301_01514.counterexample_unguarded_eq14_and_eq16`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.01514v1`) and
`supplementary_final.tex`:

- `main.tex`, Section II-B (`main.tex:208–235`), Eqs. (6)–(9): `ellPAlpha`, `ellQEta`,
  `spoqPenalty`, `SpoqCondition`, `hasGradientAt_spoqPenalty`,
  `exists_lipschitzWith_gradSpoqPenalty`, `contDiff_spoqPenalty`,
  `isStrictLocalMin_spoqPenalty_zero`, `isLocalMin_spoqPenalty_zero`.
- `main.tex`, Section III-B.1 (`main.tex:290–322`), Eqs. (13)–(16): `closedBallComplement`,
  `spoqPenalty_majorant_on_closedBallComplement`, `composite_majorant_on_closedBallComplement`,
  `mmMetricOp`, `chiQ`, `mem_closedBallComplement_lqqNorm`,
  `counterexample_unguarded_eq14_and_eq16`.
- `supplementary_final.tex`, Lemma 1 (`supplementary_final.tex:131–143`): `loewner_mmMetricOp`.

## Formalization Notes

- **Unguarded iterate domain in Eq. (14) and $q$-th power omission in Eq. (16)**:
  In `main.tex` Eq. (13), $\overline{\mathcal{B}}_{q,\rho}$ consists of vectors with
  $\sum_{n=1}^N |s_n|^q \ge \rho^q$, i.e. $\|\bm{s}\|_q \ge \rho$. Eq. (14) states the
  majorization inequality for all $\bm{s} \in \overline{\mathcal{B}}_{q,\rho} \cap C_1$ without
  requiring $\bm{s}_k \in \overline{\mathcal{B}}_{q,\rho}$; moreover, Eq. (16) sets
  $\rho_{k,1} = \sum_{n=1}^N |s_{n,k}|^q$ rather than $(\sum_{n=1}^N |s_{n,k}|^q)^{1/q}$. When
  $\sum_{n=1}^N |s_{n,k}|^q > 1$, one has $\rho_{k,1}^q > \sum_{n=1}^N |s_{n,k}|^q$, so
  $\bm{s}_k \notin \overline{\mathcal{B}}_{q,\rho_{k,1}}$ and Eq. (14) can fail even for
  $\bm{s} \in \overline{\mathcal{B}}_{q,\rho_{k,1}}$ (`counterexample_unguarded_eq14_and_eq16`).
  Requiring $\bm{s}_k \in \overline{\mathcal{B}}_{q,\rho}$ (which holds for all inner steps
  when $\rho_{k,1} = (\sum_{n=1}^N |s_{n,k}|^q)^{1/q}$, see `mem_closedBallComplement_lqqNorm`)
  restores majorization (`spoqPenalty_majorant_on_closedBallComplement`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_01514

/-! ### Private algebraic, norm, and calculus helpers -/

private lemma euclidean_inner_eq_sum {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    inner ℝ x y = ∑ n : Fin N, x n * y n := by
  simp [PiLp.inner_apply, mul_comm]

private lemma sq_add_sq_pos {α : ℝ} (hα : 0 < α) (t : ℝ) : 0 < t ^ 2 + α ^ 2 := by positivity

private lemma sq_rpow_half_eq {α : ℝ} (hα : 0 ≤ α) (p : ℝ) : (α ^ 2) ^ (p / 2) = α ^ p := by
  rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα]; ring_nf

private lemma sq_rpow_sub_one_eq {α : ℝ} (hα : 0 ≤ α) (p : ℝ) :
    (α ^ 2) ^ (p / 2 - 1) = α ^ (p - 2) := by
  rw [← Real.rpow_natCast α 2, ← Real.rpow_mul hα]; ring_nf

private lemma sum_abs_rpow_le_norm_rpow {N : ℕ} {q : ℝ} (hq : 2 ≤ q)
    (z : EuclideanSpace ℝ (Fin N)) : ∑ n : Fin N, |z n| ^ q ≤ ‖z‖ ^ q := by
  have hnorm_sq : ‖z‖ ^ 2 = ∑ n : Fin N, z n ^ 2 := EuclideanSpace.real_norm_sq_eq z
  have hcoord : ∀ n : Fin N, |z n| ≤ ‖z‖ := fun n ↦ by
    have hle : z n ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [hnorm_sq]; exact Finset.single_le_sum (fun m _ ↦ sq_nonneg (z m)) (Finset.mem_univ n)
    simpa only [abs_of_nonneg (norm_nonneg z)] using sq_le_sq.mp hle
  have hsum : ∑ n : Fin N, |z n| ^ q ≤ (∑ n : Fin N, z n ^ 2) * ‖z‖ ^ (q - 2) := by
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun n _ ↦ ?_
    rcases eq_or_ne (z n) 0 with hzn | hzn
    · simp [hzn, Real.zero_rpow (by linarith : q ≠ 0)]
    · have habs : 0 < |z n| := abs_pos.mpr hzn
      calc |z n| ^ q = |z n| ^ ((2 : ℝ) + (q - 2)) := by ring_nf
        _ = z n ^ 2 * |z n| ^ (q - 2) := by
            rw [Real.rpow_add habs 2 (q - 2), Real.rpow_two, sq_abs]
        _ ≤ z n ^ 2 * ‖z‖ ^ (q - 2) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow habs.le (hcoord n) (by linarith)) (sq_nonneg _)
  calc ∑ n : Fin N, |z n| ^ q ≤ (∑ n : Fin N, z n ^ 2) * ‖z‖ ^ (q - 2) := hsum
    _ = ‖z‖ ^ 2 * ‖z‖ ^ (q - 2) := by rw [hnorm_sq]
    _ = ‖z‖ ^ q := by
      rcases eq_or_ne ‖z‖ 0 with hz0 | hz0
      · simp [hz0, Real.zero_rpow (by linarith : q ≠ 0)]
      · rw [← Real.rpow_two, ← Real.rpow_add (lt_of_le_of_ne (norm_nonneg z) hz0.symm)]; ring_nf

private lemma mvt_upper_of_antitone_deriv {s : Set ℝ} (hs : Convex ℝ s) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (f' x) x)
    (hanti : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f' y ≤ f' x)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : f y - f x ≤ f' x * (y - x) := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hsub : Set.Icc y x ⊆ s := hs.ordConnected.out hy hx
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hval : f x - f y = f' ξ * (x - y) :=
      (div_mul_cancel₀ (f x - f y) (sub_pos.mpr hlt).ne').symm.trans
        (congrArg (· * (x - y)) hslope.symm)
    linarith [mul_le_mul_of_nonneg_right
      (hanti ξ (hsub (Set.Ioo_subset_Icc_self hξ)) x hx hξ.2.le) (sub_nonneg.mpr hlt.le)]
  · simp
  · have hsub : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hgt
      (fun z hz ↦ (hf z (hsub hz)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hf z (hsub (Set.Ioo_subset_Icc_self hz)))
    have hval : f y - f x = f' ξ * (y - x) :=
      (div_mul_cancel₀ (f y - f x) (sub_pos.mpr hgt).ne').symm.trans
        (congrArg (· * (y - x)) hslope.symm)
    rw [hval]
    exact mul_le_mul_of_nonneg_right
      (hanti x hx ξ (hsub (Set.Ioo_subset_Icc_self hξ)) hξ.1.le) (sub_nonneg.mpr hgt.le)

private lemma smoothSqRpow_sub_le {p α : ℝ} (hp : 0 < p) (hp2 : p < 2) (hα : 0 < α)
    {u uk : ℝ} (hu : 0 ≤ u) (huk : 0 ≤ uk) :
    (u + α ^ 2) ^ (p / 2) - (uk + α ^ 2) ^ (p / 2) ≤
      (p / 2) * (uk + α ^ 2) ^ (p / 2 - 1) * (u - uk) := by
  have hdiff : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt (fun t : ℝ ↦ (t + α ^ 2) ^ (p / 2))
      ((p / 2) * (x + α ^ 2) ^ (p / 2 - 1)) x := fun x hx ↦ by
    have hpos : 0 < x + α ^ 2 := add_pos_of_nonneg_of_pos hx (sq_pos_of_pos hα)
    have hd1 : HasDerivAt (fun t : ℝ ↦ t + α ^ 2) 1 x := by
      simpa using (hasDerivAt_id x).add_const (α ^ 2)
    exact (hd1.rpow_const (p := p / 2) (Or.inl hpos.ne')).congr_deriv (by ring)
  have hanti : ∀ x ∈ Set.Ici (0 : ℝ), ∀ y ∈ Set.Ici (0 : ℝ), x ≤ y →
      (p / 2) * (y + α ^ 2) ^ (p / 2 - 1) ≤ (p / 2) * (x + α ^ 2) ^ (p / 2 - 1) :=
    fun x hx _ _ hxy ↦ mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx (sq_pos_of_pos hα)) (by linarith) (by linarith)) (by positivity)
  exact mvt_upper_of_antitone_deriv (convex_Ici 0) hdiff hanti
    (Set.mem_Ici.mpr huk) (Set.mem_Ici.mpr hu)

private lemma lp_option_add_le {N : ℕ} {q : ℝ} (hq : 1 ≤ q) (f g : Option (Fin N) → ℝ) :
    (∑ o : Option (Fin N), |f o + g o| ^ q) ^ (1 / q) ≤
      (∑ o : Option (Fin N), |f o| ^ q) ^ (1 / q) +
        (∑ o : Option (Fin N), |g o| ^ q) ^ (1 / q) :=
  Real.Lp_add_le (s := Finset.univ) (f := f) (g := g) hq

/-! ### Section 1: SPOQ / SOOT Definitions and MM Metric -/

section Definitions

/-- Coordinatewise smoothed $p$-power sum $\sum_{n=1}^N ((s_n^2 + \alpha^2)^{p/2} - \alpha^p)$. -/
def ellPAlphaPow {N : ℕ} (p α : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, ((s n ^ 2 + α ^ 2) ^ (p / 2) - α ^ p)

/-- Definitional unfolding of `ellPAlphaPow`. -/
theorem ellPAlphaPow_def {N : ℕ} (p α : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    ellPAlphaPow p α s = ∑ n : Fin N, ((s n ^ 2 + α ^ 2) ^ (p / 2) - α ^ p) := by rfl

@[simp, grind =]
theorem ellPAlphaPow_zero {N : ℕ} (p α : ℝ) (hα : 0 ≤ α) :
    ellPAlphaPow p α (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  simp [ellPAlphaPow, sq_rpow_half_eq hα p]

/-- Nonnegativity of `ellPAlphaPow` for `0 < p` and `0 ≤ α`. -/
theorem ellPAlphaPow_nonneg {N : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (s : EuclideanSpace ℝ (Fin N)) : 0 ≤ ellPAlphaPow p α s :=
  Finset.sum_nonneg fun n _ ↦ sub_nonneg.mpr <| by
    have := Real.rpow_le_rpow (sq_nonneg α) (le_add_of_nonneg_left (sq_nonneg (s n)))
      (by positivity : 0 ≤ p / 2)
    rwa [sq_rpow_half_eq hα p] at this

/-- Strict positivity of `ellPAlphaPow p α s + β ^ p` for `0 < p`, `0 < α`, and `0 < β`. -/
theorem ellPAlphaPow_add_rpow_pos {N : ℕ} {p α β : ℝ} (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β)
    (s : EuclideanSpace ℝ (Fin N)) : 0 < ellPAlphaPow p α s + β ^ p :=
  add_pos_of_nonneg_of_pos (ellPAlphaPow_nonneg hp hα.le s) (Real.rpow_pos_of_pos hβ p)

/-- Smoothed $\ell_{p,\alpha}$ quasi-norm approximation. -/
def ellPAlpha {N : ℕ} (p α : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (ellPAlphaPow p α s) ^ (1 / p)

@[simp, grind =]
theorem ellPAlpha_zero {N : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α) :
    ellPAlpha p α (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  rw [ellPAlpha, ellPAlphaPow_zero p α hα, Real.zero_rpow (by positivity)]

/-- Nonnegativity of `ellPAlpha`. -/
theorem ellPAlpha_nonneg {N : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (s : EuclideanSpace ℝ (Fin N)) : 0 ≤ ellPAlpha p α s :=
  Real.rpow_nonneg (ellPAlphaPow_nonneg hp hα s) _

/-- Raising `ellPAlpha p α s` to the power `p` recovers `ellPAlphaPow p α s`. -/
@[simp, grind =]
theorem ellPAlpha_rpow_p {N : ℕ} {p α : ℝ} (hp : 0 < p) (hα : 0 ≤ α)
    (s : EuclideanSpace ℝ (Fin N)) : ellPAlpha p α s ^ p = ellPAlphaPow p α s := by
  rw [ellPAlpha, ← Real.rpow_mul (ellPAlphaPow_nonneg hp hα s), one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- Smoothed $q$-power sum $\eta^q + \sum_{n=1}^N |s_n|^q$. -/
def ellQEtaPow {N : ℕ} (q η : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  η ^ q + ∑ n : Fin N, |s n| ^ q

/-- Definitional unfolding of `ellQEtaPow`. -/
theorem ellQEtaPow_def {N : ℕ} (q η : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    ellQEtaPow q η s = η ^ q + ∑ n : Fin N, |s n| ^ q := by rfl

@[simp, grind =]
theorem ellQEtaPow_zero {N : ℕ} {q : ℝ} (hq : 0 < q) (η : ℝ) :
    ellQEtaPow q η (0 : EuclideanSpace ℝ (Fin N)) = η ^ q := by
  simp [ellQEtaPow, Real.zero_rpow hq.ne']

/-- Lower bound `η ^ q ≤ ellQEtaPow q η s`. -/
theorem rpow_le_ellQEtaPow {N : ℕ} (q η : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    η ^ q ≤ ellQEtaPow q η s :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)

/-- Strict positivity of `ellQEtaPow q η s` whenever `0 < η`. -/
theorem ellQEtaPow_pos {N : ℕ} (q : ℝ) {η : ℝ} (hη : 0 < η) (s : EuclideanSpace ℝ (Fin N)) :
    0 < ellQEtaPow q η s :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos hη q) (rpow_le_ellQEtaPow q η s)

/-- Smoothed $\ell_{q,\eta}$ norm approximation. -/
def ellQEta {N : ℕ} (q η : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (ellQEtaPow q η s) ^ (1 / q)

@[simp, grind =]
theorem ellQEta_zero {N : ℕ} {q η : ℝ} (hq : 0 < q) (hη : 0 < η) :
    ellQEta q η (0 : EuclideanSpace ℝ (Fin N)) = η := by
  rw [ellQEta, ellQEtaPow_zero hq η, ← Real.rpow_mul hη.le, mul_one_div_cancel hq.ne',
    Real.rpow_one]

/-- Strict positivity of `ellQEta q η s` whenever `0 < η`. -/
theorem ellQEta_pos {N : ℕ} (q : ℝ) {η : ℝ} (hη : 0 < η) (s : EuclideanSpace ℝ (Fin N)) :
    0 < ellQEta q η s := Real.rpow_pos_of_pos (ellQEtaPow_pos q hη s) _

/-- Raising `ellQEta q η s` to the power `q` recovers `ellQEtaPow q η s`. -/
@[simp, grind =]
theorem ellQEta_rpow_q {N : ℕ} {q η : ℝ} (hq : 0 < q) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin N)) : ellQEta q η s ^ q = ellQEtaPow q η s := by
  rw [ellQEta, ← Real.rpow_mul (ellQEtaPow_pos q hη s).le, one_div_mul_cancel hq.ne',
    Real.rpow_one]

/-- Smoothed $p$-Over-$q$ (SPOQ) sparsity penalty. -/
def spoqPenalty {N : ℕ} (p q α β η : ℝ) (s : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.log ((ellPAlpha p α s ^ p + β ^ p) ^ (1 / p) / ellQEta q η s)

/-- Logarithmic difference decomposition of `spoqPenalty` for positive parameters. -/
theorem spoqPenalty_eq_sub_log {N : ℕ} {p q α β η : ℝ} (hp : 0 < p)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (s : EuclideanSpace ℝ (Fin N)) :
    spoqPenalty p q α β η s =
      (1 / p) * Real.log (ellPAlphaPow p α s + β ^ p) - (1 / q) * Real.log (ellQEtaPow q η s) := by
  have hnum_inner : 0 < ellPAlphaPow p α s + β ^ p := ellPAlphaPow_add_rpow_pos hp hα hβ s
  have hnum_eq : ellPAlpha p α s ^ p + β ^ p = ellPAlphaPow p α s + β ^ p := by
    rw [ellPAlpha_rpow_p hp hα.le s]
  have hnum_pos : 0 < (ellPAlpha p α s ^ p + β ^ p) ^ (1 / p) :=
    hnum_eq ▸ Real.rpow_pos_of_pos hnum_inner _
  rw [spoqPenalty, Real.log_div hnum_pos.ne' (ellQEta_pos q hη s).ne', hnum_eq,
    Real.log_rpow hnum_inner, ellQEta, Real.log_rpow (ellQEtaPow_pos q hη s)]

/-- Value of `spoqPenalty` at the origin `0 : EuclideanSpace ℝ (Fin N)`. -/
@[simp, grind =]
theorem spoqPenalty_zero {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    spoqPenalty p q α β η (0 : EuclideanSpace ℝ (Fin N)) = Real.log β - Real.log η := by
  rw [spoqPenalty_eq_sub_log hp hα hβ hη, ellPAlphaPow_zero p α hα.le, zero_add,
    ellQEtaPow_zero hq η, Real.log_rpow hβ, Real.log_rpow hη, ← mul_assoc, ← mul_assoc,
    one_div_mul_cancel hp.ne', one_div_mul_cancel hq.ne', one_mul, one_mul]

/-- Parameter condition ensuring that $\bm{0}_N$ is a strict local minimizer of `spoqPenalty`. -/
def SpoqCondition (p q α β η : ℝ) : Prop :=
  2 < q ∨ (q = 2 ∧ β ^ p < η ^ 2 * α ^ (p - 2))

/-- Characterization of `SpoqCondition`. -/
@[simp, grind =]
theorem spoqCondition_iff {p q α β η : ℝ} :
    SpoqCondition p q α β η ↔ 2 < q ∨ (q = 2 ∧ β ^ p < η ^ 2 * α ^ (p - 2)) := by exact Iff.rfl

/-- The canonical SOOT parameter setting $(p, q) = (1, 2)$ with $\alpha = 7 \times 10^{-7}$ and
$\beta = \eta = 1$ (Section IV-C) satisfies Condition (9) (`SpoqCondition`). -/
theorem spoqCondition_soot : SpoqCondition 1 2 (7 / 10000000) 1 1 :=
  Or.inr ⟨rfl, by
    rw [Real.rpow_one, one_pow, one_mul, show (1 - 2 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num⟩

/-- The canonical SPOQ parameter setting $(p, q) = (3/4, 2)$ with
$\alpha = 7 \times 10^{-7}$ and $\beta = \eta = 1$ (Section IV-C) satisfies Condition (9)
(`SpoqCondition`). -/
theorem spoqCondition_threeQuarters : SpoqCondition (3 / 4) 2 (7 / 10000000) 1 1 :=
  Or.inr ⟨rfl, by
    rw [Real.one_rpow, one_pow, one_mul]
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg
      (by norm_num : (0 : ℝ) < 7 / 10000000) (by norm_num : (7 / 10000000 : ℝ) < 1)
      (by norm_num : (3 / 4 - 2 : ℝ) < 0)⟩

/-- Trust-region $\ell_q$-ball complement
$\overline{\mathcal{B}}_{q,\rho} =
\{\bm{s} \in \mathbb{R}^N \mid \rho^q \le \sum_{n=1}^N |s_n|^q\}$. -/
def closedBallComplement {N : ℕ} (q ρ : ℝ) : Set (EuclideanSpace ℝ (Fin N)) :=
  {s | ρ ^ q ≤ ∑ n : Fin N, |s n| ^ q}

/-- Membership characterization for `closedBallComplement`. -/
@[simp, grind =]
theorem mem_closedBallComplement_iff {N : ℕ} {q ρ : ℝ} {s : EuclideanSpace ℝ (Fin N)} :
    s ∈ closedBallComplement q ρ ↔ ρ ^ q ≤ ∑ n : Fin N, |s n| ^ q := by exact Iff.rfl

/-- For `0 < q`, setting $\rho = 0$ makes $\overline{\mathcal{B}}_{q,0}$ the entire space. -/
@[simp, grind =]
theorem closedBallComplement_zero {N : ℕ} {q : ℝ} (hq : 0 < q) :
    closedBallComplement q 0 = (Set.univ : Set (EuclideanSpace ℝ (Fin N))) := by
  ext s
  simp only [mem_closedBallComplement_iff, Real.zero_rpow hq.ne', Set.mem_univ, iff_true]
  exact Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q

/-- `closedBallComplement q ρ` is antitone in $\rho \ge 0$ when `0 < q`. -/
theorem closedBallComplement_antitone {N : ℕ} {q ρ₁ ρ₂ : ℝ} (hq : 0 < q)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    (closedBallComplement q ρ₂ : Set (EuclideanSpace ℝ (Fin N))) ⊆ closedBallComplement q ρ₁ :=
  fun _ hs ↦ le_trans (Real.rpow_le_rpow hρ₁ hρ hq.le) hs

/-- Every vector `sk` belongs to `closedBallComplement q ρ` for its own $\ell_q$-norm radius
$\rho = (\sum_{n=1}^N |s_{k,n}|^q)^{1/q}$. -/
theorem mem_closedBallComplement_lqqNorm {N : ℕ} {q : ℝ} (hq : 0 < q)
    (sk : EuclideanSpace ℝ (Fin N)) :
    sk ∈ closedBallComplement q ((∑ n : Fin N, |sk n| ^ q) ^ (1 / q)) := by
  have hsum : 0 ≤ ∑ n : Fin N, |sk n| ^ q :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  rw [mem_closedBallComplement_iff, ← Real.rpow_mul hsum, one_div_mul_cancel hq.ne', Real.rpow_one]

/-- Every vector `sk` belongs to `closedBallComplement q ρ` whenever
$0 \le \rho \le (\sum_{n=1}^N |s_{k,n}|^q)^{1/q}$ and `0 < q`. -/
theorem mem_closedBallComplement_of_le_lqqNorm {N : ℕ} {q ρ : ℝ} (hq : 0 < q) (hρ : 0 ≤ ρ)
    (sk : EuclideanSpace ℝ (Fin N)) (h : ρ ≤ (∑ n : Fin N, |sk n| ^ q) ^ (1 / q)) :
    sk ∈ closedBallComplement q ρ :=
  closedBallComplement_antitone hq hρ h (mem_closedBallComplement_lqqNorm hq sk)

/-- Trust-region curvature constant $\chi_{q,\rho} = (q - 1) / (\eta^q + \rho^q)^{2/q}$. -/
def chiQ (q η ρ : ℝ) : ℝ := (q - 1) / (η ^ q + ρ ^ q) ^ (2 / q)

/-- Definitional unfolding of `chiQ`. -/
theorem chiQ_def (q η ρ : ℝ) : chiQ q η ρ = (q - 1) / (η ^ q + ρ ^ q) ^ (2 / q) := by rfl

/-- Positivity of `chiQ` for `2 ≤ q`, `0 < η`, and `0 ≤ ρ`. -/
theorem chiQ_pos {q η ρ : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hρ : 0 ≤ ρ) : 0 < chiQ q η ρ :=
  div_pos (by linarith) (Real.rpow_pos_of_pos
    (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hη q) (Real.rpow_nonneg hρ q)) _)

/-- Uniform upper bound `chiQ q η ρ ≤ (q - 1) / η ^ 2` for `2 ≤ q`, `0 < η`, and `0 ≤ ρ`. -/
theorem chiQ_le_div_sq {q η ρ : ℝ} (hq : 2 ≤ q) (hη : 0 < η) (hρ : 0 ≤ ρ) :
    chiQ q η ρ ≤ (q - 1) / η ^ 2 := by
  have hrpow := Real.rpow_le_rpow (Real.rpow_pos_of_pos hη q).le
    (le_add_of_nonneg_right (Real.rpow_nonneg hρ q)) (by positivity : 0 ≤ 2 / q)
  have hη2 : (η ^ q) ^ (2 / q) = η ^ 2 := by
    rw [← Real.rpow_mul hη.le, mul_div_cancel₀ _ (lt_of_lt_of_le two_pos hq).ne']; norm_num
  rw [hη2] at hrpow; exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hη) hrpow

/-- Diagonal entry $n$ of the Majorization-Minimization (MM) metric $\bm{A}_{1,\rho}(\bm{s}_k)$. -/
def mmDiagWeight {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ)
    (sk : EuclideanSpace ℝ (Fin N)) (n : Fin N) : ℝ :=
  Λ₁ + lam * chiQ q η ρ +
    lam * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)

/-- Definitional unfolding of `mmDiagWeight`. -/
theorem mmDiagWeight_def {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ)
    (sk : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    mmDiagWeight Λ₁ lam p q α β η ρ sk n =
      Λ₁ + lam * chiQ q η ρ +
        lam * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p) := by rfl

/-- Lower bound `Λ₁ ≤ mmDiagWeight Λ₁ lam p q α β η ρ sk n` under standing parameter bounds. -/
theorem mmDiagWeight_ge_left {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hlam : 0 ≤ lam)
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    Λ₁ ≤ mmDiagWeight Λ₁ lam p q α β η ρ sk n := by
  have h1 : 0 ≤ lam * chiQ q η ρ := mul_nonneg hlam (chiQ_pos hq hη hρ).le
  have h2 : 0 ≤ lam * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p) :=
    div_nonneg (mul_nonneg hlam (Real.rpow_nonneg (sq_add_sq_pos hα _).le _))
      (ellPAlphaPow_add_rpow_pos hp hα hβ sk).le
  dsimp only [mmDiagWeight]; linarith

/-- Strict positivity of `mmDiagWeight` when `0 < Λ₁` and `0 ≤ lam`. -/
theorem mmDiagWeight_pos {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam)
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    0 < mmDiagWeight Λ₁ lam p q α β η ρ sk n :=
  lt_of_lt_of_le hΛ₁ (mmDiagWeight_ge_left hlam hp hq hα hβ hη hρ sk n)

/-- Uniform upper bound on `mmDiagWeight` independent of `sk`, `ρ ≥ 0`, and `n`. -/
theorem mmDiagWeight_le_upper {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hlam : 0 ≤ lam)
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    mmDiagWeight Λ₁ lam p q α β η ρ sk n ≤
      Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p) := by
  have hrpow : (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) ≤ α ^ (p - 2) := by
    rw [← sq_rpow_sub_one_eq hα.le p]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hα)
      (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
  have hdiv := div_le_div₀ (Real.rpow_nonneg hα.le _) hrpow (Real.rpow_pos_of_pos hβ p)
    (le_add_of_nonneg_left (ellPAlphaPow_nonneg hp hα.le sk))
  dsimp only [mmDiagWeight]
  have hm1 := mul_le_mul_of_nonneg_left (chiQ_le_div_sq hq hη hρ) hlam
  have hm2 : lam * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p) ≤
      lam * (α ^ (p - 2) / β ^ p) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hdiv hlam
  linarith

/-- Symmetric positive-definite diagonal MM metric operator
$\bm{A}_{1,\rho}(\bm{s}_k) : \mathbb{R}^N \to \mathbb{R}^N$. -/
def mmMetricOp {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun n ↦
      mmDiagWeight Λ₁ lam p q α β η ρ sk n • PiLp.proj 2 (fun _ : Fin N ↦ ℝ) n)

/-- Coordinate evaluation of `mmMetricOp`. -/
@[simp, grind =]
theorem mmMetricOp_apply {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk z : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    mmMetricOp Λ₁ lam p q α β η ρ sk z n = mmDiagWeight Λ₁ lam p q α β η ρ sk n * z n := by rfl

/-- Weighted quadratic form
$\|\bm{z}\|_{\bm{A}_{1,\rho}(\bm{s}_k)}^2 = \bm{z}^\top \bm{A}_{1,\rho}(\bm{s}_k) \bm{z}$. -/
def mmNormSq {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n : Fin N, mmDiagWeight Λ₁ lam p q α β η ρ sk n * z n ^ 2

/-- Definitional unfolding of `mmNormSq`. -/
theorem mmNormSq_def {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk z : EuclideanSpace ℝ (Fin N)) :
    mmNormSq Λ₁ lam p q α β η ρ sk z =
      ∑ n : Fin N, mmDiagWeight Λ₁ lam p q α β η ρ sk n * z n ^ 2 := by rfl

/-- Weighted MM norm
$\|\bm{z}\|_{\bm{A}_{1,\rho}(\bm{s}_k)} = \sqrt{\|\bm{z}\|_{\bm{A}_{1,\rho}(\bm{s}_k)}^2}$. -/
def mmNorm {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.sqrt (mmNormSq Λ₁ lam p q α β η ρ sk z)

/-- Symmetry of `mmMetricOp` with respect to the Euclidean inner product. -/
theorem inner_mmMetricOp_symm {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ)
    (sk x y : EuclideanSpace ℝ (Fin N)) :
    inner ℝ x (mmMetricOp Λ₁ lam p q α β η ρ sk y) =
      inner ℝ (mmMetricOp Λ₁ lam p q α β η ρ sk x) y := by
  simp only [euclidean_inner_eq_sum, mmMetricOp_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Identity between `inner ℝ z (mmMetricOp ... z)` and `mmNormSq`. -/
@[simp, grind =]
theorem inner_mmMetricOp_eq_mmNormSq {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ)
    (sk z : EuclideanSpace ℝ (Fin N)) :
    inner ℝ z (mmMetricOp Λ₁ lam p q α β η ρ sk z) = mmNormSq Λ₁ lam p q α β η ρ sk z := by
  simp only [euclidean_inner_eq_sum, mmMetricOp_apply, mmNormSq]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Nonnegativity of `mmNormSq`. -/
theorem mmNormSq_nonneg {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam)
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk z : EuclideanSpace ℝ (Fin N)) : 0 ≤ mmNormSq Λ₁ lam p q α β η ρ sk z :=
  Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n).le (sq_nonneg _)

/-- Nonnegativity of `mmNorm`. -/
theorem mmNorm_nonneg {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk z : EuclideanSpace ℝ (Fin N)) :
    0 ≤ mmNorm Λ₁ lam p q α β η ρ sk z := Real.sqrt_nonneg _

/-- Squaring `mmNorm` recovers `mmNormSq`. -/
@[simp, grind =]
theorem mmNorm_sq {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam)
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk z : EuclideanSpace ℝ (Fin N)) :
    mmNorm Λ₁ lam p q α β η ρ sk z ^ 2 = mmNormSq Λ₁ lam p q α β η ρ sk z :=
  Real.sq_sqrt (mmNormSq_nonneg hΛ₁ hlam hp hq hα hβ hη hρ sk z)

/-- Positive definiteness of `mmNormSq`: `mmNormSq ... z = 0 ↔ z = 0`. -/
theorem mmNormSq_eq_zero_iff {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam)
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk z : EuclideanSpace ℝ (Fin N)) :
    mmNormSq Λ₁ lam p q α β η ρ sk z = 0 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, by rintro rfl; simp [mmNormSq]⟩
  rw [mmNormSq, Finset.sum_eq_zero_iff_of_nonneg (fun n _ ↦
    mul_nonneg (mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n).le (sq_nonneg _))] at hz
  ext n
  rcases mul_eq_zero.mp (hz n (Finset.mem_univ n)) with hw | hsq
  · exact absurd hw (mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n).ne'
  · exact sq_eq_zero_iff.mp hsq

/-- Uniform Loewner sandwich
$\Lambda_1 \|\bm{z}\|^2 \le \langle \bm{z}, \bm{A}_{1,\rho}(\bm{s}_k)\bm{z}\rangle \le
\overline{\lambda} \|\bm{z}\|^2$
independent of $\bm{s}_k$ and $\rho \ge 0$. -/
theorem loewner_mmMetricOp {N : ℕ} {Λ₁ lam p q α β η ρ : ℝ} (hlam : 0 ≤ lam)
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk z : EuclideanSpace ℝ (Fin N)) :
    Λ₁ * ‖z‖ ^ 2 ≤ inner ℝ z (mmMetricOp Λ₁ lam p q α β η ρ sk z) ∧
      inner ℝ z (mmMetricOp Λ₁ lam p q α β η ρ sk z) ≤
        (Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p)) * ‖z‖ ^ 2 := by
  rw [inner_mmMetricOp_eq_mmNormSq, mmNormSq, EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (mmDiagWeight_ge_left hlam hp hq hα hβ hη hρ sk n) (sq_nonneg _),
    Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right
      (mmDiagWeight_le_upper hlam hp hp2 hq hα hβ hη hρ sk n) (sq_nonneg _)⟩

end Definitions

/-! ### Section 2: Gradient of $\Psi$, $C^1$-Smoothness, and Global Lipschitz Gradient -/

section SmoothnessAndLipschitz

/-- Exact Euclidean gradient $\nabla \Psi(\bm{s})$ of the SPOQ penalty. -/
def gradSpoqPenalty {N : ℕ} (p q α β η : ℝ) (s : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun n : Fin N ↦
    s n * (s n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α s + β ^ p) -
      s n * |s n| ^ (q - 2) / ellQEtaPow q η s

/-- Coordinate evaluation of `gradSpoqPenalty`. -/
@[simp, grind =]
theorem gradSpoqPenalty_apply {N : ℕ} (p q α β η : ℝ) (s : EuclideanSpace ℝ (Fin N))
    (n : Fin N) :
    gradSpoqPenalty p q α β η s n =
      s n * (s n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α s + β ^ p) -
        s n * |s n| ^ (q - 2) / ellQEtaPow q η s := by rfl

/-- The gradient of `spoqPenalty` vanishes at the origin. -/
@[simp, grind =]
theorem gradSpoqPenalty_zero {N : ℕ} (p q α β η : ℝ) :
    gradSpoqPenalty p q α β η (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext n; simp [gradSpoqPenalty_apply]

private lemma hasDerivAt_smoothSqRpow {p α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x ^ 2 + α ^ 2) ^ (p / 2))
      (p * t * (t ^ 2 + α ^ 2) ^ (p / 2 - 1)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + α ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (α ^ 2)
  exact (h1.rpow_const (p := p / 2) (Or.inl (sq_add_sq_pos hα t).ne')).congr_deriv (by ring)

private lemma hasDerivAt_absRpow_gradTerm {q : ℝ} (hq : 2 ≤ q) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * |x| ^ (q - 2)) ((q - 1) * |t| ^ (q - 2)) t := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [sub_self, Real.rpow_zero, mul_one]; exact (hasDerivAt_id t).congr_deriv (by norm_num)
  · have hq2_pos : 0 < q - 2 := sub_pos.mpr hq2
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have hneg : 0 < -t := neg_pos.mpr ht
      refine (((hasDerivAt_id t).mul ((hasDerivAt_neg t).rpow_const (p := q - 2)
        (Or.inl hneg.ne'))).congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
        fun x hx ↦ by rw [abs_of_neg hx]; rfl)).congr_deriv ?_
      have hpow : (-t) ^ (q - 2) = (-t) * (-t) ^ (q - 2 - 1) := by
        conv_lhs => rw [show q - 2 = 1 + (q - 2 - 1) by ring]
        rw [Real.rpow_add hneg, Real.rpow_one]
      simp only [id_eq]; rw [abs_of_neg ht, hpow]; ring
    · simp only [abs_zero, Real.zero_rpow hq2_pos.ne', mul_zero]
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      simp only [zero_add, abs_zero, Real.zero_rpow hq2_pos.ne', mul_zero, sub_zero, smul_zero]
      rw [Asymptotics.isLittleO_iff]; intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (Real.rpow_pos_of_pos hc (1 / (q - 2)))]
        with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) _)]
      have hpow : |h| ^ (q - 2) ≤ c :=
        (Real.rpow_le_rpow (abs_nonneg h) hh.le hq2_pos.le).trans_eq
          (by rw [← Real.rpow_mul hc.le, one_div_mul_cancel hq2_pos.ne', Real.rpow_one])
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hpow (abs_nonneg h)
    · refine (((hasDerivAt_id t).mul ((hasDerivAt_id t).rpow_const (p := q - 2)
        (Or.inl ht.ne'))).congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
        fun x hx ↦ by rw [abs_of_pos hx]; rfl)).congr_deriv ?_
      have hpow : t ^ (q - 2) = t * t ^ (q - 2 - 1) := by
        conv_lhs => rw [show q - 2 = 1 + (q - 2 - 1) by ring]
        rw [Real.rpow_add ht, Real.rpow_one]
      simp only [id_eq]; rw [abs_of_pos ht, hpow]; ring

private lemma hasDerivAt_absRpow {q : ℝ} (hq : 2 ≤ q) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ q) (q * t * |t| ^ (q - 2)) t := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  have heq : (fun x : ℝ ↦ x * (x * |x| ^ (q - 2))) = (fun x : ℝ ↦ |x| ^ q) := by
    ext x; rcases eq_or_ne x 0 with rfl | hx
    · simp [Real.zero_rpow hq0.ne']
    · rw [← mul_assoc, ← sq, ← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]; ring_nf
  rw [← heq]
  exact ((hasDerivAt_id t).mul (hasDerivAt_absRpow_gradTerm hq t)).congr_deriv
    (by simp only [id_eq]; ring)

private lemma hasDerivAt_smoothSqRpow_gradTerm {p α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x * (x ^ 2 + α ^ 2) ^ (p / 2 - 1))
      ((t ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * t ^ 2 + α ^ 2)) t := by
  have hpos : 0 < t ^ 2 + α ^ 2 := sq_add_sq_pos hα t
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 + α ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (α ^ 2)
  refine ((hasDerivAt_id t).mul (h1.rpow_const (p := p / 2 - 1) (Or.inl hpos.ne'))).congr_deriv ?_
  have hsplit : (t ^ 2 + α ^ 2) ^ (p / 2 - 1) =
      (t ^ 2 + α ^ 2) ^ (p / 2 - 2) * (t ^ 2 + α ^ 2) := by
    conv_lhs => rw [show p / 2 - 1 = (p / 2 - 2) + 1 by ring]
    rw [Real.rpow_add hpos, Real.rpow_one]
  simp only [id_eq]; rw [show p / 2 - 1 - 1 = p / 2 - 2 by ring, hsplit]; ring

private lemma hasFDerivAt_ellPAlphaPow_add {N : ℕ} {p α β : ℝ} (hα : 0 < α)
    (s : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ellPAlphaPow p α x + β ^ p)
      (∑ n : Fin N, (p * s n * (s n ^ 2 + α ^ 2) ^ (p / 2 - 1)) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) n) s :=
  (HasFDerivAt.fun_sum fun n _ ↦ ((hasDerivAt_smoothSqRpow hα (s n)).comp_hasFDerivAt s
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) n).hasFDerivAt).sub_const (α ^ p)).add_const (β ^ p)

private lemma hasFDerivAt_ellQEtaPow {N : ℕ} {q : ℝ} (hq : 2 ≤ q) (η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ellQEtaPow q η x)
      (∑ n : Fin N, (q * s n * |s n| ^ (q - 2)) •
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) n) s :=
  (HasFDerivAt.fun_sum fun n _ ↦ (hasDerivAt_absRpow hq (s n)).comp_hasFDerivAt s
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) n).hasFDerivAt).const_add (η ^ q)

/-- Exact Fréchet/Euclidean gradient of `spoqPenalty` at every point `s : EuclideanSpace ℝ (Fin N)`
for `0 < p`, `2 ≤ q`, `0 < α`, `0 < β`, and `0 < η`. -/
theorem hasGradientAt_spoqPenalty {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (s : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (spoqPenalty p q α β η) (gradSpoqPenalty p q α β η s) s := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  have hDp_pos : 0 < ellPAlphaPow p α s + β ^ p := ellPAlphaPow_add_rpow_pos hp hα hβ s
  have hDq_pos : 0 < ellQEtaPow q η s := ellQEtaPow_pos q hη s
  have hsub := (((hasFDerivAt_ellPAlphaPow_add (β := β) hα s).log hDp_pos.ne').const_mul
    (1 / p)).sub (((hasFDerivAt_ellQEtaPow hq η s).log hDq_pos.ne').const_mul (1 / q))
  rw [show (fun x ↦ (1 / p) * Real.log (ellPAlphaPow p α x + β ^ p)) -
      (fun x ↦ (1 / q) * Real.log (ellQEtaPow q η x)) = spoqPenalty p q α β η from
    funext fun x ↦ (spoqPenalty_eq_sub_log hp hα hβ hη x).symm] at hsub
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsub using 1; ext h
  simp only [InnerProductSpace.toDual_apply_apply, euclidean_inner_eq_sum, gradSpoqPenalty_apply,
    FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply, PiLp.proj_apply, smul_eq_mul, sub_mul, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hp.ne', hq0.ne', hDp_pos.ne', hDq_pos.ne']

private lemma smoothSqRpow_gradTerm_sq_le {p α : ℝ} (hp : 0 < p) (hp2 : p < 2) (hα : 0 < α)
    (t : ℝ) :
    (t * (t ^ 2 + α ^ 2) ^ (p / 2 - 1)) ^ 2 ≤
      (2 * α ^ (p - 2) / p) * ((t ^ 2 + α ^ 2) ^ (p / 2) - α ^ p) := by
  have hpos : 0 < t ^ 2 + α ^ 2 := sq_add_sq_pos hα t
  have hconc := smoothSqRpow_sub_le hp hp2 hα le_rfl (sq_nonneg t)
  rw [zero_add, sq_rpow_half_eq hα.le p] at hconc
  have htan : t ^ 2 * (t ^ 2 + α ^ 2) ^ (p / 2 - 1) ≤
      (2 / p) * ((t ^ 2 + α ^ 2) ^ (p / 2) - α ^ p) := by
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      (p / 2) * (t ^ 2 * (t ^ 2 + α ^ 2) ^ (p / 2 - 1)) ≤ (t ^ 2 + α ^ 2) ^ (p / 2) - α ^ p)
      (by positivity : 0 ≤ 2 / p)
    rwa [← mul_assoc, div_mul_div_cancel₀ hp.ne', div_self two_ne_zero, one_mul] at hmul
  have hrpow : (t ^ 2 + α ^ 2) ^ (p / 2 - 1) ≤ α ^ (p - 2) := by
    rw [← sq_rpow_sub_one_eq hα.le p]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hα)
      (le_add_of_nonneg_left (sq_nonneg t)) (by linarith)
  calc (t * (t ^ 2 + α ^ 2) ^ (p / 2 - 1)) ^ 2
      = (t ^ 2 * (t ^ 2 + α ^ 2) ^ (p / 2 - 1)) * (t ^ 2 + α ^ 2) ^ (p / 2 - 1) := by ring
    _ ≤ ((2 / p) * ((t ^ 2 + α ^ 2) ^ (p / 2) - α ^ p)) * α ^ (p - 2) :=
        mul_le_mul htan hrpow (Real.rpow_nonneg hpos.le _) (le_trans (by positivity) htan)
    _ = (2 * α ^ (p - 2) / p) * ((t ^ 2 + α ^ 2) ^ (p / 2) - α ^ p) := by ring

private lemma absRpow_sub_two_le_div_sq {N : ℕ} {q η : ℝ} (hq : 2 ≤ q) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin N)) (n : Fin N) :
    |s n| ^ (q - 2) ≤ ellQEtaPow q η s / η ^ 2 := by
  rw [le_div_iff₀ (sq_pos_of_pos hη)]
  have hsingle : η ^ q + |s n| ^ q ≤ ellQEtaPow q η s := add_le_add_right
    (Finset.single_le_sum (fun m _ ↦ Real.rpow_nonneg (abs_nonneg (s m)) q) (Finset.mem_univ n)) _
  rcases le_or_gt |s n| η with hle | hgt
  · calc |s n| ^ (q - 2) * η ^ 2 ≤ η ^ (q - 2) * η ^ 2 := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (abs_nonneg _) hle (by linarith)) (sq_nonneg η)
      _ = η ^ q := by rw [← Real.rpow_two, ← Real.rpow_add hη]; ring_nf
      _ ≤ η ^ q + |s n| ^ q := le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q)
      _ ≤ ellQEtaPow q η s := hsingle
  · have hη_sq : η ^ 2 ≤ |s n| ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hη, abs_abs]; exact hgt.le)
    calc |s n| ^ (q - 2) * η ^ 2 ≤ |s n| ^ (q - 2) * |s n| ^ 2 :=
          mul_le_mul_of_nonneg_left hη_sq (Real.rpow_nonneg (abs_nonneg _) _)
      _ = |s n| ^ q := by rw [← Real.rpow_two, ← Real.rpow_add (lt_trans hη hgt)]; ring_nf
      _ ≤ η ^ q + |s n| ^ q := le_add_of_nonneg_left (Real.rpow_nonneg hη.le q)
      _ ≤ ellQEtaPow q η s := hsingle

/-- Global Lipschitz continuity of `gradSpoqPenalty` on `EuclideanSpace ℝ (Fin N)` for all
`0 < p`, `p < 2`, `2 ≤ q`, `0 < α`, `0 < β`, and `0 < η`. -/
theorem exists_lipschitzWith_gradSpoqPenalty {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ∃ L_Ψ : ℝ≥0, LipschitzWith L_Ψ
      (gradSpoqPenalty p q α β η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  have hq1_pos : 0 < q - 1 := by linarith
  let C_p := 2 * α ^ (p - 2) / p
  have hCp_nonneg : 0 ≤ C_p := by dsimp only [C_p]; positivity
  let L_val : ℝ :=
    (α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2) + p * (C_p / β ^ p) + q * (1 / η ^ 2)
  have hL_nonneg : 0 ≤ L_val := by dsimp only [L_val]; positivity
  refine ⟨Real.toNNReal L_val, ?_⟩
  rw [← lipschitzOnWith_univ]
  let coordCLM : Fin N → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
    fun n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ ℝ) n
  let toEuc : (Fin N → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin N ↦ ℝ)).symm.toContinuousLinearMap
  have htoEuc : ∀ (w : Fin N → ℝ) (n : Fin N), toEuc w n = w n := fun _ _ ↦ rfl
  let fderivAt : EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s ↦
    let Dp := ellPAlphaPow p α s + β ^ p
    let Dq := ellQEtaPow q η s
    let LDp := ∑ m : Fin N, (p * s m * (s m ^ 2 + α ^ 2) ^ (p / 2 - 1)) • coordCLM m
    let LDq := ∑ m : Fin N, (q * s m * |s m| ^ (q - 2)) • coordCLM m
    toEuc.comp (ContinuousLinearMap.pi (φ := fun _ : Fin N ↦ ℝ) fun n ↦
      let u := s n * (s n ^ 2 + α ^ 2) ^ (p / 2 - 1)
      let du := (s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * s n ^ 2 + α ^ 2)
      let v := s n * |s n| ^ (q - 2)
      let dv := (q - 1) * |s n| ^ (q - 2)
      (u • (-(Dp ^ 2)⁻¹ • LDp) + Dp⁻¹ • (du • coordCLM n)) -
        (v • (-(Dq ^ 2)⁻¹ • LDq) + Dq⁻¹ • (dv • coordCLM n)))
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderivAt)
    (fun s _ ↦ ?_) (fun s _ ↦ ?_) convex_univ
  · refine (toEuc.hasFDerivAt.comp s (hasFDerivAt_pi.mpr fun n ↦ ?_)).hasFDerivWithinAt
    have hterm1 := ((hasDerivAt_smoothSqRpow_gradTerm (p := p) hα (s n)).comp_hasFDerivAt s
      (coordCLM n).hasFDerivAt).mul
      ((hasDerivAt_inv (ellPAlphaPow_add_rpow_pos hp hα hβ s).ne').comp_hasFDerivAt s
        (hasFDerivAt_ellPAlphaPow_add (β := β) hα s))
    have hterm2 := ((hasDerivAt_absRpow_gradTerm hq (s n)).comp_hasFDerivAt s
      (coordCLM n).hasFDerivAt).mul
      ((hasDerivAt_inv (ellQEtaPow_pos q hη s).ne').comp_hasFDerivAt s
        (hasFDerivAt_ellQEtaPow hq η s))
    simpa only [div_eq_mul_inv, Function.comp_def, Pi.mul_def, Pi.sub_def,
      coordCLM, PiLp.proj_apply] using hterm1.sub hterm2
  · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L_val hL_nonneg]
    refine ContinuousLinearMap.opNorm_le_bound _ hL_nonneg fun h ↦ ?_
    let Dp := ellPAlphaPow p α s + β ^ p
    let Dq := ellQEtaPow q η s
    have hDp_pos : 0 < Dp := ellPAlphaPow_add_rpow_pos hp hα hβ s
    have hDq_pos : 0 < Dq := ellQEtaPow_pos q hη s
    let d : Fin N → ℝ := fun n ↦
      ((s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * s n ^ 2 + α ^ 2)) / Dp -
        ((q - 1) * |s n| ^ (q - 2)) / Dq
    let φ : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun n : Fin N ↦ s n * (s n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp
    let ψ : EuclideanSpace ℝ (Fin N) :=
      WithLp.toLp 2 fun n : Fin N ↦ s n * |s n| ^ (q - 2) / Dq
    let diagH : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun n : Fin N ↦ d n * h n
    have hdecomp : fderivAt s h = diagH - (p * inner ℝ φ h) • φ + (q * inner ℝ ψ h) • ψ := by
      ext n
      dsimp only [fderivAt]
      rw [ContinuousLinearMap.comp_apply, htoEuc]
      dsimp only [coordCLM, diagH, d, φ, ψ, Dp, Dq]
      simp only [ContinuousLinearMap.pi_apply, FunLike.coe_sub, FunLike.coe_add,
        FunLike.coe_smul, FunLike.coe_sum, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, Finset.sum_apply, PiLp.proj_apply,
        smul_eq_mul, euclidean_inner_eq_sum, Finset.mul_sum, Finset.sum_mul]
      dsimp only [Dp, Dq] at hDp_pos hDq_pos
      field_simp [hDp_pos.ne', hDq_pos.ne']
      simp only [Finset.sum_neg_distrib]; ring
    have hd_bound : ∀ n : Fin N, |d n| ≤ α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2 := fun n ↦ by
      have hpos_n := sq_add_sq_pos hα (s n)
      have habs_lin : |(p - 1) * s n ^ 2 + α ^ 2| ≤ s n ^ 2 + α ^ 2 := by
        have hp1 : |p - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        calc |(p - 1) * s n ^ 2 + α ^ 2| ≤ |(p - 1) * s n ^ 2| + |α ^ 2| := abs_add_le _ _
          _ = |p - 1| * s n ^ 2 + α ^ 2 := by
              rw [abs_mul, abs_of_nonneg (sq_nonneg (s n)), abs_of_nonneg (sq_nonneg α)]
          _ ≤ s n ^ 2 + α ^ 2 := by nlinarith [sq_nonneg (s n)]
      have hdu_abs :
          |(s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * s n ^ 2 + α ^ 2)| ≤ α ^ (p - 2) := by
        rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hpos_n.le _), ← sq_rpow_sub_one_eq hα.le p]
        calc (s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * |(p - 1) * s n ^ 2 + α ^ 2|
            ≤ (s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * (s n ^ 2 + α ^ 2) :=
              mul_le_mul_of_nonneg_left habs_lin (Real.rpow_nonneg hpos_n.le _)
          _ = (s n ^ 2 + α ^ 2) ^ (p / 2 - 1) := by
              conv_rhs => rw [show p / 2 - 1 = (p / 2 - 2) + 1 by ring]
              rw [Real.rpow_add hpos_n, Real.rpow_one]
          _ ≤ (α ^ 2) ^ (p / 2 - 1) := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hα)
              (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
      have hterm1_le := div_le_div₀ (Real.rpow_nonneg hα.le _) hdu_abs (Real.rpow_pos_of_pos hβ p)
        (le_add_of_nonneg_left (ellPAlphaPow_nonneg hp hα.le s))
      have hterm2_le : ((q - 1) * |s n| ^ (q - 2)) / Dq ≤ (q - 1) / η ^ 2 := by
        rw [div_le_div_iff₀ hDq_pos (sq_pos_of_pos hη), mul_assoc]
        linarith [mul_le_mul_of_nonneg_left
          ((le_div_iff₀ (sq_pos_of_pos hη)).mp (absRpow_sub_two_le_div_sq hq hη s n)) hq1_pos.le]
      calc |d n| ≤ |(s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * s n ^ 2 + α ^ 2) / Dp| +
            |((q - 1) * |s n| ^ (q - 2)) / Dq| := abs_sub _ _
        _ = |(s n ^ 2 + α ^ 2) ^ (p / 2 - 2) * ((p - 1) * s n ^ 2 + α ^ 2)| / Dp +
            ((q - 1) * |s n| ^ (q - 2)) / Dq := by
            rw [abs_div, abs_of_pos hDp_pos, abs_div, abs_of_pos hDq_pos,
              abs_of_nonneg (mul_nonneg hq1_pos.le (Real.rpow_nonneg (abs_nonneg _) _))]
        _ ≤ α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2 := add_le_add hterm1_le hterm2_le
    have hdiag_norm : ‖diagH‖ ≤ (α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2) * ‖h‖ := by
      let M := α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2
      have hM : 0 ≤ M := by dsimp only [M]; positivity
      rw [← sq_le_sq₀ (norm_nonneg diagH) (mul_nonneg hM (norm_nonneg h)),
        mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simp only [diagH, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr (by rw [abs_of_nonneg hM]; exact hd_bound n)) (sq_nonneg _)
    have hφ_sq : ‖φ‖ ^ 2 ≤ C_p / β ^ p := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum_le : ∑ n : Fin N, φ n ^ 2 ≤ C_p * ellPAlphaPow p α s / Dp ^ 2 := by
        simp only [φ, div_pow, ← Finset.sum_div, ellPAlphaPow, Finset.mul_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦
          smoothSqRpow_gradTerm_sq_le hp hp2 hα (s n)) (sq_nonneg Dp)
      calc ∑ n : Fin N, φ n ^ 2 ≤ C_p * ellPAlphaPow p α s / Dp ^ 2 := hsum_le
        _ ≤ C_p * Dp / Dp ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_right (Real.rpow_nonneg hβ.le p)) hCp_nonneg) (sq_nonneg Dp)
        _ = C_p / Dp := by rw [sq, mul_div_mul_right _ _ hDp_pos.ne']
        _ ≤ C_p / β ^ p := div_le_div_of_nonneg_left hCp_nonneg (Real.rpow_pos_of_pos hβ p)
            (le_add_of_nonneg_left (ellPAlphaPow_nonneg hp hα.le s))
    have hψ_sq : ‖ψ‖ ^ 2 ≤ 1 / η ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsum_le : ∑ n : Fin N, ψ n ^ 2 ≤ (∑ n : Fin N, |s n| ^ q) * (Dq / η ^ 2) / Dq ^ 2 := by
        simp only [ψ, div_pow, ← Finset.sum_div, Finset.sum_mul]
        refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_) (sq_nonneg Dq)
        rcases eq_or_ne (s n) 0 with hsn | hsn
        · simp [hsn, Real.zero_rpow hq0.ne']
        · have habs : 0 < |s n| := abs_pos.mpr hsn
          have hpow_eq : (s n * |s n| ^ (q - 2)) ^ 2 = |s n| ^ q * |s n| ^ (q - 2) := by
            rw [mul_pow, ← sq_abs (s n), ← Real.rpow_two |s n|,
              ← Real.rpow_natCast (|s n| ^ (q - 2)) 2, ← Real.rpow_mul habs.le,
              ← Real.rpow_add habs, ← Real.rpow_add habs]; ring_nf
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left (absRpow_sub_two_le_div_sq hq hη s n)
            (Real.rpow_nonneg habs.le q)
      calc ∑ n : Fin N, ψ n ^ 2 ≤ (∑ n : Fin N, |s n| ^ q) * (Dq / η ^ 2) / Dq ^ 2 := hsum_le
        _ ≤ Dq * (Dq / η ^ 2) / Dq ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (le_add_of_nonneg_left (Real.rpow_nonneg hη.le q))
            (div_nonneg hDq_pos.le (sq_nonneg η))) (sq_nonneg Dq)
        _ = 1 / η ^ 2 := by field_simp [hDq_pos.ne', hη.ne']
    have hrank1 : ∀ (c B : ℝ), 0 ≤ c → 0 ≤ B →
        ∀ v : EuclideanSpace ℝ (Fin N), ‖v‖ ^ 2 ≤ B → ‖(c * inner ℝ v h) • v‖ ≤ c * B * ‖h‖ :=
      fun c B hc _ v hv ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hc]
        calc c * |inner ℝ v h| * ‖v‖ ≤ c * (‖v‖ * ‖h‖) * ‖v‖ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v h) hc) (norm_nonneg v)
          _ = c * ‖v‖ ^ 2 * ‖h‖ := by ring
          _ ≤ c * B * ‖h‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hc) (norm_nonneg h)
    have hrank1_φ := hrank1 p (C_p / β ^ p) hp.le
      (div_nonneg hCp_nonneg (Real.rpow_nonneg hβ.le p)) φ hφ_sq
    have hrank1_ψ := hrank1 q (1 / η ^ 2) hq0.le (by positivity) ψ hψ_sq
    rw [hdecomp]
    calc ‖diagH - (p * inner ℝ φ h) • φ + (q * inner ℝ ψ h) • ψ‖
        ≤ ‖diagH - (p * inner ℝ φ h) • φ‖ + ‖(q * inner ℝ ψ h) • ψ‖ := norm_add_le _ _
      _ ≤ ‖diagH‖ + ‖(p * inner ℝ φ h) • φ‖ + ‖(q * inner ℝ ψ h) • ψ‖ :=
          add_le_add_left (norm_sub_le _ _) _
      _ ≤ (α ^ (p - 2) / β ^ p + (q - 1) / η ^ 2) * ‖h‖ +
            p * (C_p / β ^ p) * ‖h‖ + q * (1 / η ^ 2) * ‖h‖ := by linarith
      _ = L_val * ‖h‖ := by dsimp only [L_val]; ring

/-- Coordinate-free `L_Ψ`-smoothness (`TauCeti.HasLipschitzGrad`) of `spoqPenalty`. -/
theorem hasLipschitzGrad_spoqPenalty {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ∃ L_Ψ : ℝ, TauCeti.HasLipschitzGrad L_Ψ
      (spoqPenalty p q α β η : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradSpoqPenalty p q α β η) := by
  obtain ⟨L_Ψ, hlip⟩ := exists_lipschitzWith_gradSpoqPenalty (N := N) hp hp2 hq hα hβ hη
  refine ⟨(L_Ψ : ℝ), L_Ψ.coe_nonneg,
    fun s ↦ (hasGradientAt_spoqPenalty hp hq hα hβ hη s).hasFDerivAt, fun x y ↦ ?_⟩
  simpa only [dist_eq_norm] using hlip.dist_le_mul x y

/-- Global continuity of `gradSpoqPenalty`. -/
theorem continuous_gradSpoqPenalty {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    Continuous
      (gradSpoqPenalty p q α β η : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
  obtain ⟨_, hlip⟩ := exists_lipschitzWith_gradSpoqPenalty (N := N) hp hp2 hq hα hβ hη
  exact hlip.continuous

/-- Continuous differentiability (`ContDiff ℝ 1`) of `spoqPenalty` on `EuclideanSpace ℝ (Fin N)`. -/
theorem contDiff_spoqPenalty {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ContDiff ℝ 1 (spoqPenalty p q α β η : EuclideanSpace ℝ (Fin N) → ℝ) := by
  rw [contDiff_one_iff_hasFDerivAt]
  exact ⟨fun s ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
      (gradSpoqPenalty p q α β η s),
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp
      (continuous_gradSpoqPenalty hp hp2 hq hα hβ hη),
    fun s ↦ (hasGradientAt_spoqPenalty hp hq hα hβ hη s).hasFDerivAt⟩

end SmoothnessAndLipschitz

/-! ### Section 3: Strict Local Minimality of $\bm{0}_N$ under Condition (9) -/

section LocalMinimality

private lemma ellPAlphaPow_ge_mvt {N : ℕ} {p α : ℝ} (hp : 0 < p) (hp2 : p < 2) (hα : 0 < α)
    (s : EuclideanSpace ℝ (Fin N)) :
    (p / 2) * (‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) * ‖s‖ ^ 2 ≤ ellPAlphaPow p α s := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ellPAlphaPow]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hconc := smoothSqRpow_sub_le hp hp2 hα le_rfl (sq_nonneg (s n))
  rw [zero_add, sq_rpow_half_eq hα.le p] at hconc
  have hrpow := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (sq_add_sq_pos hα (s n))
    (add_le_add_left (Finset.single_le_sum (fun m _ ↦ sq_nonneg (s m)) (Finset.mem_univ n))
      (α ^ 2)) (by linarith : p / 2 - 1 ≤ 0)) (by positivity : 0 ≤ p / 2)
  linarith [mul_le_mul_of_nonneg_right hrpow (sq_nonneg (s n))]

/-- Under `0 < p < 2`, `2 ≤ q`, `0 < α, β, η`, and `SpoqCondition p q α β η`, the origin $\bm{0}_N$
is a strict local minimizer of `spoqPenalty`. -/
theorem isStrictLocalMin_spoqPenalty_zero {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hcond : SpoqCondition p q α β η) :
    ∃ δ > 0, ∀ s : EuclideanSpace ℝ (Fin N), s ≠ 0 → ‖s‖ < δ →
      spoqPenalty p q α β η (0 : EuclideanSpace ℝ (Fin N)) < spoqPenalty p q α β η s := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  let U : EuclideanSpace ℝ (Fin N) → ℝ := fun s ↦ ellPAlphaPow p α s / β ^ p
  let cp : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun s ↦ (1 / 2) * ((‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) / (β ^ p * (1 + U s)))
  let cq : EuclideanSpace ℝ (Fin N) → ℝ := fun s ↦ (1 / (q * η ^ q)) * ‖s‖ ^ (q - 2)
  have hU_nonneg : ∀ s, 0 ≤ U s :=
    fun s ↦ div_nonneg (ellPAlphaPow_nonneg hp hα.le s) (Real.rpow_nonneg hβ.le p)
  have hpos_at_zero : 0 < cp 0 - cq 0 := by
    have hcp0 : cp 0 = (1 / 2) * (α ^ (p - 2) / β ^ p) := by
      simp [cp, U, ellPAlphaPow_zero p α hα.le, sq_rpow_sub_one_eq hα.le p]
    rw [hcp0]
    rcases hcond with hq2 | ⟨rfl, hcond_eq⟩
    · simp only [cq, norm_zero, Real.zero_rpow (sub_pos.mpr hq2).ne', mul_zero, sub_zero]
      exact mul_pos (by norm_num) (div_pos (Real.rpow_pos_of_pos hα _) (Real.rpow_pos_of_pos hβ p))
    · have hcq0 : cq 0 = 1 / (2 * η ^ 2) := by simp [cq]
      rw [hcq0]
      have hlt : 1 / η ^ 2 < α ^ (p - 2) / β ^ p :=
        (div_lt_div_iff₀ (sq_pos_of_pos hη) (Real.rpow_pos_of_pos hβ p)).mpr (by linarith)
      linarith [mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 1 / 2),
        show (1 : ℝ) / (2 * η ^ 2) = (1 / 2) * (1 / η ^ 2) by ring]
  have hU_cont : Continuous U := by
    have hDp_cont : Continuous (fun x : EuclideanSpace ℝ (Fin N) ↦ ellPAlphaPow p α x + β ^ p) :=
      continuous_iff_continuousAt.mpr fun s ↦ (hasFDerivAt_ellPAlphaPow_add hα s).continuousAt
    rw [show U = fun x ↦ ((ellPAlphaPow p α x + β ^ p) - β ^ p) / β ^ p from
      funext fun x ↦ by dsimp only [U]; rw [add_sub_cancel_right]]
    exact (hDp_cont.sub continuous_const).div_const _
  have hcp_cont : Continuous cp :=
    continuous_const.mul (Continuous.div
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun _ ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hα)).ne')
      (continuous_const.mul (continuous_const.add hU_cont))
      fun s ↦ mul_ne_zero (Real.rpow_pos_of_pos hβ p).ne' (by linarith [hU_nonneg s]))
  have hcq_cont : Continuous cq := by
    dsimp only [cq]
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp only [sub_self, Real.rpow_zero, mul_one]; exact continuous_const
    · exact continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (sub_pos.mpr hq2).le)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    ((hcp_cont.sub hcq_cont).continuousAt.eventually (lt_mem_nhds hpos_at_zero))
  refine ⟨δ, hδ_pos, fun s hs_ne hs_norm ↦ ?_⟩
  have hdiff_pos : 0 < cp s - cq s := hδ (by simpa [dist_zero_right] using hs_norm)
  have hnorm_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  have hterm_p : cp s * ‖s‖ ^ 2 ≤ (1 / p) * Real.log (1 + U s) := by
    have h1 : 0 < 1 + U s := by linarith [hU_nonneg s]
    have hlog_U : U s / (1 + U s) ≤ Real.log (1 + U s) := by
      have hlog := Real.log_le_sub_one_of_pos (one_div_pos.mpr h1)
      rw [one_div, Real.log_inv] at hlog
      linarith [show (1 + U s)⁻¹ - 1 = -(U s / (1 + U s)) by field_simp [h1.ne']; ring]
    have hU_ge : (p / 2) * ((‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) / β ^ p) * ‖s‖ ^ 2 ≤ U s := by
      dsimp only [U]
      calc (p / 2) * ((‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) / β ^ p) * ‖s‖ ^ 2
          = ((p / 2) * (‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) * ‖s‖ ^ 2) / β ^ p := by ring
        _ ≤ ellPAlphaPow p α s / β ^ p :=
            div_le_div_of_nonneg_right (ellPAlphaPow_ge_mvt hp hp2 hα s) (Real.rpow_nonneg hβ.le p)
    have hmul := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hU_ge h1.le) (by positivity : 0 ≤ 1 / p)
    have heq_lhs : (1 / p) * (((p / 2) * ((‖s‖ ^ 2 + α ^ 2) ^ (p / 2 - 1) / β ^ p) * ‖s‖ ^ 2) /
        (1 + U s)) = cp s * ‖s‖ ^ 2 := by
      dsimp only [cp]; field_simp [hp.ne', (Real.rpow_pos_of_pos hβ p).ne', h1.ne']
    rw [heq_lhs] at hmul
    exact le_trans hmul (mul_le_mul_of_nonneg_left hlog_U (by positivity))
  let V := (∑ n : Fin N, |s n| ^ q) / η ^ q
  have hV_nonneg : 0 ≤ V := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) (Real.rpow_nonneg hη.le q)
  have hterm_q : (1 / q) * Real.log (1 + V) ≤ cq s * ‖s‖ ^ 2 := by
    have hV_le : V ≤ (‖s‖ ^ (q - 2) / η ^ q) * ‖s‖ ^ 2 := by
      have hsum := sum_abs_rpow_le_norm_rpow hq s
      have hnorm_split : ‖s‖ ^ q = ‖s‖ ^ (q - 2) * ‖s‖ ^ 2 := by
        conv_lhs => rw [show q = (q - 2) + 2 by ring]
        rw [Real.rpow_add (norm_pos_iff.mpr hs_ne), Real.rpow_two]
      rw [hnorm_split] at hsum
      calc V ≤ (‖s‖ ^ (q - 2) * ‖s‖ ^ 2) / η ^ q :=
            div_le_div_of_nonneg_right hsum (Real.rpow_nonneg hη.le q)
        _ = (‖s‖ ^ (q - 2) / η ^ q) * ‖s‖ ^ 2 := by ring
    calc (1 / q) * Real.log (1 + V) ≤ (1 / q) * V := mul_le_mul_of_nonneg_left
          (by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + V)]) (by positivity)
      _ ≤ (1 / q) * ((‖s‖ ^ (q - 2) / η ^ q) * ‖s‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hV_le (by positivity)
      _ = cq s * ‖s‖ ^ 2 := by dsimp only [cq]; ring
  have hpen_diff : spoqPenalty p q α β η s -
      spoqPenalty p q α β η (0 : EuclideanSpace ℝ (Fin N)) =
      (1 / p) * Real.log (1 + U s) - (1 / q) * Real.log (1 + V) := by
    rw [spoqPenalty_eq_sub_log hp hα hβ hη s, spoqPenalty_zero (N := N) hp hq0 hα hβ hη]
    have hβp : 0 < β ^ p := Real.rpow_pos_of_pos hβ p
    have hηq : 0 < η ^ q := Real.rpow_pos_of_pos hη q
    have h1U : 0 < 1 + U s := by linarith [hU_nonneg s]
    have h1V : 0 < 1 + V := by linarith
    have heq_p : ellPAlphaPow p α s + β ^ p = β ^ p * (1 + U s) := by
      dsimp only [U]; field_simp [hβp.ne']; ring
    have heq_q : ellQEtaPow q η s = η ^ q * (1 + V) := by
      dsimp only [ellQEtaPow, V]; field_simp [hηq.ne']
    rw [heq_p, heq_q, Real.log_mul hβp.ne' h1U.ne', Real.log_mul hηq.ne' h1V.ne',
      Real.log_rpow hβ, Real.log_rpow hη]
    have hp_c : (1 / p) * (p * Real.log β) = Real.log β := by field_simp [hp.ne']
    have hq_c : (1 / q) * (q * Real.log η) = Real.log η := by field_simp [hq0.ne']
    linarith
  have hprod_pos : 0 < (cp s - cq s) * ‖s‖ ^ 2 := mul_pos hdiff_pos hnorm_sq_pos
  linarith

/-- Under `0 < p < 2`, `2 ≤ q`, `0 < α, β, η`, and `SpoqCondition p q α β η`, the origin $\bm{0}_N$
is a local minimizer (`IsLocalMin`) of `spoqPenalty`. -/
theorem isLocalMin_spoqPenalty_zero {N : ℕ} {p q α β η : ℝ} (hp : 0 < p) (hp2 : p < 2)
    (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hcond : SpoqCondition p q α β η) :
    IsLocalMin (spoqPenalty p q α β η : EuclideanSpace ℝ (Fin N) → ℝ) 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := isStrictLocalMin_spoqPenalty_zero (N := N) hp hp2 hq hα hβ hη hcond
  rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
  refine ⟨Metric.ball 0 δ, Metric.ball_mem_nhds 0 hδ_pos, fun s hs ↦ ?_⟩
  rcases eq_or_ne s 0 with rfl | hne
  · exact le_rfl
  · rw [Metric.mem_ball, dist_zero_right] at hs; exact (hδ s hne hs).le
end LocalMinimality
/-! ### Section 4: Trust-Region Majorization Inequality Eq. (14) -/
section Majorization

private lemma neg_log_le_quad_majorant {rmin t tk : ℝ} (hrmin : 0 < rmin)
    (ht : rmin ≤ t) (htk : rmin ≤ tk) :
    -Real.log t ≤ -Real.log tk - (1 / tk) * (t - tk) + (t - tk) ^ 2 / (2 * rmin ^ 2) := by
  let h : ℝ → ℝ := fun u ↦ -Real.log u - u ^ 2 / (2 * rmin ^ 2)
  let h' : ℝ → ℝ := fun u ↦ -u⁻¹ - u / rmin ^ 2
  have hderiv : ∀ u ∈ Set.Ici rmin, HasDerivAt h (h' u) u := fun u hu ↦ by
    have hd2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * rmin ^ 2)) (u / rmin ^ 2) u := by
      convert ((hasDerivAt_pow 2 u).div_const (2 * rmin ^ 2)) using 1
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; field_simp [hrmin.ne']
    exact (Real.hasDerivAt_log (lt_of_lt_of_le hrmin hu).ne').neg.sub hd2
  have hanti : ∀ u₁ ∈ Set.Ici rmin, ∀ u₂ ∈ Set.Ici rmin, u₁ ≤ u₂ → h' u₂ ≤ h' u₁ := by
    intro u₁ hu₁ u₂ _ hu₁₂
    have hu₁_pos : 0 < u₁ := lt_of_lt_of_le hrmin hu₁
    have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁_pos hu₁₂
    have hprod : rmin ^ 2 ≤ u₁ * u₂ := by
      calc rmin ^ 2 = rmin * rmin := sq rmin
        _ ≤ u₁ * u₂ := mul_le_mul hu₁ (le_trans hu₁ hu₁₂) hrmin.le hu₁_pos.le
    have hsub := mul_nonneg (sub_nonneg.mpr hu₁₂)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hrmin) hprod))
    have hid : h' u₁ - h' u₂ = (u₂ - u₁) * (1 / rmin ^ 2 - 1 / (u₁ * u₂)) := by
      dsimp only [h']; field_simp [hu₁_pos.ne', hu₂_pos.ne', hrmin.ne']; ring
    linarith
  have hconc := mvt_upper_of_antitone_deriv (convex_Ici rmin) hderiv hanti
    (Set.mem_Ici.mpr htk) (Set.mem_Ici.mpr ht)
  dsimp only [h, h'] at hconc
  have htk_pos : 0 < tk := lt_of_lt_of_le hrmin htk
  have halg : -(t ^ 2 / (2 * rmin ^ 2)) + tk ^ 2 / (2 * rmin ^ 2) + (tk / rmin ^ 2) * (t - tk) =
      -((t - tk) ^ 2 / (2 * rmin ^ 2)) := by field_simp [hrmin.ne']; ring
  have hid2 : (-tk⁻¹ - tk / rmin ^ 2) * (t - tk) =
      -(1 / tk) * (t - tk) - (tk / rmin ^ 2) * (t - tk) := by field_simp [htk_pos.ne']
  linarith

private lemma ellQEta_eq_option_Lp {N : ℕ} {q η : ℝ} (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin N)) :
    ellQEta q η s = (∑ o : Option (Fin N), |Option.elim o η s| ^ q) ^ (1 / q) := by
  rw [ellQEta, ellQEtaPow, Fintype.sum_option]; simp [abs_of_pos hη]

private lemma convexOn_ellQEta {N : ℕ} {q η : ℝ} (hq : 2 ≤ q) (hη : 0 < η) :
    ConvexOn ℝ Set.univ (ellQEta q η : EuclideanSpace ℝ (Fin N) → ℝ) := by
  have hq_pos : 0 < q := lt_of_lt_of_le two_pos hq
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rw [ellQEta_eq_option_Lp hη (a • x + b • y), ellQEta_eq_option_Lp hη x,
    ellQEta_eq_option_Lp hη y, smul_eq_mul, smul_eq_mul]
  let f : Option (Fin N) → ℝ := fun o ↦ a * Option.elim o η x
  let g : Option (Fin N) → ℝ := fun o ↦ b * Option.elim o η y
  have hsum_eq : (∑ o : Option (Fin N), |Option.elim o η (a • x + b • y).ofLp| ^ q) ^ (1 / q) =
      (∑ o : Option (Fin N), |f o + g o| ^ q) ^ (1 / q) := by
    congr 1; refine Finset.sum_congr rfl fun o _ ↦ ?_
    cases o with | none => simp [f, g, ← add_mul, hab] | some n => simp [f, g]
  have hscale : ∀ (c : ℝ) (hc : 0 ≤ c) (z : EuclideanSpace ℝ (Fin N)),
      (∑ o : Option (Fin N), |c * Option.elim o η z| ^ q) ^ (1 / q) =
        c * (∑ o : Option (Fin N), |Option.elim o η z| ^ q) ^ (1 / q) := fun c hc z ↦ by
    conv_rhs => rw [show c = (c ^ q) ^ (1 / q) by
      rw [← Real.rpow_mul hc, mul_one_div_cancel hq_pos.ne', Real.rpow_one]]
    rw [← Real.mul_rpow (Real.rpow_nonneg hc q)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
    congr 1; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ ↦ by
      rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  rw [hsum_eq, ← hscale a ha x, ← hscale b hb y]
  exact lp_option_add_le (one_le_two.trans hq) f g

private lemma abs_ellQEta_sub_le_norm {N : ℕ} {q η : ℝ} (hq : 2 ≤ q) (hη : 0 < η)
    (s sk : EuclideanSpace ℝ (Fin N)) : |ellQEta q η s - ellQEta q η sk| ≤ ‖s - sk‖ := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  have hdiff_bound : ∀ x y : EuclideanSpace ℝ (Fin N),
      ellQEta q η x - ellQEta q η y ≤ (∑ n : Fin N, |x n - y n| ^ q) ^ (1 / q) := fun x y ↦ by
    rw [ellQEta_eq_option_Lp hη x, ellQEta_eq_option_Lp hη y]
    let f : Option (Fin N) → ℝ := fun o ↦ Option.elim o η y
    let g : Option (Fin N) → ℝ := fun o ↦ Option.elim o η x - Option.elim o η y
    have hx_eq : (∑ o : Option (Fin N), |Option.elim o η x| ^ q) ^ (1 / q) =
        (∑ o : Option (Fin N), |f o + g o| ^ q) ^ (1 / q) := by
      congr 1; exact Finset.sum_congr rfl fun o _ ↦ by dsimp only [f, g]; ring_nf
    have hg_eq : (∑ o : Option (Fin N), |g o| ^ q) ^ (1 / q) =
        (∑ n : Fin N, |x n - y n| ^ q) ^ (1 / q) := by
      congr 1; rw [Fintype.sum_option]; simp [g, Real.zero_rpow hq0.ne']
    rw [hx_eq, ← hg_eq]; linarith [lp_option_add_le (one_le_two.trans hq) f g]
  have hnorm_bound : (∑ n : Fin N, |s n - sk n| ^ q) ^ (1 / q) ≤ ‖s - sk‖ := by
    have hrew : (∑ n : Fin N, |s n - sk n| ^ q) ≤ ‖s - sk‖ ^ q := by
      simpa only [PiLp.sub_apply] using sum_abs_rpow_le_norm_rpow hq (s - sk)
    calc (∑ n : Fin N, |s n - sk n| ^ q) ^ (1 / q) ≤ (‖s - sk‖ ^ q) ^ (1 / q) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
            hrew (by positivity)
      _ = ‖s - sk‖ := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]
  refine abs_le.mpr ⟨?_, le_trans (hdiff_bound s sk) hnorm_bound⟩
  have hsym : (∑ n : Fin N, |sk n - s n| ^ q) ^ (1 / q) =
      (∑ n : Fin N, |s n - sk n| ^ q) ^ (1 / q) := by
    congr 1; exact Finset.sum_congr rfl fun n _ ↦ by rw [abs_sub_comm]
  linarith [hdiff_bound sk s]

private lemma hasFDerivAt_ellQEta {N : ℕ} {q η : ℝ} (hq : 2 ≤ q) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (ellQEta q η : EuclideanSpace ℝ (Fin N) → ℝ)
      (innerSL ℝ (WithLp.toLp 2 fun n : Fin N ↦
        ellQEtaPow q η s ^ (1 / q - 1) * (s n * |s n| ^ (q - 2)))) s := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  refine ((hasFDerivAt_ellQEtaPow hq η s).rpow_const (p := 1 / q)
    (Or.inl (ellQEtaPow_pos q hη s).ne')).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  rw [innerSL_apply_apply, euclidean_inner_eq_sum, FunLike.coe_smul, FunLike.coe_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, smul_eq_mul]
  field_simp [hq0.ne']

/-- Trust-region majorization inequality for `spoqPenalty` on `closedBallComplement q ρ`: when
both `s` and `sk` belong to `closedBallComplement q ρ`, `spoqPenalty` is majorized by its
first-order Taylor approximation at `sk` plus the diagonal quadratic form with weights
`chiQ q η ρ + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)`. -/
theorem spoqPenalty_majorant_on_closedBallComplement {N : ℕ} {p q α β η ρ : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hρ : 0 ≤ ρ) {s sk : EuclideanSpace ℝ (Fin N)}
    (hs : s ∈ closedBallComplement q ρ) (hsk : sk ∈ closedBallComplement q ρ) :
    spoqPenalty p q α β η s ≤
      spoqPenalty p q α β η sk + inner ℝ (gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * ∑ n : Fin N,
          (chiQ q η ρ + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
            (s n - sk n) ^ 2 := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  let Dp_s := ellPAlphaPow p α s + β ^ p
  let Dp_sk := ellPAlphaPow p α sk + β ^ p
  have hDp_s : 0 < Dp_s := ellPAlphaPow_add_rpow_pos hp hα hβ s
  have hDp_sk : 0 < Dp_sk := ellPAlphaPow_add_rpow_pos hp hα hβ sk
  have hF_maj : (1 / p) * Real.log Dp_s ≤ (1 / p) * Real.log Dp_sk +
      (∑ n : Fin N, (sk n * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n)) +
      (1 / 2) * ∑ n : Fin N, ((sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n) ^ 2 := by
    have hlog : Real.log Dp_s - Real.log Dp_sk ≤ (Dp_s - Dp_sk) / Dp_sk := by
      have := Real.log_le_sub_one_of_pos (div_pos hDp_s hDp_sk)
      rw [Real.log_div hDp_s.ne' hDp_sk.ne'] at this
      have hrew : Dp_s / Dp_sk - 1 = (Dp_s - Dp_sk) / Dp_sk := by field_simp [hDp_sk.ne']
      linarith
    have hsum_diff : Dp_s - Dp_sk ≤ ∑ n : Fin N,
        (p * (sk n * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1)) * (s n - sk n) +
          (p / 2) * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) * (s n - sk n) ^ 2) := by
      have heq : Dp_s - Dp_sk =
          ∑ n : Fin N, ((s n ^ 2 + α ^ 2) ^ (p / 2) - (sk n ^ 2 + α ^ 2) ^ (p / 2)) := by
        dsimp only [Dp_s, Dp_sk, ellPAlphaPow]
        rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      rw [heq]; refine Finset.sum_le_sum fun n _ ↦ ?_
      have hconc := smoothSqRpow_sub_le hp hp2 hα (sq_nonneg (s n)) (sq_nonneg (sk n))
      rw [show s n ^ 2 - sk n ^ 2 = 2 * sk n * (s n - sk n) + (s n - sk n) ^ 2 by ring] at hconc
      have hpos_w : 0 ≤ (p / 2) * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg (sq_add_sq_pos hα _).le _)
      linarith
    have hmul_p := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / p)
    have hmul_sum := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hsum_diff hDp_sk.le) (by positivity : 0 ≤ 1 / p)
    have hrew_rhs : (1 / p) * ((∑ n : Fin N,
        (p * (sk n * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1)) * (s n - sk n) +
          (p / 2) * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) * (s n - sk n) ^ 2)) / Dp_sk) =
        (∑ n : Fin N, (sk n * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n)) +
          (1 / 2) * ∑ n : Fin N,
            ((sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n) ^ 2 := by
      rw [one_div_mul_eq_div, div_div, Finset.sum_div]; simp_rw [add_div]
      rw [Finset.sum_add_distrib, Finset.mul_sum]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by field_simp [hp.ne', hDp_sk.ne'])
        (Finset.sum_congr rfl fun n _ ↦ by field_simp [hp.ne', hDp_sk.ne'])
    linarith
  have hG_maj : -(1 / q) * Real.log (ellQEtaPow q η s) ≤ -(1 / q) * Real.log (ellQEtaPow q η sk) -
      (∑ n : Fin N, (sk n * |sk n| ^ (q - 2) / ellQEtaPow q η sk) * (s n - sk n)) +
      (1 / 2) * ∑ n : Fin N, chiQ q η ρ * (s n - sk n) ^ 2 := by
    let rmin := (η ^ q + ρ ^ q) ^ (1 / q)
    have hbase_min : 0 < η ^ q + ρ ^ q :=
      add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hη q) (Real.rpow_nonneg hρ q)
    have hrmin_sq : rmin ^ 2 = (η ^ q + ρ ^ q) ^ (2 / q) := by
      dsimp only [rmin]; rw [← Real.rpow_two, ← Real.rpow_mul hbase_min.le]; ring_nf
    have h1d := neg_log_le_quad_majorant
      (rmin := rmin) (t := ellQEta q η s) (tk := ellQEta q η sk)
      (Real.rpow_pos_of_pos hbase_min _)
      (Real.rpow_le_rpow hbase_min.le (add_le_add le_rfl hs) (by positivity : 0 ≤ 1 / q))
      (Real.rpow_le_rpow hbase_min.le (add_le_add le_rfl hsk) (by positivity : 0 ≤ 1 / q))
    have hsupp := ConvexOn.add_inner_le_of_hasFDerivAt (convexOn_ellQEta (N := N) hq hη)
      (g := fun y : EuclideanSpace ℝ (Fin N) ↦ WithLp.toLp 2 fun n : Fin N ↦
        ellQEtaPow q η y ^ (1 / q - 1) * (y n * |y n| ^ (q - 2)))
      (hasFDerivAt_ellQEta hq hη sk) s
    have hlin_bound : -(1 / ellQEta q η sk) * (ellQEta q η s - ellQEta q η sk) ≤
        -(∑ n : Fin N, (sk n * |sk n| ^ (q - 2) / ellQEtaPow q η sk) * (s n - sk n)) := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hsupp (ellQEta q η sk))
        (one_div_pos.mpr (ellQEta_pos q hη sk)).le
      have hinner_eq : (1 / ellQEta q η sk) * inner ℝ
            (WithLp.toLp 2 fun n : Fin N ↦
              ellQEtaPow q η sk ^ (1 / q - 1) * (sk n * |sk n| ^ (q - 2))) (s - sk) =
          ∑ n : Fin N, (sk n * |sk n| ^ (q - 2) / ellQEtaPow q η sk) * (s n - sk n) := by
        rw [euclidean_inner_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hDq_pos := ellQEtaPow_pos q hη sk
        have hrel : (1 / ellQEta q η sk) * ellQEtaPow q η sk ^ (1 / q - 1) =
            (ellQEtaPow q η sk)⁻¹ := by
          rw [ellQEta, one_div, ← Real.rpow_neg hDq_pos.le, ← Real.rpow_add hDq_pos]
          ring_nf; exact Real.rpow_neg_one _
        simp only [PiLp.sub_apply]
        calc (1 / ellQEta q η sk) *
              (ellQEtaPow q η sk ^ (1 / q - 1) * (sk n * |sk n| ^ (q - 2)) * (s n - sk n))
            = ((1 / ellQEta q η sk) * ellQEtaPow q η sk ^ (1 / q - 1)) *
                (sk n * |sk n| ^ (q - 2)) * (s n - sk n) := by ring
          _ = (sk n * |sk n| ^ (q - 2) / ellQEtaPow q η sk) * (s n - sk n) := by
              rw [hrel, div_eq_mul_inv, mul_comm (ellQEtaPow q η sk)⁻¹]
      linarith
    have hquad_bound : (ellQEta q η s - ellQEta q η sk) ^ 2 / (2 * rmin ^ 2) ≤
        (1 / 2) * ∑ n : Fin N, chiQ q η ρ * (s n - sk n) ^ 2 := by
      have hsq : (ellQEta q η s - ellQEta q η sk) ^ 2 ≤ ‖s - sk‖ ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg (norm_nonneg _)]; exact abs_ellQEta_sub_le_norm hq hη s sk)
      calc (ellQEta q η s - ellQEta q η sk) ^ 2 / (2 * rmin ^ 2)
          ≤ ‖s - sk‖ ^ 2 / (2 * rmin ^ 2) := div_le_div_of_nonneg_right hsq (by positivity)
        _ = (1 / (2 * (η ^ q + ρ ^ q) ^ (2 / q))) * ‖s - sk‖ ^ 2 := by rw [hrmin_sq]; ring
        _ ≤ ((q - 1) / (2 * (η ^ q + ρ ^ q) ^ (2 / q))) * ‖s - sk‖ ^ 2 :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by linarith) (by positivity)) (sq_nonneg _)
        _ = (1 / 2) * ∑ n : Fin N, chiQ q η ρ * (s n - sk n) ^ 2 := by
            rw [chiQ, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            simp only [PiLp.sub_apply]; ring
    have hlog_eq : ∀ z : EuclideanSpace ℝ (Fin N),
        -(1 / q) * Real.log (ellQEtaPow q η z) = -Real.log (ellQEta q η z) :=
      fun z ↦ by rw [ellQEta, Real.log_rpow (ellQEtaPow_pos q hη z)]; ring
    rw [hlog_eq s, hlog_eq sk]; linarith
  rw [spoqPenalty_eq_sub_log hp hα hβ hη s, spoqPenalty_eq_sub_log hp hα hβ hη sk,
    euclidean_inner_eq_sum]
  have hinner_grad : (∑ n : Fin N, gradSpoqPenalty p q α β η sk n * (s - sk) n) =
      (∑ n : Fin N, (sk n * (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n)) -
        (∑ n : Fin N, (sk n * |sk n| ^ (q - 2) / ellQEtaPow q η sk) * (s n - sk n)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      simp only [gradSpoqPenalty_apply, PiLp.sub_apply, Dp_sk]; ring
  have hquad_sum :
      (1 / 2) * ∑ n : Fin N, ((sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n) ^ 2 +
        (1 / 2) * ∑ n : Fin N, chiQ q η ρ * (s n - sk n) ^ 2 =
      (1 / 2) * ∑ n : Fin N,
        (chiQ q η ρ + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / Dp_sk) * (s n - sk n) ^ 2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun n _ ↦ by ring)
  linarith

/-- Full trust-region majorization inequality for the composite objective
$f(\bm{s}) = \rho_{\mathrm{data}}(\bm{s}) + \lambda \Psi(\bm{s})$ on
$\overline{\mathcal{B}}_{q,\rho}$ using the diagonal MM metric operator `mmMetricOp`, whenever
$\rho_{\mathrm{data}}$ has $\Lambda_1$-Lipschitz gradient (`TauCeti.HasLipschitzGrad`) and
$\lambda \ge 0$. -/
theorem composite_majorant_on_closedBallComplement {N : ℕ}
    {ρ_data : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradρ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {Λ₁ lam p q α β η ρ : ℝ}
    (hρ_smooth : TauCeti.HasLipschitzGrad Λ₁ ρ_data gradρ) (hlam : 0 ≤ lam)
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (hρ : 0 ≤ ρ) {s sk : EuclideanSpace ℝ (Fin N)}
    (hs : s ∈ closedBallComplement q ρ) (hsk : sk ∈ closedBallComplement q ρ) :
    ρ_data s + lam * spoqPenalty p q α β η s ≤
      (ρ_data sk + lam * spoqPenalty p q α β η sk) +
        inner ℝ (gradρ sk + lam • gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * inner ℝ (s - sk) (mmMetricOp Λ₁ lam p q α β η ρ sk (s - sk)) := by
  have hdata := hρ_smooth.apply_le_add_inner_add_div_norm_sq sk s
  rw [EuclideanSpace.real_norm_sq_eq] at hdata
  have hspoq := mul_le_mul_of_nonneg_left
    (spoqPenalty_majorant_on_closedBallComplement hp hp2 hq hα hβ hη hρ hs hsk) hlam
  rw [inner_mmMetricOp_eq_mmNormSq, mmNormSq, inner_add_left, inner_smul_left]
  simp only [conj_trivial, PiLp.sub_apply] at hdata ⊢
  have hsplit_mm : (1 / 2) * ∑ n : Fin N, mmDiagWeight Λ₁ lam p q α β η ρ sk n * (s n - sk n) ^ 2 =
      Λ₁ / 2 * ∑ n : Fin N, (s n - sk n) ^ 2 + lam * ((1 / 2) * ∑ n : Fin N,
        (chiQ q η ρ + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
          (s n - sk n) ^ 2) := by
    simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by dsimp only [mmDiagWeight]; ring
  linarith

end Majorization
/-! ### Section 5: Counterexample to Unguarded Eq. (14) and Eq. (16) -/
section Counterexample
private lemma sqrt_sq_add_ten_neg_eight_bounds {c : ℝ} (hc : 1 ≤ c) :
    c < Real.sqrt (c ^ 2 + (1 / 10000 : ℝ) ^ 2) ∧
      Real.sqrt (c ^ 2 + (1 / 10000 : ℝ) ^ 2) < c + 1 / 100000 :=
  ⟨by conv_lhs => rw [← Real.sqrt_sq (zero_le_one.trans hc)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _)
        (lt_add_of_pos_right (c ^ 2) (by norm_num : (0 : ℝ) < (1 / 10000) ^ 2)),
   by rw [Real.sqrt_lt' (by linarith)]; nlinarith⟩

/-- Compiling counterexample showing that the unguarded majorization inequality Eq. (14) and the
unnormalized initial trust-region radius $\rho_{\mathrm{raw}} = \sum_{n=1}^N |s_{k,n}|^q$ in
Eq. (16) fail when $\bm{s}_k \notin \overline{\mathcal{B}}_{q,\rho_{\mathrm{raw}}}$:
for $N = 1$, $(p, q) = (1, 2)$, $\alpha = 10^{-4}$, $\beta = 10$, $\eta = 1/5$,
$\Lambda_1 = 10^{-3}$, $\lambda = 1$, $\bm{s}_k = (2)$, $\rho_{\mathrm{raw}} = |2|^2 = 4$, and
$\bm{s} = (4)$, all parameter conditions (including Condition (9)) hold and
$\bm{s} \in \overline{\mathcal{B}}_{2,4}$, yet $\bm{s}_k \notin \overline{\mathcal{B}}_{2,4}$ and
both the SPOQ majorant and the composite objective majorant with $\bm{A}_{1,\rho_{\mathrm{raw}}}$
strictly fail at $\bm{s}$. -/
theorem counterexample_unguarded_eq14_and_eq16 :
    let p : ℝ := 1
    let q : ℝ := 2
    let α : ℝ := 1 / 10000
    let β : ℝ := 10
    let η : ℝ := 1 / 5
    let Λ₁ : ℝ := 1 / 1000
    let lam : ℝ := 1
    let sk : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    let ρ_raw : ℝ := ∑ n : Fin 1, |sk n| ^ (2 : ℝ)
    let s : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![4]
    let ρ_data : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2) * Λ₁ * ‖x‖ ^ 2
    let gradρ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ Λ₁ • x
    0 < p ∧ p < 2 ∧ 2 ≤ q ∧ 0 < α ∧ 0 < β ∧ 0 < η ∧ 0 < Λ₁ ∧ 0 < lam ∧ 0 ≤ ρ_raw ∧
      SpoqCondition p q α β η ∧
      TauCeti.HasLipschitzGrad Λ₁ ρ_data gradρ ∧
      s ∈ closedBallComplement q ρ_raw ∧
      sk ∉ closedBallComplement q ρ_raw ∧
      spoqPenalty p q α β η sk + inner ℝ (gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * ∑ n : Fin 1,
          (chiQ q η ρ_raw + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
            (s n - sk n) ^ 2 < spoqPenalty p q α β η s ∧
      (ρ_data sk + lam * spoqPenalty p q α β η sk) +
        inner ℝ (gradρ sk + lam • gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * inner ℝ (s - sk) (mmMetricOp Λ₁ lam p q α β η ρ_raw sk (s - sk)) <
          ρ_data s + lam * spoqPenalty p q α β η s := by
  intro p q α β η Λ₁ lam sk ρ_raw s ρ_data gradρ
  have ⟨hp, hp2, hq, hα, hβ, hη, hΛ₁, hlam⟩ :
      0 < p ∧ p < 2 ∧ 2 ≤ q ∧ 0 < α ∧ 0 < β ∧ 0 < η ∧ 0 < Λ₁ ∧ 0 < lam := by
    dsimp only [p, q, α, β, η, Λ₁, lam]; norm_num
  have hρ_val : ρ_raw = 4 := by simp [ρ_raw, sk]; norm_num
  have hcond : SpoqCondition p q α β η := Or.inr ⟨rfl, by
    dsimp only [p, α, β, η]; rw [Real.rpow_one, show (1 - 2 : ℝ) = -(1 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num⟩
  have hρ_smooth : TauCeti.HasLipschitzGrad Λ₁ ρ_data gradρ := by
    have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))
    refine ⟨hΛ₁.le, fun x ↦ ?_, fun x y ↦ ?_⟩
    · convert (hhalf.hasFDerivAt x).const_mul Λ₁ using 1
      · ext z; dsimp only [ρ_data]; ring
      · ext h; simp [gradρ]
    · simp only [gradρ, ← smul_sub, norm_smul, Real.norm_of_nonneg hΛ₁.le]; exact le_rfl
  have hs_mem : s ∈ closedBallComplement q ρ_raw := by
    rw [mem_closedBallComplement_iff, hρ_val]; simp [s, q]
  have hsk_not_mem : sk ∉ closedBallComplement q ρ_raw := by
    rw [mem_closedBallComplement_iff, hρ_val]
    simp only [Fin.sum_univ_one, sk, q, Matrix.cons_val_zero, Nat.abs_ofNat, not_le]; norm_num
  let a2 := Real.sqrt (4 + (1 / 10000 : ℝ) ^ 2)
  let a4 := Real.sqrt (16 + (1 / 10000 : ℝ) ^ 2)
  have ha2_eq : Real.sqrt ((2 : ℝ) ^ 2 + (1 / 10000) ^ 2) = a2 := by dsimp only [a2]; norm_num
  have ha4_eq : Real.sqrt ((4 : ℝ) ^ 2 + (1 / 10000) ^ 2) = a4 := by dsimp only [a4]; norm_num
  obtain ⟨ha2_gt, ha2_lt⟩ := sqrt_sq_add_ten_neg_eight_bounds (c := 2) (by norm_num)
  obtain ⟨ha4_gt, ha4_lt⟩ := sqrt_sq_add_ten_neg_eight_bounds (c := 4) (by norm_num)
  rw [ha2_eq] at ha2_gt ha2_lt
  rw [ha4_eq] at ha4_gt ha4_lt
  have ha2_pos : 0 < a2 := by linarith
  have hDp_a2_pos : 0 < a2 + 99999 / 10000 := by linarith
  have hDp_sk : ellPAlphaPow p α sk + β ^ p = a2 + 99999 / 10000 := by
    simp only [ellPAlphaPow, Fin.sum_univ_one, p, α, β, sk, Matrix.cons_val_zero, Real.rpow_one]
    rw [← Real.sqrt_eq_rpow, ha2_eq]; ring
  have hDp_s : ellPAlphaPow p α s + β ^ p = a4 + 99999 / 10000 := by
    simp only [ellPAlphaPow, Fin.sum_univ_one, p, α, β, s, Matrix.cons_val_zero, Real.rpow_one]
    rw [← Real.sqrt_eq_rpow, ha4_eq]; ring
  have hDq_sk : ellQEtaPow q η sk = 101 / 25 := by
    simp only [ellQEtaPow, Fin.sum_univ_one, q, η, sk, Matrix.cons_val_zero]; norm_num
  have hDq_s : ellQEtaPow q η s = 401 / 25 := by
    simp only [ellQEtaPow, Fin.sum_univ_one, q, η, s, Matrix.cons_val_zero]; norm_num
  have hchi : chiQ q η ρ_raw = 25 / 401 := by
    dsimp only [chiQ]; rw [hρ_val]; dsimp only [q, η]; norm_num
  have hDp_sk_pos : 0 < ellPAlphaPow p α sk + β ^ p := by rw [hDp_sk]; linarith
  have hDp_s_pos : 0 < ellPAlphaPow p α s + β ^ p := by rw [hDp_s]; linarith
  have hlog_p : (1 / p) * Real.log (ellPAlphaPow p α s + β ^ p) -
      (1 / p) * Real.log (ellPAlphaPow p α sk + β ^ p) > 14 / 100 := by
    rw [show (1 / p : ℝ) = 1 by dsimp only [p]; norm_num, one_mul, one_mul]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hDp_sk_pos hDp_s_pos)
    rw [Real.log_div hDp_sk_pos.ne' hDp_s_pos.ne'] at hlog
    have hdiv_lt : (ellPAlphaPow p α sk + β ^ p) / (ellPAlphaPow p α s + β ^ p) < 86 / 100 := by
      rw [div_lt_div_iff₀ hDp_s_pos (by norm_num), hDp_sk, hDp_s]; linarith
    linarith
  have hlog_q : (1 / q) * Real.log (ellQEtaPow q η s) -
      (1 / q) * Real.log (ellQEtaPow q η sk) < 6932 / 10000 := by
    rw [show (1 / q : ℝ) = 1 / 2 by dsimp only [q], ← mul_sub,
      ← Real.log_div (by rw [hDq_s]; norm_num) (by rw [hDq_sk]; norm_num), hDq_s, hDq_sk]
    have hlt4 : Real.log ((401 / 25 : ℝ) / (101 / 25)) < Real.log 4 :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hneg_half : (2 ^ 2 + α ^ 2) ^ (1 / 2 - 1 : ℝ) = a2⁻¹ := by
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow]; dsimp only [α]; rw [ha2_eq]
  have hDp_sk' : ellPAlphaPow 1 α (WithLp.toLp 2 ![2]) + β ^ (1 : ℝ) = a2 + 99999 / 10000 := hDp_sk
  have hDq_sk' : ellQEtaPow 2 η (WithLp.toLp 2 ![2]) = 101 / 25 := hDq_sk
  have hinner_val : inner ℝ (gradSpoqPenalty p q α β η sk) (s - sk) =
      4 / (a2 * (a2 + 99999 / 10000)) - 100 / 101 := by
    rw [euclidean_inner_eq_sum, Fin.sum_univ_one]
    simp only [PiLp.sub_apply, gradSpoqPenalty_apply, sk, s, p, q, Matrix.cons_val_zero,
      sub_self, Real.rpow_zero, mul_one, hneg_half, hDp_sk', hDq_sk']
    field_simp [ha2_pos.ne', hDp_a2_pos.ne']; ring
  have hquad_val : (1 / 2) * ∑ n : Fin 1,
      (chiQ q η ρ_raw + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
        (s n - sk n) ^ 2 = 50 / 401 + 2 / (a2 * (a2 + 99999 / 10000)) := by
    rw [Fin.sum_univ_one, hchi]; simp only [sk, s, p, Matrix.cons_val_zero, hneg_half, hDp_sk']
    field_simp [ha2_pos.ne', hDp_a2_pos.ne']; ring
  have h6_bound : 6 / (a2 * (a2 + 99999 / 10000)) < 6 / (239998 / 10000) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) (by nlinarith)
  have hspoq_fail :
      spoqPenalty p q α β η sk + inner ℝ (gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * ∑ n : Fin 1,
          (chiQ q η ρ_raw + (sk n ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
            (s n - sk n) ^ 2 < spoqPenalty p q α β η s := by
    rw [spoqPenalty_eq_sub_log hp hα hβ hη s, spoqPenalty_eq_sub_log hp hα hβ hη sk,
      hinner_val, hquad_val]
    linarith [show 4 / (a2 * (a2 + 99999 / 10000)) + 2 / (a2 * (a2 + 99999 / 10000)) =
      6 / (a2 * (a2 + 99999 / 10000)) by ring]
  have hcomp_fail :
      (ρ_data sk + lam * spoqPenalty p q α β η sk) +
        inner ℝ (gradρ sk + lam • gradSpoqPenalty p q α β η sk) (s - sk) +
        (1 / 2) * inner ℝ (s - sk) (mmMetricOp Λ₁ lam p q α β η ρ_raw sk (s - sk)) <
          ρ_data s + lam * spoqPenalty p q α β η s := by
    have hquad_exact : ρ_data s =
        ρ_data sk + Λ₁ * inner ℝ sk (s - sk) + (1 / 2) * Λ₁ * (s 0 - sk 0) ^ 2 := by
      dsimp only [ρ_data]
      rw [euclidean_inner_eq_sum, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
      simp only [PiLp.sub_apply]; ring
    rw [inner_mmMetricOp_eq_mmNormSq, mmNormSq, Fin.sum_univ_one, inner_add_left,
      inner_smul_left, hquad_exact]
    dsimp only [gradρ]
    rw [inner_smul_left]
    simp only [conj_trivial, PiLp.sub_apply, lam, one_mul]
    rw [Fin.sum_univ_one] at hspoq_fail
    have hsplit_mm :
        (1 / 2) * (mmDiagWeight Λ₁ 1 p q α β η ρ_raw sk 0 * (s 0 - sk 0) ^ 2) =
          (1 / 2) * Λ₁ * (s 0 - sk 0) ^ 2 + (1 / 2) *
            ((chiQ q η ρ_raw + (sk 0 ^ 2 + α ^ 2) ^ (p / 2 - 1) / (ellPAlphaPow p α sk + β ^ p)) *
              (s 0 - sk 0) ^ 2) := by dsimp only [mmDiagWeight]; ring
    linarith
  exact ⟨hp, hp2, hq, hα, hβ, hη, hΛ₁, hlam, by linarith, hcond, hρ_smooth,
    hs_mem, hsk_not_mem, hspoq_fail, hcomp_fail⟩
end Counterexample
end Papers.arxiv_2301_01514
