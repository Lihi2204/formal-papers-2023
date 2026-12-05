module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qifeng Zhang, Jiyuan Zhang, Zhimin Zhang,
   "Error estimates of invariant-preserving difference schemes for the rotation-two-component
   Camassa--Holm system with small energy", arXiv:2304.07563 (v1),
   https://arxiv.org/abs/2304.07563v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2304_07563/README.md.
-/

public import Papers.arxiv_2304_07563.Defs

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Local Truncation Error and Exact Grid Estimates for the R2CH Difference Scheme

Pointwise periodic supremum bounds, spatial periodicity and mean-value difference bounds for exact
grid evaluations, second-order $O(\tau^2 + h^2)$ local truncation error estimates for the two-level
invariant-preserving rotation-two-component Camassa--Holm (R2CH) difference scheme, and smooth
traveling-wave exact PDE solutions (`arXiv:2304.07563v1`, Section 3.1):

1. Monotonicity of `IsMixedContDiff`, nonnegativity and global $L$-periodic supremum bounds for
   `supOnBox`, `c0Val`, and `cMaxVal` across $\mathbb{R} \times [0, T]$.
2. Spatial $M$-periodicity of `exactGridU` and `exactGridRho`, discrete product rule for
   `centralFirstDiff`, and global Lagrange mean-value bounds on exact grid averages and differences.
3. Symmetric midpoint and central-difference Taylor remainder bounds yielding the uniform
   $O(\tau^2 + h^2)$ local truncation error theorem `exists_truncation_error_bound`.
4. Mixed-smoothness constructors and non-constant $L$-periodic traveling-wave solutions of the R2CH
   system.

## Main declarations

- `Papers.arxiv_2304_07563.IsMixedContDiff.mono`
- `Papers.arxiv_2304_07563.supOnBox_nonneg`,
  `Papers.arxiv_2304_07563.abs_le_supOnBox_of_periodic`,
  `Papers.arxiv_2304_07563.c0Val_nonneg`, `Papers.arxiv_2304_07563.cMaxVal_nonneg`
- `Papers.arxiv_2304_07563.abs_u_le_cMaxVal`, `Papers.arxiv_2304_07563.abs_ux_le_c0Val`,
  `Papers.arxiv_2304_07563.abs_uxx_le_c0Val`, `Papers.arxiv_2304_07563.abs_ut_le_c0Val`,
  `Papers.arxiv_2304_07563.abs_rho_le_c0Val`, `Papers.arxiv_2304_07563.abs_rhox_le_c0Val`
- `Papers.arxiv_2304_07563.periodic_exactGridU`,
  `Papers.arxiv_2304_07563.periodic_exactGridRho`
- `Papers.arxiv_2304_07563.abs_exactGridU_le`, `Papers.arxiv_2304_07563.abs_exactGridRho_le`,
  `Papers.arxiv_2304_07563.abs_timeAvg_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_timeAvg_exactGridRho_le`,
  `Papers.arxiv_2304_07563.abs_backwardDiff_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_backwardDiff_timeAvg_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_centralFirstDiff_timeAvg_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_centralFirstDiff_timeAvg_exactGridRho_le`,
  `Papers.arxiv_2304_07563.abs_backwardDiff_centralFirstDiff_timeAvg_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_timeDiff_exactGridU_le`,
  `Papers.arxiv_2304_07563.abs_centralFirstDiff_mul_timeAvg_le`
- `Papers.arxiv_2304_07563.exists_truncation_error_bound`
- `Papers.arxiv_2304_07563.isMixedContDiff_travelingWave`,
  `Papers.arxiv_2304_07563.isMixedContDiff_const`,
  `Papers.arxiv_2304_07563.isExactR2CHSolution_const`,
  `Papers.arxiv_2304_07563.isExactR2CHSolution_travelingWave_rho`

## Source correspondence

- Source file: `Manuscript.tex` (`arXiv:2304.07563v1`)
- , : `c0Val_nonneg`, `cMaxVal_nonneg`, `abs_u_le_cMaxVal`,
  `abs_ux_le_c0Val`, `abs_uxx_le_c0Val`, `abs_ut_le_c0Val`, `abs_rho_le_c0Val`, `abs_rhox_le_c0Val`
- , , : `periodic_exactGridU`,
  `periodic_exactGridRho`
- , , , , ,
  : `exists_truncation_error_bound`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_07563

open NumericalAnalysis

noncomputable section

/-! ### 1. Compact-Box and Periodic Supremum Bounds -/

/-- Monotonicity of mixed space-time smoothness `IsMixedContDiff` in both differentiation orders. -/
theorem IsMixedContDiff.mono {p₁ q₁ p₂ q₂ : ℕ} {T : ℝ} {u : ℝ × ℝ → ℝ}
    (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) (hu : IsMixedContDiff p₂ q₂ T u) :
    IsMixedContDiff p₁ q₁ T u := by
  rw [isMixedContDiff_def] at hu ⊢; rcases hu with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨fun t ht ↦ (h1 t ht).of_le (Nat.cast_le.mpr hp),
    fun j hj x ↦ (h2 j (hj.trans hp) x).of_le (Nat.cast_le.mpr hq),
    fun k hk t ht ↦ (h3 k (hk.trans hq) t ht).of_le (Nat.cast_le.mpr hp),
    fun j hj k hk ↦ h4 j (hj.trans hp) k (hk.trans hq),
    fun j hj k hk ↦ h5 j (hj.trans hp) k (hk.trans hq)⟩

/-- Nonnegativity of the space-time rectangle supremum `supOnBox L T f`. -/
theorem supOnBox_nonneg {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (f : ℝ × ℝ → ℝ) :
    0 ≤ supOnBox L T f := by
  rw [supOnBox_def]
  by_cases hbdd : BddAbove ((fun xt ↦ |f xt|) '' boxLT L T)
  · exact (abs_nonneg (f (0, 0))).trans
      (le_csSup hbdd ⟨(0, 0), mem_boxLT.mpr ⟨⟨le_rfl, hL⟩, ⟨le_rfl, hT⟩⟩, rfl⟩)
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Any continuous function on $\mathbb{R} \times [0, T]$ that is spatially $L$-periodic for each
$t \in [0, T]$ is bounded in magnitude on $\mathbb{R} \times [0, T]$ by `supOnBox L T f`. -/
theorem abs_le_supOnBox_of_periodic {L T : ℝ} (hL : 0 < L) {f : ℝ × ℝ → ℝ}
    (hcont : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 T))
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ f (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |f (x, t)| ≤ supOnBox L T f := by
  rw [supOnBox_def]
  have hcomp : IsCompact (boxLT L T) := by rw [boxLT_def]; exact isCompact_Icc.prod isCompact_Icc
  have hcont_box : ContinuousOn (fun xt ↦ |f xt|) (boxLT L T) :=
    continuous_abs.comp_continuousOn
      (hcont.mono (by rw [boxLT_def]; exact Set.prod_mono (Set.subset_univ _) subset_rfl))
  have hbdd := (hcomp.image_of_continuousOn hcont_box).bddAbove
  set y : ℝ := Int.fract (x / L) * L
  have hy_mem : y ∈ Set.Icc 0 L :=
    ⟨mul_nonneg (Int.fract_nonneg _) hL.le, by nlinarith [(Int.fract_lt_one (x / L)).le]⟩
  have hxy : y + (⌊x / L⌋ : ℝ) * L = x := by
    dsimp [y]; rw [← add_mul, Int.fract_add_floor, div_mul_cancel₀ x hL.ne']
  rw [show f (x, t) = f (y, t) by rw [← hxy]; exact (hper t ht).int_mul ⌊x / L⌋ y]
  exact le_csSup hbdd ⟨(y, t), mem_boxLT.mpr ⟨hy_mem, ht⟩, rfl⟩

/-- Nonnegativity of the exact-solution derivative bound constant `c0Val`. -/
theorem c0Val_nonneg {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (u ρ : ℝ × ℝ → ℝ) :
    0 ≤ c0Val L T u ρ := by rw [c0Val_def]; exact le_max_of_le_left (supOnBox_nonneg hL hT _)

/-- Nonnegativity of the velocity amplitude bound constant `cMaxVal`. -/
theorem cMaxVal_nonneg {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (u : ℝ × ℝ → ℝ) :
    0 ≤ cMaxVal L T u := by rw [cMaxVal_def]; exact supOnBox_nonneg hL hT u

private lemma periodic_partialX {L : ℝ} {u : ℝ × ℝ → ℝ} {t : ℝ}
    (hper : Function.Periodic (fun x ↦ u (x, t)) L) (j : ℕ) :
    Function.Periodic (fun x ↦ partialX j u x t) L := by
  simpa only [partialX_def] using hper.iteratedDeriv j

private lemma periodic_partialT {L T : ℝ} {u : ℝ × ℝ → ℝ}
    (hper : ∀ s ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, s)) L)
    (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Function.Periodic (fun x ↦ partialT k T u x t) L := fun x ↦ by
  simp only [partialT_apply]; exact iteratedDerivWithin_congr (fun s hs ↦ hper s hs x) ht

private lemma abs_mixedPartial_le_supOnBox {p q j k : ℕ} {L T : ℝ} (hL : 0 < L)
    {u : ℝ × ℝ → ℝ} (hu : IsMixedContDiff p q T u) (hj : j ≤ p) (hk : k ≤ q)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |partialT k T (fun y ↦ partialX j u y.1 y.2) x t| ≤
      supOnBox L T (fun xt ↦ partialT k T (fun y ↦ partialX j u y.1 y.2) xt.1 xt.2) := by
  rw [isMixedContDiff_def] at hu
  exact abs_le_supOnBox_of_periodic hL (hu.2.2.2.2 j hj k hk)
    (fun s hs ↦ periodic_partialT (fun r hr ↦ periodic_partialX (hper r hr) j) k hs) x ht

/-- Global bound $|u(x, t)| \le c_{\max}$ for $L$-periodic $u \in C^{p, q}(\mathbb{R} \times
[0, T])$. -/
theorem abs_u_le_cMaxVal {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff p q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |u (x, t)| ≤ cMaxVal L T u := by
  simpa only [partialT_zero, partialX_zero, cMaxVal_def] using
    abs_mixedPartial_le_supOnBox hL hu (Nat.zero_le p) (Nat.zero_le q) hper x ht

/-- Global bound $|\partial_x u(x, t)| \le c_0$ for $L$-periodic $u \in C^{p + 1, q}(\mathbb{R}
\times [0, T])$. -/
theorem abs_ux_le_c0Val {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff (p + 1) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |partialX 1 u x t| ≤ c0Val L T u ρ := by
  have h := abs_mixedPartial_le_supOnBox hL hu (by omega : 1 ≤ p + 1) (Nat.zero_le q) hper x ht
  simp only [partialT_zero] at h; rw [c0Val_def]; exact le_max_of_le_left h

/-- Global bound $|\partial_x^2 u(x, t)| \le c_0$ for $L$-periodic $u \in C^{p + 2, q}(\mathbb{R}
\times [0, T])$. -/
theorem abs_uxx_le_c0Val {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff (p + 2) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |partialX 2 u x t| ≤ c0Val L T u ρ := by
  have h := abs_mixedPartial_le_supOnBox hL hu (by omega : 2 ≤ p + 2) (Nat.zero_le q) hper x ht
  simp only [partialT_zero] at h; rw [c0Val_def]; exact le_max_of_le_right (le_max_of_le_left h)

/-- Global bound $|\partial_t u(x, t)| \le c_0$ for $L$-periodic $u \in C^{p, q + 1}(\mathbb{R}
\times [0, T])$. -/
theorem abs_ut_le_c0Val {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff p (q + 1) T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |partialT 1 T u x t| ≤ c0Val L T u ρ := by
  have h := abs_mixedPartial_le_supOnBox hL hu (Nat.zero_le p) (by omega : 1 ≤ q + 1) hper x ht
  simp only [partialX_zero] at h; rw [c0Val_def]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_left h))

/-- Global bound $|\rho(x, t)| \le c_0$ for $L$-periodic $\rho \in C^{p, q}(\mathbb{R} \times
[0, T])$. -/
theorem abs_rho_le_c0Val {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hρ : IsMixedContDiff p q T ρ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |ρ (x, t)| ≤ c0Val L T u ρ := by
  have h := abs_mixedPartial_le_supOnBox hL hρ (Nat.zero_le p) (Nat.zero_le q) hper x ht
  simp only [partialT_zero, partialX_zero] at h; rw [c0Val_def]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left h)))

/-- Global bound $|\partial_x \rho(x, t)| \le c_0$ for $L$-periodic $\rho \in C^{p + 1, q}(
\mathbb{R} \times [0, T])$. -/
theorem abs_rhox_le_c0Val {L T : ℝ} (hL : 0 < L) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hρ : IsMixedContDiff (p + 1) q T ρ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : |partialX 1 ρ x t| ≤ c0Val L T u ρ := by
  have h := abs_mixedPartial_le_supOnBox hL hρ (by omega : 1 ≤ p + 1) (Nat.zero_le q) hper x ht
  simp only [partialT_zero] at h; rw [c0Val_def]
  exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_of_le_right h)))

/-! ### 2. Exact Grid Periodicity and Mean-Value Difference Bounds -/

private lemma gridStep_pos {L : ℝ} {M : ℕ} (hL : 0 < L) (hM : 0 < M) : 0 < gridStep L M := by
  rw [gridStep_def]; exact div_pos hL (Nat.cast_pos.mpr hM)

private lemma timeStep_pos {T : ℝ} {N : ℕ} (hT : 0 < T) (hN : 0 < N) : 0 < timeStep T N := by
  rw [timeStep_def]; exact div_pos hT (Nat.cast_pos.mpr hN)

private lemma timeNode_mem_Icc {T : ℝ} {N n : ℕ} (hT : 0 ≤ T) (hn : n ≤ N) :
    timeNode (timeStep T N) n ∈ Set.Icc 0 T := by
  rw [timeNode_apply, timeStep_def]
  by_cases hN : N = 0
  · subst hN; cases Nat.eq_zero_of_le_zero hn; simp [hT]
  · have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    refine ⟨by positivity, (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (by positivity)).trans_eq (mul_div_cancel₀ T hNpos.ne')⟩

private lemma midpoint_timeNode_mem_Icc {T : ℝ} {N n : ℕ} (hT : 0 ≤ T) (hn : n < N) :
    (timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2 ∈ Set.Icc 0 T := by
  rcases Set.mem_Icc.mp (timeNode_mem_Icc hT hn.le) with ⟨ha1, _⟩
  rcases Set.mem_Icc.mp (timeNode_mem_Icc hT hn) with ⟨_, hb2⟩
  exact ⟨by linarith, by linarith⟩

private lemma timeNode_succ_sub (τ : ℝ) (n : ℕ) : timeNode τ (n + 1) - timeNode τ n = τ := by
  simp only [timeNode_apply]; push_cast; ring

private lemma timeNode_lt_succ {T : ℝ} {N n : ℕ} (hT : 0 < T) (hn : n < N) :
    timeNode (timeStep T N) n < timeNode (timeStep T N) (n + 1) := by
  linarith [timeNode_succ_sub (timeStep T N) n, timeStep_pos hT (Nat.zero_lt_of_lt hn)]

private lemma gridNode_add_period {L : ℝ} {M : ℕ} (hM : 0 < M) (i : ℤ) :
    gridNode (gridStep L M) (i + (M : ℤ)) = gridNode (gridStep L M) i + L := by
  rw [gridNode_apply, gridNode_apply, gridStep_def]; push_cast
  rw [add_mul, mul_div_cancel₀ L (Nat.cast_ne_zero.mpr hM.ne')]

/-- Spatial $M$-periodicity of the exact velocity grid evaluation `exactGridU`. -/
theorem periodic_exactGridU {L T : ℝ} {M N : ℕ} (hM : 0 < M) {u : ℝ × ℝ → ℝ}
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (hT : 0 ≤ T) {n : ℕ} (hn : n ≤ N) :
    Function.Periodic (exactGridU (gridStep L M) (timeStep T N) u n) (M : ℤ) := fun i ↦ by
  simp only [exactGridU_apply, gridNode_add_period hM i]; exact hper _ (timeNode_mem_Icc hT hn) _

/-- Spatial $M$-periodicity of the exact elevation grid evaluation `exactGridRho`. -/
theorem periodic_exactGridRho {L T : ℝ} {M N : ℕ} (hM : 0 < M) {ρ : ℝ × ℝ → ℝ}
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    (hT : 0 ≤ T) {n : ℕ} (hn : n ≤ N) :
    Function.Periodic (exactGridRho (gridStep L M) (timeStep T N) ρ n) (M : ℤ) := fun i ↦ by
  simp only [exactGridRho_apply, gridNode_add_period hM i]; exact hper _ (timeNode_mem_Icc hT hn) _

private lemma centralFirstDiff_mul (h : ℝ) (A B : ℤ → ℝ) (i : ℤ) :
    centralFirstDiff h (fun j ↦ A j * B j) i =
      A (i + 1) * centralFirstDiff h B i + centralFirstDiff h A i * B (i - 1) := by
  simp only [centralFirstDiff_def, smul_eq_mul]; ring

private lemma centralFirstDiff_sub (h : ℝ) (A B : ℤ → ℝ) (i : ℤ) :
    centralFirstDiff h (A - B) i = centralFirstDiff h A i - centralFirstDiff h B i := by
  simp only [centralFirstDiff_def, smul_eq_mul, Pi.sub_apply]; ring

private lemma centralSecondDiff_sub (h : ℝ) (A B : ℤ → ℝ) (i : ℤ) :
    centralSecondDiff h (A - B) i = centralSecondDiff h A i - centralSecondDiff h B i := by
  simp only [centralSecondDiff_def, smul_eq_mul, Pi.sub_apply]; ring

private lemma centralSecondDiff_sub_fn (h : ℝ) (A B : ℤ → ℝ) :
    centralSecondDiff h A - centralSecondDiff h B = centralSecondDiff h (A - B) := by
  ext i; exact (centralSecondDiff_sub h A B i).symm

private lemma abs_half_add_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |(1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b| ≤ C := by
  have h := abs_add_le ((1 / 2 : ℝ) * a) ((1 / 2 : ℝ) * b)
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h; linarith

private lemma timeAvg_eq_smul_add (v : ℕ → ℤ → ℝ) (n : ℕ) :
    timeAvg v n = (1 / 2 : ℝ) • v n + (1 / 2 : ℝ) • v (n + 1) := by
  ext i; simp only [timeAvg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma abs_quot_sub_le {d C : ℝ} (hd : 0 < d) {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hC : ∀ x, |deriv g x| ≤ C) {a b : ℝ} (hab : b - a = d) :
    |d⁻¹ * (g b - g a)| ≤ C := by
  rw [abs_mul, abs_inv, abs_of_pos hd]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (fun x _ ↦ hg x)
    (fun x _ ↦ by simpa only [Real.norm_eq_abs] using hC x)
    convex_univ (Set.mem_univ a) (Set.mem_univ b)
  simp only [Real.norm_eq_abs, hab, abs_of_pos hd] at hmvt
  exact (mul_le_mul_of_nonneg_left hmvt (by positivity)).trans_eq (by field_simp [hd.ne'])

private lemma abs_backwardDiff_grid_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hC : ∀ x, |deriv g x| ≤ C) (i : ℤ) :
    |backwardDiff h (fun j ↦ g (gridNode h j)) i| ≤ C := by
  rw [backwardDiff_def, smul_eq_mul]
  exact abs_quot_sub_le hh (hg.differentiable one_ne_zero) hC
    (by simp only [gridNode_apply]; push_cast; ring)

private lemma abs_centralFirstDiff_grid_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 1 g) (hC : ∀ x, |deriv g x| ≤ C) (i : ℤ) :
    |centralFirstDiff h (fun j ↦ g (gridNode h j)) i| ≤ C := by
  rw [centralFirstDiff_def, smul_eq_mul]
  exact abs_quot_sub_le (by positivity) (hg.differentiable one_ne_zero) hC
    (by simp only [gridNode_apply]; push_cast; ring)

private lemma abs_shift_diff_deriv_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hC : ∀ x, |iteratedDeriv 2 g x| ≤ C) (y : ℝ) :
    |deriv (fun z ↦ g (z + h) - g z) y| ≤ C * h := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hd2 : Differentiable ℝ (deriv g) := by
    rw [← iteratedDeriv_one]; exact hg.differentiable_iteratedDeriv 1 (by norm_num)
  have hd_eq : deriv (fun z ↦ g (z + h) - g z) y = deriv ((fun z ↦ g (z + h)) - g) y := rfl
  rw [hd_eq, (((hd1 (y + h)).hasDerivAt.comp_add_const y h).sub (hd1 y).hasDerivAt).deriv]
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (C := C) (fun z _ ↦ hd2 z)
    (fun z _ ↦ by
      rw [Real.norm_eq_abs,
        show deriv (deriv g) z = iteratedDeriv 2 g z by rw [iteratedDeriv_succ, iteratedDeriv_one]]
      exact hC z)
    convex_univ (Set.mem_univ y) (Set.mem_univ (y + h))
  simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hh] using hmvt

private lemma abs_centralSecondDiff_grid_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hC : ∀ x, |iteratedDeriv 2 g x| ≤ C) (i : ℤ) :
    |centralSecondDiff h (fun j ↦ g (gridNode h j)) i| ≤ C := by
  let φ : ℝ → ℝ := fun z ↦ g (z + h) - g z
  have hφ_diff : Differentiable ℝ φ := ((hg.differentiable (by decide)).comp
    (differentiable_id.add_const h)).sub (hg.differentiable (by decide))
  have hq := abs_quot_sub_le hh hφ_diff (abs_shift_diff_deriv_le hh hg hC)
    (a := ((i : ℝ) - 1) * h) (b := (i : ℝ) * h) (by ring)
  rw [show centralSecondDiff h (fun j ↦ g (gridNode h j)) i =
      h⁻¹ * (h⁻¹ * (φ ((i : ℝ) * h) - φ (((i : ℝ) - 1) * h))) by
    simp only [centralSecondDiff_def, smul_eq_mul, gridNode_apply, φ]; push_cast
    rw [show (i : ℝ) * h + h = ((i : ℝ) + 1) * h by ring,
      show ((i : ℝ) - 1) * h + h = (i : ℝ) * h by ring]; field_simp [hh.ne']; ring,
    abs_mul, abs_inv, abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_left hq (by positivity)).trans_eq (by field_simp [hh.ne'])

private lemma abs_backwardDiff_centralFirstDiff_grid_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hC : ∀ x, |iteratedDeriv 2 g x| ≤ C) (i : ℤ) :
    |backwardDiff h (centralFirstDiff h (fun j ↦ g (gridNode h j))) i| ≤ C := by
  rw [show backwardDiff h (centralFirstDiff h (fun j ↦ g (gridNode h j))) i =
      (1 / 2 : ℝ) * centralSecondDiff h (fun j ↦ g (gridNode h j)) i +
        (1 / 2 : ℝ) * centralSecondDiff h (fun j ↦ g (gridNode h j)) (i - 1) by
    simp only [backwardDiff_def, centralFirstDiff_def, centralSecondDiff_def, smul_eq_mul,
      sub_add_cancel]; field_simp [hh.ne']; ring]
  exact abs_half_add_le (abs_centralSecondDiff_grid_le hh hg hC i)
    (abs_centralSecondDiff_grid_le hh hg hC (i - 1))

/-- Global bound $|U_i^n| \le c_{\max}$ for exact velocity grid values across $n \le N$ and
$i \in \mathbb{Z}$. -/
theorem abs_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    {p q : ℕ} {u : ℝ × ℝ → ℝ} (hu : IsMixedContDiff p q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n ≤ N) (i : ℤ) :
    |exactGridU (gridStep L M) (timeStep T N) u n i| ≤ cMaxVal L T u := by
  rw [exactGridU_apply]
  exact abs_u_le_cMaxVal hL hu hper (gridNode (gridStep L M) i) (timeNode_mem_Icc hT hn)

/-- Global bound $|\Pi_i^n| \le c_0$ for exact elevation grid values across $n \le N$ and
$i \in \mathbb{Z}$. -/
theorem abs_exactGridRho_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hρ : IsMixedContDiff p q T ρ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    {n : ℕ} (hn : n ≤ N) (i : ℤ) :
    |exactGridRho (gridStep L M) (timeStep T N) ρ n i| ≤ c0Val L T u ρ := by
  rw [exactGridRho_apply]
  exact abs_rho_le_c0Val (u := u) hL hρ hper (gridNode (gridStep L M) i) (timeNode_mem_Icc hT hn)

/-- Global bound $|U_i^{n+1/2}| \le c_{\max}$ for temporal midpoint averages of exact velocity grid
values. -/
theorem abs_timeAvg_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    {p q : ℕ} {u : ℝ × ℝ → ℝ} (hu : IsMixedContDiff p q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n i| ≤ cMaxVal L T u := by
  rw [timeAvg_apply, mul_add]
  exact abs_half_add_le (abs_exactGridU_le (M := M) hL hT hu hper hn.le i)
    (abs_exactGridU_le (M := M) hL hT hu hper hn i)

/-- Global bound $|\Pi_i^{n+1/2}| \le c_0$ for temporal midpoint averages of exact elevation grid
values. -/
theorem abs_timeAvg_exactGridRho_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hρ : IsMixedContDiff p q T ρ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |timeAvg (exactGridRho (gridStep L M) (timeStep T N) ρ) n i| ≤ c0Val L T u ρ := by
  rw [timeAvg_apply, mul_add]
  exact abs_half_add_le (abs_exactGridRho_le (M := M) (u := u) hL hT hρ hper hn.le i)
    (abs_exactGridRho_le (M := M) (u := u) hL hT hρ hper hn i)

/-- Global mean-value bound $|\delta_x U_{i-1/2}^n| \le c_0$ for backward spatial differences of
exact velocity grid values. -/
theorem abs_backwardDiff_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    (hM : 0 < M) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hu : IsMixedContDiff (p + 1) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n ≤ N) (i : ℤ) :
    |backwardDiff (gridStep L M) (exactGridU (gridStep L M) (timeStep T N) u n) i| ≤
      c0Val L T u ρ := by
  rw [exactGridU_def]; have ht := timeNode_mem_Icc hT hn
  exact abs_backwardDiff_grid_le (gridStep_pos hL hM)
    (((isMixedContDiff_def _ _ _ _).mp hu).1 _ ht |>.of_le (by norm_cast; omega))
    (fun x ↦ by simpa only [partialX_apply, iteratedDeriv_one] using
      abs_ux_le_c0Val (ρ := ρ) hL hu hper x ht) i

/-- Global mean-value bound $|\delta_x U_{i-1/2}^{n+1/2}| \le c_0$ for backward spatial differences
of midpoint-averaged exact velocity grid values. -/
theorem abs_backwardDiff_timeAvg_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    (hM : 0 < M) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hu : IsMixedContDiff (p + 1) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |backwardDiff (gridStep L M)
        (timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n) i| ≤ c0Val L T u ρ := by
  rw [timeAvg_eq_smul_add, backwardDiff_add, backwardDiff_smul, backwardDiff_smul,
    smul_eq_mul, smul_eq_mul]
  exact abs_half_add_le (abs_backwardDiff_exactGridU_le (ρ := ρ) hL hT hM hu hper hn.le i)
    (abs_backwardDiff_exactGridU_le (ρ := ρ) hL hT hM hu hper hn i)

private lemma abs_centralFirstDiff_timeAvg_grid_le {T h C : ℝ} {N n : ℕ}
    (hh : 0 < h) (hT : 0 ≤ T) (hn : n < N) {p q : ℕ} {w : ℝ × ℝ → ℝ}
    (hw : IsMixedContDiff (p + 1) q T w)
    (hwC : ∀ x, ∀ {t}, t ∈ Set.Icc 0 T → |partialX 1 w x t| ≤ C) (i : ℤ) :
    |centralFirstDiff h
        (timeAvg (fun m j ↦ w (gridNode h j, timeNode (timeStep T N) m)) n) i| ≤ C := by
  have hstep : ∀ {m : ℕ}, m ≤ N →
      |centralFirstDiff h (fun j ↦ w (gridNode h j, timeNode (timeStep T N) m)) i| ≤ C :=
    fun hm ↦ abs_centralFirstDiff_grid_le hh
      (((isMixedContDiff_def _ _ _ _).mp hw).1 _ (timeNode_mem_Icc hT hm) |>.of_le
        (by norm_cast; omega))
      (fun x ↦ by
        simpa only [partialX_apply, iteratedDeriv_one] using hwC x (timeNode_mem_Icc hT hm)) i
  rw [timeAvg_eq_smul_add, centralFirstDiff_add, centralFirstDiff_smul, centralFirstDiff_smul,
    smul_eq_mul, smul_eq_mul]
  exact abs_half_add_le (hstep hn.le) (hstep hn)

/-- Global mean-value bound $|\Delta_x U_i^{n+1/2}| \le c_0$ for central first differences of
midpoint-averaged exact velocity grid values. -/
theorem abs_centralFirstDiff_timeAvg_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    (hM : 0 < M) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hu : IsMixedContDiff (p + 1) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |centralFirstDiff (gridStep L M)
        (timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n) i| ≤ c0Val L T u ρ := by
  rw [exactGridU_def]; exact abs_centralFirstDiff_timeAvg_grid_le (gridStep_pos hL hM) hT hn hu
    (fun x {_} ht ↦ abs_ux_le_c0Val (ρ := ρ) hL hu hper x ht) i

/-- Global mean-value bound $|\Delta_x \Pi_i^{n+1/2}| \le c_0$ for central first differences of
midpoint-averaged exact elevation grid values. -/
theorem abs_centralFirstDiff_timeAvg_exactGridRho_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 ≤ T)
    (hM : 0 < M) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hρ : IsMixedContDiff (p + 1) q T ρ)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |centralFirstDiff (gridStep L M)
        (timeAvg (exactGridRho (gridStep L M) (timeStep T N) ρ) n) i| ≤ c0Val L T u ρ := by
  rw [exactGridRho_def]; exact abs_centralFirstDiff_timeAvg_grid_le (gridStep_pos hL hM) hT hn hρ
    (fun x {_} ht ↦ abs_rhox_le_c0Val (u := u) hL hρ hper x ht) i

/-- Global mean-value bound $|\delta_x \Delta_x U_i^{n+1/2}| \le c_0$ for backward differences of
central first differences of midpoint-averaged exact velocity grid values. -/
theorem abs_backwardDiff_centralFirstDiff_timeAvg_exactGridU_le {L T : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 ≤ T) (hM : 0 < M) {p q : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff (p + 2) q T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |backwardDiff (gridStep L M)
        (centralFirstDiff (gridStep L M)
          (timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n)) i| ≤ c0Val L T u ρ := by
  have hstep : ∀ {m : ℕ}, m ≤ N →
      |backwardDiff (gridStep L M)
        (centralFirstDiff (gridStep L M) (exactGridU (gridStep L M) (timeStep T N) u m)) i| ≤
        c0Val L T u ρ := fun hm ↦ by
    rw [exactGridU_def]; have ht := timeNode_mem_Icc hT hm
    exact abs_backwardDiff_centralFirstDiff_grid_le (gridStep_pos hL hM)
      (((isMixedContDiff_def _ _ _ _).mp hu).1 _ ht |>.of_le (by norm_cast; omega))
      (fun x ↦ by simpa only [partialX_apply] using abs_uxx_le_c0Val (ρ := ρ) hL hu hper x ht) i
  have hlin : centralFirstDiff (gridStep L M)
      (timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n) =
      (1 / 2 : ℝ) • centralFirstDiff (gridStep L M) (exactGridU (gridStep L M) (timeStep T N) u n) +
        (1 / 2 : ℝ) • centralFirstDiff (gridStep L M)
          (exactGridU (gridStep L M) (timeStep T N) u (n + 1)) := by
    ext j; simp only [timeAvg_eq_smul_add, centralFirstDiff_add, centralFirstDiff_smul,
      Pi.add_apply, Pi.smul_apply]
  rw [hlin, backwardDiff_add, backwardDiff_smul, backwardDiff_smul, smul_eq_mul, smul_eq_mul]
  exact abs_half_add_le (hstep hn.le) (hstep hn)

/-- Global mean-value bound $|\delta_t U_i^{n+1/2}| \le c_0$ for temporal forward difference
quotients of exact velocity grid values. -/
theorem abs_timeDiff_exactGridU_le {L T : ℝ} {M N : ℕ} (hL : 0 < L) (hT : 0 < T)
    {p q : ℕ} {u ρ : ℝ × ℝ → ℝ} (hu : IsMixedContDiff p (q + 1) T u)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |timeDiff (timeStep T N) (exactGridU (gridStep L M) (timeStep T N) u) n i| ≤
      c0Val L T u ρ := by
  have hτ : 0 < timeStep T N := timeStep_pos hT (Nat.zero_lt_of_lt hn)
  let x : ℝ := gridNode (gridStep L M) i
  have hf_cd : ContDiffOn ℝ (q + 1 : ℕ) (fun t ↦ u (x, t)) (Set.Icc 0 T) := by
    simpa only [partialX_zero] using ((isMixedContDiff_def _ _ _ _).mp hu).2.1 0 (Nat.zero_le p) x
  have hf_diff : DifferentiableOn ℝ (fun t ↦ u (x, t)) (Set.Icc 0 T) := by
    simpa only [iteratedDerivWithin_zero] using
      hf_cd.differentiableOn_iteratedDerivWithin (m := 0) (by norm_cast; omega)
        (uniqueDiffOn_Icc hT)
  have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) (C := c0Val L T u ρ)
    hf_diff (fun t ht ↦ by
      rw [Real.norm_eq_abs, ← iteratedDerivWithin_one, ← partialT_apply]
      exact abs_ut_le_c0Val (ρ := ρ) hL hu hper x ht)
    (convex_Icc 0 T) (timeNode_mem_Icc hT.le hn.le) (timeNode_mem_Icc hT.le hn)
  simp only [Real.norm_eq_abs] at hmvt
  rw [show timeNode (timeStep T N) (n + 1) - timeNode (timeStep T N) n = timeStep T N by
    simp only [timeNode_apply]; push_cast; ring, abs_of_pos hτ] at hmvt
  rwa [timeDiff_apply, exactGridU_apply, exactGridU_apply, abs_div, abs_of_pos hτ, div_le_iff₀ hτ]

/-- Global bound $|\Delta_x(\Pi^{n+1/2} U^{n+1/2})_i| \le c_0 (c_0 + c_{\max})$ for the central
first difference of the product of midpoint-averaged exact grid evaluations. -/
theorem abs_centralFirstDiff_mul_timeAvg_le {L T : ℝ} {M N : ℕ}
    (hL : 0 < L) (hT : 0 ≤ T) (hM : 0 < M) {p₁ q₁ p₂ q₂ : ℕ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff (p₁ + 1) q₁ T u) (hρ : IsMixedContDiff (p₂ + 1) q₂ T ρ)
    (hperu : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ u (x, t)) L)
    (hperρ : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ ρ (x, t)) L)
    {n : ℕ} (hn : n < N) (i : ℤ) :
    |centralFirstDiff (gridStep L M)
        (fun j ↦ timeAvg (exactGridRho (gridStep L M) (timeStep T N) ρ) n j *
          timeAvg (exactGridU (gridStep L M) (timeStep T N) u) n j) i| ≤
      c0Val L T u ρ * (c0Val L T u ρ + cMaxVal L T u) := by
  rw [centralFirstDiff_mul]
  have hc0 : 0 ≤ c0Val L T u ρ := c0Val_nonneg hL.le hT u ρ
  have hm1 := mul_le_mul (abs_timeAvg_exactGridRho_le (M := M) (u := u) hL hT hρ hperρ hn (i + 1))
    (abs_centralFirstDiff_timeAvg_exactGridU_le (ρ := ρ) hL hT hM hu hperu hn i) (abs_nonneg _) hc0
  have hm2 := mul_le_mul
    (abs_centralFirstDiff_timeAvg_exactGridRho_le (u := u) hL hT hM hρ hperρ hn i)
    (abs_timeAvg_exactGridU_le (M := M) hL hT hu hperu hn (i - 1)) (abs_nonneg _) hc0
  rw [← abs_mul] at hm1 hm2
  exact (abs_add_le _ _).trans ((add_le_add hm1 hm2).trans_eq (by ring))

/-! ### 3. Symmetric Taylor Remainder Bounds and Local Truncation Error -/

private lemma contDiff_iteratedDeriv_of_add {p k : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (p + k : ℕ) φ) : ContDiff ℝ p (iteratedDeriv k φ) := by
  induction k generalizing φ with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using hφ
  | succ k ih =>
    have hstep : ContDiff ℝ ((p + k : ℕ) + 1 : ℕ) φ := by
      simpa only [show (p + k) + 1 = p + (k + 1) by omega] using hφ
    rw [iteratedDeriv_succ']
    exact ih (contDiff_succ_iff_deriv.mp hstep).2.2

private lemma abs_centralFirstDiff_centralSecondDiff_grid_le {h C : ℝ} (hh : 0 < h) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 3 g) (hC : ∀ x, |iteratedDeriv 3 g x| ≤ C) (i : ℤ) :
    |centralFirstDiff h (centralSecondDiff h (fun j ↦ g (gridNode h j))) i| ≤ C := by
  let ψ : ℝ → ℝ := fun y ↦ (h ^ 2)⁻¹ * (g (y + h) - 2 * g y + g (y - h))
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_const.mul
    (((hg1.comp (by fun_prop)).sub (contDiff_const.mul hg1)).add (hg1.comp (by fun_prop)))
  have hg' : ContDiff ℝ 2 (deriv g) := by
    rw [← iteratedDeriv_one]; exact contDiff_iteratedDeriv_of_add hg
  have hd1 : Differentiable ℝ g := hg.differentiable (by decide)
  have hψ_der : ∀ y, |deriv ψ y| ≤ C := fun y ↦ by
    have hψ_has : HasDerivAt ψ
        ((h ^ 2)⁻¹ * (deriv g (y + h) - 2 * deriv g y + deriv g (y - h))) y := by
      have ha := (hd1 (y + h)).hasDerivAt.comp_add_const y h
      have hb : HasDerivAt (fun z ↦ g (z - h)) (deriv g (y - h)) y := by
        convert (hd1 (y - h)).hasDerivAt.comp_add_const y (-h) using 1
      convert ((ha.sub ((hd1 y).hasDerivAt.const_mul 2)).add hb).const_mul (h ^ 2)⁻¹ using 1
    rw [hψ_has.deriv]
    have hg'_shift : ContDiff ℝ 2 (fun z : ℝ ↦ deriv g (y + z)) := hg'.comp (by fun_prop)
    have hgrid := abs_centralSecondDiff_grid_le hh hg'_shift (C := C)
      (fun z ↦ by
        rw [congr_fun (iteratedDeriv_comp_const_add (n := 2) (f := deriv g) (s := y)) z,
          ← iteratedDeriv_one,
          show iteratedDeriv 2 (iteratedDeriv 1 g) (y + z) = iteratedDeriv 3 g (y + z) by
            simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]]
        exact hC (y + z)) 0
    rwa [show centralSecondDiff h (fun j ↦ deriv g (y + gridNode h j)) 0 =
        (h ^ 2)⁻¹ * (deriv g (y + h) - 2 * deriv g y + deriv g (y - h)) by
      simp only [centralSecondDiff_def, smul_eq_mul, gridNode_apply, zero_add, zero_sub,
        Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, neg_one_mul, add_zero,
        ← sub_eq_add_neg]] at hgrid
  rw [show centralSecondDiff h (fun j ↦ g (gridNode h j)) = fun j ↦ ψ (gridNode h j) by
    ext j; simp only [centralSecondDiff_def, smul_eq_mul, gridNode_apply, ψ]; push_cast
    rw [show ((j : ℝ) + 1) * h = (j : ℝ) * h + h by ring,
      show ((j : ℝ) - 1) * h = (j : ℝ) * h - h by ring]]
  exact abs_centralFirstDiff_grid_le hh hψ_cd hψ_der i

private lemma gridNode_shift (h : ℝ) (i d : ℤ) :
    gridNode h (i + d) = gridNode h i + (d : ℝ) * h := by
  simp only [gridNode_apply]; push_cast; ring

private lemma gridNode_sub_shift (h : ℝ) (i d : ℤ) :
    gridNode h (i - d) = gridNode h i - (d : ℝ) * h := by
  simp only [gridNode_apply]; push_cast; ring

private lemma abs_taylor_pm_le {g : ℝ → ℝ} {M x d : ℝ} (k : ℕ) (hd : 0 < d)
    (hg : ContDiff ℝ (k + 1 : ℕ) g) (hM : ∀ y, |iteratedDeriv (k + 1) g y| ≤ M) :
    |g (x + d) - taylorWithinEval g k Set.univ x (x + d)| ≤
      M * d ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ∧
    |g (x - d) - taylorWithinEval g k Set.univ x (x - d)| ≤
      M * d ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
  have hp := TauCeti.abs_sub_taylorWithinEval_le (n := k) (M := M) (x₀ := x) (x := x + d)
    (fun _ _ ↦ hg.contDiffAt) (fun t _ ↦ hM t)
  have hm := TauCeti.abs_sub_taylorWithinEval_le (n := k) (M := M) (x₀ := x) (x := x - d)
    (fun _ _ ↦ hg.contDiffAt) (fun t _ ↦ hM t)
  rw [show x + d - x = d by ring, abs_of_pos hd] at hp
  rw [show x - d - x = -d by ring, abs_neg, abs_of_pos hd] at hm
  exact ⟨hp, hm⟩

private lemma abs_centralFirstDiff_sub_deriv_le {g : ℝ → ℝ} {M₃ h : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 3 g) (hM : ∀ y, |iteratedDeriv 3 g y| ≤ M₃) (i : ℤ) :
    |centralFirstDiff h (fun j ↦ g (gridNode h j)) i - deriv g (gridNode h i)| ≤
      (1 / 6 : ℝ) * M₃ * h ^ 2 := by
  let x : ℝ := gridNode h i; let P := fun y ↦ taylorWithinEval g 2 Set.univ x y
  rcases abs_taylor_pm_le 2 hh hg hM (x := x) with ⟨hp, hm⟩
  rw [show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at hp hm
  have hP_sub : P (x + h) - P (x - h) = 2 * h * deriv g x := by
    dsimp only [P]; rw [TauCeti.taylorWithinEval_univ_two, TauCeti.taylorWithinEval_univ_two]; ring
  change |centralFirstDiff h (fun j ↦ g (gridNode h j)) i - deriv g x| ≤ _
  rw [show centralFirstDiff h (fun j ↦ g (gridNode h j)) i - deriv g x =
      (2 * h)⁻¹ * ((g (x + h) - P (x + h)) - (g (x - h) - P (x - h))) by
    simp only [centralFirstDiff_def, smul_eq_mul, gridNode_shift h i 1, gridNode_sub_shift h i 1,
      Int.cast_one, one_mul]
    change (2 * h)⁻¹ * (g (x + h) - g (x - h)) - deriv g x = _
    field_simp [hh.ne']; linear_combination hP_sub, abs_mul, abs_inv, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hp hm))
    (by positivity)).trans_eq (by field_simp [hh.ne']; ring)

private lemma abs_centralSecondDiff_sub_deriv2_le {g : ℝ → ℝ} {M₄ h : ℝ} (hh : 0 < h)
    (hg : ContDiff ℝ 4 g) (hM : ∀ y, |iteratedDeriv 4 g y| ≤ M₄) (i : ℤ) :
    |centralSecondDiff h (fun j ↦ g (gridNode h j)) i - iteratedDeriv 2 g (gridNode h i)| ≤
      (1 / 12 : ℝ) * M₄ * h ^ 2 := by
  let x : ℝ := gridNode h i; let P := fun y ↦ taylorWithinEval g 3 Set.univ x y
  rcases abs_taylor_pm_le 3 hh hg hM (x := x) with ⟨hp, hm⟩
  rw [show (Nat.factorial (3 + 1) : ℝ) = 24 by norm_num] at hp hm
  have hP_add : P (x + h) + P (x - h) - 2 * g x = h ^ 2 * iteratedDeriv 2 g x := by
    dsimp only [P]; simp only [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial]; norm_num; ring
  change |centralSecondDiff h (fun j ↦ g (gridNode h j)) i - iteratedDeriv 2 g x| ≤ _
  rw [show centralSecondDiff h (fun j ↦ g (gridNode h j)) i - iteratedDeriv 2 g x =
      (h ^ 2)⁻¹ * ((g (x + h) - P (x + h)) + (g (x - h) - P (x - h))) by
    simp only [centralSecondDiff_def, smul_eq_mul, gridNode_shift h i 1, gridNode_sub_shift h i 1,
      Int.cast_one, one_mul]
    change (h ^ 2)⁻¹ * (g (x + h) - 2 * g x + g (x - h)) - iteratedDeriv 2 g x = _
    field_simp [hh.ne']; linear_combination hP_add, abs_mul, abs_inv, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hp hm))
    (by positivity)).trans_eq (by field_simp [hh.ne']; ring)

private lemma abs_centralFirstDiff_centralSecondDiff_sub_deriv3_le {g : ℝ → ℝ} {M₅ h : ℝ}
    (hh : 0 < h) (hg : ContDiff ℝ 5 g) (hM : ∀ y, |iteratedDeriv 5 g y| ≤ M₅) (i : ℤ) :
    |centralFirstDiff h (centralSecondDiff h (fun j ↦ g (gridNode h j))) i -
        iteratedDeriv 3 g (gridNode h i)| ≤ (17 / 60 : ℝ) * M₅ * h ^ 2 := by
  let x : ℝ := gridNode h i; let P := fun y ↦ taylorWithinEval g 4 Set.univ x y
  rcases abs_taylor_pm_le 4 (by positivity : 0 < 2 * h) hg hM (x := x) with ⟨hp2, hm2⟩
  rcases abs_taylor_pm_le 4 hh hg hM (x := x) with ⟨hp1, hm1⟩
  rw [show (Nat.factorial (4 + 1) : ℝ) = 120 by norm_num] at hp2 hm2 hp1 hm1
  have hP_comb : (P (x + 2 * h) - P (x - 2 * h)) - 2 * (P (x + h) - P (x - h)) =
      2 * h ^ 3 * iteratedDeriv 3 g x := by
    dsimp only [P]; simp only [taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_univ, smul_eq_mul, Nat.factorial]; norm_num; ring
  let R := fun y ↦ g y - P y
  change |centralFirstDiff h (centralSecondDiff h (fun j ↦ g (gridNode h j))) i -
    iteratedDeriv 3 g x| ≤ _
  rw [show centralFirstDiff h (centralSecondDiff h (fun j ↦ g (gridNode h j))) i -
      iteratedDeriv 3 g x =
      (2 * h ^ 3)⁻¹ * ((R (x + 2 * h) - R (x - 2 * h)) - 2 * (R (x + h) - R (x - h))) by
    simp only [centralFirstDiff_def, centralSecondDiff_def, smul_eq_mul, add_sub_cancel_right,
      sub_add_cancel, R]
    rw [show i + 1 + 1 = i + 2 by omega, show i - 1 - 1 = i - 2 by omega,
      gridNode_shift h i 2, gridNode_sub_shift h i 2,
      gridNode_shift h i 1, gridNode_sub_shift h i 1]
    simp only [Int.cast_ofNat, Int.cast_one, one_mul]
    change (2 * h)⁻¹ * ((h ^ 2)⁻¹ * (g (x + 2 * h) - 2 * g (x + h) + g x) -
      (h ^ 2)⁻¹ * (g x - 2 * g (x - h) + g (x - 2 * h))) - iteratedDeriv 3 g x = _
    field_simp [hh.ne']; linear_combination hP_comb, abs_mul, abs_inv, abs_of_pos (by positivity)]
  have ht1 := abs_sub (R (x + 2 * h) - R (x - 2 * h)) (2 * (R (x + h) - R (x - h)))
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ht1
  have hsum : |(R (x + 2 * h) - R (x - 2 * h)) - 2 * (R (x + h) - R (x - h))| ≤
      (17 / 30 : ℝ) * M₅ * h ^ 5 := by
    have ht2 := abs_sub (R (x + 2 * h)) (R (x - 2 * h))
    have ht3 := abs_sub (R (x + h)) (R (x - h))
    dsimp only [R, P] at ht1 ht2 ht3 ⊢
    rw [show (2 * h) ^ 5 = 32 * h ^ 5 by ring] at hp2 hm2; linarith
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by field_simp [hh.ne']; ring)

private lemma abs_sub_taylor_on_Icc {f : ℝ → ℝ} {T m x M : ℝ} (n : ℕ)
    (hm : m ∈ Set.Ioo 0 T) (hx : x ∈ Set.Icc 0 T) (hmx : m ≠ x)
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f (Set.Icc 0 T))
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin (n + 1) f (Set.Icc 0 T) t| ≤ M) :
    |f x - taylorWithinEval f n (Set.Icc 0 T) m x| ≤
      M * |x - m| ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
  have hs := uniqueDiffOn_Icc (hm.1.trans hm.2)
  have hu := uniqueDiffOn_uIcc hmx
  have hfu := hf.mono ((convex_Icc 0 T).ordConnected.uIcc_subset ⟨hm.1.le, hm.2.le⟩ hx)
  obtain ⟨c, hc_mem, hc_eq⟩ := taylor_mean_remainder_lagrange (n := n) hmx
    (hfu.of_le (Nat.cast_le.mpr (Nat.le_succ n)))
    ((hfu.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_succ_self n)) hu).mono
      Set.Ioo_subset_Icc_self)
  have hm_at : ContDiffAt ℝ (n + 1 : ℕ) f m := hf.contDiffAt (Icc_mem_nhds hm.1 hm.2)
  have htaylor_eq : taylorWithinEval f n (Set.uIcc m x) m x =
      taylorWithinEval f n (Set.Icc 0 T) m x := by
    rw [taylor_within_apply, taylor_within_apply]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkat : ContDiffAt ℝ k f m := hm_at.of_le (Nat.cast_le.mpr (Finset.mem_range.mp hk).le)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hkat Set.left_mem_uIcc,
      iteratedDerivWithin_eq_iteratedDeriv hs hkat ⟨hm.1.le, hm.2.le⟩]
  have hc_Ioo : c ∈ Set.Ioo 0 T := by
    rw [Set.uIoo] at hc_mem; rcases lt_or_gt_of_ne hmx with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hc_mem
      exact ⟨hm.1.trans hc_mem.1, hc_mem.2.trans_le hx.2⟩
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hc_mem
      exact ⟨hx.1.trans_lt hc_mem.1, hc_mem.2.trans hm.2⟩
  have hc_at : ContDiffAt ℝ (n + 1 : ℕ) f c := hf.contDiffAt (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
  have hder_c : iteratedDerivWithin (n + 1) f (Set.uIcc m x) c =
      iteratedDerivWithin (n + 1) f (Set.Icc 0 T) c := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hc_at ⟨hc_mem.1.le, hc_mem.2.le⟩,
      iteratedDerivWithin_eq_iteratedDeriv hs hc_at ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩]
  rw [htaylor_eq, hder_c] at hc_eq; rw [hc_eq, abs_div, abs_mul, abs_pow, Nat.abs_cast]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hM c ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩) (by positivity)) (by positivity)

private lemma abs_sym_avg_sub_on_Icc {f : ℝ → ℝ} {T a b M₂ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hf : ContDiffOn ℝ 2 f (Set.Icc 0 T))
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 2 f (Set.Icc 0 T) t| ≤ M₂) :
    |(f a + f b) / 2 - f ((a + b) / 2)| ≤ (1 / 8 : ℝ) * M₂ * (b - a) ^ 2 := by
  let m : ℝ := (a + b) / 2; have hba : 0 < b - a := sub_pos.mpr hab
  have hm : m ∈ Set.Ioo 0 T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have ha_rem := abs_sub_taylor_on_Icc 1 hm ⟨ha, hab.le.trans hb⟩ (by dsimp [m]; linarith) hf hM
  have hb_rem := abs_sub_taylor_on_Icc 1 hm ⟨ha.trans hab.le, hb⟩ (by dsimp [m]; linarith) hf hM
  let P := fun y ↦ taylorWithinEval f 1 (Set.Icc 0 T) m y
  have hP_avg : P a + P b = 2 * f m := by
    dsimp only [P, m]; simp only [taylorWithinEval_succ, taylor_within_zero_eval,
      smul_eq_mul, Nat.factorial]; norm_num; ring
  change |(f a + f b) / 2 - f m| ≤ _
  rw [show (f a + f b) / 2 - f m = (1 / 2 : ℝ) * ((f a - P a) + (f b - P b)) by
      linear_combination (1 / 2 : ℝ) * hP_avg,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  rw [show a - m = -((b - a) / 2) by dsimp [m]; ring, abs_neg, abs_of_pos (half_pos hba),
    show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num] at ha_rem
  rw [show b - m = (b - a) / 2 by dsimp [m]; ring, abs_of_pos (half_pos hba),
    show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num] at hb_rem
  have htri := (abs_add_le (f a - P a) (f b - P b)).trans (add_le_add ha_rem hb_rem)
  dsimp only [P] at htri; linarith

private lemma abs_sym_diff_sub_deriv_on_Icc {f : ℝ → ℝ} {T a b M₃ : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T) (hf : ContDiffOn ℝ 3 f (Set.Icc 0 T))
    (hM : ∀ t ∈ Set.Icc 0 T, |iteratedDerivWithin 3 f (Set.Icc 0 T) t| ≤ M₃) :
    |(f b - f a) / (b - a) - iteratedDerivWithin 1 f (Set.Icc 0 T) ((a + b) / 2)| ≤
      (1 / 24 : ℝ) * M₃ * (b - a) ^ 2 := by
  let m : ℝ := (a + b) / 2; have hba : 0 < b - a := sub_pos.mpr hab
  have hm : m ∈ Set.Ioo 0 T := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have ha_rem := abs_sub_taylor_on_Icc 2 hm ⟨ha, hab.le.trans hb⟩ (by dsimp [m]; linarith) hf hM
  have hb_rem := abs_sub_taylor_on_Icc 2 hm ⟨ha.trans hab.le, hb⟩ (by dsimp [m]; linarith) hf hM
  let P := fun y ↦ taylorWithinEval f 2 (Set.Icc 0 T) m y
  have hP_sub : P b - P a = (b - a) * iteratedDerivWithin 1 f (Set.Icc 0 T) m := by
    dsimp only [P, m]; simp only [taylorWithinEval_succ, taylor_within_zero_eval,
      smul_eq_mul, Nat.factorial]; norm_num; ring
  change |(f b - f a) / (b - a) - iteratedDerivWithin 1 f (Set.Icc 0 T) m| ≤ _
  rw [show (f b - f a) / (b - a) - iteratedDerivWithin 1 f (Set.Icc 0 T) m =
      (b - a)⁻¹ * ((f b - P b) - (f a - P a)) by field_simp [hba.ne']; linear_combination hP_sub,
    abs_mul, abs_inv, abs_of_pos hba]
  rw [show a - m = -((b - a) / 2) by dsimp [m]; ring, abs_neg, abs_of_pos (half_pos hba),
    show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at ha_rem
  rw [show b - m = (b - a) / 2 by dsimp [m]; ring, abs_of_pos (half_pos hba),
    show (Nat.factorial (2 + 1) : ℝ) = 6 by norm_num] at hb_rem
  exact (mul_le_mul_of_nonneg_left ((abs_sub (f b - P b) (f a - P a)).trans
    (add_le_add hb_rem ha_rem)) (by positivity)).trans_eq (by field_simp [hba.ne']; ring)

private def derivSupSum (p q : ℕ) (L T : ℝ) (w : ℝ × ℝ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (p + 1), ∑ k ∈ Finset.range (q + 1),
    supOnBox L T (fun xt ↦ partialT k T (fun y ↦ partialX j w y.1 y.2) xt.1 xt.2)

private lemma derivSupSum_nonneg {L T : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (p q : ℕ) (w : ℝ × ℝ → ℝ) :
    0 ≤ derivSupSum p q L T w :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ supOnBox_nonneg hL hT _

private lemma abs_mixedPartial_le_derivSupSum {p q j k : ℕ} {L T : ℝ} (hL : 0 < L) (hT : 0 ≤ T)
    {w : ℝ × ℝ → ℝ} (hw : IsMixedContDiff p q T w) (hj : j ≤ p) (hk : k ≤ q)
    (hper : ∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x ↦ w (x, t)) L)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |partialT k T (fun y ↦ partialX j w y.1 y.2) x t| ≤ derivSupSum p q L T w := by
  refine (abs_mixedPartial_le_supOnBox hL hw hj hk hper x ht).trans ?_
  let F : ℕ → ℕ → ℝ := fun m n ↦
    supOnBox L T (fun xt ↦ partialT n T (fun y ↦ partialX m w y.1 y.2) xt.1 xt.2)
  exact (Finset.single_le_sum (f := F j) (fun _ _ ↦ supOnBox_nonneg hL.le hT _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans <| Finset.single_le_sum
    (f := fun m ↦ ∑ n ∈ Finset.range (q + 1), F m n)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ supOnBox_nonneg hL.le hT _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma abs_grid_mul_sub_le {A B a₀ b₀ K₁ K₂ E₁ E₂ : ℝ} (hK₁ : 0 ≤ K₁) (hE₁ : 0 ≤ E₁)
    (hB : |B| ≤ K₂) (ha₀ : |a₀| ≤ K₁) (hA_err : |A - a₀| ≤ E₁) (hB_err : |B - b₀| ≤ E₂) :
    |A * B - a₀ * b₀| ≤ E₁ * K₂ + K₁ * E₂ := by
  rw [show A * B - a₀ * b₀ = (A - a₀) * B + a₀ * (B - b₀) by ring]
  exact (abs_add_le _ _).trans (add_le_add
    (by rw [abs_mul]; exact mul_le_mul hA_err hB (abs_nonneg _) hE₁)
    (by rw [abs_mul]; exact mul_le_mul ha₀ hB_err (abs_nonneg _) hK₁))

private lemma abs_centralFirstDiff_mul_sub_grid_le {h K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (A A₀ B B₀ : ℤ → ℝ) {i : ℤ}
    (hA1 : |A (i + 1) - A₀ (i + 1)| ≤ E) (hdB : |centralFirstDiff h B i| ≤ K)
    (hdA : |centralFirstDiff h (A - A₀) i| ≤ E) (hB1 : |B (i - 1)| ≤ K)
    (hA0 : |A₀ (i + 1)| ≤ K) (hdB0 : |centralFirstDiff h (B - B₀) i| ≤ E)
    (hdA0 : |centralFirstDiff h A₀ i| ≤ K) (hB0 : |B (i - 1) - B₀ (i - 1)| ≤ E) :
    |centralFirstDiff h (fun j ↦ A j * B j) i - centralFirstDiff h (fun j ↦ A₀ j * B₀ j) i| ≤
      4 * K * E := by
  let t1 := (A (i + 1) - A₀ (i + 1)) * centralFirstDiff h B i
  let t2 := centralFirstDiff h (A - A₀) i * B (i - 1)
  let t3 := A₀ (i + 1) * centralFirstDiff h (B - B₀) i
  let t4 := centralFirstDiff h A₀ i * (B (i - 1) - B₀ (i - 1))
  rw [show centralFirstDiff h (fun j ↦ A j * B j) i -
      centralFirstDiff h (fun j ↦ A₀ j * B₀ j) i = t1 + t2 + t3 + t4 by
    simp only [centralFirstDiff_def, smul_eq_mul, Pi.sub_apply, t1, t2, t3, t4]; ring]
  linarith [abs_add_le (t1 + t2 + t3) t4, abs_add_le (t1 + t2) t3, abs_add_le t1 t2,
    show |t1| ≤ E * K by rw [abs_mul]; exact mul_le_mul hA1 hdB (abs_nonneg _) hE,
    show |t2| ≤ E * K by rw [abs_mul]; exact mul_le_mul hdA hB1 (abs_nonneg _) hE,
    show |t3| ≤ K * E by rw [abs_mul]; exact mul_le_mul hA0 hdB0 (abs_nonneg _) hK,
    show |t4| ≤ K * E by rw [abs_mul]; exact mul_le_mul hdA0 hB0 (abs_nonneg _) hK]

private lemma abs_centralFirstDiff_mul_sub_deriv_le {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g)
    (hfK : ∀ m ≤ 3, ∀ x, |iteratedDeriv m f x| ≤ K)
    (hgK : ∀ m ≤ 3, ∀ x, |iteratedDeriv m g x| ≤ K) (i : ℤ) :
    |centralFirstDiff h (fun j ↦ f (gridNode h j) * g (gridNode h j)) i -
        deriv (fun x ↦ f x * g x) (gridNode h i)| ≤ 2 * K ^ 2 * h ^ 2 := by
  have hfg : ContDiff ℝ 3 (fun x ↦ f x * g x) := hf.mul hg
  have h3bd : ∀ y, |iteratedDeriv 3 (fun x ↦ f x * g x) y| ≤ 8 * K ^ 2 := fun y ↦ by
    have hmul : (fun x ↦ f x * g x) = f * g := rfl
    rw [hmul, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt]
    have hterm : ∀ k ∈ Finset.range (3 + 1),
        |(Nat.choose 3 k : ℝ) * iteratedDeriv k f y * iteratedDeriv (3 - k) g y| ≤
          (Nat.choose 3 k : ℝ) * K ^ 2 := fun k hk ↦ by
      have hk3 : k ≤ 3 := by have := Finset.mem_range.mp hk; omega
      rw [mul_assoc, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfK k hk3 y) (hgK (3 - k) (by omega) y) (abs_nonneg _) hK)
        (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose]
    push_cast; linarith [sq_nonneg K]
  exact (abs_centralFirstDiff_sub_deriv_le hh hfg h3bd i).trans (by nlinarith [sq_nonneg h])

private lemma midpoint_error_iteratedDeriv_le {p q m : ℕ} {T a b K : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ T)
    {w : ℝ × ℝ → ℝ} (hw : IsMixedContDiff p q T w) (hm : m ≤ p) (hq : 2 ≤ q)
    (hwK : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      |partialT 2 T (fun y ↦ partialX m w y.1 y.2) x t| ≤ K) (x : ℝ) :
    |iteratedDeriv m (fun y ↦ (1 / 2 : ℝ) * (w (y, a) + w (y, b)) - w (y, (a + b) / 2)) x| ≤
      (1 / 8 : ℝ) * K * (b - a) ^ 2 := by
  let fa : ℝ → ℝ := fun y ↦ w (y, a)
  let fb : ℝ → ℝ := fun y ↦ w (y, b)
  let fm : ℝ → ℝ := fun y ↦ w (y, (a + b) / 2)
  have hwa : ContDiff ℝ m fa :=
    (((isMixedContDiff_def _ _ _ _).mp hw).1 a ⟨ha, hab.le.trans hb⟩).of_le (Nat.cast_le.mpr hm)
  have hwb : ContDiff ℝ m fb :=
    (((isMixedContDiff_def _ _ _ _).mp hw).1 b ⟨ha.trans hab.le, hb⟩).of_le (Nat.cast_le.mpr hm)
  have hwm : ContDiff ℝ m fm :=
    (((isMixedContDiff_def _ _ _ _).mp hw).1 ((a + b) / 2) ⟨by linarith, by linarith⟩).of_le
      (Nat.cast_le.mpr hm)
  have hsum : ContDiff ℝ m ((1 / 2 : ℝ) • (fa + fb)) := contDiff_const.smul (hwa.add hwb)
  have hfun : (fun y ↦ (1 / 2 : ℝ) * (w (y, a) + w (y, b)) - w (y, (a + b) / 2)) =
      (1 / 2 : ℝ) • (fa + fb) - fm := by
    ext y; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, fa, fb, fm]
  rw [hfun, iteratedDeriv_sub hsum.contDiffAt hwm.contDiffAt,
    iteratedDeriv_const_smul_field, iteratedDeriv_add hwa.contDiffAt hwb.contDiffAt, smul_eq_mul]
  have hcd_t : ContDiffOn ℝ 2 (fun t ↦ partialX m w x t) (Set.Icc 0 T) :=
    (((isMixedContDiff_def _ _ _ _).mp hw).2.1 m hm x).of_le (Nat.cast_le.mpr hq)
  have havg := abs_sym_avg_sub_on_Icc ha hab hb hcd_t
    (fun t ht ↦ by simpa only [partialT_apply] using hwK x t ht)
  simp only [partialX_apply] at havg
  rwa [show (1 / 2 : ℝ) * (iteratedDeriv m fa x + iteratedDeriv m fb x) =
    (iteratedDeriv m fa x + iteratedDeriv m fb x) / 2 by ring]

private lemma abs_timeDiff_grid_sub_le {p : ℕ} {T h K : ℝ} {N n : ℕ}
    (hT : 0 < T) (hK : 0 ≤ K) (hn : n < N) {w : ℝ × ℝ → ℝ} (hw : IsMixedContDiff p 3 T w)
    (hwK : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, |partialT 3 T w x t| ≤ K) (i : ℤ) :
    |timeDiff (timeStep T N) (fun m j ↦ w (gridNode h j, timeNode (timeStep T N) m)) n i -
        partialT 1 T w (gridNode h i)
          ((timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)| ≤
      K * timeStep T N ^ 2 := by
  let τ : ℝ := timeStep T N
  have hf_cd : ContDiffOn ℝ 3 (fun t ↦ w (gridNode h i, t)) (Set.Icc 0 T) := by
    simpa only [partialX_zero] using
      (((isMixedContDiff_def p 3 T w).mp hw).2.1 0 (Nat.zero_le p) (gridNode h i)).of_le
        (by norm_num)
  have h1 := abs_sym_diff_sub_deriv_on_Icc (timeNode_mem_Icc hT.le hn.le).1 (timeNode_lt_succ hT hn)
    (timeNode_mem_Icc hT.le hn).2 hf_cd
    (fun t ht ↦ by simpa only [partialT_apply] using hwK (gridNode h i) t ht)
  rw [timeDiff_apply, partialT_apply]; rw [timeNode_succ_sub] at h1
  exact h1.trans (by nlinarith [sq_nonneg τ])

private lemma abs_centralSecondDiff_timeDiff_sub_le {T h K : ℝ} {N n : ℕ}
    (hh : 0 < h) (hT : 0 < T) (hK : 0 ≤ K) (hn : n < N) {u : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 5 3 T u)
    (huK : ∀ j ≤ 5, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j u y.1 y.2) x t| ≤ K) (i : ℤ) :
    |centralSecondDiff h (timeDiff (timeStep T N) (exactGridU h (timeStep T N) u) n) i -
        partialX 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) (gridNode h i)
          ((timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)| ≤
      K * (timeStep T N ^ 2 + h ^ 2) := by
  have hu_def := (isMixedContDiff_def 5 3 T u).mp hu
  let τ : ℝ := timeStep T N
  let tm : ℝ := (timeNode τ n + timeNode τ (n + 1)) / 2
  have ha_mem := timeNode_mem_Icc hT.le hn.le
  have hb_mem := timeNode_mem_Icc hT.le hn
  have htm_mem : tm ∈ Set.Icc 0 T := midpoint_timeNode_mem_Icc hT.le hn
  let gs : ℝ → ℝ := fun x ↦ partialT 1 T u x tm
  let fb : ℝ → ℝ := fun y ↦ u (y, timeNode τ (n + 1))
  let fa : ℝ → ℝ := fun y ↦ u (y, timeNode τ n)
  let dw : ℝ → ℝ := fun x ↦ (fb x - fa x) / τ - gs x
  have hgs_cd : ContDiff ℝ 5 gs := hu_def.2.2.1 1 (by omega) tm htm_mem
  have hub2 : ContDiff ℝ 2 fb := (hu_def.1 _ hb_mem).of_le (by norm_num)
  have hua2 : ContDiff ℝ 2 fa := (hu_def.1 _ ha_mem).of_le (by norm_num)
  have hgs2 : ContDiff ℝ 2 gs := hgs_cd.of_le (by norm_num)
  have hq_cd : ContDiff ℝ 2 (fun z ↦ (fb - fa) z / τ) := (hub2.sub hua2).div_const τ
  have hdw_cd : ContDiff ℝ 2 dw := hq_cd.sub hgs2
  have hdw_bd : ∀ x, |iteratedDeriv 2 dw x| ≤ K * τ ^ 2 := fun x ↦ by
    have hfn : dw = (fun z ↦ (fb - fa) z / τ) - gs := rfl
    rw [hfn, iteratedDeriv_sub hq_cd.contDiffAt hgs2.contDiffAt,
      iteratedDeriv_div_const, iteratedDeriv_sub hub2.contDiffAt hua2.contDiffAt]
    have hcomm : iteratedDeriv 2 gs x = partialT 1 T (fun xt ↦ partialX 2 u xt.1 xt.2) x tm := by
      rw [← partialX_apply 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) x tm]
      exact hu_def.2.2.2.1 2 (by omega) 1 (by omega) x tm htm_mem
    rw [hcomm, partialT_apply]
    have hdiff := abs_sym_diff_sub_deriv_on_Icc ha_mem.1 (timeNode_lt_succ hT hn) hb_mem.2
      ((hu_def.2.1 2 (by omega) x).of_le (by norm_num))
      (fun t ht ↦ by simpa only [partialT_apply] using huK 2 (by omega) 3 (by omega) x ht)
    rw [timeNode_succ_sub] at hdiff
    simpa only [partialX_apply, fb, fa, tm] using hdiff.trans (by nlinarith [sq_nonneg τ])
  have hp1 : |centralSecondDiff h (timeDiff τ (exactGridU h τ u) n) i -
      centralSecondDiff h (fun j ↦ gs (gridNode h j)) i| ≤ K * τ ^ 2 := by
    rw [show centralSecondDiff h (timeDiff τ (exactGridU h τ u) n) i -
        centralSecondDiff h (fun j ↦ gs (gridNode h j)) i =
        centralSecondDiff h (fun j ↦ dw (gridNode h j)) i by
      simp only [centralSecondDiff_def, timeDiff_apply, exactGridU_apply, smul_eq_mul, dw, fb, fa]
      ring]
    exact abs_centralSecondDiff_grid_le hh hdw_cd hdw_bd i
  have hp2 : |centralSecondDiff h (fun j ↦ gs (gridNode h j)) i -
      partialX 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) (gridNode h i) tm| ≤ K * h ^ 2 := by
    have h4bd : ∀ y, |iteratedDeriv 4 gs y| ≤ K := fun y ↦ by
      rw [← partialX_apply 4 (fun xt ↦ partialT 1 T u xt.1 xt.2) y tm,
        hu_def.2.2.2.1 4 (by omega) 1 (by omega) y tm htm_mem]
      exact huK 4 (by omega) 1 (by omega) y htm_mem
    have hrem := abs_centralSecondDiff_sub_deriv2_le hh (hgs_cd.of_le (by norm_num)) h4bd i
    simpa only [partialX_apply, gs] using hrem.trans (by nlinarith [sq_nonneg h])
  exact (abs_sub_le _ (centralSecondDiff h (fun j ↦ gs (gridNode h j)) i) _).trans (by linarith)

private lemma abs_three_psiOp_sub_le {h τ K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    {V Um : ℤ → ℝ} {vs us : ℝ → ℝ} (hvs_cd : ContDiff ℝ 3 vs) (hus_cd : ContDiff ℝ 3 us)
    (hvs_bd : ∀ m ≤ 3, ∀ x, |iteratedDeriv m vs x| ≤ K)
    (hus_bd : ∀ m ≤ 3, ∀ x, |iteratedDeriv m us x| ≤ K)
    (hUm_abs : ∀ j, |Um j| ≤ K) (hdUm_abs : ∀ j, |centralFirstDiff h Um j| ≤ K)
    (heu_0 : ∀ j, |Um j - us (gridNode h j)| ≤ K * τ ^ 2)
    (hd_eu : ∀ j, |centralFirstDiff h (Um - fun k ↦ us (gridNode h k)) j| ≤ K * τ ^ 2)
    (hV_err : ∀ j, |V j - vs (gridNode h j)| ≤ K * (τ ^ 2 + h ^ 2)) {i : ℤ}
    (hdV_err : |centralFirstDiff h (V - fun k ↦ vs (gridNode h k)) i| ≤ K * (τ ^ 2 + h ^ 2)) :
    |3 * psiOp h V Um i -
        (vs (gridNode h i) * deriv us (gridNode h i) +
          deriv (fun x ↦ vs x * us x) (gridNode h i))| ≤ 8 * K ^ 2 * (τ ^ 2 + h ^ 2) := by
  let VsG : ℤ → ℝ := fun j ↦ vs (gridNode h j); let UsG : ℤ → ℝ := fun j ↦ us (gridNode h j)
  let xi : ℝ := gridNode h i; let E : ℝ := K * (τ ^ 2 + h ^ 2); have hE : 0 ≤ E := by positivity
  have hdVs_abs : ∀ j, |centralFirstDiff h VsG j| ≤ K := fun j ↦
    abs_centralFirstDiff_grid_le hh (hvs_cd.of_le (by norm_num))
      (fun x ↦ by simpa only [iteratedDeriv_one] using hvs_bd 1 (by omega) x) j
  have hdu_err : |centralFirstDiff h Um i - deriv us xi| ≤ E := by
    have h1 : |centralFirstDiff h Um i - centralFirstDiff h UsG i| ≤ K * τ ^ 2 := by
      rw [← centralFirstDiff_sub]; exact hd_eu i
    have h2 := abs_centralFirstDiff_sub_deriv_le hh hus_cd (hus_bd 3 le_rfl) i
    refine (abs_sub_le _ (centralFirstDiff h UsG i) _).trans ?_
    dsimp only [UsG, xi, E] at h2 ⊢; nlinarith [sq_nonneg h]
  have hp1 := abs_grid_mul_sub_le hK hE (hdUm_abs i)
    (by simpa only [iteratedDeriv_zero] using hvs_bd 0 (by omega) xi) (hV_err i) hdu_err
  have hp2_t := abs_centralFirstDiff_mul_sub_grid_le hK hE V VsG Um UsG
    (hV_err (i + 1)) (hdUm_abs i) hdV_err (hUm_abs (i - 1))
    (by simpa only [VsG, iteratedDeriv_zero] using hvs_bd 0 (by omega) (gridNode h (i + 1)))
    ((hd_eu i).trans (by dsimp only [E]; nlinarith [sq_nonneg h]))
    (hdVs_abs i) ((heu_0 (i - 1)).trans (by dsimp only [E]; nlinarith [sq_nonneg h]))
  have hp2 := (abs_sub_le (centralFirstDiff h (fun j ↦ V j * Um j) i)
    (centralFirstDiff h (fun j ↦ VsG j * UsG j) i) (deriv (fun x ↦ vs x * us x) xi)).trans
    (add_le_add hp2_t (abs_centralFirstDiff_mul_sub_deriv_le hh hK hvs_cd hus_cd hvs_bd hus_bd i))
  change |3 * psiOp h V Um i - (vs xi * deriv us xi + deriv (fun x ↦ vs x * us x) xi)| ≤ _
  rw [show 3 * psiOp h V Um i - (vs xi * deriv us xi + deriv (fun x ↦ vs x * us x) xi) =
      (V i * centralFirstDiff h Um i - vs xi * deriv us xi) +
      (centralFirstDiff h (fun j ↦ V j * Um j) i - deriv (fun x ↦ vs x * us x) xi) by
    rw [psiOp_apply]; ring]
  refine (abs_add_le _ _).trans ?_
  dsimp only [VsG, UsG, xi, E] at hp1 hp2 ⊢; nlinarith [sq_nonneg K, sq_nonneg τ, sq_nonneg h]

private lemma abs_three_psiOp_self_sub_le {h τ K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    {Um : ℤ → ℝ} {us : ℝ → ℝ} (hus_cd : ContDiff ℝ 3 us)
    (hus_bd : ∀ m ≤ 3, ∀ x, |iteratedDeriv m us x| ≤ K)
    (hUm_abs : ∀ j, |Um j| ≤ K) (hdUm_abs : ∀ j, |centralFirstDiff h Um j| ≤ K)
    (heu_0 : ∀ j, |Um j - us (gridNode h j)| ≤ K * τ ^ 2)
    (hd_eu : ∀ j, |centralFirstDiff h (Um - fun k ↦ us (gridNode h k)) j| ≤ K * τ ^ 2)
    (i : ℤ) :
    |3 * psiOp h Um Um i - 3 * us (gridNode h i) * deriv us (gridNode h i)| ≤
      8 * K ^ 2 * (τ ^ 2 + h ^ 2) := by
  let xi : ℝ := gridNode h i; have hd := (hus_cd.differentiable (by decide) xi).hasDerivAt
  change |3 * psiOp h Um Um i - 3 * us xi * deriv us xi| ≤ _
  rw [show 3 * us xi * deriv us xi = us xi * deriv us xi + deriv (fun x ↦ us x * us x) xi by
    change _ = _ + deriv (us * us) xi; rw [(hd.mul hd).deriv]; ring]
  exact abs_three_psiOp_sub_le hh hK hus_cd hus_cd hus_bd hus_bd hUm_abs hdUm_abs heu_0 hd_eu
    (fun j ↦ (heu_0 j).trans (by nlinarith [sq_nonneg h]))
    ((hd_eu i).trans (by nlinarith [sq_nonneg h]))

private lemma abs_three_psiOp_secondDiff_sub_le {h τ K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    {Um : ℤ → ℝ} {us : ℝ → ℝ} (hus_cd : ContDiff ℝ 5 us)
    (hus_bd : ∀ m ≤ 5, ∀ x, |iteratedDeriv m us x| ≤ K)
    (hUm_abs : ∀ j, |Um j| ≤ K) (hdUm_abs : ∀ j, |centralFirstDiff h Um j| ≤ K)
    (heu_0 : ∀ j, |Um j - us (gridNode h j)| ≤ K * τ ^ 2)
    (hd_eu : ∀ j, |centralFirstDiff h (Um - fun k ↦ us (gridNode h k)) j| ≤ K * τ ^ 2)
    (hd2_eu : ∀ j, |centralSecondDiff h Um j -
      centralSecondDiff h (fun k ↦ us (gridNode h k)) j| ≤ K * τ ^ 2) {i : ℤ}
    (hd3_eu : |centralFirstDiff h (centralSecondDiff h Um -
      centralSecondDiff h (fun k ↦ us (gridNode h k))) i| ≤ K * τ ^ 2) :
    |3 * psiOp h (centralSecondDiff h Um) Um i -
        (2 * deriv us (gridNode h i) * iteratedDeriv 2 us (gridNode h i) +
          us (gridNode h i) * iteratedDeriv 3 us (gridNode h i))| ≤
      8 * K ^ 2 * (τ ^ 2 + h ^ 2) := by
  let UsG : ℤ → ℝ := fun j ↦ us (gridNode h j); let us2 : ℝ → ℝ := iteratedDeriv 2 us
  let xi : ℝ := gridNode h i
  have hus2_cd : ContDiff ℝ 3 us2 := contDiff_iteratedDeriv_of_add hus_cd
  have hus2_bd : ∀ m ≤ 3, ∀ x, |iteratedDeriv m us2 x| ≤ K := fun m hm x ↦ by
    rw [show iteratedDeriv m us2 x = iteratedDeriv (m + 2) us x by
      dsimp only [us2]; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]]
    exact hus_bd (m + 2) (by omega) x
  have hid : 2 * deriv us xi * iteratedDeriv 2 us xi + us xi * iteratedDeriv 3 us xi =
      us2 xi * deriv us xi + deriv (fun x ↦ us2 x * us x) xi := by
    have hd_us := (hus_cd.differentiable (by decide) xi).hasDerivAt
    have hd_us2 : HasDerivAt us2 (iteratedDeriv 3 us xi) xi := by
      have hd := (hus2_cd.differentiable (by decide) xi).hasDerivAt
      rwa [← iteratedDeriv_succ] at hd
    change _ = _ + deriv (us2 * us) xi; rw [(hd_us2.mul hd_us).deriv]; dsimp only [us2]; ring
  have hV_err : ∀ j, |centralSecondDiff h Um j - us2 (gridNode h j)| ≤ K * (τ ^ 2 + h ^ 2) :=
    fun j ↦ by
      have hs := abs_centralSecondDiff_sub_deriv2_le hh (hus_cd.of_le (by norm_num))
        (hus_bd 4 (by omega)) j
      exact (abs_sub_le _ (centralSecondDiff h UsG j) _).trans
        (by have := hd2_eu j; dsimp only [UsG, us2] at hs ⊢; nlinarith [sq_nonneg h])
  have hdV_err : |centralFirstDiff h (centralSecondDiff h Um - fun k ↦ us2 (gridNode h k)) i| ≤
      K * (τ ^ 2 + h ^ 2) := by
    have hd3 : deriv us2 xi = iteratedDeriv 3 us xi := by
      dsimp only [us2]; rw [← iteratedDeriv_succ]
    rw [show centralFirstDiff h (centralSecondDiff h Um - fun k ↦ us2 (gridNode h k)) i =
        centralFirstDiff h (centralSecondDiff h Um - centralSecondDiff h UsG) i +
        ((centralFirstDiff h (centralSecondDiff h UsG) i - iteratedDeriv 3 us xi) -
          (centralFirstDiff h (fun k ↦ us2 (gridNode h k)) i - deriv us2 xi)) by
      rw [hd3, centralFirstDiff_sub, centralFirstDiff_sub]; ring]
    have hb1 := abs_centralFirstDiff_centralSecondDiff_sub_deriv3_le hh hus_cd (hus_bd 5 le_rfl) i
    have hb2 := abs_centralFirstDiff_sub_deriv_le hh hus2_cd (hus2_bd 3 le_rfl) i
    have hb12 := abs_sub (centralFirstDiff h (centralSecondDiff h UsG) i - iteratedDeriv 3 us xi)
      (centralFirstDiff h (fun k ↦ us2 (gridNode h k)) i - deriv us2 xi)
    refine (abs_add_le _ _).trans ?_
    dsimp only [UsG, xi] at hd3_eu hb1 hb2 hb12 ⊢; nlinarith [sq_nonneg h]
  change |3 * psiOp h (centralSecondDiff h Um) Um i -
    (2 * deriv us xi * iteratedDeriv 2 us xi + us xi * iteratedDeriv 3 us xi)| ≤ _
  rw [hid]
  exact abs_three_psiOp_sub_le hh hK hus2_cd (hus_cd.of_le (by norm_num)) hus2_bd
    (fun m hm x ↦ hus_bd m (by omega) x) hUm_abs hdUm_abs heu_0 hd_eu hV_err hdV_err

private lemma abs_linComb_eight_le {E₁ E₂ E₃ E₄ E₅ E₆ E₇ E₈ κ σ μ Ω K s : ℝ}
    (h1 : |E₁| ≤ K * s) (h2 : |E₂| ≤ K * s) (h3 : |E₃| ≤ K * s) (h4 : |E₄| ≤ 8 * K ^ 2 * s)
    (h5 : |E₅| ≤ 8 * K ^ 2 * s) (h6 : |E₆| ≤ K * s) (h7 : |E₇| ≤ 2 * K ^ 2 * s)
    (h8 : |E₈| ≤ 6 * K ^ 3 * s) :
    |E₁ - E₂ - κ * E₃ + E₄ - σ * E₅ + μ * E₆ + (1 - 2 * Ω * κ) * E₇ - 2 * Ω * E₈| ≤
      ((2 + |κ| + |μ|) * K + (8 + 8 * |σ| + 2 * |1 - 2 * Ω * κ|) * K ^ 2 +
        12 * |Ω| * K ^ 3) * s := by
  have hb3 : |κ * E₃| ≤ |κ| * (K * s) :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
  have hb5 : |σ * E₅| ≤ |σ| * (8 * K ^ 2 * s) :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))
  have hb6 : |μ * E₆| ≤ |μ| * (K * s) :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h6 (abs_nonneg _))
  have hb7 : |(1 - 2 * Ω * κ) * E₇| ≤ |1 - 2 * Ω * κ| * (2 * K ^ 2 * s) :=
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
  have hb8 : |2 * Ω * E₈| ≤ 2 * |Ω| * (6 * K ^ 3 * s) := by
    rw [mul_assoc, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h8 (abs_nonneg Ω)) (by norm_num)
  linarith [abs_sub (E₁ - E₂ - κ * E₃ + E₄ - σ * E₅ + μ * E₆ + (1 - 2 * Ω * κ) * E₇) (2 * Ω * E₈),
    abs_add_le (E₁ - E₂ - κ * E₃ + E₄ - σ * E₅ + μ * E₆) ((1 - 2 * Ω * κ) * E₇),
    abs_add_le (E₁ - E₂ - κ * E₃ + E₄ - σ * E₅) (μ * E₆),
    abs_sub (E₁ - E₂ - κ * E₃ + E₄) (σ * E₅),
    abs_add_le (E₁ - E₂ - κ * E₃) E₄, abs_sub (E₁ - E₂) (κ * E₃), abs_sub E₁ E₂]

private lemma midpoint_err_contDiff_bound {p : ℕ} {T K : ℝ} {N n : ℕ}
    (hT : 0 < T) (hK : 0 ≤ K) (hn : n < N) {w : ℝ × ℝ → ℝ} (hw : IsMixedContDiff p 3 T w)
    (hwK : ∀ j ≤ p, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j w y.1 y.2) x t| ≤ K) :
    ContDiff ℝ p (fun x ↦ (1 / 2 : ℝ) *
      (w (x, timeNode (timeStep T N) n) + w (x, timeNode (timeStep T N) (n + 1))) -
      w (x, (timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)) ∧
    ∀ m ≤ p, ∀ x, |iteratedDeriv m (fun y ↦ (1 / 2 : ℝ) *
      (w (y, timeNode (timeStep T N) n) + w (y, timeNode (timeStep T N) (n + 1))) -
      w (y, (timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)) x| ≤
      K * timeStep T N ^ 2 := by
  let τ := timeStep T N
  have ha_mem := timeNode_mem_Icc hT.le hn.le
  have hb_mem := timeNode_mem_Icc hT.le hn
  have hw_def := (isMixedContDiff_def p 3 T w).mp hw
  refine ⟨(contDiff_const.mul ((hw_def.1 _ ha_mem).add (hw_def.1 _ hb_mem))).sub
    (hw_def.1 _ (midpoint_timeNode_mem_Icc hT.le hn)), fun m hm x ↦ ?_⟩
  have h1 := midpoint_error_iteratedDeriv_le ha_mem.1 (timeNode_lt_succ hT hn) hb_mem.2 hw hm
    (by omega) (fun z s hs ↦ hwK m hm 2 (by omega) z hs) x
  rw [timeNode_succ_sub] at h1; exact h1.trans (by nlinarith [sq_nonneg τ])

private lemma midpoint_slice_bounds {p : ℕ} {T h K : ℝ} {N n : ℕ}
    (hh : 0 < h) (hT : 0 < T) (hK : 0 ≤ K) (hn : n < N) (hp : 3 ≤ p)
    {w : ℝ × ℝ → ℝ} (hw : IsMixedContDiff p 3 T w)
    (hwK : ∀ j ≤ p, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j w y.1 y.2) x t| ≤ K)
    {W : ℕ → ℤ → ℝ} (hW : W = fun m j ↦ w (gridNode h j, timeNode (timeStep T N) m))
    {tm : ℝ} (htm : tm = (timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)
    (i : ℤ) :
    (∀ j, |timeAvg W n j| ≤ K) ∧
    (∀ j, |centralFirstDiff h (timeAvg W n) j| ≤ K) ∧
    (∀ j, |timeAvg W n j - w (gridNode h j, tm)| ≤ K * timeStep T N ^ 2) ∧
    (∀ j, |centralFirstDiff h (timeAvg W n - fun k ↦ w (gridNode h k, tm)) j| ≤
      K * timeStep T N ^ 2) ∧
    |centralFirstDiff h (timeAvg W n) i - partialX 1 w (gridNode h i) tm| ≤
      K * (timeStep T N ^ 2 + h ^ 2) := by
  subst hW; subst htm
  let τ := timeStep T N
  let tm := (timeNode τ n + timeNode τ (n + 1)) / 2
  have ha_mem := timeNode_mem_Icc hT.le hn.le
  have hb_mem := timeNode_mem_Icc hT.le hn
  have htm_mem := midpoint_timeNode_mem_Icc hT.le hn
  have hws_cd : ContDiff ℝ 3 (fun x ↦ w (x, tm)) :=
    (((isMixedContDiff_def p 3 T w).mp hw).1 tm htm_mem).of_le (Nat.cast_le.mpr hp)
  rcases midpoint_err_contDiff_bound hT hK hn hw hwK with ⟨hew_cd, hew_bd⟩
  have hWm_abs : ∀ j, |timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n j| ≤ K := fun j ↦ by
    rw [timeAvg_apply, mul_add]
    exact abs_half_add_le
      (by simpa only [partialT_zero, partialX_zero] using hwK 0 (by omega) 0 (by omega) _ ha_mem)
      (by simpa only [partialT_zero, partialX_zero] using hwK 0 (by omega) 0 (by omega) _ hb_mem)
  have hdWm_abs : ∀ j, |centralFirstDiff h
      (timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n) j| ≤ K := fun j ↦
    abs_centralFirstDiff_timeAvg_grid_le hh hT.le hn (hw.mono (by omega : 0 + 1 ≤ p) le_rfl)
      (fun x {_} ht ↦ by simpa only [partialT_zero] using hwK 1 (by omega) 0 (by omega) x ht) j
  have hew_0 : ∀ j, |timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n j -
      w (gridNode h j, tm)| ≤ K * τ ^ 2 := fun j ↦ by
    simpa only [timeAvg_apply, iteratedDeriv_zero] using hew_bd 0 (by omega) (gridNode h j)
  have hd_ew : ∀ j, |centralFirstDiff h
      (timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n -
        fun k ↦ w (gridNode h k, tm)) j| ≤ K * τ ^ 2 := fun j ↦ by
    rw [show (timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n -
        fun k ↦ w (gridNode h k, tm)) = fun k ↦ (1 / 2 : ℝ) *
        (w (gridNode h k, timeNode τ n) + w (gridNode h k, timeNode τ (n + 1))) -
        w (gridNode h k, tm) by ext k; simp only [Pi.sub_apply, timeAvg_apply]]
    exact abs_centralFirstDiff_grid_le hh (hew_cd.of_le (by norm_cast; omega))
      (fun x ↦ by simpa only [iteratedDeriv_one] using hew_bd 1 (by omega) x) j
  have hdw_err : |centralFirstDiff h (timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n) i -
      partialX 1 w (gridNode h i) tm| ≤ K * (τ ^ 2 + h ^ 2) := by
    have h1 : |centralFirstDiff h (timeAvg (fun m k ↦ w (gridNode h k, timeNode τ m)) n) i -
        centralFirstDiff h (fun k ↦ w (gridNode h k, tm)) i| ≤ K * τ ^ 2 := by
      rw [← centralFirstDiff_sub]; exact hd_ew i
    have hr := abs_centralFirstDiff_sub_deriv_le hh hws_cd
      (fun y ↦ by
        simpa only [partialT_zero, partialX_apply] using hwK 3 hp 0 (by omega) y htm_mem) i
    have h2 : |centralFirstDiff h (fun k ↦ w (gridNode h k, tm)) i -
        partialX 1 w (gridNode h i) tm| ≤ K * h ^ 2 := by
      rw [partialX_apply, iteratedDeriv_one]; exact hr.trans (by nlinarith [sq_nonneg h])
    exact (abs_sub_le _ _ _).trans (by linarith)
  exact ⟨hWm_abs, hdWm_abs, hew_0, hd_ew, hdw_err⟩

private lemma midpoint_slice_third_bounds {T h K : ℝ} {N n : ℕ}
    (hh : 0 < h) (hT : 0 < T) (hK : 0 ≤ K) (hn : n < N) {u : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 5 3 T u)
    (huK : ∀ j ≤ 5, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j u y.1 y.2) x t| ≤ K)
    {U : ℕ → ℤ → ℝ} (hU : U = fun m j ↦ u (gridNode h j, timeNode (timeStep T N) m))
    {tm : ℝ} (htm : tm = (timeNode (timeStep T N) n + timeNode (timeStep T N) (n + 1)) / 2)
    (i : ℤ) :
    (∀ j, |centralSecondDiff h (timeAvg U n) j -
      centralSecondDiff h (fun k ↦ u (gridNode h k, tm)) j| ≤ K * timeStep T N ^ 2) ∧
    |centralFirstDiff h (centralSecondDiff h (timeAvg U n) -
      centralSecondDiff h (fun k ↦ u (gridNode h k, tm))) i| ≤ K * timeStep T N ^ 2 ∧
    |centralFirstDiff h (centralSecondDiff h (timeAvg U n)) i -
      partialX 3 u (gridNode h i) tm| ≤ K * (timeStep T N ^ 2 + h ^ 2) := by
  subst hU; subst htm
  let τ := timeStep T N
  let tm := (timeNode τ n + timeNode τ (n + 1)) / 2
  have htm_mem := midpoint_timeNode_mem_Icc hT.le hn
  have hus_cd := ((isMixedContDiff_def 5 3 T u).mp hu).1 tm htm_mem
  rcases midpoint_err_contDiff_bound hT hK hn hu huK with ⟨heu_cd, heu_bd⟩
  have havg_eq : timeAvg (fun m k ↦ u (gridNode h k, timeNode τ m)) n -
      (fun k ↦ u (gridNode h k, tm)) = fun k ↦ (1 / 2 : ℝ) *
      (u (gridNode h k, timeNode τ n) + u (gridNode h k, timeNode τ (n + 1))) -
      u (gridNode h k, tm) := by ext k; simp only [Pi.sub_apply, timeAvg_apply]
  have hd2_eu : ∀ j, |centralSecondDiff h
      (timeAvg (fun m k ↦ u (gridNode h k, timeNode τ m)) n) j -
      centralSecondDiff h (fun k ↦ u (gridNode h k, tm)) j| ≤ K * τ ^ 2 := fun j ↦ by
    rw [← centralSecondDiff_sub, havg_eq]
    exact abs_centralSecondDiff_grid_le hh (heu_cd.of_le (by norm_num)) (heu_bd 2 (by omega)) j
  have hd3_eu : |centralFirstDiff h
      (centralSecondDiff h (timeAvg (fun m k ↦ u (gridNode h k, timeNode τ m)) n) -
        centralSecondDiff h (fun k ↦ u (gridNode h k, tm))) i| ≤ K * τ ^ 2 := by
    rw [centralSecondDiff_sub_fn, havg_eq]
    exact abs_centralFirstDiff_centralSecondDiff_grid_le hh (heu_cd.of_le (by norm_num))
      (heu_bd 3 (by omega)) i
  have hd3u_err : |centralFirstDiff h
      (centralSecondDiff h (timeAvg (fun m k ↦ u (gridNode h k, timeNode τ m)) n)) i -
      partialX 3 u (gridNode h i) tm| ≤ K * (τ ^ 2 + h ^ 2) := by
    have h1 : |centralFirstDiff h
        (centralSecondDiff h (timeAvg (fun m k ↦ u (gridNode h k, timeNode τ m)) n)) i -
        centralFirstDiff h (centralSecondDiff h (fun k ↦ u (gridNode h k, tm))) i| ≤
        K * τ ^ 2 := by rw [← centralFirstDiff_sub]; exact hd3_eu
    have hr := abs_centralFirstDiff_centralSecondDiff_sub_deriv3_le hh hus_cd
      (fun y ↦ by
        simpa only [partialT_zero, partialX_apply] using huK 5 le_rfl 0 (by omega) y htm_mem) i
    have h2 : |centralFirstDiff h (centralSecondDiff h (fun k ↦ u (gridNode h k, tm))) i -
        partialX 3 u (gridNode h i) tm| ≤ K * h ^ 2 := by
      rw [partialX_apply]; exact hr.trans (by nlinarith [sq_nonneg h])
    exact (abs_sub_le _ _ _).trans (by linarith)
  exact ⟨hd2_eu, hd3_eu, hd3u_err⟩

/-- **Second-order local truncation error bound** (`arXiv:2304.07563v1`, Section 3.1, equations
(3.1)--(3.4)): for any classical $L$-periodic solution $(u, \rho)$ of the R2CH initial-boundary
value problem with $u \in C^{5, 3}(\mathbb{R} \times [0, T])$ and
$\rho \in C^{3, 3}(\mathbb{R} \times [0, T])$, there exists a nonnegative constant $c_1$ independent
of the mesh parameters $(M, N)$ such that $|Q_i^{n+1/2}| \le c_1(\tau^2 + h^2)$ and
$|R_i^{n+1/2}| \le c_1(\tau^2 + h^2)$ for all $M, N > 0$, $n < N$, and $i \in \mathbb{I}_M$. -/
theorem exists_truncation_error_bound
    {L T κ σ μ Ω : ℝ} (hL : 0 < L) (hT : 0 < T)
    {u0 ρ0 : ℝ → ℝ} {u ρ : ℝ × ℝ → ℝ}
    (hu : IsMixedContDiff 5 3 T u) (hρ : IsMixedContDiff 3 3 T ρ)
    (hsol : IsExactR2CHSolution L T κ σ μ Ω u0 ρ0 u ρ) :
    ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      HasTruncationBound M N (gridStep L M) (timeStep T N) κ σ μ Ω c1
        (exactGridU (gridStep L M) (timeStep T N) u)
        (exactGridRho (gridStep L M) (timeStep T N) ρ) := by
  rcases (isExactR2CHSolution_def L T κ σ μ Ω u0 ρ0 u ρ).mp hsol with ⟨heq1, heq2, -, hper⟩
  let K : ℝ := derivSupSum 5 3 L T u + derivSupSum 3 3 L T ρ
  have hK : 0 ≤ K := add_nonneg (derivSupSum_nonneg hL.le hT.le 5 3 u)
    (derivSupSum_nonneg hL.le hT.le 3 3 ρ)
  have huK : ∀ j ≤ 5, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j u y.1 y.2) x t| ≤ K := fun j hj k hk x {_} ht ↦
    (abs_mixedPartial_le_derivSupSum hL hT.le hu hj hk (fun s hs ↦ (hper s hs).1) x ht).trans
      (le_add_of_nonneg_right (derivSupSum_nonneg hL.le hT.le 3 3 ρ))
  have hρK : ∀ j ≤ 3, ∀ k ≤ 3, ∀ x : ℝ, ∀ {t : ℝ}, t ∈ Set.Icc 0 T →
      |partialT k T (fun y ↦ partialX j ρ y.1 y.2) x t| ≤ K := fun j hj k hk x {_} ht ↦
    (abs_mixedPartial_le_derivSupSum hL hT.le hρ hj hk (fun s hs ↦ (hper s hs).2) x ht).trans
      (le_add_of_nonneg_left (derivSupSum_nonneg hL.le hT.le 5 3 u))
  let c1 : ℝ := (2 + |κ| + |μ|) * K + (8 + 8 * |σ| + 2 * |1 - 2 * Ω * κ|) * K ^ 2 +
    12 * |Ω| * K ^ 3
  refine ⟨c1, by positivity, fun M N hM _ ↦ ?_⟩
  rw [hasTruncationBound_def]; intro n hn i _
  let h : ℝ := gridStep L M
  let τ : ℝ := timeStep T N
  let U := exactGridU h τ u
  let PiG := exactGridRho h τ ρ
  let tm : ℝ := (timeNode τ n + timeNode τ (n + 1)) / 2
  let xi : ℝ := gridNode h i
  have hh : 0 < h := gridStep_pos hL hM
  have htm_mem := midpoint_timeNode_mem_Icc hT.le hn
  have hus_cd := ((isMixedContDiff_def 5 3 T u).mp hu).1 _ htm_mem
  have hρs_cd := ((isMixedContDiff_def 3 3 T ρ).mp hρ).1 _ htm_mem
  have hus_bd : ∀ m ≤ 5, ∀ x, |iteratedDeriv m (fun y ↦ u (y, tm)) x| ≤ K := fun m hm x ↦ by
    simpa only [partialT_zero, partialX_apply] using huK m hm 0 (by omega) x htm_mem
  have hρs_bd : ∀ m ≤ 3, ∀ x, |iteratedDeriv m (fun y ↦ ρ (y, tm)) x| ≤ K := fun m hm x ↦ by
    simpa only [partialT_zero, partialX_apply] using hρK m hm 0 (by omega) x htm_mem
  rcases midpoint_slice_bounds hh hT hK hn (by omega) hu huK (exactGridU_def h τ u) rfl i with
    ⟨hUm_abs, hdUm_abs, heu_0, hd_eu, hdu_err⟩
  rcases midpoint_slice_bounds hh hT hK hn le_rfl hρ hρK (exactGridRho_def h τ ρ) rfl i with
    ⟨hPim_abs, hdPim_abs, heρ_0, hd_eρ, hdρ_err⟩
  rcases midpoint_slice_third_bounds hh hT hK hn hu huK (exactGridU_def h τ u) rfl i with
    ⟨hd2_eu, hd3_eu, hd3u_err⟩
  have hdt_U : |timeDiff τ U n i - partialT 1 T u xi tm| ≤ K * τ ^ 2 := by
    dsimp only [U]; rw [exactGridU_def]; exact abs_timeDiff_grid_sub_le hT hK hn hu
      (fun x t ht ↦ by simpa only [partialX_zero] using huK 0 (by omega) 3 (by omega) x ht) i
  have hdt_Rho : |timeDiff τ PiG n i - partialT 1 T ρ xi tm| ≤ K * τ ^ 2 := by
    dsimp only [PiG]; rw [exactGridRho_def]; exact abs_timeDiff_grid_sub_le hT hK hn hρ
      (fun x t ht ↦ by simpa only [partialX_zero] using hρK 0 (by omega) 3 (by omega) x ht) i
  have hdRhos_abs : ∀ j, |centralFirstDiff h (fun k ↦ ρ (gridNode h k, tm)) j| ≤ K := fun j ↦
    abs_centralFirstDiff_grid_le (C := K) hh (hρs_cd.of_le (by norm_num))
      (fun x ↦ by simpa only [iteratedDeriv_one] using hρs_bd 1 (by omega) x) j
  have hprod_RhoU : |centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i -
      partialX 1 (fun xt ↦ ρ xt * u xt) xi tm| ≤ 4 * K ^ 2 * τ ^ 2 + 2 * K ^ 2 * h ^ 2 := by
    have hs1 := abs_centralFirstDiff_mul_sub_grid_le hK (by positivity) (timeAvg PiG n)
      (fun k ↦ ρ (gridNode h k, tm)) (timeAvg U n) (fun k ↦ u (gridNode h k, tm))
      (heρ_0 (i + 1)) (hdUm_abs i) (hd_eρ i) (hUm_abs (i - 1))
      (by simpa only [iteratedDeriv_zero] using hρs_bd 0 (by omega) _)
      (hd_eu i) (hdRhos_abs i) (heu_0 (i - 1))
    have hs2 : |centralFirstDiff h (fun j ↦ ρ (gridNode h j, tm) * u (gridNode h j, tm)) i -
        partialX 1 (fun xt ↦ ρ xt * u xt) xi tm| ≤ 2 * K ^ 2 * h ^ 2 := by
      simpa only [partialX_apply, iteratedDeriv_one, xi] using
        abs_centralFirstDiff_mul_sub_deriv_le hh hK hρs_cd (hus_cd.of_le (by norm_num))
          hρs_bd (fun m hm x ↦ hus_bd m (by omega) x) i
    exact (abs_sub_le _ _ _).trans (add_le_add (hs1.trans_eq (by ring)) hs2)
  have hR_bound : |truncResidualR h τ U PiG n i| ≤ c1 * (τ ^ 2 + h ^ 2) := by
    rw [show truncResidualR h τ U PiG n i = (timeDiff τ PiG n i - partialT 1 T ρ xi tm) +
        (centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i -
          partialX 1 (fun xt ↦ ρ xt * u xt) xi tm) by
      rw [truncResidualR_apply]; linear_combination heq2 xi tm htm_mem]
    refine ((abs_add_le _ _).trans (add_le_add hdt_Rho hprod_RhoU)).trans ?_
    dsimp only [c1]; nlinarith [sq_nonneg τ, sq_nonneg h, sq_nonneg K,
      mul_nonneg (abs_nonneg κ) hK, mul_nonneg (abs_nonneg μ) hK,
      mul_nonneg (abs_nonneg σ) (sq_nonneg K),
      mul_nonneg (abs_nonneg (1 - 2 * Ω * κ)) (sq_nonneg K),
      mul_nonneg (abs_nonneg Ω) (pow_nonneg hK 3)]
  have hd_prod_abs : |centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i| ≤
      2 * K ^ 2 := by
    rw [centralFirstDiff_mul]
    have hm1 := mul_le_mul (hPim_abs (i + 1)) (hdUm_abs i) (abs_nonneg _) hK
    have hm2 := mul_le_mul (hdPim_abs i) (hUm_abs (i - 1)) (abs_nonneg _) hK
    rw [← abs_mul] at hm1 hm2; exact (abs_add_le _ _).trans (by nlinarith)
  have hrho_drho : |timeAvg PiG n i * centralFirstDiff h (timeAvg PiG n) i -
      ρ (xi, tm) * partialX 1 ρ xi tm| ≤ 2 * K ^ 2 * (τ ^ 2 + h ^ 2) :=
    (abs_grid_mul_sub_le hK (by positivity) (hdPim_abs i)
      (by simpa only [iteratedDeriv_zero] using hρs_bd 0 (by omega) xi)
      (heρ_0 i) hdρ_err).trans (by nlinarith [sq_nonneg K, sq_nonneg h])
  have hrho_dprod : |timeAvg PiG n i *
      centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i -
      ρ (xi, tm) * partialX 1 (fun xt ↦ ρ xt * u xt) xi tm| ≤ 6 * K ^ 3 * (τ ^ 2 + h ^ 2) :=
    (abs_grid_mul_sub_le hK (by positivity) hd_prod_abs
      (by simpa only [iteratedDeriv_zero] using hρs_bd 0 (by omega) xi)
      (heρ_0 i) hprod_RhoU).trans (by nlinarith [pow_nonneg hK 3, sq_nonneg h])
  have hpsi1 : |3 * psiOp h (timeAvg U n) (timeAvg U n) i -
      3 * u (xi, tm) * partialX 1 u xi tm| ≤ 8 * K ^ 2 * (τ ^ 2 + h ^ 2) := by
    simpa only [partialX_apply, iteratedDeriv_one, xi] using
      abs_three_psiOp_self_sub_le hh hK (hus_cd.of_le (by norm_num))
        (fun m hm x ↦ hus_bd m (by omega) x) hUm_abs hdUm_abs heu_0 hd_eu i
  have hpsi2 : |3 * psiOp h (centralSecondDiff h (timeAvg U n)) (timeAvg U n) i -
      (2 * partialX 1 u xi tm * partialX 2 u xi tm + u (xi, tm) * partialX 3 u xi tm)| ≤
      8 * K ^ 2 * (τ ^ 2 + h ^ 2) := by
    simpa only [partialX_apply, iteratedDeriv_one, xi] using
      abs_three_psiOp_secondDiff_sub_le hh hK hus_cd hus_bd hUm_abs hdUm_abs
        heu_0 hd_eu hd2_eu hd3_eu
  have hQ_bound : |truncResidualQ h τ κ σ μ Ω U PiG n i| ≤ c1 * (τ ^ 2 + h ^ 2) := by
    rw [show truncResidualQ h τ κ σ μ Ω U PiG n i =
        (timeDiff τ U n i - partialT 1 T u xi tm) -
        (centralSecondDiff h (timeDiff τ U n) i -
          partialX 2 (fun xt ↦ partialT 1 T u xt.1 xt.2) xi tm) -
        κ * (centralFirstDiff h (timeAvg U n) i - partialX 1 u xi tm) +
        (3 * psiOp h (timeAvg U n) (timeAvg U n) i - 3 * u (xi, tm) * partialX 1 u xi tm) -
        σ * (3 * psiOp h (centralSecondDiff h (timeAvg U n)) (timeAvg U n) i -
          (2 * partialX 1 u xi tm * partialX 2 u xi tm + u (xi, tm) * partialX 3 u xi tm)) +
        μ * (centralFirstDiff h (centralSecondDiff h (timeAvg U n)) i - partialX 3 u xi tm) +
        (1 - 2 * Ω * κ) * (timeAvg PiG n i * centralFirstDiff h (timeAvg PiG n) i -
          ρ (xi, tm) * partialX 1 ρ xi tm) -
        2 * Ω * (timeAvg PiG n i *
          centralFirstDiff h (fun j ↦ timeAvg PiG n j * timeAvg U n j) i -
          ρ (xi, tm) * partialX 1 (fun xt ↦ ρ xt * u xt) xi tm) by
      rw [truncResidualQ_apply, spatialMomOp_apply]; linear_combination heq1 xi tm htm_mem]
    exact abs_linComb_eight_le (hdt_U.trans (by nlinarith [sq_nonneg h]))
      (abs_centralSecondDiff_timeDiff_sub_le hh hT hK hn hu huK i)
      hdu_err hpsi1 hpsi2 hd3u_err hrho_drho hrho_dprod
  exact ⟨hQ_bound, hR_bound⟩

/-! ### 4. Traveling-Wave Smoothness and Exact PDE Solutions -/

private lemma partialX_travelingWave (j : ℕ) (c : ℝ) (φ : ℝ → ℝ) (x t : ℝ) :
    partialX j (fun xt : ℝ × ℝ ↦ φ (xt.1 - c * xt.2)) x t = iteratedDeriv j φ (x - c * t) := by
  rw [partialX_apply]
  exact congr_fun (iteratedDeriv_comp_sub_const (n := j) (f := φ) (s := c * t)) x

private lemma partialT_travelingWave {k : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ k φ) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    partialT k T (fun xt : ℝ × ℝ ↦ φ (xt.1 - c * xt.2)) x t =
      (-c) ^ k * iteratedDeriv k φ (x - c * t) := by
  have hf : ContDiff ℝ k (fun s : ℝ ↦ φ (x - c * s)) := hφ.comp (by fun_prop)
  have hshift : ContDiff ℝ k (fun z : ℝ ↦ φ (x + z)) := hφ.comp (by fun_prop)
  rw [partialT_apply]; dsimp only
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hT) hf.contDiffAt ht,
    show (fun s : ℝ ↦ φ (x - c * s)) = (fun s : ℝ ↦ (fun z ↦ φ (x + z)) ((-c) * s)) by
      ext s; congr 1; ring,
    congr_fun (iteratedDeriv_comp_const_mul hshift (-c)) t,
    congr_fun (iteratedDeriv_comp_const_add (n := k) (f := φ) (s := x)) ((-c) * t)]
  congr 2; ring

/-- Any profile $\varphi \in C^{p + q}(\mathbb{R})$ defines a smooth traveling wave
$(x, t) \mapsto \varphi(x - c t)$ in $C^{p, q}(\mathbb{R} \times [0, T])$ for $T > 0$. -/
theorem isMixedContDiff_travelingWave {p q : ℕ} {T : ℝ} (hT : 0 < T) (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (p + q) φ) :
    IsMixedContDiff p q T (fun xt ↦ φ (xt.1 - c * xt.2)) := by
  rw [isMixedContDiff_def]
  refine ⟨fun _ _ ↦ (hφ.of_le (by norm_cast; omega)).comp (by fun_prop), ?_, ?_, ?_, ?_⟩
  · intro j hj x
    have hjφ : ContDiff ℝ q (iteratedDeriv j φ) :=
      contDiff_iteratedDeriv_of_add (hφ.of_le (by norm_cast; omega))
    have hcomp : ContDiff ℝ q (fun t : ℝ ↦ iteratedDeriv j φ (x - c * t)) :=
      hjφ.comp (by fun_prop)
    simpa only [partialX_travelingWave] using hcomp.contDiffOn
  · intro k hk t ht
    have hpkφ : ContDiff ℝ p (iteratedDeriv k φ) :=
      contDiff_iteratedDeriv_of_add (hφ.of_le (by norm_cast; omega))
    rw [show (fun x : ℝ ↦ partialT k T (fun xt : ℝ × ℝ ↦ φ (xt.1 - c * xt.2)) x t) =
        fun x : ℝ ↦ (-c) ^ k * iteratedDeriv k φ (x - c * t) by
      ext x; exact partialT_travelingWave hT c (hφ.of_le (by norm_cast; omega)) x ht]
    exact contDiff_const.mul (hpkφ.comp (by fun_prop))
  · intro j hj k hk x t ht
    have hkjφ : ContDiff ℝ k (iteratedDeriv j φ) :=
      contDiff_iteratedDeriv_of_add (hφ.of_le (by norm_cast; omega))
    rw [partialX_apply, show (fun y : ℝ ↦
        partialT k T (fun xt : ℝ × ℝ ↦ φ (xt.1 - c * xt.2)) y t) =
        fun y : ℝ ↦ (-c) ^ k * (fun z ↦ iteratedDeriv k φ (z - c * t)) y by
      ext y; exact partialT_travelingWave hT c (hφ.of_le (by norm_cast; omega)) y ht,
      iteratedDeriv_const_mul_field,
      congr_fun (iteratedDeriv_comp_sub_const (n := j) (f := iteratedDeriv k φ) (s := c * t)) x,
      show partialT k T
          (fun xt : ℝ × ℝ ↦ partialX j (fun y : ℝ × ℝ ↦ φ (y.1 - c * y.2)) xt.1 xt.2) x t =
          (-c) ^ k * iteratedDeriv k (iteratedDeriv j φ) (x - c * t) by
        simpa only [partialX_travelingWave] using partialT_travelingWave hT c hkjφ x ht]
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, Nat.add_comm]
  · intro j hj k hk
    have hkjφ : ContDiff ℝ k (iteratedDeriv j φ) :=
      contDiff_iteratedDeriv_of_add (hφ.of_le (by norm_cast; omega))
    have hc_id : Continuous (iteratedDeriv (k + j) φ) :=
      (hφ.of_le (m := (k + j : ℕ)) (by norm_cast; omega)).continuous_iteratedDeriv (k + j) le_rfl
    have hcont : Continuous (fun xt : ℝ × ℝ ↦
        (-c) ^ k * iteratedDeriv k (iteratedDeriv j φ) (xt.1 - c * xt.2)) := by
      rw [show iteratedDeriv k (iteratedDeriv j φ) = iteratedDeriv (k + j) φ by
        ext z; simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]]
      exact continuous_const.mul (hc_id.comp (by fun_prop))
    exact hcont.continuousOn.congr fun ⟨x, t⟩ ⟨_, ht⟩ ↦ by
      simpa only [partialX_travelingWave] using partialT_travelingWave hT c hkjφ x ht

/-- Constant space-time functions belong to $C^{p, q}(\mathbb{R} \times [0, T])$ for $T > 0$. -/
theorem isMixedContDiff_const (p q : ℕ) {T : ℝ} (hT : 0 < T) (a : ℝ) :
    IsMixedContDiff p q T (fun _ ↦ a) :=
  isMixedContDiff_travelingWave hT 0 contDiff_const

private lemma partialT_const (T a x t : ℝ) : partialT 1 T (fun _ : ℝ × ℝ ↦ a) x t = 0 := by
  simp [partialT_apply, iteratedDerivWithin_const]

private lemma partialX_const {k : ℕ} (hk : k ≠ 0) (a x t : ℝ) :
    partialX k (fun _ : ℝ × ℝ ↦ a) x t = 0 := by
  simp [partialX_apply, iteratedDeriv_const, hk]

/-- Any pair of constant states $(U_0, R_0)$ is an exact $L$-periodic solution of the R2CH
initial-boundary value problem. -/
theorem isExactR2CHSolution_const {L T κ σ μ Ω : ℝ} (U0 R0 : ℝ) :
    IsExactR2CHSolution L T κ σ μ Ω (fun _ ↦ U0) (fun _ ↦ R0) (fun _ ↦ U0) (fun _ ↦ R0) := by
  rw [isExactR2CHSolution_def]
  refine ⟨fun x t _ ↦ ?_, fun x t _ ↦ ?_, fun _ ↦ ⟨rfl, rfl⟩,
    fun _ _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · rw [show (fun xt : ℝ × ℝ ↦ partialT 1 T (fun _ : ℝ × ℝ ↦ U0) xt.1 xt.2) = fun _ ↦ 0 by
      ext xt; exact partialT_const T U0 xt.1 xt.2, partialT_const, partialX_const (by decide),
      partialX_const (by decide), partialX_const (by decide), partialX_const (by decide),
      partialX_const (by decide), partialX_const (by decide)]; ring
  · rw [partialT_const, partialX_const (by decide)]; ring

/-- For $\Omega \ne 0$ and any $L$-periodic profile $\varphi \in C^1(\mathbb{R})$, the constant
critical shear velocity $u \equiv \frac{1}{2\Omega} - \kappa$ paired with the advected surface
elevation $\rho(x, t) = \varphi\big(x - (\frac{1}{2\Omega} - \kappa) t\big)$ is an exact classical
solution of the R2CH system on $\mathbb{R} \times [0, T]$. -/
theorem isExactR2CHSolution_travelingWave_rho {L T κ σ μ Ω : ℝ} (hT : 0 < T) (hΩ : Ω ≠ 0)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hper : Function.Periodic φ L) :
    IsExactR2CHSolution L T κ σ μ Ω (fun _ ↦ 1 / (2 * Ω) - κ) φ
      (fun _ ↦ 1 / (2 * Ω) - κ) (fun xt ↦ φ (xt.1 - (1 / (2 * Ω) - κ) * xt.2)) := by
  let c : ℝ := 1 / (2 * Ω) - κ; set ρ : ℝ × ℝ → ℝ := fun xt ↦ φ (xt.1 - c * xt.2)
  rw [isExactR2CHSolution_def]
  have hpx_mul : ∀ x t, partialX 1 (fun xt : ℝ × ℝ ↦ ρ xt * c) x t = c * partialX 1 ρ x t :=
    fun x t ↦ by rw [partialX_apply, partialX_apply, iteratedDeriv_mul_const_field]; ring
  refine ⟨fun x t _ ↦ ?_, fun x t ht ↦ ?_, fun x ↦ ⟨rfl, by simp [ρ]⟩,
    fun t _ ↦ ⟨fun _ ↦ rfl, fun x ↦ ?_⟩⟩
  · rw [show (fun xt : ℝ × ℝ ↦ partialT 1 T (fun _ : ℝ × ℝ ↦ c) xt.1 xt.2) = fun _ ↦ 0 by
      ext xt; exact partialT_const T c xt.1 xt.2, partialT_const, partialX_const (by decide),
      partialX_const (by decide), partialX_const (by decide), partialX_const (by decide), hpx_mul]
    dsimp only [c]; field_simp [hΩ]; ring
  · rw [show partialT 1 T ρ x t = -c * iteratedDeriv 1 φ (x - c * t) by
        simpa only [pow_one] using partialT_travelingWave hT c hφ x ht,
      hpx_mul, partialX_travelingWave]; ring
  · dsimp only [ρ]; rw [show x + L - c * t = (x - c * t) + L by ring]; exact hper (x - c * t)

end

end Papers.arxiv_2304_07563
