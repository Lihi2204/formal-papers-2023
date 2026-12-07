module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwangjun Ahn, Ali Jadbabaie, Suvrit Sra,
   "How to escape sharp minima with random perturbations", arXiv:2305.15659 (v3),
   https://arxiv.org/abs/2305.15659v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2305_15659.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import PaperLib.Dynamics.Flow.CompleteLyapunov.SmoothApprox
import TauCeti.Analysis.Calculus.Gradient

/-!
# Globally Smooth Empirical Risk Objective for the Theorem 2 Warm-Up Exit Counterexample

This module constructs the globally `C^∞` empirical risk objective
`samF = (1 / 2) * (samFi 0 + samFi 1)` with `samFi i x = samEll (samP i x) (samY i)` on
`EuclideanSpace ℝ (Fin 2)` and proves that `samF` has `{0}` as its unique local and global
minimum (`IsLocalMin samF x ↔ x = 0`), along with global radial/cone directional derivative
identities used by `WarmupSAMBounds.lean` and `WarmupSAMExitCounterexample.lean`.

## Source correspondence

- Empirical risk setting (`Setting 1`) and global `β`-Lipschitz gradient assumption in
  `Theorem 2` (`main_ICML.tex:642--644`, `arXiv:2305.15659v3`).
-/

open Filter Metric Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

noncomputable section

public section

namespace Papers.arxiv_2305_15659

section WarmupSAMModelDefs

/-- Euclidean plane `ℝ²` used in the `Theorem 2` warm-up exit counterexample. -/
abbrev SAME2 := EuclideanSpace ℝ (Fin 2)

private lemma norm_sq_E2 (x : SAME2) : ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp

private lemma hasFDerivAt_coord (i : Fin 2) (x : SAME2) :
    HasFDerivAt (fun y : SAME2 ↦ y.ofLp i) (EuclideanSpace.proj (𝕜 := ℝ) i) x :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiff_coord (i : Fin 2) : ContDiff ℝ ∞ (fun x : SAME2 ↦ x.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma contDiff_r2 : ContDiff ℝ ∞ (fun x : SAME2 ↦ x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) :=
  ((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)

private lemma one_add_r2_pos (x : SAME2) : 0 < 1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := by positivity

/-- Radial transition cutoff vanishing for `‖x‖² ≤ 1/4` and equal to `1` for `‖x‖² ≥ 3/5`. -/
def samPsiR (x : SAME2) : ℝ :=
  Real.smoothTransition ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4 : ℝ) / (35 / 100))

/-- Normalized first coordinate `x₀ / ‖x‖`. -/
def samCos (x : SAME2) : ℝ :=
  x.ofLp 0 / ‖x‖

/-- Angular cutoff along `x₀ / ‖x‖` vanishing for `cos ≤ 0.35` and `1` for `cos ≥ 0.50`. -/
def samAngRaw (x : SAME2) : ℝ :=
  Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100))

/-- Product radial-angular transition `samPsiR * samAngRaw`. -/
def samPsiIn (x : SAME2) : ℝ :=
  samPsiR x * samAngRaw x

/-- Angular cutoff for the anisotropic `x₁²` bump (`0` if `cos ≤ 0.53`, `1` if `cos ≥ 0.68`). -/
def samBumpRaw (x : SAME2) : ℝ :=
  Real.smoothTransition ((samCos x - 53 / 100 : ℝ) / (15 / 100))

/-- Combined bump weight `samPsiR * samBumpRaw`. -/
def samBump (x : SAME2) : ℝ :=
  samPsiR x * samBumpRaw x

/-- Inner forward-cone amplitude `(r² + 10 b(x) x₁²) exp(-r²)`. -/
def samUIn (x : SAME2) : ℝ :=
  (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2) *
    Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))

/-- Slowly decaying positive radial tail `(1/20) (1 + (1 + r²)^(-1/2))`. -/
def samTl (x : SAME2) : ℝ :=
  (1 / 20 : ℝ) * (1 + 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)))

/-- Outer radial blending cutoff vanishing for `‖x‖² ≤ 1` and equal to `1` for `‖x‖² ≥ 1.80`. -/
def samPsiOut (x : SAME2) : ℝ :=
  Real.smoothTransition ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 : ℝ) / (80 / 100))

/-- Radial/forward-cone scalar factor `(1 - samPsiOut) samUIn + samPsiOut samTl`. -/
def samV (x : SAME2) : ℝ :=
  (1 - samPsiOut x) * samUIn x + samPsiOut x * samTl x

/-- Smoothly saturated linear model prediction on the complement of the forward cone. -/
def samQ (i : Fin 2) (x : SAME2) : ℝ :=
  (1 / 100 : ℝ) * (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) /
    Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))

/-- Blended empirical risk model prediction `pᵢ`. -/
def samP (i : Fin 2) (x : SAME2) : ℝ :=
  (1 - samPsiIn x) * samQ i x + samPsiIn x * samV x

/-- Zero target labels `yᵢ = 0`. -/
def samY (_ : Fin 2) : ℝ := 0

/-- Half-squared loss `(1 / 2) * (z - y₀)²`. -/
def samEll (z y0 : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z - y0) ^ 2

/-- Sample loss `fᵢ(x) = samEll (samP i x) (samY i)`. -/
def samFi (i : Fin 2) (x : SAME2) : ℝ :=
  samEll (samP i x) (samY i)

/-- Empirical risk `f(x) = (1 / 2) ∑ i, samFi i x`. -/
def samF (x : SAME2) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 2, samFi i x

lemma samCos_def (x : SAME2) : samCos x = x.ofLp 0 / ‖x‖ := by
  unfold samCos; rfl

lemma samPsiR_def (x : SAME2) :
    samPsiR x =
      Real.smoothTransition ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4 : ℝ) / (35 / 100)) := by
  unfold samPsiR; rfl

lemma samAngRaw_def (x : SAME2) :
    samAngRaw x = Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100)) := by
  unfold samAngRaw; rfl

lemma samPsiIn_def (x : SAME2) : samPsiIn x = samPsiR x * samAngRaw x := by
  unfold samPsiIn; rfl

lemma samBumpRaw_def (x : SAME2) :
    samBumpRaw x = Real.smoothTransition ((samCos x - 53 / 100 : ℝ) / (15 / 100)) := by
  unfold samBumpRaw; rfl

lemma samBump_def (x : SAME2) : samBump x = samPsiR x * samBumpRaw x := by
  unfold samBump; rfl

lemma samUIn_def (x : SAME2) :
    samUIn x =
      (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2) *
        Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
  unfold samUIn; rfl

lemma samTl_def (x : SAME2) :
    samTl x = (1 / 20 : ℝ) * (1 + 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) := by
  unfold samTl; rfl

lemma samPsiOut_def (x : SAME2) :
    samPsiOut x =
      Real.smoothTransition ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 : ℝ) / (80 / 100)) := by
  unfold samPsiOut; rfl

lemma samV_def (x : SAME2) :
    samV x = (1 - samPsiOut x) * samUIn x + samPsiOut x * samTl x := by
  unfold samV; rfl

lemma samQ_def (i : Fin 2) (x : SAME2) :
    samQ i x =
      (1 / 100 : ℝ) * (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) /
        Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
  unfold samQ; rfl

lemma samP_def (i : Fin 2) (x : SAME2) :
    samP i x = (1 - samPsiIn x) * samQ i x + samPsiIn x * samV x := by
  unfold samP; rfl

lemma samY_def (i : Fin 2) : samY i = 0 := by
  unfold samY; rfl

lemma samEll_def (z y0 : ℝ) : samEll z y0 = (1 / 2 : ℝ) * (z - y0) ^ 2 := by
  unfold samEll; rfl

lemma samFi_eq_ell (i : Fin 2) (x : SAME2) : samFi i x = samEll (samP i x) (samY i) := by
  unfold samFi; rfl

lemma samF_eq_avg_fi (x : SAME2) : samF x = (1 / 2 : ℝ) * ∑ i : Fin 2, samFi i x := by
  unfold samF; rfl

lemma samFi_def (i : Fin 2) (x : SAME2) : samFi i x = (1 / 2 : ℝ) * samP i x ^ 2 := by
  simp [samFi, samEll, samY]

lemma samF_def (x : SAME2) : samF x = (1 / 4 : ℝ) * (samP 0 x ^ 2 + samP 1 x ^ 2) := by
  simp only [samF, samFi, samEll, samY, sub_zero, Fin.sum_univ_two]; ring

lemma samF_eq_avg (x : SAME2) : samF x = (1 / 4 : ℝ) * (samP 0 x ^ 2 + samP 1 x ^ 2) :=
  samF_def x

lemma samFi_eq_sq (i : Fin 2) (x : SAME2) : samFi i x = (1 / 2 : ℝ) * samP i x ^ 2 :=
  samFi_def i x

lemma samF_zero : samF (0 : SAME2) = 0 := by
  have hr0 : samPsiR (0 : SAME2) = 0 := by
    unfold samPsiR; exact Real.smoothTransition.zero_of_nonpos (by simp; norm_num)
  simp [samF_def, samP, samPsiIn, hr0, samQ]

lemma samF_nonneg (x : SAME2) : 0 ≤ samF x := by
  rw [samF_def]; positivity

lemma samPsiR_bounds (x : SAME2) : 0 ≤ samPsiR x ∧ samPsiR x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma samAngRaw_bounds (x : SAME2) : 0 ≤ samAngRaw x ∧ samAngRaw x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma samPsiIn_bounds (x : SAME2) : 0 ≤ samPsiIn x ∧ samPsiIn x ≤ 1 := by
  have h1 := samPsiR_bounds x; have h2 := samAngRaw_bounds x
  exact ⟨mul_nonneg h1.1 h2.1, by unfold samPsiIn; nlinarith⟩

lemma samBump_bounds (x : SAME2) : 0 ≤ samBump x ∧ samBump x ≤ 1 := by
  have h1 := samPsiR_bounds x
  have h2 : 0 ≤ samBumpRaw x ∧ samBumpRaw x ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  exact ⟨mul_nonneg h1.1 h2.1, by unfold samBump; nlinarith⟩

lemma samPsiOut_bounds (x : SAME2) : 0 ≤ samPsiOut x ∧ samPsiOut x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma samPsiR_zero_of_le {x : SAME2} (hx : ‖x‖ ^ 2 ≤ 1 / 4) : samPsiR x = 0 := by
  dsimp [samPsiR]; rw [← norm_sq_E2 x]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma samPsiR_one_of_ge {x : SAME2} (hx : 60 / 100 ≤ ‖x‖ ^ 2) : samPsiR x = 1 := by
  dsimp [samPsiR]; rw [← norm_sq_E2 x]; exact Real.smoothTransition.one_of_one_le (by linarith)

lemma samPsiOut_zero_of_le {x : SAME2} (hx : ‖x‖ ^ 2 ≤ 1) : samPsiOut x = 0 := by
  dsimp [samPsiOut]; rw [← norm_sq_E2 x]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma samPsiOut_one_of_ge {x : SAME2} (hx : 180 / 100 ≤ ‖x‖ ^ 2) : samPsiOut x = 1 := by
  dsimp [samPsiOut]; rw [← norm_sq_E2 x]; exact Real.smoothTransition.one_of_one_le (by linarith)

lemma samAngRaw_zero_of_le {x : SAME2} (hx : samCos x ≤ 35 / 100) : samAngRaw x = 0 := by
  dsimp [samAngRaw]; exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma samAngRaw_one_of_ge {x : SAME2} (hx : 50 / 100 ≤ samCos x) : samAngRaw x = 1 := by
  dsimp [samAngRaw]; exact Real.smoothTransition.one_of_one_le (by linarith)

lemma samBump_one_of_ge {x : SAME2} (hr : 60 / 100 ≤ ‖x‖ ^ 2) (hc : 68 / 100 ≤ samCos x) :
    samBump x = 1 := by
  dsimp [samBump, samBumpRaw]; rw [samPsiR_one_of_ge hr, one_mul]
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma samBump_zero_of_le {x : SAME2} (hc : samCos x ≤ 53 / 100) : samBump x = 0 := by
  dsimp [samBump, samBumpRaw]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma samPsiIn_one_of_ge {x : SAME2} (hr : 60 / 100 ≤ ‖x‖ ^ 2) (hc : 50 / 100 ≤ samCos x) :
    samPsiIn x = 1 := by
  dsimp [samPsiIn]; rw [samPsiR_one_of_ge hr, samAngRaw_one_of_ge hc, one_mul]

lemma exp_one_le_three : Real.exp (1 : ℝ) ≤ 3 := by
  have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  rw [hf3, hf4, hf5] at h
  have ha : |(1 : ℝ)| = 1 := by norm_num
  rw [ha] at h; linarith [(abs_le.mp h).2]

private lemma smoothTransition_lt_one_of_lt {t : ℝ} (ht : t < 1) :
    Real.smoothTransition t < 1 := by
  by_contra h
  have heq : Real.smoothTransition t = 1 :=
    le_antisymm (Real.smoothTransition.le_one t) (not_lt.mp h)
  by_cases h0 : t ≤ 0
  · rw [Real.smoothTransition.zero_of_nonpos h0] at heq; norm_num at heq
  · push Not at h0
    rcases exists_hasDerivAt_eq_slope Real.smoothTransition (deriv Real.smoothTransition) ht
        (Real.smoothTransition.contDiff (n := 1)).continuous.continuousOn
        (fun c _ ↦ ((Real.smoothTransition.contDiff (n := 1)).differentiable
          one_ne_zero c).hasDerivAt)
        with ⟨c, hc, hslope⟩
    rw [heq, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_div] at hslope
    have hpos : 0 < deriv Real.smoothTransition c :=
      ODE.smoothTransition_deriv_pos_iff.mpr ⟨lt_trans h0 hc.1, hc.2⟩
    linarith

/-! ### Global `C^∞` Regularity -/

lemma contDiff_samPsiR : ContDiff ℝ ∞ samPsiR :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_r2.sub contDiff_const).div_const _)

private lemma tsupport_samPsiR_subset :
    tsupport samPsiR ⊆ {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} := by
  intro x hx; by_contra hnot
  have hlt : ‖x‖ ^ 2 < 1 / 4 := by change ¬ (1 / 8 : ℝ) < ‖x‖ ^ 2 at hnot; linarith
  have hopen : IsOpen {y : SAME2 | ‖y‖ ^ 2 < 1 / 4} :=
    isOpen_lt (continuous_norm.pow 2) continuous_const
  exact (notMem_tsupport_iff_eventuallyEq.mpr
    (Filter.eventually_of_mem (hopen.mem_nhds hlt)
      fun _ hy ↦ samPsiR_zero_of_le (le_of_lt hy))) hx

lemma contDiffOn_samCos :
    ContDiffOn ℝ ∞ samCos {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} := by
  have hr_pos : ∀ x ∈ {y : SAME2 | (1 / 8 : ℝ) < ‖y‖ ^ 2},
      0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := fun x hx ↦ by
    rw [← norm_sq_E2]; exact lt_trans (by norm_num) hx
  have hnorm_cd : ContDiffOn ℝ ∞ (fun x : SAME2 ↦ Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))
      {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} := fun x hx ↦
    (contDiff_r2.contDiffAt.sqrt (hr_pos x hx).ne').contDiffWithinAt
  have hcos_eq : EqOn samCos
      (fun x : SAME2 ↦ x.ofLp 0 / Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))
      {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} := fun x _ ↦ by
    dsimp [samCos]; rw [← norm_sq_E2, Real.sqrt_sq (norm_nonneg _)]
  exact (((contDiff_coord 0).contDiffOn.div hnorm_cd
    fun x hx ↦ (Real.sqrt_pos.mpr (hr_pos x hx)).ne').congr hcos_eq)

lemma contDiff_samPsiIn : ContDiff ℝ ∞ samPsiIn := by
  have hopen : IsOpen {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hang_cd : ContDiffOn ℝ ∞ samAngRaw {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn
      ((contDiffOn_samCos.sub contDiffOn_const).div_const _)
  unfold samPsiIn
  simpa [smul_eq_mul] using
    ODE.contDiff_smul_of_tsupport_subset hopen contDiff_samPsiR tsupport_samPsiR_subset hang_cd

lemma contDiff_samBump : ContDiff ℝ ∞ samBump := by
  have hopen : IsOpen {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hbump_cd : ContDiffOn ℝ ∞ samBumpRaw {x : SAME2 | (1 / 8 : ℝ) < ‖x‖ ^ 2} :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp_contDiffOn
      ((contDiffOn_samCos.sub contDiffOn_const).div_const _)
  unfold samBump
  simpa [smul_eq_mul] using
    ODE.contDiff_smul_of_tsupport_subset hopen contDiff_samPsiR tsupport_samPsiR_subset hbump_cd

lemma contDiff_samUIn : ContDiff ℝ ∞ samUIn := by
  unfold samUIn
  have h1 : ContDiff ℝ ∞ (fun x : SAME2 ↦
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2) :=
    contDiff_r2.add ((contDiff_const.mul contDiff_samBump).mul ((contDiff_coord 1).pow 2))
  exact h1.mul contDiff_r2.neg.exp

lemma contDiff_samTl : ContDiff ℝ ∞ samTl := by
  have hsq : ContDiff ℝ ∞ (fun x : SAME2 ↦ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (contDiff_const.add contDiff_r2).contDiffAt.sqrt (one_add_r2_pos x).ne'
  unfold samTl
  exact contDiff_const.mul (contDiff_const.add (contDiff_const.div hsq
    fun x ↦ (Real.sqrt_pos.mpr (one_add_r2_pos x)).ne'))

lemma contDiff_samPsiOut : ContDiff ℝ ∞ samPsiOut :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_r2.sub contDiff_const).div_const _)

lemma contDiff_samV : ContDiff ℝ ∞ samV := by
  unfold samV
  exact ((contDiff_const.sub contDiff_samPsiOut).mul contDiff_samUIn).add
    (contDiff_samPsiOut.mul contDiff_samTl)

lemma contDiff_samQ (i : Fin 2) : ContDiff ℝ ∞ (samQ i) := by
  have hsq : ContDiff ℝ ∞ (fun x : SAME2 ↦ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (contDiff_const.add contDiff_r2).contDiffAt.sqrt (one_add_r2_pos x).ne'
  unfold samQ
  exact (contDiff_const.mul ((contDiff_coord 0).add (contDiff_const.mul (contDiff_coord 1)))).div
    hsq fun x ↦ (Real.sqrt_pos.mpr (one_add_r2_pos x)).ne'

lemma contDiff_samP (i : Fin 2) : ContDiff ℝ ∞ (samP i) := by
  unfold samP
  exact ((contDiff_const.sub contDiff_samPsiIn).mul (contDiff_samQ i)).add
    (contDiff_samPsiIn.mul contDiff_samV)

lemma contDiff_samFi (i : Fin 2) : ContDiff ℝ ∞ (samFi i) := by
  unfold samFi samEll samY
  exact contDiff_const.mul (((contDiff_samP i).sub contDiff_const).pow 2)

lemma contDiff_samF : ContDiff ℝ ∞ samF := by
  unfold samF
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ contDiff_samFi i)

lemma contDiff_gradient_samFi (i : Fin 2) : ContDiff ℝ ∞ (gradient (samFi i)) := by
  have heq : gradient (samFi i) =
      fun x ↦ (InnerProductSpace.toDual ℝ SAME2).symm (fderiv ℝ (samFi i) x) := by
    ext x; simp [← toDual_gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ SAME2).symm.toContinuousLinearMap.contDiff.comp
    ((contDiff_samFi i).fderiv_right (m := ∞) (by simp))

lemma contDiff_gradient_samF : ContDiff ℝ ∞ (gradient samF) := by
  have heq : gradient samF =
      fun x ↦ (InnerProductSpace.toDual ℝ SAME2).symm (fderiv ℝ samF x) := by
    ext x; simp [← toDual_gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ SAME2).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_samF.fderiv_right (m := ∞) (by simp))

lemma gradient_samF_zero : gradient samF (0 : SAME2) = 0 := by
  have hmin : IsLocalMin samF (0 : SAME2) := Filter.Eventually.of_forall fun y ↦ by
    rw [samF_zero]; exact samF_nonneg y
  have hfd := hmin.hasFDerivAt_eq_zero ((contDiff_samF.differentiable (by decide) 0).hasFDerivAt)
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, hfd, zero_apply, inner_zero_left]

lemma samFi_eq_of_one_le {i : Fin 2} {x : SAME2} (hpsi : samPsiIn x = 1) :
    samFi i x = (1 / 2 : ℝ) * samV x ^ 2 := by
  rw [samFi_def, samP, hpsi]; ring

lemma gradient_samF_eq_of_psiIn_one_nhds {x : SAME2}
    (hpsi : ∀ᶠ y in 𝓝 x, samPsiIn y = 1) :
    gradient samF x = samV x • gradient samV x ∧
      ∀ i : Fin 2, gradient (samFi i) x = gradient samF x := by
  have hfi : ∀ i : Fin 2, samFi i =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * samV y ^ 2 := fun i ↦ by
    filter_upwards [hpsi] with y hy; exact samFi_eq_of_one_le hy
  have hf : samF =ᶠ[𝓝 x] fun y ↦ (1 / 2 : ℝ) * samV y ^ 2 := by
    filter_upwards [hpsi] with y hy
    rw [samF_def]; simp only [samP, hy, sub_self, zero_mul, zero_add, one_mul]; ring
  have hgV : HasFDerivAt (fun y : SAME2 ↦ (1 / 2 : ℝ) * samV y ^ 2)
      (samV x • fderiv ℝ samV x) x := by
    have hcd := (contDiff_samV.differentiable (by decide) x).hasFDerivAt
    refine ((hcd.pow 2).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp only [smul_apply, smul_eq_mul, pow_one, Nat.add_one_sub_one]; ring
  have hgF : gradient samF x = samV x • gradient samV x := by
    apply ext_inner_right ℝ; intro w
    rw [inner_gradient_left, hf.fderiv_eq, hgV.fderiv]
    simp only [smul_apply, real_inner_smul_left, inner_gradient_left, smul_eq_mul]
  refine ⟨hgF, fun i ↦ ?_⟩
  apply ext_inner_right ℝ; intro w
  rw [inner_gradient_left, inner_gradient_left, (hfi i).fderiv_eq, hf.fderiv_eq]

/-! ### Elementary `HasFDerivAt` Formulas & Radial/Cone Estimates -/

lemma hasFDerivAt_samR2 (x : SAME2) :
    HasFDerivAt (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)
      ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  convert ((hasFDerivAt_coord 0 x).pow 2).add ((hasFDerivAt_coord 1 x).pow 2) using 1
  ext w; simp

lemma hasFDerivAt_samQ (i : Fin 2) (x : SAME2) :
    let x1 := x.ofLp 0
    let x2 := x.ofLp 1
    let c : ℝ := if i = 0 then (3 / 10 : ℝ) else -(3 / 10)
    let r2 := x1 ^ 2 + x2 ^ 2
    let s := Real.sqrt (1 + r2)
    let L := x1 + c * x2
    let g0 := (1 / 100 : ℝ) * ((1 + r2) - L * x1) / s ^ 3
    let g1 := (1 / 100 : ℝ) * (c * (1 + r2) - L * x2) / s ^ 3
    HasFDerivAt (samQ i)
      (g0 • EuclideanSpace.proj (𝕜 := ℝ) 0 + g1 • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  intro x1 x2 c r2 s L g0 g1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hx0 := hasFDerivAt_coord 0 x; have hx1 := hasFDerivAt_coord 1 x
  have hL : HasFDerivAt (fun y : SAME2 ↦ (1 / 100 : ℝ) * (y.ofLp 0 + c * y.ofLp 1))
      ((1 / 100 : ℝ) •
        (EuclideanSpace.proj (𝕜 := ℝ) 0 + c • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    convert (hx0.add (hx1.const_mul c)).const_mul (1 / 100 : ℝ) using 1
  have hsqrt : HasFDerivAt
      (fun y : SAME2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((1 / (2 * s)) • ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    simpa [s, one_div] using ((hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_samR2 x)).sqrt
      (one_add_r2_pos x).ne'
  have hinv := (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt x hsqrt
  refine ((hL.mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · dsimp [samQ, c, div_eq_mul_inv]; rfl
  · ext w
    simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, one_div, smul_eq_mul,
      g0, g1]
    dsimp only [s, r2, L, x1, x2]
    have hs2 : Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 2 =
        1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) := Real.sq_sqrt (one_add_r2_pos x).le
    field_simp [hs_pos.ne']; rw [hs2]; ring

lemma hasFDerivAt_samTl (x : SAME2) :
    let x1 := x.ofLp 0
    let x2 := x.ofLp 1
    let r2 := x1 ^ 2 + x2 ^ 2
    let s := Real.sqrt (1 + r2)
    let cf := -(1 / 20 : ℝ) / s ^ 3
    HasFDerivAt samTl
      ((cf * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (cf * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  intro x1 x2 r2 s cf
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hsqrt : HasFDerivAt
      (fun y : SAME2 ↦ Real.sqrt (1 + (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((1 / (2 * s)) • ((2 * x1) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x2) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    simpa [s, one_div] using ((hasFDerivAt_const (1 : ℝ) x).add (hasFDerivAt_samR2 x)).sqrt
      (one_add_r2_pos x).ne'
  have hinv := (hasDerivAt_inv hs_pos.ne').comp_hasFDerivAt x hsqrt
  have htl := ((hasFDerivAt_const (1 : ℝ) x).add hinv).const_mul (1 / 20 : ℝ)
  refine (htl.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · dsimp [samTl, Function.comp_apply]; simp only [one_div]
  · ext w
    simp only [add_apply, smul_apply, zero_add, PiLp.proj_apply, smul_eq_mul, cf]
    dsimp only [s, r2, x1, x2]
    field_simp [hs_pos.ne']; ring

lemma hasFDerivAt_samCos {x : SAME2} (hx : x ≠ 0) :
    HasFDerivAt samCos
      ((x.ofLp 1 ^ 2 / ‖x‖ ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (-x.ofLp 0 * x.ofLp 1 / ‖x‖ ^ 3) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hr2_pos : 0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by rw [← norm_sq_E2]; positivity
  have hsqrt : HasFDerivAt
      (fun y : SAME2 ↦ Real.sqrt (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))
      ((1 / (2 * ‖x‖)) • ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
        (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    simpa [← norm_sq_E2, Real.sqrt_sq hr_pos.le, one_div] using
      (hasFDerivAt_samR2 x).sqrt hr2_pos.ne'
  have hs_ne : Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≠ 0 := by
    rw [← norm_sq_E2, Real.sqrt_sq hr_pos.le]; exact hr_pos.ne'
  have hinv := (hasDerivAt_inv hs_ne).comp_hasFDerivAt x hsqrt
  have hcos : HasFDerivAt samCos _ x := ((hasFDerivAt_coord 0 x).mul hinv).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by
      dsimp [samCos, Function.comp_apply]
      rw [← norm_sq_E2, Real.sqrt_sq (norm_nonneg _), div_eq_mul_inv])
  refine hcos.congr_fderiv ?_
  ext w
  simp only [add_apply, smul_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul]
  rw [← norm_sq_E2 x, Real.sqrt_sq hr_pos.le]
  have hs3 : ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ := by ring
  field_simp [hr_pos.ne']; rw [norm_sq_E2 x]; ring

private lemma hasDerivAt_smoothTransition (t : ℝ) :
    HasDerivAt Real.smoothTransition (deriv Real.smoothTransition t) t :=
  ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt

private lemma hasFDerivAt_samPsiR (x : SAME2) :
    HasFDerivAt samPsiR
      ((deriv Real.smoothTransition ((‖x‖ ^ 2 - 1 / 4 : ℝ) / (35 / 100)) / (35 / 100)) •
        ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
  have hlin : HasFDerivAt
      (fun y : SAME2 ↦ (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 - 1 / 4 : ℝ) / (35 / 100))
      ((1 / (35 / 100) : ℝ) •
        ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x :=
    (((hasFDerivAt_samR2 x).sub_const (1 / 4 : ℝ)).const_mul
      (1 / (35 / 100 : ℝ))).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by ring)
  refine ((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext w; simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, norm_sq_E2]; ring

private lemma hasFDerivAt_samPsiOut (x : SAME2) :
    HasFDerivAt samPsiOut
      ((deriv Real.smoothTransition ((‖x‖ ^ 2 - 1 : ℝ) / (80 / 100)) / (80 / 100)) •
        ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
  have hlin : HasFDerivAt
      (fun y : SAME2 ↦ (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 - 1 : ℝ) / (80 / 100))
      ((1 / (80 / 100) : ℝ) •
        ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x :=
    (((hasFDerivAt_samR2 x).sub_const (1 : ℝ)).const_mul (1 / (80 / 100 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)
  refine ((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext w; simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, norm_sq_E2]; ring

private lemma samCos_apply_x_zero {x : SAME2} (hx : x ≠ 0) :
    fderiv ℝ samCos x x = 0 := by
  rw [(hasFDerivAt_samCos hx).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring

private lemma fderiv_samAngRaw_of_ne {x : SAME2} (hx : x ≠ 0) :
    HasFDerivAt samAngRaw
      ((deriv Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100)) / (15 / 100)) •
        fderiv ℝ samCos x) x := by
  have hc_fd : HasFDerivAt samCos (fderiv ℝ samCos x) x :=
    (hasFDerivAt_samCos hx).congr_fderiv (hasFDerivAt_samCos hx).fderiv.symm
  have hlin : HasFDerivAt (fun y : SAME2 ↦ (samCos y - 35 / 100 : ℝ) / (15 / 100))
      ((1 / (15 / 100) : ℝ) • fderiv ℝ samCos x) x :=
    ((hc_fd.sub_const (35 / 100 : ℝ)).const_mul (1 / (15 / 100 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)
  refine ((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul]; ring

private lemma fderiv_samBumpRaw_of_ne {x : SAME2} (hx : x ≠ 0) :
    HasFDerivAt samBumpRaw
      ((deriv Real.smoothTransition ((samCos x - 53 / 100 : ℝ) / (15 / 100)) / (15 / 100)) •
        fderiv ℝ samCos x) x := by
  have hc_fd : HasFDerivAt samCos (fderiv ℝ samCos x) x :=
    (hasFDerivAt_samCos hx).congr_fderiv (hasFDerivAt_samCos hx).fderiv.symm
  have hlin : HasFDerivAt (fun y : SAME2 ↦ (samCos y - 53 / 100 : ℝ) / (15 / 100))
      ((1 / (15 / 100) : ℝ) • fderiv ℝ samCos x) x :=
    ((hc_fd.sub_const (53 / 100 : ℝ)).const_mul (1 / (15 / 100 : ℝ))).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by ring)
  refine ((hasDerivAt_smoothTransition _).comp_hasFDerivAt x hlin).congr_fderiv ?_
  ext w; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_samP_blend (i : Fin 2) (x : SAME2) :
    HasFDerivAt (samP i)
      (((1 - samPsiIn x) • fderiv ℝ (samQ i) x + samPsiIn x • fderiv ℝ samV x) +
        (samV x - samQ i x) • fderiv ℝ samPsiIn x) x := by
  have hpsi_fd := (contDiff_samPsiIn.differentiable (by decide) x).hasFDerivAt
  have hq_fd : HasFDerivAt (samQ i) (fderiv ℝ (samQ i) x) x :=
    (hasFDerivAt_samQ i x).congr_fderiv (hasFDerivAt_samQ i x).fderiv.symm
  have hv_fd := (contDiff_samV.differentiable (by decide) x).hasFDerivAt
  have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hpsi_fd).mul hq_fd
  have h2 := hpsi_fd.mul hv_fd
  refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    dsimp [samP])).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, zero_sub, smul_eq_mul]; ring

private lemma hasFDerivAt_samF_avg (x : SAME2) :
    HasFDerivAt samF
      (((1 / 2 : ℝ) * samP 0 x) • fderiv ℝ (samP 0) x +
        ((1 / 2 : ℝ) * samP 1 x) • fderiv ℝ (samP 1) x) x := by
  have h0 := ((contDiff_samP 0).differentiable (by decide) x).hasFDerivAt
  have h1 := ((contDiff_samP 1).differentiable (by decide) x).hasFDerivAt
  have hs := ((h0.pow 2).add (h1.pow 2)).const_mul (1 / 4 : ℝ)
  refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [samF_def])).congr_fderiv ?_
  ext w; simp only [add_apply, smul_apply, smul_eq_mul]; ring

private lemma fderiv_samPsiIn_apply_x {x : SAME2} (hx : x ≠ 0) :
    fderiv ℝ samPsiIn x x = samAngRaw x * (fderiv ℝ samPsiR x x) ∧
      0 ≤ fderiv ℝ samPsiIn x x := by
  have hr_fd := (hasFDerivAt_samPsiR x).congr_fderiv (hasFDerivAt_samPsiR x).fderiv.symm
  have ha_fd := (fderiv_samAngRaw_of_ne hx).congr_fderiv (fderiv_samAngRaw_of_ne hx).fderiv.symm
  have hmul : HasFDerivAt samPsiIn
      (samPsiR x • fderiv ℝ samAngRaw x + samAngRaw x • fderiv ℝ samPsiR x) x := hr_fd.mul ha_fd
  have heq : fderiv ℝ samPsiIn x x =
      samPsiR x * (fderiv ℝ samAngRaw x x) + samAngRaw x * (fderiv ℝ samPsiR x x) := by
    rw [hmul.fderiv]; simp [smul_eq_mul]
  have hang0 : fderiv ℝ samAngRaw x x = 0 := by
    rw [(fderiv_samAngRaw_of_ne hx).fderiv]
    simp only [smul_apply, smul_eq_mul, samCos_apply_x_zero hx, mul_zero]
  rw [hang0, mul_zero, zero_add] at heq
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpsi_der : 0 ≤ fderiv ℝ samPsiR x x := by
    rw [(hasFDerivAt_samPsiR x).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    have hnn := ODE.smoothTransition_deriv_nonneg ((‖x‖ ^ 2 - 1 / 4 : ℝ) / (35 / 100))
    have hsq : 0 ≤ 2 * x.ofLp 0 * x.ofLp 0 + 2 * x.ofLp 1 * x.ofLp 1 := by
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact mul_nonneg (div_nonneg hnn (by norm_num)) hsq
  exact mul_nonneg (samAngRaw_bounds x).1 hpsi_der

private lemma fderiv_samBump_apply_x {x : SAME2} (hx : x ≠ 0) :
    0 ≤ fderiv ℝ samBump x x := by
  have hr_fd := (hasFDerivAt_samPsiR x).congr_fderiv (hasFDerivAt_samPsiR x).fderiv.symm
  have hb_fd := (fderiv_samBumpRaw_of_ne hx).congr_fderiv (fderiv_samBumpRaw_of_ne hx).fderiv.symm
  have hmul : HasFDerivAt samBump
      (samPsiR x • fderiv ℝ samBumpRaw x + samBumpRaw x • fderiv ℝ samPsiR x) x := hr_fd.mul hb_fd
  have hb0 : fderiv ℝ samBumpRaw x x = 0 := by
    rw [(fderiv_samBumpRaw_of_ne hx).fderiv]
    simp only [smul_apply, smul_eq_mul, samCos_apply_x_zero hx, mul_zero]
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, hb0, mul_zero, zero_add]
  have hpsi_der : 0 ≤ fderiv ℝ samPsiR x x := by
    rw [(hasFDerivAt_samPsiR x).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    have hnn := ODE.smoothTransition_deriv_nonneg ((‖x‖ ^ 2 - 1 / 4 : ℝ) / (35 / 100))
    have hsq : 0 ≤ 2 * x.ofLp 0 * x.ofLp 0 + 2 * x.ofLp 1 * x.ofLp 1 := by
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact mul_nonneg (div_nonneg hnn (by norm_num)) hsq
  exact mul_nonneg (Real.smoothTransition.nonneg _) hpsi_der

lemma fderiv_samQ_apply_x (i : Fin 2) (x : SAME2) :
    fderiv ℝ (samQ i) x x = samQ i x / (1 + ‖x‖ ^ 2) := by
  rw [(hasFDerivAt_samQ i x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  set r2 := x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
  set s := Real.sqrt (1 + r2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hs2 : s ^ 2 = 1 + r2 := Real.sq_sqrt (one_add_r2_pos x).le
  have hs3 : s ^ 3 = (1 + r2) * s := by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hs2]
  dsimp [samQ]; rw [norm_sq_E2]; field_simp [hs_pos.ne']; rw [hs3]; ring

private lemma fderiv_samUIn_apply_x {x : SAME2} :
    fderiv ℝ samUIn x x =
      2 * (1 - ‖x‖ ^ 2) * samUIn x +
        10 * (fderiv ℝ samBump x x) * x.ofLp 1 ^ 2 * Real.exp (-‖x‖ ^ 2) := by
  have hr2 := hasFDerivAt_samR2 x
  have hb := (contDiff_samBump.differentiable (by decide) x).hasFDerivAt
  have hp : HasFDerivAt (fun y : SAME2 ↦ (10 * samBump y) * y.ofLp 1 ^ 2)
      ((10 * x.ofLp 1 ^ 2) • fderiv ℝ samBump x +
        (20 * samBump x * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1) x := by
    refine ((hb.const_mul (10 : ℝ)).mul ((hasFDerivAt_coord 1 x).pow 2)).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]; ring
  have hterm : HasFDerivAt
      (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 10 * samBump y * y.ofLp 1 ^ 2)
      (fderiv ℝ (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) x +
        ((10 * x.ofLp 1 ^ 2) • fderiv ℝ samBump x +
          (20 * samBump x * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x :=
    (hr2.congr_fderiv hr2.fderiv.symm).add hp
  have hexp_raw : HasFDerivAt (fun y : SAME2 ↦ Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2)))
      ((-Real.exp (-‖x‖ ^ 2)) •
        ((2 * x.ofLp 0) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
          (2 * x.ofLp 1) • EuclideanSpace.proj (𝕜 := ℝ) 1)) x := by
    refine (hr2.neg.exp.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
    ext w; simp only [Pi.neg_apply, neg_apply, smul_apply, add_apply, PiLp.proj_apply,
      smul_eq_mul, norm_sq_E2]; ring
  have heq : samUIn =
      (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 + 10 * samBump y * y.ofLp 1 ^ 2) *
        (fun y : SAME2 ↦ Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))) := rfl
  rw [heq, (hterm.mul hexp_raw).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  rw [hr2.fderiv]; simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
  dsimp [samUIn]; rw [norm_sq_E2]; ring

lemma fderiv_samTl_apply_x (x : SAME2) :
    fderiv ℝ samTl x x = -(1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by
  rw [(hasFDerivAt_samTl x).fderiv]
  simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, norm_sq_E2]; ring

private lemma exp_180_100_le : Real.exp (180 / 100 : ℝ) ≤ 62 / 10 := by
  have h := Real.exp_bound (x := (9 / 10 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat] at h
  have hf3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have hf4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  have hf5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num
  have hf6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num
  rw [hf3, hf4, hf5, hf6] at h
  have ha : |(9 / 10 : ℝ)| = 9 / 10 := by norm_num
  rw [ha] at h
  have h9 : Real.exp (9 / 10 : ℝ) ≤ 247 / 100 := by linarith [(abs_le.mp h).2]
  have he : Real.exp (180 / 100 : ℝ) = Real.exp (9 / 10 : ℝ) * Real.exp (9 / 10 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [he]; nlinarith [Real.exp_pos (9 / 10 : ℝ)]

lemma samUIn_ge_of_one_le {x : SAME2} (hlo : 1 ≤ ‖x‖ ^ 2) (hhi : ‖x‖ ^ 2 ≤ 180 / 100) :
    samTl x + 1 / 10 ≤ samUIn x := by
  have hbump := samBump_bounds x
  have hs1 : 1 ≤ Real.sqrt (1 + ‖x‖ ^ 2) := Real.one_le_sqrt.mpr (by linarith)
  have htl_le : samTl x ≤ 1 / 10 := by
    dsimp [samTl]; rw [← norm_sq_E2 x]
    have hd : 1 / Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 := div_le_one_of_le₀ hs1 (by positivity)
    linarith
  have hmono : AntitoneOn (fun s : ℝ ↦ s * Real.exp (-s)) (Ici 1) := by
    have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ u * Real.exp (-u)) (interior (Ici 1)) :=
      (differentiable_id.mul differentiable_id.neg.exp).differentiableOn.mono interior_subset
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn hdiff fun s hs ↦ ?_
    have hs1' : (1 : ℝ) < s := by simpa [interior_Ici] using hs
    have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - s) * Real.exp (-s)) s :=
      ((hasDerivAt_id' s).mul (hasDerivAt_id' s).neg.exp).congr_deriv (by
        simp only [Pi.neg_apply]; ring)
    rw [hd.deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hexp_tail : 18 / 62 ≤ ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
    have hge := hmono hlo (by norm_num : (1 : ℝ) ≤ 180 / 100) hhi
    have h18 : (18 : ℝ) / 62 ≤ (180 / 100 : ℝ) * Real.exp (-(180 / 100 : ℝ)) := by
      rw [Real.exp_neg, ← one_div]
      have hd : (10 : ℝ) / 62 ≤ 1 / Real.exp (180 / 100 : ℝ) :=
        (one_div_le_one_div_of_le (Real.exp_pos _) exp_180_100_le).trans' (by norm_num)
      nlinarith
    linarith
  have hu_ge : 18 / 62 ≤ samUIn x := by
    unfold samUIn; rw [← norm_sq_E2 x]
    have hadd : ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2 := by
      nlinarith [hbump.1, sq_nonneg (x.ofLp 1)]
    have hmul : ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) ≤
        (‖x‖ ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2) * Real.exp (-‖x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
    linarith
  linarith

lemma fderiv_samV_apply_x_pos_in {x : SAME2} (hx0 : x ≠ 0) (hx1 : ‖x‖ ^ 2 < 1) :
    0 < fderiv ℝ samV x x := by
  have hopen : IsOpen {y : SAME2 | ‖y‖ ^ 2 < 1} :=
    isOpen_lt (continuous_norm.pow 2) continuous_const
  have hv : samV =ᶠ[𝓝 x] samUIn := by
    filter_upwards [hopen.mem_nhds hx1] with y hy; simp [samV, samPsiOut_zero_of_le hy.le]
  rw [hv.fderiv_eq, fderiv_samUIn_apply_x]
  have hr2_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hu_pos : 0 < samUIn x := by
    dsimp [samUIn]; rw [← norm_sq_E2 x]
    exact mul_pos (by nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)]) (Real.exp_pos _)
  have h1 : 0 < 2 * (1 - ‖x‖ ^ 2) * samUIn x := by nlinarith
  have h2 : 0 ≤ 10 * fderiv ℝ samBump x x * x.ofLp 1 ^ 2 * Real.exp (-‖x‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fderiv_samBump_apply_x hx0)) (sq_nonneg _))
      (Real.exp_pos _).le
  linarith

lemma fderiv_samV_apply_x_neg_out {x : SAME2} (hx : 1 < ‖x‖ ^ 2) :
    fderiv ℝ samV x x < 0 ∧
      (180 / 100 ≤ ‖x‖ ^ 2 →
        fderiv ℝ samV x x =
          -(1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3) ∧
      (‖x‖ ^ 2 ≤ 180 / 100 →
        fderiv ℝ samV x x ≤
          -(1 - samPsiOut x) * (2 * (‖x‖ ^ 2 - 1) * samUIn x) -
            samPsiOut x * ((1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3)) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hx; linarith
  have hpo := (hasFDerivAt_samPsiOut x).congr_fderiv (hasFDerivAt_samPsiOut x).fderiv.symm
  have hu := (contDiff_samUIn.differentiable (by decide) x).hasFDerivAt
  have htl := (hasFDerivAt_samTl x).congr_fderiv (hasFDerivAt_samTl x).fderiv.symm
  have hv_fd : HasFDerivAt samV
      (((1 - samPsiOut x) • fderiv ℝ samUIn x + samPsiOut x • fderiv ℝ samTl x) +
        (samTl x - samUIn x) • fderiv ℝ samPsiOut x) x := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hpo).mul hu
    have h2 := hpo.mul htl
    refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
      dsimp [samV])).congr_fderiv ?_
    ext w; simp only [add_apply, smul_apply, neg_apply, Pi.sub_apply, zero_sub, smul_eq_mul]; ring
  have hv_x : fderiv ℝ samV x x =
      (1 - samPsiOut x) * fderiv ℝ samUIn x x + samPsiOut x * fderiv ℝ samTl x x +
        (samTl x - samUIn x) * fderiv ℝ samPsiOut x x := by
    rw [hv_fd.fderiv]; simp [smul_eq_mul]
  have hpo_bnd := samPsiOut_bounds x
  have hpo_der_nn : 0 ≤ fderiv ℝ samPsiOut x x := by
    rw [(hasFDerivAt_samPsiOut x).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul]
    have hnn := ODE.smoothTransition_deriv_nonneg ((‖x‖ ^ 2 - 1 : ℝ) / (80 / 100))
    have hsq : 0 ≤ 2 * x.ofLp 0 * x.ofLp 0 + 2 * x.ofLp 1 * x.ofLp 1 := by
      nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
    exact mul_nonneg (div_nonneg hnn (by norm_num)) hsq
  have htl_neg : fderiv ℝ samTl x x < 0 := by
    rw [fderiv_samTl_apply_x]
    have hnum : 0 < (1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by positivity
    have heq : -(1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 =
        -((1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3) := by ring
    linarith
  have hu_le : fderiv ℝ samUIn x x ≤ -(2 * (‖x‖ ^ 2 - 1) * samUIn x) := by
    rw [fderiv_samUIn_apply_x]
    have hbump0 : samPsiR x = 1 := samPsiR_one_of_ge (by linarith)
    have hbr_ev : samPsiR =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
      have ho : IsOpen {y : SAME2 | 60 / 100 < ‖y‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      filter_upwards [ho.mem_nhds (by linarith : 60 / 100 < ‖x‖ ^ 2)] with y hy
      exact samPsiR_one_of_ge hy.le
    have hbm_eq : samBump =ᶠ[𝓝 x] samBumpRaw := by
      filter_upwards [hbr_ev] with y hy; simp [samBump, hy]
    have hbm_x : fderiv ℝ samBump x x = 0 := by
      rw [hbm_eq.fderiv_eq, (fderiv_samBumpRaw_of_ne hx0).fderiv]
      simp [samCos_apply_x_zero hx0, smul_eq_mul]
    rw [hbm_x]; linarith
  have h_ge180 : 180 / 100 ≤ ‖x‖ ^ 2 →
      fderiv ℝ samV x x = -(1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3 := by
    intro hge
    have hpo1 : samPsiOut x = 1 := samPsiOut_one_of_ge hge
    have hpo_d : fderiv ℝ samPsiOut x = 0 := by
      rw [(hasFDerivAt_samPsiOut x).fderiv]
      rw [ODE.smoothTransition_deriv_eq_zero_iff.mpr fun h ↦ by linarith [h.2]]; simp
    rw [hv_x, hpo1, hpo_d, zero_apply, sub_self, zero_mul, one_mul, zero_add,
      mul_zero, add_zero, fderiv_samTl_apply_x]
  refine ⟨?_, h_ge180, ?_⟩
  · by_cases hge : 180 / 100 ≤ ‖x‖ ^ 2
    · rw [h_ge180 hge, ← fderiv_samTl_apply_x]; exact htl_neg
    · push Not at hge
      have hsub : samTl x - samUIn x ≤ 0 := by linarith [samUIn_ge_of_one_le hx.le hge.le]
      have hpo_lt : samPsiOut x < 1 :=
        smoothTransition_lt_one_of_lt (by rw [← norm_sq_E2 x]; linarith)
      have hu_pos : 0 < samUIn x := by
        have := samUIn_ge_of_one_le hx.le hge.le
        have htl_pos : 0 < samTl x := by dsimp [samTl]; positivity
        linarith
      have h1 : (1 - samPsiOut x) * fderiv ℝ samUIn x x < 0 :=
        mul_neg_of_pos_of_neg (by linarith) (by nlinarith)
      have h2 : samPsiOut x * fderiv ℝ samTl x x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpo_bnd.1 htl_neg.le
      have h3 : (samTl x - samUIn x) * fderiv ℝ samPsiOut x x ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsub hpo_der_nn
      linarith
  · intro hle
    have hsub : samTl x - samUIn x ≤ 0 := by linarith [samUIn_ge_of_one_le hx.le hle]
    have h1 : (1 - samPsiOut x) * fderiv ℝ samUIn x x ≤
        -(1 - samPsiOut x) * (2 * (‖x‖ ^ 2 - 1) * samUIn x) := by nlinarith [hpo_bnd.2]
    have h2 : samPsiOut x * fderiv ℝ samTl x x =
        -samPsiOut x * ((1 / 20 : ℝ) * ‖x‖ ^ 2 / (Real.sqrt (1 + ‖x‖ ^ 2)) ^ 3) := by
      rw [fderiv_samTl_apply_x]; ring
    have h3 : (samTl x - samUIn x) * fderiv ℝ samPsiOut x x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hsub hpo_der_nn
    linarith

private lemma fderiv_samPsiIn_eq_zero_of_eq_zero {x : SAME2} (hx0 : x ≠ 0)
    (hpsi : samPsiIn x = 0) :
    fderiv ℝ samPsiIn x = 0 := by
  have hr_fd := (hasFDerivAt_samPsiR x).congr_fderiv (hasFDerivAt_samPsiR x).fderiv.symm
  have ha_fd := (fderiv_samAngRaw_of_ne hx0).congr_fderiv (fderiv_samAngRaw_of_ne hx0).fderiv.symm
  have hmul : HasFDerivAt samPsiIn
      (samPsiR x • fderiv ℝ samAngRaw x + samAngRaw x • fderiv ℝ samPsiR x) x := hr_fd.mul ha_fd
  rw [hmul.fderiv]
  rcases mul_eq_zero.mp hpsi with hr0 | ha0
  · have hr_le : ‖x‖ ^ 2 ≤ 1 / 4 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < samPsiR x := by
        dsimp [samPsiR]; rw [← norm_sq_E2 x]; exact Real.smoothTransition.pos_of_pos (by linarith)
      exact hpos.ne' hr0
    have hr_der : fderiv ℝ samPsiR x = 0 := by
      rw [(hasFDerivAt_samPsiR x).fderiv]
      rw [ODE.smoothTransition_deriv_eq_zero_iff.mpr fun h ↦ by linarith [h.1]]; simp
    simp [hr0, hr_der]
  · have hc_le : samCos x ≤ 35 / 100 := by
      by_contra hgt; push Not at hgt
      have hpos : 0 < samAngRaw x := by
        dsimp [samAngRaw]; exact Real.smoothTransition.pos_of_pos (by linarith)
      exact hpos.ne' ha0
    have ha_der : fderiv ℝ samAngRaw x = 0 := by
      rw [(fderiv_samAngRaw_of_ne hx0).fderiv]
      rw [ODE.smoothTransition_deriv_eq_zero_iff.mpr fun h ↦ by linarith [h.1]]; simp
    simp [ha0, ha_der]

private lemma fderiv_samPsiIn_eq_zero_of_eq_one {x : SAME2} (hx0 : x ≠ 0)
    (hpsi : samPsiIn x = 1) :
    fderiv ℝ samPsiIn x = 0 := by
  have hr_bnd := samPsiR_bounds x
  have hr1 : samPsiR x = 1 := by
    by_contra hne
    have hlt : samPsiR x < 1 := lt_of_le_of_ne hr_bnd.2 hne
    have hm : samPsiIn x < 1 := by
      dsimp [samPsiIn]; have ha_bnd := samAngRaw_bounds x; nlinarith
    linarith
  have ha1 : samAngRaw x = 1 := by simpa [samPsiIn, hr1] using hpsi
  have hr_ge : 60 / 100 ≤ ‖x‖ ^ 2 := by
    by_contra hlt; push Not at hlt
    have hlt_val := smoothTransition_lt_one_of_lt (by rw [← norm_sq_E2 x]; linarith :
      ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 - 1 / 4 : ℝ) / (35 / 100)) < 1)
    change samPsiR x < 1 at hlt_val; linarith
  have hc_ge : 50 / 100 ≤ samCos x := by
    by_contra hlt; push Not at hlt
    have hlt_val := smoothTransition_lt_one_of_lt (by linarith :
      ((samCos x - 35 / 100 : ℝ) / (15 / 100)) < 1)
    change samAngRaw x < 1 at hlt_val; linarith
  have hr_der : fderiv ℝ samPsiR x = 0 := by
    rw [(hasFDerivAt_samPsiR x).fderiv]
    rw [ODE.smoothTransition_deriv_eq_zero_iff.mpr fun h ↦ by linarith [h.2]]; simp
  have ha_der : fderiv ℝ samAngRaw x = 0 := by
    rw [(fderiv_samAngRaw_of_ne hx0).fderiv]
    rw [ODE.smoothTransition_deriv_eq_zero_iff.mpr fun h ↦ by linarith [h.2]]; simp
  have hr_fd := (hasFDerivAt_samPsiR x).congr_fderiv (hasFDerivAt_samPsiR x).fderiv.symm
  have ha_fd := (fderiv_samAngRaw_of_ne hx0).congr_fderiv (fderiv_samAngRaw_of_ne hx0).fderiv.symm
  have hmul : HasFDerivAt samPsiIn
      (samPsiR x • fderiv ℝ samAngRaw x + samAngRaw x • fderiv ℝ samPsiR x) x := hr_fd.mul ha_fd
  rw [hmul.fderiv, hr_der, ha_der]; simp

lemma samQ_sq_sum_pos {x : SAME2} (hx : x ≠ 0) :
    0 < samQ 0 x ^ 2 + samQ 1 x ^ 2 ∧
      samQ 0 x ^ 2 + samQ 1 x ^ 2 =
        (2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2) /
          (1 + ‖x‖ ^ 2) := by
  have hsq : samQ 0 x ^ 2 + samQ 1 x ^ 2 =
      (2 / 10000 : ℝ) * (x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2) / (1 + ‖x‖ ^ 2) := by
    have hs_pos : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
      Real.sqrt_pos.mpr (one_add_r2_pos x)
    have hs2 : Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 2 = 1 + ‖x‖ ^ 2 := by
      rw [Real.sq_sqrt (one_add_r2_pos x).le, norm_sq_E2]
    dsimp [samQ]; norm_num; field_simp [hs_pos.ne']; rw [hs2]; ring
  refine ⟨?_, hsq⟩; rw [hsq]
  have hr2_pos : 0 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := by
    rw [← norm_sq_E2]; exact sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hnum : 0 < x.ofLp 0 ^ 2 + (9 / 100 : ℝ) * x.ofLp 1 ^ 2 := by
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  exact div_pos (mul_pos (by norm_num) hnum) (by positivity)

lemma fderiv_samF_apply_x_of_psiIn_zero {x : SAME2} (hx0 : x ≠ 0) (hpsi : samPsiIn x = 0) :
    fderiv ℝ samF x x = (1 / 2 : ℝ) * (samQ 0 x ^ 2 + samQ 1 x ^ 2) / (1 + ‖x‖ ^ 2) ∧
      0 < fderiv ℝ samF x x := by
  have hpsi_der : fderiv ℝ samPsiIn x = 0 := fderiv_samPsiIn_eq_zero_of_eq_zero hx0 hpsi
  have hp_val : ∀ i : Fin 2, samP i x = samQ i x := fun i ↦ by unfold samP; simp [hpsi]
  have hp_der : ∀ i : Fin 2, fderiv ℝ (samP i) x x = samQ i x / (1 + ‖x‖ ^ 2) := fun i ↦ by
    rw [(hasFDerivAt_samP_blend i x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hpsi, hpsi_der, zero_apply,
      sub_zero, one_mul, add_zero, fderiv_samQ_apply_x, mul_zero, zero_mul]
  have heq : fderiv ℝ samF x x =
      (1 / 2 : ℝ) * (samQ 0 x ^ 2 + samQ 1 x ^ 2) / (1 + ‖x‖ ^ 2) := by
    rw [(hasFDerivAt_samF_avg x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hp_val, hp_der]; ring
  refine ⟨heq, ?_⟩; rw [heq]
  exact div_pos (mul_pos (by norm_num) (samQ_sq_sum_pos hx0).1) (by positivity)

private lemma samQ_pos_and_lt_of_cos_gt {x : SAME2} (hx0 : x ≠ 0) (hc_gt : 35 / 100 < samCos x)
    (i : Fin 2) :
    0 < samQ i x ∧ samQ i x < 1 / 50 := by
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx0_pos : (35 / 100 : ℝ) * ‖x‖ < x.ofLp 0 := (lt_div_iff₀ hnorm_pos).mp hc_gt
  have hx1_lt : |x.ofLp 1| ≤ ‖x‖ := by
    rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hnorm_pos.le, sq_abs]
    exact Real.sqrt_le_sqrt (by rw [norm_sq_E2]; nlinarith [sq_nonneg (x.ofLp 0)])
  have hs_pos : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
    Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hq_pos : 0 < samQ i x := by
    dsimp [samQ]; refine div_pos (mul_pos (by norm_num) ?_) hs_pos
    split_ifs <;> linarith [(abs_le.mp hx1_lt).1, (abs_le.mp hx1_lt).2]
  have hq_lt : samQ i x < 1 / 50 := by
    have hrt : ‖x‖ ≤ Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
      rw [← Real.sqrt_sq hnorm_pos.le, norm_sq_E2]; exact Real.sqrt_le_sqrt (by linarith)
    dsimp [samQ]
    have hnum : (1 / 100 : ℝ) * (x.ofLp 0 +
        (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) ≤ (13 / 1000 : ℝ) * ‖x‖ := by
      have hx0_le : x.ofLp 0 ≤ ‖x‖ := by
        rw [← Real.sqrt_sq hnorm_pos.le]; refine (le_abs_self _).trans ?_
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, norm_sq_E2]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.ofLp 1)])
      split_ifs <;> nlinarith [(abs_le.mp hx1_lt).1, (abs_le.mp hx1_lt).2]
    rw [div_lt_iff₀ hs_pos]; nlinarith
  exact ⟨hq_pos, hq_lt⟩

lemma fderiv_samF_apply_x_pos_in {x : SAME2} (hx0 : x ≠ 0) (hx1 : ‖x‖ ^ 2 < 1) :
    0 < fderiv ℝ samF x x := by
  by_cases hpsi : samPsiIn x = 0
  · exact (fderiv_samF_apply_x_of_psiIn_zero hx0 hpsi).2
  · have hpsi_pos : 0 < samPsiIn x := lt_of_le_of_ne (samPsiIn_bounds x).1 (Ne.symm hpsi)
    have hr_gt : 1 / 4 < ‖x‖ ^ 2 := by
      by_contra hle; rw [samPsiIn, samPsiR_zero_of_le (not_lt.mp hle), zero_mul] at hpsi_pos
      exact lt_irrefl _ hpsi_pos
    have hc_gt : 35 / 100 < samCos x := by
      by_contra hle; rw [samPsiIn, samAngRaw_zero_of_le (not_lt.mp hle), mul_zero] at hpsi_pos
      exact lt_irrefl _ hpsi_pos
    have hpo : samPsiOut =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      have ho : IsOpen {y : SAME2 | ‖y‖ ^ 2 < 1} :=
        isOpen_lt (continuous_norm.pow 2) continuous_const
      filter_upwards [ho.mem_nhds hx1] with y hy; exact samPsiOut_zero_of_le hy.le
    have hv_eq : samV =ᶠ[𝓝 x] samUIn := by filter_upwards [hpo] with y hy; simp [samV, hy]
    have hv_ge : 1 / 12 < samV x := by
      rw [hv_eq.eq_of_nhds]; unfold samUIn
      have hexp_ge : 1 / 3 ≤ Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
        rw [← norm_sq_E2 x]
        have hub : Real.exp (‖x‖ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1.le
        rw [Real.exp_neg, ← one_div]
        exact (one_div_le_one_div_of_le (Real.exp_pos _) (hub.trans exp_one_le_three)).trans'
          (by norm_num)
      have hpoly : 1 / 4 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2 := by
        rw [← norm_sq_E2 x]; nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)]
      nlinarith [Real.exp_pos (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))]
    have hpsi_bnd := samPsiIn_bounds x
    have hv_der : 0 < fderiv ℝ samV x x := fderiv_samV_apply_x_pos_in hx0 hx1
    have hpsi_der : 0 ≤ fderiv ℝ samPsiIn x x := (fderiv_samPsiIn_apply_x hx0).2
    have hp : ∀ i : Fin 2, 0 < fderiv ℝ (samP i) x x ∧ 0 < samP i x := fun i ↦ by
      have ⟨hq_pos, hq_lt⟩ := samQ_pos_and_lt_of_cos_gt hx0 hc_gt i
      refine ⟨?_, by dsimp [samP]; nlinarith⟩
      rw [(hasFDerivAt_samP_blend i x).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
      have hq_der : 0 < fderiv ℝ (samQ i) x x := by
        rw [fderiv_samQ_apply_x]; exact div_pos hq_pos (by positivity)
      nlinarith [sub_nonneg.mpr hpsi_bnd.2]
    rw [(hasFDerivAt_samF_avg x).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
    nlinarith [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]

lemma gradient_samP_ne_zero_of_ball (i : Fin 2) {x : SAME2}
    (hx : x ∈ Metric.ball (0 : SAME2) 1) :
    gradient (samP i) x ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  by_cases hx0 : x = 0
  · subst hx0
    have hq0 : ∀ y ∈ Metric.ball (0 : SAME2) (1 / 2), samP i y = samQ i y := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy
      have hy2 : ‖y‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg y]
      have hr0 := samPsiR_zero_of_le hy2; unfold samP samPsiIn; rw [hr0]; ring
    have hev : samP i =ᶠ[𝓝 (0 : SAME2)] samQ i :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num)) hq0
    have hg : gradient (samP i) 0 = gradient (samQ i) 0 := by simp only [gradient, hev.fderiv_eq]
    rw [hg]; intro hzero
    have hfd := (hasFDerivAt_samQ i (0 : SAME2)).fderiv
    have hval := congr_fun (congr_arg (fun L : SAME2 →L[ℝ] ℝ ↦ ⇑L) hfd) !₂[(1 : ℝ), 0]
    have hinner : ⟪gradient (samQ i) 0, !₂[(1 : ℝ), 0]⟫ = fderiv ℝ (samQ i) 0 !₂[1, 0] :=
      inner_gradient_left
    rw [hzero, inner_zero_left] at hinner; rw [← hinner] at hval
    simp only [PiLp.zero_apply, add_zero, mul_zero, add_apply, smul_apply, PiLp.proj_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] at hval
    norm_num at hval
  · by_cases hpsi : samPsiIn x = 0
    · have hpsi_der : fderiv ℝ samPsiIn x = 0 := fderiv_samPsiIn_eq_zero_of_eq_zero hx0 hpsi
      have heq_f : fderiv ℝ (samP i) x = fderiv ℝ (samQ i) x := by
        rw [(hasFDerivAt_samP_blend i x).fderiv]; simp [hpsi, hpsi_der]
      intro hzero
      have hfd_zero : fderiv ℝ (samQ i) x = 0 := by
        rw [← heq_f]; ext w
        rw [← inner_gradient_left (f := samP i) (x := x) (y := w), hzero, inner_zero_left]
        rfl
      have h0 := congr_arg (fun L : SAME2 →L[ℝ] ℝ ↦ L !₂[(1 : ℝ), 0])
        ((hasFDerivAt_samQ i x).fderiv.symm.trans hfd_zero)
      have h1 := congr_arg (fun L : SAME2 →L[ℝ] ℝ ↦ L !₂[0, (1 : ℝ)])
        ((hasFDerivAt_samQ i x).fderiv.symm.trans hfd_zero)
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, zero_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      have hs_pos : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
        Real.sqrt_pos.mpr (one_add_r2_pos x)
      have hs3 : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 := pow_pos hs_pos 3
      have ha : (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
          (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 0 = 0 := by
        have hm : (1 / 100 : ℝ) * ((1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
            (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 0) /
            Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 = 0 := by linarith
        rcases div_eq_zero_iff.mp hm with hnum | hden <;> linarith
      have hb : (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) *
            (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
          (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 1 = 0 := by
        have hm : (1 / 100 : ℝ) * ((if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) *
              (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
            (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 1) /
            Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 = 0 := by linarith
        rcases div_eq_zero_iff.mp hm with hnum | hden <;> linarith
      have hcomb : x.ofLp 0 * 1 + x.ofLp 1 * (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) = 0 := by
        split_ifs at ha hb <;> nlinarith
      have hnorm : 1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) = 0 := by
        split_ifs at ha hcomb <;> nlinarith [sq_nonneg (x.ofLp 1)]
      linarith [one_add_r2_pos x]
    · have hpsi_pos : 0 < samPsiIn x := lt_of_le_of_ne (samPsiIn_bounds x).1 (Ne.symm hpsi)
      have hr_gt : 1 / 4 < ‖x‖ ^ 2 := by
        by_contra hle; rw [samPsiIn, samPsiR_zero_of_le (not_lt.mp hle), zero_mul] at hpsi_pos
        exact lt_irrefl _ hpsi_pos
      have hc_gt : 35 / 100 < samCos x := by
        by_contra hle; rw [samPsiIn, samAngRaw_zero_of_le (not_lt.mp hle), mul_zero] at hpsi_pos
        exact lt_irrefl _ hpsi_pos
      have hpo : samPsiOut =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        have ho : IsOpen {y : SAME2 | ‖y‖ ^ 2 < 1} :=
          isOpen_lt (continuous_norm.pow 2) continuous_const
        filter_upwards [ho.mem_nhds hx1] with y hy; exact samPsiOut_zero_of_le hy.le
      have hv_eq : samV =ᶠ[𝓝 x] samUIn := by filter_upwards [hpo] with y hy; simp [samV, hy]
      have hv_ge : 1 / 12 < samV x := by
        rw [hv_eq.eq_of_nhds]; unfold samUIn
        have hexp_ge : 1 / 3 ≤ Real.exp (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by
          rw [← norm_sq_E2 x]
          have hub : Real.exp (‖x‖ ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1.le
          rw [Real.exp_neg, ← one_div]
          exact (one_div_le_one_div_of_le (Real.exp_pos _) (hub.trans exp_one_le_three)).trans'
            (by norm_num)
        have hpoly : 1 / 4 < x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + 10 * samBump x * x.ofLp 1 ^ 2 := by
          rw [← norm_sq_E2 x]; nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)]
        nlinarith [Real.exp_pos (-(x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))]
      have ⟨hq_pos, hq_lt⟩ := samQ_pos_and_lt_of_cos_gt hx0 hc_gt i
      have hpsi_bnd := samPsiIn_bounds x
      have hpos : 0 < fderiv ℝ (samP i) x x := by
        rw [(hasFDerivAt_samP_blend i x).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
        have hq_der : 0 < fderiv ℝ (samQ i) x x := by
          rw [fderiv_samQ_apply_x]; exact div_pos hq_pos (by positivity)
        have hv_der : 0 < fderiv ℝ samV x x := fderiv_samV_apply_x_pos_in hx0 hx1
        have hpsi_der : 0 ≤ fderiv ℝ samPsiIn x x := (fderiv_samPsiIn_apply_x hx0).2
        nlinarith [sub_nonneg.mpr hpsi_bnd.2]
      intro hzero
      have hinner : ⟪gradient (samP i) x, x⟫ = fderiv ℝ (samP i) x x := inner_gradient_left
      rw [hzero, inner_zero_left] at hinner; linarith

/-! ### Global Absence of Nonzero Local Minima -/

private lemma tangent_fderiv_samCos_pos {x : SAME2} (hx1 : x.ofLp 1 ≠ 0) :
    fderiv ℝ samCos x !₂[|x.ofLp 1|, -(if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1) * x.ofLp 0] =
        |x.ofLp 1| / ‖x‖ ∧
      fderiv ℝ samPsiR x !₂[|x.ofLp 1|, -(if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1) * x.ofLp 0] = 0 ∧
      fderiv ℝ samPsiOut x
        !₂[|x.ofLp 1|, -(if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1) * x.ofLp 0] = 0 ∧
      fderiv ℝ samTl x !₂[|x.ofLp 1|, -(if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1) * x.ofLp 0] = 0 := by
  have hx0_ne : x ≠ 0 := fun h ↦ hx1 (by simp [h])
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0_ne
  set sgn : ℝ := if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1
  have hsgn_mul : sgn * x.ofLp 1 = |x.ofLp 1| := by
    dsimp [sgn]; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(hasFDerivAt_samCos hx0_ne).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h1 : x.ofLp 1 ^ 2 / ‖x‖ ^ 3 * |x.ofLp 1| +
        -x.ofLp 0 * x.ofLp 1 / ‖x‖ ^ 3 * (-sgn * x.ofLp 0) =
        (|x.ofLp 1| * x.ofLp 1 ^ 2 + x.ofLp 0 ^ 2 * (sgn * x.ofLp 1)) / ‖x‖ ^ 3 := by ring
    rw [h1, hsgn_mul]
    have h2 : (|x.ofLp 1| * x.ofLp 1 ^ 2 + x.ofLp 0 ^ 2 * |x.ofLp 1|) / ‖x‖ ^ 3 =
        |x.ofLp 1| * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) / ‖x‖ ^ 3 := by ring
    rw [h2, ← norm_sq_E2 x, show ‖x‖ ^ 3 = ‖x‖ ^ 2 * ‖x‖ by ring]; field_simp [hr_pos.ne']
  · rw [(hasFDerivAt_samPsiR x).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : 2 * x.ofLp 0 * |x.ofLp 1| + 2 * x.ofLp 1 * (-sgn * x.ofLp 0) =
        2 * x.ofLp 0 * (|x.ofLp 1| - sgn * x.ofLp 1) := by ring
    rw [this, hsgn_mul, sub_self, mul_zero, mul_zero]
  · rw [(hasFDerivAt_samPsiOut x).fderiv]
    simp only [smul_apply, add_apply, PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : 2 * x.ofLp 0 * |x.ofLp 1| + 2 * x.ofLp 1 * (-sgn * x.ofLp 0) =
        2 * x.ofLp 0 * (|x.ofLp 1| - sgn * x.ofLp 1) := by ring
    rw [this, hsgn_mul, sub_self, mul_zero, mul_zero]
  · rw [(hasFDerivAt_samTl x).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have : (-(1 / 20 : ℝ) / (Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ^ 3 * x.ofLp 0) *
          |x.ofLp 1| +
        (-(1 / 20 : ℝ) / (Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ^ 3 * x.ofLp 1) *
          (-sgn * x.ofLp 0) =
        (-(1 / 20 : ℝ) / (Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2))) ^ 3 * x.ofLp 0) *
          (|x.ofLp 1| - sgn * x.ofLp 1) := by ring
    rw [this, hsgn_mul, sub_self, mul_zero]

private lemma fderiv_samF_tangent_pos_of_one_le {x : SAME2} (hx1 : 1 ≤ ‖x‖ ^ 2)
    (hc_gt : 35 / 100 < samCos x) (hc_lt : samCos x < 50 / 100) :
    ∃ u : SAME2, 0 < fderiv ℝ samF x u := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, norm_zero, zero_pow two_ne_zero] at hx1; linarith
  have hr_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx1_ne : x.ofLp 1 ≠ 0 := by
    intro h1
    have hsq : x.ofLp 0 ^ 2 = ‖x‖ ^ 2 := by rw [norm_sq_E2, h1]; ring
    have hc_abs : |samCos x| = 1 := by
      dsimp [samCos]; rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, div_pow, hsq,
        div_self (pow_ne_zero 2 hr_pos.ne'), Real.sqrt_one]
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hc_abs with h | h <;> linarith
  set sgn : ℝ := if 0 ≤ x.ofLp 1 then (1 : ℝ) else -1
  set u : SAME2 := !₂[|x.ofLp 1|, -sgn * x.ofLp 0]
  refine ⟨u, ?_⟩
  have htan := tangent_fderiv_samCos_pos hx1_ne
  change fderiv ℝ samCos x u = |x.ofLp 1| / ‖x‖ ∧ fderiv ℝ samPsiR x u = 0 ∧
    fderiv ℝ samPsiOut x u = 0 ∧ fderiv ℝ samTl x u = 0 at htan
  have hcos_pos : 0 < fderiv ℝ samCos x u := by
    rw [htan.1]; exact div_pos (abs_pos.mpr hx1_ne) hr_pos
  have hr1_eq : samPsiR x = 1 := samPsiR_one_of_ge (by linarith)
  have hpsi_der : 0 < fderiv ℝ samPsiIn x u := by
    have ha_der : 0 < fderiv ℝ samAngRaw x u := by
      rw [(fderiv_samAngRaw_of_ne hx0).fderiv]; simp only [smul_apply, smul_eq_mul]
      have hd_pos : 0 < deriv Real.smoothTransition ((samCos x - 35 / 100 : ℝ) / (15 / 100)) :=
        ODE.smoothTransition_deriv_pos_iff.mpr ⟨by linarith, by linarith⟩
      exact mul_pos (div_pos hd_pos (by norm_num)) hcos_pos
    have hr_fd := (hasFDerivAt_samPsiR x).congr_fderiv (hasFDerivAt_samPsiR x).fderiv.symm
    have ha_fd := (fderiv_samAngRaw_of_ne hx0).congr_fderiv (fderiv_samAngRaw_of_ne hx0).fderiv.symm
    have hmul : HasFDerivAt samPsiIn
        (samPsiR x • fderiv ℝ samAngRaw x + samAngRaw x • fderiv ℝ samPsiR x) x := hr_fd.mul ha_fd
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hr1_eq, one_mul, htan.2.1, mul_zero, add_zero]
    exact ha_der
  have hv_der : fderiv ℝ samV x u = 0 := by
    have ho : IsOpen {y : SAME2 | samCos y < 53 / 100 ∧ 1 / 8 < ‖y‖ ^ 2} := by
      have ho1 : IsOpen {y : SAME2 | 1 / 8 < ‖y‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      exact isOpen_iff_mem_nhds.mpr fun y hy ↦ by
        have h2 : {z : SAME2 | 1 / 8 < ‖z‖ ^ 2} ∈ 𝓝 y := ho1.mem_nhds hy.2
        have hc_at : ContinuousAt samCos y :=
          (contDiffOn_samCos.continuousOn.continuousWithinAt hy.2).continuousAt h2
        exact (hc_at.eventually (gt_mem_nhds hy.1)).and h2
    let fExp : SAME2 → ℝ :=
      fun y ↦ (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) * Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))
    let fRad : SAME2 → ℝ := fun y ↦ (1 - samPsiOut y) * fExp y + samPsiOut y * samTl y
    have hv_rad : samV =ᶠ[𝓝 x] fRad := by
      filter_upwards [ho.mem_nhds ⟨by linarith, by linarith⟩] with y hy
      simp [samV, samUIn, samBump_zero_of_le hy.1.le, fRad, fExp]
    rw [hv_rad.fderiv_eq]
    have hr2_u : fderiv ℝ (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) x u = 0 := by
      rw [(hasFDerivAt_samR2 x).fderiv]
      simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, u, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsgn_mul : sgn * x.ofLp 1 = |x.ofLp 1| := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
      have : 2 * x.ofLp 0 * |x.ofLp 1| + 2 * x.ofLp 1 * (-sgn * x.ofLp 0) =
          2 * x.ofLp 0 * (|x.ofLp 1| - sgn * x.ofLp 1) := by ring
      rw [this, hsgn_mul, sub_self, mul_zero]
    let gExp : SAME2 → ℝ := fun y ↦ Real.exp (-(y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2))
    have hexp_fd : HasFDerivAt gExp
        ((-gExp x) • fderiv ℝ (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) x) x := by
      have hg := ((hasFDerivAt_samR2 x).neg.exp).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ rfl)
      refine hg.congr_fderiv ?_
      ext w; simp only [Pi.neg_apply, neg_apply, smul_apply, smul_eq_mul,
        ← (hasFDerivAt_samR2 x).fderiv, gExp]; ring
    have hur_fd : HasFDerivAt fExp
        ((x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) • fderiv ℝ gExp x +
          gExp x • fderiv ℝ (fun y : SAME2 ↦ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) x) x :=
      ((hasFDerivAt_samR2 x).congr_fderiv (hasFDerivAt_samR2 x).fderiv.symm).mul
        (hexp_fd.congr_fderiv hexp_fd.fderiv.symm)
    have hexp_u : fderiv ℝ gExp x u = 0 := by
      rw [hexp_fd.fderiv]; simp only [smul_apply, smul_eq_mul, hr2_u, mul_zero]
    have hur_u : fderiv ℝ fExp x u = 0 := by
      rw [hur_fd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, hr2_u, hexp_u, mul_zero,
        add_zero]
    have hpo_fd := (hasFDerivAt_samPsiOut x).congr_fderiv (hasFDerivAt_samPsiOut x).fderiv.symm
    have htl_fd := (hasFDerivAt_samTl x).congr_fderiv (hasFDerivAt_samTl x).fderiv.symm
    have hur_fd' := hur_fd.congr_fderiv hur_fd.fderiv.symm
    have hv_fd : HasFDerivAt fRad
        (((1 - samPsiOut x) • fderiv ℝ fExp x + fExp x • (-fderiv ℝ samPsiOut x)) +
          (samPsiOut x • fderiv ℝ samTl x + samTl x • fderiv ℝ samPsiOut x)) x := by
      have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub hpo_fd).mul hur_fd'
      have h2 := hpo_fd.mul htl_fd
      refine ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ rfl)).congr_fderiv ?_
      ext w; simp only [add_apply, smul_apply, Pi.sub_apply, neg_apply, zero_sub, smul_eq_mul]
    rw [hv_fd.fderiv]
    simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, hur_u, htan.2.2.1, htan.2.2.2,
      neg_zero, mul_zero, add_zero]
  have hv_ge : 1 / 20 < samV x := by
    have hv_eq_rad : samV x =
        (1 - samPsiOut x) * (‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2)) + samPsiOut x * samTl x := by
      unfold samV samUIn
      rw [samBump_zero_of_le (by linarith), mul_zero, zero_mul, add_zero, ← norm_sq_E2 x]
    rw [hv_eq_rad]; have hpo := samPsiOut_bounds x
    have htl_ge : 1 / 20 < samTl x := by
      dsimp [samTl]; have : 0 < 1 / Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) := by positivity
      linarith
    by_cases h18 : ‖x‖ ^ 2 ≤ 180 / 100
    · have hu_ge : samTl x + 1 / 10 ≤ ‖x‖ ^ 2 * Real.exp (-‖x‖ ^ 2) := by
        have h0 := samUIn_ge_of_one_le hx1 h18; unfold samUIn at h0
        rw [samBump_zero_of_le (by linarith), mul_zero, zero_mul, add_zero, ← norm_sq_E2 x] at h0
        linarith
      nlinarith
    · rw [samPsiOut_one_of_ge (by linarith), sub_self, zero_mul, zero_add, one_mul]; exact htl_ge
  have hs_pos : 0 < Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) :=
    Real.sqrt_pos.mpr (one_add_r2_pos x)
  have hq_u : ∀ i : Fin 2, 0 < fderiv ℝ (samQ i) x u := fun i ↦ by
    rw [(hasFDerivAt_samQ i x).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul, u, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hsgn_mul : sgn * x.ofLp 1 = |x.ofLp 1| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have halg : (1 / 100 : ℝ) * ((1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
          (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 0) /
          Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 * |x.ofLp 1| +
        (1 / 100 : ℝ) * ((if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) *
          (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) -
          (x.ofLp 0 + (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) * x.ofLp 1) /
          Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 * (-sgn * x.ofLp 0) =
        (1 / 100 : ℝ) * (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) *
          (|x.ofLp 1| - (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * sgn * x.ofLp 0) /
          Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 := by
      have : x.ofLp 0 * |x.ofLp 1| + x.ofLp 1 * (-sgn * x.ofLp 0) =
          x.ofLp 0 * (|x.ofLp 1| - sgn * x.ofLp 1) := by ring
      have hz : x.ofLp 0 * |x.ofLp 1| + x.ofLp 1 * (-sgn * x.ofLp 0) = 0 := by
        rw [this, hsgn_mul, sub_self, mul_zero]
      linear_combination -(1 / 100 : ℝ) * (x.ofLp 0 +
        (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * x.ofLp 1) /
        Real.sqrt (1 + (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)) ^ 3 * hz
    rw [halg]
    have hx0_lt : x.ofLp 0 < (50 / 100 : ℝ) * ‖x‖ := (div_lt_iff₀ hr_pos).mp hc_lt
    have h0_nn : 0 ≤ x.ofLp 0 := by have := (lt_div_iff₀ hr_pos).mp hc_gt; nlinarith [norm_nonneg x]
    have hx1_ge_sq : (3 / 4 : ℝ) * ‖x‖ ^ 2 < x.ofLp 1 ^ 2 := by
      have hx0_sq : x.ofLp 0 ^ 2 < (1 / 4 : ℝ) * ‖x‖ ^ 2 := by nlinarith
      rw [norm_sq_E2] at hx0_sq ⊢; linarith
    have hterm : (3 / 10 : ℝ) * x.ofLp 0 < |x.ofLp 1| := by
      have hsq : ((3 / 10 : ℝ) * x.ofLp 0) ^ 2 < |x.ofLp 1| ^ 2 := by rw [sq_abs]; nlinarith
      nlinarith [abs_nonneg (x.ofLp 1)]
    have hpos_br : 0 < |x.ofLp 1| -
        (if i = 0 then (3 / 10 : ℝ) else -(3 / 10)) * sgn * x.ofLp 0 := by
      dsimp [sgn]; split_ifs <;> linarith
    exact div_pos (mul_pos (mul_pos (by norm_num) (one_add_r2_pos x)) hpos_br) (pow_pos hs_pos 3)
  have hpsi_bnd := samPsiIn_bounds x
  have hp : ∀ i : Fin 2, 0 < samP i x ∧ 0 < fderiv ℝ (samP i) x u := fun i ↦ by
    have ⟨hq_pos, hq_lt⟩ := samQ_pos_and_lt_of_cos_gt hx0 hc_gt i
    refine ⟨by dsimp [samP]; nlinarith, ?_⟩
    rw [(hasFDerivAt_samP_blend i x).fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hv_der, mul_zero, add_zero]
    nlinarith [hq_u i, hpsi_bnd.2, hq_lt, hv_ge, hpsi_der]
  rw [(hasFDerivAt_samF_avg x).fderiv]; simp only [add_apply, smul_apply, smul_eq_mul]
  nlinarith [(hp 0).1, (hp 0).2, (hp 1).1, (hp 1).2]

private lemma not_isLocalMin_of_fderiv_ne_zero {f : SAME2 → ℝ} {x v : SAME2}
    (hdiff : DifferentiableAt ℝ f x) (hv : fderiv ℝ f x v ≠ 0) :
    ¬ IsLocalMin f x := by
  intro hmin
  have h0 := hmin.hasFDerivAt_eq_zero hdiff.hasFDerivAt
  rw [h0, zero_apply] at hv; exact hv rfl

lemma isLocalMin_samF_iff (x : SAME2) : IsLocalMin samF x ↔ x = 0 := by
  constructor
  · intro hmin; by_contra hx0
    have hdiff : DifferentiableAt ℝ samF x := contDiff_samF.differentiable (by decide) x
    rcases lt_trichotomy (‖x‖ ^ 2) 1 with hr_lt | hr_eq | hr_gt
    · exact not_isLocalMin_of_fderiv_ne_zero hdiff (fderiv_samF_apply_x_pos_in hx0 hr_lt).ne' hmin
    · rcases le_or_gt (samCos x) (35 / 100) with hc_le | hc_gt
      · have hpsi : samPsiIn x = 0 := by simp [samPsiIn, samAngRaw_zero_of_le hc_le]
        exact not_isLocalMin_of_fderiv_ne_zero hdiff
          (fderiv_samF_apply_x_of_psiIn_zero hx0 hpsi).2.ne' hmin
      · rcases lt_or_ge (samCos x) (50 / 100) with hc_lt | hc_ge
        · obtain ⟨u, hu⟩ := fderiv_samF_tangent_pos_of_one_le hr_eq.ge hc_gt hc_lt
          exact not_isLocalMin_of_fderiv_ne_zero hdiff hu.ne' hmin
        · have hmem_nhds : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), samF x ≤ samF ((1 + t) • x) := by
            have hcont : ContinuousAt (fun t : ℝ ↦ ((1 + t) • x : SAME2)) 0 :=
              ((continuous_const.add continuous_id).smul continuous_const).continuousAt
            have ht0 : Tendsto (fun t : ℝ ↦ ((1 + t) • x : SAME2)) (𝓝[>] 0) (𝓝 x) := by
              simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
            exact ht0.eventually hmin
          have hlt_small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
              0 < t ∧ t < 1 / 4 ∧ samF ((1 + t) • x) < samF x := by
            filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with t ht
            refine ⟨ht.1, ht.2, ?_⟩
            have h1t_sq : 1 < (1 + t) ^ 2 := by nlinarith [ht.1]
            have hx_n1 : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
            have hnorm_t : ‖(1 + t) • x‖ = (1 + t) * ‖x‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
            have hnsq_t : ‖(1 + t) • x‖ ^ 2 = (1 + t) ^ 2 := by
              rw [hnorm_t, mul_pow, hr_eq, mul_one]
            have hcos_t : samCos ((1 + t) • x) = samCos x := by
              dsimp [samCos]; rw [hnorm_t, hx_n1, mul_one]
              rw [mul_div_cancel_left₀ _ (by linarith [ht.1] : 1 + t ≠ 0), div_one]
            have hpsi_x : samPsiIn x = 1 := samPsiIn_one_of_ge (by linarith) hc_ge
            have hpsi_t : samPsiIn ((1 + t) • x) = 1 := by
              apply samPsiIn_one_of_ge (by linarith); rw [hcos_t]; exact hc_ge
            have hfx : samF x = (1 / 2 : ℝ) * samV x ^ 2 := by
              rw [samF_def, samP, samP, hpsi_x]; ring
            have hft : samF ((1 + t) • x) = (1 / 2 : ℝ) * samV ((1 + t) • x) ^ 2 := by
              rw [samF_def, samP, samP, hpsi_t]; ring
            have hbump_t : samBump ((1 + t) • x) = samBump x := by
              dsimp [samBump, samBumpRaw]
              rw [samPsiR_one_of_ge (by linarith), samPsiR_one_of_ge (by linarith), hcos_t]
            have hs_gt : (1 + t) ^ 2 * Real.exp (-(1 + t) ^ 2) < 1 * Real.exp (-1) := by
              have hmono : StrictAntiOn (fun s : ℝ ↦ s * Real.exp (-s)) (Ici 1) := by
                have hd0 : DifferentiableOn ℝ (fun u : ℝ ↦ u * Real.exp (-u)) (interior (Ici 1)) :=
                  (differentiable_id.mul differentiable_id.neg.exp).differentiableOn.mono
                    interior_subset
                refine strictAntiOn_of_deriv_neg (convex_Ici 1)
                  (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn ?_
                rw [interior_Ici]; intro s hs
                have hd : HasDerivAt (fun u : ℝ ↦ u * Real.exp (-u)) ((1 - s) * Real.exp (-s)) s :=
                  ((hasDerivAt_id' s).mul (hasDerivAt_id' s).neg.exp).congr_deriv (by
                    simp only [Pi.neg_apply]; ring)
                rw [hd.deriv]
                exact mul_neg_of_neg_of_pos (by linarith [show (1 : ℝ) < s from hs])
                  (Real.exp_pos _)
              exact hmono (by norm_num : (1 : ℝ) ∈ Ici 1) h1t_sq.le h1t_sq
            have hu_lt : samUIn ((1 + t) • x) < samUIn x := by
              dsimp [samUIn]
              have hr_t : ((1 + t) * x.ofLp 0) ^ 2 + ((1 + t) * x.ofLp 1) ^ 2 = (1 + t) ^ 2 := by
                have := norm_sq_E2 x; rw [hr_eq] at this; linear_combination (1 + t) ^ 2 * this.symm
              rw [hr_t, hbump_t, ← norm_sq_E2 x, hr_eq]
              have hfac1 : (1 + t) ^ 2 + 10 * samBump x * ((1 + t) * x.ofLp 1) ^ 2 =
                  (1 + t) ^ 2 * (1 + 10 * samBump x * x.ofLp 1 ^ 2) := by ring
              have hfac2 : 1 + 10 * samBump x * x.ofLp 1 ^ 2 =
                  1 * (1 + 10 * samBump x * x.ofLp 1 ^ 2) := by ring
              rw [hfac1, hfac2]
              have hc_pos : 0 < 1 + 10 * samBump x * x.ofLp 1 ^ 2 := by
                nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)]
              nlinarith [hc_pos]
            have htl_lt : samTl ((1 + t) • x) < samUIn ((1 + t) • x) := by
              have hle_b : ‖(1 + t) • x‖ ^ 2 ≤ 180 / 100 := by
                rw [hnsq_t]; nlinarith [ht.1, ht.2]
              linarith [samUIn_ge_of_one_le (hnsq_t ▸ h1t_sq.le) hle_b]
            have hpo_t := samPsiOut_bounds ((1 + t) • x)
            have hv_t_le : samV ((1 + t) • x) ≤ samUIn ((1 + t) • x) := by
              dsimp [samV]; nlinarith [hpo_t.1, hpo_t.2]
            have hv_pos : 0 ≤ samV ((1 + t) • x) := by
              have htl_pos : 0 < samTl ((1 + t) • x) := by dsimp [samTl]; positivity
              unfold samV; nlinarith [hpo_t.1, hpo_t.2]
            have hvt_lt : samV ((1 + t) • x) < samV x := by
              conv_rhs => rw [samV, samPsiOut_zero_of_le hr_eq.le]
              nlinarith
            rw [hft, hfx]; nlinarith
          rcases (hmem_nhds.and hlt_small).exists with ⟨t, hle, _, _, hlt⟩; linarith
    · rcases le_or_gt (samCos x) (35 / 100) with hc_le | hc_gt
      · have hpsi : samPsiIn x = 0 := by simp [samPsiIn, samAngRaw_zero_of_le hc_le]
        exact not_isLocalMin_of_fderiv_ne_zero hdiff
          (fderiv_samF_apply_x_of_psiIn_zero hx0 hpsi).2.ne' hmin
      · rcases lt_or_ge (samCos x) (50 / 100) with hc_lt | hc_ge
        · obtain ⟨u, hu⟩ := fderiv_samF_tangent_pos_of_one_le hr_gt.le hc_gt hc_lt
          exact not_isLocalMin_of_fderiv_ne_zero hdiff hu.ne' hmin
        · have hpsi : samPsiIn x = 1 := samPsiIn_one_of_ge (by linarith) hc_ge
          have hpsi_der := fderiv_samPsiIn_eq_zero_of_eq_one hx0 hpsi
          have hp_val : ∀ i : Fin 2, samP i x = samV x := fun i ↦ by simp [samP, hpsi]
          have hp_der : ∀ i : Fin 2, fderiv ℝ (samP i) x x = fderiv ℝ samV x x := fun i ↦ by
            rw [(hasFDerivAt_samP_blend i x).fderiv]; simp [hpsi, hpsi_der]
          have hv_pos : 0 < samV x := by
            have htl_pos : 0 < samTl x := by dsimp [samTl]; positivity
            have hu_pos : 0 < samUIn x := by
              dsimp [samUIn]; rw [← norm_sq_E2 x]
              exact mul_pos (by nlinarith [(samBump_bounds x).1, sq_nonneg (x.ofLp 1)])
                (Real.exp_pos _)
            have hpo := samPsiOut_bounds x
            unfold samV
            by_cases h0 : samPsiOut x = 0
            · rw [h0]; linarith
            · have hpos : 0 < samPsiOut x := lt_of_le_of_ne hpo.1 (Ne.symm h0)
              linarith [mul_nonneg (sub_nonneg.mpr hpo.2) hu_pos.le, mul_pos hpos htl_pos]
          have hf_neg : fderiv ℝ samF x x < 0 := by
            rw [(hasFDerivAt_samF_avg x).fderiv]
            simp only [add_apply, smul_apply, smul_eq_mul, hp_val, hp_der]
            nlinarith [(fderiv_samV_apply_x_neg_out hr_gt).1]
          exact not_isLocalMin_of_fderiv_ne_zero hdiff hf_neg.ne hmin
  · rintro rfl; refine Filter.Eventually.of_forall fun y ↦ ?_; rw [samF_zero]; exact samF_nonneg y

end WarmupSAMModelDefs

end Papers.arxiv_2305_15659

end
