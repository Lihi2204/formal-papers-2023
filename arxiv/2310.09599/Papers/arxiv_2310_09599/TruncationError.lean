module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingyin Zhang, Hongfei Fu, "An efficient
   two-grid fourth-order compact difference scheme with variable-step BDF2 method for the
   semilinear parabolic equation", arXiv:2310.09599, https://arxiv.org/abs/2310.09599, DOI:
   https://doi.org/10.1051/m2an/2024008. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.VariableBDF2
public import Papers.arxiv_2310_09599.GridSpectral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic

/-!
# Cut-Off Nonlinearity, Regularity, and Local Truncation Error Bounds (`arXiv:2310.09599`)

Formalization of the local $C^2$ nonlinearity condition (`\eqref{Regu:Bihar:e1}`), the globally
Lipschitz cut-off nonlinearity `\bar{f}` (`\eqref{f_cut}`), the second-order Taylor remainder for
Newton linearization (used in Theorem `thm:Conver_Fine`), the variable-step temporal mesh and
exact PDE regularity assumptions (`\eqref{Model:Bihar}`–`\eqref{Bound:Bihar}`,
`\eqref{Regu:Bihar}`), the fourth-order compact spatial truncation error, and the full residual
identities and discrete $L^2$ truncation error bounds (`\eqref{Non_eq_1}`, `\eqref{Trun_err_t}`,
`\eqref{Trun_err_s}`) for both Dirichlet and periodic compact difference schemes.

Note on sign convention: the source display immediately following `\eqref{Non_eq_1}` writes
`(R_t^n) = \mathcal{A}_h (u_t - \mathcal{D}_2 U^n)` and
`(R_s^n) = -c \mathcal{A}_h \Delta u + c \Lambda_h U^n`, which is the negation of the residual
appearing with a `+` sign in `\eqref{Non_eq_1}`, `\eqref{EE:non_e1}`, and `\eqref{EE:TG_e1}`.
We define `truncErrT` and `truncErrS` with the algebraically consistent sign so that
`\eqref{Non_eq_1}` holds identically while leaving all norm bounds `\eqref{Trun_err_t}`–
`\eqref{Trun_err_s}` unchanged.
-/

public section

namespace Papers.arxiv_2310_09599

open scoped BigOperators
open NumericalAnalysis.VariableBDF2

/-! ### 1. Local $C^2$ Condition, Cut-Off Nonlinearity `\bar{f}`, and Newton Taylor Remainder -/

section CutoffNonlinearity

/-- Local $C^2$ regularity and derivative bound (`\eqref{Regu:Bihar:e1}`) on
`B_\delta = [m - \delta, M + \delta]`: `f` is $C^2$ at every point of `B_\delta` and
`|f(w)| + |f'(w)| + |f''(w)| \le K_f` for all `w \in B_\delta`. -/
def HasLocalC2Bound (f : ℝ → ℝ) (m M δ Kf : ℝ) : Prop :=
  (∀ w ∈ Set.Icc (m - δ) (M + δ), ContDiffAt ℝ 2 f w) ∧
    ∀ w ∈ Set.Icc (m - δ) (M + δ),
      |f w| + |deriv f w| + |iteratedDeriv 2 f w| ≤ Kf

theorem hasLocalC2Bound_iff (f : ℝ → ℝ) (m M δ Kf : ℝ) : HasLocalC2Bound f m M δ Kf ↔
    (∀ w ∈ Set.Icc (m - δ) (M + δ), ContDiffAt ℝ 2 f w) ∧
      ∀ w ∈ Set.Icc (m - δ) (M + δ),
        |f w| + |deriv f w| + |iteratedDeriv 2 f w| ≤ Kf := Iff.rfl

theorem HasLocalC2Bound.contDiffAt {f : ℝ → ℝ} {m M δ Kf w : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hw : w ∈ Set.Icc (m - δ) (M + δ)) :
    ContDiffAt ℝ 2 f w := hf.1 w hw

theorem HasLocalC2Bound.contDiffOn {f : ℝ → ℝ} {m M δ Kf : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) :
    ContDiffOn ℝ 2 f (Set.Icc (m - δ) (M + δ)) :=
  fun w hw ↦ (hf.1 w hw).contDiffWithinAt

theorem HasLocalC2Bound.differentiableAt {f : ℝ → ℝ} {m M δ Kf w : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hw : w ∈ Set.Icc (m - δ) (M + δ)) :
    DifferentiableAt ℝ f w := (hf.1 w hw).differentiableAt (by norm_num)

theorem HasLocalC2Bound.abs_le {f : ℝ → ℝ} {m M δ Kf w : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hw : w ∈ Set.Icc (m - δ) (M + δ)) :
    |f w| ≤ Kf := by
  linarith [hf.2 w hw, abs_nonneg (deriv f w), abs_nonneg (iteratedDeriv 2 f w)]

theorem HasLocalC2Bound.abs_deriv_le {f : ℝ → ℝ} {m M δ Kf w : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hw : w ∈ Set.Icc (m - δ) (M + δ)) :
    |deriv f w| ≤ Kf := by
  linarith [hf.2 w hw, abs_nonneg (f w), abs_nonneg (iteratedDeriv 2 f w)]

theorem HasLocalC2Bound.abs_iteratedDeriv_two_le {f : ℝ → ℝ} {m M δ Kf w : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hw : w ∈ Set.Icc (m - δ) (M + δ)) :
    |iteratedDeriv 2 f w| ≤ Kf := by
  linarith [hf.2 w hw, abs_nonneg (f w), abs_nonneg (deriv f w)]

theorem HasLocalC2Bound.nonneg {f : ℝ → ℝ} {m M δ Kf : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf) (hab : m - δ ≤ M + δ) : 0 ≤ Kf :=
  (abs_nonneg (f (m - δ))).trans (hf.abs_le ⟨le_rfl, hab⟩)

/-- Cut-off nonlinearity `\bar{f}` (`\eqref{f_cut}`), constant outside `[a, b]`. -/
noncomputable def cutoffFun (f : ℝ → ℝ) (a b : ℝ) (w : ℝ) : ℝ :=
  if w < a then f a else if b < w then f b else f w

theorem cutoffFun_def (f : ℝ → ℝ) (a b : ℝ) :
    cutoffFun f a b = fun w ↦ if w < a then f a else if b < w then f b else f w := by
  unfold cutoffFun; rfl

@[simp, grind =] theorem cutoffFun_apply (f : ℝ → ℝ) (a b w : ℝ) :
    cutoffFun f a b w = if w < a then f a else if b < w then f b else f w := by
  rw [cutoffFun_def]

theorem cutoffFun_eq_of_mem_Icc {f : ℝ → ℝ} {a b w : ℝ} (hw : w ∈ Set.Icc a b) :
    cutoffFun f a b w = f w := by
  simp only [cutoffFun_apply, not_lt.mpr hw.1, not_lt.mpr hw.2, ↓reduceIte]

theorem cutoffFun_eq_clamp {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    cutoffFun f a b w = f (max a (min b w)) := by
  rw [cutoffFun_apply]
  split_ifs with h1 h2
  · rw [min_eq_right (le_trans h1.le hab), max_eq_left h1.le]
  · rw [min_eq_left h2.le, max_eq_right hab]
  · push Not at h1 h2; rw [min_eq_right h2, max_eq_right h1]

private lemma clamp_mem_Icc {a b : ℝ} (hab : a ≤ b) (w : ℝ) :
    max a (min b w) ∈ Set.Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

private lemma abs_clamp_sub_le (a b x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have hmin : |min b x - min b y| ≤ |x - y| := by
    rcases le_total b x with hbx | hbx <;> rcases le_total b y with hby | hby <;>
      simp only [min_eq_left, min_eq_right, hbx, hby, sub_self, abs_zero, abs_nonneg, le_rfl]
    · rw [abs_le]; exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · rw [abs_le]; exact ⟨by linarith [neg_abs_le (x - y)], by linarith [abs_nonneg (x - y)]⟩
  have hmax : |max a (min b x) - max a (min b y)| ≤ |min b x - min b y| := by
    rw [max_comm a, max_comm a]; exact abs_max_sub_max_le_abs (min b x) (min b y) a
  exact hmax.trans hmin

private lemma abs_sub_le_of_contDiffOn_Icc {f : ℝ → ℝ} {a b Kf p q : ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hKf : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ Kf)
    (hp : p ∈ Set.Icc a b) (hq : q ∈ Set.Icc a b) :
    |f p - f q| ≤ Kf * |p - q| := by
  suffices hle : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      |f v - f u| ≤ Kf * |v - u| by
    rcases le_total p q with h | h
    · rw [abs_sub_comm (f p), abs_sub_comm p]; exact hle p q hp hq h
    · exact hle q p hq hp h
  intro u v hu hv huv
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  · have hcont : ContinuousOn f (Set.Icc u v) :=
      hf.continuousOn.mono (Set.Icc_subset_Icc hu.1 hv.2)
    have hdiff : DifferentiableOn ℝ f (Set.Ioo u v) := fun z hz ↦
      ((hf.differentiableOn (by norm_num) z
        ⟨hu.1.trans hz.1.le, hz.2.le.trans hv.2⟩).differentiableAt
        (Icc_mem_nhds (hu.1.trans_lt hz.1) (hz.2.trans_le hv.2))).differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ⟩ := exists_deriv_eq_slope f hlt hcont hdiff
    have hdiff_eq : f v - f u = deriv f ξ * (v - u) := by
      have hne : v - u ≠ 0 := sub_ne_zero.mpr hlt.ne'
      rw [hξ, div_mul_cancel₀ _ hne]
    rw [hdiff_eq, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (hKf ξ ⟨hu.1.trans hξ_mem.1.le, hξ_mem.2.le.trans hv.2⟩) (abs_nonneg _)

/-- Global Lipschitz bound for `\bar{f}` (`\eqref{f_cut}`) with Lipschitz constant `K_f`. -/
theorem cutoffFun_lipschitz {f : ℝ → ℝ} {a b Kf : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hKf : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ Kf) (x y : ℝ) :
    |cutoffFun f a b x - cutoffFun f a b y| ≤ Kf * |x - y| := by
  have hKf_nn : 0 ≤ Kf := (abs_nonneg (deriv f a)).trans (hKf a ⟨le_rfl, hab⟩)
  rw [cutoffFun_eq_clamp hab x, cutoffFun_eq_clamp hab y]
  exact (abs_sub_le_of_contDiffOn_Icc hf hKf (clamp_mem_Icc hab x) (clamp_mem_Icc hab y)).trans
    (mul_le_mul_of_nonneg_left (abs_clamp_sub_le a b x y) hKf_nn)

theorem HasLocalC2Bound.cutoffFun_lipschitz {f : ℝ → ℝ} {m M δ Kf : ℝ} (hab : m - δ ≤ M + δ)
    (hf : HasLocalC2Bound f m M δ Kf) (x y : ℝ) :
    |cutoffFun f (m - δ) (M + δ) x - cutoffFun f (m - δ) (M + δ) y| ≤ Kf * |x - y| :=
  Papers.arxiv_2310_09599.cutoffFun_lipschitz hab hf.contDiffOn
    (fun _ hw ↦ hf.abs_deriv_le hw) x y

/-- Global continuity of the cut-off nonlinearity `\bar{f}`. -/
theorem continuous_cutoffFun {f : ℝ → ℝ} {a b Kf : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (hKf : ∀ w ∈ Set.Icc a b, |deriv f w| ≤ Kf) :
    Continuous (cutoffFun f a b) := by
  have hKf_nn : 0 ≤ Kf := (abs_nonneg (deriv f a)).trans (hKf a ⟨le_rfl, hab⟩)
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (Kf + 1), by positivity, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  calc |cutoffFun f a b y - cutoffFun f a b x|
      ≤ Kf * |y - x| := cutoffFun_lipschitz hab hf hKf y x
    _ ≤ (Kf + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    _ < (Kf + 1) * (ε / (Kf + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

theorem HasLocalC2Bound.continuous_cutoffFun {f : ℝ → ℝ} {m M δ Kf : ℝ} (hab : m - δ ≤ M + δ)
    (hf : HasLocalC2Bound f m M δ Kf) : Continuous (cutoffFun f (m - δ) (M + δ)) :=
  Papers.arxiv_2310_09599.continuous_cutoffFun hab hf.contDiffOn
    (fun _ hw ↦ hf.abs_deriv_le hw)

/-- Second-order Taylor remainder for Newton linearization on `B_\delta` (used in
Theorem `thm:Conver_Fine`):
`|f(u) - (f(v) + f'(v) (u - v))| \le (K_f / 2) (u - v)^2`. -/
theorem taylor_linear_remainder_le {f : ℝ → ℝ} {m M δ Kf u v : ℝ}
    (hf : HasLocalC2Bound f m M δ Kf)
    (hu : u ∈ Set.Icc (m - δ) (M + δ)) (hv : v ∈ Set.Icc (m - δ) (M + δ)) :
    |f u - (f v + deriv f v * (u - v))| ≤ (Kf / 2) * (u - v) ^ 2 := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · have hne : v ≠ u := huv.symm
    have hsub : Set.uIcc v u ⊆ Set.Icc (m - δ) (M + δ) := Set.uIcc_subset_Icc hv hu
    obtain ⟨ξ, hξ_mem, hξ⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      (hf.contDiffOn.mono hsub)
    have hderiv : derivWithin f (Set.uIcc v u) v = deriv f v :=
      (hf.differentiableAt hv).hasDerivAt.hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hne v Set.left_mem_uIcc)
    have htay : taylorWithinEval f 1 (Set.uIcc v u) v u = f v + deriv f v * (u - v) := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
      simp only [zero_add, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
        pow_zero, pow_one, smul_eq_mul, iteratedDerivWithin_zero, iteratedDerivWithin_one, hderiv]
      ring
    rw [htay] at hξ
    have hfac : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hξ, hfac, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |(u - v) ^ (1 + 1)| = (u - v) ^ 2 by rw [abs_of_nonneg (sq_nonneg _)]]
    have hξ_bound : |iteratedDeriv 2 f ξ| ≤ Kf :=
      hf.abs_iteratedDeriv_two_le (hsub (Set.Ioo_subset_Icc_self hξ_mem))
    nlinarith [sq_nonneg (u - v)]

end CutoffNonlinearity

/-! ### 2. Temporal Mesh, Step Ratios, Spatial Sampling, and `bdf2Diff` Commutation -/

section MeshAndSampling

variable {Nx Ny : ℕ}

/-- Sample a two-variable continuous function `\varphi(x, y)` onto the grid
`(x_i, y_j) = (i h_x, j h_y)`. -/
noncomputable def sampleGrid (Lx Ly : ℝ) (Nx Ny : ℕ) (φ : ℝ → ℝ → ℝ) : GridFun Nx Ny :=
  fun p ↦ φ (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1)

theorem sampleGrid_def (Lx Ly : ℝ) (Nx Ny : ℕ) (φ : ℝ → ℝ → ℝ) :
    sampleGrid Lx Ly Nx Ny φ =
      fun p ↦ φ (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) := by
  unfold sampleGrid; rfl

@[simp, grind =] theorem sampleGrid_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (φ : ℝ → ℝ → ℝ)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    sampleGrid Lx Ly Nx Ny φ p = φ (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) := by
  rw [sampleGrid_def]

theorem gridCoord_mem_Icc {L : ℝ} {N : ℕ} (hL : 0 ≤ L) (hN : 1 ≤ N) (i : Fin (N + 1)) :
    gridCoord L N i.1 ∈ Set.Icc 0 L := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi : (i.1 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  rw [gridCoord_def, gridStep_def]
  refine ⟨by positivity, ?_⟩
  calc (i.1 : ℝ) * (L / (N : ℝ)) ≤ (N : ℝ) * (L / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hi (div_nonneg hL hNpos.le)
    _ = L := mul_div_cancel₀ L hNpos.ne'

theorem isPeriodicGrid_sampleGrid {Lx Ly : ℝ} {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    {φ : ℝ → ℝ → ℝ} (hx : ∀ x y, φ (x + Lx) y = φ x y) (hy : ∀ x y, φ x (y + Ly) = φ x y) :
    IsPeriodicGrid (sampleGrid Lx Ly Nx Ny φ) := by
  rw [isPeriodicGrid_iff]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · simp only [sampleGrid_apply, Fin.val_zero, Fin.val_last, gridCoord_zero,
      gridCoord_last (by omega : Nx ≠ 0)]
    simpa only [zero_add] using (hx 0 (gridCoord Ly Ny j.1)).symm
  · simp only [sampleGrid_apply, Fin.val_zero, Fin.val_last, gridCoord_zero,
      gridCoord_last (by omega : Ny ≠ 0)]
    simpa only [zero_add] using (hy (gridCoord Lx Nx i.1) 0).symm

/-- Nonuniform temporal mesh `0 = t_0 < t_1 < \cdots < t_N = T` with positive steps
`\tau_k = t_k - t_{k-1}` for `1 \le k \le N`. -/
def IsTimeMesh (t τ : ℕ → ℝ) (N : ℕ) (T : ℝ) : Prop :=
  t 0 = 0 ∧ t N = T ∧ ∀ k ∈ Finset.Icc 1 N, 0 < τ k ∧ t k - t (k - 1) = τ k

theorem isTimeMesh_iff (t τ : ℕ → ℝ) (N : ℕ) (T : ℝ) : IsTimeMesh t τ N T ↔
    t 0 = 0 ∧ t N = T ∧ ∀ k ∈ Finset.Icc 1 N, 0 < τ k ∧ t k - t (k - 1) = τ k := Iff.rfl

theorem IsTimeMesh.tau_pos {t τ : ℕ → ℝ} {N k : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hk : k ∈ Finset.Icc 1 N) : 0 < τ k := (hmesh.2.2 k hk).1

theorem IsTimeMesh.step_eq {t τ : ℕ → ℝ} {N k : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hk : k ∈ Finset.Icc 1 N) : t k - t (k - 1) = τ k :=
  (hmesh.2.2 k hk).2

theorem IsTimeMesh.sum_tau_eq {t τ : ℕ → ℝ} {N : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) : ∀ {n : ℕ}, n ≤ N → ∑ k ∈ Finset.Icc 1 n, τ k = t n := by
  intro n
  induction n with
  | zero => intro _; simp [hmesh.1]
  | succ m ih =>
    intro hm
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs := hmesh.step_eq (Finset.mem_Icc.mpr ⟨by omega, hm⟩)
    simp only [Nat.add_sub_cancel] at hs
    rw [hsplit, Finset.sum_insert (by simp), ih (by omega)]
    linarith

theorem IsTimeMesh.sum_tau_eq_T {t τ : ℕ → ℝ} {N : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) : ∑ k ∈ Finset.Icc 1 N, τ k = T :=
  (hmesh.sum_tau_eq le_rfl).trans hmesh.2.1

theorem IsTimeMesh.mono {t τ : ℕ → ℝ} {N : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) {j k : ℕ} (hjk : j ≤ k) (hkN : k ≤ N) : t j ≤ t k := by
  rw [← hmesh.sum_tau_eq (hjk.trans hkN), ← hmesh.sum_tau_eq hkN]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjk)
    fun m hm _ ↦ (hmesh.tau_pos (Finset.Icc_subset_Icc_right hkN hm)).le

theorem IsTimeMesh.mem_Icc {t τ : ℕ → ℝ} {N k : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hk : k ≤ N) : t k ∈ Set.Icc 0 T :=
  ⟨hmesh.1 ▸ hmesh.mono (Nat.zero_le k) hk, hmesh.2.1 ▸ hmesh.mono hk le_rfl⟩

theorem IsTimeMesh.T_pos {t τ : ℕ → ℝ} {N : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hN : 1 ≤ N) : 0 < T := by
  have h1 : 0 < t 1 := by
    have h := hmesh.step_eq (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    have hp := hmesh.tau_pos (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)
    linarith [hmesh.1]
  exact h1.trans_le (hmesh.2.1 ▸ hmesh.mono hN le_rfl)

/-- Maximum temporal step size `\tau := \max_{1 \le k \le N} \tau_k` (and `0` when `N = 0`). -/
noncomputable def maxStep (τ : ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : 1 ≤ N then (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr h) τ else 0

theorem maxStep_def (τ : ℕ → ℝ) (N : ℕ) : maxStep τ N =
    if h : 1 ≤ N then (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr h) τ else 0 := by
  unfold maxStep; rfl

theorem maxStep_of_pos (τ : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    maxStep τ N = (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) τ := by
  simp only [maxStep_def, hN, ↓reduceDIte]

theorem tau_le_maxStep {τ : ℕ → ℝ} {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    τ k ≤ maxStep τ N := by
  have hN : 1 ≤ N := le_trans (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
  rw [maxStep_of_pos τ hN]
  exact Finset.le_sup' τ hk

theorem maxStep_pos {t τ : ℕ → ℝ} {N : ℕ} {T : ℝ}
    (hmesh : IsTimeMesh t τ N T) (hN : 1 ≤ N) : 0 < maxStep τ N :=
  (hmesh.tau_pos (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).trans_le
    (tau_le_maxStep (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))

theorem maxStep_le_iff {τ : ℕ → ℝ} {N : ℕ} {c : ℝ} (hN : 1 ≤ N) :
    maxStep τ N ≤ c ↔ ∀ k ∈ Finset.Icc 1 N, τ k ≤ c := by
  rw [maxStep_of_pos τ hN, Finset.sup'_le_iff]

/-- Adjacent temporal step-ratio condition `0 < r_k < 4.8645` for `2 \le k \le N`. -/
def StepRatioBound (τ : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ k ∈ Finset.Icc 2 N, 0 < stepRatio τ k ∧ stepRatio τ k < 4.8645

theorem stepRatioBound_iff (τ : ℕ → ℝ) (N : ℕ) : StepRatioBound τ N ↔
    ∀ k ∈ Finset.Icc 2 N, 0 < stepRatio τ k ∧ stepRatio τ k < 4.8645 := Iff.rfl

theorem StepRatioBound.le {τ : ℕ → ℝ} {N k : ℕ} (hr : StepRatioBound τ N)
    (hk : k ∈ Finset.Icc 2 N) : stepRatio τ k ≤ 4.8645 := (hr k hk).2.le

theorem bdf2Diff_apply (τ : ℕ → ℝ) (w : ℕ → GridFun Nx Ny) (n : ℕ)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    bdf2Diff τ w n p = bdf2Diff τ (fun k ↦ w k p) n := by
  simp only [bdf2Diff_def, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]

theorem bdf2Diff_compactOp (τ : ℕ → ℝ) (w : ℕ → GridFun Nx Ny) (n : ℕ) :
    bdf2Diff τ (fun k ↦ compactOp (w k)) n = compactOp (bdf2Diff τ w n) :=
  bdf2Diff_map_linearMap
    ⟨⟨compactOp, fun u v ↦ compactOp_add u v⟩, fun r u ↦ compactOp_smul r u⟩ τ w n

theorem bdf2Diff_compactOpPer (τ : ℕ → ℝ) (w : ℕ → GridFun Nx Ny) (n : ℕ) :
    bdf2Diff τ (fun k ↦ compactOpPer (w k)) n = compactOpPer (bdf2Diff τ w n) :=
  bdf2Diff_map_linearMap
    ⟨⟨compactOpPer, fun u v ↦ compactOpPer_add u v⟩, fun r u ↦ compactOpPer_smul r u⟩ τ w n

end MeshAndSampling

/-! ### 3. One-Dimensional Fourth-Order Compact Difference Truncation Error -/

section Compact1DTruncation

private lemma taylorWithinEval_three_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 4 f a) :
    taylorWithinEval f 3 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 3, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [smul_eq_mul, pow_zero, pow_one, hid 0 (by omega), hid 1 (by omega),
    hid 2 (by omega), hid 3 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]; ring

private lemma taylorWithinEval_five_eq_sum {f : ℝ → ℝ} {a x : ℝ} (hx : a ≠ x)
    (hf : ContDiffAt ℝ 6 f a) :
    taylorWithinEval f 5 (Set.uIcc a x) a x =
      f a + iteratedDeriv 1 f a * (x - a) +
        (1 / 2 : ℝ) * iteratedDeriv 2 f a * (x - a) ^ 2 +
        (1 / 6 : ℝ) * iteratedDeriv 3 f a * (x - a) ^ 3 +
        (1 / 24 : ℝ) * iteratedDeriv 4 f a * (x - a) ^ 4 +
        (1 / 120 : ℝ) * iteratedDeriv 5 f a * (x - a) ^ 5 := by
  have hu : UniqueDiffOn ℝ (Set.uIcc a x) := uniqueDiffOn_uIcc hx
  have hmem : a ∈ Set.uIcc a x := Set.left_mem_uIcc
  have hid : ∀ k ≤ 5, iteratedDerivWithin k f (Set.uIcc a x) a = iteratedDeriv k f a := by
    intro k hk
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu (hf.of_le (by exact_mod_cast Nat.le_succ_of_le hk))
        hmem]
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add]
  simp only [smul_eq_mul, pow_zero, pow_one, hid 0 (by omega), hid 1 (by omega),
    hid 2 (by omega), hid 3 (by omega), hid 4 (by omega), hid 5 (by omega), iteratedDeriv_zero]
  norm_num [Nat.factorial]; ring

private lemma iteratedDeriv_iteratedDerivWithin_Icc_eq {f : ℝ → ℝ} {a b x : ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ (n + 2) f (Set.Icc a b)) (hx : x ∈ Set.Ioo a b) (k : ℕ) :
    iteratedDeriv k (iteratedDerivWithin 2 f (Set.Icc a b)) x = iteratedDeriv (k + 2) f x := by
  have hev : iteratedDerivWithin 2 f (Set.Icc a b) =ᶠ[nhds x] iteratedDeriv 2 f := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hfy : ContDiffAt ℝ 2 f y :=
      (hf.contDiffAt (Icc_mem_nhds hy.1 hy.2)).of_le (by norm_cast; omega)
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc (hy.1.trans hy.2)) hfy
        (Set.Ioo_subset_Icc_self hy)]
  rw [Filter.EventuallyEq.iteratedDeriv_eq k hev]
  clear hev hx hf
  induction k generalizing x with
  | zero => simp
  | succ m ih =>
    conv_lhs => rw [iteratedDeriv_succ]
    conv_rhs => rw [Nat.succ_add, iteratedDeriv_succ]
    exact congrArg (fun g ↦ deriv g x) (funext fun y ↦ ih (x := y))

/-- One-dimensional fourth-order compact difference truncation error in terms of
`iteratedDerivWithin 2`: for `h > 0` and `f ∈ C^6([a - h, a + h])` with `|f^{(6)}| \le M_6`,
`|(f''_{I}(a-h) + 10 f''_{I}(a) + f''_{I}(a+h)) / 12 - (f(a+h) - 2 f(a) + f(a-h)) / h^2| \le`
`(7 / 720) M_6 h^4`. -/
theorem compact1D_truncation_error_iteratedDerivWithin_le {f : ℝ → ℝ} {a h M6 : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 6 f (Set.Icc (a - h) (a + h)))
    (hM : ∀ x ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 6 f x| ≤ M6) :
    let g := iteratedDerivWithin 2 f (Set.Icc (a - h) (a + h))
    |(g (a - h) + 10 * g a + g (a + h)) / 12 - (f (a + h) - 2 * f a + f (a - h)) / h ^ 2| ≤
      (7 / 720 : ℝ) * M6 * h ^ 4 := by
  intro g
  have hab : a - h < a + h := by linarith
  have hfa : ContDiffAt ℝ 6 f a := hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hg : ContDiffOn ℝ 4 g (Set.Icc (a - h) (a + h)) := by
    have hg1 : ContDiffOn ℝ 5 (derivWithin f (Set.Icc (a - h) (a + h)))
        (Set.Icc (a - h) (a + h)) :=
      hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    have hg2 : ContDiffOn ℝ 4
        (derivWithin (derivWithin f (Set.Icc (a - h) (a + h))) (Set.Icc (a - h) (a + h)))
        (Set.Icc (a - h) (a + h)) :=
      hg1.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
    have hgeq : g = derivWithin (derivWithin f (Set.Icc (a - h) (a + h)))
        (Set.Icc (a - h) (a + h)) := by
      dsimp only [g]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact hgeq ▸ hg2
  have hga : ContDiffAt ℝ 4 g a := hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))
  have hsub_p : Set.uIcc a (a + h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl
  have hsub_m : Set.uIcc a (a - h) ⊆ Set.Icc (a - h) (a + h) := by
    rw [Set.uIcc_of_ge (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith)
  have hne_p : a ≠ a + h := by linarith
  have hne_m : a ≠ a - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hξ₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hne_p (hf.mono hsub_p)
  obtain ⟨ξ₂, hξ₂_mem, hξ₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 5) hne_m (hf.mono hsub_m)
  obtain ⟨η₁, hη₁_mem, hη₁⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_p (hg.mono hsub_p)
  obtain ⟨η₂, hη₂_mem, hη₂⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 3) hne_m (hg.mono hsub_m)
  rw [taylorWithinEval_five_eq_sum hne_p hfa] at hξ₁
  rw [taylorWithinEval_five_eq_sum hne_m hfa] at hξ₂
  rw [taylorWithinEval_three_eq_sum hne_p hga] at hη₁
  rw [taylorWithinEval_three_eq_sum hne_m hga] at hη₂
  have hda : ∀ k, iteratedDeriv k g a = iteratedDeriv (k + 2) f a :=
    iteratedDeriv_iteratedDerivWithin_Icc_eq (n := 4) hf ⟨by linarith, by linarith⟩
  have hg_a : g a = iteratedDeriv 2 f a := by simpa only [iteratedDeriv_zero] using hda 0
  have hη₁_ioo : η₁ ∈ Set.Ioo (a - h) (a + h) := by
    rw [Set.uIoo_of_le (by linarith)] at hη₁_mem; exact ⟨by linarith [hη₁_mem.1], hη₁_mem.2⟩
  have hη₂_ioo : η₂ ∈ Set.Ioo (a - h) (a + h) := by
    rw [Set.uIoo_of_ge (by linarith)] at hη₂_mem; exact ⟨hη₂_mem.1, by linarith [hη₂_mem.2]⟩
  have hη₁_eq : iteratedDeriv 4 g η₁ = iteratedDeriv 6 f η₁ :=
    iteratedDeriv_iteratedDerivWithin_Icc_eq (n := 4) hf hη₁_ioo 4
  have hη₂_eq : iteratedDeriv 4 g η₂ = iteratedDeriv 6 f η₂ :=
    iteratedDeriv_iteratedDerivWithin_Icc_eq (n := 4) hf hη₂_ioo 4
  rw [hg_a, hda 1, hda 2, hda 3, hη₁_eq] at hη₁
  rw [hg_a, hda 1, hda 2, hda 3, hη₂_eq] at hη₂
  have hfac6 : ((5 + 1 : ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  have hfac4 : ((3 + 1 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac6, show a + h - a = h by ring] at hξ₁
  rw [hfac6, show a - h - a = -h by ring] at hξ₂
  rw [hfac4, show a + h - a = h by ring] at hη₁
  rw [hfac4, show a - h - a = -h by ring] at hη₂
  have hh_ne : h ≠ 0 := hh.ne'
  have hcomb : (g (a - h) + 10 * g a + g (a + h)) / 12 - (f (a + h) - 2 * f a + f (a - h)) / h ^ 2 =
      ((iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂) / 288 -
        (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) / 720) * h ^ 4 := by
    have hdiff_f : f (a + h) - 2 * f a + f (a - h) -
        (iteratedDeriv 2 f a * h ^ 2 + (1 / 12 : ℝ) * iteratedDeriv 4 f a * h ^ 4) =
        (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) * h ^ 6 / 720 := by
      have h1 : f (a + h) - (f a + iteratedDeriv 1 f a * h +
          (1 / 2 : ℝ) * iteratedDeriv 2 f a * h ^ 2 + (1 / 6 : ℝ) * iteratedDeriv 3 f a * h ^ 3 +
          (1 / 24 : ℝ) * iteratedDeriv 4 f a * h ^ 4 +
          (1 / 120 : ℝ) * iteratedDeriv 5 f a * h ^ 5) =
          iteratedDeriv 6 f ξ₁ * h ^ 6 / 720 := hξ₁
      have h2 : f (a - h) - (f a + iteratedDeriv 1 f a * (-h) +
          (1 / 2 : ℝ) * iteratedDeriv 2 f a * (-h) ^ 2 +
          (1 / 6 : ℝ) * iteratedDeriv 3 f a * (-h) ^ 3 +
          (1 / 24 : ℝ) * iteratedDeriv 4 f a * (-h) ^ 4 +
          (1 / 120 : ℝ) * iteratedDeriv 5 f a * (-h) ^ 5) =
          iteratedDeriv 6 f ξ₂ * (-h) ^ 6 / 720 := hξ₂
      linear_combination h1 + h2
    have hdiff_g : g (a - h) + 10 * g a + g (a + h) -
        (12 * iteratedDeriv 2 f a + iteratedDeriv 4 f a * h ^ 2) =
        (iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂) * h ^ 4 / 24 := by
      have h1 : g (a + h) - (iteratedDeriv 2 f a + iteratedDeriv 3 f a * h +
          (1 / 2 : ℝ) * iteratedDeriv 4 f a * h ^ 2 +
          (1 / 6 : ℝ) * iteratedDeriv 5 f a * h ^ 3) =
          iteratedDeriv 6 f η₁ * h ^ 4 / 24 := hη₁
      have h2 : g (a - h) - (iteratedDeriv 2 f a + iteratedDeriv 3 f a * (-h) +
          (1 / 2 : ℝ) * iteratedDeriv 4 f a * (-h) ^ 2 +
          (1 / 6 : ℝ) * iteratedDeriv 5 f a * (-h) ^ 3) =
          iteratedDeriv 6 f η₂ * (-h) ^ 4 / 24 := hη₂
      linear_combination h1 + h2 + 10 * hg_a
    have h12 : h ^ 2 * (g (a - h) + 10 * g a + g (a + h)) -
        12 * (f (a + h) - 2 * f a + f (a - h)) =
        ((iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂) / 24 -
          (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) / 60) * h ^ 6 := by
      linear_combination h ^ 2 * hdiff_g - 12 * hdiff_f
    have h12' : (g (a - h) + 10 * g a + g (a + h)) / 12 -
        (f (a + h) - 2 * f a + f (a - h)) / h ^ 2 =
        (h ^ 2 * (g (a - h) + 10 * g a + g (a + h)) -
          12 * (f (a + h) - 2 * f a + f (a - h))) / (12 * h ^ 2) := by
      field_simp [hh_ne]
    rw [h12', h12]; field_simp [hh_ne]; ring
  have bξ₁ : |iteratedDeriv 6 f ξ₁| ≤ M6 := hM ξ₁ (hsub_p (Set.Ioo_subset_Icc_self hξ₁_mem))
  have bξ₂ : |iteratedDeriv 6 f ξ₂| ≤ M6 := hM ξ₂ (hsub_m (Set.Ioo_subset_Icc_self hξ₂_mem))
  have bη₁ : |iteratedDeriv 6 f η₁| ≤ M6 := hM η₁ (hsub_p (Set.Ioo_subset_Icc_self hη₁_mem))
  have bη₂ : |iteratedDeriv 6 f η₂| ≤ M6 := hM η₂ (hsub_m (Set.Ioo_subset_Icc_self hη₂_mem))
  rw [hcomb, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
  have hcoef : |(iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂) / 288 -
      (iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) / 720| ≤ (7 / 720 : ℝ) * M6 := by
    calc _ ≤ |(iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂) / 288| +
              |(iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂) / 720| := abs_sub _ _
      _ = |iteratedDeriv 6 f η₁ + iteratedDeriv 6 f η₂| / 288 +
            |iteratedDeriv 6 f ξ₁ + iteratedDeriv 6 f ξ₂| / 720 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 288),
            abs_of_pos (by norm_num : (0 : ℝ) < 720)]
      _ ≤ (|iteratedDeriv 6 f η₁| + |iteratedDeriv 6 f η₂|) / 288 +
            (|iteratedDeriv 6 f ξ₁| + |iteratedDeriv 6 f ξ₂|) / 720 := by
          gcongr <;> exact abs_add_le _ _
      _ ≤ (M6 + M6) / 288 + (M6 + M6) / 720 := by gcongr
      _ = (7 / 720 : ℝ) * M6 := by ring
  nlinarith [pow_nonneg hh.le 4]

/-- One-dimensional fourth-order compact difference truncation error in terms of
`iteratedDeriv 2`: if `h > 0`, `f ∈ C^6([a - h, a + h])`, `f` is $C^2$ at the endpoints
`a - h` and `a + h`, and `|f^{(6)}| \le M_6` on `[a - h, a + h]`, then
`|(f''(a-h) + 10 f''(a) + f''(a+h)) / 12 - (f(a+h) - 2 f(a) + f(a-h)) / h^2| \le`
`(7 / 720) M_6 h^4`. -/
theorem compact1D_truncation_error_le {f : ℝ → ℝ} {a h M6 : ℝ}
    (hh : 0 < h) (hf : ContDiffOn ℝ 6 f (Set.Icc (a - h) (a + h)))
    (hfl : ContDiffAt ℝ 2 f (a - h)) (hfr : ContDiffAt ℝ 2 f (a + h))
    (hM : ∀ x ∈ Set.Icc (a - h) (a + h), |iteratedDeriv 6 f x| ≤ M6) :
    |(iteratedDeriv 2 f (a - h) + 10 * iteratedDeriv 2 f a + iteratedDeriv 2 f (a + h)) / 12 -
        (f (a + h) - 2 * f a + f (a - h)) / h ^ 2| ≤
      (7 / 720 : ℝ) * M6 * h ^ 4 := by
  have hu : UniqueDiffOn ℝ (Set.Icc (a - h) (a + h)) := uniqueDiffOn_Icc (by linarith)
  have hfa : ContDiffAt ℝ 2 f a :=
    (hf.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))).of_le (by norm_num)
  have heq : ∀ x ∈ Set.Icc (a - h) (a + h), ContDiffAt ℝ 2 f x →
      iteratedDerivWithin 2 f (Set.Icc (a - h) (a + h)) x = iteratedDeriv 2 f x := fun x hx hfx ↦ by
    rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_eq_iteratedFDeriv hu hfx hx]
  have hbound := compact1D_truncation_error_iteratedDerivWithin_le hh hf hM
  dsimp only at hbound
  rwa [heq (a - h) ⟨le_rfl, by linarith⟩ hfl, heq a ⟨by linarith, by linarith⟩ hfa,
    heq (a + h) ⟨by linarith, le_rfl⟩ hfr] at hbound

end Compact1DTruncation

/-! ### 4. Exact PDE Solutions and Local Truncation Error Bounds (`\eqref{Non_eq_1}`) -/

section PDETruncation

variable {Nx Ny : ℕ}

/-- Classical smooth PDE solution satisfying `\eqref{Model:Bihar}` on
`[0, L_x] \times [0, L_y] \times [0, T]`, bounded in `[m, M]`, $C^3$ in time with bounds
`M_{t,2}, M_{t,3}`, and $C^6$ along spatial coordinate slices with bound `M_{s,6}`. -/
def IsRegularSolution (c : ℝ) (f : ℝ → ℝ) (g u : ℝ → ℝ → ℝ → ℝ)
    (Lx Ly T m M Mt2 Mt3 Ms6 : ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
    deriv (fun s ↦ u x y s) t -
        c * (iteratedDeriv 2 (fun s ↦ u s y t) x + iteratedDeriv 2 (fun s ↦ u x s t) y) =
      f (u x y t) + g x y t) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T, u x y t ∈ Set.Icc m M) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
    ContDiffAt ℝ 3 (fun s ↦ u x y s) t ∧
      |iteratedDeriv 2 (fun s ↦ u x y s) t| ≤ Mt2 ∧
      |iteratedDeriv 3 (fun s ↦ u x y s) t| ≤ Mt3) ∧
  (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
    ContDiffAt ℝ 6 (fun s ↦ u s y t) x ∧
      ContDiffAt ℝ 6 (fun s ↦ u x s t) y ∧
      |iteratedDeriv 6 (fun s ↦ u s y t) x| ≤ Ms6 ∧
      |iteratedDeriv 6 (fun s ↦ u x s t) y| ≤ Ms6)

theorem isRegularSolution_iff (c : ℝ) (f : ℝ → ℝ) (g u : ℝ → ℝ → ℝ → ℝ)
    (Lx Ly T m M Mt2 Mt3 Ms6 : ℝ) :
    IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6 ↔
      (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
        deriv (fun s ↦ u x y s) t -
            c * (iteratedDeriv 2 (fun s ↦ u s y t) x + iteratedDeriv 2 (fun s ↦ u x s t) y) =
          f (u x y t) + g x y t) ∧
      (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T, u x y t ∈ Set.Icc m M) ∧
      (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
        ContDiffAt ℝ 3 (fun s ↦ u x y s) t ∧
          |iteratedDeriv 2 (fun s ↦ u x y s) t| ≤ Mt2 ∧
          |iteratedDeriv 3 (fun s ↦ u x y s) t| ≤ Mt3) ∧
      (∀ x ∈ Set.Icc 0 Lx, ∀ y ∈ Set.Icc 0 Ly, ∀ t ∈ Set.Icc 0 T,
        ContDiffAt ℝ 6 (fun s ↦ u s y t) x ∧
          ContDiffAt ℝ 6 (fun s ↦ u x s t) y ∧
          |iteratedDeriv 6 (fun s ↦ u s y t) x| ≤ Ms6 ∧
          |iteratedDeriv 6 (fun s ↦ u x s t) y| ≤ Ms6) := Iff.rfl

/-- Periodic regular PDE solution: satisfies `IsRegularSolution` and is `L_x`-periodic in `x`
and `L_y`-periodic in `y`. -/
def IsPeriodicRegularSolution (c : ℝ) (f : ℝ → ℝ) (g u : ℝ → ℝ → ℝ → ℝ)
    (Lx Ly T m M Mt2 Mt3 Ms6 : ℝ) : Prop :=
  IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6 ∧
    (∀ x y t, u (x + Lx) y t = u x y t) ∧
    (∀ x y t, u x (y + Ly) t = u x y t)

theorem isPeriodicRegularSolution_iff (c : ℝ) (f : ℝ → ℝ) (g u : ℝ → ℝ → ℝ → ℝ)
    (Lx Ly T m M Mt2 Mt3 Ms6 : ℝ) :
    IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6 ↔
      IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6 ∧
        (∀ x y t, u (x + Lx) y t = u x y t) ∧
        (∀ x y t, u x (y + Ly) t = u x y t) := Iff.rfl

/-- Sampled exact nodal solution `U^k_{i,j} = u(x_i, y_j, t_k)`. -/
noncomputable def exactGrid (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (k : ℕ) : GridFun Nx Ny :=
  sampleGrid Lx Ly Nx Ny (fun x y ↦ u x y (t k))

theorem exactGrid_def (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (k : ℕ) :
    exactGrid Lx Ly Nx Ny u t k = sampleGrid Lx Ly Nx Ny (fun x y ↦ u x y (t k)) := by
  unfold exactGrid; rfl

@[simp, grind =] theorem exactGrid_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (k : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    exactGrid Lx Ly Nx Ny u t k p = u (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) (t k) := by
  rw [exactGrid_def, sampleGrid_apply]

/-- Sampled exact time derivative `u_t(x_i, y_j, t_n)`. -/
noncomputable def dtGrid (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  sampleGrid Lx Ly Nx Ny (fun x y ↦ deriv (fun s ↦ u x y s) (t n))

theorem dtGrid_def (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    dtGrid Lx Ly Nx Ny u t n =
      sampleGrid Lx Ly Nx Ny (fun x y ↦ deriv (fun s ↦ u x y s) (t n)) := by
  unfold dtGrid; rfl

@[simp, grind =] theorem dtGrid_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    dtGrid Lx Ly Nx Ny u t n p =
      deriv (fun s ↦ u (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) s) (t n) := by
  rw [dtGrid_def, sampleGrid_apply]

/-- Sampled exact Laplacian `\Delta u(x_i, y_j, t_n)`. -/
noncomputable def laplacianGrid (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  sampleGrid Lx Ly Nx Ny (fun x y ↦
    iteratedDeriv 2 (fun s ↦ u s y (t n)) x + iteratedDeriv 2 (fun s ↦ u x s (t n)) y)

theorem laplacianGrid_def (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    laplacianGrid Lx Ly Nx Ny u t n = sampleGrid Lx Ly Nx Ny (fun x y ↦
      iteratedDeriv 2 (fun s ↦ u s y (t n)) x + iteratedDeriv 2 (fun s ↦ u x s (t n)) y) := by
  unfold laplacianGrid; rfl

@[simp, grind =] theorem laplacianGrid_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    laplacianGrid Lx Ly Nx Ny u t n p =
      iteratedDeriv 2 (fun s ↦ u s (gridCoord Ly Ny p.2.1) (t n)) (gridCoord Lx Nx p.1.1) +
        iteratedDeriv 2 (fun s ↦ u (gridCoord Lx Nx p.1.1) s (t n)) (gridCoord Ly Ny p.2.1) := by
  rw [laplacianGrid_def, sampleGrid_apply]

/-- Dirichlet temporal local truncation error
`R_t^n = \mathcal{A}_h (\mathcal{D}_2 U^n - u_t^n)`. -/
noncomputable def truncErrT (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  compactOp (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n)

theorem truncErrT_def (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (n : ℕ) :
    truncErrT Lx Ly Nx Ny u t τ n =
      compactOp (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) := by
  unfold truncErrT; rfl

@[simp, grind =] theorem truncErrT_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErrT Lx Ly Nx Ny u t τ n p =
      compactOp (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) p := by
  rw [truncErrT_def]

/-- Dirichlet spatial local truncation error
`R_s^n = c (\mathcal{A}_h \Delta u^n - \Lambda_h U^n)`. -/
noncomputable def truncErrS (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  c • (compactOp (laplacianGrid Lx Ly Nx Ny u t n) -
    compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n))

theorem truncErrS_def (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    truncErrS Lx Ly c Nx Ny u t n =
      c • (compactOp (laplacianGrid Lx Ly Nx Ny u t n) -
        compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n)) := by
  unfold truncErrS; rfl

@[simp, grind =] theorem truncErrS_apply (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErrS Lx Ly c Nx Ny u t n p =
      c * (compactOp (laplacianGrid Lx Ly Nx Ny u t n) p -
        compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n) p) := by
  rw [truncErrS_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Total Dirichlet local truncation error `R^n = R_t^n + R_s^n`. -/
noncomputable def truncErr (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  truncErrT Lx Ly Nx Ny u t τ n + truncErrS Lx Ly c Nx Ny u t n

theorem truncErr_def (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (n : ℕ) :
    truncErr Lx Ly c Nx Ny u t τ n =
      truncErrT Lx Ly Nx Ny u t τ n + truncErrS Lx Ly c Nx Ny u t n := by
  unfold truncErr; rfl

@[simp, grind =] theorem truncErr_apply (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErr Lx Ly c Nx Ny u t τ n p =
      truncErrT Lx Ly Nx Ny u t τ n p + truncErrS Lx Ly c Nx Ny u t n p := by
  rw [truncErr_def, Pi.add_apply]

/-- Periodic temporal local truncation error
`R_t^n = \mathcal{A}_h^p (\mathcal{D}_2 U^n - u_t^n)`. -/
noncomputable def truncErrTPer (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  compactOpPer (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n)

theorem truncErrTPer_def (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (n : ℕ) :
    truncErrTPer Lx Ly Nx Ny u t τ n =
      compactOpPer (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) := by
  unfold truncErrTPer; rfl

@[simp, grind =] theorem truncErrTPer_apply (Lx Ly : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErrTPer Lx Ly Nx Ny u t τ n p =
      compactOpPer (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) p := by
  rw [truncErrTPer_def]

/-- Periodic spatial local truncation error
`R_s^n = c (\mathcal{A}_h^p \Delta u^n - \Lambda_h^p U^n)`. -/
noncomputable def truncErrSPer (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  c • (compactOpPer (laplacianGrid Lx Ly Nx Ny u t n) -
    compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n))

theorem truncErrSPer_def (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) (n : ℕ) :
    truncErrSPer Lx Ly c Nx Ny u t n =
      c • (compactOpPer (laplacianGrid Lx Ly Nx Ny u t n) -
        compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n)) := by
  unfold truncErrSPer; rfl

@[simp, grind =] theorem truncErrSPer_apply (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErrSPer Lx Ly c Nx Ny u t n p =
      c * (compactOpPer (laplacianGrid Lx Ly Nx Ny u t n) p -
        compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n) p) := by
  rw [truncErrSPer_def, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]

/-- Total periodic local truncation error `R^n = R_t^n + R_s^n`. -/
noncomputable def truncErrPer (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) : GridFun Nx Ny :=
  truncErrTPer Lx Ly Nx Ny u t τ n + truncErrSPer Lx Ly c Nx Ny u t n

theorem truncErrPer_def (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ) (t τ : ℕ → ℝ) (n : ℕ) :
    truncErrPer Lx Ly c Nx Ny u t τ n =
      truncErrTPer Lx Ly Nx Ny u t τ n + truncErrSPer Lx Ly c Nx Ny u t n := by
  unfold truncErrPer; rfl

@[simp, grind =] theorem truncErrPer_apply (Lx Ly c : ℝ) (Nx Ny : ℕ) (u : ℝ → ℝ → ℝ → ℝ)
    (t τ : ℕ → ℝ) (n : ℕ) (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    truncErrPer Lx Ly c Nx Ny u t τ n p =
      truncErrTPer Lx Ly Nx Ny u t τ n p + truncErrSPer Lx Ly c Nx Ny u t n p := by
  rw [truncErrPer_def, Pi.add_apply]

/-- Explicit temporal truncation error constant `C_5 = \sqrt{L_x L_y} (M_{t,2} / 2)` for `n = 1`. -/
noncomputable def truncConstC5 (Lx Ly Mt2 : ℝ) : ℝ := Real.sqrt (Lx * Ly) * (Mt2 / 2)

theorem truncConstC5_def (Lx Ly Mt2 : ℝ) :
    truncConstC5 Lx Ly Mt2 = Real.sqrt (Lx * Ly) * (Mt2 / 2) := by unfold truncConstC5; rfl

@[simp, grind =] theorem truncConstC5_apply (Lx Ly Mt2 : ℝ) :
    truncConstC5 Lx Ly Mt2 = Real.sqrt (Lx * Ly) * (Mt2 / 2) := truncConstC5_def Lx Ly Mt2

/-- Explicit temporal truncation error constant
`C_6 = \sqrt{L_x L_y} (M_{t,3} / 3)` for `n \ge 2`. -/
noncomputable def truncConstC6 (Lx Ly Mt3 : ℝ) : ℝ := Real.sqrt (Lx * Ly) * (Mt3 / 3)

theorem truncConstC6_def (Lx Ly Mt3 : ℝ) :
    truncConstC6 Lx Ly Mt3 = Real.sqrt (Lx * Ly) * (Mt3 / 3) := by unfold truncConstC6; rfl

@[simp, grind =] theorem truncConstC6_apply (Lx Ly Mt3 : ℝ) :
    truncConstC6 Lx Ly Mt3 = Real.sqrt (Lx * Ly) * (Mt3 / 3) := truncConstC6_def Lx Ly Mt3

/-- Explicit spatial truncation error constant `C_7 = |c| \sqrt{L_x L_y} (7 / 360) M_{s,6}`. -/
noncomputable def truncConstC7 (Lx Ly c Ms6 : ℝ) : ℝ :=
  |c| * Real.sqrt (Lx * Ly) * ((7 / 360 : ℝ) * Ms6)

theorem truncConstC7_def (Lx Ly c Ms6 : ℝ) :
    truncConstC7 Lx Ly c Ms6 = |c| * Real.sqrt (Lx * Ly) * ((7 / 360 : ℝ) * Ms6) := by
  unfold truncConstC7; rfl

@[simp, grind =] theorem truncConstC7_apply (Lx Ly c Ms6 : ℝ) :
    truncConstC7 Lx Ly c Ms6 = |c| * Real.sqrt (Lx * Ly) * ((7 / 360 : ℝ) * Ms6) :=
  truncConstC7_def Lx Ly c Ms6

private lemma grid_pde_eq {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    (fun p ↦ f (exactGrid Lx Ly Nx Ny u t n p)) +
        sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n)) =
      dtGrid Lx Ly Nx Ny u t n - c • laplacianGrid Lx Ly Nx Ny u t n := by
  ext p
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exactGrid_apply,
    sampleGrid_apply, dtGrid_apply, laplacianGrid_apply]
  exact (hreg.1 _ (gridCoord_mem_Icc hLx hNx p.1) _ (gridCoord_mem_Icc hLy hNy p.2)
    _ (hmesh.mem_Icc hnN)).symm

/-- Exact residual identity (`\eqref{Non_eq_1}`) for the Dirichlet compact difference scheme. -/
theorem exact_residual_eq {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    bdf2Diff τ (fun k ↦ compactOp (exactGrid Lx Ly Nx Ny u t k)) n -
        c • compactLaplacian (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n) =
      compactOp (fun p ↦ f (exactGrid Lx Ly Nx Ny u t n p)) +
        compactOp (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) +
        truncErr Lx Ly c Nx Ny u t τ n := by
  rw [bdf2Diff_compactOp, ← compactOp_add,
    grid_pde_eq hLx hLy hNx hNy hnN hmesh hreg, truncErr_def, truncErrT_def, truncErrS_def,
    compactOp_sub, compactOp_smul, compactOp_sub, smul_sub]
  abel

/-- Exact residual identity (`\eqref{Non_eq_1}`) for the periodic compact difference scheme. -/
theorem exact_residual_eq_per {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    bdf2Diff τ (fun k ↦ compactOpPer (exactGrid Lx Ly Nx Ny u t k)) n -
        c • compactLaplacianPer (gridStep Lx Nx) (gridStep Ly Ny) (exactGrid Lx Ly Nx Ny u t n) =
      compactOpPer (fun p ↦ f (exactGrid Lx Ly Nx Ny u t n p)) +
        compactOpPer (sampleGrid Lx Ly Nx Ny (fun x y ↦ g x y (t n))) +
        truncErrPer Lx Ly c Nx Ny u t τ n := by
  rw [bdf2Diff_compactOpPer, ← compactOpPer_add,
    grid_pde_eq hLx hLy hNx hNy hnN hmesh hreg, truncErrPer_def, truncErrTPer_def,
    truncErrSPer_def, compactOpPer_sub, compactOpPer_smul, compactOpPer_sub, smul_sub]
  abel

private lemma normH_le_sqrt_area_mul_of_interior_le {hx hy B : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (hB : 0 ≤ B) {w : GridFun Nx Ny}
    (hw : ∀ p : Fin (Nx - 1) × Fin (Ny - 1), |w (iIdx p.1, iIdx p.2)| ≤ B) :
    normH hx hy w ≤ Real.sqrt (((Nx : ℝ) * hx) * ((Ny : ℝ) * hy)) * B := by
  rw [normH_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hB),
    mul_pow, Real.sq_sqrt (by positivity), innerH_def]
  have hsum : ∑ p : Fin (Nx - 1) × Fin (Ny - 1),
      w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
        w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) ≤
      (Nx : ℝ) * (Ny : ℝ) * B ^ 2 := by
    calc _ ≤ ∑ _p : Fin (Nx - 1) × Fin (Ny - 1), B ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            have hpeq : (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = (iIdx p.1, iIdx p.2) :=
              Prod.ext (Fin.ext (iIdx_val p.1).symm) (Fin.ext (iIdx_val p.2).symm)
            rw [hpeq, ← sq, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (w (iIdx p.1, iIdx p.2))]) (hw p)
      _ = ((Nx - 1 : ℕ) : ℝ) * ((Ny - 1 : ℕ) : ℝ) * B ^ 2 := by
          simp [Finset.sum_const, Fintype.card_prod, Nat.cast_mul]
      _ ≤ (Nx : ℝ) * (Ny : ℝ) * B ^ 2 := by
          have h1 : ((Nx - 1 : ℕ) : ℝ) ≤ (Nx : ℝ) := Nat.cast_le.mpr (Nat.sub_le Nx 1)
          have h2 : ((Ny - 1 : ℕ) : ℝ) ≤ (Ny : ℝ) := Nat.cast_le.mpr (Nat.sub_le Ny 1)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg B)
  nlinarith [mul_nonneg hhx hhy]

private lemma normPer_le_sqrt_area_mul_of_pos_le {hx hy B : ℝ} (hhx : 0 ≤ hx) (hhy : 0 ≤ hy)
    (hB : 0 ≤ B) {w : GridFun Nx Ny}
    (hw : ∀ p : Fin Nx × Fin Ny, |w (pIdx p.1, pIdx p.2)| ≤ B) :
    normPer hx hy w ≤ Real.sqrt (((Nx : ℝ) * hx) * ((Ny : ℝ) * hy)) * B := by
  rw [normPer_def, Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hB),
    mul_pow, Real.sq_sqrt (by positivity), innerPer_def]
  have hsum : ∑ p : Fin Nx × Fin Ny,
      w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) *
        w (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) ≤
      (Nx : ℝ) * (Ny : ℝ) * B ^ 2 := by
    calc _ ≤ ∑ _p : Fin Nx × Fin Ny, B ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ by
            have hpeq : (⟨p.1.1 + 1, by omega⟩, ⟨p.2.1 + 1, by omega⟩) = (pIdx p.1, pIdx p.2) :=
              Prod.ext (Fin.ext (pIdx_val p.1).symm) (Fin.ext (pIdx_val p.2).symm)
            rw [hpeq, ← sq, ← sq_abs]
            exact sq_le_sq' (by linarith [abs_nonneg (w (pIdx p.1, pIdx p.2))]) (hw p)
      _ = (Nx : ℝ) * (Ny : ℝ) * B ^ 2 := by
          simp [Finset.sum_const, Fintype.card_prod, Nat.cast_mul]
  nlinarith [mul_nonneg hhx hhy]

private lemma area_eq_mul_gridStep {Lx Ly : ℝ} {Nx Ny : ℕ} (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) :
    ((Nx : ℝ) * gridStep Lx Nx) * ((Ny : ℝ) * gridStep Ly Ny) = Lx * Ly := by
  rw [gridStep_def, gridStep_def, mul_div_cancel₀ Lx (Nat.cast_ne_zero.mpr (by omega)),
    mul_div_cancel₀ Ly (Nat.cast_ne_zero.mpr (by omega))]

private lemma pointwise_time_err_one {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N : ℕ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    |(bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1) p| ≤
      (Mt2 / 2) * τ 1 := by
  have hx := gridCoord_mem_Icc hLx hNx p.1
  have hy := gridCoord_mem_Icc hLy hNy p.2
  have hsub : Set.Icc (t 0) (t 1) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (hmesh.mem_Icc (Nat.zero_le N)).1 (hmesh.mem_Icc hN).2
  have h1 := bdf1_truncation_error_le
    (u := fun s ↦ u (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) s)
    (hmesh.tau_pos (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
    (hmesh.step_eq (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
    (fun s hs ↦ ((hreg.2.2.1 _ hx _ hy s (hsub hs)).1.of_le (by norm_num)).contDiffWithinAt)
    ((hreg.2.2.1 _ hx _ hy (t 1) (hmesh.mem_Icc hN)).1.differentiableAt (by norm_num))
    (fun s hs ↦ (hreg.2.2.1 _ hx _ hy s (hsub hs)).2.1)
  rw [Pi.sub_apply, bdf2Diff_apply, dtGrid_apply, abs_sub_comm]
  simpa only [exactGrid_apply, show (1 / 2 : ℝ) * τ 1 * Mt2 = (Mt2 / 2) * τ 1 by ring] using h1

private lemma pointwise_time_err_ge_two {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6)
    (p : Fin (Nx + 1) × Fin (Ny + 1)) :
    |(bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) p| ≤
      (Mt3 / 3) * τ n * maxStep τ N := by
  have hx := gridCoord_mem_Icc hLx hNx p.1
  have hy := gridCoord_mem_Icc hLy hNy p.2
  have hsub : Set.Icc (t (n - 2)) (t n) ⊆ Set.Icc 0 T :=
    Set.Icc_subset_Icc (hmesh.mem_Icc (by omega)).1 (hmesh.mem_Icc hnN).2
  have hn_mem : n ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, hnN⟩
  have hnp_mem : n - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 := bdf2_truncation_error_le_max
    (u := fun s ↦ u (gridCoord Lx Nx p.1.1) (gridCoord Ly Ny p.2.1) s)
    hn2 (hmesh.tau_pos hn_mem) (hmesh.tau_pos hnp_mem)
    (tau_le_maxStep hn_mem) (tau_le_maxStep hnp_mem)
    (hmesh.step_eq hn_mem) (hmesh.step_eq hnp_mem)
    (fun s hs ↦ (hreg.2.2.1 _ hx _ hy s (hsub hs)).1.contDiffWithinAt)
    ((hreg.2.2.1 _ hx _ hy (t n) (hmesh.mem_Icc hnN)).1.differentiableAt (by norm_num))
    (fun s hs ↦ (hreg.2.2.1 _ hx _ hy s (hsub hs)).2.2)
  rw [Pi.sub_apply, bdf2Diff_apply, dtGrid_apply, abs_sub_comm]
  simpa only [exactGrid_apply,
    show (1 / 3 : ℝ) * τ n * maxStep τ N * Mt3 = (Mt3 / 3) * τ n * maxStep τ N by ring] using h2

/-- Dirichlet startup temporal truncation error bound `\eqref{Trun_err_t}` (`n = 1`):
`\|R_t^1\|_h \le C_5 \tau_1`. -/
theorem truncErrT_normH_one_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normH (gridStep Lx Nx) (gridStep Ly Ny) (truncErrT Lx Ly Nx Ny u t τ 1) ≤
      truncConstC5 Lx Ly Mt2 * τ 1 := by
  have hhx := (gridStep_pos hLx (by omega : 0 < Nx)).le
  have hhy := (gridStep_pos hLy (by omega : 0 < Ny)).le
  rw [truncErrT_def, truncConstC5_def]
  calc normH (gridStep Lx Nx) (gridStep Ly Ny)
          (compactOp (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1))
      ≤ normTrapez (gridStep Lx Nx) (gridStep Ly Ny)
          (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1) :=
        normH_compactOp_le_normTrapez hhx hhy _
    _ ≤ Real.sqrt (Lx * Ly) *
          normInf (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1) := by
        simpa only [area_eq_mul_gridStep hNx hNy] using
          normTrapez_le_sqrt_area_mul_normInf hhx hhy hNx hNy _
    _ ≤ Real.sqrt (Lx * Ly) * ((Mt2 / 2) * τ 1) :=
        mul_le_mul_of_nonneg_left
          (normInf_le_iff.mpr (pointwise_time_err_one hLx.le hLy.le hNx hNy hN hmesh hreg))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (Lx * Ly) * (Mt2 / 2) * τ 1 := by ring

/-- Dirichlet temporal truncation error bound `\eqref{Trun_err_t}` (`2 \le n \le N`):
`\|R_t^n\|_h \le C_6 \tau_n \tau`. -/
theorem truncErrT_normH_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normH (gridStep Lx Nx) (gridStep Ly Ny) (truncErrT Lx Ly Nx Ny u t τ n) ≤
      truncConstC6 Lx Ly Mt3 * τ n * maxStep τ N := by
  have hhx := (gridStep_pos hLx (by omega : 0 < Nx)).le
  have hhy := (gridStep_pos hLy (by omega : 0 < Ny)).le
  rw [truncErrT_def, truncConstC6_def]
  calc normH (gridStep Lx Nx) (gridStep Ly Ny)
          (compactOp (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n))
      ≤ normTrapez (gridStep Lx Nx) (gridStep Ly Ny)
          (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) :=
        normH_compactOp_le_normTrapez hhx hhy _
    _ ≤ Real.sqrt (Lx * Ly) *
          normInf (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) := by
        simpa only [area_eq_mul_gridStep hNx hNy] using
          normTrapez_le_sqrt_area_mul_normInf hhx hhy hNx hNy _
    _ ≤ Real.sqrt (Lx * Ly) * ((Mt3 / 3) * τ n * maxStep τ N) :=
        mul_le_mul_of_nonneg_left
          (normInf_le_iff.mpr (pointwise_time_err_ge_two hLx.le hLy.le hNx hNy hn2 hnN hmesh hreg))
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (Lx * Ly) * (Mt3 / 3) * τ n * maxStep τ N := by ring

/-- Periodic startup temporal truncation error bound (`n = 1`): `\|R_t^1\|_h \le C_5 \tau_1`. -/
theorem truncErrTPer_normPer_one_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrTPer Lx Ly Nx Ny u t τ 1) ≤
      truncConstC5 Lx Ly Mt2 * τ 1 := by
  have hhx := (gridStep_pos hLx (by omega : 0 < Nx)).le
  have hhy := (gridStep_pos hLy (by omega : 0 < Ny)).le
  have hB : 0 ≤ (Mt2 / 2) * τ 1 :=
    (abs_nonneg _).trans (pointwise_time_err_one hLx.le hLy.le hNx hNy hN hmesh hreg (0, 0))
  rw [truncErrTPer_def, truncConstC5_def]
  calc normPer (gridStep Lx Nx) (gridStep Ly Ny)
          (compactOpPer (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1))
      ≤ normPer (gridStep Lx Nx) (gridStep Ly Ny)
          (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) 1 - dtGrid Lx Ly Nx Ny u t 1) :=
        normPer_compactOpPer_le hhx hhy _
    _ ≤ Real.sqrt (Lx * Ly) * ((Mt2 / 2) * τ 1) := by
        simpa only [area_eq_mul_gridStep hNx hNy] using
          normPer_le_sqrt_area_mul_of_pos_le hhx hhy hB (fun p ↦
            pointwise_time_err_one hLx.le hLy.le hNx hNy hN hmesh hreg (pIdx p.1, pIdx p.2))
    _ = Real.sqrt (Lx * Ly) * (Mt2 / 2) * τ 1 := by ring

/-- Periodic temporal truncation error bound (`2 \le n \le N`):
`\|R_t^n\|_h \le C_6 \tau_n \tau`. -/
theorem truncErrTPer_normPer_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrTPer Lx Ly Nx Ny u t τ n) ≤
      truncConstC6 Lx Ly Mt3 * τ n * maxStep τ N := by
  have hhx := (gridStep_pos hLx (by omega : 0 < Nx)).le
  have hhy := (gridStep_pos hLy (by omega : 0 < Ny)).le
  have hB : 0 ≤ (Mt3 / 3) * τ n * maxStep τ N :=
    (abs_nonneg _).trans
      (pointwise_time_err_ge_two hLx.le hLy.le hNx hNy hn2 hnN hmesh hreg (0, 0))
  rw [truncErrTPer_def, truncConstC6_def]
  calc normPer (gridStep Lx Nx) (gridStep Ly Ny)
          (compactOpPer (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n))
      ≤ normPer (gridStep Lx Nx) (gridStep Ly Ny)
          (bdf2Diff τ (exactGrid Lx Ly Nx Ny u t) n - dtGrid Lx Ly Nx Ny u t n) :=
        normPer_compactOpPer_le hhx hhy _
    _ ≤ Real.sqrt (Lx * Ly) * ((Mt3 / 3) * τ n * maxStep τ N) := by
        simpa only [area_eq_mul_gridStep hNx hNy] using
          normPer_le_sqrt_area_mul_of_pos_le hhx hhy hB (fun p ↦
            pointwise_time_err_ge_two hLx.le hLy.le hNx hNy hn2 hnN hmesh hreg (pIdx p.1, pIdx p.2))
    _ = Real.sqrt (Lx * Ly) * (Mt3 / 3) * τ n * maxStep τ N := by ring

private lemma abs_avg12_le {a b c B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) :
    |(a + 10 * b + c) / 12| ≤ B := by
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have h1 : |a + 10 * b + c| ≤ |a| + 10 * |b| + |c| := by
    calc |a + 10 * b + c| ≤ |a + 10 * b| + |c| := abs_add_le _ _
      _ ≤ |a| + |10 * b| + |c| := by gcongr; exact abs_add_le _ _
      _ = |a| + 10 * |b| + |c| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
  linarith

private lemma gridCoord_sub_step {L : ℝ} {N i : ℕ} (hi : 1 ≤ i) :
    gridCoord L N (i - 1) = gridCoord L N i - gridStep L N := by
  rw [gridCoord_def, gridCoord_def, Nat.cast_sub hi, Nat.cast_one]; ring

private lemma gridCoord_add_step (L : ℝ) (N i : ℕ) :
    gridCoord L N (i + 1) = gridCoord L N i + gridStep L N := by
  rw [gridCoord_def, gridCoord_def, Nat.cast_add, Nat.cast_one]; ring

/-- Dirichlet spatial truncation error bound `\eqref{Trun_err_s}` (`n \le N`):
`\|R_s^n\|_h \le C_7 h^4` where `h = \max(h_x, h_y)`. -/
theorem truncErrS_normH_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normH (gridStep Lx Nx) (gridStep Ly Ny) (truncErrS Lx Ly c Nx Ny u t n) ≤
      truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have htn : t n ∈ Set.Icc 0 T := hmesh.mem_Icc hnN
  have hMs6 : 0 ≤ Ms6 :=
    (abs_nonneg _).trans (hreg.2.2.2 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ (t n) htn).2.2.1
  let U := exactGrid Lx Ly Nx Ny u t n
  let uxx : GridFun Nx Ny :=
    sampleGrid Lx Ly Nx Ny (fun x y ↦ iteratedDeriv 2 (fun s ↦ u s y (t n)) x)
  let uyy : GridFun Nx Ny :=
    sampleGrid Lx Ly Nx Ny (fun x y ↦ iteratedDeriv 2 (fun s ↦ u x s (t n)) y)
  let ex : GridFun Nx Ny := compactX uxx - diff2X hx U
  let ey : GridFun Nx Ny := compactY uyy - diff2Y hy U
  have hsplit : truncErrS Lx Ly c Nx Ny u t n = c • (compactY ex + compactX ey) := by
    have hlap : laplacianGrid Lx Ly Nx Ny u t n = uxx + uyy := by ext p; simp [uxx, uyy]
    rw [truncErrS_def, hlap, compactOp_add, compactOp_eq_compactY_compactX uxx, compactOp_def uyy,
      compactLaplacian_def]
    simp only [ex, ey, compactY_sub, compactX_sub, U, hx, hy]
    ext p; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]; ring
  have hex : ∀ (i : Fin (Nx + 1)), 1 ≤ i.1 → i.1 + 1 ≤ Nx → ∀ j : Fin (Ny + 1),
      |ex (i, j)| ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 := by
    intro i hi1 hi2 j
    have hyj := gridCoord_mem_Icc hLy.le hNy j
    have hxl : 0 ≤ gridCoord Lx Nx i.1 - hx := by
      rw [← gridCoord_sub_step hi1]; exact (gridCoord_mem_Icc hLx.le hNx ⟨i.1 - 1, by omega⟩).1
    have hxr : gridCoord Lx Nx i.1 + hx ≤ Lx := by
      rw [← gridCoord_add_step]; exact (gridCoord_mem_Icc hLx.le hNx ⟨i.1 + 1, by omega⟩).2
    have hsub : Set.Icc (gridCoord Lx Nx i.1 - hx) (gridCoord Lx Nx i.1 + hx) ⊆ Set.Icc 0 Lx :=
      Set.Icc_subset_Icc hxl hxr
    have h1d := compact1D_truncation_error_le (f := fun s ↦ u s (gridCoord Ly Ny j.1) (t n))
      hhx (fun s hs ↦ (hreg.2.2.2 s (hsub hs) _ hyj _ htn).1.contDiffWithinAt)
      ((hreg.2.2.2 _ (hsub ⟨le_rfl, by linarith⟩) _ hyj _ htn).1.of_le (by norm_num))
      ((hreg.2.2.2 _ (hsub ⟨by linarith, le_rfl⟩) _ hyj _ htn).1.of_le (by norm_num))
      (fun s hs ↦ (hreg.2.2.2 s (hsub hs) _ hyj _ htn).2.2.1)
    dsimp only [ex]
    rw [Pi.sub_apply, compactX_apply_interior uxx hi1 hi2 j, diff2X_apply_interior hx U hi1 hi2 j]
    simpa only [uxx, U, sampleGrid_apply, exactGrid_apply, gridCoord_sub_step hi1,
      gridCoord_add_step] using h1d
  have hey : ∀ (i : Fin (Nx + 1)) (j : Fin (Ny + 1)), 1 ≤ j.1 → j.1 + 1 ≤ Ny →
      |ey (i, j)| ≤ (7 / 720 : ℝ) * Ms6 * hy ^ 4 := by
    intro i j hj1 hj2
    have hxi := gridCoord_mem_Icc hLx.le hNx i
    have hyl : 0 ≤ gridCoord Ly Ny j.1 - hy := by
      rw [← gridCoord_sub_step hj1]; exact (gridCoord_mem_Icc hLy.le hNy ⟨j.1 - 1, by omega⟩).1
    have hyr : gridCoord Ly Ny j.1 + hy ≤ Ly := by
      rw [← gridCoord_add_step]; exact (gridCoord_mem_Icc hLy.le hNy ⟨j.1 + 1, by omega⟩).2
    have hsub : Set.Icc (gridCoord Ly Ny j.1 - hy) (gridCoord Ly Ny j.1 + hy) ⊆ Set.Icc 0 Ly :=
      Set.Icc_subset_Icc hyl hyr
    have h1d := compact1D_truncation_error_le (f := fun s ↦ u (gridCoord Lx Nx i.1) s (t n))
      hhy (fun s hs ↦ (hreg.2.2.2 _ hxi s (hsub hs) _ htn).2.1.contDiffWithinAt)
      ((hreg.2.2.2 _ hxi _ (hsub ⟨le_rfl, by linarith⟩) _ htn).2.1.of_le (by norm_num))
      ((hreg.2.2.2 _ hxi _ (hsub ⟨by linarith, le_rfl⟩) _ htn).2.1.of_le (by norm_num))
      (fun s hs ↦ (hreg.2.2.2 _ hxi s (hsub hs) _ htn).2.2.2)
    dsimp only [ey]
    rw [Pi.sub_apply, compactY_apply_interior uyy i hj1 hj2, diff2Y_apply_interior hy U i hj1 hj2]
    simpa only [uyy, U, sampleGrid_apply, exactGrid_apply, gridCoord_sub_step hj1,
      gridCoord_add_step] using h1d
  have hpt : ∀ p : Fin (Nx - 1) × Fin (Ny - 1),
      |truncErrS Lx Ly c Nx Ny u t n (iIdx p.1, iIdx p.2)| ≤
        |c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4) := by
    intro ⟨i, j⟩
    have hi1 : 1 ≤ (iIdx i).1 := by dsimp; omega
    have hi2 : (iIdx i).1 + 1 ≤ Nx := by dsimp; omega
    have hj1 : 1 ≤ (iIdx j).1 := by dsimp; omega
    have hj2 : (iIdx j).1 + 1 ≤ Ny := by dsimp; omega
    have hcy : |compactY ex (iIdx i, iIdx j)| ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 := by
      rw [compactY_apply_interior ex _ hj1 hj2]
      exact abs_avg12_le (hex _ hi1 hi2 _) (hex _ hi1 hi2 _) (hex _ hi1 hi2 _)
    have hcx : |compactX ey (iIdx i, iIdx j)| ≤ (7 / 720 : ℝ) * Ms6 * hy ^ 4 := by
      rw [compactX_apply_interior ey hi1 hi2 _]
      exact abs_avg12_le (hey _ _ hj1 hj2) (hey _ _ hj1 hj2) (hey _ _ hj1 hj2)
    have hx4 : hx ^ 4 ≤ max hx hy ^ 4 := pow_le_pow_left₀ hhx.le (le_max_left hx hy) 4
    have hy4 : hy ^ 4 ≤ max hx hy ^ 4 := pow_le_pow_left₀ hhy.le (le_max_right hx hy) 4
    rw [hsplit, Pi.smul_apply, smul_eq_mul, Pi.add_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc |compactY ex (iIdx i, iIdx j) + compactX ey (iIdx i, iIdx j)|
        ≤ |compactY ex (iIdx i, iIdx j)| + |compactX ey (iIdx i, iIdx j)| := abs_add_le _ _
      _ ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 + (7 / 720 : ℝ) * Ms6 * hy ^ 4 := add_le_add hcy hcx
      _ ≤ (7 / 720 : ℝ) * Ms6 * max hx hy ^ 4 + (7 / 720 : ℝ) * Ms6 * max hx hy ^ 4 := by
          gcongr
      _ = (7 / 360 : ℝ) * Ms6 * max hx hy ^ 4 := by ring
  have hB : 0 ≤ |c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4) := by positivity
  rw [truncConstC7_def]
  calc normH hx hy (truncErrS Lx Ly c Nx Ny u t n)
      ≤ Real.sqrt (Lx * Ly) * (|c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4)) := by
        have harea : ((Nx : ℝ) * hx) * ((Ny : ℝ) * hy) = Lx * Ly := area_eq_mul_gridStep hNx hNy
        simpa only [harea] using normH_le_sqrt_area_mul_of_interior_le hhx.le hhy.le hB hpt
    _ = |c| * Real.sqrt (Lx * Ly) * ((7 / 360 : ℝ) * Ms6) * max hx hy ^ 4 := by ring

private lemma periodic_add_zsmul {φ : ℝ → ℝ} {L : ℝ} (hper : ∀ x, φ (x + L) = φ x) :
    ∀ (k : ℤ) (x : ℝ), φ (x + (k : ℝ) * L) = φ x := by
  intro k
  induction k using Int.induction_on with
  | zero => intro x; simp
  | succ m ih =>
    intro x
    have hcast : (((m : ℤ) + 1 : ℤ) : ℝ) = ((m : ℤ) : ℝ) + 1 := by push_cast; rfl
    rw [hcast, show x + (((m : ℤ) : ℝ) + 1) * L = (x + ((m : ℤ) : ℝ) * L) + L by ring, hper, ih]
  | pred m ih =>
    intro x
    have hcast : ((-(m : ℤ) - 1 : ℤ) : ℝ) = ((-(m : ℤ) : ℤ) : ℝ) - 1 := by push_cast; ring
    rw [hcast, show x + (((-(m : ℤ) : ℤ) : ℝ) - 1) * L = (x + ((-(m : ℤ) : ℤ) : ℝ) * L) - L by
      ring]
    have h1 := hper ((x + ((-(m : ℤ) : ℤ) : ℝ) * L) - L)
    rw [sub_add_cancel] at h1
    rw [← h1, ih]

private lemma periodic_iteratedDeriv {φ : ℝ → ℝ} {L : ℝ} (hper : ∀ x, φ (x + L) = φ x) :
    ∀ (k : ℕ) (x : ℝ), iteratedDeriv k φ (x + L) = iteratedDeriv k φ x := by
  intro k
  induction k with
  | zero => intro x; simpa only [iteratedDeriv_zero] using hper x
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m φ = fun y ↦ iteratedDeriv m φ (y + L) := funext fun y ↦ (ih y).symm
    conv_rhs => rw [hfun]
    exact (deriv_comp_add_const (iteratedDeriv m φ) L x).symm

private lemma periodic_extend_reg {φ : ℝ → ℝ} {L M6 : ℝ} (hL : 0 < L)
    (hper : ∀ x, φ (x + L) = φ x)
    (hreg : ∀ x ∈ Set.Icc 0 L, ContDiffAt ℝ 6 φ x ∧ |iteratedDeriv 6 φ x| ≤ M6) (z : ℝ) :
    ContDiffAt ℝ 6 φ z ∧ |iteratedDeriv 6 φ z| ≤ M6 := by
  set k : ℤ := ⌊z / L⌋
  set s : ℝ := z - (k : ℝ) * L
  have hs_lo : 0 ≤ s := by
    have hk : (k : ℝ) ≤ z / L := Int.floor_le (z / L)
    have := (le_div_iff₀ hL).mp hk; dsimp only [s]; linarith
  have hs_hi : s ≤ L := by
    have hk : z / L < (k : ℝ) + 1 := Int.lt_floor_add_one (z / L)
    have := (div_lt_iff₀ hL).mp hk; dsimp only [s]; linarith
  have hshift : (fun y ↦ φ (y - (k : ℝ) * L)) = φ := funext fun y ↦ by
    have h1 := periodic_add_zsmul hper k (y - (k : ℝ) * L)
    rw [sub_add_cancel] at h1
    exact h1.symm
  have hcd : ContDiffAt ℝ 6 φ z := by
    have hsub_cd : ContDiffAt ℝ 6 (fun y : ℝ ↦ y - (k : ℝ) * L) z :=
      ContDiffAt.sub contDiffAt_id contDiffAt_const
    have h1 : ContDiffAt ℝ 6 (fun y ↦ φ (y - (k : ℝ) * L)) z :=
      (hreg s ⟨hs_lo, hs_hi⟩).1.comp z hsub_cd
    rwa [hshift] at h1
  have hd : iteratedDeriv 6 φ z = iteratedDeriv 6 φ s := by
    have hper6 : ∀ x, iteratedDeriv 6 φ (x + L) = iteratedDeriv 6 φ x :=
      periodic_iteratedDeriv hper 6
    have := periodic_add_zsmul hper6 k s
    rwa [show s + (k : ℝ) * L = z by dsimp only [s]; ring] at this
  exact ⟨hcd, hd ▸ (hreg s ⟨hs_lo, hs_hi⟩).2⟩

private lemma periodic_wrapPred_eq {φ : ℝ → ℝ} {L : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ x, φ (x + L) = φ x) {i : Fin (N + 1)} (hi : 1 ≤ i.1) :
    φ (gridCoord L N (wrapPred N i).1) = φ (gridCoord L N i.1 - gridStep L N) := by
  by_cases h1 : i.1 = 1
  · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext h1
    rw [hi_eq, wrapPred_one hN, Fin.val_last, gridCoord_last (by omega : N ≠ 0)]
    have hsub : gridCoord L N 1 - gridStep L N = 0 := by rw [gridCoord_def]; simp
    rw [hsub]; simpa only [zero_add] using hper 0
  · rw [wrapPred_interior (by omega), gridCoord_sub_step hi]

private lemma periodic_wrapSucc_eq {φ : ℝ → ℝ} {L : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hper : ∀ x, φ (x + L) = φ x) {i : Fin (N + 1)} (hi : 1 ≤ i.1) :
    φ (gridCoord L N (wrapSucc N i).1) = φ (gridCoord L N i.1 + gridStep L N) := by
  by_cases hlast : i.1 = N
  · have hw : (wrapSucc N i).1 = 1 := by rw [wrapSucc_def]; simp [hlast, hN]
    rw [hw, hlast, gridCoord_last (by omega : N ≠ 0), gridCoord_def, Nat.cast_one, one_mul,
      add_comm L]
    exact (hper (gridStep L N)).symm
  · have hi2 : i.1 + 1 ≤ N := by omega
    rw [wrapSucc_interior hi hi2, gridCoord_add_step]

/-- Periodic spatial truncation error bound (`n \le N`):
`\|R_s^n\|_h \le C_7 h^4` where `h = \max(h_x, h_y)`. -/
theorem truncErrSPer_normPer_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrSPer Lx Ly c Nx Ny u t n) ≤
      truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 := by
  set hx := gridStep Lx Nx
  set hy := gridStep Ly Ny
  have hhx : 0 < hx := gridStep_pos hLx (by omega)
  have hhy : 0 < hy := gridStep_pos hLy (by omega)
  have htn : t n ∈ Set.Icc 0 T := hmesh.mem_Icc hnN
  have hMs6 : 0 ≤ Ms6 :=
    (abs_nonneg _).trans (hreg.1.2.2.2 0 ⟨le_rfl, hLx.le⟩ 0 ⟨le_rfl, hLy.le⟩ (t n) htn).2.2.1
  let U := exactGrid Lx Ly Nx Ny u t n
  let uxx : GridFun Nx Ny :=
    sampleGrid Lx Ly Nx Ny (fun x y ↦ iteratedDeriv 2 (fun s ↦ u s y (t n)) x)
  let uyy : GridFun Nx Ny :=
    sampleGrid Lx Ly Nx Ny (fun x y ↦ iteratedDeriv 2 (fun s ↦ u x s (t n)) y)
  let ex : GridFun Nx Ny := compactXPer uxx - diff2XPer hx U
  let ey : GridFun Nx Ny := compactYPer uyy - diff2YPer hy U
  have hsplit : truncErrSPer Lx Ly c Nx Ny u t n = c • (compactYPer ex + compactXPer ey) := by
    have hlap : laplacianGrid Lx Ly Nx Ny u t n = uxx + uyy := by ext p; simp [uxx, uyy]
    rw [truncErrSPer_def, hlap, compactOpPer_add, compactOpPer_eq_compactYPer_compactXPer uxx,
      compactOpPer_def uyy, compactLaplacianPer_def]
    simp only [ex, ey, compactYPer_sub, compactXPer_sub, U, hx, hy]
    ext p; simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply]; ring
  have hex : ∀ (i : Fin (Nx + 1)), 1 ≤ i.1 → ∀ j : Fin (Ny + 1),
      |ex (i, j)| ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 := by
    intro i hi1 j
    have hyj := gridCoord_mem_Icc hLy.le hNy j
    let φx : ℝ → ℝ := fun r ↦ u r (gridCoord Ly Ny j.1) (t n)
    have hper_x : ∀ x, φx (x + Lx) = φx x := fun x ↦ hreg.2.1 x _ _
    have hglob : ∀ s, ContDiffAt ℝ 6 φx s ∧ |iteratedDeriv 6 φx s| ≤ Ms6 :=
      periodic_extend_reg hLx hper_x fun s hs ↦
        ⟨(hreg.1.2.2.2 s hs _ hyj _ htn).1, (hreg.1.2.2.2 s hs _ hyj _ htn).2.2.1⟩
    have h1d := compact1D_truncation_error_le (a := gridCoord Lx Nx i.1) hhx
      (fun s _ ↦ (hglob s).1.contDiffWithinAt)
      ((hglob _).1.of_le (by norm_num)) ((hglob _).1.of_le (by norm_num))
      (fun s _ ↦ (hglob s).2)
    have hper_xx : ∀ x, iteratedDeriv 2 φx (x + Lx) = iteratedDeriv 2 φx x :=
      periodic_iteratedDeriv hper_x 2
    dsimp only [ex]
    rw [Pi.sub_apply, compactXPer_apply, diff2XPer_apply]
    simp only [uxx, U, sampleGrid_apply, exactGrid_apply]
    change |(iteratedDeriv 2 φx (gridCoord Lx Nx (wrapPred Nx i).1) +
        10 * iteratedDeriv 2 φx (gridCoord Lx Nx i.1) +
        iteratedDeriv 2 φx (gridCoord Lx Nx (wrapSucc Nx i).1)) / 12 -
        (φx (gridCoord Lx Nx (wrapSucc Nx i).1) - 2 * φx (gridCoord Lx Nx i.1) +
        φx (gridCoord Lx Nx (wrapPred Nx i).1)) / hx ^ 2| ≤ _
    rwa [periodic_wrapPred_eq hNx hper_xx hi1, periodic_wrapSucc_eq hNx hper_xx hi1,
      periodic_wrapSucc_eq hNx hper_x hi1, periodic_wrapPred_eq hNx hper_x hi1]
  have hey : ∀ (i : Fin (Nx + 1)) (j : Fin (Ny + 1)), 1 ≤ j.1 →
      |ey (i, j)| ≤ (7 / 720 : ℝ) * Ms6 * hy ^ 4 := by
    intro i j hj1
    have hxi := gridCoord_mem_Icc hLx.le hNx i
    let φy : ℝ → ℝ := fun r ↦ u (gridCoord Lx Nx i.1) r (t n)
    have hper_y : ∀ y, φy (y + Ly) = φy y := fun y ↦ hreg.2.2 _ y _
    have hglob : ∀ s, ContDiffAt ℝ 6 φy s ∧ |iteratedDeriv 6 φy s| ≤ Ms6 :=
      periodic_extend_reg hLy hper_y fun s hs ↦
        ⟨(hreg.1.2.2.2 _ hxi s hs _ htn).2.1, (hreg.1.2.2.2 _ hxi s hs _ htn).2.2.2⟩
    have h1d := compact1D_truncation_error_le (a := gridCoord Ly Ny j.1) hhy
      (fun s _ ↦ (hglob s).1.contDiffWithinAt)
      ((hglob _).1.of_le (by norm_num)) ((hglob _).1.of_le (by norm_num))
      (fun s _ ↦ (hglob s).2)
    have hper_yy : ∀ y, iteratedDeriv 2 φy (y + Ly) = iteratedDeriv 2 φy y :=
      periodic_iteratedDeriv hper_y 2
    dsimp only [ey]
    rw [Pi.sub_apply, compactYPer_apply, diff2YPer_apply]
    simp only [uyy, U, sampleGrid_apply, exactGrid_apply]
    change |(iteratedDeriv 2 φy (gridCoord Ly Ny (wrapPred Ny j).1) +
        10 * iteratedDeriv 2 φy (gridCoord Ly Ny j.1) +
        iteratedDeriv 2 φy (gridCoord Ly Ny (wrapSucc Ny j).1)) / 12 -
        (φy (gridCoord Ly Ny (wrapSucc Ny j).1) - 2 * φy (gridCoord Ly Ny j.1) +
        φy (gridCoord Ly Ny (wrapPred Ny j).1)) / hy ^ 2| ≤ _
    rwa [periodic_wrapPred_eq hNy hper_yy hj1, periodic_wrapSucc_eq hNy hper_yy hj1,
      periodic_wrapSucc_eq hNy hper_y hj1, periodic_wrapPred_eq hNy hper_y hj1]
  have hpt : ∀ p : Fin Nx × Fin Ny,
      |truncErrSPer Lx Ly c Nx Ny u t n (pIdx p.1, pIdx p.2)| ≤
        |c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4) := by
    intro ⟨i, j⟩
    have hi1 : 1 ≤ (pIdx i).1 := by dsimp; omega
    have hj1 : 1 ≤ (pIdx j).1 := by dsimp; omega
    have hcy : |compactYPer ex (pIdx i, pIdx j)| ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 := by
      rw [compactYPer_apply]
      exact abs_avg12_le (hex _ hi1 _) (hex _ hi1 _) (hex _ hi1 _)
    have hcx : |compactXPer ey (pIdx i, pIdx j)| ≤ (7 / 720 : ℝ) * Ms6 * hy ^ 4 := by
      rw [compactXPer_apply]
      exact abs_avg12_le (hey _ _ hj1) (hey _ _ hj1) (hey _ _ hj1)
    have hx4 : hx ^ 4 ≤ max hx hy ^ 4 := pow_le_pow_left₀ hhx.le (le_max_left hx hy) 4
    have hy4 : hy ^ 4 ≤ max hx hy ^ 4 := pow_le_pow_left₀ hhy.le (le_max_right hx hy) 4
    rw [hsplit, Pi.smul_apply, smul_eq_mul, Pi.add_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    calc |compactYPer ex (pIdx i, pIdx j) + compactXPer ey (pIdx i, pIdx j)|
        ≤ |compactYPer ex (pIdx i, pIdx j)| + |compactXPer ey (pIdx i, pIdx j)| := abs_add_le _ _
      _ ≤ (7 / 720 : ℝ) * Ms6 * hx ^ 4 + (7 / 720 : ℝ) * Ms6 * hy ^ 4 := add_le_add hcy hcx
      _ ≤ (7 / 720 : ℝ) * Ms6 * max hx hy ^ 4 + (7 / 720 : ℝ) * Ms6 * max hx hy ^ 4 := by
          gcongr
      _ = (7 / 360 : ℝ) * Ms6 * max hx hy ^ 4 := by ring
  have hB : 0 ≤ |c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4) := by positivity
  rw [truncConstC7_def]
  calc normPer hx hy (truncErrSPer Lx Ly c Nx Ny u t n)
      ≤ Real.sqrt (Lx * Ly) * (|c| * ((7 / 360 : ℝ) * Ms6 * max hx hy ^ 4)) := by
        have harea : ((Nx : ℝ) * hx) * ((Ny : ℝ) * hy) = Lx * Ly := area_eq_mul_gridStep hNx hNy
        simpa only [harea] using normPer_le_sqrt_area_mul_of_pos_le hhx.le hhy.le hB hpt
    _ = |c| * Real.sqrt (Lx * Ly) * ((7 / 360 : ℝ) * Ms6) * max hx hy ^ 4 := by ring

/-- Combined Dirichlet total truncation error bound at `n = 1`. -/
theorem truncErr_normH_one_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normH (gridStep Lx Nx) (gridStep Ly Ny) (truncErr Lx Ly c Nx Ny u t τ 1) ≤
      truncConstC5 Lx Ly Mt2 * τ 1 +
        truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 :=
  (truncErr_def Lx Ly c Nx Ny u t τ 1 ▸
    normH_add_le (gridStep_pos hLx (by omega)).le (gridStep_pos hLy (by omega)).le _ _).trans
    (add_le_add (truncErrT_normH_one_le hLx hLy hNx hNy hN hmesh hreg)
      (truncErrS_normH_le hLx hLy hNx hNy hN hmesh hreg))

/-- Combined Dirichlet total truncation error bound for `2 \le n \le N`. -/
theorem truncErr_normH_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ} {g u : ℝ → ℝ → ℝ → ℝ}
    {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly) (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny)
    (hn2 : 2 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normH (gridStep Lx Nx) (gridStep Ly Ny) (truncErr Lx Ly c Nx Ny u t τ n) ≤
      truncConstC6 Lx Ly Mt3 * τ n * maxStep τ N +
        truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 :=
  (truncErr_def Lx Ly c Nx Ny u t τ n ▸
    normH_add_le (gridStep_pos hLx (by omega)).le (gridStep_pos hLy (by omega)).le _ _).trans
    (add_le_add (truncErrT_normH_le hLx hLy hNx hNy hn2 hnN hmesh hreg)
      (truncErrS_normH_le hLx hLy hNx hNy hnN hmesh hreg))

/-- Combined periodic total truncation error bound at `n = 1`. -/
theorem truncErrPer_normPer_one_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hN : 1 ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrPer Lx Ly c Nx Ny u t τ 1) ≤
      truncConstC5 Lx Ly Mt2 * τ 1 +
        truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 :=
  (truncErrPer_def Lx Ly c Nx Ny u t τ 1 ▸
    normPer_add_le (gridStep_pos hLx (by omega)).le (gridStep_pos hLy (by omega)).le _ _).trans
    (add_le_add (truncErrTPer_normPer_one_le hLx hLy hNx hNy hN hmesh hreg.1)
      (truncErrSPer_normPer_le hLx hLy hNx hNy hN hmesh hreg))

/-- Combined periodic total truncation error bound for `2 \le n \le N`. -/
theorem truncErrPer_normPer_le {c Lx Ly T m M Mt2 Mt3 Ms6 : ℝ} {f : ℝ → ℝ}
    {g u : ℝ → ℝ → ℝ → ℝ} {t τ : ℕ → ℝ} {N n : ℕ} (hLx : 0 < Lx) (hLy : 0 < Ly)
    (hNx : 1 ≤ Nx) (hNy : 1 ≤ Ny) (hn2 : 2 ≤ n) (hnN : n ≤ N) (hmesh : IsTimeMesh t τ N T)
    (hreg : IsPeriodicRegularSolution c f g u Lx Ly T m M Mt2 Mt3 Ms6) :
    normPer (gridStep Lx Nx) (gridStep Ly Ny) (truncErrPer Lx Ly c Nx Ny u t τ n) ≤
      truncConstC6 Lx Ly Mt3 * τ n * maxStep τ N +
        truncConstC7 Lx Ly c Ms6 * max (gridStep Lx Nx) (gridStep Ly Ny) ^ 4 :=
  (truncErrPer_def Lx Ly c Nx Ny u t τ n ▸
    normPer_add_le (gridStep_pos hLx (by omega)).le (gridStep_pos hLy (by omega)).le _ _).trans
    (add_le_add (truncErrTPer_normPer_le hLx hLy hNx hNy hn2 hnN hmesh hreg.1)
      (truncErrSPer_normPer_le hLx hLy hNx hNy hnN hmesh hreg))

end PDETruncation

end Papers.arxiv_2310_09599
