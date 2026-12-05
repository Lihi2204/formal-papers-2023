module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Papers.arxiv_2301_03707.SchubertCell
public import Papers.arxiv_2301_03707.Thickening

/-!
# Hyperboloid Model, Reference Norms, and Isometric $O(V', q')$ Action

This module formalizes the hyperbolic space model $\mathbb{H}(V', q')$ inside the Lorentzian
orthogonal complement $V' = (\mathrm{span}(e, f))^\perp$, positive-definite reference norms
$\|w\|_x$, hyperbolic distance $d(x, y) = \mathrm{arcosh}(-\langle x, y \rangle)$, and the full
isometric action of $O(V', q')$ on $\mathbb{H}(V', q')$ with its operator-norm bound for
Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine group actions*
(`arXiv:2301.03707v1`).

## Main declarations

* `Papers.arxiv_2301_03707.OppositeFrame.Hyperboloid`: upper sheet $\mathbb{H}(V', q')$ of
  the two-sheeted hyperboloid $\{ x \in V' \mid q(x) = -1,\ \langle o, x \rangle < 0 \}$.
* `Papers.arxiv_2301_03707.OppositeFrame.refNorm`: positive-definite reference norm on $V'$
  associated to a basepoint $x \in \mathbb{H}(V', q')$.
* `Papers.arxiv_2301_03707.OppositeFrame.hypDist`: hyperbolic distance
  $d(x, y) = \mathrm{arcosh}(-\langle x, y \rangle)$ on $\mathbb{H}(V', q')$.
* `Papers.arxiv_2301_03707.OppositeFrame.hypAct`: full isometric action of $O(V', q')$ on
  $\mathbb{H}(V', q')$ and exact operator norm bound `refNorm_lorentzOrth_le`.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

/-! ### 1. Hyperboloid Model $\mathbb{H}(V', q')$ and Positive-Definite Reference Norms -/

/-- The hyperboloid model $\mathbb{H}(V', q')$ inside $V' = F.\mathrm{lorentzSubspace}$,
selected as the sheet containing $o = F.\mathrm{timelikeVec}$. -/
abbrev Hyperboloid : Type :=
  { x : F.lorentzSubspace // quadForm n x.1 = -1 ∧ bilinForm n F.timelikeVec.1 x.1 < 0 }

@[simp]
theorem Hyperboloid.quadForm_val (x : F.Hyperboloid) : quadForm n x.1.1 = -1 := x.2.1

@[simp]
theorem Hyperboloid.bilinForm_self (x : F.Hyperboloid) : bilinForm n x.1.1 x.1.1 = -1 := by
  rw [← quadForm_apply_eq_bilinForm_self, x.2.1]

theorem Hyperboloid.bilinForm_timelikeVec_neg (x : F.Hyperboloid) :
    bilinForm n F.timelikeVec.1 x.1.1 < 0 := x.2.2

/-- The basepoint $o = F.\mathrm{timelikeVec} \in \mathbb{H}(V', q')$. -/
noncomputable def hypOrigin : F.Hyperboloid :=
  ⟨F.timelikeVec, F.quadForm_timelikeVec, by rw [F.bilinForm_timelikeVec_self]; norm_num⟩

@[simp]
theorem coe_hypOrigin : (F.hypOrigin : F.lorentzSubspace) = F.timelikeVec := by rfl

private theorem cauchy_schwarz_of_ortho_timelikeVec {u v : F.lorentzSubspace}
    (hu : bilinForm n F.timelikeVec.1 u.1 = 0) (hv : bilinForm n F.timelikeVec.1 v.1 = 0) :
    (bilinForm n u.1 v.1) ^ 2 ≤ quadForm n u.1 * quadForm n v.1 := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  · have hqv : 0 < quadForm n v.1 := F.quadForm_pos_of_ortho_timelikeVec hv hv_ne
    let w : F.lorentzSubspace := quadForm n v.1 • u - bilinForm n u.1 v.1 • v
    have hw_orth : bilinForm n F.timelikeVec.1 w.1 = 0 := by
      simp [w, hu, hv]
    have hqw : 0 ≤ quadForm n w.1 := F.quadForm_nonneg_of_ortho_timelikeVec hw_orth
    have hcalc : quadForm n w.1 =
        quadForm n v.1 * (quadForm n u.1 * quadForm n v.1 - (bilinForm n u.1 v.1) ^ 2) := by
      simp only [w, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [hcalc] at hqw
    nlinarith

/-- Reverse Cauchy–Schwarz against the origin: $\langle o, x \rangle \le -1$ for all
$x \in \mathbb{H}(V', q')$. -/
theorem bilinForm_timelikeVec_le_neg_one (x : F.Hyperboloid) :
    bilinForm n F.timelikeVec.1 x.1.1 ≤ -1 := by
  let a : ℝ := -bilinForm n F.timelikeVec.1 x.1.1
  have ha_pos : 0 < a := neg_pos.mpr x.2.2
  let u : F.lorentzSubspace := x.1 - a • F.timelikeVec
  have hu : bilinForm n F.timelikeVec.1 u.1 = 0 := by
    simp only [u, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      F.bilinForm_timelikeVec_self, a]
    ring
  have hqu : 0 ≤ quadForm n u.1 := F.quadForm_nonneg_of_ortho_timelikeVec hu
  have hcalc : quadForm n u.1 = a ^ 2 - 1 := by
    simp only [u, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
      x.2.1, F.quadForm_timelikeVec, LinearMap.map_smul, smul_eq_mul,
      bilinForm_comm n x.1.1 F.timelikeVec.1, a]
    ring
  rw [hcalc] at hqu
  nlinarith

private theorem bilinForm_timelikeVec_sub_proj (w : F.lorentzSubspace) :
    bilinForm n F.timelikeVec.1 (w - (-bilinForm n F.timelikeVec.1 w.1) • F.timelikeVec).1 = 0 := by
  simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
    F.bilinForm_timelikeVec_self]
  ring

private theorem quadForm_sub_proj_timelikeVec (w : F.lorentzSubspace) :
    quadForm n (w - (-bilinForm n F.timelikeVec.1 w.1) • F.timelikeVec).1 =
      quadForm n w.1 + (-bilinForm n F.timelikeVec.1 w.1) ^ 2 := by
  simp only [Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
    F.quadForm_timelikeVec, LinearMap.map_smul, smul_eq_mul,
    bilinForm_comm n w.1 F.timelikeVec.1]
  ring

/-- Reverse Cauchy–Schwarz on $\mathbb{H}(V', q')$: $-\langle x, y \rangle \ge 1$ for all
$x, y \in \mathbb{H}(V', q')$. -/
theorem one_le_neg_bilinForm (x y : F.Hyperboloid) :
    1 ≤ -bilinForm n x.1.1 y.1.1 := by
  let a : ℝ := -bilinForm n F.timelikeVec.1 x.1.1
  let b : ℝ := -bilinForm n F.timelikeVec.1 y.1.1
  have ha : 1 ≤ a := by linarith [F.bilinForm_timelikeVec_le_neg_one x]
  have hb : 1 ≤ b := by linarith [F.bilinForm_timelikeVec_le_neg_one y]
  let u : F.lorentzSubspace := x.1 - a • F.timelikeVec
  let v : F.lorentzSubspace := y.1 - b • F.timelikeVec
  have hu : bilinForm n F.timelikeVec.1 u.1 = 0 := F.bilinForm_timelikeVec_sub_proj x.1
  have hv : bilinForm n F.timelikeVec.1 v.1 = 0 := F.bilinForm_timelikeVec_sub_proj y.1
  have hqu : quadForm n u.1 = a ^ 2 - 1 := by
    have h := F.quadForm_sub_proj_timelikeVec x.1; rw [x.2.1] at h; linarith
  have hqv : quadForm n v.1 = b ^ 2 - 1 := by
    have h := F.quadForm_sub_proj_timelikeVec y.1; rw [y.2.1] at h; linarith
  have hcs := F.cauchy_schwarz_of_ortho_timelikeVec hu hv
  rw [hqu, hqv] at hcs
  have huv : bilinForm n u.1 v.1 = bilinForm n x.1.1 y.1.1 + a * b := by
    simp only [u, v, Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
      bilinForm_comm n x.1.1 F.timelikeVec.1, a, b]
    rw [F.bilinForm_timelikeVec_self]
    ring
  have hsq : (bilinForm n u.1 v.1) ^ 2 ≤ (a * b - 1) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hab : 0 ≤ a * b - 1 := by nlinarith
  have hle : bilinForm n u.1 v.1 ≤ a * b - 1 := by nlinarith
  linarith

private theorem bilinForm_sub_proj_eq_of_ortho (x : F.Hyperboloid) {w : F.lorentzSubspace}
    (hw : bilinForm n x.1.1 w.1 = 0) :
    bilinForm n (x.1 - (-bilinForm n F.timelikeVec.1 x.1.1) • F.timelikeVec).1
      (w - (-bilinForm n F.timelikeVec.1 w.1) • F.timelikeVec).1 =
      (-bilinForm n F.timelikeVec.1 x.1.1) * (-bilinForm n F.timelikeVec.1 w.1) := by
  simp only [Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    bilinForm_comm n x.1.1 F.timelikeVec.1, hw]
  rw [F.bilinForm_timelikeVec_self]
  ring

/-- Non-negativity of $q$ on $x^\perp \subset V'$ for any $x \in \mathbb{H}(V', q')$. -/
theorem quadForm_nonneg_of_ortho_hyp (x : F.Hyperboloid) {w : F.lorentzSubspace}
    (hw : bilinForm n x.1.1 w.1 = 0) : 0 ≤ quadForm n w.1 := by
  let a : ℝ := -bilinForm n F.timelikeVec.1 x.1.1
  let c : ℝ := -bilinForm n F.timelikeVec.1 w.1
  have ha : 1 ≤ a := by linarith [F.bilinForm_timelikeVec_le_neg_one x]
  have hcs := F.cauchy_schwarz_of_ortho_timelikeVec
    (F.bilinForm_timelikeVec_sub_proj x.1) (F.bilinForm_timelikeVec_sub_proj w)
  have hqv_nn : 0 ≤ quadForm n (w - c • F.timelikeVec).1 :=
    F.quadForm_nonneg_of_ortho_timelikeVec (F.bilinForm_timelikeVec_sub_proj w)
  rw [F.quadForm_sub_proj_timelikeVec x.1, x.2.1, F.quadForm_sub_proj_timelikeVec w,
    F.bilinForm_sub_proj_eq_of_ortho x hw] at hcs
  rw [F.quadForm_sub_proj_timelikeVec w] at hqv_nn
  change (a * c) ^ 2 ≤ (-1 + a ^ 2) * (quadForm n w.1 + c ^ 2) at hcs
  change 0 ≤ quadForm n w.1 + c ^ 2 at hqv_nn
  by_contra hneg
  push Not at hneg
  rcases eq_or_lt_of_le ha with h1 | hgt
  · have hc0 : c = 0 := by rw [← h1] at hcs; nlinarith
    rw [hc0] at hqv_nn
    linarith
  · have ha1_pos : 0 < a ^ 2 - 1 := by nlinarith
    have hprod : (a ^ 2 - 1) * quadForm n w.1 < 0 := mul_neg_of_pos_of_neg ha1_pos hneg
    nlinarith [sq_nonneg c]

/-- Strict positive-definiteness of $q$ on $x^\perp \subset V'$ for any
$x \in \mathbb{H}(V', q')$. -/
theorem quadForm_pos_of_ortho_hyp (x : F.Hyperboloid) {w : F.lorentzSubspace}
    (hw : bilinForm n x.1.1 w.1 = 0) (hne : w ≠ 0) : 0 < quadForm n w.1 := by
  rcases lt_or_eq_of_le (F.quadForm_nonneg_of_ortho_hyp x hw) with hlt | heq
  · exact hlt
  · exfalso
    let a : ℝ := -bilinForm n F.timelikeVec.1 x.1.1
    let c : ℝ := -bilinForm n F.timelikeVec.1 w.1
    have ha : 1 ≤ a := by linarith [F.bilinForm_timelikeVec_le_neg_one x]
    let v : F.lorentzSubspace := w - c • F.timelikeVec
    have hv : bilinForm n F.timelikeVec.1 v.1 = 0 := F.bilinForm_timelikeVec_sub_proj w
    have hcs := F.cauchy_schwarz_of_ortho_timelikeVec
      (F.bilinForm_timelikeVec_sub_proj x.1) hv
    rw [F.quadForm_sub_proj_timelikeVec x.1, x.2.1, F.quadForm_sub_proj_timelikeVec w,
      ← heq, zero_add, F.bilinForm_sub_proj_eq_of_ortho x hw] at hcs
    change (a * c) ^ 2 ≤ (-1 + a ^ 2) * c ^ 2 at hcs
    have hc : c = 0 := by nlinarith
    have hqv0 : quadForm n v.1 = 0 := by
      have h := F.quadForm_sub_proj_timelikeVec w
      rw [← heq] at h
      change quadForm n v.1 = 0 + c ^ 2 at h
      rw [hc] at h; linarith
    have hv0 : v = 0 := by
      by_contra hv_ne
      exact ne_of_gt (F.quadForm_pos_of_ortho_timelikeVec hv hv_ne) hqv0
    have hw0 : w = 0 := by
      have : w - c • F.timelikeVec = 0 := hv0
      rw [hc, zero_smul, sub_zero] at this
      exact this
    exact hne hw0

private theorem cauchy_schwarz_of_ortho_hyp (x : F.Hyperboloid) {u v : F.lorentzSubspace}
    (hu : bilinForm n x.1.1 u.1 = 0) (hv : bilinForm n x.1.1 v.1 = 0) :
    (bilinForm n u.1 v.1) ^ 2 ≤ quadForm n u.1 * quadForm n v.1 := by
  rcases eq_or_ne v 0 with rfl | hv_ne
  · simp
  · have hqv : 0 < quadForm n v.1 := F.quadForm_pos_of_ortho_hyp x hv hv_ne
    let w : F.lorentzSubspace := quadForm n v.1 • u - bilinForm n u.1 v.1 • v
    have hw_orth : bilinForm n x.1.1 w.1 = 0 := by simp [w, hu, hv]
    have hqw : 0 ≤ quadForm n w.1 := F.quadForm_nonneg_of_ortho_hyp x hw_orth
    have hcalc : quadForm n w.1 =
        quadForm n v.1 * (quadForm n u.1 * quadForm n v.1 - (bilinForm n u.1 v.1) ^ 2) := by
      simp only [w, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
    rw [hcalc] at hqw
    nlinarith

/-- Positive-definite reference squared norm on $V'$ at $x \in \mathbb{H}(V', q')$:
$\|w\|_x^2 = q(w) + 2 \langle x, w \rangle^2$. -/
noncomputable def refNormSq (x : F.Hyperboloid) (w : F.lorentzSubspace) : ℝ :=
  quadForm n w.1 + 2 * (bilinForm n x.1.1 w.1) ^ 2

/-- Positive-definite reference norm on $V'$ at $x \in \mathbb{H}(V', q')$:
$\|w\|_x = \sqrt{q(w) + 2 \langle x, w \rangle^2}$. -/
noncomputable def refNorm (x : F.Hyperboloid) (w : F.lorentzSubspace) : ℝ :=
  Real.sqrt (F.refNormSq x w)

theorem refNormSq_eq (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNormSq x w = quadForm n w.1 + 2 * (bilinForm n x.1.1 w.1) ^ 2 := by rfl

theorem refNorm_eq (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNorm x w = Real.sqrt (F.refNormSq x w) := by rfl

private theorem refNormSq_decomp (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNormSq x w =
      (bilinForm n x.1.1 w.1) ^ 2 +
        quadForm n (w + bilinForm n x.1.1 w.1 • x.1).1 := by
  simp only [refNormSq, Submodule.coe_add, Submodule.coe_smul, quadForm_add, quadForm_smul,
    x.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n w.1 x.1.1]
  ring

theorem refNormSq_nonneg (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    0 ≤ F.refNormSq x w := by
  rw [F.refNormSq_decomp x w]
  have horth : bilinForm n x.1.1 (w + bilinForm n x.1.1 w.1 • x.1).1 = 0 := by
    simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
      x.bilinForm_self]; ring
  linarith [sq_nonneg (bilinForm n x.1.1 w.1), F.quadForm_nonneg_of_ortho_hyp x horth]

theorem refNorm_nonneg (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    0 ≤ F.refNorm x w :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_refNorm (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNorm x w ^ 2 = F.refNormSq x w :=
  Real.sq_sqrt (F.refNormSq_nonneg x w)

theorem refNormSq_eq_zero_iff (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNormSq x w = 0 ↔ w = 0 := by
  constructor
  · intro h
    rw [F.refNormSq_decomp x w] at h
    have horth : bilinForm n x.1.1 (w + bilinForm n x.1.1 w.1 • x.1).1 = 0 := by
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, smul_eq_mul,
        x.bilinForm_self]; ring
    have hqnn := F.quadForm_nonneg_of_ortho_hyp x horth
    have hbx : bilinForm n x.1.1 w.1 = 0 := by nlinarith [sq_nonneg (bilinForm n x.1.1 w.1)]
    have hq0 : quadForm n (w + bilinForm n x.1.1 w.1 • x.1).1 = 0 := by
      nlinarith [sq_nonneg (bilinForm n x.1.1 w.1)]
    have hw_orth : w + bilinForm n x.1.1 w.1 • x.1 = 0 := by
      by_contra hne
      exact ne_of_gt (F.quadForm_pos_of_ortho_hyp x horth hne) hq0
    simpa [hbx] using hw_orth
  · rintro rfl
    simp [refNormSq]

theorem refNorm_eq_zero_iff (x : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNorm x w = 0 ↔ w = 0 := by
  rw [refNorm, Real.sqrt_eq_zero (F.refNormSq_nonneg x w), F.refNormSq_eq_zero_iff]

@[simp]
theorem refNorm_zero (x : F.Hyperboloid) : F.refNorm x 0 = 0 :=
  (F.refNorm_eq_zero_iff x 0).mpr rfl

theorem refNorm_smul (x : F.Hyperboloid) (c : ℝ) (w : F.lorentzSubspace) :
    F.refNorm x (c • w) = |c| * F.refNorm x w := by
  have hsq : F.refNormSq x (c • w) = c ^ 2 * F.refNormSq x w := by
    simp only [refNormSq, Submodule.coe_smul, quadForm_smul, LinearMap.map_smul, smul_eq_mul]
    ring
  rw [refNorm, refNorm, hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Cauchy–Schwarz for the indefinite bilinear form bounded by the reference norm at $x$:
$|\langle u, v \rangle| \le \|u\|_x \|v\|_x$. -/
theorem abs_bilinForm_le_refNorm (x : F.Hyperboloid) (u v : F.lorentzSubspace) :
    |bilinForm n u.1 v.1| ≤ F.refNorm x u * F.refNorm x v := by
  let a : ℝ := -bilinForm n x.1.1 u.1
  let b : ℝ := -bilinForm n x.1.1 v.1
  let u' : F.lorentzSubspace := u - a • x.1
  let v' : F.lorentzSubspace := v - b • x.1
  have hu' : bilinForm n x.1.1 u'.1 = 0 := by
    simp only [u', Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      x.bilinForm_self, a]; ring
  have hv' : bilinForm n x.1.1 v'.1 = 0 := by
    simp only [v', Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      x.bilinForm_self, b]; ring
  have hqu' : 0 ≤ quadForm n u'.1 := F.quadForm_nonneg_of_ortho_hyp x hu'
  have hqv' : 0 ≤ quadForm n v'.1 := F.quadForm_nonneg_of_ortho_hyp x hv'
  have hru : F.refNormSq x u = a ^ 2 + quadForm n u'.1 := by
    simp only [refNormSq, u', Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
      x.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n u.1 x.1.1, a]; ring
  have hrv : F.refNormSq x v = b ^ 2 + quadForm n v'.1 := by
    simp only [refNormSq, v', Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
      x.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n v.1 x.1.1, b]; ring
  have huv : bilinForm n u.1 v.1 = -a * b + bilinForm n u'.1 v'.1 := by
    simp only [u', v', Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, bilinForm_comm n u.1 x.1.1, a, b]
    rw [x.bilinForm_self]
    ring
  have hcs := F.cauchy_schwarz_of_ortho_hyp x hu' hv'
  let r₁ := Real.sqrt (quadForm n u'.1)
  let r₂ := Real.sqrt (quadForm n v'.1)
  have hcs_abs : |bilinForm n u'.1 v'.1| ≤ r₁ * r₂ := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hqu']
    exact Real.sqrt_le_sqrt hcs
  have h1 : |bilinForm n u.1 v.1| ≤ |a| * |b| + r₁ * r₂ := by
    calc |bilinForm n u.1 v.1|
        = |-a * b + bilinForm n u'.1 v'.1| := by rw [huv]
      _ ≤ |-a * b| + |bilinForm n u'.1 v'.1| := abs_add_le _ _
      _ = |a| * |b| + |bilinForm n u'.1 v'.1| := by rw [abs_mul, abs_neg]
      _ ≤ |a| * |b| + r₁ * r₂ := by linarith
  have h2 : (|a| * |b| + r₁ * r₂) ^ 2 ≤ F.refNormSq x u * F.refNormSq x v := by
    rw [hru, hrv]
    have hr1 : r₁ ^ 2 = quadForm n u'.1 := Real.sq_sqrt hqu'
    have hr2 : r₂ ^ 2 = quadForm n v'.1 := Real.sq_sqrt hqv'
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith [sq_nonneg (|a| * r₂ - |b| * r₁)]
  have h3 : |a| * |b| + r₁ * r₂ ≤ F.refNorm x u * F.refNorm x v := by
    have hnn : 0 ≤ |a| * |b| + r₁ * r₂ := by positivity
    rw [refNorm, refNorm, ← Real.sqrt_mul (F.refNormSq_nonneg x u), ← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt h2
  linarith

/-- Triangle inequality for the reference norm: $\|u + v\|_x \le \|u\|_x + \|v\|_x$. -/
theorem refNorm_add_le (x : F.Hyperboloid) (u v : F.lorentzSubspace) :
    F.refNorm x (u + v) ≤ F.refNorm x u + F.refNorm x v := by
  let B : ℝ := bilinForm n u.1 v.1 + 2 * bilinForm n x.1.1 u.1 * bilinForm n x.1.1 v.1
  have hcs : B ^ 2 ≤ F.refNormSq x u * F.refNormSq x v := by
    rcases eq_or_ne v 0 with rfl | hv_ne
    · simp [B, refNormSq]
    · have hrv : 0 < F.refNormSq x v :=
        lt_of_le_of_ne (F.refNormSq_nonneg x v)
          (Ne.symm (mt (F.refNormSq_eq_zero_iff x v).mp hv_ne))
      have hnn := F.refNormSq_nonneg x (F.refNormSq x v • u - B • v)
      have hcalc : F.refNormSq x (F.refNormSq x v • u - B • v) =
          F.refNormSq x v * (F.refNormSq x u * F.refNormSq x v - B ^ 2) := by
        simp only [refNormSq, B, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub,
          quadForm_smul, map_sub, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [hcalc] at hnn
      nlinarith
  have hB_le : B ≤ F.refNorm x u * F.refNorm x v := by
    have hprod_nn : 0 ≤ F.refNorm x u * F.refNorm x v :=
      mul_nonneg (F.refNorm_nonneg x u) (F.refNorm_nonneg x v)
    have hsq : B ^ 2 ≤ (F.refNorm x u * F.refNorm x v) ^ 2 := by
      rw [mul_pow, F.sq_refNorm, F.sq_refNorm]; exact hcs
    nlinarith
  have hadd : F.refNormSq x (u + v) = F.refNormSq x u + F.refNormSq x v + 2 * B := by
    simp only [refNormSq, B, Submodule.coe_add, quadForm_add, map_add]; ring
  have hsum_nn : 0 ≤ F.refNorm x u + F.refNorm x v :=
    add_nonneg (F.refNorm_nonneg x u) (F.refNorm_nonneg x v)
  rw [refNorm, ← Real.sqrt_sq hsum_nn]
  apply Real.sqrt_le_sqrt
  rw [hadd]
  nlinarith [F.sq_refNorm x u, F.sq_refNorm x v]

theorem continuous_refNorm (x : F.Hyperboloid) : Continuous (F.refNorm x) := by
  have hsq : Continuous (F.refNormSq x) := by
    have h1 : Continuous fun w : F.lorentzSubspace ↦ quadForm n w.1 :=
      (continuous_quadForm n).comp continuous_subtype_val
    have h2 : Continuous fun w : F.lorentzSubspace ↦ bilinForm n x.1.1 w.1 :=
      (bilinForm n x.1.1).continuous_of_finiteDimensional.comp continuous_subtype_val
    exact h1.add (continuous_const.mul (h2.pow 2))
  exact Real.continuous_sqrt.comp hsq

/-- Equivalence between the reference norm $\|w\|_x$ and the ambient Euclidean norm $\|w\|$
on $V'$. -/
theorem refNorm_equiv_norm (x : F.Hyperboloid) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ w : F.lorentzSubspace,
      c₁ * ‖w.1‖ ≤ F.refNorm x w ∧ F.refNorm x w ≤ c₂ * ‖w.1‖ := by
  let S : Set F.lorentzSubspace := Metric.sphere (0 : F.lorentzSubspace) 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty :=
    ⟨‖F.timelikeVec‖⁻¹ • F.timelikeVec, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr F.timelikeVec_ne_zero)]⟩
  obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
    hS_comp.exists_isMinOn hS_ne (F.continuous_refNorm x).continuousOn
  obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
    hS_comp.exists_isMaxOn hS_ne (F.continuous_refNorm x).continuousOn
  have hw_min_ne : w_min ≠ 0 := by
    intro h0
    have h1 : ‖w_min‖ = 1 := mem_sphere_zero_iff_norm.mp hw_min_mem
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hc₁ : 0 < F.refNorm x w_min :=
    lt_of_le_of_ne (F.refNorm_nonneg x w_min)
      (Ne.symm (mt (F.refNorm_eq_zero_iff x w_min).mp hw_min_ne))
  have hc₂ : 0 < F.refNorm x w_max := lt_of_lt_of_le hc₁ (hw_max hw_min_mem)
  refine ⟨F.refNorm x w_min, hc₁, F.refNorm x w_max, hc₂, fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | hw_ne
  · simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hmem : ‖w‖⁻¹ • w ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hlo : F.refNorm x w_min ≤ F.refNorm x (‖w‖⁻¹ • w) := hw_min hmem
    have hhi : F.refNorm x (‖w‖⁻¹ • w) ≤ F.refNorm x w_max := hw_max hmem
    rw [F.refNorm_smul, abs_of_pos (inv_pos.mpr hwn)] at hlo hhi
    have hnorm : ‖w.1‖ = ‖w‖ := rfl
    rw [hnorm]
    constructor
    · have := mul_le_mul_of_nonneg_left hlo (le_of_lt hwn)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hwn), one_mul, mul_comm] at this
    · have := mul_le_mul_of_nonneg_left hhi (le_of_lt hwn)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hwn), one_mul, mul_comm] at this

/-! ### 2. Hyperbolic Distance and Full $O(V', q')$ Action -/

/-- Hyperbolic distance $d(x, y) = \mathrm{arcosh}(-\langle x, y \rangle)$ on
$\mathbb{H}(V', q')$. -/
noncomputable def hypDist (x y : F.Hyperboloid) : ℝ :=
  Real.arcosh (-bilinForm n x.1.1 y.1.1)

theorem hypDist_nonneg (x y : F.Hyperboloid) : 0 ≤ F.hypDist x y :=
  Real.arcosh_nonneg (F.one_le_neg_bilinForm x y)

theorem cosh_hypDist (x y : F.Hyperboloid) :
    Real.cosh (F.hypDist x y) = -bilinForm n x.1.1 y.1.1 :=
  Real.cosh_arcosh (F.one_le_neg_bilinForm x y)

theorem sinh_hypDist (x y : F.Hyperboloid) :
    Real.sinh (F.hypDist x y) = Real.sqrt ((-bilinForm n x.1.1 y.1.1) ^ 2 - 1) :=
  Real.sinh_arcosh (F.one_le_neg_bilinForm x y)

@[simp]
theorem hypDist_self (x : F.Hyperboloid) : F.hypDist x x = 0 := by
  rw [hypDist, x.bilinForm_self, neg_neg, Real.arcosh_zero]

theorem hypDist_comm (x y : F.Hyperboloid) : F.hypDist x y = F.hypDist y x := by
  rw [hypDist, hypDist, bilinForm_comm]

theorem hypDist_eq_zero (x y : F.Hyperboloid) : F.hypDist x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : -bilinForm n x.1.1 y.1.1 = 1 :=
      (Real.arcosh_eq_zero_iff (F.one_le_neg_bilinForm x y)).mp h
    have horth : bilinForm n x.1.1 (y.1 - x.1).1 = 0 := by
      simp only [Submodule.coe_sub, map_sub, x.bilinForm_self]; linarith
    have hq : quadForm n (y.1 - x.1).1 = 0 := by
      simp only [Submodule.coe_sub, quadForm_sub, x.2.1, y.2.1,
        bilinForm_comm n y.1.1 x.1.1]; linarith
    have hsub : y.1 - x.1 = 0 := by
      by_contra hne
      exact ne_of_gt (F.quadForm_pos_of_ortho_hyp x horth hne) hq
    exact Subtype.ext (sub_eq_zero.mp hsub).symm
  · rintro rfl
    exact F.hypDist_self x

theorem hypDist_triangle (x y z : F.Hyperboloid) :
    F.hypDist x z ≤ F.hypDist x y + F.hypDist y z := by
  let d₁ := F.hypDist x y
  let d₂ := F.hypDist y z
  have hd₁ : 0 ≤ d₁ := F.hypDist_nonneg x y
  have hd₂ : 0 ≤ d₂ := F.hypDist_nonneg y z
  let a : ℝ := -bilinForm n y.1.1 x.1.1
  let b : ℝ := -bilinForm n y.1.1 z.1.1
  have ha : a = Real.cosh d₁ := by dsimp only [a, d₁]; rw [F.cosh_hypDist, bilinForm_comm]
  have hb : b = Real.cosh d₂ := (F.cosh_hypDist y z).symm
  let u : F.lorentzSubspace := x.1 - a • y.1
  let v : F.lorentzSubspace := z.1 - b • y.1
  have hu : bilinForm n y.1.1 u.1 = 0 := by
    simp only [u, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      y.bilinForm_self, a]; ring
  have hv : bilinForm n y.1.1 v.1 = 0 := by
    simp only [v, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      y.bilinForm_self, b]; ring
  have hqu : quadForm n u.1 = Real.sinh d₁ ^ 2 := by
    have h1 : quadForm n u.1 = a ^ 2 - 1 := by
      simp only [u, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        x.2.1, y.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n x.1.1 y.1.1, a]; ring
    rw [h1, ha]; linarith [Real.cosh_sq_sub_sinh_sq d₁]
  have hqv : quadForm n v.1 = Real.sinh d₂ ^ 2 := by
    have h1 : quadForm n v.1 = b ^ 2 - 1 := by
      simp only [v, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        z.2.1, y.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n z.1.1 y.1.1, b]; ring
    rw [h1, hb]; linarith [Real.cosh_sq_sub_sinh_sq d₂]
  have hcs := F.cauchy_schwarz_of_ortho_hyp y hu hv
  rw [hqu, hqv] at hcs
  have hs_nn : 0 ≤ Real.sinh d₁ * Real.sinh d₂ :=
    mul_nonneg (Real.sinh_nonneg_iff.mpr hd₁) (Real.sinh_nonneg_iff.mpr hd₂)
  have huv_le : -bilinForm n u.1 v.1 ≤ Real.sinh d₁ * Real.sinh d₂ := by
    nlinarith [mul_pow (Real.sinh d₁) (Real.sinh d₂) 2]
  have hxz : -bilinForm n x.1.1 z.1.1 = a * b - bilinForm n u.1 v.1 := by
    simp only [u, v, Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, bilinForm_comm n x.1.1 y.1.1, a, b]
    rw [y.bilinForm_self]
    ring
  have hle : -bilinForm n x.1.1 z.1.1 ≤ Real.cosh (d₁ + d₂) := by
    rw [Real.cosh_add, hxz, ha, hb]; linarith
  have h1 : 0 < -bilinForm n x.1.1 z.1.1 := by linarith [F.one_le_neg_bilinForm x z]
  have h2 : 0 < Real.cosh (d₁ + d₂) := Real.cosh_pos _
  rw [hypDist, ← Real.arcosh_cosh (add_nonneg hd₁ hd₂)]
  exact (Real.arcosh_le_arcosh h1 h2).mpr hle

theorem continuous_hypDist :
    Continuous fun p : F.Hyperboloid × F.Hyperboloid ↦ F.hypDist p.1 p.2 := by
  have hinner : Continuous fun p : F.Hyperboloid × F.Hyperboloid ↦ -bilinForm n p.1.1.1 p.2.1.1 :=
    continuous_neg.comp ((continuous_bilinForm n).comp
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  exact Real.continuousOn_arcosh.comp_continuous hinner fun p ↦ F.one_le_neg_bilinForm p.1 p.2

/-- Sheet-preserving sign $\varepsilon(A) \in \{1, -1\}$ of $A \in O(V', q')$. -/
noncomputable def timeSign (A : F.LorentzOrthogonalGroup) : ℝ :=
  if bilinForm n F.timelikeVec.1 (A.1 F.timelikeVec).1 < 0 then 1 else -1

theorem timeSign_eq_one_or_neg_one (A : F.LorentzOrthogonalGroup) :
    F.timeSign A = 1 ∨ F.timeSign A = -1 := by
  dsimp only [timeSign]
  split_ifs <;> simp

@[simp]
theorem timeSign_sq (A : F.LorentzOrthogonalGroup) : F.timeSign A ^ 2 = 1 := by
  rcases F.timeSign_eq_one_or_neg_one A with h | h <;> simp [h]

theorem isLorentzOrthogonal_of_mem (A : F.LorentzOrthogonalGroup) :
    F.IsLorentzOrthogonal A.1 :=
  (F.mem_lorentzOrthogonalGroup_iff A.1).mp A.2

private theorem bilinForm_timelikeVec_ne_zero_of_quadForm_neg_one {v : F.lorentzSubspace}
    (hv : quadForm n v.1 = -1) : bilinForm n F.timelikeVec.1 v.1 ≠ 0 := by
  intro h0
  have hnn := F.quadForm_nonneg_of_ortho_timelikeVec h0
  linarith

theorem bilinForm_timelikeVec_timeSign_smul_neg (A : F.LorentzOrthogonalGroup)
    (x : F.Hyperboloid) :
    bilinForm n F.timelikeVec.1 (F.timeSign A • A.1 x.1).1 < 0 := by
  have hA := F.isLorentzOrthogonal_of_mem A
  have hq_o : quadForm n (A.1 F.timelikeVec).1 = -1 := by
    simpa [lorentzQuadForm_apply, F.quadForm_timelikeVec] using
      (F.isLorentzOrthogonal_iff A.1).mp hA F.timelikeVec
  have hq_x : quadForm n (A.1 x.1).1 = -1 := by
    simpa [lorentzQuadForm_apply, x.2.1] using (F.isLorentzOrthogonal_iff A.1).mp hA x.1
  let u₁ : F.lorentzSubspace := F.timeSign A • A.1 F.timelikeVec
  let u₂ : F.lorentzSubspace := F.timeSign A • A.1 x.1
  have hu₁_q : quadForm n u₁.1 = -1 := by
    simp [u₁, quadForm_smul, F.timeSign_sq, hq_o]
  have hu₂_q : quadForm n u₂.1 = -1 := by
    simp [u₂, quadForm_smul, F.timeSign_sq, hq_x]
  have hu₁_neg : bilinForm n F.timelikeVec.1 u₁.1 < 0 := by
    have hne := F.bilinForm_timelikeVec_ne_zero_of_quadForm_neg_one hq_o
    dsimp only [u₁, timeSign]
    simp only [Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul]
    split_ifs with h
    · linarith
    · push Not at h
      have hpos : 0 < bilinForm n F.timelikeVec.1 (A.1 F.timelikeVec).1 :=
        lt_of_le_of_ne h (Ne.symm hne)
      linarith
  have hu₂_ne : bilinForm n F.timelikeVec.1 u₂.1 ≠ 0 :=
    F.bilinForm_timelikeVec_ne_zero_of_quadForm_neg_one hu₂_q
  by_contra hnot
  push Not at hnot
  have hu₂_pos : 0 < bilinForm n F.timelikeVec.1 u₂.1 := lt_of_le_of_ne hnot (Ne.symm hu₂_ne)
  let y₁ : F.Hyperboloid := ⟨u₁, hu₁_q, hu₁_neg⟩
  let y₂ : F.Hyperboloid := ⟨-u₂, by simp [hu₂_q], by simp; linarith⟩
  have h1 := F.one_le_neg_bilinForm y₁ y₂
  have h2 : -bilinForm n y₁.1.1 y₂.1.1 = bilinForm n F.timelikeVec.1 x.1.1 := by
    change -bilinForm n (F.timeSign A • A.1 F.timelikeVec).1 (-(F.timeSign A • A.1 x.1)).1 = _
    simp only [Submodule.coe_neg, Submodule.coe_smul, map_neg, neg_neg, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rw [IsLorentzOrthogonal.bilinForm_map F hA F.timelikeVec x.1]
    have hsq : F.timeSign A * F.timeSign A = 1 := by simpa [sq] using F.timeSign_sq A
    calc F.timeSign A * (F.timeSign A * bilinForm n F.timelikeVec.1 x.1.1)
        = (F.timeSign A * F.timeSign A) * bilinForm n F.timelikeVec.1 x.1.1 := by ring
      _ = bilinForm n F.timelikeVec.1 x.1.1 := by rw [hsq, one_mul]
  linarith [x.2.2]

/-- The full isometric action of $O(V', q')$ on $\mathbb{H}(V', q')$, sending $x$ to
$\varepsilon(A) A x$. -/
noncomputable def hypAct (A : F.LorentzOrthogonalGroup) (x : F.Hyperboloid) : F.Hyperboloid :=
  ⟨F.timeSign A • A.1 x.1,
    by
      have hA := F.isLorentzOrthogonal_of_mem A
      have hq : quadForm n (A.1 x.1).1 = -1 := by
        simpa [lorentzQuadForm_apply, x.2.1] using (F.isLorentzOrthogonal_iff A.1).mp hA x.1
      simp [quadForm_smul, F.timeSign_sq, hq],
    F.bilinForm_timelikeVec_timeSign_smul_neg A x⟩

@[simp]
theorem coe_hypAct (A : F.LorentzOrthogonalGroup) (x : F.Hyperboloid) :
    (F.hypAct A x).1 = F.timeSign A • A.1 x.1 := by rfl

@[simp]
theorem timeSign_one : F.timeSign 1 = 1 := by
  dsimp only [timeSign]
  have h : bilinForm n F.timelikeVec.1 ((1 : F.LorentzOrthogonalGroup).1 F.timelikeVec).1 < 0 := by
    change bilinForm n F.timelikeVec.1 F.timelikeVec.1 < 0
    rw [F.bilinForm_timelikeVec_self]; norm_num
  exact ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))

@[simp]
theorem hypAct_one (x : F.Hyperboloid) : F.hypAct 1 x = x := by
  ext1
  change F.timeSign 1 • ((1 : F.LorentzOrthogonalGroup).1 x.1) = x.1
  rw [F.timeSign_one, one_smul]
  rfl

theorem timeSign_mul (A B : F.LorentzOrthogonalGroup) :
    F.timeSign (A * B) = F.timeSign A * F.timeSign B := by
  have h1 : bilinForm n F.timelikeVec.1 (F.hypAct A (F.hypAct B F.hypOrigin)).1.1 < 0 :=
    (F.hypAct A (F.hypAct B F.hypOrigin)).2.2
  have h2 : bilinForm n F.timelikeVec.1 (F.hypAct (A * B) F.hypOrigin).1.1 < 0 :=
    (F.hypAct (A * B) F.hypOrigin).2.2
  have h1' : (F.timeSign A * F.timeSign B) *
      bilinForm n F.timelikeVec.1 ((A * B).1 F.timelikeVec).1 < 0 := by
    have heq : (F.hypAct A (F.hypAct B F.hypOrigin)).1 =
        (F.timeSign A * F.timeSign B) • (A * B).1 F.timelikeVec := by
      simp only [coe_hypAct, coe_hypOrigin, map_smul, smul_smul]; rfl
    rw [heq, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul] at h1
    exact h1
  have h2' : F.timeSign (A * B) *
      bilinForm n F.timelikeVec.1 ((A * B).1 F.timelikeVec).1 < 0 := by
    simpa only [coe_hypAct, coe_hypOrigin, Submodule.coe_smul, LinearMap.map_smul,
      smul_eq_mul] using h2
  rcases F.timeSign_eq_one_or_neg_one (A * B) with hAB | hAB <;>
    rcases F.timeSign_eq_one_or_neg_one A with hA | hA <;>
    rcases F.timeSign_eq_one_or_neg_one B with hB | hB <;>
    simp only [hAB, hA, hB] at h1' h2' ⊢ <;> linarith

@[simp]
theorem timeSign_inv (A : F.LorentzOrthogonalGroup) :
    F.timeSign A⁻¹ = F.timeSign A := by
  have h := F.timeSign_mul A A⁻¹
  rw [mul_inv_cancel, F.timeSign_one] at h
  rcases F.timeSign_eq_one_or_neg_one A with hA | hA <;>
    rcases F.timeSign_eq_one_or_neg_one A⁻¹ with hAi | hAi <;>
    simp only [hA, hAi] at h ⊢ <;> linarith

theorem hypAct_mul (A B : F.LorentzOrthogonalGroup) (x : F.Hyperboloid) :
    F.hypAct (A * B) x = F.hypAct A (F.hypAct B x) := by
  ext1
  simp only [coe_hypAct, F.timeSign_mul, map_smul, smul_smul]
  rfl

@[simp]
theorem hypAct_inv_hypAct (A : F.LorentzOrthogonalGroup) (x : F.Hyperboloid) :
    F.hypAct A⁻¹ (F.hypAct A x) = x := by
  rw [← F.hypAct_mul, inv_mul_cancel, F.hypAct_one]

@[simp]
theorem hypAct_hypAct_inv (A : F.LorentzOrthogonalGroup) (x : F.Hyperboloid) :
    F.hypAct A (F.hypAct A⁻¹ x) = x := by
  rw [← F.hypAct_mul, mul_inv_cancel, F.hypAct_one]

theorem hypDist_hypAct (A : F.LorentzOrthogonalGroup) (x y : F.Hyperboloid) :
    F.hypDist (F.hypAct A x) (F.hypAct A y) = F.hypDist x y := by
  have hA := F.isLorentzOrthogonal_of_mem A
  have hb : bilinForm n (F.hypAct A x).1.1 (F.hypAct A y).1.1 = bilinForm n x.1.1 y.1.1 := by
    simp only [coe_hypAct, Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply,
      smul_eq_mul]
    rw [IsLorentzOrthogonal.bilinForm_map F hA]
    have hsq : F.timeSign A * F.timeSign A = 1 := by simpa [sq] using F.timeSign_sq A
    calc F.timeSign A * (F.timeSign A * bilinForm n x.1.1 y.1.1)
        = (F.timeSign A * F.timeSign A) * bilinForm n x.1.1 y.1.1 := by ring
      _ = bilinForm n x.1.1 y.1.1 := by rw [hsq, one_mul]
  rw [hypDist, hypDist, hb]

/-- Comparison of reference norms at two basepoints:
$\|w\|_y \le e^{d(x, y)} \|w\|_x$. -/
theorem refNorm_le_exp_hypDist_mul_refNorm (x y : F.Hyperboloid) (w : F.lorentzSubspace) :
    F.refNorm y w ≤ Real.exp (F.hypDist x y) * F.refNorm x w := by
  let ρ := F.hypDist x y
  have hρ : 0 ≤ ρ := F.hypDist_nonneg x y
  let c : ℝ := Real.cosh ρ
  let s : ℝ := Real.sinh ρ
  have hc : c = -bilinForm n x.1.1 y.1.1 := F.cosh_hypDist x y
  have hs_nn : 0 ≤ s := Real.sinh_nonneg_iff.mpr hρ
  let u : F.lorentzSubspace := y.1 - c • x.1
  have hu : bilinForm n x.1.1 u.1 = 0 := by
    simp only [u, Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      x.bilinForm_self, hc]; ring
  have hqu : quadForm n u.1 = s ^ 2 := by
    have h1 : quadForm n u.1 = c ^ 2 - 1 := by
      simp only [u, Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        y.2.1, x.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n y.1.1 x.1.1, hc]; ring
    rw [h1]; linarith [Real.cosh_sq_sub_sinh_sq ρ]
  let a : ℝ := -bilinForm n x.1.1 w.1
  let w' : F.lorentzSubspace := w - a • x.1
  have hw' : bilinForm n x.1.1 w'.1 = 0 := by
    simp only [w', Submodule.coe_sub, Submodule.coe_smul, map_sub, map_smul, smul_eq_mul,
      x.bilinForm_self, a]; ring
  have hqw' : 0 ≤ quadForm n w'.1 := F.quadForm_nonneg_of_ortho_hyp x hw'
  let r : ℝ := Real.sqrt (quadForm n w'.1)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = quadForm n w'.1 := Real.sq_sqrt hqw'
  have hcs := F.cauchy_schwarz_of_ortho_hyp x hu hw'
  rw [hqu, ← hr_sq] at hcs
  have huw_abs : |bilinForm n u.1 w'.1| ≤ s * r := by
    have h1 : (bilinForm n u.1 w'.1) ^ 2 ≤ (s * r) ^ 2 := by rw [mul_pow]; exact hcs
    have h2 : 0 ≤ s * r := mul_nonneg hs_nn hr_nn
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq h2]
    exact Real.sqrt_le_sqrt h1
  have hyw : bilinForm n y.1.1 w.1 = -c * a + bilinForm n u.1 w'.1 := by
    simp only [u, w', Submodule.coe_sub, Submodule.coe_smul, map_sub, LinearMap.sub_apply,
      LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, bilinForm_comm n y.1.1 x.1.1, hc, a]
    rw [x.bilinForm_self]
    ring
  have hyw_sq : (bilinForm n y.1.1 w.1) ^ 2 ≤ (c * |a| + s * r) ^ 2 := by
    have habs : |bilinForm n y.1.1 w.1| ≤ c * |a| + s * r := by
      calc |bilinForm n y.1.1 w.1|
          = |-c * a + bilinForm n u.1 w'.1| := by rw [hyw]
        _ ≤ |-c * a| + |bilinForm n u.1 w'.1| := abs_add_le _ _
        _ = c * |a| + |bilinForm n u.1 w'.1| := by
            rw [abs_mul, abs_neg, abs_of_pos (Real.cosh_pos ρ)]
        _ ≤ c * |a| + s * r := by linarith
    have hnn : 0 ≤ c * |a| + s * r := by positivity
    rw [← sq_abs (bilinForm n y.1.1 w.1)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hqw : quadForm n w.1 = -a ^ 2 + r ^ 2 := by
    have h1 : quadForm n w'.1 = quadForm n w.1 + a ^ 2 := by
      simp only [w', Submodule.coe_sub, Submodule.coe_smul, quadForm_sub, quadForm_smul,
        x.2.1, LinearMap.map_smul, smul_eq_mul, bilinForm_comm n w.1 x.1.1, a]; ring
    linarith
  have hrx : F.refNormSq x w = a ^ 2 + r ^ 2 := by
    rw [refNormSq, hqw]; simp only [a]; ring
  have hcs_exp : c + s = Real.exp ρ := Real.cosh_add_sinh ρ
  have hexp_sq : (c + s) ^ 2 = Real.exp ρ ^ 2 := by rw [hcs_exp]
  have h_id : 2 * c ^ 2 - 1 = c ^ 2 + s ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have h_id2 : 2 * s ^ 2 + 1 = c ^ 2 + s ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have hcs_nn : 0 ≤ 2 * c * s := by
    exact mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (Real.cosh_pos ρ))) hs_nn
  have hsq_bound : F.refNormSq y w ≤ Real.exp ρ ^ 2 * F.refNormSq x w := by
    rw [refNormSq, hqw, hrx, ← hexp_sq]
    have ha2 : |a| ^ 2 = a ^ 2 := sq_abs a
    have h2ar : 2 * |a| * r ≤ a ^ 2 + r ^ 2 := by nlinarith [sq_nonneg (|a| - r)]
    nlinarith
  have hrhs_nn : 0 ≤ Real.exp ρ * F.refNorm x w :=
    mul_nonneg (le_of_lt (Real.exp_pos ρ)) (F.refNorm_nonneg x w)
  rw [refNorm, ← Real.sqrt_sq hrhs_nn, mul_pow, F.sq_refNorm]
  exact Real.sqrt_le_sqrt hsq_bound

theorem refNorm_lorentzOrth_eq (x₀ : F.Hyperboloid) (A : F.LorentzOrthogonalGroup)
    (w : F.lorentzSubspace) :
    F.refNorm x₀ (A.1 w) = F.refNorm (F.hypAct A⁻¹ x₀) w := by
  have hA := F.isLorentzOrthogonal_of_mem A
  have hq : quadForm n (A.1 w).1 = quadForm n w.1 := by
    simpa [lorentzQuadForm_apply] using (F.isLorentzOrthogonal_iff A.1).mp hA w
  have hb : bilinForm n x₀.1.1 (A.1 w).1 = bilinForm n (A⁻¹.1 x₀.1).1 w.1 := by
    have h1 := IsLorentzOrthogonal.bilinForm_map F hA (A⁻¹.1 x₀.1) w
    have h2 : A.1 (A⁻¹.1 x₀.1) = x₀.1 := A.1.apply_symm_apply x₀.1
    rw [h2] at h1
    exact h1
  have hb_sq : (bilinForm n x₀.1.1 (A.1 w).1) ^ 2 =
      (bilinForm n (F.hypAct A⁻¹ x₀).1.1 w.1) ^ 2 := by
    rw [hb, coe_hypAct, Submodule.coe_smul, LinearMap.map_smul₂, smul_eq_mul, mul_pow,
      F.timeSign_sq, one_mul]
  rw [refNorm, refNorm, refNormSq, refNormSq, hq, hb_sq]

/-- Exact operator norm bound for $A \in O(V', q')$ in the reference norm at $x_0$:
$\|A w\|_{x_0} \le e^{d(x_0, A \cdot x_0)} \|w\|_{x_0}$. -/
theorem refNorm_lorentzOrth_le (x₀ : F.Hyperboloid) (A : F.LorentzOrthogonalGroup)
    (w : F.lorentzSubspace) :
    F.refNorm x₀ (A.1 w) ≤ Real.exp (F.hypDist x₀ (F.hypAct A x₀)) * F.refNorm x₀ w := by
  rw [F.refNorm_lorentzOrth_eq]
  have hd : F.hypDist x₀ (F.hypAct A⁻¹ x₀) = F.hypDist x₀ (F.hypAct A x₀) := by
    rw [← F.hypDist_hypAct A x₀ (F.hypAct A⁻¹ x₀), F.hypAct_hypAct_inv, F.hypDist_comm]
  rw [← hd]
  exact F.refNorm_le_exp_hypDist_mul_refNorm x₀ (F.hypAct A⁻¹ x₀) w

end OppositeFrame

end Papers.arxiv_2301_03707
