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

public import Papers.arxiv_2301_03707.Hyperboloid

/-!
# Geodesics, Convex-Cocompact Subgroups, and Elementary Cocycle Bounds

This module formalizes unit-speed geodesic segments and direction vectors in the hyperboloid
model $\mathbb{H}(V', q')$, discreteness and convex-cocompactness for subgroups
$\Gamma_0 \le O(V', q')$, and the three elementary 1-cocycle growth bounds along hyperbolic
geodesics for Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of Lorentzian affine
group actions* (`arXiv:2301.03707v1`).

## Main declarations

* `Papers.arxiv_2301_03707.OppositeFrame.hypGeodesic`: unit-speed geodesic segment in
  $\mathbb{H}(V', q')$ between $x$ and $y$.
* `Papers.arxiv_2301_03707.OppositeFrame.hypDir`: unit tangent direction vector along the
  geodesic from $x$ to $y$.
* `Papers.arxiv_2301_03707.OppositeFrame.IsGeodesicallyConvex`: geodesic convexity in
  $\mathbb{H}(V', q')$.
* `Papers.arxiv_2301_03707.OppositeFrame.IsDiscreteLorentzSubgroup`: discreteness of
  $\Gamma_0 \le O(V', q')$ via finiteness of hyperbolic orbit balls.
* `Papers.arxiv_2301_03707.OppositeFrame.IsConvexCocompact`: convex-cocompactness of
  $\Gamma_0 \le O(V', q')$ acting on $\mathbb{H}(V', q')$.
* `Papers.arxiv_2301_03707.OppositeFrame.cocycle_bounds_of_isConvexCocompact`: the three
  elementary bounds for a 1-cocycle $c : \Gamma_0 \to V'$ of a convex-cocompact subgroup.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter

namespace OppositeFrame

variable {n : ℕ} (F : OppositeFrame n)

/-! ### 1. Unit-Speed Geodesic Segments and Direction Vectors in $\mathbb{H}(V', q')$ -/

private theorem sinh_sub_sq_add_two_mul_cosh (r t : ℝ) :
    Real.sinh (r - t) ^ 2 + 2 * Real.sinh (r - t) * Real.sinh t * Real.cosh r +
      Real.sinh t ^ 2 = Real.sinh r ^ 2 := by
  have h1 : Real.sinh (r - t) = Real.sinh r * Real.cosh t - Real.cosh r * Real.sinh t :=
    Real.sinh_sub r t
  have h2 := Real.cosh_sq_sub_sinh_sq r
  have h3 := Real.cosh_sq_sub_sinh_sq t
  rw [h1]
  nlinarith

private theorem sinh_sub_add_sinh_mul_cosh (r t : ℝ) :
    Real.sinh (r - t) + Real.sinh t * Real.cosh r = Real.sinh r * Real.cosh t := by
  rw [Real.sinh_sub]
  ring

private theorem sinh_sub_mul_cosh_add_sinh (r t : ℝ) :
    Real.sinh (r - t) * Real.cosh r + Real.sinh t = Real.sinh r * Real.cosh (r - t) := by
  rw [Real.sinh_sub, Real.cosh_sub]
  have h := Real.cosh_sq_sub_sinh_sq r
  linear_combination -Real.sinh t * h

/-- Unit-speed geodesic segment in $\mathbb{H}(V', q')$ from $x$ to $y$, parametrized on
$[0, d(x, y)]$. -/
noncomputable def hypGeodesic (x y : F.Hyperboloid) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x y) : F.Hyperboloid :=
  if h : x = y then x
  else
    let r := F.hypDist x y
    let a := Real.sinh (r - t) / Real.sinh r
    let b := Real.sinh t / Real.sinh r
    have hr_pos : 0 < r :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hsr_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
    have hsr_ne : Real.sinh r ≠ 0 := ne_of_gt hsr_pos
    ⟨a • x.1 + b • y.1,
      by
        have hq : quadForm n (a • x.1 + b • y.1).1 =
            -(a ^ 2 + 2 * a * b * Real.cosh r + b ^ 2) := by
          have hb : bilinForm n x.1.1 y.1.1 = -Real.cosh r := by
            linarith [F.cosh_hypDist x y]
          simp only [Submodule.coe_add, Submodule.coe_smul, quadForm_add, quadForm_smul,
            x.2.1, y.2.1, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, hb]
          ring
        rw [hq]
        have hid := sinh_sub_sq_add_two_mul_cosh r t
        have hsum : a ^ 2 + 2 * a * b * Real.cosh r + b ^ 2 = 1 := by
          dsimp only [a, b]
          field_simp [hsr_ne]
          linarith
        linarith,
      by
        have ha_nn : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.mpr (by linarith)) hsr_pos.le
        have hb_nn : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.mpr ht0) hsr_pos.le
        simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.map_smul, smul_eq_mul]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · have ha_pos : 0 < a := by
            dsimp only [a]
            rw [sub_zero, div_self hsr_ne]
            norm_num
          nlinarith [x.2.2, y.2.2]
        · have hb_pos : 0 < b := div_pos (Real.sinh_pos_iff.mpr ht_pos) hsr_pos
          nlinarith [x.2.2, y.2.2]⟩

theorem hypGeodesic_self (x : F.Hyperboloid) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x x) : F.hypGeodesic x x t ht0 htr = x := by
  dsimp only [hypGeodesic]
  split_ifs with h
  · rfl
  · exact False.elim (h rfl)

theorem coe_hypGeodesic_of_ne {x y : F.Hyperboloid} (hxy : x ≠ y) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x y) :
    (F.hypGeodesic x y t ht0 htr).1 =
      (Real.sinh (F.hypDist x y - t) / Real.sinh (F.hypDist x y)) • x.1 +
        (Real.sinh t / Real.sinh (F.hypDist x y)) • y.1 := by
  dsimp only [hypGeodesic]
  split_ifs with h
  · exact False.elim (hxy h)
  · rfl

@[simp]
theorem hypGeodesic_zero (x y : F.Hyperboloid) :
    F.hypGeodesic x y 0 le_rfl (F.hypDist_nonneg x y) = x := by
  by_cases h : x = y
  · subst h
    exact F.hypGeodesic_self x 0 le_rfl (F.hypDist_nonneg x x)
  · ext1
    rw [F.coe_hypGeodesic_of_ne h]
    have hr_pos : 0 < F.hypDist x y :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr_pos)
    simp [Real.sinh_zero, div_self hsr_ne]

@[simp]
theorem hypGeodesic_end (x y : F.Hyperboloid) :
    F.hypGeodesic x y (F.hypDist x y) (F.hypDist_nonneg x y) le_rfl = y := by
  by_cases h : x = y
  · subst h
    exact F.hypGeodesic_self x (F.hypDist x x) (F.hypDist_nonneg x x) le_rfl
  · ext1
    rw [F.coe_hypGeodesic_of_ne h]
    have hr_pos : 0 < F.hypDist x y :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr_pos)
    simp [Real.sinh_zero, div_self hsr_ne]

theorem hypDist_left_hypGeodesic (x y : F.Hyperboloid) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x y) :
    F.hypDist x (F.hypGeodesic x y t ht0 htr) = t := by
  by_cases h : x = y
  · subst h
    rw [F.hypGeodesic_self, F.hypDist_self]
    rw [F.hypDist_self] at htr
    linarith
  · have hr_pos : 0 < F.hypDist x y :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr_pos)
    have hcosh : Real.cosh (F.hypDist x (F.hypGeodesic x y t ht0 htr)) = Real.cosh t := by
      rw [F.cosh_hypDist, F.coe_hypGeodesic_of_ne h]
      have hb : bilinForm n x.1.1 y.1.1 = -Real.cosh (F.hypDist x y) := by
        linarith [F.cosh_hypDist x y]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.map_smul, smul_eq_mul,
        x.bilinForm_self, hb]
      have hid := sinh_sub_add_sinh_mul_cosh (F.hypDist x y) t
      field_simp [hsr_ne]
      linarith
    have hinv := congrArg Real.arcosh hcosh
    rwa [Real.arcosh_cosh (F.hypDist_nonneg _ _), Real.arcosh_cosh ht0] at hinv

theorem hypDist_hypGeodesic_right (x y : F.Hyperboloid) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x y) :
    F.hypDist (F.hypGeodesic x y t ht0 htr) y = F.hypDist x y - t := by
  by_cases h : x = y
  · subst h
    rw [F.hypGeodesic_self, F.hypDist_self]
    rw [F.hypDist_self] at htr
    linarith
  · have hr_pos : 0 < F.hypDist x y :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr_pos)
    have hcosh :
        Real.cosh (F.hypDist (F.hypGeodesic x y t ht0 htr) y) = Real.cosh (F.hypDist x y - t) := by
      rw [F.cosh_hypDist, F.coe_hypGeodesic_of_ne h]
      have hb : bilinForm n x.1.1 y.1.1 = -Real.cosh (F.hypDist x y) := by
        linarith [F.cosh_hypDist x y]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, y.bilinForm_self, hb]
      have hid := sinh_sub_mul_cosh_add_sinh (F.hypDist x y) t
      field_simp [hsr_ne]
      linarith
    have hinv := congrArg Real.arcosh hcosh
    rwa [Real.arcosh_cosh (F.hypDist_nonneg _ _), Real.arcosh_cosh (by linarith)] at hinv

theorem bilinForm_hypGeodesic_eq_zero (x y : F.Hyperboloid) (t : ℝ) (ht0 : 0 ≤ t)
    (htr : t ≤ F.hypDist x y) {w : F.lorentzSubspace}
    (hxw : bilinForm n x.1.1 w.1 = 0) (hyw : bilinForm n y.1.1 w.1 = 0) :
    bilinForm n (F.hypGeodesic x y t ht0 htr).1.1 w.1 = 0 := by
  by_cases h : x = y
  · subst h
    rwa [F.hypGeodesic_self]
  · rw [F.coe_hypGeodesic_of_ne h]
    simp [hxw, hyw]

/-- Unit tangent direction vector along the geodesic from $x$ to $y$ in $\mathbb{H}(V', q')$. -/
noncomputable def hypDir (x y : F.Hyperboloid) : F.lorentzSubspace :=
  (Real.sinh (F.hypDist x y))⁻¹ • (y.1 - Real.cosh (F.hypDist x y) • x.1)

theorem hypDir_eq (x y : F.Hyperboloid) :
    F.hypDir x y =
      (Real.sinh (F.hypDist x y))⁻¹ • (y.1 - Real.cosh (F.hypDist x y) • x.1) := by
  rfl

theorem bilinForm_left_hypDir (x y : F.Hyperboloid) :
    bilinForm n x.1.1 (F.hypDir x y).1 = 0 := by
  rw [F.hypDir_eq]
  have hb : bilinForm n x.1.1 y.1.1 = -Real.cosh (F.hypDist x y) := by
    linarith [F.cosh_hypDist x y]
  simp only [Submodule.coe_smul, Submodule.coe_sub, LinearMap.map_smul, map_sub, smul_eq_mul,
    x.bilinForm_self, hb]
  ring

theorem quadForm_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y) :
    quadForm n (F.hypDir x y).1 = 1 := by
  rw [F.hypDir_eq]
  have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr)
  have hb : bilinForm n y.1.1 x.1.1 = -Real.cosh (F.hypDist x y) := by
    rw [bilinForm_comm]
    linarith [F.cosh_hypDist x y]
  simp only [Submodule.coe_smul, Submodule.coe_sub, quadForm_smul, quadForm_sub,
    x.2.1, y.2.1, LinearMap.map_smul, smul_eq_mul, hb]
  have hid := Real.cosh_sq_sub_sinh_sq (F.hypDist x y)
  field_simp [hsr_ne]
  linarith

theorem hyp_eq_cosh_add_sinh_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y) :
    y.1 = Real.cosh (F.hypDist x y) • x.1 + Real.sinh (F.hypDist x y) • F.hypDir x y := by
  rw [F.hypDir_eq, smul_smul]
  have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr)
  rw [mul_inv_cancel₀ hsr_ne, one_smul, add_sub_cancel]

theorem hypGeodesic_eq_cosh_add_sinh_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y)
    (t : ℝ) (ht0 : 0 ≤ t) (htr : t ≤ F.hypDist x y) :
    (F.hypGeodesic x y t ht0 htr).1 = Real.cosh t • x.1 + Real.sinh t • F.hypDir x y := by
  have hxy : x ≠ y := by
    intro h
    subst h
    rw [F.hypDist_self] at hr
    exact lt_irrefl _ hr
  have hsr_ne : Real.sinh (F.hypDist x y) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hr)
  rw [F.coe_hypGeodesic_of_ne hxy, F.hyp_eq_cosh_add_sinh_hypDir hr]
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  have h1 : Real.sinh (F.hypDist x y - t) / Real.sinh (F.hypDist x y) +
      Real.sinh t / Real.sinh (F.hypDist x y) * Real.cosh (F.hypDist x y) = Real.cosh t := by
    have hid := sinh_sub_add_sinh_mul_cosh (F.hypDist x y) t
    field_simp [hsr_ne]
    linarith
  have h2 : Real.sinh t / Real.sinh (F.hypDist x y) * Real.sinh (F.hypDist x y) = Real.sinh t :=
    div_mul_cancel₀ _ hsr_ne
  rw [h1, h2]

theorem hypDist_hypGeodesic_hypGeodesic (x y : F.Hyperboloid) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁r : t₁ ≤ F.hypDist x y)
    (ht₂0 : 0 ≤ t₂) (ht₂r : t₂ ≤ F.hypDist x y) (h12 : t₁ ≤ t₂) :
    F.hypDist (F.hypGeodesic x y t₁ ht₁0 ht₁r) (F.hypGeodesic x y t₂ ht₂0 ht₂r) = t₂ - t₁ := by
  by_cases h : x = y
  · subst h
    rw [F.hypGeodesic_self, F.hypGeodesic_self, F.hypDist_self]
    rw [F.hypDist_self] at ht₁r ht₂r
    linarith
  · have hr : 0 < F.hypDist x y :=
      lt_of_le_of_ne (F.hypDist_nonneg x y) (Ne.symm (mt (F.hypDist_eq_zero x y).mp h))
    have hcosh :
        Real.cosh (F.hypDist (F.hypGeodesic x y t₁ ht₁0 ht₁r) (F.hypGeodesic x y t₂ ht₂0 ht₂r)) =
          Real.cosh (t₂ - t₁) := by
      rw [F.cosh_hypDist, F.hypGeodesic_eq_cosh_add_sinh_hypDir hr t₁ ht₁0 ht₁r,
        F.hypGeodesic_eq_cosh_add_sinh_hypDir hr t₂ ht₂0 ht₂r]
      have hxu : bilinForm n x.1.1 (F.hypDir x y).1 = 0 := F.bilinForm_left_hypDir x y
      have hux : bilinForm n (F.hypDir x y).1 x.1.1 = 0 := by rw [bilinForm_comm, hxu]
      have huu : bilinForm n (F.hypDir x y).1 (F.hypDir x y).1 = 1 := by
        rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_hypDir hr]
      simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
        LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, x.bilinForm_self, hxu, hux, huu]
      rw [Real.cosh_sub]
      ring
    have hinv := congrArg Real.arcosh hcosh
    rwa [Real.arcosh_cosh (F.hypDist_nonneg _ _), Real.arcosh_cosh (by linarith)] at hinv

theorem bilinForm_hypGeodesic_add_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y)
    (t : ℝ) (ht0 : 0 ≤ t) (htr : t ≤ F.hypDist x y) :
    bilinForm n (F.hypGeodesic x y t ht0 htr).1.1 (x.1 + F.hypDir x y).1 = -Real.exp (-t) := by
  rw [F.hypGeodesic_eq_cosh_add_sinh_hypDir hr t ht0 htr]
  have hxu : bilinForm n x.1.1 (F.hypDir x y).1 = 0 := F.bilinForm_left_hypDir x y
  have hux : bilinForm n (F.hypDir x y).1 x.1.1 = 0 := by rw [bilinForm_comm, hxu]
  have huu : bilinForm n (F.hypDir x y).1 (F.hypDir x y).1 = 1 := by
    rw [← quadForm_apply_eq_bilinForm_self, F.quadForm_hypDir hr]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, LinearMap.add_apply,
    LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul, x.bilinForm_self, hxu, hux, huu]
  rw [Real.cosh_eq, Real.sinh_eq]
  ring

theorem quadForm_add_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y) :
    quadForm n (x.1 + F.hypDir x y).1 = 0 := by
  simp only [Submodule.coe_add, quadForm_add, x.2.1, F.quadForm_hypDir hr,
    F.bilinForm_left_hypDir x y]
  ring

theorem refNorm_hypGeodesic_add_hypDir {x y : F.Hyperboloid} (hr : 0 < F.hypDist x y)
    (t : ℝ) (ht0 : 0 ≤ t) (htr : t ≤ F.hypDist x y) :
    F.refNorm (F.hypGeodesic x y t ht0 htr) (x.1 + F.hypDir x y) =
      Real.sqrt 2 * Real.exp (-t) := by
  have hsq : F.refNorm (F.hypGeodesic x y t ht0 htr) (x.1 + F.hypDir x y) ^ 2 =
      (Real.sqrt 2 * Real.exp (-t)) ^ 2 := by
    rw [F.sq_refNorm, F.refNormSq_eq, F.quadForm_add_hypDir hr,
      F.bilinForm_hypGeodesic_add_hypDir hr t ht0 htr]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hnn1 : 0 ≤ F.refNorm (F.hypGeodesic x y t ht0 htr) (x.1 + F.hypDir x y) :=
    F.refNorm_nonneg _ _
  have hnn2 : 0 ≤ Real.sqrt 2 * Real.exp (-t) := by positivity
  nlinarith

/-! ### 2. Discreteness and Convex-Cocompactness -/

/-- Geodesic convexity of a subset $C \subseteq \mathbb{H}(V', q')$. -/
def IsGeodesicallyConvex (C : Set F.Hyperboloid) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t (ht0 : 0 ≤ t) (htr : t ≤ F.hypDist x y),
    F.hypGeodesic x y t ht0 htr ∈ C

/-- Discreteness of a subgroup $\Gamma_0 \le O(V', q')$ via finiteness of hyperbolic orbit balls
around the origin $o \in \mathbb{H}(V', q')$. -/
def IsDiscreteLorentzSubgroup (Γ₀ : Subgroup F.LorentzOrthogonalGroup) : Prop :=
  ∀ B : ℝ, { A : Γ₀ | F.hypDist F.hypOrigin (F.hypAct A.1 F.hypOrigin) ≤ B }.Finite

theorem isDiscreteLorentzSubgroup_iff_closedBall_finite
    (Γ₀ : Subgroup F.LorentzOrthogonalGroup) (x₀ : F.Hyperboloid) :
    F.IsDiscreteLorentzSubgroup Γ₀ ↔
      ∀ B : ℝ, { A : Γ₀ | F.hypDist x₀ (F.hypAct A.1 x₀) ≤ B }.Finite := by
  constructor
  · intro h B
    refine (h (B + 2 * F.hypDist F.hypOrigin x₀)).subset ?_
    intro A hA
    change F.hypDist F.hypOrigin (F.hypAct A.1 F.hypOrigin) ≤ B + 2 * F.hypDist F.hypOrigin x₀
    change F.hypDist x₀ (F.hypAct A.1 x₀) ≤ B at hA
    have h1 := F.hypDist_triangle F.hypOrigin x₀ (F.hypAct A.1 F.hypOrigin)
    have h2 := F.hypDist_triangle x₀ (F.hypAct A.1 x₀) (F.hypAct A.1 F.hypOrigin)
    have h3 : F.hypDist (F.hypAct A.1 x₀) (F.hypAct A.1 F.hypOrigin) =
        F.hypDist F.hypOrigin x₀ := by
      rw [F.hypDist_hypAct, F.hypDist_comm]
    linarith
  · intro h B
    refine (h (B + 2 * F.hypDist F.hypOrigin x₀)).subset ?_
    intro A hA
    change F.hypDist x₀ (F.hypAct A.1 x₀) ≤ B + 2 * F.hypDist F.hypOrigin x₀
    change F.hypDist F.hypOrigin (F.hypAct A.1 F.hypOrigin) ≤ B at hA
    have h1 := F.hypDist_triangle x₀ F.hypOrigin (F.hypAct A.1 x₀)
    have h2 := F.hypDist_triangle F.hypOrigin (F.hypAct A.1 F.hypOrigin) (F.hypAct A.1 x₀)
    have h3 : F.hypDist (F.hypAct A.1 F.hypOrigin) (F.hypAct A.1 x₀) =
        F.hypDist F.hypOrigin x₀ := F.hypDist_hypAct A.1 F.hypOrigin x₀
    have h4 : F.hypDist x₀ F.hypOrigin = F.hypDist F.hypOrigin x₀ := F.hypDist_comm _ _
    linarith

/-- Convex-cocompactness of a subgroup $\Gamma_0 \le O(V', q')$ acting on $\mathbb{H}(V', q')$:
$\Gamma_0$ is discrete and preserves a nonempty closed geodesically convex subset
$C \subseteq \mathbb{H}(V', q')$ with compact quotient. -/
def IsConvexCocompact (Γ₀ : Subgroup F.LorentzOrthogonalGroup) : Prop :=
  F.IsDiscreteLorentzSubgroup Γ₀ ∧
    ∃ (C K : Set F.Hyperboloid),
      C.Nonempty ∧ IsClosed C ∧ F.IsGeodesicallyConvex C ∧
      (∀ A ∈ Γ₀, ∀ x ∈ C, F.hypAct A x ∈ C) ∧
      IsCompact K ∧ C ⊆ ⋃ A : Γ₀, (F.hypAct A.1) '' K

theorem isGeodesicallyConvex_iff (C : Set F.Hyperboloid) :
    F.IsGeodesicallyConvex C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t (ht0 : 0 ≤ t) (htr : t ≤ F.hypDist x y),
        F.hypGeodesic x y t ht0 htr ∈ C := by rfl

theorem isDiscreteLorentzSubgroup_iff (Γ₀ : Subgroup F.LorentzOrthogonalGroup) :
    F.IsDiscreteLorentzSubgroup Γ₀ ↔
      ∀ B : ℝ, { A : Γ₀ | F.hypDist F.hypOrigin (F.hypAct A.1 F.hypOrigin) ≤ B }.Finite := by
  rfl

theorem isConvexCocompact_iff (Γ₀ : Subgroup F.LorentzOrthogonalGroup) :
    F.IsConvexCocompact Γ₀ ↔
      F.IsDiscreteLorentzSubgroup Γ₀ ∧
        ∃ (C K : Set F.Hyperboloid),
          C.Nonempty ∧ IsClosed C ∧ F.IsGeodesicallyConvex C ∧
          (∀ A ∈ Γ₀, ∀ x ∈ C, F.hypAct A x ∈ C) ∧
          IsCompact K ∧ C ⊆ ⋃ A : Γ₀, (F.hypAct A.1) '' K := by rfl

/-! ### 3. Three Elementary Cocycle Bounds for Convex-Cocompact Subgroups -/

private theorem refNorm_sum_le {ι : Type*} (x : F.Hyperboloid) (s : Finset ι)
    (f : ι → F.lorentzSubspace) :
    F.refNorm x (∑ i ∈ s, f i) ≤ ∑ i ∈ s, F.refNorm x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd := F.refNorm_add_le x (f a) (∑ i ∈ s, f i)
    linarith

private theorem cocycle_one {Γ₀ : Subgroup F.LorentzOrthogonalGroup}
    (c : Γ₀ → F.lorentzSubspace)
    (hc : ∀ g₁ g₂ : Γ₀, c (g₁ * g₂) = c g₁ + g₁.1.1 (c g₂)) :
    c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one] at h
  have h1 : (1 : Γ₀).1.1 (c 1) = c 1 := rfl
  rw [h1] at h
  have h0 : c 1 + c 1 = c 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h0

private theorem cocycle_telescope {Γ₀ : Subgroup F.LorentzOrthogonalGroup}
    (c : Γ₀ → F.lorentzSubspace)
    (hc : ∀ g₁ g₂ : Γ₀, c (g₁ * g₂) = c g₁ + g₁.1.1 (c g₂))
    (g : ℕ → Γ₀) (hg0 : g 0 = 1) (k : ℕ) :
    c (g k) = ∑ j ∈ Finset.range k, (g j).1.1 (c ((g j)⁻¹ * g (j + 1))) := by
  induction k with
  | zero =>
    rw [hg0, Finset.range_zero, Finset.sum_empty]
    exact F.cocycle_one c hc
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hmul : g k * ((g k)⁻¹ * g (k + 1)) = g (k + 1) := by group
    rw [← hc (g k) ((g k)⁻¹ * g (k + 1)), hmul]

private theorem refNorm_eq_one_of_ortho_quadForm_one (x : F.Hyperboloid) {w : F.lorentzSubspace}
    (hxw : bilinForm n x.1.1 w.1 = 0) (hqw : quadForm n w.1 = 1) :
    F.refNorm x w = 1 := by
  have hsq : F.refNorm x w ^ 2 = 1 ^ 2 := by
    rw [F.sq_refNorm, F.refNormSq_eq, hxw, hqw]
    norm_num
  have hnn : 0 ≤ F.refNorm x w := F.refNorm_nonneg x w
  nlinarith

private theorem abs_bilinForm_cocycle_term_le {Γ₀ : Subgroup F.LorentzOrthogonalGroup}
    (x₀ : F.Hyperboloid) (g : Γ₀) (u w : F.lorentzSubspace) :
    |bilinForm n (g.1.1 u).1 w.1| ≤ F.refNorm x₀ u * F.refNorm (F.hypAct g.1 x₀) w := by
  have hg := F.isLorentzOrthogonal_of_mem g.1
  have hb : bilinForm n (g.1.1 u).1 w.1 = bilinForm n u.1 (g⁻¹.1.1 w).1 := by
    have h1 := IsLorentzOrthogonal.bilinForm_map F hg u (g⁻¹.1.1 w)
    have h2 : g.1.1 (g⁻¹.1.1 w) = w := g.1.1.apply_symm_apply w
    rw [h2] at h1
    exact h1
  rw [hb]
  calc |bilinForm n u.1 (g⁻¹.1.1 w).1|
      ≤ F.refNorm x₀ u * F.refNorm x₀ (g⁻¹.1.1 w) := F.abs_bilinForm_le_refNorm x₀ u _
    _ = F.refNorm x₀ u * F.refNorm (F.hypAct g.1 x₀) w := by
        rw [F.refNorm_lorentzOrth_eq x₀ g⁻¹.1 w]
        have hinv : (g⁻¹.1)⁻¹ = g.1 := inv_inv g.1
        rw [hinv]

/-- The three elementary 1-cocycle growth bounds for a convex-cocompact subgroup
$\Gamma_0 \le O(V', q')$ acting on $\mathbb{H}(V', q')$. -/
theorem cocycle_bounds_of_isConvexCocompact
    {Γ₀ : Subgroup F.LorentzOrthogonalGroup} (hcc : F.IsConvexCocompact Γ₀)
    (c : Γ₀ → F.lorentzSubspace)
    (hc : ∀ g₁ g₂ : Γ₀, c (g₁ * g₂) = c g₁ + g₁.1.1 (c g₂)) :
    ∃ (x₀ : F.Hyperboloid) (C₁ C₂ C₃ : ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧
      ∀ γ : Γ₀,
        F.refNorm x₀ (c γ) ≤ C₁ * Real.exp (F.hypDist x₀ (F.hypAct γ.1 x₀)) ∧
        (∀ w : F.lorentzSubspace,
          bilinForm n x₀.1.1 w.1 = 0 →
          bilinForm n (F.hypAct γ.1 x₀).1.1 w.1 = 0 →
          quadForm n w.1 = 1 →
          |bilinForm n (c γ).1 w.1| ≤ C₂ * (F.hypDist x₀ (F.hypAct γ.1 x₀) + 1)) ∧
        (0 < F.hypDist x₀ (F.hypAct γ.1 x₀) →
          |bilinForm n (c γ).1 (x₀.1 + F.hypDir x₀ (F.hypAct γ.1 x₀)).1| ≤ C₃) := by
  classical
  rcases hcc with ⟨hdisc, C, K, ⟨x₀, hx₀C⟩, _, hC_conv, hC_inv, hK_comp, hCK⟩
  have hK_ne : K.Nonempty := by
    rcases mem_iUnion.mp (hCK hx₀C) with ⟨A, k, hkK, _⟩
    exact ⟨k, hkK⟩
  have hdist_cont : Continuous fun y : F.Hyperboloid ↦ F.hypDist x₀ y :=
    F.continuous_hypDist.comp (continuous_const.prodMk continuous_id)
  obtain ⟨y_max, hy_max_mem, hy_max⟩ :=
    hK_comp.exists_isMaxOn hK_ne hdist_cont.continuousOn
  let R : ℝ := F.hypDist x₀ y_max
  have hR_nn : 0 ≤ R := F.hypDist_nonneg x₀ y_max
  have hcover : ∀ p ∈ C, ∃ g : Γ₀, F.hypDist p (F.hypAct g.1 x₀) ≤ R := by
    intro p hpC
    rcases mem_iUnion.mp (hCK hpC) with ⟨g, k, hkK, rfl⟩
    refine ⟨g, ?_⟩
    rw [F.hypDist_hypAct, F.hypDist_comm]
    exact hy_max hkK
  let S : Set Γ₀ := { s : Γ₀ | F.hypDist x₀ (F.hypAct s.1 x₀) ≤ 2 * R + 1 }
  have hS_fin : S.Finite :=
    (F.isDiscreteLorentzSubgroup_iff_closedBall_finite Γ₀ x₀).mp hdisc (2 * R + 1)
  have h1S : (1 : Γ₀) ∈ hS_fin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    change F.hypDist x₀ (F.hypAct (1 : F.LorentzOrthogonalGroup) x₀) ≤ 2 * R + 1
    rw [F.hypAct_one, F.hypDist_self]
    linarith
  let M : ℝ := hS_fin.toFinset.sup' ⟨1, h1S⟩ (fun s ↦ F.refNorm x₀ (c s))
  have hM_bound : ∀ s : Γ₀, F.hypDist x₀ (F.hypAct s.1 x₀) ≤ 2 * R + 1 →
      F.refNorm x₀ (c s) ≤ M := by
    intro s hs
    exact Finset.le_sup' (fun s : Γ₀ ↦ F.refNorm x₀ (c s)) (hS_fin.mem_toFinset.mpr hs)
  have hM_nn : 0 ≤ M := by
    have h1 := hM_bound 1 (by
      change F.hypDist x₀ (F.hypAct (1 : F.LorentzOrthogonalGroup) x₀) ≤ 2 * R + 1
      rw [F.hypAct_one, F.hypDist_self]
      linarith)
    exact (F.refNorm_nonneg x₀ (c 1)).trans h1
  have hexp1_gt : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hexp1_sub_pos : 0 < Real.exp 1 - 1 := by linarith
  have hexp_neg1_lt : Real.exp (-1) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have h1_sub_exp_neg1_pos : 0 < 1 - Real.exp (-1) := by linarith
  let C₁ : ℝ := M * Real.exp (R + 1) / (Real.exp 1 - 1)
  let C₂ : ℝ := M * Real.exp R
  let C₃ : ℝ := M * Real.sqrt 2 * Real.exp R / (1 - Real.exp (-1))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hC₃_nn : 0 ≤ C₃ := by positivity
  refine ⟨x₀, C₁, C₂, C₃, hC₁_nn, hC₂_nn, hC₃_nn, fun γ ↦ ?_⟩
  let y : F.Hyperboloid := F.hypAct γ.1 x₀
  let r : ℝ := F.hypDist x₀ y
  have hr_nn : 0 ≤ r := F.hypDist_nonneg x₀ y
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · have hγS : F.refNorm x₀ (c γ) ≤ M := hM_bound γ (by change r ≤ 2 * R + 1; linarith)
    have h1_le_expR : 1 ≤ Real.exp R := Real.one_le_exp hR_nn
    have hM_le_C₁ : M ≤ C₁ := by
      dsimp only [C₁]
      rw [le_div_iff₀ hexp1_sub_pos]
      have hR1 : Real.exp 1 ≤ Real.exp (R + 1) := Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have hM_le_C₂ : M ≤ C₂ := by dsimp only [C₂]; nlinarith
    refine ⟨?_, ?_, ?_⟩
    · change F.refNorm x₀ (c γ) ≤ C₁ * Real.exp r
      rw [← hr0, Real.exp_zero, mul_one]
      exact hγS.trans hM_le_C₁
    · intro w hxw _ hqw
      change |bilinForm n (c γ).1 w.1| ≤ C₂ * (r + 1)
      rw [← hr0, zero_add, mul_one]
      calc |bilinForm n (c γ).1 w.1|
          ≤ F.refNorm x₀ (c γ) * F.refNorm x₀ w := F.abs_bilinForm_le_refNorm x₀ (c γ) w
        _ = F.refNorm x₀ (c γ) := by rw [F.refNorm_eq_one_of_ortho_quadForm_one x₀ hxw hqw, mul_one]
        _ ≤ M := hγS
        _ ≤ C₂ := hM_le_C₂
    · intro hpos
      change 0 < r at hpos
      linarith
  · have hyC : y ∈ C := hC_inv γ.1 γ.2 x₀ hx₀C
    let N : ℕ := Nat.ceil r
    have hN_ge : r ≤ (N : ℝ) := Nat.le_ceil r
    have hN_lt : (N : ℝ) < r + 1 := Nat.ceil_lt_add_one hr_nn
    let t : ℕ → ℝ := fun j ↦ min (j : ℝ) r
    have ht0 : ∀ j : ℕ, 0 ≤ t j := fun j ↦ le_min (Nat.cast_nonneg j) hr_nn
    have htr : ∀ j : ℕ, t j ≤ r := fun j ↦ min_le_right _ _
    let p : ℕ → F.Hyperboloid := fun j ↦ F.hypGeodesic x₀ y (t j) (ht0 j) (htr j)
    have hpC : ∀ j : ℕ, p j ∈ C := fun j ↦ hC_conv x₀ hx₀C y hyC (t j) (ht0 j) (htr j)
    have ht_lt : ∀ j : ℕ, j < N → t j = (j : ℝ) := by
      intro j hj
      have hjr : (j : ℝ) < r := by
        by_contra hnot
        push Not at hnot
        exact not_le_of_gt hj (Nat.ceil_le.mpr hnot)
      exact min_eq_left (le_of_lt hjr)
    have hp0 : p 0 = x₀ := by
      have ht0_eq : t 0 = 0 := by simp [t, hr_nn]
      dsimp only [p]
      simp_rw [ht0_eq]
      exact F.hypGeodesic_zero x₀ y
    have hpN : p N = y := by
      have htN_eq : t N = r := min_eq_right hN_ge
      dsimp only [p]
      simp_rw [htN_eq]
      exact F.hypGeodesic_end x₀ y
    let g : ℕ → Γ₀ := fun j ↦
      if j = 0 then 1
      else if j = N then γ
      else Classical.choose (hcover (p j) (hpC j))
    have hg0 : g 0 = 1 := by simp [g]
    have hgN : g N = γ := by
      have hN0 : N ≠ 0 := by
        intro h0
        rw [h0, Nat.cast_zero] at hN_ge
        linarith
      simp [g, hN0]
    have hg_close : ∀ j : ℕ, F.hypDist (p j) (F.hypAct (g j).1 x₀) ≤ R := by
      intro j
      dsimp only [g]
      split_ifs with hj0 hjN
      · subst hj0
        rw [hp0]
        change F.hypDist x₀ (F.hypAct (1 : F.LorentzOrthogonalGroup) x₀) ≤ R
        rw [F.hypAct_one, F.hypDist_self]
        exact hR_nn
      · subst hjN
        rw [hpN]
        change F.hypDist y y ≤ R
        rw [F.hypDist_self]
        exact hR_nn
      · exact Classical.choose_spec (hcover (p j) (hpC j))
    let s : ℕ → Γ₀ := fun j ↦ (g j)⁻¹ * g (j + 1)
    have hs_bound : ∀ j : ℕ, j < N → F.refNorm x₀ (c (s j)) ≤ M := by
      intro j hj
      apply hM_bound
      have hd_step : F.hypDist (p j) (p (j + 1)) ≤ 1 := by
        have h12 : t j ≤ t (j + 1) := min_le_min_right r (Nat.cast_le.mpr (Nat.le_succ j))
        rw [F.hypDist_hypGeodesic_hypGeodesic x₀ y (ht0 j) (htr j) (ht0 (j + 1)) (htr (j + 1)) h12]
        have htj : t j = (j : ℝ) := ht_lt j hj
        have htj1 : t (j + 1) ≤ (j : ℝ) + 1 := by
          exact (min_le_left _ _).trans (by push_cast; rfl)
        linarith
      have h1 : F.hypDist x₀ (F.hypAct (s j).1 x₀) =
          F.hypDist (F.hypAct (g j).1 x₀) (F.hypAct (g (j + 1)).1 x₀) := by
        have hmul : F.hypAct (g j).1 (F.hypAct (s j).1 x₀) = F.hypAct (g (j + 1)).1 x₀ := by
          rw [← F.hypAct_mul]
          have hgs : (g j).1 * (s j).1 = (g (j + 1)).1 := by
            change ((g j) * s j).1 = (g (j + 1)).1
            dsimp only [s]
            group
          rw [hgs]
        rw [← F.hypDist_hypAct (g j).1 x₀ (F.hypAct (s j).1 x₀), hmul]
      rw [h1]
      have htri1 := F.hypDist_triangle (F.hypAct (g j).1 x₀) (p j) (F.hypAct (g (j + 1)).1 x₀)
      have htri2 := F.hypDist_triangle (p j) (p (j + 1)) (F.hypAct (g (j + 1)).1 x₀)
      have hc1 : F.hypDist (F.hypAct (g j).1 x₀) (p j) ≤ R := by
        rw [F.hypDist_comm]; exact hg_close j
      have hc2 : F.hypDist (p (j + 1)) (F.hypAct (g (j + 1)).1 x₀) ≤ R := hg_close (j + 1)
      linarith
    have htele : c γ = ∑ j ∈ Finset.range N, (g j).1.1 (c (s j)) := by
      rw [← hgN]
      exact F.cocycle_telescope c hc g hg0 N
    refine ⟨?_, ?_, ?_⟩
    · -- Bound 1
      change F.refNorm x₀ (c γ) ≤ C₁ * Real.exp r
      rw [htele]
      calc F.refNorm x₀ (∑ j ∈ Finset.range N, (g j).1.1 (c (s j)))
          ≤ ∑ j ∈ Finset.range N, F.refNorm x₀ ((g j).1.1 (c (s j))) :=
            F.refNorm_sum_le x₀ _ _
        _ ≤ ∑ j ∈ Finset.range N, (M * Real.exp R) * (Real.exp 1) ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j < N := Finset.mem_range.mp hj
            have hstep := F.refNorm_lorentzOrth_le x₀ (g j).1 (c (s j))
            have hdj : F.hypDist x₀ (F.hypAct (g j).1 x₀) ≤ (j : ℝ) + R := by
              have htri := F.hypDist_triangle x₀ (p j) (F.hypAct (g j).1 x₀)
              have hdp : F.hypDist x₀ (p j) = (j : ℝ) := by
                rw [F.hypDist_left_hypGeodesic, ht_lt j hjN]
              linarith [hg_close j]
            have hexp_le : Real.exp (F.hypDist x₀ (F.hypAct (g j).1 x₀)) ≤
                Real.exp R * (Real.exp 1) ^ j := by
              rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            calc F.refNorm x₀ ((g j).1.1 (c (s j)))
                ≤ Real.exp (F.hypDist x₀ (F.hypAct (g j).1 x₀)) * F.refNorm x₀ (c (s j)) := hstep
              _ ≤ (Real.exp R * (Real.exp 1) ^ j) * M :=
                  mul_le_mul hexp_le (hs_bound j hjN) (F.refNorm_nonneg _ _) (by positivity)
              _ = (M * Real.exp R) * (Real.exp 1) ^ j := by ring
        _ = (M * Real.exp R) * ∑ j ∈ Finset.range N, (Real.exp 1) ^ j := by
            rw [Finset.mul_sum]
        _ = (M * Real.exp R) * (((Real.exp 1) ^ N - 1) / (Real.exp 1 - 1)) := by
            rw [geom_sum_eq (ne_of_gt hexp1_gt)]
        _ ≤ (M * Real.exp R) * (Real.exp (r + 1) / (Real.exp 1 - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ hexp1_sub_pos.le
            have hpow : (Real.exp 1) ^ N = Real.exp (N : ℝ) := by
              rw [← Real.exp_nat_mul, mul_one]
            rw [hpow]
            linarith [Real.exp_le_exp.mpr (le_of_lt hN_lt)]
        _ = C₁ * Real.exp r := by
            dsimp only [C₁]
            rw [Real.exp_add, Real.exp_add]
            ring
    · -- Bound 2
      intro w hxw hyw hqw
      change |bilinForm n (c γ).1 w.1| ≤ C₂ * (r + 1)
      rw [htele]
      have hsum_eq : bilinForm n (∑ j ∈ Finset.range N, (g j).1.1 (c (s j))).1 w.1 =
          ∑ j ∈ Finset.range N, bilinForm n ((g j).1.1 (c (s j))).1 w.1 := by
        simp only [Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      rw [hsum_eq]
      calc |∑ j ∈ Finset.range N, bilinForm n ((g j).1.1 (c (s j))).1 w.1|
          ≤ ∑ j ∈ Finset.range N, |bilinForm n ((g j).1.1 (c (s j))).1 w.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range N, M * Real.exp R := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j < N := Finset.mem_range.mp hj
            have h1 := F.abs_bilinForm_cocycle_term_le x₀ (g j) (c (s j)) w
            have h2 := F.refNorm_le_exp_hypDist_mul_refNorm (p j) (F.hypAct (g j).1 x₀) w
            have hpw : bilinForm n (p j).1.1 w.1 = 0 :=
              F.bilinForm_hypGeodesic_eq_zero x₀ y (t j) (ht0 j) (htr j) hxw hyw
            have hrpw : F.refNorm (p j) w = 1 :=
              F.refNorm_eq_one_of_ortho_quadForm_one (p j) hpw hqw
            rw [hrpw, mul_one] at h2
            have h3 : F.refNorm (F.hypAct (g j).1 x₀) w ≤ Real.exp R :=
              h2.trans (Real.exp_le_exp.mpr (hg_close j))
            exact h1.trans (mul_le_mul (hs_bound j hjN) h3 (F.refNorm_nonneg _ _) hM_nn)
        _ = (N : ℝ) * (M * Real.exp R) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ (r + 1) * (M * Real.exp R) :=
            mul_le_mul_of_nonneg_right (le_of_lt hN_lt) (by positivity)
        _ = C₂ * (r + 1) := by dsimp only [C₂]; ring
    · -- Bound 3
      intro _
      let v₀ : F.lorentzSubspace := x₀.1 + F.hypDir x₀ y
      change |bilinForm n (c γ).1 v₀.1| ≤ C₃
      rw [htele]
      have hsum_eq : bilinForm n (∑ j ∈ Finset.range N, (g j).1.1 (c (s j))).1 v₀.1 =
          ∑ j ∈ Finset.range N, bilinForm n ((g j).1.1 (c (s j))).1 v₀.1 := by
        simp only [Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      rw [hsum_eq]
      calc |∑ j ∈ Finset.range N, bilinForm n ((g j).1.1 (c (s j))).1 v₀.1|
          ≤ ∑ j ∈ Finset.range N, |bilinForm n ((g j).1.1 (c (s j))).1 v₀.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range N, (M * Real.sqrt 2 * Real.exp R) * (Real.exp (-1)) ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjN : j < N := Finset.mem_range.mp hj
            have h1 := F.abs_bilinForm_cocycle_term_le x₀ (g j) (c (s j)) v₀
            have h2 := F.refNorm_le_exp_hypDist_mul_refNorm (p j) (F.hypAct (g j).1 x₀) v₀
            have hrv : F.refNorm (p j) v₀ = Real.sqrt 2 * Real.exp (-(j : ℝ)) := by
              have hval := F.refNorm_hypGeodesic_add_hypDir hr_pos (t j) (ht0 j) (htr j)
              exact hval.trans (by rw [ht_lt j hjN])
            have hexp_j : Real.exp (-(j : ℝ)) = (Real.exp (-1)) ^ j := by
              rw [← Real.exp_nat_mul]
              congr 1
              ring
            have h3 : F.refNorm (F.hypAct (g j).1 x₀) v₀ ≤
                Real.exp R * (Real.sqrt 2 * (Real.exp (-1)) ^ j) := by
              rw [hrv, hexp_j] at h2
              exact h2.trans (mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (hg_close j)) (by positivity))
            calc |bilinForm n ((g j).1.1 (c (s j))).1 v₀.1|
                ≤ F.refNorm x₀ (c (s j)) * F.refNorm (F.hypAct (g j).1 x₀) v₀ := h1
              _ ≤ M * (Real.exp R * (Real.sqrt 2 * (Real.exp (-1)) ^ j)) :=
                  mul_le_mul (hs_bound j hjN) h3 (F.refNorm_nonneg _ _) hM_nn
              _ = (M * Real.sqrt 2 * Real.exp R) * (Real.exp (-1)) ^ j := by ring
        _ = (M * Real.sqrt 2 * Real.exp R) * ∑ j ∈ Finset.range N, (Real.exp (-1)) ^ j := by
            rw [Finset.mul_sum]
        _ = (M * Real.sqrt 2 * Real.exp R) *
            ((1 - (Real.exp (-1)) ^ N) / (1 - Real.exp (-1))) := by
            rw [geom_sum_eq (ne_of_lt hexp_neg1_lt)]
            congr 1
            have hne : Real.exp (-1) - 1 ≠ 0 := ne_of_lt (by linarith)
            have hne' : 1 - Real.exp (-1) ≠ 0 := ne_of_gt h1_sub_exp_neg1_pos
            field_simp [hne, hne']
            ring
        _ ≤ (M * Real.sqrt 2 * Real.exp R) * (1 / (1 - Real.exp (-1))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine div_le_div_of_nonneg_right ?_ h1_sub_exp_neg1_pos.le
            have hnn : 0 ≤ (Real.exp (-1)) ^ N := by positivity
            linarith
        _ = C₃ := by dsimp only [C₃]; ring

end OppositeFrame

end Papers.arxiv_2301_03707
