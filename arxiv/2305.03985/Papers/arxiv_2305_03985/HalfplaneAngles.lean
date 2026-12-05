module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, William Lochet, Saket
   Saurabh, Jie Xue, "Minimum-Membership Geometric Set Cover, Revisited", arXiv:2305.03985,
   https://arxiv.org/abs/2305.03985. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03985.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 1a): Halfplane Primitives, Clockwise Angles, and Winding Bits

This module builds the foundational 2D geometry and clockwise ordered angle infrastructure used
throughout Section 3 (`main.tex:455-464`):

* `det2`, `dot2`, `Halfplane.eval_add_smul_vec`, `Halfplane.convex`, `Halfplane.compl_convex`:
  elementary halfplane geometry and convexity.
* `hpUnion`, `hpInter`, `complRegion`, and classical `Finset` helpers (`fsetErase`, `fsetInsert`,
  `fsetImage`).
* `cwAngle`, `hpAngle`, `rayAngle`, `windBit`: clockwise ordered angle in `[0, 2π)` and its
  winding-bit decomposition `cwAngle u v = rayAngle v - rayAngle u + 2π * windBit u v`, together
  with trigonometric, additivity, and positive-linear-combination lemmas.
-/

public section

namespace Papers.arxiv_2305_03985

/-! ### Classical `Finset` Helpers -/

/-- Erase an element from a `Finset` using classical decidable equality. -/
noncomputable def fsetErase {α : Type*} (s : Finset α) (a : α) : Finset α := by
  classical exact s.erase a

@[simp] theorem mem_fsetErase {α : Type*} {s : Finset α} {a b : α} :
    b ∈ fsetErase s a ↔ b ≠ a ∧ b ∈ s := by
  classical simp [fsetErase]

theorem fsetErase_eq_erase {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    fsetErase s a = s.erase a := by
  ext x; simp

/-- Insert an element into a `Finset` using classical decidable equality. -/
noncomputable def fsetInsert {α : Type*} (a : α) (s : Finset α) : Finset α := by
  classical exact insert a s

@[simp] theorem mem_fsetInsert {α : Type*} {s : Finset α} {a b : α} :
    b ∈ fsetInsert a s ↔ b = a ∨ b ∈ s := by
  classical simp [fsetInsert]

theorem fsetInsert_eq_insert {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    fsetInsert a s = insert a s := by
  ext x; simp

/-- Image of a `Finset` under a function using classical decidable equality. -/
noncomputable def fsetImage {α β : Type*} (f : α → β) (s : Finset α) : Finset β := by
  classical exact s.image f

@[simp] theorem mem_fsetImage {α β : Type*} {f : α → β} {s : Finset α} {b : β} :
    b ∈ fsetImage f s ↔ ∃ a ∈ s, f a = b := by
  classical simp [fsetImage]

theorem fsetImage_eq_image {α β : Type*} [DecidableEq β] (f : α → β) (s : Finset α) :
    fsetImage f s = s.image f := by
  ext x; simp

/-! ### Basic Halfplane Operations -/

/-- 2D determinant (signed cross product) `u_x v_y - u_y v_x`. -/
@[expose] def det2 (u v : Point 2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

theorem det2_eq_coords (u v : Point 2) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp] theorem det2_self (u : Point 2) : det2 u u = 0 := by
  simp only [det2]
  ring

/-- 2D dot product `u_x v_x + u_y v_y`. -/
@[expose] def dot2 (u v : Point 2) : ℝ :=
  u 0 * v 0 + u 1 * v 1

theorem dot2_eq_coords (u v : Point 2) : dot2 u v = u 0 * v 0 + u 1 * v 1 := rfl

theorem Halfplane.mem_iff_eval {p : Point 2} {H : Halfplane} :
    p ∈ H ↔ 0 ≤ H.eval p :=
  Iff.rfl

theorem Halfplane.normal_ne_zero (H : Halfplane) : H.normal ≠ 0 := by
  intro h
  have h0 : H.a = 0 := by
    have := congrArg (fun v : Point 2 ↦ v 0) h
    simpa [Halfplane.normal_eq_mkPt2] using this
  have h1 : H.b = 0 := by
    have := congrArg (fun v : Point 2 ↦ v 1) h
    simpa [Halfplane.normal_eq_mkPt2] using this
  have hns := H.norm_sq
  rw [h0, h1] at hns
  norm_num at hns

theorem Halfplane.eval_add_smul_vec (H : Halfplane) (p d : Point 2) (t : ℝ) :
    H.eval (p + t • d) = H.eval p + t * dot2 H.normal d := by
  simp only [Halfplane.eval_eq_linear, dot2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Halfplane.eval_convexComb (H : Halfplane) (p q : Point 2) (a b : ℝ) :
    H.eval (a • p + b • q) = a * H.eval p + b * H.eval q + (1 - a - b) * H.c := by
  simp only [Halfplane.eval_eq_linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem Halfplane.convex (H : Halfplane) : Convex ℝ (H : Set (Point 2)) := by
  intro p hp q hq a b ha hb hab
  rw [SetLike.mem_coe, Halfplane.mem_iff_eval] at hp hq ⊢
  rw [Halfplane.eval_convexComb]
  have h0 : 1 - a - b = 0 := by linarith
  rw [h0, zero_mul, add_zero]
  nlinarith

theorem Halfplane.compl_convex (H : Halfplane) : Convex ℝ ((H : Set (Point 2))ᶜ) := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_compl_iff, SetLike.mem_coe, Halfplane.mem_iff_eval, not_le] at hp hq ⊢
  rw [Halfplane.eval_convexComb]
  have h0 : 1 - a - b = 0 := by linarith
  rw [h0, zero_mul, add_zero]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; linarith
  · nlinarith

theorem Halfplane.nonempty (H : Halfplane) : (H : Set (Point 2)).Nonempty :=
  ⟨H.basePoint, by rw [SetLike.mem_coe, Halfplane.mem_iff_eval, H.eval_basePoint]⟩

theorem Halfplane.abs_a_le_one (H : Halfplane) : |H.a| ≤ 1 := by
  have h : H.a ^ 2 ≤ 1 := by nlinarith [H.norm_sq, sq_nonneg H.b]
  nlinarith [sq_abs H.a, abs_nonneg H.a]

theorem Halfplane.abs_b_le_one (H : Halfplane) : |H.b| ≤ 1 := by
  have h : H.b ^ 2 ≤ 1 := by nlinarith [H.norm_sq, sq_nonneg H.a]
  nlinarith [sq_abs H.b, abs_nonneg H.b]

/-- Union `⋃ R` of a finite family of halfplanes (`main.tex:459`). -/
@[expose] def hpUnion (R : Finset Halfplane) : Set (Point 2) :=
  ⋃ H ∈ R, (H : Set (Point 2))

/-- Intersection `⋂ R` of a finite family of halfplanes (`main.tex:459`). -/
@[expose] def hpInter (R : Finset Halfplane) : Set (Point 2) :=
  ⋂ H ∈ R, (H : Set (Point 2))

/-- Complement region `closure (ℝ² \ ⋃ R)` of a finite family of halfplanes (`main.tex:462`). -/
@[expose] def complRegion (R : Finset Halfplane) : Set (Point 2) :=
  closure (hpUnion R)ᶜ

theorem complRegion_eq_of_hpUnion_eq {R₁ R₂ : Finset Halfplane} (h : hpUnion R₁ = hpUnion R₂) :
    complRegion R₁ = complRegion R₂ := by
  simp [complRegion, h]

@[simp] theorem mem_hpUnion_iff {p : Point 2} {R : Finset Halfplane} :
    p ∈ hpUnion R ↔ ∃ H ∈ R, p ∈ H := by
  simp [hpUnion]

@[simp] theorem mem_hpInter_iff {p : Point 2} {R : Finset Halfplane} :
    p ∈ hpInter R ↔ ∀ H ∈ R, p ∈ H := by
  simp [hpInter]

theorem hpUnion_mono {R₁ R₂ : Finset Halfplane} (h : R₁ ⊆ R₂) :
    hpUnion R₁ ⊆ hpUnion R₂ := fun _ hp ↦ by
  obtain ⟨H, hH, hpH⟩ := mem_hpUnion_iff.mp hp
  exact mem_hpUnion_iff.mpr ⟨H, h hH, hpH⟩

theorem hpUnion_empty : hpUnion ∅ = ∅ := by
  ext p; simp

theorem hpInter_empty : hpInter ∅ = Set.univ := by
  ext p; simp

/-! ### Clockwise Ordered Angles and Winding Bits (`main.tex:457-458`) -/

/-- Interpret a 2D vector as a complex number. -/
@[expose] def toComplex (v : Point 2) : ℂ :=
  ⟨v 0, v 1⟩

theorem toComplex_ne_zero_iff (v : Point 2) : toComplex v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro h hv
    apply h
    subst hv
    exact Complex.ext rfl rfl
  · intro h hc
    apply h
    exact pt2_ext (congrArg Complex.re hc) (congrArg Complex.im hc)

theorem norm_toComplex_pos {v : Point 2} (hv : v ≠ 0) : 0 < ‖toComplex v‖ :=
  norm_pos_iff.mpr ((toComplex_ne_zero_iff v).mpr hv)

theorem norm_sq_toComplex (v : Point 2) : ‖toComplex v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [toComplex, sq]

/-- Clockwise ordered angle `ang(u, v) ∈ [0, 2π)` from nonzero vector `u` to `v`
(`main.tex:457`). -/
noncomputable def cwAngle (u v : Point 2) : ℝ :=
  let θ := Complex.arg (toComplex u / toComplex v)
  if 0 ≤ θ then θ else θ + 2 * Real.pi

/-- Clockwise ordered angle `ang(H, J) = ang(normal H, normal J)` between two halfplanes
(`main.tex:458`). -/
@[expose] noncomputable def hpAngle (H J : Halfplane) : ℝ :=
  cwAngle H.normal J.normal

theorem hpAngle_eq_cwAngle (H J : Halfplane) : hpAngle H J = cwAngle H.normal J.normal := rfl

/-- Clockwise polar angle of `u` measured from the positive `x`-axis `(1, 0)`. -/
@[expose] noncomputable def rayAngle (u : Point 2) : ℝ :=
  cwAngle (mkPt2 1 0) u

/-- Winding bit `1` if going clockwise from `u` to `v` crosses the positive `x`-axis `(1, 0)`,
and `0` otherwise. -/
noncomputable def windBit (u v : Point 2) : ℕ := by
  classical exact if rayAngle v < rayAngle u then 1 else 0

theorem windBit_eq_one_of_lt {u v : Point 2} (h : rayAngle v < rayAngle u) :
    windBit u v = 1 := by
  classical
  simp [windBit, h]

theorem windBit_eq_zero_of_le {u v : Point 2} (h : rayAngle u ≤ rayAngle v) :
    windBit u v = 0 := by
  classical
  simp [windBit, not_lt.mpr h]

theorem windBit_le_one (u v : Point 2) : windBit u v ≤ 1 := by
  classical
  unfold windBit
  split_ifs <;> omega

theorem cwAngle_nonneg (u v : Point 2) : 0 ≤ cwAngle u v := by
  unfold cwAngle
  dsimp only
  split_ifs with h
  · exact h
  · linarith [Complex.neg_pi_lt_arg (toComplex u / toComplex v), Real.pi_pos]

theorem cwAngle_lt_two_pi (u v : Point 2) : cwAngle u v < 2 * Real.pi := by
  unfold cwAngle
  dsimp only
  split_ifs with h
  · linarith [Complex.arg_le_pi (toComplex u / toComplex v), Real.pi_pos]
  · linarith

theorem cwAngle_self {u : Point 2} (hu : u ≠ 0) : cwAngle u u = 0 := by
  unfold cwAngle
  have hc : toComplex u ≠ 0 := (toComplex_ne_zero_iff u).mpr hu
  simp [div_self hc]

private theorem exp_cwAngle_mul_I {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    Complex.exp ((cwAngle u v : ℂ) * Complex.I) =
      (toComplex u / (‖toComplex u‖ : ℂ)) / (toComplex v / (‖toComplex v‖ : ℂ)) := by
  have hcu : toComplex u ≠ 0 := (toComplex_ne_zero_iff u).mpr hu
  have hcv : toComplex v ≠ 0 := (toComplex_ne_zero_iff v).mpr hv
  have hdiv : toComplex u / toComplex v ≠ 0 := div_ne_zero hcu hcv
  have hexp : Complex.exp ((cwAngle u v : ℂ) * Complex.I) =
      Complex.exp (((toComplex u / toComplex v).arg : ℂ) * Complex.I) := by
    unfold cwAngle
    dsimp only
    split_ifs
    · rfl
    · push_cast
      rw [add_mul, Complex.exp_add]
      have h2pi : Complex.exp ((2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
        simpa [mul_assoc] using Complex.exp_two_pi_mul_I
      rw [h2pi, mul_one]
  rw [hexp]
  have hnorm : (‖toComplex u / toComplex v‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hdiv)
  have h1 := Complex.norm_mul_exp_arg_mul_I (toComplex u / toComplex v)
  have h2 : Complex.exp (((toComplex u / toComplex v).arg : ℂ) * Complex.I) =
      (toComplex u / toComplex v) / (‖toComplex u / toComplex v‖ : ℂ) := by
    rw [eq_div_iff hnorm, mul_comm, h1]
  rw [h2, norm_div]
  push_cast
  have hnu : (‖toComplex u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_toComplex_pos hu).ne'
  have hnv : (‖toComplex v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_toComplex_pos hv).ne'
  field_simp

/-- Fundamental winding-bit identity: for any nonzero `u, v`,
`cwAngle u v = rayAngle v - rayAngle u + 2π * windBit u v`. -/
theorem cwAngle_eq_rayAngle_sub_add_windBit {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    cwAngle u v = rayAngle v - rayAngle u + 2 * Real.pi * (windBit u v : ℝ) := by
  classical
  have he1 : mkPt2 1 0 ≠ 0 := by
    intro h
    have := congrArg (fun p : Point 2 ↦ p 0) h
    simp at this
  have hcu1 : toComplex (mkPt2 1 0) = 1 :=
    Complex.ext (by simp [toComplex]) (by simp [toComplex])
  have hru : Complex.exp ((rayAngle u : ℂ) * Complex.I) =
      1 / (toComplex u / (‖toComplex u‖ : ℂ)) := by
    unfold rayAngle
    rw [exp_cwAngle_mul_I he1 hu, hcu1, norm_one]
    simp
  have hrv : Complex.exp ((rayAngle v : ℂ) * Complex.I) =
      1 / (toComplex v / (‖toComplex v‖ : ℂ)) := by
    unfold rayAngle
    rw [exp_cwAngle_mul_I he1 hv, hcu1, norm_one]
    simp
  have hEqExp : Complex.exp ((cwAngle u v : ℂ) * Complex.I) =
      Complex.exp (((rayAngle v - rayAngle u : ℝ) : ℂ) * Complex.I) := by
    rw [exp_cwAngle_mul_I hu hv]
    push_cast
    rw [sub_mul, Complex.exp_sub, hrv, hru]
    have h1 : toComplex u / (‖toComplex u‖ : ℂ) ≠ 0 :=
      div_ne_zero ((toComplex_ne_zero_iff u).mpr hu)
        (Complex.ofReal_ne_zero.mpr (norm_toComplex_pos hu).ne')
    have h2 : toComplex v / (‖toComplex v‖ : ℂ) ≠ 0 :=
      div_ne_zero ((toComplex_ne_zero_iff v).mpr hv)
        (Complex.ofReal_ne_zero.mpr (norm_toComplex_pos hv).ne')
    field_simp
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hEqExp
  have hreal : cwAngle u v = rayAngle v - rayAngle u + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.add_im,
      Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  have h1 := cwAngle_nonneg u v
  have h2 := cwAngle_lt_two_pi u v
  have hru0 : 0 ≤ rayAngle u := cwAngle_nonneg (mkPt2 1 0) u
  have hru2 : rayAngle u < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) u
  have hrv0 : 0 ≤ rayAngle v := cwAngle_nonneg (mkPt2 1 0) v
  have hrv2 : rayAngle v < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) v
  have hpi : 0 < Real.pi := Real.pi_pos
  unfold windBit
  split_ifs with hlt
  · have hk1 : k = 1 := by
      have hgt0 : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hlt2 : (k : ℝ) < 2 := by nlinarith
      have h1' : (0 : ℤ) < k := by exact_mod_cast hgt0
      have h2' : k < (2 : ℤ) := by exact_mod_cast hlt2
      omega
    rw [hk1] at hreal
    push_cast at hreal ⊢
    linarith
  · have hk0 : k = 0 := by
      have hgt : (-1 : ℝ) < (k : ℝ) := by nlinarith
      have hlt' : (k : ℝ) < 1 := by nlinarith
      have h1' : (-1 : ℤ) < k := by exact_mod_cast hgt
      have h2' : k < (1 : ℤ) := by exact_mod_cast hlt'
      omega
    rw [hk0] at hreal
    push_cast at hreal ⊢
    linarith

theorem sin_cwAngle {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.sin (cwAngle u v) = (-det2 u v) / (‖toComplex u‖ * ‖toComplex v‖) := by
  have hcu : toComplex u ≠ 0 := (toComplex_ne_zero_iff u).mpr hu
  have hcv : toComplex v ≠ 0 := (toComplex_ne_zero_iff v).mpr hv
  have hsin : Real.sin (cwAngle u v) = Real.sin (toComplex u / toComplex v).arg := by
    unfold cwAngle
    dsimp only
    split_ifs
    · rfl
    · exact Real.sin_add_two_pi _
  rw [hsin, Complex.sin_arg, norm_div]
  have him : (toComplex u / toComplex v).im = (-det2 u v) / ‖toComplex v‖ ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]
    simp only [toComplex, det2]
    ring
  rw [him]
  have hnu : ‖toComplex u‖ ≠ 0 := (norm_toComplex_pos hu).ne'
  have hnv : ‖toComplex v‖ ≠ 0 := (norm_toComplex_pos hv).ne'
  field_simp

theorem cos_cwAngle {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.cos (cwAngle u v) = dot2 u v / (‖toComplex u‖ * ‖toComplex v‖) := by
  have hcu : toComplex u ≠ 0 := (toComplex_ne_zero_iff u).mpr hu
  have hcv : toComplex v ≠ 0 := (toComplex_ne_zero_iff v).mpr hv
  have hcos : Real.cos (cwAngle u v) = Real.cos (toComplex u / toComplex v).arg := by
    unfold cwAngle
    dsimp only
    split_ifs
    · rfl
    · exact Real.cos_add_two_pi _
  rw [hcos, Complex.cos_arg (div_ne_zero hcu hcv), norm_div]
  have hre : (toComplex u / toComplex v).re = dot2 u v / ‖toComplex v‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp only [toComplex, dot2]
    ring
  rw [hre]
  have hnu : ‖toComplex u‖ ≠ 0 := (norm_toComplex_pos hu).ne'
  have hnv : ‖toComplex v‖ ≠ 0 := (norm_toComplex_pos hv).ne'
  field_simp

theorem cwAngle_pos_and_lt_pi_iff {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    (0 < cwAngle u v ∧ cwAngle u v < Real.pi) ↔ det2 u v < 0 := by
  have hden : 0 < ‖toComplex u‖ * ‖toComplex v‖ :=
    mul_pos (norm_toComplex_pos hu) (norm_toComplex_pos hv)
  have hsin := sin_cwAngle hu hv
  constructor
  · intro ⟨h0, hpi⟩
    have hs : 0 < Real.sin (cwAngle u v) := Real.sin_pos_of_pos_of_lt_pi h0 hpi
    rw [hsin, div_pos_iff_of_pos_right hden] at hs
    linarith
  · intro hdet
    have hs : 0 < Real.sin (cwAngle u v) := by
      rw [hsin, div_pos_iff_of_pos_right hden]
      linarith
    have h0 := cwAngle_nonneg u v
    have h2pi := cwAngle_lt_two_pi u v
    constructor
    · by_contra hle
      have heq : cwAngle u v = 0 := by linarith
      rw [heq, Real.sin_zero] at hs
      linarith
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, Real.sin_pi] at hs; linarith
      · have hneg : Real.sin (cwAngle u v) < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (x := cwAngle u v - Real.pi) (by linarith)
            (by linarith)
          rw [Real.sin_sub_pi] at this
          linarith
        linarith

theorem cwAngle_gt_pi_iff {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    Real.pi < cwAngle u v ↔ 0 < det2 u v := by
  have hden : 0 < ‖toComplex u‖ * ‖toComplex v‖ :=
    mul_pos (norm_toComplex_pos hu) (norm_toComplex_pos hv)
  have hsin := sin_cwAngle hu hv
  have h0 := cwAngle_nonneg u v
  have h2pi := cwAngle_lt_two_pi u v
  constructor
  · intro hgt
    have hneg : Real.sin (cwAngle u v) < 0 := by
      have := Real.sin_pos_of_pos_of_lt_pi (x := cwAngle u v - Real.pi) (by linarith) (by linarith)
      rw [Real.sin_sub_pi] at this
      linarith
    rw [hsin, div_neg_iff] at hneg
    rcases hneg with ⟨_, hbad⟩ | ⟨hneg', _⟩ <;> linarith
  · intro hdet
    have hs : Real.sin (cwAngle u v) < 0 := by
      rw [hsin]
      exact div_neg_of_neg_of_pos (by linarith) hden
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ Real.sin (cwAngle u v) := Real.sin_nonneg_of_nonneg_of_le_pi h0 hle
    linarith

theorem cwAngle_eq_zero_iff {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    cwAngle u v = 0 ↔ det2 u v = 0 ∧ 0 < dot2 u v := by
  have hden : 0 < ‖toComplex u‖ * ‖toComplex v‖ :=
    mul_pos (norm_toComplex_pos hu) (norm_toComplex_pos hv)
  have hsin := sin_cwAngle hu hv
  have hcos := cos_cwAngle hu hv
  constructor
  · intro h0
    rw [h0, Real.sin_zero] at hsin
    rw [h0, Real.cos_zero] at hcos
    have hd : det2 u v = 0 := by
      have : -det2 u v = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right hden.ne'
      linarith
    have hdot : 0 < dot2 u v := by
      have : dot2 u v = ‖toComplex u‖ * ‖toComplex v‖ := by
        rw [← one_mul (‖toComplex u‖ * ‖toComplex v‖), hcos, div_mul_cancel₀ _ hden.ne']
      linarith
    exact ⟨hd, hdot⟩
  · rintro ⟨hdet, hdot⟩
    have hc : 0 < Real.cos (cwAngle u v) := by rw [hcos]; exact div_pos hdot hden
    have hle : cwAngle u v ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have := (cwAngle_gt_pi_iff hu hv).mp hgt
      linarith
    have hnotlt : ¬ (0 < cwAngle u v ∧ cwAngle u v < Real.pi) := by
      intro h
      have := (cwAngle_pos_and_lt_pi_iff hu hv).mp h
      linarith
    have h0 := cwAngle_nonneg u v
    by_contra hne
    have hpos : 0 < cwAngle u v := lt_of_le_of_ne h0 (Ne.symm hne)
    have hpi : cwAngle u v = Real.pi := by
      by_contra hnepi
      exact hnotlt ⟨hpos, lt_of_le_of_ne hle hnepi⟩
    rw [hpi, Real.cos_pi] at hc
    linarith

theorem cwAngle_eq_pi_iff {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) :
    cwAngle u v = Real.pi ↔ det2 u v = 0 ∧ dot2 u v < 0 := by
  have hden : 0 < ‖toComplex u‖ * ‖toComplex v‖ :=
    mul_pos (norm_toComplex_pos hu) (norm_toComplex_pos hv)
  have hsin := sin_cwAngle hu hv
  have hcos := cos_cwAngle hu hv
  constructor
  · intro hpi
    rw [hpi, Real.sin_pi] at hsin
    rw [hpi, Real.cos_pi] at hcos
    have hd : det2 u v = 0 := by
      have : -det2 u v = 0 := (div_eq_zero_iff.mp hsin.symm).resolve_right hden.ne'
      linarith
    have hdot : dot2 u v < 0 := by
      have : dot2 u v = -(‖toComplex u‖ * ‖toComplex v‖) := by
        have h1 := (div_eq_iff hden.ne').mp hcos.symm
        linarith
      linarith
    exact ⟨hd, hdot⟩
  · rintro ⟨hdet, hdot⟩
    have hc : Real.cos (cwAngle u v) < 0 := by
      rw [hcos]
      exact div_neg_of_neg_of_pos hdot hden
    have hle : cwAngle u v ≤ Real.pi := by
      by_contra hgt
      push Not at hgt
      have := (cwAngle_gt_pi_iff hu hv).mp hgt
      linarith
    have hnotlt : ¬ (0 < cwAngle u v ∧ cwAngle u v < Real.pi) := by
      intro h
      have := (cwAngle_pos_and_lt_pi_iff hu hv).mp h
      linarith
    have h0 := cwAngle_nonneg u v
    by_contra hne
    have hltpi : cwAngle u v < Real.pi := lt_of_le_of_ne hle hne
    have hz : cwAngle u v = 0 := by
      by_contra hne0
      exact hnotlt ⟨lt_of_le_of_ne h0 (Ne.symm hne0), hltpi⟩
    rw [hz, Real.cos_zero] at hc
    linarith

theorem cwAngle_add_of_lt {u v w : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hlt : cwAngle u v < cwAngle u w) :
    cwAngle u w = cwAngle u v + cwAngle v w ∧ 0 < cwAngle v w := by
  have huv := cwAngle_eq_rayAngle_sub_add_windBit hu hv
  have hvw := cwAngle_eq_rayAngle_sub_add_windBit hv hw
  have huw := cwAngle_eq_rayAngle_sub_add_windBit hu hw
  have h1 := cwAngle_nonneg u v
  have h2 := cwAngle_nonneg v w
  have h3 := cwAngle_lt_two_pi u w
  have h4 := cwAngle_lt_two_pi u v
  have h5 := cwAngle_lt_two_pi v w
  let k : ℤ := (windBit u v : ℤ) + (windBit v w : ℤ) - (windBit u w : ℤ)
  have hsum : cwAngle u v + cwAngle v w - cwAngle u w = 2 * Real.pi * (k : ℝ) := by
    dsimp only [k]
    push_cast
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk0 : k = 0 := by
    have hgt : (-1 : ℝ) < (k : ℝ) := by
      have : -2 * Real.pi < cwAngle u v + cwAngle v w - cwAngle u w := by linarith
      nlinarith
    have hlt' : (k : ℝ) < 1 := by
      have : cwAngle u v + cwAngle v w - cwAngle u w < 2 * Real.pi := by linarith
      nlinarith
    have h1' : (-1 : ℤ) < k := by exact_mod_cast hgt
    have h2' : k < (1 : ℤ) := by exact_mod_cast hlt'
    omega
  rw [hk0] at hsum
  simp only [Int.cast_zero, mul_zero] at hsum
  exact ⟨by linarith, by linarith⟩

theorem cwAngle_eq_zero_of_cwAngle_eq {d u v : Point 2} (hd : d ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (heq : cwAngle d u = cwAngle d v) : cwAngle u v = 0 := by
  have h1 := cwAngle_eq_rayAngle_sub_add_windBit hd hu
  have h2 := cwAngle_eq_rayAngle_sub_add_windBit hd hv
  have h3 := cwAngle_eq_rayAngle_sub_add_windBit hu hv
  let k : ℤ := (windBit d u : ℤ) - (windBit d v : ℤ)
  have hdiff : rayAngle v - rayAngle u = 2 * Real.pi * (k : ℝ) := by
    dsimp only [k]
    push_cast
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu0 : 0 ≤ rayAngle u := cwAngle_nonneg (mkPt2 1 0) u
  have hu2 : rayAngle u < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) u
  have hv0 : 0 ≤ rayAngle v := cwAngle_nonneg (mkPt2 1 0) v
  have hv2 : rayAngle v < 2 * Real.pi := cwAngle_lt_two_pi (mkPt2 1 0) v
  have hk0 : k = 0 := by
    have h1' : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have h2' : (k : ℝ) < 1 := by nlinarith
    have h1z : (-1 : ℤ) < k := by exact_mod_cast h1'
    have h2z : k < (1 : ℤ) := by exact_mod_cast h2'
    omega
  have hreq : rayAngle u = rayAngle v := by
    rw [hk0] at hdiff
    simp only [Int.cast_zero, mul_zero] at hdiff
    linarith
  rw [h3]
  have hw0 : windBit u v = 0 := by unfold windBit; simp [hreq]
  rw [hw0, hreq]
  simp

theorem cwAngle_symm_add {u v : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) (hne : cwAngle u v ≠ 0) :
    cwAngle u v + cwAngle v u = 2 * Real.pi := by
  have huv := cwAngle_eq_rayAngle_sub_add_windBit hu hv
  have hvu := cwAngle_eq_rayAngle_sub_add_windBit hv hu
  have h1 := cwAngle_nonneg u v
  have h2 := cwAngle_nonneg v u
  have h3 := cwAngle_lt_two_pi u v
  have h4 := cwAngle_lt_two_pi v u
  have hpos : 0 < cwAngle u v := lt_of_le_of_ne h1 (Ne.symm hne)
  have hsum : cwAngle u v + cwAngle v u =
      2 * Real.pi * ((windBit u v + windBit v u : ℕ) : ℝ) := by
    push_cast; linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk : windBit u v + windBit v u = 1 := by
    have hgt0 : (0 : ℝ) < ((windBit u v + windBit v u : ℕ) : ℝ) := by nlinarith
    have hlt2 : ((windBit u v + windBit v u : ℕ) : ℝ) < 2 := by nlinarith
    have h1' : 0 < windBit u v + windBit v u := by exact_mod_cast hgt0
    have h2' : windBit u v + windBit v u < 2 := by exact_mod_cast hlt2
    omega
  rw [hk] at hsum
  simpa using hsum

/-- Cramer's rule positive-combination lemma: if `0 < ang(u, v) < ang(u, w) < π`, then `v` is a
strictly positive linear combination `α • u + β • w` (`α, β > 0`). -/
theorem pos_comb_of_cwAngle_between {u v w : Point 2} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (h1 : 0 < cwAngle u v) (h2 : cwAngle u v < cwAngle u w) (h3 : cwAngle u w < Real.pi) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ v = α • u + β • w := by
  have ⟨hadd, hvw_pos⟩ := cwAngle_add_of_lt hu hv hw h2
  have huv_det : det2 u v < 0 := (cwAngle_pos_and_lt_pi_iff hu hv).mp ⟨h1, by linarith⟩
  have huw_det : det2 u w < 0 := (cwAngle_pos_and_lt_pi_iff hu hw).mp ⟨by linarith, h3⟩
  have hvw_det : det2 v w < 0 := (cwAngle_pos_and_lt_pi_iff hv hw).mp ⟨hvw_pos, by linarith⟩
  let D := -det2 u w
  have hD : 0 < D := by dsimp only [D]; linarith
  refine ⟨(-det2 v w) / D, (-det2 u v) / D, div_pos (by linarith) hD, div_pos (by linarith) hD, ?_⟩
  refine pt2_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD.ne']
    simp only [D, det2]
    ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD.ne']
    simp only [D, det2]
    ring

theorem hpAngle_eq_zero_iff_normal_eq (H J : Halfplane) :
    hpAngle H J = 0 ↔ H.a = J.a ∧ H.b = J.b := by
  unfold hpAngle
  rw [cwAngle_eq_zero_iff H.normal_ne_zero J.normal_ne_zero]
  simp only [det2, dot2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
  constructor
  · rintro ⟨hdet, hdot⟩
    have hsq : (H.a * J.a + H.b * J.b) ^ 2 = 1 := by
      have h1 := H.norm_sq
      have h2 := J.norm_sq
      nlinarith
    have hdot1 : H.a * J.a + H.b * J.b = 1 := by nlinarith
    have hdiff : (H.a - J.a) ^ 2 + (H.b - J.b) ^ 2 = 0 := by
      nlinarith [H.norm_sq, J.norm_sq]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    exact ⟨by ring, by linarith [J.norm_sq]⟩

theorem hpAngle_eq_pi_iff_normal_neg (H J : Halfplane) :
    hpAngle H J = Real.pi ↔ J.a = -H.a ∧ J.b = -H.b := by
  unfold hpAngle
  rw [cwAngle_eq_pi_iff H.normal_ne_zero J.normal_ne_zero]
  simp only [det2, dot2, Halfplane.normal_eq_mkPt2, mkPt2_zero, mkPt2_one]
  constructor
  · rintro ⟨hdet, hdot⟩
    have hsq : (H.a * J.a + H.b * J.b) ^ 2 = 1 := by
      have h1 := H.norm_sq
      have h2 := J.norm_sq
      nlinarith
    have hdot1 : H.a * J.a + H.b * J.b = -1 := by nlinarith
    have hsum : (H.a + J.a) ^ 2 + (H.b + J.b) ^ 2 = 0 := by
      nlinarith [H.norm_sq, J.norm_sq]
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨ha, hb⟩
    rw [ha, hb]
    exact ⟨by ring, by linarith [H.norm_sq]⟩

theorem hp_subset_or_subset_of_hpAngle_zero {H J : Halfplane} (h : hpAngle H J = 0) :
    (H : Set (Point 2)) ⊆ J ∨ (J : Set (Point 2)) ⊆ H := by
  obtain ⟨ha, hb⟩ := (hpAngle_eq_zero_iff_normal_eq H J).mp h
  rcases le_total H.c J.c with hc | hc
  · left
    intro p hp
    rw [SetLike.mem_coe, Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at hp ⊢
    rw [← ha, ← hb]; linarith
  · right
    intro p hp
    rw [SetLike.mem_coe, Halfplane.mem_iff_eval, Halfplane.eval_eq_linear] at hp ⊢
    rw [ha, hb]; linarith

end Papers.arxiv_2305_03985
