module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Basalaev, Sergei Agapov, "Dynamics
   in the Kepler problem on the Heisenberg group", arXiv:2311.15746,
   https://arxiv.org/abs/2311.15746, DOI: https://doi.org/10.1007/s13324-024-00921-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15746.SurfaceTopologySphere

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Surface Topology: Nonnegative-Energy Cylinder Classification

Formalization of the nonnegative-energy (`H ≥ 0`) topological classification of invariant surfaces
of the Heisenberg Kepler problem: for `0 < k`, `0 < F₃`, and `0 ≤ H`, the invariant surface
`invariantSurfaceCart k H F₃ θ₀` is homeomorphic to the cylinder `S^1 × ℝ`.

## Main declarations

- **Cylinder (`H ≥ 0`)**: `nonempty_homeomorph_cylinder_invariantSurfaceCart`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- `\label{ThSurfaceGeometry}` (1b): `nonempty_homeomorph_cylinder_invariantSurfaceCart`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. Nonnegative-Energy Cylinder Homeomorphism -/

section NonnegativeEnergyCylinder

private lemma continuous_sign_paste {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g h : X → ℝ} {F : X → ℝ → Y} (hg : Continuous g)
    (hpos : Continuous (fun x ↦ F x (h x))) (hneg : Continuous (fun x ↦ F x (-h x)))
    (hzero : ∀ x, g x = 0 → h x = 0) :
    Continuous (fun x ↦ F x ((if 0 ≤ g x then 1 else -1) * h x)) := by
  let s₁ : Set X := {x | 0 ≤ g x}; let s₂ : Set X := {x | g x ≤ 0}
  have hc1 : ContinuousOn (fun x ↦ F x ((if 0 ≤ g x then 1 else -1) * h x)) s₁ :=
    hpos.continuousOn.congr fun x hx ↦ by simp only [show 0 ≤ g x from hx, ↓reduceIte, one_mul]
  have hc2 : ContinuousOn (fun x ↦ F x ((if 0 ≤ g x then 1 else -1) * h x)) s₂ :=
    hneg.continuousOn.congr fun x hx ↦ by
      change g x ≤ 0 at hx
      rcases eq_or_lt_of_le hx with h0 | hlt
      · simp [h0, hzero x h0]
      · simp [not_le.mpr hlt]
  exact continuousOn_univ.mp ((eq_univ_of_forall fun x ↦ show x ∈ s₁ ∪ s₂ from le_total 0 (g x)) ▸
    hc1.union_of_isClosed hc2 (isClosed_le continuous_const hg) (isClosed_le hg continuous_const))

private lemma continuous_sign_paste3 {X : Type*} [TopologicalSpace X]
    {f₁ f₂ g h : X → ℝ} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hg : Continuous g) (hh : Continuous h) (hzero : ∀ x, g x = 0 → h x = 0) :
    Continuous (fun x ↦ (f₁ x, f₂ x, (if 0 ≤ g x then 1 else -1) * h x)) :=
  continuous_sign_paste (F := fun x t ↦ (f₁ x, f₂ x, t)) hg
    (hf₁.prodMk (hf₂.prodMk hh)) (hf₁.prodMk (hf₂.prodMk hh.neg)) hzero

private lemma continuous_toLp_sign_paste {X : Type*} [TopologicalSpace X]
    {f₀ g h : X → ℝ} (hf₀ : Continuous f₀) (hg : Continuous g) (hh : Continuous h)
    (hzero : ∀ x, g x = 0 → h x = 0) :
    Continuous (fun x ↦ (WithLp.toLp 2 ![f₀ x, (if 0 ≤ g x then 1 else -1) * h x] :
      EuclideanSpace ℝ (Fin 2))) :=
  have mkC : ∀ u : X → ℝ, Continuous u → Continuous (fun x ↦ (WithLp.toLp 2 ![f₀ x, u x] :
      EuclideanSpace ℝ (Fin 2))) := fun _ hu ↦
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i; exacts [hf₀, hu])
  continuous_sign_paste (F := fun x t ↦ WithLp.toLp 2 ![f₀ x, t]) hg (mkC _ hh)
    (mkC _ hh.neg) hzero

private lemma sign_mul_abs_eq {a s : ℝ} (hs : a ≠ 0 → 0 < s) :
    (if 0 ≤ (if 0 ≤ a then (1 : ℝ) else -1) * s then (1 : ℝ) else -1) * |a| = a := by
  by_cases ha0 : a = 0
  · rw [ha0, abs_zero, mul_zero]
  · have hpos := hs ha0
    by_cases hnn : 0 ≤ a
    · simp only [hnn, ↓reduceIte, one_mul, hpos.le, abs_of_nonneg hnn]
    · simp only [hnn, ↓reduceIte, show ¬ (0 ≤ (-1 : ℝ) * s) by linarith,
        abs_of_neg (not_le.mp hnn)]; ring

private noncomputable def deltaPos (k H F₃ u v : ℝ) : ℝ :=
  √(H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 +
    2 * H * √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃))

private lemma deltaPos_rad_nonneg {k H F₃ : ℝ} (hF3 : 0 ≤ F₃) (hH : 0 ≤ H) (u v : ℝ) :
    0 ≤ H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 +
      2 * H * √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃) := by
  set J := √(k ^ 2 + 2 * H * F₃)
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt (by positivity)
  have hJnn : 0 ≤ J := Real.sqrt_nonneg _
  have hsq : H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 + 2 * H * J * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃) =
      (H * (u ^ 2 + v ^ 2) - J) ^ 2 + 4 * H * J * u ^ 2 := by linear_combination -hJsq
  rw [hsq]; positivity

private noncomputable def zSqCyl (k H F₃ u v : ℝ) : ℝ :=
  let J := √(k ^ 2 + 2 * H * F₃)
  let r₂ := u ^ 2 + v ^ 2
  let D := deltaPos k H F₃ u v
  (F₃ + (J - k) * u ^ 2 - (k + J) * v ^ 2) *
    ((2 * (F₃ + J * (u ^ 2 - v ^ 2)) + H * r₂ ^ 2) / (D + k) + r₂) /
    (8 * (D + k + H * r₂))

private lemma zSqCyl_denom_pos {k H F₃ : ℝ} (hk : 0 < k) (hH : 0 ≤ H) (u v : ℝ) :
    0 < deltaPos k H F₃ u v + k ∧
      0 < 8 * (deltaPos k H F₃ u v + k + H * (u ^ 2 + v ^ 2)) := by
  have hD : 0 ≤ deltaPos k H F₃ u v := Real.sqrt_nonneg _
  have hr : 0 ≤ H * (u ^ 2 + v ^ 2) := mul_nonneg hH (by positivity)
  exact ⟨by linarith, by linarith⟩

private lemma zSqCyl_num_pos {k H F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) (hH : 0 ≤ H)
    {u v : ℝ}
    (hstrip : (k + √(k ^ 2 + 2 * H * F₃)) * v ^ 2 ≤ F₃ + (√(k ^ 2 + 2 * H * F₃) - k) * u ^ 2) :
    0 < (2 * (F₃ + √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2)) + H * (u ^ 2 + v ^ 2) ^ 2) /
      (deltaPos k H F₃ u v + k) + (u ^ 2 + v ^ 2) := by
  set J := √(k ^ 2 + 2 * H * F₃)
  have hDpos := (zSqCyl_denom_pos (F₃ := F₃) hk hH u v).1
  have hlin : k * (u ^ 2 + v ^ 2) ≤ F₃ + J * (u ^ 2 - v ^ 2) := by linarith
  by_cases huv : u ^ 2 + v ^ 2 = 0
  · have hu0 : u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v])
    have hv0 : v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u])
    rw [hu0, hv0]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_self, mul_zero,
      add_zero]
    exact div_pos (by positivity) (by simpa [hu0, hv0] using hDpos)
  · have huv_pos : 0 < u ^ 2 + v ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm huv)
    have hnum_nn : 0 ≤ 2 * (F₃ + J * (u ^ 2 - v ^ 2)) + H * (u ^ 2 + v ^ 2) ^ 2 := by
      have h1 : 0 ≤ k * (u ^ 2 + v ^ 2) := mul_nonneg hk.le huv_pos.le
      have h2 : 0 ≤ H * (u ^ 2 + v ^ 2) ^ 2 := mul_nonneg hH (sq_nonneg _)
      linarith
    exact add_pos_of_nonneg_of_pos (div_nonneg hnum_nn hDpos.le) huv_pos

private lemma mem_invariantSurfaceCart_zero_nonneg_iff {k H F₃ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : 0 ≤ H) (u v z : ℝ) :
    (u, v, z) ∈ invariantSurfaceCart k H F₃ 0 ↔
      (k + √(k ^ 2 + 2 * H * F₃)) * v ^ 2 ≤
          F₃ + (√(k ^ 2 + 2 * H * F₃) - k) * u ^ 2 ∧
        z ^ 2 = zSqCyl k H F₃ u v := by
  set J := √(k ^ 2 + 2 * H * F₃)
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt (by positivity)
  rw [mem_invariantSurfaceCart_iff]
  simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
  rcases eq_or_lt_of_le hH with rfl | hH_pos
  · have hJ_eq : J = k := by
      dsimp [J]; simp only [mul_zero, zero_mul, add_zero]; exact Real.sqrt_sq hk.le
    have hD_eq : deltaPos k 0 F₃ u v = k := by
      dsimp [deltaPos]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_mul, mul_zero, add_zero, zero_add]; exact Real.sqrt_sq hk.le
    have hz_eq : zSqCyl k 0 F₃ u v =
        (F₃ - 2 * k * v ^ 2) * (F₃ + 2 * k * u ^ 2) / (16 * k ^ 2) := by
      dsimp [zSqCyl]
      rw [show deltaPos k 0 F₃ u v = k from hD_eq, show √(k ^ 2 + 2 * 0 * F₃) = k from hJ_eq]
      field_simp [hk.ne']; ring
    rw [hJ_eq, hz_eq]
    refine ⟨fun hsurf ↦ ?_, fun ⟨hstrip, hz2⟩ ↦ ?_⟩
    · have hge : k * (u ^ 2 + v ^ 2) ≤ k * √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ hk.le
        nth_rw 1 [← Real.sqrt_sq (by positivity : 0 ≤ u ^ 2 + v ^ 2)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
      rw [show √(k ^ 2 + 2 * 0 * F₃) = k from hJ_eq] at hsurf
      have hrad : k * √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2) = F₃ + k * (u ^ 2 - v ^ 2) := by linarith
      have hsq : k ^ 2 * ((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2) = (F₃ + k * (u ^ 2 - v ^ 2)) ^ 2 := by
        rw [← hrad, mul_pow, Real.sq_sqrt (by positivity)]
      exact ⟨by linarith, by field_simp [hk.ne']; linarith⟩
    · have h16 : 16 * k ^ 2 * z ^ 2 = (F₃ - 2 * k * v ^ 2) * (F₃ + 2 * k * u ^ 2) := by
        field_simp [hk.ne'] at hz2; linarith
      have hsq : (k * √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2)) ^ 2 =
          (F₃ + k * (u ^ 2 - v ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      have hrt : k * √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2) = F₃ + k * (u ^ 2 - v ^ 2) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ k * √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2)), hsq,
          Real.sqrt_sq (by nlinarith [sq_nonneg u])]
      rw [show √(k ^ 2 + 2 * 0 * F₃) = k from hJ_eq]; linarith
  · have hDnn : 0 ≤ deltaPos k H F₃ u v := Real.sqrt_nonneg _
    have hDsq : deltaPos k H F₃ u v ^ 2 =
        H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 + 2 * H * J * (u ^ 2 - v ^ 2) + J ^ 2 := by
      rw [deltaPos, Real.sq_sqrt (deltaPos_rad_nonneg hF3.le hH_pos.le u v)]; dsimp [J]; rw [hJsq]
    obtain ⟨hDk_pos, hden_pos⟩ := zSqCyl_denom_pos (F₃ := F₃) hk hH_pos.le u v
    have hD_iden : ((deltaPos k H F₃ u v - k) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2) =
        16 * H ^ 2 * zSqCyl k H F₃ u v := by
      have hf1 : (deltaPos k H F₃ u v - k - H * (u ^ 2 + v ^ 2)) *
          (deltaPos k H F₃ u v + k + H * (u ^ 2 + v ^ 2)) =
          2 * H * (F₃ + (J - k) * u ^ 2 - (k + J) * v ^ 2) := by
        rw [show (deltaPos k H F₃ u v - k - H * (u ^ 2 + v ^ 2)) *
          (deltaPos k H F₃ u v + k + H * (u ^ 2 + v ^ 2)) =
          deltaPos k H F₃ u v ^ 2 - (k + H * (u ^ 2 + v ^ 2)) ^ 2 by ring, hDsq]
        linear_combination hJsq
      have hf2 : (deltaPos k H F₃ u v - k + H * (u ^ 2 + v ^ 2)) * (deltaPos k H F₃ u v + k) =
          H * (2 * (F₃ + J * (u ^ 2 - v ^ 2)) + H * (u ^ 2 + v ^ 2) ^ 2 +
            (u ^ 2 + v ^ 2) * (deltaPos k H F₃ u v + k)) := by
        rw [show (deltaPos k H F₃ u v - k + H * (u ^ 2 + v ^ 2)) * (deltaPos k H F₃ u v + k) =
          deltaPos k H F₃ u v ^ 2 - k ^ 2 + H * (u ^ 2 + v ^ 2) * (deltaPos k H F₃ u v + k) by ring,
          hDsq]
        linear_combination hJsq
      have hmul : ((deltaPos k H F₃ u v - k) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2) *
          (deltaPos k H F₃ u v + k + H * (u ^ 2 + v ^ 2)) * (deltaPos k H F₃ u v + k) =
          2 * H ^ 2 * (F₃ + (J - k) * u ^ 2 - (k + J) * v ^ 2) *
            (2 * (F₃ + J * (u ^ 2 - v ^ 2)) + H * (u ^ 2 + v ^ 2) ^ 2 +
              (u ^ 2 + v ^ 2) * (deltaPos k H F₃ u v + k)) := by
        have hsplit : (deltaPos k H F₃ u v - k) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 =
            (deltaPos k H F₃ u v - k - H * (u ^ 2 + v ^ 2)) *
              (deltaPos k H F₃ u v - k + H * (u ^ 2 + v ^ 2)) := by ring
        rw [hsplit]
        have heq1 := congrArg₂ (· * ·) hf1 hf2
        linarith
      dsimp [zSqCyl]
      change _ = 16 * H ^ 2 * ((F₃ + (J - k) * u ^ 2 - (k + J) * v ^ 2) *
        ((2 * (F₃ + J * (u ^ 2 - v ^ 2)) + H * (u ^ 2 + v ^ 2) ^ 2) /
          (deltaPos k H F₃ u v + k) + (u ^ 2 + v ^ 2)) /
        (8 * (deltaPos k H F₃ u v + k + H * (u ^ 2 + v ^ 2))))
      field_simp [hDk_pos.ne', hden_pos.ne']; linarith [hmul]
    set s := √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2)
    have hrsq : s ^ 2 = (u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2 := Real.sq_sqrt (by positivity)
    have hid : 2 * H * (8 * z ^ 2 * H + k * s - J * (u ^ 2 - v ^ 2) - F₃) =
        (H * s + k) ^ 2 - deltaPos k H F₃ u v ^ 2 := by
      rw [show (H * s + k) ^ 2 - deltaPos k H F₃ u v ^ 2 =
        H ^ 2 * s ^ 2 + 2 * H * k * s + k ^ 2 - deltaPos k H F₃ u v ^ 2 by ring, hrsq, hDsq]
      linear_combination hJsq
    constructor
    · intro hsurf
      have hge_s : u ^ 2 + v ^ 2 ≤ s := by
        dsimp [s]; nth_rw 1 [← Real.sqrt_sq (by positivity : 0 ≤ u ^ 2 + v ^ 2)]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
      have hstrip : (k + J) * v ^ 2 ≤ F₃ + (J - k) * u ^ 2 := by
        have hz_nn : 0 ≤ 8 * z ^ 2 * H := by positivity
        have hks : k * (u ^ 2 + v ^ 2) ≤ k * s := mul_le_mul_of_nonneg_left hge_s hk.le
        have hsurf' : F₃ = 8 * z ^ 2 * H + k * s - J * (u ^ 2 - v ^ 2) := hsurf
        linarith
      refine ⟨hstrip, ?_⟩
      have hzero : (H * s + k) ^ 2 - deltaPos k H F₃ u v ^ 2 = 0 := by
        rw [← hid, show 8 * z ^ 2 * H + k * s - J * (u ^ 2 - v ^ 2) - F₃ = 0 by linarith,
          mul_zero]
      have hHs : H * s + k = deltaPos k H F₃ u v := by
        have hnn : 0 ≤ H * s + k := by dsimp [s]; positivity
        rw [← Real.sqrt_sq hnn, show (H * s + k) ^ 2 = deltaPos k H F₃ u v ^ 2 by linarith,
          Real.sqrt_sq hDnn]
      have h16z : 16 * H ^ 2 * z ^ 2 =
          (deltaPos k H F₃ u v - k) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
        rw [show deltaPos k H F₃ u v - k = H * s by linarith, mul_pow, hrsq]; ring
      rw [hD_iden] at h16z
      exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH_pos.ne')) h16z
    · rintro ⟨hstrip, hz2⟩
      have hge_D : k + H * (u ^ 2 + v ^ 2) ≤ deltaPos k H F₃ u v := by
        have hdiff : deltaPos k H F₃ u v ^ 2 - (k + H * (u ^ 2 + v ^ 2)) ^ 2 =
            2 * H * (F₃ + (J - k) * u ^ 2 - (k + J) * v ^ 2) := by
          rw [hDsq]; linear_combination hJsq
        have hsq_le : (k + H * (u ^ 2 + v ^ 2)) ^ 2 ≤ deltaPos k H F₃ u v ^ 2 := by nlinarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ k + H * (u ^ 2 + v ^ 2)), ← Real.sqrt_sq hDnn]
        exact Real.sqrt_le_sqrt hsq_le
      have h16z : 16 * H ^ 2 * z ^ 2 =
          (deltaPos k H F₃ u v - k) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by rw [hD_iden, hz2]
      have hHs_sq : (H * s) ^ 2 = (deltaPos k H F₃ u v - k) ^ 2 := by
        rw [mul_pow, hrsq]; linarith
      have hHs : H * s = deltaPos k H F₃ u v - k := by
        have hnn1 : 0 ≤ H * s := by dsimp [s]; positivity
        have hnn2 : 0 ≤ deltaPos k H F₃ u v - k := by
          have hr_nn : 0 ≤ H * (u ^ 2 + v ^ 2) := by positivity
          linarith
        rw [← Real.sqrt_sq hnn1, hHs_sq, Real.sqrt_sq hnn2]
      have hzero : 2 * H * (8 * z ^ 2 * H + k * s - J * (u ^ 2 - v ^ 2) - F₃) = 0 := by
        rw [hid, show H * s + k = deltaPos k H F₃ u v by linarith, sub_self]
      linarith [(mul_eq_zero.mp hzero).resolve_left (by positivity)]

/-- For nonnegative energy `0 ≤ H` with `0 < k` and `0 < F₃`, the invariant surface
`invariantSurfaceCart k H F₃ θ₀` is homeomorphic to the cylinder `S^1 × ℝ`. -/
theorem nonempty_homeomorph_cylinder_invariantSurfaceCart {k H F₃ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : 0 ≤ H) (θ₀ : ℝ) :
    Nonempty (invariantSurfaceCart k H F₃ θ₀ ≃ₜ
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ)) := by
  set J := √(k ^ 2 + 2 * H * F₃)
  have hk_le_J : k ≤ J := by
    rw [← Real.sqrt_sq hk.le]
    exact Real.sqrt_le_sqrt (by linarith [mul_nonneg hH hF3.le])
  have hkJ_pos : 0 < k + J := by linarith
  let V : ℝ → ℝ := fun u ↦ √((F₃ + (J - k) * u ^ 2) / (k + J))
  have hV_pos : ∀ u : ℝ, 0 < V u := fun u ↦
    Real.sqrt_pos.mpr (div_pos (by nlinarith [sq_nonneg u]) hkJ_pos)
  have hV_sq : ∀ u : ℝ, V u ^ 2 = (F₃ + (J - k) * u ^ 2) / (k + J) := fun u ↦
    Real.sq_sqrt (div_nonneg (by nlinarith [sq_nonneg u]) hkJ_pos.le)
  let h : ℝ → ℝ → ℝ := fun u v ↦ √(zSqCyl k H F₃ u v)
  have hstrip_iff : ∀ u v : ℝ,
      (k + J) * v ^ 2 ≤ F₃ + (J - k) * u ^ 2 ↔ (v / V u) ^ 2 ≤ 1 := fun u v ↦ by
    rw [div_pow, hV_sq u, div_le_one (div_pos (by nlinarith [sq_nonneg u]) hkJ_pos),
      le_div_iff₀ hkJ_pos, mul_comm (v ^ 2)]
  have hzsq_nn : ∀ u v : ℝ, (k + J) * v ^ 2 ≤ F₃ + (J - k) * u ^ 2 → 0 ≤ zSqCyl k H F₃ u v :=
    fun u v hst ↦ div_nonneg (mul_nonneg (by linarith) (zSqCyl_num_pos hk hF3 hH hst).le)
      (zSqCyl_denom_pos (F₃ := F₃) hk hH u v).2.le
  have hh_sq : ∀ u v : ℝ, (k + J) * v ^ 2 ≤ F₃ + (J - k) * u ^ 2 →
      h u v ^ 2 = zSqCyl k H F₃ u v := fun u v hst ↦ Real.sq_sqrt (hzsq_nn u v hst)
  have hh_zero_iff : ∀ u v : ℝ, (k + J) * v ^ 2 ≤ F₃ + (J - k) * u ^ 2 →
      (h u v = 0 ↔ (k + J) * v ^ 2 = F₃ + (J - k) * u ^ 2) := fun u v hst ↦ by
    dsimp [h]
    rw [Real.sqrt_eq_zero (hzsq_nn u v hst)]
    dsimp [zSqCyl]
    rw [div_eq_zero_iff, or_iff_left (zSqCyl_denom_pos (F₃ := F₃) hk hH u v).2.ne', mul_eq_zero,
      or_iff_left (zSqCyl_num_pos hk hF3 hH hst).ne']
    exact ⟨fun heq ↦ by linarith, fun heq ↦ by linarith⟩
  have hs1_sum : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ω.1 0 ^ 2 + ω.1 1 ^ 2 = 1 := fun ω ↦ by
    have hsq : ‖ω.1‖ ^ 2 = 1 := by rw [show ‖ω.1‖ = 1 by simp, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq; linarith
  have hst_omega : ∀ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (u : ℝ),
      (k + J) * (V u * ω.1 0) ^ 2 ≤ F₃ + (J - k) * u ^ 2 := fun ω u ↦ by
    rw [mul_pow, hV_sq u]
    have h1 : (k + J) * ((F₃ + (J - k) * u ^ 2) / (k + J) * ω.1 0 ^ 2) =
        (F₃ + (J - k) * u ^ 2) * ω.1 0 ^ 2 := by field_simp [hkJ_pos.ne']
    rw [h1]
    nlinarith [hs1_sum ω, sq_nonneg (ω.1 1),
      show 0 ≤ F₃ + (J - k) * u ^ 2 by nlinarith [sq_nonneg u]]
  let Φ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) →
      invariantSurfaceCart k H F₃ 0 := fun ⟨ω, u⟩ ↦
    ⟨(u, V u * ω.1 0, (if 0 ≤ ω.1 1 then 1 else -1) * h u (V u * ω.1 0)), by
      rw [mem_invariantSurfaceCart_zero_nonneg_iff hk hF3 hH]
      refine ⟨hst_omega ω u, ?_⟩
      have hsgn : ((if 0 ≤ ω.1 1 then (1 : ℝ) else -1) * h u (V u * ω.1 0)) ^ 2 =
          h u (V u * ω.1 0) ^ 2 := by split_ifs <;> ring
      rw [hsgn]; exact hh_sq u _ (hst_omega ω u)⟩
  let Ψ : invariantSurfaceCart k H F₃ 0 →
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ) := fun ⟨⟨u, v, z⟩, hp⟩ ↦
    have hp' := (mem_invariantSurfaceCart_zero_nonneg_iff hk hF3 hH u v z).mp hp
    have hle1 : (v / V u) ^ 2 ≤ 1 := (hstrip_iff u v).mp hp'.1
    let ω₀ := v / V u
    let ω₁ := (if 0 ≤ z then 1 else -1) * √(1 - ω₀ ^ 2)
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω₀, ω₁]
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h1sq : ω₁ ^ 2 = 1 - ω₀ ^ 2 := by
        dsimp [ω₁]; rw [mul_pow, Real.sq_sqrt (by linarith)]; split_ifs <;> ring
      dsimp [w]; linarith
    (⟨w, hw_mem⟩, u)
  have hcont_V : Continuous V := by dsimp [V]; fun_prop
  have hcont_h : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2) := by
    have hD : Continuous (fun p : ℝ × ℝ ↦ deltaPos k H F₃ p.1 p.2) := by
      dsimp [deltaPos]; fun_prop
    have hr2 : Continuous (fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2) := by fun_prop
    have hq_num : Continuous (fun p : ℝ × ℝ ↦
        2 * (F₃ + J * (p.1 ^ 2 - p.2 ^ 2)) + H * (p.1 ^ 2 + p.2 ^ 2) ^ 2) := by fun_prop
    have hq := hq_num.div (hD.add continuous_const) fun p ↦
      (zSqCyl_denom_pos (F₃ := F₃) hk hH p.1 p.2).1.ne'
    have hnum_left : Continuous (fun p : ℝ × ℝ ↦ F₃ + (J - k) * p.1 ^ 2 - (k + J) * p.2 ^ 2) := by
      fun_prop
    have hden : Continuous (fun p : ℝ × ℝ ↦
        8 * (deltaPos k H F₃ p.1 p.2 + k + H * (p.1 ^ 2 + p.2 ^ 2))) :=
      continuous_const.mul ((hD.add continuous_const).add (continuous_const.mul hr2))
    exact ((hnum_left.mul (hq.add hr2)).div hden fun p ↦
      (zSqCyl_denom_pos (F₃ := F₃) hk hH p.1 p.2).2.ne').sqrt
  have hcont_Φ : Continuous Φ := by
    have hc_u : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦ x.2) :=
      continuous_snd
    have hc0 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        x.1.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).comp
        (continuous_subtype_val.comp continuous_fst)
    have hc1 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        x.1.1 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).comp
        (continuous_subtype_val.comp continuous_fst)
    have hV_comp : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × ℝ ↦
        V x.2 * x.1.1 0) := (hcont_V.comp hc_u).mul hc0
    refine Continuous.subtype_mk (continuous_sign_paste3 hc_u hV_comp hc1
      (hcont_h.comp (hc_u.prodMk hV_comp)) fun x h0 ↦ ?_) _
    have hsx := hs1_sum x.1; rw [h0] at hsx
    have hst_eq : (k + J) * (V x.2 * x.1.1 0) ^ 2 = F₃ + (J - k) * x.2 ^ 2 := by
      rw [mul_pow, hV_sq x.2, show x.1.1 0 ^ 2 = 1 by linarith, mul_one]
      field_simp [hkJ_pos.ne']
    exact (hh_zero_iff x.2 _ hst_eq.le).mpr hst_eq
  have hcont_Ψ : Continuous Ψ := by
    have hpu : Continuous (fun p : invariantSurfaceCart k H F₃ 0 ↦ p.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hpv : Continuous (fun p : invariantSurfaceCart k H F₃ 0 ↦ p.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hpz : Continuous (fun p : invariantSurfaceCart k H F₃ 0 ↦ p.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have hdiv_cont : Continuous (fun p : invariantSurfaceCart k H F₃ 0 ↦ p.1.2.1 / V p.1.1) :=
      hpv.div (hcont_V.comp hpu) fun p ↦ (hV_pos p.1.1).ne'
    refine (Continuous.subtype_mk (continuous_toLp_sign_paste hdiv_cont hpz
      ((continuous_const.sub (hdiv_cont.pow 2)).sqrt) fun ⟨⟨u, v, z⟩, hp⟩ hz0 ↦ ?_) _).prodMk hpu
    dsimp only at hz0; rw [hz0] at hp
    have hp' := (mem_invariantSurfaceCart_zero_nonneg_iff hk hF3 hH u v 0).mp hp
    have hh0 : h u v = 0 := by dsimp [h]; rw [← hp'.2]; norm_num
    have hst_eq := (hh_zero_iff u v hp'.1).mp hh0
    have hv_eq : (v / V u) ^ 2 = 1 := by
      rw [div_pow, hV_sq u, div_eq_one_iff_eq (div_pos (by nlinarith [sq_nonneg u]) hkJ_pos).ne']
      field_simp [hkJ_pos.ne']; linarith
    simp [hv_eq]
  have hleft : Function.LeftInverse Ψ Φ := by
    rintro ⟨ω, u⟩
    have hv_div : V u * ω.1 0 / V u = ω.1 0 := mul_div_cancel_left₀ _ (hV_pos u).ne'
    have hrt_abs : √(1 - ω.1 0 ^ 2) = |ω.1 1| := by
      rw [show 1 - ω.1 0 ^ 2 = ω.1 1 ^ 2 by linarith [hs1_sum ω], Real.sqrt_sq_eq_abs]
    have hω1 : (if 0 ≤ (if 0 ≤ ω.1 1 then (1 : ℝ) else -1) * h u (V u * ω.1 0)
        then (1 : ℝ) else -1) * √(1 - (V u * ω.1 0 / V u) ^ 2) = ω.1 1 := by
      rw [hv_div, hrt_abs]
      refine sign_mul_abs_eq fun h0 ↦ ?_
      have hneq : (k + J) * (V u * ω.1 0) ^ 2 ≠ F₃ + (J - k) * u ^ 2 := by
        rw [mul_pow, hV_sq u]
        have h1 : (k + J) * ((F₃ + (J - k) * u ^ 2) / (k + J) * ω.1 0 ^ 2) =
            (F₃ + (J - k) * u ^ 2) * ω.1 0 ^ 2 := by field_simp [hkJ_pos.ne']
        rw [h1]; intro heq
        have hpos_f : 0 < F₃ + (J - k) * u ^ 2 := by nlinarith [sq_nonneg u]
        have hsq1 : ω.1 0 ^ 2 = 1 := by nlinarith
        exact h0 (sq_eq_zero_iff.mp (by linarith [hs1_sum ω]))
      exact lt_of_le_of_ne (Real.sqrt_nonneg _)
        (Ne.symm (mt (hh_zero_iff u _ (hst_omega ω u)).mp hneq))
    ext i
    · simp only [Φ, Ψ]; fin_cases i; exacts [hv_div, hω1]
    · rfl
  have hright : Function.RightInverse Ψ Φ := by
    rintro ⟨⟨u, v, z⟩, hp⟩
    have hp' := (mem_invariantSurfaceCart_zero_nonneg_iff hk hF3 hH u v z).mp hp
    have hV_mul : V u * (v / V u) = v := mul_div_cancel₀ v (hV_pos u).ne'
    have hh_abs : h u v = |z| := by dsimp [h]; rw [← hp'.2, Real.sqrt_sq_eq_abs]
    have hz_eq : (if 0 ≤ ((if 0 ≤ z then (1 : ℝ) else -1) * √(1 - (v / V u) ^ 2))
        then (1 : ℝ) else -1) * h u v = z := by
      rw [hh_abs]; refine sign_mul_abs_eq fun hz0 ↦ ?_
      have hneq : (k + J) * v ^ 2 ≠ F₃ + (J - k) * u ^ 2 := fun heq ↦ hz0 <|
        abs_eq_zero.mp (hh_abs.symm.trans ((hh_zero_iff u v hp'.1).mpr heq))
      have hlt1 : (v / V u) ^ 2 < 1 := by
        refine lt_of_le_of_ne ((hstrip_iff u v).mp hp'.1) fun heq ↦ hneq ?_
        rw [div_pow, hV_sq u,
          div_eq_one_iff_eq (div_pos (by nlinarith [sq_nonneg u]) hkJ_pos).ne'] at heq
        rw [heq]; field_simp [hkJ_pos.ne']
      rw [Real.sqrt_pos]; linarith
    refine Subtype.ext ?_; ext
    · rfl
    · simp only [Φ, Ψ]; exact hV_mul
    · simp only [Φ, Ψ]
      change (if 0 ≤ (if 0 ≤ z then (1 : ℝ) else -1) * √(1 - (v / V u) ^ 2) then 1 else -1) *
          h u (V u * (v / V u)) = z
      rw [hV_mul]; exact hz_eq
  exact ⟨(symmRotSubsetEquiv θ₀ (mem_invariantSurfaceCart_iff_symmRot_neg k H F₃ θ₀)).trans
    (Homeomorph.symm ⟨⟨Φ, Ψ, hleft, hright⟩, hcont_Φ, hcont_Ψ⟩)⟩

end NonnegativeEnergyCylinder

end HeisenbergKepler

end Papers.arxiv_2311_15746
