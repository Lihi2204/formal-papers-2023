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

public import Papers.arxiv_2311_15746.InvariantSurfaces

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Surface Topology: Negative-Energy Sphere Classification and Rotated Coordinates

Formalization of the shared rotated-coordinate utilities and the negative-energy (`H < 0`)
topological classification of invariant surfaces of the Heisenberg Kepler problem:
- **Rotated coordinates**: `rotQuad`, `rhoSq_symmRot`, `mem_invariantSurfaceCart_iff_symmRot_neg`,
  and `symmRotSubsetEquiv` reduce an arbitrary angle `θ₀` to `θ₀ = 0` via `Heisenberg.symmRot`.
- **Topological classification (`H < 0`)**: `invariantSurfaceCartBounded k H F₃ θ₀` (for `0 < k`,
  `0 < F₃`, `-k^2 / (2 F₃) ≤ H < 0`) is compact and homeomorphic to `S^2`, including the `J = 0`
  ellipsoid `4 k^2 z^2 + k F₃ (x^2 + y^2) = F₃^2`.

## Main declarations

- **Rotated coordinate helpers**: `rotQuad`, `rotQuad_def`, `rhoSq_symmRot`,
  `mem_invariantSurfaceCart_iff_symmRot_neg`, `symmRotSubsetEquiv`.
- **Sphere (`H < 0`)**: `neg_energy_bounds`, `two_mul_abs_H_mul_surface_diff`,
  `mem_invariantSurfaceCartBounded_zero_iff`,
  `nonempty_homeomorph_sphere_invariantSurfaceCartBounded`, `isCompact_invariantSurfaceCartBounded`,
  `ellipsoid_eq_invariantSurfaceCartBounded`, `nonempty_homeomorph_sphere_ellipsoid`.

## Source correspondence

From `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- `\label{ThSurfaceGeometry}` (1a): `nonempty_homeomorph_sphere_invariantSurfaceCartBounded`,
  `isCompact_invariantSurfaceCartBounded`, `ellipsoid_eq_invariantSurfaceCartBounded`,
  `nonempty_homeomorph_sphere_ellipsoid`.

## Formalization Notes

In `heisenberg-motion.tex` (`arXiv:2311.15746`, Section 3):
- Item 1(a) of `\label{ThSurfaceGeometry}` (`H < 0`) requires intersecting with the negative-energy
  bound `ρ(x, y, z)^2 ≤ k / |H|` (`invariantSurfaceCartBounded`) to obtain a compact `S^2` sheet.
-/

@[expose] public section

namespace Papers.arxiv_2311_15746

open Set
open scoped Topology

namespace HeisenbergKepler

/-! ### 1. Shared Continuity/Sign Helpers and Rotated Coordinates -/

section HelpersAndRotation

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

private lemma sign_mul_abs_eq {a s : ℝ} (hs : a ≠ 0 → 0 < s) :
    (if 0 ≤ (if 0 ≤ a then (1 : ℝ) else -1) * s then (1 : ℝ) else -1) * |a| = a := by
  by_cases ha0 : a = 0
  · rw [ha0, abs_zero, mul_zero]
  · have hpos := hs ha0
    by_cases hnn : 0 ≤ a
    · simp only [hnn, ↓reduceIte, one_mul, hpos.le, abs_of_nonneg hnn]
    · simp only [hnn, ↓reduceIte, show ¬ (0 ≤ (-1 : ℝ) * s) by linarith,
        abs_of_neg (not_le.mp hnn)]; ring

private lemma eq_of_sq_eq_of_sign_ite {a b h : ℝ} (hsq : a ^ 2 = b ^ 2)
    (hh : a ≠ 0 → h ≠ 0)
    (hsgn : (if 0 ≤ a then (1 : ℝ) else -1) * h = (if 0 ≤ b then (1 : ℝ) else -1) * h) :
    a = b := by
  by_cases ha0 : a = 0
  · have hb2 : b ^ 2 = 0 := by rw [← hsq, ha0]; ring
    rw [ha0, sq_eq_zero_iff.mp hb2]
  · have hite := mul_right_cancel₀ (hh ha0) hsgn
    by_cases hnn : 0 ≤ a
    · have hnn' : 0 ≤ b := by
        by_contra hb; simp only [hnn, hb, ↓reduceIte] at hite; norm_num at hite
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq hnn']
    · have hlt' : b < 0 := by
        by_contra hb; simp only [hnn, not_lt.mp hb, ↓reduceIte] at hite; norm_num at hite
      linarith [show -a = -b by rw [← Real.sqrt_sq (by linarith : 0 ≤ -a),
        show (-a) ^ 2 = (-b) ^ 2 by linarith, Real.sqrt_sq (by linarith : 0 ≤ -b)]]

/-- Rotated quadratic form `cos(2 θ₀) (x^2 - y^2) + 2 sin(2 θ₀) x y` appearing in the Cartesian
invariant-surface equation. -/
noncomputable def rotQuad (θ₀ x y : ℝ) : ℝ :=
  Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y

/-- Unfolding formula for `rotQuad`. -/
lemma rotQuad_def (θ₀ x y : ℝ) :
    rotQuad θ₀ x y = Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y := rfl

private lemma rotQuad_symmRot (θ₀ u v : ℝ) :
    rotQuad θ₀ (Real.cos θ₀ * u - Real.sin θ₀ * v) (Real.sin θ₀ * u + Real.cos θ₀ * v) =
      u ^ 2 - v ^ 2 := by
  rw [rotQuad_def, Real.cos_two_mul', Real.sin_two_mul]
  have hid : (Real.cos θ₀ ^ 2 - Real.sin θ₀ ^ 2) *
      ((Real.cos θ₀ * u - Real.sin θ₀ * v) ^ 2 - (Real.sin θ₀ * u + Real.cos θ₀ * v) ^ 2) +
      2 * (2 * Real.sin θ₀ * Real.cos θ₀) * (Real.cos θ₀ * u - Real.sin θ₀ * v) *
        (Real.sin θ₀ * u + Real.cos θ₀ * v) =
      (Real.cos θ₀ ^ 2 + Real.sin θ₀ ^ 2) ^ 2 * (u ^ 2 - v ^ 2) := by ring
  rw [hid, Real.cos_sq_add_sin_sq, one_pow, one_mul]

/-- Rotation `Heisenberg.symmRot θ` preserves the squared Korányi radius `rhoSq`. -/
lemma rhoSq_symmRot (θ : ℝ) (p : ℝ × ℝ × ℝ) :
    rhoSq (Heisenberg.symmRot θ p) = rhoSq p := by
  rw [rhoSq_def, rhoSq_def, Heisenberg.symmRot_fst, Heisenberg.symmRot_snd_fst,
    Heisenberg.symmRot_snd_snd]
  have hxy : (Real.cos θ * p.1 - Real.sin θ * p.2.1) ^ 2 +
      (Real.sin θ * p.1 + Real.cos θ * p.2.1) ^ 2 = p.1 ^ 2 + p.2.1 ^ 2 := by
    linear_combination (p.1 ^ 2 + p.2.1 ^ 2) * Real.cos_sq_add_sin_sq θ
  rw [hxy]

private lemma rhoSq_ge_sq_sum (x y z : ℝ) : x ^ 2 + y ^ 2 ≤ rhoSq (x, y, z) := by
  rw [rhoSq_def]
  have hnn : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  nth_rw 1 [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (by dsimp only; linarith [sq_nonneg z])

/-- Rotating a point by `-θ₀` maps `invariantSurfaceCart k H F₃ θ₀` onto
`invariantSurfaceCart k H F₃ 0`. -/
lemma mem_invariantSurfaceCart_iff_symmRot_neg (k H F₃ θ₀ : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ invariantSurfaceCart k H F₃ θ₀ ↔
      Heisenberg.symmRot (-θ₀) p ∈ invariantSurfaceCart k H F₃ 0 := by
  have hinv := Heisenberg.symmRot_symmRot_neg θ₀ p
  conv_lhs => rw [← hinv]
  rcases Heisenberg.symmRot (-θ₀) p with ⟨u, v, z⟩
  rw [Heisenberg.symmRot_def]; dsimp only
  rw [mem_invariantSurfaceCart_iff, mem_invariantSurfaceCart_iff]
  have hsum : (Real.cos θ₀ * u - Real.sin θ₀ * v) ^ 2 +
      (Real.sin θ₀ * u + Real.cos θ₀ * v) ^ 2 = u ^ 2 + v ^ 2 := by
    linear_combination (u ^ 2 + v ^ 2) * Real.cos_sq_add_sin_sq θ₀
  have hq := rotQuad_symmRot θ₀ u v; rw [rotQuad_def] at hq
  rw [hsum, hq]
  simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]

private lemma mem_invariantSurfaceCartBounded_iff_symmRot_neg (k H F₃ θ₀ : ℝ)
    (p : ℝ × ℝ × ℝ) :
    p ∈ invariantSurfaceCartBounded k H F₃ θ₀ ↔
      Heisenberg.symmRot (-θ₀) p ∈ invariantSurfaceCartBounded k H F₃ 0 := by
  rcases p with ⟨x, y, z⟩
  rcases hq : Heisenberg.symmRot (-θ₀) (x, y, z) with ⟨u, v, w⟩
  rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCartBounded_iff,
    ← hq, mem_invariantSurfaceCart_iff_symmRot_neg, hq, ← hq, rhoSq_symmRot]

/-- Homeomorphism `S₀ ≃ₜ S₁` induced by rotating Cartesian coordinates by `-θ₀`. -/
noncomputable def symmRotSubsetEquiv {S₀ S₁ : Set (ℝ × ℝ × ℝ)} (θ₀ : ℝ)
    (hmem : ∀ p, p ∈ S₀ ↔ Heisenberg.symmRot (-θ₀) p ∈ S₁) : S₀ ≃ₜ S₁ where
  toFun p := ⟨Heisenberg.symmRot (-θ₀) p.1, (hmem p.1).mp p.2⟩
  invFun p := ⟨Heisenberg.symmRot θ₀ p.1, by rw [hmem, Heisenberg.symmRot_neg_symmRot]; exact p.2⟩
  left_inv p := Subtype.ext (Heisenberg.symmRot_symmRot_neg θ₀ p.1)
  right_inv p := Subtype.ext (Heisenberg.symmRot_neg_symmRot θ₀ p.1)
  continuous_toFun := Continuous.subtype_mk (by
    rw [show (fun p : S₀ ↦ Heisenberg.symmRot (-θ₀) p.1) = fun p ↦
      (Real.cos (-θ₀) * p.1.1 - Real.sin (-θ₀) * p.1.2.1,
        Real.sin (-θ₀) * p.1.1 + Real.cos (-θ₀) * p.1.2.1, p.1.2.2) from
      funext fun p ↦ Heisenberg.symmRot_def (-θ₀) p.1]; fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by
    rw [show (fun p : S₁ ↦ Heisenberg.symmRot θ₀ p.1) = fun p ↦
      (Real.cos θ₀ * p.1.1 - Real.sin θ₀ * p.1.2.1,
        Real.sin θ₀ * p.1.1 + Real.cos θ₀ * p.1.2.1, p.1.2.2) from
      funext fun p ↦ Heisenberg.symmRot_def θ₀ p.1]; fun_prop) _

end HelpersAndRotation

/-! ### 2. Negative-Energy Sphere Homeomorphism -/

section NegativeEnergySphere

/-- Exact algebraic completion-of-square identity for negative energy `H < 0` with
`0 ≤ k^2 + 2 H F₃`:
`2 |H| (F₃ - 8 z^2 H - k ρ^2 + J Q) = (k - |H| ρ^2)^2 - (H^2 r^4 - 2 |H| J Q + J^2)`. -/
theorem two_mul_abs_H_mul_surface_diff {k H F₃ θ₀ x y z : ℝ} (hH : H < 0)
    (hdisc : 0 ≤ k ^ 2 + 2 * H * F₃) :
    let J := √(k ^ 2 + 2 * H * F₃)
    let Q := Real.cos (2 * θ₀) * (x ^ 2 - y ^ 2) + 2 * Real.sin (2 * θ₀) * x * y
    2 * |H| * (F₃ - 8 * z ^ 2 * H - k * rhoSq (x, y, z) + J * Q) =
      (k - |H| * rhoSq (x, y, z)) ^ 2 -
        (H ^ 2 * (x ^ 2 + y ^ 2) ^ 2 - 2 * |H| * J * Q + J ^ 2) := by
  intro J Q
  have habsH : |H| = -H := abs_of_neg hH
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt hdisc
  have hrsq : rhoSq (x, y, z) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 + 16 * z ^ 2 := by
    rw [rhoSq_def]; exact Real.sq_sqrt (by positivity)
  rw [habsH]
  linear_combination (-H ^ 2) * hrsq + hJsq

private noncomputable def deltaNeg (k H F₃ u v : ℝ) : ℝ :=
  √(H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 -
    2 * |H| * √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃))

private lemma deltaNeg_rad_nonneg {k H F₃ : ℝ} (hdisc : 0 ≤ k ^ 2 + 2 * H * F₃) (u v : ℝ) :
    0 ≤ H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 -
      2 * |H| * √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃) := by
  set J := √(k ^ 2 + 2 * H * F₃)
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt hdisc
  have hJnn : 0 ≤ J := Real.sqrt_nonneg _
  have hsq : H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 2 * |H| * J * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃) =
      (|H| * (u ^ 2 + v ^ 2) - J) ^ 2 + 4 * |H| * J * v ^ 2 := by
    linear_combination -hJsq + (u ^ 2 + v ^ 2) ^ 2 * (sq_abs H).symm
  rw [hsq]; positivity

/-- Discriminant nonnegativity and semiaxis positivity bounds `0 < k - J` and `0 < k + J` for
negative energy `-k^2 / (2 F₃) ≤ H < 0` with `0 < k` and `0 < F₃`. -/
lemma neg_energy_bounds {k H F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) :
    let J := √(k ^ 2 + 2 * H * F₃)
    0 ≤ k ^ 2 + 2 * H * F₃ ∧ J ^ 2 = k ^ 2 + 2 * H * F₃ ∧ 0 < k - J ∧ 0 < k + J := by
  have hdisc : 0 ≤ k ^ 2 + 2 * H * F₃ := by
    have hmul := (div_le_iff₀ (by positivity : 0 < 2 * F₃)).mp hH_le; linarith
  have hJnn : 0 ≤ √(k ^ 2 + 2 * H * F₃) := Real.sqrt_nonneg _
  have hJsq : √(k ^ 2 + 2 * H * F₃) ^ 2 = k ^ 2 + 2 * H * F₃ := Real.sq_sqrt hdisc
  have hJ_lt_k : √(k ^ 2 + 2 * H * F₃) < k := by
    nth_rw 2 [← Real.sqrt_sq hk.le]
    exact Real.sqrt_lt_sqrt hdisc (by nlinarith)
  exact ⟨hdisc, hJsq, by linarith, by linarith⟩

private lemma neg_energy_ellipse_rad_bound {k H F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) {u v : ℝ}
    (hell : (k - √(k ^ 2 + 2 * H * F₃)) * u ^ 2 + (k + √(k ^ 2 + 2 * H * F₃)) * v ^ 2 ≤ F₃) :
    let J := √(k ^ 2 + 2 * H * F₃)
    deltaNeg k H F₃ u v ≤ k - |H| * (u ^ 2 + v ^ 2) ∧
      0 ≤ (k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 ∧
      ((k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 = 0 ↔
        (k - J) * u ^ 2 + (k + J) * v ^ 2 = F₃) := by
  set J := √(k ^ 2 + 2 * H * F₃)
  obtain ⟨hdisc, hJsq', hkJ_sub, hkJ_add⟩ := neg_energy_bounds hk hF3 hH hH_le
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := hJsq'
  have habsH : |H| = -H := abs_of_neg hH
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have hJnn : 0 ≤ J := Real.sqrt_nonneg _
  have hDnn : 0 ≤ deltaNeg k H F₃ u v := Real.sqrt_nonneg _
  have h2HF : 2 * |H| * F₃ = (k - J) * (k + J) := by rw [habsH]; linarith [hJsq, sq_sub_sq k J]
  have hk_sub_pos : 0 < k - |H| * (u ^ 2 + v ^ 2) := by
    have hr_ell : (k - J) * (u ^ 2 + v ^ 2) ≤ F₃ := by nlinarith [sq_nonneg v]
    nlinarith [show 2 * F₃ * (|H| * (u ^ 2 + v ^ 2)) ≤ F₃ * (k + J) by nlinarith]
  have hDsq : deltaNeg k H F₃ u v ^ 2 =
      H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 2 * |H| * J * (u ^ 2 - v ^ 2) + J ^ 2 := by
    rw [deltaNeg, Real.sq_sqrt (deltaNeg_rad_nonneg hdisc u v), hJsq]
  have hdiff_sq : (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 - deltaNeg k H F₃ u v ^ 2 =
      2 * |H| * (F₃ - ((k - J) * u ^ 2 + (k + J) * v ^ 2)) := by
    rw [hDsq, habsH]; linear_combination -hJsq
  have hdelta_le : deltaNeg k H F₃ u v ≤ k - |H| * (u ^ 2 + v ^ 2) := by
    have hnn : 0 ≤ (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 - deltaNeg k H F₃ u v ^ 2 := by
      rw [hdiff_sq]; nlinarith
    rw [← Real.sqrt_sq hDnn, ← Real.sqrt_sq hk_sub_pos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsum_pos : 0 < k - deltaNeg k H F₃ u v + |H| * (u ^ 2 + v ^ 2) := by
    by_cases huv : u ^ 2 + v ^ 2 = 0
    · have hu0 : u = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v])
      have hv0 : v = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg u])
      have hd0 : deltaNeg k H F₃ 0 0 = J := by
        rw [deltaNeg]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero, mul_zero, sub_self, zero_add]
        rw [← hJsq, Real.sqrt_sq hJnn]
      rw [hu0, hv0, hd0]; linarith
    · have hmul_pos : 0 < |H| * (u ^ 2 + v ^ 2) :=
        mul_pos hposH (lt_of_le_of_ne (by positivity) (Ne.symm huv))
      linarith
  have hfac : (k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 =
      (k - deltaNeg k H F₃ u v - |H| * (u ^ 2 + v ^ 2)) *
        (k - deltaNeg k H F₃ u v + |H| * (u ^ 2 + v ^ 2)) := by rw [← sq_abs H]; ring
  refine ⟨hdelta_le, by rw [hfac]; exact mul_nonneg (by linarith) hsum_pos.le, ?_⟩
  rw [hfac, mul_eq_zero, or_iff_left hsum_pos.ne']
  refine ⟨fun heq ↦ ?_, fun hell_eq ↦ ?_⟩
  · have hsq0 : (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 - deltaNeg k H F₃ u v ^ 2 = 0 := by
      rw [show deltaNeg k H F₃ u v = k - |H| * (u ^ 2 + v ^ 2) by linarith]; ring
    rw [hdiff_sq] at hsq0; linarith [(mul_eq_zero.mp hsq0).resolve_left (by positivity)]
  · have hd_eq : deltaNeg k H F₃ u v ^ 2 = (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 := by
      linarith [show (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 - deltaNeg k H F₃ u v ^ 2 = 0 by
        rw [hdiff_sq, hell_eq, sub_self, mul_zero]]
    have hrt : deltaNeg k H F₃ u v = k - |H| * (u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq hDnn, hd_eq, Real.sqrt_sq hk_sub_pos.le]
    linarith

/-- Characterization of the rotated bounded negative-energy surface
`invariantSurfaceCartBounded k H F₃ 0` as the union of two graphs `z = ± h(u, v)` over the
closed ellipse `(k - J) u^2 + (k + J) v^2 ≤ F₃`. -/
theorem mem_invariantSurfaceCartBounded_zero_iff {k H F₃ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H)
    (u v z : ℝ) :
    (u, v, z) ∈ invariantSurfaceCartBounded k H F₃ 0 ↔
      (k - √(k ^ 2 + 2 * H * F₃)) * u ^ 2 + (k + √(k ^ 2 + 2 * H * F₃)) * v ^ 2 ≤ F₃ ∧
        16 * H ^ 2 * z ^ 2 =
          (k - √(H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 -
            2 * |H| * √(k ^ 2 + 2 * H * F₃) * (u ^ 2 - v ^ 2) + (k ^ 2 + 2 * H * F₃))) ^ 2 -
          H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
  set J := √(k ^ 2 + 2 * H * F₃)
  obtain ⟨hdisc, hJsq', _, _⟩ := neg_energy_bounds hk hF3 hH hH_le
  have hJsq : J ^ 2 = k ^ 2 + 2 * H * F₃ := hJsq'
  have habsH : |H| = -H := abs_of_neg hH
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have hDnn : 0 ≤ deltaNeg k H F₃ u v := Real.sqrt_nonneg _
  change _ ↔ _ ∧ 16 * H ^ 2 * z ^ 2 =
    (k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2
  have hDsq : deltaNeg k H F₃ u v ^ 2 =
      H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 2 * |H| * J * (u ^ 2 - v ^ 2) + J ^ 2 := by
    rw [deltaNeg, Real.sq_sqrt (deltaNeg_rad_nonneg hdisc u v), hJsq]
  have hid := two_mul_abs_H_mul_surface_diff (θ₀ := 0) (x := u) (y := v) (z := z) hH hdisc
  simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero] at hid
  have hrsq : rhoSq (u, v, z) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2 := by
    rw [rhoSq_def]; exact Real.sq_sqrt (by positivity)
  constructor
  · intro hp
    rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCart_iff] at hp
    simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero] at hp
    rcases hp with ⟨hsurf, hbdd⟩
    have hzero :
        2 * |H| * (F₃ - 8 * z ^ 2 * H - k * rhoSq (u, v, z) + J * (u ^ 2 - v ^ 2)) = 0 := by
      rw [show F₃ - 8 * z ^ 2 * H - k * rhoSq (u, v, z) + J * (u ^ 2 - v ^ 2) = 0 by
        rw [rhoSq_def]; linarith, mul_zero]
    have hsq_eq : (k - |H| * rhoSq (u, v, z)) ^ 2 = deltaNeg k H F₃ u v ^ 2 := by
      linarith [hid, hDsq]
    have hk_rho : 0 ≤ k - |H| * rhoSq (u, v, z) := by
      have hmul := (le_div_iff₀ hposH).mp hbdd; linarith
    have hlin : k - |H| * rhoSq (u, v, z) = deltaNeg k H F₃ u v := by
      rw [← Real.sqrt_sq hk_rho, hsq_eq, Real.sqrt_sq hDnn]
    have hdelta_le : deltaNeg k H F₃ u v ≤ k - |H| * (u ^ 2 + v ^ 2) := by
      have hle := mul_le_mul_of_nonneg_left (rhoSq_ge_sq_sum u v z) hposH.le; linarith
    have hsq_r : deltaNeg k H F₃ u v ^ 2 ≤ (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 :=
      sq_le_sq' (by linarith) hdelta_le
    have hdiff_sq : (k - |H| * (u ^ 2 + v ^ 2)) ^ 2 - deltaNeg k H F₃ u v ^ 2 =
        2 * |H| * (F₃ - ((k - J) * u ^ 2 + (k + J) * v ^ 2)) := by
      rw [hDsq, habsH]; linear_combination -hJsq
    refine ⟨by nlinarith, ?_⟩
    have hHs : |H| * rhoSq (u, v, z) = k - deltaNeg k H F₃ u v := by linarith
    rw [← hHs, ← sq_abs H, mul_pow, hrsq]; ring
  · rintro ⟨hell, hz_eq⟩
    obtain ⟨hdelta_le, _, _⟩ := neg_energy_ellipse_rad_bound hk hF3 hH hH_le hell
    have hk_delta_nn : 0 ≤ k - deltaNeg k H F₃ u v := by
      have hpos_r : 0 ≤ |H| * (u ^ 2 + v ^ 2) := by positivity
      linarith
    have hHs_sq : (|H| * rhoSq (u, v, z)) ^ 2 = (k - deltaNeg k H F₃ u v) ^ 2 := by
      rw [mul_pow, sq_abs, hrsq]; linarith
    have hHs_eq : |H| * rhoSq (u, v, z) = k - deltaNeg k H F₃ u v := by
      have hnn : 0 ≤ |H| * rhoSq (u, v, z) := by rw [rhoSq_def]; positivity
      rw [← Real.sqrt_sq hnn, hHs_sq, Real.sqrt_sq hk_delta_nn]
    have hbdd : rhoSq (u, v, z) ≤ k / |H| := (le_div_iff₀ hposH).mpr (by linarith)
    have hzero :
        2 * |H| * (F₃ - 8 * z ^ 2 * H - k * rhoSq (u, v, z) + J * (u ^ 2 - v ^ 2)) = 0 := by
      rw [hid, show H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 - 2 * |H| * J * (u ^ 2 - v ^ 2) + J ^ 2 =
        deltaNeg k H F₃ u v ^ 2 from hDsq.symm,
        show k - |H| * rhoSq (u, v, z) = deltaNeg k H F₃ u v by linarith, sub_self]
    have hsurf_eq := (mul_eq_zero.mp hzero).resolve_left (by positivity)
    rw [mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCart_iff]
    simp only [mul_zero, Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    exact ⟨by rw [show √((u ^ 2 + v ^ 2) ^ 2 + 16 * z ^ 2) = rhoSq (u, v, z) from rfl]; linarith,
      hbdd⟩

/-- For negative energy `H < 0` with `0 < k`, `0 < F₃`, and `-k^2 / (2 F₃) ≤ H`, the bounded
invariant surface `invariantSurfaceCartBounded k H F₃ θ₀` is homeomorphic to the unit 2-sphere
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
theorem nonempty_homeomorph_sphere_invariantSurfaceCartBounded {k H F₃ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) (θ₀ : ℝ) :
    Nonempty (invariantSurfaceCartBounded k H F₃ θ₀ ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨_, _, hkJ_sub, hkJ_add⟩ := neg_energy_bounds hk hF3 hH hH_le
  set J := √(k ^ 2 + 2 * H * F₃)
  set a := √(F₃ / (k - J)); set b := √(F₃ / (k + J))
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hF3 hkJ_sub)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hF3 hkJ_add)
  have hasq : a ^ 2 = F₃ / (k - J) := Real.sq_sqrt (div_nonneg hF3.le hkJ_sub.le)
  have hbsq : b ^ 2 = F₃ / (k + J) := Real.sq_sqrt (div_nonneg hF3.le hkJ_add.le)
  let h : ℝ → ℝ → ℝ := fun u v ↦
    √((k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2) / (4 * |H|)
  have hposH : 0 < |H| := abs_pos.mpr hH.ne
  have hsphere_sum : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ω.1 0 ^ 2 + ω.1 1 ^ 2 + ω.1 2 ^ 2 = 1 := fun ω ↦ by
    have hsq : ‖ω.1‖ ^ 2 = 1 := by rw [show ‖ω.1‖ = 1 by simp, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at hsq; linarith
  have hell_omega : ∀ ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (k - J) * (a * ω.1 0) ^ 2 + (k + J) * (b * ω.1 1) ^ 2 = F₃ * (1 - ω.1 2 ^ 2) := fun ω ↦ by
    have hs := hsphere_sum ω
    rw [mul_pow, mul_pow, hasq, hbsq, show 1 - ω.1 2 ^ 2 = ω.1 0 ^ 2 + ω.1 1 ^ 2 by linarith]
    field_simp [hkJ_sub.ne', hkJ_add.ne']
  have hh_sq : ∀ u v : ℝ, (k - J) * u ^ 2 + (k + J) * v ^ 2 ≤ F₃ →
      16 * H ^ 2 * h u v ^ 2 = (k - deltaNeg k H F₃ u v) ^ 2 - H ^ 2 * (u ^ 2 + v ^ 2) ^ 2 :=
    fun u v hell ↦ by
      obtain ⟨_, hnn, _⟩ := neg_energy_ellipse_rad_bound hk hF3 hH hH_le hell
      dsimp [h]; rw [div_pow, Real.sq_sqrt hnn, mul_pow, sq_abs]; field_simp [hH.ne]; ring
  have hh_zero_iff : ∀ u v : ℝ, (k - J) * u ^ 2 + (k + J) * v ^ 2 ≤ F₃ →
      (h u v = 0 ↔ (k - J) * u ^ 2 + (k + J) * v ^ 2 = F₃) := fun u v hell ↦ by
    obtain ⟨_, hnn, hiff⟩ := neg_energy_ellipse_rad_bound hk hF3 hH hH_le hell
    rw [← hiff]; dsimp [h]
    rw [div_eq_zero_iff, or_iff_left (by positivity), Real.sqrt_eq_zero hnn]
  let Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      invariantSurfaceCartBounded k H F₃ 0 := fun ω ↦
    ⟨(a * ω.1 0, b * ω.1 1, (if 0 ≤ ω.1 2 then 1 else -1) * h (a * ω.1 0) (b * ω.1 1)), by
      have hell : (k - J) * (a * ω.1 0) ^ 2 + (k + J) * (b * ω.1 1) ^ 2 ≤ F₃ := by
        rw [hell_omega ω]; nlinarith [sq_nonneg (ω.1 2)]
      rw [mem_invariantSurfaceCartBounded_zero_iff hk hF3 hH hH_le]
      refine ⟨hell, ?_⟩
      have hsgn : ((if 0 ≤ ω.1 2 then (1 : ℝ) else -1) * h (a * ω.1 0) (b * ω.1 1)) ^ 2 =
          h (a * ω.1 0) (b * ω.1 1) ^ 2 := by split_ifs <;> ring
      rw [hsgn]; exact hh_sq (a * ω.1 0) (b * ω.1 1) hell⟩
  have hc : ∀ i : Fin 3, Continuous
      (fun ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ ω.1 i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp continuous_subtype_val
  have hcont : Continuous Φ := by
    refine Continuous.subtype_mk (continuous_sign_paste3 (continuous_const.mul (hc 0))
      (continuous_const.mul (hc 1)) (hc 2) (by dsimp [h, deltaNeg]; fun_prop) fun ω h0 ↦ ?_) _
    have hell : (k - J) * (a * ω.1 0) ^ 2 + (k + J) * (b * ω.1 1) ^ 2 = F₃ := by
      rw [hell_omega ω, h0]; ring
    exact (hh_zero_iff (a * ω.1 0) (b * ω.1 1) hell.le).mpr hell
  have hinj : Function.Injective Φ := by
    intro ω ω' hΦ
    have hp := congrArg Subtype.val hΦ
    have h0 : ω.1 0 = ω'.1 0 := mul_left_cancel₀ ha_pos.ne' (congrArg Prod.fst hp)
    have h1 : ω.1 1 = ω'.1 1 := mul_left_cancel₀ hb_pos.ne'
      (congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.1) hp)
    have h2z := congrArg (fun q : ℝ × ℝ × ℝ ↦ q.2.2) hp
    dsimp [Φ] at h2z; rw [h0, h1] at h2z
    have hs1 := hsphere_sum ω; rw [h0, h1] at hs1
    have h2 : ω.1 2 = ω'.1 2 := by
      refine eq_of_sq_eq_of_sign_ite (by linarith [hs1, hsphere_sum ω']) (fun hne ↦ ?_) h2z
      have hell : (k - J) * (a * ω'.1 0) ^ 2 + (k + J) * (b * ω'.1 1) ^ 2 ≤ F₃ := by
        rw [← h0, ← h1, hell_omega ω]; nlinarith [sq_nonneg (ω.1 2)]
      refine mt (hh_zero_iff (a * ω'.1 0) (b * ω'.1 1) hell).mp ?_
      rw [← h0, ← h1, hell_omega ω]
      intro heq; exact hne (sq_eq_zero_iff.mp (by nlinarith))
    ext i; fin_cases i <;> assumption
  have hsurj : Function.Surjective Φ := by
    rintro ⟨⟨u, v, z⟩, hp⟩
    rw [mem_invariantSurfaceCartBounded_zero_iff hk hF3 hH hH_le] at hp
    rcases hp with ⟨hell, hz_eq⟩
    have hid : 1 - (u / a) ^ 2 - (v / b) ^ 2 =
        (F₃ - ((k - J) * u ^ 2 + (k + J) * v ^ 2)) / F₃ := by
      rw [div_pow, div_pow, hasq, hbsq]
      field_simp [hF3.ne', hkJ_sub.ne', hkJ_add.ne']; ring
    have huv : 0 ≤ 1 - (u / a) ^ 2 - (v / b) ^ 2 := by
      rw [hid]; exact div_nonneg (by linarith) hF3.le
    let ω₀ := u / a
    let ω₁ := v / b
    let ω₂ := (if 0 ≤ z then 1 else -1) * √(1 - ω₀ ^ 2 - ω₁ ^ 2)
    let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![ω₀, ω₁, ω₂]
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h2sq : ω₂ ^ 2 = 1 - ω₀ ^ 2 - ω₁ ^ 2 := by
        dsimp [ω₂]; rw [mul_pow, Real.sq_sqrt huv]; split_ifs <;> ring
      dsimp [w]; linarith
    refine ⟨⟨w, hw_mem⟩, Subtype.ext ?_⟩
    have hau : a * ω₀ = u := mul_div_cancel₀ u ha_pos.ne'
    have hbv : b * ω₁ = v := mul_div_cancel₀ v hb_pos.ne'
    have hzsq_eq : z ^ 2 = h u v ^ 2 := by
      have h16ne : 16 * H ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hH.ne)
      exact mul_left_cancel₀ h16ne (hz_eq.trans (hh_sq u v hell).symm)
    have hh_abs : h u v = |z| := by
      have hh_nn : 0 ≤ h u v := div_nonneg (Real.sqrt_nonneg _) (by positivity)
      rw [← Real.sqrt_sq hh_nn, ← hzsq_eq, Real.sqrt_sq_eq_abs]
    have hzn : (if 0 ≤ ω₂ then (1 : ℝ) else -1) * h u v = z := by
      rw [hh_abs]
      refine sign_mul_abs_eq fun hz0 ↦ ?_
      rw [Real.sqrt_pos, hid]
      refine div_pos (lt_of_le_of_ne (by linarith) fun heq ↦ ?_) hF3
      have hh0 := (hh_zero_iff u v hell).mpr (by linarith)
      rw [hh0] at hh_abs
      exact hz0 (abs_eq_zero.mp hh_abs.symm)
    ext
    · simp [Φ, w, hau]
    · simp [Φ, w, hbv]
    · change (if 0 ≤ w 2 then (1 : ℝ) else -1) * h (a * w 0) (b * w 1) = z
      have hw0 : w 0 = ω₀ := rfl
      have hw1 : w 1 = ω₁ := rfl
      have hw2 : w 2 = ω₂ := rfl
      rw [hw0, hw1, hw2, hau, hbv]
      exact hzn
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have heq : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ
      invariantSurfaceCartBounded k H F₃ 0 :=
    hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ ⟨hinj, hsurj⟩)
  exact ⟨(symmRotSubsetEquiv θ₀ (mem_invariantSurfaceCartBounded_iff_symmRot_neg k H F₃ θ₀)).trans
    heq.symm⟩

/-- For negative energy `H < 0` with `0 < k`, `0 < F₃`, and `-k^2 / (2 F₃) ≤ H`, the bounded
invariant surface `invariantSurfaceCartBounded k H F₃ θ₀` is compact. -/
theorem isCompact_invariantSurfaceCartBounded {k H F₃ : ℝ}
    (hk : 0 < k) (hF3 : 0 < F₃) (hH : H < 0) (hH_le : -k ^ 2 / (2 * F₃) ≤ H) (θ₀ : ℝ) :
    IsCompact (invariantSurfaceCartBounded k H F₃ θ₀) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_invariantSurfaceCartBounded hk hF3 hH hH_le θ₀
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hrange : Set.range (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ (e.symm x).1) =
      invariantSurfaceCartBounded k H F₃ θ₀ := by
    ext q; exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (e.symm x).2, fun hq ↦ ⟨e ⟨q, hq⟩, by simp⟩⟩
  exact hrange ▸ isCompact_range (continuous_subtype_val.comp e.symm.continuous)

/-- At the minimum energy `H = -k^2 / (2 F₃)` (`J = 0`), the bounded invariant surface
`invariantSurfaceCartBounded` coincides with the ellipsoid of revolution
`4 k^2 z^2 + k F₃ (x^2 + y^2) = F₃^2`. -/
theorem ellipsoid_eq_invariantSurfaceCartBounded {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃)
    (θ₀ : ℝ) :
    {p : ℝ × ℝ × ℝ | 4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) = F₃ ^ 2} =
      invariantSurfaceCartBounded k (-k ^ 2 / (2 * F₃)) F₃ θ₀ := by
  ext ⟨x, y, z⟩
  have hH_neg : -k ^ 2 / (2 * F₃) < 0 := by
    have : 0 < k ^ 2 / (2 * F₃) := by positivity
    linarith [show -k ^ 2 / (2 * F₃) = -(k ^ 2 / (2 * F₃)) by ring]
  have hdisc0 : k ^ 2 + 2 * (-k ^ 2 / (2 * F₃)) * F₃ = 0 := by field_simp [hF3.ne']; ring
  have habsH : |-k ^ 2 / (2 * F₃)| = k ^ 2 / (2 * F₃) := by rw [abs_of_neg hH_neg]; ring
  rw [Set.mem_ofPred_eq, mem_invariantSurfaceCartBounded_iff, mem_invariantSurfaceCart_iff,
    rhoSq_def, hdisc0, Real.sqrt_zero, habsH]
  dsimp only
  simp only [zero_mul, sub_zero]
  set r₂ := x ^ 2 + y ^ 2; set s := √(r₂ ^ 2 + 16 * z ^ 2)
  have hrsq : s ^ 2 = r₂ ^ 2 + 16 * z ^ 2 := Real.sq_sqrt (by positivity)
  refine ⟨fun hell ↦ ?_, fun ⟨hsurf, hbdd⟩ ↦ ?_⟩
  · have hr₂_le : k * r₂ ≤ F₃ :=
      le_of_mul_le_mul_left (by nlinarith [sq_nonneg (2 * k * z)] : F₃ * (k * r₂) ≤ F₃ * F₃) hF3
    have hsub_nn : 0 ≤ 2 * F₃ / k - r₂ := by rw [sub_nonneg, le_div_iff₀ hk]; linarith
    have hs_eq : s = 2 * F₃ / k - r₂ := by
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hssq : s ^ 2 = (2 * F₃ / k - r₂) ^ 2 := by
        rw [hrsq]; field_simp [hk.ne']
        linarith [show 16 * k ^ 2 * z ^ 2 = 4 * F₃ ^ 2 - 4 * k * F₃ * r₂ by linarith]
      rw [← Real.sqrt_sq hs_nn, hssq, Real.sqrt_sq hsub_nn]
    exact ⟨by rw [hs_eq]; field_simp [hF3.ne', hk.ne']; linarith,
      by rw [hs_eq]; field_simp [hF3.ne', hk.ne']; nlinarith⟩
  · have h4z : 4 * |z| ≤ s := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * |z|),
        show (4 * |z|) ^ 2 = 16 * z ^ 2 by rw [mul_pow, sq_abs]; norm_num]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r₂])
    have hs_le : s ≤ 2 * F₃ / k := hbdd.trans_eq (by field_simp [hk.ne', hF3.ne'])
    have h2kz : 2 * k * |z| ≤ F₃ := by linarith [(le_div_iff₀ hk).mp (h4z.trans hs_le)]
    have hnn : 0 ≤ F₃ ^ 2 - 4 * k ^ 2 * z ^ 2 := by
      have hsq : (2 * k * |z|) ^ 2 = 4 * k ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]; ring
      nlinarith [sq_le_sq' (by linarith [show 0 ≤ 2 * k * |z| by positivity] :
        -(F₃) ≤ 2 * k * |z|) h2kz]
    have hlin : F₃ ^ 2 + 4 * k ^ 2 * z ^ 2 = k * F₃ * s := by
      have hmul : F₃ * F₃ = 8 * z ^ 2 * (-k ^ 2 / (2 * F₃)) * F₃ + k * F₃ * s := by
        linear_combination F₃ * hsurf
      linarith [show 8 * z ^ 2 * (-k ^ 2 / (2 * F₃)) * F₃ = -(4 * k ^ 2 * z ^ 2) by
        field_simp [hF3.ne']; ring]
    have hsq : (F₃ ^ 2 - 4 * k ^ 2 * z ^ 2) ^ 2 = (k * F₃ * r₂) ^ 2 := by
      linear_combination (F₃ ^ 2 + 4 * k ^ 2 * z ^ 2 + k * F₃ * s) * hlin +
        k ^ 2 * F₃ ^ 2 * hrsq
    linarith [show F₃ ^ 2 - 4 * k ^ 2 * z ^ 2 = k * F₃ * r₂ by
      rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_sq (by positivity)]]

/-- Minimum-energy case: for `0 < k` and `0 < F₃`, the ellipsoid
`4 k^2 z^2 + k F₃ (x^2 + y^2) = F₃^2` is homeomorphic to `S^2`. -/
theorem nonempty_homeomorph_sphere_ellipsoid {k F₃ : ℝ} (hk : 0 < k) (hF3 : 0 < F₃) :
    Nonempty ({p : ℝ × ℝ × ℝ |
      4 * k ^ 2 * p.2.2 ^ 2 + k * F₃ * (p.1 ^ 2 + p.2.1 ^ 2) = F₃ ^ 2} ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [ellipsoid_eq_invariantSurfaceCartBounded hk hF3 0]
  exact nonempty_homeomorph_sphere_invariantSurfaceCartBounded hk hF3
    (by have : 0 < k ^ 2 / (2 * F₃) := by positivity
        linarith [show -k ^ 2 / (2 * F₃) = -(k ^ 2 / (2 * F₃)) by ring])
    le_rfl 0

end NegativeEnergySphere

end HeisenbergKepler

end Papers.arxiv_2311_15746
