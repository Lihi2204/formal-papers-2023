module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v2),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.BiSphericalCap
public import Papers.arxiv_2303_14719.DenseForest

import Papers.arxiv_2303_14719.TorusLinearFlow

/-!
# Quantitative Visibility Obstruction for Unions of Grids

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the bi-spherical cap
covering lemma, the Erratum 3 counterexample to the literal
monotonic-increasing hypothesis, and the sharp repaired quantitative visibility obstruction from
Section 4 of Victor Shirandami, *Dense Forests Constructed
from Grids* (`arXiv:2303.14719v2`, `main.tex`, lines 450–512).

## Main declarations

- **Matrix product helpers**: `rotMulGL`, `rotMulGL_def`, `rotMulGL_val`, `rotMulGL_inv_val`,
  `toLp_rotMulGL_mulVec_ne_zero`.
- **Covering lemma**: `exists_biSphericalCap_cover_le`.
- **Erratum 3 counterexample & repaired quantitative obstruction**:
  `complicatedProp_literal_monotone_counterexample`, `complicated_proposition_uniform`,
  `complicated_proposition`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.14719v2`, lines 450–512):
- Lemma `\label{spherical caps lemma}` (lines 456–461): `exists_biSphericalCap_cover_le`.
- Proposition `\label{complicated proposition}` (lines 467–511): refuted literally under
  monotonic increasing `f` with `f(2ε)/f(ε) ≪ 1` by
  `complicatedProp_literal_monotone_counterexample`; sharply repaired for antitone
  `f : ℝ_{>0} → ℝ_{>0}` with reverse doubling `f(ε/2) ≤ C_f f(ε)` in
  `complicated_proposition_uniform` and `complicated_proposition`.

## Formalization Notes

- **Erratum 3 (`\label{complicated proposition}`, lines 468, 482, 553)**: The literal statement
  assumes `f : ℝ_{>0} → ℝ_{>0}` is monotonic *increasing* with `f(2ε) / f(ε) ≪ 1` as `ε → 0⁺`,
  whereas every visibility bound (in particular `f(ε) = ε^{-d-λ}` on line 577) is monotonic
  *decreasing* and satisfies reverse doubling `f(ε/2) ≤ C_f f(ε)`.
  For `f(ε) = ε^{10}` (`d = 2`, `k = 1`, `M = 1`, `R = 1`, `g = 0`), `f(2ε) / f(ε) = 2^{10}`, the
  grid `ℤ³` is not a dense forest, yet `2^l f(2^{-l})^{1 - 1/2} = 2^{-4l} → 0`, so no nonzero
  `q ∈ ℤ³` satisfies the claimed bound for large `l`
  (`complicatedProp_literal_monotone_counterexample`). Replacing the assumptions by
  `AntitoneOn f (Set.Ioi 0)` and reverse doubling `f (ε / 2) ≤ C_f * f ε` yields the sharp
  repaired obstruction (`complicated_proposition_uniform`, `complicated_proposition`) without any
  extra `f → +∞` assumption.
-/

@[expose] public section

open scoped ENNReal Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2303_14719

/-! ### Matrix Group Product Helper -/

section RotMulGL

variable {n : ℕ}

/-- Product `R * M` in `GL_n(ℝ)` of a rotation `R ∈ SO(n)` and invertible `M ∈ GL_n(ℝ)`. -/
noncomputable def rotMulGL (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (R.1 * M.1) (by
    rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, one_mul]
    exact M.det_ne_zero)

/-- Definitional unfolding of `rotMulGL`. -/
theorem rotMulGL_def (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    rotMulGL R M = Matrix.GeneralLinearGroup.mkOfDetNeZero (R.1 * M.1) (by
      rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2, one_mul]
      exact M.det_ne_zero) := rfl

@[simp, grind =]
theorem rotMulGL_val (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    (rotMulGL R M : Matrix (Fin n) (Fin n) ℝ) = R.1 * M.1 := rfl

/-- Matrix entry formula for the inverse of `rotMulGL R M` as `M⁻¹ * R⁻¹`. -/
@[grind =]
theorem rotMulGL_inv_val (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    ((rotMulGL R M)⁻¹.1 : Matrix (Fin n) (Fin n) ℝ) = M⁻¹.1 * R⁻¹.1 := by
  have hR : R.1 * R⁻¹.1 = 1 := by
    change ((R * R⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1
    simp
  have hM : M.1 * M⁻¹.1 = 1 := by
    change ((M * M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = 1; simp
  have hprod : (rotMulGL R M).1 * (M⁻¹.1 * R⁻¹.1) = 1 := by
    rw [rotMulGL_val, Matrix.mul_assoc, ← Matrix.mul_assoc M.1, hM, Matrix.one_mul, hR]
  have hL : (rotMulGL R M)⁻¹.1 * (rotMulGL R M).1 = 1 := by
    change (((rotMulGL R M)⁻¹ * rotMulGL R M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1; simp
  calc (rotMulGL R M)⁻¹.1
      = ((rotMulGL R M)⁻¹.1 * (rotMulGL R M).1) * (M⁻¹.1 * R⁻¹.1) := by
          rw [Matrix.mul_assoc, hprod, Matrix.mul_one]
    _ = M⁻¹.1 * R⁻¹.1 := by rw [hL, Matrix.one_mul]

/-- If `q : Fin n → ℤ` is nonzero, then `(R * M) *ᵥ q ≠ 0` in `EuclideanSpace ℝ (Fin n)`. -/
theorem toLp_rotMulGL_mulVec_ne_zero (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) {q : Fin n → ℤ} (hq : q ≠ 0) :
    WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))) ≠ 0 := by
  intro h0
  have hof : (rotMulGL R M).1 *ᵥ (fun j ↦ (q j : ℝ)) = 0 := congrArg WithLp.ofLp h0
  have h1 : (rotMulGL R M)⁻¹.1 *ᵥ ((rotMulGL R M).1 *ᵥ (fun j ↦ (q j : ℝ))) = 0 := by
    rw [hof, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, show (rotMulGL R M)⁻¹.1 * (rotMulGL R M).1 = 1 from by
    change (((rotMulGL R M)⁻¹ * rotMulGL R M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1; simp, Matrix.one_mulVec] at h1
  exact hq (funext fun j ↦ Int.cast_eq_zero.mp (congrFun h1 j))

private lemma toEuclideanCLE_rotMulGL_apply (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero x =
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R
        (M.1.toEuclideanCLE M.det_ne_zero x) := by
  rw [Matrix.toEuclideanCLE_apply, Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply,
    Matrix.toEuclideanCLE_apply, rotMulGL_val]
  ext j; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toLp_rotMulGL_inv_mulVec_eq (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec x.ofLp) =
      (M.1.toEuclideanCLE M.det_ne_zero).symm
        ((Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R).symm x) := by
  apply ((rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero).injective
  rw [toEuclideanCLE_rotMulGL_apply _ _ ((M.1.toEuclideanCLE M.det_ne_zero).symm _),
    ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
    Matrix.toEuclideanCLE_apply]
  ext j; change ((rotMulGL R M).1 *ᵥ ((rotMulGL R M)⁻¹.1 *ᵥ x.ofLp)) j = x.ofLp j
  rw [Matrix.mulVec_mulVec, show (rotMulGL R M).1 * (rotMulGL R M)⁻¹.1 = 1 from by
    change ((rotMulGL R M * (rotMulGL R M)⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1; simp, Matrix.one_mulVec]

end RotMulGL

/-! ### Optimal Bi-Spherical Cap Coverings -/

/-- For `1 ≤ d`, there exists a constant `C > 0` depending only on `d` such that for every
`η ∈ (0, 1)`, the unit sphere `S^d` is covered by a finite set `D` of bi-spherical caps of radius
`η` with `D.card ≤ C * η ^ (-d)`. -/
theorem exists_biSphericalCap_cover_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ η ∈ Set.Ioo (0 : ℝ) 1,
      ∃ D : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
        (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
          ⋃ v ∈ D, Metric.biSphericalCap v η ∧
        (D.card : ℝ) ≤ C * η ^ (-(d : ℝ)) := by
  refine ⟨((d : ℝ) + 1) * (3 * Real.sqrt ((d : ℝ) + 1)) ^ d, by positivity, fun η hη ↦ ?_⟩
  obtain ⟨D, hcov, hcard⟩ := Metric.exists_finset_biSphericalCap_cover (d := d) hη.1 hη.2.le
  refine ⟨D, hcov, hcard.trans_eq ?_⟩
  rw [div_pow, Real.rpow_neg hη.1.le, Real.rpow_natCast, div_eq_mul_inv, mul_assoc]

/-! ### Erratum 3 Counterexample to the Literal Monotonic-Increasing Obstruction -/

/-- Compiling counterexample to the literal monotonic-increasing hypothesis in the quantitative
visibility obstruction: for `d = 2`, any `k ≥ 1` (in particular `k = 5 > d^2 = 4`), `f(ε) = ε ^ 10`,
`M i = 1`, `R i = 1`, `g i = 0`, `f` is strictly increasing on `(0, ∞)` with
`f (2 * ε) / f ε = 2 ^ 10`, the grid union `⋃ i, ℤ³ = ℤ³` is not a dense forest (hence admits no
`O(f)` visibility function), yet for every `C > 0` the set of `l : ℕ` admitting nonzero
`q : Fin k → (Fin 3 → ℤ)` with `‖q i‖_∞ ≤ C * 2^l * f(2^{-l})^{1 - 1/2}` is finite. -/
theorem complicatedProp_literal_monotone_counterexample {k : ℕ} (hk : 1 ≤ k) :
    let f : ℝ → ℝ := fun ε ↦ ε ^ (10 : ℕ)
    let M : Fin k → Matrix.GeneralLinearGroup (Fin 3) ℝ := fun _ ↦ 1
    let g : Fin k → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
    StrictMonoOn f (Set.Ioi 0) ∧
    (∀ ε > 0, f (2 * ε) / f ε = 2 ^ (10 : ℕ)) ∧
    ¬ IsDenseForest (gridUnion M g) ∧
    (¬ ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion M g) V ∧ V =O[𝓝[>] (0 : ℝ)] f) ∧
    ∀ C : ℝ, 0 < C →
      ¬ {l : ℕ | ∃ q : Fin k → (Fin 3 → ℤ), (∀ i, q i ≠ 0) ∧
          ∀ i, ‖fun j : Fin 3 ↦ (q i j : ℝ)‖ ≤
            C * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (2 : ℝ))}.Infinite := by
  intro f M g
  let i₀ : Fin k := ⟨0, hk⟩
  have hnotDF : ¬ IsDenseForest (gridUnion M g) := by
    rw [show gridUnion M g = matrixGrid (1 : Matrix.GeneralLinearGroup (Fin 3) ℝ).1 0 by
      ext x; simp only [mem_gridUnion_iff, M, g]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨i₀, h⟩⟩]
    exact not_isDenseForest_matrixGrid (n := 3) (by omega) 1 0
  refine ⟨fun x hx y _ hxy ↦ pow_lt_pow_left₀ hxy (le_of_lt hx) (by norm_num),
    fun ε hε ↦ by dsimp only [f]; rw [mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 10 hε.ne')],
    hnotDF, fun ⟨V, hV, _⟩ ↦ hnotDF ⟨V, hV⟩, fun C hC hinf ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt C
  obtain ⟨l, ⟨q, hq0, hqle⟩, hlgt⟩ := hinf.exists_gt N
  have hqge1 : (1 : ℝ) ≤ ‖fun j : Fin 3 ↦ (q i₀ j : ℝ)‖ := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, q i₀ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hq0 i₀ (funext hall)
    exact (show (1 : ℝ) ≤ |(q i₀ j : ℝ)| by exact_mod_cast Int.one_le_abs hj).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun r : Fin 3 ↦ (q i₀ r : ℝ)) j)
  have hrhs : C * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (2 : ℝ)) =
      C / (2 : ℝ) ^ (4 * l) := by
    dsimp only [f]
    have hpow1 : ((2 : ℝ) ^ (-(l : ℤ))) ^ (10 : ℕ) = (2 : ℝ) ^ (-(10 * (l : ℝ))) := by
      rw [← Real.rpow_intCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    rw [hpow1, ← Real.rpow_mul zero_le_two, show -(10 * (l : ℝ)) * (1 - 1 / (2 : ℝ)) =
        -(5 * (l : ℝ)) by ring, ← Real.rpow_natCast (2 : ℝ) l, mul_assoc,
      ← Real.rpow_add zero_lt_two, show (l : ℝ) + -(5 * (l : ℝ)) = -((4 * l : ℕ) : ℝ) by
        push_cast; ring, Real.rpow_neg zero_le_two, Real.rpow_natCast, div_eq_mul_inv]
  have hqle0 := hqle i₀
  rw [hrhs] at hqle0
  have h2pow : C < (2 : ℝ) ^ (4 * l) := by
    have h1 : (N : ℝ) < (4 * l : ℕ) := by exact_mod_cast (by omega : N < 4 * l)
    have h2 : ((4 * l : ℕ) : ℝ) < (2 : ℝ) ^ (4 * l) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  linarith [(div_lt_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ (4 * l))).mpr h2pow]

/-! ### Repaired Quantitative Visibility Obstruction -/

section ComplicatedProposition

private lemma norm_inv_mulVec_bounds {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    (0 < ‖(M.1.toEuclideanCLE M.det_ne_zero :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ →
      ‖(M.1.toEuclideanCLE M.det_ne_zero :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖⁻¹ ≤
        ‖WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)).ofLp)‖) ∧
    ‖WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)).ofLp)‖ ≤
      ‖((M.1.toEuclideanCLE M.det_ne_zero).symm :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ := by
  let L := M.1.toEuclideanCLE M.det_ne_zero
  let eR := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R
  let w := WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec (b : EuclideanSpace ℝ (Fin n)).ofLp)
  have hw_eq : w = L.symm (eR.symm b.1) := toLp_rotMulGL_inv_mulVec_eq R M b.1
  have heR_norm : ‖eR.symm b.1‖ = 1 := by rw [eR.symm.norm_map, norm_eq_of_mem_sphere b]
  refine ⟨fun hLpos ↦ (inv_le_iff_one_le_mul₀' hLpos).mpr ?_, ?_⟩
  · calc (1 : ℝ) = ‖L w‖ := by rw [hw_eq, ContinuousLinearEquiv.apply_symm_apply, heR_norm]
      _ ≤ ‖(L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ * ‖w‖ :=
          (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm w
  · calc ‖w‖ ≤ ‖(L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ *
          ‖eR.symm b.1‖ := by
          rw [hw_eq]
          exact (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm _
      _ = _ := by rw [heR_norm, mul_one]

private lemma opNorm_toEuclideanCLE_pos {d : ℕ} (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ) :
    0 < ‖(M.1.toEuclideanCLE M.det_ne_zero :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ∧
    0 < ‖((M.1.toEuclideanCLE M.det_ne_zero).symm :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ := by
  let L := M.1.toEuclideanCLE M.det_ne_zero
  let e0 : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single 0 1
  have he0 : e0 ≠ 0 := by simp [e0]
  refine ⟨norm_pos_iff.mpr fun h0 ↦ he0 (L.injective ?_),
    norm_pos_iff.mpr fun h0 ↦ he0 (L.symm.injective ?_)⟩
  · change (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) e0 = L 0; rw [h0, map_zero]; rfl
  · change (L.symm : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] _) e0 = L.symm 0; rw [h0, map_zero]; rfl

private lemma norm_toLp_le_sqrt_mul_pi_norm {n : ℕ} (v : Fin n → ℝ) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ j : Fin n, (WithLp.toLp 2 v j) ^ 2
      ≤ ∑ _j : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j) 2
    _ = (n : ℝ) * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma sineDist_rotMulGL_map_le {d : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 1))) (hu : u ≠ 0) (hv : v ≠ 0) :
    let L := (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero
    let hLu : L u ≠ 0 := map_zero L ▸ L.injective.ne hu
    let hLv : L v ≠ 0 := map_zero L ▸ L.injective.ne hv
    Projectivization.sineDist (Projectivization.mk ℝ (L u) hLu) (Projectivization.mk ℝ (L v) hLv) ≤
      Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) *
        Projectivization.sineDist (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) := by
  intro L hLu hLv
  let LM := M.1.toEuclideanCLE M.det_ne_zero
  let eR := Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv R
  have hLMu : LM u ≠ 0 := map_zero LM ▸ LM.injective.ne hu
  have hLMv : LM v ≠ 0 := map_zero LM ▸ LM.injective.ne hv
  have hmap := Projectivization.sineDist_linearIsometryEquiv eR
    (Projectivization.mk ℝ (LM u) hLMu) (Projectivization.mk ℝ (LM v) hLMv)
  have hleft : Projectivization.sineDist (Projectivization.mk ℝ (L u) hLu)
        (Projectivization.mk ℝ (L v) hLv) =
      Projectivization.sineDist
        (Projectivization.mk ℝ (LM u) hLMu) (Projectivization.mk ℝ (LM v) hLMv) := by
    rw [← hmap]; simp only [Projectivization.map_mk]; congr 1
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨1, by simpa [L, LM, eR] using (toEuclideanCLE_rotMulGL_apply R M u).symm⟩
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
        ⟨1, by simpa [L, LM, eR] using (toEuclideanCLE_rotMulGL_apply R M v).symm⟩
  rw [hleft]
  exact Projectivization.sineDist_map_le_projLipschitzConst_mul LM
    (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv)

private lemma dyadic_grid_hit_of_dense_cover {d k : ℕ}
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin (d + 1))) {f : ℝ → ℝ} (hf_pos : ∀ ε > 0, 0 < f ε)
    {D : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (hD : ∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 →
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
        ⋃ b ∈ D l, Metric.biSphericalCap b ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ)))))
    {c₀ : ℝ} (hc₀_le : ∀ i : Fin k,
      ‖((M i).1.toEuclideanCLE (M i).det_ne_zero :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ *
          Real.sqrt ((d : ℝ) + 1) * c₀ ≤ 1 / 4)
    {l : ℕ} (hl_rad : (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1)
    (hdense : ∀ b ∈ D l, ∃ i : Fin k, IsTorusDeltaDense
      (linearFlowSet (WithLp.toLp 2 ((rotMulGL (R i) (M i))⁻¹.1.mulVec
        (b : EuclideanSpace ℝ (Fin (d + 1))).ofLp)) (f ((2 : ℝ) ^ (-(l : ℤ))) / 2))
      (c₀ * (2 : ℝ) ^ (-(l : ℤ))))
    (a : EuclideanSpace ℝ (Fin (d + 1)))
    (b' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    (lineSegment a b' (f ((2 : ℝ) ^ (-(l : ℤ))) / 2) ∩
      ⋃ x ∈ gridUnion (fun i ↦ rotMulGL (R i) (M i)) g,
        Metric.ball x ((2 : ℝ) ^ (-(l : ℤ)))).Nonempty := by
  obtain ⟨b, hbD, hb'cap⟩ := Set.mem_iUnion₂.mp (hD l hl_rad (Set.mem_univ b'))
  obtain ⟨i, hi_dense⟩ := hdense b hbD
  let σ : ℝ := if 0 ≤ ⟪b.1, b'.1⟫ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split_ifs <;> simp
  have hσ_inn : 0 ≤ ⟪σ • b.1, b'.1⟫ := by
    rw [real_inner_smul_left]; dsimp [σ]; split_ifs <;> linarith
  have hσb_norm : ‖σ • b.1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, show |σ| = 1 by rcases hσ with h | h <;> simp [h],
      one_mul, norm_eq_of_mem_sphere b]
  have hσb_ne : σ • b.1 ≠ 0 :=
    smul_ne_zero (by rcases hσ with h | h <;> simp [h]) (ne_zero_of_mem_unit_sphere b)
  have hsub_dir : ‖b'.1 - σ • b.1‖ ≤
      Real.sqrt 2 * ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ)))) := by
    have h1 := Projectivization.norm_sub_le_sqrt_two_mul_sineDist hσb_ne
      (ne_zero_of_mem_unit_sphere b') hσb_norm (norm_eq_of_mem_sphere b') hσ_inn
    have hmk : Projectivization.mk ℝ (σ • b.1) hσb_ne =
        Projectivization.mk ℝ b.1 (ne_zero_of_mem_unit_sphere b) :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨σ, rfl⟩
    rw [norm_sub_rev, hmk, Projectivization.sineDist_comm] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Metric.mem_biSphericalCap_iff.mp hb'cap).le
      (Real.sqrt_nonneg 2))
  let G := rotMulGL (R i) (M i)
  let uσ := WithLp.toLp 2 (G⁻¹.1.mulVec (σ • b.1).ofLp)
  have huσ_dense : IsTorusDeltaDense (linearFlowSet uσ (f ((2 : ℝ) ^ (-(l : ℤ))) / 2))
      (c₀ * (2 : ℝ) ^ (-(l : ℤ))) := by
    rcases hσ with h1 | h1
    · rwa [show uσ = WithLp.toLp 2 (G⁻¹.1.mulVec b.1.ofLp) by ext j; simp [uσ, h1]]
    · have hneg : linearFlowSet uσ (f ((2 : ℝ) ^ (-(l : ℤ))) / 2) =
          linearFlowSet (WithLp.toLp 2 (G⁻¹.1.mulVec b.1.ofLp))
            (f ((2 : ℝ) ^ (-(l : ℤ))) / 2) := by
        ext y; simp only [mem_linearFlowSet_iff, Set.mem_Icc]
        constructor <;> rintro ⟨t, ⟨hlo, hhi⟩, rfl⟩ <;>
          exact ⟨-t, ⟨by linarith, by linarith⟩, by ext j; simp [uσ, h1, Matrix.mulVec_neg]⟩
      rwa [hneg]
  let target : Fin (d + 1) → ℝ := G⁻¹.1.mulVec (g i - a).ofLp
  obtain ⟨y, hy, htdist⟩ := (isTorusDeltaDense_iff.mp huσ_dense) target
  obtain ⟨t, ht, rfl⟩ := mem_linearFlowSet_iff.mp hy
  obtain ⟨q, hq_eq⟩ := exists_int_norm_sub_eq_torusSupNorm ((fun j ↦ t * uσ j) - target)
  let diffR : Fin (d + 1) → ℝ := (fun j ↦ (q j : ℝ)) - ((fun j ↦ t * uσ j) - target)
  have hdiffR_lt : ‖diffR‖ < c₀ * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [show diffR = -((fun j ↦ t * uσ j) - target - fun j ↦ (q j : ℝ)) by ext j; simp [diffR],
      norm_neg, hq_eq]; exact htdist
  let x_grid : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (G.1.mulVec fun j ↦ (q j : ℝ)) + g i
  have hLx : x_grid - (a + t • (σ • b.1)) =
      (G.1.toEuclideanCLE G.det_ne_zero) (WithLp.toLp 2 diffR) := by
    have hGinv : G.1 * G⁻¹.1 = 1 := by
      change ((G * G⁻¹ : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ) :
        Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = 1; simp
    have hGuσ : G.1 *ᵥ uσ.ofLp = (σ • b.1).ofLp := by
      change G.1 *ᵥ (G⁻¹.1 *ᵥ (σ • b.1).ofLp) = _
      rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
    have hGtarget : G.1 *ᵥ target = (g i - a).ofLp := by
      change G.1 *ᵥ (G⁻¹.1 *ᵥ (g i - a).ofLp) = _
      rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
    rw [Matrix.toEuclideanCLE_apply]; ext j
    have hdiff_eq : diffR = (fun r ↦ (q r : ℝ)) - t • uσ.ofLp + target := by
      ext r; simp [diffR]; ring
    change (G.1 *ᵥ fun r ↦ (q r : ℝ)) j + g i j - (a j + t * (σ • b.1) j) = (G.1 *ᵥ diffR) j
    rw [hdiff_eq, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hGuσ, hGtarget]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change (G.1 *ᵥ fun r ↦ (q r : ℝ)) j + g i j - (a j + t * (σ • b.1) j) =
      (G.1 *ᵥ fun r ↦ (q r : ℝ)) j - t * (σ • b.1) j + (g i j - a j); ring
  have hnorm_L : ‖x_grid - (a + t • (σ • b.1))‖ < (1 / 4) * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [hLx, toEuclideanCLE_rotMulGL_apply,
      (Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv (R i)).norm_map]
    let LM := (M i).1.toEuclideanCLE (M i).det_ne_zero
    let LMc : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := LM
    have h1 : ‖LM (WithLp.toLp 2 diffR)‖ ≤ ‖LMc‖ * (Real.sqrt ((d : ℝ) + 1) * ‖diffR‖) :=
      (LMc.le_opNorm _).trans (mul_le_mul_of_nonneg_left (by
        simpa [Nat.cast_add, Nat.cast_one] using norm_toLp_le_sqrt_mul_pi_norm diffR)
        (norm_nonneg _))
    have hLM_pos : 0 < ‖LMc‖ := (opNorm_toEuclideanCLE_pos (M i)).1
    calc ‖LM (WithLp.toLp 2 diffR)‖
        ≤ ‖LMc‖ * Real.sqrt ((d : ℝ) + 1) * ‖diffR‖ := by linarith
      _ < ‖LMc‖ * Real.sqrt ((d : ℝ) + 1) * (c₀ * (2 : ℝ) ^ (-(l : ℤ))) :=
          mul_lt_mul_of_pos_left hdiffR_lt (mul_pos hLM_pos (Real.sqrt_pos.mpr (by positivity)))
      _ = (‖LMc‖ * Real.sqrt ((d : ℝ) + 1) * c₀) * (2 : ℝ) ^ (-(l : ℤ)) := by ring
      _ ≤ (1 / 4) * (2 : ℝ) ^ (-(l : ℤ)) :=
          mul_le_mul_of_nonneg_right (hc₀_le i) (by positivity)
  have hf_l_pos : 0 < f ((2 : ℝ) ^ (-(l : ℤ))) := hf_pos _ (by positivity)
  have hnorm_dir : ‖(a + t • b'.1) - (a + t • (σ • b.1))‖ ≤
      (Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [show (a + t • b'.1) - (a + t • (σ • b.1)) = t • (b'.1 - σ • b.1) by rw [smul_sub]; abel,
      norm_smul, Real.norm_eq_abs]
    calc |t| * ‖b'.1 - σ • b.1‖
        ≤ (f ((2 : ℝ) ^ (-(l : ℤ))) / 2) *
            (Real.sqrt 2 * ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))))) :=
          mul_le_mul (abs_le.mpr ht) hsub_dir (norm_nonneg _) (half_pos hf_l_pos).le
      _ = (Real.sqrt 2 / 2) * (2 : ℝ) ^ (-(l : ℤ)) := by field_simp [hf_l_pos.ne']
  have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hdist_lt : dist (a + t • b'.1) x_grid < (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [dist_eq_norm, show a + t • b'.1 - x_grid =
      ((a + t • b'.1) - (a + t • (σ • b.1))) - (x_grid - (a + t • (σ • b.1))) by abel]
    have htri := norm_sub_le ((a + t • b'.1) - (a + t • (σ • b.1)))
      (x_grid - (a + t • (σ • b.1)))
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
    nlinarith
  refine ⟨a + t • b'.1, mem_lineSegment_iff.mpr ⟨t, ht.1, ht.2, rfl⟩,
    Set.mem_iUnion₂.mpr ⟨x_grid, mem_gridUnion_iff.mpr ⟨i, mem_matrixGrid_iff.mpr ⟨q, rfl⟩⟩,
      hdist_lt⟩⟩

private lemma exists_visibility_of_forall_large_dense {d k : ℕ}
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (g : Fin k → EuclideanSpace ℝ (Fin (d + 1)))
    {f : ℝ → ℝ} (hf_pos : ∀ ε > 0, 0 < f ε) (hf_anti : AntitoneOn f (Set.Ioi 0))
    {C_f ε₀ : ℝ} (hCf_pos : 0 < C_f) (hε₀_pos : 0 < ε₀)
    (hf_double : ∀ ε ∈ Set.Ioo 0 ε₀, f (ε / 2) ≤ C_f * f ε)
    {D : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)}
    (hD : ∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 →
      (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
        ⋃ b ∈ D l, Metric.biSphericalCap b ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ)))))
    {c₀ : ℝ} (hc₀_le : ∀ i : Fin k,
      ‖((M i).1.toEuclideanCLE (M i).det_ne_zero :
        EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ *
          Real.sqrt ((d : ℝ) + 1) * c₀ ≤ 1 / 4)
    {l₀ : ℕ} (hl₀_rad : ∀ l ≥ l₀, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1)
    (hdense : ∀ l ≥ l₀, ∀ b ∈ D l, ∃ i : Fin k,
      IsTorusDeltaDense
        (linearFlowSet (WithLp.toLp 2 ((rotMulGL (R i) (M i))⁻¹.1.mulVec
          (b : EuclideanSpace ℝ (Fin (d + 1))).ofLp)) (f ((2 : ℝ) ^ (-(l : ℤ))) / 2))
        (c₀ * (2 : ℝ) ^ (-(l : ℤ)))) :
    ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
      ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, V ε ≤ 2 * C_f * f ε := by
  let F := gridUnion (fun i ↦ rotMulGL (R i) (M i)) g
  set ε₁ : ℝ := min ε₀ ((2 : ℝ) ^ (-(l₀ : ℤ)))
  have hε₁_pos : 0 < ε₁ := lt_min hε₀_pos (by positivity)
  have hsmall : ∀ ε ∈ Set.Ioo 0 ε₁,
      ∀ (a : EuclideanSpace ℝ (Fin (d + 1)))
        (b' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1),
        (lineSegment a b' (C_f * f ε) ∩ ⋃ x ∈ F, Metric.ball x ε).Nonempty := by
    intro ε hε a b'
    have hε_lt_ε₀ : ε < ε₀ := lt_of_lt_of_le hε.2 (min_le_left _ _)
    have hε_lt_l₀ : ε < (2 : ℝ) ^ (-(l₀ : ℤ)) := lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1div_gt1 : 1 < 1 / ε := by
      rw [one_lt_div hε.1]
      have hle1 : (2 : ℝ) ^ (-(l₀ : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      linarith
    have hlog_pos : 0 < Real.log (1 / ε) / Real.log 2 := div_pos (Real.log_pos h1div_gt1) hlog2_pos
    set l : ℕ := ⌊Real.log (1 / ε) / Real.log 2⌋₊ + 1
    have hl_gt : Real.log (1 / ε) / Real.log 2 < (l : ℝ) := by
      simpa [l] using Nat.lt_floor_add_one (Real.log (1 / ε) / Real.log 2)
    have hl_le : (l : ℝ) ≤ Real.log (1 / ε) / Real.log 2 + 1 := by
      have := Nat.floor_le hlog_pos.le; simp only [l, Nat.cast_add, Nat.cast_one]; linarith
    have h2_lt : (2 : ℝ) ^ (-(l : ℤ)) < ε := by
      have h2 : 1 / ε < (2 : ℝ) ^ l := by
        rw [← Real.exp_log (div_pos one_pos hε.1), ← Real.rpow_natCast,
          Real.rpow_def_of_pos zero_lt_two, mul_comm]
        exact Real.exp_lt_exp.mpr ((div_lt_iff₀ hlog2_pos).mp hl_gt)
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hε.1]; simpa [one_div] using h2
    have hε_le : ε / 2 ≤ (2 : ℝ) ^ (-(l : ℤ)) := by
      have h1 : (l : ℝ) * Real.log 2 ≤ Real.log (2 / ε) := by
        have hsub : ((l : ℝ) - 1) * Real.log 2 ≤ Real.log (1 / ε) :=
          (le_div_iff₀ hlog2_pos).mp (by linarith)
        have hlog2e : Real.log (2 / ε) = Real.log 2 + Real.log (1 / ε) := by
          rw [← Real.log_mul (by norm_num) (div_pos one_pos hε.1).ne']; congr 1; ring
        linarith
      have h2 : (2 : ℝ) ^ l ≤ 2 / ε := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos zero_lt_two, mul_comm,
          ← Real.exp_log (div_pos zero_lt_two hε.1)]
        exact Real.exp_le_exp.mpr h1
      rw [zpow_neg, zpow_natCast, div_le_iff₀ zero_lt_two, mul_comm, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      linarith [(le_div_iff₀ hε.1).mp h2, mul_comm ε ((2 : ℝ) ^ l)]
    have hl_ge_l₀ : l₀ ≤ l := by
      by_contra hlt
      exact absurd (zpow_le_zpow_right₀ one_le_two (by omega) :
        (2 : ℝ) ^ (-(l₀ : ℤ)) ≤ (2 : ℝ) ^ (-(l : ℤ))) (by linarith)
    have hf_le : f ((2 : ℝ) ^ (-(l : ℤ))) / 2 ≤ C_f * f ε := by
      have h1 : f ((2 : ℝ) ^ (-(l : ℤ))) ≤ C_f * f ε :=
        (hf_anti (Set.mem_Ioi.mpr (half_pos hε.1))
          (Set.mem_Ioi.mpr (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)))) hε_le).trans
          (hf_double ε ⟨hε.1, hε_lt_ε₀⟩)
      linarith [hf_pos _ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)))]
    obtain ⟨x, hxL, hxB⟩ :=
      dyadic_grid_hit_of_dense_cover M R g hf_pos hD hc₀_le (hl₀_rad l hl_ge_l₀)
        (hdense l hl_ge_l₀) a b'
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp hxB
    exact ⟨x, lineSegment_mono a b' hf_le hxL,
      Set.mem_iUnion₂.mpr ⟨y, hyF, Metric.ball_subset_ball h2_lt.le hxy⟩⟩
  refine ⟨fun ε ↦ if ε < ε₁ then 2 * C_f * f ε else 2 * C_f * f (ε₁ / 2), ?_,
    ε₁, hε₁_pos, fun ε hε ↦ by simp only [hε.2, ↓reduceIte, le_rfl]⟩
  intro ε hε; by_cases hlt : ε < ε₁
  · simp only [hlt, ↓reduceIte]
    refine ⟨by positivity [hf_pos ε hε], fun a b' ↦ ?_⟩
    rw [show 2 * C_f * f ε / 2 = C_f * f ε by ring]; exact hsmall ε ⟨hε, hlt⟩ a b'
  · simp only [hlt, ↓reduceIte]
    refine ⟨by positivity [hf_pos (ε₁ / 2) (half_pos hε₁_pos)], fun a b' ↦ ?_⟩
    rw [show 2 * C_f * f (ε₁ / 2) / 2 = C_f * f (ε₁ / 2) by ring]
    obtain ⟨x, hxL, hxB⟩ := hsmall (ε₁ / 2) ⟨half_pos hε₁_pos, half_lt_self hε₁_pos⟩ a b'
    obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp hxB
    exact ⟨x, hxL, Set.mem_iUnion₂.mpr ⟨y, hyF, Metric.ball_subset_ball (by linarith) hxy⟩⟩

private lemma intCast_pi_norm_pos {n : ℕ} {q : Fin n → ℤ} (hq_ne : q ≠ 0) :
    0 < ‖fun j : Fin n ↦ (q j : ℝ)‖ := by
  obtain ⟨j, hj⟩ : ∃ j : Fin n, q j ≠ 0 := by
    by_contra hall; push Not at hall; exact hq_ne (funext hall)
  exact lt_of_lt_of_le zero_lt_one ((show (1 : ℝ) ≤ |(q j : ℝ)| by
    exact_mod_cast Int.one_le_abs hj).trans (by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun r ↦ (q r : ℝ)) j))

private lemma sineDist_rotMulGL_of_close_dir {d : ℕ}
    (R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {w qE : EuclideanSpace ℝ (Fin (d + 1))} {q : Fin (d + 1) → ℤ}
    (hw_ne : w ≠ 0) (hq_ne : q ≠ 0) (hqE_ne : qE ≠ 0)
    (hqE_eq : qE = WithLp.toLp 2 (fun j ↦ (q j : ℝ)))
    (hLw : (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero w = b.1)
    {denom U₂ : ℝ} (hdenom_pos : 0 < denom) (hU₂_pos : 0 < U₂)
    (hU₂_ge : Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) *
        ((d : ℝ) + 1) ≤ U₂)
    (hsd_wq : Projectivization.sineDist (Projectivization.mk ℝ w hw_ne)
        (Projectivization.mk ℝ qE hqE_ne) < ((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ * denom)) :
    ∀ hq' : q ≠ 0,
      Projectivization.sineDist
        (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1))) (ne_zero_of_mem_unit_sphere b))
        (Projectivization.mk ℝ (WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))))
          (toLp_rotMulGL_mulVec_ne_zero R M hq')) <
        U₂ / (‖fun j ↦ (q j : ℝ)‖ * denom) := by
  intro hq_ne'
  have hq_norm_pos : 0 < ‖fun j ↦ (q j : ℝ)‖ := intCast_pi_norm_pos hq_ne
  let L := (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero
  have hLqE : L qE = WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))) := by
    rw [hqE_eq, Matrix.toEuclideanCLE_apply]; rfl
  have hLu_ne : L w ≠ 0 := hLw.symm ▸ ne_zero_of_mem_unit_sphere b
  have hLq_ne : L qE ≠ 0 := hLqE.symm ▸ toLp_rotMulGL_mulVec_ne_zero R M hq_ne'
  have hsd_eq : Projectivization.sineDist (Projectivization.mk ℝ b.1 (ne_zero_of_mem_unit_sphere b))
        (Projectivization.mk ℝ (WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))))
          (toLp_rotMulGL_mulVec_ne_zero R M hq_ne')) =
      Projectivization.sineDist (Projectivization.mk ℝ (L w) hLu_ne)
        (Projectivization.mk ℝ (L qE) hLq_ne) := by
    congr 1
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact hLw⟩
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by rw [one_smul]; exact hLqE⟩
  let lip : ℝ := Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero)
  have hden_pos : 0 < ‖fun j ↦ (q j : ℝ)‖ * denom := mul_pos hq_norm_pos hdenom_pos
  by_cases hlip0 : lip = 0
  · refine (hsd_eq.trans_le (sineDist_rotMulGL_map_le R M w qE hw_ne hqE_ne)).trans_lt ?_
    rw [show Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) = 0 from hlip0,
      zero_mul]
    exact div_pos hU₂_pos hden_pos
  · have hlip_pos : 0 < lip :=
      lt_of_le_of_ne (Projectivization.projLipschitzConst_nonneg _) (Ne.symm hlip0)
    calc Projectivization.sineDist (Projectivization.mk ℝ b.1 (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ (WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))))
            (toLp_rotMulGL_mulVec_ne_zero R M hq_ne'))
        = Projectivization.sineDist (Projectivization.mk ℝ (L w) hLu_ne)
            (Projectivization.mk ℝ (L qE) hLq_ne) := hsd_eq
      _ ≤ lip * Projectivization.sineDist (Projectivization.mk ℝ w hw_ne)
            (Projectivization.mk ℝ qE hqE_ne) := sineDist_rotMulGL_map_le R M w qE hw_ne hqE_ne
      _ < lip * (((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ * denom)) :=
          mul_lt_mul_of_pos_left hsd_wq hlip_pos
      _ = (lip * ((d : ℝ) + 1)) / (‖fun j ↦ (q j : ℝ)‖ * denom) := by ring
      _ ≤ U₂ / (‖fun j ↦ (q j : ℝ)‖ * denom) :=
          div_le_div_of_nonneg_right hU₂_ge hden_pos.le

private lemma exists_dirichlet_int_witness_single {d : ℕ} (hd : 1 ≤ d)
    (R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {C₀ fl K_l U₂ : ℝ} (hfl_pos : 0 < fl) (hfl_le : fl ≤ C₀)
    (hKl_gt : C₀ + 2 < K_l) (hU₂_pos : 0 < U₂)
    (hU₂_ge : Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) *
        ((d : ℝ) + 1) ≤ U₂) :
    ∃ q : Fin (d + 1) → ℤ, q ≠ 0 ∧ ‖fun j ↦ (q j : ℝ)‖ < K_l ∧
      ∀ hq : q ≠ 0,
        Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ
            (WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))))
            (toLp_rotMulGL_mulVec_ne_zero R M hq)) <
          U₂ / (‖fun j ↦ (q j : ℝ)‖ * fl ^ ((1 : ℝ) / (d : ℝ))) := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let w : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec b.1.ofLp)
  have hLw : (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero w = b.1 := by
    dsimp only [w]; rw [toLp_rotMulGL_inv_mulVec_eq R M b.1, toEuclideanCLE_rotMulGL_apply,
      ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hw_ne : w ≠ 0 := fun h0 ↦ ne_zero_of_mem_unit_sphere b (by rw [← hLw, h0, map_zero])
  obtain ⟨j_w, -, hj_w⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun r ↦ |w r|) Finset.univ_nonempty
  have hjw_pos : 0 < |w j_w| := by
    by_contra hle; push Not at hle; apply hw_ne; ext r
    exact abs_eq_zero.mp (le_antisymm ((hj_w r (Finset.mem_univ r)).trans hle) (abs_nonneg _))
  let sw := Equiv.swap j_w (Fin.last d)
  let α : Fin d → ℝ := fun r ↦ w (sw r.castSucc) / w j_w
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hfl_pos hfl_le
  have hKl_sub_gt1 : 1 < K_l - 1 := by linarith
  obtain ⟨m, hm_pos, hm_lt, hm_dist⟩ := Real.exists_pos_int_lt_distToInt_le α hKl_sub_gt1
  let q_swap : Fin (d + 1) → ℤ := Fin.lastCases m fun r ↦ round ((m : ℝ) * α r)
  let q : Fin (d + 1) → ℤ := q_swap ∘ sw
  have hq_ne : q ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 j_w; simp only [q, Function.comp_apply, sw, Equiv.swap_apply_left,
      Fin.lastCases_last, q_swap, Pi.zero_apply] at h1; omega
  have hq_norm_lt : ‖fun j ↦ (q j : ℝ)‖ < K_l := by
    rw [pi_norm_lt_iff (by linarith)]; intro r
    have hswap_lt : ∀ s : Fin (d + 1), |(q_swap s : ℝ)| < K_l := by
      refine Fin.lastCases ?_ fun s ↦ ?_
      · simp only [Fin.lastCases_last, q_swap,
          abs_of_pos (by exact_mod_cast hm_pos : (0 : ℝ) < m)]; linarith
      · have hrnd : |((round ((m : ℝ) * α s) : ℤ) : ℝ) - (m : ℝ) * α s| ≤ 1 / 2 := by
          simpa [Real.distToInt_def, abs_sub_comm] using Real.distToInt_le_half ((m : ℝ) * α s)
        have hα_le : |α s| ≤ 1 := by
          dsimp only [α]; rw [abs_div, div_le_one hjw_pos]; exact hj_w _ (Finset.mem_univ _)
        have hm_abs : |(m : ℝ) * α s| ≤ (m : ℝ) := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hm_pos : (0 : ℝ) < m)]
          exact mul_le_of_le_one_right (by positivity) hα_le
        calc |(q_swap s.castSucc : ℝ)| = |((round ((m : ℝ) * α s) : ℤ) : ℝ)| := by simp [q_swap]
          _ ≤ |((round ((m : ℝ) * α s) : ℤ) : ℝ) - (m : ℝ) * α s| + |(m : ℝ) * α s| := by
              simpa using abs_add_le
                (((round ((m : ℝ) * α s) : ℤ) : ℝ) - (m : ℝ) * α s) ((m : ℝ) * α s)
          _ ≤ 1 / 2 + (m : ℝ) := add_le_add hrnd hm_abs
          _ < K_l := by linarith
    simpa [Real.norm_eq_abs, q] using hswap_lt (sw r)
  have hq_norm_pos : 0 < ‖fun j ↦ (q j : ℝ)‖ := intCast_pi_norm_pos hq_ne
  let qE : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun j ↦ (q j : ℝ))
  have hqE_ne : qE ≠ 0 := fun h0 ↦ hq_ne (funext fun r ↦ by
    have hr : (q r : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v r) h0
    exact_mod_cast hr)
  let c : ℝ := (m : ℝ) / w j_w
  have hdiff_norm : ‖qE - c • w‖ ≤ Real.sqrt (d : ℝ) * (K_l - 1) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg d),
      ← Equiv.sum_comp sw (fun r ↦ ((qE - c • w) r) ^ 2), Fin.sum_univ_castSucc]
    have hlast0 : ((qE - c • w) (sw (Fin.last d))) ^ 2 = 0 := by
      have h0 : qE (sw (Fin.last d)) - c * w (sw (Fin.last d)) = 0 := by
        change ((q_swap (sw (sw (Fin.last d))) : ℤ) : ℝ) - c * w (sw (Fin.last d)) = 0
        rw [show sw (sw (Fin.last d)) = Fin.last d from sw.apply_symm_apply _]
        simp only [Fin.lastCases_last, q_swap, sw, Equiv.swap_apply_right, c]
        rw [div_mul_cancel₀ _ (abs_pos.mp hjw_pos)]; ring
      simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0]
    rw [hlast0, add_zero]
    calc ∑ r : Fin d, ((qE - c • w) (sw r.castSucc)) ^ 2
        ≤ ∑ _r : Fin d, ((K_l - 1) ^ (-(1 : ℝ) / (d : ℝ))) ^ 2 := Finset.sum_le_sum fun r _ ↦ by
          have hr : (qE - c • w) (sw r.castSucc) =
              ((round ((m : ℝ) * α r) : ℤ) : ℝ) - (m : ℝ) * α r := by
            change ((q_swap (sw (sw r.castSucc)) : ℤ) : ℝ) - c * w (sw r.castSucc) = _
            rw [show sw (sw r.castSucc) = r.castSucc from sw.apply_symm_apply _]
            simp only [Fin.lastCases_castSucc, q_swap, α, c]; ring
          have h1 : |((round ((m : ℝ) * α r) : ℤ) : ℝ) - (m : ℝ) * α r| ≤
              (K_l - 1) ^ (-(1 : ℝ) / (d : ℝ)) := by
            have hd' := hm_dist r; rwa [Real.distToInt_def, abs_sub_comm, Fintype.card_fin] at hd'
          rw [hr, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = (d : ℝ) * ((K_l - 1) ^ (-(1 : ℝ) / (d : ℝ))) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsd_wq_lt : Projectivization.sineDist (Projectivization.mk ℝ w hw_ne)
      (Projectivization.mk ℝ qE hqE_ne) <
      ((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ * fl ^ ((1 : ℝ) / (d : ℝ))) := by
    have hqE_ge : ‖fun j ↦ (q j : ℝ)‖ ≤ ‖qE‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg qE)).mpr fun j ↦ by
        simpa [Real.norm_eq_abs, qE] using PiLp.norm_apply_le qE j
    have hsd_wq := (Projectivization.sineDist_comm _ _).le.trans <|
      (Projectivization.sineDist_le_norm_sub_smul_div hqE_ne hw_ne c).trans
        (div_le_div₀ (by positivity) hdiff_norm hq_norm_pos hqE_ge)
    have hinv_lt : (K_l - 1) ^ (-(1 : ℝ) / (d : ℝ)) < fl ^ (-(1 : ℝ) / (d : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by linarith), Real.rpow_neg hfl_pos.le]
      exact inv_strictAnti₀ (Real.rpow_pos_of_pos hfl_pos _)
        ((Real.rpow_le_rpow hfl_pos.le hfl_le (by positivity)).trans_lt
          (Real.rpow_lt_rpow hC₀_pos.le (by linarith) (by positivity)))
    have hsqrt_le : Real.sqrt (d : ℝ) < (d : ℝ) + 1 := by
      rw [Real.sqrt_lt' (by positivity)]; nlinarith
    refine hsd_wq.trans_lt ?_
    calc Real.sqrt (d : ℝ) * (K_l - 1) ^ (-(1 : ℝ) / (d : ℝ)) / ‖fun j ↦ (q j : ℝ)‖
        < ((d : ℝ) + 1) * (K_l - 1) ^ (-(1 : ℝ) / (d : ℝ)) / ‖fun j ↦ (q j : ℝ)‖ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hsqrt_le
            (Real.rpow_pos_of_pos (by linarith) _)) hq_norm_pos
      _ < ((d : ℝ) + 1) * fl ^ (-(1 : ℝ) / (d : ℝ)) / ‖fun j ↦ (q j : ℝ)‖ :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hinv_lt (by positivity)) hq_norm_pos
      _ = ((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ * fl ^ ((1 : ℝ) / (d : ℝ))) := by
          rw [neg_div, Real.rpow_neg hfl_pos.le, ← div_div, div_eq_mul_inv]; ring
  exact ⟨q, hq_ne, hq_norm_lt, sineDist_rotMulGL_of_close_dir R M b hw_ne hq_ne hqE_ne rfl hLw
    (by positivity) hU₂_pos hU₂_ge hsd_wq_lt⟩

private lemma exists_dirichlet_int_witness_of_antitone_not_tendsto {d k : ℕ} (hd : 1 ≤ d)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    {f : ℝ → ℝ} (hf_pos : ∀ ε > 0, 0 < f ε) (hf_anti : AntitoneOn f (Set.Ioi 0))
    (hnot_tend : ¬ Filter.Tendsto f (𝓝[>] (0 : ℝ)) Filter.atTop)
    {U₁ U₂ : ℝ} (hU₁_pos : 0 < U₁) (hU₂_pos : 0 < U₂)
    (hU₂_ge : ∀ i : Fin k, Projectivization.projLipschitzConst
      ((M i).1.toEuclideanCLE (M i).det_ne_zero) * ((d : ℝ) + 1) ≤ U₂) :
    ∃ l₀ : ℕ, ∀ l ≥ l₀, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 ∧
      ∀ b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ∃ q : Fin k → (Fin (d + 1) → ℤ), (∀ i, q i ≠ 0) ∧
          (∀ i, ‖fun j ↦ (q i j : ℝ)‖ <
            U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ))) ∧
          (∀ (i : Fin k) (hq : q i ≠ 0),
            Projectivization.sineDist
              (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
                (ne_zero_of_mem_unit_sphere b))
              (Projectivization.mk ℝ
                (WithLp.toLp 2 ((rotMulGL (R i) (M i)).1.mulVec (fun j ↦ (q i j : ℝ))))
                (toLp_rotMulGL_mulVec_ne_zero (R i) (M i) hq)) <
              U₂ / (‖fun j : Fin (d + 1) ↦ (q i j : ℝ)‖ *
                (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨C₀, hC₀_bd⟩ : ∃ C₀ : ℝ, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, f ε ≤ C₀ := by
    rw [Filter.tendsto_atTop] at hnot_tend; push Not at hnot_tend
    obtain ⟨B, hB⟩ := hnot_tend
    refine ⟨B, fun ε hε ↦ ?_⟩
    have hnot_ev : ¬ ∀ᶠ x in 𝓝[>] (0 : ℝ), ¬ (f x < B ∧ x < ε) := by
      intro hev; apply hB
      filter_upwards [hev, Ioo_mem_nhdsGT hε.1] with x hx1 hx2
      exact fun hlt ↦ hx1 ⟨hlt, hx2.2⟩
    have hfreq : ∃ᶠ x in 𝓝[>] (0 : ℝ), f x < B ∧ x < ε := by
      simpa only [Filter.Frequently, not_not] using hnot_ev
    obtain ⟨x, ⟨hlt, hx_lt_eps⟩, hx_mem⟩ :=
      (hfreq.and_eventually self_mem_nhdsWithin).exists
    exact (hf_anti hx_mem hε.1 hx_lt_eps.le).trans hlt.le
  have hf1_pos : 0 < f 1 := hf_pos 1 zero_lt_one
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le hf1_pos (hC₀_bd 1 ⟨zero_lt_one, le_rfl⟩)
  have hexp_nonneg : 0 ≤ 1 - 1 / (d : ℝ) := by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd
  have hpow1_pos : 0 < (f 1) ^ (1 - 1 / (d : ℝ)) := Real.rpow_pos_of_pos hf1_pos _
  let T : ℝ := max (1 / f 1) ((C₀ + 2) / (U₁ * (f 1) ^ (1 - 1 / (d : ℝ))))
  obtain ⟨l₀, hl₀_gt⟩ := exists_nat_gt T
  refine ⟨l₀, fun l hl ↦ ?_⟩
  have hl_gt_T : T < (2 : ℝ) ^ l := (lt_of_lt_of_le hl₀_gt (Nat.cast_le.mpr hl)).trans
    (by exact_mod_cast (Nat.lt_two_pow_self : l < 2 ^ l))
  have h2l_gt1 : 1 / f 1 < (2 : ℝ) ^ l := lt_of_le_of_lt (le_max_left _ _) hl_gt_T
  have h2l_gt2 : (C₀ + 2) / (U₁ * (f 1) ^ (1 - 1 / (d : ℝ))) < (2 : ℝ) ^ l :=
    lt_of_le_of_lt (le_max_right _ _) hl_gt_T
  have h2neg_pos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  have h2neg_le1 : (2 : ℝ) ^ (-(l : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hf1_le_fl : f 1 ≤ f ((2 : ℝ) ^ (-(l : ℤ))) := hf_anti h2neg_pos zero_lt_one h2neg_le1
  have hfl_le_C₀ : f ((2 : ℝ) ^ (-(l : ℤ))) ≤ C₀ := hC₀_bd _ ⟨h2neg_pos, h2neg_le1⟩
  have hfl_pos : 0 < f ((2 : ℝ) ^ (-(l : ℤ))) := hf_pos _ h2neg_pos
  have hrad_lt : (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 := by
    rw [div_lt_one hfl_pos]
    have h1 : (2 : ℝ) ^ (-(l : ℤ)) < f 1 := by
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hf1_pos]
      simpa [one_div] using h2l_gt1
    exact h1.trans_le hf1_le_fl
  refine ⟨hrad_lt, fun b ↦ ?_⟩
  have hKl_gt : C₀ + 2 < U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)) := by
    have h1 : C₀ + 2 < U₁ * (2 : ℝ) ^ l * (f 1) ^ (1 - 1 / (d : ℝ)) := by
      have hmul := (div_lt_iff₀ (mul_pos hU₁_pos hpow1_pos)).mp h2l_gt2; linarith
    exact h1.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hf1_pos.le hf1_le_fl hexp_nonneg) (by positivity))
  have hcoord : ∀ i : Fin k, ∃ q : Fin (d + 1) → ℤ, q ≠ 0 ∧
      ‖fun j ↦ (q j : ℝ)‖ < U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)) ∧
      ∀ hq : q ≠ 0, Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ
            (WithLp.toLp 2 ((rotMulGL (R i) (M i)).1.mulVec (fun j ↦ (q j : ℝ))))
            (toLp_rotMulGL_mulVec_ne_zero (R i) (M i) hq)) <
          U₂ / (‖fun j ↦ (q j : ℝ)‖ * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ))) := fun i ↦
    exists_dirichlet_int_witness_single hd (R i) (M i) b hfl_pos hfl_le_C₀ hKl_gt hU₂_pos
      (hU₂_ge i)
  choose q hq_ne hq_norm hq_dist using hcoord
  exact ⟨q, hq_ne, hq_norm, hq_dist⟩

private lemma exists_unbounded_antitone_witness {d : ℕ} (hd : 1 ≤ d)
    (R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (M : Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ)
    (b : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {M_max Minv_max J_max c₀ fl : ℝ} (l : ℕ)
    (hM_max_pos : 0 < M_max) (hJ_max_pos : 0 < J_max) (hfl_pos : 0 < fl)
    (hopM_pos : 0 < ‖(M.1.toEuclideanCLE M.det_ne_zero :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖)
    (hopM_le : ‖(M.1.toEuclideanCLE M.det_ne_zero :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ M_max)
    (hopMinv_le : ‖((M.1.toEuclideanCLE M.det_ne_zero).symm :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖ ≤ Minv_max)
    (hlip_le : Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) ≤ J_max)
    (hc₀_eq : c₀ = (4 * Real.sqrt ((d : ℝ) + 1) * M_max)⁻¹)
    (hfl_ge : 4 * Real.sqrt ((d : ℝ) + 1) * M_max * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) ≤ fl)
    (hnot : ¬ IsTorusDeltaDense
      (linearFlowSet (WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec
        (b : EuclideanSpace ℝ (Fin (d + 1))).ofLp)) (fl / 2)) (c₀ * (2 : ℝ) ^ (-(l : ℤ)))) :
    let U₁ : ℝ := c₀⁻¹ * (Minv_max / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))
    let U₂ : ℝ :=
      J_max * ((d : ℝ) + 1) * (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ^ ((1 : ℝ) / (d : ℝ))
    ∃ q : Fin (d + 1) → ℤ, q ≠ 0 ∧
      ‖fun j ↦ (q j : ℝ)‖ < U₁ * (2 : ℝ) ^ l * fl ^ (1 - 1 / (d : ℝ)) ∧
      ∀ hq : q ≠ 0,
        Projectivization.sineDist
          (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
            (ne_zero_of_mem_unit_sphere b))
          (Projectivization.mk ℝ
            (WithLp.toLp 2 ((rotMulGL R M).1.mulVec (fun j ↦ (q j : ℝ))))
            (toLp_rotMulGL_mulVec_ne_zero R M hq)) <
          U₂ / (‖fun j ↦ (q j : ℝ)‖ * fl ^ ((1 : ℝ) / (d : ℝ))) := by
  intro U₁ U₂
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hc₀_pos : 0 < c₀ := by rw [hc₀_eq]; positivity
  let w : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 ((rotMulGL R M)⁻¹.1.mulVec b.1.ofLp)
  have ⟨hw_lo', hw_hi'⟩ := norm_inv_mulVec_bounds R M b
  have hw_lo : M_max⁻¹ ≤ ‖w‖ := (inv_anti₀ hopM_pos hopM_le).trans (hw_lo' hopM_pos)
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (inv_pos.mpr hM_max_pos) hw_lo
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hw_pos.ne']⟩
  let X : ℝ := (fl / 2) * ‖w‖ / Real.sqrt ((d : ℝ) + 1)
  have hX_ge : 2 * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) ≤ X := by
    dsimp only [X]; rw [le_div_iff₀ hsqrt_pos]
    have h1 : 2 * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) * Real.sqrt ((d : ℝ) + 1) * M_max ≤
        fl / 2 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hM_max_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hw_lo (half_pos hfl_pos).le
    have hcancel : 2 * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) * Real.sqrt ((d : ℝ) + 1) *
        M_max * M_max⁻¹ = 2 * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) * Real.sqrt ((d : ℝ) + 1) := by
      field_simp [hM_max_pos.ne']
    linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hX_ge
  let S : ℕ := ⌊X⌋₊
  have hS_gt : ((d : ℝ) + 1) ^ ((d : ℝ) / 2) < (S : ℝ) := by
    linarith [Nat.lt_floor_add_one X, (show 0 ≤ ((d : ℝ) + 1) ^ ((d : ℝ) / 2) by positivity)]
  have hS_ge_f : fl / (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ≤ (S : ℝ) := by
    have hhalf : X / 2 ≤ (S : ℝ) := by
      linarith [Nat.lt_floor_add_one X, (show 0 ≤ ((d : ℝ) + 1) ^ ((d : ℝ) / 2) by positivity)]
    refine le_trans ?_ hhalf
    dsimp only [X]; rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : 1 ≤ ‖w‖ * M_max := by
      have := mul_le_mul_of_nonneg_right hw_lo hM_max_pos.le
      rwa [inv_mul_cancel₀ hM_max_pos.ne'] at this
    nlinarith [mul_pos hfl_pos hsqrt_pos]
  have hflow_sub : linearFlowSet u.1 (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)) ⊆
      linearFlowSet w (fl / 2) := by
    intro y hy; obtain ⟨t, ht, rfl⟩ := mem_linearFlowSet_iff.mp hy
    have hmul : Real.sqrt ((d : ℝ) + 1) * (S : ℝ) * ‖w‖⁻¹ ≤ fl / 2 := by
      calc Real.sqrt ((d : ℝ) + 1) * (S : ℝ) * ‖w‖⁻¹
          ≤ Real.sqrt ((d : ℝ) + 1) * X * ‖w‖⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le hX_pos.le)
              hsqrt_pos.le) (inv_nonneg.mpr hw_pos.le)
        _ = fl / 2 := by dsimp only [X]; field_simp [hsqrt_pos.ne', hw_pos.ne']
    refine mem_linearFlowSet_iff.mpr ⟨t * ‖w‖⁻¹, ⟨?_, ?_⟩, by ext j; simp [u, mul_assoc]⟩
    · linarith [mul_le_mul_of_nonneg_right ht.1 (inv_nonneg.mpr hw_pos.le)]
    · linarith [mul_le_mul_of_nonneg_right ht.2 (inv_nonneg.mpr hw_pos.le)]
  obtain ⟨q, hqE_ne, hq_ne, hq_norm, hq_dist⟩ :=
    exists_int_vec_of_not_isTorusDeltaDense_linearFlowSet hd (by positivity) u hS_gt
      (fun hd_u ↦ hnot (hd_u.mono_set hflow_sub))
  have hMinv_pos : 0 < Minv_max := lt_of_lt_of_le hw_pos (hw_hi'.trans hopMinv_le)
  have hq_norm_bound : ‖fun j ↦ (q j : ℝ)‖ < U₁ * (2 : ℝ) ^ l * fl ^ (1 - 1 / (d : ℝ)) := by
    have hexp_nonneg : 0 ≤ 1 - 1 / (d : ℝ) := by
      rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd
    have hS_le_M : (S : ℝ) ≤ (Minv_max / Real.sqrt ((d : ℝ) + 1)) * fl := by
      calc (S : ℝ) ≤ X := Nat.floor_le hX_pos.le
        _ ≤ fl * ‖w‖ / Real.sqrt ((d : ℝ) + 1) := by dsimp only [X]; gcongr; linarith
        _ = (‖w‖ / Real.sqrt ((d : ℝ) + 1)) * fl := by ring
        _ ≤ (Minv_max / Real.sqrt ((d : ℝ) + 1)) * fl := by gcongr; exact hw_hi'.trans hopMinv_le
    have hpow_le : (S : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
        (Minv_max / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ)) * fl ^ (1 - 1 / (d : ℝ)) := by
      rw [← Real.mul_rpow (by positivity) hfl_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg S) hS_le_M hexp_nonneg
    calc ‖fun j ↦ (q j : ℝ)‖
        < (S : ℝ) ^ (1 - 1 / (d : ℝ)) / (c₀ * (2 : ℝ) ^ (-(l : ℤ))) := hq_norm
      _ = c₀⁻¹ * (2 : ℝ) ^ l * (S : ℝ) ^ (1 - 1 / (d : ℝ)) := by
          rw [zpow_neg, zpow_natCast, div_mul_eq_div_div, div_inv_eq_mul, div_eq_mul_inv]; ring
      _ ≤ c₀⁻¹ * (2 : ℝ) ^ l *
            ((Minv_max / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ)) *
              fl ^ (1 - 1 / (d : ℝ))) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = U₁ * (2 : ℝ) ^ l * fl ^ (1 - 1 / (d : ℝ)) := by dsimp only [U₁]; ring
  let qE : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun j ↦ (q j : ℝ))
  have hLw : (rotMulGL R M).1.toEuclideanCLE (rotMulGL R M).det_ne_zero w = b.1 := by
    dsimp only [w]; rw [toLp_rotMulGL_inv_mulVec_eq R M b.1, toEuclideanCLE_rotMulGL_apply,
      ContinuousLinearEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  have hdenom_pos : 0 < fl ^ ((1 : ℝ) / (d : ℝ)) /
      (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ^ ((1 : ℝ) / (d : ℝ)) := by positivity
  have hq_norm_pos : 0 < ‖fun j ↦ (q j : ℝ)‖ := intCast_pi_norm_pos hq_ne
  have hsd_wq : Projectivization.sineDist (Projectivization.mk ℝ w hw_ne)
      (Projectivization.mk ℝ qE hqE_ne) < ((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ *
        (fl ^ ((1 : ℝ) / (d : ℝ)) /
          (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ^ ((1 : ℝ) / (d : ℝ)))) := by
    have hSpow_ge : fl ^ ((1 : ℝ) / (d : ℝ)) /
          (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (S : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [← Real.div_rpow hfl_pos.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hS_ge_f (by positivity)
    have h1 : Projectivization.sineDist (Projectivization.mk ℝ w hw_ne)
        (Projectivization.mk ℝ qE hqE_ne) <
        ((d : ℝ) + 1) / (‖fun j ↦ (q j : ℝ)‖ * (S : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
      rwa [← ((Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖w‖⁻¹, rfl⟩ :
        Projectivization.mk ℝ u.1 (ne_zero_of_mem_unit_sphere u) = _)]
    exact h1.trans_le (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hq_norm_pos hdenom_pos) (mul_le_mul_of_nonneg_left hSpow_ge (norm_nonneg _)))
  have hU₂_ge : Projectivization.projLipschitzConst (M.1.toEuclideanCLE M.det_ne_zero) *
      ((d : ℝ) + 1) ≤ J_max * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_right hlip_le (by positivity)
  have hres := sineDist_rotMulGL_of_close_dir R M b hw_ne hq_ne hqE_ne rfl hLw
    hdenom_pos (by positivity) hU₂_ge hsd_wq
  refine ⟨q, hq_ne, hq_norm_bound, fun hq_ne' ↦ (hres hq_ne').trans_eq ?_⟩
  dsimp only [U₂]
  field_simp [hq_norm_pos.ne', (Real.rpow_pos_of_pos hfl_pos _).ne',
    (Real.rpow_pos_of_pos (show (0 : ℝ) < 4 * Real.sqrt ((d : ℝ) + 1) * M_max by positivity) _).ne']

/-- **Repaired quantitative visibility obstruction (uniform constant version)**: given `1 ≤ d`,
`1 ≤ k`, and `M : Fin k → GL_{d+1}(ℝ)`, there exist positive constants `U₁, U₂` depending ONLY on
`d` and `M` such that for every positive antitone `f : ℝ → ℝ` with reverse doubling
`f(ε/2) ≤ C_f * f(ε)` on `(0, ε₀)`, every covering family `D l` of `S^d` by bi-spherical caps of
radius `2^{-l} / f(2^{-l})`, every `R : Fin k → SO(d+1)`, and every `g : Fin k → ℝ^{d+1}`, if
`gridUnion (fun i ↦ rotMulGL (R i) (M i)) g` does NOT admit a visibility function `V` with
`V ε ≤ 2 * C_f * f ε` for small `ε > 0`, then for infinitely many `l : ℕ` there exist `b ∈ D l`
and nonzero `q : Fin k → (Fin (d+1) → ℤ)` satisfying the projective Diophantine bounds with
constants `U₁` and `U₂`. -/
theorem complicated_proposition_uniform {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ) :
    ∃ U₁ U₂ : ℝ, 0 < U₁ ∧ 0 < U₂ ∧
      ∀ {f : ℝ → ℝ}, (∀ ε > 0, 0 < f ε) → AntitoneOn f (Set.Ioi 0) →
        ∀ {C_f ε₀ : ℝ}, 0 < C_f → 0 < ε₀ →
        (∀ ε ∈ Set.Ioo 0 ε₀, f (ε / 2) ≤ C_f * f ε) →
        ∀ (D : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
        (∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 →
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
            ⋃ b ∈ D l, Metric.biSphericalCap b ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))))) →
        ∀ (R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
          (g : Fin k → EuclideanSpace ℝ (Fin (d + 1))),
          (¬ ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
              ∃ ε₁ > 0, ∀ ε ∈ Set.Ioo 0 ε₁, V ε ≤ 2 * C_f * f ε) →
          {l : ℕ | ∃ b ∈ D l, ∃ q : Fin k → (Fin (d + 1) → ℤ),
            (∀ i, q i ≠ 0) ∧
            (∀ i, ‖fun j ↦ (q i j : ℝ)‖ <
              U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ))) ∧
            (∀ (i : Fin k) (hq : q i ≠ 0),
              Projectivization.sineDist
                (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
                  (ne_zero_of_mem_unit_sphere b))
                (Projectivization.mk ℝ
                  (WithLp.toLp 2 ((rotMulGL (R i) (M i)).1.mulVec (fun j ↦ (q i j : ℝ))))
                  (toLp_rotMulGL_mulVec_ne_zero (R i) (M i) hq)) <
                U₂ / (‖fun j ↦ (q i j : ℝ)‖ *
                  (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ))))}.Infinite := by
  have _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let opNormM : Fin k → ℝ := fun i ↦
    ‖((M i).1.toEuclideanCLE (M i).det_ne_zero :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖
  let opNormMinv : Fin k → ℝ := fun i ↦
    ‖(((M i).1.toEuclideanCLE (M i).det_ne_zero).symm :
      EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (d + 1)))‖
  let lipM : Fin k → ℝ := fun i ↦
    Projectivization.projLipschitzConst ((M i).1.toEuclideanCLE (M i).det_ne_zero)
  have hopM_pos : ∀ i, 0 < opNormM i := fun i ↦ (opNorm_toEuclideanCLE_pos (M i)).1
  have hopMinv_pos : ∀ i, 0 < opNormMinv i := fun i ↦ (opNorm_toEuclideanCLE_pos (M i)).2
  let M_max : ℝ := ∑ i : Fin k, opNormM i
  let Minv_max : ℝ := ∑ i : Fin k, opNormMinv i
  let J_max : ℝ := 1 + ∑ i : Fin k, lipM i
  have hM_max_pos : 0 < M_max := Finset.sum_pos (fun i _ ↦ hopM_pos i) Finset.univ_nonempty
  have hMinv_max_pos : 0 < Minv_max := Finset.sum_pos (fun i _ ↦ hopMinv_pos i) Finset.univ_nonempty
  have hJ_max_pos : 0 < J_max := by
    have hnonneg : 0 ≤ ∑ i : Fin k, lipM i :=
      Finset.sum_nonneg fun i _ ↦ Projectivization.projLipschitzConst_nonneg _
    linarith
  have hopM_le : ∀ i, opNormM i ≤ M_max := fun i ↦
    Finset.single_le_sum (fun j _ ↦ (hopM_pos j).le) (Finset.mem_univ i)
  have hopMinv_le : ∀ i, opNormMinv i ≤ Minv_max := fun i ↦
    Finset.single_le_sum (fun j _ ↦ (hopMinv_pos j).le) (Finset.mem_univ i)
  have hlip_le : ∀ i, lipM i ≤ J_max := fun i ↦ by
    linarith [Finset.single_le_sum (f := lipM)
      (fun j _ ↦ Projectivization.projLipschitzConst_nonneg _) (Finset.mem_univ i)]
  let c₀ : ℝ := (4 * Real.sqrt ((d : ℝ) + 1) * M_max)⁻¹
  have hc₀_le : ∀ i, opNormM i * Real.sqrt ((d : ℝ) + 1) * c₀ ≤ 1 / 4 := fun i ↦ by
    have : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [c₀]; rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith [hopM_le i]
  let U₁ : ℝ := c₀⁻¹ * (Minv_max / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))
  let U₂ : ℝ := J_max * ((d : ℝ) + 1) * (4 * Real.sqrt ((d : ℝ) + 1) * M_max) ^ ((1 : ℝ) / (d : ℝ))
  let U₂' : ℝ := max U₂ (J_max * ((d : ℝ) + 1))
  refine ⟨U₁, U₂', by positivity, by positivity, ?_⟩
  intro f hf_pos hf_anti C_f ε₀ hCf_pos hε₀_pos hf_double D hD R g hnotVis
  have hU₁_pos : 0 < U₁ := by positivity
  have hU₂'_pos : 0 < U₂' := by positivity
  by_cases htop : Filter.Tendsto f (𝓝[>] (0 : ℝ)) Filter.atTop
  · have h2neg : Filter.Tendsto (fun l : ℕ ↦ (2 : ℝ) ^ (-(l : ℤ))) Filter.atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).congr fun l ↦ by rw [one_div, inv_pow, zpow_neg, zpow_natCast],
        Filter.Eventually.of_forall fun l ↦ Set.mem_Ioi.mpr (by positivity)⟩
    let B : ℝ := max 2 (4 * Real.sqrt ((d : ℝ) + 1) * M_max * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2))
    obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp ((htop.comp h2neg).eventually_ge_atTop B)
    have hl₀_rad : ∀ l ≥ l₀, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 := fun l hl ↦ by
      have hfl : 2 ≤ f ((2 : ℝ) ^ (-(l : ℤ))) := (le_max_left _ _).trans (hl₀ l hl)
      rw [div_lt_one (by linarith)]
      linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(l : ℤ) ≤ 0)]
    let BadL : Set ℕ := {l : ℕ | l₀ ≤ l ∧ ∃ b ∈ D l, ∀ i : Fin k,
      ¬ IsTorusDeltaDense
        (linearFlowSet
          (WithLp.toLp 2 ((rotMulGL (R i) (M i))⁻¹.1.mulVec
            (b : EuclideanSpace ℝ (Fin (d + 1))).ofLp))
          (f ((2 : ℝ) ^ (-(l : ℤ))) / 2))
        (c₀ * (2 : ℝ) ^ (-(l : ℤ)))}
    have hinf_notDense : BadL.Infinite := by
      by_contra hfin; rw [Set.not_infinite] at hfin; obtain ⟨N, hN⟩ := hfin.bddAbove; apply hnotVis
      refine exists_visibility_of_forall_large_dense M R g hf_pos hf_anti hCf_pos hε₀_pos hf_double
        hD hc₀_le (l₀ := max l₀ (N + 1)) (fun l hl ↦ hl₀_rad l ((le_max_left _ _).trans hl)) ?_
      intro l hl b hb; by_contra hall; push Not at hall
      have hleN : l ≤ N := hN ⟨(le_max_left _ _).trans hl, b, hb, hall⟩
      have : N + 1 ≤ l := (le_max_right _ _).trans hl; omega
    refine hinf_notDense.mono ?_
    rintro l ⟨hl, b, hbD, hnot⟩
    have hfl_ge : 4 * Real.sqrt ((d : ℝ) + 1) * M_max * (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) ≤
        f ((2 : ℝ) ^ (-(l : ℤ))) := (le_max_right _ _).trans (hl₀ l hl)
    have hfl_pos : 0 < f ((2 : ℝ) ^ (-(l : ℤ))) := hf_pos _ (by positivity)
    have hcoord : ∀ i : Fin k, ∃ q : Fin (d + 1) → ℤ, q ≠ 0 ∧
        ‖fun j ↦ (q j : ℝ)‖ < U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ)) ∧
        ∀ hq : q ≠ 0,
          Projectivization.sineDist
            (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
              (ne_zero_of_mem_unit_sphere b))
            (Projectivization.mk ℝ
              (WithLp.toLp 2 ((rotMulGL (R i) (M i)).1.mulVec (fun j ↦ (q j : ℝ))))
              (toLp_rotMulGL_mulVec_ne_zero (R i) (M i) hq)) <
            U₂' / (‖fun j ↦ (q j : ℝ)‖ * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ))) := by
      intro i
      obtain ⟨q, hq_ne, hq_norm, hq_dist⟩ := exists_unbounded_antitone_witness hd (R i) (M i) b l
        hM_max_pos hJ_max_pos hfl_pos (hopM_pos i) (hopM_le i) (hopMinv_le i) (hlip_le i) rfl
        hfl_ge (hnot i)
      exact ⟨q, hq_ne, hq_norm, fun hq_ne' ↦ (hq_dist hq_ne').trans_le
        (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    choose q hq_ne hq_norm hq_dist using hcoord
    exact ⟨b, hbD, q, hq_ne, hq_norm, hq_dist⟩
  · have hU₂'_ge : ∀ i : Fin k, lipM i * ((d : ℝ) + 1) ≤ U₂' := fun i ↦
      (mul_le_mul_of_nonneg_right (hlip_le i) (by positivity)).trans (le_max_right _ _)
    obtain ⟨l₀, hl₀⟩ := exists_dirichlet_int_witness_of_antitone_not_tendsto hd M R hf_pos hf_anti
      htop hU₁_pos hU₂'_pos hU₂'_ge
    refine (Set.Ici_infinite l₀).mono fun l hl ↦ ?_
    obtain ⟨hrad_lt, hfor_b⟩ := hl₀ l hl
    let b0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨b, hbD, _⟩ := Set.mem_iUnion₂.mp (hD l hrad_lt (Set.mem_univ b0))
    obtain ⟨q, hq_ne, hq_norm, hq_dist⟩ := hfor_b b
    exact ⟨b, hbD, q, hq_ne, hq_norm, hq_dist⟩

/-- **Repaired quantitative visibility obstruction (`IsBigO` corollary)**: if
`gridUnion (fun i ↦ rotMulGL (R i) (M i)) g` admits no visibility function `V =O[𝓝[>] 0] f`, then
infinitely many dyadic scales `l` admit the projective Diophantine witnesses from
`complicated_proposition_uniform`. -/
theorem complicated_proposition {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (M : Fin k → Matrix.GeneralLinearGroup (Fin (d + 1)) ℝ) :
    ∃ U₁ U₂ : ℝ, 0 < U₁ ∧ 0 < U₂ ∧
      ∀ {f : ℝ → ℝ}, (∀ ε > 0, 0 < f ε) → AntitoneOn f (Set.Ioi 0) →
        (∃ C_f > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, f (ε / 2) ≤ C_f * f ε) →
        ∀ (D : ℕ → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)),
        (∀ l : ℕ, (2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))) < 1 →
          (Set.univ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ⊆
            ⋃ b ∈ D l, Metric.biSphericalCap b ((2 : ℝ) ^ (-(l : ℤ)) / f ((2 : ℝ) ^ (-(l : ℤ))))) →
        ∀ (R : Fin k → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
          (g : Fin k → EuclideanSpace ℝ (Fin (d + 1))),
          (¬ ∃ V : ℝ → ℝ, IsVisibilityFunction (gridUnion (fun i ↦ rotMulGL (R i) (M i)) g) V ∧
              V =O[𝓝[>] (0 : ℝ)] f) →
          {l : ℕ | ∃ b ∈ D l, ∃ q : Fin k → (Fin (d + 1) → ℤ),
            (∀ i, q i ≠ 0) ∧
            (∀ i, ‖fun j ↦ (q i j : ℝ)‖ <
              U₁ * (2 : ℝ) ^ l * (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ (1 - 1 / (d : ℝ))) ∧
            (∀ (i : Fin k) (hq : q i ≠ 0),
              Projectivization.sineDist
                (Projectivization.mk ℝ (b : EuclideanSpace ℝ (Fin (d + 1)))
                  (ne_zero_of_mem_unit_sphere b))
                (Projectivization.mk ℝ
                  (WithLp.toLp 2 ((rotMulGL (R i) (M i)).1.mulVec (fun j ↦ (q i j : ℝ))))
                  (toLp_rotMulGL_mulVec_ne_zero (R i) (M i) hq)) <
                U₂ / (‖fun j ↦ (q i j : ℝ)‖ *
                  (f ((2 : ℝ) ^ (-(l : ℤ)))) ^ ((1 : ℝ) / (d : ℝ))))}.Infinite := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hmain⟩ := complicated_proposition_uniform hd hk M
  refine ⟨U₁, U₂, hU₁, hU₂,
    fun hf_pos hf_anti ⟨C_f, hCf, ε₀, hε₀, hdouble⟩ D hD R g hnot ↦
      hmain hf_pos hf_anti hCf hε₀ hdouble D hD R g fun ⟨V, hV, ε₁, hε₁, hbound⟩ ↦
        hnot ⟨V, hV, ?_⟩⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨2 * C_f, ?_⟩; rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hε₁] with ε hε_lt hε_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hV ε hε_pos).1, abs_of_pos (hf_pos ε hε_pos)]
  exact hbound ε ⟨hε_pos, hε_lt⟩

end ComplicatedProposition

end Papers.arxiv_2303_14719

end
