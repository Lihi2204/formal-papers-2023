module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v1),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2303_14719.UnipotentShear

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Papers.arxiv_2303_14719.TorusLinearFlow

/-!
# Metrical Theory of Dense Forests from Unipotent Shears

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of the unipotent-shear
metrical visibility engine and both sharp repairs of `\label{metrical theorem'}` from Victor
Shirandami, *Dense Forests Constructed from Grids* (`arXiv:2303.14719v1`,
`main.tex`, lines 144–178), building on
`Papers.arxiv_2303_14719.UnipotentShear`.

## Main declarations

- **Right-shear repair & unconditional corollaries**:
  `metrical_theorem'_right_shear`, `metrical_theorem'_right_shear_isBigO`,
  `metrical_theorem'_dim_one`, `metrical_theorem'_upper_triangular`.
- **Unconditional left-shear repair & rotation-family witness**:
  `metrical_theorem'_left_shear`, `metrical_theorem'_left_shear_isBigO`,
  `exists_specialOrthogonal_mulVec_last_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.14719v1`, lines 144–178):
- `\label{metrical theorem'}` (lines 163–176): repaired for right-sheared grids under hyperplane
  avoidance by `metrical_theorem'_right_shear` and `metrical_theorem'_right_shear_isBigO` (holding
  unconditionally for `d = 1` in `metrical_theorem'_dim_one` and for hyperplane-preserving `M_i` in
  `metrical_theorem'_upper_triangular`), and repaired unconditionally for arbitrary
  `M : Fin k → GL_{d+1}(ℝ)` via left shears in `metrical_theorem'_left_shear` and
  `metrical_theorem'_left_shear_isBigO`.

## Formalization Notes

- **Erratum 4 (`\label{metrical theorem'}`, lines 149–176)**: See
  `Papers.arxiv_2303_14719.UnipotentShear` (`metricalTheorem'_literal_counterexample`,
  `metricalTheorem'_forall_rotations_counterexample`) and `README.md#formalization-notes` for
  the counterexamples refuting the literal right-shear statement on a set of full Lebesgue measure
  and the two sharp repairs proved here.
-/

@[expose] public section

open scoped ENNReal Matrix RealInnerProductSpace Topology
open MeasureTheory

namespace Papers.arxiv_2303_14719

local notation "Euc(" n ")" => EuclideanSpace ℝ (Fin n)
local notation "Sph(" n ")" => Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
local notation "eCLM" => Matrix.toEuclideanCLM (𝕜 := ℝ)
local notation "pMk" => Projectivization.mk ℝ
local notation "sphNe" => ne_zero_of_mem_unit_sphere

/-! ### Section 1: Private Linear-Algebraic Helpers -/

section Helpers
private lemma gl_mul_inv_one {n : ℕ} (A : GL (Fin n) ℝ) : A.1 * A⁻¹.1 = 1 := by
  change (A * A⁻¹ : GL (Fin n) ℝ).1 = 1; simp

private lemma gl_inv_mul_one {n : ℕ} (A : GL (Fin n) ℝ) : A⁻¹.1 * A.1 = 1 := by
  change (A⁻¹ * A : GL (Fin n) ℝ).1 = 1; simp

private lemma gl_nonsing_inv_eq {n : ℕ} (A : GL (Fin n) ℝ) : A.1⁻¹ = A⁻¹.1 := by
  calc A.1⁻¹ = A.1⁻¹ * (A.1 * A⁻¹.1) := by rw [gl_mul_inv_one, Matrix.mul_one]
    _ = (A.1⁻¹ * A.1) * A⁻¹.1 := (Matrix.mul_assoc _ _ _).symm
    _ = A⁻¹.1 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A.det_ne_zero), Matrix.one_mul]

private lemma gl_inv_mulVec_ne_zero {n : ℕ} (A : GL (Fin n) ℝ) {v : Euc(n)} (hv : v ≠ 0) :
    WithLp.toLp 2 (A⁻¹.1.mulVec v) ≠ 0 := fun h0 ↦ hv <| by
  have h0' : A⁻¹.1.mulVec (v : Fin n → ℝ) = 0 := funext fun r ↦ congrArg (fun z : Euc(n) ↦ z r) h0
  have hmul : A.1.mulVec (A⁻¹.1.mulVec (v : Fin n → ℝ)) = (v : Fin n → ℝ) := by
    rw [Matrix.mulVec_mulVec, gl_mul_inv_one, Matrix.one_mulVec]
  rw [h0', Matrix.mulVec_zero] at hmul; exact WithLp.ofLp_injective 2 hmul.symm

private lemma so_inv_coe_eq_transpose {n : ℕ} (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    R⁻¹.1 = R.1ᵀ := by
  have hmul : R.1ᵀ * R.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  calc R⁻¹.1 = (R.1ᵀ * R.1) * R⁻¹.1 := by rw [hmul, Matrix.one_mul]
    _ = R.1ᵀ * (R.1 * R⁻¹.1) := Matrix.mul_assoc _ _ _
    _ = R.1ᵀ := by
      rw [show R.1 * R⁻¹.1 = 1 from congrArg Subtype.val (mul_inv_cancel R), Matrix.mul_one]

private lemma toEuclideanCLE_opNorm_pos {d : ℕ} (L : Euc(d + 1) ≃L[ℝ] Euc(d + 1)) :
    0 < ‖(L : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ := by
  by_contra hle; push Not at hle
  have h0 : (L : Euc(d + 1) →L[ℝ] Euc(d + 1)) = 0 := norm_le_zero_iff.mp hle
  let e0 : Euc(d + 1) := EuclideanSpace.single (Fin.last d) 1
  have he0 : e0 ≠ 0 := fun h ↦ by
    have := congrArg (fun v : Euc(d + 1) ↦ v (Fin.last d)) h; simp [e0] at this
  exact he0 (L.injective (by simpa using congrArg (fun f : _ →L[ℝ] _ ↦ f e0) h0))

private lemma unipotentShear_opNorm_le {d : ℕ} {R : ℝ} (hR : 0 ≤ R) {x : Fin d → ℝ}
    (hx : ∀ i : Fin d, |x i| ≤ R) : ‖eCLM (unipotentShearMat x)‖ ≤ 1 + R * Real.sqrt d := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
  let diff : Euc(d + 1) := WithLp.toLp 2 ((unipotentShearMat x).mulVec v) - v
  have hdiff : ‖diff‖ ≤ R * Real.sqrt d * ‖v‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
      show (diff (Fin.last d)) ^ 2 = 0 by simp [diff, unipotentShearMat_mulVec_last], add_zero]
    have hvL : |v (Fin.last d)| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (Fin.last d)
    calc ∑ i : Fin d, (diff i.castSucc) ^ 2
        = ∑ i : Fin d, (x i * v (Fin.last d)) ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          simp [diff, unipotentShearMat_mulVec_castSucc]
      _ ≤ ∑ _i : Fin d, (R * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs, abs_mul]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hx i) hvL (abs_nonneg _) hR) 2
      _ = (d : ℝ) * (R * ‖v‖) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (R * Real.sqrt d * ‖v‖) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  calc ‖WithLp.toLp 2 ((unipotentShearMat x).mulVec v)‖ = ‖v + diff‖ := by congr 1; simp [diff]
    _ ≤ ‖v‖ + ‖diff‖ := norm_add_le v diff
    _ ≤ (1 + R * Real.sqrt d) * ‖v‖ := by linarith
end Helpers

/-! ### Section 2: Core Unified Metrical Engine on Compact Cubes -/

section UnifiedMetricalEngine
private lemma exists_mem_lineSegment_inter_matrixGrid_of_isTorusDeltaDense {d : ℕ}
    (A : GL (Fin (d + 1)) ℝ) (g a : Euc(d + 1)) (b : Sph(d + 1)) {S δ ε L : ℝ}
    (hδε : ‖eCLM A.1‖ * Real.sqrt ((d : ℝ) + 1) * δ ≤ ε)
    (hL : Real.sqrt ((d : ℝ) + 1) * S / ‖WithLp.toLp 2 (A⁻¹.1.mulVec b.1)‖ ≤ L)
    (hdense : IsTorusDeltaDense
      (linearFlowSet (‖WithLp.toLp 2 (A⁻¹.1.mulVec b.1)‖⁻¹ • WithLp.toLp 2 (A⁻¹.1.mulVec b.1))
        (Real.sqrt ((d : ℝ) + 1) * S)) δ) :
    (lineSegment a b L ∩ ⋃ f ∈ matrixGrid A.1 g, Metric.ball f ε).Nonempty := by
  let w : Euc(d + 1) := WithLp.toLp 2 (A⁻¹.1.mulVec b.1)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (gl_inv_mulVec_ne_zero A (sphNe b))
  let α : Fin (d + 1) → ℝ := A⁻¹.1.mulVec (g - a)
  obtain ⟨y, hy, hyd⟩ := (isTorusDeltaDense_iff.mp hdense) α
  obtain ⟨s, hs, rfl⟩ := mem_linearFlowSet_iff.mp hy
  obtain ⟨q, hq⟩ := exists_int_norm_sub_eq_torusSupNorm ((fun i ↦ s * (‖w‖⁻¹ • w) i) - α)
  set t : ℝ := s / ‖w‖
  have ht_abs : |t| ≤ L := by
    rw [abs_div, abs_of_pos hw_pos]
    exact (div_le_div_of_nonneg_right (abs_le.mpr hs) hw_pos.le).trans hL
  let pt : Euc(d + 1) := WithLp.toLp 2 (A.1.mulVec fun i ↦ (q i : ℝ)) + g
  refine ⟨a + t • b.1, mem_lineSegment_iff.mpr ⟨t, (abs_le.mp ht_abs).1, (abs_le.mp ht_abs).2, rfl⟩,
    Set.mem_iUnion₂.mpr ⟨pt, mem_matrixGrid_iff.mpr ⟨q, rfl⟩, ?_⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let rvec : Fin (d + 1) → ℝ := (fun i ↦ s * (‖w‖⁻¹ • w) i) - α - fun i ↦ (q i : ℝ)
  have hdiff_eq : a + t • b.1 - pt = eCLM A.1 (WithLp.toLp 2 rvec) := by
    have hrvec_eq : A⁻¹.1.mulVec (a + t • b.1 - pt) = rvec := by
      ext i
      have hpt : A⁻¹.1.mulVec pt = (fun l ↦ (q l : ℝ)) + A⁻¹.1.mulVec g := by
        change A⁻¹.1.mulVec (A.1.mulVec (fun l ↦ (q l : ℝ)) + g) = _
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, gl_inv_mul_one, Matrix.one_mulVec]
      have hlin : A⁻¹.1.mulVec (a + t • b.1 - pt) =
          A⁻¹.1.mulVec a + t • A⁻¹.1.mulVec b.1 - A⁻¹.1.mulVec pt := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul]
      have hα : α = A⁻¹.1.mulVec g - A⁻¹.1.mulVec a := by
        change A⁻¹.1.mulVec ((g : Fin (d + 1) → ℝ) - a) = _; rw [Matrix.mulVec_sub]
      rw [hlin, hpt]; simp only [rvec, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hα]
      have htw : t * (A⁻¹.1.mulVec b.1) i = s * (‖w‖⁻¹ * w i) := by dsimp [t, w]; ring
      rw [htw]; simp [PiLp.smul_apply, smul_eq_mul]; ring
    ext i; rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, ← hrvec_eq, Matrix.mulVec_mulVec,
      gl_mul_inv_one, Matrix.one_mulVec]; rfl
  rw [hdiff_eq]
  have hrvec_norm : ‖WithLp.toLp 2 rvec‖ ≤ Real.sqrt ((d : ℝ) + 1) * ‖rvec‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ i : Fin (d + 1), (rvec i) ^ 2 ≤ ∑ _i : Fin (d + 1), ‖rvec‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _)
              (by simpa [Real.norm_eq_abs] using norm_le_pi_norm rvec i) 2
      _ = ((d : ℝ) + 1) * ‖rvec‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hA_op_pos : 0 < ‖eCLM A.1‖ := by
    have := toEuclideanCLE_opNorm_pos (A.1.toEuclideanCLE A.det_ne_zero)
    rwa [Matrix.coe_toEuclideanCLE] at this
  have hnorm_lt : ‖rvec‖ < δ := by rwa [hq]
  calc ‖eCLM A.1 (WithLp.toLp 2 rvec)‖ ≤ ‖eCLM A.1‖ * ‖WithLp.toLp 2 rvec‖ := (eCLM A.1).le_opNorm _
    _ ≤ ‖eCLM A.1‖ * (Real.sqrt ((d : ℝ) + 1) * ‖rvec‖) :=
        mul_le_mul_of_nonneg_left hrvec_norm hA_op_pos.le
    _ < ‖eCLM A.1‖ * Real.sqrt ((d : ℝ) + 1) * δ := by
        rw [mul_assoc]
        exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hnorm_lt (by positivity)) hA_op_pos
    _ ≤ ε := hδε

private lemma lineSegment_inter_of_sineDist_lt {n : ℕ} {F : Set (Euc(n))} {a : Euc(n)}
    {b b' : Sph(n)} {L ε₁ ε₂ η : ℝ} (hL : 0 ≤ L)
    (hsd : (pMk b.1 (sphNe b)).sineDist (pMk b'.1 (sphNe b')) < η)
    (hε : ε₁ + Real.sqrt 2 * L * η ≤ ε₂)
    (hne : (lineSegment a b' L ∩ ⋃ f ∈ F, Metric.ball f ε₁).Nonempty) :
    (lineSegment a b L ∩ ⋃ f ∈ F, Metric.ball f ε₂).Nonempty := by
  obtain ⟨_, hxL, hxB⟩ := hne; rcases mem_lineSegment_iff.mp hxL with ⟨t, hlo, hhi, rfl⟩
  obtain ⟨f, hf, hball⟩ := Set.mem_iUnion₂.mp hxB; rw [Metric.mem_ball] at hball
  let s : ℝ := if 0 ≤ ⟪b.1, b'.1⟫ then 1 else -1
  have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
  have hsb_ne : s • b.1 ≠ 0 := smul_ne_zero (by dsimp [s]; split_ifs <;> norm_num) (sphNe b)
  have hsb_norm : ‖s • b.1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hs_abs, norm_eq_of_mem_sphere b, mul_one]
  have hsb_inn : 0 ≤ ⟪s • b.1, b'.1⟫ := by
    rw [real_inner_smul_left]; dsimp [s]; split_ifs <;> linarith
  have hdiff_le : ‖s • b.1 - b'.1‖ ≤ Real.sqrt 2 * η := by
    have h1 := Projectivization.norm_sub_le_sqrt_two_mul_sineDist hsb_ne (sphNe b') hsb_norm
      (norm_eq_of_mem_sphere b') hsb_inn
    have hmk : pMk (s • b.1) hsb_ne = pMk b.1 (sphNe b) :=
      (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨s, rfl⟩
    rw [hmk] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hsd.le (Real.sqrt_nonneg 2))
  have hst_abs : |t * s| ≤ L := by rw [abs_mul, hs_abs, mul_one]; exact abs_le.mpr ⟨hlo, hhi⟩
  refine ⟨a + (t * s) • b.1,
    mem_lineSegment_iff.mpr ⟨t * s, (abs_le.mp hst_abs).1, (abs_le.mp hst_abs).2, rfl⟩,
    Set.mem_iUnion₂.mpr ⟨f, hf, ?_⟩⟩
  rw [Metric.mem_ball]
  have hdist1 : dist (a + (t * s) • b.1) (a + t • b'.1) ≤ Real.sqrt 2 * L * η := by
    rw [dist_eq_norm, show a + (t * s) • b.1 - (a + t • b'.1) = t • (s • b.1 - b'.1) by
      rw [smul_sub, smul_smul]; abel, norm_smul, Real.norm_eq_abs]
    calc |t| * ‖s • b.1 - b'.1‖ ≤ L * (Real.sqrt 2 * η) :=
          mul_le_mul (abs_le.mpr ⟨hlo, hhi⟩) hdiff_le (norm_nonneg _) hL
      _ = Real.sqrt 2 * L * η := by ring
  exact (dist_triangle _ (a + t • b'.1) f).trans_lt (by linarith)

private lemma exists_visibility_of_dyadic {d : ℕ} {α : ℝ} (hα : 0 < α) {L₀ : ℕ}
    {F : Set (Euc(d + 1))}
    (hdyadic : ∀ l : ℕ, L₀ ≤ l → ∀ (a : Euc(d + 1)) (b : Sph(d + 1)),
      (lineSegment a b ((2 : ℝ) ^ ((l : ℝ) * α)) ∩
        ⋃ f ∈ F, Metric.ball f ((2 : ℝ) ^ (-(l : ℝ)))).Nonempty) :
    ∃ V : ℝ → ℝ, IsVisibilityFunction F V ∧
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ (2 : ℝ) ^ (1 + α) * ε ^ (-α) := by
  set ε₀ : ℝ := (2 : ℝ) ^ (-(L₀ : ℝ)); let fl (l : ℕ) : ℝ := (2 : ℝ) ^ ((l : ℝ) * α)
  let V : ℝ → ℝ := fun ε ↦ if ε < ε₀ then 2 * fl (⌈Real.logb 2 (1 / ε)⌉₊) else 2 * fl L₀
  refine ⟨V, fun ε hε ↦ ?_, ε₀, Real.rpow_pos_of_pos two_pos _, fun ε hε ↦ ?_⟩
  · by_cases hlt : ε < ε₀
    · simp only [V, hlt, ↓reduceIte]; set l : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊
      have hL₀_le_l : L₀ ≤ l := by
        have hlog : (L₀ : ℝ) < Real.logb 2 (1 / ε) := by
          rw [Real.lt_logb_iff_rpow_lt one_lt_two (one_div_pos.mpr hε), lt_div_iff₀ hε,
            ← lt_div_iff₀' (Real.rpow_pos_of_pos two_pos (L₀ : ℝ))]
          rwa [one_div, ← Real.rpow_neg two_pos.le]
        exact_mod_cast hlog.le.trans (Nat.le_ceil _)
      have h2l_le : (2 : ℝ) ^ (-(l : ℝ)) ≤ ε := by
        have h2 : 1 / ε ≤ (2 : ℝ) ^ (l : ℝ) :=
          (Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.mpr hε)).mp (Nat.le_ceil _)
        rwa [Real.rpow_neg two_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos two_pos _) hε, ← one_div]
      refine ⟨mul_pos two_pos (Real.rpow_pos_of_pos two_pos _), fun a b ↦ ?_⟩
      rw [mul_div_cancel_left₀ _ two_ne_zero]; obtain ⟨z, hzL, hzB⟩ := hdyadic l hL₀_le_l a b
      obtain ⟨f, hf, hbf⟩ := Set.mem_iUnion₂.mp hzB
      exact ⟨z, hzL, Set.mem_iUnion₂.mpr ⟨f, hf, Metric.ball_subset_ball h2l_le hbf⟩⟩
    · simp only [V, hlt, ↓reduceIte]
      refine ⟨mul_pos two_pos (Real.rpow_pos_of_pos two_pos _), fun a b ↦ ?_⟩
      rw [mul_div_cancel_left₀ _ two_ne_zero]; obtain ⟨z, hzL, hzB⟩ := hdyadic L₀ le_rfl a b
      obtain ⟨f, hf, hbf⟩ := Set.mem_iUnion₂.mp hzB
      exact ⟨z, hzL, Set.mem_iUnion₂.mpr ⟨f, hf, Metric.ball_subset_ball (not_lt.mp hlt) hbf⟩⟩
  · simp only [V, hε.2, ↓reduceIte]; set l : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊
    have hlog_pos : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg one_lt_two ((one_le_div hε.1).mpr <|
      hε.2.le.trans (Real.rpow_le_one_of_one_le_of_nonpos
        one_le_two (neg_nonpos.mpr (Nat.cast_nonneg L₀))))
    have hl_lt : (l : ℝ) < Real.logb 2 (1 / ε) + 1 := Nat.ceil_lt_add_one hlog_pos
    calc 2 * fl l = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((l : ℝ) * α) := by simp [fl]
      _ = (2 : ℝ) ^ (1 + (l : ℝ) * α) := (Real.rpow_add two_pos _ _).symm
      _ ≤ (2 : ℝ) ^ (1 + (Real.logb 2 (1 / ε) + 1) * α) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
      _ = (2 : ℝ) ^ (1 + α) * (2 : ℝ) ^ (Real.logb 2 (1 / ε) * α) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
      _ = (2 : ℝ) ^ (1 + α) * ε ^ (-α) := by
          congr 1; rw [Real.rpow_mul two_pos.le,
            Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hε.1),
            one_div, Real.inv_rpow hε.1.le, Real.rpow_neg hε.1.le]

private lemma torusDeltaDense_of_no_small_sineDist {d : ℕ} (hd : 1 ≤ d)
    (A B : GL (Fin (d + 1)) ℝ) (xi : Fin d → ℝ) (b' : Sph(d + 1)) {G_op fl_l : ℝ}
    (hG_op_pos : 0 < G_op) (hfl_pos : 0 < fl_l) {l : ℕ} {w : Euc(d + 1)}
    (hw_eq : w = WithLp.toLp 2 ((A * unipotentShearGL xi * B)⁻¹.1.mulVec b'.1))
    (hw_pos : 0 < ‖w‖) (hG_le : ‖eCLM (A * unipotentShearGL xi * B).1‖ ≤ G_op)
    (hGinv_le : ‖eCLM (A * unipotentShearGL xi * B)⁻¹.1‖ ≤ G_op)
    {S_nat : ℕ} (hS_gt : ((d : ℝ) + 1) ^ ((d : ℝ) / 2) < (S_nat : ℝ))
    (hS_lo : fl_l / (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ≤ (S_nat : ℝ))
    (hS_hi : (S_nat : ℝ) ≤ fl_l * (G_op / Real.sqrt ((d : ℝ) + 1)))
    (hno : ∀ q : Fin (d + 1) → ℤ, q ≠ 0 → ‖fun r ↦ (q r : ℝ)‖ <
        (2 * G_op * Real.sqrt ((d : ℝ) + 1) *
          (G_op / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))) *
          (2 : ℝ) ^ (l : ℝ) * fl_l ^ (1 - 1 / (d : ℝ)) →
      ∀ hG : WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec
          (WithLp.toLp 2 (B.1.mulVec fun r ↦ (q r : ℝ)))) ≠ 0,
        ¬ (pMk b'.1 (sphNe b')).sineDist (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec
            (WithLp.toLp 2 (B.1.mulVec fun r ↦ (q r : ℝ))))) hG) <
          (G_op ^ 2 * ((d : ℝ) + 1) * (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ))) *
            ‖fun r ↦ (q r : ℝ)‖⁻¹ * fl_l ^ (-(1 : ℝ) / (d : ℝ))) :
    let u : Sph(d + 1) := ⟨‖w‖⁻¹ • w, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hw_pos.ne']⟩
    IsTorusDeltaDense (linearFlowSet u.1 (Real.sqrt ((d : ℝ) + 1) * (S_nat : ℝ)))
      ((2 : ℝ) ^ (-(l : ℝ)) / (2 * G_op * Real.sqrt ((d : ℝ) + 1))) := by
  intro u; by_contra hnot_dense
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  set G := A * unipotentShearGL xi * B
  set δ_l := (2 : ℝ) ^ (-(l : ℝ)) / (2 * G_op * Real.sqrt ((d : ℝ) + 1))
  obtain ⟨q, hqE_ne, hq_ne, hq_norm, hq_sd⟩ :=
    exists_int_vec_of_not_isTorusDeltaDense_linearFlowSet hd (by positivity) u hS_gt hnot_dense
  have hq_norm_Kl : ‖fun r ↦ (q r : ℝ)‖ < (2 * G_op * Real.sqrt ((d : ℝ) + 1) *
      (G_op / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))) *
        (2 : ℝ) ^ (l : ℝ) * fl_l ^ (1 - 1 / (d : ℝ)) := by
    have hexp : 0 ≤ 1 - 1 / (d : ℝ) := by rw [sub_nonneg, div_le_one hd_pos]; exact_mod_cast hd
    calc ‖fun r ↦ (q r : ℝ)‖ < (S_nat : ℝ) ^ (1 - 1 / (d : ℝ)) / δ_l := hq_norm
      _ ≤ (fl_l * (G_op / Real.sqrt ((d : ℝ) + 1))) ^ (1 - 1 / (d : ℝ)) / δ_l := by gcongr
      _ = _ := by
          rw [Real.mul_rpow hfl_pos.le (by positivity), show δ_l =
            (2 : ℝ) ^ (-(l : ℝ)) / (2 * G_op * Real.sqrt ((d : ℝ) + 1)) from rfl,
            Real.rpow_neg two_pos.le]
          field_simp [(Real.rpow_pos_of_pos two_pos (l : ℝ)).ne', hG_op_pos.ne', hsq_pos.ne']
  let LG : Euc(d + 1) ≃L[ℝ] Euc(d + 1) := G.1.toEuclideanCLE G.det_ne_zero
  have hLu_eq : LG u.1 = ‖w‖⁻¹ • b'.1 := by
    ext r; dsimp only [u]; rw [Matrix.toEuclideanCLE_apply, Matrix.toLpLin_apply, hw_eq]
    change (G.1.mulVec (‖WithLp.toLp 2 (G⁻¹.1.mulVec b'.1)‖⁻¹ • G⁻¹.1.mulVec b'.1)) r =
      ‖WithLp.toLp 2 (G⁻¹.1.mulVec b'.1)‖⁻¹ * b'.1 r
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, gl_mul_inv_one,
      Matrix.one_mulVec]
  let pVec : Euc(d + 1) := WithLp.toLp 2 (B.1.mulVec fun r ↦ (q r : ℝ))
  have hGq_eq : LG (WithLp.toLp 2 fun r ↦ (q r : ℝ)) =
      WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec pVec) := by
    ext r; rw [Matrix.toEuclideanCLE_apply]
    change ((A.1 * unipotentShearMat xi * B.1).mulVec fun s ↦ (q s : ℝ)) r =
      ((A.1 * unipotentShearMat xi).mulVec (B.1.mulVec fun s ↦ (q s : ℝ))) r
    rw [Matrix.mulVec_mulVec]
  have hGq_ne : WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec pVec) ≠ 0 := by
    rw [← hGq_eq]; exact map_zero LG.toLinearMap ▸ LG.injective.ne hqE_ne
  have hmap := Projectivization.sineDist_map_le_opNorm_mul_opNorm_inv LG
    (pMk u.1 (sphNe u)) (pMk (WithLp.toLp 2 fun r ↦ (q r : ℝ)) hqE_ne)
  rw [show (Projectivization.map LG.toLinearMap LG.injective (pMk u.1 (sphNe u))).sineDist
        (Projectivization.map LG.toLinearMap LG.injective
          (pMk (WithLp.toLp 2 fun r ↦ (q r : ℝ)) hqE_ne)) =
      (pMk b'.1 (sphNe b')).sineDist
        (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec pVec)) hGq_ne) by
    simp only [Projectivization.map_mk]; congr 1
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨‖w‖⁻¹, hLu_eq.symm⟩
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa using hGq_eq.symm⟩] at hmap
  have hLG_op : ‖(LG : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ ≤ G_op := by
    simpa [LG, Matrix.coe_toEuclideanCLE] using hG_le
  have hLGsymm_op : ‖(LG.symm : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ ≤ G_op := by
    have hsymm : (LG.symm : Euc(d + 1) →L[ℝ] Euc(d + 1)) = eCLM G⁻¹.1 := by
      ext v r; change (LG.symm v) r = _
      rw [Matrix.toEuclideanCLE_symm_apply, gl_nonsing_inv_eq]; rfl
    rw [hsymm]; exact hGinv_le
  have hq_norm_pos : 0 < ‖fun r ↦ (q r : ℝ)‖ := by
    rw [norm_pos_iff]; intro h0; apply hq_ne; ext r
    have hr : (q r : ℝ) = 0 := congrFun h0 r; exact_mod_cast hr
  have hsd_lt : (pMk b'.1 (sphNe b')).sineDist
      (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec pVec)) hGq_ne) <
      (G_op ^ 2 * ((d : ℝ) + 1) * (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ))) *
        ‖fun r ↦ (q r : ℝ)‖⁻¹ * fl_l ^ (-(1 : ℝ) / (d : ℝ)) := by
    have hprod_le : ‖(LG : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ *
        ‖(LG.symm : Euc(d + 1) →L[ℝ] Euc(d + 1))‖ ≤ G_op ^ 2 := by
      rw [sq]; exact mul_le_mul hLG_op hLGsymm_op (norm_nonneg _) hG_op_pos.le
    calc _ ≤ G_op ^ 2 * (pMk u.1 (sphNe u)).sineDist
            (pMk (WithLp.toLp 2 fun r ↦ (q r : ℝ)) hqE_ne) :=
          hmap.trans (mul_le_mul_of_nonneg_right hprod_le (Projectivization.sineDist_nonneg _ _))
      _ < G_op ^ 2 *
            (((d : ℝ) + 1) / (‖fun r ↦ (q r : ℝ)‖ * (S_nat : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) :=
          mul_lt_mul_of_pos_left hq_sd (by positivity)
      _ ≤ G_op ^ 2 * (((d : ℝ) + 1) / (‖fun r ↦ (q r : ℝ)‖ *
            (fl_l / (2 * G_op * Real.sqrt ((d : ℝ) + 1))) ^ ((1 : ℝ) / (d : ℝ)))) := by
          have hS_rpow := Real.rpow_le_rpow (by positivity) hS_lo
            (show 0 ≤ (1 : ℝ) / (d : ℝ) by positivity); gcongr
      _ = _ := by
          rw [Real.div_rpow hfl_pos.le (by positivity), neg_div, Real.rpow_neg hfl_pos.le]
          field_simp [hq_norm_pos.ne', (Real.rpow_pos_of_pos hfl_pos ((1 : ℝ) / (d : ℝ))).ne',
            (Real.rpow_pos_of_pos (show (0 : ℝ) < 2 * G_op * Real.sqrt ((d : ℝ) + 1) by
              positivity) ((1 : ℝ) / (d : ℝ))).ne']
  exact hno q hq_ne hq_norm_Kl hGq_ne hsd_lt

private lemma dyadic_grid_hit_of_no_small_sineDist {d : ℕ} (hd : 1 ≤ d)
    (A B : GL (Fin (d + 1)) ℝ) (xi : Fin d → ℝ) (g a : Euc(d + 1)) (b' : Sph(d + 1))
    {G_op fl_l : ℝ} (hG_op_pos : 0 < G_op) (hfl_pos : 0 < fl_l) {l : ℕ}
    (hG_le : ‖eCLM (A * unipotentShearGL xi * B).1‖ ≤ G_op)
    (hGinv_le : ‖eCLM (A * unipotentShearGL xi * B)⁻¹.1‖ ≤ G_op)
    (hfl_big :
      max 2 (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) * (G_op * Real.sqrt ((d : ℝ) + 1)) < fl_l)
    (hno : ∀ q : Fin (d + 1) → ℤ, q ≠ 0 → ‖fun r ↦ (q r : ℝ)‖ <
        (2 * G_op * Real.sqrt ((d : ℝ) + 1) *
          (G_op / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))) *
          (2 : ℝ) ^ (l : ℝ) * fl_l ^ (1 - 1 / (d : ℝ)) →
      ∀ hG : WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec
          (WithLp.toLp 2 (B.1.mulVec fun r ↦ (q r : ℝ)))) ≠ 0,
        ¬ (pMk b'.1 (sphNe b')).sineDist (pMk (WithLp.toLp 2 ((A.1 * unipotentShearMat xi).mulVec
            (WithLp.toLp 2 (B.1.mulVec fun r ↦ (q r : ℝ))))) hG) <
          (G_op ^ 2 * ((d : ℝ) + 1) * (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ))) *
            ‖fun r ↦ (q r : ℝ)‖⁻¹ * fl_l ^ (-(1 : ℝ) / (d : ℝ))) :
    (lineSegment a b' fl_l ∩
      ⋃ f ∈ matrixGrid (A * unipotentShearGL xi * B).1 g,
        Metric.ball f ((2 : ℝ) ^ (-(l : ℝ)) / 2)).Nonempty := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  set G : GL (Fin (d + 1)) ℝ := A * unipotentShearGL xi * B
  let w : Euc(d + 1) := WithLp.toLp 2 (G⁻¹.1.mulVec b'.1)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (gl_inv_mulVec_ne_zero G (sphNe b'))
  have hw_le : ‖w‖ ≤ G_op := by
    have h1 := (eCLM G⁻¹.1).le_opNorm b'.1
    rw [norm_eq_of_mem_sphere b', mul_one, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply] at h1
    exact h1.trans hGinv_le
  have hw_ge : G_op⁻¹ ≤ ‖w‖ := by
    have h1 : (1 : ℝ) = ‖eCLM G.1 w‖ := by
      rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
      have hGw : WithLp.toLp 2 (G.1.mulVec w) = b'.1 := by
        ext r; change (G.1.mulVec (G⁻¹.1.mulVec b'.1)) r = b'.1 r
        rw [Matrix.mulVec_mulVec, gl_mul_inv_one, Matrix.one_mulVec]
      rw [hGw, norm_eq_of_mem_sphere b']
    have h2 := ((eCLM G.1).le_opNorm w).trans (mul_le_mul_of_nonneg_right hG_le (norm_nonneg w))
    rw [inv_le_iff_one_le_mul₀' hG_op_pos]; linarith
  set S_real : ℝ := fl_l * ‖w‖ / Real.sqrt ((d : ℝ) + 1); set S_nat : ℕ := ⌊S_real⌋₊
  have hS_real_lb : fl_l / (G_op * Real.sqrt ((d : ℝ) + 1)) ≤ S_real := by
    dsimp [S_real]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 1 ≤ G_op * ‖w‖ := (inv_le_iff_one_le_mul₀' hG_op_pos).mp hw_ge
    nlinarith [mul_pos hfl_pos hsq_pos]
  have hS_real_ge : max 2 (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) ≤ S_real :=
    ((lt_div_iff₀ (by positivity)).mpr hfl_big).le.trans hS_real_lb
  have hS_nat_gt : ((d : ℝ) + 1) ^ ((d : ℝ) / 2) < (S_nat : ℝ) := by
    have := Nat.lt_floor_add_one S_real
    have := le_max_right (2 : ℝ) (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2); linarith
  have hS_nat_le : (S_nat : ℝ) ≤ S_real := Nat.floor_le (by positivity)
  have hS_lower : fl_l / (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ≤ (S_nat : ℝ) := by
    rw [show fl_l / (2 * G_op * Real.sqrt ((d : ℝ) + 1)) =
      (fl_l / (G_op * Real.sqrt ((d : ℝ) + 1))) / 2 by ring]
    linarith [Nat.lt_floor_add_one S_real, (le_max_left (2 : ℝ) _).trans hS_real_ge]
  have hS_top : (S_nat : ℝ) ≤ fl_l * (G_op / Real.sqrt ((d : ℝ) + 1)) :=
    hS_nat_le.trans <| by dsimp [S_real]; rw [mul_div_assoc]; gcongr
  have hdense := torusDeltaDense_of_no_small_sineDist hd A B xi b' hG_op_pos hfl_pos rfl hw_pos
    hG_le hGinv_le hS_nat_gt hS_lower hS_top hno
  set δ_l : ℝ := (2 : ℝ) ^ (-(l : ℝ)) / (2 * G_op * Real.sqrt ((d : ℝ) + 1))
  have hδε : ‖eCLM G.1‖ * Real.sqrt ((d : ℝ) + 1) * δ_l ≤ (2 : ℝ) ^ (-(l : ℝ)) / 2 := by
    dsimp [δ_l]
    rw [show ‖eCLM G.1‖ * Real.sqrt ((d : ℝ) + 1) *
        ((2 : ℝ) ^ (-(l : ℝ)) / (2 * G_op * Real.sqrt ((d : ℝ) + 1))) =
        (‖eCLM G.1‖ / G_op) * ((2 : ℝ) ^ (-(l : ℝ)) / 2) by field_simp [hG_op_pos.ne', hsq_pos.ne']]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hG_op_pos).mpr hG_le)
      (by positivity)).trans_eq (one_mul _)
  have hL : Real.sqrt ((d : ℝ) + 1) * (S_nat : ℝ) / ‖w‖ ≤ fl_l := by
    rw [div_le_iff₀ hw_pos]
    exact (mul_le_mul_of_nonneg_left hS_nat_le hsq_pos.le).trans_eq <| by
      dsimp [S_real]; field_simp [hsq_pos.ne']
  exact exists_mem_lineSegment_inter_matrixGrid_of_isTorusDeltaDense G g a b' hδε hL hdense

private lemma exists_uniform_opNorm_bound {d k : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ) :
    ∃ G_op > 0, ∀ (j : Fin (d + 1)) (i : Fin k) (xi : Fin d → ℝ), (∀ r, |xi r| ≤ R) →
      ‖eCLM (A j i * unipotentShearGL xi * B j i).1‖ ≤ G_op ∧
      ‖eCLM (A j i * unipotentShearGL xi * B j i)⁻¹.1‖ ≤ G_op := by
  let M_op : ℝ := 1 + ∑ p : Fin (d + 1) × Fin k,
    (‖eCLM (A p.1 p.2).1‖ + ‖eCLM (A p.1 p.2)⁻¹.1‖ + ‖eCLM (B p.1 p.2).1‖ + ‖eCLM (B p.1 p.2)⁻¹.1‖)
  have hM1 : 1 ≤ M_op := by
    have : 0 ≤ ∑ p : Fin (d + 1) × Fin k, (‖eCLM (A p.1 p.2).1‖ + ‖eCLM (A p.1 p.2)⁻¹.1‖ +
        ‖eCLM (B p.1 p.2).1‖ + ‖eCLM (B p.1 p.2)⁻¹.1‖) := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  set T_op : ℝ := 1 + R * Real.sqrt d
  refine ⟨M_op ^ 2 * T_op, by positivity, fun j i xi hxi ↦ ?_⟩
  have ht : ‖eCLM (A j i).1‖ + ‖eCLM (A j i)⁻¹.1‖ +
      ‖eCLM (B j i).1‖ + ‖eCLM (B j i)⁻¹.1‖ ≤ M_op := by
    have := Finset.single_le_sum (f := fun p : Fin (d + 1) × Fin k ↦ ‖eCLM (A p.1 p.2).1‖ +
      ‖eCLM (A p.1 p.2)⁻¹.1‖ + ‖eCLM (B p.1 p.2).1‖ + ‖eCLM (B p.1 p.2)⁻¹.1‖)
      (fun _ _ ↦ by positivity) (Finset.mem_univ (j, i))
    linarith
  have ha0 := norm_nonneg (eCLM (A j i).1); have hai0 := norm_nonneg (eCLM (A j i)⁻¹.1)
  have hb0 := norm_nonneg (eCLM (B j i).1); have hbi0 := norm_nonneg (eCLM (B j i)⁻¹.1)
  have hA : ‖eCLM (A j i).1‖ ≤ M_op := by linarith
  have hAi : ‖eCLM (A j i)⁻¹.1‖ ≤ M_op := by linarith
  have hB : ‖eCLM (B j i).1‖ ≤ M_op := by linarith
  have hBi : ‖eCLM (B j i)⁻¹.1‖ ≤ M_op := by linarith
  constructor
  · change ‖eCLM ((A j i).1 * unipotentShearMat xi * (B j i).1)‖ ≤ _; rw [map_mul, map_mul]
    calc _ ≤ ‖eCLM (A j i).1‖ * ‖eCLM (unipotentShearMat xi)‖ * ‖eCLM (B j i).1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ M_op * T_op * M_op := by gcongr; exact unipotentShear_opNorm_le hR hxi
      _ = M_op ^ 2 * T_op := by ring
  · have hinv : (A j i * unipotentShearGL xi * B j i)⁻¹.1 =
        (B j i)⁻¹.1 * unipotentShearMat (-xi) * (A j i)⁻¹.1 := by
      rw [mul_inv_rev, mul_inv_rev, unipotentShearGL_inv, mul_assoc]; rfl
    rw [hinv, map_mul, map_mul]
    calc _ ≤ ‖eCLM (B j i)⁻¹.1‖ * ‖eCLM (unipotentShearMat (-xi))‖ * ‖eCLM (A j i)⁻¹.1‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ M_op * T_op * M_op := by gcongr; exact unipotentShear_opNorm_le hR fun r ↦ by simp [hxi r]
      _ = M_op ^ 2 * T_op := by ring

private def unipotentBadCoord {d k : ℕ} (R : ℝ)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (j_choice : Sph(d + 1) → Fin k → Fin (d + 1))
    (η : ℝ) (b : Sph(d + 1)) (i : Fin k) (q : Fin (d + 1) → ℤ) : Set (Fin d → ℝ) :=
  {xi : Fin d → ℝ | (∀ r : Fin d, xi r ∈ Set.Icc (-R) R) ∧
    ∃ hG : WithLp.toLp 2 (((A (j_choice b i) i).1 * unipotentShearMat xi).mulVec
        (WithLp.toLp 2 ((B (j_choice b i) i).1.mulVec fun r ↦ (q r : ℝ)))) ≠ 0,
      (pMk b.1 (sphNe b)).sineDist (pMk (WithLp.toLp 2
        (((A (j_choice b i) i).1 * unipotentShearMat xi).mulVec
          (WithLp.toLp 2 ((B (j_choice b i) i).1.mulVec fun r ↦ (q r : ℝ))))) hG) < η}

private noncomputable def unipotentBadSet {d k : ℕ} (R : ℝ)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (D : ℕ → Finset (Sph(d + 1))) (j_choice : Sph(d + 1) → Fin k → Fin (d + 1))
    (Kl : ℕ → ℝ) (ηl : ℕ → (Fin (d + 1) → ℤ) → ℝ) (l₀ l : ℕ) :
    Set (Fin k → Fin d → ℝ) :=
  if l < l₀ then ∅
  else ⋃ b ∈ D l, Set.pi Set.univ fun i : Fin k ↦
    ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q

private lemma metrical_unipotent_cube_bad_sub {d k : ℕ} (hd : 1 ≤ d) {α R G_op : ℝ}
    (hα_pos : 0 < α) (hG_op_pos : 0 < G_op)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (hG_norm : ∀ (j : Fin (d + 1)) (i : Fin k) (xi : Fin d → ℝ), (∀ r, |xi r| ≤ R) →
      ‖eCLM (A j i * unipotentShearGL xi * B j i).1‖ ≤ G_op ∧
      ‖eCLM (A j i * unipotentShearGL xi * B j i)⁻¹.1‖ ≤ G_op)
    {D : ℕ → Finset (Sph(d + 1))}
    (hD_cov : ∀ l : ℕ, (Set.univ : Set (Sph(d + 1))) ⊆
      ⋃ b ∈ D l, Metric.biSphericalCap b ((2 : ℝ) ^ (-(l : ℝ)) / (4 * (2 : ℝ) ^ ((l : ℝ) * α))))
    (j_choice : Sph(d + 1) → Fin k → Fin (d + 1)) {l₀ : ℕ}
    (hl₀ : ∀ l ≥ l₀, max 2 (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) *
      (G_op * Real.sqrt ((d : ℝ) + 1)) < (2 : ℝ) ^ ((l : ℝ) * α)) :
    let fl (l : ℕ) := (2 : ℝ) ^ ((l : ℝ) * α)
    let Kl (l : ℕ) := (2 * G_op * Real.sqrt ((d : ℝ) + 1) *
      (G_op / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))) * (2 : ℝ) ^ (l : ℝ) *
      (fl l) ^ (1 - 1 / (d : ℝ))
    let ηl (l : ℕ) (q : Fin (d + 1) → ℤ) :=
      (G_op ^ 2 * ((d : ℝ) + 1) * (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ))) *
        ‖fun r ↦ (q r : ℝ)‖⁻¹ * (fl l) ^ (-(1 : ℝ) / (d : ℝ))
    {x : Fin k → Fin d → ℝ | (∀ i r, x i r ∈ Set.Icc (-R) R) ∧
      ¬ ∀ g : Fin (d + 1) → Fin k → Euc(d + 1), ∃ V : ℝ → ℝ,
          IsVisibilityFunction (⋃ j : Fin (d + 1), ⋃ i : Fin k,
            matrixGrid ((A j i * unipotentShearGL (x i) * B j i).1) (g j i)) V ∧
          ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ (2 : ℝ) ^ (1 + α) * ε ^ (-α)} ⊆
      Filter.limsup (unipotentBadSet R A B D j_choice Kl ηl l₀) Filter.atTop := by
  have _ : Nonempty (Fin 1) := ⟨0⟩
  intro fl Kl ηl x ⟨hx_cube, hx_fail⟩
  let E := unipotentBadSet R A B D j_choice Kl ηl l₀
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine Set.mem_iInter.mpr fun N ↦ by_contra fun hnone ↦ ?_
  have hnone' : ∀ l : ℕ, N ≤ l → x ∉ E l := fun l hl hxl ↦
    hnone (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion.mpr ⟨hl, hxl⟩⟩)
  apply hx_fail; intro g
  refine exists_visibility_of_dyadic hα_pos (L₀ := max N l₀) fun l hl a b ↦ ?_
  have hl_l0 : l₀ ≤ l := (le_max_right N l₀).trans hl
  have hx_notE : x ∉ E l := hnone' l ((le_max_left N l₀).trans hl)
  rw [show E l = ⋃ b ∈ D l, Set.pi Set.univ fun i : Fin k ↦
      ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q from
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hl_l0)] at hx_notE
  obtain ⟨b', hb'D, hb'cap⟩ := Set.mem_iUnion₂.mp (hD_cov l (Set.mem_univ b))
  have hnot_pi : x ∉ Set.pi Set.univ fun i : Fin k ↦
      ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b' i q :=
    fun hpi ↦ hx_notE (Set.mem_iUnion₂.mpr ⟨b', hb'D, hpi⟩)
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hnot_pi
  obtain ⟨i, hi_not⟩ := hnot_pi; set j : Fin (d + 1) := j_choice b' i
  obtain ⟨hG_le, hGinv_le⟩ := hG_norm j i (x i) fun r ↦ abs_le.mpr (hx_cube i r)
  have hno : ∀ q : Fin (d + 1) → ℤ, q ≠ 0 → ‖fun r ↦ (q r : ℝ)‖ < Kl l →
      ∀ hG : WithLp.toLp 2 (((A j i).1 * unipotentShearMat (x i)).mulVec
          (WithLp.toLp 2 ((B j i).1.mulVec fun r ↦ (q r : ℝ)))) ≠ 0,
        ¬ (pMk b'.1 (sphNe b')).sineDist (pMk (WithLp.toLp 2
            (((A j i).1 * unipotentShearMat (x i)).mulVec
              (WithLp.toLp 2 ((B j i).1.mulVec fun r ↦ (q r : ℝ))))) hG) < ηl l q :=
    fun q hq_ne hq_Kl hG hsd ↦ hi_not <| Set.mem_iUnion₂.mpr
      ⟨q, mem_intShellFinset_iff.mpr ⟨hq_ne, hq_Kl⟩, fun r ↦ hx_cube i r, hG, hsd⟩
  obtain ⟨z, hzL, hzB⟩ := dyadic_grid_hit_of_no_small_sineDist hd (A j i) (B j i) (x i)
    (g j i) a b' hG_op_pos (Real.rpow_pos_of_pos two_pos _) hG_le hGinv_le (hl₀ l hl_l0) hno
  obtain ⟨f, hf, hbf⟩ := Set.mem_iUnion₂.mp hzB
  have hε_pert : (2 : ℝ) ^ (-(l : ℝ)) / 2 + Real.sqrt 2 * fl l *
      ((2 : ℝ) ^ (-(l : ℝ)) / (4 * fl l)) ≤ (2 : ℝ) ^ (-(l : ℝ)) := by
    have hsqrt2 : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    have hfl_ne : fl l ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    have hrad_mul : fl l * ((2 : ℝ) ^ (-(l : ℝ)) / (4 * fl l)) = (2 : ℝ) ^ (-(l : ℝ)) / 4 := by
      field_simp [hfl_ne]
    rw [mul_assoc, hrad_mul]; nlinarith [Real.rpow_pos_of_pos two_pos (-(l : ℝ))]
  exact lineSegment_inter_of_sineDist_lt (Real.rpow_pos_of_pos two_pos _).le
    (Metric.mem_biSphericalCap_iff.mp hb'cap) hε_pert
    ⟨z, hzL, Set.mem_iUnion₂.mpr ⟨f, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, hf⟩⟩, hbf⟩⟩

private lemma metrical_unipotent_cube_meas_le {d k : ℕ} (hd : 1 ≤ d) {α R U₁ U₂ C_unif β : ℝ}
    (hU₁_nonneg : 0 ≤ U₁) (hU₂_nonneg : 0 ≤ U₂) (hC_unif_pos : 0 < C_unif)
    (hβ_eq : β = ((d : ℝ) + (k : ℝ)) + ((d : ℝ) - (k : ℝ) / (d : ℝ)) * α)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ) {D : ℕ → Finset (Sph(d + 1))}
    (hD_card : ∀ l : ℕ, ((D l).card : ℝ) ≤ ((d : ℝ) + 1) *
      (3 * Real.sqrt ((d : ℝ) + 1) /
        ((2 : ℝ) ^ (-(l : ℝ)) / (4 * (2 : ℝ) ^ ((l : ℝ) * α)))) ^ d)
    (j_choice : Sph(d + 1) → Fin k → Fin (d + 1))
    (hC_ji_bound : ∀ (b : Sph(d + 1)) (i : Fin k) (q : Fin (d + 1) → ℤ) (η : ℝ),
      0 ≤ η → volume (unipotentBadCoord R A B j_choice η b i q) ≤
        ENNReal.ofReal (C_unif * η ^ d))
    (l₀ l : ℕ) :
    let fl (m : ℕ) := (2 : ℝ) ^ ((m : ℝ) * α)
    let Kl (m : ℕ) := U₁ * (2 : ℝ) ^ (m : ℝ) * (fl m) ^ (1 - 1 / (d : ℝ))
    let ηl (m : ℕ) (q : Fin (d + 1) → ℤ) :=
      U₂ * ‖fun r ↦ (q r : ℝ)‖⁻¹ * (fl m) ^ (-(1 : ℝ) / (d : ℝ))
    volume (unipotentBadSet R A B D j_choice Kl ηl l₀ l) ≤
      ENNReal.ofReal (((d : ℝ) + 1) * (12 * Real.sqrt ((d : ℝ) + 1)) ^ d *
        (C_unif * U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁)) ^ k * ((2 : ℝ) ^ β) ^ l) := by
  intro fl Kl ηl
  set E := unipotentBadSet R A B D j_choice Kl ηl l₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfl_pos : 0 < fl l := Real.rpow_pos_of_pos two_pos _
  by_cases hlt : l < l₀
  · rw [show E l = ∅ from ite_eq_left_iff.mpr fun h ↦ absurd hlt h, measure_empty]; exact bot_le
  · rw [show E l = ⋃ b ∈ D l, Set.pi Set.univ fun i : Fin k ↦
        ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q from
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    set C_bc : ℝ := ((d : ℝ) + 1) * (12 * Real.sqrt ((d : ℝ) + 1)) ^ d *
      (C_unif * U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁)) ^ k
    set M_coord : ℝ := C_unif * U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁) *
      (2 : ℝ) ^ (l : ℝ) * (fl l) ^ (-(1 : ℝ) / (d : ℝ))
    have hM_coord_nonneg : 0 ≤ M_coord := by positivity
    have hcoord_meas : ∀ (b : Sph(d + 1)) (i : Fin k),
        volume (⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q) ≤
          ENNReal.ofReal M_coord := by
      intro b i
      have hsingle : ∀ q ∈ intShellFinset d (Kl l),
          volume (unipotentBadCoord R A B j_choice (ηl l q) b i q) ≤
            ENNReal.ofReal (C_unif * (ηl l q) ^ d) := fun q _ ↦
        hC_ji_bound b i q (ηl l q) (by positivity)
      have hsum_le : ∑ q ∈ intShellFinset d (Kl l), (ηl l q) ^ d ≤
          U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁) *
            (2 : ℝ) ^ (l : ℝ) * (fl l) ^ (-(1 : ℝ) / (d : ℝ)) := by
        have hterm : ∀ q ∈ intShellFinset d (Kl l), (ηl l q) ^ d =
            U₂ ^ d * (fl l) ^ (-1 : ℝ) * ‖fun r ↦ (q r : ℝ)‖ ^ (-(d : ℝ)) := fun q hq ↦ by
          have hq_ne : q ≠ 0 := (mem_intShellFinset_iff.mp hq).1
          have hq_pos : 0 < ‖fun r ↦ (q r : ℝ)‖ := by
            rw [norm_pos_iff]; intro h0; apply hq_ne; ext r
            have hr : (q r : ℝ) = 0 := congrFun h0 r; exact_mod_cast hr
          dsimp [ηl]; rw [mul_pow, mul_pow, ← Real.rpow_natCast (fl l ^ _) d,
            ← Real.rpow_mul hfl_pos.le, div_mul_cancel₀ _ hd_pos.ne', inv_pow,
            ← Real.rpow_natCast ‖fun r ↦ (q r : ℝ)‖ d, ← Real.rpow_neg hq_pos.le]; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        calc U₂ ^ d * (fl l) ^ (-1 : ℝ) *
                ∑ q ∈ intShellFinset d (Kl l), ‖fun r ↦ (q r : ℝ)‖ ^ (-(d : ℝ))
            ≤ U₂ ^ d * (fl l) ^ (-1 : ℝ) * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * Kl l) :=
              mul_le_mul_of_nonneg_left (sum_inv_norm_pow_le hd (by positivity)) (by positivity)
          _ = U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁) * (2 : ℝ) ^ (l : ℝ) *
                ((fl l) ^ (-1 : ℝ) * (fl l) ^ (1 - 1 / (d : ℝ))) := by dsimp [Kl]; ring
          _ = _ := by rw [← Real.rpow_add hfl_pos]; congr 2; ring
      calc volume (⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q)
          ≤ ∑ q ∈ intShellFinset d (Kl l),
              volume (unipotentBadCoord R A B j_choice (ηl l q) b i q) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ q ∈ intShellFinset d (Kl l), ENNReal.ofReal (C_unif * (ηl l q) ^ d) :=
            Finset.sum_le_sum hsingle
        _ = ENNReal.ofReal (C_unif * ∑ q ∈ intShellFinset d (Kl l), (ηl l q) ^ d) := by
            rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun q _ ↦ by positivity]
        _ ≤ ENNReal.ofReal M_coord := ENNReal.ofReal_le_ofReal <| by
            dsimp [M_coord]
            exact (mul_le_mul_of_nonneg_left hsum_le hC_unif_pos.le).trans_eq (by ring)
    have hD_bd : ((D l).card : ℝ) ≤ ((d : ℝ) + 1) * (12 * Real.sqrt ((d : ℝ) + 1)) ^ d *
          (2 : ℝ) ^ ((l : ℝ) * (d : ℝ)) * (fl l) ^ (d : ℝ) := by
      have h1 := hD_card l
      rw [show 3 * Real.sqrt ((d : ℝ) + 1) / ((2 : ℝ) ^ (-(l : ℝ)) / (4 * fl l)) =
          (12 * Real.sqrt ((d : ℝ) + 1)) * (2 : ℝ) ^ (l : ℝ) * fl l by
        rw [Real.rpow_neg two_pos.le]
        field_simp [(Real.rpow_pos_of_pos two_pos (l : ℝ)).ne', hfl_pos.ne']; ring,
        mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (l : ℝ)) d,
        ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast (fl l) d] at h1
      linarith
    calc volume (⋃ b ∈ D l, Set.pi Set.univ fun i : Fin k ↦
            ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q)
        ≤ ∑ b ∈ D l, volume (Set.pi Set.univ fun i : Fin k ↦
            ⋃ q ∈ intShellFinset d (Kl l), unipotentBadCoord R A B j_choice (ηl l q) b i q) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _b ∈ D l, ENNReal.ofReal (M_coord ^ k) := Finset.sum_le_sum fun b _ ↦ by
          rw [MeasureTheory.volume_pi_pi]
          exact (Finset.prod_le_prod fun i _ ↦ hcoord_meas b i).trans_eq <| by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← ENNReal.ofReal_pow hM_coord_nonneg]
      _ = ENNReal.ofReal (((D l).card : ℝ) * M_coord ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (C_bc * ((2 : ℝ) ^ β) ^ l) := ENNReal.ofReal_le_ofReal <| by
          have hpow_M : M_coord ^ k =
              (C_unif * U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁)) ^ k *
                (2 : ℝ) ^ ((l : ℝ) * (k : ℝ)) * (fl l) ^ (-(k : ℝ) / (d : ℝ)) := by
            dsimp [M_coord]; rw [mul_pow, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (l : ℝ)) k,
              ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast ((fl l) ^ (-(1 : ℝ) / (d : ℝ))) k,
              ← Real.rpow_mul hfl_pos.le]; congr 2; ring
          have h2exp : (2 : ℝ) ^ ((l : ℝ) * (d : ℝ)) * (fl l) ^ (d : ℝ) *
              ((2 : ℝ) ^ ((l : ℝ) * (k : ℝ)) * (fl l) ^ (-(k : ℝ) / (d : ℝ))) =
                ((2 : ℝ) ^ β) ^ l := by
            dsimp [fl]; rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_natCast ((2 : ℝ) ^ β) l, ← Real.rpow_mul two_pos.le,
              ← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
            congr 1; rw [hβ_eq]; ring
          calc ((D l).card : ℝ) * M_coord ^ k
              ≤ (((d : ℝ) + 1) * (12 * Real.sqrt ((d : ℝ) + 1)) ^ d *
                  (2 : ℝ) ^ ((l : ℝ) * (d : ℝ)) * (fl l) ^ (d : ℝ)) * M_coord ^ k :=
                mul_le_mul_of_nonneg_right hD_bd (pow_nonneg hM_coord_nonneg k)
            _ = C_bc * ((2 : ℝ) ^ ((l : ℝ) * (d : ℝ)) * (fl l) ^ (d : ℝ) *
                  ((2 : ℝ) ^ ((l : ℝ) * (k : ℝ)) * (fl l) ^ (-(k : ℝ) / (d : ℝ)))) := by
                rw [hpow_M]; dsimp [C_bc]; ring
            _ = C_bc * ((2 : ℝ) ^ β) ^ l := by rw [h2exp]

private lemma metrical_unipotent_cube_null {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    {δ c₀ R : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (hR : 0 < R)
    (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (hAvoid : ∀ (b : Sph(d + 1)) (i : Fin k),
      ∃ j : Fin (d + 1), c₀ ≤ |((A j i)⁻¹.1.mulVec b.1) (Fin.last d)|) :
    let α : ℝ := (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) + δ
    volume {x : Fin k → Fin d → ℝ | (∀ i r, x i r ∈ Set.Icc (-R) R) ∧
        ¬ ∀ g : Fin (d + 1) → Fin k → Euc(d + 1), ∃ V : ℝ → ℝ,
            IsVisibilityFunction (⋃ j : Fin (d + 1), ⋃ i : Fin k,
              matrixGrid ((A j i * unipotentShearGL (x i) * B j i).1) (g j i)) V ∧
            ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ (2 : ℝ) ^ (1 + α) * ε ^ (-α)} = 0 := by
  intro α; have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) ^ 2 := by
    have : ((d ^ 2 : ℕ) : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk; push_cast at this; linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  set β : ℝ := ((d : ℝ) + (k : ℝ)) + ((d : ℝ) - (k : ℝ) / (d : ℝ)) * α
  have hβ_neg : β < 0 := by
    rw [show β = -(((k : ℝ) - (d : ℝ) ^ 2) * δ / (d : ℝ)) by
      dsimp [β, α]; field_simp [hd_pos.ne', hk_sub_pos.ne']; ring]
    exact neg_lt_zero.mpr (div_pos (mul_pos hk_sub_pos hδ) hd_pos)
  obtain ⟨G_op, hG_op_pos, hG_norm⟩ := exists_uniform_opNorm_bound hR.le A B
  choose C_ji hC_ji_pos hC_ji_bound using fun (p : Fin (d + 1) × Fin k) ↦
    volume_unipotentShear_sineDist_lt_le hR hc₀ (A p.1 p.2)
  set C_unif : ℝ := 1 + ∑ p : Fin (d + 1) × Fin k, C_ji p
  have hC_unif_pos : 0 < C_unif := by
    have : 0 ≤ ∑ p : Fin (d + 1) × Fin k, C_ji p :=
      Finset.sum_nonneg fun p _ ↦ (hC_ji_pos p).le
    linarith
  have hC_ji_le : ∀ j i, C_ji (j, i) ≤ C_unif := fun j i ↦ by
    have := Finset.single_le_sum (f := C_ji) (fun p _ ↦ (hC_ji_pos p).le) (Finset.mem_univ (j, i))
    linarith
  let fl (l : ℕ) : ℝ := (2 : ℝ) ^ ((l : ℝ) * α)
  let rad (l : ℕ) : ℝ := (2 : ℝ) ^ (-(l : ℝ)) / (4 * fl l)
  have hrad_pos : ∀ l, 0 < rad l := fun l ↦ div_pos (Real.rpow_pos_of_pos two_pos _) (by positivity)
  have hrad_le1 : ∀ l, rad l ≤ 1 := fun l ↦ by
    have h2neg : (2 : ℝ) ^ (-(l : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (Nat.cast_nonneg l))
    have hfl1 : 1 ≤ fl l := Real.one_le_rpow one_le_two (mul_nonneg (Nat.cast_nonneg l) hα_pos.le)
    rw [div_le_one (by positivity)]; linarith
  choose D hD_cov hD_card using fun l : ℕ ↦
    Metric.exists_finset_biSphericalCap_cover (d := d) (hrad_pos l) (hrad_le1 l)
  choose j_choice hj_choice using hAvoid
  have hfl_tendsto : Filter.Tendsto fl Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) one_lt_two).comp
      (Filter.Tendsto.atTop_mul_const hα_pos tendsto_natCast_atTop_atTop)
  obtain ⟨l₀, hl₀⟩ := Filter.eventually_atTop.mp (hfl_tendsto.eventually_gt_atTop
    (max 2 (((d : ℝ) + 1) ^ ((d : ℝ) / 2) + 2) * (G_op * Real.sqrt ((d : ℝ) + 1))))
  set U₁ : ℝ :=
    2 * G_op * Real.sqrt ((d : ℝ) + 1) * (G_op / Real.sqrt ((d : ℝ) + 1)) ^ (1 - 1 / (d : ℝ))
  set U₂ : ℝ :=
    G_op ^ 2 * ((d : ℝ) + 1) * (2 * G_op * Real.sqrt ((d : ℝ) + 1)) ^ ((1 : ℝ) / (d : ℝ))
  have hbad_sub :=
    metrical_unipotent_cube_bad_sub hd hα_pos hG_op_pos A B hG_norm hD_cov j_choice hl₀
  have hC_ji_bd' : ∀ (b : Sph(d + 1)) (i : Fin k) (q : Fin (d + 1) → ℤ) (η : ℝ),
      0 ≤ η → volume (unipotentBadCoord R A B j_choice η b i q) ≤
        ENNReal.ofReal (C_unif * η ^ d) := fun b i q η hη ↦
    (hC_ji_bound (j_choice b i, i) b (by simpa using hj_choice b i)
      (WithLp.toLp 2 ((B (j_choice b i) i).1.mulVec fun r ↦ (q r : ℝ))) η hη).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (hC_ji_le (j_choice b i) i) (by positivity)))
  let Kl (m : ℕ) : ℝ := U₁ * (2 : ℝ) ^ (m : ℝ) * (fl m) ^ (1 - 1 / (d : ℝ))
  let ηl (m : ℕ) (q : Fin (d + 1) → ℤ) : ℝ :=
    U₂ * ‖fun r ↦ (q r : ℝ)‖⁻¹ * (fl m) ^ (-(1 : ℝ) / (d : ℝ))
  let E := unipotentBadSet R A B D j_choice Kl ηl l₀
  have hE_meas := metrical_unipotent_cube_meas_le (U₁ := U₁) (U₂ := U₂) hd (by positivity)
    (by positivity) hC_unif_pos rfl A B hD_card j_choice hC_ji_bd' l₀
  set C_bc : ℝ := ((d : ℝ) + 1) * (12 * Real.sqrt ((d : ℝ) + 1)) ^ d *
    (C_unif * U₂ ^ d * (2 * ((d : ℝ) + 1) * (3 : ℝ) ^ d * U₁)) ^ k
  have hsum_ne_top : (∑' l : ℕ, volume (E l)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top
      (b := ENNReal.ofReal C_bc * ∑' l : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ β)) ^ l) ?_ ?_
    · rw [ENNReal.tsum_geometric]
      have hlt1 : ENNReal.ofReal ((2 : ℝ) ^ β) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
          (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hβ_neg)
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt1).ne')
    · rw [← ENNReal.tsum_mul_left]
      exact tsum_le_tsum fun l ↦ by
        rw [← ENNReal.ofReal_pow (Real.rpow_pos_of_pos two_pos β).le,
          ← ENNReal.ofReal_mul (by positivity)]
        exact hE_meas l
  exact measure_mono_null hbad_sub (measure_limsup_atTop_eq_zero hsum_ne_top)

private theorem metrical_unipotent_unified {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (hAvoid : ∀ (b : Sph(d + 1)) (i : Fin k),
      ∃ j : Fin (d + 1), c₀ ≤ |((A j i)⁻¹.1.mulVec b.1) (Fin.last d)|) :
    let α : ℝ := (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) + δ
    ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
      ∀ g : Fin (d + 1) → Fin k → Euc(d + 1), ∃ V : ℝ → ℝ,
          IsVisibilityFunction (⋃ j : Fin (d + 1), ⋃ i : Fin k,
            matrixGrid ((A j i * unipotentShearGL (x i) * B j i).1) (g j i)) V ∧
          ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ (2 : ℝ) ^ (1 + α) * ε ^ (-α) := by
  have hk_pos : 0 < k := by have : 1 ≤ d ^ 2 := one_le_pow₀ hd; omega
  rw [Filter.Eventually, mem_ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null fun m : ℕ ↦
    metrical_unipotent_cube_null hd hk hδ hc₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1) A B hAvoid)
  obtain ⟨m, hm⟩ := exists_nat_gt (Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨(⟨0, hk_pos⟩, ⟨0, by omega⟩)⟩)
    fun p : Fin k × Fin d ↦ |x p.1 p.2|)
  refine Set.mem_iUnion.mpr ⟨m, fun i r ↦ abs_le.mp ?_, hx⟩
  have h1 := Finset.le_sup' (f := fun p : Fin k × Fin d ↦ |x p.1 p.2|) (Finset.mem_univ (i, r))
  linarith
end UnifiedMetricalEngine

/-! ### Section 3: Both Sharp Repairs and Unconditional Corollaries -/

section MainTheorems
private lemma exists_pos_forall_sphere_right_shear {d k : ℕ}
    (M : Fin k → GL (Fin (d + 1)) ℝ)
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (hAvoid : ∀ i : Fin k, ∀ v : Euc(d + 1),
      (∀ j : Fin (d + 1), ((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec v)) (Fin.last d) = 0) → v = 0) :
    ∃ c₀ > 0, ∀ (b : Sph(d + 1)) (i : Fin k),
      ∃ j : Fin (d + 1), c₀ ≤ |((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec b.1)) (Fin.last d)| := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, zero_lt_one, fun _ i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
    let f : Fin k × Sph(d + 1) → ℝ :=
      fun p ↦ Finset.univ.sup' Finset.univ_nonempty fun j : Fin (d + 1) ↦
        |((M p.1)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec p.2.1)) (Fin.last d)|
    have hf_cont : Continuous f := Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦ by
      refine Continuous.abs ?_; rw [continuous_prod_of_discrete_left]; intro i
      have hlin : Continuous fun b : Sph(d + 1) ↦ eCLM ((M i)⁻¹.1 * (Y j)⁻¹.1) b.1 :=
        (eCLM ((M i)⁻¹.1 * (Y j)⁻¹.1)).continuous.comp continuous_subtype_val
      exact ((PiLp.continuous_apply 2 _ (Fin.last d)).comp hlin).congr fun b ↦ by
        change (((M i)⁻¹.1 * (Y j)⁻¹.1).mulVec b.1) (Fin.last d) = _; rw [Matrix.mulVec_mulVec]
    have hf_pos : ∀ p, 0 < f p := fun p ↦ by
      by_contra hle; push Not at hle
      exact sphNe p.2 <| hAvoid p.1 p.2.1 fun j ↦ abs_eq_zero.mp (le_antisymm
        ((Finset.le_sup' (f := fun j' : Fin (d + 1) ↦
          |((M p.1)⁻¹.1.mulVec ((Y j')⁻¹.1.mulVec p.2.1)) (Fin.last d)|)
          (Finset.mem_univ j)).trans hle) (abs_nonneg _))
    have : CompactSpace (Sph(d + 1)) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    have : Nonempty (Sph(d + 1)) := ⟨⟨EuclideanSpace.single (Fin.last d) 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩⟩
    obtain ⟨p₀, -, hp₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
    refine ⟨f p₀, hf_pos p₀, fun b i ↦ ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
      (fun j ↦ |((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec b.1)) (Fin.last d)|) Finset.univ_nonempty
    exact ⟨j, (hp₀ (Set.mem_univ (i, b))).trans
      (Finset.sup'_le _ _ fun j' _ ↦ hj j' (Finset.mem_univ j'))⟩

private lemma metrical_unipotent_finish {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    {δ c₀ : ℝ} (hδ : 0 < δ) (hc₀ : 0 < c₀) (A B : Fin (d + 1) → Fin k → GL (Fin (d + 1)) ℝ)
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (S : (Fin k → Fin d → ℝ) → (Fin k → Euc(d + 1)) → Set (Euc(d + 1)))
    (hS : ∀ x g, S x g = ⋃ j : Fin (d + 1), ⋃ i : Fin k,
      matrixGrid ((A j i * unipotentShearGL (x i) * B j i).1)
        (WithLp.toLp 2 ((Y j).1.mulVec (g i))))
    (hAvoid : ∀ (b : Sph(d + 1)) (i : Fin k),
      ∃ j : Fin (d + 1), c₀ ≤ |((A j i)⁻¹.1.mulVec b.1) (Fin.last d)|) :
    ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
      ∀ g : Fin k → Euc(d + 1), ∃ V : ℝ → ℝ, IsVisibilityFunction (S x g) V ∧
        ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
          V ε ≤ (2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ) *
            ε ^ (-(d : ℝ) - (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) - δ) := by
  have hk_sub_ge1 : (1 : ℝ) ≤ (k : ℝ) - (d : ℝ) ^ 2 := by
    have hcast : ((d ^ 2 + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; push_cast at hcast; linarith
  have hrpow_le :
      (2 : ℝ) ^ (1 + ((d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) + δ)) ≤
        (2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two
      (by linarith [div_le_self (by positivity : (0 : ℝ) ≤ (d : ℝ) ^ 2 * ((d : ℝ) + 1)) hk_sub_ge1])
  filter_upwards [metrical_unipotent_unified hd hk hδ hc₀ A B hAvoid] with x hx g
  obtain ⟨V, hV, ε₀, hε₀, hVle⟩ := hx fun j i ↦ WithLp.toLp 2 ((Y j).1.mulVec (g i))
  rw [hS]; refine ⟨V, hV, ε₀, hε₀, fun ε hε ↦ (hVle ε hε).trans ?_⟩
  rw [show -((d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) + δ) =
      -(d : ℝ) - (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) - δ by ring]
  exact mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hε.1.le _)

/-- **Repair A (Right-sheared unipotent metrical theorem under hyperplane avoidance)**:
let `1 ≤ d` and `0 < δ`. There exists `C > 0` depending only on `d` and `δ` such that for all
`d ^ 2 < k`, `M : Fin k → GL_{d+1}(ℝ)`, and `Y : Fin (d + 1) → SO(d + 1)` satisfying the exact
necessary-and-sufficient hyperplane-avoidance condition `hAvoid`, for Lebesgue-almost all
`x : Fin k → (Fin d → ℝ)` and all `g`,
`rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)` admits a visibility
function `V` with `V ε ≤ C * ε ^ (-d - d ^ 2 * (d + 1) / (k - d ^ 2) - δ)` for small `ε > 0`. -/
theorem metrical_theorem'_right_shear {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {k : ℕ}, d ^ 2 < k →
      ∀ (M : Fin k → GL (Fin (d + 1)) ℝ)
        (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ),
        (∀ i : Fin k, ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
          (∀ j : Fin (d + 1), ((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec v)) (Fin.last d) = 0) →
            v = 0) →
          ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
            ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)), ∃ V : ℝ → ℝ, IsVisibilityFunction
                  (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) V ∧
                ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ C *
                  ε ^ (-(d : ℝ) - (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) - δ) := by
  refine ⟨(2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ),
    Real.rpow_pos_of_pos two_pos _, fun {k} hk M Y hAvoid ↦ ?_⟩
  obtain ⟨c₀, hc₀, hAvoid_unif⟩ := exists_pos_forall_sphere_right_shear M Y hAvoid
  refine metrical_unipotent_finish hd hk hδ hc₀ (fun j i ↦ soToGL (Y j) * M i) (fun _ _ ↦ 1) Y
    (fun x g ↦ rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g))
    (fun x g ↦ by rw [rotatedSetUnion_gridUnion_eq_iUnion]; simp [mul_assoc])
    fun b i ↦ ?_
  obtain ⟨j, hj⟩ := hAvoid_unif b i; refine ⟨j, ?_⟩
  have hinv : (soToGL (Y j) * M i)⁻¹.1 = (M i)⁻¹.1 * (Y j)⁻¹.1 := by
    rw [mul_inv_rev]; change (M i)⁻¹.1 * (soToGL (Y j))⁻¹.1 = _; rw [soToGL_inv_coe]
  rwa [hinv, ← Matrix.mulVec_mulVec]

/-- **`IsBigO` and `IsDenseForest` form of Repair A (`metrical_theorem'_right_shear`)**: under
per-grid hyperplane avoidance, for Lebesgue-almost all `x : Fin k → (Fin d → ℝ)` and all `g`,
`rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)` is a dense forest
admitting a visibility function `V =O[𝓝[>] 0] (fun ε ↦ ε ^ (-d - sigmaD d k - δ))`. -/
theorem metrical_theorem'_right_shear_isBigO {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    (M : Fin k → GL (Fin (d + 1)) ℝ)
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (hAvoid : ∀ i : Fin k, ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      (∀ j : Fin (d + 1), ((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec v)) (Fin.last d) = 0) → v = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
      ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
        IsDenseForest (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) ∧
        ∃ V : ℝ → ℝ,
          IsVisibilityFunction
            (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) V ∧
          V =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-(d : ℝ) - sigmaD d k - δ)) := by
  obtain ⟨C, _, hae⟩ := metrical_theorem'_right_shear hd hδ
  filter_upwards [hae hk M Y hAvoid] with x hx g
  obtain ⟨V, hV, ε₀, hε₀, hbd⟩ := hx g
  refine ⟨⟨V, hV⟩, V, hV, ?_⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩; rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hε₀] with ε hε_lt hε_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hV ε hε_pos).1,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos _), sigmaD_def]
  exact hbd ε ⟨hε_pos, hε_lt⟩

private lemma inv_mulVec_last_eq_of_mulVec_last_eq_single {d : ℕ}
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (hY : ∀ j : Fin (d + 1), (Y j).1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ))
    (v : Euc(d + 1)) (j : Fin (d + 1)) : ((Y j)⁻¹.1.mulVec v) (Fin.last d) = v j := by
  have hcol : (Y j).1.col (Fin.last d) = Pi.single j (1 : ℝ) := by
    rw [← Matrix.mulVec_single_one]; exact hY j
  rw [so_inv_coe_eq_transpose, Matrix.mulVec, dotProduct]
  have hrow : ∀ r : Fin (d + 1),
      (Y j).1ᵀ (Fin.last d) r = (Pi.single j (1 : ℝ) : Fin (d + 1) → ℝ) r :=
    fun r ↦ congrFun hcol r
  simp_rw [hrow]; rw [Finset.sum_eq_single j]
  · simp
  · intro r _ hr; simp [Pi.single_eq_of_ne hr]
  · intro h; exact absurd (Finset.mem_univ j) h

private lemma so2_of_mulVec_last {R : Matrix.specialOrthogonalGroup (Fin 2) ℝ} {c0 c1 : ℝ}
    (h : R.1.mulVec (Pi.single (Fin.last 1) (1 : ℝ)) = ![c0, c1]) :
    R.1 = Matrix.of fun r c : Fin 2 ↦
      match r, c with | 0, 0 => c1 | 0, 1 => c0 | 1, 0 => -c0 | 1, 1 => c1 := by
  obtain ⟨h00, h10, _⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp R.2
  have hc0 : R.1 0 1 = c0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  have hc1 : R.1 1 1 = c1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  ext r c; fin_cases r <;> fin_cases c <;>
    [exact (by change R.1 0 0 = c1; linarith); exact hc0;
     exact (by change R.1 1 0 = -c0; linarith); exact hc1]

/-- **Corollary A1 (Unconditional literal theorem in dimension `n = 2`, i.e. `d = 1`)**:
for `0 < δ`, there exists `C > 0` depending only on `δ` such that for all `1 < k`,
`M : Fin k → GL_2(ℝ)`, and `Y : Fin 2 → SO(2)` with `Y j *ᵥ e₁ = e_j`, hyperplane avoidance holds
automatically and the uniform visibility bound holds. -/
theorem metrical_theorem'_dim_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {k : ℕ}, 1 < k →
      ∀ (M : Fin k → GL (Fin 2) ℝ) (Y : Fin 2 → Matrix.specialOrthogonalGroup (Fin 2) ℝ),
        (∀ j : Fin 2, (Y j).1.mulVec (Pi.single (Fin.last 1) (1 : ℝ)) = Pi.single j (1 : ℝ)) →
          ∀ᵐ x ∂(volume : Measure (Fin k → Fin 1 → ℝ)),
            ∀ g : Fin k → EuclideanSpace ℝ (Fin 2), ∃ V : ℝ → ℝ, IsVisibilityFunction
                  (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) V ∧
                ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ C *
                  ε ^ (-(1 : ℝ) - (1 : ℝ) ^ 2 * ((1 : ℝ) + 1) / ((k : ℝ) - (1 : ℝ) ^ 2) - δ) := by
  obtain ⟨C, hC, hmain⟩ := metrical_theorem'_right_shear (d := 1) le_rfl hδ
  refine ⟨C, hC, fun {k} hk M Y hY ↦ ?_⟩
  have hres := hmain (by simpa using hk) M Y fun i v hv ↦ by
    have hY0 := so2_of_mulVec_last (c0 := 1) (c1 := 0)
      ((hY 0).trans (by ext r; fin_cases r <;> simp))
    have hY1 := so2_of_mulVec_last (c0 := 0) (c1 := 1)
      ((hY 1).trans (by ext r; fin_cases r <;> simp))
    set a : ℝ := (M i)⁻¹.1 1 0; set b : ℝ := (M i)⁻¹.1 1 1
    have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := fun h0 ↦ (M i)⁻¹.det_ne_zero (by
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      rw [Matrix.det_fin_two]; change (M i)⁻¹.1 0 0 * b - (M i)⁻¹.1 0 1 * a = 0
      rw [ha0, hb0]; ring)
    have heq0 : -a * v 1 + b * v 0 = 0 := by
      have h := hv 0; rw [so_inv_coe_eq_transpose, hY0] at h
      simpa [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last] using h
    have heq1 : a * v 0 + b * v 1 = 0 := by
      have h := hv 1; rw [so_inv_coe_eq_transpose, hY1] at h
      simpa [a, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.last] using h
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (by
      calc (a ^ 2 + b ^ 2) * v 0 = b * (-a * v 1 + b * v 0) + a * (a * v 0 + b * v 1) := by ring
        _ = 0 := by rw [heq0, heq1]; ring)).resolve_left hab_ne
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (by
      calc (a ^ 2 + b ^ 2) * v 1 = -a * (-a * v 1 + b * v 0) + b * (a * v 0 + b * v 1) := by ring
        _ = 0 := by rw [heq0, heq1]; ring)).resolve_left hab_ne
    ext r; fin_cases r <;> [exact hv0; exact hv1]
  simpa only [Nat.cast_one] using hres

/-- **Corollary A2 (Unconditional theorem for hyperplane-preserving `M_i`)**: for every `1 ≤ d`
and `0 < δ`, there exists `C > 0` depending only on `d` and `δ` such that for all `d ^ 2 < k`,
every `M : Fin k → GL_{d+1}(ℝ)` preserving `ℝ^d × {0}`, and every `Y : Fin (d + 1) → SO(d + 1)`
with `Y j *ᵥ e_d = e_j`, hyperplane avoidance holds automatically and the uniform visibility bound
holds. -/
theorem metrical_theorem'_upper_triangular {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {k : ℕ}, d ^ 2 < k →
      ∀ (M : Fin k → GL (Fin (d + 1)) ℝ),
        (∀ (i : Fin k) (j : Fin d), (M i).1 (Fin.last d) j.castSucc = 0) →
        ∀ (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ),
          (∀ j : Fin (d + 1),
            (Y j).1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ)) →
          ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
            ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)), ∃ V : ℝ → ℝ, IsVisibilityFunction
                  (rotatedSetUnion Y (gridUnion (fun i ↦ M i * unipotentShearGL (x i)) g)) V ∧
                ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ C *
                  ε ^ (-(d : ℝ) - (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) - δ) := by
  obtain ⟨C, hC, hmain⟩ := metrical_theorem'_right_shear hd hδ
  refine ⟨C, hC, fun {k} hk M hM Y hY ↦ hmain hk M Y fun i v hv ↦ ?_⟩
  have hlast_mul : ∀ w : Fin (d + 1) → ℝ,
      ((M i).1.mulVec w) (Fin.last d) = (M i).1 (Fin.last d) (Fin.last d) * w (Fin.last d) :=
    fun w ↦ by rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]; simp [hM i]
  ext j; have h1 : ((Y j)⁻¹.1.mulVec v) (Fin.last d) = 0 := by
    have h2 : (M i).1.mulVec ((M i)⁻¹.1.mulVec ((Y j)⁻¹.1.mulVec v)) = (Y j)⁻¹.1.mulVec v := by
      rw [Matrix.mulVec_mulVec, gl_mul_inv_one, Matrix.one_mulVec]
    have h3 := congrFun h2 (Fin.last d); rw [hlast_mul, hv j, mul_zero] at h3; exact h3.symm
  rw [← inv_mulVec_last_eq_of_mulVec_last_eq_single Y hY v j, h1]; rfl

/-- **Repair B (Unconditional left-sheared unipotent metrical theorem)**:
for ALL `1 ≤ d` and `0 < δ`, there exists `C > 0` depending only on `d` and `δ` such that for all
`d ^ 2 < k`, any `M : Fin k → GL_{d+1}(ℝ)`, and any `Y : Fin (d + 1) → SO(d + 1)` with
`Y j *ᵥ e_d = e_j`, for Lebesgue-almost all `x : Fin k → (Fin d → ℝ)` and all `g`,
`rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g)` admits a visibility
function `V` with `V ε ≤ C * ε ^ (-d - d ^ 2 * (d + 1) / (k - d ^ 2) - δ)` for small `ε > 0`. -/
theorem metrical_theorem'_left_shear {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ {k : ℕ}, d ^ 2 < k →
      ∀ (M : Fin k → GL (Fin (d + 1)) ℝ)
        (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ),
        (∀ j : Fin (d + 1),
          (Y j).1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ)) →
          ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
            ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)), ∃ V : ℝ → ℝ, IsVisibilityFunction
                  (rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g)) V ∧
                ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, V ε ≤ C *
                  ε ^ (-(d : ℝ) - (d : ℝ) ^ 2 * ((d : ℝ) + 1) / ((k : ℝ) - (d : ℝ) ^ 2) - δ) := by
  refine ⟨(2 : ℝ) ^ (1 + (d : ℝ) + (d : ℝ) ^ 2 * ((d : ℝ) + 1) + δ),
    Real.rpow_pos_of_pos two_pos _, fun {k} hk M Y hY ↦ ?_⟩
  refine metrical_unipotent_finish hd hk hδ (by positivity : 0 < 1 / Real.sqrt ((d : ℝ) + 1))
    (fun j _ ↦ soToGL (Y j)) (fun _ i ↦ M i) Y
    (fun x g ↦ rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g))
    (fun x g ↦ by rw [rotatedSetUnion_gridUnion_eq_iUnion]; simp [mul_assoc])
    fun b _ ↦ ?_
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun r ↦ |b.1 r|) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  rw [soToGL_inv_coe (Y j), inv_mulVec_last_eq_of_mulVec_last_eq_single Y hY b.1 j]
  refine (inv_sqrt_le_abs_last_of_mem_sphere (u := ⟨WithLp.toLp 2 (b.1 ∘ Equiv.swap j (Fin.last d)),
    by rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq]
       simp only [Function.comp_apply]
       rw [Equiv.sum_comp (Equiv.swap j (Fin.last d)) (fun r ↦ (b.1 r) ^ 2),
         ← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere b, one_pow]⟩)
    (fun r ↦ by simpa using hj (Equiv.swap j (Fin.last d) r) (Finset.mem_univ _))).trans_eq
    (by simp)

/-- **`IsBigO` and `IsDenseForest` form of Repair B (`metrical_theorem'_left_shear`)**: for
`1 ≤ d`, `d ^ 2 < k`, arbitrary `M : Fin k → GL_{d+1}(ℝ)`, `Y : Fin (d + 1) → SO(d + 1)` with
`Y j *ᵥ e_d = e_j`, and `0 < δ`, for Lebesgue-almost all `x : Fin k → (Fin d → ℝ)` and all `g`,
`rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g)` is a dense forest
admitting a visibility function `V =O[𝓝[>] 0] (fun ε ↦ ε ^ (-d - sigmaD d k - δ))`. -/
theorem metrical_theorem'_left_shear_isBigO {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 < k)
    (M : Fin k → GL (Fin (d + 1)) ℝ)
    (Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ)
    (hY : ∀ j : Fin (d + 1),
      (Y j).1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂(volume : Measure (Fin k → Fin d → ℝ)),
      ∀ g : Fin k → EuclideanSpace ℝ (Fin (d + 1)),
        IsDenseForest (rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g)) ∧
        ∃ V : ℝ → ℝ,
          IsVisibilityFunction
            (rotatedSetUnion Y (gridUnion (fun i ↦ unipotentShearGL (x i) * M i) g)) V ∧
          V =O[𝓝[>] (0 : ℝ)] (fun ε : ℝ ↦ ε ^ (-(d : ℝ) - sigmaD d k - δ)) := by
  obtain ⟨C, _, hae⟩ := metrical_theorem'_left_shear hd hδ
  filter_upwards [hae hk M Y hY] with x hx g
  obtain ⟨V, hV, ε₀, hε₀, hbd⟩ := hx g
  refine ⟨⟨V, hV⟩, V, hV, ?_⟩
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩; rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds hε₀] with ε hε_lt hε_pos
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hV ε hε_pos).1,
    abs_of_pos (Real.rpow_pos_of_pos hε_pos _), sigmaD_def]
  exact hbd ε ⟨hε_pos, hε_lt⟩

/-- Non-vacuity witness: for every `1 ≤ d`, there exists a family `Y : Fin (d + 1) → SO(d + 1)`
mapping the last standard basis vector `e_d` to each `e_j`, and `(M = 1, Y)` satisfies all
hypotheses of `metrical_theorem'_right_shear`, `metrical_theorem'_upper_triangular`, and
`metrical_theorem'_left_shear`. -/
theorem exists_specialOrthogonal_mulVec_last_eq {d : ℕ} (hd : 1 ≤ d) :
    ∃ Y : Fin (d + 1) → Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ,
      ∀ j : Fin (d + 1), (Y j).1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ) := by
  have hmem : ∀ j : Fin (d + 1), ∃ R : Matrix.specialOrthogonalGroup (Fin (d + 1)) ℝ,
      R.1.mulVec (Pi.single (Fin.last d) (1 : ℝ)) = Pi.single j (1 : ℝ) := fun j ↦ by
    let ej : Sph(d + 1) := ⟨EuclideanSpace.single j 1, by
      rw [Metric.mem_sphere, dist_zero_right, PiLp.norm_single, norm_one]⟩
    obtain ⟨R, hR⟩ := Matrix.SpecialOrthogonalGroup.exists_actSphere_northPole_eq
      (d := d + 1) (by omega) ej
    refine ⟨R, funext fun r ↦ ?_⟩
    have hr := congrArg (fun x : Sph(d + 1) ↦ (x : Euc(d + 1)) r) hR
    rw [Matrix.SpecialOrthogonalGroup.coe_actSphere,
      Matrix.SpecialOrthogonalGroup.toLinearIsometryEquiv_apply] at hr
    simpa [ej, Matrix.SpecialOrthogonalGroup.coe_northPole, Fin.last, Pi.single_apply] using hr
  choose Y hY using hmem; exact ⟨Y, hY⟩

end MainTheorems
end Papers.arxiv_2303_14719
