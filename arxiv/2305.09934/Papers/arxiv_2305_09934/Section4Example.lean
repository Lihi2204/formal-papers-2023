module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingzhe Xu, Cheng Lu, Zhibin Deng, Ya-Feng
   Liu, "New semidefinite relaxations for a class of complex quadratic programming problems",
   arXiv:2305.09934, https://arxiv.org/abs/2305.09934, DOI:
   https://doi.org/10.1007/s10898-023-01290-z. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09934.EnhancedRelaxation
public import Papers.arxiv_2305_09934.ChenComparison
import Mathlib.Analysis.Matrix.Order

/-!
# Three-Dimensional Strict Separation Example (Section 4, Eq. (20))

This module formalizes the three-dimensional complex quadratic programming instance of Section 4
(Eq. `(20)` of `arXiv:2305.09934v1`), proving via explicit rational primal and dual positive-
semidefinite certificates that `(ECSDP)` is strictly tighter than both `(ECSDP1)` and the
Chen–Atamtürk–Oren relaxation `(ECSDP2)` (standard Lean axioms, zero `sorry`s).

Specifically, while the paper reports numerical values `-248.39` for `(ECSDP1)`/`(ECSDP2)` and
`-248.15` for `(ECSDP)`, the exact rational primal factorization constructs a feasible pair for
`(ECSDP1)` with objective `< -24835 / 100`, and the exact rational dual factorization proves every
feasible pair of `(ECSDP)` has objective `> -24833 / 100`, establishing strict separation
`sInf (ECSDP2) = sInf (ECSDP1) < sInf (ECSDP)`. It also provides a non-degenerate non-real
feasible witness for `(CQP)` with distinct moduli in `(1, 4)`.

## Main declarations

- **Instance data**:
  `Papers.arxiv_2305_09934.section4Q0`, `Papers.arxiv_2305_09934.section4Q0_def`,
  `Papers.arxiv_2305_09934.isHermitian_section4Q0`,
  `Papers.arxiv_2305_09934.section4Lower`, `Papers.arxiv_2305_09934.section4Lower_def`,
  `Papers.arxiv_2305_09934.section4Lower_apply`,
  `Papers.arxiv_2305_09934.section4Upper`, `Papers.arxiv_2305_09934.section4Upper_def`,
  `Papers.arxiv_2305_09934.section4Upper_apply`,
  `Papers.arxiv_2305_09934.section4Edges`, `Papers.arxiv_2305_09934.section4Edges_def`,
  `Papers.arxiv_2305_09934.mem_section4Edges_iff`,
  `Papers.arxiv_2305_09934.section4Phase`, `Papers.arxiv_2305_09934.section4Phase_def`,
  `Papers.arxiv_2305_09934.section4Phase_apply`.
- **Non-degenerate witness and strict separation theorems**:
  `Papers.arxiv_2305_09934.section4_cqp_nondegenerate_witness`,
  `Papers.arxiv_2305_09934.exists_section4_ecsdp1_lt`,
  `Papers.arxiv_2305_09934.section4_ecsdp_lower_bound`,
  `Papers.arxiv_2305_09934.section4_ecsdp1_lt_ecsdp`,
  `Papers.arxiv_2305_09934.section4_ecsdp2_lt_ecsdp`.

## Source correspondence

Anchored to `CSDR.tex` (`arXiv:2305.09934v1`):

- Section 4, Eq. `(20)` and strict-tightness example (lines 620–647):
  `Papers.arxiv_2305_09934.section4Q0`, `Papers.arxiv_2305_09934.section4Lower`,
  `Papers.arxiv_2305_09934.section4Upper`, `Papers.arxiv_2305_09934.section4Edges`,
  `Papers.arxiv_2305_09934.section4Phase`, `Papers.arxiv_2305_09934.exists_section4_ecsdp1_lt`,
  `Papers.arxiv_2305_09934.section4_ecsdp_lower_bound`,
  `Papers.arxiv_2305_09934.section4_ecsdp1_lt_ecsdp`,
  `Papers.arxiv_2305_09934.section4_ecsdp2_lt_ecsdp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2305_09934

open Matrix
open scoped ComplexOrder

/-! ### Three-dimensional instance data -/

section StrictSeparation

/-- Objective matrix `Q₀` of the three-dimensional strict separation instance. -/
def section4Q0 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -2 | 0, 1 => -4 - 8 * Complex.I | 0, 2 => Complex.I
    | 1, 0 => -4 + 8 * Complex.I | 1, 1 => 2 | 1, 2 => -2 - 10 * Complex.I
    | 2, 0 => -Complex.I | 2, 1 => -2 + 10 * Complex.I | 2, 2 => 6
    | _, _ => 0

/-- Entrywise definitional formula for `Papers.arxiv_2305_09934.section4Q0`. -/
lemma section4Q0_def (i j : Fin 3) :
    section4Q0 i j =
      match i.val, j.val with
      | 0, 0 => -2 | 0, 1 => -4 - 8 * Complex.I | 0, 2 => Complex.I
      | 1, 0 => -4 + 8 * Complex.I | 1, 1 => 2 | 1, 2 => -2 - 10 * Complex.I
      | 2, 0 => -Complex.I | 2, 1 => -2 + 10 * Complex.I | 2, 2 => 6
      | _, _ => 0 := by rfl

/-- The objective matrix `Papers.arxiv_2305_09934.section4Q0` is Hermitian. -/
theorem isHermitian_section4Q0 : section4Q0.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [section4Q0, Complex.ext_iff]

/-- Lower modulus bound `l = (1, 1, 1)` of the three-dimensional separation instance. -/
def section4Lower : Fin 3 → ℝ := fun _ ↦ 1

/-- Definitional equality for `Papers.arxiv_2305_09934.section4Lower`. -/
lemma section4Lower_def : section4Lower = fun _ ↦ 1 := by rfl

/-- Evaluation of `Papers.arxiv_2305_09934.section4Lower`. -/
@[simp, grind =]
lemma section4Lower_apply (i : Fin 3) : section4Lower i = 1 := by rfl

/-- Upper modulus bound `u = (4, 4, 4)` of the three-dimensional separation instance. -/
def section4Upper : Fin 3 → ℝ := fun _ ↦ 4

/-- Definitional equality for `Papers.arxiv_2305_09934.section4Upper`. -/
lemma section4Upper_def : section4Upper = fun _ ↦ 4 := by rfl

/-- Evaluation of `Papers.arxiv_2305_09934.section4Upper`. -/
@[simp, grind =]
lemma section4Upper_apply (i : Fin 3) : section4Upper i = 4 := by rfl

/-- Strictly upper-triangular edge set `{(i, j) | i < j}` on `Fin 3`. -/
def section4Edges : Set (Fin 3 × Fin 3) := {p | p.1 < p.2}

/-- Definitional equality for `Papers.arxiv_2305_09934.section4Edges`. -/
lemma section4Edges_def : section4Edges = {p | p.1 < p.2} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_09934.section4Edges`. -/
@[simp, grind =]
lemma mem_section4Edges_iff {p : Fin 3 × Fin 3} : p ∈ section4Edges ↔ p.1 < p.2 := by rfl

/-- Uniform pairwise phase interval `[-π / 6, π / 6]` on `Fin 3 × Fin 3`. -/
noncomputable def section4Phase : Fin 3 → Fin 3 → Set ℝ :=
  fun _ _ ↦ Set.Icc (-Real.pi / 6) (Real.pi / 6)

/-- Definitional equality for `Papers.arxiv_2305_09934.section4Phase`. -/
lemma section4Phase_def :
    section4Phase = fun _ _ ↦ Set.Icc (-Real.pi / 6) (Real.pi / 6) := by rfl

/-- Evaluation of `Papers.arxiv_2305_09934.section4Phase`. -/
@[simp, grind =]
lemma section4Phase_apply (i j : Fin 3) :
    section4Phase i j = Set.Icc (-Real.pi / 6) (Real.pi / 6) := by rfl

/-! ### Private algebraic and trigonometric helpers -/

private lemma mem_section4Edges_cases {p : Fin 3 × Fin 3} (hp : p ∈ section4Edges) :
    p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 2) := by
  rcases p with ⟨i, j⟩
  rw [mem_section4Edges_iff] at hp
  fin_cases i <;> fin_cases j <;> simp_all

private lemma phaseMem_polar_section4 {r θ : ℝ} (hr : 0 ≤ r)
    (hθ : θ ∈ Set.Icc (-Real.pi / 6) (Real.pi / 6)) :
    phaseMem ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      (Set.Icc (-Real.pi / 6) (Real.pi / 6)) := by
  have hne : (Set.Icc (-Real.pi / 6) (Real.pi / 6)).Nonempty :=
    ⟨0, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [phaseMem_iff_exists_polar hne]
  refine ⟨θ, hθ, ?_⟩
  rw [norm_mul, Complex.norm_of_nonneg hr, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Non-degenerate non-real feasibility witness for `(CQP)` on the three-dimensional instance,
with distinct strictly interior moduli in `(1, 4)` and strictly non-real complex coordinates. -/
theorem section4_cqp_nondegenerate_witness :
    ∃ x : Fin 3 → ℂ,
      IsCQPFeasible ![] ![] section4Lower section4Upper section4Edges section4Phase x ∧
        (∀ i : Fin 3, section4Lower i < ‖x i‖ ∧ ‖x i‖ < section4Upper i) ∧
        ‖x 0‖ ≠ ‖x 1‖ ∧ ‖x 1‖ ≠ ‖x 2‖ ∧ (x 1).im ≠ 0 ∧ (x 2).im ≠ 0 ∧
        quadForm section4Q0 x ∈
          cqpObjValues section4Q0 ![] ![] section4Lower section4Upper
            section4Edges section4Phase := by
  let x : Fin 3 → ℂ :=
    ![((2 : ℝ) : ℂ),
      ((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I),
      ((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)]
  have hn0 : ‖x 0‖ = 2 := by simp [x]
  have hn1 : ‖x 1‖ = 5 / 2 := by
    change ‖((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)‖ = 5 / 2
    rw [norm_mul, Complex.norm_of_nonneg (by norm_num), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hn2 : ‖x 2‖ = 3 := by
    change ‖((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)‖ = 3
    rw [norm_mul, Complex.norm_of_nonneg (by norm_num), Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmod_strict : ∀ i : Fin 3, section4Lower i < ‖x i‖ ∧ ‖x i‖ < section4Upper i := by
    intro i
    fin_cases i <;> simp only [section4Lower_apply, section4Upper_apply]
    · change 1 < ‖x 0‖ ∧ ‖x 0‖ < 4; rw [hn0]; norm_num
    · change 1 < ‖x 1‖ ∧ ‖x 1‖ < 4; rw [hn1]; norm_num
    · change 1 < ‖x 2‖ ∧ ‖x 2‖ < 4; rw [hn2]; norm_num
  have hstar_exp : ∀ θ : ℝ,
      star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    change starRingEnd ℂ _ = _
    rw [← Complex.exp_conj]
    simp [Complex.conj_ofReal]
  have hstar_half : star ((5 / 2 : ℝ) : ℂ) = ((5 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hstar_three : star ((3 : ℝ) : ℂ) = ((3 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hcqp : IsCQPFeasible ![] ![] section4Lower section4Upper section4Edges section4Phase x := by
    rw [isCQPFeasible_iff]
    refine ⟨fun k ↦ Fin.elim0 k, fun i ↦ ⟨(hmod_strict i).1.le, (hmod_strict i).2.le⟩, ?_⟩
    intro p hp
    rw [section4Phase_apply]
    rcases mem_section4Edges_cases hp with rfl | rfl | rfl
    · have h01 : x 0 * star (x 1) =
          ((5 : ℝ) : ℂ) * Complex.exp (((-Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
        change ((2 : ℝ) : ℂ) *
            star (((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)) = _
        rw [star_mul', hstar_exp, hstar_half]
        push_cast
        ring
      rw [h01]
      exact phaseMem_polar_section4 (by norm_num)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · have h02 : x 0 * star (x 2) =
          ((6 : ℝ) : ℂ) * Complex.exp (((-Real.pi / 6 : ℝ) : ℂ) * Complex.I) := by
        change ((2 : ℝ) : ℂ) *
            star (((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)) = _
        rw [star_mul', hstar_exp, hstar_three]
        push_cast
        ring
      rw [h02]
      exact phaseMem_polar_section4 (by norm_num) ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · have h12 : x 1 * star (x 2) =
          ((15 / 2 : ℝ) : ℂ) * Complex.exp (((-Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
        change ((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
            star (((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)) = _
        rw [star_mul', hstar_exp, hstar_three]
        have hexp : Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((-(Real.pi / 6 : ℝ) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((-Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        calc
          ((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
              (((3 : ℝ) : ℂ) * Complex.exp (((-(Real.pi / 6 : ℝ) : ℝ) : ℂ) * Complex.I))
              = ((5 / 2 : ℝ) : ℂ) * ((3 : ℝ) : ℂ) *
                  (Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((-(Real.pi / 6 : ℝ) : ℝ) : ℂ) * Complex.I)) := by ring
          _ = ((15 / 2 : ℝ) : ℂ) *
                Complex.exp (((-Real.pi / 12 : ℝ) : ℂ) * Complex.I) := by
                rw [hexp]; push_cast; ring
      rw [h12]
      exact phaseMem_polar_section4 (by norm_num)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have him1 : (x 1).im ≠ 0 := by
    change (((5 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 12 : ℝ) : ℂ) * Complex.I)).im ≠ 0
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero]
    exact (mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]))).ne'
  have him2 : (x 2).im ≠ 0 := by
    change (((3 : ℝ) : ℂ) * Complex.exp (((Real.pi / 6 : ℝ) : ℂ) * Complex.I)).im ≠ 0
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero]
    exact (mul_pos (by norm_num)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]))).ne'
  refine ⟨x, hcqp, hmod_strict, ?_, ?_, him1, him2,
    mem_cqpObjValues_iff.mpr ⟨x, mem_cqpFeasibleSet_iff.mpr hcqp, rfl⟩⟩
  · rw [hn0, hn1]; norm_num
  · rw [hn1, hn2]; norm_num

private lemma mem_convexHull_section4Phase_iff {r : ℝ} (hr : 0 ≤ r) {z : ℂ} :
    z ∈ convexHull ℝ (gSet (Set.Icc (-Real.pi / 6) (Real.pi / 6)) r) ↔
      Real.sqrt 3 / 2 * r ≤ z.re ∧ ‖z‖ ≤ r := by
  have hle : -Real.pi / 6 ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have hw : Real.pi / 6 - (-Real.pi / 6) < 2 * Real.pi := by linarith [Real.pi_pos]
  rw [convexHull_gSet_Icc hle hw hr, mem_gHullIntervalDesc_iff,
    intervalCosHalfWidth_def, intervalCosMid_def, intervalSinMid_def]
  have hmid : (-Real.pi / 6 + Real.pi / 6) / 2 = 0 := by ring
  have hhalf : (Real.pi / 6 - (-Real.pi / 6)) / 2 = Real.pi / 6 := by ring
  rw [hmid, hhalf, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_six, one_mul, zero_mul, add_zero]

private lemma sqrt_three_div_two_bounds :
    (17320508 / 20000000 : ℝ) < Real.sqrt 3 / 2 ∧
      Real.sqrt 3 / 2 < (17320509 / 20000000 : ℝ) := by
  constructor
  · have h1 : ((17320508 / 10000000 : ℝ) ^ 2) < 3 := by norm_num
    have h2 : (17320508 / 10000000 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr h1
    linarith
  · have h1 : (3 : ℝ) < (17320509 / 10000000 : ℝ) ^ 2 := by norm_num
    have h2 : Real.sqrt 3 < (17320509 / 10000000 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr h1
    linarith

private lemma norm_le_of_re_sq_add_im_sq_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2) : ‖z‖ ≤ r := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  exact (sq_le_sq₀ (norm_nonneg z) hr).mp (hsq ▸ h)

private lemma re_sq_add_im_sq_le_of_norm_le {z : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : ‖z‖ ≤ r) : z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
  exact hsq ▸ (sq_le_sq₀ (norm_nonneg z) hr).mpr h

private lemma frobInner_fin_three (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    frobInner A B =
      ∑ i : Fin 3, ∑ j : Fin 3, ((A i j).re * (B i j).re + (A i j).im * (B i j).im) := by
  rw [frobInner_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    neg_mul, sub_neg_eq_add]
  rw [Finset.sum_comm]

private lemma frobInner_fin_three_hermitian {A X : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : A.IsHermitian) (hX : X.IsHermitian) :
    frobInner A X =
      (A 0 0).re * (X 0 0).re + (A 1 1).re * (X 1 1).re + (A 2 2).re * (X 2 2).re +
        2 * ((A 0 1).re * (X 0 1).re + (A 0 1).im * (X 0 1).im) +
        2 * ((A 0 2).re * (X 0 2).re + (A 0 2).im * (X 0 2).im) +
        2 * ((A 1 2).re * (X 1 2).re + (A 1 2).im * (X 1 2).im) := by
  rw [frobInner_fin_three]
  simp only [Fin.sum_univ_three]
  have ha0 : (A 0 0).im = 0 := im_diag_eq_zero_of_isHermitian hA 0
  have ha1 : (A 1 1).im = 0 := im_diag_eq_zero_of_isHermitian hA 1
  have ha2 : (A 2 2).im = 0 := im_diag_eq_zero_of_isHermitian hA 2
  have ha10 : A 1 0 = star (A 0 1) := (hA.apply 1 0).symm
  have ha20 : A 2 0 = star (A 0 2) := (hA.apply 2 0).symm
  have ha21 : A 2 1 = star (A 1 2) := (hA.apply 2 1).symm
  have hx10 : X 1 0 = star (X 0 1) := (hX.apply 1 0).symm
  have hx20 : X 2 0 = star (X 0 2) := (hX.apply 2 0).symm
  have hx21 : X 2 1 = star (X 1 2) := (hX.apply 2 1).symm
  rw [ha0, ha1, ha2, ha10, ha20, ha21, hx10, hx20, hx21]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma trace_mul_fin_three_symm {S R : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : S.IsHermitian) (hR : R.IsHermitian) :
    (S * R).trace =
      S 0 0 * R 0 0 + S 1 1 * R 1 1 + S 2 2 * R 2 2 +
        2 * (S 0 1 * R 0 1 + S 0 2 * R 0 2 + S 1 2 * R 1 2) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]
  have hs10 : S 1 0 = S 0 1 := by simpa using (hS.apply 1 0).symm
  have hs20 : S 2 0 = S 0 2 := by simpa using (hS.apply 2 0).symm
  have hs21 : S 2 1 = S 1 2 := by simpa using (hS.apply 2 1).symm
  have hr10 : R 1 0 = R 0 1 := by simpa using (hR.apply 1 0).symm
  have hr20 : R 2 0 = R 0 2 := by simpa using (hR.apply 2 0).symm
  have hr21 : R 2 1 = R 1 2 := by simpa using (hR.apply 2 1).symm
  rw [hs10, hs20, hs21, hr10, hr20, hr21]
  ring

/-! ### Primal rational witness for `(ECSDP1)` -/

private noncomputable def section4PrimalL : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 399987 / 100000
    | 1, 0 => (86599 / 25000 : ℂ) + (-155479 / 100000 : ℂ) * Complex.I
    | 1, 1 => 125801 / 100000
    | 2, 0 => (41379 / 25000 : ℂ) + (-19109 / 20000 : ℂ) * Complex.I
    | 2, 1 => (43 / 160 : ℂ) + (-135293 / 100000 : ℂ) * Complex.I
    | 2, 2 => 329 / 10000
    | _, _ => 0

private noncomputable def section4PrimalX : Matrix (Fin 3) (Fin 3) ℂ :=
  section4PrimalL * section4PrimalLᴴ

private noncomputable def section4PrimalR : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => (section4PrimalX 0 0).re | 1, 1 => (section4PrimalX 1 1).re
    | 2, 2 => (section4PrimalX 2 2).re
    | 0, 1 => 15998589 / 1000000 | 1, 0 => 15998589 / 1000000
    | 0, 2 => 7644451 / 1000000 | 2, 0 => 7644451 / 1000000
    | 1, 2 => 8333359 / 1000000 | 2, 1 => 8333359 / 1000000
    | _, _ => 0

private lemma section4PrimalX_entries :
    (section4PrimalX 0 0).re = 159989600169 / 10000000000 ∧
      (section4PrimalX 1 1).re = 79994899929 / 5000000000 ∧
      (section4PrimalX 2 2).re = 11112335771 / 2000000000 ∧
      section4PrimalX 0 1 =
        (34638474213 / 2500000000 : ℂ) + (62189578773 / 10000000000 : ℂ) * Complex.I ∧
      section4PrimalX 0 2 =
        (16551062073 / 2500000000 : ℂ) + (7643351583 / 2000000000 : ℂ) * Complex.I ∧
      section4PrimalX 1 2 =
        (37785111633 / 5000000000 : ℂ) + (24382138349 / 10000000000 : ℂ) * Complex.I := by
  simp only [section4PrimalX, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
    Complex.ext_iff]
  norm_num [section4PrimalL]

/-- Existence of a feasible pair `(X, R)` for `(ECSDP1)` on the three-dimensional instance with
objective value strictly below `-24835 / 100`. -/
theorem exists_section4_ecsdp1_lt :
    ∃ X R,
      IsECSDP1Feasible ![] ![] section4Lower section4Upper section4Edges section4Phase X R ∧
        frobInner section4Q0 X < -24835 / 100 := by
  obtain ⟨hx00, hx11, hx22, hx01, hx02, hx12⟩ := section4PrimalX_entries
  have hpsd : section4PrimalX.PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose section4PrimalL
  have hc_up : Real.sqrt 3 / 2 < (17320509 / 20000000 : ℝ) := sqrt_three_div_two_bounds.2
  refine ⟨section4PrimalX, section4PrimalR, ?_, ?_⟩
  · rw [isECSDP1Feasible_iff]
    refine ⟨fun k ↦ Fin.elim0 k, ?_, ?_, ?_, hpsd⟩
    · intro i
      fin_cases i <;> simp only [section4Lower_apply, section4Upper_apply, section4PrimalR] <;>
        norm_num [hx00, hx11, hx22]
    · intro p hp
      have check_edge : ∀ {z : ℂ} {r : ℝ}, 0 ≤ r →
          (17320509 / 20000000 : ℝ) * r ≤ z.re → z.re ^ 2 + z.im ^ 2 ≤ r ^ 2 →
          z ∈ convexHull ℝ (gSet (Set.Icc (-Real.pi / 6) (Real.pi / 6)) r) := by
        intro z r hr hre hsq
        rw [mem_convexHull_section4Phase_iff hr]
        exact ⟨(mul_le_mul_of_nonneg_right hc_up.le hr).trans hre,
          norm_le_of_re_sq_add_im_sq_le hr hsq⟩
      rcases mem_section4Edges_cases hp with rfl | rfl | rfl
      · simp only [section4Phase_apply, section4PrimalR]
        exact check_edge (by norm_num) (by rw [hx01]; norm_num) (by rw [hx01]; norm_num)
      · simp only [section4Phase_apply, section4PrimalR]
        exact check_edge (by norm_num) (by rw [hx02]; norm_num) (by rw [hx02]; norm_num)
      · simp only [section4Phase_apply, section4PrimalR]
        exact check_edge (by norm_num) (by rw [hx12]; norm_num) (by rw [hx12]; norm_num)
    · intro p hp
      rcases mem_section4Edges_cases hp with rfl | rfl | rfl <;>
        · simp only [section4Lower_apply, section4Upper_apply]
          rw [convexHull_hSet_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num),
            mem_hHullDesc_iff, mccormickLowerIneq_iff, mccormickUpperIneq_iff]
          simp only [section4PrimalR]
          norm_num [hx00, hx11, hx22]
  · rw [frobInner_fin_three_hermitian isHermitian_section4Q0 hpsd.isHermitian]
    rw [hx00, hx11, hx22, hx01, hx02, hx12]
    norm_num [section4Q0]

/-! ### Dual rational lower-bound certificate for `(ECSDP)` -/

private lemma socp_dual_nonneg {r x y sig u v : ℝ}
    (hr : 0 ≤ r) (hxy : x ^ 2 + y ^ 2 ≤ r ^ 2)
    (hsig : 0 ≤ sig) (huv : u ^ 2 + v ^ 2 ≤ sig ^ 2) :
    0 ≤ sig * r + u * x + v * y := by
  have hprod : (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) ≤ (sig * r) ^ 2 := by
    calc
      (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) ≤ sig ^ 2 * r ^ 2 :=
        mul_le_mul huv hxy (add_nonneg (sq_nonneg x) (sq_nonneg y)) (sq_nonneg sig)
      _ = (sig * r) ^ 2 := by ring
  have hcs : |u * x + v * y| ^ 2 ≤ (sig * r) ^ 2 := by
    rw [sq_abs]
    have hid : (u ^ 2 + v ^ 2) * (x ^ 2 + y ^ 2) =
        (u * x + v * y) ^ 2 + (u * y - v * x) ^ 2 := by ring
    nlinarith [sq_nonneg (u * y - v * x)]
  have habs : |u * x + v * y| ≤ sig * r :=
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hsig hr)).mp hcs
  linarith [(abs_le.mp habs).1]

private noncomputable def section4DualSR : Matrix (Fin 3) (Fin 3) ℝ :=
  (10151 / 125000 : ℝ) •
    Matrix.vecMulVec ![9600117 / 1000000, -2028133 / 200000, 1]
      ![9600117 / 1000000, -2028133 / 200000, 1]

private noncomputable def section4DualSX : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1246335311654642961 / 125000000000000000
    | 1, 1 => 54784330499790961 / 5000000000000000
    | 2, 2 => 21999147 / 2500000
    | 0, 1 => (-145629919156564289 / 21650635000000000 : ℂ) - 8 * Complex.I
    | 1, 0 => (-145629919156564289 / 21650635000000000 : ℂ) + 8 * Complex.I
    | 0, 2 => (-1102280728189 / 173205080000 : ℂ) + (858997 / 125000 : ℂ) * Complex.I
    | 2, 0 => (-1102280728189 / 173205080000 : ℂ) - (858997 / 125000 : ℂ) * Complex.I
    | 1, 2 => (-2641245160207 / 2165063500000 : ℂ) - (19485031 / 2000000 : ℂ) * Complex.I
    | 2, 1 => (-2641245160207 / 2165063500000 : ℂ) + (19485031 / 2000000 : ℂ) * Complex.I
    | _, _ => 0

private lemma isHermitian_section4DualSX : section4DualSX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [section4DualSX, Complex.ext_iff]

private lemma posSemidef_section4DualSX : section4DualSX.PosSemidef := by
  let d₀ : ℝ := (section4DualSX 0 0).re
  let v₀ : Fin 3 → ℂ := fun i ↦
    match i.val with
    | 0 => 1 | 1 => d₀⁻¹ • section4DualSX 1 0 | _ => d₀⁻¹ • section4DualSX 2 0
  let B : Matrix (Fin 3) (Fin 3) ℂ := section4DualSX - d₀ • Matrix.vecMulVec v₀ (star v₀)
  let d₁ : ℝ := (B 1 1).re
  let v₁ : Fin 3 → ℂ := fun i ↦ match i.val with | 0 => 0 | 1 => 1 | _ => d₁⁻¹ • B 2 1
  let C : Matrix (Fin 3) (Fin 3) ℂ := B - d₁ • Matrix.vecMulVec v₁ (star v₁)
  let d₂ : ℝ := (C 2 2).re
  let v₂ : Fin 3 → ℂ := fun i ↦ match i.val with | 2 => 1 | _ => 0
  have hd₀ : 0 ≤ d₀ := by norm_num [d₀, section4DualSX]
  have hd₁ : 0 ≤ d₁ := by
    norm_num [d₁, B, v₀, d₀, section4DualSX, Matrix.vecMulVec_apply, Complex.real_smul]
  have hd₂ : 0 ≤ d₂ := by
    norm_num [d₂, C, v₁, d₁, B, v₀, d₀, section4DualSX, Matrix.vecMulVec_apply, Complex.real_smul]
  have heq : section4DualSX =
      d₀ • Matrix.vecMulVec v₀ (star v₀) + d₁ • Matrix.vecMulVec v₁ (star v₁) +
        d₂ • Matrix.vecMulVec v₂ (star v₂) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Complex.ext_iff] <;>
      norm_num [d₂, C, v₂, v₁, d₁, B, v₀, d₀, section4DualSX, Matrix.vecMulVec_apply,
        Complex.real_smul]
  rw [heq]
  exact (((posSemidef_vecMulVec_star v₀).smul hd₀).add
    ((posSemidef_vecMulVec_star v₁).smul hd₁)).add
    ((posSemidef_vecMulVec_star v₂).smul hd₂)

private lemma posSemidef_section4DualSR : section4DualSR.PosSemidef :=
  (posSemidef_vecMulVec_self_real _).smul (by norm_num)

/-- Every feasible pair `(X, R)` of `(ECSDP)` on the three-dimensional instance has objective value
strictly greater than `-24833 / 100`. -/
theorem section4_ecsdp_lower_bound (X : Matrix (Fin 3) (Fin 3) ℂ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h : IsECSDPFeasible ![] ![] section4Lower section4Upper section4Edges section4Phase X R) :
    -24833 / 100 < frobInner section4Q0 X := by
  have hl : ∀ i : Fin 3, 0 ≤ section4Lower i ∧ section4Lower i ≤ section4Upper i := fun i ↦ by
    norm_num [section4Lower_apply, section4Upper_apply]
  have hr01 : 0 ≤ R 0 1 :=
    nonneg_entry_of_isECSDPFeasible hl h (p := (0, 1)) (by simp)
  have hr02 : 0 ≤ R 0 2 :=
    nonneg_entry_of_isECSDPFeasible hl h (p := (0, 2)) (by simp)
  have hr12 : 0 ≤ R 1 2 :=
    nonneg_entry_of_isECSDPFeasible hl h (p := (1, 2)) (by simp)
  rw [isECSDPFeasible_iff] at h
  rcases h with ⟨_, hdiag, hg, hmc, hX, hR⟩
  have hSX_nonneg : 0 ≤ frobInner section4DualSX X :=
    frobInner_nonneg_of_posSemidef posSemidef_section4DualSX hX
  have hSR_nonneg : 0 ≤ (section4DualSR * R).trace :=
    trace_mul_nonneg_of_posSemidef_real posSemidef_section4DualSR hR
  have hu0 : (X 0 0).re ≤ 16 := (hdiag 0).2.2.trans (by norm_num [section4Upper_apply])
  have hu1 : (X 1 1).re ≤ 16 := (hdiag 1).2.2.trans (by norm_num [section4Upper_apply])
  have hu2 : (X 2 2).re ≤ 16 := (hdiag 2).2.2.trans (by norm_num [section4Upper_apply])
  have hr00 : R 0 0 = (X 0 0).re := (hdiag 0).2.1
  have hr11 : R 1 1 = (X 1 1).re := (hdiag 1).2.1
  have hr22 : R 2 2 = (X 2 2).re := (hdiag 2).2.1
  have hmc01 : 0 ≤ R 0 1 - (4 / 5 : ℝ) * ((X 0 0).re + (X 1 1).re) + 48 / 5 := by
    have hm := (hmc (0, 1) (by simp)).2
    simp only [section4Lower_apply, section4Upper_apply, mccormickUpperIneq_iff, hr00, hr11] at hm
    linarith
  have hmc02 : 0 ≤ R 0 2 - (4 / 5 : ℝ) * ((X 0 0).re + (X 2 2).re) + 48 / 5 := by
    have hm := (hmc (0, 2) (by simp)).2
    simp only [section4Lower_apply, section4Upper_apply, mccormickUpperIneq_iff, hr00, hr22] at hm
    linarith
  have hc_low : (17320508 / 20000000 : ℝ) < Real.sqrt 3 / 2 := sqrt_three_div_two_bounds.1
  have hg01 := (mem_convexHull_section4Phase_iff hr01).mp
    (by simpa only [section4Phase_apply] using hg (0, 1) (by simp))
  have hg02 := (mem_convexHull_section4Phase_iff hr02).mp
    (by simpa only [section4Phase_apply] using hg (0, 2) (by simp))
  have hg12 := (mem_convexHull_section4Phase_iff hr12).mp
    (by simpa only [section4Phase_apply] using hg (1, 2) (by simp))
  have hph01 : 0 ≤ (X 0 1).re - (17320508 / 20000000 : ℝ) * R 0 1 := by
    linarith [mul_le_mul_of_nonneg_right hc_low.le hr01, hg01.1]
  have hph02 : 0 ≤ (X 0 2).re - (17320508 / 20000000 : ℝ) * R 0 2 := by
    linarith [mul_le_mul_of_nonneg_right hc_low.le hr02, hg02.1]
  have hph12 : 0 ≤ (X 1 2).re - (17320508 / 20000000 : ℝ) * R 1 2 := by
    linarith [mul_le_mul_of_nonneg_right hc_low.le hr12, hg12.1]
  have hsoc02 : 0 ≤ (5735089 / 250000 : ℝ) * R 0 2 + (-1970633 / 100000 : ℝ) * (X 0 2).re +
      (-733997 / 62500 : ℝ) * (X 0 2).im :=
    socp_dual_nonneg hr02 (re_sq_add_im_sq_le_of_norm_le hr02 hg02.2) (by norm_num) (by norm_num)
  have hsoc12 : 0 ≤ (844337 / 500000 : ℝ) * R 1 2 + (-402059 / 250000 : ℝ) * (X 1 2).re +
      (-514969 / 1000000 : ℝ) * (X 1 2).im :=
    socp_dual_nonneg hr12 (re_sq_add_im_sq_le_of_norm_le hr12 hg12.2) (by norm_num) (by norm_num)
  rw [frobInner_fin_three_hermitian isHermitian_section4Q0 hX.isHermitian]
  rw [frobInner_fin_three_hermitian isHermitian_section4DualSX hX.isHermitian] at hSX_nonneg
  rw [trace_mul_fin_three_symm posSemidef_section4DualSR.isHermitian hR.isHermitian,
    hr00, hr11, hr22] at hSR_nonneg
  let cLow : ℝ := 17320508 / 20000000
  let alp01 : ℝ := (2 * section4DualSR 0 1 + 20533643 / 1000000) / cLow
  let alp02 : ℝ := (2 * section4DualSR 0 2 + 5735089 / 250000 + 3589421 / 1000000) / cLow
  let alp12 : ℝ := (2 * section4DualSR 1 2 + 844337 / 500000) / cLow
  have halp01 : 0 ≤ alp01 := by norm_num [alp01, cLow, section4DualSR, Matrix.vecMulVec_apply]
  have halp02 : 0 ≤ alp02 := by norm_num [alp02, cLow, section4DualSR, Matrix.vecMulVec_apply]
  have halp12 : 0 ≤ alp12 := by norm_num [alp12, cLow, section4DualSR, Matrix.vecMulVec_apply]
  have hid :
      ((section4Q0 0 0).re * (X 0 0).re + (section4Q0 1 1).re * (X 1 1).re +
          (section4Q0 2 2).re * (X 2 2).re +
          2 * ((section4Q0 0 1).re * (X 0 1).re + (section4Q0 0 1).im * (X 0 1).im) +
          2 * ((section4Q0 0 2).re * (X 0 2).re + (section4Q0 0 2).im * (X 0 2).im) +
          2 * ((section4Q0 1 2).re * (X 1 2).re + (section4Q0 1 2).im * (X 1 2).im)) -
        (-38801331 / 156250 : ℝ) =
      ((section4DualSX 0 0).re * (X 0 0).re + (section4DualSX 1 1).re * (X 1 1).re +
          (section4DualSX 2 2).re * (X 2 2).re +
          2 * ((section4DualSX 0 1).re * (X 0 1).re + (section4DualSX 0 1).im * (X 0 1).im) +
          2 * ((section4DualSX 0 2).re * (X 0 2).re + (section4DualSX 0 2).im * (X 0 2).im) +
          2 * ((section4DualSX 1 2).re * (X 1 2).re + (section4DualSX 1 2).im * (X 1 2).im)) +
        (section4DualSR 0 0 * (X 0 0).re + section4DualSR 1 1 * (X 1 1).re +
          section4DualSR 2 2 * (X 2 2).re +
          2 * (section4DualSR 0 1 * R 0 1 + section4DualSR 0 2 * R 0 2 +
            section4DualSR 1 2 * R 1 2)) +
        (156543 / 1000000 : ℝ) * (16 - (X 0 0).re) +
        (880821 / 1000000 : ℝ) * (16 - (X 1 1).re) +
        (933 / 100000 : ℝ) * (16 - (X 2 2).re) +
        (20533643 / 1000000 : ℝ) * (R 0 1 - (4 / 5 : ℝ) * ((X 0 0).re + (X 1 1).re) + 48 / 5) +
        (3589421 / 1000000 : ℝ) * (R 0 2 - (4 / 5 : ℝ) * ((X 0 0).re + (X 2 2).re) + 48 / 5) +
        alp01 * ((X 0 1).re - cLow * R 0 1) +
        alp02 * ((X 0 2).re - cLow * R 0 2) +
        alp12 * ((X 1 2).re - cLow * R 1 2) +
        ((5735089 / 250000 : ℝ) * R 0 2 + (-1970633 / 100000 : ℝ) * (X 0 2).re +
          (-733997 / 62500 : ℝ) * (X 0 2).im) +
        ((844337 / 500000 : ℝ) * R 1 2 + (-402059 / 250000 : ℝ) * (X 1 2).re +
          (-514969 / 1000000 : ℝ) * (X 1 2).im) := by
    norm_num [section4Q0, section4DualSX, section4DualSR, alp01, alp02, alp12, cLow,
      Matrix.vecMulVec_apply]
    ring
  have hp1 : 0 ≤ (156543 / 1000000 : ℝ) * (16 - (X 0 0).re) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hu0)
  have hp2 : 0 ≤ (880821 / 1000000 : ℝ) * (16 - (X 1 1).re) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hu1)
  have hp3 : 0 ≤ (933 / 100000 : ℝ) * (16 - (X 2 2).re) :=
    mul_nonneg (by norm_num) (sub_nonneg.mpr hu2)
  have hp4 : 0 ≤ (20533643 / 1000000 : ℝ) *
      (R 0 1 - (4 / 5 : ℝ) * ((X 0 0).re + (X 1 1).re) + 48 / 5) :=
    mul_nonneg (by norm_num) hmc01
  have hp5 : 0 ≤ (3589421 / 1000000 : ℝ) *
      (R 0 2 - (4 / 5 : ℝ) * ((X 0 0).re + (X 2 2).re) + 48 / 5) :=
    mul_nonneg (by norm_num) hmc02
  have hp6 : 0 ≤ alp01 * ((X 0 1).re - cLow * R 0 1) := mul_nonneg halp01 hph01
  have hp7 : 0 ≤ alp02 * ((X 0 2).re - cLow * R 0 2) := mul_nonneg halp02 hph02
  have hp8 : 0 ≤ alp12 * ((X 1 2).re - cLow * R 1 2) := mul_nonneg halp12 hph12
  have hsum_nonneg :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg hSX_nonneg hSR_nonneg) hp1) hp2) hp3)
      hp4) hp5) hp6) hp7) hp8) hsoc02) hsoc12
  rw [← hid] at hsum_nonneg
  have hgap : (-24833 / 100 : ℝ) < -38801331 / 156250 := by norm_num
  exact hgap.trans_le (sub_nonneg.mp hsum_nonneg)

/-- Strict separation of the optimal values of `(ECSDP1)` and `(ECSDP)` on the three-dimensional
instance: both objective value sets are nonempty and bounded below, with
`sInf (ECSDP1) ≤ -24835 / 100 < -24833 / 100 ≤ sInf (ECSDP)`. -/
theorem section4_ecsdp1_lt_ecsdp :
    (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase).Nonempty ∧
      BddBelow (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) ∧
      (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase).Nonempty ∧
      BddBelow (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) ∧
      sInf (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) ≤ -24835 / 100 ∧
      -24833 / 100 ≤ sInf (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) ∧
      sInf (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) <
        sInf (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
          section4Edges section4Phase) := by
  have hl : ∀ i : Fin 3, 0 ≤ section4Lower i ∧ section4Lower i ≤ section4Upper i := fun i ↦ by
    norm_num [section4Lower_apply, section4Upper_apply]
  obtain ⟨x, _, _, _, _, _, _, hx_mem⟩ := section4_cqp_nondegenerate_witness
  have hne_cqp : (cqpObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase).Nonempty := ⟨quadForm section4Q0 x, hx_mem⟩
  have hne_ecsdp : (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase).Nonempty :=
    hne_cqp.mono (cqpObjValues_subset_ecsdpObjValues isHermitian_section4Q0
      (fun k ↦ Fin.elim0 k) hl)
  obtain ⟨X₁, R₁, hXR₁, hlt₁⟩ := exists_section4_ecsdp1_lt
  have hmem₁ : frobInner section4Q0 X₁ ∈ ecsdp1ObjValues section4Q0 ![] ![]
      section4Lower section4Upper section4Edges section4Phase :=
    mem_ecsdp1ObjValues_iff.mpr ⟨(X₁, R₁), mem_ecsdp1FeasibleSet_iff.mpr hXR₁, rfl⟩
  have hne_ecsdp1 : (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase).Nonempty := ⟨_, hmem₁⟩
  have hbdd_ecsdp1 : BddBelow (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase) :=
    (bddBelow_csdpObjValues section4Q0 ![] ![] section4Lower section4Upper hl).mono
      (ecsdp1ObjValues_subset_csdpObjValues _ _ _ _ _ _ _)
  have hlb_ecsdp : (-24833 / 100 : ℝ) ∈ lowerBounds (ecsdpObjValues section4Q0 ![] ![]
      section4Lower section4Upper section4Edges section4Phase) := by
    intro v hv
    rw [mem_ecsdpObjValues_iff] at hv
    rcases hv with ⟨⟨X, R⟩, hXR, rfl⟩
    rw [mem_ecsdpFeasibleSet_iff] at hXR
    exact (section4_ecsdp_lower_bound X R hXR).le
  have hbdd_ecsdp : BddBelow (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase) := ⟨-24833 / 100, hlb_ecsdp⟩
  have hinf1 : sInf (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase) ≤ -24835 / 100 :=
    (csInf_le hbdd_ecsdp1 hmem₁).trans hlt₁.le
  have hinf2 : -24833 / 100 ≤ sInf (ecsdpObjValues section4Q0 ![] ![]
      section4Lower section4Upper section4Edges section4Phase) :=
    le_csInf hne_ecsdp hlb_ecsdp
  exact ⟨hne_ecsdp1, hbdd_ecsdp1, hne_ecsdp, hbdd_ecsdp, hinf1, hinf2, by linarith⟩

/-- Strict separation of `(ECSDP)` from Chen, Atamtürk, and Oren's relaxation `(ECSDP2)` on the
three-dimensional instance: `sInf (ECSDP2) = sInf (ECSDP1) < sInf (ECSDP)`. -/
theorem section4_ecsdp2_lt_ecsdp :
    sInf (ecsdp2ObjValues section4Q0 ![] ![] section4Lower section4Upper section4Edges
        (fun _ _ ↦ -Real.pi / 6) (fun _ _ ↦ Real.pi / 6)) =
      sInf (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) ∧
    sInf (ecsdp2ObjValues section4Q0 ![] ![] section4Lower section4Upper section4Edges
        (fun _ _ ↦ -Real.pi / 6) (fun _ _ ↦ Real.pi / 6)) <
      sInf (ecsdpObjValues section4Q0 ![] ![] section4Lower section4Upper
        section4Edges section4Phase) := by
  have hl : ∀ i : Fin 3, 0 ≤ section4Lower i ∧ section4Lower i ≤ section4Upper i := fun i ↦ by
    norm_num [section4Lower_apply, section4Upper_apply]
  have hE : ∀ p ∈ section4Edges, p.1 < p.2 := fun _ hp ↦ mem_section4Edges_iff.mp hp
  have hθ : ∀ p ∈ section4Edges,
      -Real.pi / 2 < -Real.pi / 6 ∧ (-Real.pi / 6 : ℝ) < Real.pi / 6 ∧
        Real.pi / 6 < Real.pi / 2 := fun _ _ ↦ by
    refine ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : sInf (ecsdp1ObjValues section4Q0 ![] ![] section4Lower section4Upper
      section4Edges section4Phase) =
      sInf (ecsdp2ObjValues section4Q0 ![] ![] section4Lower section4Upper section4Edges
        (fun _ _ ↦ -Real.pi / 6) (fun _ _ ↦ Real.pi / 6)) := by
    simpa only [section4Phase_def] using
      sInf_ecsdp1ObjValues_eq_sInf_ecsdp2ObjValues section4Q0 hl hE hθ
  exact ⟨heq.symm, heq ▸ section4_ecsdp1_lt_ecsdp.2.2.2.2.2.2⟩

end StrictSeparation

end Papers.arxiv_2305_09934
