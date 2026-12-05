module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L-E. Persson, V. Tsagareishvili, G.
   Tutberidze, "Properties of sequence of linear functionals on $BV$ with applications",
   arXiv:2308.04403 (v1), https://arxiv.org/abs/2308.04403v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04403.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Boundedness on $BV$ and Sharpness via Banach–Steinhaus

Formalization of Section 3 (`The Main Results`: `Theorem 3.1` and `Theorem 3.2`) of
`main.tex` (`arXiv:2308.04403v1`), proving uniform boundedness of
the linear functionals `{U_n(f)}` for every function `f ∈ BV([0, 1])` under `B_n(d, a) = O(1)`
and sharpness on the Banach space `A` (`AbsContUnitSpace`) via piecewise linear ramp test
functions and the Banach–Steinhaus uniform boundedness principle.

## Main declarations

- `theorem_3_1_bound`, `theorem_3_1`, `theorem_3_1_limsup_lt_top`: uniform boundedness of
  `{|U_n(f)|}` for every `f ∈ BV([0, 1])` and `a ∈ ℓ^2` (`theorem3.1`, `eq. (1.5)`–`(1.6)`).
- `rampFun`, `rampUnit`, `rampUnit_toFun`, `norm_rampUnit_le_two`,
  `totalVariationOnUnit_rampFun_le_one`, `abs_functionalU_rampUnit_ge`: piecewise linear ramp
  test functions in `A` and lower bounds for `|U_n(f_{n, i})|` (`eq. (1.8)`–`(1.9)`).
- `functionalUCLM`, `functionalUCLM_apply`: realization of `U_n` as bounded linear functionals
  on `AbsContUnitSpace`.
- `theorem_3_2`, `theorem_3_2_limsup_eq_top`: existence of `g ∈ A` with
  `limsup_{n → ∞} |U_n(g)| = +∞` whenever `limsup_{n → ∞} B_n(d, b) = +∞` (`theorem3.2`).

## Source correspondence

- `theorem3.1`, `eq. (1.5)`–`(1.6)` (`main.tex:143-193`): `theorem_3_1_bound`, `theorem_3_1`,
  `theorem_3_1_limsup_lt_top`.
- `theorem3.2`, `eq. (1.7)`–`(1.11)` (`main.tex:198-278`): `rampFun`, `rampUnit`,
  `norm_rampUnit_le_two`, `totalVariationOnUnit_rampFun_le_one`, `abs_functionalU_rampUnit_ge`,
  `functionalUCLM`, `theorem_3_2`, `theorem_3_2_limsup_eq_top`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_04403

open MeasureTheory
open scoped Interval

/-! ### Definitional bridges for imported primitives -/

private lemma functionalU_eq (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (n : ℕ) (f : ℝ → ℝ) :
    functionalU φ d a n f = ∫ x in (0 : ℝ)..1, f x * kernelQ φ d a n x := rfl

private lemma kernelQ_zero (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) (x : ℝ) : kernelQ φ d a 0 x = 0 := by
  change ∑ k ∈ Finset.Icc 1 0, d k * a k * Real.log k * φ k x = 0; simp

private lemma supPartialKernelIntegral_of_two_le (φ : ℕ → ℝ → ℝ) (d a : ℕ → ℝ) {n : ℕ}
    (hn : 2 ≤ n) :
    supPartialKernelIntegral φ d a n =
      (Finset.Ico 1 n).sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hn⟩⟩
        (fun i : ℕ => |∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x|) := dite_eq_left hn

private lemma totalVariationOnUnit_eq (f : ℝ → ℝ) :
    totalVariationOnUnit f = (eVariationOn f (Set.Icc (0 : ℝ) 1)).toReal := rfl

private lemma toFun_eq_projIcc (u : AbsContUnitSpace) (x : ℝ) :
    AbsContUnitSpace.toFun u x = u.1.ofLp.1 (Set.projIcc (0 : ℝ) 1 zero_le_one x) := rfl

/-! ### Section 3: Boundedness on $BV$ (`Theorem 3.1`, `main.tex:143-193`) -/

private lemma abs_sum_grid_partial_le {φ : ℕ → ℝ → ℝ} {d a : ℕ → ℝ}
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {B : ℝ} (hB : 0 ≤ B) (hBn : ∀ n : ℕ, supPartialKernelIntegral φ d a n ≤ B)
    {n : ℕ} (hn : 1 ≤ n) :
    |∑ i ∈ Finset.Ico 1 n,
      (f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) *
        ∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x| ≤ totalVariationOnUnit f * B := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp [mul_nonneg (totalVariationOnUnit_nonneg f) hB]
  have hterm : ∀ i ∈ Finset.Ico 1 n,
      |(f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) *
        ∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x| ≤
        |f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)| * B := by
    intro i hi; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x|
        ≤ supPartialKernelIntegral φ d a n := by
          rw [supPartialKernelIntegral_of_two_le φ d a hn2]
          exact Finset.le_sup'
            (fun j : ℕ => |∫ x in (0 : ℝ)..((j : ℝ) / n), kernelQ φ d a n x|) hi
      _ ≤ B := hBn n
  calc |∑ i ∈ Finset.Ico 1 n, (f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) *
          ∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x|
      ≤ ∑ i ∈ Finset.Ico 1 n, |(f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)) *
          ∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d a n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Ico 1 n, |f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)| * B :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.Ico 1 n, |f ((i : ℝ) / n) - f (((i + 1 : ℕ) : ℝ) / n)|) * B :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ totalVariationOnUnit f * B :=
        mul_le_mul_of_nonneg_right (sum_abs_diff_le_totalVariationOnUnit hf hn) hB

private lemma intervalIntegrable_kernelQ_sub {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    (d a : ℕ → ℝ) (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    IntervalIntegrable (kernelQ φ d a n) volume u v :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
    (IntegrableOn.mono_set (((memLp_kernelQ hφ d a n).mono_exponent one_le_two).integrable le_rfl)
      (Set.Ioc_subset_Ioc hu hv))

private lemma abs_sum_subinterval_le {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d a : ℕ → ℝ} {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : (1 / Real.sqrt (n : ℝ)) *
      Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) ≤ M) :
    |∑ i ∈ Finset.Icc 1 n,
      ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
        (f x - f ((i : ℝ) / n)) * kernelQ φ d a n x| ≤ totalVariationOnUnit f * M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfQ_int : Integrable (fun x => f x * kernelQ φ d a n x) unitIntervalMeasure :=
    (boundedVariationOn_unit_memLp hf).integrable_mul (memLp_kernelQ hφ d a n)
  have hterm : ∀ i ∈ Finset.Icc 1 n,
      |∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
        (f x - f ((i : ℝ) / n)) * kernelQ φ d a n x| ≤
        (eVariationOn f (Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n))).toReal * M := by
    intro i hi; rw [Finset.mem_Icc] at hi
    let u : ℝ := ((i - 1 : ℕ) : ℝ) / n; let v : ℝ := (i : ℝ) / n
    let Vᵢ : ℝ := (eVariationOn f (Set.Icc u v)).toReal
    have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hn_pos.le
    have huv : u ≤ v := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le i 1)) hn_pos.le
    have hv1 : v ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hi.2)
    have hint_Q := intervalIntegrable_kernelQ_sub hφ d a n hu0 huv hv1
    have hint_fQ : IntervalIntegrable (fun x => f x * kernelQ φ d a n x) volume u v :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
        (IntegrableOn.mono_set hfQ_int (Set.Ioc_subset_Ioc hu0 hv1))
    have hint_lhs : IntervalIntegrable (fun x => (f x - f v) * kernelQ φ d a n x) volume u v := by
      have heq : (fun x => (f x - f v) * kernelQ φ d a n x) =
          fun x => f x * kernelQ φ d a n x - f v * kernelQ φ d a n x := by ext x; ring
      rw [heq]; exact hint_fQ.sub (hint_Q.const_mul _)
    have hvu : v - u = 1 / (n : ℝ) := by
      dsimp only [u, v]; rw [Nat.cast_sub hi.1, Nat.cast_one]; ring
    have hcs : ∫ x in u..v, |kernelQ φ d a n x| ≤ M := by
      calc ∫ x in u..v, |kernelQ φ d a n x|
          ≤ Real.sqrt (v - u) * Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) :=
            integral_abs_kernelQ_subinterval_le hφ d a n hu0 huv hv1
        _ = (1 / Real.sqrt (n : ℝ)) * Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) := by
            rw [hvu, Real.sqrt_div zero_le_one, Real.sqrt_one]
        _ ≤ M := hM
    calc |∫ x in u..v, (f x - f v) * kernelQ φ d a n x|
        ≤ ∫ x in u..v, |(f x - f v) * kernelQ φ d a n x| :=
          intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ x in u..v, Vᵢ * |kernelQ φ d a n x| := by
          refine intervalIntegral.integral_mono_on huv hint_lhs.abs (hint_Q.abs.const_mul Vᵢ) ?_
          intro x hx; rw [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (abs_sub_grid_le_subinterval_variation hf hi.1 hi.2 hx) (abs_nonneg _)
      _ = Vᵢ * ∫ x in u..v, |kernelQ φ d a n x| := intervalIntegral.integral_const_mul Vᵢ _
      _ ≤ Vᵢ * M := mul_le_mul_of_nonneg_left hcs ENNReal.toReal_nonneg
  calc |∑ i ∈ Finset.Icc 1 n, ∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
          (f x - f ((i : ℝ) / n)) * kernelQ φ d a n x|
      ≤ ∑ i ∈ Finset.Icc 1 n, |∫ x in (((i - 1 : ℕ) : ℝ) / n)..((i : ℝ) / n),
          (f x - f ((i : ℝ) / n)) * kernelQ φ d a n x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 n,
          (eVariationOn f (Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n))).toReal * M :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.Icc 1 n,
          (eVariationOn f (Set.Icc (((i - 1 : ℕ) : ℝ) / n) ((i : ℝ) / n))).toReal) * M :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ totalVariationOnUnit f * M :=
        mul_le_mul_of_nonneg_right (sum_subinterval_variation_le_totalVariationOnUnit hf n) hM0

private lemma abs_integral_kernelQ_unit_le {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d a : ℕ → ℝ} {B M : ℝ} (hB : 0 ≤ B)
    (hBn : ∀ n : ℕ, supPartialKernelIntegral φ d a n ≤ B) {n : ℕ} (hn : 1 ≤ n)
    (hM : (1 / Real.sqrt (n : ℝ)) *
      Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d a n x ^ 2) ≤ M) :
    |∫ x in (0 : ℝ)..1, kernelQ φ d a n x| ≤ B + M := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn; let c : ℝ := ((n - 1 : ℕ) : ℝ) / n
  have hc0 : 0 ≤ c := div_nonneg (Nat.cast_nonneg _) hn_pos.le
  have hc1 : c ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (Nat.sub_le n 1))
  have hsplit : ∫ x in (0 : ℝ)..1, kernelQ φ d a n x =
      (∫ x in (0 : ℝ)..c, kernelQ φ d a n x) + ∫ x in c..1, kernelQ φ d a n x :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_kernelQ_sub hφ d a n le_rfl hc0 hc1)
      (intervalIntegrable_kernelQ_sub hφ d a n hc0 hc1 le_rfl)).symm
  have hpart1 : |∫ x in (0 : ℝ)..c, kernelQ φ d a n x| ≤ B := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [c, hB]
    · calc |∫ x in (0 : ℝ)..c, kernelQ φ d a n x|
          ≤ supPartialKernelIntegral φ d a n := by
            rw [supPartialKernelIntegral_of_two_le φ d a hn2]
            exact Finset.le_sup' (fun j : ℕ => |∫ x in (0 : ℝ)..((j : ℝ) / n), kernelQ φ d a n x|)
              (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        _ ≤ B := hBn n
  have h1c : 1 - c = 1 / (n : ℝ) := by
    dsimp only [c]; rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn_pos.ne']; ring
  have hpart2 : |∫ x in c..1, kernelQ φ d a n x| ≤ M :=
    (intervalIntegral.abs_integral_le_integral_abs hc1).trans
      ((integral_abs_kernelQ_subinterval_le hφ d a n hc0 hc1 le_rfl).trans
        (by rw [h1c, Real.sqrt_div zero_le_one, Real.sqrt_one]; exact hM))
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hpart1 hpart2)

/-- Explicit uniform bound for `{U_n(f)}` (`eq. (1.6)`) derived from the `A_1 + A_2 + A_3`
decomposition when `B_n(d, a)` is bounded above and `f` has bounded variation on `[0, 1]`. -/
theorem theorem_3_1_bound {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d a : ℕ → ℝ} (hd : HasWeightGrowth d) (ha : IsInLittleL2 a)
    (hBa : BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    ∃ C > 0, ∀ n : ℕ, |functionalU φ d a n f| ≤ C := by
  rcases hBa with ⟨B₀, hB₀⟩; let B : ℝ := max 0 B₀; have hB_nonneg : 0 ≤ B := le_max_left _ _
  have hBn : ∀ n : ℕ, supPartialKernelIntegral φ d a n ≤ B := fun n =>
    le_trans (hB₀ ⟨n, rfl⟩) (le_max_right _ _)
  rcases one_div_sqrt_mul_sqrt_integral_sq_kernelQ_bdd hφ hd ha with ⟨M, hM_pos, hM⟩
  let C : ℝ := totalVariationOnUnit f * B + totalVariationOnUnit f * M + |f 1| * (B + M) + 1
  have hC_pos : 0 < C := by
    have h1 := mul_nonneg (totalVariationOnUnit_nonneg f) hB_nonneg
    have h2 := mul_nonneg (totalVariationOnUnit_nonneg f) hM_pos.le
    have h3 : 0 ≤ |f 1| * (B + M) := mul_nonneg (abs_nonneg _) (by linarith)
    dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [functionalU_eq, kernelQ_zero, hC_pos.le]
  rw [functionalU_eq, lemma_1_1 (boundedVariationOn_unit_memLp hf) (memLp_kernelQ hφ d a n) hn]
  have hA3 : |f 1 * ∫ x in (0 : ℝ)..1, kernelQ φ d a n x| ≤ |f 1| * (B + M) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left
      (abs_integral_kernelQ_unit_le hφ hB_nonneg hBn hn (hM n hn)) (abs_nonneg _)
  have htri : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z =>
    (abs_add_le (x + y) z).trans (add_le_add_left (abs_add_le x y) |z|)
  have hA1 := abs_sum_grid_partial_le hf hB_nonneg hBn hn
  have hA2 := abs_sum_subinterval_le hφ hf hn hM_pos.le (hM n hn)
  refine (htri _ _ _).trans ?_; dsimp only [C]; linarith

/-- **Theorem 3.1 (`theorem3.1`)**: If `{φ_k}` is an orthonormal system on `[0, 1]`,
`d_n = O(√n / log^2(n + 1))`, and `B_n(d, a) = O(1)` for every `a ∈ ℓ^2`, then `{U_n(f)}` is
bounded for every `f ∈ BV([0, 1])`. -/
theorem theorem_3_1 {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    (hB : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1)) :
    IsBoundedFunctionalSeq φ d f := fun a ha =>
  let ⟨C, _, hC⟩ := theorem_3_1_bound hφ hd ha (hB a ha) hf
  ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

/-- `EReal` `limsup` formulation of Theorem 3.1: `limsup_{n → ∞} |U_n(f)| < +∞` for every
`f ∈ BV([0, 1])` and `a ∈ ℓ^2`. -/
theorem theorem_3_1_limsup_lt_top {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d)
    (hB : ∀ a : ℕ → ℝ, IsInLittleL2 a →
      BddAbove (Set.range (fun n => supPartialKernelIntegral φ d a n)))
    {f : ℝ → ℝ} (hf : BoundedVariationOn f (Set.Icc (0 : ℝ) 1))
    {a : ℕ → ℝ} (ha : IsInLittleL2 a) :
    Filter.limsup (fun n => ((|functionalU φ d a n f| : ℝ) : EReal)) Filter.atTop < ⊤ :=
  (isBoundedFunctionalSeq_iff_limsup_lt_top φ d f).mp (theorem_3_1 hφ hd hB hf) a ha

/-! ### Piecewise linear ramp functions in `AbsContUnitSpace` (`main.tex:228-264`) -/

/-- Piecewise linear ramp function on `ℝ`, equal to `0` for `x ≤ i / n`, linear with slope `n` on
`[i / n, (i + 1) / n]`, and equal to `1` for `(i + 1) / n ≤ x`. -/
def rampFun (n i : ℕ) (x : ℝ) : ℝ := max 0 (min 1 ((n : ℝ) * x - (i : ℝ)))

/-- `rampFun n i` is continuous on `ℝ`. -/
theorem rampFun_continuous (n i : ℕ) : Continuous (rampFun n i) :=
  continuous_const.max
    (continuous_const.min ((continuous_const.mul continuous_id).sub continuous_const))

/-- `rampFun n i` is nonnegative everywhere. -/
theorem rampFun_nonneg (n i : ℕ) (x : ℝ) : 0 ≤ rampFun n i x := le_max_left _ _

/-- `rampFun n i` is bounded above by `1` everywhere. -/
theorem rampFun_le_one (n i : ℕ) (x : ℝ) : rampFun n i x ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- `rampFun n i` is monotone nondecreasing on `ℝ`. -/
theorem rampFun_monotone (n i : ℕ) : Monotone (rampFun n i) := fun _ _ hxy =>
  max_le_max_left 0 (min_le_min_left 1
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n)) _))

/-- For `n ≥ 1` and `x ≤ i / n`, `rampFun n i x = 0`. -/
theorem rampFun_of_le {n i : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ≤ (i : ℝ) / n) :
    rampFun n i x = 0 := by
  have hmul : (n : ℝ) * x ≤ (i : ℝ) := (le_div_iff₀' (Nat.cast_pos.mpr hn)).mp hx
  dsimp only [rampFun]; rw [min_eq_right (by linarith)]; exact max_eq_left (by linarith)

/-- For `n ≥ 1` and `(i + 1) / n ≤ x`, `rampFun n i x = 1`. -/
theorem rampFun_of_ge {n i : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : ((i + 1 : ℕ) : ℝ) / n ≤ x) :
    rampFun n i x = 1 := by
  have hmul : ((i + 1 : ℕ) : ℝ) ≤ (n : ℝ) * x := (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp hx
  push_cast at hmul
  dsimp only [rampFun]; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one

/-- For `n ≥ 1` and `x ∈ [i / n, (i + 1) / n]`, `rampFun n i x = n * x - i`. -/
theorem rampFun_of_mem_Icc {n i : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx1 : (i : ℝ) / n ≤ x) (hx2 : x ≤ ((i + 1 : ℕ) : ℝ) / n) :
    rampFun n i x = (n : ℝ) * x - (i : ℝ) := by
  have hlo : (i : ℝ) ≤ (n : ℝ) * x := (div_le_iff₀' (Nat.cast_pos.mpr hn)).mp hx1
  have hhi : (n : ℝ) * x ≤ ((i + 1 : ℕ) : ℝ) := (le_div_iff₀' (Nat.cast_pos.mpr hn)).mp hx2
  push_cast at hhi
  dsimp only [rampFun]; rw [min_eq_right (by linarith)]; exact max_eq_right (by linarith)

/-- Total variation of `rampFun n i` on `[0, 1]` is at most `1`. -/
theorem totalVariationOnUnit_rampFun_le_one (n i : ℕ) :
    totalVariationOnUnit (rampFun n i) ≤ 1 := by
  have hev : eVariationOn (rampFun n i) (Set.Icc (0 : ℝ) 1) ≤ 1 := by
    refine iSup_le fun ⟨m, v, hv_mono, _⟩ => ?_
    have hterm : ∀ k ∈ Finset.range m,
        edist (rampFun n i (v (k + 1))) (rampFun n i (v k)) =
          ENNReal.ofReal (rampFun n i (v (k + 1)) - rampFun n i (v k)) := fun k _ => by
      rw [edist_dist, Real.dist_eq, abs_of_nonneg
        (sub_nonneg.mpr (rampFun_monotone n i (hv_mono k.le_succ)))]
    rw [Finset.sum_congr rfl hterm,
      ← ENNReal.ofReal_sum_of_nonneg (fun k _ =>
        sub_nonneg.mpr (rampFun_monotone n i (hv_mono k.le_succ))),
      Finset.sum_range_sub (fun k => rampFun n i (v k))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
    linarith [rampFun_le_one n i (v m), rampFun_nonneg n i (v 0)]
  rw [totalVariationOnUnit_eq]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top hev).trans_eq ENNReal.toReal_one

private noncomputable def rampDerivRaw (n i : ℕ) : ℝ → ℝ :=
  Set.indicator (Set.Ioo ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n)) (fun _ => (n : ℝ))

private lemma memLp_rampDerivRaw (n i : ℕ) : MemLp (rampDerivRaw n i) 1 unitIntervalMeasure :=
  (memLp_const (n : ℝ)).indicator measurableSet_Ioo.nullMeasurableSet

private lemma integral_rampDerivRaw_eq_zero_of_disjoint (n i : ℕ) {u v : ℝ} (huv : u ≤ v)
    (hdisj : Disjoint (Set.Ioo u v) (Set.Ioo ((i : ℝ) / n) (((i + 1 : ℕ) : ℝ) / n))) :
    ∫ t in u..v, rampDerivRaw n i t = 0 := by
  dsimp only [rampDerivRaw]
  rw [intervalIntegral.integral_congr_Ioo_of_le huv (g := fun _ => (0 : ℝ))
    (fun t ht => Set.indicator_of_notMem (Set.disjoint_left.mp hdisj ht) _),
    intervalIntegral.integral_zero]

private lemma integral_rampDerivRaw_eq {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ t in (0 : ℝ)..x, rampDerivRaw n i t = rampFun n i x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let aᵢ : ℝ := (i : ℝ) / n; let bᵢ : ℝ := ((i + 1 : ℕ) : ℝ) / n
  have ha0 : 0 ≤ aᵢ := (div_pos (Nat.cast_pos.mpr hi1) hn_pos).le
  have hab : aᵢ ≤ bᵢ := div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ i)) hn_pos.le
  have hb1 : bᵢ ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
  have hint_sub : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
      IntervalIntegrable (rampDerivRaw n i) volume u v := fun u v hu huv hv =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv).mpr
      (IntegrableOn.mono_set ((memLp_rampDerivRaw n i).integrable le_rfl)
        (Set.Ioc_subset_Ioc hu hv))
  have hint_0_a : ∫ t in (0 : ℝ)..aᵢ, rampDerivRaw n i t = 0 :=
    integral_rampDerivRaw_eq_zero_of_disjoint n i ha0
      (Set.disjoint_left.mpr fun _ ht h => not_lt_of_ge ht.2.le h.1)
  by_cases hxa : x ≤ aᵢ
  · rw [rampFun_of_le (by omega) hxa, integral_rampDerivRaw_eq_zero_of_disjoint n i hx0
      (Set.disjoint_left.mpr fun _ ht h => not_lt_of_ge (ht.2.le.trans hxa) h.1)]
  push Not at hxa
  by_cases hxb : x ≤ bᵢ
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 aᵢ le_rfl ha0 (hab.trans hb1)) (hint_sub aᵢ x ha0 hxa.le hx1)
    rw [← hsplit, hint_0_a, zero_add]; dsimp only [rampDerivRaw]
    rw [intervalIntegral.integral_congr_Ioo_of_le hxa.le (g := fun _ => (n : ℝ))
        (fun t ht => Set.indicator_of_mem
          (show t ∈ Set.Ioo aᵢ bᵢ from ⟨ht.1, ht.2.trans_le hxb⟩) _),
      intervalIntegral.integral_const, smul_eq_mul, rampFun_of_mem_Icc (by omega) hxa.le hxb]
    dsimp only [aᵢ]; field_simp [hn_pos.ne']
  push Not at hxb
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_sub 0 aᵢ le_rfl ha0 (hab.trans hb1)) (hint_sub aᵢ bᵢ ha0 hab hb1)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    ((hint_sub 0 aᵢ le_rfl ha0 (hab.trans hb1)).trans (hint_sub aᵢ bᵢ ha0 hab hb1))
    (hint_sub bᵢ x (ha0.trans hab) hxb.le hx1)
  have hint_a_b : ∫ t in aᵢ..bᵢ, rampDerivRaw n i t = 1 := by
    dsimp only [rampDerivRaw]
    rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun _ => (n : ℝ))
      (fun t ht => Set.indicator_of_mem ht _), intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [aᵢ, bᵢ]; push_cast; field_simp [hn_pos.ne']; ring
  have hint_b_x : ∫ t in bᵢ..x, rampDerivRaw n i t = 0 :=
    integral_rampDerivRaw_eq_zero_of_disjoint n i hxb.le
      (Set.disjoint_left.mpr fun _ ht h => not_lt_of_ge ht.1.le h.2)
  rw [← hsplit2, ← hsplit1, hint_0_a, hint_a_b, hint_b_x, rampFun_of_ge (by omega) hxb.le]; ring

private lemma rampUnit_mem {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    WithLp.toLp 1
      ((⟨fun y : Set.Icc (0 : ℝ) 1 => rampFun n i y,
          (rampFun_continuous n i).comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)),
        (memLp_rampDerivRaw n i).toLp (rampDerivRaw n i)) ∈ absContUnitSubmodule := by
  rw [mem_absContUnitSubmodule_iff]; intro x
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h0 : rampFun n i 0 = 0 :=
    rampFun_of_le (by omega) (div_nonneg (Nat.cast_nonneg i) hn_pos.le)
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) (x : ℝ) →
      (((memLp_rampDerivRaw n i).toLp (rampDerivRaw n i) : ℝ → ℝ) t) = rampDerivRaw n i t := by
    rw [Set.uIoc_of_le x.2.1, ← ae_restrict_iff' measurableSet_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right x.2.2)
      ((memLp_rampDerivRaw n i).coeFn_toLp)
  change rampFun n i x - rampFun n i 0 =
    ∫ t in (0 : ℝ)..(x : ℝ), ((memLp_rampDerivRaw n i).toLp (rampDerivRaw n i) : ℝ → ℝ) t
  rw [h0, sub_zero, intervalIntegral.integral_congr_ae hae,
    integral_rampDerivRaw_eq hn hi1 hin x.2.1 x.2.2]

/-- Piecewise linear ramp element `f_{n, i}` in `AbsContUnitSpace` (`main.tex:228-236`),
equal to `0` on `[0, i/n]`, linear with slope `n` on `[i/n, (i+1)/n]`, and `1` on
`[(i+1)/n, 1]`. -/
noncomputable def rampUnit (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    AbsContUnitSpace :=
  ⟨WithLp.toLp 1
    ((⟨fun y : Set.Icc (0 : ℝ) 1 => rampFun n i y,
        (rampFun_continuous n i).comp continuous_subtype_val⟩ : C(Set.Icc (0 : ℝ) 1, ℝ)),
      (memLp_rampDerivRaw n i).toLp (rampDerivRaw n i)),
    rampUnit_mem hn hi1 hin⟩

/-- Everywhere on `ℝ`, `AbsContUnitSpace.toFun (rampUnit n i hn hi1 hin)` equals `rampFun n i`. -/
@[simp]
theorem rampUnit_toFun (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) (x : ℝ) :
    AbsContUnitSpace.toFun (rampUnit n i hn hi1 hin) x = rampFun n i x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [toFun_eq_projIcc]; change rampFun n i (Set.projIcc (0 : ℝ) 1 zero_le_one x) = rampFun n i x
  rcases le_total x 0 with hx0 | hx0
  · rw [Set.projIcc_of_le_left zero_le_one hx0,
      rampFun_of_le (by omega) (div_nonneg (Nat.cast_nonneg i) hn_pos.le),
      rampFun_of_le (by omega) (hx0.trans (div_nonneg (Nat.cast_nonneg i) hn_pos.le))]
  · rcases le_total 1 x with hx1 | hx1
    · have hb1 : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
      rw [Set.projIcc_of_right_le zero_le_one hx1,
        rampFun_of_ge (by omega) hb1, rampFun_of_ge (by omega) (hb1.trans hx1)]
    · rw [Set.projIcc_of_mem zero_le_one ⟨hx0, hx1⟩]

/-- The `A`-norm of `rampUnit n i` satisfies `‖rampUnit n i‖ ≤ 2` (`main.tex:238`). -/
theorem norm_rampUnit_le_two (n i : ℕ) (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) :
    ‖rampUnit n i hn hi1 hin‖ ≤ 2 := by
  rw [AbsContUnitSpace.norm_eq]
  have hcont_norm : ‖(rampUnit n i hn hi1 hin).1.ofLp.1‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).mpr fun y => ?_
    change |rampFun n i y| ≤ 1
    rw [abs_of_nonneg (rampFun_nonneg n i y)]; exact rampFun_le_one n i y
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      |((rampUnit n i hn hi1 hin).1.ofLp.2 : ℝ → ℝ) t| = rampDerivRaw n i t := by
    rw [Set.uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(memLp_rampDerivRaw n i).coeFn_toLp] with t ht
    have hval : ((rampUnit n i hn hi1 hin).1.ofLp.2 : ℝ → ℝ) t =
        ((memLp_rampDerivRaw n i).toLp (rampDerivRaw n i) : ℝ → ℝ) t := rfl
    rw [hval, ht, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg n) t)]
  have hint_deriv : ∫ x in (0 : ℝ)..1, |((rampUnit n i hn hi1 hin).1.ofLp.2 : ℝ → ℝ) x| = 1 := by
    rw [intervalIntegral.integral_congr_ae hae,
      integral_rampDerivRaw_eq hn hi1 hin zero_le_one le_rfl]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    exact rampFun_of_ge (by omega) ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega)))
  linarith

/-- Lower bound for `|U_n(f_{n, i})|` on `rampUnit n i` (`eq. (1.8)`–`(1.9)`):
`|U_n(f_{n, i})| ≥ |∫_0^{i/n} Q_n(d, b, x) dx| - M - |∫_0^1 Q_n(d, b, x) dx|`. -/
theorem abs_functionalU_rampUnit_ge {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d b : ℕ → ℝ} {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i) (hin : i < n) {M : ℝ}
    (hM : (1 / Real.sqrt (n : ℝ)) *
      Real.sqrt (∫ x in (0 : ℝ)..1, kernelQ φ d b n x ^ 2) ≤ M) :
    |∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d b n x| - M -
      |∫ x in (0 : ℝ)..1, kernelQ φ d b n x| ≤
      |functionalU φ d b n (AbsContUnitSpace.toFun (rampUnit n i hn hi1 hin))| := by
  let u := rampUnit n i hn hi1 hin; have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) hM
  have hbv : BoundedVariationOn (AbsContUnitSpace.toFun u) (Set.Icc (0 : ℝ) 1) :=
    AbsContUnitSpace.boundedVariationOn_toFun u
  rw [functionalU_eq, lemma_1_1 (boundedVariationOn_unit_memLp hbv) (memLp_kernelQ hφ d b n) hn1]
  have hA1_term : ∀ j ∈ Finset.Ico 1 n,
      (AbsContUnitSpace.toFun u ((j : ℝ) / n) -
        AbsContUnitSpace.toFun u (((j + 1 : ℕ) : ℝ) / n)) *
        ∫ x in (0 : ℝ)..((j : ℝ) / n), kernelQ φ d b n x =
        if j = i then -∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d b n x else 0 := by
    intro j hj; rw [Finset.mem_Ico] at hj; simp only [u, rampUnit_toFun]
    rcases lt_trichotomy j i with hlt | hji | hgt
    · rw [rampFun_of_le hn1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hlt.le) hn_pos.le),
        rampFun_of_le hn1
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hlt)) hn_pos.le),
        ite_eq_right hlt.ne]; ring
    · subst hji; rw [rampFun_of_le hn1 le_rfl, rampFun_of_ge hn1 le_rfl, ite_eq_left rfl]; ring
    · rw [rampFun_of_ge hn1
          (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hgt)) hn_pos.le),
        rampFun_of_ge hn1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le),
        ite_eq_right hgt.ne']; ring
  have hA1 : ∑ j ∈ Finset.Ico 1 n,
      (AbsContUnitSpace.toFun u ((j : ℝ) / n) -
        AbsContUnitSpace.toFun u (((j + 1 : ℕ) : ℝ) / n)) *
        ∫ x in (0 : ℝ)..((j : ℝ) / n), kernelQ φ d b n x =
      -∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d b n x := by
    rw [Finset.sum_congr rfl hA1_term, Finset.sum_ite_eq' (Finset.Ico 1 n) i,
      ite_eq_left (Finset.mem_Ico.mpr ⟨hi1, hin⟩)]
  have hA2 : |∑ j ∈ Finset.Icc 1 n,
      ∫ x in (((j - 1 : ℕ) : ℝ) / n)..((j : ℝ) / n),
        (AbsContUnitSpace.toFun u x - AbsContUnitSpace.toFun u ((j : ℝ) / n)) *
          kernelQ φ d b n x| ≤ M := by
    refine (abs_sum_subinterval_le hφ hbv hn1 hM0 hM).trans ?_
    have heq : AbsContUnitSpace.toFun u = rampFun n i := funext (rampUnit_toFun n i hn hi1 hin)
    have htv : totalVariationOnUnit (AbsContUnitSpace.toFun u) ≤ 1 :=
      heq ▸ totalVariationOnUnit_rampFun_le_one n i
    nlinarith
  have hA3 : AbsContUnitSpace.toFun u 1 * ∫ x in (0 : ℝ)..1, kernelQ φ d b n x =
      ∫ x in (0 : ℝ)..1, kernelQ φ d b n x := by
    have hb1 : ((i + 1 : ℕ) : ℝ) / n ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
    simp only [u, rampUnit_toFun, rampFun_of_ge hn1 hb1, one_mul]
  rw [hA1, hA3]
  set S₁ := ∫ x in (0 : ℝ)..((i : ℝ) / n), kernelQ φ d b n x
  set S₂ := ∑ j ∈ Finset.Icc 1 n, ∫ x in (((j - 1 : ℕ) : ℝ) / n)..((j : ℝ) / n),
    (AbsContUnitSpace.toFun u x - AbsContUnitSpace.toFun u ((j : ℝ) / n)) * kernelQ φ d b n x
  set S₃ := ∫ x in (0 : ℝ)..1, kernelQ φ d b n x
  have hbound : |S₁| ≤ |-S₁ + S₂ + S₃| + |S₂| + |S₃| := by
    calc |S₁| = |-S₁| := (abs_neg S₁).symm
      _ = |(-S₁ + S₂ + S₃) - S₂ - S₃| := by congr 1; ring
      _ ≤ |(-S₁ + S₂ + S₃) - S₂| + |S₃| := abs_sub _ _
      _ ≤ |-S₁ + S₂ + S₃| + |S₂| + |S₃| := add_le_add_left (abs_sub _ _) |S₃|
  linarith

/-! ### Bounded linear functionals on `AbsContUnitSpace` and Theorem 3.2 -/

private lemma intervalIntegrable_toFun_mul_kernelQ {φ : ℕ → ℝ → ℝ}
    (hφ : IsOrthonormalSystemOnUnit φ) (d b : ℕ → ℝ) (n : ℕ) (u : AbsContUnitSpace) :
    IntervalIntegrable
      (fun x => AbsContUnitSpace.toFun u x * kernelQ φ d b n x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((boundedVariationOn_unit_memLp
      (AbsContUnitSpace.boundedVariationOn_toFun u)).integrable_mul (memLp_kernelQ hφ d b n))

private noncomputable def functionalULinearMap (φ : ℕ → ℝ → ℝ)
    (hφ : IsOrthonormalSystemOnUnit φ) (d b : ℕ → ℝ) (n : ℕ) :
    AbsContUnitSpace →ₗ[ℝ] ℝ where
  toFun u := functionalU φ d b n (AbsContUnitSpace.toFun u)
  map_add' u v := by
    simp only [functionalU_eq]
    rw [← intervalIntegral.integral_add (intervalIntegrable_toFun_mul_kernelQ hφ d b n u)
      (intervalIntegrable_toFun_mul_kernelQ hφ d b n v)]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [AbsContUnitSpace.toFun_of_mem_Icc _ hx, Submodule.coe_add,
      WithLp.ofLp_add, Prod.fst_add, ContinuousMap.add_apply]; ring
  map_smul' c u := by
    simp only [functionalU_eq, RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only [AbsContUnitSpace.toFun_of_mem_Icc _ hx, SetLike.val_smul,
      WithLp.ofLp_smul, Prod.smul_fst, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- The functional `u ↦ U_n(u)` as a bounded linear functional on the Banach space
`AbsContUnitSpace` (`main.tex:270-271`). -/
noncomputable def functionalUCLM (φ : ℕ → ℝ → ℝ) (hφ : IsOrthonormalSystemOnUnit φ)
    (d b : ℕ → ℝ) (n : ℕ) : AbsContUnitSpace →L[ℝ] ℝ :=
  (functionalULinearMap φ hφ d b n).mkContinuous
    (∫ x in (0 : ℝ)..1, |kernelQ φ d b n x|) fun u => by
    have hQ_int : IntervalIntegrable (kernelQ φ d b n) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (((memLp_kernelQ hφ d b n).mono_exponent one_le_two).integrable le_rfl)
    change |functionalU φ d b n (AbsContUnitSpace.toFun u)| ≤
      (∫ x in (0 : ℝ)..1, |kernelQ φ d b n x|) * ‖u‖
    rw [functionalU_eq]
    calc |∫ x in (0 : ℝ)..1, AbsContUnitSpace.toFun u x * kernelQ φ d b n x|
        ≤ ∫ x in (0 : ℝ)..1, |AbsContUnitSpace.toFun u x * kernelQ φ d b n x| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ x in (0 : ℝ)..1, ‖u‖ * |kernelQ φ d b n x| := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (intervalIntegrable_toFun_mul_kernelQ hφ d b n u).abs
            (hQ_int.abs.const_mul ‖u‖) fun x hx => ?_
          rw [abs_mul, AbsContUnitSpace.toFun_of_mem_Icc u hx]
          have h1 := ContinuousMap.norm_coe_le_norm u.1.ofLp.1 ⟨x, hx⟩
          have h2 : ‖u.1.ofLp.1‖ ≤ ‖u‖ := by
            rw [AbsContUnitSpace.norm_eq]
            exact le_add_of_nonneg_right
              (intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
      _ = (∫ x in (0 : ℝ)..1, |kernelQ φ d b n x|) * ‖u‖ := by
          rw [intervalIntegral.integral_const_mul, mul_comm]

/-- Evaluation of `functionalUCLM` at `u : AbsContUnitSpace`. -/
@[simp]
theorem functionalUCLM_apply (φ : ℕ → ℝ → ℝ) (hφ : IsOrthonormalSystemOnUnit φ)
    (d b : ℕ → ℝ) (n : ℕ) (u : AbsContUnitSpace) :
    functionalUCLM φ hφ d b n u = functionalU φ d b n (AbsContUnitSpace.toFun u) :=
  LinearMap.mkContinuous_apply (functionalULinearMap φ hφ d b n) _ _ u

private lemma limsup_coe_eq_top_of_not_bddAbove {s : ℕ → ℝ} (h : ¬ BddAbove (Set.range s)) :
    Filter.limsup (fun n => ((s n : ℝ) : EReal)) Filter.atTop = ⊤ := by
  by_contra hne
  have hlt := lt_top_iff_ne_top.mpr hne
  rcases EReal.exists_between_coe_real hlt with ⟨B, hB_lt, _⟩
  rcases Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hB_lt
    ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩) with ⟨N, hN⟩
  refine h ⟨max B ((Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ s), ?_⟩
  rintro _ ⟨n, rfl⟩; by_cases hn : N ≤ n
  · exact le_trans (EReal.coe_le_coe_iff.mp (hN n hn).le) (le_max_left _ _)
  · push Not at hn
    exact le_trans
      (Finset.le_sup' s (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))) (le_max_right _ _)

/-- **Theorem 3.2 (`theorem3.2`)**: If `{φ_k}` is an orthonormal system on `[0, 1]`,
`d_n = O(√n / log^2(n + 1))`, and `B_n(d, b)` is unbounded above for some `b ∈ ℓ^2`, then there
exists `g ∈ A` (`AbsContUnitSpace`) such that `{|U_n(g)|}` is unbounded above. -/
theorem theorem_3_2 {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d) {b : ℕ → ℝ} (hb : IsInLittleL2 b)
    (hB : ¬ BddAbove (Set.range (fun n => supPartialKernelIntegral φ d b n))) :
    ∃ g : AbsContUnitSpace,
      ¬ BddAbove (Set.range (fun n => |functionalU φ d b n (AbsContUnitSpace.toFun g)|)) := by
  by_cases hInt : BddAbove (Set.range (fun n => |∫ x in (0 : ℝ)..1, kernelQ φ d b n x|))
  · rcases hInt with ⟨K₀, hK₀⟩; let K : ℝ := max 0 K₀; have hK_nonneg : 0 ≤ K := le_max_left _ _
    have hKn : ∀ n : ℕ, |∫ x in (0 : ℝ)..1, kernelQ φ d b n x| ≤ K := fun n =>
      le_trans (hK₀ ⟨n, rfl⟩) (le_max_right _ _)
    rcases one_div_sqrt_mul_sqrt_integral_sq_kernelQ_bdd hφ hd hb with ⟨M, hM_pos, hM⟩
    by_contra hall; push Not at hall
    have hpt : ∀ u : AbsContUnitSpace, ∃ C, ∀ n : ℕ, ‖functionalUCLM φ hφ d b n u‖ ≤ C := fun u =>
      let ⟨Cu, hCu⟩ := hall u
      ⟨Cu, fun n => by rw [Real.norm_eq_abs, functionalUCLM_apply]; exact hCu ⟨n, rfl⟩⟩
    rcases banach_steinhaus hpt with ⟨C', hC'⟩
    let C : ℝ := max 0 C'; have hC_nonneg : 0 ≤ C := le_max_left _ _
    have hCn : ∀ n : ℕ, ‖functionalUCLM φ hφ d b n‖ ≤ C := fun n =>
      le_trans (hC' n) (le_max_right _ _)
    refine hB ⟨2 * C + M + K, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    by_cases hn2 : 2 ≤ n
    · rw [supPartialKernelIntegral_of_two_le φ d b hn2]
      refine (Finset.sup'_le_iff _ _).mpr fun i hi => ?_; rw [Finset.mem_Ico] at hi
      let u := rampUnit n i hn2 hi.1 hi.2
      have hge := abs_functionalU_rampUnit_ge hφ hn2 hi.1 hi.2 (hM n (by omega))
      have hop : |functionalU φ d b n (AbsContUnitSpace.toFun u)| ≤ 2 * C := by
        calc |functionalU φ d b n (AbsContUnitSpace.toFun u)|
            = ‖functionalUCLM φ hφ d b n u‖ := by rw [Real.norm_eq_abs, functionalUCLM_apply]
          _ ≤ ‖functionalUCLM φ hφ d b n‖ * ‖u‖ := (functionalUCLM φ hφ d b n).le_opNorm u
          _ ≤ C * 2 := mul_le_mul (hCn n) (norm_rampUnit_le_two n i hn2 hi.1 hi.2)
                (norm_nonneg u) hC_nonneg
          _ = 2 * C := mul_comm C 2
      have hKn_i := hKn n; linarith
    · exact le_trans (le_of_eq (by change (if h : 2 ≤ n then _ else 0) = 0; simp [hn2]))
        (by linarith)
  · refine ⟨AbsContUnitSpace.one, fun hb_one => hInt ?_⟩
    rcases hb_one with ⟨C, hC⟩; refine ⟨C, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
    have heq : functionalU φ d b n (AbsContUnitSpace.toFun AbsContUnitSpace.one) =
        ∫ x in (0 : ℝ)..1, kernelQ φ d b n x := by
      simp only [functionalU_eq, AbsContUnitSpace.toFun_one, one_mul]
    rw [← heq]; exact hC ⟨n, rfl⟩

/-- `EReal` `limsup` formulation of Theorem 3.2: whenever `B_n(d, b)` is unbounded above for
some `b ∈ ℓ^2`, there exists `g ∈ A` (`AbsContUnitSpace`) such that
`limsup_{n → ∞} |U_n(g)| = +∞`. -/
theorem theorem_3_2_limsup_eq_top {φ : ℕ → ℝ → ℝ} (hφ : IsOrthonormalSystemOnUnit φ)
    {d : ℕ → ℝ} (hd : HasWeightGrowth d) {b : ℕ → ℝ} (hb : IsInLittleL2 b)
    (hB : ¬ BddAbove (Set.range (fun n => supPartialKernelIntegral φ d b n))) :
    ∃ g : AbsContUnitSpace,
      Filter.limsup (fun n => ((|functionalU φ d b n (AbsContUnitSpace.toFun g)| : ℝ) : EReal))
        Filter.atTop = ⊤ :=
  let ⟨g, hg⟩ := theorem_3_2 hφ hd hb hB; ⟨g, limsup_coe_eq_top_of_not_bddAbove hg⟩

end Papers.arxiv_2308_04403
