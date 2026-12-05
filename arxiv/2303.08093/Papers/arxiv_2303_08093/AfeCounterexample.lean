module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
public import Papers.arxiv_2303_08093.Defs
import PaperLib.NumberTheory.LSeries.CriticalLineZeros.Basic
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Approximate Functional Equation, Static-Weight Counterexample, and Parity Sums

This module formalizes the approximate functional equation for products of primitive Dirichlet
$L$-functions $L(1 - s, \chi) L(s, \overline{\chi})$ in the critical strip and on the critical
line $s = 1/2 + it$, its specialization at the central point $s = 1/2$, an analytic counterexample
refuting the $t$-independent cutoff weight `paperStaticWeight` for $t \neq 0$, and the
parity-separated Gauss-sum weighted averages bridging the approximate functional equation to
`twistedBilinearSum`.

## Main declarations

- `Papers.arxiv_2303_08093.summable_afe_series`: absolute summability of the approximate
  functional equation double Dirichlet series in $0 < \mathrm{Re}(s) < 1$.
- `Papers.arxiv_2303_08093.lemma_ten_afe_strip` and `lemma_ten_afe_repaired`: repaired
  approximate functional equation with the $s$-dependent cutoff weight
  `DirichletCharacter.afeWeight (charParity χ) s`.
- `Papers.arxiv_2303_08093.lemma_ten_afe_central`: exact agreement with `paperStaticWeight` at
  $s = 1/2$ ($t = 0$).
- `Papers.arxiv_2303_08093.lemma_ten_paper_static_weight_counterexample`: genuine-carrier
  counterexample at $p = 3$ and $\chi = \mathrm{oddCharModThree}$ proving that the identity with
  `paperStaticWeight` fails on the critical line for some $t \neq 0$.
- `Papers.arxiv_2303_08093.sum_evenPrimChars_gaussSum_mul_LFunction_mul` and
  `sum_oddPrimChars_gaussSum_mul_LFunction_mul`: parity-separated averages expressing the
  Gauss-sum weighted approximate functional equation in terms of `twistedBilinearSum`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter PaperLib

private lemma conj_char_apply {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  change star (χ x) = χ⁻¹ x
  rw [← MulChar.star_apply, MulChar.star_eq_inv]

/-! ## Approximate functional equation in the critical strip and on the critical line -/

/-- Absolute summability of the approximate functional equation double Dirichlet series in the
open critical strip $0 < \mathrm{Re}(s) < 1$. -/
theorem summable_afe_series {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs0 : 0 < s.re) (hs1 : s.re < 1) (a : ℕ) :
    Summable fun mn : ℕ × ℕ ↦
      if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
      else χ mn.1 * starRingEnd ℂ (χ mn.2) /
        ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
        DirichletCharacter.afeWeight a s (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  have h := DirichletCharacter.summable_afeWeight_term χ hs0 hs1 a
  refine h.congr fun mn ↦ ?_
  split_ifs with h0
  · rfl
  · rw [conj_char_apply]

/-- Repaired approximate functional equation for $L(1 - s, \chi) L(s, \overline{\chi})$ in the
open critical strip $0 < \mathrm{Re}(s) < 1$, using the $s$-dependent cutoff weight
`DirichletCharacter.afeWeight (charParity χ) s`. -/
theorem lemma_ten_afe_strip {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) (hne : χ ≠ 1) {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    χ.LFunction (1 - s) * χ⁻¹.LFunction s =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * starRingEnd ℂ (χ mn.2) /
          ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
          DirichletCharacter.afeWeight (charParity χ) s
            (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  classical
  rw [DirichletCharacter.approxFunctionalEq_LFunction_mul hχ hne hs0 hs1, ← charParity_def]
  congr 1
  refine tsum_congr fun mn ↦ ?_
  split_ifs with h0
  · rfl
  · rw [conj_char_apply]

/-- Repaired approximate functional equation on the critical line $s = 1/2 + it$ for a primitive
character $\chi$ modulo a prime $p$. -/
theorem lemma_ten_afe_repaired {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ∈ primChars p) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    χ.LFunction (1 - s) * χ⁻¹.LFunction s =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * starRingEnd ℂ (χ mn.2) /
          ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
          DirichletCharacter.afeWeight (charParity χ) s
            (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
  have hprim : χ.IsPrimitive := mem_primChars_iff_isPrimitive.mp hχ
  have hne : χ ≠ 1 := mem_primChars.mp hχ
  have hre : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  exact lemma_ten_afe_strip hprim hne (by rw [hre]; norm_num) (by rw [hre]; norm_num)

/-- At the central point $s = 1/2$ ($t = 0$), the $s$-dependent cutoff weight coincides with
`paperStaticWeight`, so the static-weight approximate functional equation holds identically. -/
theorem lemma_ten_afe_central {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ∈ primChars p) :
    χ.LFunction (1 / 2 : ℂ) * χ⁻¹.LFunction (1 / 2 : ℂ) =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
        else χ mn.1 * starRingEnd ℂ (χ mn.2) /
          ((mn.1 : ℂ) ^ (1 / 2 : ℂ) * (mn.2 : ℂ) ^ (1 / 2 : ℂ)) *
          paperStaticWeight (charParity χ) (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
  have h := lemma_ten_afe_repaired hχ 0
  have hs0 : (1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (1 / 2 : ℂ) := by simp
  have h1s : (1 : ℂ) - (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  simpa only [hs0, h1s, paperStaticWeight_def] using h

/-! ## Counterexample refuting `paperStaticWeight` on the critical line for $t \neq 0$ -/

/-- The unique odd Dirichlet character modulo $3$ belongs to `primChars 3`. -/
theorem oddCharModThree_mem_primChars :
    DirichletCharacter.oddCharModThree ∈ primChars 3 :=
  mem_primChars.mpr DirichletCharacter.oddCharModThree_ne_one

private noncomputable def staticAfeTermModThree (s : ℂ) (mn : ℕ × ℕ) : ℂ :=
  let χ : DirichletCharacter ℂ 3 := DirichletCharacter.oddCharModThree
  if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
  else χ mn.1 * starRingEnd ℂ (χ mn.2) /
    ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
    paperStaticWeight (charParity χ) (((mn.1 : ℝ) * (mn.2 : ℝ)) / (3 : ℝ))

private noncomputable def staticAfeRhsModThree (s : ℂ) : ℂ :=
  2 * ∑' mn : ℕ × ℕ, staticAfeTermModThree s mn

private noncomputable def lProdModThree (s : ℂ) : ℂ :=
  DirichletCharacter.oddCharModThree.LFunction (1 - s) *
    DirichletCharacter.oddCharModThree⁻¹.LFunction s

private lemma exists_summable_bound_staticAfeTermModThree {A : ℝ} (hA : 0 < A) :
    ∃ u : ℕ × ℕ → ℝ, Summable u ∧
      ∀ (mn : ℕ × ℕ) (s : ℂ), |s.re| ≤ A → ‖staticAfeTermModThree s mn‖ ≤ u mn := by
  let χ : DirichletCharacter ℂ 3 := DirichletCharacter.oddCharModThree
  obtain ⟨C, hC_pos, hbd⟩ := DirichletCharacter.exists_norm_afeWeight_le (charParity χ)
    (s := (1 / 2 : ℂ)) (by norm_num) (by norm_num) (c := A + 3) (by positivity)
  have hsum1 : Summable fun m : ℕ ↦ (m : ℝ) ^ (-4 : ℝ) := by
    rw [Real.summable_nat_rpow]; norm_num
  have hsum2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-3 : ℝ) := by
    rw [Real.summable_nat_rpow]; norm_num
  let K : ℝ := C * (3 : ℝ) ^ (A + 3)
  let u : ℕ × ℕ → ℝ := fun mn ↦ K * ((mn.1 : ℝ) ^ (-4 : ℝ) * (mn.2 : ℝ) ^ (-3 : ℝ))
  have hu_sum : Summable u :=
    (hsum1.mul_of_nonneg hsum2 (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mul_left K
  refine ⟨u, hu_sum, fun mn s hs ↦ ?_⟩
  simp only [staticAfeTermModThree]
  split_ifs with h0
  · rw [norm_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · push Not at h0
    have hm_pos_nat : 0 < mn.1 := Nat.pos_of_ne_zero h0.1
    have hn_pos_nat : 0 < mn.2 := Nat.pos_of_ne_zero h0.2
    have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hm_ge1 : (1 : ℝ) ≤ (mn.1 : ℝ) := by exact_mod_cast hm_pos_nat
    have hn_ge1 : (1 : ℝ) ≤ (mn.2 : ℝ) := by exact_mod_cast hn_pos_nat
    have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / 3 := by positivity
    rw [norm_mul, norm_div, norm_mul, norm_mul,
      Complex.norm_natCast_cpow_of_pos hm_pos_nat,
      Complex.norm_natCast_cpow_of_pos hn_pos_nat,
      Complex.sub_re, Complex.one_re, paperStaticWeight_def]
    have hχ1 : ‖χ mn.1‖ ≤ 1 := χ.norm_le_one _
    have hχ2 : ‖starRingEnd ℂ (χ mn.2)‖ ≤ 1 := by
      rw [conj_char_apply]
      exact χ⁻¹.norm_le_one _
    have hnum : ‖χ mn.1‖ * ‖starRingEnd ℂ (χ mn.2)‖ ≤ 1 := by
      nlinarith [norm_nonneg (χ mn.1), norm_nonneg (starRingEnd ℂ (χ mn.2))]
    have hW : ‖DirichletCharacter.afeWeight (charParity χ) (1 / 2)
        ((mn.1 : ℝ) * (mn.2 : ℝ) / 3)‖ ≤
        K * ((mn.1 : ℝ) ^ (-(A + 3)) * (mn.2 : ℝ) ^ (-(A + 3))) := by
      have h1 := hbd ((mn.1 : ℝ) * (mn.2 : ℝ) / 3) hy_pos
      have hrpow : ((mn.1 : ℝ) * (mn.2 : ℝ) / 3) ^ (-(A + 3)) =
          (3 : ℝ) ^ (A + 3) * ((mn.1 : ℝ) ^ (-(A + 3)) * (mn.2 : ℝ) ^ (-(A + 3))) := by
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow hm_pos.le hn_pos.le,
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 3), div_inv_eq_mul]
        ring
      rw [hrpow] at h1
      calc ‖DirichletCharacter.afeWeight (charParity χ) (1 / 2)
              ((mn.1 : ℝ) * (mn.2 : ℝ) / 3)‖
          ≤ C * ((3 : ℝ) ^ (A + 3) *
              ((mn.1 : ℝ) ^ (-(A + 3)) * (mn.2 : ℝ) ^ (-(A + 3)))) := h1
        _ = K * ((mn.1 : ℝ) ^ (-(A + 3)) * (mn.2 : ℝ) ^ (-(A + 3))) := by
              dsimp only [K]; ring
    have hden_pos : 0 < (mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re := by positivity
    have hre_bounds := abs_le.mp hs
    have hexp1 : s.re - 1 - (A + 3) ≤ -4 := by linarith
    have hexp2 : -s.re - (A + 3) ≤ -3 := by linarith
    have hm_rpow : (mn.1 : ℝ) ^ (-(A + 3)) / (mn.1 : ℝ) ^ (1 - s.re) ≤ (mn.1 : ℝ) ^ (-4 : ℝ) := by
      rw [← Real.rpow_sub hm_pos]
      refine Real.rpow_le_rpow_of_exponent_le hm_ge1 ?_
      linarith
    have hn_rpow : (mn.2 : ℝ) ^ (-(A + 3)) / (mn.2 : ℝ) ^ s.re ≤ (mn.2 : ℝ) ^ (-3 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      linarith
    calc ‖χ mn.1‖ * ‖starRingEnd ℂ (χ mn.2)‖ /
            ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
            ‖DirichletCharacter.afeWeight (charParity χ) (1 / 2)
              ((mn.1 : ℝ) * (mn.2 : ℝ) / 3)‖
        ≤ 1 / ((mn.1 : ℝ) ^ (1 - s.re) * (mn.2 : ℝ) ^ s.re) *
            (K * ((mn.1 : ℝ) ^ (-(A + 3)) * (mn.2 : ℝ) ^ (-(A + 3)))) := by
          gcongr
      _ = K * (((mn.1 : ℝ) ^ (-(A + 3)) / (mn.1 : ℝ) ^ (1 - s.re)) *
            ((mn.2 : ℝ) ^ (-(A + 3)) / (mn.2 : ℝ) ^ s.re)) := by
          field_simp
      _ ≤ K * ((mn.1 : ℝ) ^ (-4 : ℝ) * (mn.2 : ℝ) ^ (-3 : ℝ)) := by
          gcongr

private lemma differentiable_staticAfeTermModThree (mn : ℕ × ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ staticAfeTermModThree s mn) := by
  simp only [staticAfeTermModThree]
  split_ifs with h0
  · exact differentiable_const 0
  · push Not at h0
    have hm0 : (mn.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0.1
    have hn0 : (mn.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0.2
    have h1 : Differentiable ℂ (fun s : ℂ ↦ (mn.1 : ℂ) ^ (1 - s)) :=
      (differentiable_const 1 |>.sub differentiable_id).const_cpow (Or.inl hm0)
    have h2 : Differentiable ℂ (fun s : ℂ ↦ (mn.2 : ℂ) ^ s) :=
      differentiable_id.const_cpow (Or.inl hn0)
    have hden : ∀ s : ℂ, (mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s ≠ 0 := fun s ↦
      mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))
        (Complex.cpow_ne_zero_iff.mpr (Or.inl hn0))
    exact ((differentiable_const _).div (h1.mul h2) hden).mul (differentiable_const _)

private lemma differentiable_staticAfeRhsModThree :
    Differentiable ℂ staticAfeRhsModThree := by
  intro s₀
  let A : ℝ := |s₀.re| + 1
  have hA : 0 < A := by positivity
  obtain ⟨u, hu_sum, hu_bd⟩ := exists_summable_bound_staticAfeTermModThree hA
  let U : Set ℂ := {s : ℂ | |s.re| < A}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const
  have hs₀ : s₀ ∈ U := by
    change |s₀.re| < |s₀.re| + 1
    linarith
  have htsum_diffOn :
      DifferentiableOn ℂ (fun s : ℂ ↦ ∑' mn : ℕ × ℕ, staticAfeTermModThree s mn) U :=
    Complex.differentiableOn_tsum_of_summable_norm hu_sum
      (fun mn ↦ (differentiable_staticAfeTermModThree mn).differentiableOn)
      hU_open (fun mn s hs ↦ hu_bd mn s (le_of_lt hs))
  have htsum_diffAt :
      DifferentiableAt ℂ (fun s : ℂ ↦ ∑' mn : ℕ × ℕ, staticAfeTermModThree s mn) s₀ :=
    htsum_diffOn.differentiableAt (hU_open.mem_nhds hs₀)
  exact (differentiableAt_const (2 : ℂ)).mul htsum_diffAt

private lemma differentiable_lProdModThree :
    Differentiable ℂ lProdModThree := by
  intro s
  have hne : DirichletCharacter.oddCharModThree ≠ 1 := DirichletCharacter.oddCharModThree_ne_one
  have hne_inv : DirichletCharacter.oddCharModThree⁻¹ ≠ 1 := by
    rw [DirichletCharacter.oddCharModThree_inv]
    exact hne
  have h1 :
      DifferentiableAt ℂ (fun z : ℂ ↦ DirichletCharacter.oddCharModThree.LFunction (1 - z)) s :=
    (DirichletCharacter.differentiableAt_LFunction _ (1 - s) (Or.inr hne)).comp s
      ((differentiableAt_const 1).sub differentiableAt_id)
  have h2 : DifferentiableAt ℂ DirichletCharacter.oddCharModThree⁻¹.LFunction s :=
    DirichletCharacter.differentiableAt_LFunction _ s (Or.inr hne_inv)
  exact h1.mul h2

private lemma exists_bound_staticAfeRhsModThree_re_three :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖staticAfeRhsModThree ((3 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨u, hu_sum, hu_bd⟩ := exists_summable_bound_staticAfeTermModThree (A := 3) (by norm_num)
  have hu_nonneg : ∀ mn : ℕ × ℕ, 0 ≤ u mn := fun mn ↦
    le_trans (norm_nonneg _) (hu_bd mn 0 (by simp))
  refine ⟨2 * ∑' mn : ℕ × ℕ, u mn,
    mul_nonneg (by norm_num) (tsum_nonneg hu_nonneg), fun t ↦ ?_⟩
  simp only [staticAfeRhsModThree, norm_mul, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hre : |((3 : ℂ) + (t : ℂ) * Complex.I).re| ≤ 3 := by simp
  have hterm : ∀ mn : ℕ × ℕ,
      ‖staticAfeTermModThree ((3 : ℂ) + (t : ℂ) * Complex.I) mn‖ ≤ u mn :=
    fun mn ↦ hu_bd mn _ hre
  have hsum_norm : Summable (fun mn : ℕ × ℕ ↦
      ‖staticAfeTermModThree ((3 : ℂ) + (t : ℂ) * Complex.I) mn‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hu_sum
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm hu_sum)

private lemma exists_linear_lower_bound_lProdModThree_re_three :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ T : ℝ, 1 ≤ T ∧
      ∀ t : ℝ, 2 * T ≤ t → c₀ * (t / 2) ≤ ‖lProdModThree ((3 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  obtain ⟨T₁, hT₁, hΓ_ge⟩ := CriticalLineZeros.exists_norm_Gamma_ge_on_line 2
  obtain ⟨C₂, hC₂_pos, T₂, hT₂, hΓ_le⟩ :=
    CriticalLineZeros.exists_norm_Gamma_le_on_strip (-1 / 2) (-1 / 2)
  let c₀ : ℝ :=
    Real.pi ^ (-5 / 2 : ℝ) * (9 : ℝ) * Real.sqrt 3 * (1 / 4 : ℝ) *
      (Real.sqrt (Real.pi / 2) / C₂)
  have hc₀_pos : 0 < c₀ := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  refine ⟨c₀, hc₀_pos, max T₁ T₂, le_trans hT₁ (le_max_left _ _), fun t ht ↦ ?_⟩
  let χ : DirichletCharacter ℂ 3 := DirichletCharacter.oddCharModThree
  let s : ℂ := (3 : ℂ) + (t : ℂ) * Complex.I
  let u : ℝ := t / 2
  have hu_ge : max T₁ T₂ ≤ u := by dsimp only [u]; linarith
  have hu_ge1 : 1 ≤ u := le_trans (le_trans hT₁ (le_max_left _ _)) hu_ge
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
  have hpar : charParity χ = 1 := charParity_odd DirichletCharacter.odd_oddCharModThree
  have harg1 : (s + (charParity χ : ℂ)) / 2 = (2 : ℂ) + (u : ℂ) * Complex.I := by
    rw [hpar]
    dsimp only [s, u]
    push_cast
    ring
  have harg2 : ((1 - s) + (charParity χ : ℂ)) / 2 =
      ((-1 / 2 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * Complex.I := by
    rw [hpar]
    dsimp only [s, u]
    push_cast
    ring
  have hΓ'_ne : Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0 := by
    rw [harg1]
    exact Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hΓ_ne : Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) ≠ 0 := by
    rw [harg2]
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have him := congrArg Complex.im hm
    simp at him
    linarith
  have hfe : χ⁻¹.LFunction (1 - s) =
      Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * ((3 : ℕ) : ℂ) ^ (s - 1) *
        (Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
          Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)) *
        starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) * χ.LFunction s :=
    fe_LFunction (d := 3) (by decide) DirichletCharacter.isPrimitive_oddCharModThree
      (s := s) hΓ_ne hΓ'_ne
  have hs_re : (3 : ℝ) ≤ s.re := by simp [s]
  have hL_ge : (1 / 2 : ℝ) ≤ ‖χ.LFunction s‖ :=
    DirichletCharacter.half_le_norm_LFunction_of_three_le_re χ hs_re
  have hnorm_gauss : ‖starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)‖ = Real.sqrt 3 := by
    rw [starRingEnd_apply, norm_star,
      DirichletCharacter.norm_gaussSum_stdAddChar DirichletCharacter.isPrimitive_oddCharModThree]
    norm_num
  have hnorm_pi : ‖(Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s)‖ = Real.pi ^ (-5 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp only [s, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
    norm_num
  have hnorm_three : ‖((3 : ℕ) : ℂ) ^ (s - 1)‖ = 9 := by
    rw [Complex.norm_natCast_cpow_of_pos (by decide : 0 < 3)]
    have hre3 : (s - 1).re = 2 := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
      norm_num
    rw [hre3]
    norm_num
  have hnorm_I : ‖Complex.I ^ charParity χ‖ = 1 := by
    rw [hpar, pow_one, Complex.norm_I]
  have hΓ_num : Real.sqrt (Real.pi / 2) * u ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi / 2) * u) ≤
      ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2)‖ := by
    rw [harg1]
    have h1 := hΓ_ge u (by rw [abs_of_pos hu_pos]; exact le_trans (le_max_left _ _) hu_ge)
    rw [abs_of_pos hu_pos] at h1
    have hexp : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
    simpa only [hexp, Complex.ofReal_ofNat] using h1
  have hΓ_den : ‖Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ ≤
      C₂ * u ^ (-1 : ℝ) * Real.exp (-(Real.pi / 2) * u) := by
    rw [harg2]
    let z₂ : ℂ := ((-1 / 2 : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * Complex.I
    have hz₂_re : z₂.re = -1 / 2 := by simp [z₂]
    have hz₂_im : z₂.im = -u := by simp [z₂]
    have habs : |z₂.im| = u := by rw [hz₂_im, abs_neg, abs_of_pos hu_pos]
    have h2 := hΓ_le z₂ (by rw [hz₂_re]; exact ⟨le_rfl, le_rfl⟩)
      (by rw [habs]; exact le_trans (le_max_right _ _) hu_ge)
    rw [hz₂_re, habs] at h2
    have hexp : (-1 / 2 : ℝ) - 1 / 2 = -1 := by norm_num
    simpa only [hexp] using h2
  have hΓ_den_pos : 0 < ‖Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ :=
    norm_pos_iff.mpr hΓ_ne
  have hratio : Real.sqrt (Real.pi / 2) / C₂ * u ≤
      ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
        Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ := by
    rw [norm_div]
    have hexp_pos : 0 < Real.exp (-(Real.pi / 2) * u) := Real.exp_pos _
    have hu_rpow1 : (1 : ℝ) ≤ u ^ (3 / 2 : ℝ) := Real.one_le_rpow hu_ge1 (by norm_num)
    have hnum_ge : Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * u) ≤
        ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2)‖ := by
      refine le_trans ?_ hΓ_num
      have hsq : Real.sqrt (Real.pi / 2) * 1 * Real.exp (-(Real.pi / 2) * u) ≤
          Real.sqrt (Real.pi / 2) * u ^ (3 / 2 : ℝ) * Real.exp (-(Real.pi / 2) * u) := by
        gcongr
      simpa only [mul_one] using hsq
    have hden_le : ‖Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ ≤
        C₂ * u⁻¹ * Real.exp (-(Real.pi / 2) * u) := by
      simpa only [Real.rpow_neg_one] using hΓ_den
    have hden_rhs_pos : 0 < C₂ * u⁻¹ * Real.exp (-(Real.pi / 2) * u) := by positivity
    calc Real.sqrt (Real.pi / 2) / C₂ * u
        = (Real.sqrt (Real.pi / 2) * Real.exp (-(Real.pi / 2) * u)) /
            (C₂ * u⁻¹ * Real.exp (-(Real.pi / 2) * u)) := by
          field_simp [hC₂_pos.ne', hu_pos.ne', hexp_pos.ne']
      _ ≤ ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2)‖ /
            ‖Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ := by
          exact div_le_div₀ (by positivity) hnum_ge hΓ_den_pos hden_le
  have hlProd_eq : ‖lProdModThree s‖ = ‖χ⁻¹.LFunction (1 - s)‖ * ‖χ.LFunction s‖ := by
    simp only [lProdModThree, χ, DirichletCharacter.oddCharModThree_inv, norm_mul]
  rw [hlProd_eq, hfe]
  simp only [norm_mul, hnorm_I, hnorm_pi, hnorm_three, hnorm_gauss, one_mul]
  have hL_sq : (1 / 4 : ℝ) ≤ ‖χ.LFunction s‖ * ‖χ.LFunction s‖ := by nlinarith
  have hpi_nn : 0 ≤ Real.pi ^ (-5 / 2 : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
  calc c₀ * u
      = Real.pi ^ (-5 / 2 : ℝ) * 9 * (Real.sqrt (Real.pi / 2) / C₂ * u) *
          Real.sqrt 3 * (1 / 4 : ℝ) := by dsimp only [c₀]; ring
    _ ≤ Real.pi ^ (-5 / 2 : ℝ) * 9 *
          ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
            Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ *
          Real.sqrt 3 * (‖χ.LFunction s‖ * ‖χ.LFunction s‖) := by
        gcongr
    _ = Real.pi ^ (-5 / 2 : ℝ) * 9 *
          ‖Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
            Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)‖ *
          Real.sqrt 3 * ‖χ.LFunction s‖ * ‖χ.LFunction s‖ := by ring

/-- Genuine-carrier counterexample at prime modulus $p = 3$ and primitive character
$\chi = \mathrm{oddCharModThree}$ showing that replacing the $s$-dependent weight
`DirichletCharacter.afeWeight (charParity χ) s` by the $t$-independent `paperStaticWeight`
falsifies the approximate functional equation on the critical line $s = 1/2 + it$ for some
$t \neq 0$. -/
theorem lemma_ten_paper_static_weight_counterexample :
    ∃ t : ℝ, t ≠ 0 ∧
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      let χ : DirichletCharacter ℂ 3 := DirichletCharacter.oddCharModThree
      χ.LFunction (1 - s) * χ⁻¹.LFunction s ≠
        2 * ∑' mn : ℕ × ℕ,
          if mn.1 = 0 ∨ mn.2 = 0 then (0 : ℂ)
          else χ mn.1 * starRingEnd ℂ (χ mn.2) /
            ((mn.1 : ℂ) ^ (1 - s) * (mn.2 : ℂ) ^ s) *
            paperStaticWeight (charParity χ) (((mn.1 : ℝ) * (mn.2 : ℝ)) / (3 : ℝ)) := by
  by_contra h
  push Not at h
  have hfreq : ∃ᶠ z in nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ,
      lProdModThree z = staticAfeRhsModThree z := by
    let seq : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I
    have htend : Filter.Tendsto seq Filter.atTop (nhdsWithin (1 / 2 : ℂ) {(1 / 2 : ℂ)}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq ?_ ?_
      · have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1) : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h1 : Filter.Tendsto
            (fun n : ℕ ↦ (1 / 2 : ℂ) + ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) * Complex.I)
            Filter.atTop (nhds ((1 / 2 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul
            tendsto_const_nhds)
        simpa [seq] using h1
      · refine Filter.Eventually.of_forall fun n ↦ ?_
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro heq
        have him : (seq n).im = (1 / 2 : ℂ).im := congrArg Complex.im heq
        have hseq_im : (seq n).im = 1 / ((n : ℝ) + 1) := by
          simp only [seq, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
            Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
            Complex.I_re, mul_zero, add_zero, zero_add]
        have hhalf_im : (1 / 2 : ℂ).im = 0 := by simp
        rw [hseq_im, hhalf_im] at him
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact hpos.ne' him
    have hev : ∀ n : ℕ, lProdModThree (seq n) = staticAfeRhsModThree (seq n) := fun n ↦ by
      have ht_ne : (1 / ((n : ℝ) + 1) : ℝ) ≠ 0 := by positivity
      exact not_ne_iff.mp (h (1 / ((n : ℝ) + 1)) ht_ne)
    exact htend.frequently (Filter.Eventually.of_forall hev).frequently
  have hL_ana : AnalyticOnNhd ℂ lProdModThree Set.univ :=
    differentiable_lProdModThree.differentiableOn.analyticOnNhd isOpen_univ
  have hR_ana : AnalyticOnNhd ℂ staticAfeRhsModThree Set.univ :=
    differentiable_staticAfeRhsModThree.differentiableOn.analyticOnNhd isOpen_univ
  have heq_univ : Set.EqOn lProdModThree staticAfeRhsModThree Set.univ :=
    hL_ana.eqOn_of_preconnected_of_frequently_eq hR_ana isPreconnected_univ
      (Set.mem_univ _) hfreq
  obtain ⟨M, _, hM⟩ := exists_bound_staticAfeRhsModThree_re_three
  obtain ⟨c₀, hc₀_pos, T, _, hc₀⟩ := exists_linear_lower_bound_lProdModThree_re_three
  let u : ℝ := max T ((M + 1) / c₀)
  let t : ℝ := 2 * u
  have ht_ge : 2 * T ≤ t := by
    dsimp only [t, u]
    linarith [le_max_left T ((M + 1) / c₀)]
  have hlower : M + 1 ≤ ‖lProdModThree ((3 : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have h1 := hc₀ t ht_ge
    have hu_eq : t / 2 = u := by dsimp only [t]; ring
    rw [hu_eq] at h1
    have h2 : M + 1 ≤ c₀ * u := by
      have hle : (M + 1) / c₀ ≤ u := le_max_right T ((M + 1) / c₀)
      calc M + 1 = c₀ * ((M + 1) / c₀) := by field_simp [hc₀_pos.ne']
        _ ≤ c₀ * u := mul_le_mul_of_nonneg_left hle hc₀_pos.le
    exact h2.trans h1
  have hupper : ‖staticAfeRhsModThree ((3 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ M := hM t
  have heq_t : lProdModThree ((3 : ℂ) + (t : ℂ) * Complex.I) =
      staticAfeRhsModThree ((3 : ℂ) + (t : ℂ) * Complex.I) :=
    heq_univ (Set.mem_univ _)
  rw [heq_t] at hlower
  linarith

/-! ## Parity-separated averages bridging the AFE to `twistedBilinearSum` -/

/-- Absolute summability of the double Dirichlet series defining `twistedBilinearSum` when
weighted by `DirichletCharacter.afeWeight a (1 / 2 + τ * I)`. -/
theorem summable_twistedBilinearSum_afeWeight (q : ℕ) [NeZero q] (A : ZMod q) (τ : ℝ) (a : ℕ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    Summable fun mn : ℕ × ℕ ↦
      if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) q then (0 : ℂ)
      else
        ZMod.stdAddChar (A * (mn.1 : ZMod q) * ((mn.2 : ZMod q))⁻¹) /
          ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
          DirichletCharacter.afeWeight a z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  intro z
  have hz_re : z.re = 1 / 2 := by simp [z]
  obtain ⟨C, hC_pos, hbd⟩ := DirichletCharacter.exists_norm_afeWeight_le a
    (s := z) (by rw [hz_re]; norm_num) (by rw [hz_re]; norm_num) (c := 2) two_pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsum : Summable fun m : ℕ ↦ (m : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [Real.summable_nat_rpow]; norm_num
  have hprod : Summable fun mn : ℕ × ℕ ↦
      (C * (q : ℝ) ^ (2 : ℝ)) * ((mn.1 : ℝ) ^ (-(5 / 2 : ℝ)) * (mn.2 : ℝ) ^ (-(5 / 2 : ℝ))) :=
    (hsum.mul_of_nonneg hsum (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mul_left _
  refine Summable.of_norm_bounded hprod fun mn ↦ ?_
  split_ifs with h0
  · rw [norm_zero]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  · push Not at h0
    have hm_pos_nat : 0 < mn.1 := Nat.pos_of_ne_zero h0.1
    have hn_pos_nat : 0 < mn.2 := Nat.pos_of_ne_zero h0.2.1
    have hm_pos : (0 : ℝ) < (mn.1 : ℝ) := Nat.cast_pos.mpr hm_pos_nat
    have hn_pos : (0 : ℝ) < (mn.2 : ℝ) := Nat.cast_pos.mpr hn_pos_nat
    have hy_pos : (0 : ℝ) < (mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ) := by positivity
    rw [norm_mul, norm_div, norm_mul,
      Complex.norm_natCast_cpow_of_pos hm_pos_nat,
      Complex.norm_natCast_cpow_of_pos hn_pos_nat,
      Complex.sub_re, Complex.one_re, hz_re]
    have hadd : ‖ZMod.stdAddChar (A * (mn.1 : ZMod q) * ((mn.2 : ZMod q))⁻¹)‖ = 1 := by
      rw [← ZMod.stdExpChar_eq_stdAddChar]
      exact ZMod.norm_stdExpChar q _
    rw [hadd]
    have hW := hbd _ hy_pos
    have hrpow : ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ)) ^ (-(2 : ℝ)) =
        (q : ℝ) ^ (2 : ℝ) * ((mn.1 : ℝ) ^ (-(2 : ℝ)) * (mn.2 : ℝ) ^ (-(2 : ℝ))) := by
      rw [Real.div_rpow (by positivity) hq_pos.le, Real.mul_rpow hm_pos.le hn_pos.le,
        Real.rpow_neg hq_pos.le, div_inv_eq_mul]
      ring
    rw [hrpow] at hW
    have hm_comb : (mn.1 : ℝ) ^ (-(2 : ℝ)) / (mn.1 : ℝ) ^ (1 / 2 : ℝ) =
        (mn.1 : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hm_pos]; norm_num
    have hn_comb : (mn.2 : ℝ) ^ (-(2 : ℝ)) / (mn.2 : ℝ) ^ (1 - (1 / 2 : ℝ)) =
        (mn.2 : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hn_pos]; norm_num
    calc 1 / ((mn.1 : ℝ) ^ (1 / 2 : ℝ) * (mn.2 : ℝ) ^ (1 - (1 / 2 : ℝ))) *
            ‖DirichletCharacter.afeWeight a z ((mn.1 : ℝ) * (mn.2 : ℝ) / (q : ℝ))‖
        ≤ 1 / ((mn.1 : ℝ) ^ (1 / 2 : ℝ) * (mn.2 : ℝ) ^ (1 - (1 / 2 : ℝ))) *
            (C * ((q : ℝ) ^ (2 : ℝ) *
              ((mn.1 : ℝ) ^ (-(2 : ℝ)) * (mn.2 : ℝ) ^ (-(2 : ℝ))))) := by
          gcongr
      _ = (C * (q : ℝ) ^ (2 : ℝ)) *
            (((mn.1 : ℝ) ^ (-(2 : ℝ)) / (mn.1 : ℝ) ^ (1 / 2 : ℝ)) *
              ((mn.2 : ℝ) ^ (-(2 : ℝ)) / (mn.2 : ℝ) ^ (1 - (1 / 2 : ℝ)))) := by
          field_simp
      _ = (C * (q : ℝ) ^ (2 : ℝ)) *
            ((mn.1 : ℝ) ^ (-(5 / 2 : ℝ)) * (mn.2 : ℝ) ^ (-(5 / 2 : ℝ))) := by
          rw [hm_comb, hn_comb]

private lemma summable_coprime_afeWeight_principal (q : ℕ) [NeZero q] (τ : ℝ) (a : ℕ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    Summable fun mn : ℕ × ℕ ↦
      if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) q then (0 : ℂ)
      else
        ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
          DirichletCharacter.afeWeight a z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  intro z
  have h := summable_twistedBilinearSum_afeWeight q 0 τ a
  refine h.congr fun mn ↦ ?_
  split_ifs with h0
  · rfl
  · dsimp only [z]
    rw [zero_mul, zero_mul, AddChar.map_zero_eq_one, one_div]

private lemma afe_series_swap_coprime {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p}
    (hχ : χ ∈ primChars p) (τ : ℝ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    χ.LFunction (1 - z) * χ⁻¹.LFunction z =
      2 * ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
        else χ mn.2 * starRingEnd ℂ (χ mn.1) /
          ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
          DirichletCharacter.afeWeight (charParity χ) z
            (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
  intro z
  rw [lemma_ten_afe_repaired hχ τ]
  congr 1
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun mn ↦ ?_
  by_cases h1 : mn.2 = 0 ∨ mn.1 = 0
  · have h2 : mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p := by tauto
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h1, h2, ↓reduceIte]
  · by_cases h2 : mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p
    · rcases h2 with h2 | h2 | hcop
      · exact (h1 (Or.inr h2)).elim
      · exact (h1 (Or.inl h2)).elim
      · have h2' : mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p := Or.inr (Or.inr hcop)
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h1, h2', ↓reduceIte]
        have hzero : χ mn.2 * starRingEnd ℂ (χ mn.1) = 0 := by
          have hnotunit : ¬ IsUnit ((mn.1 * mn.2 : ℕ) : ZMod p) := by
            rwa [ZMod.isUnit_iff_coprime]
          rw [Nat.cast_mul, IsUnit.mul_iff, not_and_or] at hnotunit
          rcases hnotunit with h1' | h2'
          · rw [MulChar.map_nonunit χ h1', map_zero, mul_zero]
          · rw [MulChar.map_nonunit χ h2', zero_mul]
        rw [hzero, zero_div, zero_mul]
    · simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, h1, h2, ↓reduceIte, z]
      rw [mul_comm ((mn.2 : ℂ) ^ _), mul_comm (mn.2 : ℝ)]

private lemma summable_afe_series_swap_coprime {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (τ : ℝ) (a : ℕ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    Summable fun mn : ℕ × ℕ ↦
      if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
      else χ mn.2 * starRingEnd ℂ (χ mn.1) /
        ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
        DirichletCharacter.afeWeight a z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
  intro z
  have h := (summable_twistedBilinearSum_afeWeight p 0 τ a).norm
  refine Summable.of_norm_bounded h fun mn ↦ ?_
  split_ifs with h0
  · simp
  · dsimp only [z]
    simp only [norm_mul, norm_div]
    have hadd : ‖ZMod.stdAddChar ((0 : ZMod p) * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹)‖ = 1 := by
      rw [← ZMod.stdExpChar_eq_stdAddChar]
      exact ZMod.norm_stdExpChar p _
    rw [hadd]
    have hχ1 : ‖χ mn.2‖ ≤ 1 := χ.norm_le_one _
    have hχ2 : ‖starRingEnd ℂ (χ mn.1)‖ ≤ 1 := by
      rw [conj_char_apply]
      exact χ⁻¹.norm_le_one _
    have hnum : ‖χ mn.2‖ * ‖starRingEnd ℂ (χ mn.1)‖ ≤ 1 := by
      nlinarith [norm_nonneg (χ mn.2), norm_nonneg (starRingEnd ℂ (χ mn.1))]
    gcongr

private lemma sum_chars_afe_term_factor {p : ℕ} [Fact p.Prime]
    (S : Finset (DirichletCharacter ℂ p)) {A : ZMod p} (hA : IsUnit A)
    {mn : ℕ × ℕ} (hcop : Nat.Coprime (mn.1 * mn.2) p) (w : ℂ) :
    let uA : (ZMod p)ˣ := hA.unit
    let u1 : (ZMod p)ˣ :=
      ((ZMod.isUnit_iff_coprime mn.1 p).mpr (Nat.coprime_mul_iff_left.mp hcop).1).unit
    let u2 : (ZMod p)ˣ :=
      ((ZMod.isUnit_iff_coprime mn.2 p).mpr (Nat.coprime_mul_iff_left.mp hcop).2).unit
    ∑ χ ∈ S,
        (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
          (χ mn.2 * starRingEnd ℂ (χ mn.1) * w) =
      (∑ χ ∈ S, χ u2 * starRingEnd ℂ (χ (uA * u1)) * gaussSum χ ZMod.stdAddChar) * w := by
  intro uA u1 u2
  have hcop12 := Nat.coprime_mul_iff_left.mp hcop
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hA_eq : (uA : ZMod p) = A := hA.unit_spec
  have h1_eq : (u1 : ZMod p) = (mn.1 : ZMod p) :=
    ((ZMod.isUnit_iff_coprime mn.1 p).mpr hcop12.1).unit_spec
  have h2_eq : (u2 : ZMod p) = (mn.2 : ZMod p) :=
    ((ZMod.isUnit_iff_coprime mn.2 p).mpr hcop12.2).unit_spec
  have hmul_char : starRingEnd ℂ (χ ((uA : ZMod p) * (u1 : ZMod p))) =
      starRingEnd ℂ (χ A) * starRingEnd ℂ (χ mn.1) := by
    rw [hA_eq, h1_eq, map_mul, map_mul]
  rw [h2_eq, hmul_char]
  ring

/-- Parity-separated average of the Gauss-sum weighted approximate functional equation over odd
primitive characters modulo a prime $p$, expressed in terms of `twistedBilinearSum`. -/
theorem sum_oddPrimChars_gaussSum_mul_LFunction_mul {p : ℕ} [Fact p.Prime] {A : ZMod p}
    (hA : IsUnit A) (τ : ℝ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    ∑ χ ∈ oddPrimChars p,
      starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
        (χ.LFunction (1 - z) * χ⁻¹.LFunction z) =
      ((p : ℂ) - 1) *
        (twistedBilinearSum p A τ (DirichletCharacter.afeWeight 1 z) -
          twistedBilinearSum p (-A) τ (DirichletCharacter.afeWeight 1 z)) := by
  intro z
  have hrewrite :
      ∑ χ ∈ oddPrimChars p,
        starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
          (χ.LFunction (1 - z) * χ⁻¹.LFunction z) =
        2 * ∑ χ ∈ oddPrimChars p, ∑' mn : ℕ × ℕ,
          (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
            (if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
            else χ mn.2 * starRingEnd ℂ (χ mn.1) /
              ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
              DirichletCharacter.afeWeight 1 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hprim : χ ∈ primChars p := mem_primChars.mpr (mem_oddPrimChars.mp hχ).1
    have hpar : charParity χ = 1 := charParity_odd (mem_oddPrimChars.mp hχ).2
    rw [afe_series_swap_coprime hprim τ, hpar, tsum_mul_left]
    ring
  rw [hrewrite, ← Summable.tsum_finsetSum (fun χ _ ↦
    (summable_afe_series_swap_coprime χ τ 1).mul_left _)]
  have htsum_eq :
      ∑' mn : ℕ × ℕ, ∑ χ ∈ oddPrimChars p,
        (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
          (if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
          else χ mn.2 * starRingEnd ℂ (χ mn.1) /
            ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
            DirichletCharacter.afeWeight 1 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) =
        (((p : ℂ) - 1) / 2) *
          (twistedBilinearSum p A τ (DirichletCharacter.afeWeight 1 z) -
            twistedBilinearSum p (-A) τ (DirichletCharacter.afeWeight 1 z)) := by
    rw [twistedBilinearSum_def, twistedBilinearSum_def]
    dsimp only []
    rw [← (summable_twistedBilinearSum_afeWeight p A τ 1).tsum_sub
      (summable_twistedBilinearSum_afeWeight p (-A) τ 1), ← tsum_mul_left]
    refine tsum_congr fun mn ↦ ?_
    split_ifs with h0
    · simp
    · push Not at h0
      have hcop := h0.2.2
      have hcop12 := Nat.coprime_mul_iff_left.mp hcop
      let uA : (ZMod p)ˣ := hA.unit
      let u1 : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime mn.1 p).mpr hcop12.1).unit
      let u2 : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime mn.2 p).mpr hcop12.2).unit
      have hfac := sum_chars_afe_term_factor (oddPrimChars p) hA hcop
        (((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
          DirichletCharacter.afeWeight 1 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)))
      have hterm_eq :
          ∑ χ ∈ oddPrimChars p,
            (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
              (χ mn.2 * starRingEnd ℂ (χ mn.1) /
                ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
                DirichletCharacter.afeWeight 1 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) =
            (∑ χ ∈ oddPrimChars p,
              χ u2 * starRingEnd ℂ (χ (uA * u1)) * gaussSum χ ZMod.stdAddChar) *
              (((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
                DirichletCharacter.afeWeight 1 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) := by
        simpa only [div_eq_mul_inv, mul_assoc] using hfac
      rw [hterm_eq, sum_oddPrimChars_mul_gaussSum uA u1 u2]
      have harg : ((uA * u1 * u2⁻¹ : (ZMod p)ˣ) : ZMod p) =
          A * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹ := by
        rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, hA.unit_spec,
          ((ZMod.isUnit_iff_coprime mn.1 p).mpr hcop12.1).unit_spec,
          ((ZMod.isUnit_iff_coprime mn.2 p).mpr hcop12.2).unit_spec]
      have hneg_arg : -(A * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹) =
          (-A) * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹ := by
        ring
      rw [harg, hneg_arg, div_eq_mul_inv, div_eq_mul_inv]
      dsimp only [z]
      ring
  rw [htsum_eq]
  ring

/-- Parity-separated average of the Gauss-sum weighted approximate functional equation over even
primitive characters modulo a prime $p$, expressed in terms of `twistedBilinearSum` plus the
principal coprime double series coming from the $+1$ constant in the even character sum. -/
theorem sum_evenPrimChars_gaussSum_mul_LFunction_mul {p : ℕ} [Fact p.Prime] {A : ZMod p}
    (hA : IsUnit A) (τ : ℝ) :
    let z : ℂ := (1 / 2 : ℂ) + (τ : ℂ) * Complex.I
    ∑ χ ∈ evenPrimChars p,
      starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
        (χ.LFunction (1 - z) * χ⁻¹.LFunction z) =
      ((p : ℂ) - 1) *
        (twistedBilinearSum p A τ (DirichletCharacter.afeWeight 0 z) +
          twistedBilinearSum p (-A) τ (DirichletCharacter.afeWeight 0 z)) +
        2 * ∑' mn : ℕ × ℕ,
          if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
          else
            ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
              DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
  intro z
  have hrewrite :
      ∑ χ ∈ evenPrimChars p,
        starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar *
          (χ.LFunction (1 - z) * χ⁻¹.LFunction z) =
        2 * ∑ χ ∈ evenPrimChars p, ∑' mn : ℕ × ℕ,
          (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
            (if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
            else χ mn.2 * starRingEnd ℂ (χ mn.1) /
              ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
              DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hprim : χ ∈ primChars p := mem_primChars.mpr (mem_evenPrimChars.mp hχ).1
    have hpar : charParity χ = 0 := charParity_even (mem_evenPrimChars.mp hχ).2
    rw [afe_series_swap_coprime hprim τ, hpar, tsum_mul_left]
    ring
  rw [hrewrite, ← Summable.tsum_finsetSum (fun χ _ ↦
    (summable_afe_series_swap_coprime χ τ 0).mul_left _)]
  have htsum_eq :
      ∑' mn : ℕ × ℕ, ∑ χ ∈ evenPrimChars p,
        (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
          (if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
          else χ mn.2 * starRingEnd ℂ (χ mn.1) /
            ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
            DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) =
        (((p : ℂ) - 1) / 2) *
          (twistedBilinearSum p A τ (DirichletCharacter.afeWeight 0 z) +
            twistedBilinearSum p (-A) τ (DirichletCharacter.afeWeight 0 z)) +
          ∑' mn : ℕ × ℕ,
            if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) p then (0 : ℂ)
            else
              ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
                DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)) := by
    rw [twistedBilinearSum_def, twistedBilinearSum_def]
    dsimp only []
    have hsumA := summable_twistedBilinearSum_afeWeight p A τ 0
    have hsumNegA := summable_twistedBilinearSum_afeWeight p (-A) τ 0
    have hsumP := summable_coprime_afeWeight_principal p τ 0
    rw [← hsumA.tsum_add hsumNegA, ← tsum_mul_left,
      ← ((hsumA.add hsumNegA).mul_left (((p : ℂ) - 1) / 2)).tsum_add hsumP]
    refine tsum_congr fun mn ↦ ?_
    split_ifs with h0
    · simp
    · push Not at h0
      have hcop := h0.2.2
      have hcop12 := Nat.coprime_mul_iff_left.mp hcop
      let uA : (ZMod p)ˣ := hA.unit
      let u1 : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime mn.1 p).mpr hcop12.1).unit
      let u2 : (ZMod p)ˣ := ((ZMod.isUnit_iff_coprime mn.2 p).mpr hcop12.2).unit
      have hfac := sum_chars_afe_term_factor (evenPrimChars p) hA hcop
        (((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
          DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ)))
      have hterm_eq :
          ∑ χ ∈ evenPrimChars p,
            (starRingEnd ℂ (χ A) * gaussSum χ ZMod.stdAddChar) *
              (χ mn.2 * starRingEnd ℂ (χ mn.1) /
                ((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z)) *
                DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) =
            (∑ χ ∈ evenPrimChars p,
              χ u2 * starRingEnd ℂ (χ (uA * u1)) * gaussSum χ ZMod.stdAddChar) *
              (((mn.1 : ℂ) ^ z * (mn.2 : ℂ) ^ (1 - z))⁻¹ *
                DirichletCharacter.afeWeight 0 z (((mn.1 : ℝ) * (mn.2 : ℝ)) / (p : ℝ))) := by
        simpa only [div_eq_mul_inv, mul_assoc] using hfac
      rw [hterm_eq, sum_evenPrimChars_mul_gaussSum uA u1 u2]
      have harg : ((uA * u1 * u2⁻¹ : (ZMod p)ˣ) : ZMod p) =
          A * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹ := by
        rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, hA.unit_spec,
          ((ZMod.isUnit_iff_coprime mn.1 p).mpr hcop12.1).unit_spec,
          ((ZMod.isUnit_iff_coprime mn.2 p).mpr hcop12.2).unit_spec]
      have hneg_arg : -(A * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹) =
          (-A) * (mn.1 : ZMod p) * ((mn.2 : ZMod p))⁻¹ := by
        ring
      rw [harg, hneg_arg, div_eq_mul_inv, div_eq_mul_inv]
      dsimp only [z]
      ring
  rw [htsum_eq]
  ring

end Papers.arxiv_2303_08093

end
