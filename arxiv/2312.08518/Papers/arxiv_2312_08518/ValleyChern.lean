module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08518.Defs
public import Papers.arxiv_2312_08518.ArgAndZak
public import Papers.arxiv_2312_08518.HoneycombAndDirac

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berry Phase, Discrete Valley Chern Numbers, and Sign Lemma

Formalization of Berry-phase gauge transformation, Brillouin-zone symmetry, valley Chern number
identities, overlap formulas, and sign characterization (`chern_lemma` and Remark 5) from
Section 2.1 and Section 2.2 of `arXiv:2312.08518` (Ozdemir & Lin).

## Main declarations

* Gauge transformation: `remark_gauge_transform`.
* Lemma `chern_lemma` part (i): `chern_lemma_part1_discrete`, `chern_lemma_part1_continuous`.
* Lemma `chern_lemma` part (ii): `chern_lemma_part2_periodicity`, `chern_lemma_part2_of_ne_pi`,
  `chern_lemma_part2`.
* Lemma `chern_lemma` part (iii): `weightedInner2D_eigvecPlus_overlap`,
  `weightedInner2D_eigvecMinus_overlap`, `chernRadiusR_lt_one_of_pos`,
  `chernRadiusR_gt_one_of_neg`, `chern_lemma_part3`.
* `N = 2` degeneration and opposite-mass sign flip: `chern_lemma_N2_counterexample`,
  `remark_opposite_valley_chern`.

## Source correspondence

* Section 2.1 (`paper.tex:627-748`): Berry phase, Remark (`paper.tex:645-647`), and Lemma
  `chern_lemma` (`paper.tex:658-748`).
* Section 2.2 (`paper.tex:807-809`): Remark on opposite valley Chern numbers for `β₁ β₂ < 0`.

## Formalization notes

* In `chern_lemma` part (iii) (`paper.tex:716`), the prefactor `(1 - β) |d_j| |d_{j+1}| f_j(β)`
  should be `(1 - β) / (χ_j χ_{j+1})` (`weightedInner2D_eigvecPlus_overlap`).
* At `paper.tex:725`, `>` for `β > 0` should be `<`, yielding `r_j(β) < 1`
  (`chernRadiusR_lt_one_of_pos`).
* At `paper.tex:745`, `(π, 3π)` for `β < 0` on `v₊` is sharpened to `(π, 2π)` (`chern_lemma_part3`).
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Gauge Transformation of the Continuous Berry Phase -/

/-- Gauge transformation remark (`paper.tex:645-647`): under `ṽ(κ) = exp(-i φ(κ)) • v(κ)` with
`⟨v(γ t), v(γ t)⟩_{W_β} = 1`, the continuous Berry phase shifts by `φ(γ t₁) - φ(γ t₀)`. -/
theorem remark_gauge_transform (β : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (t₀ t₁ : ℝ) (hnorm : ∀ t ∈ Set.uIcc t₀ t₁, weightedInner2D β (v (γ t)) (v (γ t)) = 1)
    (hφ_diff : Differentiable ℝ (fun s ↦ φ (γ s)))
    (hφ_cont : Continuous (deriv (fun s ↦ φ (γ s))))
    (hv_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ v (γ s) i))
    (hv_cont : ∀ i : Fin 2, Continuous (deriv (fun s ↦ v (γ s) i))) :
    let vTilde : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ :=
      fun κ ↦ Complex.exp (-Complex.I * (φ κ : ℂ)) • v κ
    continuousBerryPhase2D β γ vTilde t₀ t₁ =
      continuousBerryPhase2D β γ v t₀ t₁ + (φ (γ t₁) - φ (γ t₀)) := by
  intro vTilde
  set ψ : ℝ → ℝ := fun s ↦ φ (γ s)
  set ψ' : ℝ → ℝ := deriv ψ
  have hderiv_vTilde : ∀ (i : Fin 2) (t : ℝ),
      deriv (fun s ↦ vTilde (γ s) i) t =
        (-Complex.I * (ψ' t : ℂ) * Complex.exp (-Complex.I * (ψ t : ℂ))) * v (γ t) i +
          Complex.exp (-Complex.I * (ψ t : ℂ)) * deriv (fun s ↦ v (γ s) i) t := by
    intro i t
    have h1 : HasDerivAt (fun s ↦ -Complex.I * (ψ s : ℂ)) (-Complex.I * (ψ' t : ℂ)) t :=
      (hφ_diff t).hasDerivAt.ofReal_comp.const_mul (-Complex.I)
    have hexp : HasDerivAt (fun s ↦ Complex.exp (-Complex.I * (ψ s : ℂ)))
        (-Complex.I * (ψ' t : ℂ) * Complex.exp (-Complex.I * (ψ t : ℂ))) t := by
      convert h1.cexp using 1; ring
    exact (hexp.mul (hv_diff i t).hasDerivAt).deriv
  have hpt : ∀ t ∈ Set.uIcc t₀ t₁,
      (Complex.I * weightedInner2D β (vTilde (γ t)) (fun i ↦ deriv (fun s ↦ vTilde (γ s) i) t)).re =
      (Complex.I * weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)).re +
        ψ' t := by
    intro t ht
    have hstar : star (Complex.exp (-Complex.I * (ψ t : ℂ))) =
        Complex.exp (Complex.I * (ψ t : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal]; ring_nf
    have hexp_mul : Complex.exp (Complex.I * (ψ t : ℂ)) *
        Complex.exp (-Complex.I * (ψ t : ℂ)) = 1 := by rw [← Complex.exp_add]; simp
    have hd0 := hderiv_vTilde 0 t
    have hd1 := hderiv_vTilde 1 t
    have hv0 : vTilde (γ t) 0 = Complex.exp (-Complex.I * (ψ t : ℂ)) * v (γ t) 0 := rfl
    have hv1 : vTilde (γ t) 1 = Complex.exp (-Complex.I * (ψ t : ℂ)) * v (γ t) 1 := rfl
    have h1 : weightedInner2D β (vTilde (γ t)) (fun i ↦ deriv (fun s ↦ vTilde (γ s) i) t) =
        -Complex.I * (ψ' t : ℂ) * weightedInner2D β (v (γ t)) (v (γ t)) +
          weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t) := by
      rw [weightedInner2D_def, weightedInner2D_def, weightedInner2D_def, hv0, hv1, hd0, hd1,
        star_mul, star_mul, hstar]
      linear_combination
        (((1 + β : ℝ) : ℂ) * star (v (γ t) 0) * (-Complex.I * (ψ' t : ℂ) * v (γ t) 0 +
          deriv (fun s ↦ v (γ s) 0) t) +
        ((1 - β : ℝ) : ℂ) * star (v (γ t) 1) * (-Complex.I * (ψ' t : ℂ) * v (γ t) 1 +
          deriv (fun s ↦ v (γ s) 1) t)) * hexp_mul
    rw [h1, hnorm t ht, mul_one, mul_add, Complex.add_re,
      show Complex.I * (-Complex.I * (ψ' t : ℂ)) = (ψ' t : ℂ) by
        linear_combination -(ψ' t : ℂ) * Complex.I_mul_I, Complex.ofReal_re]; ring
  have hint1 : IntervalIntegrable (fun t ↦ (Complex.I *
      weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)).re)
      MeasureTheory.volume t₀ t₁ := by
    apply Continuous.intervalIntegrable
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    rw [show (fun t ↦ weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)) =
        fun t ↦ ((1 + β : ℝ) : ℂ) * star (v (γ t) 0) * deriv (fun s ↦ v (γ s) 0) t +
          ((1 - β : ℝ) : ℂ) * star (v (γ t) 1) * deriv (fun s ↦ v (γ s) 1) t from
      funext fun t ↦ weightedInner2D_def _ _ _]
    exact ((continuous_const.mul (continuous_star.comp (hv_diff 0).continuous)).mul
      (hv_cont 0)).add ((continuous_const.mul (continuous_star.comp
      (hv_diff 1).continuous)).mul (hv_cont 1))
  have hint2 : IntervalIntegrable ψ' MeasureTheory.volume t₀ t₁ := hφ_cont.intervalIntegrable _ _
  rw [continuousBerryPhase2D_def, continuousBerryPhase2D_def,
    intervalIntegral.integral_congr hpt, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hφ_diff x).hasDerivAt) hint2]

/-! ### Lemma `chern_lemma` Part (i): Vanishing Berry Phase Over the Brillouin Zone -/

private lemma discreteBerryPhaseLoop_zero_of_sym {β : ℝ}
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (hconj : ∀ κ i, v (-κ) i = star (v κ i))
    {n : ℕ} (hn : 1 ≤ n) (pts : ℕ → EuclideanSpace ℝ (Fin 2))
    (hsym : ∀ j < n, pts (j + n) = -pts j) (hclosed : pts (2 * n) = pts 0)
    (harg : ∀ j < n, Complex.arg (weightedInner2D β (v (pts j)) (v (pts (j + 1)))) ≠ Real.pi) :
    discreteBerryPhaseLoop β v pts (2 * n) = 0 := by
  rw [discreteBerryPhaseLoop_def, two_mul, Finset.sum_range_add]
  have hterm : ∀ j ∈ Finset.range n,
      (Complex.log (weightedInner2D β (v (pts (n + j))) (v (pts (n + j + 1))))).im =
      -(Complex.log (weightedInner2D β (v (pts j)) (v (pts (j + 1))))).im := by
    intro j hj
    have hj_lt : j < n := Finset.mem_range.mp hj
    have h1 : pts (n + j) = -pts j := by rw [add_comm n j]; exact hsym j hj_lt
    have h2 : pts (n + j + 1) = -pts (j + 1) := by
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj_lt) with hlt | heq
      · rw [show n + j + 1 = j + 1 + n by ring]; exact hsym (j + 1) hlt
      · have heq' : j + 1 = n := heq
        rw [show n + j + 1 = 2 * n by omega, hclosed, heq',
          show -pts n = -pts (0 + n) by simp, hsym 0 hn, neg_neg]
    have hinner : weightedInner2D β (v (pts (n + j))) (v (pts (n + j + 1))) =
        star (weightedInner2D β (v (pts j)) (v (pts (j + 1)))) := by
      rw [h1, h2]
      convert weightedInner2D_star_left_right β (v (pts j)) (v (pts (j + 1))) using 2
      · ext i; exact hconj _ i
      · ext i; exact hconj _ i
    rw [hinner, Complex.log_im, Complex.log_im, Complex.star_def, Complex.arg_conj,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (harg j hj_lt h))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, add_neg_cancel, neg_zero]

/-- Discrete Lemma `chern_lemma` part (i) (`paper.tex:672-692`): on a centrosymmetric `2n`-point
closed loop around the Brillouin zone, the discrete Berry phase vanishes for both `v₊` and `v₋`. -/
theorem chern_lemma_part1_discrete (a β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (pts : ℕ → EuclideanSpace ℝ (Fin 2))
    (hsym : ∀ j < n, pts (j + n) = -pts j) (hclosed : pts (2 * n) = pts 0)
    (hargP : ∀ j < n, Complex.arg (weightedInner2D β
      (honeycombEigvecPlus a β (pts j)) (honeycombEigvecPlus a β (pts (j + 1)))) ≠ Real.pi)
    (hargM : ∀ j < n, Complex.arg (weightedInner2D β
      (honeycombEigvecMinus a β (pts j)) (honeycombEigvecMinus a β (pts (j + 1)))) ≠ Real.pi) :
    discreteBerryPhaseLoop β (honeycombEigvecPlus a β) pts (2 * n) = 0 ∧
    discreteBerryPhaseLoop β (honeycombEigvecMinus a β) pts (2 * n) = 0 :=
  ⟨discreteBerryPhaseLoop_zero_of_sym (honeycombEigvecPlus a β)
      (fun κ i ↦ (honeycombEigvec_neg a β κ i).1) hn pts hsym hclosed hargP,
   discreteBerryPhaseLoop_zero_of_sym (honeycombEigvecMinus a β)
      (fun κ i ↦ (honeycombEigvec_neg a β κ i).2) hn pts hsym hclosed hargM⟩

private lemma continuousBerryPhase2D_zero_of_sym (β T : ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (hconj : ∀ κ i, v (-κ) i = star (v κ i)) (hsym : ∀ t, γ (t + T) = -γ t)
    (hv_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ v (γ s) i))
    (hv_cont : ∀ i : Fin 2, Continuous (deriv (fun s ↦ v (γ s) i))) :
    continuousBerryPhase2D β γ v 0 (2 * T) = 0 := by
  set f : ℝ → ℝ := fun t ↦
    (Complex.I * weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)).re
  have hf_cont : Continuous f := by
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    rw [show (fun t ↦ weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)) =
        fun t ↦ ((1 + β : ℝ) : ℂ) * star (v (γ t) 0) * deriv (fun s ↦ v (γ s) 0) t +
          ((1 - β : ℝ) : ℂ) * star (v (γ t) 1) * deriv (fun s ↦ v (γ s) 1) t from
      funext fun t ↦ weightedInner2D_def _ _ _]
    exact ((continuous_const.mul (continuous_star.comp (hv_diff 0).continuous)).mul
      (hv_cont 0)).add ((continuous_const.mul (continuous_star.comp
      (hv_diff 1).continuous)).mul (hv_cont 1))
  have hf_shift : ∀ t : ℝ, f (t + T) = -f t := by
    intro t
    have hder_shift : ∀ i : Fin 2,
        deriv (fun s ↦ v (γ s) i) (t + T) = star (deriv (fun s ↦ v (γ s) i) t) := by
      intro i
      have h1 : deriv (fun s ↦ v (γ s) i) (t + T) = deriv (fun u ↦ v (γ (u + T)) i) t := by
        simpa using (deriv_comp_add_const (fun s ↦ v (γ s) i) T t).symm
      have h2 : (fun u ↦ v (γ (u + T)) i) = fun u ↦ star (v (γ u) i) := by
        ext u; rw [hsym u, hconj]
      have hstar : HasDerivAt (fun u ↦ star (v (γ u) i))
          (star (deriv (fun s ↦ v (γ s) i) t)) t := by
        convert Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hv_diff i t).hasDerivAt <;> rfl
      rw [h1, h2, hstar.deriv]
    have hwi : weightedInner2D β (v (γ (t + T))) (fun i ↦ deriv (fun s ↦ v (γ s) i) (t + T)) =
        star (weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)) := by
      convert weightedInner2D_star_left_right β (v (γ t))
        (fun i ↦ deriv (fun s ↦ v (γ s) i) t) using 2
      · ext i; rw [hsym t, hconj]
      · ext i; exact hder_shift i
    dsimp [f]; rw [hwi]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hint_shift : ∫ x in T..2 * T, f x = ∫ x in 0..T, f (x + T) := by
    simp [two_mul]
  rw [continuousBerryPhase2D_def, ← intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable 0 T) (hf_cont.intervalIntegrable T (2 * T)), hint_shift]
  simp_rw [hf_shift, intervalIntegral.integral_neg]; ring

/-- Continuous Lemma `chern_lemma` part (i): for any `C¹` curve satisfying `γ (t + T) = -γ t`,
the continuous Berry phase over `[0, 2T]` vanishes identically for both `v₊` and `v₋`. -/
theorem chern_lemma_part1_continuous (a β T : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (hsym : ∀ t, γ (t + T) = -γ t)
    (hvP_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ honeycombEigvecPlus a β (γ s) i))
    (hvP_cont : ∀ i : Fin 2, Continuous (deriv (fun s ↦ honeycombEigvecPlus a β (γ s) i)))
    (hvM_diff : ∀ i : Fin 2, Differentiable ℝ (fun s ↦ honeycombEigvecMinus a β (γ s) i))
    (hvM_cont : ∀ i : Fin 2, Continuous (deriv (fun s ↦ honeycombEigvecMinus a β (γ s) i))) :
    continuousBerryPhase2D β γ (honeycombEigvecPlus a β) 0 (2 * T) = 0 ∧
    continuousBerryPhase2D β γ (honeycombEigvecMinus a β) 0 (2 * T) = 0 :=
  ⟨continuousBerryPhase2D_zero_of_sym β T γ (honeycombEigvecPlus a β)
      (fun κ i ↦ (honeycombEigvec_neg a β κ i).1) hsym hvP_diff hvP_cont,
   continuousBerryPhase2D_zero_of_sym β T γ (honeycombEigvecMinus a β)
      (fun κ i ↦ (honeycombEigvec_neg a β κ i).2) hsym hvM_diff hvM_cont⟩

/-! ### Lemma `chern_lemma` Part (ii): Valley Equalities and `K₁`/`K₄` Antisymmetry -/

/-- Unconditional vertex equality of discrete Berry phases and valley Chern numbers on
`{K₁, K₃, K₅}` and `{K₂, K₄, K₆}` (`paper.tex:662-666`). -/
theorem chern_lemma_part2_periodicity {a : ℝ} (ha : a ≠ 0) (β r : ℝ) (N : ℕ) :
    (discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 0) r N =
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 2) r N ∧
     discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 2) r N =
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 4) r N ∧
     discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 1) r N =
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 5) r N ∧
     discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 5) r N =
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β) (brillouinVertex a 3) r N) ∧
    (discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r N =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 2) r N ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 2) r N =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 4) r N ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 1) r N =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 5) r N ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 5) r N =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 3) r N) ∧
    (discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r N =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 2) r N ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 2) r N =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 4) r N ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 1) r N =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 5) r N ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 5) r N =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 3) r N) := by
  obtain ⟨_, _, _, _, _, hshift⟩ := remark_valley_d ha
  have hP : ∀ K₁ K₂, (∀ δ, honeycombCoupling a (K₁ + δ) = honeycombCoupling a (K₂ + δ)) →
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β) K₁ r N =
        discreteBerryPhaseCircle β (honeycombEigvecPlus a β) K₂ r N := by
    intro K₁ K₂ hK; rw [discreteBerryPhaseCircle_def, discreteBerryPhaseCircle_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(honeycombEigvec_eq_of_d_eq (hK _)).1, (honeycombEigvec_eq_of_d_eq (hK _)).1]
  have hM : ∀ K₁ K₂, (∀ δ, honeycombCoupling a (K₁ + δ) = honeycombCoupling a (K₂ + δ)) →
      discreteValleyChern β (honeycombEigvecMinus a β) K₁ r N =
        discreteValleyChern β (honeycombEigvecMinus a β) K₂ r N := by
    intro K₁ K₂ hK
    have hbc : discreteBerryPhaseCircle β (honeycombEigvecMinus a β) K₁ r N =
        discreteBerryPhaseCircle β (honeycombEigvecMinus a β) K₂ r N := by
      rw [discreteBerryPhaseCircle_def, discreteBerryPhaseCircle_def]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(honeycombEigvec_eq_of_d_eq (hK _)).2, (honeycombEigvec_eq_of_d_eq (hK _)).2]
    rw [discreteValleyChern_def, discreteValleyChern_def, hbc]
  have hp02 := hP _ _ fun δ ↦ (hshift δ).1
  have hp24 := hP _ _ fun δ ↦ (hshift δ).2.1
  have hp15 := hP _ _ fun δ ↦ (hshift δ).2.2.1
  have hp53 := hP _ _ fun δ ↦ (hshift δ).2.2.2
  refine ⟨⟨hp02, hp24, hp15, hp53⟩,
    ⟨by simp [discreteValleyChern_def, hp02], by simp [discreteValleyChern_def, hp24],
     by simp [discreteValleyChern_def, hp15], by simp [discreteValleyChern_def, hp53]⟩,
    ⟨hM _ _ fun δ ↦ (hshift δ).1, hM _ _ fun δ ↦ (hshift δ).2.1,
     hM _ _ fun δ ↦ (hshift δ).2.2.1, hM _ _ fun δ ↦ (hshift δ).2.2.2⟩⟩

lemma circleOffset_add_half (r : ℝ) {n : ℕ} (hn : n ≠ 0) (j : ℕ) :
    circleOffset r (2 * n) (j + n) = -circleOffset r (2 * n) j := by
  rw [circleOffset_def, circleOffset_def, vec2_neg]; dsimp only
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hθ : -Real.pi + (((j + n : ℕ) : ℝ) - 1) * (2 * Real.pi / ((2 * n : ℕ) : ℝ)) =
      (-Real.pi + ((j : ℝ) - 1) * (2 * Real.pi / ((2 * n : ℕ) : ℝ))) + Real.pi := by
    push_cast; field_simp; ring
  rw [hθ, Real.cos_add_pi, Real.sin_add_pi]; simp [mul_neg]

lemma circleOffset_period (r : ℝ) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    circleOffset r N (j + N) = circleOffset r N j := by
  rw [circleOffset_def, circleOffset_def]; dsimp only
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hθ : -Real.pi + (((j + N : ℕ) : ℝ) - 1) * (2 * Real.pi / (N : ℝ)) =
      (-Real.pi + ((j : ℝ) - 1) * (2 * Real.pi / (N : ℝ))) + 2 * Real.pi := by
    push_cast; field_simp; ring
  rw [hθ, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Half-circle reflection identities `K₄ + κ_{j+n} = -(K₁ + κ_j)` and
`K₄ + κ_{j-n} = -(K₁ + κ_j)`. -/
lemma vertex_K4_circleOffset_eq_neg_K1 (a r : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∀ j : ℕ, brillouinVertex a 3 + circleOffset r (2 * n) (j + n) =
      -(brillouinVertex a 0 + circleOffset r (2 * n) j)) ∧
    (∀ j : ℕ, n ≤ j → brillouinVertex a 3 + circleOffset r (2 * n) (j - n) =
      -(brillouinVertex a 0 + circleOffset r (2 * n) j)) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  refine ⟨fun j ↦ by rw [brillouinVertex_three_eq_neg_zero, circleOffset_add_half r hn0 j]; abel,
    fun j hj ↦ ?_⟩
  have heq : j = (j - n) + n := (Nat.sub_add_cancel hj).symm
  nth_rw 2 [heq]
  rw [brillouinVertex_three_eq_neg_zero, circleOffset_add_half r hn0 (j - n)]; abel

private lemma berryPhaseCircle_K4_eq_neg_K1_angle (a β r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (hconj : ∀ κ i, v (-κ) i = star (v κ i)) :
    (discreteBerryPhaseCircle β v (brillouinVertex a 3) r (2 * n) : Real.Angle) =
      -(discreteBerryPhaseCircle β v (brillouinVertex a 0) r (2 * n) : Real.Angle) := by
  have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hhalf := vertex_K4_circleOffset_eq_neg_K1 a r hn
  have hstar_step : ∀ j, weightedInner2D β
      (v (-(brillouinVertex a 0 + circleOffset r (2 * n) j)))
      (v (-(brillouinVertex a 0 + circleOffset r (2 * n) (j + 1)))) =
      star (weightedInner2D β
        (v (brillouinVertex a 0 + circleOffset r (2 * n) j))
        (v (brillouinVertex a 0 + circleOffset r (2 * n) (j + 1)))) := by
    intro j
    convert weightedInner2D_star_left_right β
      (v (brillouinVertex a 0 + circleOffset r (2 * n) j))
      (v (brillouinVertex a 0 + circleOffset r (2 * n) (j + 1))) using 2
    · ext i; exact hconj _ i
    · ext i; exact hconj _ i
  have hsplit : Finset.Icc 1 (2 * n) = Finset.Icc 1 n ∪ Finset.Icc (n + 1) (2 * n) := by
    ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  rw [discreteBerryPhaseCircle_def, discreteBerryPhaseCircle_def, hsplit,
    Finset.sum_union hdisj, Finset.sum_union hdisj]
  have hsum1 : ∑ j ∈ Finset.Icc 1 n, (Complex.log (weightedInner2D β
      (v (brillouinVertex a 3 + circleOffset r (2 * n) j))
      (v (brillouinVertex a 3 + circleOffset r (2 * n) (j + 1))))).im =
      ∑ m ∈ Finset.Icc (n + 1) (2 * n), (Complex.log (star (weightedInner2D β
        (v (brillouinVertex a 0 + circleOffset r (2 * n) m))
        (v (brillouinVertex a 0 + circleOffset r (2 * n) (m + 1)))))).im := by
    refine Finset.sum_bij (fun j _ ↦ j + n) (fun j hj ↦ by simp_all; omega)
      (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ⟨m - n, by simp_all; omega, by simp_all; omega⟩) ?_
    intro j _
    have h1 := hhalf.2 (j + n) (by omega); rw [Nat.add_sub_cancel] at h1
    have h2 := hhalf.2 (j + 1 + n) (by omega)
    rw [Nat.add_sub_cancel, show j + 1 + n = j + n + 1 by ring] at h2
    rw [h1, h2, hstar_step (j + n)]
  have hsum2 : ∑ j ∈ Finset.Icc (n + 1) (2 * n), (Complex.log (weightedInner2D β
      (v (brillouinVertex a 3 + circleOffset r (2 * n) j))
      (v (brillouinVertex a 3 + circleOffset r (2 * n) (j + 1))))).im =
      ∑ m ∈ Finset.Icc 1 n, (Complex.log (star (weightedInner2D β
        (v (brillouinVertex a 0 + circleOffset r (2 * n) m))
        (v (brillouinVertex a 0 + circleOffset r (2 * n) (m + 1)))))).im := by
    refine Finset.sum_bij (fun j _ ↦ j - n) (fun j hj ↦ by simp_all; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by simp_all; omega)
      (fun m hm ↦ ⟨m + n, by simp_all; omega, by omega⟩) ?_
    intro j hj; simp only [Finset.mem_Icc] at hj
    have hj_eq : j = (j - n) + n := (Nat.sub_add_cancel (by omega)).symm
    have hj1_eq : j + 1 = (j - n + 1) + n := by omega
    nth_rw 1 [hj_eq]; nth_rw 1 [hj1_eq]
    rw [hhalf.1 (j - n), hhalf.1 (j - n + 1), hstar_step (j - n)]
  rw [hsum1, hsum2]; nth_rw 1 [add_comm]; rw [← Finset.sum_union hdisj, ← Finset.sum_union hdisj,
    ← hsplit]
  change Real.Angle.coeHom (∑ j ∈ Finset.Icc 1 (2 * n), (Complex.log _).im) =
    -Real.Angle.coeHom (∑ j ∈ Finset.Icc 1 (2 * n), (Complex.log _).im)
  rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((Complex.log (star _)).im : Real.Angle) = -((Complex.log _).im : Real.Angle)
  rw [Complex.log_im, Complex.log_im, Complex.star_def, Complex.arg_conj_coe_angle]

/-- Lemma `chern_lemma` part (ii) (`paper.tex:666`): whenever the discrete Berry phase at `K₁` is
not `π (mod 2π)`, `C^N_{K₁} = -C^N_{K₄}`. -/
theorem chern_lemma_part2_of_ne_pi (a β r : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (hP : (discreteBerryPhaseCircle β (honeycombEigvecPlus a β)
      (brillouinVertex a 0) r (2 * n) : Real.Angle) ≠ Real.pi)
    (hM : (discreteBerryPhaseCircle β (honeycombEigvecMinus a β)
      (brillouinVertex a 0) r (2 * n) : Real.Angle) ≠ Real.pi) :
    discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r (2 * n) =
      -discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 3) r (2 * n) ∧
    discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r (2 * n) =
      -discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 3) r (2 * n) := by
  have haP := berryPhaseCircle_K4_eq_neg_K1_angle a β r hn (honeycombEigvecPlus a β)
    (fun κ i ↦ (honeycombEigvec_neg a β κ i).1)
  have haM := berryPhaseCircle_K4_eq_neg_K1_angle a β r hn (honeycombEigvecMinus a β)
    (fun κ i ↦ (honeycombEigvec_neg a β κ i).2)
  exact ⟨by rw [discreteValleyChern_def, discreteValleyChern_def, haP,
      Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr hP]; ring,
    by rw [discreteValleyChern_def, discreteValleyChern_def, haM,
      Real.Angle.toReal_neg_eq_neg_toReal_iff.mpr hM]; ring⟩

/-! ### Lemma `chern_lemma` Part (iii): Overlap Formula, Radius Bounds, and Sign Theorem -/

private lemma overlap_algebra (β : ℝ) (d₁ d₂ : ℂ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (S₁ S₂ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (raw₁ raw₂ : Fin 2 → ℂ)
    (h1 : raw₁ 1 = 1) (h2 : raw₂ 1 = 1)
    (hprod : star (raw₁ 0) * raw₂ 0 =
      ((1 - β : ℝ) : ℂ) ^ 2 * (d₁ * star d₂) / ((S₁ : ℂ) * (S₂ : ℂ))) :
    weightedInner2D β raw₁ raw₂ =
      ((1 - β : ℝ) : ℂ) * ((((1 - β ^ 2) * ‖d₁‖ * ‖d₂‖ / (S₁ * S₂) : ℝ) : ℂ) *
        (d₁ / (‖d₁‖ : ℂ)) * (star d₂ / (‖d₂‖ : ℂ)) + 1) := by
  have hn₁ : (‖d₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd₁)
  have hn₂ : (‖d₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd₂)
  have hS₁c : (S₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₁.ne'
  have hS₂c : (S₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₂.ne'
  rw [weightedInner2D_def, h1, h2, star_one, mul_assoc (↑(1 + β)) (star (raw₁ 0)) (raw₂ 0), hprod]
  push_cast; field_simp; ring

/-- Repaired exact overlap formula (`paper.tex:716`) for `v₊`. -/
theorem weightedInner2D_eigvecPlus_overlap {a β : ℝ} (hβ : |β| < 1)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ)
    (hd₁ : honeycombCoupling a (K + circleOffset r N j) ≠ 0)
    (hd₂ : honeycombCoupling a (K + circleOffset r N (j + 1)) ≠ 0) :
    let κ₁ := K + circleOffset r N j
    let κ₂ := K + circleOffset r N (j + 1)
    let d₁ := honeycombCoupling a κ₁
    let d₂ := honeycombCoupling a κ₂
    weightedInner2D β (honeycombEigvecPlus a β κ₁) (honeycombEigvecPlus a β κ₂) =
      (((1 - β) / (honeycombNormConstPlus a β κ₁ * honeycombNormConstPlus a β κ₂) : ℝ) : ℂ) *
        ((chernRadiusR a β K r N j : ℂ) * (d₁ / (‖d₁‖ : ℂ)) * (star d₂ / (‖d₂‖ : ℂ)) + 1) := by
  intro κ₁ κ₂ d₁ d₂
  set S₁ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₁‖ ^ 2)
  set S₂ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₂‖ ^ 2)
  have hS₁ : 0 < S₁ := by have := sqrt_disc_gt_three_abs_beta hβ hd₁; linarith [neg_le_abs β]
  have hS₂ : 0 < S₂ := by have := sqrt_disc_gt_three_abs_beta hβ hd₂; linarith [neg_le_abs β]
  have hS₁c : (S₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₁.ne'
  have hS₂c : (S₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₂.ne'
  have hraw₁ : honeycombRawVecPlus a β κ₁ = cvec2 ((1 - β : ℝ) * star d₁ / (S₁ : ℂ)) 1 := by
    rw [honeycombRawVecPlus_def, band2DPlus_sub_mul_add_one hβ κ₁]
    congr 1; dsimp only [S₁, d₁]; push_cast; field_simp
  have hraw₂ : honeycombRawVecPlus a β κ₂ = cvec2 ((1 - β : ℝ) * star d₂ / (S₂ : ℂ)) 1 := by
    rw [honeycombRawVecPlus_def, band2DPlus_sub_mul_add_one hβ κ₂]
    congr 1; dsimp only [S₂, d₂]; push_cast; field_simp
  have hprod : star (honeycombRawVecPlus a β κ₁ 0) * honeycombRawVecPlus a β κ₂ 0 =
      ((1 - β : ℝ) : ℂ) ^ 2 * (d₁ * star d₂) / ((S₁ : ℂ) * (S₂ : ℂ)) := by
    rw [hraw₁, hraw₂, cvec2_zero, cvec2_zero, star_div₀, star_mul, star_star, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_ofReal]; ring
  have hov := overlap_algebra β d₁ d₂ hd₁ hd₂ S₁ S₂ hS₁ hS₂
    (honeycombRawVecPlus a β κ₁) (honeycombRawVecPlus a β κ₂)
    (by rw [hraw₁, cvec2_one]) (by rw [hraw₂, cvec2_one]) hprod
  have hr : chernRadiusR a β K r N j = (1 - β ^ 2) * ‖d₁‖ * ‖d₂‖ / (S₁ * S₂) := by
    rw [chernRadiusR_def, chernHelperF_def]
    change (1 - β ^ 2) / ((S₁ * S₂) / (‖d₁‖ * ‖d₂‖)) = _
    have hn₁ : ‖d₁‖ ≠ 0 := norm_ne_zero_iff.mpr hd₁
    have hn₂ : ‖d₂‖ ≠ 0 := norm_ne_zero_iff.mpr hd₂
    field_simp
  rw [honeycombEigvecPlus_def, honeycombEigvecPlus_def, weightedInner2D_smul_left,
    weightedInner2D_smul_right, Complex.star_def, Complex.conj_ofReal, hov, hr]
  simp only [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]; ring

/-- Exact overlap formula (`paper.tex:716` analog) for `v₋` (with `chernRadiusR` at `-β`). -/
theorem weightedInner2D_eigvecMinus_overlap {a β : ℝ} (hβ : |β| < 1)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ)
    (hd₁ : honeycombCoupling a (K + circleOffset r N j) ≠ 0)
    (hd₂ : honeycombCoupling a (K + circleOffset r N (j + 1)) ≠ 0) :
    let κ₁ := K + circleOffset r N j
    let κ₂ := K + circleOffset r N (j + 1)
    let d₁ := honeycombCoupling a κ₁
    let d₂ := honeycombCoupling a κ₂
    weightedInner2D β (honeycombEigvecMinus a β κ₁) (honeycombEigvecMinus a β κ₂) =
      (((1 - β) / (honeycombNormConstMinus a β κ₁ * honeycombNormConstMinus a β κ₂) : ℝ) : ℂ) *
        ((chernRadiusR a (-β) K r N j : ℂ) * (d₁ / (‖d₁‖ : ℂ)) * (star d₂ / (‖d₂‖ : ℂ)) + 1) := by
  intro κ₁ κ₂ d₁ d₂
  set S₁ := 3 * (-β) + Real.sqrt (9 * (-β) ^ 2 + (1 - (-β) ^ 2) * ‖d₁‖ ^ 2)
  set S₂ := 3 * (-β) + Real.sqrt (9 * (-β) ^ 2 + (1 - (-β) ^ 2) * ‖d₂‖ ^ 2)
  have hS₁ : 0 < S₁ := by
    have h := sqrt_disc_gt_three_abs_beta hβ hd₁
    dsimp only [S₁, d₁]
    rw [show 9 * (-β) ^ 2 + (1 - (-β) ^ 2) * ‖honeycombCoupling a κ₁‖ ^ 2 =
      9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ₁‖ ^ 2 by ring]
    linarith [le_abs_self β]
  have hS₂ : 0 < S₂ := by
    have h := sqrt_disc_gt_three_abs_beta hβ hd₂
    dsimp only [S₂, d₂]
    rw [show 9 * (-β) ^ 2 + (1 - (-β) ^ 2) * ‖honeycombCoupling a κ₂‖ ^ 2 =
      9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ₂‖ ^ 2 by ring]
    linarith [le_abs_self β]
  have hS₁c : (S₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₁.ne'
  have hS₂c : (S₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS₂.ne'
  have hraw₁ : honeycombRawVecMinus a β κ₁ = cvec2 (-((1 - β : ℝ) * star d₁ / (S₁ : ℂ))) 1 := by
    rw [honeycombRawVecMinus_def, band2DMinus_sub_mul_add_one hβ κ₁]
    rw [show -3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ₁‖ ^ 2) =
      S₁ by dsimp [S₁, d₁]; ring_nf]
    congr 1; push_cast; field_simp; ring
  have hraw₂ : honeycombRawVecMinus a β κ₂ = cvec2 (-((1 - β : ℝ) * star d₂ / (S₂ : ℂ))) 1 := by
    rw [honeycombRawVecMinus_def, band2DMinus_sub_mul_add_one hβ κ₂]
    rw [show -3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ₂‖ ^ 2) =
      S₂ by dsimp [S₂, d₂]; ring_nf]
    congr 1; push_cast; field_simp; ring
  have hprod : star (honeycombRawVecMinus a β κ₁ 0) * honeycombRawVecMinus a β κ₂ 0 =
      ((1 - β : ℝ) : ℂ) ^ 2 * (d₁ * star d₂) / ((S₁ : ℂ) * (S₂ : ℂ)) := by
    rw [hraw₁, hraw₂, cvec2_zero, cvec2_zero, star_neg, neg_mul_neg, star_div₀, star_mul,
      star_star, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]; ring
  have hov := overlap_algebra β d₁ d₂ hd₁ hd₂ S₁ S₂ hS₁ hS₂
    (honeycombRawVecMinus a β κ₁) (honeycombRawVecMinus a β κ₂)
    (by rw [hraw₁, cvec2_one]) (by rw [hraw₂, cvec2_one]) hprod
  have hr : chernRadiusR a (-β) K r N j = (1 - β ^ 2) * ‖d₁‖ * ‖d₂‖ / (S₁ * S₂) := by
    rw [chernRadiusR_def, chernHelperF_def]
    change (1 - (-β) ^ 2) / ((S₁ * S₂) / (‖d₁‖ * ‖d₂‖)) = _
    have hn₁ : ‖d₁‖ ≠ 0 := norm_ne_zero_iff.mpr hd₁
    have hn₂ : ‖d₂‖ ≠ 0 := norm_ne_zero_iff.mpr hd₂
    field_simp
  rw [honeycombEigvecMinus_def, honeycombEigvecMinus_def, weightedInner2D_smul_left,
    weightedInner2D_smul_right, Complex.star_def, Complex.conj_ofReal, hov, hr]
  simp only [Complex.star_def, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]; ring

/-- Repaired `L725` bound: `0 < chernRadiusR < 1` when `0 < β < 1` and `d₁, d₂ ≠ 0`. -/
theorem chernRadiusR_lt_one_of_pos {a β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ)
    (hd₁ : honeycombCoupling a (K + circleOffset r N j) ≠ 0)
    (hd₂ : honeycombCoupling a (K + circleOffset r N (j + 1)) ≠ 0) :
    0 < chernRadiusR a β K r N j ∧ chernRadiusR a β K r N j < 1 := by
  have h1mb : 0 < 1 - β ^ 2 := by nlinarith
  have hn₁ : 0 < ‖honeycombCoupling a (K + circleOffset r N j)‖ := norm_pos_iff.mpr hd₁
  have hn₂ : 0 < ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ := norm_pos_iff.mpr hd₂
  have hsqrt_gt : ∀ d : ℂ, d ≠ 0 →
      Real.sqrt (1 - β ^ 2) * ‖d‖ < 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d‖ ^ 2) := by
    intro d hd
    have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
    rw [show Real.sqrt (1 - β ^ 2) * ‖d‖ = Real.sqrt ((1 - β ^ 2) * ‖d‖ ^ 2) by
      rw [Real.sqrt_mul h1mb.le, Real.sqrt_sq hnd.le]]
    linarith [Real.sqrt_lt_sqrt (by positivity)
      (by linarith [sq_pos_of_pos hβ0] : (1 - β ^ 2) * ‖d‖ ^ 2 < 9 * β ^ 2 + (1 - β ^ 2) * ‖d‖ ^ 2)]
  set S₁ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) *
    ‖honeycombCoupling a (K + circleOffset r N j)‖ ^ 2)
  set S₂ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) *
    ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ ^ 2)
  have hprod : (1 - β ^ 2) * (‖honeycombCoupling a (K + circleOffset r N j)‖ *
      ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖) < S₁ * S₂ := by
    have hsq := Real.mul_self_sqrt h1mb.le
    calc
      (1 - β ^ 2) * (‖honeycombCoupling a (K + circleOffset r N j)‖ *
          ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖)
          = (Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a (K + circleOffset r N j)‖) *
            (Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖) := by
          linear_combination -‖honeycombCoupling a (K + circleOffset r N j)‖ *
            ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ * hsq
      _ < S₁ * S₂ := mul_lt_mul'' (hsqrt_gt _ hd₁) (hsqrt_gt _ hd₂) (by positivity) (by positivity)
  have hf_gt : 1 - β ^ 2 < chernHelperF a β K r N j := by
    rw [chernHelperF_def]; exact (lt_div_iff₀ (mul_pos hn₁ hn₂)).mpr hprod
  rw [chernRadiusR_def]
  exact ⟨div_pos h1mb (h1mb.trans hf_gt), (div_lt_one (h1mb.trans hf_gt)).mpr hf_gt⟩

/-- For `-1 < β < 0` and `d₁, d₂ ≠ 0`, `1 < chernRadiusR a β K r N j`. -/
theorem chernRadiusR_gt_one_of_neg {a β : ℝ} (hβm : -1 < β) (hβ0 : β < 0)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ)
    (hd₁ : honeycombCoupling a (K + circleOffset r N j) ≠ 0)
    (hd₂ : honeycombCoupling a (K + circleOffset r N (j + 1)) ≠ 0) :
    1 < chernRadiusR a β K r N j := by
  have h1mb : 0 < 1 - β ^ 2 := by nlinarith
  have hn₁ : 0 < ‖honeycombCoupling a (K + circleOffset r N j)‖ := norm_pos_iff.mpr hd₁
  have hn₂ : 0 < ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ := norm_pos_iff.mpr hd₂
  have hsqrt_lt : ∀ κ : EuclideanSpace ℝ (Fin 2), honeycombCoupling a κ ≠ 0 →
      0 < 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) ∧
      3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) <
        Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a κ‖ := by
    intro κ hd
    have hnd : 0 < ‖honeycombCoupling a κ‖ := norm_pos_iff.mpr hd
    have hpos : 0 < 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) := by
      have := sqrt_disc_gt_three_abs_beta (abs_lt.mpr ⟨hβm, by linarith⟩) hd
      rw [abs_of_neg hβ0] at this; linarith
    have h3β : 0 < -3 * β := by linarith
    have hrhs : Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2) <
        -3 * β + Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a κ‖ := by
      rw [Real.sqrt_lt' (by positivity)]
      have hsq : (Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a κ‖) ^ 2 =
          (1 - β ^ 2) * ‖honeycombCoupling a κ‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1mb.le]
      nlinarith [mul_pos h3β (mul_pos (Real.sqrt_pos.mpr h1mb) hnd)]
    exact ⟨hpos, by linarith⟩
  set S₁ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) *
    ‖honeycombCoupling a (K + circleOffset r N j)‖ ^ 2)
  set S₂ := 3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) *
    ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ ^ 2)
  obtain ⟨hS₁p, hS₁l⟩ := hsqrt_lt _ hd₁
  obtain ⟨hS₂p, hS₂l⟩ := hsqrt_lt _ hd₂
  have hprod : S₁ * S₂ < (1 - β ^ 2) * (‖honeycombCoupling a (K + circleOffset r N j)‖ *
      ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖) := by
    have hsq := Real.mul_self_sqrt h1mb.le
    calc
      S₁ * S₂ < (Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a (K + circleOffset r N j)‖) *
          (Real.sqrt (1 - β ^ 2) * ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖) :=
        mul_lt_mul'' hS₁l hS₂l hS₁p.le hS₂p.le
      _ = (1 - β ^ 2) * (‖honeycombCoupling a (K + circleOffset r N j)‖ *
          ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖) := by
        linear_combination ‖honeycombCoupling a (K + circleOffset r N j)‖ *
          ‖honeycombCoupling a (K + circleOffset r N (j + 1))‖ * hsq
  have hf_pos : 0 < chernHelperF a β K r N j := by
    rw [chernHelperF_def]; exact div_pos (mul_pos hS₁p hS₂p) (mul_pos hn₁ hn₂)
  have hf_lt : chernHelperF a β K r N j < 1 - β ^ 2 := by
    rw [chernHelperF_def]; exact (div_lt_iff₀ (mul_pos hn₁ hn₂)).mpr hprod
  rw [chernRadiusR_def]; exact (one_lt_div hf_pos).mpr hf_lt

private noncomputable def circleAngle (N j : ℕ) : ℝ :=
  -Real.pi + ((j : ℝ) - 1) * (2 * Real.pi / N)

private noncomputable def circlePhaseErr (a r : ℝ) (N j : ℕ) : ℂ :=
  honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) *
    (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N j : ℝ) : ℂ)))

private lemma circlePhaseErr_bounds {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a * r ≤ 1 / 10)
    (N j : ℕ) :
    let u := circlePhaseErr a r N j
    ‖u - 1‖ < 1 / 4 ∧ 0 < u.re ∧ u ≠ 0 ∧ |Complex.arg u| < Real.pi / 6 ∧
    honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) ≠ 0 ∧
    honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) /
      (‖honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j)‖ : ℂ) =
      Complex.exp (Complex.I * ((2 * Real.pi / 3 - circleAngle N j + Complex.arg u : ℝ) : ℂ)) := by
  intro u
  set θ := circleAngle N j
  set κ := circleOffset r N j
  have hκ_norm : ‖κ‖ = r := by
    have hsq : ‖κ‖ ^ 2 = r ^ 2 := by
      dsimp only [κ]; rw [circleOffset_def, vec2_norm_sq]
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
    nlinarith [norm_nonneg κ]
  obtain ⟨_, hrem⟩ := honeycombCoupling_K1_linear_approx ha κ (by rw [hκ_norm]; linarith)
  set L : ℂ := ((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
    (((-(1 / 2) * κ 0 + Real.sqrt 3 / 2 * κ 1 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 * κ 0 + 1 / 2 * κ 1 : ℝ) : ℂ) * Complex.I)
  have hL_eq : L = ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)) := by
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hκ0 : κ 0 = r * Real.cos θ := by
      dsimp only [κ, θ, circleAngle]; rw [circleOffset_def, vec2_apply_zero]
    have hκ1 : κ 1 = r * Real.sin θ := by
      dsimp only [κ, θ, circleAngle]; rw [circleOffset_def, vec2_apply_one]
    have hre : -(1 / 2) * κ 0 + Real.sqrt 3 / 2 * κ 1 = r * Real.cos (2 * Real.pi / 3 - θ) := by
      rw [hκ0, hκ1, Real.cos_sub, hcos, hsin]; ring
    have him : Real.sqrt 3 / 2 * κ 0 + 1 / 2 * κ 1 = r * Real.sin (2 * Real.pi / 3 - θ) := by
      rw [hκ0, hκ1, Real.sin_sub, hcos, hsin]; ring
    dsimp only [L]; rw [hre, him, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; push_cast; ring
  have hc_pos : 0 < a * r * Real.sqrt 3 / 2 := by positivity
  have hc : ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hexp : Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hscale : (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))) * L = 1 := by
    rw [hL_eq]
    calc (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
            Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))) *
          (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)))
        = (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ * ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hc, hexp, mul_one]
  have hu_sub : u - 1 = (honeycombCoupling a (brillouinVertex a 0 + κ) - L) *
      (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))) := by
    have h1 : L * (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))) = 1 := by
      rw [mul_comm, hscale]
    dsimp only [u, circlePhaseErr, θ, κ] at h1 ⊢
    rw [sub_mul, h1]
  have hnorm_fac : ‖((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
      Complex.exp (-Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ))‖ =
      (a * r * Real.sqrt 3 / 2)⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      show -Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ) =
        ((-(2 * Real.pi / 3 - θ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hbd_u : ‖u - 1‖ < 1 / 4 := by
    rw [hu_sub, norm_mul, hnorm_fac]
    have h1 : ‖honeycombCoupling a (brillouinVertex a 0 + κ) - L‖ * (a * r * Real.sqrt 3 / 2)⁻¹ ≤
        4 * (a * r) / Real.sqrt 3 := by
      rw [hκ_norm] at hrem
      calc
        ‖honeycombCoupling a (brillouinVertex a 0 + κ) - L‖ * (a * r * Real.sqrt 3 / 2)⁻¹
            ≤ (2 * (a * r) ^ 2) * (a * r * Real.sqrt 3 / 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hrem (by positivity)
        _ = 4 * (a * r) / Real.sqrt 3 := by have : 0 < a * r := mul_pos ha hr; field_simp; ring
    have h2 : 4 * (a * r) / Real.sqrt 3 ≤ 2 / (5 * Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 < Real.sqrt 3 by positivity]
    have h3 : 2 / (5 * Real.sqrt 3) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hs : 1.7 < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      linarith
    linarith
  have hre : 3 / 4 < u.re := by
    have h := Complex.abs_re_le_norm (u - 1)
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith [abs_lt.mp (h.trans_lt hbd_u)]
  have hnorm_u_gt : 3 / 4 < ‖u‖ := by
    linarith [norm_sub_norm_le 1 u, norm_sub_rev u 1, show ‖(1 : ℂ)‖ = 1 by norm_num]
  have him : |u.im| < 1 / 4 := by
    have h := Complex.abs_im_le_norm (u - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h; linarith
  have hu_ne : u ≠ 0 := by intro h; rw [h, Complex.zero_re] at hre; linarith
  have harg : |Complex.arg u| < Real.pi / 6 := by
    rw [Complex.arg_of_re_nonneg (by linarith), abs_lt]
    have hdiv : |u.im / ‖u‖| < 1 / 2 := by
      rw [abs_div, abs_norm, div_lt_iff₀ (norm_pos_iff.mpr hu_ne)]; linarith
    have him_mem : u.im / ‖u‖ ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [(abs_lt.mp hdiv).1], by linarith [(abs_lt.mp hdiv).2]⟩
    have hpi6 : -(Real.pi / 6) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
       ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩
    exact ⟨by rw [Real.lt_arcsin_iff_sin_lt hpi6.1 him_mem, Real.sin_neg, Real.sin_pi_div_six];
                linarith [(abs_lt.mp hdiv).1],
      by rw [Real.arcsin_lt_iff_lt_sin him_mem hpi6.2, Real.sin_pi_div_six];
         linarith [(abs_lt.mp hdiv).2]⟩
  have hd_eq : honeycombCoupling a (brillouinVertex a 0 + κ) =
      ((a * r * Real.sqrt 3 / 2 * ‖u‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ + Complex.arg u : ℝ) : ℂ)) := by
    have hu_polar : u = (‖u‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg u : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I u).symm
    have hd_rec : honeycombCoupling a (brillouinVertex a 0 + κ) =
        ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((2 * Real.pi / 3 - θ : ℝ) : ℂ)) * u := by
      dsimp only [u, circlePhaseErr, θ, κ]
      calc honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j)
          = honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) *
            (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) * ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
            (Complex.exp (Complex.I * ((2 * Real.pi / 3 - circleAngle N j : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N j : ℝ) : ℂ)))) := by
            rw [mul_inv_cancel₀ hc, mul_comm (Complex.exp (Complex.I * _)), hexp, mul_one, mul_one]
        _ = ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((2 * Real.pi / 3 - circleAngle N j : ℝ) : ℂ)) *
              (honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) *
                (((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ)⁻¹ *
                  Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N j : ℝ) : ℂ)))) := by
            ring
    rw [hd_rec]; nth_rw 1 [hu_polar]; rw [Complex.ofReal_mul, Complex.ofReal_add, mul_add,
      Complex.exp_add]; ring
  have hd_norm : ‖honeycombCoupling a (brillouinVertex a 0 + κ)‖ =
      a * r * Real.sqrt 3 / 2 * ‖u‖ := by
    rw [hd_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ a * r * Real.sqrt 3 / 2 * ‖u‖),
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hd_ne : honeycombCoupling a (brillouinVertex a 0 + κ) ≠ 0 := by
    rw [← norm_ne_zero_iff, hd_norm]; positivity
  refine ⟨hbd_u, by linarith, hu_ne, harg, hd_ne, ?_⟩
  rw [hd_norm]; rw [hd_eq]
  have hden : ((a * r * Real.sqrt 3 / 2 * ‖u‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_div_cancel_left₀ _ hden]

private lemma circlePhaseErr_arg_diff_lt {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (har : a * r ≤ 1 / 10) {N : ℕ} (hN4 : 4 ≤ N) (j : ℕ) :
    |Complex.arg (circlePhaseErr a r N j) - Complex.arg (circlePhaseErr a r N (j + 1))| <
      2 * Real.pi / N := by
  set u₁ := circlePhaseErr a r N j
  set u₂ := circlePhaseErr a r N (j + 1)
  set θ₁ := circleAngle N j
  set θ₂ := circleAngle N (j + 1)
  set κ₁ := circleOffset r N j
  set κ₂ := circleOffset r N (j + 1)
  have hb₁ := circlePhaseErr_bounds ha hr har N j
  have hb₂ := circlePhaseErr_bounds ha hr har N (j + 1)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_pos : 0 < 2 * Real.pi / N := div_pos Real.two_pi_pos hN_pos
  have hstep_le : 2 * Real.pi / N ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    nlinarith [show (4 : ℝ) ≤ N by exact_mod_cast hN4, Real.pi_pos]
  have hθ_diff : θ₂ - θ₁ = 2 * Real.pi / N := by dsimp only [θ₁, θ₂, circleAngle]; push_cast; ring
  have hκ_norm : ∀ k, ‖circleOffset r N k‖ = r := fun k ↦ by
    have hsq : ‖circleOffset r N k‖ ^ 2 = r ^ 2 := by
      rw [circleOffset_def, vec2_norm_sq]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq (-Real.pi +
        ((k : ℝ) - 1) * (2 * Real.pi / N))
    nlinarith [norm_nonneg (circleOffset r N k)]
  have hκ_diff : ‖κ₁ - κ₂‖ ≤ r * (2 * Real.pi / N) := by
    have hcirc : (Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2 =
        ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 := by
      have heq : Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ)) =
          ((Real.cos θ₁ - Real.cos θ₂ : ℝ) : ℂ) +
            ((Real.sin θ₁ - Real.sin θ₂ : ℝ) : ℂ) * Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, mul_comm Complex.I, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hsq : ‖κ₁ - κ₂‖ ^ 2 ≤ (r * (2 * Real.pi / N)) ^ 2 := by
      have hexp : ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤
          2 * Real.pi / N :=
        (complex_exp_I_lip θ₁ θ₂).trans (by rw [show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, hθ_diff,
          abs_neg, abs_of_pos hstep_pos])
      have hexp_sq : ‖Complex.exp (Complex.I * (θ₁ : ℂ)) -
          Complex.exp (Complex.I * (θ₂ : ℂ))‖ ^ 2 ≤ (2 * Real.pi / N) ^ 2 := by
        nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ₁ : ℂ)) -
          Complex.exp (Complex.I * (θ₂ : ℂ)))]
      have hsub : ‖κ₁ - κ₂‖ ^ 2 =
          r ^ 2 * ((Real.cos θ₁ - Real.cos θ₂) ^ 2 + (Real.sin θ₁ - Real.sin θ₂) ^ 2) := by
        have hk : κ₁ - κ₂ = vec2 (r * Real.cos θ₁ - r * Real.cos θ₂)
            (r * Real.sin θ₁ - r * Real.sin θ₂) := by
          dsimp only [κ₁, κ₂, θ₁, θ₂, circleAngle]; rw [circleOffset_def, circleOffset_def]
          exact vec2_sub _ _ _ _
        rw [hk, vec2_norm_sq]; ring
      rw [hsub, hcirc]; nlinarith [sq_nonneg r]
    nlinarith [norm_nonneg (κ₁ - κ₂), mul_nonneg hr.le hstep_pos.le]
  set L : EuclideanSpace ℝ (Fin 2) → ℂ := fun h ↦ ((a * Real.sqrt 3 / 2 : ℝ) : ℂ) *
    (((-(1 / 2) * h 0 + Real.sqrt 3 / 2 * h 1 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 * h 0 + 1 / 2 * h 1 : ℝ) : ℂ) * Complex.I)
  have hL_eq : ∀ k, L (circleOffset r N k) = ((a * r * Real.sqrt 3 / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi / 3 - circleAngle N k : ℝ) : ℂ)) := by
    intro k
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hk0 : circleOffset r N k 0 = r * Real.cos (circleAngle N k) := by
      rw [circleOffset_def, vec2_apply_zero]; rfl
    have hk1 : circleOffset r N k 1 = r * Real.sin (circleAngle N k) := by
      rw [circleOffset_def, vec2_apply_one]; rfl
    have hre : -(1 / 2) * circleOffset r N k 0 + Real.sqrt 3 / 2 * circleOffset r N k 1 =
        r * Real.cos (2 * Real.pi / 3 - circleAngle N k) := by
      rw [hk0, hk1, Real.cos_sub, hcos, hsin]; ring
    have him : Real.sqrt 3 / 2 * circleOffset r N k 0 + 1 / 2 * circleOffset r N k 1 =
        r * Real.sin (2 * Real.pi / 3 - circleAngle N k) := by
      rw [hk0, hk1, Real.sin_sub, hcos, hsin]; ring
    dsimp only [L]; rw [hre, him, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; push_cast; ring
  set c := a * r * Real.sqrt 3 / 2
  have hc_pos : 0 < c := by positivity
  have hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  set E : ℕ → ℂ := fun k ↦ (c : ℂ)⁻¹ *
    Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N k : ℝ) : ℂ))
  have hu_sub : ∀ k, circlePhaseErr a r N k - 1 =
      (honeycombCoupling a (brillouinVertex a 0 + circleOffset r N k) - L (circleOffset r N k)) *
        E k := by
    intro k
    have hEL : E k * L (circleOffset r N k) = 1 := by
      rw [hL_eq k]; dsimp only [E]
      have hexp : Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N k : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi / 3 - circleAngle N k : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      calc ((c : ℂ)⁻¹ * Complex.exp (-Complex.I * ↑(2 * Real.pi / 3 - circleAngle N k))) *
            ((c : ℂ) * Complex.exp (Complex.I * ↑(2 * Real.pi / 3 - circleAngle N k)))
          = ((c : ℂ)⁻¹ * (c : ℂ)) *
            (Complex.exp (-Complex.I * ↑(2 * Real.pi / 3 - circleAngle N k)) *
              Complex.exp (Complex.I * ↑(2 * Real.pi / 3 - circleAngle N k))) := by ring
        _ = 1 := by rw [inv_mul_cancel₀ hc, hexp, mul_one]
    have hEL' : L (circleOffset r N k) * E k = 1 := by rw [mul_comm, hEL]
    dsimp only [circlePhaseErr, E, c] at hEL' ⊢
    rw [sub_mul, hEL']
  have hE_norm : ‖E (j + 1)‖ = c⁻¹ := by
    dsimp only [E]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
      show -Complex.I * ((2 * Real.pi / 3 - θ₂ : ℝ) : ℂ) =
        ((-(2 * Real.pi / 3 - θ₂) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hE_diff : ‖E j - E (j + 1)‖ ≤ c⁻¹ * (2 * Real.pi / N) := by
    dsimp only [E]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hlin := complex_exp_I_lip (-(2 * Real.pi / 3 - θ₁)) (-(2 * Real.pi / 3 - θ₂))
    rw [show Complex.I * ((-(2 * Real.pi / 3 - θ₁) : ℝ) : ℂ) =
        -Complex.I * ((2 * Real.pi / 3 - θ₁ : ℝ) : ℂ) by push_cast; ring,
      show Complex.I * ((-(2 * Real.pi / 3 - θ₂) : ℝ) : ℂ) =
        -Complex.I * ((2 * Real.pi / 3 - θ₂ : ℝ) : ℂ) by push_cast; ring] at hlin
    exact hlin.trans (by rw [show -(2 * Real.pi / 3 - θ₁) - -(2 * Real.pi / 3 - θ₂) =
      -(θ₂ - θ₁) by ring, hθ_diff, abs_neg, abs_of_pos hstep_pos])
  have hrem1 := (honeycombCoupling_K1_linear_approx ha κ₁ (by rw [hκ_norm j]; linarith)).2
  rw [hκ_norm j] at hrem1
  have hrem_diff : ‖(honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) -
      (honeycombCoupling a (brillouinVertex a 0 + κ₂) - L κ₂)‖ ≤
      2 * (a * r) ^ 2 * (2 * Real.pi / N) := by
    have hd := honeycombCoupling_K1_rem_diff_le ha hr.le κ₁ κ₂ (hκ_norm j).le (hκ_norm (j + 1)).le
    exact hd.trans (by calc 2 * (a * r) * (a * ‖κ₁ - κ₂‖)
        ≤ 2 * (a * r) * (a * (r * (2 * Real.pi / N))) := by gcongr
      _ = 2 * (a * r) ^ 2 * (2 * Real.pi / N) := by ring)
  have hu_diff : ‖u₁ - u₂‖ ≤ (4 / (5 * Real.sqrt 3)) * (2 * Real.pi / N) := by
    have hsplit : u₁ - u₂ =
        (honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) * (E j - E (j + 1)) +
        ((honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) -
          (honeycombCoupling a (brillouinVertex a 0 + κ₂) - L κ₂)) * E (j + 1) := by
      have hs1 := hu_sub j; have hs2 := hu_sub (j + 1)
      dsimp only [u₁, u₂, κ₁, κ₂] at *; linear_combination hs1 - hs2
    have h1 : ‖u₁ - u₂‖ ≤ (8 * (a * r) / Real.sqrt 3) * (2 * Real.pi / N) := by
      calc ‖u₁ - u₂‖
          ≤ ‖(honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) * (E j - E (j + 1))‖ +
            ‖((honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) -
              (honeycombCoupling a (brillouinVertex a 0 + κ₂) - L κ₂)) * E (j + 1)‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ = ‖honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁‖ * ‖E j - E (j + 1)‖ +
            ‖(honeycombCoupling a (brillouinVertex a 0 + κ₁) - L κ₁) -
              (honeycombCoupling a (brillouinVertex a 0 + κ₂) - L κ₂)‖ * ‖E (j + 1)‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (2 * (a * r) ^ 2) * (c⁻¹ * (2 * Real.pi / N)) +
            (2 * (a * r) ^ 2 * (2 * Real.pi / N)) * c⁻¹ :=
            add_le_add (mul_le_mul hrem1 hE_diff (norm_nonneg _) (by positivity))
              (mul_le_mul hrem_diff hE_norm.le (norm_nonneg _) (by positivity))
        _ = (8 * (a * r) / Real.sqrt 3) * (2 * Real.pi / N) := by
            dsimp only [c]; have : 0 < a * r := mul_pos ha hr; field_simp; ring
    have har8 : 8 * (a * r) / Real.sqrt 3 ≤ 4 / (5 * Real.sqrt 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show 0 < Real.sqrt 3 by positivity]
    exact h1.trans (mul_le_mul_of_nonneg_right har8 hstep_pos.le)
  have hu2_gt : 3 / 4 < ‖u₂‖ := by
    linarith [norm_sub_norm_le 1 u₂, norm_sub_rev u₂ 1, hb₂.1, show ‖(1 : ℂ)‖ = 1 by norm_num]
  set z := u₁ / u₂
  have hz_bd : ‖z - 1‖ < Real.sin (2 * Real.pi / N) := by
    have hz_eq : z - 1 = (u₁ - u₂) / u₂ := by dsimp only [z]; rw [div_sub_one hb₂.2.2.1]
    have h1 : ‖z - 1‖ < (16 / (15 * Real.sqrt 3)) * (2 * Real.pi / N) := by
      rw [hz_eq, norm_div]
      calc ‖u₁ - u₂‖ / ‖u₂‖ ≤ ((4 / (5 * Real.sqrt 3)) * (2 * Real.pi / N)) / ‖u₂‖ :=
            div_le_div_of_nonneg_right hu_diff (norm_nonneg _)
        _ < ((4 / (5 * Real.sqrt 3)) * (2 * Real.pi / N)) / (3 / 4) :=
            div_lt_div_of_pos_left (by positivity) (by norm_num) hu2_gt
        _ = (16 / (15 * Real.sqrt 3)) * (2 * Real.pi / N) := by ring
    have hcoef : 16 / (15 * Real.sqrt 3) < 2 / Real.pi := by
      rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      have hs3 : (1.732 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
    have h2 : (16 / (15 * Real.sqrt 3)) * (2 * Real.pi / N) < 2 / Real.pi * (2 * Real.pi / N) :=
      mul_lt_mul_of_pos_right hcoef hstep_pos
    exact (h1.trans h2).trans_le (Real.mul_le_sin hstep_pos.le hstep_le)
  have hz_lt1 : ‖z - 1‖ < 1 := hz_bd.trans_le (Real.sin_le_one _)
  have hz_re : 0 < z.re := by
    have h := (Complex.abs_re_le_norm (z - 1)).trans_lt hz_lt1
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith [(abs_lt.mp h).1]
  have hz_im : |z.im / ‖z‖| < Real.sin (2 * Real.pi / N) := by
    set s := ‖z - 1‖
    have hz_ne : z ≠ 0 := by intro h; rw [h, Complex.zero_re] at hz_re; linarith
    have hs_sq : (z.re - 1) ^ 2 + z.im ^ 2 = s ^ 2 := by
      dsimp only [s]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]; ring
    have hzn_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hineq : z.im ^ 2 ≤ s ^ 2 * ‖z‖ ^ 2 := by
      have h1ms : 0 ≤ 1 - s ^ 2 := by nlinarith [norm_nonneg (z - 1)]
      nlinarith [sq_nonneg (s ^ 2 + (z.re - 1))]
    have hdiv_sq : (z.im / ‖z‖) ^ 2 ≤ s ^ 2 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hz_ne))]; exact hineq
    have hle : |z.im / ‖z‖| ≤ s := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (show 0 ≤ s from norm_nonneg (z - 1))]
      exact Real.sqrt_le_sqrt hdiv_sq
    exact hle.trans_lt hz_bd
  have hz_arg : |Complex.arg z| < 2 * Real.pi / N := by
    rw [Complex.arg_of_re_nonneg hz_re.le, abs_lt]
    have him_mem : z.im / ‖z‖ ∈ Set.Icc (-1 : ℝ) 1 := by
      have h1 := abs_lt.mp (hz_im.trans_le (Real.sin_le_one _))
      exact ⟨h1.1.le, h1.2.le⟩
    have hstep_mem : -(2 * Real.pi / N) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        2 * Real.pi / N ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact ⟨by rw [Real.lt_arcsin_iff_sin_lt hstep_mem.1 him_mem, Real.sin_neg];
                linarith [(abs_lt.mp hz_im).1],
      by rw [Real.arcsin_lt_iff_lt_sin him_mem hstep_mem.2];
         linarith [(abs_lt.mp hz_im).2]⟩
  have harg_sub : Complex.arg z = Complex.arg u₁ - Complex.arg u₂ := by
    have hu1_p : u₁ = (‖u₁‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg u₁ : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I u₁).symm
    have hu2_p : u₂ = (‖u₂‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg u₂ : ℂ)) := by
      simpa [mul_comm] using (Complex.norm_mul_exp_arg_mul_I u₂).symm
    have hz_p : z = ((‖u₁‖ / ‖u₂‖ : ℝ) : ℂ) *
        Complex.exp (((Complex.arg u₁ - Complex.arg u₂ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [z]; nth_rw 1 [hu1_p, hu2_p]
      rw [Complex.ofReal_div, Complex.ofReal_sub, sub_mul, Complex.exp_sub]
      have he2 : Complex.exp ((Complex.arg u₂ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hu2n : (‖u₂‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb₂.2.2.1)
      field_simp
    have hpos_n : 0 < ‖u₁‖ / ‖u₂‖ :=
      div_pos (norm_pos_iff.mpr hb₁.2.2.1) (norm_pos_iff.mpr hb₂.2.2.1)
    rw [hz_p, Complex.arg_real_mul _ hpos_n, Complex.arg_exp_mul_I]
    exact (toIocMod_eq_self Real.two_pi_pos).mpr
      ⟨by linarith [(abs_lt.mp hb₁.2.2.2.1).1, (abs_lt.mp hb₂.2.2.2.1).2],
       by linarith [(abs_lt.mp hb₁.2.2.2.1).2, (abs_lt.mp hb₂.2.2.2.1).1]⟩
  rwa [← harg_sub]

private lemma circlePhaseErr_periodic {a r : ℝ} {N : ℕ} (hN : N ≠ 0) :
    circlePhaseErr a r N (N + 1) = circlePhaseErr a r N 1 := by
  have h1 : circleOffset r N (N + 1) = circleOffset r N 1 := by
    simpa [add_comm] using circleOffset_period r hN 1
  have h2 : Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N (N + 1) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N 1 : ℝ) : ℂ)) := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hθ : 2 * Real.pi / 3 - circleAngle N (N + 1) =
        (2 * Real.pi / 3 - circleAngle N 1) - 2 * Real.pi := by
      dsimp only [circleAngle]; push_cast; field_simp; ring
    rw [hθ, Complex.ofReal_sub, mul_sub, Complex.exp_sub]
    have hper : Complex.exp (-Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show -Complex.I * ((2 * Real.pi : ℝ) : ℂ) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
        by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hper, div_one]
  dsimp only [circlePhaseErr]; rw [h1, h2]

private lemma berryPhase_bounds_on_K1 {a β r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a * r ≤ 1 / 10)
    (hβ : |β| < 1) {n : ℕ} (hn : 2 ≤ n) (usePlus : Bool)
    (hr_pos : ∀ j ∈ Finset.Icc 1 (2 * n),
      0 < chernRadiusR a (if usePlus then β else -β) (brillouinVertex a 0) r (2 * n) j)
    (hmode : (∀ j ∈ Finset.Icc 1 (2 * n),
        chernRadiusR a (if usePlus then β else -β) (brillouinVertex a 0) r (2 * n) j < 1) ∨
      (∀ j ∈ Finset.Icc 1 (2 * n),
        1 < chernRadiusR a (if usePlus then β else -β) (brillouinVertex a 0) r (2 * n) j)) :
    let v := if usePlus then honeycombEigvecPlus a β else honeycombEigvecMinus a β
    let s := discreteBerryPhaseCircle β v (brillouinVertex a 0) r (2 * n)
    if (∀ j ∈ Finset.Icc 1 (2 * n),
        chernRadiusR a (if usePlus then β else -β) (brillouinVertex a 0) r (2 * n) j < 1)
      then s ∈ Set.Ioo 0 Real.pi
      else s ∈ Set.Ioo Real.pi (2 * Real.pi) := by
  intro v s
  set N := 2 * n
  have hN4 : 4 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  set α : ℕ → ℝ := fun j ↦
    2 * Real.pi / N + Complex.arg (circlePhaseErr a r N j) -
      Complex.arg (circlePhaseErr a r N (j + 1))
  have hα_mem : ∀ j, α j ∈ Set.Ioo 0 Real.pi := by
    intro j
    have h1 := (circlePhaseErr_bounds ha hr har N j).2.2.2.1
    have h2 := (circlePhaseErr_bounds ha hr har N (j + 1)).2.2.2.1
    have hdiff := circlePhaseErr_arg_diff_lt ha hr har hN4 j
    have hstep_le : 2 * Real.pi / N ≤ Real.pi / 2 := by
      rw [div_le_div_iff₀ hN_pos (by norm_num)]
      nlinarith [show (4 : ℝ) ≤ N by exact_mod_cast hN4, Real.pi_pos]
    exact ⟨by linarith [(abs_lt.mp hdiff).1], by linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1,
      Real.pi_pos]⟩
  have hα_sum : ∑ j ∈ Finset.Icc 1 N, α j = 2 * Real.pi := by
    have hsplit : ∑ j ∈ Finset.Icc 1 N, α j = (∑ _j ∈ Finset.Icc 1 N, (2 * Real.pi / N)) +
        ∑ j ∈ Finset.Icc 1 N, (Complex.arg (circlePhaseErr a r N j) -
          Complex.arg (circlePhaseErr a r N (j + 1))) := by
      simp only [α, add_sub_assoc, Finset.sum_add_distrib]
    have hIcc : ∑ j ∈ Finset.Icc 1 N, (Complex.arg (circlePhaseErr a r N j) -
        Complex.arg (circlePhaseErr a r N (j + 1))) =
        ∑ k ∈ Finset.range N, (Complex.arg (circlePhaseErr a r N (k + 1)) -
          Complex.arg (circlePhaseErr a r N (k + 2))) := by
      refine Finset.sum_bij (fun j _ ↦ j - 1)
        (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun k hk ↦ ⟨k +
          1, Finset.mem_Icc.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩,
          by omega⟩) ?_
      intro j hj; simp only [Finset.mem_Icc] at hj
      rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega]
    have htel : ∑ j ∈ Finset.Icc 1 N, (Complex.arg (circlePhaseErr a r N j) -
        Complex.arg (circlePhaseErr a r N (j + 1))) = 0 := by
      rw [hIcc, Finset.sum_range_sub' (fun k ↦ Complex.arg (circlePhaseErr a r N (k + 1))) N,
        circlePhaseErr_periodic (by omega), sub_self]
    rw [hsplit, htel, add_zero, Finset.sum_const, Nat.card_Icc,
      show N + 1 - 1 = N by omega, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne']
  have hterm_arg : ∀ j ∈ Finset.Icc 1 N,
      (Complex.log (weightedInner2D β (v (brillouinVertex a 0 + circleOffset r N j))
        (v (brillouinVertex a 0 + circleOffset r N (j + 1))))).im =
      Complex.arg ((chernRadiusR a (if usePlus then β else -β) (brillouinVertex a 0) r N j : ℂ) *
        Complex.exp (Complex.I * (α j : ℂ)) + 1) := by
    intro j _
    have hb₁ := circlePhaseErr_bounds ha hr har N j
    have hb₂ := circlePhaseErr_bounds ha hr har N (j + 1)
    have hstar_d2 : star (honeycombCoupling a (brillouinVertex a 0 + circleOffset r N (j + 1))) /
        (‖honeycombCoupling a (brillouinVertex a 0 + circleOffset r N (j + 1))‖ : ℂ) =
        Complex.exp (-Complex.I * ((2 * Real.pi / 3 - circleAngle N (j + 1) +
          Complex.arg (circlePhaseErr a r N (j + 1)) : ℝ) : ℂ)) := by
      rw [← Complex.conj_ofReal ‖honeycombCoupling a (brillouinVertex a 0 +
          circleOffset r N (j + 1))‖,
        ← Complex.star_def, ← star_div₀, hb₂.2.2.2.2.2, Complex.star_def, ← Complex.exp_conj,
        map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have hphase : (honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j) /
        (‖honeycombCoupling a (brillouinVertex a 0 + circleOffset r N j)‖ : ℂ)) *
        (star (honeycombCoupling a (brillouinVertex a 0 + circleOffset r N (j + 1))) /
        (‖honeycombCoupling a (brillouinVertex a 0 + circleOffset r N (j + 1))‖ : ℂ)) =
        Complex.exp (Complex.I * (α j : ℂ)) := by
      rw [hb₁.2.2.2.2.2, hstar_d2, ← Complex.exp_add]; congr 1
      have hdiff_ang : circleAngle N (j + 1) - circleAngle N j = 2 * Real.pi / N := by
        dsimp only [circleAngle]; push_cast; ring
      rw [show Complex.I * ((2 * Real.pi / 3 - circleAngle N j +
          Complex.arg (circlePhaseErr a r N j) : ℝ) : ℂ) +
          -Complex.I * ((2 * Real.pi / 3 - circleAngle N (j + 1) +
          Complex.arg (circlePhaseErr a r N (j + 1)) : ℝ) : ℂ) =
          Complex.I * ((circleAngle N (j + 1) - circleAngle N j +
            Complex.arg (circlePhaseErr a r N j) -
            Complex.arg (circlePhaseErr a r N (j + 1)) : ℝ) : ℂ) by push_cast; ring, hdiff_ang]
    rw [Complex.log_im]
    cases usePlus
    · simp only [Bool.false_eq_true, ↓reduceIte, v]
      rw [weightedInner2D_eigvecMinus_overlap hβ (brillouinVertex a 0) r N j hb₁.2.2.2.2.1
        hb₂.2.2.2.2.1, mul_assoc (chernRadiusR a (-β) (brillouinVertex a 0) r N j : ℂ), hphase]
      have hpos : 0 < (1 - β) / (honeycombNormConstMinus a β
          (brillouinVertex a 0 + circleOffset r N j) *
          honeycombNormConstMinus a β (brillouinVertex a 0 + circleOffset r N (j + 1))) :=
        div_pos (by linarith [(abs_lt.mp hβ).2])
          (mul_pos (honeycombNormConstMinus_pos hβ _) (honeycombNormConstMinus_pos hβ _))
      exact Complex.arg_real_mul _ hpos
    · simp only [↓reduceIte, v]
      rw [weightedInner2D_eigvecPlus_overlap hβ (brillouinVertex a 0) r N j hb₁.2.2.2.2.1
        hb₂.2.2.2.2.1, mul_assoc (chernRadiusR a β (brillouinVertex a 0) r N j : ℂ), hphase]
      have hpos : 0 < (1 - β) / (honeycombNormConstPlus a β
          (brillouinVertex a 0 + circleOffset r N j) *
          honeycombNormConstPlus a β (brillouinVertex a 0 + circleOffset r N (j + 1))) :=
        div_pos (by linarith [(abs_lt.mp hβ).2])
          (mul_pos (honeycombNormConstPlus_pos hβ _) (honeycombNormConstPlus_pos hβ _))
      exact Complex.arg_real_mul _ hpos
  have hmem1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hne : Finset.Nonempty (Finset.Icc 1 N) := ⟨1, hmem1⟩
  rcases hmode with hlt | hgt
  · have hstep : ∀ j ∈ Finset.Icc 1 N,
        (Complex.log (weightedInner2D β (v (brillouinVertex a 0 + circleOffset r N j))
          (v (brillouinVertex a 0 + circleOffset r N (j + 1))))).im ∈ Set.Ioo 0 (α j / 2) :=
      fun j hj ↦ by rw [hterm_arg j hj]; exact lemma1_pos_lt (hr_pos j hj) (hlt j hj) (hα_mem j)
    rw [ite_eq_left_iff.mpr (fun hn_lt ↦ False.elim (hn_lt hlt))]
    dsimp only [s]; rw [discreteBerryPhaseCircle_def]
    refine ⟨Finset.sum_pos (fun j hj ↦ (hstep j hj).1) hne, ?_⟩
    calc
      ∑ j ∈ Finset.Icc 1 N, (Complex.log _).im < ∑ j ∈ Finset.Icc 1 N, α j / 2 :=
        Finset.sum_lt_sum (fun j hj ↦ (hstep j hj).2.le) ⟨1, hmem1, (hstep 1 hmem1).2⟩
      _ = Real.pi := by rw [← Finset.sum_div, hα_sum]; ring
  · have hstep : ∀ j ∈ Finset.Icc 1 N,
        (Complex.log (weightedInner2D β (v (brillouinVertex a 0 + circleOffset r N j))
          (v (brillouinVertex a 0 + circleOffset r N (j + 1))))).im ∈
          Set.Ioo (α j / 2) (α j) :=
      fun j hj ↦ by rw [hterm_arg j hj]; exact lemma1_pos_gt (hgt j hj) (hα_mem j)
    rw [ite_eq_right_iff.mpr (fun h_lt ↦ by exfalso; linarith [h_lt 1 hmem1, hgt 1 hmem1])]
    dsimp only [s]; rw [discreteBerryPhaseCircle_def]
    have hlow : Real.pi < ∑ j ∈ Finset.Icc 1 N, (Complex.log
        (weightedInner2D β (v (brillouinVertex a 0 + circleOffset r N j))
          (v (brillouinVertex a 0 + circleOffset r N (j + 1))))).im := by
      calc Real.pi = ∑ j ∈ Finset.Icc 1 N, α j / 2 := by rw [← Finset.sum_div, hα_sum]; ring
        _ < ∑ j ∈ Finset.Icc 1 N, (Complex.log _).im :=
          Finset.sum_lt_sum (fun j hj ↦ (hstep j hj).1.le) ⟨1, hmem1, (hstep 1 hmem1).1⟩
    have hhigh : ∑ j ∈ Finset.Icc 1 N, (Complex.log
        (weightedInner2D β (v (brillouinVertex a 0 + circleOffset r N j))
          (v (brillouinVertex a 0 + circleOffset r N (j + 1))))).im < 2 * Real.pi := by
      calc ∑ j ∈ Finset.Icc 1 N, (Complex.log _).im < ∑ j ∈ Finset.Icc 1 N, α j :=
          Finset.sum_lt_sum (fun j hj ↦ (hstep j hj).2.le) ⟨1, hmem1, (hstep 1 hmem1).2⟩
        _ = 2 * Real.pi := hα_sum
    exact ⟨hlow, hhigh⟩

private lemma chern_neg_of_berry_Ioo_zero_pi {s : ℝ} (hs : s ∈ Set.Ioo 0 Real.pi) :
    -((s : Real.Angle).toReal / (2 * Real.pi)) < 0 := by
  rw [Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [hs.1, Real.pi_pos], hs.2.le⟩]
  exact neg_lt_zero.mpr (div_pos hs.1 Real.two_pi_pos)

private lemma chern_pos_of_berry_Ioo_pi_two_pi {s : ℝ} (hs : s ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    0 < -((s : Real.Angle).toReal / (2 * Real.pi)) := by
  rw [Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr
    ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩]
  have hneg : s - 2 * Real.pi < 0 := by linarith [hs.2]
  have : (s - 2 * Real.pi) / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hneg Real.two_pi_pos
  linarith

/-- Lemma `chern_lemma` part (iii) (`paper.tex:667`, with `L745` sharpened to `(π, 2π)`):
for `N = 2n ≥ 4` and `0 < a r ≤ 1 / 10`, `v₊` gives `sgn C^N_{K₁} = -sgn β` while `v₋` gives
`sgn C^N_{K₁} = sgn β`. -/
theorem chern_lemma_part3 {a β r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a * r ≤ 1 / 10)
    (hβ : |β| < 1) {n : ℕ} (hn : 2 ≤ n) :
    (0 < β →
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β)
        (brillouinVertex a 0) r (2 * n) ∈ Set.Ioo 0 Real.pi ∧
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r (2 * n) < 0 ∧
      discreteBerryPhaseCircle β (honeycombEigvecMinus a β)
        (brillouinVertex a 0) r (2 * n) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
      0 < discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r (2 * n)) ∧
    (β < 0 →
      discreteBerryPhaseCircle β (honeycombEigvecPlus a β)
        (brillouinVertex a 0) r (2 * n) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
      0 < discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r (2 * n) ∧
      discreteBerryPhaseCircle β (honeycombEigvecMinus a β)
        (brillouinVertex a 0) r (2 * n) ∈ Set.Ioo 0 Real.pi ∧
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r (2 * n) < 0) := by
  have hβ_lt : -1 < β ∧ β < 1 := abs_lt.mp hβ
  have hd_ne : ∀ j, honeycombCoupling a (brillouinVertex a 0 + circleOffset r (2 * n) j) ≠ 0 :=
    fun j ↦ (circlePhaseErr_bounds ha hr har (2 * n) j).2.2.2.2.1
  have hmem1 : 1 ∈ Finset.Icc 1 (2 * n) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  constructor
  · intro hβ0
    have hrP : ∀ j ∈ Finset.Icc 1 (2 * n),
        0 < chernRadiusR a β (brillouinVertex a 0) r (2 * n) j ∧
        chernRadiusR a β (brillouinVertex a 0) r (2 * n) j < 1 := fun j _ ↦
      chernRadiusR_lt_one_of_pos hβ0 hβ_lt.2 _ r (2 * n) j (hd_ne j) (hd_ne (j + 1))
    have hbP := berryPhase_bounds_on_K1 ha hr har hβ hn true
      (fun j hj ↦ (hrP j hj).1) (Or.inl fun j hj ↦ (hrP j hj).2)
    simp only [↓reduceIte] at hbP
    rw [ite_eq_left_iff.mpr (fun hn_lt ↦ False.elim (hn_lt fun j hj ↦ (hrP j hj).2))] at hbP
    have hrM : ∀ j ∈ Finset.Icc 1 (2 * n),
        1 < chernRadiusR a (-β) (brillouinVertex a 0) r (2 * n) j := fun j _ ↦
      chernRadiusR_gt_one_of_neg (by linarith) (by linarith) _ r (2 * n) j (hd_ne j) (hd_ne (j + 1))
    have hbM := berryPhase_bounds_on_K1 ha hr har hβ hn false
      (fun j hj ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; linarith [hrM j hj])
      (Or.inr fun j hj ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; exact hrM j hj)
    simp only [Bool.false_eq_true, ↓reduceIte] at hbM
    rw [ite_eq_right_iff.mpr (fun h_lt ↦ by exfalso; linarith [h_lt 1 hmem1, hrM 1 hmem1])] at hbM
    exact ⟨hbP, by rw [discreteValleyChern_def]; exact chern_neg_of_berry_Ioo_zero_pi hbP,
      hbM, by rw [discreteValleyChern_def]; exact chern_pos_of_berry_Ioo_pi_two_pi hbM⟩
  · intro hβ0
    have hrP : ∀ j ∈ Finset.Icc 1 (2 * n),
        1 < chernRadiusR a β (brillouinVertex a 0) r (2 * n) j := fun j _ ↦
      chernRadiusR_gt_one_of_neg hβ_lt.1 hβ0 _ r (2 * n) j (hd_ne j) (hd_ne (j + 1))
    have hbP := berryPhase_bounds_on_K1 ha hr har hβ hn true
      (fun j hj ↦ by simp only [↓reduceIte]; linarith [hrP j hj])
      (Or.inr fun j hj ↦ by simp only [↓reduceIte]; exact hrP j hj)
    simp only [↓reduceIte] at hbP
    rw [ite_eq_right_iff.mpr (fun h_lt ↦ by exfalso; linarith [h_lt 1 hmem1, hrP 1 hmem1])] at hbP
    have hrM : ∀ j ∈ Finset.Icc 1 (2 * n),
        0 < chernRadiusR a (-β) (brillouinVertex a 0) r (2 * n) j ∧
        chernRadiusR a (-β) (brillouinVertex a 0) r (2 * n) j < 1 := fun j _ ↦
      chernRadiusR_lt_one_of_pos (by linarith) (by linarith) _ r (2 * n) j (hd_ne j) (hd_ne (j + 1))
    have hbM := berryPhase_bounds_on_K1 ha hr har hβ hn false
      (fun j hj ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; exact (hrM j hj).1)
      (Or.inl fun j hj ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; exact (hrM j hj).2)
    simp only [Bool.false_eq_true, ↓reduceIte] at hbM
    rw [ite_eq_left_iff.mpr (fun hn_lt ↦ False.elim (hn_lt fun j hj ↦ (hrM j hj).2))] at hbM
    exact ⟨hbP, by rw [discreteValleyChern_def]; exact chern_pos_of_berry_Ioo_pi_two_pi hbP,
      hbM, by rw [discreteValleyChern_def]; exact chern_neg_of_berry_Ioo_zero_pi hbM⟩

/-- Full Lemma `chern_lemma` part (ii) (`paper.tex:662-666`) for `N = 2n ≥ 4`, `0 < a r ≤ 1/10`,
and `β ∈ (-1, 1) \ {0}`: valley equalities and `C^N_{K₁} = -C^N_{K₄}`. -/
theorem chern_lemma_part2 {a β r : ℝ} (ha : 0 < a) (hr : 0 < r) (har : a * r ≤ 1 / 10)
    (hβ : |β| < 1) (hβ0 : β ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    (discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r (2 * n) =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 2) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 2) r (2 * n) =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 4) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 1) r (2 * n) =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 5) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 5) r (2 * n) =
      discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 3) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 0) r (2 * n) =
      -discreteValleyChern β (honeycombEigvecPlus a β) (brillouinVertex a 3) r (2 * n)) ∧
    (discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r (2 * n) =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 2) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 2) r (2 * n) =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 4) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 1) r (2 * n) =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 5) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 5) r (2 * n) =
      discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 3) r (2 * n) ∧
     discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 0) r (2 * n) =
      -discreteValleyChern β (honeycombEigvecMinus a β) (brillouinVertex a 3) r (2 * n)) := by
  have hper := chern_lemma_part2_periodicity ha.ne' β r (2 * n)
  have h3 := chern_lemma_part3 ha hr har hβ hn
  have hne_pi : ∀ {s : ℝ}, (s ∈ Set.Ioo 0 Real.pi ∨ s ∈ Set.Ioo Real.pi (2 * Real.pi)) →
      (s : Real.Angle) ≠ Real.pi := by
    intro s hs heq
    rcases hs with h1 | h2
    · have htr := Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr ⟨by linarith [h1.1, Real.pi_pos],
      h1.2.le⟩
      rw [heq, Real.Angle.toReal_pi] at htr; linarith [h1.2]
    · have htr := Real.Angle.toReal_coe_eq_self_sub_two_pi_iff.mpr ⟨h2.1, by linarith [h2.2,
      Real.pi_pos]⟩
      rw [heq, Real.Angle.toReal_pi] at htr; linarith [h2.2, Real.pi_pos]
  have ⟨hP_ne, hM_ne⟩ :
      (discreteBerryPhaseCircle β (honeycombEigvecPlus a β)
        (brillouinVertex a 0) r (2 * n) : Real.Angle) ≠ Real.pi ∧
      (discreteBerryPhaseCircle β (honeycombEigvecMinus a β)
        (brillouinVertex a 0) r (2 * n) : Real.Angle) ≠ Real.pi := by
    rcases lt_or_gt_of_ne hβ0 with hneg | hpos
    · exact ⟨hne_pi (Or.inr (h3.2 hneg).1), hne_pi (Or.inl (h3.2 hneg).2.2.1)⟩
    · exact ⟨hne_pi (Or.inl (h3.1 hpos).1), hne_pi (Or.inr (h3.1 hpos).2.2.1)⟩
  have hanti := chern_lemma_part2_of_ne_pi a β r (by omega) hP_ne hM_ne
  exact ⟨⟨hper.2.1.1, hper.2.1.2.1, hper.2.1.2.2.1, hper.2.1.2.2.2, hanti.1⟩,
    ⟨hper.2.2.1, hper.2.2.2.1, hper.2.2.2.2.1, hper.2.2.2.2.2, hanti.2⟩⟩

/-! ### `N = 2` Counterexample and Remark 5 (Opposite-Sign Valley Chern Numbers) -/

/-- For `N = 2`, the discrete valley Chern number vanishes identically for every vector field `v`,
so `N = 2` cannot satisfy the nonzero sign conclusion of Lemma `chern_lemma` part (iii). -/
theorem chern_lemma_N2_counterexample (β : ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    discreteValleyChern β v K r 2 = 0 := by
  rw [discreteValleyChern_def, discreteBerryPhaseCircle_def]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hper : circleOffset r 2 3 = circleOffset r 2 1 := by
    simpa using circleOffset_period r (by norm_num) 1
  have hconj : weightedInner2D β (v (K + circleOffset r 2 2)) (v (K + circleOffset r 2 1)) =
      star (weightedInner2D β (v (K + circleOffset r 2 1)) (v (K + circleOffset r 2 2))) := by
    simp only [weightedInner2D_def, star_add, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_conj]; ring
  rw [hIcc, Finset.sum_pair (by decide), hper, hconj, Complex.log_im, Complex.log_im]
  have hzero : ((Complex.arg (weightedInner2D β (v (K + circleOffset r 2 1))
      (v (K + circleOffset r 2 2))) + Complex.arg (star (weightedInner2D β
      (v (K + circleOffset r 2 1)) (v (K + circleOffset r 2 2)))) : ℝ) : Real.Angle) = 0 := by
    rw [Complex.star_def, Real.Angle.coe_add, Complex.arg_conj_coe_angle, add_neg_cancel]
  rw [hzero, Real.Angle.toReal_zero, zero_div, neg_zero]

/-- Remark 5 (`paper.tex:807-809`): for `N = 2n ≥ 4`, `0 < a r ≤ 1/10`, and `β₁, β₂ ∈ (-1, 1)`
with `β₁ * β₂ < 0`, the discrete valley Chern numbers at every corner `K_j` have opposite signs. -/
theorem remark_opposite_valley_chern {a r β₁ β₂ : ℝ} (ha : 0 < a) (hr : 0 < r)
    (har : a * r ≤ 1 / 10) (hβ₁ : |β₁| < 1) (hβ₂ : |β₂| < 1) (hopp : β₁ * β₂ < 0)
    {n : ℕ} (hn : 2 ≤ n) (j : Fin 6) :
    discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a j) r (2 * n) *
      discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a j) r (2 * n) < 0 ∧
    discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a j) r (2 * n) *
      discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a j) r (2 * n) < 0 := by
  have h1ne : β₁ ≠ 0 := by intro h; rw [h, zero_mul] at hopp; exact lt_irrefl 0 hopp
  have h2ne : β₂ ≠ 0 := by intro h; rw [h, mul_zero] at hopp; exact lt_irrefl 0 hopp
  have hc1 := chern_lemma_part3 ha hr har hβ₁ hn
  have hc2 := chern_lemma_part3 ha hr har hβ₂ hn
  obtain ⟨⟨hp1_02, hp1_24, hp1_15, hp1_53, hp1_03⟩, ⟨hm1_02, hm1_24, hm1_15, hm1_53, hm1_03⟩⟩ :=
    chern_lemma_part2 ha hr har hβ₁ h1ne hn
  obtain ⟨⟨hp2_02, hp2_24, hp2_15, hp2_53, hp2_03⟩, ⟨hm2_02, hm2_24, hm2_15, hm2_53, hm2_03⟩⟩ :=
    chern_lemma_part2 ha hr har hβ₂ h2ne hn
  have hK0 : discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a 0) r (2 * n) *
        discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a 0) r (2 * n) < 0 ∧
      discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a 0) r (2 * n) *
        discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a 0) r (2 * n) < 0 := by
    rcases lt_or_gt_of_ne h1ne with h1n | h1p
    · have h2p : 0 < β₂ := by nlinarith
      exact ⟨mul_neg_of_pos_of_neg (hc1.2 h1n).2.1 (hc2.1 h2p).2.1,
        mul_neg_of_neg_of_pos (hc1.2 h1n).2.2.2 (hc2.1 h2p).2.2.2⟩
    · have h2n : β₂ < 0 := by nlinarith
      exact ⟨mul_neg_of_neg_of_pos (hc1.1 h1p).2.1 (hc2.2 h2n).2.1,
        mul_neg_of_pos_of_neg (hc1.1 h1p).2.2.2 (hc2.2 h2n).2.2.2⟩
  have heq : (j = 0 ∨ j = 2 ∨ j = 4) ∨ (j = 1 ∨ j = 3 ∨ j = 5) := by fin_cases j <;> simp
  rcases heq with hj | hj
  · have hP1 : discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a j) r (2 * n) =
        discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hP2 : discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a j) r (2 * n) =
        discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hM1 : discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a j) r (2 * n) =
        discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hM2 : discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a j) r (2 * n) =
        discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    simpa only [hP1, hP2, hM1, hM2] using hK0
  · have hP1 : discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a j) r (2 * n) =
        -discreteValleyChern β₁ (honeycombEigvecPlus a β₁) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hP2 : discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a j) r (2 * n) =
        -discreteValleyChern β₂ (honeycombEigvecPlus a β₂) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hM1 : discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a j) r (2 * n) =
        -discreteValleyChern β₁ (honeycombEigvecMinus a β₁) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    have hM2 : discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a j) r (2 * n) =
        -discreteValleyChern β₂ (honeycombEigvecMinus a β₂) (brillouinVertex a 0) r (2 * n) := by
      rcases hj with rfl | rfl | rfl <;> linarith
    simpa only [hP1, hP2, hM1, hM2, neg_mul_neg] using hK0

end Papers.arxiv_2312_08518
