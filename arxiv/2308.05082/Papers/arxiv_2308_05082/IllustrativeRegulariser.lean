module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Illustrative 1D Root Regulariser and Smooth Counterexample

This module formalizes the illustrative 1D root-regularisation loss from Section 4.2 of
`LossFunctions.tex` (line 102), establishing the sharp derivative lower bounds and smooth-function
counterexamples to the printed threshold `0.855 ⟹ f'(x) > 3.38`.

## Main declarations

* `Papers.arxiv_2308_05082.illustrativeRegLoss`: illustrative 1D loss
  `∑_{x ∈ R} (1/100 + f'(x)^2)^{-1}`.
* `Papers.arxiv_2308_05082.sqrt_inv_sub_lt_abs_of_illustrativeRegLoss_lt`,
  `Papers.arxiv_2308_05082.illustrativeRegLoss_lt_0855_implies`,
  `Papers.arxiv_2308_05082.illustrativeRegLoss_lt_00855_implies`: sharp derivative lower bounds
  for general thresholds, `0.855`, and `0.0855`.
* `Papers.arxiv_2308_05082.illustrativeRegLoss_bound_counterexample_pos`,
  `Papers.arxiv_2308_05082.illustrativeRegLoss_bound_counterexample_neg`,
  `Papers.arxiv_2308_05082.illustrativeRegLoss_smooth_counterexample`: magnitude, sign, and
  smooth root-vanishing counterexamples.

## Source correspondence

* `LossFunctions.tex`, Section 4.2 (line 102).

## Formalization Notes

* `LossFunctions.tex` line 102 states that `ℓ_reg < 0.855` guarantees `f'(x) > 3.38`; the sharp
  bound is `|f'(x)| > 1.07` (whereas `< 0.0855` yields `|f'(x)| > 3.38`).
-/


@[expose] public section

namespace Papers.arxiv_2308_05082

/-! ### 4. Illustrative 1D Regulariser -/

section IllustrativeRegLoss

variable {ι : Type*}

/-- The illustrative 1D root regulariser from `LossFunctions.tex` Section 4.2 (line 102):
$\ell_{\mathrm{reg}}^{\mathrm{illustration}} = \sum_{x \in R} (1/100 + f'(x)^2)^{-1}$. -/
noncomputable def illustrativeRegLoss (R : Finset ι) (f' : ι → ℝ) : ℝ :=
  ∑ x ∈ R, (1 / 100 + (f' x) ^ 2)⁻¹

theorem illustrativeRegLoss_def (R : Finset ι) (f' : ι → ℝ) :
    illustrativeRegLoss R f' = ∑ x ∈ R, (1 / 100 + (f' x) ^ 2)⁻¹ :=
  rfl

/-- The illustrative regulariser is always nonnegative. -/
theorem illustrativeRegLoss_nonneg (R : Finset ι) (f' : ι → ℝ) :
    0 ≤ illustrativeRegLoss R f' :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Exact sharp squared-derivative lower bound: if $x \in R$, $\varepsilon > 0$, and
$\ell_{\mathrm{reg}}^{\mathrm{illustration}} < \varepsilon$, then
$\varepsilon^{-1} - 1 / 100 < f'(x)^2$. -/
theorem inv_sub_lt_sq_of_illustrativeRegLoss_lt {R : Finset ι} {f' : ι → ℝ} {x : ι}
    {ε : ℝ} (hx : x ∈ R) (hε : 0 < ε) (hloss : illustrativeRegLoss R f' < ε) :
    ε⁻¹ - 1 / 100 < (f' x) ^ 2 := by
  have hterm_le : (1 / 100 + (f' x) ^ 2)⁻¹ ≤ illustrativeRegLoss R f' := by
    rw [illustrativeRegLoss_def]
    exact Finset.single_le_sum (f := fun y ↦ (1 / 100 + (f' y) ^ 2)⁻¹)
      (fun _ _ ↦ by positivity) hx
  have hterm_lt : (1 / 100 + (f' x) ^ 2)⁻¹ < ε := hterm_le.trans_lt hloss
  have hdenom : 0 < 1 / 100 + (f' x) ^ 2 := by positivity
  have h1 : ε⁻¹ < 1 / 100 + (f' x) ^ 2 := (inv_lt_comm₀ hdenom hε).mp hterm_lt
  linarith

/-- Exact sharp absolute-derivative lower bound: if $x \in R$, $\varepsilon > 0$, and
$\ell_{\mathrm{reg}}^{\mathrm{illustration}} < \varepsilon$, then
$\sqrt{\varepsilon^{-1} - 1 / 100} < |f'(x)|$ whenever $\varepsilon < 100$ (so the radicand is
positive). -/
theorem sqrt_inv_sub_lt_abs_of_illustrativeRegLoss_lt {R : Finset ι} {f' : ι → ℝ} {x : ι}
    {ε : ℝ} (hx : x ∈ R) (hε : 0 < ε) (hε100 : ε < 100) (hloss : illustrativeRegLoss R f' < ε) :
    Real.sqrt (ε⁻¹ - 1 / 100) < |f' x| := by
  have hsq : ε⁻¹ - 1 / 100 < (f' x) ^ 2 :=
    inv_sub_lt_sq_of_illustrativeRegLoss_lt hx hε hloss
  have hrad : 0 < ε⁻¹ - 1 / 100 := by
    have hinv : (1 / 100 : ℝ) < ε⁻¹ := by
      rw [one_div]
      exact inv_strictAnti₀ hε hε100
    linarith
  calc
    Real.sqrt (ε⁻¹ - 1 / 100) < Real.sqrt ((f' x) ^ 2) := Real.sqrt_lt_sqrt hrad.le hsq
    _ = |f' x| := Real.sqrt_sq_eq_abs (f' x)

/-- Quantitative specialization: $\ell_{\mathrm{reg}}^{\mathrm{illustration}} < 0.855$ implies
$1.07 < |f'(x)|$ for every $x \in R$. -/
theorem illustrativeRegLoss_lt_0855_implies {R : Finset ι} {f' : ι → ℝ} {x : ι}
    (hx : x ∈ R) (hloss : illustrativeRegLoss R f' < 855 / 1000) :
    107 / 100 < |f' x| := by
  have hsq : (855 / 1000 : ℝ)⁻¹ - 1 / 100 < (f' x) ^ 2 :=
    inv_sub_lt_sq_of_illustrativeRegLoss_lt hx (by norm_num) hloss
  have hcmp : (107 / 100 : ℝ) ^ 2 < (f' x) ^ 2 := by
    have : (107 / 100 : ℝ) ^ 2 < (855 / 1000 : ℝ)⁻¹ - 1 / 100 := by norm_num
    exact this.trans hsq
  calc
    (107 / 100 : ℝ) = Real.sqrt ((107 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt ((f' x) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hcmp
    _ = |f' x| := Real.sqrt_sq_eq_abs (f' x)

/-- Quantitative specialization (repaired threshold): $\ell_{\mathrm{reg}}^{\mathrm{illustration}}
< 0.0855$ implies $3.38 < |f'(x)|$ for every $x \in R$. -/
theorem illustrativeRegLoss_lt_00855_implies {R : Finset ι} {f' : ι → ℝ} {x : ι}
    (hx : x ∈ R) (hloss : illustrativeRegLoss R f' < 855 / 10000) :
    338 / 100 < |f' x| := by
  have hsq : (855 / 10000 : ℝ)⁻¹ - 1 / 100 < (f' x) ^ 2 :=
    inv_sub_lt_sq_of_illustrativeRegLoss_lt hx (by norm_num) hloss
  have hcmp : (338 / 100 : ℝ) ^ 2 < (f' x) ^ 2 := by
    have : (338 / 100 : ℝ) ^ 2 < (855 / 10000 : ℝ)⁻¹ - 1 / 100 := by norm_num
    exact this.trans hsq
  calc
    (338 / 100 : ℝ) = Real.sqrt ((338 / 100 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ < Real.sqrt ((f' x) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hcmp
    _ = |f' x| := Real.sqrt_sq_eq_abs (f' x)

private theorem card_illustrative_set :
    ({-8, -5, (12 / 10 : ℝ), 3} : Finset ℝ).card = 4 := by
  classical
  rw [Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_insert_of_notMem (by norm_num),
    Finset.card_singleton]

/-- Counterexample (source erratum, `LossFunctions.tex` line 102, magnitude): on the 4-point set
$R = \{-8, -5, 1.2, 3\}$ with constant derivative $f'(x) = 2.2$, we have
$\ell_{\mathrm{reg}}^{\mathrm{illustration}} = 4 / (0.01 + 4.84) = 400 / 485 < 0.855$, yet
$f'(x) = 2.2 \not> 3.38$. -/
theorem illustrativeRegLoss_bound_counterexample_pos :
    let R : Finset ℝ := {-8, -5, 12 / 10, 3}
    let f' : ℝ → ℝ := fun _ ↦ 22 / 10
    R.card = 4 ∧ illustrativeRegLoss R f' < 855 / 1000 ∧
      ∀ x ∈ R, ¬ (338 / 100 < f' x) := by
  refine ⟨card_illustrative_set, ?_, ?_⟩
  · rw [illustrativeRegLoss_def, Finset.sum_const, card_illustrative_set, nsmul_eq_mul]
    norm_num
  · intro x _
    norm_num

/-- Counterexample (source erratum, `LossFunctions.tex` line 102, sign): on the 4-point set
$R = \{-8, -5, 1.2, 3\}$ with constant negative derivative $f'(x) = -4$, we have
$\ell_{\mathrm{reg}}^{\mathrm{illustration}} = 4 / 16.01 < 0.855$, yet $f'(x) = -4 \not> 3.38$
(only $|f'(x)|$ is lower-bounded by the regulariser). -/
theorem illustrativeRegLoss_bound_counterexample_neg :
    let R : Finset ℝ := {-8, -5, 12 / 10, 3}
    let f' : ℝ → ℝ := fun _ ↦ -4
    R.card = 4 ∧ illustrativeRegLoss R f' < 855 / 1000 ∧
      ∀ x ∈ R, ¬ (338 / 100 < f' x) := by
  refine ⟨card_illustrative_set, ?_, ?_⟩
  · rw [illustrativeRegLoss_def, Finset.sum_const, card_illustrative_set, nsmul_eq_mul]
    norm_num
  · intro x _
    norm_num

private lemma smoothRootWitness (c : ℝ) :
    let R : Finset ℝ := {-8, -5, 12 / 10, 3}
    ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x ∈ R, f x = 0) ∧ (∀ x ∈ R, deriv f x = c) := by
  let r : Fin 4 → ℝ := ![-8, -5, 12 / 10, 3]
  have hr_ne : ∀ {i j : Fin 4}, i ≠ j → r i - r j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [r] <;> norm_num
  let fac : Fin 4 → Fin 4 → ℝ → ℝ := fun i j x ↦ ((x - r j) / (r i - r j)) ^ 2
  let q : Fin 4 → ℝ → ℝ := fun i x ↦ ∏ j ∈ Finset.univ.erase i, fac i j x
  let g : Fin 4 → ℝ → ℝ := fun i x ↦ (x - r i) * q i x
  let f : ℝ → ℝ := fun x ↦ c * ∑ i : Fin 4, g i x
  have hfac_cd : ∀ i j : Fin 4, ContDiff ℝ ⊤ (fac i j) := fun i j ↦
    (((contDiff_id.sub contDiff_const).div_const _).pow 2)
  have hprod_cd : ∀ (s : Finset (Fin 4)) (F : Fin 4 → ℝ → ℝ),
      (∀ j ∈ s, ContDiff ℝ ⊤ (F j)) → ContDiff ℝ ⊤ (fun x ↦ ∏ j ∈ s, F j x) := by
    intro s F hF
    classical
    induction s using Finset.induction with
    | empty => simpa using contDiff_const
    | @insert a s ha ih =>
      have h1 := hF a (Finset.mem_insert_self a s)
      have h2 := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
      simpa [Finset.prod_insert ha] using h1.mul h2
  have hq_cd : ∀ i : Fin 4, ContDiff ℝ ⊤ (q i) := fun i ↦
    hprod_cd (Finset.univ.erase i) (fac i) fun j _ ↦ hfac_cd i j
  have hf_cd : ContDiff ℝ ⊤ f :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ (contDiff_id.sub contDiff_const).mul (hq_cd i))
  have hq_zero_deriv : ∀ {i k : Fin 4}, i ≠ k → q i (r k) = 0 ∧ HasDerivAt (q i) 0 (r k) := by
    intro i k hik
    have hk_mem : k ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hik.symm, Finset.mem_univ k⟩
    have hsplit : q i = fun x ↦ fac i k x * ∏ j ∈ (Finset.univ.erase i).erase k, fac i j x := by
      ext x
      exact (Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ fac i j x) hk_mem).symm
    have hfk0 : fac i k (r k) = 0 := by simp [fac]
    have hfk_deriv : HasDerivAt (fac i k) 0 (r k) := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (x - r k) / (r i - r k)) (1 / (r i - r k)) (r k) :=
        ((hasDerivAt_id (r k)).sub_const (r k)).div_const (r i - r k)
      have hpow := hlin.fun_pow 2
      simpa [fac] using hpow
    have hrest_cd : ContDiff ℝ ⊤ (fun x ↦ ∏ j ∈ (Finset.univ.erase i).erase k, fac i j x) :=
      hprod_cd ((Finset.univ.erase i).erase k) (fac i) fun j _ ↦ hfac_cd i j
    have hrest_diff : DifferentiableAt ℝ
        (fun x ↦ ∏ j ∈ (Finset.univ.erase i).erase k, fac i j x) (r k) :=
      hrest_cd.differentiable (by simp) (r k)
    rw [hsplit]
    refine ⟨by simp [hfk0], ?_⟩
    have hmul := hfk_deriv.fun_mul hrest_diff.hasDerivAt
    simpa [hfk0] using hmul
  have hq_self : ∀ k : Fin 4, q k (r k) = 1 := fun k ↦ by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hjk : k ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hne : r k - r j ≠ 0 := hr_ne hjk
    simp [fac, div_self hne]
  have hf_val : ∀ k : Fin 4, f (r k) = 0 := fun k ↦ by
    have hsum : ∑ i : Fin 4, g i (r k) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hik : i = k
      · subst hik; simp [g]
      · simp [g, (hq_zero_deriv hik).1]
    simp [f, hsum]
  have hf_deriv : ∀ k : Fin 4, deriv f (r k) = c := fun k ↦ by
    have hg_deriv : ∀ i : Fin 4, HasDerivAt (g i) (if i = k then 1 else 0) (r k) := by
      intro i
      by_cases hik : i = k
      · subst hik
        have hlin : HasDerivAt (fun x : ℝ ↦ x - r i) 1 (r i) :=
          (hasDerivAt_id (r i)).sub_const (r i)
        have hqd := ((hq_cd i).differentiable (by simp) (r i)).hasDerivAt
        have hmul := hlin.fun_mul hqd
        simpa [g, hq_self i] using hmul
      · obtain ⟨hq0, hqd⟩ := hq_zero_deriv hik
        have hlin : HasDerivAt (fun x : ℝ ↦ x - r i) 1 (r k) :=
          (hasDerivAt_id (r k)).sub_const (r i)
        have hmul := hlin.fun_mul hqd
        simpa [g, hik, hq0] using hmul
    have hsum_d : HasDerivAt (fun x ↦ ∑ i : Fin 4, g i x)
        (∑ i : Fin 4, if i = k then (1 : ℝ) else 0) (r k) :=
      HasDerivAt.fun_sum fun i _ ↦ hg_deriv i
    have hsum1 : (∑ i : Fin 4, if i = k then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum1] at hsum_d
    simpa [f] using (hsum_d.const_mul c).deriv
  refine ⟨f, hf_cd, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hf_val 0
    · exact hf_val 1
    · exact hf_val 2
    · exact hf_val 3
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hf_deriv 0
    · exact hf_deriv 1
    · exact hf_deriv 2
    · exact hf_deriv 3

/-- Smooth-function counterexample (source erratum, `LossFunctions.tex` line 102): there exists a
smooth ($C^\infty$) function $f : \mathbb{R} \to \mathbb{R}$ vanishing at every observation point
$x \in R = \{-8, -5, 1.2, 3\}$ with $\ell_{\mathrm{reg}}^{\mathrm{illustration}}(f') < 0.855$, yet
$\neg (3.38 < f'(x))$ for every $x \in R$. -/
theorem illustrativeRegLoss_smooth_counterexample :
    let R : Finset ℝ := {-8, -5, 12 / 10, 3}
    ∃ f : ℝ → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x ∈ R, f x = 0) ∧
      illustrativeRegLoss R (deriv f) < 855 / 1000 ∧ ∀ x ∈ R, ¬ (338 / 100 < deriv f x) := by
  obtain ⟨f, hf_cd, hf0, hfd⟩ := smoothRootWitness (22 / 10)
  refine ⟨f, hf_cd, hf0, ?_, ?_⟩
  · have heq : illustrativeRegLoss ({-8, -5, 12 / 10, 3} : Finset ℝ) (deriv f) =
        illustrativeRegLoss ({-8, -5, 12 / 10, 3} : Finset ℝ) (fun _ ↦ 22 / 10) := by
      simp only [illustrativeRegLoss_def]
      exact Finset.sum_congr rfl fun x hx ↦ by rw [hfd x hx]
    rw [heq]
    exact illustrativeRegLoss_bound_counterexample_pos.2.1
  · intro x hx
    rw [hfd x hx]
    norm_num

end IllustrativeRegLoss

end Papers.arxiv_2308_05082
