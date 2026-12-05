module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Colombo, I. Sabadini, D. C. Struppa, A.
   Yger, "Analyticity and supershift with irregular sampling", arXiv:2312.05089,
   https://arxiv.org/abs/2312.05089. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05089.SmoothMollifiedSupershift

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# Kantorovich Homeomorphism, Extrapolation, and Warped Superoscillation

Formalizes Section 2, Proposition 2.9 and Remark 2.10 of F. Colombo, I. Sabadini, D. C. Struppa,
and A. Yger, *Analyticity and
supershift with irregular sampling* (`arXiv:2312.05089`):

1. **Kantorovich homeomorphism and real-analyticity (`\label{sect4-eq15}`–`\label{sect4-eq16}`)**:
   `kantorovichMap`, `kantorovichInv`, `kantorovichFreq`, `kantorovichHomeomorph`,
   `analyticOnNhd_kantorovichMap`, and `analyticOnNhd_kantorovichInv` establish the real-analytic
   diffeomorphism $\Theta_{\rho_0} : \mathbb{R} \xrightarrow{\sim} (-1 - \rho_0, 1 + \rho_0)$
   mapping $[-1, 1]$ onto $[-1, 1]$.
2. **Kantorovich irregular extrapolation**:
   `kantorovich_extrapolation`, `kantorovich_extrapolation_smooth`,
   `kantorovich_extrapolation_witness`, and `kantorovichFreqArray_isIrregularSampling` prove that
   pulling back the $C^\infty$ non-real-analytic regular supershift of Theorem 2.8 yields a
   globally $C^\infty$, non-real-analytic function on $\mathbb{R}$ uniformly approximated on compact
   subsets of $\mathbb{R}$ by real-analytic Bernstein–Kantorovich polynomials sampled at the
   irregular sampling array $H_{\rho_0}^{\boldsymbol{\epsilon}}$ in $[-1, 1]$.
3. **Warped superoscillation**:
   `kantorovichCoeff`, `kantorovich_exp_tendstoUniformlyOn`, and `kantorovich_exp_superoscillating`
   prove that the warped generalized trigonometric sequence is a superoscillating
   $(\mathbb{R}, H^{\boldsymbol{\epsilon}})$-sequence with
   $g_{\rho_0}(\lambda) = \Theta_{\rho_0}(\lambda)$ and $C_{\rho_0}(\lambda) = 1$.

## Main declarations

* `kantorovichMap`, `kantorovichInv`, `kantorovichFreq`, `kantorovichHomeomorph`: Kantorovich
  warping maps.
* `analyticOnNhd_kantorovichMap`, `analyticOnNhd_kantorovichInv`: real-analyticity of
  $\Theta_{\rho_0}$ and $\Theta_{\rho_0}^{-1}$.
* `kantorovich_extrapolation`, `kantorovich_extrapolation_smooth`,
  `kantorovich_extrapolation_witness`: Proposition 2.9.
* `kantorovichFreqArray`, `kantorovichFreqArray_isIrregularSampling`: irregular sampling array
  $H_{\rho_0}^{\boldsymbol{\epsilon}}$.
* `kantorovichCoeff`, `kantorovich_exp_tendstoUniformlyOn`, `kantorovich_exp_superoscillating`:
  Remark 2.10.

## Source correspondence

In `main.tex` (`arXiv:2312.05089`):

* Section 2, Proposition 2.9 (`\label{sect4-prop2}`, `\label{sect4-eq15}`–`\label{sect4-eq17}`) —
  `kantorovichMap`, `kantorovichInv`, `kantorovichFreq`,
  `kantorovichFreq_printed_formula_counterexample`, `kantorovichFreqArray_isIrregularSampling`,
  `kantorovich_extrapolation`, `kantorovich_extrapolation_witness`.
* Section 2, Remark 2.10 — `kantorovichCoeff`,
  `kantorovich_exp_tendstoUniformlyOn`, `kantorovich_exp_superoscillating`.

## Formalization Notes

* In `main.tex:655-657`, after defining
  $h_{\rho_0,N,\nu}^{\boldsymbol{\epsilon}} =
  \Theta_{\rho_0}^{-1}(h_{N,\nu}^{\boldsymbol{\epsilon}})$, Proposition 2.9 prints the forward
  formula $\Theta_{\rho_0}(h_{N,\nu}^{\boldsymbol{\epsilon}})$ instead of
  $\Theta_{\rho_0}^{-1}(h_{N,\nu}^{\boldsymbol{\epsilon}})$; `kantorovichFreq` uses
  `kantorovichInv` ($\Theta_{\rho_0}^{-1}$) and `kantorovichFreq_printed_formula_counterexample`
  refutes the printed $\Theta_{\rho_0}$ expression at $\rho_0 = 1$,
  $\boldsymbol{\epsilon} = \boldsymbol{0}$, $N = 4$, $\nu = 1$.
* In `main.tex:669`, Proposition 2.9 prints $\mathcal{C}(\mathbb{R}, \mathbb{R})$ for the ambient
  convergence space of the $\mathbb{C}$-valued extrapolants; `kantorovich_extrapolation` uses
  uniform convergence on compact subsets for maps $\mathbb{R} \to \mathbb{C}$.
-/

public section

open Filter Metric Set Topology
open scoped BigOperators Nat

namespace Papers.arxiv_2312_05089

/-! ### 1. Kantorovich Homeomorphism and Real-Analyticity -/

/-- The Kantorovich homeomorphism
$\Theta_{\rho_0}(a) = \frac{2(1+\rho_0)}{\pi} \arctan\!\left(a \tan \frac{\pi}{2(1+\rho_0)}\right)$
mapping $\mathbb{R}$ onto $(-1 - \rho_0, 1 + \rho_0)$. -/
@[expose] noncomputable def kantorovichMap (ρ₀ a : ℝ) : ℝ :=
  (2 * (1 + ρ₀) / Real.pi) * Real.arctan (a * Real.tan (Real.pi / (2 * (1 + ρ₀))))

/-- Definitional unfolding of `kantorovichMap`. -/
theorem kantorovichMap_def (ρ₀ a : ℝ) :
    kantorovichMap ρ₀ a =
      (2 * (1 + ρ₀) / Real.pi) * Real.arctan (a * Real.tan (Real.pi / (2 * (1 + ρ₀)))) := rfl

/-- Explicit inverse
$\Theta_{\rho_0}^{-1}(\alpha) = \frac{\tan(\pi \alpha / (2(1+\rho_0)))}{\tan(\pi / (2(1+\rho_0)))}$
on $(-1 - \rho_0, 1 + \rho_0)$. -/
@[expose] noncomputable def kantorovichInv (ρ₀ α : ℝ) : ℝ :=
  Real.tan (Real.pi * α / (2 * (1 + ρ₀))) / Real.tan (Real.pi / (2 * (1 + ρ₀)))

/-- Definitional unfolding of `kantorovichInv`. -/
theorem kantorovichInv_def (ρ₀ α : ℝ) :
    kantorovichInv ρ₀ α =
      Real.tan (Real.pi * α / (2 * (1 + ρ₀))) / Real.tan (Real.pi / (2 * (1 + ρ₀))) := rfl

/-- Kantorovich-warped sampling frequencies
$h_{\rho_0, n+1, \nu}^{\boldsymbol{\epsilon}} =
\Theta_{\rho_0}^{-1}(h_{n+1, \nu}^{\boldsymbol{\epsilon}})$. -/
@[expose] noncomputable def kantorovichFreq (ρ₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ)
    (ν : Fin (n + 2)) : ℝ :=
  kantorovichInv ρ₀ (regularFreq ε n ν)

/-- Definitional unfolding of `kantorovichFreq`. -/
theorem kantorovichFreq_def (ρ₀ : ℝ) (ε : ℕ → ℝ) (n : ℕ) (ν : Fin (n + 2)) :
    kantorovichFreq ρ₀ ε n ν = kantorovichInv ρ₀ (regularFreq ε n ν) := rfl

/-- Counterexample refuting the printed explicit expression for
$h_{\rho_0, N, \nu}^{\boldsymbol{\epsilon}}$ in `main.tex:655-657`, which
repeats $\Theta_{\rho_0}(h_{N,\nu}^{\boldsymbol{\epsilon}})$ instead of
$\Theta_{\rho_0}^{-1}(h_{N,\nu}^{\boldsymbol{\epsilon}})$: at $\rho_0 = 1$,
$\boldsymbol{\epsilon} = \boldsymbol{0}$ (satisfying `IsNullOffsetSeq`), $N = 4$ (`n = 3`), and
$\nu = 1$, we have $h_{4,1}^{\boldsymbol{0}} = 1/2$, while
`kantorovichFreq 1 ε 3 ⟨1, _⟩ = Real.tan (π / 8) < 1 / 2 < kantorovichMap 1 (1 / 2)`. -/
theorem kantorovichFreq_printed_formula_counterexample :
    let ρ₀ : ℝ := 1
    let ε : ℕ → ℝ := fun _ ↦ 0
    let ν : Fin (3 + 2) := ⟨1, by omega⟩
    0 < ρ₀ ∧ IsNullOffsetSeq ε ∧
      kantorovichFreq ρ₀ ε 3 ν ≠
        (2 * (1 + ρ₀) / Real.pi) *
          Real.arctan (regularFreq ε 3 ν * Real.tan (Real.pi / (2 * (1 + ρ₀)))) := by
  intro ρ₀ ε ν
  refine ⟨zero_lt_one, ⟨fun _ ↦ ⟨le_rfl, zero_lt_one⟩, tendsto_const_nhds⟩, ?_⟩
  have hreg : regularFreq ε 3 ν = 1 / 2 := by
    rw [regularFreq_def]
    have hν1 : (ν : ℝ) = 1 := Nat.cast_one
    dsimp [ε]
    rw [hν1]
    norm_num
  have hpi8_pos : 0 < Real.pi / 8 := by positivity
  have hpi8_lt2 : Real.pi / 8 < Real.pi / 2 := by linarith [Real.pi_pos]
  set t : ℝ := Real.tan (Real.pi / 8)
  have ht_pos : 0 < t := Real.tan_pos_of_pos_of_lt_pi_div_two hpi8_pos hpi8_lt2
  have ht_double : 1 = 2 * t / (1 - t ^ 2) := by
    calc
      (1 : ℝ) = Real.tan (Real.pi / 4) := Real.tan_pi_div_four.symm
      _ = Real.tan (2 * (Real.pi / 8)) := by ring_nf
      _ = 2 * t / (1 - t ^ 2) := Real.tan_two_mul
  have h1mt2_ne : 1 - t ^ 2 ≠ 0 := by
    intro h0
    rw [h0, div_zero] at ht_double
    norm_num at ht_double
  have ht_sq : t ^ 2 + 2 * t = 1 := by
    have hmul := congrArg (fun u ↦ u * (1 - t ^ 2)) ht_double
    rw [div_mul_cancel₀ _ h1mt2_ne] at hmul
    linarith
  have ht_lt : t < 1 / 2 := by nlinarith
  have hfreq_lt : kantorovichFreq ρ₀ ε 3 ν < 1 / 2 := by
    rw [kantorovichFreq_def, kantorovichInv_def, hreg]
    dsimp [ρ₀]
    rw [show Real.pi * (1 / 2) / (2 * (1 + 1)) = Real.pi / 8 by ring,
      show Real.pi / (2 * (1 + 1)) = Real.pi / 4 by ring, Real.tan_pi_div_four, div_one]
    exact ht_lt
  have hmap_gt : 1 / 2 < (2 * (1 + ρ₀) / Real.pi) *
      Real.arctan (regularFreq ε 3 ν * Real.tan (Real.pi / (2 * (1 + ρ₀)))) := by
    rw [hreg]
    dsimp [ρ₀]
    rw [show Real.pi / (2 * (1 + 1)) = Real.pi / 4 by ring, Real.tan_pi_div_four, mul_one]
    have harctan_t : Real.pi / 8 = Real.arctan t :=
      (Real.arctan_tan (by linarith [Real.pi_pos]) hpi8_lt2).symm
    have harctan_lt : Real.pi / 8 < Real.arctan (1 / 2) :=
      harctan_t ▸ Real.arctan_strictMono ht_lt
    have hmul := mul_lt_mul_of_pos_left harctan_lt (show (0 : ℝ) < 4 / Real.pi by positivity)
    have hleft : (4 / Real.pi) * (Real.pi / 8) = 1 / 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hleft] at hmul
    linarith
  exact (hfreq_lt.trans hmap_gt).ne

private lemma kantorovich_angle_bounds {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    0 < Real.pi / (2 * (1 + ρ₀)) ∧ Real.pi / (2 * (1 + ρ₀)) < Real.pi / 2 :=
  ⟨div_pos Real.pi_pos (by linarith),
    div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)⟩

private lemma kantorovich_tan_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    0 < Real.tan (Real.pi / (2 * (1 + ρ₀))) :=
  let ⟨hpos, hlt⟩ := kantorovich_angle_bounds hρ₀
  Real.tan_pos_of_pos_of_lt_pi_div_two hpos hlt

/-- `kantorovichMap ρ₀ 0 = 0`. -/
@[simp] theorem kantorovichMap_zero (ρ₀ : ℝ) : kantorovichMap ρ₀ 0 = 0 := by simp [kantorovichMap]

/-- `kantorovichInv ρ₀ 0 = 0`. -/
@[simp] theorem kantorovichInv_zero (ρ₀ : ℝ) : kantorovichInv ρ₀ 0 = 0 := by simp [kantorovichInv]

/-- `kantorovichMap ρ₀` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_kantorovichMap (ρ₀ : ℝ) : Continuous (kantorovichMap ρ₀) := by
  unfold kantorovichMap; fun_prop

/-- `kantorovichMap ρ₀ 1 = 1` for $\rho_0 > 0$. -/
theorem kantorovichMap_one {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : kantorovichMap ρ₀ 1 = 1 := by
  obtain ⟨hpos, hlt⟩ := kantorovich_angle_bounds hρ₀
  rw [kantorovichMap_def, one_mul, Real.arctan_tan (by linarith) hlt]
  field_simp [Real.pi_ne_zero, show 2 * (1 + ρ₀) ≠ 0 by linarith]

/-- `kantorovichMap ρ₀ (-1) = -1` for $\rho_0 > 0$. -/
theorem kantorovichMap_neg_one {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) : kantorovichMap ρ₀ (-1) = -1 := by
  rw [kantorovichMap_def, neg_one_mul, Real.arctan_neg, mul_neg]
  have h1 := kantorovichMap_one hρ₀; rw [kantorovichMap_def, one_mul] at h1; linarith

/-- `kantorovichMap ρ₀` is strictly increasing for $\rho_0 > 0$. -/
theorem kantorovichMap_strictMono {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    StrictMono (kantorovichMap ρ₀) := fun _ _ hab ↦
  mul_lt_mul_of_pos_left
    (Real.arctan_strictMono (mul_lt_mul_of_pos_right hab (kantorovich_tan_pos hρ₀)))
    (div_pos (by linarith) Real.pi_pos)

/-- Every value of `kantorovichMap ρ₀` lies in $(-1 - \rho_0, 1 + \rho_0)$. -/
theorem kantorovichMap_mem_Ioo {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (a : ℝ) :
    kantorovichMap ρ₀ a ∈ Ioo (-1 - ρ₀) (1 + ρ₀) := by
  dsimp [kantorovichMap]
  have hscale : 0 < 2 * (1 + ρ₀) / Real.pi := div_pos (by linarith) Real.pi_pos
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlo : -1 - ρ₀ = (2 * (1 + ρ₀) / Real.pi) * -(Real.pi / 2) := by field_simp [hpi]; ring
  have hhi : (2 * (1 + ρ₀) / Real.pi) * (Real.pi / 2) = 1 + ρ₀ := by field_simp [hpi]
  exact ⟨lt_of_eq_of_lt hlo (mul_lt_mul_of_pos_left
      (Real.neg_pi_div_two_lt_arctan (a * Real.tan (Real.pi / (2 * (1 + ρ₀))))) hscale),
    lt_of_lt_of_eq (mul_lt_mul_of_pos_left
      (Real.arctan_lt_pi_div_two (a * Real.tan (Real.pi / (2 * (1 + ρ₀))))) hscale) hhi⟩

/-- Left inverse identity `kantorovichInv ρ₀ (kantorovichMap ρ₀ a) = a`. -/
theorem kantorovichInv_kantorovichMap {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (a : ℝ) :
    kantorovichInv ρ₀ (kantorovichMap ρ₀ a) = a := by
  dsimp [kantorovichInv, kantorovichMap]
  rw [show Real.pi * ((2 * (1 + ρ₀) / Real.pi) *
      Real.arctan (a * Real.tan (Real.pi / (2 * (1 + ρ₀))))) / (2 * (1 + ρ₀)) =
      Real.arctan (a * Real.tan (Real.pi / (2 * (1 + ρ₀)))) by
    field_simp [Real.pi_ne_zero, show 2 * (1 + ρ₀) ≠ 0 by linarith],
    Real.tan_arctan, mul_div_cancel_right₀ a (kantorovich_tan_pos hρ₀).ne']

/-- Right inverse `kantorovichMap ρ₀ (kantorovichInv ρ₀ α) = α` on $(-1 - \rho_0, 1 + \rho_0)$. -/
theorem kantorovichMap_kantorovichInv {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {α : ℝ} (hα : α ∈ Ioo (-1 - ρ₀) (1 + ρ₀)) :
    kantorovichMap ρ₀ (kantorovichInv ρ₀ α) = α := by
  dsimp [kantorovichMap, kantorovichInv]
  rw [div_mul_cancel₀ _ (kantorovich_tan_pos hρ₀).ne', Real.arctan_tan
    (by rw [lt_div_iff₀ (by linarith)]; nlinarith [hα.1, Real.pi_pos])
    (by rw [div_lt_iff₀ (by linarith)]; nlinarith [hα.2, Real.pi_pos])]
  field_simp [Real.pi_ne_zero, show 2 * (1 + ρ₀) ≠ 0 by linarith]

/-- The Kantorovich homeomorphism
$\Theta_{\rho_0} : \mathbb{R} \simeq_t (-1 - \rho_0, 1 + \rho_0)$. -/
@[expose] noncomputable def kantorovichHomeomorph {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ℝ ≃ₜ Ioo (-1 - ρ₀) (1 + ρ₀) where
  toFun a := ⟨kantorovichMap ρ₀ a, kantorovichMap_mem_Ioo hρ₀ a⟩
  invFun y := kantorovichInv ρ₀ y.1
  left_inv a := kantorovichInv_kantorovichMap hρ₀ a
  right_inv y := Subtype.ext (kantorovichMap_kantorovichInv hρ₀ y.2)
  continuous_toFun := (continuous_kantorovichMap ρ₀).subtype_mk _
  continuous_invFun := Continuous.div_const (Real.continuousOn_tan_Ioo.comp_continuous
    (by fun_prop : Continuous fun y : Ioo (-1 - ρ₀) (1 + ρ₀) ↦ Real.pi * y.1 / (2 * (1 + ρ₀)))
    fun y ↦ ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith [y.2.1, Real.pi_pos],
      by rw [div_lt_iff₀ (by linarith)]; nlinarith [y.2.2, Real.pi_pos]⟩) _

/-- Application unfolding for `kantorovichHomeomorph`. -/
@[simp] theorem kantorovichHomeomorph_apply {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (a : ℝ) :
    (kantorovichHomeomorph hρ₀ a : ℝ) = kantorovichMap ρ₀ a := rfl

/-- Inverse application unfolding for `kantorovichHomeomorph`. -/
@[simp] theorem kantorovichHomeomorph_symm_apply {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (y : Ioo (-1 - ρ₀) (1 + ρ₀)) :
    (kantorovichHomeomorph hρ₀).symm y = kantorovichInv ρ₀ y.1 := rfl

/-- `kantorovichMap ρ₀` maps $[-1, 1]$ onto $[-1, 1]$. -/
theorem image_kantorovichMap_Icc {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    kantorovichMap ρ₀ '' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
  ext α; simp only [mem_image, mem_Icc]; constructor
  · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
    have hmono := (kantorovichMap_strictMono hρ₀).monotone
    exact ⟨(kantorovichMap_neg_one hρ₀).symm.trans_le (hmono ha1),
      (hmono ha2).trans_eq (kantorovichMap_one hρ₀)⟩
  · rintro ⟨hα1, hα2⟩
    have hα_mem : α ∈ Ioo (-1 - ρ₀) (1 + ρ₀) := ⟨by linarith, by linarith⟩
    refine ⟨kantorovichInv ρ₀ α, ⟨?_, ?_⟩, kantorovichMap_kantorovichInv hρ₀ hα_mem⟩
    · rw [← (kantorovichMap_strictMono hρ₀).le_iff_le, kantorovichMap_neg_one hρ₀,
        kantorovichMap_kantorovichInv hρ₀ hα_mem]; exact hα1
    · rw [← (kantorovichMap_strictMono hρ₀).le_iff_le, kantorovichMap_one hρ₀,
        kantorovichMap_kantorovichInv hρ₀ hα_mem]; exact hα2

/-- Every Kantorovich-warped frequency lies in $[-1, 1]$ when $\epsilon_n \in [0, 1)$. -/
theorem kantorovichFreq_mem_Icc {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (n : ℕ) (ν : Fin (n + 2)) :
    kantorovichFreq ρ₀ ε n ν ∈ Icc (-1 : ℝ) 1 := by
  have hr := regularFreq_mem_Icc hε n ν
  have hmem : regularFreq ε n ν ∈ Ioo (-1 - ρ₀) (1 + ρ₀) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [kantorovichFreq_def]
  exact ⟨by rw [← (kantorovichMap_strictMono hρ₀).le_iff_le, kantorovichMap_neg_one hρ₀,
      kantorovichMap_kantorovichInv hρ₀ hmem]; exact hr.1,
    by rw [← (kantorovichMap_strictMono hρ₀).le_iff_le, kantorovichMap_one hρ₀,
      kantorovichMap_kantorovichInv hρ₀ hmem]; exact hr.2⟩

/-- Kantorovich-warped frequencies are non-increasing in $\nu$ when $\epsilon_n \in [0, 1)$. -/
theorem kantorovichFreq_antitone {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (n : ℕ) : Antitone (kantorovichFreq ρ₀ ε n) := by
  intro ν₁ ν₂ hle
  have hr1 := regularFreq_mem_Icc hε n ν₁; have hr2 := regularFreq_mem_Icc hε n ν₂
  rw [kantorovichFreq_def, kantorovichFreq_def, ← (kantorovichMap_strictMono hρ₀).le_iff_le,
    kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr2.1], by linarith [hr2.2]⟩,
    kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr1.1], by linarith [hr1.2]⟩]
  exact regularFreq_antitone hε n hle

private lemma analyticOnNhd_arctan : AnalyticOnNhd ℝ Real.arctan univ := by
  let U : Set ℂ := {z : ℂ | 1 - Complex.I * z ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (by fun_prop)
  have hU_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (1 + Complex.I * z) / (1 - Complex.I * z)) U :=
    fun z hz ↦ ((differentiableAt_const (1 : ℂ)).add ((differentiableAt_const Complex.I).mul
      differentiableAt_id)).div ((differentiableAt_const (1 : ℂ)).sub
        ((differentiableAt_const Complex.I).mul differentiableAt_id)) hz |>.differentiableWithinAt
  have hU_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ (1 + Complex.I * z) / (1 - Complex.I * z)) U :=
    hU_diff.analyticOnNhd hU_open
  intro y _
  have hy_mem : (y : ℂ) ∈ U := by
    change 1 - Complex.I * (y : ℂ) ≠ 0
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have h_slit : (1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ)) ∈ Complex.slitPlane := by
    let θ : ℝ := Real.arctan y
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan y, Real.arctan_lt_pi_div_two y⟩
    have hsin_eq : (y : ℂ) = Complex.sin (θ : ℂ) / Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div,
        ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hcos_ne : Complex.cos (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    have hrat_exp : (1 + Complex.I * (y : ℂ)) / (1 - Complex.I * (y : ℂ)) =
        Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      have h1 : Complex.exp ((2 * θ : ℝ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [h1, hsin_eq, Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by
        ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      field_simp [hcos_ne]; ring
    rw [hrat_exp, Complex.exp_mul_I]
    by_cases hy0 : y = 0
    · subst hy0; left; simp [θ]
    · right
      have him : ((Complex.cos ((2 * θ : ℝ) : ℂ) +
          Complex.sin ((2 * θ : ℝ) : ℂ) * Complex.I)).im = Real.sin (2 * θ) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im,
          Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
        ring
      rw [him]
      have hlo : -Real.pi < 2 * θ := by linarith [Real.neg_pi_div_two_lt_arctan y]
      have hhi : 2 * θ < Real.pi := by linarith [Real.arctan_lt_pi_div_two y]
      have hθ0 : θ ≠ 0 := fun h ↦ hy0 (by rw [← Real.tan_arctan y,
        show Real.arctan y = 0 from h, Real.tan_zero])
      rcases lt_or_gt_of_ne hθ0 with hneg | hpos
      · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hlo).ne
      · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) hhi).ne'
  have hlog_c : AnalyticAt ℂ
      (fun z : ℂ ↦ Complex.log ((1 + Complex.I * z) / (1 - Complex.I * z))) (y : ℂ) :=
    (hU_an (y : ℂ) hy_mem).clog h_slit
  have hlog_im : AnalyticAt ℝ
      (fun t : ℝ ↦ (Complex.log ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)))).im) y :=
    hlog_c.im_ofReal
  have heq_arctan : Real.arctan = fun t : ℝ ↦
      (1 / 2 : ℝ) * (Complex.log ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)))).im := by
    ext t
    let θ : ℝ := Real.arctan t
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo
      ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
    have hcos_ne : Complex.cos (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    have hsin_eq : (t : ℂ) = Complex.sin (θ : ℂ) / Complex.cos (θ : ℂ) := by
      rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_div,
        ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    have hrat_exp : (1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ)) =
        Complex.exp ((2 * θ : ℝ) * Complex.I) := by
      have h1 : Complex.exp ((2 * θ : ℝ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) / Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_sub]; congr 1; push_cast; ring
      rw [h1, hsin_eq, Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by
        ring, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      field_simp [hcos_ne]; ring
    rw [hrat_exp, Complex.log_exp
      (by simp; linarith [Real.neg_pi_div_two_lt_arctan t])
      (by simp; linarith [Real.arctan_lt_pi_div_two t])]
    simp [θ]
  rw [heq_arctan]
  exact analyticAt_const.mul hlog_im

/-- `kantorovichMap ρ₀` is real-analytic on all of $\mathbb{R}$. -/
theorem analyticOnNhd_kantorovichMap (ρ₀ : ℝ) : AnalyticOnNhd ℝ (kantorovichMap ρ₀) univ := by
  intro a _
  unfold kantorovichMap
  exact analyticAt_const.mul ((analyticOnNhd_arctan _ (mem_univ _)).comp
    (analyticAt_id.mul analyticAt_const))

/-- `kantorovichInv ρ₀` is real-analytic on $(-1 - \rho_0, 1 + \rho_0)$ for $\rho_0 > 0$. -/
theorem analyticOnNhd_kantorovichInv {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    AnalyticOnNhd ℝ (kantorovichInv ρ₀) (Ioo (-1 - ρ₀) (1 + ρ₀)) := by
  let V : Set ℂ := {z : ℂ | Complex.cos z ≠ 0}
  have hV_open : IsOpen V := isOpen_ne.preimage Complex.continuous_cos
  have hV_diff : DifferentiableOn ℂ Complex.tan V := fun z hz ↦
    (Complex.differentiableAt_tan.mpr hz).differentiableWithinAt
  have hV_an : AnalyticOnNhd ℂ Complex.tan V := hV_diff.analyticOnNhd hV_open
  intro α hα
  unfold kantorovichInv
  set x : ℝ := Real.pi * α / (2 * (1 + ρ₀))
  have hx_Ioo : x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by rw [lt_div_iff₀ (by linarith)]; nlinarith [hα.1, Real.pi_pos],
     by rw [div_lt_iff₀ (by linarith)]; nlinarith [hα.2, Real.pi_pos]⟩
  have hcos_ne : Complex.cos (x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo hx_Ioo).ne'
  have htan_at : AnalyticAt ℝ Real.tan x := by
    have hre := (hV_an (x : ℂ) hcos_ne).re_ofReal
    exact hre.congr (Filter.Eventually.of_forall fun t ↦ by
      dsimp only; rw [← Complex.ofReal_tan, Complex.ofReal_re])
  have hx_fun : AnalyticAt ℝ (fun t : ℝ ↦ Real.pi * t / (2 * (1 + ρ₀))) α :=
    (analyticAt_const.mul analyticAt_id).div_const
  exact (htan_at.comp (f := fun t : ℝ ↦ Real.pi * t / (2 * (1 + ρ₀))) hx_fun).div_const

/-! ### 2. Kantorovich Extrapolation and Irregular Sampling (Proposition 2.9) -/

/-- **Proposition 2.9**: let $\rho_0 > 0$ and let
$\psi_0 : \mathbb{R} \to \mathbb{C}$ be a regular $\mathbb{C}$-supershift on
$A_0 = (-1 - \rho_0, 1 + \rho_0)$ that is not real-analytic on $A_0$. Then
$\psi := \psi_0 \circ \Theta_{\rho_0} : \mathbb{R} \to \mathbb{C}$ is continuous on $\mathbb{R}$,
not real-analytic on $\mathbb{R}$, every Bernstein–Kantorovich extrapolant
$a \mapsto \sum_{\nu=0}^{n+1} C_{n+1,\nu}(\Theta_{\rho_0}(a))
\psi(h_{\rho_0,n+1,\nu}^{\boldsymbol{\epsilon}})$ is real-analytic on $\mathbb{R}$, and for every
uniformly null family $\{\boldsymbol{\epsilon}_i : i \in \iota\}$ in $[0, 1)^{\mathbb{N}^*}$ and
every compact $K \subseteq \mathbb{R}$, the extrapolants converge uniformly on $\iota \times K$ to
$\psi$. -/
theorem kantorovich_extrapolation.{u} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ψ₀ : ℝ → ℂ}
    (hψ₀ : IsRegularSupershift.{u} (Ioo (-1 - ρ₀) (1 + ρ₀)) ψ₀)
    (hnonan : ¬ AnalyticOnNhd ℝ ψ₀ (Ioo (-1 - ρ₀) (1 + ρ₀))) :
    let ψ : ℝ → ℂ := ψ₀ ∘ kantorovichMap ρ₀
    Continuous ψ ∧ ¬ AnalyticOnNhd ℝ ψ univ ∧
      (∀ (ε : ℕ → ℝ) (n : ℕ), AnalyticOnNhd ℝ (fun a ↦ ∑ ν : Fin (n + 2),
        regularCoeff n ν (kantorovichMap ρ₀ a) * ψ (kantorovichFreq ρ₀ ε n ν)) univ) ∧
      ∀ {ι : Type u} {ε : ι → ℕ → ℝ} (_hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
        (_hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ),
        ∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn
            (fun n (q : ι × ℝ) ↦
              ∑ ν : Fin (n + 2),
                regularCoeff n ν (kantorovichMap ρ₀ q.2) * ψ (kantorovichFreq ρ₀ (ε q.1) n ν))
            (fun q ↦ ψ q.2) atTop (univ ×ˢ K) := by
  intro ψ
  refine ⟨(continuousOn_iff_continuous_domRestrict.mp hψ₀.continuousOn_ψ).comp
    (kantorovichHomeomorph hρ₀).continuous, ?_, ?_, ?_⟩
  · intro han
    apply hnonan
    have hcomp := han.comp (analyticOnNhd_kantorovichInv hρ₀) (mapsTo_univ _ _)
    intro α hα
    refine (hcomp α hα).congr (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hα) fun β hβ ↦ ?_)
    dsimp [Function.comp_apply, ψ]
    rw [kantorovichMap_kantorovichInv hρ₀ hβ]
  · intro ε n a _
    have hsum : AnalyticAt ℝ
        (∑ ν : Fin (n + 2), fun x ↦
          regularCoeff n ν (kantorovichMap ρ₀ x) * ψ (kantorovichFreq ρ₀ ε n ν)) a := by
      refine Finset.analyticAt_sum (𝕜 := ℝ) (Finset.univ : Finset (Fin (n + 2))) fun ν _ ↦ ?_
      have hΘ := analyticOnNhd_kantorovichMap ρ₀ a (mem_univ _)
      have hof := Complex.ofRealCLM.analyticAt
      have h1 : AnalyticAt ℝ (fun x ↦ (((1 + kantorovichMap ρ₀ x) / 2 : ℝ) : ℂ)) a :=
        (hof _).comp ((analyticAt_const.add hΘ).div_const)
      have h2 : AnalyticAt ℝ (fun x ↦ (((1 - kantorovichMap ρ₀ x) / 2 : ℝ) : ℂ)) a :=
        (hof _).comp ((analyticAt_const.sub hΘ).div_const)
      have hterm : AnalyticAt ℝ (fun x ↦ regularCoeff n ν (kantorovichMap ρ₀ x)) a := by
        have hconst := analyticAt_const (𝕜 := ℝ) (x := a)
          (v := (((Nat.choose (n + 1) (ν : ℕ) : ℝ) : ℂ)))
        exact ((hconst.mul (h1.pow (n + 1 - (ν : ℕ)))).mul (h2.pow (ν : ℕ))).congr
          (Filter.Eventually.of_forall fun x ↦ by simp [regularCoeff_def])
      exact hterm.mul analyticAt_const
    exact hsum.congr (Filter.Eventually.of_forall fun x ↦ by simp [Finset.sum_apply])
  · intro ι ε hε_mem hε_unif K hK
    let K' : Set (ℝ × ℝ) := (fun a : ℝ ↦ (kantorovichMap ρ₀ a, (0 : ℝ))) '' K
    have hK'_sub : K' ⊆ supershiftDomain (Ioo (-1 - ρ₀) (1 + ρ₀)) := by
      rintro _ ⟨a, _, rfl⟩; rw [mem_supershiftDomain_iff]
      refine ⟨⟨by linarith, by linarith⟩, fun h hh ↦ ⟨by linarith [hh.1], by linarith [hh.2]⟩, ?_⟩
      rw [add_zero]; exact kantorovichMap_mem_Ioo hρ₀ a
    have hunif := hψ₀.tcsp_uniform (ι := ι) (ε := ε) hε_mem hε_unif K' hK'_sub
      (hK.image ((continuous_kantorovichMap ρ₀).prodMk continuous_const))
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢; intro δ hδ
    filter_upwards [hunif δ hδ] with n hn q hq
    have hspec := hn (q.1, (kantorovichMap ρ₀ q.2, 0)) ⟨mem_univ _, mem_image_of_mem _ hq.2⟩
    rw [show (∑ ν : Fin (n + 2),
          regularCoeff n ν (kantorovichMap ρ₀ q.2) * ψ (kantorovichFreq ρ₀ (ε q.1) n ν)) =
        ∑ ν : Fin (n + 2),
          regularCoeff n ν (kantorovichMap ρ₀ q.2) * ψ₀ (0 + regularFreq (ε q.1) n ν) by
      refine Finset.sum_congr rfl fun ν _ ↦ ?_; dsimp [ψ, kantorovichFreq]
      have hr := regularFreq_mem_Icc (hε_mem q.1) n ν
      rw [kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr.1], by linarith [hr.2]⟩, zero_add],
      show ψ q.2 = ψ₀ (kantorovichMap ρ₀ q.2 + 0) by dsimp [ψ]; rw [add_zero]]
    exact hspec

/-- When $\psi_0$ is $C^\infty$ on $(-1 - \rho_0, 1 + \rho_0)$, its Kantorovich pullback
$\psi_0 \circ \Theta_{\rho_0}$ is $C^\infty$ on all of $\mathbb{R}$. -/
theorem kantorovich_extrapolation_smooth {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ψ₀ : ℝ → ℂ}
    (hψ₀ : ContDiffOn ℝ (⊤ : ℕ∞) ψ₀ (Ioo (-1 - ρ₀) (1 + ρ₀))) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ₀ ∘ kantorovichMap ρ₀) := by
  rw [← contDiffOn_univ]
  have hΘ_cd : ContDiffOn ℝ (⊤ : ℕ∞) (kantorovichMap ρ₀) univ :=
    ((analyticOnNhd_kantorovichMap ρ₀).contDiffOn uniqueDiffOn_univ).of_le le_top
  exact hψ₀.comp hΘ_cd fun a _ ↦ kantorovichMap_mem_Ioo hρ₀ a

/-- Joint non-vacuity witness for Theorem 2.8 and Proposition 2.9: there exists a globally
$C^\infty$ yet non-real-analytic function $\psi : \mathbb{R} \to \mathbb{C}$ uniformly
extrapolated on compact subsets of $\mathbb{R}$ by real-analytic Bernstein–Kantorovich polynomials
sampled inside $[-1, 1]$. -/
theorem kantorovich_extrapolation_witness.{u} :
    ∃ ρ₀ > 0, ∃ ψ : ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ ¬ AnalyticOnNhd ℝ ψ univ ∧
      (∀ (ε : ℕ → ℝ) (n : ℕ), AnalyticOnNhd ℝ (fun a ↦ ∑ ν : Fin (n + 2),
        regularCoeff n ν (kantorovichMap ρ₀ a) * ψ (kantorovichFreq ρ₀ ε n ν)) univ) ∧
      ∀ {ι : Type u} {ε : ι → ℕ → ℝ} (_hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
        (_hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ),
        ∀ K : Set ℝ, IsCompact K →
          TendstoUniformlyOn
            (fun n (q : ι × ℝ) ↦
              ∑ ν : Fin (n + 2),
                regularCoeff n ν (kantorovichMap ρ₀ q.2) * ψ (kantorovichFreq ρ₀ (ε q.1) n ν))
            (fun q ↦ ψ q.2) atTop (univ ×ˢ K) := by
  obtain ⟨ρ₀, hρ₀, _, _, _, θ, _, _, _, _, hcd, hreg, hnonan⟩ :=
    piecewise_entire_mollified_isRegularSupershift.{u}
      (Gm := fun _ ↦ (0 : ℂ)) (Gp := fun z ↦ z - 1 / 2)
      (differentiable_const (0 : ℂ)) (differentiable_id.sub_const _)
      (by norm_num) (by
        rw [deriv_const, show deriv (fun z : ℂ ↦ z - 1 / 2) (1 / 2) = 1 by
          exact ((hasDerivAt_id (1 / 2 : ℂ)).sub_const _).deriv]
        norm_num)
  obtain ⟨_, hψ_nonan, hpoly_an, hconv⟩ := kantorovich_extrapolation.{u} hρ₀ hreg hnonan
  exact ⟨ρ₀, hρ₀, _, kantorovich_extrapolation_smooth hρ₀ hcd, hψ_nonan, hpoly_an, hconv⟩

/-- The Kantorovich-warped frequency array $H_{\rho_0}^{\boldsymbol{\epsilon}}$. -/
@[expose] noncomputable def kantorovichFreqArray {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) : FreqArray where
  deg n := n + 1
  freq := kantorovichFreq ρ₀ ε
  mem_Icc := kantorovichFreq_mem_Icc hρ₀ hε
  antitone_row := kantorovichFreq_antitone hρ₀ hε

/-- Row degree of `kantorovichFreqArray`. -/
@[simp] theorem kantorovichFreqArray_deg {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    (kantorovichFreqArray hρ₀ hε).deg n = n + 1 := rfl

/-- Frequency entry of `kantorovichFreqArray`. -/
@[simp] theorem kantorovichFreqArray_freq {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ε : ℕ → ℝ}
    (hε : ∀ n, ε n ∈ Ico (0 : ℝ) 1) (n : ℕ) (ν : Fin (n + 2)) :
    (kantorovichFreqArray hρ₀ hε).freq n ν = kantorovichFreq ρ₀ ε n ν := rfl

/-- The Kantorovich-warped array $H_{\rho_0}^{\boldsymbol{\epsilon}}$ is an irregular sampling
array of $[-1, 1]$. -/
theorem kantorovichFreqArray_isIrregularSampling {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ε : ℕ → ℝ}
    (hε : IsNullOffsetSeq ε) : IsIrregularSampling (kantorovichFreqArray hρ₀ hε.1) := by
  refine ⟨fun _ ↦ rfl, ?_⟩
  have h_eps : ∀ᶠ n in atTop, ε n < 1 / 6 :=
    (tendsto_order.mp hε.2).2 (1 / 6) (by norm_num)
  have h_ev : ∀ᶠ n in atTop,
      (∀ (ν : ℕ) (hν : ν < n + 1),
        0 < kantorovichFreq ρ₀ ε n ⟨ν, by omega⟩ -
          kantorovichFreq ρ₀ ε n ⟨ν + 1, by omega⟩) ∧
      ∃ (ν₁ ν₂ : ℕ) (_ : ν₁ < n + 1) (_ : ν₂ < n + 1),
        kantorovichFreq ρ₀ ε n ⟨ν₁, by omega⟩ - kantorovichFreq ρ₀ ε n ⟨ν₁ + 1, by omega⟩ ≠
          kantorovichFreq ρ₀ ε n ⟨ν₂, by omega⟩ - kantorovichFreq ρ₀ ε n ⟨ν₂ + 1, by omega⟩ := by
    filter_upwards [h_eps, eventually_ge_atTop 9] with n hn_eps hn9
    have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hstep_pos : ∀ (ν : ℕ) (hν : ν < n + 1),
        0 < kantorovichFreq ρ₀ ε n ⟨ν, by omega⟩ -
          kantorovichFreq ρ₀ ε n ⟨ν + 1, by omega⟩ := fun ν hν ↦ by
      rw [sub_pos, kantorovichFreq_def, kantorovichFreq_def,
        ← (kantorovichMap_strictMono hρ₀).lt_iff_lt]
      have hr1 := regularFreq_mem_Icc hε.1 n ⟨ν, by omega⟩
      have hr2 := regularFreq_mem_Icc hε.1 n ⟨ν + 1, by omega⟩
      rw [kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr2.1], by linarith [hr2.2]⟩,
        kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr1.1], by linarith [hr1.2]⟩,
        regularFreq_def, regularFreq_def]
      have hsub : ((ν + 1 : ℕ) : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - ((ν + 1 : ℕ) : ℝ)) -
          ((ν : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - (ν : ℝ))) = 1 - ε n := by
        push_cast; ring
      have hpos1 : 0 < 1 - ε n := sub_pos.mpr (hε.1 n).2
      have hdiv := div_lt_div_of_pos_right (by linarith :
        (ν : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - (ν : ℝ)) <
          ((ν + 1 : ℕ) : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - ((ν + 1 : ℕ) : ℝ))) hN_pos
      linarith
    refine ⟨hstep_pos, 0, 1, by omega, by omega, ?_⟩
    set c : ℝ := Real.pi / (2 * (1 + ρ₀))
    have ⟨hc_pos, hc_lt⟩ := kantorovich_angle_bounds hρ₀
    let x0 : ℝ := c * regularFreq ε n ⟨0, by omega⟩
    let x1 : ℝ := c * regularFreq ε n ⟨1, by omega⟩
    let x2 : ℝ := c * regularFreq ε n ⟨2, by omega⟩
    have hx_gap : x0 - x1 = x1 - x2 := by
      have h0 : ((0 : Fin (n + 2)) : ℝ) = 0 := by simp
      have h1 : ((1 : Fin (n + 2)) : ℝ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      have h2 : ((⟨2, by omega⟩ : Fin (n + 2)) : ℝ) = 2 := Nat.cast_ofNat
      dsimp [x0, x1, x2]
      rw [regularFreq_def, regularFreq_def, regularFreq_def, h0, h1, h2]
      ring
    have h2_pos : 0 < regularFreq ε n ⟨2, by omega⟩ := by
      rw [regularFreq_def]; dsimp only
      have hN10 : (10 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10 ≤ n + 1)
      have hnum : 2 * ((2 : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - 2)) < ((n + 1 : ℕ) : ℝ) := by
        nlinarith [hn_eps, hN10]
      have hdiv : 2 * (((2 : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - 2)) / ((n + 1 : ℕ) : ℝ)) < 1 := by
        rw [← mul_div_assoc, div_lt_one hN_pos]; exact hnum
      linarith
    have hx2_pos : 0 < x2 := mul_pos hc_pos h2_pos
    have hx2_lt_x1 : x2 < x1 := mul_lt_mul_of_pos_left (by
      rw [regularFreq_def, regularFreq_def]; dsimp only
      have hdiff : ((2 : ℕ) : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) -
          ((1 : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - 1)) = 1 - ε n := by push_cast; ring
      have hdiv := div_lt_div_of_pos_right (by linarith [(hε.1 n).2] :
        (1 : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - 1) <
          ((2 : ℕ) : ℝ) + ε n * (((n + 1 : ℕ) : ℝ) - ((2 : ℕ) : ℝ))) hN_pos
      linarith) hc_pos
    have hx1_lt_x0 : x1 < x0 := by linarith
    have hx0_le_c : x0 ≤ c := mul_le_of_le_one_right hc_pos.le
      (regularFreq_mem_Icc hε.1 n ⟨0, by omega⟩).2
    have hcos0_pos : 0 < Real.cos x0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos1_pos : 0 < Real.cos x1 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos2_pos : 0 < Real.cos x2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcos0_lt_cos2 : Real.cos x0 < Real.cos x2 :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
        ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    have hsin_pos : 0 < Real.sin (x0 - x1) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have htan_sub : ∀ u v : ℝ, Real.cos u ≠ 0 → Real.cos v ≠ 0 →
        Real.tan u - Real.tan v = Real.sin (u - v) / (Real.cos u * Real.cos v) :=
      fun u v hu hv ↦ by
        rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
        field_simp [hu, hv]
    have htan_lt : Real.tan x1 - Real.tan x2 < Real.tan x0 - Real.tan x1 := by
      rw [htan_sub x1 x2 hcos1_pos.ne' hcos2_pos.ne',
        htan_sub x0 x1 hcos0_pos.ne' hcos1_pos.ne', ← hx_gap]
      exact div_lt_div_of_pos_left hsin_pos (mul_pos hcos0_pos hcos1_pos) (by nlinarith [hcos1_pos])
    have htan_c : 0 < Real.tan c := kantorovich_tan_pos hρ₀
    have hlt_inv : kantorovichFreq ρ₀ ε n ⟨1, by omega⟩ - kantorovichFreq ρ₀ ε n ⟨2, by omega⟩ <
        kantorovichFreq ρ₀ ε n ⟨0, by omega⟩ - kantorovichFreq ρ₀ ε n ⟨1, by omega⟩ := by
      have hc_mul : ∀ x : ℝ, Real.pi * x / (2 * (1 + ρ₀)) = c * x := fun x ↦ by
        dsimp [c]; ring
      have hc_one : Real.pi / (2 * (1 + ρ₀)) = c := rfl
      simp only [kantorovichFreq_def, kantorovichInv_def, hc_mul, hc_one, ← sub_div]
      exact div_lt_div_of_pos_right htan_lt htan_c
    exact hlt_inv.ne'
  exact h_ev.frequently

/-! ### 3. Warped Generalized Trigonometric Polynomials and Superoscillation (Remark 2.10) -/

/-- Warped binomial amplitudes $C_{n+1,\nu}(\Theta_{\rho_0}(\lambda))$. -/
@[expose] noncomputable def kantorovichCoeff (ρ₀ : ℝ) (n : ℕ) (ν : Fin (n + 2)) (lam : ℝ) : ℂ :=
  regularCoeff n ν (kantorovichMap ρ₀ lam)

/-- Definitional unfolding of `kantorovichCoeff`. -/
theorem kantorovichCoeff_def (ρ₀ : ℝ) (n : ℕ) (ν : Fin (n + 2)) (lam : ℝ) :
    kantorovichCoeff ρ₀ n ν lam = regularCoeff n ν (kantorovichMap ρ₀ lam) := rfl

/-- `kantorovichCoeff ρ₀ n ν` is continuous on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_kantorovichCoeff (ρ₀ : ℝ) (n : ℕ) (ν : Fin (n + 2)) :
    Continuous (kantorovichCoeff ρ₀ n ν) := by unfold kantorovichCoeff; fun_prop

/-- **Remark 2.10 (`\label{sect4-rem2}`, uniform convergence)**: for any $\rho_0 > 0$, any
uniformly null family $\{\boldsymbol{\epsilon}_i : i \in \iota\}$ in $[0, 1)^{\mathbb{N}^*}$, and
any compact $K \subseteq \mathbb{R}^2$, the warped generalized trigonometric polynomials
$(\lambda, x) \mapsto \sum_{\nu=0}^{n+1} C_{n+1,\nu}(\Theta_{\rho_0}(\lambda))
\exp(i \Theta_{\rho_0}(h_{\rho_0,n+1,\nu}^{\boldsymbol{\epsilon}_i}) x)$
converge to $(\lambda, x) \mapsto \exp(i \Theta_{\rho_0}(\lambda) x)$ uniformly on
$\iota \times K$. -/
theorem kantorovich_exp_tendstoUniformlyOn {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) {ι : Type*} {ε : ι → ℕ → ℝ}
    (hε_mem : ∀ i n, ε i n ∈ Ico (0 : ℝ) 1)
    (hε_unif : TendstoUniformlyOn (fun n i ↦ ε i n) (fun _ ↦ 0) atTop univ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (q : ι × ℝ × ℝ) ↦
        ∑ ν : Fin (n + 2),
          kantorovichCoeff ρ₀ n ν q.2.1 *
            Complex.exp (Complex.I *
              (kantorovichMap ρ₀ (kantorovichFreq ρ₀ (ε q.1) n ν) : ℂ) * (q.2.2 : ℂ)))
      (fun q ↦ Complex.exp (Complex.I * (kantorovichMap ρ₀ q.2.1 : ℂ) * (q.2.2 : ℂ)))
      atTop (univ ×ˢ K) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (regularTrigPoly_family_tendstoUniformlyOn
    hε_mem hε_unif ((hK.image continuous_fst).image (continuous_kantorovichMap ρ₀))
    ((hK.image continuous_snd).image Complex.continuous_ofReal))
  rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
  filter_upwards [hunif δ hδ] with n hn q hq
  have hspec := hn (q.1, (⟨kantorovichMap ρ₀ q.2.1,
      mem_image_of_mem _ (mem_image_of_mem Prod.fst hq.2)⟩,
      ⟨(q.2.2 : ℂ), mem_image_of_mem _ (mem_image_of_mem Prod.snd hq.2)⟩))
    ⟨mem_univ _, mem_univ _⟩
  rw [show (∑ ν : Fin (n + 2),
        kantorovichCoeff ρ₀ n ν q.2.1 *
          Complex.exp (Complex.I *
            (kantorovichMap ρ₀ (kantorovichFreq ρ₀ (ε q.1) n ν) : ℂ) * (q.2.2 : ℂ))) =
      ∑ ν : Fin (n + 2),
        regularCoeff n ν (kantorovichMap ρ₀ q.2.1) *
          Complex.exp (Complex.I * (regularFreq (ε q.1) n ν : ℂ) * (q.2.2 : ℂ)) by
    refine Finset.sum_congr rfl fun ν _ ↦ ?_; dsimp [kantorovichCoeff, kantorovichFreq]
    have hr := regularFreq_mem_Icc (hε_mem q.1) n ν
    rw [kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr.1], by linarith [hr.2]⟩]]
  exact hspec

/-- **Remark 2.10 (`\label{sect4-rem2}`, superoscillation)**: for any $\rho_0 > 0$ and any null
offset sequence $\boldsymbol{\epsilon} \in [0, 1)^{\mathbb{N}^*}$, the warped $(\mathbb{R},
H^{\boldsymbol{\epsilon}})$-sequence with amplitudes $C_{n+1,\nu}(\Theta_{\rho_0}(\lambda))$ is
superoscillating on $U = \mathbb{R}$ (`IsSuperoscillating`), with explicit limit parameters
$g_{\rho_0}(\lambda) = \Theta_{\rho_0}(\lambda)$ and $C_{\rho_0}(\lambda) = 1$, and open
nonempty superoscillating locus $\{\lambda \in \mathbb{R} : |\Theta_{\rho_0}(\lambda)| > 1\}$. -/
theorem kantorovich_exp_superoscillating {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {ε : ℕ → ℝ} (hε : IsNullOffsetSeq ε) :
    IsSuperoscillating univ univ (regularFreqArray hε.1) (kantorovichCoeff ρ₀) ∧
      let g : ℝ → ℂ := fun lam ↦ (kantorovichMap ρ₀ lam : ℂ)
      let C : ℝ → ℝ := fun _ ↦ 1
      ContinuousOn g univ ∧ ContinuousOn C univ ∧
      let V : Set ℝ := {lam ∈ (univ : Set ℝ) | C lam ≠ 0 ∧ 1 < ‖g lam‖}
      IsOpen V ∧ V.Nonempty ∧
      TendstoLocallyUniformlyOn
        (fun n (p : ℝ × ℝ) ↦
          ∑ ν : Fin (n + 2),
            kantorovichCoeff ρ₀ n ν p.1 *
              Complex.exp (Complex.I *
                (kantorovichMap ρ₀ (kantorovichFreq ρ₀ ε n ν) : ℂ) * (p.2 : ℂ)))
        (fun p ↦ (C p.1 : ℂ) * Complex.exp (Complex.I * g p.1 * (p.2 : ℂ)))
        atTop (univ ×ˢ univ) := by
  have hΘ_cont : Continuous (kantorovichMap ρ₀) := continuous_kantorovichMap ρ₀
  have hV_open :
      IsOpen {lam ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(kantorovichMap ρ₀ lam : ℂ)‖} := by
    rw [show {lam ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(kantorovichMap ρ₀ lam : ℂ)‖} =
        {lam : ℝ | 1 < |kantorovichMap ρ₀ lam|} by ext lam; simp [Real.norm_eq_abs]]
    exact isOpen_lt continuous_const (continuous_abs.comp hΘ_cont)
  have hV_ne :
      {lam ∈ (univ : Set ℝ) | (1 : ℝ) ≠ 0 ∧ 1 < ‖(kantorovichMap ρ₀ lam : ℂ)‖}.Nonempty := by
    refine ⟨2, mem_univ _, one_ne_zero, ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hgt : 1 < kantorovichMap ρ₀ 2 := by
      rw [← kantorovichMap_one hρ₀]; exact kantorovichMap_strictMono hρ₀ (by norm_num)
    exact hgt.trans_le (le_abs_self _)
  have hloc_warped : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦
        ∑ ν : Fin (n + 2),
          kantorovichCoeff ρ₀ n ν p.1 *
            Complex.exp (Complex.I *
              (kantorovichMap ρ₀ (kantorovichFreq ρ₀ ε n ν) : ℂ) * (p.2 : ℂ)))
      (fun p ↦ (1 : ℂ) * Complex.exp (Complex.I * (kantorovichMap ρ₀ p.1 : ℂ) * (p.2 : ℂ)))
      atTop (univ ×ˢ univ) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_univ.prod isOpen_univ)]
    intro K _ hK
    have h_unit : TendstoUniformlyOn (fun (n : ℕ) (_ : Unit) ↦ ε n) (fun _ ↦ 0) atTop univ := by
      rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hε.2 δ hδ
      exact Filter.eventually_atTop.mpr ⟨N, fun n hn _ _ ↦ (dist_comm 0 (ε n)).trans_lt (hN n hn)⟩
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (kantorovich_exp_tendstoUniformlyOn hρ₀ (ι := Unit) (ε := fun _ ↦ ε)
        (fun _ ↦ hε.1) h_unit hK)
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ; filter_upwards [hunif δ hδ] with n hn p hp
    simpa using hn ((), p) ⟨mem_univ (), hp⟩
  have hε_Ico : ∀ n, ε n ∈ Ico (0 : ℝ) 1 := hε.1
  have hloc_gen : TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦
        genTrigPoly (regularFreqArray hε_Ico) (kantorovichCoeff ρ₀) n p.1 p.2)
      (fun p ↦ ((1 : ℝ) : ℂ) * Complex.exp (Complex.I * (kantorovichMap ρ₀ p.1 : ℂ) * (p.2 : ℂ)))
      atTop (univ ×ˢ univ) := by
    refine hloc_warped.congr (fun n p _ ↦ ?_)
    have h_eq :
        genTrigPoly (regularFreqArray hε_Ico) (kantorovichCoeff ρ₀) n p.1 p.2 =
          ∑ ν : Fin (n + 2),
            kantorovichCoeff ρ₀ n ν p.1 *
              Complex.exp (Complex.I * (p.2 : ℂ) * (regularFreq ε n ν : ℂ)) :=
      rfl
    refine (Finset.sum_congr rfl fun ν _ ↦ ?_).trans h_eq.symm
    dsimp [kantorovichFreq]
    have hr := regularFreq_mem_Icc hε_Ico n ν
    rw [kantorovichMap_kantorovichInv hρ₀ ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    congr 2; ring
  refine ⟨⟨⟨isOpen_univ, fun n ν ↦ (continuous_kantorovichCoeff ρ₀ n ν).continuousOn⟩,
      isOpen_univ, ⟨0, mem_univ _⟩, fun lam ↦ (kantorovichMap ρ₀ lam : ℂ), fun _ ↦ 1,
      (Complex.continuous_ofReal.comp hΘ_cont).continuousOn, continuous_const.continuousOn,
      hV_open, hV_ne, hloc_gen⟩,
    (Complex.continuous_ofReal.comp hΘ_cont).continuousOn, continuous_const.continuousOn,
    hV_open, hV_ne, hloc_warped⟩

end Papers.arxiv_2312_05089
