module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v1),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.NonPolynomialUniversal
public import Papers.arxiv_2312_12903.Defs
public import Papers.arxiv_2312_12903.CandidateFlows
public import Papers.arxiv_2312_12903.OdeSplitting
public import Papers.arxiv_2312_12903.DiffeoFlowApprox

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Main Universal Approximation Theorems for Minimal Control Families

Formalization of Lemma 7, Lemma 8, Theorem 2 Part 1, and Theorem 3 from Yifei Duan and Yongqiang
Cai,
*A Minimal Control Family of Dynamical Systems for Universal Approximation*
(`arXiv:2312.12903v1`, `root.tex`). (Theorem 2 Part 2 for
diagonal and restricted affine-invariant families is formalized in `DiagAffineUAP.lean`.)

## Main declarations

* `not_isPolynomialFun_of_isGloballyLipschitz_of_not_isAffine1D`,
  `not_isPolynomialFun_leakyRelu`: non-polynomial activation criteria.
* `exists_line_not_isAffine1D_of_not_isAffineScalar`: Lemma 7.
* `hasCUAP_flowHypothesisSpace_affineControlFamily`: Theorem 2, Part 1.
* `hasCUAP_flowHypothesisSpace_symmReluControlFamily_one`,
  `not_hasCUAP_flowHypothesisSpace_reluControlFamily_one`: Lemma 8.
* `hasCUAP_flowHypothesisSpace_reluControlFamily`,
  `hasCUAP_flowHypothesisSpace_symmReluControlFamily`,
  `hasCUAP_flowHypothesisSpace_reluControlFamily_iff_two_le`: Theorem 3.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v1`):
  - Lemma 7 (`root.tex:643-664`):
    `exists_line_not_isAffine1D_of_not_isAffineScalar`.
  - Theorem 2, Part 1 (`root.tex:232-235`, `670-683`):
    `hasCUAP_flowHypothesisSpace_affineControlFamily`.
  - Lemma 8 (`root.tex:691-704`):
    `hasCUAP_flowHypothesisSpace_symmReluControlFamily_one`,
    `not_hasCUAP_flowHypothesisSpace_reluControlFamily_one`.
  - Theorem 3 (`root.tex:252-255`, `708-755`):
    `hasCUAP_flowHypothesisSpace_reluControlFamily`,
    `hasCUAP_flowHypothesisSpace_symmReluControlFamily`,
    `hasCUAP_flowHypothesisSpace_reluControlFamily_iff_two_le`.

## Formalization Notes

None in this module.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped Manifold ContDiff NNReal ENNReal

namespace Papers.arxiv_2312_12903

/-! ### Shared Plumbing Helpers -/

private lemma composeList_append' {α : Type*} (l₁ l₂ : List (α → α)) (x : α) :
    composeList (l₁ ++ l₂) x = composeList l₁ (composeList l₂ x) := by
  induction l₁ with
  | nil => simp [composeList_nil]
  | cons f tl ih => simp [composeList_cons, ih]

private lemma composeList_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (hs : List (Vec d → Vec d)) (hmem : ∀ g ∈ hs, g ∈ flowHypothesisSpace F) :
    composeList hs ∈ flowHypothesisSpace F := by
  induction hs with
  | nil =>
    rw [show composeList ([] : List (Vec d → Vec d)) = id from funext composeList_nil]
    exact id_mem_flowHypothesisSpace F
  | cons g tl ih =>
    rw [show composeList (g :: tl) = g ∘ composeList tl from funext (composeList_cons g tl)]
    exact comp_mem_flowHypothesisSpace (hmem g List.mem_cons_self)
      (ih fun h hh ↦ hmem h (List.mem_cons_of_mem g hh))

private lemma exists_composeList_of_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    {h : Vec d → Vec d} (hh : h ∈ flowHypothesisSpace F) :
    ∃ (steps : List (Vec d → Vec d)),
      (∀ φ ∈ steps, ∃ (f : Vec d → Vec d) (_ : f ∈ F)
        (hfLip : IsGloballyLipschitz f) (τ : ℝ), 0 ≤ τ ∧ φ = flowMap f hfLip τ) ∧
      h = composeList steps := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id => exact ⟨[], by simp, funext fun x ↦ by simp⟩
  | @step f_s g_s hfF hfLip τ_s hτ _ ih =>
    obtain ⟨steps, hsteps, hcomp⟩ := ih
    refine ⟨flowMap f_s hfLip τ_s :: steps, fun φ hφ ↦ ?_, funext fun x ↦ by simp [hcomp]⟩
    rcases List.mem_cons.mp hφ with rfl | hφ
    · exact ⟨f_s, hfF, hfLip, τ_s, hτ, rfl⟩
    · exact hsteps φ hφ

private lemma approx_composeList_in_flowHypothesisSpace {d : ℕ} {F : ControlFamily d}
    (steps : List (Vec d → Vec d))
    (happrox : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ)
    {K : Set (Vec d)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ flowHypothesisSpace F, ∀ x ∈ K, ‖composeList steps x - h x‖ ≤ ε := by
  let tagged := steps.map (fun φ ↦ (φ, (Set.univ : Set (Vec d))))
  have hsteps : ∀ p ∈ tagged, IsOpen p.2 ∧ ContinuousOn p.1 p.2 ∧
      ∀ K' : Set (Vec d), IsCompact K' → K' ⊆ p.2 →
        ∀ δ > 0, ∃ g ∈ flowHypothesisSpace F, ∀ x ∈ K', ‖p.1 x - g x‖ ≤ δ := by
    intro p hp
    obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hcont, hφ_app⟩ := happrox φ hφ
    exact ⟨isOpen_univ, hcont.continuousOn, fun K' hK' _ δ hδ ↦ hφ_app K' hK' δ hδ⟩
  have hmaps : ∀ (pre suf : List ((Vec d → Vec d) × Set (Vec d)))
      (p : (Vec d → Vec d) × Set (Vec d)),
      tagged = pre ++ p :: suf → MapsTo (composeList (suf.map Prod.fst)) K p.2 := by
    intro pre suf p hp
    have hp2 : p.2 = Set.univ := by
      have hmem : p ∈ tagged := by simp [hp]
      obtain ⟨φ, _, rfl⟩ := List.mem_map.mp hmem
      rfl
    rw [hp2]; exact fun _ _ ↦ Set.mem_univ _
  obtain ⟨approx, _, hmem_approx, herr⟩ :=
    composition_approximation (flowHypothesisSpace F) tagged hsteps K hK hmaps ε hε
  refine ⟨composeList approx, composeList_mem_flowHypothesisSpace approx hmem_approx, ?_⟩
  have hmap : tagged.map Prod.fst = steps := by simp [tagged, Function.comp_def]
  simpa [hmap] using herr

theorem hasCUAP_flowHypothesisSpace_of_flow_approx {d : ℕ} {n : ℕ∞ω}
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {F₁ F₂ : ControlFamily d}
    (hUAP : HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F₁))
    (hflow : ∀ (f : Vec d → Vec d), f ∈ F₁ → ∀ (hfLip : IsGloballyLipschitz f) (τ : ℝ),
      0 ≤ τ → ∀ (K : Set (Vec d)), IsCompact K → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F₂, ∀ x ∈ K, ‖flowMap f hfLip τ x - ψ x‖ ≤ δ) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F₂) := by
  rw [hasCUAP_iff_euclid] at hUAP ⊢
  intro g₀ hg₀ ε hε
  obtain ⟨h₁, hh₁_mem, hh₁_err⟩ := hUAP g₀ hg₀ (ε / 2) (half_pos hε)
  obtain ⟨steps, hsteps_mem, rfl⟩ := exists_composeList_of_mem_flowHypothesisSpace hh₁_mem
  have hstep_approx : ∀ φ ∈ steps, Continuous φ ∧
      ∀ (K' : Set (Vec d)), IsCompact K' → ∀ δ > 0,
        ∃ ψ ∈ flowHypothesisSpace F₂, ∀ x ∈ K', ‖φ x - ψ x‖ ≤ δ := by
    intro φ hφ
    obtain ⟨f, hfF₁, hfLip, τ, hτ, rfl⟩ := hsteps_mem φ hφ
    obtain ⟨L_nn, hL_nn⟩ := isGloballyLipschitz_iff.mp hfLip
    exact ⟨(lipschitzWith_flowMap hfLip hL_nn τ).continuous, hflow f hfF₁ hfLip τ hτ⟩
  obtain ⟨h₂, hh₂_mem, hh₂_err⟩ :=
    approx_composeList_in_flowHypothesisSpace steps hstep_approx (hK := hΩ) (half_pos hε)
  refine ⟨h₂, hh₂_mem, fun x hx ↦ ?_⟩
  rw [← sub_add_sub_cancel (g₀ x) (composeList steps x) (h₂ x)]
  exact (norm_add_le _ _).trans ((add_le_add (hh₁_err x hx) (hh₂_err x hx)).trans_eq (add_halves ε))

private lemma hasCUAP_subsingleton {d : ℕ} [Subsingleton (Vec d)] {n : ℕ∞ω}
    {Ω : Set (Vec d)} (F : ControlFamily d) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace F) := by
  rw [hasCUAP_iff]
  intro g₀ _ ε hε
  refine ⟨id, id_mem_flowHypothesisSpace F, fun x _ ↦ ?_⟩
  rw [Subsingleton.elim (g₀ x - id x) 0, supVecNorm_zero]; exact hε.le

theorem affineTransform_isGloballyLipschitz {d : ℕ} {f : Vec d → Vec d}
    (hfLip : IsGloballyLipschitz f) (D A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) :
    IsGloballyLipschitz (affineTransform D A b f) := by
  obtain ⟨Kf, hKf⟩ := isGloballyLipschitz_iff.mp hfLip
  obtain ⟨KD, hKD⟩ := isGloballyLipschitz_iff.mp (isGloballyLipschitz_affineVecMap D 0)
  obtain ⟨KA, hKA⟩ := isGloballyLipschitz_iff.mp (isGloballyLipschitz_affineVecMap A b)
  have hcomp : affineTransform D A b f = affineVecMap D 0 ∘ f ∘ affineVecMap A b := by
    ext x i
    have hinner : WithLp.toLp 2 (A.mulVec x.ofLp) + b = affineVecMap A b x := by
      ext j; simp [affineVecMap_apply, Matrix.mulVec, dotProduct]
    simp [affineTransform_apply, affineVecMap_apply, hinner]
  rw [hcomp]
  exact isGloballyLipschitz_iff.mpr ⟨KD * (Kf * KA), hKD.comp (hKf.comp hKA)⟩

private lemma lineCoord_isGloballyLipschitz {d : ℕ} {f : Vec d → Vec d}
    (hfLip : IsGloballyLipschitz f) (a b : Vec d) (i : Fin d) :
    IsGloballyLipschitz (fun t : ℝ ↦ f (t • a + b) i) := by
  obtain ⟨Kf, hKf⟩ := isGloballyLipschitz_iff.mp hfLip
  refine isGloballyLipschitz_iff.mpr ⟨Kf * ‖a‖₊, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
  rw [Real.dist_eq, NNReal.coe_mul, coe_nnNorm]
  have h1 : |f (t₁ • a + b) i - f (t₂ • a + b) i| ≤ ‖f (t₁ • a + b) - f (t₂ • a + b)‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (f (t₁ • a + b) - f (t₂ • a + b)) i
  have h2 := hKf.dist_le_mul (t₁ • a + b) (t₂ • a + b)
  rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs] at h2
  exact h1.trans (h2.trans_eq (by rw [Real.dist_eq]; ring))

/-! ### Non-Polynomial Activation Criteria -/

/-- Every globally Lipschitz non-affine scalar function on $\mathbb{R}$ is non-polynomial. -/
theorem not_isPolynomialFun_of_isGloballyLipschitz_of_not_isAffine1D {σ : ℝ → ℝ}
    (hLip : IsGloballyLipschitz σ) (haff : ¬ IsAffine1D σ) :
    ¬ NeuralNetwork.IsPolynomialFun σ := by
  intro hpoly
  obtain ⟨p, hp⟩ := (NeuralNetwork.isPolynomialFun_iff σ).mp hpoly
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp hLip
  by_cases hdeg : p.natDegree ≤ 1
  · refine haff (isAffine1D_iff.mpr ⟨p.coeff 1, p.coeff 0, fun x ↦ ?_⟩)
    rw [← hp x, p.eval_eq_sum_range' (n := 2) (by omega), Finset.sum_range_succ,
      Finset.sum_range_one]
    simp; ring
  · push Not at hdeg
    let q : Polynomial ℝ := p.derivative
    have hq_deg : 1 ≤ q.natDegree := by
      have hne0 : p ≠ 0 := by rintro rfl; simp at hdeg
      have hq_eq : q.natDegree = p.natDegree - 1 := Polynomial.natDegree_derivative p
      omega
    have hq_bdd : ∀ x : ℝ, |q.eval x| ≤ (K : ℝ) := fun x ↦ by
      have hd : HasDerivAt σ (q.eval x) x := by
        convert p.hasDerivAt x using 1; exact (funext hp).symm
      have hlim : Tendsto (fun t : ℝ ↦ ‖(σ (x + t) - σ x) / t‖) (𝓝[≠] 0) (𝓝 ‖q.eval x‖) := by
        simpa [slope_def_field, div_eq_inv_mul, mul_comm] using
          (hasDerivAt_iff_tendsto_slope_zero.mp hd).norm
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖(σ (x + t) - σ x) / t‖ ≤ (K : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 := hK.dist_le_mul (x + t) x
        rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at h1
        exact (div_le_iff₀ (abs_pos.mpr ht)).mpr h1
      simpa [Real.norm_eq_abs] using tendsto_le_of_eventuallyLE hlim tendsto_const_nhds hev
    let d_q := q.natDegree
    have hlc_pos : 0 < |q.coeff d_q| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr (by
      rintro hq0; rw [hq0, Polynomial.natDegree_zero] at hq_deg; omega))
    let S : ℝ := ∑ i ∈ Finset.range d_q, |q.coeff i|
    let x : ℝ := max 1 (2 * (S + (K : ℝ) + 1) / |q.coeff d_q|)
    have hx1 : 1 ≤ x := le_max_left _ _
    have hx_pos : 0 < x := by linarith
    have hsum_tail : |∑ i ∈ Finset.range d_q, q.coeff i * x ^ i| ≤ S * x ^ (d_q - 1) := by
      calc |∑ i ∈ Finset.range d_q, q.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d_q, |q.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range d_q, |q.coeff i| * x ^ (d_q - 1) := Finset.sum_le_sum fun i hi ↦ by
            rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le i)]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi)))
              (abs_nonneg _)
        _ = S * x ^ (d_q - 1) := by rw [← Finset.sum_mul]
    have hq_eval : q.eval x = q.coeff d_q * x ^ d_q +
        ∑ i ∈ Finset.range d_q, q.coeff i * x ^ i := by
      rw [q.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    have h1 : |q.coeff d_q| * x ^ d_q - S * x ^ (d_q - 1) ≤ |q.eval x| := by
      rw [hq_eval]
      have htri := abs_sub_abs_le_abs_sub (q.coeff d_q * x ^ d_q)
        (-(∑ i ∈ Finset.range d_q, q.coeff i * x ^ i))
      rw [sub_neg_eq_add, abs_mul, abs_neg,
        abs_of_nonneg (pow_nonneg hx_pos.le d_q)] at htri
      linarith
    have h2 : 2 * (S + (K : ℝ) + 1) ≤ |q.coeff d_q| * x :=
      ((div_le_iff₀ hlc_pos).mp (le_max_right _ _)).trans_eq (mul_comm _ _)
    have hpow : x ^ d_q = x * x ^ (d_q - 1) := by
      conv_lhs => rw [show d_q = (d_q - 1) + 1 by omega, pow_succ']
    have h3 : (|q.coeff d_q| * x - S) * x ^ (d_q - 1) =
        |q.coeff d_q| * x ^ d_q - S * x ^ (d_q - 1) := by
      rw [hpow]; ring
    have hpow1 : 1 ≤ x ^ (d_q - 1) := one_le_pow₀ hx1
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := K.coe_nonneg
    have hge : (K : ℝ) + 1 ≤ (|q.coeff d_q| * x - S) * x ^ (d_q - 1) := by
      nlinarith
    linarith [hq_bdd x]

/-- Every leaky-ReLU activation $\sigma_\alpha$ with $\alpha \neq 1$ is non-polynomial. -/
theorem not_isPolynomialFun_leakyRelu {α : ℝ} (hα : α ≠ 1) :
    ¬ NeuralNetwork.IsPolynomialFun (leakyRelu α) := by
  intro hpoly
  obtain ⟨p, hp⟩ := (NeuralNetwork.isPolynomialFun_iff (leakyRelu α)).mp hpoly
  let q : Polynomial ℝ := p - Polynomial.X
  have hq0 : q = 0 := by
    by_contra hq_ne
    let s : Finset ℝ := (Finset.range (q.natDegree + 1)).image Nat.cast
    have hs_sub : s.val ≤ q.roots := by
      rw [Multiset.le_iff_count]
      intro r
      by_cases hr : r ∈ s
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        have hroot : q.eval (k : ℝ) = 0 := by
          simp [q, hp]
        exact (Multiset.nodup_iff_count_le_one.mp (Finset.nodup _) _).trans
          (Nat.one_le_iff_ne_zero.mpr
            ((Multiset.count_pos.mpr ((Polynomial.mem_roots hq_ne).mpr hroot)).ne'))
      · rw [Multiset.count_eq_zero.mpr hr]; exact Nat.zero_le _
    have hle : s.card ≤ q.natDegree :=
      (Multiset.card_le_card hs_sub).trans (Polynomial.card_roots' q)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hle
    omega
  have hm1 := hp (-1)
  rw [sub_eq_zero.mp hq0, Polynomial.eval_X, leakyRelu_of_neg α (by norm_num)] at hm1
  apply hα
  linarith

/-! ### Lemma 7 and Theorem 2, Part 1: Affine-Invariant Control Families -/

/-- **Lemma 7** (`root.tex:643-664`): if
$f_s : \mathbb{R}^d \to \mathbb{R}$ is not globally affine, then there exist
$a, b \in \mathbb{R}^d$ such that $t \mapsto f_s(t a + b)$ is not affine on $\mathbb{R}$. -/
theorem exists_line_not_isAffine1D_of_not_isAffineScalar {d : ℕ} {f_s : Vec d → ℝ}
    (hf : ¬ IsAffineScalar f_s) :
    ∃ a b : Vec d, ¬ IsAffine1D (fun t : ℝ ↦ f_s (t • a + b)) := by
  by_contra! hall
  let h : Vec d → ℝ := fun x ↦ f_s x - f_s 0
  have hh0 : h 0 = 0 := sub_self _
  have h_line : ∀ (a b : Vec d) (t : ℝ), h (t • (a - b) + b) = t * (h a - h b) + h b := by
    intro a b t
    obtain ⟨α, β, hab⟩ := isAffine1D_iff.mp (hall (a - b) b)
    have h0 := hab 0; simp only [zero_smul, zero_add] at h0
    have h1 := hab 1; simp only [one_smul, sub_add_cancel] at h1
    have ht := hab t; dsimp only [h]; rw [ht, h1, h0]; ring
  have h_smul : ∀ (t : ℝ) (a : Vec d), h (t • a) = t * h a := fun t a ↦ by
    simpa [hh0] using h_line a 0 t
  have h_add : ∀ x y : Vec d, h (x + y) = h x + h y := fun x y ↦ by
    have h1 := h_line ((2 : ℝ) • x) ((2 : ℝ) • y) (1 / 2 : ℝ)
    have harg : (1 / 2 : ℝ) • ((2 : ℝ) • x - (2 : ℝ) • y) + (2 : ℝ) • y = x + y := by module
    rw [harg, h_smul 2 x, h_smul 2 y] at h1; linarith
  have h_sum : ∀ (s : Finset (Fin d)) (g : Fin d → Vec d),
      h (∑ i ∈ s, g i) = ∑ i ∈ s, h (g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hh0]
    | @insert i s hi ih => rw [Finset.sum_insert hi, h_add, ih, Finset.sum_insert hi]
  let w : Vec d := WithLp.toLp 2 (fun i : Fin d ↦ h (EuclideanSpace.single i 1))
  refine hf (isAffineScalar_iff.mpr ⟨w, f_s 0, fun x ↦ ?_⟩)
  have hx_expand : x = ∑ i : Fin d, x i • EuclideanSpace.single i 1 := by
    ext j; simp [Pi.single_apply]
  have hhx : h x = inner ℝ w x := by
    conv_lhs => rw [hx_expand]
    rw [h_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_smul]; simp [w]
  dsimp only [h] at hhx; linarith

/-- **Theorem 2, Part 1** (`root.tex:232-235`, `670-683`):
if $f : \mathbb{R}^d \to \mathbb{R}^d$ is globally Lipschitz and nonlinear, then
$\mathcal{H}(\mathcal{F}_{\mathrm{aff}}(f))$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_affineControlFamily {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) {f : Vec d → Vec d}
    (hfLip : IsGloballyLipschitz f) (hfNonlin : IsNonlinear f) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (affineControlFamily f)) := by
  have hFLip : (affineControlFamily f).IsLipschitz := by
    rw [ControlFamily.isLipschitz_iff]
    intro g hg; obtain ⟨D, A, b, rfl⟩ := mem_affineControlFamily_iff.mp hg
    exact affineTransform_isGloballyLipschitz hfLip D A b
  have hFSymm : (affineControlFamily f).IsSymmetric := by
    rw [ControlFamily.isSymmetric_iff]
    intro g hg; obtain ⟨D, A, b, rfl⟩ := mem_affineControlFamily_iff.mp hg
    refine mem_affineControlFamily_iff.mpr ⟨-D, A, b, ?_⟩
    ext x i; simp [affineTransform_apply]
  refine hasCUAP_flowHypothesisSpace_of_dense_span hn hΩ hFLip hFSymm fun K hK g hg δ hδ ↦ ?_
  obtain ⟨i₀, hi₀⟩ := isNonlinear_iff.mp hfNonlin
  obtain ⟨a, b, hline⟩ := exists_line_not_isAffine1D_of_not_isAffineScalar hi₀
  let σ : ℝ → ℝ := fun t ↦ f (t • a + b) i₀
  have hσ_lip := lineCoord_isGloballyLipschitz hfLip a b i₀
  obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
    NeuralNetwork.exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial
      hσ_lip.continuous (not_isPolynomialFun_of_isGloballyLipschitz_of_not_isAffine1D hσ_lip hline)
      hK hg hδ
  let D_k : Fin N → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    Matrix.of fun r c ↦ if c = i₀ then W₂ r k else 0
  let A_k : Fin N → Matrix (Fin d) (Fin d) ℝ := fun k ↦
    Matrix.of fun r c ↦ a r * W₁ k c
  let b_k : Fin N → Vec d := fun k ↦ b₁ k • a + b
  let h : Vec d → Vec d := fun x ↦ ∑ k : Fin N, affineTransform (D_k k) (A_k k) (b_k k) f x
  have hh_mem : h ∈ Submodule.span ℝ (affineControlFamily f) := by
    have hsum_eq : h = ∑ k : Fin N, affineTransform (D_k k) (A_k k) (b_k k) f := by
      ext x i; simp [h]
    rw [hsum_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.subset_span (mem_affineControlFamily_iff.mpr ⟨D_k k, A_k k, b_k k, rfl⟩)
  refine ⟨h, hh_mem, fun x hx ↦ ?_⟩
  have heq : (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realizeEuclidVec
      σ rfl rfl x = h x := by
    rw [NeuralNetwork.ANN.realizeEuclidVec_singleHiddenLayerMulti]
    ext r
    dsimp only [h]
    simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply, Pi.add_apply,
      WithLp.ofLp_sum, Finset.sum_apply, affineTransform_apply, D_k, Matrix.of_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [σ]
    congr 1
    refine congrArg (fun u ↦ f u i₀) ?_
    ext m
    simp [A_k, b_k, Matrix.mulVec, dotProduct, mul_assoc, ← Finset.mul_sum]
    ring
  rw [norm_sub_rev, ← heq]
  exact (happrox x hx).le

/-! ### Lemma 8: One-Dimensional Classification for $\mathcal{F}_1$ and $\mathcal{F}_2$ -/

private noncomputable def bump1D (c y₀ : ℝ) (z : Vec 1) : Vec 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ z 0 + c * Real.relu (z 0 - y₀))

private lemma bump1D_mem_symmReluControlFamily {c : ℝ} (hc : 0 < 1 + c) (y₀ : ℝ) :
    bump1D c y₀ ∈ flowHypothesisSpace (symmReluControlFamily 1) := by
  let b : Vec 1 := EuclideanSpace.single 0 y₀
  have hdet1 : (0 : ℝ) < (1 : Matrix (Fin 1) (Fin 1) ℝ).det := by simp
  have hsub_symm := (linearControlFamily_subset_reluControlFamily 1).trans
    (reluControlFamily_subset_symmReluControlFamily 1)
  let r : ℝ := 1 + c
  have hbase : ∃ Φ₀ ∈ flowHypothesisSpace (symmReluControlFamily 1),
      ∀ w : Vec 1, Φ₀ w 0 = w 0 + c * Real.relu (w 0) := by
    by_cases hr1 : 1 ≤ r
    · refine ⟨flowMap (reluVec 1) (isGloballyLipschitz_reluVec 1) (Real.log r),
        flowMap_mem_flowHypothesisSpace
          (reluControlFamily_subset_symmReluControlFamily 1 (reluVec_mem_reluControlFamily 1))
          (isGloballyLipschitz_reluVec 1) (Real.log_nonneg hr1), fun w ↦ ?_⟩
      rw [flowMap_reluVec]; simp only [PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply]
      by_cases hw : 0 ≤ w 0
      · rw [leakyRelu_of_nonneg _ hw, Real.relu_of_nonneg hw, Real.exp_log hc]; dsimp only [r]; ring
      · push Not at hw
        rw [leakyRelu_of_neg _ hw, Real.relu_of_nonpos hw.le, ← mul_assoc, ← Real.exp_add,
          add_neg_cancel, Real.exp_zero, one_mul, mul_zero, add_zero]
    · push Not at hr1
      refine ⟨flowMap (-reluVec 1) (isGloballyLipschitz_neg (isGloballyLipschitz_reluVec 1))
          (-Real.log r),
        flowMap_mem_flowHypothesisSpace (mem_symmReluControlFamily_iff.mpr (Or.inr (Or.inr rfl)))
          (isGloballyLipschitz_neg (isGloballyLipschitz_reluVec 1))
          (neg_nonneg.mpr (Real.log_nonpos hc.le hr1.le)), fun w ↦ ?_⟩
      rw [flowMap_neg_reluVec]; simp only [PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply]
      by_cases hw : 0 ≤ w 0
      · rw [leakyRelu_of_nonneg _ hw, Real.relu_of_nonneg hw]
        simp only [neg_neg, Real.exp_log hc, r]; ring
      · push Not at hw
        rw [leakyRelu_of_neg _ hw, Real.relu_of_nonpos hw.le, ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul, mul_zero, add_zero]
  obtain ⟨Φ₀, hΦ₀_mem, hΦ₀⟩ := hbase
  have heq : bump1D c y₀ = affineVecMap 1 b ∘ Φ₀ ∘ affineVecMap 1 (-b) := by
    ext z i; fin_cases i
    simp [bump1D, Function.comp_apply, affineVecMap_apply, hΦ₀, b, sub_eq_add_neg]; ring
  rw [heq]
  exact comp_mem_flowHypothesisSpace
    (flowHypothesisSpace_mono hsub_symm (affine_mem_flowHypothesisSpace_linear hdet1 b))
    (comp_mem_flowHypothesisSpace hΦ₀_mem
      (flowHypothesisSpace_mono hsub_symm (affine_mem_flowHypothesisSpace_linear hdet1 (-b))))

private lemma det_fderiv_vec1_eq (g : Vec 1 → Vec 1) (x : Vec 1) :
    (fderiv ℝ g x).det = (fderiv ℝ g x (EuclideanSpace.single 0 1)) 0 := by
  let b := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
  simp [LinearMap.toMatrix_apply, b]

/-- **Lemma 8 (Part 1)** (`root.tex:691-704`): in dimension $d = 1$,
$\mathcal{H}(\mathcal{F}_2)$ has the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R})$. -/
theorem hasCUAP_flowHypothesisSpace_symmReluControlFamily_one {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec 1)} (hΩ : IsCompact Ω) :
    HasCUAP Ω (diffZeroFunSet 1 n) (flowHypothesisSpace (symmReluControlFamily 1)) := by
  rw [hasCUAP_iff]
  intro g₀ hg₀ ε hε
  obtain ⟨Φ, hΦ, rfl⟩ := mem_diffZeroFunSet_iff.mp hg₀
  let e₀ : Vec 1 := EuclideanSpace.single 0 1
  have hx_eq_single : ∀ x : Vec 1, EuclideanSpace.single 0 (x 0) = x := fun x ↦ by
    ext i; fin_cases i; simp
  let φ : ℝ → ℝ := fun t ↦ Φ (EuclideanSpace.single 0 t) 0
  have hΦ_c1 : ContDiff ℝ 1 (Φ : Vec 1 → Vec 1) :=
    (contMDiff_iff_contDiff.mp Φ.contMDiff).of_le (by exact_mod_cast hn)
  have hsingle_cd : ContDiff ℝ ∞ (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
    have heq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) = fun t : ℝ ↦ t • e₀ := by
      ext t i; fin_cases i; simp [e₀]
    rw [heq]; exact contDiff_id.smul contDiff_const
  have hφ_c1 : ContDiff ℝ 1 φ :=
    contDiff_pi.mp ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff.comp
      (hΦ_c1.comp (hsingle_cd.of_le (by decide)))) 0
  have hφ_mono : StrictMono φ := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s) e₀ t := by
      have heq : (fun s : ℝ ↦ EuclideanSpace.single (0 : Fin 1) s) = fun s : ℝ ↦ s • e₀ := by
        ext s i; fin_cases i; simp [e₀]
      rw [heq]; simpa using (hasDerivAt_id t).smul_const e₀
    have hcomp : HasDerivAt φ ((fderiv ℝ (Φ : Vec 1 → Vec 1) (EuclideanSpace.single 0 t) e₀) 0) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
        (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt t
        (((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 1 ↦ ℝ)).hasFDerivAt).comp_hasDerivAt t
            (((hΦ_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
              hline))
    rw [hcomp.deriv, ← det_fderiv_vec1_eq]
    exact (mem_diffZero_iff.mp hΦ) (EuclideanSpace.single 0 t)
  obtain ⟨R₀, hR₀⟩ := hΩ.isBounded.subset_closedBall (0 : Vec 1)
  let R := max R₀ 1
  have hab : -R < R := by linarith [le_max_right R₀ 1]
  have hΩ_Icc : ∀ x ∈ Ω, x 0 ∈ Set.Icc (-R) R := fun x hx ↦ by
    have hxR₀ : ‖x‖ ≤ R₀ := by simpa [dist_eq_norm] using hR₀ hx
    exact abs_le.mp ((abs_apply_le_supVecNorm x 0).trans
      ((supVecNorm_le_norm x).trans (hxR₀.trans (le_max_left _ 1))))
  obtain ⟨M, _, hM⟩ := Real.exists_bound_abs_sub_reluInterp1D_of_contDiffOn hab hφ_c1.contDiffOn
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (M * (R - -R) / (2 * ε))
  let N : ℕ := max N₀ 1
  have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  have herr_interp : ∀ t ∈ Set.Icc (-R) R, |φ t - Real.reluInterp1D (-R) R N φ t| ≤ ε := by
    intro t ht
    refine (hM hN_pos t ht).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : M * (R - -R) / (2 * ε) < (N : ℝ) :=
      hN₀.trans_le (Nat.cast_le.mpr (le_max_left N₀ 1))
    linarith [(div_lt_iff₀ (by positivity)).mp h1]
  let s : ℕ → ℝ := fun k ↦ Real.gridSlope (-R) R N φ k
  let t_k : ℕ → ℝ := fun k ↦ Real.gridKnot (-R) R N k
  have hs_pos : ∀ k : ℕ, 0 < s k := fun k ↦ div_pos
    (sub_pos.mpr (hφ_mono (Real.strictMono_gridKnot hab hN_pos (Nat.lt_succ_self k))))
    (div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN_pos))
  let L₀ : Vec 1 → Vec 1 := affineVecMap (Matrix.diagonal (fun _ ↦ s 0))
    (EuclideanSpace.single 0 (φ (-R) - s 0 * (-R)))
  have hL₀_mem : L₀ ∈ flowHypothesisSpace (symmReluControlFamily 1) := by
    refine flowHypothesisSpace_mono
      ((linearControlFamily_subset_reluControlFamily 1).trans
        (reluControlFamily_subset_symmReluControlFamily 1))
      (affine_mem_flowHypothesisSpace_linear ?_ _)
    simpa [Matrix.det_diagonal] using hs_pos 0
  let step_k : ℕ → Vec 1 → Vec 1 := fun k ↦
    bump1D ((s k - s (k - 1)) / s (k - 1)) (φ (t_k k))
  have hstep_mem : ∀ k : ℕ, step_k k ∈ flowHypothesisSpace (symmReluControlFamily 1) := fun k ↦ by
    refine bump1D_mem_symmReluControlFamily ?_ _
    rw [show 1 + (s k - s (k - 1)) / s (k - 1) = s k / s (k - 1) by
      field_simp [(hs_pos (k - 1)).ne']; ring]
    exact div_pos (hs_pos k) (hs_pos (k - 1))
  let layers : ℕ → List (Vec 1 → Vec 1) :=
    Nat.rec [] fun k prev ↦ if k = 0 then [L₀] else step_k k :: prev
  have hlayers_mem : ∀ m : ℕ,
      composeList (layers m) ∈ flowHypothesisSpace (symmReluControlFamily 1) := by
    intro m
    induction m using Nat.twoStepInduction with
    | zero =>
      have heq : composeList (layers 0) = id := by ext z; simp [layers]
      rw [heq]; exact id_mem_flowHypothesisSpace _
    | one =>
      have heq : composeList (layers 1) = L₀ := by ext z; simp [layers]
      rw [heq]; exact hL₀_mem
    | more m _ ih =>
      have heq : composeList (layers (m + 2)) =
          step_k (m + 1) ∘ composeList (layers (m + 1)) := by ext z; simp [layers]
      rw [heq]; exact comp_mem_flowHypothesisSpace (hstep_mem (m + 1)) ih
  let ψ : ℕ → ℝ → ℝ := fun m x ↦
    φ (-R) + s 0 * (x - -R) + ∑ k ∈ Finset.Ico 1 m, (s k - s (k - 1)) * Real.relu (x - t_k k)
  have hψ_layers : ∀ m : ℕ, 1 ≤ m → m ≤ N →
      (∀ z : Vec 1, composeList (layers m) z 0 = ψ m (z 0)) ∧ Monotone (ψ m) := by
    intro m hm1 hmN
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · refine ⟨fun z ↦ ?_, fun u₁ u₂ hu ↦ ?_⟩
        · simp [layers, L₀, ψ, affineVecMap_apply, Matrix.diagonal_apply]; ring
        · dsimp only [ψ]; simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
          linarith [mul_le_mul_of_nonneg_left hu (hs_pos 0).le]
      · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        obtain ⟨ih_eq, ih_mono⟩ := ih hm_pos (Nat.le_of_succ_le hmN)
        have hmono_t : StrictMono t_k := Real.strictMono_gridKnot hab hN_pos
        set y_m : ℝ := φ (t_k (m' + 1))
        have hy_knot : ψ (m' + 1) (t_k (m' + 1)) = y_m := by
          have hid := Real.reluInterp1D_eq_add_sum_Ico (a := -R) (b := R) hN_pos φ (t_k (m' + 1))
          rw [Real.reluInterp1D_apply_gridKnot hab hN_pos (Nat.le_of_succ_le hmN) φ,
            ← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ m' + 1)
              (Nat.le_of_succ_le hmN)] at hid
          have htail : ∑ k ∈ Finset.Ico (m' + 1) N,
              (s k - s (k - 1)) * Real.relu (t_k (m' + 1) - t_k k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by
              rw [Real.relu_of_nonpos (sub_nonpos.mpr (hmono_t.monotone (Finset.mem_Ico.mp hk).1)),
                mul_zero]
          have ha_le : 0 ≤ t_k (m' + 1) - -R := by
            rw [← Real.gridKnot_zero (-R) R N]
            exact sub_nonneg.mpr (hmono_t.monotone (Nat.zero_le _))
          rw [htail, add_zero, Real.relu_of_nonneg ha_le] at hid
          exact hid.symm
        have h_above : ∀ u : ℝ, t_k (m' + 1) ≤ u →
            ψ (m' + 1) u - y_m = s m' * (u - t_k (m' + 1)) := by
          intro u hu
          rw [← hy_knot]; dsimp only [ψ]
          have hdiff_sum : (∑ k ∈ Finset.Ico 1 (m' + 1),
              (s k - s (k - 1)) * Real.relu (u - t_k k)) -
              ∑ k ∈ Finset.Ico 1 (m' + 1),
                (s k - s (k - 1)) * Real.relu (t_k (m' + 1) - t_k k) =
              (∑ k ∈ Finset.Ico 1 (m' + 1), (s k - s (k - 1))) * (u - t_k (m' + 1)) := by
            rw [← Finset.sum_sub_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have h1 : 0 ≤ t_k (m' + 1) - t_k k :=
              sub_nonneg.mpr (hmono_t.monotone ((Finset.mem_Ico.mp hk).2).le)
            rw [← mul_sub, Real.relu_of_nonneg (by linarith), Real.relu_of_nonneg h1]; ring
          have htel : ∀ r : ℕ, ∑ k ∈ Finset.Ico 1 (r + 1), (s k - s (k - 1)) = s r - s 0 :=
            fun r ↦ by
            induction r with
            | zero => simp
            | succ k ihk => rw [Finset.sum_Ico_succ_top (by omega), ihk]; simp
          rw [htel m'] at hdiff_sum
          linarith
        let B_m : ℝ → ℝ := fun y ↦ y + (s (m' + 1) - s m') / s m' * Real.relu (y - y_m)
        have hstep_B : ∀ u : ℝ, ψ (m' + 2) u = B_m (ψ (m' + 1) u) := by
          intro u
          have hsum_ico : ∑ k ∈ Finset.Ico 1 (m' + 2),
              (s k - s (k - 1)) * Real.relu (u - t_k k) =
              (∑ k ∈ Finset.Ico 1 (m' + 1), (s k - s (k - 1)) * Real.relu (u - t_k k)) +
                (s (m' + 1) - s m') * Real.relu (u - t_k (m' + 1)) := by
            rw [show m' + 2 = (m' + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]; simp
          dsimp only [B_m]
          by_cases hzu : t_k (m' + 1) ≤ u
          · have hy_ge : 0 ≤ ψ (m' + 1) u - y_m := by
              rw [h_above u hzu]; exact mul_nonneg (hs_pos m').le (sub_nonneg.mpr hzu)
            rw [Real.relu_of_nonneg hy_ge, h_above u hzu]
            dsimp only [ψ]
            rw [hsum_ico, Real.relu_of_nonneg (sub_nonneg.mpr hzu),
              ← mul_assoc, div_mul_cancel₀ _ (hs_pos m').ne']
            ring
          · push Not at hzu
            have hy_le : ψ (m' + 1) u - y_m ≤ 0 := by
              rw [← hy_knot]; exact sub_nonpos.mpr (ih_mono hzu.le)
            rw [Real.relu_of_nonpos hy_le, mul_zero, add_zero]
            dsimp only [ψ]
            rw [hsum_ico, Real.relu_of_nonpos (sub_nonpos.mpr hzu.le), mul_zero, add_zero]
        have hBm_mono : Monotone B_m := by
          have hformula : ∀ y : ℝ, B_m y =
              if y ≤ y_m then y else (s (m' + 1) / s m') * y - (s (m' + 1) / s m' - 1) * y_m := by
            intro y; dsimp only [B_m]
            split_ifs with hy
            · rw [Real.relu_of_nonpos (sub_nonpos.mpr hy), mul_zero, add_zero]
            · push Not at hy
              rw [Real.relu_of_nonneg (sub_nonneg.mpr hy.le)]
              field_simp [(hs_pos m').ne']; ring
          intro y₁ y₂ hy₁₂
          rw [hformula y₁, hformula y₂]
          have hratio : 0 < s (m' + 1) / s m' := div_pos (hs_pos (m' + 1)) (hs_pos m')
          split_ifs with h1 h2 h2
          · exact hy₁₂
          · push Not at h2; nlinarith
          · push Not at h1; linarith
          · push Not at h1 h2; nlinarith
        refine ⟨fun z ↦ ?_, fun u₁ u₂ hu ↦ ?_⟩
        · have hlayers_step : layers (m' + 1 + 1) = step_k (m' + 1) :: layers (m' + 1) := rfl
          rw [hlayers_step, composeList_cons]
          dsimp only [step_k, bump1D, WithLp.ofLp_toLp]
          rw [ih_eq z, hstep_B]; rfl
        · rw [hstep_B u₁, hstep_B u₂]; exact hBm_mono (ih_mono hu)
  refine ⟨composeList (layers N), hlayers_mem N, fun x hx ↦ ?_⟩
  have hx_mem := hΩ_Icc x hx
  have hval : composeList (layers N) x 0 = Real.reluInterp1D (-R) R N φ (x 0) := by
    rw [(hψ_layers N hN_pos le_rfl).1 x, Real.reluInterp1D_eq_add_sum_Ico hN_pos φ (x 0)]
    dsimp only [ψ, s, t_k]; rw [Real.relu_of_nonneg (sub_nonneg.mpr hx_mem.1)]
  have hsup : supVecNorm ((Φ : Vec 1 → Vec 1) x - composeList (layers N) x) =
      |φ (x 0) - Real.reluInterp1D (-R) R N φ (x 0)| := by
    have hφx : (Φ : Vec 1 → Vec 1) x 0 = φ (x 0) := by dsimp only [φ]; rw [hx_eq_single]
    refine le_antisymm ?_ ?_
    · rw [supVecNorm_def, pi_norm_le_iff_of_nonneg (abs_nonneg _)]
      intro i; fin_cases i; simp [hval, hφx]
    · simpa [hval, hφx] using
        abs_apply_le_supVecNorm ((Φ : Vec 1 → Vec 1) x - composeList (layers N) x) 0
  rw [hsup]; exact herr_interp (x 0) hx_mem

/-- **Lemma 8 (Part 2)** (`root.tex:691-704`): in dimension $d = 1$,
$\mathcal{H}(\mathcal{F}_1)$ preserves monotonicity and midpoint convexity, and hence fails to have
the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R})$ on any compact set containing two points and
their midpoint. -/
theorem not_hasCUAP_flowHypothesisSpace_reluControlFamily_one {n : ℕ∞ω} {Ω : Set (Vec 1)}
    {a b : ℝ} (hab : a < b)
    (ha : EuclideanSpace.single 0 a ∈ Ω)
    (hb : EuclideanSpace.single 0 b ∈ Ω)
    (hm : EuclideanSpace.single 0 ((a + b) / 2) ∈ Ω) :
    ¬ HasCUAP Ω (diffZeroFunSet 1 n) (flowHypothesisSpace (reluControlFamily 1)) := by
  have hconv : ∀ h ∈ flowHypothesisSpace (reluControlFamily 1),
      Monotone (fun t : ℝ ↦ h (EuclideanSpace.single 0 t) 0) ∧
        ∀ x y : ℝ, h (EuclideanSpace.single 0 ((x + y) / 2)) 0 ≤
          (h (EuclideanSpace.single 0 x) 0 + h (EuclideanSpace.single 0 y) 0) / 2 := by
    intro h hh
    rw [mem_flowHypothesisSpace_iff] at hh
    induction hh with
    | id => exact ⟨fun _ _ hxy ↦ hxy, fun x y ↦ by simp⟩
    | @step f g hfF hfLip τ hτ _ ih =>
      obtain ⟨ih_mono, ih_mid⟩ := ih
      rcases mem_reluControlFamily_iff.mp hfF with hf0 | rfl
      · obtain ⟨A, c, rfl⟩ := mem_linearControlFamily_iff.mp hf0
        have hstep_eq : ∀ u : ℝ,
            (flowMap (affineVecMap A c) hfLip τ ∘ g) (EuclideanSpace.single 0 u) 0 =
              (NormedSpace.exp (τ • A)) 0 0 * g (EuclideanSpace.single 0 u) 0 +
                flowMap (affineVecMap A c) (isGloballyLipschitz_affineVecMap A c)
                  τ 0 0 := fun u ↦ by
          simp only [Function.comp_apply]
          rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap A c), flowMap_affine]
          simp [affineVecMap_apply]
        have hα_pos : 0 < (NormedSpace.exp (τ • A)) 0 0 := by
          have hdet : 0 < (NormedSpace.exp (τ • A)).det := by
            rw [Matrix.det_exp, ← Real.exp_eq_exp_ℝ]; exact Real.exp_pos _
          simpa [Matrix.det_fin_one] using hdet
        refine ⟨fun u v huv ↦ ?_, fun x y ↦ ?_⟩
        · dsimp only; rw [hstep_eq u, hstep_eq v]
          linarith [mul_le_mul_of_nonneg_left (ih_mono huv) hα_pos.le]
        · rw [hstep_eq ((x + y) / 2), hstep_eq x, hstep_eq y]
          linarith [mul_le_mul_of_nonneg_left (ih_mid x y) hα_pos.le]
      · have hstep_eq : ∀ u : ℝ,
            (flowMap (reluVec 1) hfLip τ ∘ g) (EuclideanSpace.single 0 u) 0 =
              max (g (EuclideanSpace.single 0 u) 0)
                (Real.exp τ * g (EuclideanSpace.single 0 u) 0) := fun u ↦ by
          simp only [Function.comp_apply]
          rw [flowMap_congr_proof hfLip (isGloballyLipschitz_reluVec 1), flowMap_reluVec]
          simp only [PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply]
          have hexp_ge : 1 ≤ Real.exp τ := Real.one_le_exp hτ
          by_cases hgu : 0 ≤ g (EuclideanSpace.single 0 u) 0
          · rw [leakyRelu_of_nonneg _ hgu, eq_comm, max_eq_right]; nlinarith
          · push Not at hgu
            rw [leakyRelu_of_neg _ hgu, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
              Real.exp_zero, one_mul, eq_comm, max_eq_left]; nlinarith
        refine ⟨fun u v huv ↦ ?_, fun x y ↦ ?_⟩
        · dsimp only; rw [hstep_eq u, hstep_eq v]
          exact max_le_max (ih_mono huv)
            (mul_le_mul_of_nonneg_left (ih_mono huv) (Real.exp_pos τ).le)
        · rw [hstep_eq ((x + y) / 2), hstep_eq x, hstep_eq y]
          refine max_le ?_ ?_
          · exact (ih_mid x y).trans (div_le_div_of_nonneg_right
              (add_le_add (le_max_left _ _) (le_max_left _ _)) (by norm_num))
          · have h1 : Real.exp τ * g (EuclideanSpace.single 0 ((x + y) / 2)) 0 ≤
                (Real.exp τ * g (EuclideanSpace.single 0 x) 0 +
                  Real.exp τ * g (EuclideanSpace.single 0 y) 0) / 2 := by
              linarith [mul_le_mul_of_nonneg_left (ih_mid x y) (Real.exp_pos τ).le]
            exact h1.trans (div_le_div_of_nonneg_right
              (add_le_add (le_max_right _ _) (le_max_right _ _)) (by norm_num))
  let ψ : ℝ → ℝ := fun t ↦ t - Real.exp (-t)
  have hψ_smooth : ContDiff ℝ ⊤ ψ := by
    dsimp only [ψ]; exact contDiff_id.sub (Real.contDiff_exp.comp contDiff_neg)
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (1 + Real.exp (-t)) t := fun t ↦ by
    have hd := (hasDerivAt_id t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    convert hd using 1
    · rfl
    · ring
  have hψ_mono : StrictMono ψ :=
    strictMono_of_deriv_pos fun t ↦ by rw [(hψ_deriv t).deriv]; linarith [Real.exp_pos (-t)]
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    let t₁ : ℝ := min 0 (y - 1)
    let t₂ : ℝ := max 0 (y + 1)
    have hψ_t₁ : ψ t₁ ≤ y := by
      dsimp only [ψ]; linarith [min_le_right (0 : ℝ) (y - 1), Real.exp_pos (-t₁)]
    have hψ_t₂ : y ≤ ψ t₂ := by
      dsimp only [ψ]
      have hexp1 : Real.exp (-t₂) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left 0 (y + 1)))
      linarith [le_max_right (0 : ℝ) (y + 1)]
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc ((min_le_left 0 _).trans (le_max_left 0 _))
      hψ_smooth.continuous.continuousOn ⟨hψ_t₁, hψ_t₂⟩
    exact ⟨t, ht⟩
  let H_real : ℝ ≃ₜ ℝ := (hψ_mono.orderIsoOfSurjective ψ hψ_surj).toHomeomorph
  have hH_symm_smooth : ContDiff ℝ ⊤ H_real.symm := H_real.contDiff_symm
    (fun t ↦ (hψ_deriv t).hasFDerivAt_equiv (by linarith [Real.exp_pos (-t)])) hψ_smooth
  have hcoord0_smooth : ContDiff ℝ ⊤ (fun x : Vec 1 ↦ x 0) :=
    contDiff_pi.mp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).contDiff.of_le le_top) 0
  have hΦ_toFun_smooth : ContDiff ℝ ⊤
      (fun x : Vec 1 ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ H_real (x 0))) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.of_le le_top).comp
      (contDiff_pi.mpr fun _ ↦ hψ_smooth.comp hcoord0_smooth)
  let Φ : Vec 1 ≃ₘ^n⟮𝓘(ℝ, Vec 1), 𝓘(ℝ, Vec 1)⟯ Vec 1 :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ H_real (x 0))
      invFun := fun y ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ H_real.symm (y 0))
      left_inv := fun x ↦ by ext i; fin_cases i; simp
      right_inv := fun y ↦ by ext i; fin_cases i; simp
      contMDiff_toFun := by
        rw [contMDiff_iff_contDiff]
        exact hΦ_toFun_smooth.of_le le_top
      contMDiff_invFun := by
        rw [contMDiff_iff_contDiff]
        exact (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm.contDiff.of_le
          le_top).comp (contDiff_pi.mpr fun _ ↦ hH_symm_smooth.comp hcoord0_smooth)).of_le
          le_top }
  have hΦ_apply : ∀ x : Vec 1, (Φ : Vec 1 → Vec 1) x 0 = ψ (x 0) := fun _ ↦ rfl
  have hΦ_mem : Φ ∈ DiffZero 1 n := by
    rw [mem_diffZero_iff]
    intro x
    let e₀ : Vec 1 := EuclideanSpace.single 0 1
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • e₀) e₀ (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add x
    have hΦ_c1 : ContDiff ℝ 1 (Φ : Vec 1 → Vec 1) := hΦ_toFun_smooth.of_le le_top
    have hcomp0 : HasDerivAt (fun s : ℝ ↦ (Φ : Vec 1 → Vec 1) (x + s • e₀) 0)
        ((fderiv ℝ (Φ : Vec 1 → Vec 1) (x + (0 : ℝ) • e₀) e₀) 0) (0 : ℝ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
        (0 : Fin 1)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((PiLp.continuousLinearEquiv 2 ℝ
          (fun _ : Fin 1 ↦ ℝ)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
            (((hΦ_c1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt
              (0 : ℝ) hline))
    have hcomp : HasDerivAt (fun s : ℝ ↦ (Φ : Vec 1 → Vec 1) (x + s • e₀) 0)
        ((fderiv ℝ (Φ : Vec 1 → Vec 1) x e₀) 0) (0 : ℝ) := by
      simpa using hcomp0
    have hfn_eq : (fun s : ℝ ↦ (Φ : Vec 1 → Vec 1) (x + s • e₀) 0) =
        fun s : ℝ ↦ ψ (x 0 + s) := by ext s; simp [hΦ_apply, e₀]
    rw [hfn_eq] at hcomp
    have hadd : HasDerivAt (fun s : ℝ ↦ x 0 + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
    have hd_shift : HasDerivAt (fun s : ℝ ↦ ψ (x 0 + s)) (1 + Real.exp (-(x 0))) (0 : ℝ) := by
      convert (hψ_deriv (x 0 + 0)).comp (0 : ℝ) hadd using 1
      · rfl
      · simp
    rw [det_fderiv_vec1_eq, hcomp.unique hd_shift]
    linarith [Real.exp_pos (-(x 0))]
  rw [hasCUAP_iff]
  intro hUAP
  let m : ℝ := (a + b) / 2
  have hgap_pos : 0 < Real.exp (-a / 2) - Real.exp (-b / 2) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  let ε : ℝ := (Real.exp (-a / 2) - Real.exp (-b / 2)) ^ 2 / 8
  have hε_pos : 0 < ε := by positivity
  obtain ⟨h, hh_mem, hclose⟩ := hUAP (Φ : Vec 1 → Vec 1)
    (mem_diffZeroFunSet_iff.mpr ⟨Φ, hΦ_mem, rfl⟩) ε hε_pos
  obtain ⟨_, hmid⟩ := hconv h hh_mem
  have hpt : ∀ t : ℝ, EuclideanSpace.single 0 t ∈ Ω →
      |ψ t - h (EuclideanSpace.single 0 t) 0| ≤ ε := fun t ht ↦ by
    simpa [hΦ_apply] using
      (abs_apply_le_supVecNorm ((Φ : Vec 1 → Vec 1) (EuclideanSpace.single 0 t) - h _) 0).trans
        (hclose _ ht)
  have hconcave : ψ m - (ψ a + ψ b) / 2 = 4 * ε := by
    dsimp only [ψ, m, ε]
    have ha_sq : Real.exp (-a) = Real.exp (-a / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hb_sq : Real.exp (-b) = Real.exp (-b / 2) ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
    have hm_prod : Real.exp (-((a + b) / 2)) = Real.exp (-a / 2) * Real.exp (-b / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [ha_sq, hb_sq, hm_prod]; ring
  have hpta := (abs_le.mp (hpt a ha)).1
  have hptb := (abs_le.mp (hpt b hb)).1
  have hptm := (abs_le.mp (hpt m hm)).2
  dsimp only [m] at hptm hconcave
  linarith [hmid a b]

/-! ### Theorem 3: Universal Approximation of $\mathcal{F}_1$ ($d \ge 2$) and $\mathcal{F}_2$ -/

/-- **Theorem 3 (Part 1)** (`root.tex:252-255`, `708-755`):
for $d \ge 2$, $\mathcal{H}(\mathcal{F}_1)$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_reluControlFamily {d : ℕ} (hd : 2 ≤ d) {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (reluControlFamily d)) := by
  let α₀ : ℝ := 1 / 2
  have hα₀_pos : 0 < α₀ := by norm_num
  let F_NN : ControlFamily d :=
    { f | ∃ (N : ℕ) (s w : Fin N → Vec d) (b : Fin N → ℝ),
      f = fun x ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) x + b i) • s i }
  have hFNN_lip : F_NN.IsLipschitz := by
    rw [ControlFamily.isLipschitz_iff]
    rintro _ ⟨N, s, w, b, rfl⟩
    refine isGloballyLipschitz_sum_fin _ fun i ↦ ?_
    refine isGloballyLipschitz_iff.mpr ⟨‖w i‖₊ * ‖s i‖₊, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    have h1 := (lipschitzWith_leakyRelu hα₀_pos.le).dist_le_mul (inner ℝ (w i) x + b i)
      (inner ℝ (w i) y + b i)
    have hmax : ((max 1 α₀).toNNReal : ℝ) = 1 := by
      rw [Real.coe_toNNReal _ (by positivity)]; exact max_eq_left (by norm_num)
    rw [Real.dist_eq, Real.dist_eq, hmax, one_mul, add_sub_add_right_eq_sub,
      ← inner_sub_right] at h1
    exact (mul_le_mul_of_nonneg_right (h1.trans (abs_real_inner_le_norm (w i) (x - y)))
      (norm_nonneg (s i))).trans_eq (by ring)
  have hFNN_dense : ∀ (K : Set (Vec d)), IsCompact K → ∀ (g : Vec d → Vec d), ContinuousOn g K →
      ∀ δ > 0, ∃ f ∈ F_NN, ∀ x ∈ K, ‖g x - f x‖ ≤ δ := by
    intro K hK g hg δ hδ
    obtain ⟨N, W₁, b₁, W₂, happrox⟩ :=
      NeuralNetwork.exists_singleHiddenLayerMulti_realizeEuclidVec_approx_compact_of_not_polynomial
        (lipschitzWith_leakyRelu hα₀_pos.le).continuous
        (not_isPolynomialFun_leakyRelu (by norm_num : α₀ ≠ 1)) hK hg hδ
    let s : Fin N → Vec d := fun i ↦ WithLp.toLp 2 (fun j : Fin d ↦ W₂ j i)
    let w : Fin N → Vec d := fun i ↦ WithLp.toLp 2 (fun j : Fin d ↦ W₁ i j)
    refine ⟨fun x ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) x + b₁ i) • s i,
      ⟨N, s, w, b₁, rfl⟩, fun x hx ↦ ?_⟩
    have heq : (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realizeEuclidVec
        (leakyRelu α₀) rfl rfl x = ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) x + b₁ i) • s i := by
      rw [NeuralNetwork.ANN.realizeEuclidVec_singleHiddenLayerMulti]
      ext j
      simp only [Matrix.mulVec, dotProduct, NeuralNetwork.multidimAct_apply, Pi.add_apply,
        WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have harg : (∑ c : Fin d, W₁ i c * x.ofLp c) = inner ℝ (w i) x := by
        simp only [w, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun c _ ↦ mul_comm _ _
      rw [harg, mul_comm]
    dsimp only; rw [norm_sub_rev, ← heq]; exact (happrox x hx).le
  refine hasCUAP_flowHypothesisSpace_of_flow_approx hΩ
    (hasCUAP_flowHypothesisSpace_of_dense hn hΩ hFNN_lip hFNN_dense)
    fun f hfFNN hfLip τ hτ K' hK' δ hδ ↦ ?_
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact ⟨id, id_mem_flowHypothesisSpace _, fun x _ ↦ by simp [flowMap_zero, hδ.le]⟩
  obtain ⟨N, s, w, b, rfl⟩ := hfFNN
  let m : ℕ := N * d
  let v : Fin m → Vec d → Vec d := fun p x ↦
    let q := finProdFinEquiv.symm p
    (s q.1 q.2 * leakyRelu α₀ (inner ℝ (w q.1) x + b q.1)) • EuclideanSpace.single q.2 1
  have hv_sum : ∀ x : Vec d, ∑ p : Fin m, v p x =
      ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) x + b i) • s i := by
    intro x
    dsimp only [m]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext r
    simp only [v, Equiv.symm_apply_apply]
    simp [WithLp.ofLp_sum, Pi.single_apply, mul_comm]
  let termL : Fin m → ℝ := fun p ↦
    |s (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2| * ‖w (finProdFinEquiv.symm p).1‖
  let L : ℝ := 1 + ∑ p : Fin m, termL p
  have hL_pos : 0 < L := by
    linarith [show 0 ≤ ∑ p : Fin m, termL p from Finset.sum_nonneg fun p _ ↦ by positivity]
  have hv_lip : ∀ p : Fin m, LipschitzWith L.toNNReal (v p) := by
    intro p
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL_pos.le]
    set q := finProdFinEquiv.symm p
    have hsub : v p x - v p y =
        (s q.1 q.2 * (leakyRelu α₀ (inner ℝ (w q.1) x + b q.1) -
          leakyRelu α₀ (inner ℝ (w q.1) y + b q.1))) • EuclideanSpace.single q.2 1 := by
      dsimp only [v, q]; rw [← sub_smul]; ring_nf
    rw [hsub, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_mul]
    have h1 := (lipschitzWith_leakyRelu hα₀_pos.le).dist_le_mul (inner ℝ (w q.1) x + b q.1)
      (inner ℝ (w q.1) y + b q.1)
    have hmax : ((max 1 α₀).toNNReal : ℝ) = 1 := by
      rw [Real.coe_toNNReal _ (by positivity)]; exact max_eq_left (by norm_num)
    rw [Real.dist_eq, Real.dist_eq, hmax, one_mul, add_sub_add_right_eq_sub,
      ← inner_sub_right] at h1
    have hle_L : termL p ≤ L := by
      linarith [Finset.single_le_sum (f := termL) (fun _ _ ↦ by positivity) (Finset.mem_univ p)]
    calc |s q.1 q.2| * |leakyRelu α₀ (inner ℝ (w q.1) x + b q.1) -
            leakyRelu α₀ (inner ℝ (w q.1) y + b q.1)|
        ≤ |s q.1 q.2| * (‖w q.1‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (abs_real_inner_le_norm (w q.1) (x - y)))
            (abs_nonneg _)
      _ = termL p * ‖x - y‖ := by dsimp [termL, q]; ring
      _ ≤ L * ‖x - y‖ := mul_le_mul_of_nonneg_right hle_L (norm_nonneg _)
  let V := PiecewiseConstVectorField.ofAutonomous v hτ_pos.le
  obtain ⟨N₁, _, hsplit⟩ := splitting_method_convergence hτ_pos.le hL_pos V
    (fun _ _ p ↦ by simpa [V] using hv_lip p) (hΩ := hK') (half_pos hδ)
  let termM : Fin m → ℝ := fun p ↦
    |s (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 *
      w (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2|
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (τ * ∑ p : Fin m, termM p)
  let n_step : ℕ := max N₁ (max N₂ 1)
  have hn_pos : 0 < n_step :=
    lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
  have hn_real : (0 : ℝ) < (n_step : ℝ) := Nat.cast_pos.mpr hn_pos
  let Δt : ℝ := τ / (n_step : ℝ)
  have hΔt_pos : 0 < Δt := div_pos hτ_pos hn_real
  let T_sub : Fin m → Vec d → Vec d := fun p ↦
    let q := finProdFinEquiv.symm p
    twoPiecewiseLinear q.2 (w q.1) (Δt * s q.1 q.2) (b q.1) α₀
  have hT_eq : ∀ (p : Fin m) (y : Vec d), y + Δt • v p y = T_sub p y := fun p y ↦ by
    ext r; dsimp only [v, T_sub]
    set q := finProdFinEquiv.symm p
    by_cases hrq : r = q.2
    · subst hrq; simp [mul_assoc]
    · simp [hrq]
  have hT_mem : ∀ (p : Fin m) (M_comp : Set (Vec d)), IsCompact M_comp →
      ∃ Φ_p ∈ flowHypothesisSpace (reluControlFamily d), ∀ y ∈ M_comp, Φ_p y = T_sub p y := by
    intro p M_comp hM_comp
    set q := finProdFinEquiv.symm p
    refine twoPiecewiseLinear_approx_reluControlFamily hd q.2 (w q.1) (Δt * s q.1 q.2) (b q.1)
      α₀ hα₀_pos ?_ hM_comp
    rw [show max (1 : ℝ) α₀ = 1 from max_eq_left (by norm_num), one_mul, mul_assoc, abs_mul,
      abs_of_pos hΔt_pos]
    have hle_M : termM p ≤ ∑ r : Fin m, termM r :=
      Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ p)
    have hN₂_lt : τ * ∑ r : Fin m, termM r < (n_step : ℝ) :=
      hN₂.trans_le (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _)))
    dsimp only [Δt, termM, q]; rw [div_mul_eq_mul_div, div_lt_iff₀ hn_real]
    nlinarith [mul_le_mul_of_nonneg_left hle_M hτ_pos.le]
  let oneStepList : List (Vec d → Vec d) := (List.finRange m).reverse.map T_sub
  have honeStep_eq : ∀ y : Vec d, composeList oneStepList y = splitStep (fun p _ ↦ v p) Δt 0 y := by
    intro y; rw [splitStep_def]
    suffices hfold : ∀ (l : List (Fin m)) (z : Vec d),
        composeList (l.reverse.map T_sub) z = l.foldl (fun u p ↦ u + Δt • v p u) z from
      hfold (List.finRange m) y
    intro l
    induction l with
    | nil => intro z; simp
    | cons p tl ih =>
      intro z
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        composeList_append', composeList_cons, composeList_nil, List.foldl_cons]
      rw [ih, hT_eq]
  let allSubsteps : List (Vec d → Vec d) := List.flatten (List.replicate n_step oneStepList)
  have hallSub_eq : ∀ y : Vec d,
      composeList allSubsteps y = splitIterate (fun p _ ↦ v p) Δt n_step y := by
    intro y
    have haux : ∀ k : ℕ, composeList (List.flatten (List.replicate k oneStepList)) y =
        splitIterate (fun p _ ↦ v p) Δt k y := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        simp only [List.replicate_succ, List.flatten_cons, splitIterate_succ,
          composeList_append', ih, honeStep_eq, splitStep_def]
    exact haux n_step
  have hsub_approx : ∀ φ_sub ∈ allSubsteps, Continuous φ_sub ∧
      ∀ (M_comp : Set (Vec d)), IsCompact M_comp → ∀ η > 0,
        ∃ ψ_sub ∈ flowHypothesisSpace (reluControlFamily d),
          ∀ y ∈ M_comp, ‖φ_sub y - ψ_sub y‖ ≤ η := by
    intro φ_sub hmem_sub
    obtain ⟨l, hl, hφ_l⟩ := List.mem_flatten.mp hmem_sub
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hφ_l
    set q := finProdFinEquiv.symm p
    refine ⟨continuous_twoPiecewiseLinear q.2 (w q.1) (Δt * s q.1 q.2) (b q.1) α₀ hα₀_pos.le,
      fun M_comp hM_comp η hη ↦ ?_⟩
    obtain ⟨Φ_p, hΦ_mem, hΦ_eq⟩ := hT_mem p M_comp hM_comp
    exact ⟨Φ_p, hΦ_mem, fun y hy ↦ by rw [hΦ_eq y hy, sub_self, norm_zero]; exact hη.le⟩
  obtain ⟨ψ, hψ_mem, hψ_err⟩ :=
    approx_composeList_in_flowHypothesisSpace allSubsteps hsub_approx (hK := hK') (half_pos hδ)
  refine ⟨ψ, hψ_mem, fun x hx ↦ ?_⟩
  have h1 : ‖flowMap (fun y ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) y + b i) • s i) hfLip τ x -
      splitIterate (fun p _ ↦ v p) Δt n_step x‖ ≤ δ / 2 := by
    have heq_V := PiecewiseConstVectorField.exactSol_ofAutonomous v hτ_pos.le
      (fun _ _ ↦ isGloballyLipschitz_sum_fin _ fun p ↦
        isGloballyLipschitz_iff.mpr ⟨_, by simpa [V] using hv_lip p⟩)
      (by simpa [hv_sum] using hfLip) x
    have hfun : (fun y ↦ ∑ p : Fin m, v p y) =
        fun y ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) y + b i) • s i := funext hv_sum
    have hconv_flow : ∀ (hfLip' : IsGloballyLipschitz
          (fun y ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) y + b i) • s i)),
        flowMap (fun y ↦ ∑ i : Fin N, leakyRelu α₀ (inner ℝ (w i) y + b i) • s i) hfLip' τ x =
        flowMap (fun y ↦ ∑ p : Fin m, v p y)
          (isGloballyLipschitz_sum_fin _ fun p ↦
            isGloballyLipschitz_iff.mpr ⟨_, hv_lip p⟩) τ x := by
      rw [← hfun]
      intro hfLip'
      exact flowMap_congr_proof hfLip' _ τ x
    rw [hconv_flow hfLip, ← heq_V]
    have hsplit' := hsplit n_step (le_max_left _ _) x hx
    dsimp only [V, Δt] at hsplit'
    rw [PiecewiseConstVectorField.ofAutonomous_field] at hsplit'
    exact hsplit'
  have h2 : ‖splitIterate (fun p _ ↦ v p) Δt n_step x - ψ x‖ ≤ δ / 2 := by
    rw [← hallSub_eq]; exact hψ_err x hx
  rw [← sub_add_sub_cancel (flowMap _ hfLip τ x)
    (splitIterate (fun p _ ↦ v p) Δt n_step x) (ψ x)]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves δ))

/-- **Theorem 3 (Part 2)** (`root.tex:252-255`): for every dimension
$d \ge 0$, $\mathcal{H}(\mathcal{F}_2)$ has the $C(\Omega)$-UAP for
$\mathrm{Diff}_0(\mathbb{R}^d)$. -/
theorem hasCUAP_flowHypothesisSpace_symmReluControlFamily {d : ℕ} {n : ℕ∞ω} (hn : 1 ≤ n)
    {Ω : Set (Vec d)} (hΩ : IsCompact Ω) :
    HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (symmReluControlFamily d)) := by
  rcases d with _ | _ | d
  · exact hasCUAP_subsingleton _
  · exact hasCUAP_flowHypothesisSpace_symmReluControlFamily_one hn hΩ
  · rw [hasCUAP_iff]
    intro g₀ hg₀ ε hε
    obtain ⟨h, hh_mem, hh_err⟩ :=
      hasCUAP_iff.mp (hasCUAP_flowHypothesisSpace_reluControlFamily (by omega : 2 ≤ d + 2) hn hΩ)
        g₀ hg₀ ε hε
    exact ⟨h, flowHypothesisSpace_mono (reluControlFamily_subset_symmReluControlFamily (d + 2))
      hh_mem, hh_err⟩

/-- **Theorem 3 (Part 3)** (`root.tex:252-255`): for $d \ge 1$,
$\mathcal{H}(\mathcal{F}_1)$ has the $C(\Omega)$-UAP for $\mathrm{Diff}_0(\mathbb{R}^d)$ on all
compact sets $\Omega \subset \mathbb{R}^d$ if and only if $d \ge 2$. -/
theorem hasCUAP_flowHypothesisSpace_reluControlFamily_iff_two_le {d : ℕ} (hd1 : 1 ≤ d)
    {n : ℕ∞ω} (hn : 1 ≤ n) :
    (∀ (Ω : Set (Vec d)), IsCompact Ω →
      HasCUAP Ω (diffZeroFunSet d n) (flowHypothesisSpace (reluControlFamily d))) ↔ 2 ≤ d := by
  refine ⟨fun hall ↦ ?_, fun hd Ω hΩ ↦ hasCUAP_flowHypothesisSpace_reluControlFamily hd hn hΩ⟩
  by_contra hlt2
  have hd_eq : d = 1 := by omega
  subst hd_eq
  let Ω : Set (Vec 1) := Metric.closedBall 0 1
  have hmem : ∀ r : ℝ, |r| ≤ 1 → EuclideanSpace.single (0 : Fin 1) r ∈ Ω := fun r hr ↦ by
    simp [Ω, Metric.mem_closedBall, dist_eq_norm, hr]
  exact not_hasCUAP_flowHypothesisSpace_reluControlFamily_one (by norm_num : (-1 : ℝ) < 1)
    (hmem (-1) (by norm_num)) (hmem 1 (by norm_num))
    (hmem (((-1 : ℝ) + 1) / 2) (by norm_num)) (hall Ω (isCompact_closedBall 0 1))


end Papers.arxiv_2312_12903
