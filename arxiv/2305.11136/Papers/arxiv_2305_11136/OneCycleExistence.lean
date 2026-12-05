module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
   Zhanybai T. Zhusubaliyev, "Design of the Impulsive Goodwin's Oscillator: A Case Study",
   arXiv:2305.11136 (v1), https://arxiv.org/abs/2305.11136, DOI:
   https://doi.org/10.1016/j.ifacol.2023.10.368. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11136.FixedPoint

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Function $\nu(z) = z \mu(z)$ and Unique Positive 1-Cycle Existence (Proposition 1)

This module formalizes the auxiliary function $\nu(z) = z \mu(z) = z / (\mathrm{e}^{-z} - 1)$
from Section III-C (proving its strict negativity, strict decrease, strict concavity, and negative
first and second divided differences on $(-\infty, 0)$) and completes the proof of Proposition 1
(Section II-B) on the strict decrease of $T \mapsto C(\mathrm{e}^{-T A} - I)^{-1} B$ and the
existence and uniqueness of the positive 1-cycle fixed point $X = Q(X)$ of Medvedev, Proskurnikov,
and Zhusubaliyev (`arXiv:2305.11136v1`).

## Main declarations

- `Papers.arxiv_2305_11136.nuAux`,
  `Papers.arxiv_2305_11136.nuAux_neg_of_neg`,
  `Papers.arxiv_2305_11136.deriv_nuAux_neg_of_neg`,
  `Papers.arxiv_2305_11136.deriv_deriv_nuAux_neg_of_neg`,
  `Papers.arxiv_2305_11136.divDiff1_nuAux_neg`,
  `Papers.arxiv_2305_11136.divDiff2_nuAux_neg`:
  the auxiliary function $\nu(z) = z \mu(z) = z / (\mathrm{e}^{-z} - 1)$ and its strict negativity,
  strict decrease, and strict concavity on $(-\infty, 0)$.
- `Papers.arxiv_2305_11136.unitOutputGain`,
  `Papers.arxiv_2305_11136.unitOutputGain_strictAntiOn`,
  `Papers.arxiv_2305_11136.existsUnique_positive_oneCycle_fixedPoint`:
  **Proposition 1**, proving strict decrease of
  $T \mapsto C(\mathrm{e}^{-T A} - I)^{-1} B$ and existence and uniqueness of the positive
  1-cycle fixed point $X = Q(X)$.
-/

@[expose] public section

namespace Papers.arxiv_2305_11136

open Matrix NormedSpace Filter Topology

/-! ### Section III-C & II-B: The Function $\nu(z) = z \mu(z)$ and Monotonicity -/

/-- The auxiliary function $\nu(z) \triangleq z \mu(z) = \frac{z}{\mathrm{e}^{-z} - 1}$
(Section III-C, Proof of Proposition 3, line 444). -/
noncomputable def nuAux (z : ℝ) : ℝ :=
  z * muAux z

theorem nuAux_def (z : ℝ) : nuAux z = z * muAux z :=
  rfl

/-- Explicit quotient form $\nu(z) = \frac{z}{\mathrm{e}^{-z} - 1}$. -/
theorem nuAux_eq_div (z : ℝ) : nuAux z = z / (Real.exp (-z) - 1) := by
  rw [nuAux, muAux_def, mul_one_div]

/-- For $z < 0$, $\nu(z) < 0$ (Proof of Proposition 3, line 446). -/
theorem nuAux_neg_of_neg {z : ℝ} (hz : z < 0) : nuAux z < 0 :=
  mul_neg_of_neg_of_pos hz (muAux_pos_of_neg hz)

/-- Key exponential inequality for $z \neq 0$: $(z + 1) \mathrm{e}^{-z} < 1$. -/
private lemma add_one_mul_exp_neg_lt_one {z : ℝ} (hz : z ≠ 0) :
    (z + 1) * Real.exp (-z) < 1 := by
  have h1 : z + 1 < Real.exp z := Real.add_one_lt_exp hz
  have h2 : (z + 1) * Real.exp (-z) < Real.exp z * Real.exp (-z) :=
    mul_lt_mul_of_pos_right h1 (Real.exp_pos (-z))
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2

/-- Exact derivative of $\nu$ at $z \neq 0$:
$$\nu'(z) = \frac{(1 + z) \mathrm{e}^{-z} - 1}{(\mathrm{e}^{-z} - 1)^2}.$$ -/
theorem hasDerivAt_nuAux {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt nuAux (((1 + z) * Real.exp (-z) - 1) / (Real.exp (-z) - 1) ^ 2) z := by
  have hne : Real.exp (-z) - 1 ≠ 0 := by simp [sub_ne_zero, hz]
  have hden : HasDerivAt (fun x ↦ Real.exp (-x) - 1) (-Real.exp (-z)) z := by
    simpa using ((hasDerivAt_id' z).neg.exp).sub_const 1
  have hdiv := (hasDerivAt_id' z).div hden hne
  have hval : (1 * (Real.exp (-z) - 1) - z * -Real.exp (-z)) / (Real.exp (-z) - 1) ^ 2 =
      ((1 + z) * Real.exp (-z) - 1) / (Real.exp (-z) - 1) ^ 2 := by ring
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq (Eventually.of_forall nuAux_eq_div)

/-- For $z < 0$, $\nu'(z) < 0$, so $\nu$ is strictly decreasing on $(-\infty, 0)$
(Proof of Proposition 3, line 446). -/
theorem deriv_nuAux_neg_of_neg {z : ℝ} (hz : z < 0) : deriv nuAux z < 0 := by
  rw [(hasDerivAt_nuAux hz.ne).deriv]
  have hnum : (1 + z) * Real.exp (-z) - 1 < 0 := by
    have h := add_one_mul_exp_neg_lt_one hz.ne
    linarith
  have hden : 0 < (Real.exp (-z) - 1) ^ 2 :=
    sq_pos_of_ne_zero (by simp [sub_ne_zero, hz.ne])
  exact div_neg_of_neg_of_pos hnum hden

/-- For $z < 0$, $(z + 2) \mathrm{e}^{-z} + (z - 2) < 0$. -/
private lemma nuAux_secondDeriv_num_neg {z : ℝ} (hz : z < 0) :
    (z + 2) * Real.exp (-z) + (z - 2) < 0 := by
  let g : ℝ → ℝ := fun x ↦ (x + 2) * Real.exp (-x) + (x - 2)
  have hg_deriv (x : ℝ) : HasDerivAt g (1 - (x + 1) * Real.exp (-x)) x := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x + 2) 1 x := (hasDerivAt_id' x).add_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id' x).neg.exp
    have h3 : HasDerivAt (fun x : ℝ ↦ x - 2) 1 x := (hasDerivAt_id' x).sub_const 2
    convert (h1.mul h2).add h3 using 1
    ring
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope g hz
    hg_diff.continuous.continuousOn hg_diff.differentiableOn
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, (hg_deriv ζ).deriv] at hslope
  have hζ_ne : ζ ≠ 0 := hζ.2.ne
  have hderiv_pos : 0 < 1 - (ζ + 1) * Real.exp (-ζ) :=
    sub_pos.mpr (add_one_mul_exp_neg_lt_one hζ_ne)
  have hdiv_pos : 0 < (0 - g z) / (0 - z) := by
    rw [← hslope]
    exact hderiv_pos
  have hneg_z : 0 < 0 - z := sub_pos.mpr hz
  have hsub_pos : 0 < 0 - g z := (div_pos_iff_of_pos_right hneg_z).mp hdiv_pos
  change g z < 0
  linarith

/-- Exact second derivative of $\nu$ at $z \neq 0$:
$$\nu''(z) = \frac{\mathrm{e}^{-z}((z + 2)\mathrm{e}^{-z} + (z - 2))}{(\mathrm{e}^{-z} - 1)^3}.$$ -/
theorem hasDerivAt_deriv_nuAux {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (deriv nuAux)
      (Real.exp (-z) * ((z + 2) * Real.exp (-z) + (z - 2)) / (Real.exp (-z) - 1) ^ 3) z := by
  have hne : Real.exp (-z) - 1 ≠ 0 := by simp [sub_ne_zero, hz]
  have hne_sq : (Real.exp (-z) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hne
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-z)) z := by
    simpa using (hasDerivAt_id' z).neg.exp
  have hnum : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.exp (-x) - 1)
      (1 * Real.exp (-z) + (1 + z) * (-Real.exp (-z))) z := by
    simpa using (((hasDerivAt_id' z).const_add 1).mul hexp).sub_const 1
  have hden : HasDerivAt (fun x : ℝ ↦ (Real.exp (-x) - 1) ^ 2)
      (2 * (Real.exp (-z) - 1) ^ (2 - 1) * (-Real.exp (-z))) z :=
    (hexp.sub_const 1).pow 2
  have hd1 := hnum.div hden hne_sq
  have hval : ((1 * Real.exp (-z) + (1 + z) * -Real.exp (-z)) * (Real.exp (-z) - 1) ^ 2 -
      ((1 + z) * Real.exp (-z) - 1) *
        (2 * (Real.exp (-z) - 1) ^ (2 - 1) * -Real.exp (-z))) /
      ((Real.exp (-z) - 1) ^ 2) ^ 2 =
      Real.exp (-z) * ((z + 2) * Real.exp (-z) + (z - 2)) / (Real.exp (-z) - 1) ^ 3 := by
    have hpow : ((Real.exp (-z) - 1) ^ 2) ^ 2 =
        (Real.exp (-z) - 1) * (Real.exp (-z) - 1) ^ 3 := by ring
    have hpow1 : (Real.exp (-z) - 1) ^ (2 - 1) = Real.exp (-z) - 1 := pow_one _
    rw [hpow, hpow1]
    field_simp
    ring
  rw [hval] at hd1
  refine hd1.congr_of_eventuallyEq ?_
  filter_upwards [compl_singleton_mem_nhds hz] with x hx
  exact (hasDerivAt_nuAux hx).deriv

/-- For $z < 0$, $\nu''(z) < 0$, so $\nu$ is strictly concave on $(-\infty, 0)$
(Proof of Proposition 3, line 446). -/
theorem deriv_deriv_nuAux_neg_of_neg {z : ℝ} (hz : z < 0) :
    deriv (deriv nuAux) z < 0 := by
  rw [(hasDerivAt_deriv_nuAux hz.ne).deriv]
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  have hnum : (z + 2) * Real.exp (-z) + (z - 2) < 0 := nuAux_secondDeriv_num_neg hz
  have hden : 0 < (Real.exp (-z) - 1) ^ 3 :=
    pow_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr hz))) 3
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hexp hnum) hden

/-- For distinct $z_1, z_2 < 0$, the first divided difference $\nu[z_1, z_2]$ is strictly negative
(Proof of Proposition 3, line 446). -/
theorem divDiff1_nuAux_neg {z₁ z₂ : ℝ} (h₁₂ : z₁ ≠ z₂) (hz₁ : z₁ < 0) (hz₂ : z₂ < 0) :
    divDiff1 nuAux z₁ z₂ < 0 := by
  have hdiff_on (a b : ℝ) (hb : b < 0) :
      DifferentiableOn ℝ nuAux (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_nuAux (hx.2.trans_lt hb).ne).differentiableAt.differentiableWithinAt
  rcases lt_or_gt_of_ne h₁₂ with hlt | hgt
  · obtain ⟨ζ, hζ, heq⟩ := exists_deriv_eq_divDiff1 hlt
      (hdiff_on z₁ z₂ hz₂).continuousOn ((hdiff_on z₁ z₂ hz₂).mono Set.Ioo_subset_Icc_self)
    rw [heq]
    exact deriv_nuAux_neg_of_neg (hζ.2.trans hz₂)
  · rw [divDiff1_comm]
    obtain ⟨ζ, hζ, heq⟩ := exists_deriv_eq_divDiff1 hgt
      (hdiff_on z₂ z₁ hz₁).continuousOn ((hdiff_on z₂ z₁ hz₁).mono Set.Ioo_subset_Icc_self)
    rw [heq]
    exact deriv_nuAux_neg_of_neg (hζ.2.trans hz₁)

/-- For pairwise distinct $z_1, z_2, z_3 < 0$, the second divided difference
$\nu[z_1, z_2, z_3]$ is strictly negative (Proof of Proposition 3, line 446). -/
theorem divDiff2_nuAux_neg {z₁ z₂ z₃ : ℝ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (hz₁ : z₁ < 0) (hz₂ : z₂ < 0) (hz₃ : z₃ < 0) :
    divDiff2 nuAux z₁ z₂ z₃ < 0 := by
  have horder (u v w : ℝ) (huv : u < v) (hvw : v < w) (hw : w < 0) :
      divDiff2 nuAux u v w < 0 := by
    have hdiff : DifferentiableOn ℝ nuAux (Set.Icc u w) := fun x hx ↦
      (hasDerivAt_nuAux (hx.2.trans_lt hw).ne).differentiableAt.differentiableWithinAt
    have hd_diff : DifferentiableOn ℝ (deriv nuAux) (Set.Icc u w) := fun x hx ↦
      (hasDerivAt_deriv_nuAux (hx.2.trans_lt hw).ne).differentiableAt.differentiableWithinAt
    obtain ⟨ζ, hζ, heq⟩ := exists_deriv_deriv_eq_divDiff2_of_lt huv hvw hdiff
      hd_diff.continuousOn (hd_diff.mono Set.Ioo_subset_Icc_self)
    rw [heq]
    have h2 : deriv (deriv nuAux) ζ < 0 := deriv_deriv_nuAux_neg_of_neg (hζ.2.trans hw)
    linarith
  rcases lt_or_gt_of_ne h₁₂ with h01 | h10
  · rcases lt_or_gt_of_ne h₂₃ with h12 | h21
    · exact horder z₁ z₂ z₃ h01 h12 hz₃
    · rcases lt_or_gt_of_ne h₁₃ with h02 | h20
      · rw [← divDiff2_swap₁₂ nuAux h₁₂ h₁₃ h₂₃]
        exact horder z₁ z₃ z₂ h02 h21 hz₂
      · have hperm : divDiff2 nuAux z₃ z₁ z₂ = divDiff2 nuAux z₁ z₂ z₃ := by
          rw [divDiff2_swap₀₁ nuAux h₁₃ h₁₂ h₂₃.symm,
            divDiff2_swap₁₂ nuAux h₁₂ h₁₃ h₂₃]
        rw [← hperm]
        exact horder z₃ z₁ z₂ h20 h01 hz₂
  · rcases lt_or_gt_of_ne h₁₃ with h02 | h20
    · rw [← divDiff2_swap₀₁ nuAux h₁₂ h₁₃ h₂₃]
      exact horder z₂ z₁ z₃ h10 h02 hz₃
    · rcases lt_or_gt_of_ne h₂₃ with h12 | h21
      · have hperm : divDiff2 nuAux z₂ z₃ z₁ = divDiff2 nuAux z₁ z₂ z₃ := by
          rw [divDiff2_swap₁₂ nuAux h₁₂.symm h₂₃ h₁₃,
            divDiff2_swap₀₁ nuAux h₁₂ h₁₃ h₂₃]
        rw [← hperm]
        exact horder z₂ z₃ z₁ h12 h20 hz₁
      · rw [← divDiff2_swap₀₂ nuAux z₁ z₂ z₃]
        exact horder z₃ z₂ z₁ h21 h10 hz₁

/-! ### Section II-B: Proposition 1, Existence and Uniqueness of the Positive 1-Cycle -/

/-- The unit-impulse output gain function
$$H(T) \triangleq C (\mathrm{e}^{-T A} - I)^{-1} B = g_1 g_2 T^2 \mu[-a_1 T, -a_2 T, -a_3 T]$$
appearing in the scalar 1-cycle equation $z = C(\mathrm{e}^{-A \Phi(z)} - I)^{-1} B F(z)$
of Proposition 1 (lines 204–207). -/
noncomputable def unitOutputGain (a₁ a₂ a₃ g₁ g₂ T : ℝ) : ℝ :=
  outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T 1)

theorem unitOutputGain_def (a₁ a₂ a₃ g₁ g₂ T : ℝ) :
    unitOutputGain a₁ a₂ a₃ g₁ g₂ T = outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T 1) :=
  rfl

/-- Compatibility between `fixedPointVec` output and `unitOutputGain`:
$C X(T, \lambda) = \lambda H(T)$. -/
theorem outputCoord_fixedPointVec_eq_mul_unitOutputGain (a₁ a₂ a₃ g₁ g₂ T lam : ℝ) :
    outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ T lam) =
      lam * unitOutputGain a₁ a₂ a₃ g₁ g₂ T := by
  change lam * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) =
    lam * (1 * g₁ * g₂ * T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T))
  ring

/-- For pairwise distinct $a_1, a_2, a_3 > 0$, $g_1, g_2 > 0$, and $T > 0$,
`unitOutputGain a₁ a₂ a₃ g₁ g₂ T > 0`. -/
theorem unitOutputGain_pos {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    0 < unitOutputGain a₁ a₂ a₃ g₁ g₂ T :=
  (fixedPointVec_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hT zero_lt_one).2.2

/-- Time derivative of $t \mapsto \mu(z t)$ at $T \neq 0$ for $z \neq 0$:
$$\frac{d}{dt}\Big|_{t = T} \mu(z t) = T^{-1} (1 + \mu(z T)) \nu(z T).$$ -/
private lemma hasDerivAt_muAux_mul_const {z T : ℝ} (hz : z ≠ 0) (hT : T ≠ 0) :
    HasDerivAt (fun t ↦ muAux (z * t)) (T⁻¹ * (1 + muAux (z * T)) * nuAux (z * T)) T := by
  have hzT : z * T ≠ 0 := mul_ne_zero hz hT
  have hne : Real.exp (-(z * T)) - 1 ≠ 0 := by simp [sub_ne_zero, hzT]
  have hden : HasDerivAt (fun t : ℝ ↦ Real.exp (-(z * t)) - 1)
      (-z * Real.exp (-(z * T))) T := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -(z * t)) (-z) T := by
      convert ((hasDerivAt_id' T).const_mul z).neg using 1
      ring
    simpa [mul_comm] using h1.exp.sub_const 1
  have hinv := hden.inv hne
  have hval : -(-z * Real.exp (-(z * T))) / (Real.exp (-(z * T)) - 1) ^ 2 =
      T⁻¹ * (1 + muAux (z * T)) * nuAux (z * T) := by
    simp only [muAux_def, nuAux, one_div]
    field_simp
    ring
  rw [hval] at hinv
  exact hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [muAux_def, one_div])

/-- Exact derivative of `unitOutputGain` with respect to $T > 0$ and its strict negativity:
$$H'(T) = g_1 g_2 T^{-1} \mathrm{divDiff2}(z \mapsto (1 + \mu(z T)) \nu(z T),
  -a_1, -a_2, -a_3) < 0.$$ -/
theorem hasDerivAt_unitOutputGain_and_neg {a₁ a₂ a₃ g₁ g₂ T : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) (hT : 0 < T) :
    ∃ d : ℝ, HasDerivAt (unitOutputGain a₁ a₂ a₃ g₁ g₂) d T ∧ d < 0 := by
  let fT : ℝ → ℝ := fun z ↦ 1 + muAux (z * T)
  let gT : ℝ → ℝ := fun z ↦ nuAux (z * T)
  let d : ℝ := g₁ * g₂ * T⁻¹ * divDiff2 (fun z ↦ fT z * gT z) (-a₁) (-a₂) (-a₃)
  refine ⟨d, ?_, ?_⟩
  · have hd₁ := hasDerivAt_muAux_mul_const (neg_ne_zero.mpr ha₁.ne') hT.ne'
    have hd₂ := hasDerivAt_muAux_mul_const (neg_ne_zero.mpr ha₂.ne') hT.ne'
    have hd₃ := hasDerivAt_muAux_mul_const (neg_ne_zero.mpr ha₃.ne') hT.ne'
    let c₁ : ℝ := 1 / ((-a₂ - -a₁) * (-a₃ - -a₁))
    let c₂ : ℝ := 1 / ((-a₁ - -a₂) * (-a₃ - -a₂))
    let c₃ : ℝ := 1 / ((-a₁ - -a₃) * (-a₂ - -a₃))
    have hsum := (((hd₁.const_mul c₁).add (hd₂.const_mul c₂)).add (hd₃.const_mul c₃)).const_mul
      (g₁ * g₂)
    have hn₁₂ : -a₁ ≠ -a₂ := neg_inj.ne.mpr h₁₂
    have hn₁₃ : -a₁ ≠ -a₃ := neg_inj.ne.mpr h₁₃
    have hn₂₃ : -a₂ ≠ -a₃ := neg_inj.ne.mpr h₂₃
    have hval : g₁ * g₂ *
        (c₁ * (T⁻¹ * (1 + muAux (-a₁ * T)) * nuAux (-a₁ * T)) +
         c₂ * (T⁻¹ * (1 + muAux (-a₂ * T)) * nuAux (-a₂ * T)) +
         c₃ * (T⁻¹ * (1 + muAux (-a₃ * T)) * nuAux (-a₃ * T))) = d := by
      dsimp only [d, fT, gT, c₁, c₂, c₃]
      rw [divDiff2_eq_sum_lagrange (fun z ↦ (1 + muAux (z * T)) * nuAux (z * T)) hn₁₂ hn₁₃ hn₂₃]
      ring
    rw [hval] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hT] with t ht
    have ht_ne : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    change unitOutputGain a₁ a₂ a₃ g₁ g₂ t = _
    dsimp only [unitOutputGain, outputCoord_apply, fixedPointVec_def, c₁, c₂, c₃]
    have hscale := divDiff2_comp_mul_right muAux ht_ne (-a₁) (-a₂) (-a₃)
    have hlag := divDiff2_eq_sum_lagrange (fun z ↦ muAux (z * t)) hn₁₂ hn₁₃ hn₂₃
    calc 1 * g₁ * g₂ * t ^ 2 * divDiff2 muAux (-a₁ * t) (-a₂ * t) (-a₃ * t)
        = g₁ * g₂ * (t ^ 2 * divDiff2 muAux (-a₁ * t) (-a₂ * t) (-a₃ * t)) := by ring
      _ = g₁ * g₂ * divDiff2 (fun z ↦ muAux (z * t)) (-a₁) (-a₂) (-a₃) := by rw [← hscale]
      _ = g₁ * g₂ * (c₁ * muAux (-a₁ * t) + c₂ * muAux (-a₂ * t) + c₃ * muAux (-a₃ * t)) := by
          rw [hlag]; dsimp only [c₁, c₂, c₃]; ring
  · have hn₁₂ : -a₁ ≠ -a₂ := neg_inj.ne.mpr h₁₂
    have hn₁₃ : -a₁ ≠ -a₃ := neg_inj.ne.mpr h₁₃
    have hn₂₃ : -a₂ ≠ -a₃ := neg_inj.ne.mpr h₂₃
    have hz₁ : -a₁ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₁) hT
    have hz₂ : -a₂ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₂) hT
    have hz₃ : -a₃ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos ha₃) hT
    have ht₁₂ : -a₁ * T ≠ -a₂ * T := fun h ↦ h₁₂ (by nlinarith [mul_right_cancel₀ hT.ne' h])
    have ht₁₃ : -a₁ * T ≠ -a₃ * T := fun h ↦ h₁₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
    have ht₂₃ : -a₂ * T ≠ -a₃ * T := fun h ↦ h₂₃ (by nlinarith [mul_right_cancel₀ hT.ne' h])
    have hdf1 : divDiff1 fT (-a₂) (-a₃) = T * divDiff1 muAux (-a₂ * T) (-a₃ * T) := by
      have h : divDiff1 fT (-a₂) (-a₃) = divDiff1 (fun z ↦ muAux (z * T)) (-a₂) (-a₃) := by
        simp [fT, divDiff1_def]
      rw [h, divDiff1_comp_mul_right muAux hT.ne']
    have hdf2 : divDiff2 fT (-a₁) (-a₂) (-a₃) =
        T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) := by
      have h : divDiff2 fT (-a₁) (-a₂) (-a₃) =
          divDiff2 (fun z ↦ muAux (z * T)) (-a₁) (-a₂) (-a₃) := by
        simp [fT, divDiff2_def, divDiff1_def]
      rw [h, divDiff2_comp_mul_right muAux hT.ne']
    have hdg1 : divDiff1 gT (-a₁) (-a₂) = T * divDiff1 nuAux (-a₁ * T) (-a₂ * T) :=
      divDiff1_comp_mul_right nuAux hT.ne' (-a₁) (-a₂)
    have hdg2 : divDiff2 gT (-a₁) (-a₂) (-a₃) =
        T ^ 2 * divDiff2 nuAux (-a₁ * T) (-a₂ * T) (-a₃ * T) :=
      divDiff2_comp_mul_right nuAux hT.ne' (-a₁) (-a₂) (-a₃)
    have hmul : divDiff2 (fun z ↦ fT z * gT z) (-a₁) (-a₂) (-a₃) < 0 := by
      rw [divDiff2_mul fT gT hn₁₂ hn₁₃ hn₂₃, hdf2, hdf1, hdg1, hdg2]
      have hp1 : 0 < T ^ 2 * divDiff2 muAux (-a₁ * T) (-a₂ * T) (-a₃ * T) :=
        mul_pos (sq_pos_of_pos hT) (divDiff2_muAux_pos ht₁₂ ht₁₃ ht₂₃ hz₁ hz₂ hz₃)
      have hn1 : gT (-a₁) < 0 := nuAux_neg_of_neg hz₁
      have hp2 : 0 < T * divDiff1 muAux (-a₂ * T) (-a₃ * T) :=
        mul_pos hT (divDiff1_muAux_pos ht₂₃ hz₂ hz₃)
      have hn2 : T * divDiff1 nuAux (-a₁ * T) (-a₂ * T) < 0 :=
        mul_neg_of_pos_of_neg hT (divDiff1_nuAux_neg ht₁₂ hz₁ hz₂)
      have hp3 : 0 < fT (-a₃) := by
        dsimp [fT]
        linarith [muAux_pos_of_neg hz₃]
      have hn3 : T ^ 2 * divDiff2 nuAux (-a₁ * T) (-a₂ * T) (-a₃ * T) < 0 :=
        mul_neg_of_pos_of_neg (sq_pos_of_pos hT) (divDiff2_nuAux_neg ht₁₂ ht₁₃ ht₂₃ hz₁ hz₂ hz₃)
      nlinarith [mul_neg_of_pos_of_neg hp1 hn1, mul_neg_of_pos_of_neg hp2 hn2,
        mul_neg_of_pos_of_neg hp3 hn3]
    have hpos_coeff : 0 < g₁ * g₂ * T⁻¹ := by positivity
    exact mul_neg_of_pos_of_neg hpos_coeff hmul

/-- `unitOutputGain` is continuous and strictly decreasing on $(0, \infty)$
(Proposition 1, line 207). -/
theorem unitOutputGain_strictAntiOn {a₁ a₂ a₃ g₁ g₂ : ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂) :
    ContinuousOn (unitOutputGain a₁ a₂ a₃ g₁ g₂) (Set.Ioi 0) ∧
    StrictAntiOn (unitOutputGain a₁ a₂ a₃ g₁ g₂) (Set.Ioi 0) := by
  have hdiff (T : ℝ) (hT : T ∈ Set.Ioi (0 : ℝ)) :
      DifferentiableAt ℝ (unitOutputGain a₁ a₂ a₃ g₁ g₂) T := by
    obtain ⟨d, hd, _⟩ := hasDerivAt_unitOutputGain_and_neg h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hT
    exact hd.differentiableAt
  have hcont : ContinuousOn (unitOutputGain a₁ a₂ a₃ g₁ g₂) (Set.Ioi 0) := fun T hT ↦
    (hdiff T hT).continuousAt.continuousWithinAt
  refine ⟨hcont, fun T₁ hT₁ T₂ hT₂ hlt ↦ ?_⟩
  have hsub : Set.Icc T₁ T₂ ⊆ Set.Ioi (0 : ℝ) := fun t ht ↦ lt_of_lt_of_le hT₁ ht.1
  obtain ⟨ζ, hζ, hslope⟩ := exists_deriv_eq_slope (unitOutputGain a₁ a₂ a₃ g₁ g₂) hlt
    (hcont.mono hsub)
    (fun t ht ↦ (hdiff t (hsub (Set.Ioo_subset_Icc_self ht))).differentiableWithinAt)
  obtain ⟨d, hd, hd_neg⟩ := hasDerivAt_unitOutputGain_and_neg h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂
    (lt_trans hT₁ hζ.1)
  rw [hd.deriv] at hslope
  have hdiv_neg : (unitOutputGain a₁ a₂ a₃ g₁ g₂ T₂ - unitOutputGain a₁ a₂ a₃ g₁ g₂ T₁) /
      (T₂ - T₁) < 0 := hslope ▸ hd_neg
  have hdiff_neg : unitOutputGain a₁ a₂ a₃ g₁ g₂ T₂ - unitOutputGain a₁ a₂ a₃ g₁ g₂ T₁ < 0 :=
    ((div_neg_iff.mp hdiv_neg).resolve_left fun h ↦ not_lt_of_gt (sub_pos.mpr hlt) h.2).1
  linarith

/-- **Proposition 1, existence and uniqueness of the positive 1-cycle (`\label{th:1-cycle}`,
lines 191–208)**:
under the standing IGO hypotheses ($a_1, a_2, a_3 > 0$ pairwise distinct, $g_1, g_2 > 0$,
$F, \Phi$ continuous on $(0, \infty)$ with $F$ non-increasing, $\Phi$ non-decreasing, and
$0 < \Phi_1 \le \Phi(z) \le \Phi_2$, $0 < F_1 \le F(z) \le F_2$ on $(0, \infty)$), the
impulse-to-impulse map $Q$ has a unique fixed point $X$ with positive output $z_0 = C X > 0$;
moreover, $X > 0$ entrywise and $z_0, \lambda = F(z_0), T = \Phi(z_0)$ satisfy eqs. (5)–(6). -/
theorem existsUnique_positive_oneCycle_fixedPoint
    {a₁ a₂ a₃ g₁ g₂ Φ₁ Φ₂ F₁ F₂ : ℝ} {Φ F : ℝ → ℝ}
    (h₁₂ : a₁ ≠ a₂) (h₁₃ : a₁ ≠ a₃) (h₂₃ : a₂ ≠ a₃)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hg₁ : 0 < g₁) (hg₂ : 0 < g₂)
    (hΦ₁ : 0 < Φ₁) (hF₁ : 0 < F₁)
    (hΦ_cont : ContinuousOn Φ (Set.Ioi 0))
    (hF_cont : ContinuousOn F (Set.Ioi 0))
    (hΦ_mono : MonotoneOn Φ (Set.Ioi 0))
    (hF_anti : AntitoneOn F (Set.Ioi 0))
    (hΦ_bounds : ∀ z > 0, Φ₁ ≤ Φ z ∧ Φ z ≤ Φ₂)
    (hF_bounds : ∀ z > 0, F₁ ≤ F z ∧ F z ≤ F₂) :
    ∃! X : Fin 3 → ℝ,
      0 < outputCoord X ∧
      impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X = X ∧
      (∀ i : Fin 3, 0 < X i) ∧
      outputCoord X =
        F (outputCoord X) * g₁ * g₂ *
          (alphaCoeff a₁ a₂ a₃ 0 / (Real.exp (a₁ * Φ (outputCoord X)) - 1) +
           alphaCoeff a₁ a₂ a₃ 1 / (Real.exp (a₂ * Φ (outputCoord X)) - 1) +
           alphaCoeff a₁ a₂ a₃ 2 / (Real.exp (a₃ * Φ (outputCoord X)) - 1)) := by
  let H : ℝ → ℝ := unitOutputGain a₁ a₂ a₃ g₁ g₂
  obtain ⟨hH_cont, hH_anti⟩ := unitOutputGain_strictAntiOn h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂
  let R : ℝ → ℝ := fun z ↦ F z * H (Φ z)
  have hΦ_pos (z : ℝ) (hz : 0 < z) : 0 < Φ z := lt_of_lt_of_le hΦ₁ (hΦ_bounds z hz).1
  have hF_pos (z : ℝ) (hz : 0 < z) : 0 < F z := lt_of_lt_of_le hF₁ (hF_bounds z hz).1
  have hΦ₂_pos : 0 < Φ₂ := lt_of_lt_of_le hΦ₁
    (le_trans (hΦ_bounds 1 zero_lt_one).1 (hΦ_bounds 1 zero_lt_one).2)
  have hF₂_pos : 0 < F₂ := lt_of_lt_of_le hF₁
    (le_trans (hF_bounds 1 zero_lt_one).1 (hF_bounds 1 zero_lt_one).2)
  have hH_Φ₂_pos : 0 < H Φ₂ := unitOutputGain_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hΦ₂_pos
  have hH_Φ₁_pos : 0 < H Φ₁ := unitOutputGain_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ hΦ₁
  let z_min : ℝ := F₁ * H Φ₂
  let z_max : ℝ := F₂ * H Φ₁
  have hz_min_pos : 0 < z_min := mul_pos hF₁ hH_Φ₂_pos
  have hR_bounds (z : ℝ) (hz : 0 < z) : z_min ≤ R z ∧ R z ≤ z_max := by
    obtain ⟨hΦ_lo, hΦ_hi⟩ := hΦ_bounds z hz
    obtain ⟨hF_lo, hF_hi⟩ := hF_bounds z hz
    have hH_lo : H Φ₂ ≤ H (Φ z) :=
      hH_anti.antitoneOn (hΦ_pos z hz) hΦ₂_pos hΦ_hi
    have hH_hi : H (Φ z) ≤ H Φ₁ :=
      hH_anti.antitoneOn hΦ₁ (hΦ_pos z hz) hΦ_lo
    have hH_z_pos : 0 < H (Φ z) :=
      unitOutputGain_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ (hΦ_pos z hz)
    exact ⟨mul_le_mul hF_lo hH_lo hH_Φ₂_pos.le (hF_pos z hz).le,
      mul_le_mul hF_hi hH_hi hH_z_pos.le hF₂_pos.le⟩
  have hR_anti : AntitoneOn R (Set.Ioi 0) := by
    intro z₁ hz₁ z₂ hz₂ hle
    have hF_le : F z₂ ≤ F z₁ := hF_anti hz₁ hz₂ hle
    have hΦ_le : Φ z₁ ≤ Φ z₂ := hΦ_mono hz₁ hz₂ hle
    have hH_le : H (Φ z₂) ≤ H (Φ z₁) :=
      hH_anti.antitoneOn (hΦ_pos z₁ hz₁) (hΦ_pos z₂ hz₂) hΦ_le
    have hH₂_pos : 0 < H (Φ z₂) :=
      unitOutputGain_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂ (hΦ_pos z₂ hz₂)
    exact mul_le_mul hF_le hH_le hH₂_pos.le (hF_pos z₁ hz₁).le
  have hz_min_le_max : z_min ≤ z_max :=
    le_trans (hR_bounds 1 zero_lt_one).1 (hR_bounds 1 zero_lt_one).2
  have hIcc_sub : Set.Icc z_min z_max ⊆ Set.Ioi (0 : ℝ) := fun z hz ↦
    lt_of_lt_of_le hz_min_pos hz.1
  have hR_cont : ContinuousOn R (Set.Ioi 0) :=
    hF_cont.mul (hH_cont.comp hΦ_cont fun z hz ↦ hΦ_pos z hz)
  let g : ℝ → ℝ := fun z ↦ z - R z
  have hg_cont : ContinuousOn g (Set.Icc z_min z_max) :=
    continuousOn_id.sub (hR_cont.mono hIcc_sub)
  have hg_min : g z_min ≤ 0 := sub_nonpos.mpr (hR_bounds z_min hz_min_pos).1
  have hg_max : 0 ≤ g z_max :=
    sub_nonneg.mpr (hR_bounds z_max (lt_of_lt_of_le hz_min_pos hz_min_le_max)).2
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g z_min) (g z_max) := ⟨hg_min, hg_max⟩
  obtain ⟨z₀, hz₀_mem, hgz₀⟩ := intermediate_value_Icc hz_min_le_max hg_cont h0_mem
  have hz₀_pos : 0 < z₀ := hIcc_sub hz₀_mem
  have hz₀_eq : z₀ = R z₀ := sub_eq_zero.mp hgz₀
  let X₀ : Fin 3 → ℝ := fixedPointVec a₁ a₂ a₃ g₁ g₂ (Φ z₀) (F z₀)
  have hCX₀ : outputCoord X₀ = z₀ := by
    rw [outputCoord_fixedPointVec_eq_mul_unitOutputGain]
    exact hz₀_eq.symm
  have hX₀_fp : impulseMap a₁ a₂ a₃ g₁ g₂ Φ F X₀ = X₀ := by
    rw [impulseMap_def, hCX₀]
    exact ((fixedPointVec_eq_iff (F z₀) X₀ h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃
      (hΦ_pos z₀ hz₀_pos)).2.mpr rfl).symm
  have hX₀_pos_triple := fixedPointVec_pos h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ hg₁ hg₂
    (hΦ_pos z₀ hz₀_pos) (hF_pos z₀ hz₀_pos)
  have hX₀_pos : ∀ i : Fin 3, 0 < X₀ i := fun i ↦ by
    fin_cases i
    · exact hX₀_pos_triple.1
    · exact hX₀_pos_triple.2.1
    · exact hX₀_pos_triple.2.2
  have hX₀_alpha : outputCoord X₀ =
      F (outputCoord X₀) * g₁ * g₂ *
        (alphaCoeff a₁ a₂ a₃ 0 / (Real.exp (a₁ * Φ (outputCoord X₀)) - 1) +
         alphaCoeff a₁ a₂ a₃ 1 / (Real.exp (a₂ * Φ (outputCoord X₀)) - 1) +
         alphaCoeff a₁ a₂ a₃ 2 / (Real.exp (a₃ * Φ (outputCoord X₀)) - 1)) := by
    have h := fixedPointOutput_eq_sum_alphaCoeff g₁ g₂ (F z₀) h₁₂ h₁₃ h₂₃
      (hΦ_pos z₀ hz₀_pos).ne'
    simpa only [X₀, hCX₀] using h
  refine ⟨X₀, ⟨hCX₀.symm ▸ hz₀_pos, hX₀_fp, hX₀_pos, hX₀_alpha⟩, ?_⟩
  rintro X ⟨hCX_pos, hX_fp, _, _⟩
  let z : ℝ := outputCoord X
  have hX_eq : X = fixedPointVec a₁ a₂ a₃ g₁ g₂ (Φ z) (F z) :=
    (fixedPointVec_eq_iff (F z) X h₁₂ h₁₃ h₂₃ ha₁ ha₂ ha₃ (hΦ_pos z hCX_pos)).2.mp hX_fp.symm
  have hz_eq : z = R z := by
    calc z = outputCoord X := rfl
      _ = outputCoord (fixedPointVec a₁ a₂ a₃ g₁ g₂ (Φ z) (F z)) := by rw [hX_eq]
      _ = R z := outputCoord_fixedPointVec_eq_mul_unitOutputGain a₁ a₂ a₃ g₁ g₂ (Φ z) (F z)
  have hzz₀ : z = z₀ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hR_le : R z₀ ≤ R z := hR_anti hCX_pos hz₀_pos hlt.le
      linarith
    · have hR_le : R z ≤ R z₀ := hR_anti hz₀_pos hCX_pos hgt.le
      linarith
  rw [hX_eq, hzz₀]

end Papers.arxiv_2305_11136
