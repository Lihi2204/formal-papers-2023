module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George A. Elliott, Qingzhai Fan, Xiaochun
   Fang, "Non unital generalized tracially approximated C*-algebras", arXiv:2310.12548,
   https://arxiv.org/abs/2310.12548. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import Papers.arxiv_2310_12548.Defs

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2310_12548.CuntzCalculus

/-!
# Rørdam's Exact Contraction Lemma and Polar Proximity (Theorem 2.1(1))

Formalizes the exact contraction form of **Theorem 2.1 (1)** from Section 2 of
George A. Elliott, Qingzhai Fan, and Xiaochun Fang, *Non unital generalized tracially approximated
$C^*$-algebras* (`arXiv:2310.12548`), together with uniform functional-calculus continuity and a
polar-proximity refinement used in Theorem 2.15:

- `exists_delta_norm_cfcₙ_sub_lt`: uniform norm-continuity of the non-unital continuous functional
  calculus $a \mapsto f(a)$ across all $C^*$-algebras.
- `exists_contraction_cutDown_eq_mul_star` (`\label{thm:2.1}` (1)): if $a, b \in A_+$ satisfy
  $\|a - b\| < \varepsilon$, then there exists a contraction $d \in A$ ($\|d\| \le 1$) such that
  $(a - \varepsilon)_+ = d b d^*$.
- `exists_delta_rordam_contraction_approx`: uniform polar-proximity refinement producing a
  contraction $d \in A$ with $(a - \varepsilon)_+ = d b d^*$ and
  $\|d b^{1/2} - (a - \varepsilon)_+^{1/2}\| < \eta$ for $\|a\| \le 1$ and $\|a - b\| < \gamma$.

## Main declarations

- `Papers.arxiv_2310_12548.exists_delta_norm_cfc_sub_lt`
- `Papers.arxiv_2310_12548.exists_delta_norm_cfcₙ_sub_lt`
- `Papers.arxiv_2310_12548.exists_contraction_cutDown_eq_mul_star`
- `Papers.arxiv_2310_12548.exists_delta_rordam_contraction_approx`

## Source correspondence

- `main.tex` (`arXiv:2310.12548`):
  - `\label{thm:2.1}` (1): `exists_contraction_cutDown_eq_mul_star`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Topology
open scoped CStarAlgebra ComplexOrder NNReal

namespace Papers.arxiv_2310_12548

/-! ### Uniform Continuity of the Continuous Functional Calculus -/

section UniformCFCContinuity

private lemma norm_pow_sub_pow_le {U : Type*} [CStarAlgebra U] [Nontrivial U] {u v : U} {M : ℝ}
    (hM : 0 ≤ M) (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) (k : ℕ) :
    ‖u ^ k - v ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖u - v‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hdecomp : u ^ (k + 2) - v ^ (k + 2) =
          u ^ (k + 1) * (u - v) + (u ^ (k + 1) - v ^ (k + 1)) * v := by
        rw [pow_succ, pow_succ]; noncomm_ring
      have hu_pow : ‖u ^ (k + 1)‖ ≤ M ^ (k + 1) :=
        (norm_pow_le u (k + 1)).trans (pow_le_pow_left₀ (norm_nonneg u) hu (k + 1))
      have hstep : ‖u ^ (k + 1) - v ^ (k + 1)‖ * ‖v‖ ≤
          ((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖ * M := by
        simpa [Nat.add_sub_cancel] using mul_le_mul ih hv (norm_nonneg v) (by positivity)
      rw [hdecomp]
      calc ‖u ^ (k + 1) * (u - v) + (u ^ (k + 1) - v ^ (k + 1)) * v‖
          ≤ ‖u ^ (k + 1)‖ * ‖u - v‖ + ‖u ^ (k + 1) - v ^ (k + 1)‖ * ‖v‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
        _ ≤ M ^ (k + 1) * ‖u - v‖ + (((k + 1 : ℕ) : ℝ) * M ^ k * ‖u - v‖) * M :=
            add_le_add (mul_le_mul_of_nonneg_right hu_pow (norm_nonneg _)) hstep
        _ = ((k + 2 : ℕ) : ℝ) * M ^ (k + 1) * ‖u - v‖ := by
            push_cast; rw [pow_succ]; ring

private lemma poly_cfc_sub_bound {M : ℝ} (hM : 0 ≤ M) (p : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Type*} [CStarAlgebra U] [Nontrivial U] {u v : U},
      IsSelfAdjoint u → IsSelfAdjoint v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖cfc (fun t : ℝ ↦ p.eval t) u - cfc (fun t : ℝ ↦ p.eval t) v‖ ≤ C * ‖u - v‖ := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨C₁, hC₁, h1⟩ := ih₁
    obtain ⟨C₂, hC₂, h2⟩ := ih₂
    refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun {U} _ _ {u v} hu hv huM hvM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (p₁ + p₂).eval t) = fun t : ℝ ↦ p₁.eval t + p₂.eval t := by
      ext t; exact Polynomial.eval_add
    rw [hfun,
      cfc_add (f := fun t : ℝ ↦ p₁.eval t) (g := fun t : ℝ ↦ p₂.eval t) u
        p₁.continuous.continuousOn p₂.continuous.continuousOn,
      cfc_add (f := fun t : ℝ ↦ p₁.eval t) (g := fun t : ℝ ↦ p₂.eval t) v
        p₁.continuous.continuousOn p₂.continuous.continuousOn,
      add_sub_add_comm, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h1 hu hv huM hvM) (h2 hu hv huM hvM))
  | monomial k a =>
    refine ⟨|a| * (k : ℝ) * M ^ (k - 1), by positivity, fun {U} _ _ {u v} hu hv huM hvM ↦ ?_⟩
    have hfun : (fun t : ℝ ↦ (Polynomial.monomial k a).eval t) = fun t : ℝ ↦ a * t ^ k := by
      ext t; simp
    rw [hfun,
      cfc_const_mul a (fun t : ℝ ↦ t ^ k) u (continuous_pow k).continuousOn,
      cfc_const_mul a (fun t : ℝ ↦ t ^ k) v (continuous_pow k).continuousOn,
      cfc_pow (fun t : ℝ ↦ t) k u continuousOn_id,
      cfc_pow (fun t : ℝ ↦ t) k v continuousOn_id,
      cfc_id' ℝ u hu, cfc_id' ℝ v hv, ← smul_sub, norm_smul, Real.norm_eq_abs]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (norm_pow_sub_pow_le hM huM hvM k) (abs_nonneg a)

/-- Uniform norm-continuity of the unital continuous functional calculus across all unital
$C^*$-algebras. -/
theorem exists_delta_norm_cfc_sub_lt {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {U : Type*} [CStarAlgebra U] [PartialOrder U] [StarOrderedRing U]
      {u v : U}, IsSelfAdjoint u → IsSelfAdjoint v → ‖u‖ ≤ M → ‖v‖ ≤ M →
      ‖u - v‖ < γ → ‖cfc f u - cfc f v‖ < θ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf (θ / 3) (by positivity)
  obtain ⟨C₀, hC₀, hp_bound⟩ := poly_cfc_sub_bound hM.le p
  let C : ℝ := C₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨min 1 (θ / (3 * C)), by positivity, fun {U} _ _ _ {u v} hu hv huM hvM huv ↦ ?_⟩
  rcases subsingleton_or_nontrivial U with hsub | hnontriv
  · rw [Subsingleton.elim (cfc f u - cfc f v) 0, norm_zero]; exact hθ
  have : Nontrivial U := hnontriv
  have happrox (w : U) (hwM : ‖w‖ ≤ M) :
      ‖cfc f w - cfc (fun t : ℝ ↦ p.eval t) w‖ ≤ θ / 3 := by
    have hf_cont : ContinuousOn f (spectrum ℝ w) := hf.mono fun t ht ↦ by
      have ht_norm := spectrum.norm_le_norm_of_mem ht
      rw [Real.norm_eq_abs, abs_le] at ht_norm
      exact ⟨by linarith, by linarith⟩
    rw [← cfc_sub f (fun t : ℝ ↦ p.eval t) w hf_cont p.continuous.continuousOn]
    refine norm_cfc_le (by positivity) fun t ht ↦ ?_
    have ht_norm := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have hpt := hp t ⟨by linarith, by linarith⟩
    rw [abs_sub_comm] at hpt
    exact hpt.le
  have hsplit : cfc f u - cfc f v =
      (cfc f u - cfc (fun t : ℝ ↦ p.eval t) u) +
      (cfc (fun t : ℝ ↦ p.eval t) u - cfc (fun t : ℝ ↦ p.eval t) v) +
      (cfc (fun t : ℝ ↦ p.eval t) v - cfc f v) := by abel
  rw [hsplit]
  have hp_sub : ‖cfc (fun t : ℝ ↦ p.eval t) u - cfc (fun t : ℝ ↦ p.eval t) v‖ ≤ C * ‖u - v‖ :=
    (hp_bound hu hv huM hvM).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _))
  have h3 : ‖cfc (fun t : ℝ ↦ p.eval t) v - cfc f v‖ ≤ θ / 3 := by
    rw [norm_sub_rev]; exact happrox v hvM
  calc ‖(cfc f u - cfc (fun t : ℝ ↦ p.eval t) u) +
          (cfc (fun t : ℝ ↦ p.eval t) u - cfc (fun t : ℝ ↦ p.eval t) v) +
          (cfc (fun t : ℝ ↦ p.eval t) v - cfc f v)‖
      ≤ ‖cfc f u - cfc (fun t : ℝ ↦ p.eval t) u‖ +
          ‖cfc (fun t : ℝ ↦ p.eval t) u - cfc (fun t : ℝ ↦ p.eval t) v‖ +
          ‖cfc (fun t : ℝ ↦ p.eval t) v - cfc f v‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ θ / 3 + C * ‖u - v‖ + θ / 3 :=
        add_le_add (add_le_add (happrox u huM) hp_sub) h3
    _ < θ / 3 + C * (θ / (3 * C)) + θ / 3 := by
        have hlt : ‖u - v‖ < θ / (3 * C) := lt_of_lt_of_le huv (min_le_right _ _)
        gcongr
    _ = θ := by field_simp; ring

/-- Uniform norm-continuity of the non-unital continuous functional calculus across all
$C^*$-algebras. -/
theorem exists_delta_norm_cfcₙ_sub_lt {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (-M) M)) (hf0 : f 0 = 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] {u v : A}, IsSelfAdjoint u → IsSelfAdjoint v →
      ‖u‖ ≤ M → ‖v‖ ≤ M → ‖u - v‖ < γ → ‖cfcₙ f u - cfcₙ f v‖ < θ := by
  obtain ⟨γ, hγ, hmain⟩ := exists_delta_norm_cfc_sub_lt hM hf hθ
  refine ⟨γ, hγ, fun {A} _ _ _ {u v} hu hv huM hvM huv ↦ ?_⟩
  rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub,
    Unitization.real_cfcₙ_eq_cfc_inr u f hf0, Unitization.real_cfcₙ_eq_cfc_inr v f hf0]
  refine hmain (hu.inr ℂ) (hv.inr ℂ) (by rwa [Unitization.norm_inr])
    (by rwa [Unitization.norm_inr]) ?_
  rwa [← Unitization.inr_sub, Unitization.norm_inr]

end UniformCFCContinuity

/-! ### Core Rørdam Contraction Construction -/

section RordamCore

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma inr_sqrt_eq {a : A} (ha : 0 ≤ a) :
    ((CFC.sqrt a : A) : Unitization ℂ A) = CFC.sqrt (a : Unitization ℂ A) :=
  (CFC.sqrt_unique (a := (a : Unitization ℂ A)) (b := ((CFC.sqrt a : A) : Unitization ℂ A))
    (by rw [← Unitization.inr_mul, CFC.sqrt_mul_sqrt_self a ha])
    (Unitization.inr_nonneg _ (CFC.sqrt_nonneg a))).symm

omit [PartialOrder A] [StarOrderedRing A] in
private lemma tendsto_inr {u : ℕ → A} {u₀ : A} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun m ↦ (u m : Unitization ℂ A)) atTop (𝓝 (u₀ : Unitization ℂ A)) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro η hη
  obtain ⟨N, hN⟩ := hu η hη
  exact ⟨N, fun m hm ↦ by
    rw [dist_eq_norm, ← Unitization.inr_sub, Unitization.norm_inr]
    simpa only [dist_eq_norm] using hN m hm⟩

private lemma sqrt_eq_cfc_unitization {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {u : U} (hu : 0 ≤ u) :
    CFC.sqrt u = cfc (fun t : ℝ ↦ Real.sqrt (max t 0)) u := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0)) (spectrum ℝ u) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
  have hnn : 0 ≤ cfc (fun t : ℝ ↦ Real.sqrt (max t 0)) u :=
    cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine CFC.sqrt_unique (a := u) (b := cfc (fun t : ℝ ↦ Real.sqrt (max t 0)) u) ?_ hnn
  rw [← cfc_mul (fun t : ℝ ↦ Real.sqrt (max t 0)) (fun t : ℝ ↦ Real.sqrt (max t 0)) u hcont hcont]
  calc cfc (fun t : ℝ ↦ Real.sqrt (max t 0) * Real.sqrt (max t 0)) u
      = cfc (fun t : ℝ ↦ t) u := by
        refine cfc_congr fun t ht ↦ ?_
        have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg hu ht
        rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
    _ = u := cfc_id' ℝ u hu.isSelfAdjoint

private lemma sqrt_eq_cfcₙ_real {a : A} (ha : 0 ≤ a) :
    CFC.sqrt a = cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0)) a := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0)) (quasispectrum ℝ a) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
  have h0 : Real.sqrt (max (0 : ℝ) 0) = 0 := by simp
  have hnn : 0 ≤ cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0)) a :=
    cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine CFC.sqrt_unique (a := a) (b := cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0)) a) ?_ hnn
  rw [← cfcₙ_mul (fun t : ℝ ↦ Real.sqrt (max t 0)) (fun t : ℝ ↦ Real.sqrt (max t 0)) a
    hcont h0 hcont h0]
  calc cfcₙ (fun t : ℝ ↦ Real.sqrt (max t 0) * Real.sqrt (max t 0)) a
      = cfcₙ (fun t : ℝ ↦ t) a := by
        refine cfcₙ_congr fun t ht ↦ ?_
        have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg a ha t ht
        rw [max_eq_left ht0, Real.mul_self_sqrt ht0]
    _ = a := cfcₙ_id' ℝ a ha.isSelfAdjoint

private lemma sqrt_cutDown_eq_cfcₙ {a : A} {ε : ℝ} (hε : 0 < ε) :
    CFC.sqrt (CStarAlgebra.cutDown ε a) =
      cfcₙ (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t)) a := by
  have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t))
      (quasispectrum ℝ a) :=
    (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun ε)).continuousOn
  have h0 : Real.sqrt (CStarAlgebra.cutFun ε 0) = 0 := by
    rw [CStarAlgebra.cutFun_zero_of_nonneg hε.le, Real.sqrt_zero]
  have hnn : 0 ≤ cfcₙ (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t)) a :=
    cfcₙ_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  refine CFC.sqrt_unique (a := CStarAlgebra.cutDown ε a)
    (b := cfcₙ (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t)) a) ?_ hnn
  rw [← cfcₙ_mul (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t))
    (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun ε t)) a hcont h0 hcont h0, CStarAlgebra.cutDown_def]
  exact cfcₙ_congr fun t _ ↦ Real.mul_self_sqrt (CStarAlgebra.cutFun_nonneg ε t)

private lemma norm_sqrt_le_one {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) : ‖CFC.sqrt a‖ ≤ 1 := by
  have hsq : ‖CFC.sqrt a‖ * ‖CFC.sqrt a‖ = ‖a‖ := by
    rw [← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self a ha]
  nlinarith [norm_nonneg (CFC.sqrt a)]

private lemma norm_mul_le_of_conj_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {u v : U} (hvu : v * (u * star u) * star v ≤ 1) :
    ‖v * u‖ ≤ 1 := by
  have hnn : 0 ≤ (v * u) * star (v * u) := mul_star_self_nonneg (v * u)
  have hmul : (v * u) * star (v * u) = v * (u * star u) * star v := by
    rw [star_mul]; noncomm_ring
  have hle : (v * u) * star (v * u) ≤ 1 := hmul ▸ hvu
  have hnorm_sq : ‖v * u‖ * ‖v * u‖ ≤ 1 := by
    rw [← CStarRing.norm_self_mul_star]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn).trans (by
      have h1 : ‖(1 : U)‖ * ‖(1 : U)‖ = ‖(1 : U)‖ := by
        rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
      nlinarith [norm_nonneg (1 : U)])
  nlinarith [norm_nonneg (v * u)]

private lemma norm_mul_le_of_star_conj_le_one {U : Type*} [CStarAlgebra U] [PartialOrder U]
    [StarOrderedRing U] {u v : U} (hvu : star u * (star v * v) * u ≤ 1) :
    ‖v * u‖ ≤ 1 := by
  have hnn : 0 ≤ star (v * u) * (v * u) := star_mul_self_nonneg (v * u)
  have hmul : star (v * u) * (v * u) = star u * (star v * v) * u := by
    rw [star_mul]; noncomm_ring
  have hle : star (v * u) * (v * u) ≤ 1 := hmul ▸ hvu
  have hnorm_sq : ‖v * u‖ * ‖v * u‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle hnn).trans (by
      have h1 : ‖(1 : U)‖ * ‖(1 : U)‖ = ‖(1 : U)‖ := by
        rw [← CStarRing.norm_star_mul_self, star_one, mul_one]
      nlinarith [norm_nonneg (1 : U)])
  nlinarith [norm_nonneg (v * u)]

private def rordamInvSqrt (m : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (max t 0 + 1 / ((m : ℝ) + 1)))⁻¹

private def rordamInvFourth (m : ℕ) (t : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (max t 0 + 1 / ((m : ℝ) + 1))))⁻¹

private lemma rordam_eps_pos (m : ℕ) : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity

private lemma continuous_rordamInvSqrt (m : ℕ) : Continuous (rordamInvSqrt m) := by
  refine Continuous.inv₀ (Real.continuous_sqrt.comp ((continuous_id.max continuous_const).add
    continuous_const)) fun t ↦ ?_
  exact ne_of_gt (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right t 0)
    (rordam_eps_pos m)))

private lemma continuous_rordamInvFourth (m : ℕ) : Continuous (rordamInvFourth m) := by
  refine Continuous.inv₀ (Real.continuous_sqrt.comp (Real.continuous_sqrt.comp
    ((continuous_id.max continuous_const).add continuous_const))) fun t ↦ ?_
  exact ne_of_gt (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr
    (add_pos_of_nonneg_of_pos (le_max_right t 0) (rordam_eps_pos m))))

private def rordamSeq (x x₀ g w : A) (m : ℕ) : A :=
  CFC.sqrt x * (rordamInvSqrt m 0 • CFC.sqrt x₀ +
    cfcₙ (fun t ↦ rordamInvSqrt m t - rordamInvSqrt m 0) w * CFC.sqrt x₀) * g

private lemma rordamSeq_inr {x x₀ g w : A} (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) (hw : 0 ≤ w) (m : ℕ) :
    ((rordamSeq x x₀ g w m : A) : Unitization ℂ A) =
      CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
        CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) := by
  dsimp [rordamSeq]
  rw [Unitization.inr_mul, Unitization.inr_mul, Unitization.inr_add, Unitization.inr_smul,
    Unitization.inr_mul,
    Unitization.real_cfcₙ_eq_cfc_inr w (fun t ↦ rordamInvSqrt m t - rordamInvSqrt m 0)
      (sub_self _), inr_sqrt_eq hx, inr_sqrt_eq hx₀]
  have hsplit : cfc (rordamInvSqrt m) (w : Unitization ℂ A) =
      rordamInvSqrt m 0 • (1 : Unitization ℂ A) +
        cfc (fun t ↦ rordamInvSqrt m t - rordamInvSqrt m 0) (w : Unitization ℂ A) := by
    rw [← Algebra.algebraMap_eq_smul_one,
      ← cfc_const (rordamInvSqrt m 0) (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ),
      ← cfc_add (f := fun _ : ℝ ↦ rordamInvSqrt m 0)
        (g := fun t : ℝ ↦ rordamInvSqrt m t - rordamInvSqrt m 0)
        (w : Unitization ℂ A) continuousOn_const
        ((continuous_rordamInvSqrt m).sub continuous_const).continuousOn]
    exact cfc_congr fun t _ ↦ by ring
  rw [hsplit]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]

private lemma rordamSeq_norm_le {x x₀ g w : A} (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) (hw : 0 ≤ w)
    (hg1 : ‖g‖ ≤ 1) (hx_le : (x : Unitization ℂ A) ≤ CFC.sqrt (w : Unitization ℂ A))
    (hx₀_le : (x₀ : Unitization ℂ A) ≤ CFC.sqrt (w : Unitization ℂ A)) (m : ℕ) :
    ‖rordamSeq x x₀ g w m‖ ≤ 1 := by
  rw [← Unitization.norm_inr (𝕜 := ℂ), rordamSeq_inr hx hx₀ hw m]
  let Q : Unitization ℂ A := cfc (rordamInvFourth m) (w : Unitization ℂ A)
  have hQ_sa : IsSelfAdjoint Q := IsSelfAdjoint.cfc
  have hQ_sq : Q * Q = cfc (rordamInvSqrt m) (w : Unitization ℂ A) := by
    dsimp [Q]
    rw [← cfc_mul (rordamInvFourth m) (rordamInvFourth m) (w : Unitization ℂ A)
      (continuous_rordamInvFourth m).continuousOn (continuous_rordamInvFourth m).continuousOn]
    refine cfc_congr fun t _ ↦ ?_
    dsimp [rordamInvFourth, rordamInvSqrt]
    rw [← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _)]
  have hQ_sqrt_le : Q * CFC.sqrt (w : Unitization ℂ A) * Q ≤ (1 : Unitization ℂ A) := by
    rw [sqrt_eq_cfc_unitization (Unitization.inr_nonneg _ hw)]
    dsimp [Q]
    have hcont_q := (continuous_rordamInvFourth m).continuousOn
      (s := spectrum ℝ (w : Unitization ℂ A))
    have hcont_s : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0))
        (spectrum ℝ (w : Unitization ℂ A)) :=
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
    rw [← cfc_mul (rordamInvFourth m) (fun t : ℝ ↦ Real.sqrt (max t 0)) (w : Unitization ℂ A)
        hcont_q hcont_s,
      ← cfc_mul (fun t : ℝ ↦ rordamInvFourth m t * Real.sqrt (max t 0)) (rordamInvFourth m)
        (w : Unitization ℂ A) (hcont_q.mul hcont_s) hcont_q,
      ← cfc_one ℝ (w : Unitization ℂ A) (ha := hw.isSelfAdjoint.inr ℂ)]
    refine cfc_mono (fun t ht ↦ ?_) ((hcont_q.mul hcont_s).mul hcont_q) continuousOn_const
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
    dsimp [rordamInvFourth]
    rw [max_eq_left ht0]
    have hpos : 0 < Real.sqrt (t + 1 / ((m : ℝ) + 1)) :=
      Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m))
    have hmul : (Real.sqrt (Real.sqrt (t + 1 / ((m : ℝ) + 1))))⁻¹ * Real.sqrt t *
        (Real.sqrt (Real.sqrt (t + 1 / ((m : ℝ) + 1))))⁻¹ =
        Real.sqrt t / Real.sqrt (t + 1 / ((m : ℝ) + 1)) := by
      rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt (Real.sqrt_nonneg _), mul_comm,
        ← div_eq_mul_inv]
    rw [hmul, div_le_one hpos]
    exact Real.sqrt_le_sqrt (by linarith [rordam_eps_pos m])
  have h1 : ‖CFC.sqrt (x : Unitization ℂ A) * Q‖ ≤ 1 := by
    refine norm_mul_le_of_star_conj_le_one ?_
    rw [hQ_sa.star_eq, (CFC.sqrt_nonneg (x : Unitization ℂ A)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (x : Unitization ℂ A) (Unitization.inr_nonneg _ hx)]
    exact (hQ_sa.conjugate_le_conjugate hx_le).trans hQ_sqrt_le
  have h2 : ‖Q * CFC.sqrt (x₀ : Unitization ℂ A)‖ ≤ 1 := by
    refine norm_mul_le_of_conj_le_one ?_
    rw [hQ_sa.star_eq, (CFC.sqrt_nonneg (x₀ : Unitization ℂ A)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (x₀ : Unitization ℂ A) (Unitization.inr_nonneg _ hx₀)]
    exact (hQ_sa.conjugate_le_conjugate hx₀_le).trans hQ_sqrt_le
  have hfact : CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
      CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) =
      (CFC.sqrt (x : Unitization ℂ A) * Q) * (Q * CFC.sqrt (x₀ : Unitization ℂ A)) *
        (g : Unitization ℂ A) := by
    rw [← hQ_sq]; noncomm_ring
  rw [hfact]
  calc ‖(CFC.sqrt (x : Unitization ℂ A) * Q) * (Q * CFC.sqrt (x₀ : Unitization ℂ A)) *
          (g : Unitization ℂ A)‖
      ≤ ‖CFC.sqrt (x : Unitization ℂ A) * Q‖ * ‖Q * CFC.sqrt (x₀ : Unitization ℂ A)‖ *
          ‖(g : Unitization ℂ A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * 1 * 1 := by
        rw [Unitization.norm_inr]
        have h12 : ‖CFC.sqrt (x : Unitization ℂ A) * Q‖ *
            ‖Q * CFC.sqrt (x₀ : Unitization ℂ A)‖ ≤ 1 :=
          (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        exact (mul_le_mul h12 hg1 (norm_nonneg g) zero_le_one).trans_eq (by ring)
    _ = 1 := by ring

private lemma rordamSeq_diff_le {x x₀ g w z₁ : A} (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀) (hw : 0 ≤ w)
    (hg1 : ‖g‖ ≤ 1) (hx₀_sq_le : x₀ * x₀ ≤ w)
    (hx₀_le : (x₀ : Unitization ℂ A) ≤ CFC.sqrt (w : Unitization ℂ A))
    (hz₁_mul : CFC.sqrt x = z₁ * x₀) {m n : ℕ} (hmn : m ≤ n) :
    ‖rordamSeq x x₀ g w n - rordamSeq x x₀ g w m‖ ≤
      ‖z₁‖ * Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))) := by
  have hε_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
  have hk_nn : ∀ t : ℝ, 0 ≤ rordamInvSqrt n t - rordamInvSqrt m t := fun t ↦ by
    dsimp [rordamInvSqrt]
    rw [sub_nonneg, inv_le_inv₀
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right t 0) (rordam_eps_pos m)))
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (le_max_right t 0) (rordam_eps_pos n)))]
    exact Real.sqrt_le_sqrt (by linarith)
  let sFun : ℝ → ℝ := fun t ↦ Real.sqrt (rordamInvSqrt n t - rordamInvSqrt m t)
  have hsFun_c : Continuous sFun :=
    Real.continuous_sqrt.comp ((continuous_rordamInvSqrt n).sub (continuous_rordamInvSqrt m))
  let S : Unitization ℂ A := cfc sFun (w : Unitization ℂ A)
  have hS_sa : IsSelfAdjoint S := IsSelfAdjoint.cfc
  have hS_sq : S * S = cfc (rordamInvSqrt n) (w : Unitization ℂ A) -
      cfc (rordamInvSqrt m) (w : Unitization ℂ A) := by
    dsimp [S]
    rw [← cfc_mul sFun sFun (w : Unitization ℂ A) hsFun_c.continuousOn hsFun_c.continuousOn,
      ← cfc_sub (rordamInvSqrt n) (rordamInvSqrt m) (w : Unitization ℂ A)
        (continuous_rordamInvSqrt n).continuousOn (continuous_rordamInvSqrt m).continuousOn]
    exact cfc_congr fun t _ ↦ Real.mul_self_sqrt (hk_nn t)
  have h1 : ‖S * CFC.sqrt (x₀ : Unitization ℂ A)‖ ≤ 1 := by
    refine norm_mul_le_of_conj_le_one ?_
    rw [hS_sa.star_eq, (CFC.sqrt_nonneg (x₀ : Unitization ℂ A)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self (x₀ : Unitization ℂ A) (Unitization.inr_nonneg _ hx₀)]
    refine (hS_sa.conjugate_le_conjugate hx₀_le).trans ?_
    rw [sqrt_eq_cfc_unitization (Unitization.inr_nonneg _ hw)]
    dsimp [S]
    have hcs := hsFun_c.continuousOn (s := spectrum ℝ (w : Unitization ℂ A))
    have hcr : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0))
        (spectrum ℝ (w : Unitization ℂ A)) :=
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
    rw [← cfc_mul sFun (fun t : ℝ ↦ Real.sqrt (max t 0)) (w : Unitization ℂ A) hcs hcr,
      ← cfc_mul (fun t : ℝ ↦ sFun t * Real.sqrt (max t 0)) sFun (w : Unitization ℂ A)
        (hcs.mul hcr) hcs,
      ← cfc_one ℝ (w : Unitization ℂ A) (ha := hw.isSelfAdjoint.inr ℂ)]
    refine cfc_mono (fun t ht ↦ ?_) ((hcs.mul hcr).mul hcs) continuousOn_const
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
    have hmul : sFun t * Real.sqrt (max t 0) * sFun t =
        (rordamInvSqrt n t - rordamInvSqrt m t) * Real.sqrt t := by
      rw [mul_right_comm, Real.mul_self_sqrt (hk_nn t), max_eq_left ht0]
    rw [hmul, Pi.one_apply]
    have hrm_nn : 0 ≤ rordamInvSqrt m t := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hrn_le : rordamInvSqrt n t * Real.sqrt t ≤ 1 := by
      dsimp [rordamInvSqrt]
      rw [max_eq_left ht0, ← div_eq_inv_mul,
        div_le_one (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos n)))]
      exact Real.sqrt_le_sqrt (by linarith [rordam_eps_pos n])
    nlinarith [Real.sqrt_nonneg t]
  have h2 : ‖(x₀ : Unitization ℂ A) * S‖ ≤ Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))) := by
    have hle_w : S * ((x₀ * x₀ : A) : Unitization ℂ A) * S ≤
        S * (w : Unitization ℂ A) * S :=
      hS_sa.conjugate_le_conjugate (Unitization.inr_mono hx₀_sq_le)
    have hSwS_norm : ‖S * (w : Unitization ℂ A) * S‖ ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
      dsimp [S]
      have hcs := hsFun_c.continuousOn (s := spectrum ℝ (w : Unitization ℂ A))
      have hid : (w : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (w : Unitization ℂ A) :=
        (cfc_id' ℝ (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ)).symm
      conv_lhs => enter [1, 1, 2]; rw [hid]
      rw [← cfc_mul sFun (fun t : ℝ ↦ t) (w : Unitization ℂ A) hcs continuousOn_id,
        ← cfc_mul (fun t : ℝ ↦ sFun t * t) sFun (w : Unitization ℂ A)
          (hcs.mul continuousOn_id) hcs]
      refine norm_cfc_le (Real.sqrt_nonneg _) fun t ht ↦ ?_
      have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
      have hval : sFun t * t * sFun t = (rordamInvSqrt n t - rordamInvSqrt m t) * t := by
        rw [mul_right_comm, Real.mul_self_sqrt (hk_nn t)]
      rw [hval, Real.norm_of_nonneg (mul_nonneg (hk_nn t) ht0)]
      dsimp [rordamInvSqrt]
      rw [max_eq_left ht0]
      set aₙ := Real.sqrt (t + 1 / ((n : ℝ) + 1))
      set aₘ := Real.sqrt (t + 1 / ((m : ℝ) + 1))
      have haₙ_pos : 0 < aₙ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos n))
      have haₘ_pos : 0 < aₘ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m))
      have ha_diff : aₘ - aₙ ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
        have hsq : t + 1 / ((m : ℝ) + 1) ≤ (aₙ + Real.sqrt (1 / ((m : ℝ) + 1))) ^ 2 := by
          have h1' : aₙ ^ 2 = t + 1 / ((n : ℝ) + 1) :=
            Real.sq_sqrt (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos n)).le
          have h2' : Real.sqrt (1 / ((m : ℝ) + 1)) ^ 2 = 1 / ((m : ℝ) + 1) :=
            Real.sq_sqrt (rordam_eps_pos m).le
          nlinarith [rordam_eps_pos n, Real.sqrt_nonneg (1 / ((m : ℝ) + 1))]
        have hle_sum : aₘ ≤ aₙ + Real.sqrt (1 / ((m : ℝ) + 1)) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        linarith
      have ht_le : t ≤ aₙ * aₘ := by
        have hsq : t ^ 2 ≤ (aₙ * aₘ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos n)).le,
            Real.sq_sqrt (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m)).le]
          nlinarith [rordam_eps_pos n, rordam_eps_pos m]
        nlinarith [mul_pos haₙ_pos haₘ_pos]
      have hrew : (aₙ⁻¹ - aₘ⁻¹) * t = (t / (aₙ * aₘ)) * (aₘ - aₙ) := by field_simp
      rw [hrew]
      have hratio : t / (aₙ * aₘ) ≤ 1 := (div_le_one (mul_pos haₙ_pos haₘ_pos)).mpr ht_le
      have hdiff_nn : 0 ≤ aₘ - aₙ := by
        have : aₙ ≤ aₘ := Real.sqrt_le_sqrt (by linarith)
        linarith
      exact (mul_le_mul hratio ha_diff hdiff_nn zero_le_one).trans_eq (one_mul _)
    have hsq_norm : ‖(x₀ : Unitization ℂ A) * S‖ ^ 2 ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
      rw [sq, ← CStarRing.norm_star_mul_self]
      have hstar : star ((x₀ : Unitization ℂ A) * S) * ((x₀ : Unitization ℂ A) * S) =
          S * ((x₀ * x₀ : A) : Unitization ℂ A) * S := by
        rw [star_mul, hS_sa.star_eq, (hx₀.isSelfAdjoint.inr ℂ).star_eq,
          Unitization.inr_mul]; noncomm_ring
      rw [hstar]
      exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle_w
        (hstar ▸ star_mul_self_nonneg ((x₀ : Unitization ℂ A) * S))).trans hSwS_norm
    exact Real.le_sqrt_of_sq_le hsq_norm
  rw [← Unitization.norm_inr (𝕜 := ℂ), Unitization.inr_sub,
    rordamSeq_inr hx hx₀ hw n, rordamSeq_inr hx hx₀ hw m]
  have hz₁_inr : CFC.sqrt (x : Unitization ℂ A) =
      (z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A) := by
    rw [← inr_sqrt_eq hx, hz₁_mul, Unitization.inr_mul]
  have hfact :
      CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt n) (w : Unitization ℂ A) *
        CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) -
      CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
        CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) =
      (z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * S) *
        (S * CFC.sqrt (x₀ : Unitization ℂ A)) * (g : Unitization ℂ A) := by
    rw [hz₁_inr]
    calc (z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A) *
            cfc (rordamInvSqrt n) (w : Unitization ℂ A) * CFC.sqrt (x₀ : Unitization ℂ A) *
            (g : Unitization ℂ A) -
          (z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A) *
            cfc (rordamInvSqrt m) (w : Unitization ℂ A) * CFC.sqrt (x₀ : Unitization ℂ A) *
            (g : Unitization ℂ A)
        = (z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A) *
            (cfc (rordamInvSqrt n) (w : Unitization ℂ A) -
              cfc (rordamInvSqrt m) (w : Unitization ℂ A)) *
            CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) := by noncomm_ring
      _ = (z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * S) *
            (S * CFC.sqrt (x₀ : Unitization ℂ A)) * (g : Unitization ℂ A) := by
          rw [← hS_sq]; noncomm_ring
  rw [hfact]
  calc ‖(z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * S) *
          (S * CFC.sqrt (x₀ : Unitization ℂ A)) * (g : Unitization ℂ A)‖
      ≤ ‖(z₁ : Unitization ℂ A)‖ * ‖(x₀ : Unitization ℂ A) * S‖ *
          ‖S * CFC.sqrt (x₀ : Unitization ℂ A)‖ * ‖(g : Unitization ℂ A)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
            (norm_nonneg _))) (norm_nonneg _))
    _ ≤ ‖z₁‖ * Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))) * 1 * 1 := by
        rw [Unitization.norm_inr, Unitization.norm_inr]
        have h12 : ‖z₁‖ * ‖(x₀ : Unitization ℂ A) * S‖ ≤
            ‖z₁‖ * Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg z₁)
        have h123 := mul_le_mul h12 h1 (norm_nonneg _) (by positivity)
        exact mul_le_mul h123 hg1 (norm_nonneg g) (by positivity)
    _ = ‖z₁‖ * Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))) := by ring

private lemma rordamSeq_mul_star_diff_le {x x₀ b g w z₁ : A} (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀)
    (hg : 0 ≤ g) (hw : 0 ≤ w) (hw_eq : w = CFC.sqrt x₀ * (g * b * g) * CFC.sqrt x₀)
    (hx₀_sq_le : x₀ * x₀ ≤ w) (hz₁_mul : CFC.sqrt x = z₁ * x₀) (m : ℕ) :
    ‖(x : Unitization ℂ A) - ((rordamSeq x x₀ g w m : A) : Unitization ℂ A) *
      (b : Unitization ℂ A) * star ((rordamSeq x x₀ g w m : A) : Unitization ℂ A)‖ ≤
      ‖z₁‖ ^ 2 * (1 / ((m : ℝ) + 1)) := by
  rw [rordamSeq_inr hx hx₀ hw m]
  have hprod : (CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
        CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A)) * (b : Unitization ℂ A) *
      star (CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
        CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A)) =
      CFC.sqrt (x : Unitization ℂ A) *
        (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) *
          cfc (rordamInvSqrt m) (w : Unitization ℂ A)) *
        CFC.sqrt (x : Unitization ℂ A) := by
    rw [star_mul, star_mul, star_mul, (hg.isSelfAdjoint.inr ℂ).star_eq,
      (CFC.sqrt_nonneg (x₀ : Unitization ℂ A)).isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg (x : Unitization ℂ A)).isSelfAdjoint.star_eq,
      (IsSelfAdjoint.cfc (f := rordamInvSqrt m) (a := (w : Unitization ℂ A))).star_eq]
    have hw_inr : CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) *
        (b : Unitization ℂ A) * (g : Unitization ℂ A) * CFC.sqrt (x₀ : Unitization ℂ A) =
        (w : Unitization ℂ A) := by
      rw [← inr_sqrt_eq hx₀, ← Unitization.inr_mul, ← Unitization.inr_mul,
        ← Unitization.inr_mul, ← Unitization.inr_mul, hw_eq]; simp only [mul_assoc]
    calc CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
            CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) * (b : Unitization ℂ A) *
            ((g : Unitization ℂ A) * (CFC.sqrt (x₀ : Unitization ℂ A) *
              (cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
                CFC.sqrt (x : Unitization ℂ A))))
        = CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
            (CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) * (b : Unitization ℂ A) *
              (g : Unitization ℂ A) * CFC.sqrt (x₀ : Unitization ℂ A)) *
            cfc (rordamInvSqrt m) (w : Unitization ℂ A) * CFC.sqrt (x : Unitization ℂ A) := by
            noncomm_ring
      _ = CFC.sqrt (x : Unitization ℂ A) *
            (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) *
              cfc (rordamInvSqrt m) (w : Unitization ℂ A)) *
            CFC.sqrt (x : Unitization ℂ A) := by rw [hw_inr]; noncomm_ring
  rw [hprod]
  let hFun : ℝ → ℝ := fun t ↦ Real.sqrt ((1 / ((m : ℝ) + 1)) / (max t 0 + 1 / ((m : ℝ) + 1)))
  have hh_c : Continuous hFun :=
    Real.continuous_sqrt.comp (continuous_const.div
      ((continuous_id.max continuous_const).add continuous_const)
      fun t ↦ ne_of_gt (add_pos_of_nonneg_of_pos (le_max_right t 0) (rordam_eps_pos m)))
  let H : Unitization ℂ A := cfc hFun (w : Unitization ℂ A)
  have hH_sa : IsSelfAdjoint H := IsSelfAdjoint.cfc
  have hrem : (1 : Unitization ℂ A) - cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
      (w : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) = H * H := by
    dsimp [H]
    have hcr := (continuous_rordamInvSqrt m).continuousOn (s := spectrum ℝ (w : Unitization ℂ A))
    have hid : (w : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (w : Unitization ℂ A) :=
      (cfc_id' ℝ (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ)).symm
    conv_lhs => enter [2, 1, 2]; rw [hid]
    rw [← cfc_mul (rordamInvSqrt m) (fun t : ℝ ↦ t) (w : Unitization ℂ A) hcr continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ rordamInvSqrt m t * t) (rordamInvSqrt m) (w : Unitization ℂ A)
        (hcr.mul continuousOn_id) hcr,
      ← cfc_one ℝ (w : Unitization ℂ A) (ha := hw.isSelfAdjoint.inr ℂ),
      ← cfc_sub (1 : ℝ → ℝ) (fun t : ℝ ↦ rordamInvSqrt m t * t * rordamInvSqrt m t)
        (w : Unitization ℂ A) continuousOn_const ((hcr.mul continuousOn_id).mul hcr),
      ← cfc_mul hFun hFun (w : Unitization ℂ A) hh_c.continuousOn hh_c.continuousOn]
    refine cfc_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
    have hden : 0 < t + 1 / ((m : ℝ) + 1) := add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m)
    dsimp [hFun, rordamInvSqrt]
    rw [max_eq_left ht0,
      Real.mul_self_sqrt (div_nonneg (rordam_eps_pos m).le hden.le),
      mul_right_comm, ← mul_inv, Real.mul_self_sqrt hden.le]
    field_simp
    ring
  have hdiff_eq : (x : Unitization ℂ A) -
      CFC.sqrt (x : Unitization ℂ A) *
        (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) *
          cfc (rordamInvSqrt m) (w : Unitization ℂ A)) *
        CFC.sqrt (x : Unitization ℂ A) =
      (z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * H) *
        star ((z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * H)) := by
    have hx_sq : (x : Unitization ℂ A) =
        CFC.sqrt (x : Unitization ℂ A) * (1 : Unitization ℂ A) *
          CFC.sqrt (x : Unitization ℂ A) := by
      rw [mul_one, CFC.sqrt_mul_sqrt_self (x : Unitization ℂ A) (Unitization.inr_nonneg _ hx)]
    have hz₁_inr : CFC.sqrt (x : Unitization ℂ A) =
        (z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A) := by
      rw [← inr_sqrt_eq hx, hz₁_mul, Unitization.inr_mul]
    have hz₁_star : star ((z₁ : Unitization ℂ A) * (x₀ : Unitization ℂ A)) =
        CFC.sqrt (x : Unitization ℂ A) := by
      rw [← hz₁_inr, (CFC.sqrt_nonneg (x : Unitization ℂ A)).isSelfAdjoint.star_eq]
    calc (x : Unitization ℂ A) -
          CFC.sqrt (x : Unitization ℂ A) *
            (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) *
              cfc (rordamInvSqrt m) (w : Unitization ℂ A)) *
            CFC.sqrt (x : Unitization ℂ A)
        = CFC.sqrt (x : Unitization ℂ A) * (H * H) * CFC.sqrt (x : Unitization ℂ A) := by
            rw [← hrem]; nth_rw 1 [hx_sq]; noncomm_ring
      _ = ((z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * H)) *
            star ((z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * H)) := by
            rw [← mul_assoc (z₁ : Unitization ℂ A), star_mul, hH_sa.star_eq, hz₁_star, hz₁_inr]
            noncomm_ring
  have hHwH : ‖H * (w : Unitization ℂ A) * H‖ ≤ 1 / ((m : ℝ) + 1) := by
    dsimp [H]
    have hid : (w : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (w : Unitization ℂ A) :=
      (cfc_id' ℝ (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ)).symm
    conv_lhs => enter [1, 1, 2]; rw [hid]
    rw [← cfc_mul hFun (fun t : ℝ ↦ t) (w : Unitization ℂ A) hh_c.continuousOn continuousOn_id,
      ← cfc_mul (fun t : ℝ ↦ hFun t * t) hFun (w : Unitization ℂ A)
        (hh_c.continuousOn.mul continuousOn_id) hh_c.continuousOn]
    refine norm_cfc_le (rordam_eps_pos m).le fun t ht ↦ ?_
    have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
    have hden : 0 < t + 1 / ((m : ℝ) + 1) := add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m)
    have hval : hFun t * t * hFun t = (1 / ((m : ℝ) + 1)) * (t / (t + 1 / ((m : ℝ) + 1))) := by
      rw [mul_right_comm]
      dsimp [hFun]
      rw [max_eq_left ht0, Real.mul_self_sqrt (div_nonneg (rordam_eps_pos m).le hden.le)]
      ring
    rw [hval, Real.norm_of_nonneg (by positivity)]
    have hratio : t / (t + 1 / ((m : ℝ) + 1)) ≤ 1 :=
      (div_le_one hden).mpr (by linarith [rordam_eps_pos m])
    exact (mul_le_mul_of_nonneg_left hratio (rordam_eps_pos m).le).trans_eq (mul_one _)
  have hx0H_sq : ‖(x₀ : Unitization ℂ A) * H‖ ^ 2 ≤ 1 / ((m : ℝ) + 1) := by
    rw [sq, ← CStarRing.norm_star_mul_self]
    have hstar : star ((x₀ : Unitization ℂ A) * H) * ((x₀ : Unitization ℂ A) * H) =
        H * ((x₀ * x₀ : A) : Unitization ℂ A) * H := by
      rw [star_mul, hH_sa.star_eq, (hx₀.isSelfAdjoint.inr ℂ).star_eq,
        Unitization.inr_mul]; noncomm_ring
    rw [hstar]
    exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (hH_sa.conjugate_le_conjugate (Unitization.inr_mono hx₀_sq_le))
      (hstar ▸ star_mul_self_nonneg ((x₀ : Unitization ℂ A) * H))).trans hHwH
  rw [hdiff_eq, CStarRing.norm_self_mul_star, ← sq]
  calc ‖(z₁ : Unitization ℂ A) * ((x₀ : Unitization ℂ A) * H)‖ ^ 2
      ≤ (‖(z₁ : Unitization ℂ A)‖ * ‖(x₀ : Unitization ℂ A) * H‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le _ _) 2
    _ = ‖z₁‖ ^ 2 * ‖(x₀ : Unitization ℂ A) * H‖ ^ 2 := by rw [mul_pow, Unitization.norm_inr]
    _ ≤ ‖z₁‖ ^ 2 * (1 / ((m : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hx0H_sq (sq_nonneg _)

private lemma rordamInvSqrt_mul_sub_sqrt_le {w : A} (hw : 0 ≤ w) (m : ℕ) :
    ‖cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) -
      CFC.sqrt (w : Unitization ℂ A)‖ ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
  rw [sqrt_eq_cfc_unitization (Unitization.inr_nonneg _ hw)]
  have hcr := (continuous_rordamInvSqrt m).continuousOn (s := spectrum ℝ (w : Unitization ℂ A))
  have hcs : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0))
      (spectrum ℝ (w : Unitization ℂ A)) :=
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
  have hid : (w : Unitization ℂ A) = cfc (fun t : ℝ ↦ t) (w : Unitization ℂ A) :=
    (cfc_id' ℝ (w : Unitization ℂ A) (hw.isSelfAdjoint.inr ℂ)).symm
  conv_lhs => enter [1, 1, 2]; rw [hid]
  rw [← cfc_mul (rordamInvSqrt m) (fun t : ℝ ↦ t) (w : Unitization ℂ A) hcr continuousOn_id,
    ← cfc_sub (fun t : ℝ ↦ rordamInvSqrt m t * t) (fun t : ℝ ↦ Real.sqrt (max t 0))
      (w : Unitization ℂ A) (hcr.mul continuousOn_id) hcs]
  refine norm_cfc_le (Real.sqrt_nonneg _) fun t ht ↦ ?_
  have ht0 : 0 ≤ t := spectrum_nonneg_of_nonneg (Unitization.inr_nonneg _ hw) ht
  dsimp [rordamInvSqrt]
  rw [max_eq_left ht0]
  set aₘ := Real.sqrt (t + 1 / ((m : ℝ) + 1))
  have haₘ_pos : 0 < aₘ := Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos ht0 (rordam_eps_pos m))
  have hrew : aₘ⁻¹ * t - Real.sqrt t =
      -(Real.sqrt t / aₘ * (aₘ - Real.sqrt t)) := by
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    field_simp
    nlinarith
  have hdiff_nn : 0 ≤ aₘ - Real.sqrt t :=
    sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith [rordam_eps_pos m]))
  have hdiff_le : aₘ - Real.sqrt t ≤ Real.sqrt (1 / ((m : ℝ) + 1)) := by
    have hsq : t + 1 / ((m : ℝ) + 1) ≤ (Real.sqrt t + Real.sqrt (1 / ((m : ℝ) + 1))) ^ 2 := by
      have h1' : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0
      have h2' : Real.sqrt (1 / ((m : ℝ) + 1)) ^ 2 = 1 / ((m : ℝ) + 1) :=
        Real.sq_sqrt (rordam_eps_pos m).le
      nlinarith [Real.sqrt_nonneg t, Real.sqrt_nonneg (1 / ((m : ℝ) + 1))]
    have hle := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    linarith
  have hratio : Real.sqrt t / aₘ ≤ 1 :=
    (div_le_one haₘ_pos).mpr (Real.sqrt_le_sqrt (by linarith [rordam_eps_pos m]))
  rw [hrew, abs_neg, abs_of_nonneg (by positivity)]
  exact (mul_le_mul hratio hdiff_le hdiff_nn zero_le_one).trans_eq (one_mul _)

/-- Core Rørdam contraction construction: given $0 \le a, b, g$ with $\|g\| \le 1$,
$0 < \delta < \varepsilon$, and $(a - \delta)_+ \le g b g$, produces a contraction $d \in A$
satisfying both $(a - \varepsilon)_+ = d b d^*$ and the exact polar identity
$d b^{1/2} T^* = (a - \varepsilon)_+^{1/2} (T T^*)^{1/2}$ where
$T = (a - \delta)_+^{1/2} g b^{1/2}$. -/
private lemma exists_rordam_contraction_of_cutDown_le {a b g : A}
    (hb : 0 ≤ b) (hg : 0 ≤ g) (hg1 : ‖g‖ ≤ 1)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ < ε) (hle : CStarAlgebra.cutDown δ a ≤ g * b * g) :
    let x₀ := CStarAlgebra.cutDown δ a
    let T := CFC.sqrt x₀ * g * CFC.sqrt b
    ∃ d : A, ‖d‖ ≤ 1 ∧ CStarAlgebra.cutDown ε a = d * b * star d ∧
      d * CFC.sqrt b * star T = CFC.sqrt (CStarAlgebra.cutDown ε a) * CFC.sqrt (T * star T) := by
  have hε : 0 < ε := hδ.trans hδε
  let x₀ : A := CStarAlgebra.cutDown δ a
  let x : A := CStarAlgebra.cutDown ε a
  let T : A := CFC.sqrt x₀ * g * CFC.sqrt b
  let w : A := T * star T
  have hx₀_nn : 0 ≤ x₀ := CStarAlgebra.cutDown_nonneg δ a
  have hx_nn : 0 ≤ x := CStarAlgebra.cutDown_nonneg ε a
  have hw_nn : 0 ≤ w := mul_star_self_nonneg T
  have hw_eq : w = CFC.sqrt x₀ * (g * b * g) * CFC.sqrt x₀ := by
    dsimp [w, T]
    rw [star_mul, star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, hg.isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg x₀).isSelfAdjoint.star_eq]
    calc CFC.sqrt x₀ * g * CFC.sqrt b * (CFC.sqrt b * (g * CFC.sqrt x₀))
        = CFC.sqrt x₀ * g * (CFC.sqrt b * CFC.sqrt b) * g * CFC.sqrt x₀ := by noncomm_ring
      _ = CFC.sqrt x₀ * (g * b * g) * CFC.sqrt x₀ := by
          rw [CFC.sqrt_mul_sqrt_self b hb]; noncomm_ring
  have hx₀_sq_le_w : x₀ * x₀ ≤ w := by
    rw [hw_eq]
    have hconj := (CFC.sqrt_nonneg x₀).isSelfAdjoint.conjugate_le_conjugate hle
    have hlhs : CFC.sqrt x₀ * x₀ * CFC.sqrt x₀ = x₀ * x₀ := by
      calc CFC.sqrt x₀ * x₀ * CFC.sqrt x₀
          = CFC.sqrt x₀ * (CFC.sqrt x₀ * CFC.sqrt x₀) * CFC.sqrt x₀ := by
            rw [CFC.sqrt_mul_sqrt_self x₀ hx₀_nn]
        _ = (CFC.sqrt x₀ * CFC.sqrt x₀) * (CFC.sqrt x₀ * CFC.sqrt x₀) := by noncomm_ring
        _ = x₀ * x₀ := by rw [CFC.sqrt_mul_sqrt_self x₀ hx₀_nn]
    rwa [hlhs] at hconj
  have hx₀_le_sqrt_w : (x₀ : Unitization ℂ A) ≤ CFC.sqrt (w : Unitization ℂ A) := by
    have hsq : ((x₀ * x₀ : A) : Unitization ℂ A) ≤ (w : Unitization ℂ A) :=
      Unitization.inr_mono hx₀_sq_le_w
    have hle_sqrt := CFC.sqrt_le_sqrt ((x₀ * x₀ : A) : Unitization ℂ A) (w : Unitization ℂ A) hsq
    rw [Unitization.inr_mul, CFC.sqrt_mul_self (x₀ : Unitization ℂ A)
      (Unitization.inr_nonneg _ hx₀_nn)] at hle_sqrt
    exact hle_sqrt
  have hx_le_x₀ : x ≤ x₀ := by
    dsimp [x, x₀]; rw [CStarAlgebra.cutDown_def, CStarAlgebra.cutDown_def]
    refine cfcₙ_mono (fun t _ ↦ ?_) (CStarAlgebra.continuous_cutFun ε).continuousOn
      (CStarAlgebra.continuous_cutFun δ).continuousOn
      (CStarAlgebra.cutFun_zero_of_nonneg hε.le) (CStarAlgebra.cutFun_zero_of_nonneg hδ.le)
    rw [CStarAlgebra.cutFun_apply, CStarAlgebra.cutFun_apply]
    exact max_le_max_right 0 (by linarith)
  have hx_le_sqrt_w : (x : Unitization ℂ A) ≤ CFC.sqrt (w : Unitization ℂ A) :=
    (Unitization.inr_mono hx_le_x₀).trans hx₀_le_sqrt_w
  let f₁ : ℝ → ℝ := fun t ↦ Real.sqrt (CStarAlgebra.cutFun ε t) / max (t - δ) (ε - δ)
  have hf₁_cont : Continuous f₁ :=
    (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun ε)).div
      ((continuous_id.sub continuous_const).max continuous_const)
      fun t ↦ ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hδε) (le_max_right _ _))
  have hf₁_zero : f₁ 0 = 0 := by
    dsimp [f₁]; rw [CStarAlgebra.cutFun_zero_of_nonneg hε.le, Real.sqrt_zero, zero_div]
  let z₁ : A := cfcₙ f₁ a
  have hz₁_mul : CFC.sqrt x = z₁ * x₀ := by
    rw [sqrt_cutDown_eq_cfcₙ hε]
    dsimp [z₁, x₀]; rw [CStarAlgebra.cutDown_def,
      ← cfcₙ_mul f₁ (CStarAlgebra.cutFun δ) a hf₁_cont.continuousOn hf₁_zero
        (CStarAlgebra.continuous_cutFun δ).continuousOn (CStarAlgebra.cutFun_zero_of_nonneg hδ.le)]
    refine cfcₙ_congr fun t _ ↦ ?_
    dsimp [f₁]
    by_cases htε : t ≤ ε
    · rw [CStarAlgebra.cutFun_apply ε t, max_eq_right (sub_nonpos.mpr htε), Real.sqrt_zero,
        zero_div, zero_mul]
    · push Not at htε
      have htd : ε - δ ≤ t - δ := by linarith
      rw [max_eq_left htd, CStarAlgebra.cutFun_apply δ t,
        max_eq_left (le_trans (sub_pos.mpr hδε).le htd),
        div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (sub_pos.mpr hδε) htd))]
  let d : ℕ → A := rordamSeq x x₀ g w
  have hd_norm : ∀ m : ℕ, ‖d m‖ ≤ 1 := fun m ↦
    rordamSeq_norm_le hx_nn hx₀_nn hw_nn hg1 hx_le_sqrt_w hx₀_le_sqrt_w m
  have hd_cauchy : CauchySeq d := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    have htend : Tendsto (fun m : ℕ ↦ ‖z₁‖ * Real.sqrt (Real.sqrt (1 / ((m : ℝ) + 1))))
        atTop (𝓝 (‖z₁‖ * Real.sqrt (Real.sqrt 0))) := by
      refine Tendsto.const_mul ‖z₁‖ (Real.continuous_sqrt.continuousAt.tendsto.comp
        (Real.continuous_sqrt.continuousAt.tendsto.comp ?_))
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [Real.sqrt_zero, mul_zero] at htend
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) η hη
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      have hdiff :=
        rordamSeq_diff_le hx_nn hx₀_nn hw_nn hg1 hx₀_sq_le_w hx₀_le_sqrt_w hz₁_mul hmn
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
      exact hdiff.trans_lt hNm
    · have hdiff :=
        rordamSeq_diff_le hx_nn hx₀_nn hw_nn hg1 hx₀_sq_le_w hx₀_le_sqrt_w hz₁_mul hnm
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact hdiff.trans_lt hNn
  obtain ⟨d_lim, hd_lim⟩ := cauchySeq_tendsto_of_complete hd_cauchy
  have hd_lim_norm : ‖d_lim‖ ≤ 1 :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hd_lim)
      (Eventually.of_forall hd_norm)
  have hd_lim_inr : Tendsto (fun m ↦ (d m : Unitization ℂ A)) atTop
      (𝓝 (d_lim : Unitization ℂ A)) := tendsto_inr hd_lim
  have hmul_eq : x = d_lim * b * star d_lim := by
    have htend_lhs : Tendsto (fun m ↦ (d m : Unitization ℂ A) * (b : Unitization ℂ A) *
        star (d m : Unitization ℂ A)) atTop
        (𝓝 ((d_lim : Unitization ℂ A) * (b : Unitization ℂ A) *
          star (d_lim : Unitization ℂ A))) :=
      (hd_lim_inr.mul tendsto_const_nhds).mul (continuous_star.continuousAt.tendsto.comp hd_lim_inr)
    have htend_rhs : Tendsto (fun m ↦ (d m : Unitization ℂ A) * (b : Unitization ℂ A) *
        star (d m : Unitization ℂ A)) atTop (𝓝 (x : Unitization ℂ A)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have ht0 : Tendsto (fun m : ℕ ↦ ‖z₁‖ ^ 2 * (1 / ((m : ℝ) + 1))) atTop (𝓝 (‖z₁‖ ^ 2 * 0)) :=
        Tendsto.const_mul (‖z₁‖ ^ 2) tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at ht0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) η hη
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev]
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
      exact (rordamSeq_mul_star_diff_le hx_nn hx₀_nn hg hw_nn hw_eq hx₀_sq_le_w hz₁_mul m).trans_lt
        hNm
    have heq_U := tendsto_nhds_unique htend_rhs htend_lhs
    rw [← Unitization.inr_star, ← Unitization.inr_mul, ← Unitization.inr_mul] at heq_U
    exact Unitization.inr_injective heq_U
  have hpolar : d_lim * CFC.sqrt b * star T = CFC.sqrt x * CFC.sqrt w := by
    have htend_lhs : Tendsto (fun m ↦ (d m : Unitization ℂ A) * CFC.sqrt (b : Unitization ℂ A) *
        star (T : Unitization ℂ A)) atTop
        (𝓝 ((d_lim : Unitization ℂ A) * CFC.sqrt (b : Unitization ℂ A) *
          star (T : Unitization ℂ A))) :=
      (hd_lim_inr.mul tendsto_const_nhds).mul tendsto_const_nhds
    have hprod_m : ∀ m : ℕ,
        (d m : Unitization ℂ A) * CFC.sqrt (b : Unitization ℂ A) * star (T : Unitization ℂ A) =
        CFC.sqrt (x : Unitization ℂ A) *
          (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A)) := fun m ↦ by
      rw [rordamSeq_inr hx_nn hx₀_nn hw_nn m]
      have hT_inr : CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) *
          CFC.sqrt (b : Unitization ℂ A) = (T : Unitization ℂ A) := by
        rw [← inr_sqrt_eq hx₀_nn, ← inr_sqrt_eq hb, ← Unitization.inr_mul, ← Unitization.inr_mul]
      have hw_T : (T : Unitization ℂ A) * star (T : Unitization ℂ A) = (w : Unitization ℂ A) := by
        rw [← Unitization.inr_star, ← Unitization.inr_mul]
      calc CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
              CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) *
              CFC.sqrt (b : Unitization ℂ A) * star (T : Unitization ℂ A)
          = CFC.sqrt (x : Unitization ℂ A) * cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
              (CFC.sqrt (x₀ : Unitization ℂ A) * (g : Unitization ℂ A) *
                CFC.sqrt (b : Unitization ℂ A)) * star (T : Unitization ℂ A) := by noncomm_ring
        _ = CFC.sqrt (x : Unitization ℂ A) *
              (cfc (rordamInvSqrt m) (w : Unitization ℂ A) *
                ((T : Unitization ℂ A) * star (T : Unitization ℂ A))) := by
              rw [hT_inr]; noncomm_ring
        _ = CFC.sqrt (x : Unitization ℂ A) *
              (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A)) := by rw [hw_T]
    have htend_rhs : Tendsto (fun m ↦ (d m : Unitization ℂ A) * CFC.sqrt (b : Unitization ℂ A) *
        star (T : Unitization ℂ A)) atTop
        (𝓝 (CFC.sqrt (x : Unitization ℂ A) * CFC.sqrt (w : Unitization ℂ A))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      have ht0 : Tendsto (fun m : ℕ ↦ (‖CFC.sqrt x‖ + 1) * Real.sqrt (1 / ((m : ℝ) + 1)))
          atTop (𝓝 ((‖CFC.sqrt x‖ + 1) * Real.sqrt 0)) :=
        Tendsto.const_mul (‖CFC.sqrt x‖ + 1)
          (Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat)
      simp only [Real.sqrt_zero, mul_zero] at ht0
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) η hη
      refine ⟨N, fun m hm ↦ ?_⟩
      rw [dist_eq_norm, hprod_m m, ← mul_sub]
      have hNm := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNm
      calc ‖CFC.sqrt (x : Unitization ℂ A) *
              (cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) -
                CFC.sqrt (w : Unitization ℂ A))‖
          ≤ ‖CFC.sqrt (x : Unitization ℂ A)‖ *
              ‖cfc (rordamInvSqrt m) (w : Unitization ℂ A) * (w : Unitization ℂ A) -
                CFC.sqrt (w : Unitization ℂ A)‖ := norm_mul_le _ _
        _ ≤ (‖CFC.sqrt x‖ + 1) * Real.sqrt (1 / ((m : ℝ) + 1)) := by
            rw [← inr_sqrt_eq hx_nn, Unitization.norm_inr]
            exact mul_le_mul (by linarith) (rordamInvSqrt_mul_sub_sqrt_le hw_nn m)
              (norm_nonneg _) (by positivity)
        _ < η := hNm
    have heq_U := tendsto_nhds_unique htend_lhs htend_rhs
    rw [← inr_sqrt_eq hb, ← inr_sqrt_eq hx_nn, ← inr_sqrt_eq hw_nn, ← Unitization.inr_star,
      ← Unitization.inr_mul, ← Unitization.inr_mul, ← Unitization.inr_mul] at heq_U
    exact Unitization.inr_injective heq_U
  exact ⟨d_lim, hd_lim_norm, hmul_eq, hpolar⟩

end RordamCore

/-! ### Theorem 2.1 (1) and Polar-Proximity Refinement -/

section MainTheorems

/-- **Theorem 2.1 (1)** (`\label{thm:2.1}`, Rørdam's contraction lemma): if $a, b \in A_+$ satisfy
$\|a - b\| < \varepsilon$, then there exists a contraction $d \in A$ ($\|d\| \le 1$) with
$(a - \varepsilon)_+ = d b d^*$. -/
theorem exists_contraction_cutDown_eq_mul_star {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {ε : ℝ} (hε : 0 < ε) (hnorm : ‖a - b‖ < ε) :
    ∃ d : A, ‖d‖ ≤ 1 ∧ CStarAlgebra.cutDown ε a = d * b * star d := by
  let δ : ℝ := (‖a - b‖ + ε) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith [norm_nonneg (a - b)]
  have hnorm_lt_δ : ‖a - b‖ < δ := by dsimp [δ]; linarith
  have hδ_lt_ε : δ < ε := by dsimp [δ]; linarith
  have hle : (a : Unitization ℂ A) ≤
      (b : Unitization ℂ A) + ‖a - b‖ • (1 : Unitization ℂ A) := by
    have hdiff := ((ha.isSelfAdjoint.sub hb.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, Unitization.inr_sub, ← Unitization.inr_sub,
      Unitization.norm_inr, Unitization.inr_sub] at hdiff
    exact sub_le_iff_le_add'.mp hdiff
  obtain ⟨g, hg_nn, hg1, hcut_le⟩ :=
    cutDown_le_conj_of_inr_le_add_smul ha (norm_nonneg _) hnorm_lt_δ hle
  obtain ⟨d, hd1, hmul, _⟩ :=
    exists_rordam_contraction_of_cutDown_le hb hg_nn hg1 hδ_pos hδ_lt_ε hcut_le
  exact ⟨d, hd1, hmul⟩

private def rordamShiftFun (ε t : ℝ) : ℝ :=
  Real.sqrt (CStarAlgebra.cutFun (ε / 2) t / max (t - ε / 4) (ε / 4))

private lemma continuous_rordamShiftFun {ε : ℝ} (hε : 0 < ε) : Continuous (rordamShiftFun ε) := by
  refine Real.continuous_sqrt.comp ((CStarAlgebra.continuous_cutFun (ε / 2)).div
    ((continuous_id.sub continuous_const).max continuous_const) fun t ↦ ?_)
  exact ne_of_gt (lt_of_lt_of_le (by positivity) (le_max_right _ _))

private lemma rordamShiftFun_zero {ε : ℝ} (hε : 0 < ε) : rordamShiftFun ε 0 = 0 := by
  dsimp [rordamShiftFun]
  rw [CStarAlgebra.cutFun_zero_of_nonneg (by positivity), zero_div, Real.sqrt_zero]

private lemma rordamShiftFun_nonneg (ε t : ℝ) : 0 ≤ rordamShiftFun ε t :=
  Real.sqrt_nonneg _

private lemma rordamShiftFun_le_one {ε : ℝ} (hε : 0 < ε) (t : ℝ) : rordamShiftFun ε t ≤ 1 := by
  dsimp [rordamShiftFun]
  refine Real.sqrt_le_one.mpr ?_
  rw [div_le_one (lt_of_lt_of_le (by positivity) (le_max_right _ _))]
  by_cases ht : t ≤ ε / 2
  · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr ht)]
    exact le_trans (by positivity) (le_max_right _ _)
  · push Not at ht
    rw [CStarAlgebra.cutFun_apply, max_eq_left (sub_nonneg.mpr ht.le)]
    exact le_trans (by linarith) (le_max_left _ _)

private lemma rordamShiftFun_cutDown_le {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) {ε : ℝ} (hε : 0 < ε)
    (hab : ‖a - b‖ < ε / 4) :
    CStarAlgebra.cutDown (ε / 2) a ≤ cfcₙ (rordamShiftFun ε) a * b * cfcₙ (rordamShiftFun ε) a := by
  let g : A := cfcₙ (rordamShiftFun ε) a
  have hg_nn : 0 ≤ g := cfcₙ_nonneg fun t _ ↦ rordamShiftFun_nonneg ε t
  have hle_ab : (a : Unitization ℂ A) ≤
      (b : Unitization ℂ A) + (ε / 4) • (1 : Unitization ℂ A) := by
    have hdiff := ((ha.isSelfAdjoint.sub hb.isSelfAdjoint).inr ℂ).le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one, Unitization.inr_sub, ← Unitization.inr_sub,
      Unitization.norm_inr, Unitization.inr_sub] at hdiff
    exact sub_le_iff_le_add'.mp
      (hdiff.trans (smul_le_smul_of_nonneg_right hab.le zero_le_one))
  rw [← Unitization.inr_le_inr_iff, Unitization.inr_mul, Unitization.inr_mul]
  have hcut_eq : ((CStarAlgebra.cutDown (ε / 2) a : A) : Unitization ℂ A) =
      (g : Unitization ℂ A) * ((a : Unitization ℂ A) - (ε / 4) • (1 : Unitization ℂ A)) *
        (g : Unitization ℂ A) := by
    have h1 : CStarAlgebra.cutDown (ε / 2) a =
        cfcₙ (fun t ↦ rordamShiftFun ε t * (t - ε / 4) * rordamShiftFun ε t) a := by
      rw [CStarAlgebra.cutDown_def]
      refine cfcₙ_congr fun t _ ↦ ?_
      dsimp [rordamShiftFun]
      rw [mul_right_comm,
        Real.mul_self_sqrt (div_nonneg (CStarAlgebra.cutFun_nonneg (ε / 2) t)
          (le_trans (by positivity) (le_max_right _ _)))]
      by_cases ht : t ≤ ε / 2
      · rw [CStarAlgebra.cutFun_apply, max_eq_right (sub_nonpos.mpr ht), zero_div, zero_mul]
      · push Not at ht
        rw [max_eq_left (show ε / 4 ≤ t - ε / 4 by linarith), CStarAlgebra.cutFun_apply,
          max_eq_left (sub_nonneg.mpr ht.le), div_mul_cancel₀ _ (by linarith)]
    rw [h1, Unitization.real_cfcₙ_eq_cfc_inr a _ (by simp [rordamShiftFun_zero hε]),
      show (g : Unitization ℂ A) = cfc (rordamShiftFun ε) (a : Unitization ℂ A) from
        Unitization.real_cfcₙ_eq_cfc_inr a (rordamShiftFun ε) (rordamShiftFun_zero hε)]
    have hcg := (continuous_rordamShiftFun hε).continuousOn (s := spectrum ℝ (a : Unitization ℂ A))
    have hcs : ContinuousOn (fun t : ℝ ↦ t - ε / 4) (spectrum ℝ (a : Unitization ℂ A)) :=
      (continuous_id.sub continuous_const).continuousOn
    rw [cfc_mul (fun t : ℝ ↦ rordamShiftFun ε t * (t - ε / 4)) (rordamShiftFun ε)
        (a : Unitization ℂ A) (hcg.mul hcs) hcg,
      cfc_mul (rordamShiftFun ε) (fun t : ℝ ↦ t - ε / 4) (a : Unitization ℂ A) hcg hcs,
      cfc_sub (fun t : ℝ ↦ t) (fun _ : ℝ ↦ ε / 4) (a : Unitization ℂ A)
        continuousOn_id continuousOn_const,
      cfc_id' ℝ (a : Unitization ℂ A) (ha.isSelfAdjoint.inr ℂ),
      cfc_const (ε / 4) (a : Unitization ℂ A) (ha.isSelfAdjoint.inr ℂ),
      Algebra.algebraMap_eq_smul_one]
  rw [hcut_eq]
  exact (hg_nn.isSelfAdjoint.inr ℂ).conjugate_le_conjugate (sub_le_iff_le_add.mpr hle_ab)

private def rordamT0Fun (ε t : ℝ) : ℝ :=
  Real.sqrt (CStarAlgebra.cutFun (ε / 2) t) * rordamShiftFun ε t * Real.sqrt (max t 0)

private def rordamKFun (ε t : ℝ) : ℝ :=
  Real.sqrt (CStarAlgebra.cutFun ε t) / max (rordamT0Fun ε t) (ε / 2)

private lemma rordamT0_mul_k_eq {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} (ha : 0 ≤ a) (ha1 : ‖a‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    let T₀ := CFC.sqrt (CStarAlgebra.cutDown (ε / 2) a) * cfcₙ (rordamShiftFun ε) a * CFC.sqrt a
    0 ≤ T₀ ∧ CFC.sqrt (T₀ * star T₀) = T₀ ∧
      T₀ * cfcₙ (rordamKFun ε) a = CFC.sqrt (CStarAlgebra.cutDown ε a) ∧
      ‖cfcₙ (rordamKFun ε) a‖ ≤ 2 / ε := by
  have hhT₀_c : Continuous (rordamT0Fun ε) :=
    ((Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun (ε / 2))).mul
      (continuous_rordamShiftFun hε)).mul
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const))
  have hhT₀_0 : rordamT0Fun ε 0 = 0 := by
    dsimp [rordamT0Fun]; rw [CStarAlgebra.cutFun_zero_of_nonneg (by positivity), Real.sqrt_zero,
      zero_mul, zero_mul]
  have hk_c : Continuous (rordamKFun ε) :=
    (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun ε)).div
      (hhT₀_c.max continuous_const) fun t ↦
        ne_of_gt (lt_of_lt_of_le (half_pos hε) (le_max_right _ _))
  have hk0 : rordamKFun ε 0 = 0 := by
    dsimp [rordamKFun]; rw [CStarAlgebra.cutFun_zero_of_nonneg hε.le, Real.sqrt_zero, zero_div]
  let T₀ : A := CFC.sqrt (CStarAlgebra.cutDown (ε / 2) a) * cfcₙ (rordamShiftFun ε) a * CFC.sqrt a
  have hT₀_eq : T₀ = cfcₙ (rordamT0Fun ε) a := by
    dsimp [T₀]
    rw [sqrt_cutDown_eq_cfcₙ (half_pos hε), sqrt_eq_cfcₙ_real ha]
    have hc1 := (Real.continuous_sqrt.comp (CStarAlgebra.continuous_cutFun (ε / 2))).continuousOn
      (s := quasispectrum ℝ a)
    have h01 : Real.sqrt (CStarAlgebra.cutFun (ε / 2) 0) = 0 := by
      rw [CStarAlgebra.cutFun_zero_of_nonneg (by positivity), Real.sqrt_zero]
    have hc2 := (continuous_rordamShiftFun hε).continuousOn (s := quasispectrum ℝ a)
    have hc3 : ContinuousOn (fun t : ℝ ↦ Real.sqrt (max t 0)) (quasispectrum ℝ a) :=
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn
    rw [← cfcₙ_mul (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun (ε / 2) t)) (rordamShiftFun ε) a
        hc1 h01 hc2 (rordamShiftFun_zero hε),
      ← cfcₙ_mul (fun t : ℝ ↦ Real.sqrt (CStarAlgebra.cutFun (ε / 2) t) * rordamShiftFun ε t)
        (fun t : ℝ ↦ Real.sqrt (max t 0)) a (hc1.mul hc2) (by simp [h01]) hc3 (by simp)]
    rfl
  have hT₀_nn : 0 ≤ T₀ := hT₀_eq ▸ cfcₙ_nonneg fun t _ ↦
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rordamShiftFun_nonneg ε t)) (Real.sqrt_nonneg _)
  have hsqrt_w₀ : CFC.sqrt (T₀ * star T₀) = T₀ :=
    CFC.sqrt_unique (a := T₀ * star T₀) (b := T₀)
      (by rw [hT₀_nn.isSelfAdjoint.star_eq]) hT₀_nn
  have hT₀_mul_k : T₀ * cfcₙ (rordamKFun ε) a = CFC.sqrt (CStarAlgebra.cutDown ε a) := by
    rw [hT₀_eq, sqrt_cutDown_eq_cfcₙ hε,
      ← cfcₙ_mul (rordamT0Fun ε) (rordamKFun ε) a hhT₀_c.continuousOn hhT₀_0 hk_c.continuousOn hk0]
    refine cfcₙ_congr fun t _ ↦ ?_
    dsimp [rordamKFun]
    by_cases ht : t ≤ ε
    · rw [CStarAlgebra.cutFun_apply ε t, max_eq_right (sub_nonpos.mpr ht), Real.sqrt_zero,
        zero_div, mul_zero]
    · push Not at ht
      have hhT₀_ge : ε / 2 ≤ rordamT0Fun ε t := by
        have hsq : (ε / 2) ^ 2 ≤ (rordamT0Fun ε t) ^ 2 := by
          dsimp [rordamT0Fun, rordamShiftFun]
          rw [mul_pow, mul_pow, Real.sq_sqrt (CStarAlgebra.cutFun_nonneg (ε / 2) t),
            Real.sq_sqrt (div_nonneg (CStarAlgebra.cutFun_nonneg (ε / 2) t)
              (le_trans (by positivity) (le_max_right _ _))),
            Real.sq_sqrt (le_max_right t 0),
            CStarAlgebra.cutFun_apply (ε / 2) t, max_eq_left (by linarith),
            max_eq_left (show ε / 4 ≤ t - ε / 4 by linarith),
            max_eq_left (by linarith)]
          have hrat : 1 ≤ t / (t - ε / 4) := (one_le_div (by linarith)).mpr (by linarith)
          have hprod : (t - ε / 2) * ((t - ε / 2) / (t - ε / 4)) * t =
              (t - ε / 2) ^ 2 * (t / (t - ε / 4)) := by ring
          rw [hprod]
          have h1 : (ε / 2) ^ 2 ≤ (t - ε / 2) ^ 2 := by nlinarith
          nlinarith
        have hnn : 0 ≤ rordamT0Fun ε t :=
          mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (rordamShiftFun_nonneg ε t))
            (Real.sqrt_nonneg _)
        nlinarith
      rw [max_eq_left hhT₀_ge, mul_div_cancel₀ _ (ne_of_gt (lt_of_lt_of_le (half_pos hε) hhT₀_ge))]
  have hk_norm : ‖cfcₙ (rordamKFun ε) a‖ ≤ 2 / ε := by
    refine norm_cfcₙ_le fun t ht ↦ ?_
    have ht_norm :=
      NonUnitalIsometricContinuousFunctionalCalculus.norm_quasispectrum_le a ht ha.isSelfAdjoint
    rw [Real.norm_eq_abs, abs_le] at ht_norm
    have ht1 : t ≤ 1 := ht_norm.2.trans ha1
    dsimp [rordamKFun]
    rw [abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (le_trans (half_pos hε).le (le_max_right _ _)))]
    have hnum : Real.sqrt (CStarAlgebra.cutFun ε t) ≤ 1 := by
      refine Real.sqrt_le_one.mpr ?_
      rw [CStarAlgebra.cutFun_apply]
      exact max_le (by linarith) zero_le_one
    have hden : ε / 2 ≤ max (rordamT0Fun ε t) (ε / 2) := le_max_right _ _
    calc Real.sqrt (CStarAlgebra.cutFun ε t) / max (rordamT0Fun ε t) (ε / 2)
        ≤ 1 / (ε / 2) := div_le_div₀ zero_le_one hnum (half_pos hε) hden
      _ = 2 / ε := by field_simp
  exact ⟨hT₀_nn, hsqrt_w₀, hT₀_mul_k, hk_norm⟩

/-- Uniform polar-proximity refinement of Rørdam's contraction lemma: for any
$\varepsilon, \eta > 0$, there exists $\gamma > 0$ uniformly across all $C^*$-algebras $A$ such
that whenever $a, b \in A_+$ satisfy $\|a\| \le 1$ and $\|a - b\| < \gamma$, there exists a
contraction $d \in A$ with $(a - \varepsilon)_+ = d b d^*$ and
$\|d b^{1/2} - (a - \varepsilon)_+^{1/2}\| < \eta$. -/
theorem exists_delta_rordam_contraction_approx {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] {a b : A}, 0 ≤ a → 0 ≤ b → ‖a‖ ≤ 1 → ‖a - b‖ < γ →
      ∃ d : A, ‖d‖ ≤ 1 ∧ CStarAlgebra.cutDown ε a = d * b * star d ∧
        ‖d * CFC.sqrt b - CFC.sqrt (CStarAlgebra.cutDown ε a)‖ < η := by
  let θ₁ : ℝ := η ^ 2 * ε / 24
  have hθ₁ : 0 < θ₁ := by positivity
  obtain ⟨γ₀, hγ₀, hsqrt_cont⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) (by norm_num)
    (f := fun t : ℝ ↦ Real.sqrt (max t 0))
    (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).continuousOn (by simp) hθ₁
  let γ : ℝ := min (min (ε / 4) 1) γ₀
  have hγ : 0 < γ := by positivity
  refine ⟨γ, hγ, fun {A} _ _ _ {a b} ha hb ha1 hab ↦ ?_⟩
  have hab_ε4 : ‖a - b‖ < ε / 4 := lt_of_lt_of_le hab ((min_le_left _ _).trans (min_le_left _ _))
  have hab_1 : ‖a - b‖ < 1 := lt_of_lt_of_le hab ((min_le_left _ _).trans (min_le_right _ _))
  have hab_γ₀ : ‖a - b‖ < γ₀ := lt_of_lt_of_le hab (min_le_right _ _)
  have hb2 : ‖b‖ ≤ 2 := by
    have htri : ‖b‖ ≤ ‖a‖ + ‖b - a‖ := by simpa using norm_add_le a (b - a)
    rw [norm_sub_rev] at htri
    linarith
  let g : A := cfcₙ (rordamShiftFun ε) a
  have hg_nn : 0 ≤ g := cfcₙ_nonneg fun t _ ↦ rordamShiftFun_nonneg ε t
  have hg1 : ‖g‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (rordamShiftFun_nonneg ε t)]
    exact rordamShiftFun_le_one hε t
  have hcut_le : CStarAlgebra.cutDown (ε / 2) a ≤ g * b * g :=
    rordamShiftFun_cutDown_le ha hb hε hab_ε4
  obtain ⟨d, hd1, hmul_eq, hpolar⟩ := exists_rordam_contraction_of_cutDown_le hb hg_nn hg1
    (half_pos hε) (half_lt_self hε) hcut_le
  refine ⟨d, hd1, hmul_eq, ?_⟩
  let x₀ : A := CStarAlgebra.cutDown (ε / 2) a
  let x : A := CStarAlgebra.cutDown ε a
  let T : A := CFC.sqrt x₀ * g * CFC.sqrt b
  let w : A := T * star T
  let T₀ : A := CFC.sqrt x₀ * g * CFC.sqrt a
  let w₀ : A := T₀ * star T₀
  have hx₀_nn : 0 ≤ x₀ := CStarAlgebra.cutDown_nonneg (ε / 2) a
  have hx_nn : 0 ≤ x := CStarAlgebra.cutDown_nonneg ε a
  have hx₀_norm : ‖x₀‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (CStarAlgebra.cutDown_le_self ha (by positivity))
      hx₀_nn).trans ha1
  have hx_norm : ‖x‖ ≤ 1 :=
    (CStarAlgebra.norm_le_norm_of_le_of_nonneg (CStarAlgebra.cutDown_le_self ha hε.le)
      hx_nn).trans ha1
  have hsq_x₀_norm : ‖CFC.sqrt x₀‖ ≤ 1 := norm_sqrt_le_one hx₀_nn hx₀_norm
  have hsq_x_norm : ‖CFC.sqrt x‖ ≤ 1 := norm_sqrt_le_one hx_nn hx_norm
  obtain ⟨hT₀_nn, hsqrt_w₀, hT₀_mul_k, hk_norm⟩ := rordamT0_mul_k_eq ha ha1 hε
  change 0 ≤ T₀ at hT₀_nn
  change CFC.sqrt w₀ = T₀ at hsqrt_w₀
  change T₀ * cfcₙ (rordamKFun ε) a = CFC.sqrt x at hT₀_mul_k
  have hw_eq_b : w = CFC.sqrt x₀ * g * b * g * CFC.sqrt x₀ := by
    dsimp [w, T]
    rw [star_mul, star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq, hg_nn.isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg x₀).isSelfAdjoint.star_eq]
    calc CFC.sqrt x₀ * g * CFC.sqrt b * (CFC.sqrt b * (g * CFC.sqrt x₀))
        = CFC.sqrt x₀ * g * (CFC.sqrt b * CFC.sqrt b) * g * CFC.sqrt x₀ := by noncomm_ring
      _ = CFC.sqrt x₀ * g * b * g * CFC.sqrt x₀ := by rw [CFC.sqrt_mul_sqrt_self b hb]
  have hw₀_eq_a : w₀ = CFC.sqrt x₀ * g * a * g * CFC.sqrt x₀ := by
    dsimp [w₀, T₀]
    rw [star_mul, star_mul, (CFC.sqrt_nonneg a).isSelfAdjoint.star_eq, hg_nn.isSelfAdjoint.star_eq,
      (CFC.sqrt_nonneg x₀).isSelfAdjoint.star_eq]
    calc CFC.sqrt x₀ * g * CFC.sqrt a * (CFC.sqrt a * (g * CFC.sqrt x₀))
        = CFC.sqrt x₀ * g * (CFC.sqrt a * CFC.sqrt a) * g * CFC.sqrt x₀ := by noncomm_ring
      _ = CFC.sqrt x₀ * g * a * g * CFC.sqrt x₀ := by rw [CFC.sqrt_mul_sqrt_self a ha]
  have hsand_norm (u : A) : ‖CFC.sqrt x₀ * g * u * g * CFC.sqrt x₀‖ ≤ ‖u‖ :=
    calc ‖CFC.sqrt x₀ * g * u * g * CFC.sqrt x₀‖
        ≤ ‖CFC.sqrt x₀‖ * ‖g‖ * ‖u‖ * ‖g‖ * ‖CFC.sqrt x₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))
      _ ≤ 1 * 1 * ‖u‖ * 1 * 1 := by gcongr
      _ = ‖u‖ := by ring
  have hw_norm : ‖w‖ ≤ 2 := hw_eq_b ▸ (hsand_norm b).trans hb2
  have hw₀_norm : ‖w₀‖ ≤ 2 := hw₀_eq_a ▸ (hsand_norm a).trans (by linarith)
  have hsqrt_ab : ‖CFC.sqrt a - CFC.sqrt b‖ < θ₁ := by
    rw [sqrt_eq_cfcₙ_real ha, sqrt_eq_cfcₙ_real hb]
    exact hsqrt_cont ha.isSelfAdjoint hb.isSelfAdjoint (by linarith) hb2 hab_γ₀
  have hT_close : ‖T₀ - star T‖ < θ₁ := by
    rw [← hT₀_nn.isSelfAdjoint.star_eq, ← star_sub, norm_star]
    dsimp [T₀, T]
    rw [← mul_sub]
    calc ‖CFC.sqrt x₀ * g * (CFC.sqrt a - CFC.sqrt b)‖
        ≤ ‖CFC.sqrt x₀‖ * ‖g‖ * ‖CFC.sqrt a - CFC.sqrt b‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * ‖CFC.sqrt a - CFC.sqrt b‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hsq_x₀_norm hg1 (norm_nonneg _) zero_le_one)
            (norm_nonneg _)
      _ = ‖CFC.sqrt a - CFC.sqrt b‖ := by ring
      _ < θ₁ := hsqrt_ab
  have hw_close : ‖w - w₀‖ < γ₀ := by
    have hsub : w - w₀ = CFC.sqrt x₀ * g * (b - a) * g * CFC.sqrt x₀ := by
      rw [hw_eq_b, hw₀_eq_a]; noncomm_ring
    rw [hsub]
    exact (hsand_norm (b - a)).trans_lt (by rwa [norm_sub_rev])
  have hsqrt_w_close : ‖CFC.sqrt w - T₀‖ < θ₁ := by
    rw [← hsqrt_w₀, sqrt_eq_cfcₙ_real (mul_star_self_nonneg T),
      sqrt_eq_cfcₙ_real (mul_star_self_nonneg T₀)]
    exact hsqrt_cont (mul_star_self_nonneg T).isSelfAdjoint
      (mul_star_self_nonneg T₀).isSelfAdjoint hw_norm hw₀_norm hw_close
  let v : A := d * CFC.sqrt b
  have hv_norm : ‖v‖ ≤ 2 := by
    have hsqb : ‖CFC.sqrt b‖ ≤ 2 := by
      have hsq : ‖CFC.sqrt b‖ * ‖CFC.sqrt b‖ = ‖b‖ := by
        rw [← CStarRing.norm_star_mul_self, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq,
          CFC.sqrt_mul_sqrt_self b hb]
      nlinarith [norm_nonneg (CFC.sqrt b)]
    calc ‖d * CFC.sqrt b‖ ≤ ‖d‖ * ‖CFC.sqrt b‖ := norm_mul_le _ _
      _ ≤ 1 * 2 := mul_le_mul hd1 hsqb (norm_nonneg _) zero_le_one
      _ = 2 := one_mul 2
  have hvT₀_bound : ‖(v - CFC.sqrt x) * T₀‖ < 3 * θ₁ := by
    have hident : (v - CFC.sqrt x) * T₀ =
        v * (T₀ - star T) + CFC.sqrt x * (CFC.sqrt w - T₀) := by
      have hp : v * star T = CFC.sqrt x * CFC.sqrt w := hpolar
      calc (v - CFC.sqrt x) * T₀
          = v * (T₀ - star T) + v * star T - CFC.sqrt x * T₀ := by noncomm_ring
        _ = v * (T₀ - star T) + CFC.sqrt x * (CFC.sqrt w - T₀) := by rw [hp]; noncomm_ring
    rw [hident]
    calc ‖v * (T₀ - star T) + CFC.sqrt x * (CFC.sqrt w - T₀)‖
        ≤ ‖v‖ * ‖T₀ - star T‖ + ‖CFC.sqrt x‖ * ‖CFC.sqrt w - T₀‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ 2 * ‖T₀ - star T‖ + 1 * ‖CFC.sqrt w - T₀‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hv_norm (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hsq_x_norm (norm_nonneg _))
      _ < 2 * θ₁ + 1 * θ₁ := by linarith
      _ = 3 * θ₁ := by ring
  have hvs_bound : ‖(v - CFC.sqrt x) * CFC.sqrt x‖ < 6 * θ₁ / ε := by
    calc ‖(v - CFC.sqrt x) * CFC.sqrt x‖
        = ‖(v - CFC.sqrt x) * (T₀ * cfcₙ (rordamKFun ε) a)‖ := by rw [hT₀_mul_k]
      _ = ‖(v - CFC.sqrt x) * T₀ * cfcₙ (rordamKFun ε) a‖ := by rw [← mul_assoc]
      _ ≤ ‖(v - CFC.sqrt x) * T₀‖ * ‖cfcₙ (rordamKFun ε) a‖ := norm_mul_le _ _
      _ ≤ ‖(v - CFC.sqrt x) * T₀‖ * (2 / ε) :=
          mul_le_mul_of_nonneg_left hk_norm (norm_nonneg _)
      _ < (3 * θ₁) * (2 / ε) := mul_lt_mul_of_pos_right hvT₀_bound (by positivity)
      _ = 6 * θ₁ / ε := by ring
  have hv_star : v * star v = x := by
    dsimp [v]
    rw [star_mul, (CFC.sqrt_nonneg b).isSelfAdjoint.star_eq]
    calc d * CFC.sqrt b * (CFC.sqrt b * star d)
        = d * (CFC.sqrt b * CFC.sqrt b) * star d := by noncomm_ring
      _ = d * b * star d := by rw [CFC.sqrt_mul_sqrt_self b hb]
      _ = x := hmul_eq.symm
  have hsq_v : ‖v - CFC.sqrt x‖ ^ 2 < η ^ 2 := by
    rw [sq, ← CStarRing.norm_self_mul_star]
    have hident : (v - CFC.sqrt x) * star (v - CFC.sqrt x) =
        -((v - CFC.sqrt x) * CFC.sqrt x) - star ((v - CFC.sqrt x) * CFC.sqrt x) := by
      rw [star_mul, star_sub, (CFC.sqrt_nonneg x).isSelfAdjoint.star_eq]
      simp only [mul_sub, sub_mul, hv_star, CFC.sqrt_mul_sqrt_self x hx_nn]
      abel
    rw [hident]
    calc ‖-((v - CFC.sqrt x) * CFC.sqrt x) - star ((v - CFC.sqrt x) * CFC.sqrt x)‖
        ≤ ‖-((v - CFC.sqrt x) * CFC.sqrt x)‖ + ‖star ((v - CFC.sqrt x) * CFC.sqrt x)‖ :=
          norm_sub_le _ _
      _ = 2 * ‖(v - CFC.sqrt x) * CFC.sqrt x‖ := by rw [norm_neg, norm_star]; ring
      _ < 2 * (6 * θ₁ / ε) := by linarith
      _ = η ^ 2 / 2 := by dsimp [θ₁]; field_simp; ring
      _ < η ^ 2 := half_lt_self (sq_pos_of_pos hη)
  nlinarith [norm_nonneg (v - CFC.sqrt x)]

/-- Uniformly perturb an element $c \in A_+$ ($\|c\| \le 1$) that is $\delta$-close to a closed
$*$-subalgebra $B \subseteq A$ to a positive contraction $b \in B_+$ ($\|b\| \le 1$,
$\|b - c\| < \theta$). -/
theorem exists_delta_approx_pos_contraction_in_subalgebra {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
      [StarOrderedRing A] (B : NonUnitalStarSubalgebra ℂ A) [IsClosed (B : Set A)]
      {c : A}, 0 ≤ c → ‖c‖ ≤ 1 → ApproxMemSubalgebra c δ (B : Set A) →
      ∃ b : B, 0 ≤ (b : A) ∧ ‖(b : A)‖ ≤ 1 ∧ ‖(b : A) - c‖ < θ := by
  let clamp : ℝ → ℝ := fun t ↦ min (max t 0) 1
  have hclamp_c : Continuous clamp := (continuous_id.max continuous_const).min continuous_const
  have hclamp0 : clamp 0 = 0 := by dsimp [clamp]; norm_num
  obtain ⟨δ₀, hδ₀, hcfc⟩ := exists_delta_norm_cfcₙ_sub_lt (M := 2) zero_lt_two
    hclamp_c.continuousOn hclamp0 hθ
  refine ⟨min δ₀ 1, by positivity, fun {A} _ _ _ B _ {c} hc hc1 happrox ↦ ?_⟩
  obtain ⟨u, huB, hcu⟩ := happrox
  let h : A := (2 : ℂ)⁻¹ • (u + star u)
  have hhB : h ∈ B := B.smul_mem (2 : ℂ)⁻¹ (B.add_mem huB (B.star_mem' huB))
  have hh_sa : IsSelfAdjoint h := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]
    have h2 : star (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
  have hhu : ‖h - c‖ < min δ₀ 1 := by
    have h1 : h - c = (2 : ℂ)⁻¹ • ((u - c) + star (u - c)) := by
      dsimp [h]
      rw [star_sub, hc.isSelfAdjoint.star_eq, smul_add, smul_add, smul_sub, smul_sub]
      have hhalf : (2 : ℂ)⁻¹ • c + (2 : ℂ)⁻¹ • c = c := by rw [← add_smul]; norm_num
      calc (2 : ℂ)⁻¹ • u + (2 : ℂ)⁻¹ • star u - c
          = (2 : ℂ)⁻¹ • u + (2 : ℂ)⁻¹ • star u - ((2 : ℂ)⁻¹ • c + (2 : ℂ)⁻¹ • c) := by rw [hhalf]
        _ = (2 : ℂ)⁻¹ • u - (2 : ℂ)⁻¹ • c + ((2 : ℂ)⁻¹ • star u - (2 : ℂ)⁻¹ • c) := by abel
    rw [h1, norm_smul, show ‖(2 : ℂ)⁻¹‖ = 2⁻¹ by norm_num]
    calc (2 : ℝ)⁻¹ * ‖(u - c) + star (u - c)‖
        ≤ 2⁻¹ * (‖u - c‖ + ‖star (u - c)‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖c - u‖ := by rw [norm_star, norm_sub_rev]; ring
      _ < min δ₀ 1 := hcu
  have hh_norm : ‖h‖ ≤ 2 := by
    have htri : ‖h‖ ≤ ‖c‖ + ‖h - c‖ := by simpa [add_sub_cancel] using norm_add_le c (h - c)
    have h1 : ‖h - c‖ ≤ 1 := hhu.le.trans (min_le_right _ _)
    linarith
  have hhc_δ : ‖h - c‖ < δ₀ := hhu.trans_le (min_le_left _ _)
  let b : B := ⟨cfcₙ clamp h, cfcₙ_mem clamp hhB⟩
  have hb_nn : 0 ≤ (b : A) := cfcₙ_nonneg fun t _ ↦ le_min (le_max_right t 0) zero_le_one
  have hb_norm : ‖(b : A)‖ ≤ 1 := norm_cfcₙ_le fun t _ ↦ by
    rw [Real.norm_of_nonneg (le_min (le_max_right t 0) zero_le_one)]
    exact min_le_right _ _
  have hc_clamp : cfcₙ clamp c = c := by
    conv_rhs => rw [← cfcₙ_id' ℝ c hc.isSelfAdjoint]
    refine cfcₙ_congr fun t ht ↦ ?_
    have ht0 : 0 ≤ t := quasispectrum_nonneg_of_nonneg c hc t ht
    have ht1 : t ≤ 1 := by
      have hn : ‖t‖ ≤ ‖c‖ := quasispectrum.norm_le_norm_of_mem ht
      rw [Real.norm_of_nonneg ht0] at hn
      exact hn.trans hc1
    dsimp [clamp]
    rw [max_eq_left ht0, min_eq_left ht1]
  have hb_close : ‖(b : A) - c‖ < θ := by
    change ‖cfcₙ clamp h - c‖ < θ
    rw [← hc_clamp]
    exact hcfc hh_sa hc.isSelfAdjoint hh_norm (hc1.trans one_le_two) hhc_δ
  exact ⟨b, hb_nn, hb_norm, hb_close⟩

end MainTheorems

end Papers.arxiv_2310_12548
