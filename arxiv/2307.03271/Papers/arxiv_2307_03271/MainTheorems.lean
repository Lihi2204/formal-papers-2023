module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SubnormalOperator.Spectrum
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2307_03271.ForumPointSpectrum
public import Papers.arxiv_2307_03271.ForumPosNegDef

import PaperLib.Analysis.Analytic.ZeroSet
import PaperLib.Analysis.Spectral.NormalPerturbation
import PaperLib.Dynamics.Torus.KroneckerContinuous
import PaperLib.Topology.MetricSpace.HausdorffConnected
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Main Theorems (`arXiv:2307.03271` §3, `th:1`)

This module formalizes Section 3 Theorem 1(i)–(ii) (`\label{th:1}`) of A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`),
together with rotational-invariance and Hilbert-space non-degeneracy lemmas:

1. `IsRotationallyInvariant`, `linearIndependent_rat_of_int`, `nontrivial_lp_eucl`, and
   `not_finiteDimensional_lp_eucl`.
2. **Theorem 1(i)** (`theorem_1_i`): rotational invariance of $\sigma(\mathcal{H}_{c, A})$ under
   $\mathbb{Z}$-linear independence of $(\log |a_\nu(k)|)_{k \in \mathbb{Z}}$.
3. **Theorem 1(ii)** (`theorem_1_ii`): point-spectrum characterization
   $\lambda \in \sigma_p(\mathcal{H}_{c, A}) \iff \forall s,\, \lambda \in \sigma_p(\Phi(s))$ for
   real analytic matrix symbols $\Phi$.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate

namespace Papers.arxiv_2307_03271

section RotationalInvarianceAndHelpers

/-- A subset `S ⊆ ℂ` is *rotationally invariant* if it is invariant under multiplication by every
unimodular complex scalar `ζ` (`‖ζ‖ = 1`). -/
@[expose]
def IsRotationallyInvariant (S : Set ℂ) : Prop :=
  ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' S = S

/-- Definitional unfolding of `IsRotationallyInvariant`. -/
theorem isRotationallyInvariant_def (S : Set ℂ) :
    IsRotationallyInvariant S = (∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' S = S) :=
  rfl

/-- Characterization of `IsRotationallyInvariant`. -/
@[simp]
theorem isRotationallyInvariant_iff (S : Set ℂ) :
    IsRotationallyInvariant S ↔ ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' S = S :=
  Iff.rfl

/-- Membership invariance under unit-circle rotation. -/
theorem IsRotationallyInvariant.mem_iff {S : Set ℂ} (hS : IsRotationallyInvariant S)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) (z : ℂ) :
    ζ * z ∈ S ↔ z ∈ S := by
  constructor
  · intro hz
    have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    have himg : ζ⁻¹ * (ζ * z) ∈ (fun w ↦ ζ⁻¹ * w) '' S := ⟨ζ * z, hz, rfl⟩
    rw [hS ζ⁻¹ hζ_inv, inv_mul_cancel_left₀ hζ_ne] at himg
    exact himg
  · intro hz
    rw [← hS ζ hζ]
    exact ⟨z, hz, rfl⟩

/-- Removing `{0}` preserves rotational invariance. -/
theorem IsRotationallyInvariant.sdiff_zero {S : Set ℂ} (hS : IsRotationallyInvariant S) :
    IsRotationallyInvariant (S \ ({0} : Set ℂ)) := by
  intro ζ hζ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  ext w
  simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, ⟨hzS, hz0⟩, rfl⟩
    exact ⟨(hS.mem_iff hζ z).mpr hzS, mul_ne_zero hζ_ne hz0⟩
  · rintro ⟨hwS, hw0⟩
    refine ⟨ζ⁻¹ * w, ⟨(hS.mem_iff hζ_inv w).mpr hwS, mul_ne_zero (inv_ne_zero hζ_ne) hw0⟩, ?_⟩
    exact mul_inv_cancel_left₀ hζ_ne w

private lemma norm_cexp_ofReal_mul_I_sub_cexp_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hsub : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := x - y
  have hcos : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have h1 : Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
      have hcos2 := Real.cos_two_mul (u / 2)
      have hsc : Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at hcos2
      linarith
    have h2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have hsin2 := Real.sin_two_mul (u / 2)
      have h2' : 2 * (u / 2) = u := by ring
      rw [h2'] at hsin2
      exact hsin2
    rw [h1, h2]
    have hsc : Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (u / 2)
    calc (-2 * Real.sin (u / 2) ^ 2) * (-2 * Real.sin (u / 2) ^ 2) +
          (2 * Real.sin (u / 2) * Real.cos (u / 2)) * (2 * Real.sin (u / 2) * Real.cos (u / 2))
        = 4 * Real.sin (u / 2) ^ 2 * (Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2) := by ring
      _ = 4 * Real.sin (u / 2) ^ 2 * 1 := by rw [hsc]
      _ = (2 * Real.sin (u / 2)) ^ 2 := by ring
  have hsin : |2 * Real.sin (u / 2)| ≤ |u| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    calc 2 * |Real.sin (u / 2)|
        ≤ 2 * |u / 2| :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := u / 2)) (by norm_num)
      _ = |u| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
          congr 1
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg u)).mp
    (hcos ▸ (sq_abs (2 * Real.sin (u / 2))).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsin 2))

/-- Any operator whose spectrum is rotationally invariant has `π₀₀(T) ⊆ {0}`. -/
theorem isolatedFiniteEigenvalues_subset_zero_of_isRotationallyInvariant
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : E →L[ℂ] E)
    (hrot : IsRotationallyInvariant (spectrum ℂ T)) :
    isolatedFiniteEigenvalues ℂ T ⊆ ({0} : Set ℂ) := by
  intro μ hμ
  rw [Set.mem_singleton_iff]
  by_contra hμ0
  rw [mem_isolatedFiniteEigenvalues_iff] at hμ
  apply hμ.2.1
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
  let θ : ℝ := min 1 (ε / (2 * (‖μ‖ + 1)))
  have hθ_pos : 0 < θ := lt_min zero_lt_one (by positivity)
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hζ_norm : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have hre : (θ : ℂ) * Complex.I = (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hk
    have him := congrArg Complex.im hre
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.intCast_re, Complex.intCast_im, zero_mul] at him
    have him' : θ = (k : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using him
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_le : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr (not_lt.mp hk0)
      have hnonpos : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hk_le (by positivity)
      linarith
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hpi : (2 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hθ_le1 : θ ≤ 1 := min_le_left _ _
    nlinarith
  have hζμ_ne : ζ * μ ≠ μ := by
    intro heq
    apply hζ_ne1
    exact mul_right_cancel₀ hμ0 (heq.trans (one_mul μ).symm)
  have hζμ_spec : ζ * μ ∈ spectrum ℂ T := (hrot.mem_iff hζ_norm μ).mpr hμ.1
  have hdist : dist (ζ * μ) μ < ε := by
    have hsub : ζ * μ - μ = (ζ - 1) * μ := by ring
    rw [Complex.dist_eq, hsub, Complex.norm_mul]
    have hζ_sub : ‖ζ - 1‖ ≤ θ := by
      have h_id : ζ - 1 = Complex.exp ((θ : ℂ) * Complex.I) -
          Complex.exp (((0 : ℝ) : ℂ) * Complex.I) := by simp [ζ]
      rw [h_id]
      have hle := norm_cexp_ofReal_mul_I_sub_cexp_le θ 0
      simpa [sub_zero, abs_of_pos hθ_pos] using hle
    have hθ_lt : θ * ‖μ‖ < ε := by
      have hθ_le : θ ≤ ε / (2 * (‖μ‖ + 1)) := min_le_right _ _
      calc θ * ‖μ‖ ≤ (ε / (2 * (‖μ‖ + 1))) * ‖μ‖ :=
            mul_le_mul_of_nonneg_right hθ_le (norm_nonneg μ)
        _ < ε := by
            have hpos : 0 < 2 * (‖μ‖ + 1) := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
            nlinarith [norm_nonneg μ]
    exact (mul_le_mul_of_nonneg_right hζ_sub (norm_nonneg μ)).trans_lt hθ_lt
  exact ⟨ζ * μ, ⟨hUε hdist, hζμ_spec⟩, hζμ_ne⟩

/-- Linear independence over `ℤ` implies linear independence over `ℚ` for real families. -/
theorem linearIndependent_rat_of_int {ι : Type*} {f : ι → ℝ} (hf : LinearIndependent ℤ f) :
    LinearIndependent ℚ f := by
  classical
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hs i hi
  let D : ℤ := ∏ j ∈ s, ((g j).den : ℤ)
  let h : ι → ℤ := fun j ↦ (∏ k ∈ s.erase j, ((g k).den : ℤ)) * (g j).num
  have hcast : ∀ j ∈ s, (h j : ℝ) = (D : ℝ) * (g j : ℝ) := by
    intro j hj
    have hDq : (D : ℚ) = ((g j).den : ℚ) * ∏ k ∈ s.erase j, ((g k).den : ℚ) := by
      have hD_int : D = ((g j).den : ℤ) * ∏ k ∈ s.erase j, ((g k).den : ℤ) :=
        (Finset.mul_prod_erase s (fun k ↦ ((g k).den : ℤ)) hj).symm
      exact_mod_cast hD_int
    have hq : (h j : ℚ) = (D : ℚ) * g j := by
      have hden_ne : ((g j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz (g j))
      have hgd : ((g j).den : ℚ) * g j = ((g j).num : ℚ) := by
        calc ((g j).den : ℚ) * g j
            = ((g j).den : ℚ) * (((g j).num : ℚ) / ((g j).den : ℚ)) := by
              congr 1; exact (Rat.num_div_den (g j)).symm
          _ = ((g j).num : ℚ) := mul_div_cancel₀ _ hden_ne
      calc (h j : ℚ) = (∏ k ∈ s.erase j, ((g k).den : ℚ)) * ((g j).num : ℚ) := by
            push_cast [h]
            rfl
        _ = (∏ k ∈ s.erase j, ((g k).den : ℚ)) * (((g j).den : ℚ) * g j) := by rw [hgd]
        _ = (((g j).den : ℚ) * ∏ k ∈ s.erase j, ((g k).den : ℚ)) * g j := by ring
        _ = (D : ℚ) * g j := by rw [← hDq]
    exact_mod_cast hq
  have hsum_int : ∑ j ∈ s, h j • f j = 0 := by
    calc ∑ j ∈ s, h j • f j
        = ∑ j ∈ s, (h j : ℝ) * f j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [zsmul_eq_mul]
      _ = ∑ j ∈ s, ((D : ℝ) * (g j : ℝ)) * f j := Finset.sum_congr rfl fun j hj ↦ by
            rw [hcast j hj]
      _ = (D : ℝ) * ∑ j ∈ s, g j • f j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Rat.smul_def, mul_assoc]
      _ = 0 := by rw [hs, mul_zero]
  have hi_zero : h i = 0 := hf s h hsum_int i hi
  have hprod_ne : (∏ k ∈ s.erase i, ((g k).den : ℤ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro k _
    exact Int.ofNat_ne_zero.mpr (Rat.den_nz (g k))
  have hnum : (g i).num = 0 := (mul_eq_zero.mp hi_zero).resolve_left hprod_ne
  exact Rat.num_eq_zero.mp hnum

/-- `L^2(ℝ^d)` is nontrivial for every `d : ℕ`. -/
theorem nontrivial_lp_eucl (d : ℕ) :
    Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  have hB_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hB_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) B ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  let f := indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB_top (1 : ℂ)
  have hf_pos : 0 < ‖f‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simpa [Measure.real] using Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hB_pos.ne' hB_top) ((1 : ℝ) / 2)
  exact ⟨⟨f, 0, fun h0 ↦ by simp [h0] at hf_pos⟩⟩

/-- When `d ≥ 1`, `L^2(ℝ^d)` is infinite-dimensional. -/
theorem not_finiteDimensional_lp_eucl (d : ℕ) [NeZero d] :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  intro hfin
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let center : ℕ → EuclideanSpace ℝ (Fin d) :=
    fun n ↦ (EuclideanSpace.equiv (Fin d) ℝ).symm fun _ ↦ 2 * (n : ℝ)
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ Metric.ball (center n) (1 / 2 : ℝ)
  have hB_disj : Pairwise fun m n ↦ Disjoint (B m) (B n) := by
    intro m n hmn
    rw [Set.disjoint_left]
    intro x hxm hxn
    have hdist_lt : dist (center m) (center n) < 1 := by
      calc dist (center m) (center n)
          ≤ dist (center m) x + dist x (center n) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (by simpa [B, dist_comm] using hxm)
            (by simpa [B] using hxn)
        _ = 1 := by norm_num
    have hcoord : 2 ≤ ‖center m - center n‖ := by
      have h1 : ‖(center m - center n) i₀‖ ≤ ‖center m - center n‖ := PiLp.norm_apply_le _ i₀
      have h2 : ‖(center m - center n) i₀‖ = |2 * (m : ℝ) - 2 * (n : ℝ)| := by
        simp [center, Real.norm_eq_abs]
      have hnat : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hlt
          linarith
        · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
          have : (n : ℝ) + 1 ≤ m := by exact_mod_cast hgt
          linarith
      have h3 : 2 ≤ |2 * (m : ℝ) - 2 * (n : ℝ)| := by
        rw [show (2 : ℝ) * (m : ℝ) - 2 * (n : ℝ) = 2 * ((m : ℝ) - (n : ℝ)) by ring,
          abs_mul, abs_of_pos (by norm_num)]
        linarith
      exact h3.trans (h2 ▸ h1)
    rw [dist_eq_norm] at hdist_lt
    linarith
  have hB_top : ∀ n : ℕ, (volume : Measure (EuclideanSpace ℝ (Fin d))) (B n) ≠ ⊤ := fun n ↦
    (MeasureTheory.measure_ball_lt_top (x := center n) (r := (1 / 2 : ℝ))).ne
  let f : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun n ↦
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet (hB_top n) (1 : ℂ)
  have hf_pos : ∀ n : ℕ, 0 < ‖f n‖ := fun n ↦ by
    have hpos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (B n) :=
      Metric.measure_ball_pos volume (center n) (by norm_num)
    dsimp only [f]
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simpa [B, Measure.real] using Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hpos.ne' (hB_top n)) ((1 : ℝ) / 2)
  have hf_orth : ∀ {m n : ℕ}, m ≠ n → ⟪f m, f n⟫_ℂ = 0 := fun {m n} hmn ↦ by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have hm : (f m : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (B m).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    have hn : (f n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        (B n).indicator (fun _ ↦ (1 : ℂ)) :=
      indicatorConstLp_coeFn
    filter_upwards [hm, hn] with x hmx hnx
    dsimp only [Pi.zero_apply]
    rw [hmx, hnx]
    by_cases hx : x ∈ B m
    · have hnot : x ∉ B n := Set.disjoint_left.mp (hB_disj hmn) hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, inner_zero_right]
    · rw [Set.indicator_of_notMem hx, inner_zero_left]
  have hli : LinearIndependent ℂ f := by
    rw [linearIndependent_iff']
    intro s g hs n hn
    have hinner : ⟪∑ m ∈ s, g m • f m, f n⟫_ℂ = 0 := by rw [hs, inner_zero_left]
    rw [sum_inner] at hinner
    have hsingle : ∑ m ∈ s, ⟪g m • f m, f n⟫_ℂ = star (g n) * ((‖f n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single n]
      · rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      · intro m _ hmn
        rw [inner_smul_left, hf_orth hmn, mul_zero]
      · intro hnot
        exact absurd hn hnot
    rw [hsingle] at hinner
    have hfn_ne : ((‖f n‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (hf_pos n) 2).ne'
    exact star_eq_zero.mp ((mul_eq_zero.mp hinner).resolve_right hfn_ne)
  let N := Module.finrank ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  have hcard := (hli.comp (Fin.val : Fin (N + 1) → ℕ) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

end RotationalInvarianceAndHelpers

section Theorem1

private lemma discreteHausdorffTruncOp_eq_truncCoeff {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffTruncOp 2 n c A hc hA =
      discreteHausdorffOp 2 (truncCoeff n c) A (hc.trunc n) hA := by
  ext1 f
  rw [discreteHausdorffTruncOp_eq_sum, discreteHausdorffOp_apply_eq_tsum,
    tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have habs : |k| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    have htc : truncCoeff n c k = c k :=
      ite_eq_left_iff.mpr fun h ↦ absurd habs h
    rw [htc]
  · intro k hk
    have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
    have htc : truncCoeff n c k = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h nhk
    simp [htc]

private lemma cexp_add_int_mul_two_pi_I (θ : ℝ) (p : ℤ) :
    Complex.exp (((θ + (p : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) := by
  have hadd : ((θ + (p : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + (p : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private noncomputable def truncPolySymbolMatrix {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (a : ℤ → Fin d → ℝ) (t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) :
    Matrix (Octant d) (Octant d) ℂ :=
  fun σ τ ↦ ∑ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
    (signIndex a σ τ).indicator (fun j ↦ c j * ((symbolWeight (a j) : ℝ) : ℂ) * t ⟨k.1, k.2⟩) k.1

private lemma truncPolySymbolMatrix_smul {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (a : ℤ → Fin d → ℝ) (ζ : ℂ) (t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) :
    truncPolySymbolMatrix n c a (fun k ↦ ζ * t k) = ζ • truncPolySymbolMatrix n c a t := by
  ext σ τ
  simp only [truncPolySymbolMatrix, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : k.1 ∈ signIndex a σ τ
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    ring
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, mul_zero]

private lemma matrixSymbolMatrix_trunc_eq {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (a : ℤ → Fin d → ℝ) (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbolMatrix (truncCoeff n c) a s =
      truncPolySymbolMatrix n c a
        (fun k ↦ Complex.exp (-(⟪s, logAbsVec (a k.1)⟫_ℝ : ℂ) * Complex.I)) := by
  ext σ τ
  rw [matrixSymbolMatrix_apply, matrixSymbolEntry_def]
  have htsum : ∑' k : ℤ, (signIndex a σ τ).indicator (scalarSymbolTerm (truncCoeff n c) a s) k =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (signIndex a σ τ).indicator (scalarSymbolTerm (truncCoeff n c) a s) k := by
    refine tsum_eq_sum fun k hk ↦ ?_
    have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
    have htc : truncCoeff n c k = 0 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h nhk
    by_cases hmem : k ∈ signIndex a σ τ
    · rw [Set.indicator_of_mem hmem, scalarSymbolTerm_def, htc, zero_mul, zero_mul]
    · rw [Set.indicator_of_notMem hmem]
  rw [htsum, truncPolySymbolMatrix, ← Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have habs : |k.1| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp k.2)
  have htc : truncCoeff n c k.1 = c k.1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd habs h
  by_cases hk : k.1 ∈ signIndex a σ τ
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, scalarSymbolTerm_def, htc]
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk]

private lemma continuous_sum_univ {ι α R : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    {f : ι → α → R} (hf : ∀ i : ι, Continuous (f i)) :
    Continuous fun x ↦ ∑ i : ι, f i x := by
  classical
  have hgen : ∀ S : Finset ι, Continuous fun x ↦ ∑ i ∈ S, f i x := fun S ↦ by
    induction S using Finset.induction with
    | empty => simp [continuous_const]
    | @insert i S hi ih =>
      have heq : (fun x ↦ ∑ j ∈ insert i S, f j x) = fun x ↦ f i x + ∑ j ∈ S, f j x :=
        funext fun x ↦ Finset.sum_insert hi
      rw [heq]
      exact (hf i).add ih
  exact hgen Finset.univ

private lemma continuous_det_sub_truncPolySymbolMatrix {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (a : ℤ → Fin d → ℝ) (lam : ℂ) :
    Continuous fun t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ ↦
      (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - truncPolySymbolMatrix n c a t).det := by
  refine Continuous.matrix_det (continuous_matrix fun σ τ ↦ ?_)
  refine continuous_const.sub (continuous_sum_univ fun k ↦ ?_)
  by_cases hk : k.1 ∈ signIndex a σ τ
  · simp_rw [Set.indicator_of_mem hk]
    exact continuous_const.mul (continuous_apply k)
  · simp_rw [Set.indicator_of_notMem hk]
    exact continuous_const

private lemma dense_exp_inner_logAbsVec {d : ℕ} (a : ℤ → Fin d → ℝ) (ν : Fin d)
    (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|)) (n : ℕ)
    (t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) (ht : ∀ k, ‖t k‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : EuclideanSpace ℝ (Fin d),
      ∀ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
        ‖Complex.exp (-(⟪s, logAbsVec (a k.1)⟫_ℝ : ℂ) * Complex.I) - t k‖ < δ := by
  have hlinQ : LinearIndependent ℚ (fun k : ℤ ↦ Real.log |a k ν|) :=
    linearIndependent_rat_of_int hlin
  have hlin_sub : LinearIndependent ℚ
      (fun k : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ Real.log |a k.1 ν|) :=
    hlinQ.comp Subtype.val Subtype.val_injective
  let e : ℝ ≃ₗ[ℚ] ℝ :=
    { toFun := fun x ↦ (2 * Real.pi)⁻¹ * x
      invFun := fun x ↦ (2 * Real.pi) * x
      left_inv := fun x ↦ by field_simp [Real.two_pi_pos.ne']
      right_inv := fun x ↦ by field_simp [Real.two_pi_pos.ne']
      map_add' := fun x y ↦ by ring
      map_smul' := fun q x ↦ by
        change (2 * Real.pi)⁻¹ * ((q : ℝ) * x) = (q : ℝ) * ((2 * Real.pi)⁻¹ * x)
        ring }
  have hlin_scaled : LinearIndependent ℚ
      (fun k : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ (2 * Real.pi)⁻¹ * Real.log |a k.1 ν|) :=
    (LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)).mpr hlin_sub
  have hex_theta : ∀ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = t k := fun k ↦
    (Complex.norm_eq_one_iff (t k)).mp (ht k)
  choose θ hθ using hex_theta
  let ε : ℝ := δ / (2 * Real.pi + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨r, p, -, hr⟩ := UnitAddTorus.exists_pos_abs_mul_sub_sub_lt hlin_scaled
    (fun k ↦ -((2 * Real.pi)⁻¹ * θ k)) hε
  let s : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single ν r)
  refine ⟨s, fun k ↦ ?_⟩
  have hinner : ⟪s, logAbsVec (a k.1)⟫_ℝ = r * Real.log |a k.1 ν| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, s, logAbsVec_apply]
    rw [Finset.sum_eq_single ν]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact absurd (Finset.mem_univ ν) hnot
  have hdiff_lt : |-(r * Real.log |a k.1 ν|) + (p k : ℝ) * (2 * Real.pi) - θ k| < δ := by
    have hmul := hr k
    have heq : -(r * Real.log |a k.1 ν|) + (p k : ℝ) * (2 * Real.pi) - θ k =
        -(2 * Real.pi) * (r * ((2 * Real.pi)⁻¹ * Real.log |a k.1 ν|) - (p k : ℝ) -
          -((2 * Real.pi)⁻¹ * θ k)) := by
      field_simp [Real.two_pi_pos.ne']
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos]
    calc (2 * Real.pi) *
          |r * ((2 * Real.pi)⁻¹ * Real.log |a k.1 ν|) - (p k : ℝ) -
            -((2 * Real.pi)⁻¹ * θ k)|
        < (2 * Real.pi) * ε := mul_lt_mul_of_pos_left hmul Real.two_pi_pos
      _ = (2 * Real.pi / (2 * Real.pi + 1)) * δ := by dsimp only [ε]; ring
      _ < 1 * δ := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = δ := one_mul δ
  have h_exp : Complex.exp (-(⟪s, logAbsVec (a k.1)⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (((-(r * Real.log |a k.1 ν|) + (p k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
        Complex.I) := by
    rw [hinner, cexp_add_int_mul_two_pi_I]
    congr 1
    push_cast
    ring
  rw [h_exp, ← hθ k]
  exact (norm_cexp_ofReal_mul_I_sub_cexp_le _ (θ k)).trans_lt hdiff_lt

private lemma isRotationallyInvariant_spectrum_truncOp {d : ℕ} (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|)) (n : ℕ) :
    IsRotationallyInvariant (spectrum ℂ (discreteHausdorffTruncOp 2 n c A hc hA)) := by
  have hsub : ∀ (ζ : ℂ), ‖ζ‖ = 1 →
      (fun z ↦ ζ * z) '' spectrum ℂ (discreteHausdorffTruncOp 2 n c A hc hA) ⊆
        spectrum ℂ (discreteHausdorffTruncOp 2 n c A hc hA) := by
    rintro ζ hζ _ ⟨lam, hlam, rfl⟩
    rw [discreteHausdorffTruncOp_eq_truncCoeff] at hlam ⊢
    rw [mem_spectrum_discreteHausdorffOp_iff (truncCoeff n c) A (hc.trunc n) hA Q a hQ hdiag]
      at hlam ⊢
    intro ε hε
    obtain ⟨s₀, hs₀⟩ := hlam (ε / 2) (half_pos hε)
    let Λ₀ : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ := fun k ↦
      Complex.exp (-(⟪s₀, logAbsVec (a k.1)⟫_ℝ : ℂ) * Complex.I)
    let t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ := fun k ↦ ζ * Λ₀ k
    have ht_norm : ∀ k, ‖t k‖ = 1 := fun k ↦ by
      rw [norm_mul, hζ, one_mul]
      simp [Λ₀, ← Complex.ofReal_neg]
    have hcont : Continuous fun u : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ ↦
        ((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
          truncPolySymbolMatrix n c a u).det :=
      continuous_det_sub_truncPolySymbolMatrix n c a (ζ * lam)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t)) (ε / 2)
      (half_pos hε)
    obtain ⟨s', hs'⟩ := dense_exp_inner_logAbsVec a ν hlin n t ht_norm hδ_pos
    let Λ' : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ := fun k ↦
      Complex.exp (-(⟪s', logAbsVec (a k.1)⟫_ℝ : ℂ) * Complex.I)
    have hdist_u : dist Λ' t < δ := by
      rw [dist_pi_lt_iff hδ_pos]
      intro k
      rw [Complex.dist_eq]
      exact hs' k
    have hdet_diff : ‖((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
          truncPolySymbolMatrix n c a Λ').det -
        ((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
          truncPolySymbolMatrix n c a t).det‖ < ε / 2 := by
      simpa [Complex.dist_eq] using hδ hdist_u
    have ht_det : ‖((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
        truncPolySymbolMatrix n c a t).det‖ < ε / 2 := by
      have hmat : (ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a t =
          ζ • (lam • (1 : Matrix (Octant d) (Octant d) ℂ) -
            matrixSymbolMatrix (truncCoeff n c) a s₀) := by
        rw [matrixSymbolMatrix_trunc_eq, smul_sub, smul_smul, truncPolySymbolMatrix_smul]
      rw [hmat, Matrix.det_smul, norm_mul, norm_pow, hζ, one_pow, one_mul]
      exact hs₀
    refine ⟨s', ?_⟩
    rw [matrixSymbolMatrix_trunc_eq]
    calc ‖((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a Λ').det‖
        = ‖(((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
              truncPolySymbolMatrix n c a Λ').det -
            ((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
              truncPolySymbolMatrix n c a t).det) +
          ((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a t).det‖ := by rw [sub_add_cancel]
      _ ≤ ‖((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a Λ').det -
          ((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a t).det‖ +
          ‖((ζ * lam) • (1 : Matrix (Octant d) (Octant d) ℂ) -
            truncPolySymbolMatrix n c a t).det‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdet_diff ht_det
      _ = ε := add_halves ε
  intro ζ hζ
  refine Set.Subset.antisymm (hsub ζ hζ) ?_
  have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  intro w hw
  exact ⟨ζ⁻¹ * w, hsub ζ⁻¹ hζ_inv ⟨w, hw, rfl⟩, mul_inv_cancel_left₀ hζ_ne w⟩

/-- **Theorem 1(i)** (`\label{th:1}`): if `A(k)` is simultaneously orthogonally diagonalized to
`diag(a(k))` (so the matrices `A(k)` are self-adjoint and commute pairwise), $N_2(c, A) < \infty$,
and for some coordinate `ν` the numbers `log |a_ν(k)|` (`k ∈ ℤ`) are linearly independent over
`ℤ`, then $\sigma(\mathcal{H}_{c, A})$ is rotationally invariant. -/
theorem theorem_1_i {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|)) :
    IsRotationallyInvariant (spectrum ℂ (discreteHausdorffOp 2 c A hc hA)) := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  have hcomm := (isSymm_and_commute_of_orthogonal_diag hQ hdiag).2
  let H := discreteHausdorffOp 2 c A hc hA
  let Hn : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ discreteHausdorffTruncOp 2 n c A hc hA
  have hH_norm : IsStarNormal H := isStarNormal_discreteHausdorffOp c A hc hA hcomm
  have hHn_norm : ∀ n : ℕ, IsStarNormal (Hn n) := fun n ↦ by
    dsimp only [Hn]
    rw [discreteHausdorffTruncOp_eq_truncCoeff]
    exact isStarNormal_discreteHausdorffOp (truncCoeff n c) A (hc.trunc n) hA hcomm
  have hHn_comm : ∀ n : ℕ, Commute H (Hn n) := fun n ↦ by
    dsimp only [H, Hn]
    rw [discreteHausdorffTruncOp_eq_truncCoeff]
    exact commute_discreteHausdorffOp_of_commute 2 hc (hc.trunc n) hA hcomm
  have htend_dist : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (spectrum ℂ H) (spectrum ℂ (Hn n)))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun n ↦ hausdorffDist_spectrum_le_norm_sub_of_isStarNormal_commute hH_norm (hHn_norm n)
        (hHn_comm n))
      (tendsto_norm_discreteHausdorffOp_sub_truncOp 2 c A hc hA)
  intro ζ hζ
  let rotS : Set ℂ := (fun z ↦ ζ * z) '' spectrum ℂ H
  have hrot_dist : ∀ n : ℕ, Metric.hausdorffDist rotS (spectrum ℂ (Hn n)) =
      Metric.hausdorffDist (spectrum ℂ H) (spectrum ℂ (Hn n)) := fun n ↦ by
    have hrot_n := isRotationallyInvariant_spectrum_truncOp c A hc hA Q a hQ hdiag ν hlin n ζ hζ
    calc Metric.hausdorffDist rotS (spectrum ℂ (Hn n))
        = Metric.hausdorffDist ((fun z ↦ ζ * z) '' spectrum ℂ H)
            ((fun z ↦ ζ * z) '' spectrum ℂ (Hn n)) := by rw [hrot_n]
      _ = Metric.hausdorffDist (spectrum ℂ H) (spectrum ℂ (Hn n)) :=
            Metric.hausdorffDist_smul_circle hζ _ _
  have htend_rot : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist rotS (spectrum ℂ H)) atTop
      (𝓝 0) := by
    have htri : ∀ n : ℕ, Metric.hausdorffDist rotS (spectrum ℂ H) ≤
        Metric.hausdorffDist rotS (spectrum ℂ (Hn n)) +
          Metric.hausdorffDist (spectrum ℂ (Hn n)) (spectrum ℂ H) := fun n ↦ by
      refine Metric.hausdorffDist_triangle ?_
      exact Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((spectrum.nonempty H).image _) (spectrum.nonempty (Hn n))
        ((spectrum.isCompact H).image (continuous_const.mul continuous_id)).isBounded
        (spectrum.isBounded (Hn n))
    refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) htri ?_
    simpa [hrot_dist, Metric.hausdorffDist_comm] using htend_dist.add htend_dist
  have hdist0 : Metric.hausdorffDist rotS (spectrum ℂ H) = 0 :=
    tendsto_nhds_unique tendsto_const_nhds htend_rot
  have hrot_closed : IsClosed rotS :=
    ((spectrum.isCompact H).image (continuous_const.mul continuous_id)).isClosed
  have hfin : Metric.hausdorffEDist rotS (spectrum ℂ H) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      ((spectrum.nonempty H).image _) (spectrum.nonempty H)
      ((spectrum.isCompact H).image (continuous_const.mul continuous_id)).isBounded
      (spectrum.isBounded H)
  exact (hrot_closed.hausdorffDist_zero_iff_eq (spectrum.isClosed H) hfin).mp hdist0

/-- On `EuclideanSpace ℂ (Octant d)`, `lam` belongs to the point spectrum of `matrixSymbol c a s`
if and only if `det (lam • 1 - matrixSymbolMatrix c a s) = 0`. -/
theorem mem_pointSpectrum_matrixSymbol_iff_det_eq_zero {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (lam : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    lam ∈ pointSpectrum ℂ (matrixSymbol c a s) ↔
      (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det = 0 := by
  let M : Matrix (Octant d) (Octant d) ℂ :=
    lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s
  have hker_iff : (matrixSymbol c a s - lam •
      (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d))).ker ≠ ⊥ ↔
      ∃ v : Octant d → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 := by
    rw [ne_eq, Submodule.eq_bot_iff, not_forall]
    constructor
    · rintro ⟨w, hw⟩
      rw [not_imp] at hw
      refine ⟨w.ofLp, fun hv ↦ hw.2 (WithLp.ofLp_injective 2 hv), ?_⟩
      have hsub : (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
          matrixSymbol c a s) w = 0 := by
        have hker : (matrixSymbol c a s - lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ]
            EuclideanSpace ℂ (Octant d))) w = 0 := LinearMap.mem_ker.mp hw.1
        rw [← neg_sub (matrixSymbol c a s) (lam • 1), neg_apply, hker, neg_zero]
      rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s] at hsub
      exact funext fun σ ↦ congrArg (fun u : EuclideanSpace ℂ (Octant d) ↦ u σ) hsub
    · rintro ⟨v, hv0, hMv⟩
      let w : EuclideanSpace ℂ (Octant d) := (EuclideanSpace.equiv (Octant d) ℂ).symm v
      refine ⟨w, ?_⟩
      rw [not_imp]
      refine ⟨?_, fun hw0 ↦ hv0 (congrArg WithLp.ofLp hw0)⟩
      rw [LinearMap.mem_ker]
      have hsub : (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
          matrixSymbol c a s) w = 0 := by
        rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s]
        exact WithLp.ofLp_injective 2 hMv
      have hneg := congrArg Neg.neg hsub
      simpa [sub_apply, neg_sub] using hneg
  rw [mem_pointSpectrum_iff, hker_iff, Matrix.exists_mulVec_eq_zero_iff]

/-- On the finite-dimensional space `EuclideanSpace ℂ (Octant d)`,
`lam ∈ pointSpectrum ℂ (matrixSymbol c a s)` holds iff `lam ∈ spectrum ℂ (matrixSymbol c a s)`. -/
theorem mem_pointSpectrum_matrixSymbol_iff_mem_spectrum {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (lam : ℂ) (s : EuclideanSpace ℝ (Fin d)) :
    lam ∈ pointSpectrum ℂ (matrixSymbol c a s) ↔ lam ∈ spectrum ℂ (matrixSymbol c a s) := by
  rw [mem_pointSpectrum_matrixSymbol_iff_det_eq_zero, spectrum.mem_iff,
    Algebra.algebraMap_eq_smul_one]
  let M : Matrix (Octant d) (Octant d) ℂ :=
    lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s
  constructor
  · intro hdet hu
    obtain ⟨v, hv0, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let w : EuclideanSpace ℂ (Octant d) := (EuclideanSpace.equiv (Octant d) ℂ).symm v
    have hw0 : w ≠ 0 := fun h ↦ hv0 (congrArg WithLp.ofLp h)
    have h0 : (lam • (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) -
        matrixSymbol c a s) w = 0 := by
      rw [← toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s]
      exact WithLp.ofLp_injective 2 hMv
    exact hw0 ((isUnit_iff_bijective.mp hu).1 (h0.trans (map_zero _).symm))
  · intro hnot
    by_contra hdet
    have hMinvL : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
    have hMinvR : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet)
    let op : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d) :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    let invOp : EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d) :=
      (Matrix.toEuclideanLin M⁻¹).toContinuousLinearMap
    have hL : invOp * op = 1 := by
      ext v σ
      change (Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M v)) σ = v σ
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hMinvL, Matrix.toLpLin_one]
      rfl
    have hR : op * invOp = 1 := by
      ext v σ
      change (Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ v)) σ = v σ
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hMinvR, Matrix.toLpLin_one]
      rfl
    dsimp only [op] at hR hL
    rw [toEuclideanLin_sub_smul_matrixSymbolMatrix c a lam s] at hR hL
    exact hnot ⟨⟨_, invOp, hR, hL⟩, rfl⟩

private lemma analyticOnNhd_finset_sum_complex {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Finset ι) {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ S, AnalyticOnNhd ℝ (f i) U) :
    AnalyticOnNhd ℝ (fun x ↦ ∑ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction with
  | empty => simp [analyticOnNhd_const]
  | @insert i S hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i S, f j x) = fun x ↦ f i x + ∑ j ∈ S, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma analyticOnNhd_finset_prod_complex {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : Finset ι) {f : ι → E → ℂ} {U : Set E}
    (hf : ∀ i ∈ S, AnalyticOnNhd ℝ (f i) U) :
    AnalyticOnNhd ℝ (fun x ↦ ∏ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction with
  | empty => simp [analyticOnNhd_const]
  | @insert i S hi ih =>
    have heq : (fun x ↦ ∏ j ∈ insert i S, f j x) = fun x ↦ f i x * ∏ j ∈ S, f j x :=
      funext fun x ↦ Finset.prod_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i S)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private noncomputable def basisUnitMatrixCLM {d : ℕ} (σ τ : Octant d) :
    (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
  (innerSL ℂ (PiLp.single 2 τ (1 : ℂ))).smulRight (PiLp.single 2 σ (1 : ℂ))

private lemma matrixSymbol_eq_sum_basisUnitMatrixCLM {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (s : EuclideanSpace ℝ (Fin d)) :
    matrixSymbol c a s =
      ∑ σ : Octant d, ∑ τ : Octant d, matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ := by
  ext v μ
  have hL : (matrixSymbol c a s v).ofLp μ =
      ∑ τ : Octant d, matrixSymbolEntry c a μ τ s * v.ofLp τ := by
    rw [matrixSymbol_def]
    simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, matrixSymbolMatrix_apply]
  have hR : ((∑ σ : Octant d, ∑ τ : Octant d,
        matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ) v).ofLp μ =
      ∑ τ : Octant d, matrixSymbolEntry c a μ τ s * v.ofLp τ := by
    simp only [sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
      smul_eq_mul, basisUnitMatrixCLM, smulRight_apply, innerSL_apply_apply]
    rw [Finset.sum_eq_single μ]
    · simp only [PiLp.single_apply, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      congr 1
      rw [PiLp.inner_apply, Finset.sum_eq_single τ]
      · simp
      · intro ρ _ hρ
        simp [hρ]
      · intro hnot
        exact absurd (Finset.mem_univ τ) hnot
    · intro σ _ hσ
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      simp [hσ.symm]
    · intro hnot
      exact absurd (Finset.mem_univ μ) hnot
  exact hL.trans hR.symm

/-- Entrywise equivalence for real analyticity of `matrixSymbol c a` on `ℝ^d`. -/
theorem analyticOnNhd_matrixSymbol_iff_entrywise {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ) :
    AnalyticOnNhd ℝ (matrixSymbol c a) Set.univ ↔
      ∀ σ τ : Octant d, AnalyticOnNhd ℝ (matrixSymbolEntry c a σ τ) Set.univ := by
  constructor
  · intro hPhi σ τ
    have heval : (fun s : EuclideanSpace ℝ (Fin d) ↦ matrixSymbolEntry c a σ τ s) =
        fun s ↦
          (((innerSL ℂ (PiLp.single 2 σ (1 : ℂ))).comp
            (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Octant d))
              (PiLp.single 2 τ (1 : ℂ)))).restrictScalars ℝ) (matrixSymbol c a s) := by
      ext s
      change matrixSymbolEntry c a σ τ s =
        ⟪PiLp.single 2 σ (1 : ℂ), matrixSymbol c a s (PiLp.single 2 τ (1 : ℂ))⟫_ℂ
      rw [matrixSymbol_def, PiLp.inner_apply, Finset.sum_eq_single σ]
      · simp only [LinearMap.coe_toContinuousLinearMap', PiLp.single_apply, ↓reduceIte,
          Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, matrixSymbolMatrix_apply]
        rw [Finset.sum_eq_single τ]
        · simp
        · intro ρ _ hρ
          simp [hρ]
        · intro hnot
          exact absurd (Finset.mem_univ τ) hnot
      · intro μ _ hμ
        simp [hμ]
      · intro hnot
        exact absurd (Finset.mem_univ σ) hnot
    change AnalyticOnNhd ℝ (fun s ↦ matrixSymbolEntry c a σ τ s) Set.univ
    rw [heval]
    exact (((innerSL ℂ (PiLp.single 2 σ (1 : ℂ))).comp
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ (Octant d))
        (PiLp.single 2 τ (1 : ℂ)))).restrictScalars ℝ).comp_analyticOnNhd hPhi
  · intro hentry
    have heq : matrixSymbol c a = fun s ↦
        ∑ σ : Octant d, ∑ τ : Octant d,
          matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ :=
      funext (matrixSymbol_eq_sum_basisUnitMatrixCLM c a)
    rw [heq]
    have hsum1 : ∀ S : Finset (Octant d),
        AnalyticOnNhd ℝ (fun s ↦ ∑ σ ∈ S, ∑ τ : Octant d,
          matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ) Set.univ := by
      classical
      intro S
      induction S using Finset.induction with
      | empty => simp [analyticOnNhd_const]
      | @insert σ S hσ ih =>
        have hrw : (fun s ↦ ∑ μ ∈ insert σ S, ∑ τ : Octant d,
              matrixSymbolEntry c a μ τ s • basisUnitMatrixCLM μ τ) =
            fun s ↦ (∑ τ : Octant d, matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ) +
              ∑ μ ∈ S, ∑ τ : Octant d,
                matrixSymbolEntry c a μ τ s • basisUnitMatrixCLM μ τ :=
          funext fun s ↦ Finset.sum_insert hσ
        rw [hrw]
        refine AnalyticOnNhd.add ?_ ih
        have hsum2 : ∀ T : Finset (Octant d),
            AnalyticOnNhd ℝ (fun s ↦ ∑ τ ∈ T,
              matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ) Set.univ := fun T ↦ by
          induction T using Finset.induction with
          | empty => simp [analyticOnNhd_const]
          | @insert τ T hτ ihT =>
            have hrw2 : (fun s ↦ ∑ ρ ∈ insert τ T,
                  matrixSymbolEntry c a σ ρ s • basisUnitMatrixCLM σ ρ) =
                fun s ↦ matrixSymbolEntry c a σ τ s • basisUnitMatrixCLM σ τ +
                  ∑ ρ ∈ T, matrixSymbolEntry c a σ ρ s • basisUnitMatrixCLM σ ρ :=
              funext fun s ↦ Finset.sum_insert hτ
            rw [hrw2]
            refine AnalyticOnNhd.add ?_ ihT
            let lsmul : ℂ →L[ℝ]
                (EuclideanSpace ℂ (Octant d) →L[ℂ] EuclideanSpace ℂ (Octant d)) :=
              ((ContinuousLinearMap.lsmul ℂ ℂ).flip
                (basisUnitMatrixCLM σ τ)).restrictScalars ℝ
            exact lsmul.comp_analyticOnNhd (hentry σ τ)
        exact hsum2 Finset.univ
    exact hsum1 Finset.univ

private lemma analyticOnNhd_det_sub_matrixSymbolMatrix {d : ℕ} (c : ℤ → ℂ) (a : ℤ → Fin d → ℝ)
    (hPhi : AnalyticOnNhd ℝ (matrixSymbol c a) Set.univ) (lam : ℂ) :
    AnalyticOnNhd ℝ
      (fun s : EuclideanSpace ℝ (Fin d) ↦
        (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det)
      Set.univ := by
  have hentry := (analyticOnNhd_matrixSymbol_iff_entrywise c a).mp hPhi
  simp_rw [Matrix.det_apply]
  refine analyticOnNhd_finset_sum_complex Finset.univ fun p _ ↦ ?_
  have hsign : (fun s ↦ Equiv.Perm.sign p • ∏ σ : Octant d,
        (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s) (p σ) σ) =
      fun s ↦ ((Equiv.Perm.sign p : ℤ) : ℂ) * ∏ σ : Octant d,
        (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s) (p σ) σ := by
    ext s
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hsign]
  refine analyticOnNhd_const.mul (analyticOnNhd_finset_prod_complex Finset.univ fun σ _ ↦ ?_)
  have heq : (fun s ↦ (lam • (1 : Matrix (Octant d) (Octant d) ℂ) -
        matrixSymbolMatrix c a s) (p σ) σ) =
      fun s ↦ (if p σ = σ then lam else 0) - matrixSymbolEntry c a (p σ) σ s := by
    ext s
    simp [Matrix.one_apply]
  rw [heq]
  exact analyticOnNhd_const.sub (hentry (p σ) σ)

/-- **Theorem 1(ii)** (`\label{th:1}`): if the matrix symbol `Φ` of $\mathcal{H}_{c, A}$ is real
analytic on $\mathbb{R}^d$, then $\lambda \in \sigma_p(\mathcal{H}_{c, A})$ if and only if
$\lambda$ is an eigenvalue of $\Phi(s)$ for every $s \in \mathbb{R}^d$. -/
theorem theorem_1_ii {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (hPhi : AnalyticOnNhd ℝ (matrixSymbol c a) Set.univ) (lam : ℂ) :
    lam ∈ pointSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔
      ∀ s : EuclideanSpace ℝ (Fin d), lam ∈ pointSpectrum ℂ (matrixSymbol c a s) := by
  rw [mem_pointSpectrum_discreteHausdorffOp_iff c A hc hA Q a hQ hdiag]
  simp_rw [mem_pointSpectrum_matrixSymbol_iff_det_eq_zero]
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun s ↦
    (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a s).det
  change 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) {s | f s = 0} ↔ ∀ s, f s = 0
  constructor
  · intro hpos
    by_contra hnot
    push Not at hnot
    obtain ⟨s₀, hs₀⟩ := hnot
    have hzero : (volume : Measure (EuclideanSpace ℝ (Fin d)))
        {s ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) | f s = 0} = 0 :=
      (analyticOnNhd_det_sub_matrixSymbolMatrix c a hPhi lam).measure_setOf_eq_zero
        isPreconnected_univ ⟨s₀, Set.mem_univ s₀, hs₀⟩
    have heq : {s | f s = 0} = {s ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) | f s = 0} := by
      ext s; simp
    rw [heq, hzero] at hpos
    exact lt_irrefl 0 hpos
  · intro hall
    have heq : {s : EuclideanSpace ℝ (Fin d) | f s = 0} = Set.univ := by
      ext s; simp [hall s]
    rw [heq]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty

end Theorem1

end Papers.arxiv_2307_03271
