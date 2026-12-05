module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bedert, "On the zeros of
   reciprocal Littlewood polynomials", arXiv:2312.04454, https://arxiv.org/abs/2312.04454v1, DOI:
   https://doi.org/10.4064/aa231207-20-4. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_04454.PropTwoCluster
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Parseval Identity, Subinterval Convexity, and Moment Bounds for Proposition 2

Real/imaginary decompositions, third-derivative bounds, discrete Parseval amplification
(`prop2ClusterPoly_parseval`, `main.tex:689-695`), Taylor subinterval attainment
(`cluster_subint`), and separated-frequency trigonometric moment bounds (`trig_moments`)
supporting Lemma 7 (`concludelemma`) of Benjamin Bedert, *"On the zeros of reciprocal Littlewood
polynomials"* (`arXiv:2312.04454v1`), proved under standard Lean axioms.

## Main declarations

- `prop2ClusterPoly_parseval`: discrete Parseval pairing `prop2BaseSine` with
  `(prop2ClusterPoly ...).im''` over `{2πr / D : 0 ≤ r < D}`.
- `cluster_re_im`, `cluster_im_d2_gamma`, `cluster_subint`, `trig_moments`, `cluster_re_im_bd`:
  analytic estimates used in `ConcludeLemma`.
-/

namespace Papers.arxiv_2312_04454

open scoped BigOperators
open Complex Real Set Finset Filter

private lemma abs_sin_sub_le' (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  have hs : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    simpa [abs_div] using Real.abs_sin_le_abs (x := (x - y) / 2)
  nlinarith [abs_nonneg (Real.sin ((x - y) / 2)), Real.abs_cos_le_one ((x + y) / 2)]

private lemma abs_cos_sub_le' (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  simpa [Real.sin_pi_div_two_sub, sub_sub_sub_cancel_left, abs_sub_comm] using
    abs_sin_sub_le' (Real.pi / 2 - x) (Real.pi / 2 - y)

private lemma cont_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma int_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {a b : ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add ((hf x (Finset.mem_insert_self x s)).intervalIntegrable a b)
      ((cont_sum' s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)).intervalIntegrable a b),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma cont_sin' (ω : ℝ) : Continuous (fun t : ℝ ↦ Real.sin (ω * t)) :=
  Real.continuous_sin.comp (continuous_const.mul continuous_id)

private lemma cont_cos' (ω : ℝ) : Continuous (fun t : ℝ ↦ Real.cos (ω * t)) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

private lemma deriv3_sineDiff {ι : Type*} (s : Finset ι) (c a b : ι → ℝ) :
    (∀ t, HasDerivAt (fun t ↦ ∑ i ∈ s, c i * (Real.sin (a i * t) - Real.sin (b i * t)))
      (∑ i ∈ s, c i * (a i * Real.cos (a i * t) - b i * Real.cos (b i * t))) t) ∧
    (∀ t, HasDerivAt
      (fun t ↦ ∑ i ∈ s, c i * (a i * Real.cos (a i * t) - b i * Real.cos (b i * t)))
      (∑ i ∈ s, c i * (-(a i ^ 2 * Real.sin (a i * t)) + b i ^ 2 * Real.sin (b i * t))) t) ∧
    (∀ t, HasDerivAt
      (fun t ↦ ∑ i ∈ s, c i * (-(a i ^ 2 * Real.sin (a i * t)) + b i ^ 2 * Real.sin (b i * t)))
      (∑ i ∈ s, c i * (-(a i ^ 3 * Real.cos (a i * t)) + b i ^ 3 * Real.cos (b i * t))) t) := by
  have hl : ∀ (α t : ℝ), HasDerivAt (fun x ↦ α * x) α t := fun α t ↦
    ((hasDerivAt_id t).const_mul α).congr_deriv (by ring)
  refine ⟨fun t ↦ HasDerivAt.fun_sum fun i _ ↦ ?_, fun t ↦ HasDerivAt.fun_sum fun i _ ↦ ?_,
    fun t ↦ HasDerivAt.fun_sum fun i _ ↦ ?_⟩
  · exact ((((Real.hasDerivAt_sin (a i * t)).comp t (hl _ t)).sub
      ((Real.hasDerivAt_sin (b i * t)).comp t (hl _ t))).const_mul (c i)).congr_deriv (by ring)
  · exact (((((Real.hasDerivAt_cos (a i * t)).comp t (hl _ t)).const_mul (a i)).sub
      (((Real.hasDerivAt_cos (b i * t)).comp t (hl _ t)).const_mul (b i))).const_mul (c i))
      |>.congr_deriv (by ring)
  · exact ((((((Real.hasDerivAt_sin (a i * t)).comp t (hl _ t)).const_mul (a i ^ 2)).neg).add
      (((Real.hasDerivAt_sin (b i * t)).comp t (hl _ t)).const_mul (b i ^ 2))).const_mul (c i))
      |>.congr_deriv (by ring)

private lemma mvt_sub_ge {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {a b m : ℝ}
    (hab : a ≤ b) (hm : ∀ x ∈ Set.Icc a b, m ≤ g' x) : m * (b - a) ≤ g b - g a := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · rcases exists_hasDerivAt_eq_slope g g' hlt (fun x _ ↦ (hg x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hg x) with ⟨ξ, hξ, hs⟩
    rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hs; nlinarith [hm ξ ⟨hξ.1.le, hξ.2.le⟩]

private lemma mvt_abs_sub_le {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) {B : ℝ}
    (hB : ∀ x, |g' x| ≤ B) (x y : ℝ) : |g y - g x| ≤ B * |y - x| := by
  have hs : ∀ u v, u ≤ v → |g v - g u| ≤ B * (v - u) := fun u v huv ↦ by
    have h1 := mvt_sub_ge hg huv fun z _ ↦ (abs_le.mp (hB z)).1
    have h2 := mvt_sub_ge (g := fun z ↦ -g z) (g' := fun z ↦ -g' z) (fun z ↦ (hg z).neg) huv
      fun z _ ↦ neg_le_neg (abs_le.mp (hB z)).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; exact hs x y h
  · rw [abs_sub_comm (g y) (g x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hs y x h

private lemma sin_sub_dvd_gamma {D : ℕ} (hD : 0 < D) (m r : ℕ) {z : ℤ} (hz : (D : ℤ) ∣ z) :
    Real.sin ((((m : ℤ) - z : ℤ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) =
      Real.sin ((m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ))) := by
  rcases hz with ⟨q, rfl⟩
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  rw [show (((m : ℤ) - (D : ℤ) * q : ℤ) : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) =
    (m : ℝ) * (2 * Real.pi * (r : ℝ) / (D : ℝ)) +
      ((-q * (r : ℤ) : ℤ) : ℝ) * (2 * Real.pi) by push_cast; field_simp [hD_ne]; ring,
    Real.sin_add_int_mul_two_pi]

private lemma subint_of_d2 {g g₁ g₂ g₃ : ℝ → ℝ}
    (hg0 : ∀ x, HasDerivAt g (g₁ x) x) (hg1 : ∀ x, HasDerivAt g₁ (g₂ x) x)
    (hg2 : ∀ x, HasDerivAt g₂ (g₃ x) x) {γ α c p M₃ : ℝ}
    (hγ0 : g γ = 0) (hα : 0 < α) (hc : 0 < c) (hp : 1 ≤ p) (hM₃ : 0 < M₃)
    (hamp : α * p ^ 2 ≤ g₂ γ) (hbnd3 : ∀ x, |g₃ x| ≤ M₃ * p ^ 3) :
    let u₀ := min (c / 2) (α / (2 * M₃))
    ∃ t₀ : ℝ, |t₀ - γ| ≤ 3 * (u₀ / p) / 4 ∧
      ∀ t ∈ Set.Icc (t₀ - (u₀ / p) / 4) (t₀ + (u₀ / p) / 4), (α / 32) * u₀ ^ 2 ≤ g t := by
  intro u₀; have hp_pos : 0 < p := by linarith
  have hu₀_pos : 0 < u₀ := lt_min (by positivity) (by positivity)
  let δ : ℝ := u₀ / p; have hδ_pos : 0 < δ := div_pos hu₀_pos hp_pos
  have hu₀_M₃ : M₃ * u₀ ≤ α / 2 := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right (c / 2) (α / (2 * M₃))) hM₃.le
    change M₃ * u₀ ≤ M₃ * (α / (2 * M₃)) at hle; field_simp [hM₃.ne'] at hle; linarith
  have hpos : ∀ {F F₁ F₂ F₃ : ℝ → ℝ}, (∀ x, HasDerivAt F (F₁ x) x) →
      (∀ x, HasDerivAt F₁ (F₂ x) x) → (∀ x, HasDerivAt F₂ (F₃ x) x) →
      F γ = 0 → 0 ≤ F₁ γ → α * p ^ 2 ≤ F₂ γ → (∀ x, |F₃ x| ≤ M₃ * p ^ 3) →
      ∀ t ∈ Set.Icc (γ + δ / 2) (γ + δ), (α / 32) * u₀ ^ 2 ≤ F t := by
    intro F F₁ F₂ F₃ hF0 hF1 hF2 hFγ hF₁γ hF₂γ hF₃ t ht
    have hg2_ge : ∀ x ∈ Set.Icc γ (γ + δ), (α / 2) * p ^ 2 ≤ F₂ x := fun x hx ↦ by
      have hd := mvt_abs_sub_le hF2 hF₃ γ x; rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at hd
      have : M₃ * p ^ 3 * (x - γ) ≤ (α / 2) * p ^ 2 := calc
        _ ≤ M₃ * p ^ 3 * δ := by gcongr; linarith [hx.2]
        _ = (M₃ * u₀) * p ^ 2 := by dsimp [δ]; field_simp [hp_pos.ne']
        _ ≤ (α / 2) * p ^ 2 := by gcongr
      linarith [(abs_le.mp hd).1]
    have hg1_ge : ∀ x ∈ Set.Icc γ (γ + δ), (α / 2) * p ^ 2 * (x - γ) ≤ F₁ x := fun x hx ↦ by
      linarith [mvt_sub_ge hF1 hx.1 fun z hz ↦ hg2_ge z ⟨hz.1, le_trans hz.2 hx.2⟩]
    have hq0 : 0 ≤ F (γ + δ / 4) := by
      have hm := mvt_sub_ge hF0 (a := γ) (b := γ + δ / 4) (m := 0) (by linarith) fun z hz ↦
        by nlinarith [hg1_ge z ⟨hz.1, by linarith [hz.2]⟩,
          mul_nonneg (by positivity : 0 ≤ (α / 2) * p ^ 2) (sub_nonneg.mpr hz.1)]
      linarith
    have hm_t := mvt_sub_ge hF0 (a := γ + δ / 4) (b := t) (by linarith [ht.1])
        (m := (α / 8) * u₀ * p) fun z hz ↦ by
      have : (α / 8) * u₀ * p ≤ (α / 2) * p ^ 2 * (z - γ) := calc
        _ = (α / 2) * p ^ 2 * (δ / 4) := by dsimp only [δ]; field_simp [hp_pos.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hz.1]) (by positivity)
      linarith [hg1_ge z ⟨by linarith [hz.1], le_trans hz.2 ht.2⟩]
    have : (α / 32) * u₀ ^ 2 ≤ (α / 8) * u₀ * p * (t - (γ + δ / 4)) := calc
      _ = (α / 8) * u₀ * p * (δ / 4) := by dsimp only [δ]; field_simp [hp_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [ht.1]) (by positivity)
    linarith
  rcases le_or_gt 0 (g₁ γ) with hnn | hneg
  · refine ⟨γ + 3 * δ / 4, ?_, fun t ht ↦ hpos hg0 hg1 hg2 hγ0 hnn hamp hbnd3 t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    rw [show γ + 3 * δ / 4 - γ = 3 * δ / 4 by ring, abs_of_nonneg (by positivity)]
  · have hrev : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) →
        ∀ x, HasDerivAt (fun y ↦ f (2 * γ - y)) (-f' (2 * γ - x)) x := fun hf x ↦
      ((hf (2 * γ - x)).comp x ((hasDerivAt_const x (2 * γ)).sub (hasDerivAt_id x))).congr_deriv
        (by ring)
    refine ⟨γ - 3 * δ / 4, ?_, fun t ht ↦ ?_⟩
    · rw [show γ - 3 * δ / 4 - γ = -(3 * δ / 4) by ring, abs_neg, abs_of_nonneg (by positivity)]
    · have h2γ : 2 * γ - γ = γ := by ring
      have happ := hpos (hrev hg0) (fun x ↦ ((hrev hg1 x).neg).congr_deriv (by ring)) (hrev hg2)
        (by rw [h2γ, hγ0]) (by rw [h2γ]; linarith) (by rw [h2γ]; exact hamp)
        (fun x ↦ by rw [abs_neg]; exact hbnd3 _) (2 * γ - t)
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rwa [show 2 * γ - (2 * γ - t) = t by ring] at happ

public section

/-- Real and imaginary parts of `prop2ClusterPoly D ε p₁ p₂ cluster nBase t` expanded in
shifted cosines and sines. -/
theorem cluster_re_im (D : ℕ) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (t : ℝ) :
    (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).re =
      ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℝ) *
        (Real.cos ((((jm.2 : ℤ) - nBase : ℤ) : ℝ) * t) - Real.cos ((((jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase : ℤ) : ℝ) * t)) ∧
    (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im =
      ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℝ) *
        (Real.sin ((((jm.2 : ℤ) - nBase : ℤ) : ℝ) * t) - Real.sin ((((jm.2 : ℤ) -
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase : ℤ) : ℝ) * t)) := by
  have hexp : prop2ClusterPoly D ε p₁ p₂ cluster nBase t =
      ∑ jm ∈ cluster, ((-2 * ε (jm.2 % D) : ℤ) : ℂ) *
        (Complex.exp ((((((jm.2 : ℤ) - nBase : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D -
            nBase : ℤ) : ℝ) * t : ℝ) : ℂ) * Complex.I)) := by
    rw [prop2ClusterPoly_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun jm _ ↦ ?_
    rw [← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc, mul_sub, ← Complex.exp_add,
      ← Complex.exp_add]
    congr 2 <;> [congr 1; congr 1]
    · push_cast; ring
    · split_ifs <;> (push_cast; ring)
  rw [hexp, Complex.re_sum, Complex.im_sum]
  constructor <;> refine Finset.sum_congr rfl fun jm _ ↦ ?_
  · rw [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero,
      Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  · rw [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im]

/-- Vanishing of `(prop2ClusterPoly ...).im` and exact formula for its second derivative at
grid angles `γ_r = 2πr / D` when `D ∣ nBase`. -/
theorem cluster_im_d2_gamma {D : ℕ} (hD : 0 < D) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) {nBase : ℤ} (hdvd : (D : ℤ) ∣ nBase) (r : ℕ) :
    (prop2ClusterPoly D ε p₁ p₂ cluster nBase (2 * Real.pi * r / D)).im = 0 ∧
    deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im))
        (2 * Real.pi * r / D) =
      (D : ℝ) * ∑ jm ∈ cluster, 2 * (ε (jm.2 % D) : ℝ) *
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) *
          (2 * (jm.2 : ℝ) - 2 * (nBase : ℝ) -
            ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) *
          Real.sin ((jm.2 : ℝ) * (2 * Real.pi * r / D)) := by
  let cF : Fin 2 × ℕ → ℝ := fun jm ↦ ((-2 * ε (jm.2 % D) : ℤ) : ℝ)
  let aF : Fin 2 × ℕ → ℝ := fun jm ↦ (((jm.2 : ℤ) - nBase : ℤ) : ℝ)
  let bF : Fin 2 × ℕ → ℝ := fun jm ↦
    (((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase : ℤ) : ℝ)
  have him : (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im) =
      fun t ↦ ∑ jm ∈ cluster, cF jm * (Real.sin (aF jm * t) - Real.sin (bF jm * t)) :=
    funext fun t ↦ (cluster_re_im D ε p₁ p₂ cluster nBase t).2
  rcases deriv3_sineDiff cluster cF aF bF with ⟨hd0, hd1, _⟩
  have hsin_a : ∀ jm : Fin 2 × ℕ, Real.sin (aF jm * (2 * Real.pi * r / D)) =
      Real.sin ((jm.2 : ℝ) * (2 * Real.pi * r / D)) := fun jm ↦ sin_sub_dvd_gamma hD jm.2 r hdvd
  have hsin_b : ∀ jm : Fin 2 × ℕ, Real.sin (bF jm * (2 * Real.pi * r / D)) =
      Real.sin ((jm.2 : ℝ) * (2 * Real.pi * r / D)) := fun jm ↦ by
    dsimp [bF]
    rw [show (jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase =
      (jm.2 : ℤ) - (((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D + nBase) by ring]
    exact sin_sub_dvd_gamma hD jm.2 r (dvd_add (dvd_mul_left _ _) hdvd)
  constructor
  · rw [congrFun him _]
    exact Finset.sum_eq_zero fun jm _ ↦ by rw [hsin_a jm, hsin_b jm, sub_self, mul_zero]
  · rw [him, show deriv (fun t ↦ ∑ jm ∈ cluster, cF jm * (Real.sin (aF jm * t) -
      Real.sin (bF jm * t))) = _ from funext fun t ↦ (hd0 t).deriv, (hd1 _).deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jm _ ↦ ?_
    rw [hsin_a jm, hsin_b jm]; dsimp [cF, aF, bF]; split_ifs <;> (push_cast; ring)

/-- Discrete Parseval identity (`main.tex:689-695`) pairing `prop2BaseSine` with the second
derivative of `(prop2ClusterPoly ...).im` across `γ_r = 2πr / D` (`0 ≤ r < D`). -/
theorem prop2ClusterPoly_parseval {D : ℕ} {ε : ℕ → ℤ} (hEven : Even D) (hD : 2 ≤ D)
    (hsymm : ∀ m ∈ Finset.Icc 1 (D / 2), ε m = -ε (D - m))
    (p₁ p₂ : ℕ → ℕ) (cluster : Finset (Fin 2 × ℕ)) {nBase : ℤ} (hdvd : (D : ℤ) ∣ nBase) :
    ∑ r ∈ Finset.range D,
        prop2BaseSine D ε (2 * Real.pi * r / D) *
          deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im))
            (2 * Real.pi * r / D) =
      2 * (D : ℝ) ^ 2 * ∑ jm ∈ cluster,
        (if jm.2 % D = 0 then 0 else (ε (jm.2 % D) : ℝ) ^ 2) *
          ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) *
          (2 * (jm.2 : ℝ) - 2 * (nBase : ℝ) -
            ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) := by
  let wF : Fin 2 × ℕ → ℝ := fun jm ↦ ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) *
    (2 * (jm.2 : ℝ) - 2 * (nBase : ℝ) -
      ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ))
  have hterm : ∀ r ∈ Finset.range D, prop2BaseSine D ε (2 * Real.pi * r / D) *
      deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im))
        (2 * Real.pi * r / D) =
      ∑ jm ∈ cluster, 4 * (D : ℝ) * (ε (jm.2 % D) : ℝ) * wF jm *
        ∑ k ∈ Finset.Icc 1 (D / 2), (ε k : ℝ) *
          (Real.sin ((k : ℝ) * (2 * Real.pi * r / D)) *
            Real.sin ((jm.2 : ℝ) * (2 * Real.pi * r / D))) := fun r _ ↦ by
    rw [(cluster_im_d2_gamma (by omega) ε p₁ p₂ cluster hdvd r).2,
      prop2BaseSine_apply, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun jm _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [wF]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun jm _ ↦ ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_eps_sin_orthog hEven hD hsymm jm.2]
  dsimp only [wF]; split_ifs <;> ring

/-- Uniform oscillatory integral bound for `sin (ω t)` and `cos (ω t)`. -/
theorem abs_int_sc_le (a b : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    |∫ t in a..b, Real.sin (ω * t)| ≤ 2 / |ω| ∧ |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / |ω| := by
  have hl : ∀ t, HasDerivAt (fun x ↦ ω * x) ω t := fun t ↦
    ((hasDerivAt_id t).const_mul ω).congr_deriv (by ring)
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x ↦ -Real.cos (ω * x) / ω) (f' := fun x ↦ Real.sin (ω * x))
    (fun t _ ↦ ((((Real.hasDerivAt_cos (ω * t)).comp t (hl t)).neg).div_const ω).congr_deriv
      (by field_simp [hω])) ((cont_sin' ω).intervalIntegrable a b)
  have hc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun x ↦ Real.sin (ω * x) / ω) (f' := fun x ↦ Real.cos (ω * x))
    (fun t _ ↦ (((Real.hasDerivAt_sin (ω * t)).comp t (hl t)).div_const ω).congr_deriv
      (by field_simp [hω])) ((cont_cos' ω).intervalIntegrable a b)
  refine ⟨?_, ?_⟩
  · rw [hs, show (-Real.cos (ω * b) / ω) - (-Real.cos (ω * a) / ω) =
      (Real.cos (ω * a) - Real.cos (ω * b)) / ω by ring, abs_div]
    exact div_le_div_of_nonneg_right (le_trans (abs_sub _ _)
      (by linarith [Real.abs_cos_le_one (ω * a), Real.abs_cos_le_one (ω * b)])) (abs_nonneg ω)
  · rw [hc, ← sub_div, abs_div]
    exact div_le_div_of_nonneg_right (le_trans (abs_sub _ _)
      (by linarith [Real.abs_sin_le_one (ω * b), Real.abs_sin_le_one (ω * a)])) (abs_nonneg ω)

/-- First and second moment estimates for well-separated real trigonometric sums. -/
theorem trig_moments {L : ℕ} (u v α : Fin L → ℝ) {a b M G : ℝ}
    (hM : 0 ≤ M) (hG : 0 < G) (huv : ∀ j, |u j| + |v j| ≤ M)
    (hα_pos : ∀ j, G ≤ α j) (hα_sep : ∀ i j, i < j → G ≤ α j - α i) :
    |∫ t in a..b, ∑ j : Fin L, (u j * Real.sin (α j * t) + v j * Real.cos (α j * t))| ≤
      4 * (L : ℝ) * M / G ∧
    (∑ j : Fin L, ((u j) ^ 2 + (v j) ^ 2) / 2) * (b - a) - 4 * (L : ℝ) ^ 2 * M ^ 2 / G ≤
      ∫ t in a..b, (∑ j : Fin L, (u j * Real.sin (α j * t) + v j * Real.cos (α j * t))) ^ 2 := by
  let ψ : Fin L → ℝ → ℝ := fun j t ↦ u j * Real.sin (α j * t) + v j * Real.cos (α j * t)
  have hψc : ∀ j, Continuous (ψ j) := fun j ↦
    (continuous_const.mul (cont_sin' _)).add (continuous_const.mul (cont_cos' _))
  have hint_sc : ∀ ω : ℝ, G ≤ |ω| → |∫ t in a..b, Real.sin (ω * t)| ≤ 2 / G ∧
      |∫ t in a..b, Real.cos (ω * t)| ≤ 2 / G := fun ω hω ↦ by
    have hne : ω ≠ 0 := fun h0 ↦ by subst h0; simp only [abs_zero] at hω; linarith
    rcases abs_int_sc_le a b hne with ⟨hs, hc⟩
    exact ⟨le_trans hs (div_le_div_of_nonneg_left (by norm_num) hG hω),
      le_trans hc (div_le_div_of_nonneg_left (by norm_num) hG hω)⟩
  have hosc_bd : ∀ c ω : ℝ, |c| ≤ M ^ 2 / 2 → G ≤ |ω| →
      -(M ^ 2 / G) ≤ c * ∫ t in a..b, Real.cos (ω * t) := fun c ω hc hω ↦ by
    have h := mul_le_mul hc (hint_sc ω hω).2 (abs_nonneg _) (by positivity)
    rw [← abs_mul, show (M ^ 2 / 2) * (2 / G) = M ^ 2 / G by ring] at h; exact (abs_le.mp h).1
  have hsin_bd : ∀ c ω : ℝ, |c| ≤ M ^ 2 / 2 → G ≤ |ω| →
      -(M ^ 2 / G) ≤ c * ∫ t in a..b, Real.sin (ω * t) := fun c ω hc hω ↦ by
    have h := mul_le_mul hc (hint_sc ω hω).1 (abs_nonneg _) (by positivity)
    rw [← abs_mul, show (M ^ 2 / 2) * (2 / G) = M ^ 2 / G by ring] at h; exact (abs_le.mp h).1
  constructor
  · rw [int_sum' Finset.univ ψ fun j _ ↦ hψc j]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * M / G) fun j _ ↦ ?_)
        (by simp; ring_nf; rfl))
    have hpsi : ∀ x, ψ j x = u j * Real.sin (α j * x) + v j * Real.cos (α j * x) := fun _ ↦ rfl
    simp_rw [hpsi]
    rw [intervalIntegral.integral_add (f := fun t ↦ u j * Real.sin (α j * t))
        (g := fun t ↦ v j * Real.cos (α j * t))
        ((continuous_const.mul (cont_sin' _)).intervalIntegrable a b)
        ((continuous_const.mul (cont_cos' _)).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rcases hint_sc (α j) (le_trans (hα_pos j) (le_abs_self _)) with ⟨hs, hc⟩
    have h1 : |u j * ∫ t in a..b, Real.sin (α j * t)| ≤ M * (2 / G) := by
      rw [abs_mul]; exact mul_le_mul (by linarith [huv j, abs_nonneg (v j)]) hs (abs_nonneg _) hM
    have h2 : |v j * ∫ t in a..b, Real.cos (α j * t)| ≤ M * (2 / G) := by
      rw [abs_mul]; exact mul_le_mul (by linarith [huv j, abs_nonneg (u j)]) hc (abs_nonneg _) hM
    linarith [abs_add_le (u j * ∫ t in a..b, Real.sin (α j * t))
      (v j * ∫ t in a..b, Real.cos (α j * t)), show M * (2 / G) + M * (2 / G) = 4 * M / G by ring]
  · rw [show (fun t ↦ (∑ j : Fin L, ψ j t) ^ 2) = fun t ↦ ∑ i : Fin L, ∑ j : Fin L, ψ i t * ψ j t
      by ext t; rw [sq, Finset.sum_mul_sum]]
    rw [int_sum' Finset.univ (fun i t ↦ ∑ j : Fin L, ψ i t * ψ j t)
      fun i _ ↦ cont_sum' _ _ fun j _ ↦ (hψc i).mul (hψc j)]
    have hpair : ∀ i j : Fin L,
        (if i = j then ((u i) ^ 2 + (v i) ^ 2) / 2 * (b - a) else 0) - 4 * M ^ 2 / G ≤
          ∫ t in a..b, ψ i t * ψ j t := fun i j ↦ by
      let c1 := (u i * u j + v i * v j) / 2; let c2 := (v i * v j - u i * u j) / 2
      let c3 := (u i * v j + v i * u j) / 2; let c4 := (u i * v j - v i * u j) / 2
      let d1 := α i - α j; let d2 := α i + α j
      have hpt : (fun t ↦ ψ i t * ψ j t) = fun t ↦
          (c1 * Real.cos (d1 * t) + c2 * Real.cos (d2 * t)) +
            (c3 * Real.sin (d2 * t) + c4 * Real.sin (d1 * t)) := by
        ext t; dsimp only [ψ, c1, c2, c3, c4, d1, d2]
        rw [show (α i - α j) * t = α i * t - α j * t by ring,
          show (α i + α j) * t = α i * t + α j * t by ring,
          Real.cos_sub, Real.cos_add, Real.sin_add, Real.sin_sub]; ring
      have hpuv : (|u i| + |v i|) * (|u j| + |v j|) ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul (huv i) (huv j) (by positivity) hM
      have hp1 : |u i * u j| + |v i * v j| ≤ M ^ 2 := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (u i), abs_nonneg (v i), abs_nonneg (u j), abs_nonneg (v j)]
      have hp2 : |u i * v j| + |v i * u j| ≤ M ^ 2 := by
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (u i), abs_nonneg (v i), abs_nonneg (u j), abs_nonneg (v j)]
      have hbd : ∀ x y : ℝ, |x| + |y| ≤ M ^ 2 →
          |(x + y) / 2| ≤ M ^ 2 / 2 ∧ |(x - y) / 2| ≤ M ^ 2 / 2 := fun x y h ↦ by
        rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact ⟨div_le_div_of_nonneg_right (le_trans (abs_add_le x y) h) (by norm_num),
          div_le_div_of_nonneg_right (le_trans (abs_sub x y) h) (by norm_num)⟩
      have hd2 : G ≤ |d2| := by
        rw [show d2 = α i + α j from rfl, abs_of_pos (by linarith [hα_pos i, hα_pos j])]
        linarith [hα_pos i, hα_pos j]
      have i1 : IntervalIntegrable (fun t ↦ c1 * Real.cos (d1 * t)) MeasureTheory.volume a b :=
        (continuous_const.mul (cont_cos' _)).intervalIntegrable a b
      have i2 : IntervalIntegrable (fun t ↦ c2 * Real.cos (d2 * t)) MeasureTheory.volume a b :=
        (continuous_const.mul (cont_cos' _)).intervalIntegrable a b
      have i3 : IntervalIntegrable (fun t ↦ c3 * Real.sin (d2 * t)) MeasureTheory.volume a b :=
        (continuous_const.mul (cont_sin' _)).intervalIntegrable a b
      have i4 : IntervalIntegrable (fun t ↦ c4 * Real.sin (d1 * t)) MeasureTheory.volume a b :=
        (continuous_const.mul (cont_sin' _)).intervalIntegrable a b
      rw [hpt, intervalIntegral.integral_add (i1.add i2) (i3.add i4),
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add i3 i4,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hb2 : -(M ^ 2 / G) ≤ c2 * ∫ t in a..b, Real.cos (d2 * t) :=
        hosc_bd c2 d2 (by simpa [c2, neg_sub] using (hbd _ _ (by linarith)).2) hd2
      have hb3 : -(M ^ 2 / G) ≤ c3 * ∫ t in a..b, Real.sin (d2 * t) :=
        hsin_bd c3 d2 (hbd _ _ hp2).1 hd2
      have hdiv4 : 4 * M ^ 2 / G = 4 * (M ^ 2 / G) := by ring
      by_cases hij : i = j
      · subst hij
        have h0c : ∫ t in a..b, Real.cos (d1 * t) = b - a := by simp [d1]
        have h0s : ∫ t in a..b, Real.sin (d1 * t) = 0 := by simp [d1]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), h0c, h0s, mul_zero]; dsimp only [c1]
        rw [← sq, ← sq]
        have hnn : 0 ≤ M ^ 2 / G := by positivity
        linarith
      · have hd1 : G ≤ |d1| := by
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · rw [show d1 = -(α j - α i) by dsimp [d1]; ring, abs_neg,
              abs_of_pos (by linarith [hα_sep i j hlt])]; exact hα_sep i j hlt
          · rw [show d1 = α i - α j from rfl, abs_of_pos (by linarith [hα_sep j i hgt])]
            exact hα_sep j i hgt
        have hb1 : -(M ^ 2 / G) ≤ c1 * ∫ t in a..b, Real.cos (d1 * t) :=
          hosc_bd c1 d1 (hbd _ _ hp1).1 hd1
        have hb4 : -(M ^ 2 / G) ≤ c4 * ∫ t in a..b, Real.sin (d1 * t) :=
          hsin_bd c4 d1 (hbd _ _ hp2).2 hd1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij), zero_sub]
        have hsum := add_le_add (add_le_add hb1 hb2) (add_le_add hb3 hb4)
        linarith
    have hrow : ∀ i ∈ (Finset.univ : Finset (Fin L)),
        ((u i) ^ 2 + (v i) ^ 2) / 2 * (b - a) - 4 * (L : ℝ) * M ^ 2 / G ≤
          ∫ t in a..b, ∑ j : Fin L, ψ i t * ψ j t := fun i _ ↦ by
      rw [int_sum' Finset.univ (fun j t ↦ ψ i t * ψ j t) fun j _ ↦ (hψc i).mul (hψc j)]
      have hle := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hpair i j
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
      linarith [show (L : ℝ) * (4 * M ^ 2 / G) = 4 * (L : ℝ) * M ^ 2 / G by ring]
    have htot := Finset.sum_le_sum hrow
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at htot
    linarith [show (L : ℝ) * (4 * (L : ℝ) * M ^ 2 / G) = 4 * (L : ℝ) ^ 2 * M ^ 2 / G by ring]

/-- Existence of a subinterval of length `u₀ / (2 P)` inside `(γ_r - c/P, γ_r + c/P)` on which
`sgn * Im(prop2ClusterPoly ...)` stays bounded below by `(α / 32) u₀^2`. -/
theorem cluster_subint {D C : ℕ} (hD_pos : 0 < D) (ε : ℕ → ℤ)
    (p₁ p₂ : ℕ → ℕ) (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) (r : ℕ) {sgn Mε K₂ P α c : ℝ}
    (hsgn_abs : |sgn| = 1) (hMε_bd : ∀ m < D, |(ε m : ℝ)| ≤ Mε) (hK₂ : 0 ≤ K₂) (hP1 : 1 ≤ P)
    (hα : 0 < α) (hc : 0 < c) (hdvd : (D : ℤ) ∣ nBase)
    (hdeg : cluster.card ≤ 2 * C ∧ ∀ jm ∈ cluster, |(jm.2 : ℝ) - (nBase : ℝ)| ≤ K₂ * P ∧
      |((jm.2 : ℝ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) -
        (nBase : ℝ)| ≤ K₂ * P)
    (hamp : α ≤ sgn * deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im))
      (2 * Real.pi * r / D) / P ^ 2) :
    let u₀ := min (c / 2) (α / (2 * (1 + 8 * Mε * (C : ℝ) * (K₂ + 1) ^ 3)))
    ∃ t₀ : ℝ, |t₀ - 2 * Real.pi * r / D| ≤ 3 * (u₀ / P) / 4 ∧
      ∀ t ∈ Set.Icc (t₀ - (u₀ / P) / 4) (t₀ + (u₀ / P) / 4),
        (α / 32) * u₀ ^ 2 ≤ sgn * (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im := by
  intro u₀; let γr : ℝ := 2 * Real.pi * (r : ℝ) / (D : ℝ)
  let M₃ : ℝ := 1 + 8 * Mε * (C : ℝ) * (K₂ + 1) ^ 3
  have hMε0 : 0 ≤ Mε := le_trans (abs_nonneg _) (hMε_bd 0 hD_pos)
  have hM₃_pos : 0 < M₃ := by dsimp only [M₃]; positivity
  let cF0 : Fin 2 × ℕ → ℝ := fun jm ↦ ((-2 * ε (jm.2 % D) : ℤ) : ℝ)
  let cF : Fin 2 × ℕ → ℝ := fun jm ↦ sgn * cF0 jm
  let aF : Fin 2 × ℕ → ℝ := fun jm ↦ (((jm.2 : ℤ) - nBase : ℤ) : ℝ)
  let bF : Fin 2 × ℕ → ℝ := fun jm ↦
    (((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase : ℤ) : ℝ)
  have him0 : (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im) =
      fun t ↦ ∑ jm ∈ cluster, cF0 jm * (Real.sin (aF jm * t) - Real.sin (bF jm * t)) :=
    funext fun t ↦ (cluster_re_im D ε p₁ p₂ cluster nBase t).2
  have hfun : (fun t ↦ sgn * (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im) =
      fun t ↦ ∑ jm ∈ cluster, cF jm * (Real.sin (aF jm * t) - Real.sin (bF jm * t)) := by
    ext t; rw [congrFun him0 t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [cF]; ring
  rcases deriv3_sineDiff cluster cF0 aF bF with ⟨hd0r, hd1r, _⟩
  rcases deriv3_sineDiff cluster cF aF bF with ⟨hd0, hd1, hd2⟩
  have hg2 : α * P ^ 2 ≤ ∑ jm ∈ cluster, cF jm *
      (-(aF jm ^ 2 * Real.sin (aF jm * γr)) + bF jm ^ 2 * Real.sin (bF jm * γr)) := by
    have hdr : deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im)) γr =
        ∑ jm ∈ cluster, cF0 jm *
          (-(aF jm ^ 2 * Real.sin (aF jm * γr)) + bF jm ^ 2 * Real.sin (bF jm * γr)) := by
      rw [him0, show deriv (fun t ↦ ∑ jm ∈ cluster, cF0 jm *
        (Real.sin (aF jm * t) - Real.sin (bF jm * t))) = _ from funext fun t ↦ (hd0r t).deriv]
      exact (hd1r γr).deriv
    have hms : sgn * deriv (deriv (fun t ↦ (prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im)) γr =
        ∑ jm ∈ cluster, cF jm *
          (-(aF jm ^ 2 * Real.sin (aF jm * γr)) + bF jm ^ 2 * Real.sin (bF jm * γr)) := by
      rw [hdr, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [cF]; ring
    rw [← hms]; exact (le_div_iff₀ (by positivity : 0 < P ^ 2)).mp hamp
  have hbnd3 : ∀ x, |∑ jm ∈ cluster, cF jm *
      (-(aF jm ^ 3 * Real.cos (aF jm * x)) + bF jm ^ 3 * Real.cos (bF jm * x))| ≤ M₃ * P ^ 3 := by
    intro x; rcases hdeg with ⟨hck, hfk⟩
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * Mε * ((K₂ + 1) * P) ^ 3) fun jm hjm ↦ ?_) ?_)
    · rcases hfk jm hjm with ⟨hfa, hfb⟩
      have hcF_le : |cF jm| ≤ 2 * Mε := by
        dsimp only [cF, cF0]; rw [abs_mul, hsgn_abs, one_mul]; push_cast
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
        linarith [hMε_bd (jm.2 % D) (Nat.mod_lt jm.2 hD_pos)]
      have hpow : ∀ z : ℝ, |z| ≤ K₂ * P → |z ^ 3 * Real.cos (z * x)| ≤ ((K₂ + 1) * P) ^ 3 := by
        intro z hz; rw [abs_mul, abs_pow]
        exact le_trans (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))
          (pow_le_pow_left₀ (abs_nonneg _) (by nlinarith) 3)
      have ha3 := hpow (aF jm) (by simpa [aF] using hfa)
      have hb3 := hpow (bF jm)
        (by dsimp only [bF]; split_ifs at hfb ⊢ <;> (push_cast at hfb ⊢; exact hfb))
      have hsum_ab : |-(aF jm ^ 3 * Real.cos (aF jm * x)) + bF jm ^ 3 * Real.cos (bF jm * x)| ≤
          2 * ((K₂ + 1) * P) ^ 3 := by
        linarith [abs_add_le (-(aF jm ^ 3 * Real.cos (aF jm * x)))
          (bF jm ^ 3 * Real.cos (bF jm * x)), abs_neg (aF jm ^ 3 * Real.cos (aF jm * x))]
      rw [abs_mul]
      exact le_trans (mul_le_mul hcF_le hsum_ab (abs_nonneg _) (by positivity))
        (le_of_eq (by ring))
    · rw [Finset.sum_const, nsmul_eq_mul]
      have h1 : (cluster.card : ℝ) * (4 * Mε * ((K₂ + 1) * P) ^ 3) ≤
          (2 * (C : ℝ)) * (4 * Mε * ((K₂ + 1) * P) ^ 3) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hck) (by positivity)
      have h2 : (2 * (C : ℝ)) * (4 * Mε * ((K₂ + 1) * P) ^ 3) ≤ M₃ * P ^ 3 := by
        dsimp only [M₃]; rw [mul_pow]; nlinarith [pow_pos (by positivity : 0 < P) 3]
      exact le_trans h1 h2
  have hγ0 : (∑ jm ∈ cluster, cF jm * (Real.sin (aF jm * γr) - Real.sin (bF jm * γr))) = 0 := by
    rw [← congrFun hfun γr, (cluster_im_d2_gamma hD_pos ε p₁ p₂ cluster hdvd r).1, mul_zero]
  rcases subint_of_d2 hd0 hd1 hd2 hγ0 hα hc hP1 hM₃_pos hg2 hbnd3 with ⟨t₀, htd, htg⟩
  exact ⟨t₀, htd, fun t ht ↦ by rw [congrFun hfun t]; exact htg t ht⟩

/-- Uniform `L^∞` and Lipschitz bounds on the real and imaginary parts of `prop2ClusterPoly`. -/
theorem cluster_re_im_bd {D C : ℕ} (hD : 0 < D) (ε : ℕ → ℤ) (p₁ p₂ : ℕ → ℕ)
    (cluster : Finset (Fin 2 × ℕ)) (nBase : ℤ) {Mε K₂ P : ℝ}
    (hMε0 : 0 ≤ Mε) (hMε : ∀ m < D, |(ε m : ℝ)| ≤ Mε) (hK₂ : 0 ≤ K₂) (hP : 1 ≤ P)
    (hcard : cluster.card ≤ 2 * C)
    (hfreq : ∀ jm ∈ cluster, |(jm.2 : ℝ) - (nBase : ℝ)| ≤ K₂ * P ∧
      |((jm.2 : ℝ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℝ) * (D : ℝ)) -
        (nBase : ℝ)| ≤ K₂ * P) :
    (∀ t, |(prop2ClusterPoly D ε p₁ p₂ cluster nBase t).re| +
        |(prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im| ≤ 1 + 16 * Mε * (C : ℝ)) ∧
    (∀ t γ, |(prop2ClusterPoly D ε p₁ p₂ cluster nBase t).re -
          (prop2ClusterPoly D ε p₁ p₂ cluster nBase γ).re| +
        |(prop2ClusterPoly D ε p₁ p₂ cluster nBase t).im -
          (prop2ClusterPoly D ε p₁ p₂ cluster nBase γ).im| ≤
      (1 + 16 * Mε * (C : ℝ) * (K₂ + 1)) * P * |t - γ|) := by
  let cF : Fin 2 × ℕ → ℝ := fun jm ↦ ((-2 * ε (jm.2 % D) : ℤ) : ℝ)
  let aF : Fin 2 × ℕ → ℝ := fun jm ↦ (((jm.2 : ℤ) - nBase : ℤ) : ℝ)
  let bF : Fin 2 × ℕ → ℝ := fun jm ↦
    (((jm.2 : ℤ) - ((if jm.1 = 0 then p₁ jm.2 else p₂ jm.2 : ℕ) : ℤ) * D - nBase : ℤ) : ℝ)
  have hcF : ∀ jm, |cF jm| ≤ 2 * Mε := fun jm ↦ by
    dsimp only [cF]; push_cast; rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    linarith [hMε (jm.2 % D) (Nat.mod_lt jm.2 hD)]
  have habF : ∀ jm ∈ cluster, |aF jm| ≤ K₂ * P ∧ |bF jm| ≤ K₂ * P := fun jm hjm ↦ by
    rcases hfreq jm hjm with ⟨ha, hb⟩; refine ⟨by simpa [aF] using ha, ?_⟩
    dsimp only [bF]; split_ifs at hb ⊢ <;> (push_cast at hb ⊢; exact hb)
  have hcr : (cluster.card : ℝ) ≤ 2 * (C : ℝ) := by exact_mod_cast hcard
  have hbd : ∀ (f : ℝ → ℝ) (t : ℝ), (∀ x, |f x| ≤ 1) →
      |∑ jm ∈ cluster, cF jm * (f (aF jm * t) - f (bF jm * t))| ≤ 8 * Mε * (C : ℝ) := fun f t hf ↦
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * Mε) fun jm _ ↦ by
        rw [abs_mul]
        have hf2 : |f (aF jm * t) - f (bF jm * t)| ≤ 2 :=
          le_trans (abs_sub _ _) (by linarith [hf (aF jm * t), hf (bF jm * t)])
        exact le_trans (mul_le_mul (hcF jm) hf2 (abs_nonneg _) (by positivity))
          (le_of_eq (by ring)))
        (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact le_trans (mul_le_mul_of_nonneg_right hcr (by positivity)) (le_of_eq (by ring))))
  have hlip : ∀ (f : ℝ → ℝ) (t γ : ℝ), (∀ x y, |f x - f y| ≤ |x - y|) →
      |∑ jm ∈ cluster, (cF jm * (f (aF jm * t) - f (bF jm * t)) -
        cF jm * (f (aF jm * γ) - f (bF jm * γ)))| ≤ 8 * Mε * (C : ℝ) * K₂ * P * |t - γ| := by
    intro f t γ hf
    refine le_trans (Finset.abs_sum_le_sum_abs _ _)
      (le_trans (Finset.sum_le_sum (g := fun _ ↦ 4 * Mε * K₂ * P * |t - γ|) fun jm hjm ↦ ?_)
        (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact le_trans (mul_le_mul_of_nonneg_right hcr (by positivity)) (le_of_eq (by ring))))
    rcases habF jm hjm with ⟨ha, hb⟩
    rw [show cF jm * (f (aF jm * t) - f (bF jm * t)) - cF jm * (f (aF jm * γ) - f (bF jm * γ)) =
      cF jm * ((f (aF jm * t) - f (aF jm * γ)) - (f (bF jm * t) - f (bF jm * γ))) by ring,
      abs_mul]
    have h1 : |f (aF jm * t) - f (aF jm * γ)| ≤ K₂ * P * |t - γ| := (hf _ _).trans
      (by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    have h2 : |f (bF jm * t) - f (bF jm * γ)| ≤ K₂ * P * |t - γ| := (hf _ _).trans
      (by rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _))
    exact le_trans (mul_le_mul (hcF jm) (le_trans (abs_sub _ _) (add_le_add h1 h2))
      (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  constructor
  · intro t
    rw [(cluster_re_im D ε p₁ p₂ cluster nBase t).1,
      (cluster_re_im D ε p₁ p₂ cluster nBase t).2]
    linarith [hbd Real.cos t Real.abs_cos_le_one, hbd Real.sin t Real.abs_sin_le_one]
  · intro t γ; rw [(cluster_re_im D ε p₁ p₂ cluster nBase t).1,
      (cluster_re_im D ε p₁ p₂ cluster nBase γ).1, (cluster_re_im D ε p₁ p₂ cluster nBase t).2,
      (cluster_re_im D ε p₁ p₂ cluster nBase γ).2,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have h1 := hlip Real.cos t γ abs_cos_sub_le'
    have h2 := hlip Real.sin t γ abs_sin_sub_le'
    have hnn : 0 ≤ (1 + 16 * Mε * (C : ℝ)) * P * |t - γ| := by positivity
    have hdiff : (1 + 16 * Mε * (C : ℝ) * (K₂ + 1)) * P * |t - γ| -
        16 * Mε * (C : ℝ) * K₂ * P * |t - γ| = (1 + 16 * Mε * (C : ℝ)) * P * |t - γ| := by ring
    linarith

end

end Papers.arxiv_2312_04454
