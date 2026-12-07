module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. García-Parrado, "An ideal conformally
   covariant characterization of the Kerr conformal structure", arXiv:2308.04783 (v2),
   https://arxiv.org/abs/2308.04783. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.KerrPrincipalPlane
public import Papers.arxiv_2308_04783.ConformalEinstein

import PaperLib.Geometry.Lorentzian.KerrConformalObstruction
import Mathlib.Analysis.Convex.PathConnected

/-!
# Conformally Covariant Characterization of the Kerr Conformal Structure (Section 5)

Formalization of Section 5 of A. García-Parrado,
*"An ideal conformally covariant characterization of the Kerr conformal structure"*
(`arXiv:2308.04783v2`):

1. **Lemma 1 (`lem:rescaling-properties`, Eqs. 36a--36h) and Remark 2**: conformal rescaling laws
   under $g_{ab} = \Theta^2 \tilde{g}_{ab}$ and `IsConformallyCovariantWeight` statements
   (including weight `0` for $\mathcal{D}_{abcd}$).
2. **Eq. (37) (`main.tex:529`, sharp repair + counterexample)**: $\tilde{\nabla}_a \tilde{w} =
   \Theta^2(2w\Upsilon_a + \nabla_a w)$ and counterexample refuting literal Eq. (37) without
   $\Theta^2$.
3. **Lemma 2 (`lemm:rescale-lambda`, Eqs. 38--39, 41)**: conformal laws for $\lambda_a$,
   $\Lambda_a$, and $\Lambda^d$.
4. **Lemma 3 (`eq:conformal-rescaling-tildeXi`, Eq. 42) and Remark 3 (`eq:rescale-xi`, Eq. 44)**:
   sharp $\Theta^6$ rescaling $\tilde{\Xi}_{ac} = \Theta^6 \xi_{ac}$ for Einstein $\tilde{g}_{ab}$,
   counterexample refuting $\Theta^4$, and unconditional $\Theta^6$ covariance of $\xi_{ac}$.
5. **Theorem 4 (`theo:typeDunphysical`, `main.tex:607-611`)**: flat Minkowski counterexample
   showing $\mathcal{D}_{abcd} = 0$ is insufficient without $a \neq 0$, plus sharp local/global
   repairs.
6. **Eqs. (46)--(49) and Remark 4 (`rem:conformal-covariance`)**: conformal laws for $Z$, $z$,
   $z^3(w^*)^8$ ($\Theta^{34}$), $18\,\mathrm{Re}(w^3 z^*) - |z|^2$ ($\Theta^{12}$), the
   Ferrando--Sáez ratio ($\Theta^{-2}$), and conformal covariance of (45a)--(45d).
7. **Necessity for Conformal Kerr and Conformal Kerr--NUT**: conformal rescalings of non-flat Kerr
   and Kerr--NUT satisfy all hypotheses of Theorem 5 / Remark 5 (1st sentence) on the
   $C \cdot C \neq 0$ locus (and on a nonempty open subset) while violating principal timelike
   2-plane annihilation.
8. **Refutations of Theorem 5 (`theo:kerr-conformal`) and Remark 5 (1st sentence)**:
   for every $m > 0$, `ehlersKundtB1Metric m hm` and every conformal rescaling satisfy all
   hypotheses of Theorem 5 and Remark 5 (1st sentence) everywhere yet are not locally conformal at
   any point to any Kerr or Kerr--NUT metric.
9. **Remark 5 Second Sentence and Standing Non-Vacuity**: characterization of local conformality to
   Einstein Petrov type D, `AdS₂ × ℍ²` non-Ricci-flatness counterexample, and joint witnesses.
-/

public section

namespace Papers.arxiv_2308_04783

open Bundle CovariantDerivative FiberBundle Filter LinearMap.BilinForm Manifold
open Riemannian.Tensor Set TauCeti.Manifold TauCeti.Manifold.ContMDiffNondegenerateMetric
open TauCeti.Manifold.Orientation TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-! ### Private Scaling and Witness Helpers -/

section PrivateHelpers

private lemma real_zpow_nat_smul_complex (r : ℝ) (n : ℕ) (z : ℂ) :
    (r ^ (n : ℤ)) • z = (r : ℂ) ^ n * z := by
  rw [zpow_natCast, Complex.real_smul, Complex.ofReal_pow]

private lemma real_zpow_neg_nat_smul_complex (r : ℝ) (n : ℕ) (z : ℂ) :
    (r ^ (-(n : ℤ))) • z = ((r : ℂ) ^ n)⁻¹ * z := by
  rw [zpow_neg, zpow_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

private lemma real_zpow_nat_smul_linear4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (n : ℕ) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    (r ^ (n : ℤ)) • T = ((r : ℂ) ^ n) • T := by
  ext a b c d; simp only [LinearMap.smul_apply, real_zpow_nat_smul_complex, smul_eq_mul]

private lemma real_zpow_neg_nat_smul_linear4 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (n : ℕ) (T : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    (r ^ (-(n : ℤ))) • T = (((r : ℂ) ^ n)⁻¹) • T := by
  ext a b c d; simp only [LinearMap.smul_apply, real_zpow_neg_nat_smul_complex, smul_eq_mul]

private lemma real_zpow_nat_smul_linear2 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (r : ℝ) (n : ℕ) (T : V →ₗ[ℝ] V →ₗ[ℝ] ℂ) :
    (r ^ (n : ℤ)) • T = ((r : ℂ) ^ n) • T := by
  ext a b; simp only [LinearMap.smul_apply, real_zpow_nat_smul_complex, smul_eq_mul]

private lemma connectedSpace_ehlersKundtB1Domain_aux (m : ℝ) :
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) := by
  have hconv : Convex ℝ (Lorentzian.ehlersKundtB1Domain m : Set E4) := by
    intro x hx y hy a b ha hb hab
    rw [SetLike.mem_coe, Lorentzian.mem_ehlersKundtB1Domain_iff] at hx hy ⊢
    change 2 * m < a * x 1 + b * y 1
    have hc : a * (2 * m) + b * (2 * m) = 2 * m := by rw [← add_mul, hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · linarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  change ConnectedSpace ↑(Lorentzian.ehlersKundtB1Domain m : Set E4)
  rw [← isConnected_iff_connectedSpace]
  refine hconv.isConnected ⟨WithLp.toLp 2 ![0, 2 * m + 1, 0, 0], ?_⟩
  rw [SetLike.mem_coe, Lorentzian.mem_ehlersKundtB1Domain_iff]
  change 2 * m < 2 * m + 1; linarith

private lemma isLorentzianMetric_conformalScaleNeZero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg₀ : IsLorentzianMetric 3 g₀) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    IsLorentzianMetric 3 (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) := by
  rw [isLorentzianMetric_iff]
  intro x
  have hc2 : 0 < Θ x ^ 2 := sq_pos_of_ne_zero (hΘ_ne x)
  have hQ : ((physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x).toBilinForm.toQuadraticMap =
      (Θ x ^ 2) • (g₀ x).toBilinForm.toQuadraticMap :=
    QuadraticMap.ext fun v ↦ g₀.conformalScaleNeZero_apply Θ hΘ hΘ_ne x v v
  have hsig : g₀.signature x = (3, 1) := (isLorentzianMetric_iff 3 g₀).mp hg₀ x
  rw [← hsig]
  exact Prod.ext
    (by rw [signature_fst, signature_fst, hQ, QuadraticForm.sigPos_smul_of_pos _ hc2])
    (by rw [signature_snd, signature_snd, hQ, QuadraticForm.sigNeg_smul_of_pos _ hc2])

private lemma isLocallyConformalToEinstein_conformalScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hEin : g₀.IsEinstein)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    IsLocallyConformalToEinstein (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) :=
  ((physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).isLocallyConformalToEinstein_iff).mpr fun x ↦
    ((physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne).isLocallyConformalToEinsteinAt_iff x).mpr
      ⟨⊤, trivial, g₀.restrictOpenTangentSpace ⊤, Θ ∘ Subtype.val,
        hΘ.comp (contMDiff_subtype_val (I := I) (U := ⊤) (n := ∞)),
        fun y ↦ hΘ_ne y.1, hEin.restrictOpenTangentSpace ⊤, by
          ext y u v
          rw [restrictOpenTangentSpace_apply, eq_1_unphysicaltophysical_downstairs,
            conformalScaleNeZero_apply, restrictOpenTangentSpace_apply]
          rfl⟩

private lemma exists_kerrNUT_weylScalar_ne_zero {M₀ a₀ n₀ : ℝ} (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0) :
    ∃ x : Lorentzian.kerrNUTDomain a₀ n₀,
      (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀).weylScalar x ≠ 0 := by
  let r₀ : ℝ := if n₀ = 0 then 1 else if M₀ ^ 2 ≠ n₀ ^ 2 then 0 else n₀
  let z₀ : E4 := WithLp.toLp 2 ![0, r₀, 0, 0]
  have hr₀_pos : 0 < r₀ ^ 2 + n₀ ^ 2 := by
    by_cases hn : n₀ = 0
    · simp only [r₀, hn, ↓reduceIte]; norm_num
    · linarith [sq_nonneg r₀, sq_pos_of_ne_zero hn]
  have hz₀_mem : z₀ ∈ Lorentzian.kerrNUTDomain a₀ n₀ := by
    rw [Lorentzian.mem_kerrNUTDomain_iff]
    exact ⟨by simp [z₀], by simp [z₀], by simpa [z₀] using hr₀_pos⟩
  refine ⟨⟨z₀, hz₀_mem⟩, fun hW0 ↦ ?_⟩
  have hre := Lorentzian.re_weylScalarA_eq_half_weylScalar_of_isLorentzianMetric
    (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀)
    (Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric M₀ a₀ n₀)
    (Lorentzian.kerrNUTOrientation a₀ n₀) ⟨z₀, hz₀_mem⟩
  rw [hW0, mul_zero, Lorentzian.weylScalarA_ingoingKerrNUTMetric,
    Lorentzian.kerrNUTWeylW_def] at hre
  have hzeta : (z₀ 1 : ℂ) + Complex.I * (Lorentzian.kerrNUTRho a₀ n₀ z₀ : ℂ) =
      (r₀ : ℂ) + Complex.I * (n₀ : ℂ) := by simp [z₀, Lorentzian.kerrNUTRho_def]
  rw [hzeta] at hre
  let c : ℂ := (M₀ : ℂ) + Complex.I * (n₀ : ℂ)
  let ζ : ℂ := (r₀ : ℂ) + Complex.I * (n₀ : ℂ)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by
    have h1 : r₀ = 0 := by simpa [ζ] using congrArg Complex.re h0
    have h2 : n₀ = 0 := by simpa [ζ] using congrArg Complex.im h0
    rw [h1, h2] at hr₀_pos; norm_num at hr₀_pos
  have hζ_conj : ζ * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) = ((r₀ ^ 2 + n₀ ^ 2 : ℝ) : ℂ) := by
    dsimp only [ζ]; push_cast; ring_nf; simp [Complex.I_sq]
  have hscale : 24 * (-c / ζ ^ 3) ^ 2 * (((r₀ ^ 2 + n₀ ^ 2) ^ 6 : ℝ) : ℂ) =
      24 * (c ^ 2 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6) := by
    have h6 : (((r₀ ^ 2 + n₀ ^ 2) ^ 6 : ℝ) : ℂ) =
      ζ ^ 6 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6 := by
      rw [← mul_pow, hζ_conj, Complex.ofReal_pow]
    rw [h6]; field_simp [hζ_ne]
  have hre0 : (c ^ 2 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6).re = 0 := by
    have h0 : (24 * (-c / ζ ^ 3) ^ 2 * (((r₀ ^ 2 + n₀ ^ 2) ^ 6 : ℝ) : ℂ)).re = 0 := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      change (24 * (-(M₀ + Complex.I * n₀) / (r₀ + Complex.I * n₀) ^ 3) ^ 2).re * _ = 0
      rw [hre, zero_mul]
    rw [hscale, Complex.mul_re] at h0
    simp only [Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h0
    linarith
  by_cases hn : n₀ = 0
  · have hM : M₀ ≠ 0 := hMn.resolve_right (not_not.mpr hn)
    have hr₀ : r₀ = 1 := by simp [r₀, hn]
    have hC : c ^ 2 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6 = ((M₀ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]; rw [hr₀, hn]; simp
    rw [hC, Complex.ofReal_re] at hre0; exact pow_ne_zero 2 hM hre0
  · by_cases hMn2 : M₀ ^ 2 ≠ n₀ ^ 2
    · have hr₀ : r₀ = 0 := by simp [r₀, hn, hMn2]
      have hC : c ^ 2 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6 =
          ((-(M₀ ^ 2 - n₀ ^ 2) * n₀ ^ 6 : ℝ) : ℂ) +
            Complex.I * ((-2 * M₀ * n₀ ^ 7 : ℝ) : ℂ) := by
        dsimp only [c]; rw [hr₀]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre0
      exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hMn2)) (pow_ne_zero 6 hn)
        (by linear_combination hre0)
    · have hMn2_eq : M₀ ^ 2 = n₀ ^ 2 := not_ne_iff.mp hMn2
      have hM : M₀ ≠ 0 := fun hM0 ↦ hn (sq_eq_zero_iff.mp (by rw [← hMn2_eq, hM0]; norm_num))
      have hr₀ : r₀ = n₀ := by simp [r₀, hn, hMn2_eq]
      have hC : c ^ 2 * ((r₀ : ℂ) - Complex.I * (n₀ : ℂ)) ^ 6 =
          ((-16 * M₀ * n₀ ^ 7 : ℝ) : ℂ) +
            Complex.I * ((8 * (M₀ ^ 2 - n₀ ^ 2) * n₀ ^ 6 : ℝ) : ℂ) := by
        dsimp only [c]; rw [hr₀]
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      rw [hC, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at hre0
      exact mul_ne_zero (mul_ne_zero (by norm_num : (-16 : ℝ) ≠ 0) hM) (pow_ne_zero 7 hn)
        (by linarith)

private lemma not_isLocallyConformalToMetricAt_ehlersKundtB1_rescaled
    {m : ℝ} (hm : 0 < m) (Θ₀ : Lorentzian.ehlersKundtB1Domain m → ℝ)
    (hΘ₀ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ Θ₀) (hΘ₀_ne : ∀ x, Θ₀ x ≠ 0)
    (M₀ a₀ n₀ : ℝ) (x : Lorentzian.ehlersKundtB1Domain m) :
    ¬ IsLocallyConformalToMetricAt
        (physicalToUnphysicalMetric (Lorentzian.ehlersKundtB1Metric m hm) Θ₀ hΘ₀ hΘ₀_ne)
        (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀) x := by
  intro h
  obtain ⟨U, hxU, g₁, Θ, hΘ, hΘ_ne, f, hf, hgU⟩ := (isLocallyConformalToMetricAt_def _ _ _).mp h
  let Ψ : U → ℝ := fun y ↦ Θ₀ y.1 / Θ y
  have hΨ : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ Ψ := fun y ↦
    ((hΘ₀.comp (contMDiff_subtype_val (I := 𝓘(ℝ, E4)) (U := U) (n := ∞))) y).mul
      ((contDiffAt_inv ℝ (hΘ_ne y)).contMDiffAt.comp y (hΘ y))
  have hΨ_ne : ∀ y : U, Ψ y ≠ 0 := fun y ↦ div_ne_zero (hΘ₀_ne y.1) (hΘ_ne y)
  have hg₁ : g₁ =
      ((Lorentzian.ehlersKundtB1Metric m hm).restrictOpenTangentSpace U).conformalScaleNeZero
        Ψ hΨ hΨ_ne := by
    ext y u v
    have hy := congrArg (fun g' : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E4)) (M := U) ↦
      g' y u v) hgU
    rw [restrictOpenTangentSpace_apply, eq_1_unphysicaltophysical_downstairs,
      eq_1_unphysicaltophysical_downstairs] at hy
    rw [conformalScaleNeZero_apply, restrictOpenTangentSpace_apply, div_pow, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero 2 (hΘ_ne y))]
    linear_combination -hy
  rw [hg₁] at hf
  exact Lorentzian.not_locallyConformal_ehlersKundtB1_ingoingKerrNUT' hm M₀ a₀ n₀ U ⟨x, hxU⟩
    Ψ hΨ hΨ_ne f hf

end PrivateHelpers

/-! ### 1. Lemma 1 (`lem:rescaling-properties`, Eqs. 36a--36h) and Remark 2 -/

section Lemma1AndRemark2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Eq. (36a) (`eq:weylunphys-cov-to-weylphys`): $C_{abcd} = \Theta^2 \tilde{W}_{abcd}$. -/
theorem eq_36a_penroseWeylTensor_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    Lorentzian.penroseWeylTensor (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x =
      (Θ x ^ 2) • Lorentzian.penroseWeylTensor g₀ x :=
  Lorentzian.penroseWeylTensor_conformalScaleNeZero g₀ Θ hΘ hΘ_ne hn x

/-- Conformal rescaling of the right Hodge dual $C^*_{abcd} = \Theta^2 \tilde{W}^*_{abcd}$. -/
theorem weylRightDual_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylRightDual (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x =
      (Θ x ^ 2) • weylRightDual g₀ o x :=
  Lorentzian.weylRightDual_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Eq. (36b): $\tilde{a} = \Theta^4 a$. -/
theorem eq_36b_weylScalarA_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarA g₀ o x =
      (Θ x : ℂ) ^ 4 * weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.weylScalarA_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Eq. (36c): $\tilde{b} = \Theta^6 b$. -/
theorem eq_36c_weylScalarB_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarB g₀ o x =
      (Θ x : ℂ) ^ 6 * weylScalarB (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.weylScalarB_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Eq. (36d) (`eq:conformal-rescaling-w`): $\tilde{w} = \Theta^2 w$. -/
theorem eq_36d_weylScalarW_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    weylScalarW g₀ o x =
      (Θ x : ℂ) ^ 2 * weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.weylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

omit [FiniteDimensional ℝ E] in
/-- Eq. (36e): $\tilde{G}_{abcd} = G_{abcd} / \Theta^4$. -/
theorem eq_36e_bivectorMetricG_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M) :
    bivectorMetricG g₀ x =
      (Θ x ^ 4)⁻¹ • bivectorMetricG (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x :=
  Lorentzian.bivectorMetricG_conformalScaleNeZero g₀ Θ hΘ hΘ_ne x

/-- Eq. (36f): $\tilde{\mathcal{G}}_{abcd} = \mathcal{G}_{abcd} / \Theta^4$. -/
theorem eq_36f_selfDualMetricG_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualMetricG g₀ o x =
      ((Θ x : ℂ) ^ 4)⁻¹ • selfDualMetricG (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.selfDualMetricG_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Eq. (36g): $\tilde{\mathcal{W}}_{abcd} = \mathcal{W}_{abcd} / \Theta^2$. -/
theorem eq_36g_selfDualWeyl_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    selfDualWeyl g₀ o x =
      ((Θ x : ℂ) ^ 2)⁻¹ • selfDualWeyl (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.selfDualWeyl_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Eq. (36h) (`eq:conformal-rescaling-D`): $\tilde{\mathcal{D}}_{abcd} = \mathcal{D}_{abcd}$. -/
theorem eq_36h_petrovTensorD_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    petrovTensorD g₀ o x = petrovTensorD (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.petrovTensorD_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o x

/-- Conformal rescaling $\tilde{C} \cdot \tilde{C} = \Theta^4 (C \cdot C)$. -/
theorem weylQuadScalar_conformalScale [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (hn : Module.finrank ℝ E ≠ 2) (x : M) :
    weylQuadScalar g₀ x = Θ x ^ 4 * weylQuadScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x :=
  g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne hn x

/-- **Lemma 1 (`lem:rescaling-properties`, Eqs. 36a--36h)**: conformal rescaling relations between
the physical concomitants of $\tilde{g}_{ab}$ and the unphysical concomitants of
$g_{ab} = \Theta^2 \tilde{g}_{ab}$. -/
theorem lemma_1_rescaling_properties [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) (x : M) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    Lorentzian.penroseWeylTensor g x = (Θ x ^ 2) • Lorentzian.penroseWeylTensor g₀ x ∧
    weylScalarA g₀ o x = (Θ x : ℂ) ^ 4 * weylScalarA g o x ∧
    weylScalarB g₀ o x = (Θ x : ℂ) ^ 6 * weylScalarB g o x ∧
    weylScalarW g₀ o x = (Θ x : ℂ) ^ 2 * weylScalarW g o x ∧
    bivectorMetricG g₀ x = (Θ x ^ 4)⁻¹ • bivectorMetricG g x ∧
    selfDualMetricG g₀ o x = ((Θ x : ℂ) ^ 4)⁻¹ • selfDualMetricG g o x ∧
    selfDualWeyl g₀ o x = ((Θ x : ℂ) ^ 2)⁻¹ • selfDualWeyl g o x ∧
    petrovTensorD g₀ o x = petrovTensorD g o x :=
  ⟨eq_36a_penroseWeylTensor_conformalScale g₀ Θ hΘ hΘ_ne
     (by have h := o.card_eq; simp only [Fintype.card_fin] at h; omega) x,
   eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x,
   eq_36c_weylScalarB_conformalScale g₀ Θ hΘ hΘ_ne o x,
   eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
   eq_36e_bivectorMetricG_conformalScale g₀ Θ hΘ hΘ_ne x,
   eq_36f_selfDualMetricG_conformalScale g₀ Θ hΘ hΘ_ne o x,
   eq_36g_selfDualWeyl_conformalScale g₀ Θ hΘ hΘ_ne o x,
   eq_36h_petrovTensorD_conformalScale g₀ Θ hΘ hΘ_ne o x⟩

/-- **Remark 2 (`main.tex:516-520`)**: conformal covariance weights of the algebraic
Weyl concomitants (`C^a_{bcd}` weight `0`, `C_{abcd}` weight `-2`, `C^*_{abcd}` weight `-2`,
`G_{abcd}` weight `-4`, `\mathcal{G}_{abcd}` weight `-4`, `\mathcal{W}_{abcd}` weight `-2`,
`C \cdot C` weight `4`, `a` weight `4`, `b` weight `6`, `w` weight `2`, and `\mathcal{D}_{abcd}`
weight `0` by Eq. 36h). -/
theorem remark_2_conformal_covariance [T2Space M]
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) :
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        g.weylEndo g.leviCivitaConnection x) 0 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        Lorentzian.penroseWeylTensor g x) (-2) ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylRightDual g o x) (-2) ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ bivectorMetricG g x) (-4) ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ selfDualMetricG g o x) (-4) ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ selfDualWeyl g o x) (-2) ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylQuadScalar g x) 4 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylScalarA g o x) 4 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylScalarB g o x) 6 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylScalarW g o x) 2 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ petrovTensorD g o x) 0 := by
  have hn : Module.finrank ℝ E ≠ 2 := by have h := o.card_eq; simp at h; omega
  refine ⟨?_, eq_36a_weyl_cov_weight_neg_two hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    rw [zpow_zero, one_smul]
    exact eq_10_weylunphystoweylphys g₀ Θ hΘ hΘ_ne hn x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change weylRightDual g₀ o x = (Θ x ^ (-2 : ℤ)) •
      weylRightDual (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast,
      weylRightDual_conformalScale g₀ Θ hΘ hΘ_ne o x,
      inv_smul_smul₀ (pow_ne_zero 2 (hΘ_ne x))]
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change bivectorMetricG g₀ x = (Θ x ^ (-4 : ℤ)) •
      bivectorMetricG (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x
    rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast]
    exact eq_36e_bivectorMetricG_conformalScale g₀ Θ hΘ hΘ_ne x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change selfDualMetricG g₀ o x = (Θ x ^ (-4 : ℤ)) •
      selfDualMetricG (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, real_zpow_neg_nat_smul_linear4]
    exact eq_36f_selfDualMetricG_conformalScale g₀ Θ hΘ hΘ_ne o x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change selfDualWeyl g₀ o x = (Θ x ^ (-2 : ℤ)) •
      selfDualWeyl (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, real_zpow_neg_nat_smul_linear4]
    exact eq_36g_selfDualWeyl_conformalScale g₀ Θ hΘ hΘ_ne o x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change weylQuadScalar g₀ x =
      (Θ x ^ (4 : ℤ)) • weylQuadScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, zpow_natCast, smul_eq_mul]
    exact weylQuadScalar_conformalScale g₀ Θ hΘ hΘ_ne hn x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change weylScalarA g₀ o x =
      (Θ x ^ (4 : ℤ)) • weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (4 : ℤ) = (4 : ℕ) by rfl, real_zpow_nat_smul_complex]
    exact eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change weylScalarB g₀ o x =
      (Θ x ^ (6 : ℤ)) • weylScalarB (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (6 : ℤ) = (6 : ℕ) by rfl, real_zpow_nat_smul_complex]
    exact eq_36c_weylScalarB_conformalScale g₀ Θ hΘ hΘ_ne o x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    change weylScalarW g₀ o x =
      (Θ x ^ (2 : ℤ)) • weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (2 : ℤ) = (2 : ℕ) by rfl, real_zpow_nat_smul_complex]
    exact eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x
  · rw [isConformallyCovariantWeight_iff]; intro g₀ Θ hΘ hΘ_ne x
    rw [zpow_zero, one_smul]
    exact eq_36h_petrovTensorD_conformalScale g₀ Θ hΘ hΘ_ne o x

end Lemma1AndRemark2

/-! ### 2. Eq. (37) Conformal Law for `∇w` (Sharp Repair + Counterexample) -/

section Eq37GradientW

/-- **Eq. (37) (`main.tex:529`, sharp repair)**: under $g_{ab} = \Theta^2 \tilde{g}_{ab}$,
$\tilde{\nabla}_a \tilde{w} = \Theta^2 (2 w \Upsilon_a + \nabla_a w)$ (restoring the omitted
$\Theta^2$ factor). -/
theorem eq_37_gradWeylScalarW_conformalScale
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    gradWeylScalarW g₀ o x =
      (Θ x : ℂ) ^ 2 • ((2 * weylScalarW g o x) •
        (Complex.ofRealCLM.comp (logDerivForm (I := I) Θ x)) + gradWeylScalarW g o x) :=
  Lorentzian.gradWeylScalarW_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o ha

/-- **Counterexample refuting literal Eq. (37) (`main.tex:529`) without $\Theta^2$**: on smooth
connected 4D Lorentzian Ehlers--Kundt B1 `ehlersKundtB1Metric 1` with constant conformal factor
$\Theta = 2$, $\tilde{\nabla}_a \tilde{w} = 4 \nabla_a w \neq \nabla_a w$ at $x_0 =
  (0, 3, 0, 0)$. -/
theorem counterexample_eq_37_missing_theta_sq :
    let g₀ := Lorentzian.ehlersKundtB1Metric 1 zero_lt_one
    let o := Lorentzian.ehlersKundtB1Orientation 1
    let Θ : Lorentzian.ehlersKundtB1Domain 1 → ℝ := fun _ ↦ 2
    let hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ := contMDiff_const
    let hΘ_ne : ∀ x, Θ x ≠ 0 := fun _ ↦ two_ne_zero
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let x₀ : Lorentzian.ehlersKundtB1Domain 1 :=
      ⟨WithLp.toLp 2 ![0, 3, 0, 0],
        by simpa using Lorentzian.witness_mem_ehlersKundtB1Domain zero_lt_one⟩
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain 1) ∧
      IsLorentzianMetric 3 g₀ ∧
      weylScalarA g₀ o x₀ ≠ 0 ∧
      gradWeylScalarW g₀ o x₀ ≠
        (2 * weylScalarW g o x₀) •
          (Complex.ofRealCLM.comp (logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ x₀)) +
          gradWeylScalarW g o x₀ := by
  intro g₀ o Θ hΘ hΘ_ne g x₀
  have ha₀ : weylScalarA g₀ o x₀ ≠ 0 :=
    Lorentzian.weylScalarA_ehlersKundtB1Metric_ne_zero 1 zero_lt_one x₀
  refine ⟨connectedSpace_ehlersKundtB1Domain_aux 1,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric 1 zero_lt_one, ha₀, fun hbad ↦ ?_⟩
  have ha : weylScalarA g o x₀ ≠ 0 := fun h0 ↦
    ha₀ (by rw [eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x₀, h0, mul_zero])
  have hgood := eq_37_gradWeylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o ha
  have hlog : logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ x₀ = 0 := by
    rw [logDerivForm_def]; simp [Θ, mvfderiv_const]
  rw [hlog] at hbad hgood
  simp only [ContinuousLinearMap.comp_zero, smul_zero, zero_add] at hbad hgood
  have h3 : (3 : ℂ) • gradWeylScalarW g o x₀ = 0 := by
    have h4 : (4 : ℂ) • gradWeylScalarW g o x₀ = (1 : ℂ) • gradWeylScalarW g o x₀ := by
      rw [one_smul, show (4 : ℂ) = (Θ x₀ : ℂ) ^ 2 by norm_num [Θ], ← hgood, hbad]
    rw [show (3 : ℂ) = 4 - 1 by norm_num, sub_smul, h4, sub_self]
  have hg₀_zero : gradWeylScalarW g₀ o x₀ = 0 := by
    rw [hgood, (smul_eq_zero.mp h3).resolve_left (by norm_num), smul_zero]
  have hev := congrArg (fun α : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x₀ →L[ℝ] ℂ ↦
    α (Lorentzian.ehlersKundtB1Frame 1 zero_lt_one 1 x₀)) hg₀_zero
  change Lorentzian.gradWeylScalarW g₀ o x₀ (Lorentzian.ehlersKundtB1Frame 1 zero_lt_one 1 x₀) = 0
    at hev
  rw [Lorentzian.gradWeylScalarW_ehlersKundtB1Frame] at hev
  simp only [↓reduceIte, Complex.ext_iff, Complex.zero_re, Complex.ofReal_re] at hev
  have hsqrt : 0 < Real.sqrt (1 - 2 * 1 / x₀.1 1) :=
    Real.sqrt_pos.mpr (by simp [x₀]; norm_num)
  have hnum : 3 * 1 / x₀.1 1 ^ 4 ≠ 0 := by simp [x₀]
  exact mul_ne_zero hnum hsqrt.ne' hev.1

end Eq37GradientW

/-! ### 3. Lemma 2 (`lemm:rescale-lambda`, Eqs. 38--39, 41) -/

section Lemma2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Lemma 2 (`lemm:rescale-lambda`, Eq. 39 `eq:lambda-conf-transf`)**:
$\tilde{\lambda}_a = \Theta^2 \lambda_a$. -/
theorem lemma_2_rescale_conformalWeylOneForm
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalWeylOneForm g₀ o x =
      (Θ x : ℂ) ^ 2 • conformalWeylOneForm (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.conformalWeylOneForm_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha

/-- **Lemma 2 (covariant Gover--Nurowski 1-form law in proof of `lemm:rescale-lambda`)**:
$\tilde{\Lambda}_a = \Lambda_a - \Upsilon_a$ wherever $C \cdot C \neq 0$. -/
theorem lemma_2_rescale_lambda_form
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    goverNurowskiForm g₀ x =
      goverNurowskiForm (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) x -
        logDerivForm (I := I) Θ x :=
  g₀.goverNurowskiForm_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW

/-- **Lemma 2 (contravariant Gover--Nurowski vector law, Eq. 41 `eq:Lambda-conformal`)**:
$\tilde{\Lambda}^d = \Theta^2 (\Lambda^d - \Upsilon^d)$ wherever $C \cdot C \neq 0$. -/
theorem lemma_2_rescale_lambda_vec
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M))
    (hdim : Module.finrank ℝ E = 4) (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ)
    (hΘ_ne : ∀ x, Θ x ≠ 0) {x : M} (hW : g₀.weylScalar x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    goverNurowskiVec g₀ x =
      Θ x ^ 2 • (goverNurowskiVec g x - g.sharp x (logDerivForm (I := I) Θ x)) :=
  g₀.goverNurowskiVec_conformalScaleNeZero hdim Θ hΘ hΘ_ne hW

end Lemma2

/-! ### 4. Lemma 3 (`eq:conformal-rescaling-tildeXi`, Eq. 42 Repair) and Remark 3 (Eq. 44) -/

section Lemma3AndRemark3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Lemma 3 (`eq:conformal-rescaling-tildeXi`, Eq. 42 sharp repair)**: when $\tilde{g}_{ab}$
is Einstein, $\tilde{\Xi}_{ac} = \Theta^6 \xi_{ac}$ (correcting the printed $\Theta^4$). -/
theorem lemma_3_conformal_rescaling_tildeXi
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g₀.IsEinstein)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    kerrWeylGradBilin g₀ o x =
      (Θ x : ℂ) ^ 6 • conformalKerrBilin (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.kerrWeylGradBilin_conformalScaleNeZero_of_isEinstein g₀ Θ hΘ hΘ_ne o hE hW ha

/-- **Counterexample refuting literal $\Theta^4$ in Lemma 3 (Eq. 42)**: on connected 4D
Lorentzian `ehlersKundtB1Metric 1` with $\Theta = 2$,
$\tilde{\Xi}_{ac}(x_0) = 64\,\xi_{ac}(x_0) \neq 16\,\xi_{ac}(x_0)$. -/
theorem counterexample_lemma_3_literal_theta_four :
    let g₀ := Lorentzian.ehlersKundtB1Metric 1 zero_lt_one
    let o := Lorentzian.ehlersKundtB1Orientation 1
    let Θ : Lorentzian.ehlersKundtB1Domain 1 → ℝ := fun _ ↦ 2
    let hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ := contMDiff_const
    let hΘ_ne : ∀ x, Θ x ≠ 0 := fun _ ↦ two_ne_zero
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    let x₀ : Lorentzian.ehlersKundtB1Domain 1 :=
      ⟨WithLp.toLp 2 ![0, 3, 0, 0],
        by simpa using Lorentzian.witness_mem_ehlersKundtB1Domain zero_lt_one⟩
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain 1) ∧ IsLorentzianMetric 3 g₀ ∧
      g₀.IsEinstein ∧ g₀.weylScalar x₀ ≠ 0 ∧ weylScalarA g o x₀ ≠ 0 ∧
      kerrWeylGradBilin g₀ o x₀ ≠ (Θ x₀ : ℂ) ^ 4 • conformalKerrBilin g o x₀ := by
  intro g₀ o Θ hΘ hΘ_ne g x₀
  have hEin : g₀.IsEinstein := Lorentzian.isEinstein_ehlersKundtB1Metric 1 zero_lt_one
  have hW₀ : g₀.weylScalar x₀ ≠ 0 :=
    Lorentzian.weylQuadScalar_ehlersKundtB1Metric_ne_zero 1 zero_lt_one x₀
  have ha₀ : weylScalarA g₀ o x₀ ≠ 0 :=
    Lorentzian.weylScalarA_ehlersKundtB1Metric_ne_zero 1 zero_lt_one x₀
  have ha : weylScalarA g o x₀ ≠ 0 := fun h0 ↦
    ha₀ (by rw [eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x₀, h0, mul_zero])
  refine ⟨connectedSpace_ehlersKundtB1Domain_aux 1,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric 1 zero_lt_one,
    hEin, hW₀, ha, fun hbad ↦ ?_⟩
  have hgood := lemma_3_conformal_rescaling_tildeXi hEin Θ hΘ hΘ_ne o hW₀ ha
  have h48 : (48 : ℂ) • conformalKerrBilin g o x₀ = 0 := by
    have h64 : (64 : ℂ) • conformalKerrBilin g o x₀ = (16 : ℂ) • conformalKerrBilin g o x₀ := by
      rw [show (64 : ℂ) = (Θ x₀ : ℂ) ^ 6 by norm_num [Θ],
        show (16 : ℂ) = (Θ x₀ : ℂ) ^ 4 by norm_num [Θ], ← hgood, hbad]
    rw [show (48 : ℂ) = 64 - 16 by norm_num, sub_smul, h64, sub_self]
  have hXi_zero : kerrWeylGradBilin g₀ o x₀ = 0 := by
    rw [hgood, (smul_eq_zero.mp h48).resolve_left (by norm_num), smul_zero]
  have hev := congrArg
    (fun B : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x₀ →ₗ[ℝ]
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x₀ →ₗ[ℝ] ℂ ↦
      B (Lorentzian.ehlersKundtB1Frame 1 zero_lt_one 2 x₀)
        (Lorentzian.ehlersKundtB1Frame 1 zero_lt_one 2 x₀)) hXi_zero
  rw [Lorentzian.kerrWeylGradBilin_ehlersKundtB1Metric_apply,
    Lorentzian.ehlersKundtB1Metric_frame] at hev
  simp [x₀] at hev
  norm_num at hev

/-- **Remark 3 (`eq:rescale-xi`, Eq. 44)**: unconditionally on whether $\tilde{g}_{ab}$ is Einstein,
$\tilde{\xi}_{ab} = \Theta^6 \xi_{ab}$. -/
theorem remark_3_rescale_xi
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalKerrBilin g₀ o x =
      (Θ x : ℂ) ^ 6 • conformalKerrBilin (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.conformalKerrBilin_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha

end Lemma3AndRemark3

/-! ### 5. Theorem 4 (`theo:typeDunphysical`, Sharp Repair + Counterexample) -/

section Theorem4

/-- **Counterexample to literal Theorem 4 (`theo:typeDunphysical`)**: on flat Minkowski space
`ads2H2Metric 0 0`, $\mathcal{D}_{abcd} = 0$ everywhere, yet $a = 0$ so it is not locally conformal
to any genuine Petrov type D spacetime. -/
theorem counterexample_theorem_4_minkowski :
    (∀ x : EuclideanSpace ℝ (Fin 4),
      petrovTensorD (Lorentzian.ads2H2Metric 0 0) Lorentzian.euclideanOrientation4 x = 0) ∧
    ¬ IsLocallyConformalToPetrovTypeD
        (Lorentzian.ads2H2Metric 0 0) Lorentzian.euclideanOrientation4 := by
  refine ⟨Lorentzian.petrovTensorD_ads2H2Metric_eq_zero 0 0, fun hD ↦ ?_⟩
  have hAt : IsLocallyConformalToPetrovTypeDAt
      (Lorentzian.ads2H2Metric 0 0) Lorentzian.euclideanOrientation4 0 :=
    (Lorentzian.isLocallyConformalToPetrovTypeD_def _ _).mp hD 0
  have hAt' := (Lorentzian.isLocallyConformalToPetrovTypeDAt_iff _ _
    (Lorentzian.isLorentzianMetric_ads2H2Metric 0 0) 0).mp hAt
  exact Lorentzian.not_isPetrovTypeDAt_ads2H2Metric_zero_zero 0
    ((Lorentzian.isPetrovTypeDAt_iff_of_isLorentzianMetric _ _
      (Lorentzian.isLorentzianMetric_ads2H2Metric 0 0) 0).mpr hAt'.self_of_nhds)

/-- **Theorem 4 (`theo:typeDunphysical`, pointwise germ repair)**: local conformality to Petrov
type D at `x` is equivalent to $a \neq 0 \wedge \mathcal{D}_{abcd} = 0$ in a neighborhood of `x`.
-/
theorem theorem_4_type_D_unphysical_at
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (hg : IsLorentzianMetric 3 g) (x : M) :
    IsLocallyConformalToPetrovTypeDAt g o x ↔
      ∀ᶠ y in 𝓝 x, weylScalarA g o y ≠ 0 ∧ petrovTensorD g o y = 0 :=
  Lorentzian.isLocallyConformalToPetrovTypeDAt_iff g o hg x

/-- **Theorem 4 (`theo:typeDunphysical`, global repair)**: local conformality to Petrov type D on
`M` is equivalent to $a \neq 0 \wedge \mathcal{D}_{abcd} = 0$ everywhere on `M`. -/
theorem theorem_4_type_D_unphysical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (hg : IsLorentzianMetric 3 g) :
    IsLocallyConformalToPetrovTypeD g o ↔
      ∀ x : M, weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 :=
  Lorentzian.isLocallyConformalToPetrovTypeD_iff g o hg

end Theorem4

/-! ### 6. Eqs. (46)--(49) and Remark 4 (`rem:conformal-covariance`) -/

section Eqs46To49AndRemark4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Eq. (46) (`eq:conformal-rescaling-Z`)**: when $\tilde{g}_{ab}$ is Einstein,
$\tilde{Z} = \Theta^6 z$. -/
theorem eq_46_conformal_rescaling_Z
    {g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)} (hE : g₀.IsEinstein)
    (Θ : M → ℝ) (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    weylGradSqScalar g₀ o x =
      (Θ x : ℂ) ^ 6 * conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.weylGradSqScalar_conformalScaleNeZero_of_isEinstein g₀ Θ hΘ hΘ_ne o hE hW ha

/-- Unconditional conformal rescaling $\tilde{z} = \Theta^6 z$. -/
theorem conformalKerrGradSqScalar_conformalScale
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    conformalKerrGradSqScalar g₀ o x =
      (Θ x : ℂ) ^ 6 * conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x :=
  Lorentzian.conformalKerrGradSqScalar_conformalScaleNeZero g₀ Θ hΘ hΘ_ne o hW ha

/-- **Eq. (47) (`eq:conformal-rescaling-nutzero`)**: weight-`34` conformal rescaling of
$z^3 (w^*)^8$ and its real and imaginary parts. -/
theorem eq_47_conformal_rescaling_nut
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) =
      (Θ x : ℂ) ^ 34 * kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ∧
    (kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x)).re =
      Θ x ^ 34 * (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).re ∧
    (kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x)).im =
      Θ x ^ 34 * (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im := by
  intro g
  have hmul : kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) =
      (Θ x : ℂ) ^ 34 * kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) := by
    rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
      conformalKerrGradSqScalar_conformalScale g₀ Θ hΘ hΘ_ne o hW ha]
    exact Lorentzian.kerrNutScalar_mul (Θ x) (weylScalarW g o x) (conformalKerrGradSqScalar g o x)
  refine ⟨hmul, ?_, ?_⟩
  · rw [hmul, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  · rw [hmul, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]

/-- **Eq. (48) (`main.tex:694`)**: weight-`12` conformal rescaling of
$18\,\mathrm{Re}(w^3 z^*) - |z|^2$. -/
theorem eq_48_conformal_rescaling_denom
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    kerrDenomScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) =
      Θ x ^ 12 * kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) := by
  intro g
  rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
    conformalKerrGradSqScalar_conformalScale g₀ Θ hΘ hΘ_ne o hW ha]
  exact Lorentzian.kerrDenomScalar_mul (Θ x) (weylScalarW g o x) (conformalKerrGradSqScalar g o x)

/-- **Eq. (49) (`eq:conformal-rescaling-epsilong0`)**: weight-`(-2)` conformal rescaling of
$\mathrm{Re}(z^3 (w^*)^8) / (18\,\mathrm{Re}(w^3 z^*) - |z|^2)^3$. -/
theorem eq_49_conformal_rescaling_ratio
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    (kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x)).re /
        kerrDenomScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) ^ 3 =
      (Θ x ^ 2)⁻¹ *
        ((kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).re /
          kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ^ 3) := by
  intro g
  rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
    conformalKerrGradSqScalar_conformalScale g₀ Θ hΘ hΘ_ne o hW ha]
  exact Lorentzian.kerrNutScalar_re_div_kerrDenomScalar_cube_mul (hΘ_ne x)
    (weylScalarW g o x) (conformalKerrGradSqScalar g o x)

/-- Conformal invariance of `kerrSignCondition` (45d). -/
theorem eq_49_kerrSignCondition_conformal_iff
    (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
    (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) {x : M}
    (hW : g₀.weylScalar x ≠ 0)
    (ha : weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0) :
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    kerrSignCondition (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) ↔
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) :=
  Lorentzian.kerrSignCondition_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o hW ha

/-- **Remark 4 (`rem:conformal-covariance`)**: conformal covariance weights of all concomitants in
(45a)--(45d) (`a` weight `4`, `\mathcal{D}_{abcd}` weight `0`, `w` weight `2`, `\lambda_a` weight
`2`, `\xi_{ac}` weight `6`, `z` weight `6`, `kerrNutScalar` weight `34`, `kerrDenomScalar` weight
`12`, and the Kerr sign ratio weight `-2` on `g.weylScalar x ≠ 0 ∧ weylScalarA g o x ≠ 0`). -/
theorem remark_4_conformal_covariance
    (o : TauCeti.Manifold.Orientation I M (Fin 4)) :
    let P : ContMDiffNondegenerateMetric (I := I) (M := M) → M → Prop :=
      fun g x ↦ g.weylScalar x ≠ 0 ∧ weylScalarA g o x ≠ 0
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylScalarA g o x) 4 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ petrovTensorD g o x) 0 ∧
    IsConformallyCovariantWeight
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ weylScalarW g o x) 2 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        conformalWeylOneForm g o x) 2 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦ conformalKerrBilin g o x) 6 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        conformalKerrGradSqScalar g o x) 6 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)) 34 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)) 12 ∧
    IsConformallyCovariantWeightOn P
      (fun (g : ContMDiffNondegenerateMetric (I := I) (M := M)) x ↦
        (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).re /
          kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ^ 3) (-2) := by
  intro P
  have ha_of : ∀ (g₀ : ContMDiffNondegenerateMetric (I := I) (M := M)) (Θ : M → ℝ)
      (hΘ : ContMDiff I 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) (x : M),
      weylScalarA g₀ o x ≠ 0 →
      weylScalarA (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x ≠ 0 := fun g₀ Θ hΘ hΘ_ne x ha₀ h0 ↦
    ha₀ (by rw [eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x, h0, mul_zero])
  have hrem2 := remark_2_conformal_covariance (I := I) (M := M) o
  refine ⟨hrem2.2.2.2.2.2.2.2.1, hrem2.2.2.2.2.2.2.2.2.2.2, hrem2.2.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change conformalWeylOneForm g₀ o x =
      (Θ x ^ (2 : ℤ)) • conformalWeylOneForm (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [lemma_2_rescale_conformalWeylOneForm g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)]
    ext v
    simp only [smul_apply, show (2 : ℤ) = (2 : ℕ) by rfl,
      real_zpow_nat_smul_complex, smul_eq_mul]
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change conformalKerrBilin g₀ o x =
      (Θ x ^ (6 : ℤ)) • conformalKerrBilin (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (6 : ℤ) = (6 : ℕ) by rfl, real_zpow_nat_smul_linear2]
    exact remark_3_rescale_xi g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change conformalKerrGradSqScalar g₀ o x =
      (Θ x ^ (6 : ℤ)) • conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x
    rw [show (6 : ℤ) = (6 : ℕ) by rfl, real_zpow_nat_smul_complex]
    exact conformalKerrGradSqScalar_conformalScale g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) =
      (Θ x ^ (34 : ℤ)) •
        kerrNutScalar (weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
          (conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
    rw [show (34 : ℤ) = (34 : ℕ) by rfl, real_zpow_nat_smul_complex]
    exact (eq_47_conformal_rescaling_nut g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)).1
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change kerrDenomScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) =
      (Θ x ^ (12 : ℤ)) •
        kerrDenomScalar (weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
          (conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
    rw [show (12 : ℤ) = (12 : ℕ) by rfl, zpow_natCast, smul_eq_mul]
    exact eq_48_conformal_rescaling_denom g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)
  · rw [isConformallyCovariantWeightOn_iff]; intro g₀ Θ hΘ hΘ_ne x ⟨hW, ha₀⟩
    change (kerrNutScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x)).re /
        kerrDenomScalar (weylScalarW g₀ o x) (conformalKerrGradSqScalar g₀ o x) ^ 3 =
      (Θ x ^ (-2 : ℤ)) •
        ((kerrNutScalar (weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
            (conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)).re /
          kerrDenomScalar (weylScalarW (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x)
            (conformalKerrGradSqScalar (physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) o x) ^ 3)
    rw [zpow_neg, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, smul_eq_mul]
    exact eq_49_conformal_rescaling_ratio g₀ Θ hΘ hΘ_ne o hW (ha_of g₀ Θ hΘ hΘ_ne x ha₀)

end Eqs46To49AndRemark4

/-! ### 7. Necessity for Conformal Kerr and Conformal Kerr--NUT -/

section NecessityKerrAndKerrNUT

private lemma conformal_kerrNUT_pointwise
    {M₀ a₀ n₀ : ℝ} (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0)
    (Θ : Lorentzian.kerrNUTDomain a₀ n₀ → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0)
    {x : Lorentzian.kerrNUTDomain a₀ n₀}
    (hW₀ : (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀).weylScalar x ≠ 0) :
    let g₀ := Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀
    let o := Lorentzian.kerrNUTOrientation a₀ n₀
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) := by
  intro g₀ o g
  have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp [finrank_euclideanSpace]
  have hW : g.weylScalar x ≠ 0 := fun h0 ↦
    hW₀ (by
      rw [g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne (by omega) x]
      change (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylScalar x = 0 at h0
      rw [h0, mul_zero])
  have hEin : g₀.IsEinstein := Lorentzian.isEinstein_ingoingKerrNUTMetric M₀ a₀ n₀
  have hE : g.goverNurowskiTensor x = 0 := by
    rw [← g₀.goverNurowskiTensor_conformalScaleNeZero hdim4 Θ hΘ hΘ_ne hW₀]
    exact hEin.goverNurowskiTensor_eq_zero (by omega) x
  have ha₀ : weylScalarA g₀ o x ≠ 0 :=
    (Lorentzian.weylScalarA_ingoingKerrNUTMetric_ne_zero_iff M₀ a₀ n₀ x).mpr hMn
  have ha : weylScalarA g o x ≠ 0 := fun h0 ↦
    ha₀ (by rw [eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x, h0, mul_zero])
  have hD : petrovTensorD g o x = 0 := by
    rw [← eq_36h_petrovTensorD_conformalScale g₀ Θ hΘ hΘ_ne o x]
    exact Lorentzian.petrovTensorD_ingoingKerrNUTMetric_eq_zero M₀ a₀ n₀ x
  have hr1 : IsComplexSymmetricRankOne (conformalKerrBilin g o x) :=
    (Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_conformalScaleNeZero_of_isEinstein_iff
      g₀ Θ hΘ hΘ_ne o hEin hW₀ ha).mp
      (Lorentzian.isComplexSymmetricRankOne_kerrWeylGradBilin_ingoingKerrNUTMetric M₀ a₀ n₀ x)
  have hnAnn : ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) := by
    rw [← Lorentzian.isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_iff
      g₀ Θ hΘ hΘ_ne o hW₀ ha]
    exact Lorentzian.not_isAnnihilatingPrincipalVMinus_ingoingKerrNUTMetric hMn x
  exact ⟨hW, hE, ⟨ha, hD⟩, hr1, hnAnn⟩

/-- **Necessity for Conformal Kerr**: for any $M_0 \neq 0$, $a_0 \in \mathbb{R}$, and smooth
nowhere-vanishing $\Theta$ on `kerrNUTDomain a₀ 0`, $g = \Theta^2 \tilde{g}_{\mathrm{Kerr}}$
satisfies `IsLocallyConformalToEinstein`, `IsPetrovTypeD`, $C \cdot C \neq 0$, $E_{ab} = 0$,
(45a)--(45d), and $\neg\,\mathrm{IsAnnihilatingPrincipalVMinus}$ on the $C \cdot C \neq 0$ locus
(and on a nonempty open subset). -/
theorem conformal_kerr_satisfies_theorem_5_conditions
    {M₀ : ℝ} (hM : M₀ ≠ 0) (a₀ : ℝ)
    (Θ : Lorentzian.kerrNUTDomain a₀ 0 → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    let g₀ := Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0
    let o := Lorentzian.kerrNUTOrientation a₀ 0
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    IsLocallyConformalToEinstein g ∧ IsPetrovTypeD g o ∧
    (∀ x, g₀.weylScalar x ≠ 0 →
      g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ∧
      ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x)) ∧
    (∃ U : Opens (Lorentzian.kerrNUTDomain a₀ 0),
      (U : Set (Lorentzian.kerrNUTDomain a₀ 0)).Nonempty ∧
      ∀ x ∈ U, g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
        (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
        IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
        (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
        kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ∧
        ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x)) := by
  intro g₀ o g
  have hEin : g₀.IsEinstein := Lorentzian.isEinstein_ingoingKerrNUTMetric M₀ a₀ 0
  have hptD : IsPetrovTypeD g o := (Lorentzian.isPetrovTypeD_def g o).mpr fun x ↦
    (Lorentzian.isPetrovTypeDAt_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o x).mpr
      ((Lorentzian.isPetrovTypeD_def g₀ o).mp
        (Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric (Or.inl hM)) x)
  have hpt : ∀ x, g₀.weylScalar x ≠ 0 →
      g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ∧
      ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) := by
    intro x hW₀
    obtain ⟨hW, hE, hD, hr1, hnAnn⟩ := conformal_kerrNUT_pointwise (Or.inl hM) Θ hΘ hΘ_ne hW₀
    have ha : weylScalarA g o x ≠ 0 := hD.1
    have hnut : (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 := by
      have hnut0 := Lorentzian.kerrNutScalar_ingoingKerrMetric_im_eq_zero M₀ a₀ x
      have hsc : kerrNutScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x) =
          (Θ x : ℂ) ^ 34 * kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) := by
        rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
          eq_46_conformal_rescaling_Z hEin Θ hΘ hΘ_ne o hW₀ ha]
        exact Lorentzian.kerrNutScalar_mul (Θ x)
          (weylScalarW g o x) (conformalKerrGradSqScalar g o x)
      have him : (kerrNutScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x)).im =
          Θ x ^ 34 * (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im := by
        rw [hsc, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero]
      rw [hnut0, eq_comm, mul_eq_zero] at him
      exact him.resolve_left (pow_ne_zero 34 (hΘ_ne x))
    have hsign : kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) :=
      (Lorentzian.kerrSignCondition_conformalScaleNeZero_of_isEinstein_iff
        g₀ Θ hΘ hΘ_ne o hEin hW₀ ha).mp
        (Lorentzian.kerrSignCondition_ingoingKerrMetric hM a₀ x)
    exact ⟨hW, hE, hD, hr1, hnut, hsign, hnAnn⟩
  obtain ⟨x₀, hx₀W⟩ := exists_kerrNUT_weylScalar_ne_zero (M₀ := M₀) (a₀ := a₀) (n₀ := 0)
    (Or.inl hM)
  exact ⟨isLocallyConformalToEinstein_conformalScale hEin Θ hΘ hΘ_ne, hptD, hpt,
    ⟨{x | g₀.weylScalar x ≠ 0}, isOpen_ne_fun g₀.continuous_weylScalar continuous_const⟩,
    ⟨x₀, hx₀W⟩, fun x hx ↦ hpt x hx⟩

/-- **Necessity for Conformal Kerr--NUT (Remark 5, first sentence)**: for
$M_0 \neq 0 \vee n_0 \neq 0$ and any smooth nowhere-vanishing $\Theta$,
$g = \Theta^2 \tilde{g}_{\mathrm{Kerr-NUT}}$ satisfies `IsLocallyConformalToEinstein`,
`IsPetrovTypeD`, $C \cdot C \neq 0$, $E_{ab} = 0$, (45a)--(45b), and
$\neg\,\mathrm{IsAnnihilatingPrincipalVMinus}$ on the $C \cdot C \neq 0$ locus (and on a
nonempty open subset). -/
theorem conformal_kerrNUT_satisfies_remark_5_conditions
    {M₀ a₀ n₀ : ℝ} (hMn : M₀ ≠ 0 ∨ n₀ ≠ 0)
    (Θ : Lorentzian.kerrNUTDomain a₀ n₀ → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    let g₀ := Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀
    let o := Lorentzian.kerrNUTOrientation a₀ n₀
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    IsLocallyConformalToEinstein g ∧ IsPetrovTypeD g o ∧
    (∀ x, g₀.weylScalar x ≠ 0 →
      g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x)) ∧
    (∃ U : Opens (Lorentzian.kerrNUTDomain a₀ n₀),
      (U : Set (Lorentzian.kerrNUTDomain a₀ n₀)).Nonempty ∧
      ∀ x ∈ U, g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
        (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
        IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
        ¬ Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x)) := by
  intro g₀ o g
  have hEin : g₀.IsEinstein := Lorentzian.isEinstein_ingoingKerrNUTMetric M₀ a₀ n₀
  have hptD : IsPetrovTypeD g o := (Lorentzian.isPetrovTypeD_def g o).mpr fun x ↦
    (Lorentzian.isPetrovTypeDAt_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o x).mpr
      ((Lorentzian.isPetrovTypeD_def g₀ o).mp
        (Lorentzian.isPetrovTypeD_ingoingKerrNUTMetric hMn) x)
  obtain ⟨x₀, hx₀W⟩ := exists_kerrNUT_weylScalar_ne_zero (M₀ := M₀) (a₀ := a₀) (n₀ := n₀) hMn
  exact ⟨isLocallyConformalToEinstein_conformalScale hEin Θ hΘ hΘ_ne, hptD,
    fun _ hW₀ ↦ conformal_kerrNUT_pointwise hMn Θ hΘ hΘ_ne hW₀,
    ⟨{x | g₀.weylScalar x ≠ 0}, isOpen_ne_fun g₀.continuous_weylScalar continuous_const⟩,
    ⟨x₀, hx₀W⟩, fun _ hx ↦ conformal_kerrNUT_pointwise hMn Θ hΘ hΘ_ne hx⟩

end NecessityKerrAndKerrNUT

/-! ### 8. Refutations of Theorem 5 (`theo:kerr-conformal`) and Remark 5 (1st Sentence) -/

section ConformalKerrRefutations

private lemma ehlersKundtB1_rescaled_satisfies_all_conditions
    {m : ℝ} (hm : 0 < m) (Θ : Lorentzian.ehlersKundtB1Domain m → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    let g₀ := Lorentzian.ehlersKundtB1Metric m hm
    let o := Lorentzian.ehlersKundtB1Orientation m
    let g := physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne
    IsLocallyConformalToEinstein g ∧ IsPetrovTypeD g o ∧
    ∀ x, g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      (weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
      kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) < 0 ∧
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) ∧
      Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) := by
  intro g₀ o g
  have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp [finrank_euclideanSpace]
  have hEin : g₀.IsEinstein := Lorentzian.isEinstein_ehlersKundtB1Metric m hm
  have hptD : IsPetrovTypeD g o := (Lorentzian.isPetrovTypeD_def g o).mpr fun x ↦
    (Lorentzian.isPetrovTypeDAt_conformalScaleNeZero_iff g₀ Θ hΘ hΘ_ne o x).mpr
      ((Lorentzian.isPetrovTypeD_def g₀ o).mp
        (Lorentzian.isPetrovTypeD_ehlersKundtB1Metric m hm) x)
  refine ⟨isLocallyConformalToEinstein_conformalScale hEin Θ hΘ hΘ_ne, hptD, fun x ↦ ?_⟩
  have hW₀ : g₀.weylScalar x ≠ 0 :=
    Lorentzian.weylQuadScalar_ehlersKundtB1Metric_ne_zero m hm x
  have hW : g.weylScalar x ≠ 0 := fun h0 ↦
    hW₀ (by
      rw [g₀.weylScalar_conformalScaleNeZero Θ hΘ hΘ_ne (by omega) x]
      change (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylScalar x = 0 at h0
      rw [h0, mul_zero])
  have hE : g.goverNurowskiTensor x = 0 := by
    rw [← g₀.goverNurowskiTensor_conformalScaleNeZero hdim4 Θ hΘ hΘ_ne hW₀]
    exact Lorentzian.goverNurowskiTensor_ehlersKundtB1Metric_eq_zero m hm x
  have ha₀ : weylScalarA g₀ o x ≠ 0 :=
    Lorentzian.weylScalarA_ehlersKundtB1Metric_ne_zero m hm x
  have ha : weylScalarA g o x ≠ 0 := fun h0 ↦
    ha₀ (by rw [eq_36b_weylScalarA_conformalScale g₀ Θ hΘ hΘ_ne o x, h0, mul_zero])
  have hD : petrovTensorD g o x = 0 := by
    rw [← eq_36h_petrovTensorD_conformalScale g₀ Θ hΘ hΘ_ne o x]
    exact Lorentzian.petrovTensorD_ehlersKundtB1Metric_eq_zero m hm x
  have hr1 : IsComplexSymmetricRankOne (conformalKerrBilin g o x) :=
    (Lorentzian.isComplexSymmetricRankOne_conformalKerrBilin_conformalScaleNeZero_iff
      g₀ Θ hΘ hΘ_ne o hW₀ ha).mp
      (Lorentzian.isComplexSymmetricRankOne_conformalKerrBilin_ehlersKundtB1Metric m hm x)
  have hnut : (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 := by
    have hnut0 := Lorentzian.kerrNutScalar_ehlersKundtB1Metric_im_eq_zero m hm x
    have hsc : kerrNutScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x) =
        (Θ x : ℂ) ^ 34 * kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) := by
      rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
        eq_46_conformal_rescaling_Z hEin Θ hΘ hΘ_ne o hW₀ ha]
      exact Lorentzian.kerrNutScalar_mul (Θ x)
        (weylScalarW g o x) (conformalKerrGradSqScalar g o x)
    have him : (kerrNutScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x)).im =
        Θ x ^ 34 * (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im := by
      rw [hsc, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
    rw [hnut0, eq_comm, mul_eq_zero] at him
    exact him.resolve_left (pow_ne_zero 34 (hΘ_ne x))
  have hden_neg : kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) < 0 := by
    have hden0 : kerrDenomScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x) < 0 :=
      Lorentzian.kerrDenomScalar_ehlersKundtB1Metric_neg m hm x
    have hsc : kerrDenomScalar (weylScalarW g₀ o x) (weylGradSqScalar g₀ o x) =
        Θ x ^ 12 * kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) := by
      rw [eq_36d_weylScalarW_conformalScale g₀ Θ hΘ hΘ_ne o x,
        eq_46_conformal_rescaling_Z hEin Θ hΘ hΘ_ne o hW₀ ha]
      exact Lorentzian.kerrDenomScalar_mul (Θ x)
        (weylScalarW g o x) (conformalKerrGradSqScalar g o x)
    rw [hsc] at hden0
    have hΘ12 : 0 < Θ x ^ 12 := by
      rw [show Θ x ^ 12 = (Θ x ^ 6) ^ 2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero 6 (hΘ_ne x))
    nlinarith
  have hsign : kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x) :=
    (Lorentzian.kerrSignCondition_conformalScaleNeZero_of_isEinstein_iff
      g₀ Θ hΘ hΘ_ne o hEin hW₀ ha).mp
      (Lorentzian.kerrSignCondition_ehlersKundtB1Metric m hm x)
  have hAnn : Lorentzian.IsAnnihilatingPrincipalVMinus g o x (conformalWeylOneForm g o x) :=
    (Lorentzian.isAnnihilatingPrincipalVMinus_conformalWeylOneForm_conformalScaleNeZero_iff
      g₀ Θ hΘ hΘ_ne o hW₀ ha).mp
      (Lorentzian.isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric m hm x)
  exact ⟨hW, hE, ⟨ha, hD⟩, hr1, hnut, hden_neg, hsign, hAnn⟩

/-- **Refutation of Theorem 5 (`theo:kerr-conformal`, sufficiency direction)**: for every
$m > 0$, the smooth nonempty connected oriented 4-dimensional Lorentzian spacetime
`ehlersKundtB1Metric m hm` satisfies every hypothesis of Theorem 5 (Theorem 1 and Eqs. 45a--45d)
everywhere on `ehlersKundtB1Domain m`, yet is not locally conformal at any point to
`ingoingKerrNUTMetric M₀ a₀ 0` for any $M_0, a_0 \in \mathbb{R}$. -/
theorem refute_theorem_5_kerr_conformal {m : ℝ} (hm : 0 < m) :
    let g := Lorentzian.ehlersKundtB1Metric m hm
    let o := Lorentzian.ehlersKundtB1Orientation m
    (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) ∧
    IsLorentzianMetric 3 g ∧
    IsLocallyConformalToEinstein g ∧
    IsPetrovTypeD g o ∧
    (∀ x,
      g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
      kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) < 0 ∧
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x)) ∧
    (∀ (x : Lorentzian.ehlersKundtB1Domain m) (M₀ a₀ : ℝ),
      ¬ IsLocallyConformalToMetricAt g (Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0) x) := by
  intro g o
  have h0 : g = physicalToUnphysicalMetric g (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) :=
    g.conformalScaleNeZero_one.symm
  obtain ⟨hlocE, hptD, hall⟩ :=
    ehlersKundtB1_rescaled_satisfies_all_conditions hm (fun _ ↦ 1) contMDiff_const
      (fun _ ↦ one_ne_zero)
  rw [← h0] at hlocE hptD hall
  refine ⟨Lorentzian.nonempty_ehlersKundtB1Domain hm, connectedSpace_ehlersKundtB1Domain_aux m,
    Lorentzian.isLorentzianMetric_ehlersKundtB1Metric m hm, hlocE, hptD, fun x ↦ ?_,
    fun x M₀ a₀ ↦ ?_⟩
  · obtain ⟨hW, hE, ⟨ha, hD⟩, hr1, hnut, hden, hsign, _⟩ := hall x
    exact ⟨hW, hE, ha, hD, hr1, hnut, hden, hsign⟩
  · rw [h0]
    exact not_isLocallyConformalToMetricAt_ehlersKundtB1_rescaled hm (fun _ ↦ 1) contMDiff_const
      (fun _ ↦ one_ne_zero) M₀ a₀ 0 x

/-- **Refutation of Theorem 5 (conformal class version, sufficiency direction)**: for every
$m > 0$ and every smooth nowhere-vanishing $\Theta$,
`physicalToUnphysicalMetric (ehlersKundtB1Metric m hm) Θ` satisfies all hypotheses of Theorem 5
everywhere yet is not locally conformal at any point to `ingoingKerrNUTMetric M₀ a₀ 0` for any
$M_0, a_0 \in \mathbb{R}$. -/
theorem refute_theorem_5_kerr_conformal_rescaled {m : ℝ} (hm : 0 < m)
    (Θ : Lorentzian.ehlersKundtB1Domain m → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    let g := physicalToUnphysicalMetric (Lorentzian.ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne
    let o := Lorentzian.ehlersKundtB1Orientation m
    (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
    ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) ∧
    IsLorentzianMetric 3 g ∧ IsLocallyConformalToEinstein g ∧ IsPetrovTypeD g o ∧
    (∀ x, g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x) ∧
      (kerrNutScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x)).im = 0 ∧
      kerrDenomScalar (weylScalarW g o x) (conformalKerrGradSqScalar g o x) < 0 ∧
      kerrSignCondition (weylScalarW g o x) (conformalKerrGradSqScalar g o x)) ∧
    (∀ (x : Lorentzian.ehlersKundtB1Domain m) (M₀ a₀ : ℝ),
      ¬ IsLocallyConformalToMetricAt g (Lorentzian.ingoingKerrNUTMetric M₀ a₀ 0) x) := by
  obtain ⟨hlocE, hptD, hall⟩ := ehlersKundtB1_rescaled_satisfies_all_conditions hm Θ hΘ hΘ_ne
  have hlor : IsLorentzianMetric 3
      (physicalToUnphysicalMetric (Lorentzian.ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne) :=
    isLorentzianMetric_conformalScaleNeZero
      (Lorentzian.isLorentzianMetric_ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne
  refine ⟨Lorentzian.nonempty_ehlersKundtB1Domain hm, connectedSpace_ehlersKundtB1Domain_aux m,
    hlor, hlocE, hptD, fun x ↦ ?_, fun x M₀ a₀ ↦ ?_⟩
  · obtain ⟨hW, hE, ⟨ha, hD⟩, hr1, hnut, hden, hsign, _⟩ := hall x
    exact ⟨hW, hE, ha, hD, hr1, hnut, hden, hsign⟩
  · exact not_isLocallyConformalToMetricAt_ehlersKundtB1_rescaled hm Θ hΘ hΘ_ne M₀ a₀ 0 x

/-- **Refutation of Remark 5, first sentence (Kerr--NUT characterization, sufficiency)**: for
every $m > 0$ and every smooth nowhere-vanishing $\Theta$,
`physicalToUnphysicalMetric (ehlersKundtB1Metric m hm) Θ` satisfies $C \cdot C \neq 0$,
$E_{ab} = 0$, (45a), and (45b) everywhere on `ehlersKundtB1Domain m`, yet is not locally conformal
at any point to `ingoingKerrNUTMetric M₀ a₀ n₀` for any $M_0, a_0, n_0 \in \mathbb{R}$. -/
theorem refute_remark_5_conformal_kerr_nut {m : ℝ} (hm : 0 < m)
    (Θ : Lorentzian.ehlersKundtB1Domain m → ℝ)
    (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ) (hΘ_ne : ∀ x, Θ x ≠ 0) :
    let g := physicalToUnphysicalMetric (Lorentzian.ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne
    let o := Lorentzian.ehlersKundtB1Orientation m
    (Lorentzian.ehlersKundtB1Domain m : Set (EuclideanSpace ℝ (Fin 4))).Nonempty ∧
      ConnectedSpace (Lorentzian.ehlersKundtB1Domain m) ∧
      IsLorentzianMetric 3 g ∧
      IsLocallyConformalToEinstein g ∧
      IsPetrovTypeD g o ∧
    (∀ x,
      g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 ∧
      IsComplexSymmetricRankOne (conformalKerrBilin g o x)) ∧
    (∀ (x : Lorentzian.ehlersKundtB1Domain m) (M₀ a₀ n₀ : ℝ),
      ¬ IsLocallyConformalToMetricAt g (Lorentzian.ingoingKerrNUTMetric M₀ a₀ n₀) x) := by
  obtain ⟨hlocE, hptD, hall⟩ := ehlersKundtB1_rescaled_satisfies_all_conditions hm Θ hΘ hΘ_ne
  have hlor : IsLorentzianMetric 3
      (physicalToUnphysicalMetric (Lorentzian.ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne) :=
    isLorentzianMetric_conformalScaleNeZero
      (Lorentzian.isLorentzianMetric_ehlersKundtB1Metric m hm) Θ hΘ hΘ_ne
  refine ⟨Lorentzian.nonempty_ehlersKundtB1Domain hm, connectedSpace_ehlersKundtB1Domain_aux m,
    hlor, hlocE, hptD, fun x ↦ ?_, fun x M₀ a₀ n₀ ↦ ?_⟩
  · obtain ⟨hW, hE, ⟨ha, hD⟩, hr1, _⟩ := hall x
    exact ⟨hW, hE, ha, hD, hr1⟩
  · exact not_isLocallyConformalToMetricAt_ehlersKundtB1_rescaled hm Θ hΘ hΘ_ne M₀ a₀ n₀ x

end ConformalKerrRefutations

/-! ### 9. Remark 5 Second Sentence (Einstein vs. Ricci-Flat Vacuum) and Standing Non-Vacuity -/

section Remark5VacuumAndNonvacuity

/-- **Remark 5 second sentence (sharp characterization: Einstein vs. Ricci-flat vacuum)**: on any
oriented 4D smooth Hausdorff Lorentzian manifold `(M, g, o)`,
$C \cdot C \neq 0 \wedge E_{ab} = 0 \wedge a \neq 0 \wedge \mathcal{D}_{abcd} = 0$ characterizes
local conformality to an **Einstein** Petrov type D spacetime (not necessarily Ricci-flat). -/
theorem remark_5_conformal_einstein_type_D
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (o : TauCeti.Manifold.Orientation I M (Fin 4))
    (hg : IsLorentzianMetric 3 g) :
    (∀ x : M, g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
        weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ↔
      ((∀ x : M, g.weylScalar x ≠ 0) ∧
        IsLocallyConformalToEinstein g ∧ IsLocallyConformalToPetrovTypeD g o) := by
  have hdim4 : Module.finrank ℝ E = 4 := by have h := o.card_eq; simp at h; omega
  refine ⟨fun h ↦ ?_, fun ⟨hW, hE, hD⟩ x ↦ ?_⟩
  · have hW : ∀ x : M, g.weylScalar x ≠ 0 := fun x ↦ (h x).1
    exact ⟨hW, (theorem_1_ideal_einstein g hdim4 hW).mpr fun x ↦ (h x).2.1,
      (theorem_4_type_D_unphysical g o hg).mpr fun x ↦ (h x).2.2⟩
  · exact ⟨hW x, (theorem_1_ideal_einstein g hdim4 hW).mp hE x,
      (theorem_4_type_D_unphysical g o hg).mp hD x⟩

/-- **Counterexample separating Einstein Petrov type D from Ricci-flat vacuum in Remark 5**:
`ads2H2Metric 1 1` satisfies $C \cdot C = 16/3 \neq 0$, $E_{ab} = 0$, $a = 8/3 \neq 0$, and
$\mathcal{D}_{abcd} = 0$ everywhere on $\mathbb{R}^4$, yet has $R_{ab} = -g_{ab} \neq 0$ and is
not locally conformal at any point to any Ricci-flat metric. -/
theorem counterexample_remark_5_vacuum_ads2h2 :
    let g := Lorentzian.ads2H2Metric 1 1
    let o := Lorentzian.euclideanOrientation4
    (∀ x : EuclideanSpace ℝ (Fin 4), g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0) ∧
    IsLocallyConformalToEinstein g ∧
    IsLocallyConformalToPetrovTypeD g o ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), g.leviCivitaConnection.ricciTensor x ≠ 0) ∧
    (∀ x : EuclideanSpace ℝ (Fin 4), ¬ ∃ (U : Opens (EuclideanSpace ℝ (Fin 4))) (_ : x ∈ U)
      (g₀ : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := U))
      (Θ : U → ℝ) (hΘ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ) ∞ Θ)
      (hΘ_ne : ∀ y : U, Θ y ≠ 0),
      (∀ y : U, g₀.leviCivitaConnection.ricciTensor y = 0) ∧
        g.restrictOpenTangentSpace U = physicalToUnphysicalMetric g₀ Θ hΘ hΘ_ne) := by
  intro g o
  have hdim4 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := by simp [finrank_euclideanSpace]
  have hall : ∀ x : EuclideanSpace ℝ (Fin 4), g.weylScalar x ≠ 0 ∧ g.goverNurowskiTensor x = 0 ∧
      weylScalarA g o x ≠ 0 ∧ petrovTensorD g o x = 0 := by
    intro x
    refine ⟨Lorentzian.weylScalar_ads2H2Metric_one_one_ne_zero x,
      Lorentzian.goverNurowskiTensor_ads2H2Metric_one_one x, ?_,
      Lorentzian.petrovTensorD_ads2H2Metric_eq_zero 1 1 x⟩
    change Lorentzian.weylScalarA (Lorentzian.ads2H2Metric 1 1)
      Lorentzian.euclideanOrientation4 x ≠ 0
    rw [Lorentzian.weylScalarA_ads2H2Metric]; norm_num
  have hlocD : IsLocallyConformalToPetrovTypeD g o :=
    (theorem_4_type_D_unphysical g o (Lorentzian.isLorentzianMetric_ads2H2Metric 1 1)).mpr
      fun x ↦ (hall x).2.2
  refine ⟨hall, Lorentzian.isLocallyConformalToEinstein_ads2H2Metric_one_one, hlocD,
    fun x hRic0 ↦ ?_, ?_⟩
  · have h1 := congrArg
      (fun B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x) ↦
        B (Lorentzian.ads2H2Frame 1 1 1 x) (Lorentzian.ads2H2Frame 1 1 1 x)) hRic0
    rw [Lorentzian.ricciTensor_ads2H2Frame] at h1
    simp [Lorentzian.ads2H2RicciDiag_def] at h1
  · rintro x ⟨U, hxU, g₀, Θ, hΘ, hΘ_ne, hRic₀, hgU⟩
    let gU := g.restrictOpenTangentSpace U
    have hgU_einWith : gU.IsEinsteinWith gU.leviCivitaConnection (-1) := by
      rw [gU.isEinsteinWith_iff]; intro y; ext u v
      simp only [gU, ricciTensor_restrictOpenTangentSpace, LinearMap.smul_apply,
        ContinuousLinearMap.toBilinForm_apply, restrictOpenTangentSpace_apply, smul_eq_mul]
      have h1 := (g.isEinsteinWith_iff _ (-1)).mp
        Lorentzian.isEinsteinWith_ads2H2Metric_one_one y.1
      simpa only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul] using
        congrArg
          (fun B : LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) y.1) ↦
            B (tangentSpaceOpenEquiv y u) (tangentSpaceOpenEquiv y v)) h1
    have hgU_ein : gU.IsEinstein := hgU_einWith.isEinstein
    have hg₀_einWith : g₀.IsEinsteinWith g₀.leviCivitaConnection 0 :=
      (g₀.isEinsteinWith_iff _ 0).mpr fun y ↦ by rw [hRic₀ y, zero_smul]
    let Υ := logDerivForm (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) Θ
    have hΥ : ∀ y : U, Υ y = 0 := by
      intro y
      have hgUW : (g₀.conformalScaleNeZero Θ hΘ hΘ_ne).weylScalar y ≠ 0 := by
        rw [← show gU = g₀.conformalScaleNeZero Θ hΘ hΘ_ne from hgU,
          weylScalar_restrictOpenTangentSpace]
        exact Lorentzian.weylScalar_ads2H2Metric_one_one_ne_zero y.1
      have hlam := g₀.goverNurowskiForm_eq_logDerivForm_of_isEinstein
        hg₀_einWith.isEinstein hdim4 Θ hΘ hΘ_ne hgUW
      rw [← show gU = g₀.conformalScaleNeZero Θ hΘ hΘ_ne from hgU,
        hgU_ein.goverNurowskiForm_eq_zero y] at hlam
      exact hlam.symm
    let x' : U := ⟨x, hxU⟩
    let u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x' :=
      (tangentSpaceOpenEquiv (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) x').symm
        (Lorentzian.ads2H2Frame 1 1 1 x)
    have hsch := eq_14_schouten_conformalScale g₀ Θ hΘ hΘ_ne (by omega) x' u u
    dsimp only at hsch
    rw [← hgU] at hsch
    have hlhs : gU.schoutenTensor gU.leviCivitaConnection x' u u = -1 / 6 := by
      rw [gU.schoutenTensor_eq_of_isEinsteinWith hgU_einWith (by omega) x']
      simp only [LinearMap.smul_apply, ContinuousLinearMap.toBilinForm_apply, smul_eq_mul,
        finrank_euclideanSpace_fin, gU, restrictOpenTangentSpace_apply, u,
        ContinuousLinearEquiv.apply_symm_apply]
      change -1 / (2 * ((4 : ℕ) - 1 : ℝ)) *
        Lorentzian.ads2H2Metric 1 1 x (Lorentzian.ads2H2Frame 1 1 1 x)
          (Lorentzian.ads2H2Frame 1 1 1 x) = -1 / 6
      rw [Lorentzian.ads2H2Metric_frame]
      simp [Lorentzian.lorentzSign4_one]; norm_num
    have hrhs1 : g₀.schoutenTensor g₀.leviCivitaConnection x' u u = 0 := by
      rw [g₀.schoutenTensor_eq_of_isEinsteinWith hg₀_einWith (by omega) x']; simp
    have hcov0 : gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x' u u = 0 := by
      have hΥ0 : Υ = 0 := funext hΥ
      rw [hΥ0, CovariantDerivative.zero]; rfl
    change gU.schoutenTensor gU.leviCivitaConnection x' u u =
      g₀.schoutenTensor g₀.leviCivitaConnection x' u u - Υ x' u * Υ x' u +
        (1 / 2 : ℝ) * gU x' (gU.sharp x' (Υ x')) (gU.sharp x' (Υ x')) * gU x' u u -
        gU.leviCivitaConnection.hom (CovariantDerivative.trivial ℝ) Υ x' u u at hsch
    rw [hlhs, hrhs1, hΥ x', hcov0] at hsch
    simp only [_root_.zero_apply, ContinuousLinearMap.toLinearMap_zero, map_zero, mul_zero,
      sub_zero] at hsch
    norm_num at hsch

/-- **Non-vacuity and separation witness for Theorem 5 standing hypotheses**: both
`ehlersKundtB1Metric 1 zero_lt_one` and `ingoingKerrNUTMetric 1 0 0` are smooth 4D Lorentzian
spacetimes satisfying all hypotheses of Theorem 5 ($C \cdot C \neq 0$, $E_{ab} = 0$,
`IsLocallyConformalToEinstein`, `IsPetrovTypeD`, (45a)--(45d) with `kerrDenomScalar < 0`), while
`IsAnnihilatingPrincipalVMinus` holds on `ehlersKundtB1Metric` and fails on
`ingoingKerrNUTMetric`. -/
theorem nonvacuity_theorem_5_standing :
    let gEK := Lorentzian.ehlersKundtB1Metric 1 zero_lt_one
    let oEK := Lorentzian.ehlersKundtB1Orientation 1
    let xEK : Lorentzian.ehlersKundtB1Domain 1 :=
      ⟨WithLp.toLp 2 ![0, 3 * 1, 0, 0], Lorentzian.witness_mem_ehlersKundtB1Domain zero_lt_one⟩
    let gK := Lorentzian.ingoingKerrNUTMetric 1 0 0
    let oK := Lorentzian.kerrNUTOrientation 0 0
    have hxK_mem : (WithLp.toLp 2 ![0, 3, 0, 0] : EuclideanSpace ℝ (Fin 4)) ∈
        Lorentzian.kerrNUTDomain 0 0 := by
      rw [Lorentzian.mem_kerrNUTDomain_iff]; norm_num
    let xK : Lorentzian.kerrNUTDomain 0 0 := ⟨WithLp.toLp 2 ![0, 3, 0, 0], hxK_mem⟩
    IsLorentzianMetric 3 gEK ∧ gEK.weylScalar xEK ≠ 0 ∧ gEK.goverNurowskiTensor xEK = 0 ∧
    IsLocallyConformalToEinstein gEK ∧ IsPetrovTypeD gEK oEK ∧
    IsComplexSymmetricRankOne (conformalKerrBilin gEK oEK xEK) ∧
    (kerrNutScalar (weylScalarW gEK oEK xEK) (conformalKerrGradSqScalar gEK oEK xEK)).im = 0 ∧
    kerrDenomScalar (weylScalarW gEK oEK xEK) (conformalKerrGradSqScalar gEK oEK xEK) < 0 ∧
    kerrSignCondition (weylScalarW gEK oEK xEK) (conformalKerrGradSqScalar gEK oEK xEK) ∧
    Lorentzian.IsAnnihilatingPrincipalVMinus gEK oEK xEK (conformalWeylOneForm gEK oEK xEK) ∧
    IsLorentzianMetric 3 gK ∧ gK.weylScalar xK ≠ 0 ∧ gK.goverNurowskiTensor xK = 0 ∧
    IsLocallyConformalToEinstein gK ∧ IsPetrovTypeD gK oK ∧
    IsComplexSymmetricRankOne (conformalKerrBilin gK oK xK) ∧
    (kerrNutScalar (weylScalarW gK oK xK) (conformalKerrGradSqScalar gK oK xK)).im = 0 ∧
    kerrSignCondition (weylScalarW gK oK xK) (conformalKerrGradSqScalar gK oK xK) ∧
    ¬ Lorentzian.IsAnnihilatingPrincipalVMinus gK oK xK (conformalWeylOneForm gK oK xK) := by
  intro gEK oEK xEK gK oK hxK_mem xK
  have h0 : gK = physicalToUnphysicalMetric gK (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) :=
    gK.conformalScaleNeZero_one.symm
  obtain ⟨hlocE_K, hptD_K, hpt_K, _⟩ :=
    conformal_kerr_satisfies_theorem_5_conditions (M₀ := 1) one_ne_zero 0
      (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero)
  rw [← h0] at hlocE_K hptD_K hpt_K
  have hWK₀ : gK.weylScalar xK ≠ 0 := by
    have hre := Lorentzian.re_weylScalarA_eq_half_weylScalar_of_isLorentzianMetric gK
      (Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric 1 0 0) oK xK
    rw [Lorentzian.weylScalarA_ingoingKerrNUTMetric, Lorentzian.kerrNUTWeylW_def] at hre
    simp only [gK, xK, Lorentzian.kerrNUTRho_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_zero, add_zero, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_ofNat] at hre
    norm_num at hre; linarith
  obtain ⟨hWK, hEK, _, hr1K, hnutK, hsignK, hnAnnK⟩ := hpt_K xK hWK₀
  refine ⟨Lorentzian.isLorentzianMetric_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.weylQuadScalar_ehlersKundtB1Metric_ne_zero 1 zero_lt_one xEK,
    Lorentzian.goverNurowskiTensor_ehlersKundtB1Metric_eq_zero 1 zero_lt_one xEK,
    Lorentzian.isLocallyConformalToEinstein_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.isPetrovTypeD_ehlersKundtB1Metric 1 zero_lt_one,
    Lorentzian.isComplexSymmetricRankOne_conformalKerrBilin_ehlersKundtB1Metric 1 zero_lt_one xEK,
    ?_, ?_, ?_,
    Lorentzian.isAnnihilatingPrincipalVMinus_ehlersKundtB1Metric 1 zero_lt_one xEK,
    Lorentzian.isLorentzianMetric_ingoingKerrNUTMetric 1 0 0,
    hWK, hEK, hlocE_K, hptD_K, hr1K, hnutK, hsignK, hnAnnK⟩
  · change (kerrNutScalar (weylScalarW gEK oEK xEK)
      (Lorentzian.conformalKerrGradSqScalar gEK oEK xEK)).im = 0
    rw [Lorentzian.conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein
      (Lorentzian.isEinstein_ehlersKundtB1Metric 1 zero_lt_one)]
    exact Lorentzian.kerrNutScalar_ehlersKundtB1Metric_im_eq_zero 1 zero_lt_one xEK
  · change kerrDenomScalar (weylScalarW gEK oEK xEK)
      (Lorentzian.conformalKerrGradSqScalar gEK oEK xEK) < 0
    rw [Lorentzian.conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein
      (Lorentzian.isEinstein_ehlersKundtB1Metric 1 zero_lt_one)]
    exact Lorentzian.kerrDenomScalar_ehlersKundtB1Metric_neg 1 zero_lt_one xEK
  · change kerrSignCondition (weylScalarW gEK oEK xEK)
      (Lorentzian.conformalKerrGradSqScalar gEK oEK xEK)
    rw [Lorentzian.conformalKerrGradSqScalar_eq_weylGradSqScalar_of_isEinstein
      (Lorentzian.isEinstein_ehlersKundtB1Metric 1 zero_lt_one)]
    exact Lorentzian.kerrSignCondition_ehlersKundtB1Metric 1 zero_lt_one xEK

end Remark5VacuumAndNonvacuity

end

end Papers.arxiv_2308_04783
