module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.QuasiInvariant
public import Papers.arxiv_2306_09199.IntegrationByParts

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Mean-Field GCBO Fokker–Planck PDE: Moment Identities, Remark 4, and Weak Gibbs Evolution

This module formalizes the mean-field Fokker–Planck PDE analysis for Section 3 and Section 4 of
Giacomo Albi, Federica Ferrarese, and Claudia Totzeck,
*Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`), deriving all
moment and Gibbs-partition time derivatives directly from `IsMeanFieldGCBOSolution` via
dominated differentiation under the integral sign and Euclidean integration by parts
(`IntegrationByParts`):

1. **First-moment evolution (`hasDerivWithinAt_m₀`, `hasDerivWithinAt_m₁`)**:
   proves the `Ici 0` time-derivative identities for `m₀(t) = ∫ x f₀(x, t) dx` and
   `m₁(t) = ∫ x f₁(x, t) dx` from `pde_f₀` and `pde_f₁`.
2. **Remark 4 (`(\ref{eq:boltz_strong_NOlead})`)**:
   `followerRHS_eq_singlePopCBO`, `norm_leaderCenter_sub_weightedConsensusPoint_le`, and
   `leaderCenter_limit_of_fast_relaxation`.
3. **Centered second-moment evolution (`hasDerivWithinAt_centered_sq_f₀`,
   `hasDerivWithinAt_centered_sq_f₁`)**:
   proves the `Ici 0` time-derivative identities for `∫ ‖x - c‖^2 f_λ(x, t) dx` (`λ = 0, 1`)
   for any fixed center `c ∈ ℝ^d`.
4. **Weak-form Gibbs partition evolution (`hasGibbsPartitionWeakEvolution`)**:
   derives `HasGibbsPartitionWeakEvolution` for `M_α(t) = gibbsPartition E α (f₀(t) + f₁(t))`
   whenever `E ∈ C^2(ℝ^d)` is bounded below with globally bounded first and second Fréchet
   derivatives (`‖∇E‖ ≤ c₁`, `‖∇²E‖ ≤ c₂`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2306_09199

/-! ### Integrability, polynomial bounds, and diffusion-matrix helpers -/

private noncomputable def diffCol {d : ℕ} (kind : DiffusionKind)
    (xHat : EuclideanSpace ℝ (Fin d)) (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp)

private lemma integrable_finsetSum {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma one_add_pow_le_two_mul {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    1 + r ^ m ≤ 2 * (1 + r ^ n) := by
  have := pow_le_one_add_pow hr hmn; linarith [pow_nonneg hr n]

private lemma integrable_one_add_pow_of {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hnn : ∀ x, 0 ≤ f x) (hi : Integrable f volume) {k : ℕ}
    (hk : Integrable (fun x ↦ ‖x‖ ^ k * f x) volume) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * |f x|) volume := by
  rw [show (fun x ↦ (1 + ‖x‖ ^ k) * |f x|) = fun x ↦ f x + ‖x‖ ^ k * f x from
    funext fun x ↦ by rw [abs_of_nonneg (hnn x)]; ring]
  exact hi.add hk

private lemma integrable_one_add_pow_f₀ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * |f₀ t x|) volume :=
  integrable_one_add_pow_of (hsol.normalized t ht).f₀_nonneg
    (hsol.normalized t ht).integrable_f₀ (hsol.integrable_poly_f₀ t ht k hk)

private lemma integrable_one_add_pow_f₁ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) {k : ℕ} (hk : k ≤ 3) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * |f₁ t x|) volume :=
  integrable_one_add_pow_of (hsol.normalized t ht).f₁_nonneg
    (hsol.normalized t ht).integrable_f₁ (hsol.integrable_poly_f₁ t ht k hk)

private lemma integrable_vec_smul_id {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hm1 : Integrable (fun x ↦ ‖x‖ ^ 1 * f x) volume) :
    Integrable (fun x ↦ f x • x) volume := by
  refine hm1.mono' (hf_cont.smul continuous_id).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x), pow_one, mul_comm]

private lemma integrable_mul_quad_bound {d : ℕ} {φ g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) (hg_cont : Continuous g)
    {C : ℝ} (hφ0 : ∀ x, |φ x| ≤ C * (1 + ‖x‖ ^ 2))
    (hg_int : Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |g x|) volume) :
    Integrable (fun x ↦ φ x * g x) volume := by
  refine (hg_int.const_mul C).mono' (hφ_cont.mul hg_cont).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hφ0 x) (abs_nonneg _)).trans_eq (by ring)

private lemma norm_sub_sq_le_two_mul_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    ‖x - c‖ ^ 2 ≤ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have := norm_sub_le x c
  nlinarith [norm_nonneg (x - c), sq_nonneg (‖x‖ - ‖c‖), sq_nonneg ‖c‖, sq_nonneg ‖x‖,
    mul_nonneg (sq_nonneg ‖c‖) (sq_nonneg ‖x‖)]

private lemma norm_sq_weight_sub_le_poly {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖x‖ ^ 2) * ‖c - x‖ ≤ 4 * (1 + ‖c‖) * (1 + ‖x‖ ^ 4) := by
  simpa only [one_smul, norm_smul, Real.norm_eq_abs, abs_one, one_mul, mul_one] using
    norm_sq_weight_smul_sub_const_le_poly (fun _ ↦ (1 : ℝ)) c x (by norm_num : 3 ≤ 4)

private lemma norm_sq_weight_fderiv_followerDiffusionTensor_entry_le_poly {d : ℕ}
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf₀ : DifferentiableAt ℝ f₀ x) (i j : Fin d) :
    (1 + ‖x‖ ^ 2) *
        ‖fderiv ℝ (fun z ↦ followerDiffusionTensor kind xHat f₀ z i j) x‖ ≤
      8 * (1 + ‖xHat‖) * ((1 + ‖x‖ ^ 4) * |f₀ x|) +
        8 * (1 + ‖xHat‖ ^ 2) * ((1 + ‖x‖ ^ 4) * ‖fderiv ℝ f₀ x‖) := by
  have h := mul_le_mul_of_nonneg_left
    (norm_fderiv_followerDiffusionTensor_entry_le kind xHat hf₀ i j)
    (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
  have hsq : (1 + ‖x‖ ^ 2) * ‖xHat - x‖ ^ 2 ≤ 8 * (1 + ‖xHat‖ ^ 2) * (1 + ‖x‖ ^ 4) := by
    have hsub : ‖xHat - x‖ ^ 2 ≤ 2 * (‖xHat‖ ^ 2 + ‖x‖ ^ 2) := by
      have := norm_sub_le xHat x; nlinarith [norm_nonneg (xHat - x), sq_nonneg (‖xHat‖ - ‖x‖)]
    have h2 := mul_le_mul_of_nonneg_left
      (pow_le_one_add_pow (norm_nonneg x) (by norm_num : 2 ≤ 4)) (sq_nonneg ‖xHat‖)
    nlinarith [pow_nonneg (norm_nonneg x) 4, sq_nonneg ‖xHat‖,
      mul_nonneg (sq_nonneg ‖xHat‖) (pow_nonneg (norm_nonneg x) 4), sq_nonneg ‖x‖]
  have ha := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (norm_sq_weight_sub_le_poly xHat x) zero_le_two) (abs_nonneg (f₀ x))
  have hb := mul_le_mul_of_nonneg_right hsq (norm_nonneg (fderiv ℝ f₀ x))
  linarith

private lemma continuous_diffusionMatrix_mulVec {d : ℕ} (kind : DiffusionKind)
    (xHat ξ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (diffusionMatrix kind (xHat - x) *ᵥ ξ.ofLp)) := by
  cases kind with
  | isotropic =>
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (diffusionMatrix .isotropic (xHat - x) *ᵥ ξ.ofLp)) =
          fun x ↦ ‖xHat - x‖ • ξ from funext fun x ↦ by ext j; simp [Matrix.mulVec, dotProduct]]
      exact (continuous_norm.comp (continuous_const.sub continuous_id)).smul continuous_const
  | anisotropic =>
      rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦
          WithLp.toLp 2 (diffusionMatrix .anisotropic (xHat - x) *ᵥ ξ.ofLp)) =
          fun x ↦ WithLp.toLp 2 (fun j : Fin d ↦ (xHat - x).ofLp j * ξ.ofLp j) from
        funext fun x ↦ by ext j; simp [ConsensusBased.anisotropicDiffusionMatrix_def,
          Matrix.mulVec_diagonal]]
      exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun j ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp
          (continuous_const.sub continuous_id)).mul continuous_const)

private lemma abs_fderiv_apply_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (x v : EuclideanSpace ℝ (Fin d)) : |fderiv ℝ g x v| ≤ ‖fderiv ℝ g x‖ * ‖v‖ :=
  (Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)

private lemma abs_fderiv2_apply_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (x u v : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fderiv ℝ g) x u v| ≤ ‖fderiv ℝ (fderiv ℝ g) x‖ * ‖u‖ * ‖v‖ :=
  ((Real.norm_eq_abs _).symm.trans_le (ContinuousLinearMap.le_opNorm _ _)).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))

private lemma norm_basis_le_one {d : ℕ} (k : Fin d) :
    ‖EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]

private lemma abs_fderiv_single_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hg : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖ ^ 2)) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))| ≤ C * (1 + ‖x‖ ^ 2) :=
  ((abs_fderiv_apply_le x _).trans (mul_le_of_le_one_right (norm_nonneg _)
    (norm_basis_le_one i))).trans (hg x)

private lemma abs_fderiv2_single_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hg : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * (1 + ‖x‖ ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))| ≤
      C * (1 + ‖x‖ ^ 2) :=
  (((abs_fderiv2_apply_le x _ _).trans (mul_le_of_le_one_right
    (by positivity) (norm_basis_le_one j))).trans
    (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ g) x))
      (norm_basis_le_one i))).trans (hg x)

private lemma integrable_mul_transition {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_cont : Continuous φ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hφ0 : ∀ x, |φ x| ≤ C₀ * (1 + ‖x‖ ^ 2)) (a b : ℝ) :
    Integrable (fun x ↦ φ x * (a * f₁ t x - b * f₀ t x)) volume := by
  have hcont := hφ_cont.mul (((continuous_const (y :=
    a)).mul (hsol.contDiff_f₁ t ht).continuous).sub
    ((continuous_const (y := b)).mul (hsol.contDiff_f₀ t ht).continuous))
  refine (((integrable_one_add_pow_f₁ hsol ht (k := 3) le_rfl).const_mul (2 * C₀ * |a|)).add
    ((integrable_one_add_pow_f₀ hsol ht (k := 4) le_rfl).const_mul (2 * C₀ * |b|))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |a * f₁ t x - b * f₀ t x| ≤ |a| * |f₁ t x| + |b| * |f₀ t x| :=
    (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
  have h2 := mul_le_mul_of_nonneg_right ((hφ0 x).trans (mul_le_mul_of_nonneg_left
    (one_add_pow_le_two_mul (norm_nonneg x) (by norm_num : 2 ≤ 3)) hC₀)) (abs_nonneg (f₁ t x))
  have h3 := mul_le_mul_of_nonneg_right ((hφ0 x).trans (mul_le_mul_of_nonneg_left
    (one_add_pow_le_two_mul (norm_nonneg x) (by norm_num : 2 ≤ 4)) hC₀)) (abs_nonneg (f₀ t x))
  have hm := mul_le_mul_of_nonneg_left h1 (abs_nonneg (φ x))
  dsimp only [Pi.add_apply]
  have h2' : |φ x| * (|a| * |f₁ t x|) ≤ 2 * C₀ * |a| * ((1 + ‖x‖ ^ 3) * |f₁ t x|) := by
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg a); linarith
  have h3' : |φ x| * (|b| * |f₀ t x|) ≤ 2 * C₀ * |b| * ((1 + ‖x‖ ^ 4) * |f₀ t x|) := by
    have := mul_le_mul_of_nonneg_left h3 (abs_nonneg b); linarith
  linarith

/-! ### Integration by parts specializations for drift and follower diffusion -/

private lemma integral_mul_divergence_sub_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_c1 : ContDiff ℝ 1 f) {k : ℕ} (hk : 3 ≤ k)
    (hp : Integrable (fun x ↦ (1 + ‖x‖ ^ k) * |f x|) volume)
    (hdf : Integrable (fun x ↦ (1 + ‖x‖ ^ k) * ‖fderiv ℝ f x‖) volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) {C₀ C₁ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ0 : ∀ x, |φ x| ≤ C₀ * (1 + ‖x‖ ^ 2))
    (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    (c : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ φ x * divergenceField (fun y ↦ f y • (c - y)) x) volume ∧
    Integrable (fun x ↦ fderiv ℝ φ x (c - x) * f x) volume ∧
    ∫ x, φ x * divergenceField (fun y ↦ f y • (c - y)) x ∂volume =
      - ∫ x, fderiv ℝ φ x (c - x) * f x ∂volume := by
  let V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ f y • (c - y)
  have hf_diff := hf_c1.differentiable (by norm_num)
  have hV_c1 : ContDiff ℝ 1 V := contDiff_smul_sub_const hf_c1 c
  have hφ_c1 := hφ.continuous_fderiv (by norm_num)
  have int_V_mul {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hg_cont : Continuous g) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i : Fin d) :
      Integrable (fun x ↦ g x * inner ℝ (V x) (EuclideanSpace.single i (1 : ℝ))) volume := by
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    refine (hp.const_mul (C * (4 * (1 + ‖c‖)))).mono'
      (hg_cont.mul (hV_c1.continuous.inner (continuous_const (y := eᵢ)))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |inner ℝ (V x) eᵢ| ≤ ‖V x‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (norm_basis_le_one i))
    exact ((mul_le_mul (hg x) hv (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (norm_sq_weight_smul_sub_const_le_poly f c x hk) hC).trans_eq
        (by ring))
  have hint1 (i : Fin d) := int_V_mul hC₀ hφ.continuous hφ0 i
  have hint3 (i : Fin d) := int_V_mul hC₁
    (hφ_c1.clm_apply (continuous_const (y := EuclideanSpace.single i (1 : ℝ))))
    (fun x ↦ abs_fderiv_single_le hφ1 x i) i
  have hint2 (i : Fin d) :
      Integrable (fun x ↦ φ x * inner ℝ (fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ))) volume := by
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    refine ((hdf.const_mul (C₀ * (4 * (1 + ‖c‖)))).add (hp.const_mul (C₀ * 2))).mono'
      (hφ.continuous.mul (((hV_c1.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := eᵢ))).inner (continuous_const (y := eᵢ)))).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |inner ℝ (fderiv ℝ V x eᵢ) eᵢ| ≤ ‖fderiv ℝ V x‖ :=
      ((abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _)
        (norm_basis_le_one i))).trans ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ V x)) (norm_basis_le_one i)))
    have hfp : (1 + ‖x‖ ^ 2) * |f x| ≤ 2 * ((1 + ‖x‖ ^ k) * |f x|) :=
      (mul_le_mul_of_nonneg_right
        (one_add_pow_le_two_mul (norm_nonneg x) (by omega : 2 ≤ k)) (abs_nonneg _)).trans_eq
        (by ring)
    exact ((mul_le_mul (hφ0 x) hv (abs_nonneg _) (by positivity)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left ((norm_sq_weight_fderiv_smul_sub_const_le_poly (hf_diff x) c
        hk).trans (add_le_add_right hfp _)) hC₀).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint_lhs : Integrable (fun x ↦ φ x * divergenceField V x) volume := by
    rw [show (fun x ↦ φ x * divergenceField V x) = fun x ↦ ∑ i : Fin d,
        φ x * inner ℝ (fderiv ℝ V x (EuclideanSpace.single i (1 : ℝ)))
          (EuclideanSpace.single i (1 : ℝ)) from
      funext fun x ↦ by simp only [divergenceField_def, Finset.mul_sum]]
    exact integrable_finsetSum _ fun i _ ↦ hint2 i
  have hint_rhs : Integrable (fun x ↦ fderiv ℝ φ x (c - x) * f x) volume := by
    refine (hp.const_mul (4 * C₁ * (1 + ‖c‖))).mono'
      ((hφ_c1.clm_apply (continuous_const.sub continuous_id)).mul
        hf_c1.continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hfd : |fderiv ℝ φ x (c - x)| ≤ C₁ * ((1 + ‖x‖ ^ 2) * ‖c - x‖) :=
      ((abs_fderiv_apply_le x (c - x)).trans
        (mul_le_mul_of_nonneg_right (hφ1 x) (norm_nonneg _))).trans_eq (by ring)
    have hsmul := norm_sq_weight_smul_sub_const_le_poly f c x hk
    rw [norm_smul, Real.norm_eq_abs, mul_comm |f x|] at hsmul
    exact ((mul_le_mul_of_nonneg_right hfd (abs_nonneg _)).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hsmul hC₁).trans_eq (by ring))
  have hibp := integral_mul_divergenceField_eq (hφ.differentiable (by norm_num))
    (hV_c1.differentiable (by norm_num)) hint1 hint2 hint3
  rw [show (fun x ↦ fderiv ℝ φ x (V x)) = fun x ↦ fderiv ℝ φ x (c - x) * f x from
    funext fun x ↦ by dsimp only [V]; rw [map_smul, smul_eq_mul, mul_comm]] at hibp
  exact ⟨hint_lhs, hint_rhs, hibp⟩

private lemma integral_mul_matrixDiffusionLaplacian_follower_eq {d : ℕ}
    (kind : DiffusionKind) (xHat : EuclideanSpace ℝ (Fin d))
    {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₀ : ContDiff ℝ 2 f₀)
    (hp4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * |f₀ x|) volume)
    (hd4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ f₀ x‖) volume)
    (hdd4 : Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ f₀) x‖) volume)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ) {C₀ C₁ C₂ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφ0 : ∀ x, |φ x| ≤ C₀ * (1 + ‖x‖ ^ 2))
    (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    (hφ2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C₂ * (1 + ‖x‖ ^ 2)) :
    Integrable (fun x ↦ φ x *
        matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f₀) x) volume ∧
    Integrable (fun x ↦ f₀ x *
        ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x))
      volume ∧
    ∫ x, φ x * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f₀) x ∂volume =
      ∫ x, f₀ x * ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) ∂volume := by
  let A := followerDiffusionTensor kind xHat f₀
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hA := contDiff_followerDiffusionTensor_entry kind xHat hf₀
  have hA_diff : Differentiable ℝ f₀ := hf₀.differentiable (by norm_num)
  have hφ_c1 := hφ.continuous_fderiv (by norm_num)
  have hφ_c2 := (hφ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv
    (by norm_num)
  have int_A_mul {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hg_cont : Continuous g) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i j : Fin d) :
      Integrable (fun x ↦ g x * A x i j) volume := by
    refine (hp4.const_mul (C * (8 * (1 + ‖xHat‖ ^ 2)))).mono'
      (hg_cont.mul (hA i j).continuous).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have ha := (mul_le_mul_of_nonneg_right (hg x) (abs_nonneg (A x i j))).trans_eq
      (mul_assoc C _ _)
    have hb := mul_le_mul_of_nonneg_left
      (norm_sq_weight_followerDiffusionTensor_entry_le_poly kind xHat f₀ x i j le_rfl) hC
    rw [Real.norm_eq_abs] at hb
    exact ha.trans (hb.trans_eq (by ring))
  have int_dA_mul {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ} (hC : 0 ≤ C)
      (hg_cont : Continuous g) (hg : ∀ x, |g x| ≤ C * (1 + ‖x‖ ^ 2)) (i j : Fin d) :
      Integrable (fun x ↦ g x * fderiv ℝ (fun z ↦ A z i j) x (e j)) volume := by
    refine ((hp4.const_mul (C * (8 * (1 + ‖xHat‖)))).add
      (hd4.const_mul (C * (8 * (1 + ‖xHat‖ ^ 2))))).mono'
      (hg_cont.mul (((hA i j).continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := e j)))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv : |fderiv ℝ (fun z ↦ A z i j) x (e j)| ≤ ‖fderiv ℝ (fun z ↦ A z i j) x‖ :=
      (abs_fderiv_apply_le x (e j)).trans
        (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fun z ↦ A z i j) x)) (norm_basis_le_one j))
    exact ((mul_le_mul (hg x) hv (abs_nonneg _) (by positivity)).trans_eq
      (mul_assoc C _ _)).trans ((mul_le_mul_of_nonneg_left
        (norm_sq_weight_fderiv_followerDiffusionTensor_entry_le_poly kind xHat (hA_diff x) i j)
        hC).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint0 (i j : Fin d) := int_A_mul hC₀ hφ.continuous hφ0 i j
  have hint1 (i j : Fin d) := int_dA_mul hC₀ hφ.continuous hφ0 i j
  have hint2 (i j : Fin d) := int_A_mul hC₁
    (hφ_c1.clm_apply (continuous_const (y := e i))) (fun x ↦ abs_fderiv_single_le hφ1 x i) i j
  have hint4 (i j : Fin d) := int_dA_mul hC₁
    (hφ_c1.clm_apply (continuous_const (y := e i))) (fun x ↦ abs_fderiv_single_le hφ1 x i) i j
  have hint5 (i j : Fin d) := int_A_mul hC₂
    ((hφ_c2.clm_apply (continuous_const (y := e i))).clm_apply (continuous_const (y := e j)))
    (fun x ↦ abs_fderiv2_single_le hφ2 x i j) i j
  have hint3 (i j : Fin d) :
      Integrable (fun x ↦
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i)) volume := by
    have hdiffA2 : ContDiff ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp
        ((hA i j).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2))
    refine (((hp4.const_mul (C₀ * 4)).add (hd4.const_mul (C₀ * (16 * (1 + ‖xHat‖))))).add
      (hdd4.const_mul (C₀ * (8 * (1 + ‖xHat‖ ^ 2))))).mono'
      (hφ.continuous.mul ((hdiffA2.continuous_fderiv (by norm_num)).clm_apply
        (continuous_const (y := e i)))).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hhas : HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j))
        ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp
          (fderiv ℝ (fderiv ℝ (fun z ↦ A z i j)) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
        (((hA i j).contDiffAt.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
          |>.differentiableAt (by norm_num)).hasFDerivAt)
    have hv : |fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i)| ≤
        ‖fderiv ℝ (fderiv ℝ (fun z ↦ A z i j)) x‖ := by
      rw [hhas.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      exact ((abs_fderiv2_apply_le x (e i) (e j)).trans (mul_le_of_le_one_right
        (by positivity) (norm_basis_le_one j))).trans
        (mul_le_of_le_one_right (norm_nonneg (fderiv ℝ (fderiv ℝ (fun z ↦ A z i j)) x))
          (norm_basis_le_one i))
    exact ((mul_le_mul (hφ0 x) hv (abs_nonneg _) (by positivity)).trans_eq
      (mul_assoc C₀ _ _)).trans ((mul_le_mul_of_nonneg_left
        (norm_sq_weight_fderiv2_followerDiffusionTensor_entry_le_poly kind xHat hf₀ x i j le_rfl)
        hC₀).trans_eq (by dsimp only [Pi.add_apply]; ring))
  have hint_lhs : Integrable (fun x ↦ φ x * matrixDiffusionLaplacian A x) volume := by
    rw [show (fun x ↦ φ x * matrixDiffusionLaplacian A x) = fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        φ x * fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ A z i j) y (e j)) x (e i) from
      funext fun x ↦ by simp only [matrixDiffusionLaplacian_def, Finset.mul_sum, e]]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint3 i j
  have hsum_eq :
      (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e i) (e j) * A x i j) =
      fun x ↦ f₀ x * ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) :=
    funext fun x ↦ sum_fderiv2_followerDiffusionTensor_eq _ kind xHat f₀ x
  have hint_rhs : Integrable (fun x ↦ f₀ x * ∑ i : Fin d,
      fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x)) volume := by
    rw [← hsum_eq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint5 i j
  have hibp := integral_mul_matrixDiffusionLaplacian_eq hφ hA hint0 hint1 hint2 hint3 hint4 hint5
  rw [hsum_eq] at hibp
  exact ⟨hint_lhs, hint_rhs, hibp⟩

/-! ### Weak test-function evolution for `f₀` and `f₁` -/

private lemma hasDerivWithinAt_integral_mul_f₀ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {C₀ C₁ C₂ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hφ0 : ∀ x, |φ x| ≤ C₀ * (1 + ‖x‖ ^ 2))
    (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2))
    (hφ2 : ∀ x, ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ C₂ * (1 + ‖x‖ ^ 2)) :
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    Integrable (fun x ↦ φ x * (π_LF * f₁ t x - π_FL * f₀ t x)) volume ∧
    Integrable (fun x ↦ f₀ t x * ∑ i : Fin d,
      fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x)) volume ∧
    Integrable (fun x ↦ fderiv ℝ φ x (M₁ - x) * f₀ t x) volume ∧
    HasDerivWithinAt (fun s ↦ ∫ x, φ x * f₀ s x ∂volume)
      ((∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
        (σ_F ^ 2 / 2) * ∫ x, f₀ t x * ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) ∂volume +
        ν_F * ∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume) (Ici 0) t := by
  dsimp only
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  have htr_int := integrable_mul_transition hsol ht hφ.continuous hC₀ hφ0 π_LF π_FL
  obtain ⟨hlap_int, hdiff_int, hlap_eq⟩ := integral_mul_matrixDiffusionLaplacian_follower_eq
    kind xHat (hsol.contDiff_f₀ t ht) (integrable_one_add_pow_f₀ hsol ht le_rfl)
    (hsol.integrable_fderiv_f₀ t ht) (hsol.integrable_fderiv2_f₀ t ht)
    hφ hC₀ hC₁ hC₂ hφ0 hφ1 hφ2
  obtain ⟨hdiv_int, hgrad_int, hdiv_eq⟩ := integral_mul_divergence_sub_eq
    ((hsol.contDiff_f₀ t ht).of_le (by norm_num)) (by norm_num : 3 ≤ 4)
    (integrable_one_add_pow_f₀ hsol ht le_rfl) (hsol.integrable_fderiv_f₀ t ht)
    hφ hC₀ hC₁ hφ0 hφ1 M₁
  have hf_int := integrable_mul_quad_bound hφ.continuous (hsol.contDiff_f₀ t ht).continuous
    hφ0 (integrable_one_add_pow_f₀ hsol ht (k := 2) (by norm_num))
  have hF'_cont := hφ.continuous.mul (continuous_followerRHS kind (continuous_const (y := π_LF))
    (continuous_const (y := π_FL)) ν_F σ_F M₁ xHat (hsol.contDiff_f₀ t ht)
    (hsol.contDiff_f₁ t ht).continuous)
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := hsol.dominated_deriv_f₀ t ht
  have hd : HasDerivWithinAt (fun s ↦ ∫ x, φ x * f₀ s x ∂volume)
      (∫ x, φ x * followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL)
        ν_F σ_F M₁ xHat (f₀ t) (f₁ t) x ∂volume) (Ici 0) t := by
    refine hasDerivWithinAt_integral_Ici_of_dominated ht
      (fun s hs ↦ (hφ.continuous.mul (hsol.contDiff_f₀ s hs).continuous).aestronglyMeasurable)
      hf_int (fun s hs x ↦ (hsol.pde_f₀ s hs x).const_mul (φ x))
      hF'_cont.aestronglyMeasurable ⟨δ, hδ, fun x ↦ C₀ * B x, hB_int.const_mul C₀, fun s hs x ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact ((mul_le_mul_of_nonneg_right (hφ0 x) (abs_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hB s hs x) hC₀)
  have hrew : (fun x ↦ φ x * followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL)
      ν_F σ_F M₁ xHat (f₀ t) (f₁ t) x) =
      fun x ↦ (φ x * (π_LF * f₁ t x - π_FL * f₀ t x) +
        (σ_F ^ 2 / 2) * (φ x * matrixDiffusionLaplacian
          (followerDiffusionTensor kind xHat (f₀ t)) x)) -
        ν_F * (φ x * divergenceField (fun y ↦ f₀ t y • (M₁ - y)) x) := by
    funext x; simp only [followerRHS_def, transitionFollower_def]; ring
  have hlap_m : Integrable (fun x ↦ (σ_F ^ 2 / 2) * (φ x * matrixDiffusionLaplacian
      (followerDiffusionTensor kind xHat (f₀ t)) x)) volume := hlap_int.const_mul (σ_F ^ 2 / 2)
  have hsum_int : Integrable (fun x ↦ φ x * (π_LF * f₁ t x - π_FL * f₀ t x) +
      (σ_F ^ 2 / 2) * (φ x * matrixDiffusionLaplacian
        (followerDiffusionTensor kind xHat (f₀ t)) x)) volume := htr_int.add hlap_m
  have hint_eq :
      ∫ x, φ x * followerRHS kind (fun _ ↦ π_LF) (fun _ ↦ π_FL)
        ν_F σ_F M₁ xHat (f₀ t) (f₁ t) x ∂volume =
      (∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
        (σ_F ^ 2 / 2) * ∫ x, f₀ t x * ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) ∂volume +
        ν_F * ∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume := by
    rw [hrew, integral_sub hsum_int (hdiv_int.const_mul ν_F),
      integral_add htr_int hlap_m, integral_const_mul, integral_const_mul, hlap_eq, hdiv_eq]
    ring
  exact ⟨htr_int, hdiff_int, hgrad_int, hd.congr_deriv hint_eq⟩

private lemma hasDerivWithinAt_integral_mul_f₁ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 2 φ)
    {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hφ0 : ∀ x, |φ x| ≤ C₀ * (1 + ‖x‖ ^ 2))
    (hφ1 : ∀ x, ‖fderiv ℝ φ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2)) :
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    Integrable (fun x ↦ φ x * (π_FL * f₀ t x - π_LF * f₁ t x)) volume ∧
    Integrable (fun x ↦ fderiv ℝ φ x (xHat - x) * f₁ t x) volume ∧
    HasDerivWithinAt (fun s ↦ ∫ x, φ x * f₁ s x ∂volume)
      ((∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
        (ν_L / ρ₁) * ∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume) (Ici 0) t := by
  dsimp only
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  have htr_int : Integrable (fun x ↦ φ x * (π_FL * f₀ t x - π_LF * f₁ t x)) volume :=
    (integrable_mul_transition hsol ht hφ.continuous hC₀ hφ0 π_LF π_FL).neg.congr
      (ae_of_all _ fun x ↦ by dsimp only [Pi.neg_apply]; ring)
  obtain ⟨hdiv_int, hgrad_int, hdiv_eq⟩ := integral_mul_divergence_sub_eq
    (hsol.contDiff_f₁ t ht) le_rfl (integrable_one_add_pow_f₁ hsol ht le_rfl)
    (hsol.integrable_fderiv_f₁ t ht) hφ hC₀ hC₁ hφ0 hφ1 xHat
  have hf_int := integrable_mul_quad_bound hφ.continuous (hsol.contDiff_f₁ t ht).continuous
    hφ0 (integrable_one_add_pow_f₁ hsol ht (k := 2) (by norm_num))
  have hF'_cont := hφ.continuous.mul (continuous_leaderRHS (continuous_const (y := π_LF))
    (continuous_const (y := π_FL)) ν_L ρ₁ xHat (hsol.contDiff_f₀ t ht).continuous
    (hsol.contDiff_f₁ t ht))
  obtain ⟨δ, hδ, B, hB_int, hB⟩ := hsol.dominated_deriv_f₁ t ht
  have hd : HasDerivWithinAt (fun s ↦ ∫ x, φ x * f₁ s x ∂volume)
      (∫ x, φ x * leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL)
        ν_L ρ₁ xHat (f₀ t) (f₁ t) x ∂volume) (Ici 0) t := by
    refine hasDerivWithinAt_integral_Ici_of_dominated ht
      (fun s hs ↦ (hφ.continuous.mul (hsol.contDiff_f₁ s hs).continuous).aestronglyMeasurable)
      hf_int (fun s hs x ↦ (hsol.pde_f₁ s hs x).const_mul (φ x))
      hF'_cont.aestronglyMeasurable ⟨δ, hδ, fun x ↦ C₀ * B x, hB_int.const_mul C₀, fun s hs x ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact ((mul_le_mul_of_nonneg_right (hφ0 x) (abs_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hB s hs x) hC₀)
  have hrew : (fun x ↦ φ x * leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL)
      ν_L ρ₁ xHat (f₀ t) (f₁ t) x) =
      fun x ↦ φ x * (π_FL * f₀ t x - π_LF * f₁ t x) -
        (ν_L / ρ₁) * (φ x * divergenceField (fun y ↦ f₁ t y • (xHat - y)) x) := by
    funext x; simp only [leaderRHS_def, transitionLeader_def]; ring
  have hint_eq :
      ∫ x, φ x * leaderRHS (fun _ ↦ π_LF) (fun _ ↦ π_FL) ν_L ρ₁ xHat (f₀ t) (f₁ t) x ∂volume =
      (∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
        (ν_L / ρ₁) * ∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume := by
    rw [hrew, integral_sub htr_int (hdiv_int.const_mul (ν_L / ρ₁)), integral_const_mul, hdiv_eq]
    ring
  exact ⟨htr_int, hgrad_int, hd.congr_deriv hint_eq⟩

/-! ### First-moment time derivatives (`m₀'(t)`, `m₁'(t)`) -/

private lemma hasDerivWithinAt_vec_of_coords {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hcoord : ∀ i : Fin d,
      HasDerivWithinAt (fun s ↦ inner ℝ (F s) (EuclideanSpace.single i (1 : ℝ)))
        (inner ℝ v (EuclideanSpace.single i (1 : ℝ))) (Ici 0) t) :
    HasDerivWithinAt F v (Ici 0) t := by
  have hF_repr : (fun s ↦ ∑ i : Fin d,
      (inner ℝ (F s) (EuclideanSpace.single i (1 : ℝ))) • EuclideanSpace.single i (1 : ℝ)) = F :=
    funext fun s ↦ by simpa only [EuclideanSpace.basisFun_apply, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' (F s)
  have hv_repr : ∑ i : Fin d,
      (inner ℝ v (EuclideanSpace.single i (1 : ℝ))) • EuclideanSpace.single i (1 : ℝ) = v := by
    simpa only [EuclideanSpace.basisFun_apply, real_inner_comm] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' v
  rw [← hF_repr, ← hv_repr]
  exact HasDerivWithinAt.fun_sum fun i _ ↦ (hcoord i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma inner_integral_smul_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_vec : Integrable (fun x ↦ f x • x) volume) (i : Fin d) :
    inner ℝ (∫ x, f x • x ∂volume) (EuclideanSpace.single i (1 : ℝ)) =
      ∫ x, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x * f x ∂volume := by
  rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) (EuclideanSpace.single i (1 : ℝ)),
    ← (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integral_comp_comm hf_vec]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [map_smul, smul_eq_mul, mul_comm])

private lemma integrable_coord_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_vec : Integrable (fun x ↦ f x • x) volume) (i : Fin d) :
    Integrable (fun x ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x * f x) volume :=
  ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).integrable_comp hf_vec).congr
    (ae_of_all _ fun x ↦ by simp only [map_smul, smul_eq_mul, mul_comm])

private lemma integral_coord_mul_eq_rho_mul {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_vec : Integrable (fun x ↦ f x • x) volume) {ρ : ℝ} (hρ : ρ ≠ 0) (i : Fin d) :
    ∫ x, innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x * f x ∂volume =
      ρ * innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) (normFirstMoment ρ f) := by
  rw [← inner_integral_smul_eq hf_vec i, real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ),
    normFirstMoment_def, firstMoment_def, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hρ,
    one_mul]

private lemma innerSL_single_bound {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    |innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) x| ≤ 1 * (1 + ‖x‖ ^ 2) := by
  have h1 : |inner ℝ (EuclideanSpace.single i (1 : ℝ)) x| ≤ ‖x‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_basis_le_one i))
  have h2 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
    simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg x) (by norm_num : 1 ≤ 2)
  simpa only [innerSL_apply_apply, one_mul] using h1.trans h2

private lemma innerSL_fderiv_bound {d : ℕ} (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y ↦ innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) y) x‖ ≤ 1 * (1 + ‖x‖ ^ 2) := by
  rw [(innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).fderiv, one_mul]
  exact (by simpa only [innerSL_apply_norm] using norm_basis_le_one i :
    ‖innerSL ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1).trans (le_add_of_nonneg_right (sq_nonneg _))

private lemma integral_innerSL_transition_eq {d : ℕ} {fₐ f_b : EuclideanSpace ℝ (Fin d) → ℝ}
    (ha : Integrable (fun x ↦ fₐ x • x) volume) (hb : Integrable (fun x ↦ f_b x • x) volume)
    {ρₐ ρ_b : ℝ} (hρₐ : ρₐ ≠ 0) (hρ_b : ρ_b ≠ 0) (a b : ℝ) (i : Fin d) :
    let L := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    ∫ x, L x * (a * fₐ x - b * f_b x) ∂volume =
      (a * ρₐ) * L (normFirstMoment ρₐ fₐ) - (b * ρ_b) * L (normFirstMoment ρ_b f_b) := by
  intro L
  rw [show (fun x ↦ L x * (a * fₐ x - b * f_b x)) =
      fun x ↦ a * (L x * fₐ x) - b * (L x * f_b x) from funext fun x ↦ by ring,
    integral_sub ((integrable_coord_mul ha i).const_mul a)
      ((integrable_coord_mul hb i).const_mul b),
    integral_const_mul, integral_const_mul,
    integral_coord_mul_eq_rho_mul ha hρₐ i, integral_coord_mul_eq_rho_mul hb hρ_b i]; ring

private lemma integral_innerSL_drift_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_int : Integrable f volume) (hf_vec : Integrable (fun x ↦ f x • x) volume)
    {ρ : ℝ} (hρ : ρ ≠ 0) (hmass : speciesMass f = ρ)
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    let L := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
    ∫ x, fderiv ℝ (fun y ↦ L y) x (v - x) * f x ∂volume =
      ρ * L (v - normFirstMoment ρ f) := by
  intro L
  rw [show (fun x ↦ fderiv ℝ (fun y ↦ L y) x (v - x) * f x) =
      fun x ↦ L v * f x - L x * f x from funext fun x ↦ by rw [L.fderiv, map_sub]; ring,
    integral_sub (hf_int.const_mul _) (integrable_coord_mul hf_vec i),
    integral_const_mul, ← speciesMass_def, hmass, integral_coord_mul_eq_rho_mul hf_vec hρ i,
    map_sub]; ring

private lemma hasDerivWithinAt_m₀_coord {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    HasDerivWithinAt (fun s ↦ inner ℝ (∫ x, f₀ s x • x ∂volume) (EuclideanSpace.single i (1 : ℝ)))
      (inner ℝ ((π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀ + (ν_F * ρ₀) • (M₁ - M₀))
        (EuclideanSpace.single i (1 : ℝ))) (Ici 0) t := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hρ₀_pos := div_pos hsol.π_LF_pos (add_pos hsol.π_LF_pos hsol.π_FL_pos)
  have hρ₁_pos := div_pos hsol.π_FL_pos (add_pos hsol.π_LF_pos hsol.π_FL_pos)
  rw [← stationaryFollowerFraction_def] at hρ₀_pos; rw [← stationaryLeaderFraction_def] at hρ₁_pos
  have hnorm_t := hsol.normalized t ht
  have hf₀_vec := integrable_vec_smul_id (hsol.contDiff_f₀ t ht).continuous hnorm_t.f₀_nonneg
    (hsol.integrable_poly_f₀ t ht 1 (by norm_num))
  have hf₁_vec := integrable_vec_smul_id (hsol.contDiff_f₁ t ht).continuous hnorm_t.f₁_nonneg
    (hsol.integrable_poly_f₁ t ht 1 (by norm_num))
  have hL_fderiv2 (x : EuclideanSpace ℝ (Fin d)) : fderiv ℝ (fderiv ℝ fun y ↦ L y) x = 0 := by
    rw [show fderiv ℝ (fun y ↦ L y) = Function.const _ L from funext fun _ ↦ L.fderiv,
      fderiv_const]; rfl
  obtain ⟨_, _, _, hd⟩ := hasDerivWithinAt_integral_mul_f₀ hsol ht L.contDiff
    zero_le_one zero_le_one le_rfl (innerSL_single_bound i) (innerSL_fderiv_bound i)
    (fun x ↦ by rw [hL_fderiv2, ContinuousLinearMap.opNorm_zero, zero_mul])
  have hL_comp (s : ℝ) (hs : 0 ≤ s) :
      inner ℝ (∫ x, f₀ s x • x ∂volume) (EuclideanSpace.single i (1 : ℝ)) =
        ∫ x, L x * f₀ s x ∂volume :=
    inner_integral_smul_eq (integrable_vec_smul_id (hsol.contDiff_f₀ s hs).continuous
      (hsol.normalized s hs).f₀_nonneg (hsol.integrable_poly_f₀ s hs 1 (by norm_num))) i
  have htr_val := integral_innerSL_transition_eq hf₁_vec hf₀_vec hρ₁_pos.ne' hρ₀_pos.ne' π_LF π_FL i
  have hdiff_val : ∫ x, f₀ t x * ∑ j : Fin d, fderiv ℝ (fderiv ℝ fun y ↦ L y) x
      (diffCol kind (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))) j x)
      (diffCol kind (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))) j x) ∂volume = 0 := by
    simp only [hL_fderiv2, zero_apply, Finset.sum_const_zero, mul_zero, integral_zero]
  have hgrad_val := integral_innerSL_drift_eq hnorm_t.integrable_f₀ hf₀_vec hρ₀_pos.ne'
    hnorm_t.mass_f₀_eq (normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ t)) i
  refine (hd.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun s hs ↦
    hL_comp s hs) (hL_comp t ht)).congr_deriv ?_
  rw [htr_val, hdiff_val, hgrad_val, real_inner_comm]
  change (π_LF * _) * L _ - (π_FL * _) * L _ + (σ_F ^ 2 / 2) * 0 + ν_F * (_ * L (_ - _)) =
    L ((π_LF * _) • _ - (π_FL * _) • _ + (ν_F * _) • (_ - _))
  simp only [map_add, map_sub, map_smul, smul_eq_mul]; ring

/-- Exact `Ici 0` time-derivative identity for the unnormalized follower first moment
`m₀(t) = ∫ x f₀(t, x) dx`:
`m₀'(t) = (π_LF ρ₁) • M₁(t) - (π_FL ρ₀) • M₀(t) + (ν_F ρ₀) • (M₁(t) - M₀(t))`. -/
theorem IsMeanFieldGCBOSolution.hasDerivWithinAt_m₀ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    HasDerivWithinAt (fun s ↦ ∫ x, f₀ s x • x ∂volume)
      ((π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀ + (ν_F * ρ₀) • (M₁ - M₀)) (Ici 0) t :=
  hasDerivWithinAt_vec_of_coords fun i ↦ hasDerivWithinAt_m₀_coord hsol ht i

private lemma hasDerivWithinAt_m₁_coord {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin d) :
    HasDerivWithinAt (fun s ↦ inner ℝ (∫ x, f₁ s x • x ∂volume) (EuclideanSpace.single i (1 : ℝ)))
      (inner ℝ ((π_FL * stationaryFollowerFraction π_LF π_FL) •
          normFirstMoment (stationaryFollowerFraction π_LF π_FL) (f₀ t) -
        (π_LF * stationaryLeaderFraction π_LF π_FL) •
          normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ t) +
        ν_L • (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t)) -
          normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ t)))
        (EuclideanSpace.single i (1 : ℝ))) (Ici 0) t := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
  have hρ₀_pos := div_pos hsol.π_LF_pos (add_pos hsol.π_LF_pos hsol.π_FL_pos)
  have hρ₁_pos := div_pos hsol.π_FL_pos (add_pos hsol.π_LF_pos hsol.π_FL_pos)
  rw [← stationaryFollowerFraction_def] at hρ₀_pos; rw [← stationaryLeaderFraction_def] at hρ₁_pos
  have hnorm_t := hsol.normalized t ht
  have hf₀_vec := integrable_vec_smul_id (hsol.contDiff_f₀ t ht).continuous hnorm_t.f₀_nonneg
    (hsol.integrable_poly_f₀ t ht 1 (by norm_num))
  have hf₁_vec := integrable_vec_smul_id (hsol.contDiff_f₁ t ht).continuous hnorm_t.f₁_nonneg
    (hsol.integrable_poly_f₁ t ht 1 (by norm_num))
  obtain ⟨_, _, hd⟩ := hasDerivWithinAt_integral_mul_f₁ hsol ht L.contDiff
    zero_le_one zero_le_one (innerSL_single_bound i) (innerSL_fderiv_bound i)
  have hL_comp (s : ℝ) (hs : 0 ≤ s) :
      inner ℝ (∫ x, f₁ s x • x ∂volume) (EuclideanSpace.single i (1 : ℝ)) =
        ∫ x, L x * f₁ s x ∂volume :=
    inner_integral_smul_eq (integrable_vec_smul_id (hsol.contDiff_f₁ s hs).continuous
      (hsol.normalized s hs).f₁_nonneg (hsol.integrable_poly_f₁ s hs 1 (by norm_num))) i
  have htr_val := integral_innerSL_transition_eq hf₀_vec hf₁_vec hρ₀_pos.ne' hρ₁_pos.ne' π_FL π_LF i
  have hgrad_val := integral_innerSL_drift_eq hnorm_t.integrable_f₁ hf₁_vec hρ₁_pos.ne'
    hnorm_t.mass_f₁_eq (weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))) i
  refine (hd.congr_of_eventuallyEq (Eventually.mono self_mem_nhdsWithin fun s hs ↦
    hL_comp s hs) (hL_comp t ht)).congr_deriv ?_
  rw [htr_val, hgrad_val, real_inner_comm]
  change (π_FL * _) * L _ - (π_LF * _) * L _ + (ν_L / _) * (_ * L (_ - _)) =
    L ((π_FL * _) • _ - (π_LF * _) • _ + ν_L • (_ - _))
  simp only [map_add, map_sub, map_smul, smul_eq_mul]; field_simp [hρ₁_pos.ne']

/-- Exact `Ici 0` time-derivative identity for the unnormalized leader first moment
`m₁(t) = ∫ x f₁(t, x) dx`:
`m₁'(t) = (π_FL ρ₀) • M₀(t) - (π_LF ρ₁) • M₁(t) + ν_L • (xHat(t) - M₁(t))`. -/
theorem IsMeanFieldGCBOSolution.hasDerivWithinAt_m₁ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    HasDerivWithinAt (fun s ↦ ∫ x, f₁ s x • x ∂volume)
      ((π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁ + ν_L • (xHat - M₁)) (Ici 0) t :=
  hasDerivWithinAt_vec_of_coords fun i ↦ hasDerivWithinAt_m₁_coord hsol ht i

/-! ### Remark 4 (`\ref{eq:boltz_strong_NOlead}`): CBO reduction and fast leader relaxation -/

/-- **Remark 4** reduction to single-population mean-field CBO (`\ref{eq:boltz_strong_NOlead}`):
when `M₁ = xHat` and the follower transition term `T[f₀](x) = 0` vanishes, `followerRHS` reduces
to the standard single-population CBO Fokker–Planck operator. -/
theorem followerRHS_eq_singlePopCBO {d : ℕ} (kind : DiffusionKind)
    (π_LF π_FL : EuclideanSpace ℝ (Fin d) → ℝ) (ν_F σ_F : ℝ)
    (xHat : EuclideanSpace ℝ (Fin d))
    (f₀ f₁ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (htrans : transitionFollower π_LF π_FL f₀ f₁ x = 0) :
    followerRHS kind π_LF π_FL ν_F σ_F xHat xHat f₀ f₁ x =
      (σ_F ^ 2 / 2) * matrixDiffusionLaplacian (followerDiffusionTensor kind xHat f₀) x -
        ν_F * divergenceField (fun y ↦ f₀ y • (xHat - y)) x := by
  rw [followerRHS_def, htrans, zero_add]

/-- **Remark 4** quantitative fast leader relaxation estimate (`ν_L > 0`):
from the exact leader first-moment identity `hasDerivWithinAt_m₁`,
`‖M₁(t) - xHat(t)‖ ≤ ν_L⁻¹ (‖derivWithin m₁(t)‖ + ‖(π_LF ρ₁) M₁(t) - (π_FL ρ₀) M₀(t)‖)`. -/
theorem norm_leaderCenter_sub_weightedConsensusPoint_le {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    (hν_L : 0 < ν_L) {t : ℝ} (ht : 0 ≤ t) :
    let ρ₀ := stationaryFollowerFraction π_LF π_FL
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₀ := normFirstMoment ρ₀ (f₀ t)
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    ‖M₁ - xHat‖ ≤
      ν_L⁻¹ * (‖derivWithin (fun s ↦ ∫ x, f₁ s x • x ∂volume) (Ici 0) t‖ +
        ‖(π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀‖) := by
  intro ρ₀ ρ₁ M₀ M₁ xHat
  have hd_eq : derivWithin (fun s ↦ ∫ x, f₁ s x • x ∂volume) (Ici 0) t =
      (π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁ + ν_L • (xHat - M₁) :=
    (hsol.hasDerivWithinAt_m₁ ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hvec : ν_L • (M₁ - xHat) = ((π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁) -
      derivWithin (fun s ↦ ∫ x, f₁ s x • x ∂volume) (Ici 0) t := by rw [hd_eq]; module
  have hnorm_smul : ν_L * ‖M₁ - xHat‖ ≤
      ‖derivWithin (fun s ↦ ∫ x, f₁ s x • x ∂volume) (Ici 0) t‖ +
        ‖(π_LF * ρ₁) • M₁ - (π_FL * ρ₀) • M₀‖ := by
    rw [← show ‖ν_L • (M₁ - xHat)‖ = ν_L * ‖M₁ - xHat‖ from by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hν_L], hvec]
    simpa only [norm_sub_rev, add_comm] using norm_sub_le ((π_FL * ρ₀) • M₀ - (π_LF * ρ₁) • M₁)
      (derivWithin (fun s ↦ ∫ x, f₁ s x • x ∂volume) (Ici 0) t)
  rw [← div_eq_inv_mul, le_div_iff₀ hν_L, mul_comm]; exact hnorm_smul

/-- **Remark 4** fast leader relaxation limit (`ν_L → ∞`): if `‖derivWithin m₁(t)‖ ≤ C_m` and the
unnormalized species first moments remain uniformly bounded as `ν_L → atTop`, then
`M₁(t) - xHat(t) → 0` as `ν_L → atTop`. -/
theorem leaderCenter_limit_of_fast_relaxation {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F C_m C₀ C₁ : ℝ}
    {f₀ f₁ : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hπ_LF : 0 < π_LF) (hπ_FL : 0 < π_FL) {t : ℝ} (ht : 0 ≤ t)
    (hsol : ∀ ν_L : ℝ, 0 < ν_L →
      IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F (f₀ ν_L) (f₁ ν_L))
    (hderiv : ∀ ν_L : ℝ, 0 < ν_L →
      ‖derivWithin (fun s ↦ ∫ x, f₁ ν_L s x • x ∂volume) (Ici 0) t‖ ≤ C_m)
    (hm₀ : ∀ ν_L : ℝ, 0 < ν_L → ‖∫ x, f₀ ν_L t x • x ∂volume‖ ≤ C₀)
    (hm₁ : ∀ ν_L : ℝ, 0 < ν_L → ‖∫ x, f₁ ν_L t x • x ∂volume‖ ≤ C₁) :
    Tendsto
      (fun ν_L : ℝ ↦
        normFirstMoment (stationaryLeaderFraction π_LF π_FL) (f₁ ν_L t) -
          weightedConsensusPoint E α (totalDensity (f₀ ν_L t) (f₁ ν_L t)))
      atTop (𝓝 0) := by
  let ρ₀ := stationaryFollowerFraction π_LF π_FL
  let ρ₁ := stationaryLeaderFraction π_LF π_FL
  have hρ₀_pos := div_pos hπ_LF (add_pos hπ_LF hπ_FL)
  have hρ₁_pos := div_pos hπ_FL (add_pos hπ_LF hπ_FL)
  rw [← stationaryFollowerFraction_def] at hρ₀_pos; rw [← stationaryLeaderFraction_def] at hρ₁_pos
  let K : ℝ := C_m + π_LF * C₁ + π_FL * C₀
  have hupper : Tendsto (fun ν_L : ℝ ↦ ν_L⁻¹ * K) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.mul_const K
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν_L (hν_L : 0 < ν_L)
  have hb := norm_leaderCenter_sub_weightedConsensusPoint_le (hsol ν_L hν_L) hν_L ht
  dsimp only at hb
  have htrans :
      ‖(π_LF * ρ₁) • normFirstMoment ρ₁ (f₁ ν_L t) -
          (π_FL * ρ₀) • normFirstMoment ρ₀ (f₀ ν_L t)‖ ≤ π_LF * C₁ + π_FL * C₀ := by
    have h1 : (π_LF * ρ₁) • normFirstMoment ρ₁ (f₁ ν_L t) = π_LF • ∫ x, f₁ ν_L t x • x ∂volume := by
      rw [normFirstMoment_def, firstMoment_def, smul_smul, mul_assoc,
        mul_inv_cancel₀ hρ₁_pos.ne', mul_one]
    have h0 : (π_FL * ρ₀) • normFirstMoment ρ₀ (f₀ ν_L t) = π_FL • ∫ x, f₀ ν_L t x • x ∂volume := by
      rw [normFirstMoment_def, firstMoment_def, smul_smul, mul_assoc,
        mul_inv_cancel₀ hρ₀_pos.ne', mul_one]
    rw [h1, h0]; refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hπ_LF,
      abs_of_pos hπ_FL]
    exact add_le_add (mul_le_mul_of_nonneg_left (hm₁ ν_L hν_L) hπ_LF.le)
      (mul_le_mul_of_nonneg_left (hm₀ ν_L hν_L) hπ_FL.le)
  exact hb.trans (mul_le_mul_of_nonneg_left
    (by dsimp only [K]; linarith [hderiv ν_L hν_L, htrans]) (inv_nonneg.mpr hν_L.le))

/-! ### Centered second-moment evolution (`f₀` and `f₁`) -/

private lemma fderiv_norm_sub_sq {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2) x =
      (2 : ℝ) • innerSL ℝ (x - c) := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
      (ContinuousLinearMap.id ℝ _) x := by simpa using (hasFDerivAt_id x).sub_const c
  rw [h1.norm_sq.fderiv, ContinuousLinearMap.comp_id]; ext v; simp [two_smul]

private lemma fderiv2_norm_sub_sq {d : ℕ} (c x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2)) x u v =
      2 * inner ℝ u v := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (2 : ℝ) • (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hhas : HasFDerivAt (fun y ↦ (2 : ℝ) • innerSL ℝ (y - c)) L x := by
    have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - c)
        (ContinuousLinearMap.id ℝ _) x := by simpa using (hasFDerivAt_id x).sub_const c
    simpa only [Function.comp_def, L, smul_apply, ContinuousLinearMap.comp_id] using
      L.hasFDerivAt.comp x hsub
  rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2) =
      fun y ↦ (2 : ℝ) • innerSL ℝ (y - c) from funext (fderiv_norm_sub_sq c), hhas.fderiv]
  dsimp only [L]; rw [smul_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]

private lemma norm_fderiv_norm_sub_sq_le {d : ℕ} (c x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - c‖ ^ 2) x‖ ≤
      2 * (1 + ‖c‖) * (1 + ‖x‖ ^ 2) := by
  rw [fderiv_norm_sub_sq c x, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, innerSL_apply_norm]
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
    simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg x) (by norm_num : 1 ≤ 2)
  have hc : ‖c‖ ≤ ‖c‖ * (1 + ‖x‖ ^ 2) :=
    le_mul_of_one_le_right (norm_nonneg c) (le_add_of_nonneg_right (sq_nonneg _))
  nlinarith [norm_sub_le x c]

private lemma integral_fderiv_norm_sub_sq_mul {d : ℕ} (c v : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, fderiv ℝ (fun y ↦ ‖y - c‖ ^ 2) x (v - x) * g x ∂volume =
      2 * ∫ x, inner ℝ (x - c) (v - x) * g x ∂volume := by
  rw [show (fun x ↦ fderiv ℝ (fun y ↦ ‖y - c‖ ^ 2) x (v - x) * g x) =
      fun x ↦ 2 * (inner ℝ (x - c) (v - x) * g x) from funext fun x ↦ by
    rw [fderiv_norm_sub_sq c x, smul_apply, innerSL_apply_apply]; dsimp only [smul_eq_mul]; ring,
    integral_const_mul]

/-- Exact `Ici 0` time-derivative identity for the follower centered second moment
`∫ ‖x - c‖^2 f₀(t, x) dx` around any fixed center `c ∈ ℝ^d`. -/
theorem IsMeanFieldGCBOSolution.hasDerivWithinAt_centered_sq_f₀ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) (c : EuclideanSpace ℝ (Fin d)) :
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let M₁ := normFirstMoment ρ₁ (f₁ t)
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    HasDerivWithinAt (fun s ↦ ∫ x, ‖x - c‖ ^ 2 * f₀ s x ∂volume)
      ((∫ x, ‖x - c‖ ^ 2 * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
        σ_F ^ 2 * ∫ x, Matrix.trace (diffusionMatrix kind (xHat - x) *
          diffusionMatrix kind (xHat - x)) * f₀ t x ∂volume +
        2 * ν_F * ∫ x, inner ℝ (x - c) (M₁ - x) * f₀ t x ∂volume) (Ici 0) t := by
  dsimp only
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - c‖ ^ 2
  have hφ0 (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_two_mul_poly c x
  have hφ2 (x : EuclideanSpace ℝ (Fin d)) :
      ‖fderiv ℝ (fderiv ℝ φ) x‖ ≤ (2 : ℝ) * (1 + ‖x‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
      ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [fderiv2_norm_sub_sq c x u v, Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hx : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    exact ((mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) two_pos.le).trans_eq
      (by ring)).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx two_pos.le) (norm_nonneg u)) (norm_nonneg v))
  obtain ⟨_, _, _, hd⟩ := hasDerivWithinAt_integral_mul_f₀ hsol ht
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
    (by positivity) (by positivity) two_pos.le hφ0 (norm_fderiv_norm_sub_sq_le c) hφ2
  have hdiff_eq :
      ∫ x, f₀ t x * ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) ∂volume =
      2 * ∫ x, Matrix.trace (diffusionMatrix kind (xHat - x) *
          diffusionMatrix kind (xHat - x)) * f₀ t x ∂volume := by
    have hfun : (fun x ↦ f₀ t x * ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x)) =
        fun x ↦ 2 * (Matrix.trace (diffusionMatrix kind (xHat - x) *
          diffusionMatrix kind (xHat - x)) * f₀ t x) := funext fun x ↦ by
      have hsum : ∑ i : Fin d,
          fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) =
          2 * Matrix.trace (diffusionMatrix kind (xHat - x) *
            diffusionMatrix kind (xHat - x)) := by
        dsimp only [φ, diffCol]
        simp_rw [fderiv2_norm_sub_sq c x, real_inner_self_eq_norm_sq, ← Finset.mul_sum,
          sum_basis_norm_sq_diffusionMatrix, ← trace_diffusionMatrix_sq_eq]
      rw [hsum]; ring
    rw [hfun, integral_const_mul]
  refine hd.congr_deriv ?_
  change (∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
      (σ_F ^ 2 / 2) * (∫ x, f₀ t x * ∑ i : Fin d,
        fderiv ℝ (fderiv ℝ φ) x (diffCol kind xHat i x) (diffCol kind xHat i x) ∂volume) +
      ν_F * (∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume) = _
  rw [hdiff_eq, show ∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume =
    2 * ∫ x, inner ℝ (x - c) (M₁ - x) * f₀ t x ∂volume from
      integral_fderiv_norm_sub_sq_mul c M₁ (f₀ t)]
  ring

/-- Exact `Ici 0` time-derivative identity for the leader centered second moment
`∫ ‖x - c‖^2 f₁(t, x) dx` around any fixed center `c ∈ ℝ^d`. -/
theorem IsMeanFieldGCBOSolution.hasDerivWithinAt_centered_sq_f₁ {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F ν_L σ_F : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_L σ_F f₀ f₁)
    {t : ℝ} (ht : 0 ≤ t) (c : EuclideanSpace ℝ (Fin d)) :
    let ρ₁ := stationaryLeaderFraction π_LF π_FL
    let xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
    HasDerivWithinAt (fun s ↦ ∫ x, ‖x - c‖ ^ 2 * f₁ s x ∂volume)
      ((∫ x, ‖x - c‖ ^ 2 * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
        2 * (ν_L / ρ₁) * ∫ x, inner ℝ (x - c) (xHat - x) * f₁ t x ∂volume) (Ici 0) t := by
  dsimp only
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - c‖ ^ 2
  have hφ0 (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ 2 * (1 + ‖c‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [abs_of_nonneg (sq_nonneg _)]; exact norm_sub_sq_le_two_mul_poly c x
  obtain ⟨_, _, hd⟩ := hasDerivWithinAt_integral_mul_f₁ hsol ht
    ((contDiff_id.sub contDiff_const).norm_sq (𝕜 := ℝ))
    (by positivity) (by positivity) hφ0 (norm_fderiv_norm_sub_sq_le c)
  refine hd.congr_deriv ?_
  change (∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
      (ν_L / ρ₁) * (∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume) = _
  rw [show ∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume =
    2 * ∫ x, inner ℝ (x - c) (xHat - x) * f₁ t x ∂volume from
      integral_fderiv_norm_sub_sq_mul c xHat (f₁ t)]
  ring

/-! ### Weak-form Gibbs partition evolution (`HasGibbsPartitionWeakEvolution`) -/

private lemma fderiv_exp_neg_mul {d : ℕ} {E : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : ContDiff ℝ 2 E) (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ Real.exp (-α * E y)) x = (-(α * Real.exp (-α * E x))) • fderiv ℝ E x := by
  rw [(((hE.differentiable (by norm_num)) x).hasFDerivAt.const_mul (-α)).exp.fderiv, smul_smul]
  ring_nf

private lemma fderiv2_exp_neg_mul {d : ℕ} {E : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE : ContDiff ℝ 2 E) (α : ℝ) (x u v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * E y))) x u v =
      Real.exp (-α * E x) *
        (-α * fderiv ℝ (fderiv ℝ E) x u v + α ^ 2 * (fderiv ℝ E x u * fderiv ℝ E x v)) := by
  have hfun : fderiv ℝ (fun y ↦ Real.exp (-α * E y)) =
      fun y ↦ (-(α * Real.exp (-α * E y))) • fderiv ℝ E y := funext (fderiv_exp_neg_mul hE α)
  have hE_c1 : DifferentiableAt ℝ (fderiv ℝ E) x :=
    ((hE.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num)) x
  have hE_diff : DifferentiableAt ℝ E x := (hE.differentiable (by norm_num)) x
  have hc_has : HasFDerivAt (fun y ↦ -(α * Real.exp (-α * E y)))
      ((α ^ 2 * Real.exp (-α * E x)) • fderiv ℝ E x) x :=
    ((((hE_diff.hasFDerivAt.const_mul (-α)).exp.const_mul α).neg).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
      (by ext w; simp only [neg_apply, smul_apply, smul_eq_mul]; ring)
  have hsmul :
      fderiv ℝ (fun y ↦ (-(α * Real.exp (-α * E y))) • fderiv ℝ E y) x =
        (-(α * Real.exp (-α * E x))) • fderiv ℝ (fderiv ℝ E) x +
          ((α ^ 2 * Real.exp (-α * E x)) • fderiv ℝ E x).smulRight (fderiv ℝ E x) :=
    (hc_has.smul hE_c1.hasFDerivAt).fderiv
  rw [hfun, hsmul]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

private lemma fderiv2_exp_neg_mul_norm_le {d : ℕ} {E : EuclideanSpace ℝ (Fin d) → ℝ}
    (hE_diff2 : ContDiff ℝ 2 E) {α eMin c₁ c₂ : ℝ} (hα : 0 < α)
    (hE_low : ∀ x, eMin ≤ E x) (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hE_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ Real.exp (-α * E y))) x‖ ≤
      Real.exp (-α * eMin) * (|α| * c₂ + α ^ 2 * c₁ ^ 2) * (1 + ‖x‖ ^ 2) := by
  have hc₁ : 0 ≤ c₁ := (norm_nonneg (fderiv ℝ E x)).trans (hE_grad x)
  have hc₂ : 0 ≤ c₂ := (norm_nonneg (fderiv ℝ (fderiv ℝ E) x)).trans (hE_hess x)
  have hφ_le : Real.exp (-α * E x) ≤ Real.exp (-α * eMin) :=
    Real.exp_le_exp.mpr (by nlinarith [hα, hE_low x])
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [fderiv2_exp_neg_mul hE_diff2 α x u v, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hhess : |fderiv ℝ (fderiv ℝ E) x u v| ≤ c₂ * ‖u‖ * ‖v‖ :=
    (abs_fderiv2_apply_le x u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hE_hess x) (norm_nonneg u)) (norm_nonneg v))
  have hgr : |fderiv ℝ E x u * fderiv ℝ E x v| ≤ c₁ ^ 2 * ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    exact (mul_le_mul ((abs_fderiv_apply_le x u).trans (mul_le_mul_of_nonneg_right (hE_grad x)
        (norm_nonneg u)))
      ((abs_fderiv_apply_le x v).trans (mul_le_mul_of_nonneg_right (hE_grad x) (norm_nonneg v)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hinner : |-α * fderiv ℝ (fderiv ℝ E) x u v + α ^ 2 * (fderiv ℝ E x u * fderiv ℝ E x v)| ≤
      (|α| * c₂ + α ^ 2 * c₁ ^ 2) * ‖u‖ * ‖v‖ := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg α)]
    exact (add_le_add (mul_le_mul_of_nonneg_left hhess (abs_nonneg α))
      (mul_le_mul_of_nonneg_left hgr (sq_nonneg α))).trans_eq (by ring)
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  exact ((mul_le_mul hφ_le hinner (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (norm_nonneg u)) (norm_nonneg v))

/-- Weak-form evolution identity `(\ref{eq:proof_Malpha})`–`(\ref{eq:I_3})` derived from
`IsMeanFieldGCBOSolution` (`ν_L = ν_F`) when `E ∈ C^2(ℝ^d)` is bounded below with globally bounded
first and second Fréchet derivatives (`‖fderiv E‖ ≤ c₁`, `‖fderiv² E‖ ≤ c₂`). -/
theorem IsMeanFieldGCBOSolution.hasGibbsPartitionWeakEvolution {d : ℕ} {kind : DiffusionKind}
    {E : EuclideanSpace ℝ (Fin d) → ℝ} {α π_LF π_FL ν_F σ_F eMin c₁ c₂ : ℝ}
    {f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : IsMeanFieldGCBOSolution kind E α π_LF π_FL ν_F ν_F σ_F f₀ f₁)
    (hE_diff2 : ContDiff ℝ 2 E) (hE_low : ∀ x, eMin ≤ E x)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hE_grad : ∀ x, ‖fderiv ℝ E x‖ ≤ c₁)
    (hE_hess : ∀ x, ‖fderiv ℝ (fderiv ℝ E) x‖ ≤ c₂) :
    HasGibbsPartitionWeakEvolution kind E α π_LF π_FL ν_F σ_F f₀ f₁ := by
  intro t ht
  dsimp only
  set ρ₁ := stationaryLeaderFraction π_LF π_FL
  set M₁ := normFirstMoment ρ₁ (f₁ t)
  set xHat := weightedConsensusPoint E α (totalDensity (f₀ t) (f₁ t))
  let col : Fin d → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := diffCol kind xHat
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.exp (-α * E x)
  let B₀ : ℝ := Real.exp (-α * eMin)
  let C₁ : ℝ := |α| * B₀ * c₁
  have hB₀ : 0 ≤ B₀ := (Real.exp_pos _).le
  have hC₁ : 0 ≤ C₁ := by positivity
  have hφ_c2 : ContDiff ℝ 2 φ := (contDiff_const.mul hE_diff2).exp
  have hφ_le (x : EuclideanSpace ℝ (Fin d)) : φ x ≤ B₀ :=
    Real.exp_le_exp.mpr (by nlinarith [hsol.α_pos, hE_low x])
  have hφ0 (x : EuclideanSpace ℝ (Fin d)) : |φ x| ≤ B₀ * (1 + ‖x‖ ^ 2) := by
    rw [abs_of_pos (Real.exp_pos _)]
    exact (hφ_le x).trans (le_mul_of_one_le_right hB₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have hφ1 (x : EuclideanSpace ℝ (Fin d)) : ‖fderiv ℝ φ x‖ ≤ C₁ * (1 + ‖x‖ ^ 2) := by
    rw [fderiv_exp_neg_mul hE_diff2 α x, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_le x) (abs_nonneg α)) (hE_grad x)
      (norm_nonneg _) (by positivity)).trans
      (le_mul_of_one_le_right hC₁ (le_add_of_nonneg_right (sq_nonneg _)))
  obtain ⟨htr0, hdiff0, hgrad0, hd0⟩ := hasDerivWithinAt_integral_mul_f₀ hsol ht hφ_c2
    hB₀ hC₁ (by positivity) hφ0 hφ1
    (fderiv2_exp_neg_mul_norm_le hE_diff2 hsol.α_pos hE_low hE_grad hE_hess)
  obtain ⟨htr1, hgrad1, hd1⟩ :=
    hasDerivWithinAt_integral_mul_f₁ hsol ht hφ_c2 hB₀ hC₁ hφ0 hφ1
  have hnorm_t := hsol.normalized t ht
  have int_exp_grad {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      {g : EuclideanSpace ℝ (Fin d) → ℝ}
      (hg : Integrable (fun x ↦ fderiv ℝ φ x (v x) * g x) volume) :
      Integrable (fun x ↦ Real.exp (-α * E x) * fderiv ℝ E x (v x) * g x) volume := by
    rw [show (fun x ↦ Real.exp (-α * E x) * fderiv ℝ E x (v x) * g x) =
        fun x ↦ (-α⁻¹) * (fderiv ℝ φ x (v x) * g x) from funext fun x ↦ by
      rw [fderiv_exp_neg_mul hE_diff2 α x, smul_apply, smul_eq_mul]; field_simp [hsol.α_pos.ne']]
    exact hg.const_mul (-α⁻¹)
  have hint_hess_E : Integrable (fun x ↦ Real.exp (-α * E x) *
      (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x) volume := by
    have hE_c2 := (hE_diff2.fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous_fderiv (by norm_num)
    have hcol_cont (i : Fin d) : Continuous (col i) :=
      continuous_diffusionMatrix_mulVec kind xHat (EuclideanSpace.single i (1 : ℝ))
    have hcont : Continuous (fun x ↦ φ x *
        (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x) :=
      (hφ_c2.continuous.mul (continuous_finsetSum (Finset.univ : Finset (Fin d)) fun i _ ↦
        (hE_c2.clm_apply (hcol_cont i)).clm_apply (hcol_cont i))).mul
        (hsol.contDiff_f₀ t ht).continuous
    refine ((integrable_one_add_pow_f₀ hsol ht (k := 2) (by norm_num)).const_mul
        (B₀ * c₂ * diffusionDimFactor kind d * 4 * (1 + ‖xHat‖ ^ 2))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (hnorm_t.f₀_nonneg x)]
    have hsum_le : |∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)| ≤
        c₂ * (diffusionDimFactor kind d * ‖xHat - x‖ ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
        simpa only [mul_assoc] using (abs_fderiv2_apply_le x (col i x) (col i x)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hE_hess x)
            (norm_nonneg _)) (norm_nonneg _))).trans_eq ?_)
      simp_rw [← sq, ← Finset.mul_sum, col, diffCol, sum_basis_norm_sq_diffusionMatrix]
    have hsq : ‖xHat - x‖ ^ 2 ≤ 4 * (1 + ‖xHat‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      have hsub : ‖xHat - x‖ ^ 2 ≤ 2 * (‖xHat‖ ^ 2 + ‖x‖ ^ 2) := by
        have := norm_sub_le xHat x; nlinarith [norm_nonneg (xHat - x), sq_nonneg (‖xHat‖ - ‖x‖)]
      nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖xHat‖, mul_nonneg (sq_nonneg ‖xHat‖) (sq_nonneg ‖x‖)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (hφ_le x) (hsum_le.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (diffusionDimFactor_nonneg kind d))
        hc₂)) (abs_nonneg _) hB₀) (hnorm_t.f₀_nonneg x)).trans_eq (by ring)
  have hdiff_pt (x : EuclideanSpace ℝ (Fin d)) :
      f₀ t x * ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x) =
        (-α) * (Real.exp (-α * E x) *
            (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x) +
          α ^ 2 * (Real.exp (-α * E x) *
            (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x) := by
    have hf2 (i : Fin d) :
        fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x) =
          Real.exp (-α * E x) * (-α * fderiv ℝ (fderiv ℝ E) x (col i x) (col i x) +
            α ^ 2 * (fderiv ℝ E x (col i x)) ^ 2) := by
      simpa only [sq] using fderiv2_exp_neg_mul hE_diff2 α x (col i x) (col i x)
    simp_rw [hf2, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  have hint_grad2_E : Integrable (fun x ↦ Real.exp (-α * E x) *
      (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x) volume := by
    rw [show (fun x ↦ Real.exp (-α * E x) * (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) *
          f₀ t x) = fun x ↦ (α ^ 2)⁻¹ * (f₀ t x * ∑ i : Fin d,
            fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x) +
          α * (Real.exp (-α * E x) * (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) *
            f₀ t x)) from funext fun x ↦ by rw [hdiff_pt x]; field_simp [hsol.α_pos.ne']; ring]
    exact (hdiff0.add (hint_hess_E.const_mul α)).const_mul (α ^ 2)⁻¹
  refine ⟨int_exp_grad hgrad0, hint_hess_E, hint_grad2_E, int_exp_grad hgrad1, ?_⟩
  have hg_gibbs (s : ℝ) (hs : 0 ≤ s) :
      (∫ x, φ x * f₀ s x ∂volume) + ∫ x, φ x * f₁ s x ∂volume =
        gibbsPartition E α (totalDensity (f₀ s) (f₁ s)) := by
    have hns := hsol.normalized s hs
    have hi {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_c : Continuous g) (hg_nn : ∀ x, 0 ≤ g x)
        (hg_i : Integrable g volume) : Integrable (fun x ↦ φ x * g x) volume :=
      (hg_i.const_mul B₀).mono' (hφ_c2.continuous.mul hg_c).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg_nn x)]
          exact mul_le_mul_of_nonneg_right (hφ_le x) (hg_nn x))
    rw [gibbsPartition_def, show (fun x ↦ Real.exp (-α * E x) * totalDensity (f₀ s) (f₁ s) x) =
        fun x ↦ φ x * f₀ s x + φ x * f₁ s x from
      funext fun x ↦ by simp only [totalDensity_def, φ]; ring, integral_add
      (hi (hsol.contDiff_f₀ s hs).continuous hns.f₀_nonneg hns.integrable_f₀)
      (hi (hsol.contDiff_f₁ s hs).continuous hns.f₁_nonneg hns.integrable_f₁)]
  have hsum : HasDerivWithinAt (fun s ↦ gibbsPartition E α (totalDensity (f₀ s) (f₁ s)))
      _ (Ici 0) t :=
    (hd0.add hd1).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ by
        dsimp only [Pi.add_apply]; exact (hg_gibbs s hs).symm)
      (by dsimp only [Pi.add_apply]; exact (hg_gibbs t ht).symm)
  have htr_sum : (∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
      (∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) = 0 := by
    rw [← integral_add htr0 htr1, show (fun x ↦ φ x * (π_LF * f₁ t x - π_FL * f₀ t x) +
        φ x * (π_FL * f₀ t x - π_LF * f₁ t x)) = fun _ ↦ 0 from funext fun _ ↦ by ring,
      integral_zero]
  have hgrad_eq (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → ℝ) :
      ∫ x, fderiv ℝ φ x (v x) * g x ∂volume =
        (-α) * ∫ x, Real.exp (-α * E x) * fderiv ℝ E x (v x) * g x ∂volume := by
    rw [show (fun x ↦ fderiv ℝ φ x (v x) * g x) =
        fun x ↦ (-α) * (Real.exp (-α * E x) * fderiv ℝ E x (v x) * g x) from
      funext fun x ↦ by rw [fderiv_exp_neg_mul hE_diff2 α x, smul_apply, smul_eq_mul]; ring,
      integral_const_mul]
  have hdiff_eq : ∫ x, f₀ t x * ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x) ∂volume =
      (-α) * ∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, fderiv ℝ (fderiv ℝ E) x (col i x) (col i x)) * f₀ t x ∂volume +
        α ^ 2 * ∫ x, Real.exp (-α * E x) *
          (∑ i : Fin d, (fderiv ℝ E x (col i x)) ^ 2) * f₀ t x ∂volume := by
    rw [funext hdiff_pt, integral_add (hint_hess_E.const_mul (-α)) (hint_grad2_E.const_mul (α ^ 2)),
      integral_const_mul, integral_const_mul]
  refine hsum.congr_deriv ?_
  rw [show (∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
      (σ_F ^ 2 / 2) * ∫ x, f₀ t x * ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x)
        ∂volume +
      ν_F * ∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume +
      ((∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
        (ν_F / ρ₁) * ∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume) =
      ((∫ x, φ x * (π_LF * f₁ t x - π_FL * f₀ t x) ∂volume) +
        ∫ x, φ x * (π_FL * f₀ t x - π_LF * f₁ t x) ∂volume) +
      (σ_F ^ 2 / 2) * ∫ x, f₀ t x * ∑ i : Fin d, fderiv ℝ (fderiv ℝ φ) x (col i x) (col i x)
        ∂volume +
      ν_F * ∫ x, fderiv ℝ φ x (M₁ - x) * f₀ t x ∂volume +
      (ν_F / ρ₁) * ∫ x, fderiv ℝ φ x (xHat - x) * f₁ t x ∂volume by ring,
    htr_sum, hdiff_eq, hgrad_eq (fun x ↦ M₁ - x) (f₀ t), hgrad_eq (fun x ↦ xHat - x) (f₁ t)]
  dsimp only [col, diffCol]; simp only [neg_mul]; ring

end Papers.arxiv_2306_09199
