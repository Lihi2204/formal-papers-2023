module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gary Froyland, Dimitrios Giannakis, Edoardo
   Luna, Joanna Slawinska, "Revealing trends and persistent cycles of non-autonomous systems
   with operator-theoretic techniques: Applications to past and present climate dynamics",
   arXiv:2308.04045 (v1), https://arxiv.org/abs/2308.04045. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_04045.NonautonomousModels

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Time-Delay Embedding Geometry and Frequency-Switching Ellipses

This module formalizes Takens time-delay embeddings, quarter-period delay embeddings of Models M
and A, and the three-dimensional delay-embedding geometry of planar harmonic oscillations from
`arXiv:2308.04045v1`: the parametric curve $\gamma_\beta$, its linear lift $\Phi_\beta$, the planes
$p_\beta$, the singular-value spectrum of $\Phi_\beta$, the non-degenerate ellipse versus
degenerate segment dichotomy, pairwise disjointness for $\beta \in [0, \pi / 2]$, circle and area
optimality at $\beta = \pi / 3$, and disjointness of sampled harmonic bursts.

## Main declarations

* Time-delay embeddings: `delayEmbed`, `forwardDelayEmbed`, `delayEmbed_eq_forwardDelayEmbed_rev`,
  `delayEmbed_succ_add_lag`.
* Models M & A quarter-period delay embeddings: `modelMDelay2`, `not_injective_modelMDelay2`,
  `modelMDelay3`, `injective_modelMDelay3`, `modelADelay2`, `injOn_modelADelay2`,
  `image_modelADelay2_zero_Icc`.
* Curve and plane geometry: `gammaCurve`, `phiMap`, `gammaCurve_eq_phiMap`, `ellipsePlane`,
  `pivotAxis`, `orthAxisVec`, `range_phiMap_eq_ellipsePlane`, `inf_ellipsePlane_eq_span_pivotAxis`.
* Singular values and ellipse dichotomy: `sigmaOne`, `sigmaTwo`, `singularValues_phiMap_zero`,
  `singularValues_phiMap_one`, `singularValues_phiMap_prod`, `phiMap_injective_iff_sin_ne_zero`,
  `sphereHomeomorphRangeGamma`, `injOn_gammaCurve_Ico`, `ellipsePlaneOrthonormalBasis`,
  `gammaCurve_ellipse_equation`, `mem_range_gammaCurve_iff_ellipse_eq`, `range_gammaCurve_zero`,
  `not_injOn_gammaCurve_zero`.
* Disjointness, $\pi/3$ optimality, and bursts: `disjoint_range_gammaCurve_of_Icc`, `ellipseArea`,
  `sigmaOne_eq_sigmaTwo_iff_of_mem_Icc`, `singularValues_phiMap_zero_eq_one_iff_of_mem_Icc`,
  `singularValues_phiMap_prod_lt_of_mem_Icc_ne`, `norm_gammaCurve_pi_div_three`,
  `range_gammaCurve_pi_div_three_eq_sphere_inter_plane`, `ellipseArea_le_three_halves_pi`,
  `ellipseArea_lt_of_mem_Icc_ne`, `sampledBurst_eq_gammaCurve`, `disjoint_sampledBursts_of_Ioc`.

## Source correspondence (`main.tex`)

* Results ("Time-delay embedding" & "Transfer and Koopman operator computation"): `delayEmbed`,
  `forwardDelayEmbed`.
* Results ("Delay embedding with a drift in the mean and amplitude: Models M & A", lines 188–193):
  `modelMDelay2`, `not_injective_modelMDelay2`, `modelMDelay3`, `injective_modelMDelay3`,
  `modelADelay2`, `injOn_modelADelay2`, `image_modelADelay2_zero_Icc`.
* Results (`\label{gamma}`, `\label{ellipselem}`): `gammaCurve`, `phiMap`, `injOn_gammaCurve_Ico`,
  `disjoint_range_gammaCurve_of_Icc`, `norm_gammaCurve_pi_div_three`,
  `ellipseArea_le_three_halves_pi`, `ellipseArea_lt_of_mem_Icc_ne`, `disjoint_sampledBursts_of_Ioc`.
* Methods ("Proof of Lemma \ref{ellipselem}"): `ellipsePlane`, `pivotAxis`, `orthAxisVec`,
  `inf_ellipsePlane_eq_span_pivotAxis`, `sigmaOne`, `sigmaTwo`, `singularValues_phiMap_zero`,
  `singularValues_phiMap_one`, `singularValues_phiMap_zero_eq_one_iff_of_mem_Icc`,
  `singularValues_phiMap_prod_lt_of_mem_Icc_ne`, `range_gammaCurve_zero`,
  `not_injOn_gammaCurve_zero`.
-/

public section

open Module Real Set InnerProductSpace

namespace Papers.arxiv_2308_04045

private lemma mat3_zero (a b c : ℝ) : ![a, b, c] 0 = a := rfl
private lemma mat3_one (a b c : ℝ) : ![a, b, c] 1 = b := rfl
private lemma mat3_two (a b c : ℝ) : ![a, b, c] 2 = c := rfl

private lemma fin3_ext_iff {u v : EuclideanSpace ℝ (Fin 3)} :
    u = v ↔ u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl, rfl⟩, fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

/-! ### General time-delay embeddings -/

/-- Backward Takens time-delay embedding of `h : ℕ → ℝ^d` with lag `ℓ` and `Q` coordinates at
time `t`: `(h_t, h_{t-ℓ}, ..., h_{t-(Q-1)ℓ})`. -/
@[expose] def delayEmbed {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d)) (ℓ t : ℕ) :
    Fin Q → EuclideanSpace ℝ (Fin d) := fun k ↦ h (t - k.1 * ℓ)

/-- Forward time-delay embedding of `h : ℕ → ℝ^d` with lag `ℓ` and `Q` coordinates at time `t`:
`(h_t, h_{t+ℓ}, ..., h_{t+(Q-1)ℓ})`. -/
@[expose] def forwardDelayEmbed {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d)) (ℓ t : ℕ) :
    Fin Q → EuclideanSpace ℝ (Fin d) := fun k ↦ h (t + k.1 * ℓ)

@[simp] theorem delayEmbed_apply {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d)) (ℓ t : ℕ)
    (k : Fin Q) : delayEmbed h ℓ t k = h (t - k.1 * ℓ) := rfl

@[simp] theorem forwardDelayEmbed_apply {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d)) (ℓ t : ℕ)
    (k : Fin Q) : forwardDelayEmbed h ℓ t k = h (t + k.1 * ℓ) := rfl

private lemma delayEmbed_index_le_of_mul_le {Q ℓ t : ℕ} (ht : Q * ℓ ≤ t) (k : Fin Q) :
    k.1 * ℓ ≤ t :=
  (Nat.mul_le_mul_right ℓ k.isLt.le).trans ht

/-- Under `Q * ℓ ≤ t`, `delayEmbed` at `t` equals `forwardDelayEmbed` from `t - (Q - 1) * ℓ` in
reversed coordinate order. -/
theorem delayEmbed_eq_forwardDelayEmbed_rev {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d))
    {ℓ t : ℕ} (ht : Q * ℓ ≤ t) (k : Fin Q) :
    delayEmbed h ℓ t k = forwardDelayEmbed h ℓ (t - (Q - 1) * ℓ) (Fin.rev k) := by
  have hk : k.1 + 1 ≤ Q := k.isLt
  have hq : (Q - 1) * ℓ ≤ t := (Nat.mul_le_mul_right ℓ (Nat.sub_le Q 1)).trans ht
  have hsum : (Q - (k.1 + 1)) * ℓ + k.1 * ℓ = (Q - 1) * ℓ := by
    rw [← Nat.add_mul]; congr 1; omega
  have hidx : t - k.1 * ℓ = t - (Q - 1) * ℓ + (Fin.rev k).1 * ℓ := by
    rw [Fin.val_rev]; apply Nat.add_right_cancel (m := k.1 * ℓ)
    rw [Nat.sub_add_cancel (delayEmbed_index_le_of_mul_le ht k), add_assoc, hsum,
      Nat.sub_add_cancel hq]
  simp [hidx]

/-- Under `Q * ℓ ≤ t`, shifting time forward by one lag preserves non-underflow at `k.succ`
and shifts backward delay coordinates by one index. -/
theorem delayEmbed_succ_add_lag {d Q : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin d)) {ℓ t : ℕ}
    (ht : Q * ℓ ≤ t) (k : Fin Q) :
    k.succ.1 * ℓ ≤ t + ℓ ∧
      delayEmbed (Q := Q + 1) h ℓ (t + ℓ) k.succ = delayEmbed h ℓ t k := by
  refine ⟨?_, ?_⟩
  · rw [Fin.val_succ, Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (delayEmbed_index_le_of_mul_le ht k) ℓ
  · simp only [delayEmbed_apply, Fin.val_succ, Nat.add_mul, one_mul]; rw [Nat.add_sub_add_right]

/-! ### Parametric curve $\gamma_\beta$ and linear map $\Phi_\beta$ -/

/-- Three-dimensional delay-embedded unit circle curve
$\gamma_\beta(\theta) = (\cos \theta, \cos(\theta + \beta), \cos(\theta + 2\beta))$. -/
@[expose] noncomputable def gammaCurve (β θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos θ, Real.cos (θ + β), Real.cos (θ + 2 * β)]

/-- Linear map $\Phi_\beta : \mathbb{R}^2 \to \mathbb{R}^3$ sending
$(x, y) \mapsto (x, \cos\beta\, x - \sin\beta\, y, \cos(2\beta)\, x - \sin(2\beta)\, y)$. -/
@[expose] noncomputable def phiMap (β : ℝ) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun v := !₂[v 0, Real.cos β * v 0 - Real.sin β * v 1,
    Real.cos (2 * β) * v 0 - Real.sin (2 * β) * v 1]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp <;> ring

@[simp] theorem gammaCurve_apply_zero (β θ : ℝ) : gammaCurve β θ 0 = Real.cos θ := rfl
@[simp] theorem gammaCurve_apply_one (β θ : ℝ) : gammaCurve β θ 1 = Real.cos (θ + β) := rfl
@[simp] theorem gammaCurve_apply_two (β θ : ℝ) : gammaCurve β θ 2 = Real.cos (θ + 2 * β) := rfl
theorem phiMap_apply (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    phiMap β v = !₂[v 0, Real.cos β * v 0 - Real.sin β * v 1,
      Real.cos (2 * β) * v 0 - Real.sin (2 * β) * v 1] := rfl
@[simp] theorem phiMap_apply_zero (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : phiMap β v 0 = v 0 := rfl
@[simp] theorem phiMap_apply_one (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    phiMap β v 1 = Real.cos β * v 0 - Real.sin β * v 1 := rfl
@[simp] theorem phiMap_apply_two (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    phiMap β v 2 = Real.cos (2 * β) * v 0 - Real.sin (2 * β) * v 1 := rfl

/-- Factorization $\gamma_\beta(\theta) = \Phi_\beta(\cos \theta, \sin \theta)$. -/
theorem gammaCurve_eq_phiMap (β θ : ℝ) :
    gammaCurve β θ = phiMap β !₂[Real.cos θ, Real.sin θ] := by
  ext i; fin_cases i <;> simp [Real.cos_add] <;> ring

/-- $\gamma_\beta$ is $2\pi$-periodic in $\theta$. -/
theorem gammaCurve_periodic (β : ℝ) : Function.Periodic (gammaCurve β) (2 * Real.pi) := by
  intro θ; ext i; fin_cases i <;>
    simp [show θ + 2 * Real.pi + β = θ + β + 2 * Real.pi by ring,
      show θ + 2 * Real.pi + 2 * β = θ + 2 * β + 2 * Real.pi by ring]

private lemma norm_cos_sin_vec (θ : ℝ) :
    ‖(!₂[Real.cos θ, Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two]
  simp [Real.cos_sq_add_sin_sq]

private lemma exists_mem_Ico_cos_sin_eq {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), v = !₂[Real.cos θ, Real.sin θ] := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hv
  let z : ℂ := ⟨v 0, v 1⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simpa [z, sq] using hv
  have hcos : Real.cos z.arg = v 0 := by simpa [z, hz] using Complex.norm_mul_cos_arg z
  have hsin : Real.sin z.arg = v 1 := by simpa [z, hz] using Complex.norm_mul_sin_arg z
  have harg := Complex.arg_mem_Ioc z
  by_cases h0 : 0 ≤ z.arg
  · exact ⟨z.arg, ⟨h0, lt_of_le_of_lt harg.2 (by linarith [Real.pi_pos])⟩,
      by ext i; fin_cases i <;> simp [hcos, hsin]⟩
  · exact ⟨z.arg + 2 * Real.pi, ⟨by linarith [harg.1], by linarith [not_le.mp h0]⟩,
      by ext i; fin_cases i <;> simp [hcos, hsin]⟩

/-- The image of $\gamma_\beta$ on $[0, 2\pi)$ equals its full range. -/
theorem image_gammaCurve_Ico_eq_range (β : ℝ) :
    gammaCurve β '' Set.Ico 0 (2 * Real.pi) = Set.range (gammaCurve β) := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨θ, rfl⟩
  obtain ⟨θ', hθ', hv⟩ := exists_mem_Ico_cos_sin_eq (show !₂[Real.cos θ, Real.sin θ] ∈
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 by simp [norm_cos_sin_vec])
  exact ⟨θ', hθ', by rw [gammaCurve_eq_phiMap, gammaCurve_eq_phiMap, ← hv]⟩

/-- The image of $\gamma_\beta$ equals the image of the unit circle in $\mathbb{R}^2$ under
$\Phi_\beta$. -/
theorem range_gammaCurve_eq_image_sphere (β : ℝ) :
    Set.range (gammaCurve β) = (phiMap β) '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext p
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨!₂[Real.cos θ, Real.sin θ], by simp [norm_cos_sin_vec],
      hθ ▸ (gammaCurve_eq_phiMap β θ).symm⟩, fun ⟨v, hv, h⟩ ↦ ?_⟩
  obtain ⟨θ, _, rfl⟩ := exists_mem_Ico_cos_sin_eq hv; exact ⟨θ, h ▸ gammaCurve_eq_phiMap β θ⟩

/-! ### Quarter-period delay embeddings of Models M and A -/

section ModelsMAndADelay

private lemma exists_mem_Ico_coe_eq (θ : AddCircle (2 * Real.pi)) :
    ∃ u ∈ Set.Ico 0 (2 * Real.pi), (u : AddCircle (2 * Real.pi)) = θ := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  have hpos : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hle : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ hpos).mp (Int.floor_le _)
  have hlt : t < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one (t / (2 * Real.pi)))
  refine ⟨t - (k : ℝ) * (2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
  rw [show (k : ℝ) * (2 * Real.pi) = k • (2 * Real.pi) by rw [zsmul_eq_mul],
    AddCircle.coe_sub, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, sub_zero]

private lemma cosCircle_add_pi_eq_neg (θ : AddCircle (2 * Real.pi)) :
    cosCircle (θ + (Real.pi : AddCircle (2 * Real.pi))) = -cosCircle θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H u =>
    rw [← AddCircle.coe_add, cosCircle_coe, cosCircle_coe, Real.cos_add, Real.cos_pi, Real.sin_pi]
    ring

private lemma cosCircle_sq_add_quarter_sq (θ : AddCircle (2 * Real.pi)) :
    cosCircle θ ^ 2 + cosCircle (θ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) ^ 2 = 1 := by
  induction θ using QuotientAddGroup.induction_on with
  | H u =>
    rw [← AddCircle.coe_add, cosCircle_coe, cosCircle_coe, Real.cos_add, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination Real.cos_sq_add_sin_sq u

private lemma eq_of_cosCircle_and_quarter_eq {θ₁ θ₂ : AddCircle (2 * Real.pi)}
    (hc : cosCircle θ₁ = cosCircle θ₂)
    (hs : cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))) :
    θ₁ = θ₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := exists_mem_Ico_coe_eq θ₁
  obtain ⟨u₂, hu₂, rfl⟩ := exists_mem_Ico_coe_eq θ₂
  rw [cosCircle_coe, cosCircle_coe] at hc
  rw [← AddCircle.coe_add, ← AddCircle.coe_add, cosCircle_coe, cosCircle_coe,
    Real.cos_add, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two] at hs
  have hsin : Real.sin u₁ = Real.sin u₂ := by linarith
  have hexp : Circle.exp u₁ = Circle.exp u₂ := by
    apply Subtype.ext
    rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      hc, hsin]
  rw [Circle.exp_injOn_Ico (by linarith) hu₁ hu₂ hexp]

/-- Two-dimensional quarter-period delay embedding of Model M with step drift `Δ`:
`(x, θ) ↦ (h(x, θ), h(x + Δ, θ + π/2))`. -/
noncomputable def modelMDelay2 (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[modelMObs p, modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))]

lemma modelMDelay2_def (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay2 Δ p = !₂[modelMObs p,
      modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))] := by rfl

@[simp] lemma modelMDelay2_apply_zero (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay2 Δ p 0 = modelMObs p := by rfl

@[simp] lemma modelMDelay2_apply_one (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay2 Δ p 1 =
      modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by rfl

/-- Two embedding dimensions are insufficient for Model M: for any step drift `Δ`, `modelMDelay2 Δ`
is non-injective on `ℝ × AddCircle (2π)` (witnessed by `(0, 0)` and `(1, π/2)`). -/
theorem not_injective_modelMDelay2 (Δ : ℝ) : ¬ Function.Injective (modelMDelay2 Δ) := by
  intro hinj
  let p₁ : ℝ × AddCircle (2 * Real.pi) := (0, 0)
  let p₂ : ℝ × AddCircle (2 * Real.pi) := (1, ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))
  have heq : modelMDelay2 Δ p₁ = modelMDelay2 Δ p₂ := by
    ext i; fin_cases i
    · simp [p₁, p₂]
    · simp only [Fin.mk_one, modelMDelay2_apply_one, modelMObs_apply, p₁, p₂, zero_add,
        ← AddCircle.coe_add, cosCircle_coe, Real.cos_pi_div_two]
      rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring, Real.cos_pi]; ring
  have h01 : (0 : ℝ) = 1 := congr_arg Prod.fst (hinj heq)
  norm_num at h01

/-- Three-dimensional quarter-period delay embedding of Model M with step drift `Δ`:
`(x, θ) ↦ (h(x, θ), h(x + Δ, θ + π/2), h(x + 2Δ, θ + π))`. -/
noncomputable def modelMDelay3 (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[modelMObs p,
    modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))),
    modelMObs (p.1 + 2 * Δ, p.2 + (Real.pi : AddCircle (2 * Real.pi)))]

lemma modelMDelay3_def (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay3 Δ p = !₂[modelMObs p,
      modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))),
      modelMObs (p.1 + 2 * Δ, p.2 + (Real.pi : AddCircle (2 * Real.pi)))] := by rfl

@[simp] lemma modelMDelay3_apply_zero (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay3 Δ p 0 = modelMObs p := by rfl

@[simp] lemma modelMDelay3_apply_one (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay3 Δ p 1 =
      modelMObs (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by rfl

@[simp] lemma modelMDelay3_apply_two (Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelMDelay3 Δ p 2 =
      modelMObs (p.1 + 2 * Δ, p.2 + (Real.pi : AddCircle (2 * Real.pi))) := by rfl

/-- Three embedding dimensions uniquely recover the cylinder state `(x, θ)` of Model M:
`modelMDelay3 Δ` is injective on `ℝ × AddCircle (2π)` for every step drift `Δ`. -/
theorem injective_modelMDelay3 (Δ : ℝ) : Function.Injective (modelMDelay3 Δ) := by
  rintro ⟨x₁, θ₁⟩ ⟨x₂, θ₂⟩ heq
  have h0 : x₁ + cosCircle θ₁ = x₂ + cosCircle θ₂ := by
    simpa [modelMObs_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  have h1 : x₁ + Δ + cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      x₂ + Δ + cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
    simpa [modelMObs_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have h2 : x₁ + 2 * Δ - cosCircle θ₁ = x₂ + 2 * Δ - cosCircle θ₂ := by
    have h2' := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [modelMDelay3_apply_two, modelMObs_apply, cosCircle_add_pi_eq_neg] at h2'
    linarith
  have hx : x₁ = x₂ := by linarith
  have hc : cosCircle θ₁ = cosCircle θ₂ := by linarith
  have hs : cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by linarith
  exact Prod.ext hx (eq_of_cosCircle_and_quarter_eq hc hs)

/-- Two-dimensional quarter-period delay embedding of Model A with base amplitude `a` and step
drift `Δ`: `(x, θ) ↦ (h_a(x, θ), h_a(x + Δ, θ + π/2))`. -/
noncomputable def modelADelay2 (a Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[modelAObs a p, modelAObs a (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))]

lemma modelADelay2_def (a Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelADelay2 a Δ p = !₂[modelAObs a p,
      modelAObs a (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)))] := by rfl

@[simp] lemma modelADelay2_apply_zero (a Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelADelay2 a Δ p 0 = modelAObs a p := by rfl

@[simp] lemma modelADelay2_apply_one (a Δ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    modelADelay2 a Δ p 1 =
      modelAObs a (p.1 + Δ, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by rfl

private lemma radius_le_of_modelADelay2_eq {Δ r₁ r₂ c₁ s₁ c₂ s₂ : ℝ}
    (hΔ : 0 ≤ Δ) (hr₁ : 0 < r₁) (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (h0 : r₁ * c₁ = r₂ * c₂) (h1 : (r₁ + Δ) * s₁ = (r₂ + Δ) * s₂) :
    r₂ ≤ r₁ := by
  by_contra hlt
  push Not at hlt
  have hsq0 : r₁ ^ 2 * c₁ ^ 2 = r₂ ^ 2 * c₂ ^ 2 := by linear_combination (r₁ * c₁ + r₂ * c₂) * h0
  have hsq1 : (r₁ + Δ) ^ 2 * s₁ ^ 2 = (r₂ + Δ) ^ 2 * s₂ ^ 2 := by
    linear_combination ((r₁ + Δ) * s₁ + (r₂ + Δ) * s₂) * h1
  have hdiff : (r₁ + Δ) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) * c₂ ^ 2 +
      r₁ ^ 2 * ((r₂ + Δ) ^ 2 - (r₁ + Δ) ^ 2) * s₂ ^ 2 = 0 := by
    linear_combination (r₁ + Δ) ^ 2 * r₁ ^ 2 * (hu₁.trans hu₂.symm) -
      (r₁ + Δ) ^ 2 * hsq0 - r₁ ^ 2 * hsq1
  have hd1 : 0 < (r₁ + Δ) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
  have hd2 : 0 < r₁ ^ 2 * ((r₂ + Δ) ^ 2 - (r₁ + Δ) ^ 2) :=
    mul_pos (sq_pos_of_pos hr₁) (by nlinarith)
  rcases eq_or_lt_of_le (sq_nonneg c₂) with hc₂ | hc₂
  · have hs₂ : s₂ ^ 2 = 1 := by linarith [hu₂, hc₂]
    rw [← hc₂, hs₂, mul_zero, zero_add, mul_one] at hdiff
    linarith
  · have hpos1 : 0 < (r₁ + Δ) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) * c₂ ^ 2 := mul_pos hd1 hc₂
    have hnn2 : 0 ≤ r₁ ^ 2 * ((r₂ + Δ) ^ 2 - (r₁ + Δ) ^ 2) * s₂ ^ 2 :=
      mul_nonneg hd2.le (sq_nonneg s₂)
    linarith

/-- Two embedding dimensions suffice for Model A on the positive-amplitude cylinder
`{p | 0 < a + p.1}` for any nonnegative step drift `Δ ≥ 0`. -/
theorem injOn_modelADelay2 {a Δ : ℝ} (hΔ : 0 ≤ Δ) :
    Set.InjOn (modelADelay2 a Δ) {p : ℝ × AddCircle (2 * Real.pi) | 0 < a + p.1} := by
  rintro ⟨x₁, θ₁⟩ hx₁ ⟨x₂, θ₂⟩ hx₂ heq
  dsimp only [Set.mem_ofPred_eq] at hx₁ hx₂
  have h0 : (a + x₁) * cosCircle θ₁ = (a + x₂) * cosCircle θ₂ := by
    simpa [modelAObs_apply] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 : (a + x₁ + Δ) * cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      (a + x₂ + Δ) * cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
    simpa [modelAObs_apply, add_assoc] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  have hr₁₂ := radius_le_of_modelADelay2_eq hΔ hx₁ (cosCircle_sq_add_quarter_sq θ₁)
    (cosCircle_sq_add_quarter_sq θ₂) h0 h1
  have hr₂₁ := radius_le_of_modelADelay2_eq hΔ hx₂ (cosCircle_sq_add_quarter_sq θ₂)
    (cosCircle_sq_add_quarter_sq θ₁) h0.symm h1.symm
  have hx : x₁ = x₂ := by linarith
  subst hx
  have hc : cosCircle θ₁ = cosCircle θ₂ := mul_left_cancel₀ hx₁.ne' h0
  have hs : cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) :=
    mul_left_cancel₀ (by linarith) h1
  exact Prod.ext rfl (eq_of_cosCircle_and_quarter_eq hc hs)

/-- At zero step drift `Δ = 0`, the 2D quarter-period delay embedding of Model A maps the bounded
cylinder `Icc x₁ x₂ × AddCircle (2π)` (`0 < a + x₁`) onto the planar annulus
`{v ∈ ℝ² | a + x₁ ≤ ‖v‖ ≤ a + x₂}`. -/
theorem image_modelADelay2_zero_Icc {a x₁ x₂ : ℝ} (hx₁ : 0 < a + x₁) :
    modelADelay2 a 0 '' (Set.Icc x₁ x₂ ×ˢ Set.univ) =
      {v : EuclideanSpace ℝ (Fin 2) | a + x₁ ≤ ‖v‖ ∧ ‖v‖ ≤ a + x₂} := by
  ext v; simp only [Set.mem_image, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true,
    Set.mem_ofPred_eq, Prod.exists]
  constructor
  · rintro ⟨x, θ, ⟨hx_lo, hx_hi⟩, rfl⟩
    have hr : 0 < a + x := by linarith
    have hnorm : ‖modelADelay2 a 0 (x, θ)‖ = a + x := by
      rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
        modelADelay2_apply_zero, modelADelay2_apply_one, add_zero, modelAObs_apply, modelAObs_apply]
      linear_combination (a + x) ^ 2 * cosCircle_sq_add_quarter_sq θ
    rw [hnorm]; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le hx₁ hlo
    have hunit : (‖v‖⁻¹ • !₂[v 0, -v 1] : EuclideanSpace ℝ (Fin 2)) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hv_pos, ← sq_eq_sq₀ (mul_nonneg (inv_nonneg.mpr hv_pos.le) (norm_nonneg _))
          zero_le_one, one_pow, mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]
      rw [← Fin.sum_univ_two (fun i ↦ v i ^ 2), ← EuclideanSpace.real_norm_sq_eq, inv_pow,
        inv_mul_cancel₀ (sq_pos_of_pos hv_pos).ne']
    obtain ⟨θ, _, hθ⟩ := exists_mem_Ico_cos_sin_eq hunit
    have hc : Real.cos θ = ‖v‖⁻¹ * v 0 :=
      (congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hθ).symm
    have hs : Real.sin θ = -(‖v‖⁻¹ * v 1) := by
      simpa using (congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hθ).symm
    refine ⟨‖v‖ - a, (θ : AddCircle (2 * Real.pi)), ⟨by linarith, by linarith⟩, ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, modelADelay2_apply_zero, modelAObs_apply, add_sub_cancel,
        cosCircle_coe, hc]
      exact mul_inv_cancel_left₀ hv_pos.ne' (v 0)
    · simp only [Fin.mk_one, modelADelay2_apply_one, add_zero, modelAObs_apply, add_sub_cancel,
        ← AddCircle.coe_add, cosCircle_coe, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two,
        hs]
      linear_combination v 1 * mul_inv_cancel₀ hv_pos.ne'

end ModelsMAndADelay

/-! ### Planes $p_\beta$ and orthogonal geometry -/

/-- First spanning vector $[1, \cos\beta, \cos(2\beta)]$ of $p_\beta$. -/
@[expose] noncomputable def planeSpanVec₁ (β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 : ℝ), Real.cos β, Real.cos (2 * β)]

/-- Second spanning vector $[0, -\sin\beta, -\sin(2\beta)]$ of $p_\beta$. -/
@[expose] noncomputable def planeSpanVec₂ (β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(0 : ℝ), -Real.sin β, -Real.sin (2 * β)]

/-- Two-dimensional plane $p_\beta = \mathrm{span}\{[1,\cos\beta,\cos(2\beta)],
[0,-\sin\beta,-\sin(2\beta)]\}$. -/
@[expose] noncomputable def ellipsePlane (β : ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {planeSpanVec₁ β, planeSpanVec₂ β}

/-- Fixed pivot axis $[1, 0, -1]$ common to all planes $p_\beta$ with $\sin\beta \neq 0$. -/
@[expose] def pivotAxis : EuclideanSpace ℝ (Fin 3) := !₂[(1 : ℝ), 0, -1]

/-- Orthogonal axis vector $[\sin(2\beta), 2\sin\beta, \sin(2\beta)]$ in $p_\beta$. -/
@[expose] noncomputable def orthAxisVec (β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sin (2 * β), 2 * Real.sin β, Real.sin (2 * β)]

@[simp] theorem planeSpanVec₁_apply_zero (β : ℝ) : planeSpanVec₁ β 0 = 1 := rfl
@[simp] theorem planeSpanVec₁_apply_one (β : ℝ) : planeSpanVec₁ β 1 = Real.cos β := rfl
@[simp] theorem planeSpanVec₁_apply_two (β : ℝ) : planeSpanVec₁ β 2 = Real.cos (2 * β) := rfl
@[simp] theorem planeSpanVec₂_apply_zero (β : ℝ) : planeSpanVec₂ β 0 = 0 := rfl
@[simp] theorem planeSpanVec₂_apply_one (β : ℝ) : planeSpanVec₂ β 1 = -Real.sin β := rfl
@[simp] theorem planeSpanVec₂_apply_two (β : ℝ) : planeSpanVec₂ β 2 = -Real.sin (2 * β) := rfl
@[simp] theorem pivotAxis_apply_zero : pivotAxis 0 = 1 := rfl
@[simp] theorem pivotAxis_apply_one : pivotAxis 1 = 0 := rfl
@[simp] theorem pivotAxis_apply_two : pivotAxis 2 = -1 := rfl
@[simp] theorem orthAxisVec_apply_zero (β : ℝ) : orthAxisVec β 0 = Real.sin (2 * β) := rfl
@[simp] theorem orthAxisVec_apply_one (β : ℝ) : orthAxisVec β 1 = 2 * Real.sin β := rfl
@[simp] theorem orthAxisVec_apply_two (β : ℝ) : orthAxisVec β 2 = Real.sin (2 * β) := rfl

/-- The range of $\Phi_\beta$ equals $p_\beta$. -/
theorem range_phiMap_eq_ellipsePlane (β : ℝ) :
    LinearMap.range (phiMap β) = ellipsePlane β := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨v, rfl⟩
    rw [show phiMap β v = v 0 • planeSpanVec₁ β + v 1 • planeSpanVec₂ β by
      ext i; fin_cases i <;> simp <;> ring]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rintro x (rfl | rfl)
    · exact ⟨!₂[1, 0], by ext i; fin_cases i <;> simp⟩
    · exact ⟨!₂[0, 1], by ext i; fin_cases i <;> simp⟩

/-- Every point $\gamma_\beta(\theta)$ lies in $p_\beta$. -/
theorem gammaCurve_mem_ellipsePlane (β θ : ℝ) : gammaCurve β θ ∈ ellipsePlane β := by
  rw [gammaCurve_eq_phiMap, ← range_phiMap_eq_ellipsePlane]; exact LinearMap.mem_range_self _ _

private lemma phiMap_svdVec₀ (β : ℝ) :
    phiMap β !₂[Real.sin β, Real.cos β] = Real.sin β • pivotAxis := by
  ext i; fin_cases i <;> simp [Real.sin_two_mul, Real.cos_two_mul] <;> ring

private lemma phiMap_svdVec₁ (β : ℝ) :
    phiMap β !₂[Real.cos β, -Real.sin β] = !₂[Real.cos β, 1, Real.cos β] := by
  ext i; fin_cases i <;> simp [Real.sin_two_mul, Real.cos_two_mul]
  · linear_combination Real.sin_sq_add_cos_sq β
  · linear_combination 2 * Real.cos β * Real.sin_sq_add_cos_sq β

/-- When $\sin\beta \neq 0$, $[1, 0, -1] \in p_\beta$. -/
theorem pivotAxis_mem_ellipsePlane {β : ℝ} (hβ : Real.sin β ≠ 0) :
    pivotAxis ∈ ellipsePlane β := by
  rw [← range_phiMap_eq_ellipsePlane]
  refine ⟨(Real.sin β)⁻¹ • !₂[Real.sin β, Real.cos β], ?_⟩
  rw [map_smul, phiMap_svdVec₀, smul_smul, inv_mul_cancel₀ hβ, one_smul]

/-- $[\sin(2\beta), 2\sin\beta, \sin(2\beta)] \in p_\beta$. -/
theorem orthAxisVec_mem_ellipsePlane (β : ℝ) : orthAxisVec β ∈ ellipsePlane β := by
  rw [← range_phiMap_eq_ellipsePlane]
  refine ⟨(2 * Real.sin β) • !₂[Real.cos β, -Real.sin β], ?_⟩
  rw [map_smul, phiMap_svdVec₁]; ext i; fin_cases i <;> simp [Real.sin_two_mul]

/-- $[1, 0, -1]$ and $[\sin(2\beta), 2\sin\beta, \sin(2\beta)]$ are orthogonal. -/
theorem inner_pivotAxis_orthAxisVec_eq_zero (β : ℝ) :
    inner ℝ pivotAxis (orthAxisVec β) = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]

private lemma vec2_svd_decomp (β : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    v = (v 0 * Real.sin β + v 1 * Real.cos β) • !₂[Real.sin β, Real.cos β] +
      (v 0 * Real.cos β - v 1 * Real.sin β) • !₂[Real.cos β, -Real.sin β] := by
  ext i; fin_cases i <;> simp
  · linear_combination v 0 * (Real.sin_sq_add_cos_sq β).symm
  · linear_combination v 1 * (Real.sin_sq_add_cos_sq β).symm

/-- When $\sin\beta \neq 0$, $p_\beta = \mathrm{span}\{[1, 0, -1],
[\sin(2\beta), 2\sin\beta, \sin(2\beta)]\}$. -/
theorem ellipsePlane_eq_span_pivotAxis_orthAxisVec {β : ℝ} (hβ : Real.sin β ≠ 0) :
    ellipsePlane β = Submodule.span ℝ {pivotAxis, orthAxisVec β} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [← range_phiMap_eq_ellipsePlane]
    rintro _ ⟨v, rfl⟩
    have h1 : pivotAxis ∈ Submodule.span ℝ {pivotAxis, orthAxisVec β} :=
      Submodule.subset_span (by simp)
    have h2 : !₂[Real.cos β, 1, Real.cos β] ∈ Submodule.span ℝ {pivotAxis, orthAxisVec β} := by
      have heq : !₂[Real.cos β, 1, Real.cos β] = (2 * Real.sin β)⁻¹ • orthAxisVec β := by
        ext i; fin_cases i <;> simp [Real.sin_two_mul] <;> field_simp
      rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    rw [vec2_svd_decomp β v, map_add, map_smul, map_smul, phiMap_svdVec₀, phiMap_svdVec₁,
      smul_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  · rintro x (rfl | rfl); exacts [pivotAxis_mem_ellipsePlane hβ, orthAxisVec_mem_ellipsePlane β]

/-- The vectors $\beta \mapsto [\sin(2\beta), 2\sin\beta, \sin(2\beta)]$ are distinct for
distinct $\beta \in (0, \pi / 2]$. -/
theorem orthAxisVec_injOn_Ioc : Set.InjOn orthAxisVec (Set.Ioc 0 (Real.pi / 2)) := by
  intro β₁ h₁ β₂ h₂ heq
  have hcoord : 2 * Real.sin β₁ = 2 * Real.sin β₂ := congr_arg (fun v ↦ v 1) heq
  exact Real.injOn_sin ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
    ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩ (by linarith)

private lemma linear_rel_of_mem_ellipsePlane {β : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ellipsePlane β) : x 0 - 2 * Real.cos β * x 1 + x 2 = 0 := by
  rw [← range_phiMap_eq_ellipsePlane] at hx; obtain ⟨v, rfl⟩ := hx
  simp only [phiMap_apply_zero, phiMap_apply_one, phiMap_apply_two,
    Real.cos_two_mul, Real.sin_two_mul]; ring

/-- For distinct $\beta_1, \beta_2 \in (0, \pi)$, $p_{\beta_1} \cap p_{\beta_2} =
\mathrm{span}\{[1, 0, -1]\}$. -/
theorem inf_ellipsePlane_eq_span_pivotAxis {β₁ β₂ : ℝ} (h₁₀ : 0 < β₁) (h₁π : β₁ < Real.pi)
    (h₂₀ : 0 < β₂) (h₂π : β₂ < Real.pi) (hne : β₁ ≠ β₂) :
    ellipsePlane β₁ ⊓ ellipsePlane β₂ = Submodule.span ℝ {pivotAxis} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have hr₁ := linear_rel_of_mem_ellipsePlane hx.1
    have hr₂ := linear_rel_of_mem_ellipsePlane hx.2
    have hcos : Real.cos β₁ ≠ Real.cos β₂ :=
      fun h ↦ hne (Real.injOn_cos ⟨h₁₀.le, h₁π.le⟩ ⟨h₂₀.le, h₂π.le⟩ h)
    have hx₁ : x 1 = 0 := (mul_eq_zero.mp (by linarith :
      2 * (Real.cos β₂ - Real.cos β₁) * x 1 = 0)).resolve_left (fun h ↦ hcos (by linarith))
    rw [hx₁, mul_zero, sub_zero] at hr₁
    have hx₂ : x 2 = -x 0 := by linarith
    rw [show x = x 0 • pivotAxis by ext i; fin_cases i <;> simp [hx₁, hx₂]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rintro x rfl
    exact ⟨pivotAxis_mem_ellipsePlane (Real.sin_pos_of_pos_of_lt_pi h₁₀ h₁π).ne',
      pivotAxis_mem_ellipsePlane (Real.sin_pos_of_pos_of_lt_pi h₂₀ h₂π).ne'⟩

/-! ### Singular values and non-degenerate vs. degenerate characterization -/

/-- First singular-value candidate $\sigma_1(\beta) = \sqrt{1 - \cos(2\beta)}$. -/
@[expose] noncomputable def sigmaOne (β : ℝ) : ℝ := Real.sqrt (1 - Real.cos (2 * β))

/-- Second singular-value candidate $\sigma_2(\beta) = \sqrt{2 + \cos(2\beta)}$. -/
@[expose] noncomputable def sigmaTwo (β : ℝ) : ℝ := Real.sqrt (2 + Real.cos (2 * β))

/-- Nonnegativity of $\sigma_1(\beta)$. -/
theorem sigmaOne_nonneg (β : ℝ) : 0 ≤ sigmaOne β := Real.sqrt_nonneg _

/-- Nonnegativity of $\sigma_2(\beta)$. -/
theorem sigmaTwo_nonneg (β : ℝ) : 0 ≤ sigmaTwo β := Real.sqrt_nonneg _

/-- Squared formula $\sigma_1(\beta)^2 = 1 - \cos(2\beta)$. -/
theorem sq_sigmaOne (β : ℝ) : sigmaOne β ^ 2 = 1 - Real.cos (2 * β) :=
  Real.sq_sqrt (sub_nonneg.mpr (Real.cos_le_one _))

/-- Squared formula $\sigma_2(\beta)^2 = 2 + \cos(2\beta)$. -/
theorem sq_sigmaTwo (β : ℝ) : sigmaTwo β ^ 2 = 2 + Real.cos (2 * β) :=
  Real.sq_sqrt (by linarith [Real.neg_one_le_cos (2 * β)])

private lemma one_sub_cos_two_mul (β : ℝ) : 1 - Real.cos (2 * β) = 2 * Real.sin β ^ 2 := by
  rw [Real.cos_two_mul]; linear_combination 2 * (Real.sin_sq_add_cos_sq β).symm

/-- Closed form $\sigma_1(\beta) = \sqrt{2} \lvert\sin \beta\rvert$. -/
theorem sigmaOne_eq_sqrt_two_mul_abs_sin (β : ℝ) : sigmaOne β = Real.sqrt 2 * |Real.sin β| := by
  rw [sigmaOne, one_sub_cos_two_mul, Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]

/-- Positivity of $\sigma_1(\beta)$ whenever $\sin\beta \neq 0$. -/
theorem sigmaOne_pos_of_sin_ne_zero {β : ℝ} (hβ : Real.sin β ≠ 0) : 0 < sigmaOne β := by
  rw [sigmaOne_eq_sqrt_two_mul_abs_sin]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (abs_pos.mpr hβ)

/-- Strict positivity of $\sigma_2(\beta)$ for every $\beta \in \mathbb{R}$. -/
theorem sigmaTwo_pos (β : ℝ) : 0 < sigmaTwo β := by
  rw [sigmaTwo, Real.sqrt_pos]; linarith [Real.neg_one_le_cos (2 * β)]

/-- Strict monotonicity of $\sigma_1$ on $[0, \pi / 2]$. -/
theorem sigmaOne_strictMonoOn_Icc : StrictMonoOn sigmaOne (Set.Icc 0 (Real.pi / 2)) := by
  intro β₁ h₁ β₂ h₂ hlt
  rw [sigmaOne_eq_sqrt_two_mul_abs_sin, sigmaOne_eq_sqrt_two_mul_abs_sin,
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 (by linarith [h₁.2, Real.pi_pos])),
    abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 (by linarith [h₂.2, Real.pi_pos]))]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_sin ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
    ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩ hlt) (Real.sqrt_pos.mpr (by norm_num))

private lemma svdRightVec_orthonormal (β : ℝ) :
    Orthonormal ℝ ![(!₂[Real.sin β, Real.cos β] : EuclideanSpace ℝ (Fin 2)),
      !₂[Real.cos β, -Real.sin β]] := by
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [EuclideanSpace.norm_eq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, Real.cos_sq_add_sin_sq] <;> ring

private lemma svdRightVec_span (β : ℝ) :
    ⊤ ≤ Submodule.span ℝ (Set.range ![(!₂[Real.sin β, Real.cos β] : EuclideanSpace ℝ (Fin 2)),
      !₂[Real.cos β, -Real.sin β]]) := fun x _ ↦ by
  rw [vec2_svd_decomp β x]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- Orthonormal right-singular eigenbasis `{[sin β, cos β], [cos β, -sin β]}` of `ℝ²` for
`Φ_βᵀ ∘ Φ_β`. -/
noncomputable def svdRightBasis (β : ℝ) : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  OrthonormalBasis.mk (svdRightVec_orthonormal β) (svdRightVec_span β)

@[simp] theorem svdRightBasis_zero (β : ℝ) : svdRightBasis β 0 = !₂[Real.sin β, Real.cos β] := by
  simp [svdRightBasis]

@[simp] theorem svdRightBasis_one (β : ℝ) : svdRightBasis β 1 = !₂[Real.cos β, -Real.sin β] := by
  simp [svdRightBasis]

/-- Action of $\Phi_\beta^\top \Phi_\beta$ on $(\sin\beta, \cos\beta)$ with eigenvalue
$1 - \cos(2\beta)$. -/
theorem adjoint_comp_phiMap_apply_zero (β : ℝ) :
    (LinearMap.adjoint (phiMap β) ∘ₗ phiMap β) !₂[Real.sin β, Real.cos β] =
      (1 - Real.cos (2 * β)) • !₂[Real.sin β, Real.cos β] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, phiMap_svdVec₀,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.smul_apply,
    smul_eq_mul, pivotAxis_apply_zero, pivotAxis_apply_one, pivotAxis_apply_two, phiMap_apply_zero,
    phiMap_apply_one, phiMap_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.cos_two_mul', Real.sin_two_mul]
  linear_combination (Real.cos β * v 1) * Real.sin_sq_add_cos_sq β

/-- Action of $\Phi_\beta^\top \Phi_\beta$ on $(\cos\beta, -\sin\beta)$ with eigenvalue
$2 + \cos(2\beta)$. -/
theorem adjoint_comp_phiMap_apply_one (β : ℝ) :
    (LinearMap.adjoint (phiMap β) ∘ₗ phiMap β) !₂[Real.cos β, -Real.sin β] =
      (2 + Real.cos (2 * β)) • !₂[Real.cos β, -Real.sin β] := by
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, phiMap_svdVec₁,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_three, Fin.sum_univ_two, PiLp.smul_apply,
    smul_eq_mul, phiMap_apply_zero, phiMap_apply_one, phiMap_apply_two, mat3_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_two_mul, Real.sin_two_mul]
  ring

/-- Eigenvalue witness $1 - \cos(2\beta)$ for $\Phi_\beta^\top \Phi_\beta$. -/
theorem hasEigenvalue_adjoint_comp_phiMap_zero (β : ℝ) :
    Module.End.HasEigenvalue (LinearMap.adjoint (phiMap β) ∘ₗ phiMap β) (1 - Real.cos (2 * β)) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (adjoint_comp_phiMap_apply_zero β),
      by simpa using (svdRightBasis β).toBasis.ne_zero 0⟩

/-- Eigenvalue witness $2 + \cos(2\beta)$ for $\Phi_\beta^\top \Phi_\beta$. -/
theorem hasEigenvalue_adjoint_comp_phiMap_one (β : ℝ) :
    Module.End.HasEigenvalue (LinearMap.adjoint (phiMap β) ∘ₗ phiMap β) (2 + Real.cos (2 * β)) :=
  Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (adjoint_comp_phiMap_apply_one β),
      by simpa using (svdRightBasis β).toBasis.ne_zero 1⟩

private lemma eigenvalues_adjoint_comp_phiMap (β : ℝ) :
    let hA := (phiMap β).isSymmetric_adjoint_comp_self
    let hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    hA.eigenvalues hn 0 = max (1 - Real.cos (2 * β)) (2 + Real.cos (2 * β)) ∧
      hA.eigenvalues hn 1 = min (1 - Real.cos (2 * β)) (2 + Real.cos (2 * β)) := by
  intro hA hn
  let A := LinearMap.adjoint (phiMap β) ∘ₗ phiMap β
  let μ₀ := 1 - Real.cos (2 * β)
  let μ₁ := 2 + Real.cos (2 * β)
  let b := svdRightBasis β
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis A = Matrix.diagonal ![μ₀, μ₁] := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.coe_toBasis]
    fin_cases j <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, svdRightBasis_zero,
        adjoint_comp_phiMap_apply_zero, ← svdRightBasis_zero β, map_smul, b.repr_self]
      fin_cases i <;> simp [μ₀]
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, svdRightBasis_one,
        adjoint_comp_phiMap_apply_one, ← svdRightBasis_one β, map_smul, b.repr_self]
      fin_cases i <;> simp [μ₁]
  have hchar :
      A.charpoly = (Polynomial.X - Polynomial.C μ₀) * (Polynomial.X - Polynomial.C μ₁) := by
    rw [← LinearMap.charpoly_toMatrix A b.toBasis, hmat, Matrix.charpoly_diagonal,
      Fin.prod_univ_two]; rfl
  have hroots : A.charpoly.roots = ({μ₀, μ₁} : Multiset ℝ) := by
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero μ₀)
      (Polynomial.X_sub_C_ne_zero μ₁)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]; rfl
  have hsort := hA.sort_roots_charpoly_eq_eigenvalues hn
  rw [hroots, show Multiset.map (⇑(RCLike.re : ℝ →+ ℝ)) {μ₀, μ₁} = {μ₀, μ₁} by simp] at hsort
  have hpair : (({μ₀, μ₁} : Multiset ℝ)).sort (· ≥ ·) = [max μ₀ μ₁, min μ₀ μ₁] := by
    rcases le_total μ₀ μ₁ with hle | hle
    · rw [Multiset.pair_comm μ₀ μ₁]; change (([μ₁, μ₀] : List ℝ) : Multiset ℝ).sort (· ≥ ·) = _
      rw [Multiset.coe_sort, List.mergeSort_of_pairwise (by simp [hle]),
        max_eq_right hle, min_eq_left hle]
    · change (([μ₀, μ₁] : List ℝ) : Multiset ℝ).sort (· ≥ ·) = _
      rw [Multiset.coe_sort, List.mergeSort_of_pairwise (by simp [hle]),
        max_eq_left hle, min_eq_right hle]
  rw [hpair, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero] at hsort
  simp only [Fin.succ_zero_eq_one, List.cons.injEq, and_true] at hsort
  exact ⟨hsort.1.symm, hsort.2.symm⟩

/-- Exact leading singular value of $\Phi_\beta$. -/
theorem singularValues_phiMap_zero (β : ℝ) :
    (phiMap β).singularValues 0 = max (sigmaOne β) (sigmaTwo β) := by
  have h0 := LinearMap.singularValues_fin (phiMap β) finrank_euclideanSpace_fin 0
  simp only [Fin.val_zero] at h0
  rw [h0, (eigenvalues_adjoint_comp_phiMap β).1]
  exact Monotone.map_max (fun _ _ h ↦ Real.sqrt_le_sqrt h)

/-- Exact second singular value of $\Phi_\beta$. -/
theorem singularValues_phiMap_one (β : ℝ) :
    (phiMap β).singularValues 1 = min (sigmaOne β) (sigmaTwo β) := by
  have h1 := LinearMap.singularValues_fin (phiMap β) finrank_euclideanSpace_fin 1
  simp only [Fin.val_one] at h1
  rw [h1, (eigenvalues_adjoint_comp_phiMap β).2]
  exact Monotone.map_min (fun _ _ h ↦ Real.sqrt_le_sqrt h)

/-- The product of the two singular values of $\Phi_\beta$ equals
$\sigma_1(\beta)\sigma_2(\beta)$. -/
theorem singularValues_phiMap_prod (β : ℝ) :
    (phiMap β).singularValues 0 * (phiMap β).singularValues 1 = sigmaOne β * sigmaTwo β := by
  rw [singularValues_phiMap_zero, singularValues_phiMap_one]
  rcases le_total (sigmaOne β) (sigmaTwo β) with h | h
  · simp [max_eq_right h, min_eq_left h, mul_comm]
  · simp [max_eq_left h, min_eq_right h]

/-- Vanishing of higher singular values $\sigma_i(\Phi_\beta) = 0$ for $i \ge 2$. -/
theorem singularValues_phiMap_of_ge_two (β : ℝ) {i : ℕ} (hi : 2 ≤ i) :
    (phiMap β).singularValues i = 0 :=
  LinearMap.singularValues_of_finrank_le (T := phiMap β) (by simpa using hi)

/-- Injectivity of $\Phi_\beta$ whenever $\sin\beta \neq 0$. -/
theorem phiMap_injective_of_sin_ne_zero {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Function.Injective (phiMap β) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro v hv
  have hv0 : v 0 = 0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hv
  have hv1 : Real.cos β * v 0 - Real.sin β * v 1 = 0 :=
    congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1) hv
  rw [hv0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at hv1
  have hv1' : v 1 = 0 := hv1.resolve_left hβ
  ext i; fin_cases i <;> simp [hv0, hv1']

/-- $\Phi_\beta$ is injective if and only if $\sin\beta \neq 0$. -/
theorem phiMap_injective_iff_sin_ne_zero (β : ℝ) :
    Function.Injective (phiMap β) ↔ Real.sin β ≠ 0 := by
  refine ⟨fun hinj hsin ↦ ?_, phiMap_injective_of_sin_ne_zero⟩
  have hzero : phiMap β !₂[0, 1] = phiMap β 0 := by
    ext i; fin_cases i <;> simp [hsin, Real.sin_two_mul]
  have hne : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have h1 : (1 : ℝ) = 0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; norm_num at h1
  exact hne (hinj hzero)

/-- Continuous linear equivalence from $\mathbb{R}^2$ onto $p_\beta$ when $\sin\beta \neq 0$. -/
@[expose] noncomputable def phiMapRangeEquiv {β : ℝ} (hβ : Real.sin β ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ellipsePlane β :=
  ((LinearEquiv.ofInjective (phiMap β) (phiMap_injective_of_sin_ne_zero hβ)).trans
    (LinearEquiv.ofEq _ _ (range_phiMap_eq_ellipsePlane β))).toContinuousLinearEquiv

/-- Forward evaluation of `phiMapRangeEquiv` in $\mathbb{R}^3$ equals `phiMap β`. -/
@[simp] theorem coe_phiMapRangeEquiv_apply {β : ℝ} (hβ : Real.sin β ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) : ((phiMapRangeEquiv hβ v : ellipsePlane β) :
      EuclideanSpace ℝ (Fin 3)) = phiMap β v := rfl

/-- Applying `phiMap β` to `(phiMapRangeEquiv hβ).symm y` recovers `y.1`. -/
@[simp] theorem phiMap_phiMapRangeEquiv_symm_apply {β : ℝ} (hβ : Real.sin β ≠ 0)
    (y : ellipsePlane β) : phiMap β ((phiMapRangeEquiv hβ).symm y) = y.1 := by
  rw [← coe_phiMapRangeEquiv_apply hβ]
  exact congr_arg Subtype.val ((phiMapRangeEquiv hβ).apply_symm_apply y)

/-- Inverse evaluation of `phiMapRangeEquiv` on `phiMap β v` recovers `v`. -/
@[simp] theorem phiMapRangeEquiv_symm_apply_phiMap {β : ℝ} (hβ : Real.sin β ≠ 0)
    (v : EuclideanSpace ℝ (Fin 2)) (hv : phiMap β v ∈ ellipsePlane β) :
    (phiMapRangeEquiv hβ).symm ⟨phiMap β v, hv⟩ = v :=
  (phiMapRangeEquiv hβ).symm_apply_apply v

/-- When $\sin\beta \neq 0$, $\Phi_\beta$ is a topological embedding into $\mathbb{R}^3$. -/
theorem isEmbedding_phiMap_of_sin_ne_zero {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Topology.IsEmbedding (phiMap β).toContinuousLinearMap := by
  have hcomp : ((phiMap β).toContinuousLinearMap : EuclideanSpace ℝ (Fin 2) → _) =
      Subtype.val ∘ (phiMapRangeEquiv hβ).toHomeomorph := by ext v i; rfl
  rw [hcomp]
  exact Topology.IsEmbedding.subtypeVal.comp (phiMapRangeEquiv hβ).toHomeomorph.isEmbedding

/-- When $\sin\beta \neq 0$, $\Phi_\beta$ is a closed embedding into $\mathbb{R}^3$. -/
theorem isClosedEmbedding_phiMap_of_sin_ne_zero {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Topology.IsClosedEmbedding (phiMap β).toContinuousLinearMap := by
  refine ⟨isEmbedding_phiMap_of_sin_ne_zero hβ, ?_⟩
  have hr : Set.range ((phiMap β).toContinuousLinearMap) = (ellipsePlane β : Set _) := by
    ext x; simp [Set.mem_range, ← range_phiMap_eq_ellipsePlane, LinearMap.mem_range]
  rw [hr]; exact (ellipsePlane β).isClosed_of_finiteDimensional

private lemma mem_ellipsePlane_of_mem_range_gammaCurve {β : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ Set.range (gammaCurve β)) : y ∈ ellipsePlane β := by
  rcases hy with ⟨θ, rfl⟩; exact gammaCurve_mem_ellipsePlane β θ

/-- When $\sin\beta \neq 0$, $\Phi_\beta$ restricts to a homeomorphism from the unit circle in
$\mathbb{R}^2$ onto $\gamma_\beta(\mathbb{R}) \subset \mathbb{R}^3$. -/
noncomputable def sphereHomeomorphRangeGamma {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ Set.range (gammaCurve β) where
  toFun x := ⟨phiMap β x.1, (range_gammaCurve_eq_image_sphere β).symm ▸ ⟨x.1, x.2, rfl⟩⟩
  invFun y :=
    let v := (phiMapRangeEquiv hβ).symm ⟨y.1, mem_ellipsePlane_of_mem_range_gammaCurve y.2⟩
    have hv_eq : phiMap β v = y.1 := by
      rw [← coe_phiMapRangeEquiv_apply hβ v, ContinuousLinearEquiv.apply_symm_apply]
    have hv : v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      obtain ⟨w, hw, hw_eq⟩ := (range_gammaCurve_eq_image_sphere β).subset y.2
      rwa [phiMap_injective_of_sin_ne_zero hβ (hv_eq.trans hw_eq.symm)]
    ⟨v, hv⟩
  left_inv x := Subtype.ext <| (phiMapRangeEquiv hβ).symm_apply_apply x.1
  right_inv y := Subtype.ext <| by
    change ((phiMapRangeEquiv hβ ((phiMapRangeEquiv hβ).symm
      ⟨y.1, mem_ellipsePlane_of_mem_range_gammaCurve y.2⟩) : ellipsePlane β) :
      EuclideanSpace ℝ (Fin 3)) = y.1
    exact congr_arg Subtype.val ((phiMapRangeEquiv hβ).apply_symm_apply _)
  continuous_toFun :=
    ((phiMap β).toContinuousLinearMap.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((phiMapRangeEquiv hβ).symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- Forward evaluation of `sphereHomeomorphRangeGamma` in $\mathbb{R}^3$ equals `phiMap β`. -/
@[simp] theorem sphereHomeomorphRangeGamma_apply {β : ℝ} (hβ : Real.sin β ≠ 0)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ((sphereHomeomorphRangeGamma hβ x : Set.range (gammaCurve β)) :
      EuclideanSpace ℝ (Fin 3)) = phiMap β x.1 := by rfl

/-- Applying `phiMap β` to `(sphereHomeomorphRangeGamma hβ).symm y` recovers `y.1`. -/
@[simp] theorem phiMap_sphereHomeomorphRangeGamma_symm_apply {β : ℝ} (hβ : Real.sin β ≠ 0)
    (y : Set.range (gammaCurve β)) :
    phiMap β ((sphereHomeomorphRangeGamma hβ).symm y : EuclideanSpace ℝ (Fin 2)) = y.1 := by
  exact phiMap_phiMapRangeEquiv_symm_apply hβ _

/-- Inverse evaluation of `sphereHomeomorphRangeGamma` expressed via `phiMapRangeEquiv`. -/
theorem sphereHomeomorphRangeGamma_symm_apply {β : ℝ} (hβ : Real.sin β ≠ 0)
    (y : Set.range (gammaCurve β)) (hy : y.1 ∈ ellipsePlane β) :
    ((sphereHomeomorphRangeGamma hβ).symm y : EuclideanSpace ℝ (Fin 2)) =
      (phiMapRangeEquiv hβ).symm ⟨y.1, hy⟩ := by rfl

/-- Inverse evaluation of `sphereHomeomorphRangeGamma` on `gammaCurve β θ` recovers
`(cos θ, sin θ)`. -/
@[simp] theorem sphereHomeomorphRangeGamma_symm_apply_gammaCurve {β : ℝ} (hβ : Real.sin β ≠ 0)
    (θ : ℝ) :
    ((sphereHomeomorphRangeGamma hβ).symm ⟨gammaCurve β θ, θ, rfl⟩ :
      EuclideanSpace ℝ (Fin 2)) = !₂[Real.cos θ, Real.sin θ] := by
  apply phiMap_injective_of_sin_ne_zero hβ
  rw [phiMap_sphereHomeomorphRangeGamma_symm_apply, ← gammaCurve_eq_phiMap]

/-- When $\sin\beta \neq 0$, $\gamma_\beta$ is injective on $[0, 2\pi)$. -/
theorem injOn_gammaCurve_Ico {β : ℝ} (hβ : Real.sin β ≠ 0) :
    Set.InjOn (gammaCurve β) (Set.Ico 0 (2 * Real.pi)) := by
  intro θ₁ h₁ θ₂ h₂ heq
  rw [gammaCurve_eq_phiMap, gammaCurve_eq_phiMap] at heq
  have hv := phiMap_injective_of_sin_ne_zero hβ heq
  have hc : Circle.exp θ₁ = Circle.exp θ₂ := by
    apply Subtype.ext; rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
    have h0 : Real.cos θ₁ = Real.cos θ₂ := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hv
    have h1 : Real.sin θ₁ = Real.sin θ₂ := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hv
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, h0, h1]
  exact Circle.exp_injOn_Ico (by linarith) h₁ h₂ hc

/-- Unit vector $e_1 = \frac{1}{\sqrt{2}}[1, 0, -1]$ along the first principal axis of $p_\beta$. -/
@[expose] noncomputable def axisVecOne : EuclideanSpace ℝ (Fin 3) := (1 / Real.sqrt 2) • pivotAxis

/-- Unit vector $e_2(\beta) = \frac{1}{\sigma_2(\beta)}[\cos\beta, 1, \cos\beta]$ along the
second principal axis of $p_\beta$. -/
@[expose] noncomputable def axisVecTwo (β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 / sigmaTwo β) • !₂[Real.cos β, 1, Real.cos β]

private lemma norm_axisVecOne : ‖axisVecOne‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp [axisVecOne]; norm_num

private lemma norm_axisVecTwo (β : ℝ) : ‖axisVecTwo β‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simp only [axisVecTwo, PiLp.smul_apply, smul_eq_mul, one_div, mat3_zero, mat3_one, mat3_two,
    mul_pow]
  have hcos : Real.cos β ^ 2 + 1 + Real.cos β ^ 2 = 2 + Real.cos (2 * β) := by
    rw [Real.cos_two_mul]; ring
  have hpos : 2 + Real.cos (2 * β) ≠ 0 := by linarith [Real.neg_one_le_cos (2 * β)]
  rw [show (sigmaTwo β)⁻¹ ^ 2 * Real.cos β ^ 2 + (sigmaTwo β)⁻¹ ^ 2 * 1 ^ 2 +
    (sigmaTwo β)⁻¹ ^ 2 * Real.cos β ^ 2 = (sigmaTwo β ^ 2)⁻¹ * (Real.cos β ^ 2 + 1 +
    Real.cos β ^ 2) by rw [inv_pow]; ring, sq_sigmaTwo, hcos, inv_mul_cancel₀ hpos]

private lemma inner_axisVecOne_axisVecTwo (β : ℝ) : inner ℝ axisVecOne (axisVecTwo β) = 0 := by
  simp [axisVecOne, axisVecTwo, PiLp.inner_apply, Fin.sum_univ_three]

private lemma axisVecOne_mem_ellipsePlane {β : ℝ} (hβ : Real.sin β ≠ 0) :
    axisVecOne ∈ ellipsePlane β := Submodule.smul_mem _ _ (pivotAxis_mem_ellipsePlane hβ)

private lemma axisVecTwo_mem_ellipsePlane (β : ℝ) : axisVecTwo β ∈ ellipsePlane β := by
  rw [← range_phiMap_eq_ellipsePlane]
  exact ⟨(1 / sigmaTwo β) • !₂[Real.cos β, -Real.sin β], by rw [map_smul, phiMap_svdVec₁]; rfl⟩

private lemma pivotAxis_eq_smul_axisVecOne : pivotAxis = Real.sqrt 2 • axisVecOne := by
  rw [axisVecOne, smul_smul, one_div, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
    one_smul]

private lemma orthAxisVec_eq_smul_axisVecTwo (β : ℝ) :
    orthAxisVec β = (2 * Real.sin β * sigmaTwo β) • axisVecTwo β := by
  rw [axisVecTwo, smul_smul, one_div, mul_assoc, mul_inv_cancel₀ (sigmaTwo_pos β).ne', mul_one]
  ext i; fin_cases i <;> simp [Real.sin_two_mul]

/-- Orthonormal basis `{e₁, e₂(β)}` of the plane $p_\beta$ when $\sin\beta \neq 0$. -/
noncomputable def ellipsePlaneOrthonormalBasis {β : ℝ} (hβ : Real.sin β ≠ 0) :
    OrthonormalBasis (Fin 2) ℝ (ellipsePlane β) := by
  let v : Fin 2 → ellipsePlane β :=
    ![⟨axisVecOne, axisVecOne_mem_ellipsePlane hβ⟩,
      ⟨axisVecTwo β, axisVecTwo_mem_ellipsePlane β⟩]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      norm_axisVecOne, norm_axisVecTwo, inner_axisVecOne_axisVecTwo, real_inner_comm]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro x _
    have hx_mem : (x : EuclideanSpace ℝ (Fin 3)) ∈
        Submodule.span ℝ {pivotAxis, orthAxisVec β} := by
      rw [← ellipsePlane_eq_span_pivotAxis_orthAxisVec hβ]; exact x.2
    rw [Submodule.mem_span_pair] at hx_mem; obtain ⟨a, b, hab⟩ := hx_mem
    have h1 : (a * Real.sqrt 2) • v 0 + (b * (2 * Real.sin β * sigmaTwo β)) • v 1 = x := by
      apply Subtype.ext
      change (a * Real.sqrt 2) • axisVecOne +
        (b * (2 * Real.sin β * sigmaTwo β)) • axisVecTwo β = (x : EuclideanSpace ℝ (Fin 3))
      rw [mul_smul, ← pivotAxis_eq_smul_axisVecOne, mul_smul, ← orthAxisVec_eq_smul_axisVecTwo, hab]
    rw [← h1]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  exact OrthonormalBasis.mk hon hsp

@[simp] theorem ellipsePlaneOrthonormalBasis_zero {β : ℝ} (hβ : Real.sin β ≠ 0) :
    ((ellipsePlaneOrthonormalBasis hβ 0 : ellipsePlane β) : EuclideanSpace ℝ (Fin 3)) =
      axisVecOne := by simp [ellipsePlaneOrthonormalBasis]

@[simp] theorem ellipsePlaneOrthonormalBasis_one {β : ℝ} (hβ : Real.sin β ≠ 0) :
    ((ellipsePlaneOrthonormalBasis hβ 1 : ellipsePlane β) : EuclideanSpace ℝ (Fin 3)) =
      axisVecTwo β := by simp [ellipsePlaneOrthonormalBasis]

private lemma cos_sub_shift (θ β : ℝ) :
    Real.cos θ = Real.cos (θ + β) * Real.cos β + Real.sin (θ + β) * Real.sin β := by
  rw [← Real.cos_sub]; congr 1; ring

private lemma cos_add_two_shift (θ β : ℝ) :
    Real.cos (θ + 2 * β) = Real.cos (θ + β) * Real.cos β - Real.sin (θ + β) * Real.sin β := by
  rw [← Real.cos_add]; congr 1; ring

private lemma inner_gammaCurve_axisVecOne (β θ : ℝ) :
    inner ℝ (gammaCurve β θ) axisVecOne = Real.sqrt 2 * Real.sin β * Real.sin (θ + β) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [axisVecOne, dotProduct, star_trivial, Fin.sum_univ_three, PiLp.smul_apply,
    smul_eq_mul, gammaCurve_apply_zero, gammaCurve_apply_one, gammaCurve_apply_two,
    pivotAxis_apply_zero, pivotAxis_apply_one, pivotAxis_apply_two, one_div]
  have hdiff : (Real.sqrt 2)⁻¹ * 1 * Real.cos θ + (Real.sqrt 2)⁻¹ * 0 * Real.cos (θ + β) +
      (Real.sqrt 2)⁻¹ * -1 * Real.cos (θ + 2 * β) =
      (Real.sqrt 2)⁻¹ * (2 * Real.sin β * Real.sin (θ + β)) := by
    rw [cos_sub_shift θ β, cos_add_two_shift θ β]; ring
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnz : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hdiff]; field_simp [hnz]; rw [hsq]

private lemma inner_gammaCurve_axisVecTwo (β θ : ℝ) :
    inner ℝ (gammaCurve β θ) (axisVecTwo β) = sigmaTwo β * Real.cos (θ + β) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [axisVecTwo, dotProduct, star_trivial, Fin.sum_univ_three, PiLp.smul_apply,
    smul_eq_mul, gammaCurve_apply_zero, gammaCurve_apply_one, gammaCurve_apply_two, mat3_zero,
    mat3_one, mat3_two, one_div]
  have hsum : (sigmaTwo β)⁻¹ * Real.cos β * Real.cos θ + (sigmaTwo β)⁻¹ * 1 * Real.cos (θ + β) +
      (sigmaTwo β)⁻¹ * Real.cos β * Real.cos (θ + 2 * β) =
      (sigmaTwo β)⁻¹ * ((2 + Real.cos (2 * β)) * Real.cos (θ + β)) := by
    rw [cos_sub_shift θ β, cos_add_two_shift θ β, Real.cos_two_mul]; ring
  rw [hsum, ← sq_sigmaTwo β]; field_simp [(sigmaTwo_pos β).ne']

/-- Every $\gamma_\beta(\theta)$ lies in $p_\beta$ and satisfies the principal-axis ellipse
equation with semi-axes $\sigma_1(\beta)$ and $\sigma_2(\beta)$. -/
theorem gammaCurve_ellipse_equation {β : ℝ} (hβ : Real.sin β ≠ 0) (θ : ℝ) :
    gammaCurve β θ ∈ ellipsePlane β ∧
      (inner ℝ (gammaCurve β θ) axisVecOne / sigmaOne β) ^ 2 +
        (inner ℝ (gammaCurve β θ) (axisVecTwo β) / sigmaTwo β) ^ 2 = 1 := by
  refine ⟨gammaCurve_mem_ellipsePlane β θ, ?_⟩
  rw [inner_gammaCurve_axisVecOne, inner_gammaCurve_axisVecTwo, div_pow, div_pow, mul_pow,
    mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_sigmaOne, one_sub_cos_two_mul]
  field_simp [(sigmaOne_pos_of_sin_ne_zero hβ).ne', (sigmaTwo_pos β).ne']
  exact Real.sin_sq_add_cos_sq (θ + β)

/-- Exact characterization of $\mathrm{range}(\gamma_\beta)$ when $\sin\beta \neq 0$ as the
ellipse locus in $p_\beta$. -/
theorem mem_range_gammaCurve_iff_ellipse_eq {β : ℝ} (hβ : Real.sin β ≠ 0)
    (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ Set.range (gammaCurve β) ↔ p ∈ ellipsePlane β ∧
      (inner ℝ p axisVecOne / sigmaOne β) ^ 2 +
        (inner ℝ p (axisVecTwo β) / sigmaTwo β) ^ 2 = 1 := by
  refine ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ gammaCurve_ellipse_equation hβ θ, fun ⟨hp, heq⟩ ↦ ?_⟩
  let x : ℝ := inner ℝ p (axisVecTwo β) / sigmaTwo β
  let y : ℝ := inner ℝ p axisVecOne / (Real.sqrt 2 * Real.sin β)
  have hy_sq : y ^ 2 = (inner ℝ p axisVecOne / sigmaOne β) ^ 2 := by
    rw [div_pow, div_pow, sq_sigmaOne, mul_pow, Real.sq_sqrt (by norm_num), one_sub_cos_two_mul]
  have hunit : (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [heq, hy_sq]
  obtain ⟨φ, _, hφ⟩ := exists_mem_Ico_cos_sin_eq hunit
  have hx_cos : Real.cos φ = x := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hφ).symm
  have hy_sin : Real.sin φ = y := (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hφ).symm
  refine ⟨φ - β, ?_⟩
  have hsub : (⟨gammaCurve β (φ - β), gammaCurve_mem_ellipsePlane β (φ - β)⟩ :
      ellipsePlane β) = ⟨p, hp⟩ := by
    apply (ellipsePlaneOrthonormalBasis hβ).repr.injective; ext i
    simp only [OrthonormalBasis.repr_apply_apply, Submodule.coe_inner]
    fin_cases i
    · change inner ℝ ((ellipsePlaneOrthonormalBasis hβ 0 : ellipsePlane β) :
        EuclideanSpace ℝ (Fin 3)) (gammaCurve β (φ - β)) = inner ℝ
        ((ellipsePlaneOrthonormalBasis hβ 0 : ellipsePlane β) : EuclideanSpace ℝ (Fin 3)) p
      rw [ellipsePlaneOrthonormalBasis_zero, real_inner_comm (gammaCurve β (φ - β)) axisVecOne,
        real_inner_comm p axisVecOne, inner_gammaCurve_axisVecOne, sub_add_cancel, hy_sin]
      exact mul_div_cancel₀ _ (mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' hβ)
    · change inner ℝ ((ellipsePlaneOrthonormalBasis hβ 1 : ellipsePlane β) :
        EuclideanSpace ℝ (Fin 3)) (gammaCurve β (φ - β)) = inner ℝ
        ((ellipsePlaneOrthonormalBasis hβ 1 : ellipsePlane β) : EuclideanSpace ℝ (Fin 3)) p
      rw [ellipsePlaneOrthonormalBasis_one, real_inner_comm (gammaCurve β (φ - β)) (axisVecTwo β),
        real_inner_comm p (axisVecTwo β), inner_gammaCurve_axisVecTwo, sub_add_cancel, hx_cos]
      exact mul_div_cancel₀ _ (sigmaTwo_pos β).ne'
  exact congr_arg Subtype.val hsub

/-- At $\beta = 0$, $\gamma_0(\theta) = \cos\theta \cdot [1, 1, 1]$. -/
theorem gammaCurve_zero_eq (θ : ℝ) : gammaCurve 0 θ = Real.cos θ • !₂[(1 : ℝ), 1, 1] := by
  ext i; fin_cases i <;> simp

/-- At $\beta = 0$, $\gamma_0$ degenerates to the line segment $\{t[1,1,1] : t \in [-1, 1]\}$. -/
theorem range_gammaCurve_zero :
    Set.range (gammaCurve 0) = { t • !₂[(1 : ℝ), 1, 1] | t ∈ Set.Icc (-1 : ℝ) 1 } := by
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq, gammaCurve_zero_eq]
  refine ⟨fun ⟨θ, hθ⟩ ↦ ⟨Real.cos θ, Real.cos_mem_Icc θ, hθ⟩, fun ⟨t, ht, h⟩ ↦ ?_⟩
  obtain ⟨θ, rfl⟩ := (Real.range_cos ▸ ht : t ∈ Set.range Real.cos); exact ⟨θ, h⟩

/-- Whenever $\sin\beta = 0$, $\gamma_\beta$ fails to be injective on $[0, 2\pi)$. -/
theorem not_injOn_gammaCurve_of_sin_eq_zero {β : ℝ} (hβ : Real.sin β = 0) :
    ¬ Set.InjOn (gammaCurve β) (Set.Ico 0 (2 * Real.pi)) := by
  intro hinj
  have hsin2 : Real.sin (2 * β) = 0 := by rw [Real.sin_two_mul, hβ, mul_zero, zero_mul]
  have hcos : Real.cos (5 * Real.pi / 3) = Real.cos (Real.pi / 3) := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.cos_two_pi_sub]
  have hsin : Real.sin (5 * Real.pi / 3) = -Real.sin (Real.pi / 3) := by
    rw [show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring, Real.sin_two_pi_sub]
  have heq : gammaCurve β (Real.pi / 3) = gammaCurve β (5 * Real.pi / 3) := by
    ext i; fin_cases i <;> simp [Real.cos_add, hβ, hsin2, hcos, hsin]
  have hpi := hinj ⟨by positivity, by linarith [Real.pi_pos]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ heq
  linarith [Real.pi_pos]

/-- At $\beta = 0$, $\gamma_0$ fails to be injective on $[0, 2\pi)$ (witness: $\pi/3$ and
$5\pi/3$). -/
theorem not_injOn_gammaCurve_zero : ¬ Set.InjOn (gammaCurve 0) (Set.Ico 0 (2 * Real.pi)) :=
  not_injOn_gammaCurve_of_sin_eq_zero Real.sin_zero

/-- At $\beta = 0$, the smaller singular value of $\Phi_0$ vanishes. -/
theorem singularValues_phiMap_zero_one : (phiMap 0).singularValues 1 = 0 := by
  rw [singularValues_phiMap_one, show sigmaOne 0 = 0 by simp [sigmaOne],
    min_eq_left (sigmaTwo_nonneg 0)]

/-- At $\beta = 0$, the larger singular value of $\Phi_0$ equals $\sqrt{3}$. -/
theorem singularValues_phiMap_zero_zero : (phiMap 0).singularValues 0 = Real.sqrt 3 := by
  rw [singularValues_phiMap_zero, show sigmaOne 0 = 0 by simp [sigmaOne],
    show sigmaTwo 0 = Real.sqrt 3 by norm_num [sigmaTwo], max_eq_right (Real.sqrt_nonneg _)]

/-! ### Pairwise disjointness on $[0, \pi / 2]$ -/

private lemma norm_sq_gammaCurve (β θ : ℝ) :
    ‖gammaCurve β θ‖ ^ 2 =
      2 * Real.sin β ^ 2 * Real.sin (θ + β) ^ 2 +
        (2 + Real.cos (2 * β)) * Real.cos (θ + β) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [gammaCurve_apply_zero, gammaCurve_apply_one, gammaCurve_apply_two]
  rw [cos_sub_shift θ β, cos_add_two_shift θ β, Real.cos_two_mul]; ring

private lemma cos_add_eq_zero_of_gamma_eq {β₁ β₂ θ₁ θ₂ : ℝ}
    (hcos_ne : Real.cos β₁ ≠ Real.cos β₂) (heq : gammaCurve β₁ θ₁ = gammaCurve β₂ θ₂) :
    Real.cos (θ₁ + β₁) = 0 := by
  have hrel := linear_rel_of_mem_ellipsePlane (β := β₂) (heq ▸ gammaCurve_mem_ellipsePlane β₂ θ₂)
  have hid : gammaCurve β₁ θ₁ 0 - 2 * Real.cos β₂ * gammaCurve β₁ θ₁ 1 + gammaCurve β₁ θ₁ 2 =
      2 * (Real.cos β₁ - Real.cos β₂) * Real.cos (θ₁ + β₁) := by
    simp only [gammaCurve_apply_zero, gammaCurve_apply_one, gammaCurve_apply_two]
    rw [cos_sub_shift θ₁ β₁, cos_add_two_shift θ₁ β₁]; ring
  have hmul : 2 * (Real.cos β₁ - Real.cos β₂) * Real.cos (θ₁ + β₁) = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left (fun h ↦ hcos_ne (by linarith))

private lemma norm_sq_gammaCurve_of_cos_eq_zero {β θ : ℝ} (hc : Real.cos (θ + β) = 0) :
    ‖gammaCurve β θ‖ ^ 2 = 2 * Real.sin β ^ 2 := by
  rw [norm_sq_gammaCurve, hc, show Real.sin (θ + β) ^ 2 = 1 by
    simpa [hc] using Real.sin_sq_add_cos_sq (θ + β)]
  ring

/-- For distinct $\beta_1, \beta_2 \in [0, \pi / 2]$, the curves $\gamma_{\beta_1}(\mathbb{R})$
and $\gamma_{\beta_2}(\mathbb{R})$ are disjoint. -/
theorem disjoint_range_gammaCurve_of_Icc {β₁ β₂ : ℝ} (h₁ : β₁ ∈ Set.Icc 0 (Real.pi / 2))
    (h₂ : β₂ ∈ Set.Icc 0 (Real.pi / 2)) (hne : β₁ ≠ β₂) :
    Disjoint (Set.range (gammaCurve β₁)) (Set.range (gammaCurve β₂)) := by
  rw [Set.disjoint_left]; rintro p ⟨θ₁, rfl⟩ ⟨θ₂, heq⟩
  have hcos_ne : Real.cos β₁ ≠ Real.cos β₂ := fun h ↦ hne (Real.injOn_cos
    ⟨h₁.1, by linarith [h₁.2, Real.pi_pos]⟩ ⟨h₂.1, by linarith [h₂.2, Real.pi_pos]⟩ h)
  have hn₁ := norm_sq_gammaCurve_of_cos_eq_zero (cos_add_eq_zero_of_gamma_eq hcos_ne heq.symm)
  have hn₂ := norm_sq_gammaCurve_of_cos_eq_zero (cos_add_eq_zero_of_gamma_eq hcos_ne.symm heq)
  have hsq_sin : Real.sin β₁ ^ 2 = Real.sin β₂ ^ 2 := by
    have hnorm := congr_arg (· ^ 2) (congr_arg norm heq.symm); linarith [hn₁, hn₂, hnorm]
  have hs₁ := Real.sin_nonneg_of_nonneg_of_le_pi h₁.1 (by linarith [h₁.2, Real.pi_pos])
  have hs₂ := Real.sin_nonneg_of_nonneg_of_le_pi h₂.1 (by linarith [h₂.2, Real.pi_pos])
  exact hne (Real.injOn_sin ⟨by linarith [h₁.1, Real.pi_pos], h₁.2⟩
    ⟨by linarith [h₂.1, Real.pi_pos], h₂.2⟩ (by nlinarith))

/-! ### Circle and area optimality at $\beta = \pi / 3$ -/

/-- Area $\pi \sigma_1(\beta) \sigma_2(\beta)$ enclosed by the ellipse $\gamma_\beta$. -/
@[expose] noncomputable def ellipseArea (β : ℝ) : ℝ := Real.pi * sigmaOne β * sigmaTwo β

private lemma cos_two_mul_pi_div_three : Real.cos (2 * (Real.pi / 3)) = -(1 / 2 : ℝ) := by
  rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

/-- On $[0, \pi / 2]$, $\sigma_1(\beta) = \sigma_2(\beta)$ if and only if $\beta = \pi / 3$. -/
theorem sigmaOne_eq_sigmaTwo_iff_of_mem_Icc {β : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) :
    sigmaOne β = sigmaTwo β ↔ β = Real.pi / 3 := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hsq := congr_arg (· ^ 2) heq; rw [sq_sigmaOne, sq_sigmaTwo] at hsq
    have hcos : Real.cos (2 * β) = Real.cos (2 * (Real.pi / 3)) := by
      rw [cos_two_mul_pi_div_three]; linarith
    have h2β := Real.injOn_cos ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hcos
    linarith
  · rintro rfl; rw [sigmaOne, sigmaTwo, cos_two_mul_pi_div_three]; norm_num

/-- At $\beta = \pi / 3$, every point $\gamma_{\pi/3}(\theta)$ has Euclidean norm
$\sqrt{3 / 2}$. -/
theorem norm_gammaCurve_pi_div_three (θ : ℝ) :
    ‖gammaCurve (Real.pi / 3) θ‖ = Real.sqrt (3 / 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_gammaCurve, cos_two_mul_pi_div_three,
    show 2 * Real.sin (Real.pi / 3) ^ 2 = 3 / 2 by rw [Real.sq_sin_pi_div_three]; ring,
    show 3 / 2 * Real.sin (θ + Real.pi / 3) ^ 2 + (2 + -(1 / 2)) * Real.cos (θ + Real.pi / 3) ^ 2 =
      3 / 2 by linear_combination (3 / 2 : ℝ) * Real.sin_sq_add_cos_sq (θ + Real.pi / 3)]

/-- At $\beta = \pi / 3$, $\mathrm{range}(\gamma_{\pi/3})$ is the circle of radius $\sqrt{3/2}$
centered at $0$ inside $p_{\pi/3}$. -/
theorem range_gammaCurve_pi_div_three_eq_sphere_inter_plane :
    Set.range (gammaCurve (Real.pi / 3)) =
      Metric.sphere 0 (Real.sqrt (3 / 2)) ∩
        (ellipsePlane (Real.pi / 3) : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hsin : Real.sin (Real.pi / 3) ≠ 0 := by simp
  ext p
  rw [mem_range_gammaCurve_iff_ellipse_eq hsin, Set.mem_inter_iff, mem_sphere_zero_iff_norm,
    SetLike.mem_coe, and_comm]
  refine and_congr_left fun hp ↦ ?_
  have hparseval :
      inner ℝ p axisVecOne ^ 2 + inner ℝ p (axisVecTwo (Real.pi / 3)) ^ 2 = ‖p‖ ^ 2 := by
    have hsum := (ellipsePlaneOrthonormalBasis hsin).sum_sq_inner_left ⟨p, hp⟩
    rw [Fin.sum_univ_two] at hsum; simpa [Submodule.coe_inner] using hsum
  rw [sigmaOne, sigmaTwo, cos_two_mul_pi_div_three, show (1 : ℝ) - -(1 / 2) = 3 / 2 by norm_num,
    show (2 : ℝ) + -(1 / 2) = 3 / 2 by norm_num, div_pow, div_pow, ← add_div,
    Real.sq_sqrt (by norm_num), hparseval, div_eq_one_iff_eq (by norm_num),
    ← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 2),
    sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

/-- At $\beta = \pi / 3$, $\sigma_1(\pi/3)\sigma_2(\pi/3) = 3 / 2$. -/
theorem sigmaProduct_pi_div_three : sigmaOne (Real.pi / 3) * sigmaTwo (Real.pi / 3) = 3 / 2 := by
  rw [sigmaOne, sigmaTwo, cos_two_mul_pi_div_three, ← Real.sqrt_mul (by norm_num),
    show (1 - -(1 / 2 : ℝ)) * (2 + -(1 / 2)) = (3 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

/-- At $\beta = \pi / 3$, the enclosed ellipse area equals $\frac{3}{2}\pi$. -/
theorem ellipseArea_pi_div_three : ellipseArea (Real.pi / 3) = 3 / 2 * Real.pi := by
  rw [ellipseArea, mul_assoc, sigmaProduct_pi_div_three, mul_comm]

private lemma sq_sigmaProd_eq (β : ℝ) :
    (sigmaOne β * sigmaTwo β) ^ 2 = 9 / 4 - (Real.cos (2 * β) + 1 / 2) ^ 2 := by
  rw [mul_pow, sq_sigmaOne, sq_sigmaTwo]; ring

/-- Global area bound $\pi \sigma_1(\beta)\sigma_2(\beta) \le \frac{3}{2}\pi$ for all
$\beta \in \mathbb{R}$. -/
theorem ellipseArea_le_three_halves_pi (β : ℝ) : ellipseArea β ≤ 3 / 2 * Real.pi := by
  have hsq : (sigmaOne β * sigmaTwo β) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
    rw [sq_sigmaProd_eq]; linarith [sq_nonneg (Real.cos (2 * β) + 1 / 2)]
  have hprod : sigmaOne β * sigmaTwo β ≤ 3 / 2 := le_of_sq_le_sq hsq (by norm_num)
  rw [ellipseArea, mul_assoc]; linarith [mul_le_mul_of_nonneg_left hprod Real.pi_pos.le]

/-- On $[0, \pi / 2]$, the enclosed area is strictly less than at $\beta = \pi / 3$ whenever
$\beta \neq \pi / 3$. -/
theorem ellipseArea_lt_of_mem_Icc_ne {β : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2))
    (hne : β ≠ Real.pi / 3) : ellipseArea β < ellipseArea (Real.pi / 3) := by
  have hcos : Real.cos (2 * β) ≠ -(1 / 2 : ℝ) := fun h ↦ by
    rw [← cos_two_mul_pi_div_three] at h
    have h2β := Real.injOn_cos ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h
    exact hne (by linarith)
  have hpos : 0 < (Real.cos (2 * β) + 1 / 2) ^ 2 := sq_pos_of_ne_zero (fun h ↦ hcos (by linarith))
  have hsq : (sigmaOne β * sigmaTwo β) ^ 2 < (3 / 2 : ℝ) ^ 2 := by rw [sq_sigmaProd_eq]; linarith
  have hprod : sigmaOne β * sigmaTwo β < 3 / 2 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
  rw [ellipseArea, mul_assoc, ellipseArea_pi_div_three, mul_comm (3 / 2 : ℝ)]
  exact mul_lt_mul_of_pos_left hprod Real.pi_pos

/-- On $[0, \pi / 2]$, the two singular values of $\Phi_\beta$ coincide if and only if
$\beta = \pi / 3$. -/
theorem singularValues_phiMap_zero_eq_one_iff_of_mem_Icc {β : ℝ}
    (hβ : β ∈ Set.Icc 0 (Real.pi / 2)) :
    (phiMap β).singularValues 0 = (phiMap β).singularValues 1 ↔ β = Real.pi / 3 := by
  rw [singularValues_phiMap_zero, singularValues_phiMap_one]
  refine ⟨fun h ↦ (sigmaOne_eq_sigmaTwo_iff_of_mem_Icc hβ).mp ?_, fun h ↦ ?_⟩
  · rcases le_total (sigmaOne β) (sigmaTwo β) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle] at h; exact h.symm
    · rw [max_eq_left hle, min_eq_right hle] at h; exact h
  · rw [(sigmaOne_eq_sigmaTwo_iff_of_mem_Icc hβ).mpr h, max_self, min_self]

/-- On $[0, \pi / 2]$, the product of the two singular values of $\Phi_\beta$ has unique strict
maximum $3 / 2$ at $\beta = \pi / 3$. -/
theorem singularValues_phiMap_prod_lt_of_mem_Icc_ne {β : ℝ} (hβ : β ∈ Set.Icc 0 (Real.pi / 2))
    (hne : β ≠ Real.pi / 3) :
    (phiMap β).singularValues 0 * (phiMap β).singularValues 1 < 3 / 2 := by
  have hlt := ellipseArea_lt_of_mem_Icc_ne hβ hne
  rw [ellipseArea, mul_assoc, ellipseArea_pi_div_three, mul_comm (3 / 2 : ℝ)] at hlt
  rw [singularValues_phiMap_prod]
  exact lt_of_mul_lt_mul_left hlt Real.pi_pos.le

/-! ### Application to sampled harmonic bursts -/

/-- A three-dimensional lag-$\ell$ delay-embedded coordinate of a discretely sampled harmonic
signal $\cos(j\alpha)$ lies on $\gamma_{\ell\alpha}$ at angle $j\alpha$. -/
theorem sampledBurst_eq_gammaCurve (α : ℝ) (ℓ j : ℕ) :
    (!₂[Real.cos ((j : ℝ) * α), Real.cos (((j + ℓ : ℕ) : ℝ) * α),
        Real.cos (((j + 2 * ℓ : ℕ) : ℝ) * α)] : EuclideanSpace ℝ (Fin 3)) =
      gammaCurve ((ℓ : ℝ) * α) ((j : ℝ) * α) := by
  ext i; fin_cases i <;> simp <;> ring_nf

/-- A backward `delayEmbed` window of a scalar harmonic signal $\cos(n\alpha)$ at time
$t \ge 2\ell$ lies on $\gamma_{\ell\alpha}$ at angle $-t\alpha$. -/
theorem backwardSampledBurst_eq_gammaCurve (α : ℝ) {ℓ t : ℕ} (ht : 2 * ℓ ≤ t) :
    (!₂[delayEmbed (d := 1) (Q := 3) (fun n ↦ !₂[Real.cos ((n : ℝ) * α)]) ℓ t 0 0,
        delayEmbed (d := 1) (Q := 3) (fun n ↦ !₂[Real.cos ((n : ℝ) * α)]) ℓ t 1 0,
        delayEmbed (d := 1) (Q := 3) (fun n ↦ !₂[Real.cos ((n : ℝ) * α)]) ℓ t 2 0] :
        EuclideanSpace ℝ (Fin 3)) =
      gammaCurve ((ℓ : ℝ) * α) (-((t : ℝ) * α)) := by
  have h1 : ℓ ≤ t := by omega
  rw [fin3_ext_iff]; refine ⟨by simp [Real.cos_neg], ?_, ?_⟩
  · simp only [delayEmbed_apply, Fin.val_one, one_mul, PiLp.toLp_apply, mat3_one,
      gammaCurve_apply_one, Matrix.cons_val_zero]
    rw [Nat.cast_sub h1, ← Real.cos_neg (-((t : ℝ) * α) + (ℓ : ℝ) * α)]; ring_nf
  · simp only [delayEmbed_apply, Fin.val_two, PiLp.toLp_apply, mat3_two,
      gammaCurve_apply_two, Matrix.cons_val_zero]
    rw [Nat.cast_sub ht, ← Real.cos_neg (-((t : ℝ) * α) + 2 * ((ℓ : ℝ) * α))]
    push_cast; ring_nf

/-- Two discretely sampled harmonic bursts of distinct angular frequencies $\alpha_1 \neq \alpha_2$
embedded with common lag $\ell$ satisfying $0 < \ell\alpha_1, \ell\alpha_2 \le \pi / 2$ have
disjoint trajectories in $\mathbb{R}^3$. -/
theorem disjoint_sampledBursts_of_Ioc {α₁ α₂ : ℝ} {ℓ : ℕ}
    (h₁₀ : 0 < (ℓ : ℝ) * α₁) (h₁π : (ℓ : ℝ) * α₁ ≤ Real.pi / 2)
    (h₂₀ : 0 < (ℓ : ℝ) * α₂) (h₂π : (ℓ : ℝ) * α₂ ≤ Real.pi / 2) (hne : α₁ ≠ α₂) :
    Disjoint
      (Set.range fun j : ℕ ↦
        (!₂[Real.cos ((j : ℝ) * α₁), Real.cos (((j + ℓ : ℕ) : ℝ) * α₁),
          Real.cos (((j + 2 * ℓ : ℕ) : ℝ) * α₁)] : EuclideanSpace ℝ (Fin 3)))
      (Set.range fun j : ℕ ↦
        (!₂[Real.cos ((j : ℝ) * α₂), Real.cos (((j + ℓ : ℕ) : ℝ) * α₂),
          Real.cos (((j + 2 * ℓ : ℕ) : ℝ) * α₂)] : EuclideanSpace ℝ (Fin 3))) := by
  refine (disjoint_range_gammaCurve_of_Icc ⟨h₁₀.le, h₁π⟩ ⟨h₂₀.le, h₂π⟩
    (fun h ↦ hne (mul_left_cancel₀ (left_ne_zero_of_mul h₁₀.ne') h))).mono ?_ ?_
  · rintro _ ⟨j, rfl⟩; exact ⟨(j : ℝ) * α₁, (sampledBurst_eq_gammaCurve α₁ ℓ j).symm⟩
  · rintro _ ⟨j, rfl⟩; exact ⟨(j : ℝ) * α₂, (sampledBurst_eq_gammaCurve α₂ ℓ j).symm⟩

end Papers.arxiv_2308_04045
