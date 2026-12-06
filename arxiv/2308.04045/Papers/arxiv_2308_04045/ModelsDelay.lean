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
public import Papers.arxiv_2308_04045.NonautonomousModels

import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# General Takens Delay Embeddings and Models M & A Delay Geometry

This module formalizes Takens backward and forward time-delay embeddings (`delayEmbed`,
`forwardDelayEmbed`) and the quarter-period delay-embedding geometry for Models M and A from
`arXiv:2308.04045v1` (`main.tex`, lines 110–139, 181–193, Fig. 2), both for constant step-drift
`Δ` on the 2D cylinder `(x, θ)` and for general time-dependent drift `d : ℝ → ℝ` along
`modelMMap d α` trajectories (including `d(t) = t / 10`).

## Main declarations

* General time-delay embeddings: `delayEmbed`, `forwardDelayEmbed`,
  `delayEmbed_eq_forwardDelayEmbed_rev`, `delayEmbed_succ_add_lag`.
* Constant-step cylinder embeddings: `modelMDelay2`, `not_injective_modelMDelay2`, `modelMDelay3`,
  `injective_modelMDelay3`, `modelADelay2`, `injOn_modelADelay2`, `image_modelADelay2_zero_Icc`.
* Time-dependent drift embeddings: `modelMDelay3TwoStep`, `injective_modelMDelay3TwoStep`,
  `modelMTimeSeries`, `modelATimeSeries`, `forwardDelayEmbed_modelMTimeSeries_two`,
  `not_injective_forwardDelayEmbed_modelMTimeSeries_two`,
  `forwardDelayEmbed_modelMTimeSeries_three`,
  `injective_forwardDelayEmbed_modelMTimeSeries_three`, `forwardDelayEmbed_modelATimeSeries_two`,
  `injOn_forwardDelayEmbed_modelATimeSeries_two`,
  `injOn_trajectory_forwardDelayEmbed_modelATimeSeries_linearDrift`.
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

private lemma exists_mem_Ico_cos_sin_eq2 {v : EuclideanSpace ℝ (Fin 2)}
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
    obtain ⟨θ, _, hθ⟩ := exists_mem_Ico_cos_sin_eq2 hunit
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

/-- Generalized 3D quarter-period delay embedding of Model M with two distinct step drifts
`Δ₁, Δ₂`: `(x, θ) ↦ (h(x, θ), h(x + Δ₁, θ + π/2), h(x + Δ₁ + Δ₂, θ + π))`. -/
noncomputable def modelMDelay3TwoStep (Δ₁ Δ₂ : ℝ) (p : ℝ × AddCircle (2 * Real.pi)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[modelMObs p,
    modelMObs (p.1 + Δ₁, p.2 + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))),
    modelMObs (p.1 + Δ₁ + Δ₂, p.2 + (Real.pi : AddCircle (2 * Real.pi)))]

/-- `modelMDelay3 Δ` is the constant-step specialization `modelMDelay3TwoStep Δ Δ`. -/
theorem modelMDelay3_eq_twoStep (Δ : ℝ) :
    modelMDelay3 Δ = modelMDelay3TwoStep Δ Δ := by
  ext p i; fin_cases i <;> simp [modelMDelay3, modelMDelay3TwoStep]; ring_nf

/-- Three embedding dimensions uniquely recover `(x, θ)` of Model M for any pair of step drifts
`(Δ₁, Δ₂)`. -/
theorem injective_modelMDelay3TwoStep (Δ₁ Δ₂ : ℝ) :
    Function.Injective (modelMDelay3TwoStep Δ₁ Δ₂) := by
  rintro ⟨x₁, θ₁⟩ ⟨x₂, θ₂⟩ heq
  have h0 : x₁ + cosCircle θ₁ = x₂ + cosCircle θ₂ := by
    simpa [modelMDelay3TwoStep, modelMObs_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
  have h1 : x₁ + Δ₁ + cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      x₂ + Δ₁ + cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
    simpa [modelMDelay3TwoStep, modelMObs_apply] using
      congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
  have h2 : x₁ + Δ₁ + Δ₂ - cosCircle θ₁ = x₂ + Δ₁ + Δ₂ - cosCircle θ₂ := by
    have h2' := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
    simp only [modelMDelay3TwoStep, PiLp.toLp_apply, mat3_two, modelMObs_apply,
      cosCircle_add_pi_eq_neg] at h2'
    linarith
  have hx : x₁ = x₂ := by linarith
  have hc : cosCircle θ₁ = cosCircle θ₂ := by linarith
  have hs : cosCircle (θ₁ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      cosCircle (θ₂ + ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by linarith
  exact Prod.ext hx (eq_of_cosCircle_and_quarter_eq hc hs)

/-- Scalar `modelMObs` time series generated by iterating `modelMMap d α` from `(t, x, θ)`. -/
noncomputable def modelMTimeSeries (d : ℝ → ℝ) (α t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) (n : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  !₂[modelMObs ((modelMMap d α)^[n] (t, x, θ)).2]

/-- Scalar `modelAObs a` time series generated by iterating `modelMMap d α` from `(t, x, θ)`. -/
noncomputable def modelATimeSeries (a : ℝ) (d : ℝ → ℝ) (α t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) (n : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  !₂[modelAObs a ((modelMMap d α)^[n] (t, x, θ)).2]

private lemma cast_two_mul_addCircle (ℓ : ℕ) (α : ℝ)
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) :
    (((2 * ℓ : ℕ) : ℝ) * α : AddCircle (2 * Real.pi)) =
      (Real.pi : AddCircle (2 * Real.pi)) := by
  have h2 : (((2 * ℓ : ℕ) : ℝ) * α : ℝ) = (ℓ : ℝ) * α + (ℓ : ℝ) * α := by push_cast; ring
  rw [h2, AddCircle.coe_add, hℓ, ← AddCircle.coe_add,
    show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]

private lemma sum_range_two_mul_split (f : ℕ → ℝ) (ℓ : ℕ) :
    ∑ k ∈ Finset.range (2 * ℓ), f k =
      ∑ k ∈ Finset.range ℓ, f k + ∑ k ∈ Finset.range ℓ, f (ℓ + k) := by
  rw [two_mul, Finset.sum_range_add]

/-- 2D quarter-period `forwardDelayEmbed` of `modelMObs` along `modelMMap d α` equals
`modelMDelay2` with accumulated drift `∑ k < ℓ, d (t + k)`. -/
theorem forwardDelayEmbed_modelMTimeSeries_two {d : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (!₂[forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t x θ) ℓ 0 0 0,
        forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t x θ) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2)) =
      modelMDelay2 (∑ k ∈ Finset.range ℓ, d (t + k)) (x, θ) := by
  ext i; fin_cases i
  · simp [modelMTimeSeries, modelMDelay2]
  · simp [modelMTimeSeries, modelMDelay2, iterate_modelMMap, hℓ]

/-- For any time-dependent drift `d : ℝ → ℝ`, time `t`, and quarter-period lag `ℓ`, the 2D
quarter-period `forwardDelayEmbed` of Model M fails to be injective on `ℝ × AddCircle (2π)`. -/
theorem not_injective_forwardDelayEmbed_modelMTimeSeries_two (d : ℝ → ℝ) {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (t : ℝ) :
    ¬ Function.Injective (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t p.1 p.2) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2))) := by
  have hfun : (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 2) (modelMTimeSeries d α t p.1 p.2) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2))) =
      modelMDelay2 (∑ k ∈ Finset.range ℓ, d (t + k)) := by
    ext p i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (forwardDelayEmbed_modelMTimeSeries_two hℓ t p.1 p.2)
  rw [hfun]; exact not_injective_modelMDelay2 _

/-- 3D quarter-period `forwardDelayEmbed` of `modelMObs` along `modelMMap d α` equals
`modelMDelay3TwoStep` with step drifts `∑ k < ℓ, d (t + k)` and `∑ k < ℓ, d (t + ℓ + k)`. -/
theorem forwardDelayEmbed_modelMTimeSeries_three {d : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (!₂[forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t x θ) ℓ 0 0 0,
        forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t x θ) ℓ 0 1 0,
        forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t x θ) ℓ 0 2 0] :
        EuclideanSpace ℝ (Fin 3)) =
      modelMDelay3TwoStep (∑ k ∈ Finset.range ℓ, d (t + k))
        (∑ k ∈ Finset.range ℓ, d (t + ℓ + k)) (x, θ) := by
  ext i; fin_cases i
  · simp [modelMTimeSeries, modelMDelay3TwoStep]
  · simp [modelMTimeSeries, modelMDelay3TwoStep, iterate_modelMMap, hℓ]
  · simp only [Fin.reduceFinMk, forwardDelayEmbed_apply, Fin.val_two, zero_add,
      modelMTimeSeries, iterate_modelMMap, cast_two_mul_addCircle ℓ α hℓ,
      modelMDelay3TwoStep, PiLp.toLp_apply, mat3_two, Matrix.cons_val_zero]
    congr 2; rw [sum_range_two_mul_split (fun k ↦ d (t + k)) ℓ]
    simp_rw [Nat.cast_add, add_assoc]

/-- For any time-dependent drift `d : ℝ → ℝ`, time `t`, and quarter-period lag `ℓ`, the 3D
quarter-period `forwardDelayEmbed` of Model M is injective on `ℝ × AddCircle (2π)`. -/
theorem injective_forwardDelayEmbed_modelMTimeSeries_three (d : ℝ → ℝ) {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (t : ℝ) :
    Function.Injective (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 1 0,
          forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 2 0] :
        EuclideanSpace ℝ (Fin 3))) := by
  have hfun : (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 1 0,
          forwardDelayEmbed (Q := 3) (modelMTimeSeries d α t p.1 p.2) ℓ 0 2 0] :
        EuclideanSpace ℝ (Fin 3))) =
      modelMDelay3TwoStep (∑ k ∈ Finset.range ℓ, d (t + k))
        (∑ k ∈ Finset.range ℓ, d (t + ℓ + k)) := by
    ext p i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (forwardDelayEmbed_modelMTimeSeries_three hℓ t p.1 p.2)
  rw [hfun]; exact injective_modelMDelay3TwoStep _ _

/-- 2D quarter-period `forwardDelayEmbed` of `modelAObs a` along `modelMMap d α` equals
`modelADelay2 a` with step drift `∑ k < ℓ, d (t + k)`. -/
theorem forwardDelayEmbed_modelATimeSeries_two (a : ℝ) {d : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (t x : ℝ)
    (θ : AddCircle (2 * Real.pi)) :
    (!₂[forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t x θ) ℓ 0 0 0,
        forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t x θ) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2)) =
      modelADelay2 a (∑ k ∈ Finset.range ℓ, d (t + k)) (x, θ) := by
  ext i; fin_cases i
  · simp [modelATimeSeries, modelADelay2]
  · simp [modelATimeSeries, modelADelay2, iterate_modelMMap, hℓ]

/-- For any time-dependent drift `d : ℝ → ℝ` with nonnegative `ℓ`-step increment
`0 ≤ ∑ k < ℓ, d (t + k)`, the 2D quarter-period `forwardDelayEmbed` of Model A is injective on
`{p | 0 < a + p.1}`. -/
theorem injOn_forwardDelayEmbed_modelATimeSeries_two (a : ℝ) {d : ℝ → ℝ} {α : ℝ} {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) {t : ℝ}
    (hd : 0 ≤ ∑ k ∈ Finset.range ℓ, d (t + k)) :
    Set.InjOn (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t p.1 p.2) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2)))
      {p : ℝ × AddCircle (2 * Real.pi) | 0 < a + p.1} := by
  have hfun : (fun p : ℝ × AddCircle (2 * Real.pi) ↦
      (!₂[forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t p.1 p.2) ℓ 0 0 0,
          forwardDelayEmbed (Q := 2) (modelATimeSeries a d α t p.1 p.2) ℓ 0 1 0] :
        EuclideanSpace ℝ (Fin 2))) =
      modelADelay2 a (∑ k ∈ Finset.range ℓ, d (t + k)) := by
    ext p i; exact congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (forwardDelayEmbed_modelATimeSeries_two a hℓ t p.1 p.2)
  rw [hfun]; exact injOn_modelADelay2 hd

private lemma not_modelADelay2_eq_of_lt {r₁ r₂ Δ₁ Δ₂ c₁ s₁ c₂ s₂ : ℝ}
    (hr₁ : 0 < r₁) (hΔ₁ : 0 ≤ Δ₁) (hr : r₁ < r₂) (hΔ : Δ₁ ≤ Δ₂)
    (hu₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (hu₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (h0 : r₁ * c₁ = r₂ * c₂) (h1 : (r₁ + Δ₁) * s₁ = (r₂ + Δ₂) * s₂) : False := by
  have hsq0 : r₁ ^ 2 * c₁ ^ 2 = r₂ ^ 2 * c₂ ^ 2 := by linear_combination (r₁ * c₁ + r₂ * c₂) * h0
  have hsq1 : (r₁ + Δ₁) ^ 2 * s₁ ^ 2 = (r₂ + Δ₂) ^ 2 * s₂ ^ 2 := by
    linear_combination ((r₁ + Δ₁) * s₁ + (r₂ + Δ₂) * s₂) * h1
  have hdiff : (r₁ + Δ₁) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) * c₂ ^ 2 +
      r₁ ^ 2 * ((r₂ + Δ₂) ^ 2 - (r₁ + Δ₁) ^ 2) * s₂ ^ 2 = 0 := by
    linear_combination (r₁ + Δ₁) ^ 2 * r₁ ^ 2 * (hu₁.trans hu₂.symm) -
      (r₁ + Δ₁) ^ 2 * hsq0 - r₁ ^ 2 * hsq1
  have hd1 : 0 < (r₁ + Δ₁) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) :=
    mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith)
  have hd2 : 0 < r₁ ^ 2 * ((r₂ + Δ₂) ^ 2 - (r₁ + Δ₁) ^ 2) :=
    mul_pos (sq_pos_of_pos hr₁) (by nlinarith)
  rcases eq_or_lt_of_le (sq_nonneg c₂) with hc₂ | hc₂
  · have hs₂ : s₂ ^ 2 = 1 := by linarith [hu₂, hc₂]
    rw [← hc₂, hs₂, mul_zero, zero_add, mul_one] at hdiff; linarith
  · have hpos1 : 0 < (r₁ + Δ₁) ^ 2 * (r₂ ^ 2 - r₁ ^ 2) * c₂ ^ 2 := mul_pos hd1 hc₂
    have hnn2 : 0 ≤ r₁ ^ 2 * ((r₂ + Δ₂) ^ 2 - (r₁ + Δ₁) ^ 2) * s₂ ^ 2 :=
      mul_nonneg hd2.le (sq_nonneg s₂)
    linarith

private lemma forwardDelayEmbed_modelATimeSeries_linearDrift_shift
    {a α t₀ x₀ : ℝ} (θ₀ : AddCircle (2 * Real.pi)) {ℓ : ℕ}
    (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) (k : ℕ) :
    (!₂[forwardDelayEmbed (Q := 2) (modelATimeSeries a (fun s ↦ s / 10) α t₀ x₀ θ₀) ℓ k 0 0,
        forwardDelayEmbed (Q := 2) (modelATimeSeries a (fun s ↦ s / 10) α t₀ x₀ θ₀) ℓ k 1 0] :
      EuclideanSpace ℝ (Fin 2)) =
    modelADelay2 a (∑ j ∈ Finset.range ℓ, (t₀ + k + j) / 10)
      (x₀ + ∑ j ∈ Finset.range k, (t₀ + j) / 10,
        θ₀ + ((k * α : ℝ) : AddCircle (2 * Real.pi))) := by
  ext i; fin_cases i
  · simp [modelATimeSeries, modelADelay2, iterate_modelMMap]
  · simp only [Fin.mk_one, forwardDelayEmbed_apply, Fin.val_one, one_mul,
      modelATimeSeries, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      iterate_modelMMap, modelADelay2_apply_one, modelAObs_apply]
    have hsum : ∑ j ∈ Finset.range (k + ℓ), (t₀ + (j : ℝ)) / 10 =
        ∑ j ∈ Finset.range k, (t₀ + (j : ℝ)) / 10 +
          ∑ j ∈ Finset.range ℓ, (t₀ + (k : ℝ) + (j : ℝ)) / 10 := by
      rw [Finset.sum_range_add]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    have hθ : θ₀ + (((k + ℓ : ℕ) : ℝ) * α : AddCircle (2 * Real.pi)) =
        θ₀ + ((k : ℝ) * α : AddCircle (2 * Real.pi)) +
          ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by
      push_cast; rw [add_mul, AddCircle.coe_add, hℓ, add_assoc]
    rw [hsum, hθ, add_assoc x₀]

private lemma sum_linearDrift_lt_of_lt {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {m n : ℕ}
    (hm : 1 ≤ m) (hlt : m < n) :
    ∑ j ∈ Finset.range m, (t₀ + (j : ℝ)) / 10 <
      ∑ j ∈ Finset.range n, (t₀ + (j : ℝ)) / 10 := by
  rw [← Nat.add_sub_cancel' hlt.le, Finset.sum_range_add]
  have hnm : 0 < n - m := Nat.sub_pos_of_lt hlt
  have hpos_tail : 0 < ∑ j ∈ Finset.range (n - m), (t₀ + ((m + j : ℕ) : ℝ)) / 10 := by
    rw [← Nat.succ_pred_eq_of_pos hnm, Finset.sum_range_succ']
    have hnn : 0 ≤ ∑ j ∈ Finset.range (n - m).pred,
        (t₀ + ((m + (j + 1) : ℕ) : ℝ)) / 10 :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    simp only [add_zero]; linarith
  linarith

/-- Along a trajectory of `modelMMap (fun s ↦ s / 10) α` (as in Fig. 2) starting at `t₀ ≥ 0`
with `0 < a + x₀` and quarter-period lag `ℓ`, the 2D delay embedding is injective on time indices
`n ≥ 1`. -/
theorem injOn_trajectory_forwardDelayEmbed_modelATimeSeries_linearDrift
    {a α t₀ x₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx₀ : 0 < a + x₀) (θ₀ : AddCircle (2 * Real.pi))
    {ℓ : ℕ} (hℓ : ((ℓ : ℝ) * α : AddCircle (2 * Real.pi)) =
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) :
    Set.InjOn (fun n : ℕ ↦
      (!₂[forwardDelayEmbed (Q := 2) (modelATimeSeries a (fun s ↦ s / 10) α t₀ x₀ θ₀) ℓ n 0 0,
          forwardDelayEmbed (Q := 2) (modelATimeSeries a (fun s ↦ s / 10) α t₀ x₀ θ₀) ℓ n 1 0] :
        EuclideanSpace ℝ (Fin 2))) (Set.Ici 1) := by
  intro m hm n hn heq
  dsimp only at heq
  by_contra hne
  wlog hlt : m < n generalizing m n
  · exact this (m := n) (n := m) hn hm heq.symm (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  rw [forwardDelayEmbed_modelATimeSeries_linearDrift_shift θ₀ hℓ m,
    forwardDelayEmbed_modelATimeSeries_linearDrift_shift θ₀ hℓ n] at heq
  have hx_nn : 0 ≤ ∑ j ∈ Finset.range m, (t₀ + (j : ℝ)) / 10 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hΔ_nn : 0 ≤ ∑ j ∈ Finset.range ℓ, (t₀ + (m : ℝ) + (j : ℝ)) / 10 :=
    Finset.sum_nonneg fun j _ ↦ by positivity
  have hΔ_le : ∑ j ∈ Finset.range ℓ, (t₀ + (m : ℝ) + (j : ℝ)) / 10 ≤
      ∑ j ∈ Finset.range ℓ, (t₀ + (n : ℝ) + (j : ℝ)) / 10 :=
    Finset.sum_le_sum fun j _ ↦ by gcongr
  have hx_lt := sum_linearDrift_lt_of_lt ht₀ hm hlt
  have h0' : (a + x₀ + ∑ j ∈ Finset.range m, (t₀ + (j : ℝ)) / 10) *
      cosCircle (θ₀ + ((m * α : ℝ) : AddCircle (2 * Real.pi))) =
      (a + x₀ + ∑ j ∈ Finset.range n, (t₀ + (j : ℝ)) / 10) *
      cosCircle (θ₀ + ((n * α : ℝ) : AddCircle (2 * Real.pi))) := by
    simpa [add_assoc] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1' : (a + x₀ + ∑ j ∈ Finset.range m, (t₀ + (j : ℝ)) / 10 +
      ∑ j ∈ Finset.range ℓ, (t₀ + (m : ℝ) + (j : ℝ)) / 10) *
      cosCircle (θ₀ + ((m * α : ℝ) : AddCircle (2 * Real.pi)) +
        ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) =
      (a + x₀ + ∑ j ∈ Finset.range n, (t₀ + (j : ℝ)) / 10 +
      ∑ j ∈ Finset.range ℓ, (t₀ + (n : ℝ) + (j : ℝ)) / 10) *
      cosCircle (θ₀ + ((n * α : ℝ) : AddCircle (2 * Real.pi)) +
        ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))) := by
    simpa [add_assoc] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  exact not_modelADelay2_eq_of_lt (by linarith) hΔ_nn (by linarith) hΔ_le
    (cosCircle_sq_add_quarter_sq _) (cosCircle_sq_add_quarter_sq _) h0' h1'

end ModelsMAndADelay

end Papers.arxiv_2308_04045
