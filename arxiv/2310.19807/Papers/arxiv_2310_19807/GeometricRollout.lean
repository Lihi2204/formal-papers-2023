module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangchen Lan, Han Wang, James Anderson,
   Christopher Brinton, Vaneet Aggarwal, "Improved Communication Efficiency in Federated Natural
   Policy Gradient via ADMM-based Gradient Updates", arXiv:2310.19807 (v1),
   https://arxiv.org/abs/2310.19807. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19807.PolicySmoothness

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Topology.Bases
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Carathéodory Joint Measurability and Geometric-Horizon Trajectory Advantage Rollout

Carathéodory joint measurability on `EuclideanSpace ℝ (Fin d) × α`, a concrete geometric-horizon
trajectory rollout advantage estimator (Agarwal et al. 2021, Algorithm 3 style) without an exact
advantage oracle, unbiasedness and uniform bounds, and kernel measurability under standard Lean
axioms.

## Main declarations

- `measurable_uncurry_of_continuous_of_measurable`: Carathéodory joint measurability.
- `GeomTrajSpace`, `trajStepMeasure`, `trajStepMeasure_map_last`, `geomTrajMeasure`,
  `geomActionTrajMeasure`, `GeomAdvSample`, `geomAdvantageMeasure`: trajectory rollout laws.
- `geomQEst`, `geomVEst`, `geomAdvantageEst`, `measurable_geomAdvantageEst`,
  `abs_geomAdvantageEst_le`, `integral_geomAdvantageEst`: unbiased bounded advantage estimator.
- `measurable_visitationMeasure`, `measurable_geomTrajMeasure`,
  `measurable_geomActionTrajMeasure`, `measurable_geomAdvantageMeasure`: kernel measurability.

## Source correspondence

Anchored to `main.tex` (`arXiv:2310.19807v1`, Sections 2 and 4):
`\label{visitation}`, and `\label{assume:policy}`.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2310_19807

/-! ### Carathéodory joint measurability on `EuclideanSpace ℝ (Fin d) × α` -/

section Caratheodory

/-- Carathéodory joint measurability: if `f : EuclideanSpace ℝ (Fin d) → α → E` is measurable in
`a : α` for every `θ` and continuous in `θ` for every `a`, then `fun p ↦ f p.1 p.2` is jointly
measurable on `EuclideanSpace ℝ (Fin d) × α`. -/
theorem measurable_uncurry_of_continuous_of_measurable {α E : Type*} [MeasurableSpace α]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → α → E}
    (hf_meas : ∀ θ, Measurable (f θ)) (hf_cont : ∀ a, Continuous (fun θ ↦ f θ a)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × α ↦ f p.1 p.2) := by
  classical
  obtain ⟨s, hs⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d))
  let idx (n : ℕ) (θ : EuclideanSpace ℝ (Fin d)) : ℕ :=
    Nat.find (hs.exists_dist_lt θ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hidx_meas (n m : ℕ) : MeasurableSet ((idx n) ⁻¹' {m}) := by
    rw [show (idx n) ⁻¹' {m} = Metric.ball (s m) (1 / ((n : ℝ) + 1)) ∩
        ⋂ j : Fin m, (Metric.ball (s j.1) (1 / ((n : ℝ) + 1)))ᶜ by
      ext θ
      simp only [Set.mem_preimage, Set.mem_singleton_iff, idx, Nat.find_eq_iff,
        Set.mem_inter_iff, Metric.mem_ball, Set.mem_iInter, Set.mem_compl_iff]
      exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun j ↦ h₂ j.1 j.2⟩,
        fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun j hj ↦ h₂ ⟨j, hj⟩⟩⟩]
    exact Metric.isOpen_ball.measurableSet.inter
      (MeasurableSet.iInter fun _ ↦ Metric.isOpen_ball.measurableSet.compl)
  let g (n : ℕ) (p : EuclideanSpace ℝ (Fin d) × α) : E := f (s (idx n p.1)) p.2
  have hg_meas : ∀ n, Measurable (g n) := fun n U hU ↦ by
    rw [show g n ⁻¹' U = ⋃ m : ℕ, ((idx n) ⁻¹' {m}) ×ˢ ((f (s m)) ⁻¹' U) by
      ext p; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, g]
      exact ⟨fun hp ↦ ⟨idx n p.1, rfl, hp⟩, fun ⟨m, hm, hp⟩ ↦ hm ▸ hp⟩]
    exact MeasurableSet.iUnion fun m ↦ (hidx_meas n m).prod (hf_meas (s m) hU)
  refine measurable_of_tendsto_metrizable hg_meas ?_
  rw [tendsto_pi_nhds]; intro p
  refine ((hf_cont p.2).tendsto p.1).comp (tendsto_iff_dist_tendsto_zero.mpr ?_)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [dist_comm]
  exact (Nat.find_spec
    (hs.exists_dist_lt p.1 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))).le

end Caratheodory

/-! ### Private measurability and total-variation helpers -/

section Helpers

private theorem integrable_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {B : ℝ} (hfB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hfB x)

private theorem abs_integral_le_of_abs_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} {B : ℝ} (hfB : ∀ x, |f x| ≤ B) :
    |∫ x, f x ∂μ| ≤ B := by
  have h : ‖∫ x, f x ∂μ‖ ≤ B * μ.real Set.univ :=
    norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hfB x)
  simpa using h

private theorem continuous_of_lip {E : Type*} [SeminormedAddCommGroup E] (C : ℝ) (hC : 0 ≤ C)
    {f : E → ℝ} (hf : ∀ x y, |f x - f y| ≤ C * ‖x - y‖) : Continuous f := by
  rw [Metric.continuous_iff]; intro x ε hε
  refine ⟨ε / (C + 1), div_pos hε (by linarith), fun y hy ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hy
  have h1 : ‖y - x‖ * (C + 1) < ε := (lt_div_iff₀ (by linarith)).mp hy
  exact (hf y x).trans_lt (by nlinarith [norm_nonneg (y - x)])

private theorem measurable_const_fin1 {X : Type*} [MeasurableSpace X] :
    Measurable (fun (x : X) (_ : Fin 1) ↦ x) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

private theorem measurable_finCons {X : Type*} [MeasurableSpace X] (t : ℕ) (x : X) :
    Measurable (Fin.cons (α := fun _ ↦ X) x : (Fin t → X) → Fin (t + 1) → X) :=
  measurable_pi_iff.mpr fun j ↦ Fin.cases (by simpa only [Fin.cons_zero] using measurable_const)
    (fun i ↦ by simpa only [Fin.cons_succ] using measurable_pi_apply i) j

private theorem measurable_finCons_prod {X : Type*} [MeasurableSpace X] (t : ℕ) :
    Measurable (fun q : X × (Fin t → X) ↦ Fin.cons (α := fun _ ↦ X) q.1 q.2) :=
  measurable_pi_iff.mpr fun j ↦ Fin.cases (by simpa only [Fin.cons_zero] using measurable_fst)
    (fun i ↦ by simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd) j

private theorem sum_abs_policy_sub_le {S A : Type*} {d : ℕ} [Fintype A]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) (s : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    ∑ a : A, |(π θ₁ s a).toReal - (π θ₂ s a).toReal| ≤ G * ‖θ₁ - θ₂‖ := by
  let σ (a : A) : ℝ := if 0 ≤ (π θ₁ s a).toReal - (π θ₂ s a).toReal then 1 else -1
  let f (θ : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ a : A, σ a * (π θ s a).toReal
  have hf_deriv (θ : _) : HasFDerivAt f
      (innerSL ℝ (∑ a : A, σ a • ((π θ s a).toReal • score θ s a))) θ := by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun a (_ : a ∈ Finset.univ) ↦
      ((hgrad θ s a).const_mul (σ a)).congr_fderiv (by rw [← map_smul (innerSL ℝ)])
    rwa [← map_sum (innerSL ℝ) _ Finset.univ] at h
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (C := G)
    (fun θ _ ↦ (hf_deriv θ).differentiableAt) (fun θ _ ↦ by
      rw [(hf_deriv θ).fderiv, innerSL_apply_norm]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans
        ((Finset.sum_mul _ _ _).symm.trans_le (by rw [sum_pmf_toReal (π θ s), one_mul])))
      have hσ : |σ a| = 1 := by dsimp only [σ]; split_ifs <;> norm_num
      rw [norm_smul, Real.norm_eq_abs, hσ, one_mul, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hG θ s a) ENNReal.toReal_nonneg)
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
  rwa [show f θ₁ - f θ₂ = ∑ a : A, |(π θ₁ s a).toReal - (π θ₂ s a).toReal| by
      dsimp only [f]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← mul_sub]; dsimp only [σ]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (not_le.mp h)],
    Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at hmvt

private theorem abs_sum_pmf_mul_sub_le {α : Type*} [Fintype α] (μ₁ μ₂ : PMF α)
    {g₁ g₂ : α → ℝ} {Δ B C : ℝ} (hB0 : 0 ≤ B)
    (hΔ : ∀ a, |g₁ a - g₂ a| ≤ Δ) (hg₂ : ∀ a, |g₂ a| ≤ B)
    (hμ : ∑ a : α, |(μ₁ a).toReal - (μ₂ a).toReal| ≤ C) :
    |∑ a : α, (μ₁ a).toReal * g₁ a - ∑ a : α, (μ₂ a).toReal * g₂ a| ≤ Δ + C * B := by
  rw [show ∑ a : α, (μ₁ a).toReal * g₁ a - ∑ a : α, (μ₂ a).toReal * g₂ a =
      ∑ a : α, (μ₁ a).toReal * (g₁ a - g₂ a) +
        ∑ a : α, ((μ₁ a).toReal - (μ₂ a).toReal) * g₂ a by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (abs_add_le _ _).trans (add_le_add
    ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, sum_pmf_toReal μ₁, one_mul])))
    ((Finset.abs_sum_le_sum_abs _ _).trans (((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm).trans (mul_le_mul_of_nonneg_right hμ hB0))))
  · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hΔ a) ENNReal.toReal_nonneg
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg₂ a) (abs_nonneg _)

private theorem abs_tsum_le_of_le {u b : ℕ → ℝ} (hb : Summable b) (hu : ∀ t, |u t| ≤ b t) :
    |∑' t : ℕ, u t| ≤ ∑' t : ℕ, b t := by
  have hn := Summable.of_nonneg_of_le (fun t ↦ norm_nonneg (u t)) (fun t ↦ by simpa using hu t) hb
  exact (Real.norm_eq_abs _).symm.trans_le
    ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun t ↦ by simpa using hu t) hb))

private theorem hasSum_geom_mul_add_one {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    HasSum (fun t : ℕ ↦ γ ^ t * ((t : ℝ) + 1)) (1 / (1 - γ) ^ 2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hr : ‖γ‖ < 1 := by rwa [Real.norm_of_nonneg hγ0]
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).add (hasSum_geometric_of_lt_one hγ0 hγ1)
  exact (show γ / (1 - γ) ^ 2 + (1 - γ)⁻¹ = 1 / (1 - γ) ^ 2 by field_simp [h1γ.ne']; ring) ▸
    h.congr_fun fun _ ↦ by ring

end Helpers

/-! ### Geometric-horizon trajectory space, rollout laws, and advantage estimator -/

section GeometricTrajectories

/-- Space of finite-length state-action trajectory prefixes `(t, (s₀, a₀), …, (s_t, a_t))`. -/
abbrev GeomTrajSpace (S A : Type*) := Σ t : ℕ, (Fin (t + 1) → S × A)

/-- Scoped measurable space instance on `Option α` induced by `Option.some`. -/
scoped instance instMeasurableSpaceOption {α : Type*} [m : MeasurableSpace α] :
    MeasurableSpace (Option α) :=
  m.map Option.some

private theorem measurable_option_some {α : Type*} [MeasurableSpace α] :
    Measurable (Option.some : α → Option α) := fun _ hs ↦ hs

private theorem measurable_option_elim {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f₀ : β → γ} {g : α → γ} (hf₀ : Measurable f₀) (hg : Measurable g) :
    Measurable (fun p : β × Option α ↦ Option.elim p.2 (f₀ p.1) g) := fun U hU ↦ by
  rw [show (fun p : β × Option α ↦ Option.elim p.2 (f₀ p.1) g) ⁻¹' U =
      ((f₀ ⁻¹' U) ×ˢ {none}) ∪ (Set.univ ×ˢ {o : Option α | ∃ x, o = some x ∧ g x ∈ U}) by
    ext ⟨b, o⟩; cases o <;> simp]
  refine ((hf₀ hU).prod ?_).union (MeasurableSet.univ.prod ?_)
  · change MeasurableSet (Option.some ⁻¹' ({none} : Set (Option α)))
    rw [show Option.some ⁻¹' ({none} : Set (Option α)) = ∅ by ext; simp]
    exact MeasurableSet.empty
  · change MeasurableSet (Option.some ⁻¹' _)
    rw [show Option.some ⁻¹' {o : Option α | ∃ x : α, o = some x ∧ g x ∈ U} = g ⁻¹' U by ext; simp]
    exact hg hU

private theorem measurable_geomTrajMk {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (t : ℕ) : Measurable (fun τ : Fin (t + 1) → S × A ↦ (⟨t, τ⟩ : GeomTrajSpace S A)) :=
  Measurable.of_le_map (iInf_le _ t)

private theorem measurable_geomTraj_fun {S A γ : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace γ] {f : GeomTrajSpace S A → γ}
    (hf : ∀ t : ℕ, Measurable (fun τ : Fin (t + 1) → S × A ↦ f ⟨t, τ⟩)) : Measurable f :=
  Measurable.of_comap_le <| le_iInf fun t ↦ MeasurableSpace.comap_le_iff_le_map.2 (hf t)

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Probability law of a `(t + 1)`-step state-action trajectory prefix starting from `s₀` under
transition kernel `P` and stochastic policy `π`. -/
noncomputable def trajStepMeasure (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A) :
    (t : ℕ) → S → Measure (Fin (t + 1) → S × A)
  | 0, s₀ => (policyActionMeasure π s₀).map (fun p _ ↦ p)
  | t + 1, s₀ =>
    (policyActionMeasure π s₀).bind fun p ↦
      (P p).bind fun s₁ ↦ (trajStepMeasure P π t s₁).map (Fin.cons (α := fun _ ↦ S × A) p)

@[simp]
theorem trajStepMeasure_zero (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A) (s₀ : S) :
    trajStepMeasure P π 0 s₀ = (policyActionMeasure π s₀).map (fun p _ ↦ p) := by
  rw [trajStepMeasure]

@[simp]
theorem trajStepMeasure_succ (P : ProbabilityTheory.Kernel (S × A) S) (π : S → PMF A)
    (t : ℕ) (s₀ : S) :
    trajStepMeasure P π (t + 1) s₀ =
      (policyActionMeasure π s₀).bind fun p ↦
        (P p).bind fun s₁ ↦ (trajStepMeasure P π t s₁).map (Fin.cons (α := fun _ ↦ S × A) p) := by
  rw [trajStepMeasure]

private theorem isProbabilityMeasure_bind_of_isProb {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {K : α → Measure β}
    (hK_meas : Measurable K) (hK_prob : ∀ x, IsProbabilityMeasure (K x)) :
    IsProbabilityMeasure (μ.bind K) :=
  ⟨by rw [Measure.bind_apply MeasurableSet.univ hK_meas.aemeasurable]
      have hfun : (fun x ↦ K x Set.univ) = fun _ ↦ 1 :=
        funext fun x ↦ by have := hK_prob x; exact measure_univ
      rw [hfun]; simp⟩

private noncomputable def trajStepNextKernel (P : ProbabilityTheory.Kernel (S × A) S)
    {t : ℕ} {f : S → Measure (Fin (t + 1) → S × A)}
    (hf_meas : Measurable f) : ProbabilityTheory.Kernel (S × A) (Fin (t + 1) → S × A) :=
  ⟨fun p ↦ (P p).bind f, (Measure.measurable_bind' hf_meas).comp P.measurable⟩

private theorem isMarkovKernel_trajStepNextKernel (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {t : ℕ} {f : S → Measure (Fin (t + 1) → S × A)}
    (hf_meas : Measurable f) (hf_prob : ∀ s₁, IsProbabilityMeasure (f s₁)) :
    ProbabilityTheory.IsMarkovKernel (trajStepNextKernel P hf_meas) :=
  ⟨fun p ↦ isProbabilityMeasure_bind_of_isProb (P p) hf_meas hf_prob⟩

private theorem measurable_trajStepInner (P : ProbabilityTheory.Kernel (S × A) S)
    [ProbabilityTheory.IsMarkovKernel P] {t : ℕ} {f : S → Measure (Fin (t + 1) → S × A)}
    (hf_meas : Measurable f) (hf_prob : ∀ s₁, IsProbabilityMeasure (f s₁)) :
    Measurable (fun p : S × A ↦ (P p).bind fun s₁ ↦
      (f s₁).map (Fin.cons (α := fun _ ↦ S × A) p)) := by
  have := isMarkovKernel_trajStepNextKernel P hf_meas hf_prob
  simp_rw [show ∀ p : S × A, (P p).bind (fun s₁ ↦
        (f s₁).map (Fin.cons (α := fun _ ↦ S × A) p)) =
      (trajStepNextKernel P hf_meas p).map (Fin.cons (α := fun _ ↦ S × A) p) from fun p ↦
    (Measure.map_bind hf_meas.aemeasurable (measurable_finCons (t + 1) p).aemeasurable).symm]
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  simp_rw [show ∀ p : S × A, ((trajStepNextKernel P hf_meas p).map
        (Fin.cons (α := fun _ ↦ S × A) p)) u =
      ∫⁻ τ : Fin (t + 1) → S × A, u.indicator 1 (Fin.cons (α := fun _ ↦ S × A) p τ)
        ∂(trajStepNextKernel P hf_meas p) from fun p ↦ by
    rw [Measure.map_apply (measurable_finCons (t + 1) p) hu,
      ← lintegral_indicator_one (measurable_finCons (t + 1) p hu)]; rfl]
  exact Measurable.lintegral_kernel_prod_right' (κ := trajStepNextKernel P hf_meas)
    ((measurable_one.indicator hu).comp (measurable_finCons_prod (t + 1)))

private theorem trajStepMeasure_measurable_and_isProb [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    ∀ t : ℕ, Measurable (trajStepMeasure P π t) ∧
      ∀ s₀ : S, IsProbabilityMeasure (trajStepMeasure P π t s₀)
  | 0 => ⟨(Measure.measurable_map _ measurable_const_fin1).comp
      (measurable_policyActionMeasure π hπ_meas), fun s₀ ↦ by
    rw [trajStepMeasure_zero]; have :=
      isProbabilityMeasure_policyActionMeasure π s₀; infer_instance⟩
  | t + 1 => by
    obtain ⟨ih_meas, ih_prob⟩ := trajStepMeasure_measurable_and_isProb P π hπ_meas t
    have hinner := measurable_trajStepInner P ih_meas ih_prob
    refine ⟨(Measure.measurable_bind' hinner).comp (measurable_policyActionMeasure π hπ_meas),
      fun s₀ ↦ ?_⟩
    have := isProbabilityMeasure_policyActionMeasure π s₀
    refine isProbabilityMeasure_bind_of_isProb _ hinner fun p ↦ ?_
    rw [← Measure.map_bind ih_meas.aemeasurable (measurable_finCons (t + 1) p).aemeasurable]
    have : IsProbabilityMeasure ((P p).bind (trajStepMeasure P π t)) :=
      (isMarkovKernel_trajStepNextKernel P ih_meas ih_prob).isProbabilityMeasure p
    exact ⟨by rw [Measure.map_apply (measurable_finCons (t + 1) p) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Measurability of `trajStepMeasure P π t` as a map `S → Measure (Fin (t + 1) → S × A)`. -/
theorem measurable_trajStepMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) :
    Measurable (trajStepMeasure P π t) :=
  (trajStepMeasure_measurable_and_isProb P π hπ_meas t).1

/-- Each `trajStepMeasure P π t s₀` is a probability measure. -/
theorem isProbabilityMeasure_trajStepMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (t : ℕ) (s₀ : S) :
    IsProbabilityMeasure (trajStepMeasure P π t s₀) :=
  (trajStepMeasure_measurable_and_isProb P π hπ_meas t).2 s₀

/-- Pushing `trajStepMeasure P π t s₀` forward to its terminal state-action pair `(s_t, a_t)`
equals `stateActionDist P π t s₀`. -/
theorem trajStepMeasure_map_last [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    ∀ (t : ℕ) (s₀ : S),
      (trajStepMeasure P π t s₀).map (fun τ ↦ τ (Fin.last t)) = stateActionDist P π t s₀
  | 0, s₀ => by
    rw [trajStepMeasure_zero,
      Measure.map_map (measurable_pi_apply (Fin.last 0)) measurable_const_fin1,
      show (fun τ : Fin 1 → S × A ↦ τ (Fin.last 0)) ∘ (fun p (_ : Fin 1) ↦ p) = id from rfl,
      Measure.map_id, stateActionDist_def, stateDist_zero,
      Measure.dirac_bind (measurable_policyActionMeasure π hπ_meas)]
  | t + 1, s₀ => by
    have htraj_m := measurable_trajStepMeasure P π hπ_meas t
    rw [trajStepMeasure_succ, Measure.map_bind (measurable_trajStepInner P htraj_m
        (isProbabilityMeasure_trajStepMeasure P π hπ_meas t)).aemeasurable
      (measurable_pi_apply (Fin.last (t + 1))).aemeasurable]
    simp_rw [show ∀ p : S × A, ((P p).bind (fun s₁ ↦
        (trajStepMeasure P π t s₁).map (Fin.cons (α := fun _ ↦ S × A) p))).map
          (fun τ ↦ τ (Fin.last (t + 1))) =
        (P p).bind (stateActionDist P π t) from fun p ↦ by
      have hmap_m : Measurable (fun s₁ ↦
          (trajStepMeasure P π t s₁).map (Fin.cons (α := fun _ ↦ S × A) p)) :=
        (Measure.measurable_map _ (measurable_finCons (t + 1) p)).comp htraj_m
      rw [Measure.map_bind hmap_m.aemeasurable
        (measurable_pi_apply (Fin.last (t + 1))).aemeasurable]
      congr 1; funext s₁
      rw [Measure.map_map (measurable_pi_apply (Fin.last (t + 1))) (measurable_finCons (t + 1) p),
        show ((fun τ : Fin (t + 2) → S × A ↦ τ (Fin.last (t + 1))) ∘
              Fin.cons (α := fun _ ↦ S × A) p) =
            fun τ ↦ τ (Fin.last t) from funext fun τ ↦ by
          change (Fin.cons (α := fun _ ↦ S × A) p τ) (Fin.last (t + 1)) = τ (Fin.last t)
          rw [← Fin.succ_last t, Fin.cons_succ],
        trajStepMeasure_map_last P π hπ_meas t s₁]]
    rw [← Measure.bind_bind P.aemeasurable (measurable_stateActionDist P π hπ_meas t).aemeasurable,
      ← stepStateMeasure_eq_bind_kernel P π s₀,
      ← stateActionDist_succ_eq_first_step P π hπ_meas t s₀]

/-- Geometric-horizon state-action trajectory rollout measure starting from state `s₀`, where
horizon `t ~ Geom(1 - γ)` and prefix `τ ~ trajStepMeasure P π t s₀`. -/
noncomputable def geomTrajMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (π : S → PMF A) (s₀ : S) : Measure (GeomTrajSpace S A) :=
  Measure.sum (fun t : ℕ ↦
    ENNReal.ofReal ((1 - γ) * γ ^ t) • ((trajStepMeasure P π t s₀).map (fun τ ↦ ⟨t, τ⟩)))

private theorem measurable_geomTrajMeasure_state [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    (γ : ℝ) (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) :
    Measurable (geomTrajMeasure P γ π) := by
  refine Measure.measurable_of_measurable_coe _ fun u hu ↦ ?_
  simp_rw [geomTrajMeasure, Measure.sum_apply _ hu, smul_apply, smul_eq_mul]
  exact Measurable.tsum fun t ↦ Measurable.const_mul
    ((Measure.measurable_coe hu).comp ((Measure.measurable_map _ (measurable_geomTrajMk t)).comp
      (measurable_trajStepMeasure P π hπ_meas t))) _

/-- Each `geomTrajMeasure P γ π s₀` is a probability measure for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_geomTrajMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s₀ : S) :
    IsProbabilityMeasure (geomTrajMeasure P γ π s₀) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine ⟨?_⟩
  rw [geomTrajMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [show ∀ t : ℕ, (ENNReal.ofReal ((1 - γ) * γ ^ t) •
      ((trajStepMeasure P π t s₀).map (fun τ ↦ (⟨t, τ⟩ : GeomTrajSpace S A)))) Set.univ =
      ENNReal.ofReal ((1 - γ) * γ ^ t) from fun t ↦ by
    have := isProbabilityMeasure_trajStepMeasure P π hπ_meas t s₀
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg h1γ.le (pow_nonneg hγ0 t))
    ((summable_geometric_of_lt_one hγ0 hγ1).mul_left (1 - γ)), tsum_mul_left,
    tsum_geometric_of_lt_one hγ0 hγ1, mul_inv_cancel₀ h1γ.ne', ENNReal.ofReal_one]

/-- Geometric-horizon action-conditioned trajectory measure starting from `(s, a)`: stops at step
`0` (`none`) with probability `1 - γ`, and transitions to `s₁ ~ P(s, a)` then rolls out
`geomTrajMeasure P γ π s₁` (`some`) with probability `γ`. -/
noncomputable def geomActionTrajMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (π : S → PMF A) (s : S) (a : A) : Measure (Option (GeomTrajSpace S A)) :=
  ENNReal.ofReal (1 - γ) • Measure.dirac none +
    ENNReal.ofReal γ • ((P (s, a)).bind (fun s₁ ↦ (geomTrajMeasure P γ π s₁).map some))

private theorem isProbabilityMeasure_bind_geomTrajMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) (a : A) :
    IsProbabilityMeasure ((P (s, a)).bind (fun s₁ ↦ (geomTrajMeasure P γ π s₁).map some)) :=
  isProbabilityMeasure_bind_of_isProb (P (s, a))
    ((Measure.measurable_map some measurable_option_some).comp
      (measurable_geomTrajMeasure_state P γ π hπ_meas))
    fun s₁ ↦ by have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 π hπ_meas s₁; infer_instance

/-- Each `geomActionTrajMeasure P γ π s a` is a probability measure for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_geomActionTrajMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) (a : A) :
    IsProbabilityMeasure (geomActionTrajMeasure P γ π s a) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have := isProbabilityMeasure_bind_geomTrajMeasure P hγ0 hγ1 π hπ_meas s a
  refine ⟨?_⟩
  rw [geomActionTrajMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    measure_univ, measure_univ, mul_one, mul_one, ← ENNReal.ofReal_add h1γ.le hγ0,
    sub_add_cancel, ENNReal.ofReal_one]

/-- Sample space `Option (GeomTrajSpace S A) × GeomTrajSpace S A` for coupled independent
`Q_π(s, a)` and `V_π(s)` geometric-horizon rollouts. -/
abbrev GeomAdvSample (S A : Type*) := Option (GeomTrajSpace S A) × GeomTrajSpace S A

/-- Independent product rollout law
`(geomActionTrajMeasure P γ π s a).prod (geomTrajMeasure P γ π s)` for advantage estimation. -/
noncomputable def geomAdvantageMeasure (P : ProbabilityTheory.Kernel (S × A) S) (γ : ℝ)
    (π : S → PMF A) (s : S) (a : A) : Measure (GeomAdvSample S A) :=
  (geomActionTrajMeasure P γ π s a).prod (geomTrajMeasure P γ π s)

/-- Each `geomAdvantageMeasure P γ π s a` is a probability measure for `0 ≤ γ < 1`. -/
theorem isProbabilityMeasure_geomAdvantageMeasure [Finite A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) (a : A) :
    IsProbabilityMeasure (geomAdvantageMeasure P γ π s a) := by
  have := isProbabilityMeasure_geomActionTrajMeasure P hγ0 hγ1 π hπ_meas s a
  have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 π hπ_meas s
  rw [geomAdvantageMeasure]; infer_instance

/-- Unbiased `Q`-value estimator from an `Option (GeomTrajSpace S A)` rollout starting at `(s, a)`:
`(1 - γ)⁻¹ * r s a` at horizon `0` (`none`), and `(1 - γ)⁻¹ * r s_{t+1} a_{t+1}` at
`some ⟨t, τ⟩`. -/
noncomputable def geomQEst (r : S → A → ℝ) (γ : ℝ) (s : S) (a : A) :
    Option (GeomTrajSpace S A) → ℝ
  | none => (1 - γ)⁻¹ * r s a
  | some ⟨t, τ⟩ => (1 - γ)⁻¹ * r (τ (Fin.last t)).1 (τ (Fin.last t)).2

/-- Unbiased `V`-value estimator from a `GeomTrajSpace S A` rollout: `(1 - γ)⁻¹ * r s_t a_t`. -/
noncomputable def geomVEst (r : S → A → ℝ) (γ : ℝ) : GeomTrajSpace S A → ℝ
  | ⟨t, τ⟩ => (1 - γ)⁻¹ * r (τ (Fin.last t)).1 (τ (Fin.last t)).2

/-- Unbiased trajectory advantage estimator `Â(s, a; z) = Q̂(s, a; z.1) - V̂(z.2)`. -/
noncomputable def geomAdvantageEst (r : S → A → ℝ) (γ : ℝ) (s : S) (a : A)
    (z : GeomAdvSample S A) : ℝ :=
  geomQEst r γ s a z.1 - geomVEst r γ z.2

/-- Measurability of `geomVEst r γ` on `GeomTrajSpace S A`. -/
theorem measurable_geomVEst [Countable A] [MeasurableSingletonClass A] {r : S → A → ℝ}
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a)) (γ : ℝ) : Measurable (geomVEst r γ) :=
  measurable_geomTraj_fun fun t ↦ measurable_const.mul
    ((measurable_uncurry_of_forall hr_meas).comp (measurable_pi_apply (Fin.last t)))

/-- Measurability of `geomQEst r γ s a` on `Option (GeomTrajSpace S A)`. -/
theorem measurable_geomQEst [Countable A] [MeasurableSingletonClass A] {r : S → A → ℝ}
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a)) (γ : ℝ) (s : S) (a : A) :
    Measurable (geomQEst r γ s a) := by
  rw [show geomQEst r γ s a = fun o ↦ Option.elim o ((1 - γ)⁻¹ * r s a) (geomVEst r γ) from
    funext fun o ↦ by rcases o with _ | ⟨t, τ⟩ <;> rfl]
  exact (measurable_option_elim (β := Unit)
    (f₀ := fun _ ↦ (1 - γ)⁻¹ * r s a) measurable_const
    (measurable_geomVEst hr_meas γ)).comp
    ((measurable_const (a := ())).prodMk measurable_id)

/-- Joint measurability of `geomAdvantageEst` in `((s, a), z) : (S × A) × GeomAdvSample S A`. -/
theorem measurable_geomAdvantageEst [Countable A] [MeasurableSingletonClass A] {r : S → A → ℝ}
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a)) (γ : ℝ) :
    Measurable (fun p : (S × A) × GeomAdvSample S A ↦
      geomAdvantageEst r γ p.1.1 p.1.2 p.2) := by
  have hV := measurable_geomVEst hr_meas γ
  refine Measurable.sub ?_ (hV.comp (measurable_snd.comp measurable_snd))
  rw [show (fun p : (S × A) × GeomAdvSample S A ↦ geomQEst r γ p.1.1 p.1.2 p.2.1) =
      fun p ↦ Option.elim p.2.1 ((1 - γ)⁻¹ * r p.1.1 p.1.2) (geomVEst r γ) from
    funext fun ⟨⟨s, a⟩, ⟨o, z₂⟩⟩ ↦ by rcases o with _ | ⟨t₁, τ₁⟩ <;> rfl]
  exact (measurable_option_elim (measurable_const.mul (measurable_uncurry_of_forall hr_meas))
    hV).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))

private theorem scaled_reward_mem_Icc {R γ x : ℝ} (hγ1 : γ < 1) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    0 ≤ (1 - γ)⁻¹ * x ∧ (1 - γ)⁻¹ * x ≤ R / (1 - γ) :=
  have hinv0 : 0 ≤ (1 - γ)⁻¹ := inv_nonneg.mpr (sub_pos.mpr hγ1).le
  ⟨mul_nonneg hinv0 hx0, (mul_le_mul_of_nonneg_left hxR hinv0).trans_eq (by ring)⟩

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem geomVEst_mem_Icc {r : S → A → ℝ} {R γ : ℝ} (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) :
    ∀ z : GeomTrajSpace S A, 0 ≤ geomVEst r γ z ∧ geomVEst r γ z ≤ R / (1 - γ)
  | ⟨_, _⟩ => scaled_reward_mem_Icc hγ1 (hr0 _ _) (hrR _ _)

omit [MeasurableSpace S] [MeasurableSpace A] in
private theorem geomQEst_mem_Icc {r : S → A → ℝ} {R γ : ℝ} (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) (s : S) (a : A) :
    ∀ o : Option (GeomTrajSpace S A), 0 ≤ geomQEst r γ s a o ∧ geomQEst r γ s a o ≤ R / (1 - γ)
  | none => scaled_reward_mem_Icc hγ1 (hr0 s a) (hrR s a)
  | some ⟨t₁, τ₁⟩ => geomVEst_mem_Icc hγ1 hr0 hrR ⟨t₁, τ₁⟩

omit [MeasurableSpace S] [MeasurableSpace A] in
/-- Uniform bound `|geomAdvantageEst r γ s a z| ≤ R / (1 - γ)` when `γ < 1` and
`0 ≤ r s a ≤ R`. -/
theorem abs_geomAdvantageEst_le {r : S → A → ℝ} {R γ : ℝ} (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R) (s : S) (a : A) (z : GeomAdvSample S A) :
    |geomAdvantageEst r γ s a z| ≤ R / (1 - γ) := by
  have hQ := geomQEst_mem_Icc hγ1 hr0 hrR s a z.1
  have hV := geomVEst_mem_Icc hγ1 hr0 hrR z.2
  rw [geomAdvantageEst, abs_le]; constructor <;> linarith

/-- Unbiasedness of `geomVEst` under `geomTrajMeasure`:
`∫ z, geomVEst r γ z ∂(geomTrajMeasure P γ π s) = stateValue P r γ π s`. -/
theorem integral_geomVEst [Finite A] [MeasurableSingletonClass A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) :
    ∫ z, geomVEst r γ z ∂(geomTrajMeasure P γ π s) = stateValue P r γ π s := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 π hπ_meas s
  have hV_meas := measurable_geomVEst hr_meas γ
  have hV_int : Integrable (geomVEst r γ) (geomTrajMeasure P γ π s) :=
    integrable_of_abs_le _ hV_meas fun z ↦ by
      have hz := geomVEst_mem_Icc hγ1 hr0 hrR z; rw [abs_of_nonneg hz.1]; exact hz.2
  rw [geomTrajMeasure] at hV_int ⊢
  rw [integral_sum_measure hV_int]
  simp_rw [show ∀ t : ℕ, ∫ z, geomVEst r γ z ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
        ((trajStepMeasure P π t s).map (fun τ ↦ (⟨t, τ⟩ : GeomTrajSpace S A)))) =
        γ ^ t * stepExpectedReward P r π t s from fun t ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ.le (pow_nonneg hγ0 t)),
      smul_eq_mul,
      integral_map (measurable_geomTrajMk t).aemeasurable hV_meas.aestronglyMeasurable,
      show ∫ τ, geomVEst r γ ⟨t, τ⟩ ∂(trajStepMeasure P π t s) =
          (1 - γ)⁻¹ * stepExpectedReward P r π t s by
        have hstep : ∫ p : S × A, (1 - γ)⁻¹ * r p.1 p.2
            ∂((trajStepMeasure P π t s).map (fun τ ↦ τ (Fin.last t))) =
            ∫ τ, (1 - γ)⁻¹ * r (τ (Fin.last t)).1 (τ (Fin.last t)).2
              ∂(trajStepMeasure P π t s) :=
          integral_map (measurable_pi_apply (Fin.last t)).aemeasurable
            (measurable_const.mul (measurable_uncurry_of_forall hr_meas)).aestronglyMeasurable
        change ∫ τ, (1 - γ)⁻¹ * r (τ (Fin.last t)).1 (τ (Fin.last t)).2
            ∂(trajStepMeasure P π t s) = _
        rw [← hstep, trajStepMeasure_map_last P π hπ_meas t s, integral_const_mul,
          ← stepExpectedReward_def]]
    field_simp [h1γ.ne'], stateValue_def]

/-- Unbiasedness of `geomQEst` under `geomActionTrajMeasure`:
`∫ z₁, geomQEst r γ s a z₁ ∂(geomActionTrajMeasure P γ π s a) = actionValue P r γ π s a`. -/
theorem integral_geomQEst [Finite A] [MeasurableSingletonClass A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) (a : A) :
    ∫ z₁, geomQEst r γ s a z₁ ∂(geomActionTrajMeasure P γ π s a) =
      actionValue P r γ π s a := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hQ_meas := measurable_geomQEst hr_meas γ s a
  have hQ_bound : ∀ o : Option (GeomTrajSpace S A), |geomQEst r γ s a o| ≤ R / (1 - γ) :=
    fun o ↦ by have ho := geomQEst_mem_Icc hγ1 hr0 hrR s a o; rw [abs_of_nonneg ho.1]; exact ho.2
  let μ₁ := ENNReal.ofReal (1 - γ) • (Measure.dirac none : Measure (Option (GeomTrajSpace S A)))
  let μ₂ := ENNReal.ofReal γ • ((P (s, a)).bind (fun s₁ ↦ (geomTrajMeasure P γ π s₁).map some))
  have := isProbabilityMeasure_bind_geomTrajMeasure P hγ0 hγ1 π hπ_meas s a
  have : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, ENNReal.ofReal_lt_top]⟩
  have : IsFiniteMeasure μ₂ := ⟨by
    dsimp only [μ₂]; rw [smul_apply, smul_eq_mul, measure_univ,
      mul_one]; exact ENNReal.ofReal_lt_top⟩
  rw [geomActionTrajMeasure]
  change ∫ z₁, geomQEst r γ s a z₁ ∂(μ₁ + μ₂) = _
  rw [integral_add_measure (integrable_of_abs_le μ₁ hQ_meas hQ_bound)
    (integrable_of_abs_le μ₂ hQ_meas hQ_bound), actionValue_def]
  congr 1
  · dsimp only [μ₁]
    rw [integral_smul_measure, ENNReal.toReal_ofReal h1γ.le, smul_eq_mul,
      integral_dirac' _ _ hQ_meas.stronglyMeasurable, geomQEst, ← mul_assoc,
      mul_inv_cancel₀ h1γ.ne', one_mul]
  · dsimp only [μ₂]
    have hbind_m : Measurable (fun s₁ ↦ (geomTrajMeasure P γ π s₁).map some) :=
      (Measure.measurable_map some measurable_option_some).comp
        (measurable_geomTrajMeasure_state P γ π hπ_meas)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hγ0, smul_eq_mul,
      Measure.integral_bind hbind_m.aemeasurable (integrable_of_abs_le _ hQ_meas hQ_bound)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun s₁ ↦ ?_)
    dsimp only
    rw [integral_map measurable_option_some.aemeasurable hQ_meas.aestronglyMeasurable,
      show (fun z₂ : GeomTrajSpace S A ↦ geomQEst r γ s a (some z₂)) = geomVEst r γ from
        funext fun ⟨_, _⟩ ↦ rfl,
      integral_geomVEst P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s₁]

/-- Unbiasedness of `geomAdvantageEst` under `geomAdvantageMeasure`:
`∫ z, geomAdvantageEst r γ s a z ∂(geomAdvantageMeasure P γ π s a) = advantage P r γ π s a`. -/
theorem integral_geomAdvantageEst [Finite A] [MeasurableSingletonClass A]
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {r : S → A → ℝ} {R γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr0 : ∀ s a, 0 ≤ r s a) (hrR : ∀ s a, r s a ≤ R)
    (hr_meas : ∀ a, Measurable (fun s ↦ r s a))
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal)) (s : S) (a : A) :
    ∫ z, geomAdvantageEst r γ s a z ∂(geomAdvantageMeasure P γ π s a) =
      advantage P r γ π s a := by
  have := isProbabilityMeasure_geomActionTrajMeasure P hγ0 hγ1 π hπ_meas s a
  have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 π hπ_meas s
  have := isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 π hπ_meas s a
  have hQ_int : Integrable (fun z : GeomAdvSample S A ↦ geomQEst r γ s a z.1)
      (geomAdvantageMeasure P γ π s a) := integrable_of_abs_le _
    ((measurable_geomQEst hr_meas γ s a).comp measurable_fst) fun z ↦ by
    have hz := geomQEst_mem_Icc hγ1 hr0 hrR s a z.1; rw [abs_of_nonneg hz.1]; exact hz.2
  have hV_int : Integrable (fun z : GeomAdvSample S A ↦ geomVEst r γ z.2)
      (geomAdvantageMeasure P γ π s a) := integrable_of_abs_le _
    ((measurable_geomVEst hr_meas γ).comp measurable_snd) fun z ↦ by
    have hz := geomVEst_mem_Icc hγ1 hr0 hrR z.2; rw [abs_of_nonneg hz.1]; exact hz.2
  change ∫ z, geomQEst r γ s a z.1 - geomVEst r γ z.2 ∂(geomAdvantageMeasure P γ π s a) = _
  rw [integral_sub hQ_int hV_int]
  rw [geomAdvantageMeasure] at hQ_int hV_int ⊢
  rw [integral_prod _ hQ_int, integral_prod _ hV_int]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_geomQEst P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s a,
    integral_geomVEst P hγ0 hγ1 hr0 hrR hr_meas π hπ_meas s, advantage_def]

end GeometricTrajectories

/-! ### Kernel measurability for policy visitation and trajectory advantage -/

section KernelMeasurability

variable {S A : Type*} [MeasurableSpace S] [Finite A] [MeasurableSpace A] {d : ℕ}

private theorem continuous_measureReal_of_lip {Ω : Type*} [MeasurableSpace Ω]
    (μ : EuclideanSpace ℝ (Fin d) → Measure Ω) {C : ℝ} (hC : 0 ≤ C) {U : Set Ω}
    (hU : MeasurableSet U)
    (hsub : ∀ {f : Ω → ℝ}, Measurable f → (∀ x, |f x| ≤ (1 : ℝ)) →
      ∀ θ₁ θ₂, |∫ x, f x ∂(μ θ₁) - ∫ x, f x ∂(μ θ₂)| ≤ C * ‖θ₁ - θ₂‖ * 1) :
    Continuous (fun θ ↦ (μ θ U).toReal) := by
  refine continuous_of_lip C hC fun θ₁ θ₂ ↦ ?_
  have hint : ∀ θ₀, (μ θ₀ U).toReal = ∫ x, U.indicator (1 : Ω → ℝ) x ∂(μ θ₀) := fun θ₀ ↦ by
    rw [integral_indicator_one hU, measureReal_def]
  rw [hint θ₁, hint θ₂]
  exact (hsub (measurable_one.indicator hU)
    (fun x ↦ by by_cases hx : x ∈ U <;> simp [hx]) θ₁ θ₂).trans_eq (mul_one _)

/-- Measurability of the discounted state-action visitation measure
`θ ↦ visitationMeasure P γ ρ (π θ)` into `Measure (S × A)`. -/
theorem measurable_visitationMeasure
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ]
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin d) ↦ visitationMeasure P γ ρ (π θ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s_w⟩ := Measure.nonempty_of_neZero ρ
  obtain ⟨a_w, _⟩ := (π 0 s_w).support_nonempty
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 s_w a_w)
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  rw [show (fun θ : EuclideanSpace ℝ (Fin d) ↦ visitationMeasure P γ ρ (π θ) U) =
      fun θ ↦ ENNReal.ofReal ((visitationMeasure P γ ρ (π θ) U).toReal) from funext fun θ ↦ by
    have := isProbabilityMeasure_visitationMeasure P hγ0 hγ1 ρ (π θ) (hπ_meas θ)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ U)).symm]
  exact ENNReal.measurable_ofReal.comp (continuous_measureReal_of_lip
    (fun θ ↦ visitationMeasure P γ ρ (π θ)) (div_nonneg hG0 h1γ.le) hU fun hf hfB θ₁ θ₂ ↦
    abs_integral_visitationMeasure_sub_le P hγ0 hγ1 ρ hπ_meas hgrad hG hf hfB θ₁ θ₂).measurable

private theorem abs_integral_trajStepMeasure_sub_le
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {G : ℝ} {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    ∀ (t : ℕ) {φ : (Fin (t + 1) → S × A) → ℝ}, Measurable φ →
      ∀ {B : ℝ}, (∀ τ, |φ τ| ≤ B) → ∀ (s₀ : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)),
        |∫ τ, φ τ ∂(trajStepMeasure P (π θ₁) t s₀) -
          ∫ τ, φ τ ∂(trajStepMeasure P (π θ₂) t s₀)| ≤ ((t : ℝ) + 1) * G * ‖θ₁ - θ₂‖ * B
  | 0, φ, hφ, B, hφB, s₀, θ₁, θ₂ => by
    let : Fintype A := Fintype.ofFinite A
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hφB fun _ ↦ (s₀, (π θ₁ s₀).support_nonempty.choose))
    have heval (θ : _) : ∫ τ, φ τ ∂(trajStepMeasure P (π θ) 0 s₀) =
        ∑ a : A, (π θ s₀ a).toReal * φ (fun _ ↦ (s₀, a)) := by
      have hφc : Measurable (fun p : S × A ↦ φ (fun _ : Fin 1 ↦ p)) :=
        hφ.comp measurable_const_fin1
      rw [trajStepMeasure_zero,
        integral_map measurable_const_fin1.aemeasurable hφ.aestronglyMeasurable,
        integral_policyActionMeasure (π θ) s₀ hφc.stronglyMeasurable]
      simp only [smul_eq_mul]
    rw [heval θ₁, heval θ₂]
    exact (abs_sum_pmf_mul_sub_le (π θ₁ s₀) (π θ₂ s₀) hB0 (fun a ↦ by rw [sub_self, abs_zero])
      (fun a ↦ hφB _) (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂)).trans_eq (by ring)
  | t + 1, φ, hφ, B, hφB, s₀, θ₁, θ₂ => by
    let : Fintype A := Fintype.ofFinite A
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hφB fun _ ↦ (s₀, (π θ₁ s₀).support_nonempty.choose))
    let η (θ : _) : ProbabilityTheory.Kernel S (Fin (t + 1) → S × A) :=
      ⟨trajStepMeasure P (π θ) t, measurable_trajStepMeasure P (π θ) (hπ_meas θ) t⟩
    let κ (θ : _) := trajStepNextKernel P (η θ).measurable
    have hκ_prob (θ : _) := isMarkovKernel_trajStepNextKernel P (η θ).measurable
      (isProbabilityMeasure_trajStepMeasure P (π θ) (hπ_meas θ) t)
    let g (θ : _) (p : S × A) : ℝ := ∫ τ, φ (Fin.cons (α := fun _ ↦ S × A) p τ) ∂(κ θ p)
    have hexpand (θ : _) : ∫ τ, φ τ ∂(trajStepMeasure P (π θ) (t + 1) s₀) =
        ∑ a : A, (π θ s₀ a).toReal * g θ (s₀, a) := by
      have := isProbabilityMeasure_trajStepMeasure P (π θ) (hπ_meas θ) (t + 1) s₀
      have := hκ_prob θ
      have htm := measurable_trajStepMeasure P (π θ) (hπ_meas θ) t
      have hinner := measurable_trajStepInner P htm
        (isProbabilityMeasure_trajStepMeasure P (π θ) (hπ_meas θ) t)
      have hg_m : Measurable (g θ) :=
        ((hφ.comp (measurable_finCons_prod (t + 1))).stronglyMeasurable
          |>.integral_kernel_prod_right' (κ := κ θ)).measurable
      rw [trajStepMeasure_succ, Measure.integral_bind hinner.aemeasurable
          (by rw [← trajStepMeasure_succ]; exact integrable_of_abs_le _ hφ hφB),
        show (fun p : S × A ↦ ∫ τ, φ τ ∂((P p).bind
            (fun s₁ ↦ (trajStepMeasure P (π θ) t s₁).map
              (Fin.cons (α := fun _ ↦ S × A) p)))) = g θ from
          funext fun p ↦ by
            rw [← Measure.map_bind htm.aemeasurable (measurable_finCons (t + 1) p).aemeasurable,
              integral_map (measurable_finCons (t + 1) p).aemeasurable hφ.aestronglyMeasurable]
            rfl,
        integral_policyActionMeasure (π θ) s₀ hg_m.stronglyMeasurable]
      simp only [smul_eq_mul]
    have hg_sub (p : S × A) : |g θ₁ p - g θ₂ p| ≤ ((t : ℝ) + 1) * G * ‖θ₁ - θ₂‖ * B := by
      have hdis (θ : _) : g θ p =
          ∫ s₁, (∫ τ, φ (Fin.cons (α := fun _ ↦ S × A) p τ)
            ∂(trajStepMeasure P (π θ) t s₁)) ∂(P p) := by
        have : IsProbabilityMeasure ((P p).bind (trajStepMeasure P (π θ) t)) :=
          (hκ_prob θ).isProbabilityMeasure p
        exact Measure.integral_bind (measurable_trajStepMeasure P (π θ) (hπ_meas θ) t).aemeasurable
          (integrable_of_abs_le _ (hφ.comp (measurable_finCons (t + 1) p)) fun τ ↦ hφB _)
      have hh_int (θ : _) : Integrable
          (fun s₁ ↦ ∫ τ, φ (Fin.cons (α := fun _ ↦ S × A) p τ)
            ∂(trajStepMeasure P (π θ) t s₁)) (P p) :=
        integrable_of_abs_le (P p)
          ((hφ.comp (measurable_finCons (t + 1) p)).stronglyMeasurable.integral_kernel
          (κ := η θ)).measurable fun s₁ ↦ by
          have := isProbabilityMeasure_trajStepMeasure P (π θ) (hπ_meas θ) t s₁
          exact abs_integral_le_of_abs_le _ fun τ ↦ hφB _
      rw [hdis θ₁, hdis θ₂, ← integral_sub (hh_int θ₁) (hh_int θ₂)]
      exact abs_integral_le_of_abs_le (P p) fun s₁ ↦ abs_integral_trajStepMeasure_sub_le P
        hπ_meas hgrad hG t (hφ.comp (measurable_finCons (t + 1) p)) (fun τ ↦ hφB _) s₁ θ₁ θ₂
    rw [hexpand θ₁, hexpand θ₂]
    exact (abs_sum_pmf_mul_sub_le (π θ₁ s₀) (π θ₂ s₀) hB0 (fun a ↦ hg_sub (s₀, a))
      (fun a ↦ by have := (hκ_prob θ₂).isProbabilityMeasure (s₀, a)
                  exact abs_integral_le_of_abs_le (κ θ₂ (s₀, a))
                    fun τ ↦ hφB (Fin.cons (α := fun _ ↦ S × A) (s₀, a) τ))
      (sum_abs_policy_sub_le hgrad hG s₀ θ₁ θ₂)).trans_eq (by push_cast; ring)

private theorem summable_geom_trajStep_integral
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {φ : GeomTrajSpace S A → ℝ} {B : ℝ} (hφB : ∀ z, |φ z| ≤ B) (s₀ : S) :
    Summable fun t : ℕ ↦ γ ^ t * ∫ τ, φ ⟨t, τ⟩ ∂(trajStepMeasure P π t s₀) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ0 hγ1).mul_right (max B 0)) fun t ↦ by
    have := isProbabilityMeasure_trajStepMeasure P π hπ_meas t s₀
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_le_of_abs_le _ fun τ ↦ (hφB ⟨t, τ⟩).trans (le_max_left _ _))
      (pow_nonneg hγ0 t)

private theorem integral_geomTrajMeasure_real
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (π : S → PMF A) (hπ_meas : ∀ a, Measurable (fun s ↦ (π s a).toReal))
    {φ : GeomTrajSpace S A → ℝ} (hφ : Measurable φ) {B : ℝ} (hφB : ∀ z, |φ z| ≤ B) (s₀ : S) :
    ∫ z, φ z ∂(geomTrajMeasure P γ π s₀) =
      (1 - γ) * ∑' t : ℕ, γ ^ t * ∫ τ, φ ⟨t, τ⟩ ∂(trajStepMeasure P π t s₀) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 π hπ_meas s₀
  rw [geomTrajMeasure, integral_sum_measure
    (by rw [← geomTrajMeasure]; exact integrable_of_abs_le _ hφ hφB)]
  simp_rw [show ∀ t : ℕ, ∫ z, φ z ∂(ENNReal.ofReal ((1 - γ) * γ ^ t) •
        ((trajStepMeasure P π t s₀).map (fun τ ↦ (⟨t, τ⟩ : GeomTrajSpace S A)))) =
        (1 - γ) * (γ ^ t * ∫ τ, φ ⟨t, τ⟩ ∂(trajStepMeasure P π t s₀)) from fun t ↦ by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (mul_nonneg h1γ.le (pow_nonneg hγ0 t)),
      smul_eq_mul, integral_map (measurable_geomTrajMk t).aemeasurable hφ.aestronglyMeasurable,
      mul_assoc]]
  exact (summable_geom_trajStep_integral P hγ0 hγ1 π hπ_meas hφB s₀).tsum_mul_left (1 - γ)

private theorem abs_integral_geomTrajMeasure_sub_le
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G)
    {φ : GeomTrajSpace S A → ℝ} (hφ : Measurable φ) {B : ℝ} (hφB : ∀ z, |φ z| ≤ B)
    (s₀ : S) (θ₁ θ₂ : EuclideanSpace ℝ (Fin d)) :
    |∫ z, φ z ∂(geomTrajMeasure P γ (π θ₁) s₀) -
      ∫ z, φ z ∂(geomTrajMeasure P γ (π θ₂) s₀)| ≤ (G / (1 - γ)) * ‖θ₁ - θ₂‖ * B := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hS1 := hasSum_geom_mul_add_one hγ0 hγ1
  let I (θ : _) (t : ℕ) : ℝ := ∫ τ, φ ⟨t, τ⟩ ∂(trajStepMeasure P (π θ) t s₀)
  have hsum_I (θ : _) := summable_geom_trajStep_integral P hγ0 hγ1 (π θ) (hπ_meas θ) hφB s₀
  rw [integral_geomTrajMeasure_real P hγ0 hγ1 (π θ₁) (hπ_meas θ₁) hφ hφB s₀,
    integral_geomTrajMeasure_real P hγ0 hγ1 (π θ₂) (hπ_meas θ₂) hφ hφB s₀,
    ← mul_sub, abs_mul, abs_of_pos h1γ, ← (hsum_I θ₁).tsum_sub (hsum_I θ₂)]
  refine (mul_le_mul_of_nonneg_left (abs_tsum_le_of_le
      (hS1.summable.mul_right (G * ‖θ₁ - θ₂‖ * B)) fun t ↦ ?_) h1γ.le).trans_eq
    (by rw [tsum_mul_right, hS1.tsum_eq]; field_simp [h1γ.ne'])
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
  exact (mul_le_mul_of_nonneg_left (abs_integral_trajStepMeasure_sub_le P hπ_meas hgrad hG t
    (hφ.comp (measurable_geomTrajMk t)) (fun τ ↦ hφB ⟨t, τ⟩) s₀ θ₁ θ₂)
    (pow_nonneg hγ0 t)).trans_eq (by ring)

/-- Joint measurability of `(θ, s₀) ↦ geomTrajMeasure P γ (π θ) s₀` via Carathéodory
joint measurability (`measurable_uncurry_of_continuous_of_measurable`) and TV-Lipschitz continuity
in `θ`. -/
theorem measurable_geomTrajMeasure
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × S ↦ geomTrajMeasure P γ (π p.1) p.2) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × S ↦ geomTrajMeasure P γ (π p.1) p.2 U) =
      fun p ↦ ENNReal.ofReal ((geomTrajMeasure P γ (π p.1) p.2 U).toReal) from funext fun p ↦ by
    have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 (π p.1) (hπ_meas p.1) p.2
    exact (ENNReal.ofReal_toReal (measure_ne_top _ U)).symm]
  refine ENNReal.measurable_ofReal.comp (measurable_uncurry_of_continuous_of_measurable
    (f := fun θ s₀ ↦ (geomTrajMeasure P γ (π θ) s₀ U).toReal)
    (fun θ ↦ ENNReal.measurable_toReal.comp
      ((Measure.measurable_coe hU).comp (measurable_geomTrajMeasure_state P γ (π θ) (hπ_meas θ))))
    fun s₀ ↦ ?_)
  obtain ⟨a_w, _⟩ := (π 0 s₀).support_nonempty
  exact continuous_measureReal_of_lip (fun θ ↦ geomTrajMeasure P γ (π θ) s₀)
    (div_nonneg ((norm_nonneg _).trans (hG 0 s₀ a_w)) h1γ.le) hU fun hf hfB θ₁ θ₂ ↦
    abs_integral_geomTrajMeasure_sub_le P hγ0 hγ1 hπ_meas hgrad hG hf hfB s₀ θ₁ θ₂

/-- Joint measurability of `(θ, (s, a)) ↦ geomActionTrajMeasure P γ (π θ) s a`. -/
theorem measurable_geomActionTrajMeasure
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (S × A) ↦
      geomActionTrajMeasure P γ (π p.1) p.2.1 p.2.2) := by
  have htraj := measurable_geomTrajMeasure P hγ0 hγ1 hπ_meas hgrad hG
  let κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin d) × (S × A)) S :=
    ⟨fun p ↦ P p.2, P.measurable.comp measurable_snd⟩
  have : ProbabilityTheory.IsMarkovKernel κ :=
    ⟨fun p ↦ show IsProbabilityMeasure (P p.2) from inferInstance⟩
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  simp_rw [show ∀ p : EuclideanSpace ℝ (Fin d) × (S × A),
      geomActionTrajMeasure P γ (π p.1) p.2.1 p.2.2 U =
        ENNReal.ofReal (1 - γ) * Measure.dirac (none : Option (GeomTrajSpace S A)) U +
          ENNReal.ofReal γ * ∫⁻ s₁ : S, geomTrajMeasure P γ (π p.1) s₁ (Option.some ⁻¹' U)
            ∂(κ p) from fun p ↦ by
    rw [geomActionTrajMeasure, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.bind_apply hU]
    · congr 2; refine lintegral_congr_ae (Filter.Eventually.of_forall fun s₁ ↦ ?_)
      dsimp only; rw [Measure.map_apply measurable_option_some hU]
    · exact ((Measure.measurable_map some measurable_option_some).comp
        (htraj.comp (measurable_const.prodMk measurable_id))).aemeasurable]
  exact Measurable.add measurable_const (Measurable.const_mul
    (Measurable.lintegral_kernel_prod_right' (κ := κ)
      ((Measure.measurable_coe (measurable_option_some hU)).comp
        (htraj.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))) _)

/-- Joint measurability of `(θ, (s, a)) ↦ geomAdvantageMeasure P γ (π θ) s a` into
`Measure (GeomAdvSample S A)`. -/
theorem measurable_geomAdvantageMeasure
    (P : ProbabilityTheory.Kernel (S × A) S) [ProbabilityTheory.IsMarkovKernel P]
    {γ G : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {π : EuclideanSpace ℝ (Fin d) → S → PMF A}
    {score : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    (hπ_meas : ∀ θ a, Measurable (fun s ↦ (π θ s a).toReal))
    (hgrad : ∀ θ s a, HasFDerivAt (fun θ' ↦ (π θ' s a).toReal)
      (innerSL ℝ ((π θ s a).toReal • score θ s a)) θ)
    (hG : ∀ θ s a, ‖score θ s a‖ ≤ G) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × (S × A) ↦
      geomAdvantageMeasure P γ (π p.1) p.2.1 p.2.2) := by
  have hact := measurable_geomActionTrajMeasure P hγ0 hγ1 hπ_meas hgrad hG
  have htraj := measurable_geomTrajMeasure P hγ0 hγ1 hπ_meas hgrad hG
  have : ∀ p : EuclideanSpace ℝ (Fin d) × (S × A),
      IsProbabilityMeasure (geomAdvantageMeasure P γ (π p.1) p.2.1 p.2.2) := fun p ↦
    isProbabilityMeasure_geomAdvantageMeasure P hγ0 hγ1 (π p.1) (hπ_meas p.1) p.2.1 p.2.2
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := Set.image2 (· ×ˢ ·) { s | MeasurableSet s } { t | MeasurableSet t })
    generateFrom_prod.symm isPiSystem_prod ?_
  rintro _ ⟨U, hU, V, hV, rfl⟩
  rw [show (fun p : EuclideanSpace ℝ (Fin d) × (S × A) ↦
      geomAdvantageMeasure P γ (π p.1) p.2.1 p.2.2 (U ×ˢ V)) =
      fun p ↦ geomActionTrajMeasure P γ (π p.1) p.2.1 p.2.2 U *
        geomTrajMeasure P γ (π p.1) p.2.1 V from funext fun p ↦ by
    have := isProbabilityMeasure_geomTrajMeasure P hγ0 hγ1 (π p.1) (hπ_meas p.1) p.2.1
    exact Measure.prod_prod U V]
  exact ((Measure.measurable_coe hU).comp hact).mul ((Measure.measurable_coe hV).comp
    (htraj.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))))

end KernelMeasurability

end Papers.arxiv_2310_19807
