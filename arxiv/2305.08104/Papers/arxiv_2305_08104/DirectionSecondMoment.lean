module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolò Dal Fabbro, Aritra Mitra, George J.
   Pappas, "Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under
   Markovian Sampling", arXiv:2305.08104 (v1), https://arxiv.org/abs/2305.08104v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_08104.MomentRecursion

/-!
# Tight Second-Moment Bound for the Aggregated QFedTD Direction

This module formalizes Lemma 2 of Dal Fabbro, Mitra, and Pappas
(*"Federated TD Learning over Finite-Rate Erasure Channels: Linear Speedup under Markovian
Sampling"*, `arXiv:2305.08104v1`), together with the intermediate variance decomposition bounds
for the unquantized aggregated TD direction $\mathbf{g}_N(\theta_k) = \frac{1}{N} \sum_{i=1}^N
b_{i,k} \mathbf{g}_{i,k}(\theta_k)$ used both in Lemma 2 and in Lemma 4.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2305_08104

section DirectionSecondMoment

variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

omit [Fintype S] [DecidableEq S] in
private lemma measurable_tdDir_traj [Finite S] {m : ℕ} (Φ : Matrix S (Fin m) ℝ)
    (rμ : S → ℝ) (γ : ℝ) (θ : EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    Measurable (fun traj : ℕ → S ↦ tdDir Φ γ θ (traj k, rμ (traj k), traj (k + 1))) := by
  let hpair : Measurable (fun traj : ℕ → S ↦ (traj k, traj (k + 1))) :=
    (measurable_pi_apply k).prodMk (measurable_pi_apply (k + 1))
  exact (measurable_tdDir_eval Φ rμ γ).comp ((measurable_const (a := θ)).prodMk hpair)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- From `IsTDMixingTime Φ Pμ rμ γ π τ ε` and `τ ≤ k`, conditioning only on the initial state
$s_0$ gives $\|\mathbb{E}[\mathbf{g}(\theta, o_k) \mid s_0] - \bar{\mathbf{g}}(\theta)\| \le
\epsilon (\|\theta\| + 1)$. -/
theorem norm_condTDDir_sub_steadyTDDir_le_of_isTDMixingTime {m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    {Pμ : Matrix S S ℝ} (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {γ : ℝ} {π : S → ℝ}
    {τ k : ℕ} {ε : ℝ} (htau : IsTDMixingTime Φ Pμ rμ γ π τ ε) (hk : τ ≤ k)
    (s₀ : S) (θ : EuclideanSpace ℝ (Fin m)) :
    ‖condTDDir Φ Pμ rμ γ k s₀ θ - steadyTDDir Φ Pμ rμ γ π θ‖ ≤ ε * (‖θ‖ + 1) := by
  have hk1 : 1 ≤ k := le_trans htau.1 hk
  have hpow : Pμ ^ k = Pμ * Pμ ^ (k - 1) := by
    have heq : k = 1 + (k - 1) := by omega
    conv_lhs => rw [heq, pow_add, pow_one]
  have hdecomp : condTDDir Φ Pμ rμ γ k s₀ θ =
      ∑ s₁ : S, Pμ s₀ s₁ • condTDDir Φ Pμ rμ γ (k - 1) s₁ θ := by
    simp only [condTDDir_def, hpow, Matrix.mul_apply]
    simp_rw [Finset.sum_smul, Finset.smul_sum, mul_smul]
    rw [Finset.sum_comm]
  have hsteady : steadyTDDir Φ Pμ rμ γ π θ =
      ∑ s₁ : S, Pμ s₀ s₁ • steadyTDDir Φ Pμ rμ γ π θ := by
    rw [← Finset.sum_smul, hP.row_sum s₀, one_smul]
  rw [hdecomp, hsteady, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  calc
    ‖∑ s₁ : S, Pμ s₀ s₁ •
        (condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ)‖
        ≤ ∑ s₁ : S, ‖Pμ s₀ s₁ •
            (condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ)‖ :=
          norm_sum_le _ _
    _ = ∑ s₁ : S, Pμ s₀ s₁ *
          ‖condTDDir Φ Pμ rμ γ (k - 1) s₁ θ - steadyTDDir Φ Pμ rμ γ π θ‖ := by
          refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hP.nonneg s₀ s₁)]
    _ ≤ ∑ s₁ : S, Pμ s₀ s₁ * (ε * (‖θ‖ + 1)) :=
          Finset.sum_le_sum fun s₁ _ ↦
            mul_le_mul_of_nonneg_left (htau.2 k hk s₁ θ) (hP.nonneg s₀ s₁)
    _ = ε * (‖θ‖ + 1) := by
          rw [← Finset.sum_mul, hP.row_sum s₀, one_mul]

/-- Cross-agent independence of trajectory expectations under `jointTrajMeasure`: for distinct
agents `i ≠ j` and bounded measurable vector-valued trajectory functionals `F, G`,
$\mathbb{E}[\langle F(\tau_i), G(\tau_j) \rangle] =
\langle \mathbb{E}[F(\tau_0)], \mathbb{E}[G(\tau_0)] \rangle$. -/
theorem jointTrajMeasure_integral_inner_eval_ne {N m : ℕ} (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) (s₀ : S) {i j : Fin N} (hij : i ≠ j)
    {F G : (ℕ → S) → EuclideanSpace ℝ (Fin m)} (hF_meas : Measurable F)
    (hG_meas : Measurable G) {B : ℝ} (hF_bd : ∀ traj, ‖F traj‖ ≤ B)
    (hG_bd : ∀ traj, ‖G traj‖ ≤ B) :
    (∫ trajs : Fin N → ℕ → S, ⟪F (trajs i), G (trajs j)⟫
      ∂jointTrajMeasure N Pμ hP s₀) =
    ⟪∫ traj : ℕ → S, F traj ∂agentTrajMeasure Pμ hP s₀,
      ∫ traj : ℕ → S, G traj ∂agentTrajMeasure Pμ hP s₀⟫ := by
  let ν := agentTrajMeasure Pμ hP s₀
  let μTraj := jointTrajMeasure N Pμ hP s₀
  let μRest := Measure.infinitePi fun _ : {l : Fin N // l ≠ i} ↦ ν
  let split_i : (Fin N → ℕ → S) → (ℕ → S) × ({l : Fin N // l ≠ i} → ℕ → S) :=
    fun trajs ↦ (trajs i, fun l ↦ trajs l.1)
  have hsplit_meas : Measurable split_i :=
    (measurable_pi_apply i).prodMk (Measurable.of_eval fun l ↦ measurable_pi_apply l.1)
  have hmap_split : μTraj.map split_i = ν.prod μRest :=
    infinitePi_map_eval_ne (fun _ : Fin N ↦ ν) i
  have hB_nn : 0 ≤ B := le_trans (norm_nonneg _) (hF_bd fun _ ↦ s₀)
  have hF_int : Integrable F ν :=
    Integrable.of_bound hF_meas.aestronglyMeasurable B (ae_of_all _ hF_bd)
  have hG_int : Integrable G ν :=
    Integrable.of_bound hG_meas.aestronglyMeasurable B (ae_of_all _ hG_bd)
  have hcoord (r : Fin m) :
      (∫ trajs : Fin N → ℕ → S, (G (trajs j)).ofLp r * (F (trajs i)).ofLp r ∂μTraj) =
        (∫ traj : ℕ → S, (G traj).ofLp r ∂ν) * (∫ traj : ℕ → S, (F traj).ofLp r ∂ν) := by
    let fr : (ℕ → S) → ℝ := fun traj ↦ (F traj).ofLp r
    let gr : (ℕ → S) → ℝ := fun traj ↦ (G traj).ofLp r
    have hfr_meas : Measurable fr :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hF_meas
    have hgr_meas : Measurable gr :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp hG_meas
    have hfr_bd (traj : ℕ → S) : ‖fr traj‖ ≤ B := by
      have h1 : |fr traj| ≤ ‖F traj‖ := PiLp.norm_apply_le (F traj) r
      rw [Real.norm_eq_abs]
      exact h1.trans (hF_bd traj)
    have hgr_bd (traj : ℕ → S) : ‖gr traj‖ ≤ B := by
      have h1 : |gr traj| ≤ ‖G traj‖ := PiLp.norm_apply_le (G traj) r
      rw [Real.norm_eq_abs]
      exact h1.trans (hG_bd traj)
    have hfr_int : Integrable fr ν :=
      Integrable.of_bound hfr_meas.aestronglyMeasurable B (ae_of_all _ hfr_bd)
    have hgr_int : Integrable gr ν :=
      Integrable.of_bound hgr_meas.aestronglyMeasurable B (ae_of_all _ hgr_bd)
    have hgr_rest_int : Integrable (fun rest : {l : Fin N // l ≠ i} → ℕ → S ↦
        gr (rest ⟨j, hij.symm⟩)) μRest :=
      Integrable.of_bound
        (hgr_meas.comp
          (measurable_pi_apply (⟨j, hij.symm⟩ : {l : Fin N // l ≠ i}))).aestronglyMeasurable
        B (ae_of_all _ fun rest ↦ hgr_bd (rest ⟨j, hij.symm⟩))
    have hprod_int : Integrable (fun p : (ℕ → S) × ({l : Fin N // l ≠ i} → ℕ → S) ↦
        fr p.1 * gr (p.2 ⟨j, hij.symm⟩)) (ν.prod μRest) :=
      hfr_int.mul_prod hgr_rest_int
    have hmap_int := integral_map (μ := μTraj) hsplit_meas.aemeasurable
      (by rw [hmap_split]; exact hprod_int.1)
    rw [hmap_split, integral_prod _ hprod_int] at hmap_int
    have hrew : (fun trajs : Fin N → ℕ → S ↦ gr (trajs j) * fr (trajs i)) =
        fun trajs ↦ fr (split_i trajs).1 * gr ((split_i trajs).2 ⟨j, hij.symm⟩) := by
      ext trajs
      dsimp [split_i, fr, gr]
      ring
    rw [hrew, ← hmap_int]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
    have hmarg : (∫ rest : {l : Fin N // l ≠ i} → ℕ → S, gr (rest ⟨j, hij.symm⟩) ∂μRest) =
        ∫ traj : ℕ → S, gr traj ∂ν := by
      have hev : (Measure.infinitePi (fun _ : {l : Fin N // l ≠ i} ↦ ν)).map
          (fun rest : {l : Fin N // l ≠ i} → ℕ → S ↦ rest ⟨j, hij.symm⟩) = ν :=
        Measure.infinitePi_map_eval (fun _ : {l : Fin N // l ≠ i} ↦ ν) ⟨j, hij.symm⟩
      have hm := integral_map (μ := μRest)
        (measurable_pi_apply (⟨j, hij.symm⟩ : {l : Fin N // l ≠ i})).aemeasurable
        (by rw [hev]; exact hgr_int.1)
      rw [hev] at hm
      exact hm.symm
    rw [hmarg, mul_comm]
  have hinner_int (r : Fin m) :
      Integrable (fun trajs : Fin N → ℕ → S ↦
        (G (trajs j)).ofLp r * (F (trajs i)).ofLp r) μTraj := by
    refine Integrable.of_bound
      ((((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
          (hG_meas.comp (measurable_pi_apply j))).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) r).continuous.measurable.comp
          (hF_meas.comp (measurable_pi_apply i)))).aestronglyMeasurable)
      (B * B) (ae_of_all _ fun trajs ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(G (trajs j)).ofLp r| ≤ B := (PiLp.norm_apply_le _ r).trans (hG_bd _)
    have h2 : |(F (trajs i)).ofLp r| ≤ B := (PiLp.norm_apply_le _ r).trans (hF_bd _)
    exact mul_le_mul h1 h2 (abs_nonneg _) hB_nn
  have hexp :
      (fun trajs : Fin N → ℕ → S ↦ ⟪F (trajs i), G (trajs j)⟫) =
      fun trajs ↦ ∑ r : Fin m, (G (trajs j)).ofLp r * (F (trajs i)).ofLp r := by
    ext trajs
    simp [PiLp.inner_apply]
  rw [hexp, integral_finsetSum Finset.univ fun r _ ↦ hinner_int r]
  simp_rw [hcoord]
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hprojF : (∫ traj : ℕ → S, F traj ∂ν).ofLp r =
      ∫ traj : ℕ → S, (F traj).ofLp r ∂ν := by
    simpa [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hF_int).symm
  have hprojG : (∫ traj : ℕ → S, G traj ∂ν).ofLp r =
      ∫ traj : ℕ → S, (G traj).ofLp r ∂ν := by
    simpa [EuclideanSpace.coe_proj] using
      ((EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hG_int).symm
  rw [hprojF, hprojG]
  simp [RCLike.inner_apply, mul_comm]

/-- Bound on $T_1 = \|\sum_{i=1}^N b_{i,k} \mathbf{g}_{i,k}(\theta^*)\|^2$ in Lemma 2: for $k
\ge \tau$,
$\mathbb{E}[T_1] \le 16 \sigma^2 N p + 4 N^2 p^2 \sigma^2 \alpha^{2q}$. -/
theorem integral_norm_sum_erasure_tdDir_star_sq_le {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {α : ℝ} (hα₀ : 0 ≤ α)
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {q τ k : ℕ}
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q)) (hk : τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ‖∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        tdDir Φ γ θStar (obsAt rμ ω i k)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    16 * (max 1 (max rbar ‖θStar‖)) ^ 2 * (N : ℝ) * p +
      4 * (N : ℝ) ^ 2 * p ^ 2 * (max 1 (max rbar ‖θStar‖)) ^ 2 * α ^ (2 * q) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let σ := max 1 (max rbar ‖θStar‖)
  have hrbar_le_σ : rbar ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hθStar_le_σ : ‖θStar‖ ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  let gStar : (ℕ → S) → EuclideanSpace ℝ (Fin m) := fun traj ↦
    tdDir Φ γ θStar (traj k, rμ (traj k), traj (k + 1))
  have hgStar_meas : Measurable gStar :=
    measurable_tdDir_traj Φ rμ γ θStar k
  have hgStar_bd (traj : ℕ → S) : ‖gStar traj‖ ≤ 2 * ‖θStar‖ + rbar :=
    norm_tdDir_le hΦ hγ₀ hγ₁ θStar (o := (traj k, rμ (traj k), traj (k + 1))) (hr (traj k))
  have hgStar_4σ (traj : ℕ → S) : ‖gStar traj‖ ≤ 4 * σ := by
    linarith [hgStar_bd traj]
  have hgStar_sq_bd (traj : ℕ → S) : ‖gStar traj‖ ^ 2 ≤ 16 * σ ^ 2 := by
    dsimp [gStar]
    have hrbar_nn : 0 ≤ rbar := (abs_nonneg (rμ s₀)).trans (hr s₀)
    have hθ_sq : ‖θStar‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθStar_le_σ 2
    have hr_sq : rbar ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hrbar_nn hrbar_le_σ 2
    have h1 := norm_tdDir_sq_le hΦ hγ₀ hγ₁ θStar
      (o := (traj k, rμ (traj k), traj (k + 1))) (hr (traj k))
    linarith
  let term (i j : Fin N) (ω : QFedTDProbSpace N S Ωq) : ℝ :=
    erasureIndicator (ω.2.2 k i) * erasureIndicator (ω.2.2 k j) *
      ⟪gStar (ω.1 i), gStar (ω.1 j)⟫
  have hexpand (ω : QFedTDProbSpace N S Ωq) :
      ‖∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        tdDir Φ γ θStar (obsAt rμ ω i k)‖ ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, term i j ω := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [term, gStar]
    rw [obsAt_def, obsAt_def, real_inner_smul_left, real_inner_smul_right]
    ring
  have hterm_int (i j : Fin N) : Integrable (term i j) μ := by
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
        erasureIndicator (ω.2.2 k i) * erasureIndicator (ω.2.2 k j)) :=
      ((measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))).mul
        ((measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply j).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd))))
    have hg_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
        ⟪gStar (ω.1 i), gStar (ω.1 j)⟫) :=
      continuous_inner.measurable.comp
        ((hgStar_meas.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
          (hgStar_meas.comp ((measurable_pi_apply j).comp measurable_fst)))
    refine Integrable.of_bound (hb_meas.mul hg_meas).aestronglyMeasurable
      (16 * σ ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
      (mul_nonneg (erasureIndicator_nonneg _) (erasureIndicator_nonneg _))]
    have hb_le : erasureIndicator (ω.2.2 k i) * erasureIndicator (ω.2.2 k j) ≤ 1 := by
      nlinarith [erasureIndicator_nonneg (ω.2.2 k i), erasureIndicator_le_one (ω.2.2 k i),
        erasureIndicator_nonneg (ω.2.2 k j), erasureIndicator_le_one (ω.2.2 k j)]
    have hin_le : |⟪gStar (ω.1 i), gStar (ω.1 j)⟫| ≤ 16 * σ ^ 2 := by
      have hcs := abs_real_inner_le_norm (gStar (ω.1 i)) (gStar (ω.1 j))
      nlinarith [hgStar_4σ (ω.1 i), hgStar_4σ (ω.1 j),
        norm_nonneg (gStar (ω.1 i)), norm_nonneg (gStar (ω.1 j))]
    exact (mul_le_mul hb_le hin_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hterm_eval (i j : Fin N) :
      (∫ ω, term i j ω ∂μ) =
        (if i = j then p else p ^ 2) *
          ∫ trajs : Fin N → ℕ → S, ⟪gStar (trajs i), gStar (trajs j)⟫
            ∂jointTrajMeasure N Pμ hP s₀ := by
    let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
      ⟪tdDir Φ γ θStar (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩),
          pre.1 i ⟨k + 1, by omega⟩),
        tdDir Φ γ θStar (pre.1 j ⟨k, by omega⟩, rμ (pre.1 j ⟨k, by omega⟩),
          pre.1 j ⟨k + 1, by omega⟩)⟫
    have hf_eq (ω : QFedTDProbSpace N S Ωq) :
        fPre (qfedTDStepSplit N k ω).1 = ⟪gStar (ω.1 i), gStar (ω.1 j)⟫ := rfl
    have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
      have hm : Measurable fPre :=
        (measurable_of_finite (fun x : Fin N → Fin (k + 2) → S ↦
          ⟪tdDir Φ γ θStar (x i ⟨k, by omega⟩, rμ (x i ⟨k, by omega⟩),
              x i ⟨k + 1, by omega⟩),
            tdDir Φ γ θStar (x j ⟨k, by omega⟩, rμ (x j ⟨k, by omega⟩),
              x j ⟨k + 1, by omega⟩)⟫)).comp measurable_fst
      refine Integrable.of_bound hm.aestronglyMeasurable (16 * σ ^ 2) (ae_of_all _ fun pre ↦ ?_)
      rw [Real.norm_eq_abs]
      let oi := (pre.1 i ⟨k, by omega⟩, rμ (pre.1 i ⟨k, by omega⟩), pre.1 i ⟨k + 1, by omega⟩)
      let oj := (pre.1 j ⟨k, by omega⟩, rμ (pre.1 j ⟨k, by omega⟩), pre.1 j ⟨k + 1, by omega⟩)
      have hcs := abs_real_inner_le_norm (tdDir Φ γ θStar oi) (tdDir Φ γ θStar oj)
      have h1 : ‖tdDir Φ γ θStar oi‖ ≤ 4 * σ := by
        linarith [norm_tdDir_le hΦ hγ₀ hγ₁ θStar (o := oi) (hr (pre.1 i ⟨k, by omega⟩))]
      have h2 : ‖tdDir Φ γ θStar oj‖ ≤ 4 * σ := by
        linarith [norm_tdDir_le hΦ hγ₀ hγ₁ θStar (o := oj) (hr (pre.1 j ⟨k, by omega⟩))]
      nlinarith [norm_nonneg (tdDir Φ γ θStar oi), norm_nonneg (tdDir Φ γ θStar oj)]
    have hsplit := integral_erasure_mul_erasure_mul_pref_eq i j hfPre_int
    have hterm_eq : term i j = fun ω ↦
        erasureIndicator (ω.2.2 k i) * erasureIndicator (ω.2.2 k j) *
          fPre (qfedTDStepSplit N k ω).1 := by
      ext ω
      dsimp [term]
      rw [hf_eq]
    rw [hterm_eq, hsplit]
    congr 1
    simp_rw [hf_eq]
    let μRest := (fullQuantMeasure N μq).prod (fullErasureMeasure N p hp0 hp1)
    have h_inner_int : Integrable (fun trajs : Fin N → ℕ → S ↦
        ⟪gStar (trajs i), gStar (trajs j)⟫) (jointTrajMeasure N Pμ hP s₀) := by
      have hg_meas : Measurable (fun trajs : Fin N → ℕ → S ↦
          ⟪gStar (trajs i), gStar (trajs j)⟫) :=
        continuous_inner.measurable.comp
          ((hgStar_meas.comp (measurable_pi_apply i)).prodMk
            (hgStar_meas.comp (measurable_pi_apply j)))
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (16 * σ ^ 2)
        (ae_of_all _ fun trajs ↦ ?_)
      rw [Real.norm_eq_abs]
      have hcs := abs_real_inner_le_norm (gStar (trajs i)) (gStar (trajs j))
      nlinarith [hgStar_4σ (trajs i), hgStar_4σ (trajs j),
        norm_nonneg (gStar (trajs i)), norm_nonneg (gStar (trajs j))]
    have hprod_int : Integrable (fun ω : QFedTDProbSpace N S Ωq ↦
        ⟪gStar (ω.1 i), gStar (ω.1 j)⟫) ((jointTrajMeasure N Pμ hP s₀).prod μRest) :=
      h_inner_int.comp_fst μRest
    change ∫ ω, ⟪gStar (ω.1 i), gStar (ω.1 j)⟫ ∂((jointTrajMeasure N Pμ hP s₀).prod μRest) = _
    rw [integral_prod _ hprod_int]
    simp [integral_const, probReal_univ]
  have hdiag (i : Fin N) : (∫ ω, term i i ω ∂μ) ≤ 16 * σ ^ 2 * p := by
    rw [hterm_eval i i]
    simp only [ite_true]
    have hint_le :
        (∫ trajs : Fin N → ℕ → S, ⟪gStar (trajs i), gStar (trajs i)⟫
          ∂jointTrajMeasure N Pμ hP s₀) ≤ 16 * σ ^ 2 := by
      have h_int : Integrable (fun trajs : Fin N → ℕ → S ↦
          ⟪gStar (trajs i), gStar (trajs i)⟫) (jointTrajMeasure N Pμ hP s₀) := by
        refine Integrable.of_bound
          (continuous_inner.measurable.comp
            ((hgStar_meas.comp (measurable_pi_apply i)).prodMk
              (hgStar_meas.comp (measurable_pi_apply i)))).aestronglyMeasurable
          (16 * σ ^ 2) (ae_of_all _ fun trajs ↦ ?_)
        rw [Real.norm_eq_abs, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]
        exact hgStar_sq_bd (trajs i)
      calc
        (∫ trajs : Fin N → ℕ → S, ⟪gStar (trajs i), gStar (trajs i)⟫
            ∂jointTrajMeasure N Pμ hP s₀)
            ≤ ∫ _ : Fin N → ℕ → S, (16 * σ ^ 2 : ℝ) ∂jointTrajMeasure N Pμ hP s₀ :=
              integral_mono_ae h_int (integrable_const _) (ae_of_all _ fun trajs ↦ by
                dsimp only
                rw [real_inner_self_eq_norm_sq]
                exact hgStar_sq_bd (trajs i))
        _ = 16 * σ ^ 2 := by simp [integral_const, probReal_univ]
    calc
      p * (∫ trajs : Fin N → ℕ → S, ⟪gStar (trajs i), gStar (trajs i)⟫
          ∂jointTrajMeasure N Pμ hP s₀)
          ≤ p * (16 * σ ^ 2) := mul_le_mul_of_nonneg_left hint_le hp0
      _ = 16 * σ ^ 2 * p := by ring
  have hsingle_norm :
      ‖∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀‖ ≤ 2 * σ * α ^ q := by
    rw [agentTrajMeasure_integral_tdDir_eq_condTDDir Φ Pμ hP rμ γ k s₀ θStar,
      ← sub_zero (condTDDir Φ Pμ rμ γ k s₀ θStar), ← hθStar]
    have hmix := norm_condTDDir_sub_steadyTDDir_le_of_isTDMixingTime hP htau hk s₀ θStar
    have h1 : α ^ q * (‖θStar‖ + 1) ≤ α ^ q * (2 * σ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hα₀ q)
    linarith
  have hoff (i j : Fin N) (hij : i ≠ j) :
      (∫ ω, term i j ω ∂μ) ≤ 4 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by
    rw [hterm_eval i j,
      jointTrajMeasure_integral_inner_eval_ne Pμ hP s₀ hij hgStar_meas hgStar_meas
        hgStar_4σ hgStar_4σ]
    simp only [hij, ↓reduceIte]
    have hcs := real_inner_le_norm
      (∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀)
      (∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀)
    have hsq : ⟪∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀,
        ∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀⟫ ≤
        4 * σ ^ 2 * α ^ (2 * q) := by
      have hpow : (2 * σ * α ^ q) ^ 2 = 4 * σ ^ 2 * α ^ (2 * q) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm q 2]
        norm_num
      nlinarith [norm_nonneg (∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀),
        pow_nonneg hα₀ q]
    calc
      p ^ 2 * ⟪∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀,
          ∫ traj : ℕ → S, gStar traj ∂agentTrajMeasure Pμ hP s₀⟫
          ≤ p ^ 2 * (4 * σ ^ 2 * α ^ (2 * q)) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg p)
      _ = 4 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by ring
  have hrow (i : Fin N) :
      (∑ j : Fin N, ∫ ω, term i j ω ∂μ) ≤
        16 * σ ^ 2 * p + (N : ℝ) * (4 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) := by
    calc
      (∑ j : Fin N, ∫ ω, term i j ω ∂μ)
          ≤ ∑ j : Fin N, (if i = j then 16 * σ ^ 2 * p else 4 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            split_ifs with hij
            · subst hij
              exact hdiag i
            · exact hoff i j hij
      _ ≤ (∑ j : Fin N, (if i = j then 16 * σ ^ 2 * p else 0)) +
            ∑ _ : Fin N, (4 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hnonneg : 0 ≤ 4 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by positivity
            split_ifs
            · linarith
            · linarith
      _ = 16 * σ ^ 2 * p + (N : ℝ) * (4 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hterm_int i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ hterm_int _ j]
  calc
    (∑ i : Fin N, ∑ j : Fin N, ∫ ω, term i j ω ∂μ)
        ≤ ∑ _ : Fin N, (16 * σ ^ 2 * p + (N : ℝ) * (4 * p ^ 2 * σ ^ 2 * α ^ (2 * q))) :=
          Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (N : ℝ) * (16 * σ ^ 2 * p + (N : ℝ) * (4 * p ^ 2 * σ ^ 2 * α ^ (2 * q))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
    _ = 16 * σ ^ 2 * (N : ℝ) * p + 4 * (N : ℝ) ^ 2 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by
          ring

/-- Bound on $T_2 = \|\sum_{i=1}^N b_{i,k} (\mathbf{g}_{i,k}(\theta_k) -
\mathbf{g}_{i,k}(\theta^*))\|^2$ in Lemma 2:
$\mathbb{E}[T_2] \le 4 p N^2 \mathbb{E}[\delta_k^2]$. -/
theorem integral_norm_sum_erasure_tdDir_diff_sq_le {N m : ℕ} {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    (rμ : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ‖∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        (localTDAt Φ rμ γ Q θ₀ α ω i k - tdDir Φ γ θStar (obsAt rμ ω i k))‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    4 * p * (N : ℝ) ^ 2 *
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let d_i (i : Fin N) (ω : QFedTDProbSpace N S Ωq) : EuclideanSpace ℝ (Fin m) :=
    erasureIndicator (ω.2.2 k i) •
      (localTDAt Φ rμ γ Q θ₀ α ω i k - tdDir Φ γ θStar (obsAt rμ ω i k))
  have hd_memLp (i : Fin N) : MemLp (d_i i) 2 μ := by
    have hloc := memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
    have hstar : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        tdDir Φ γ θStar (obsAt rμ ω i k)) 2 μ := by
      have hm : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
          tdDir Φ γ θStar (obsAt rμ ω i k)) :=
        (measurable_tdDir_traj Φ rμ γ θStar k).comp ((measurable_pi_apply i).comp measurable_fst)
      refine MemLp.of_bound hm.aestronglyMeasurable
        (2 * ‖θStar‖ + ∑ s : S, |rμ s|) (ae_of_all _ fun ω ↦ ?_)
      have hr_le : |(obsAt rμ ω i k).2.1| ≤ ∑ s : S, |rμ s| :=
        Finset.single_le_sum (f := fun s ↦ |rμ s|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ (ω.1 i k))
      exact norm_tdDir_le hΦ hγ₀ hγ₁ θStar hr_le
    have hsub := hloc.sub hstar
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine hsub.norm.mono' (hb_meas.aestronglyMeasurable.smul hsub.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)
  have hsum_int : Integrable (fun ω : QFedTDProbSpace N S Ωq ↦ ‖∑ i : Fin N, d_i i ω‖ ^ 2) μ :=
    (memLp_finsetSum Finset.univ fun i _ ↦ hd_memLp i).norm.integrable_sq
  have hpt (ω : QFedTDProbSpace N S Ωq) :
      ‖∑ i : Fin N, d_i i ω‖ ^ 2 ≤
        (N : ℝ) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
          (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) := by
    have hcs := norm_sum_sq_le_card_mul_sum_norm_sq (fun i : Fin N ↦ d_i i ω)
    refine hcs.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity))
    dsimp only [d_i]
    rw [localTDAt_def, δSqAt_def, norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _),
      mul_pow, erasureIndicator_sq]
    refine mul_le_mul_of_nonneg_left ?_ (erasureIndicator_nonneg _)
    have hlip := norm_tdDir_sub_le hΦ hγ₀ hγ₁
      (qfedTDIterate Φ rμ γ Q θ₀ α k ω) θStar (obsAt rμ ω i k)
    have hsym : ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω - θStar‖ =
        ‖θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ := norm_sub_rev _ _
    rw [hsym] at hlip
    nlinarith [norm_nonneg (tdDir Φ γ (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (obsAt rμ ω i k) -
      tdDir Φ γ θStar (obsAt rμ ω i k)), norm_nonneg (θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω)]
  let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t)
    4 * ‖θStar - θk‖ ^ 2
  have hf_eq (ω : QFedTDProbSpace N S Ωq) :
      fPre (qfedTDStepSplit N k ω).1 = 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω := by
    dsimp only [fPre]
    rw [δSqAt_def, qfedTDStepSplit_def, qfedTDIterate_eq_qfedTDPrefixIter]
  have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
    simp_rw [hf_eq]
    exact (integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k).const_mul 4
  have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (integrable_map_measure ?_
      (measurable_fst.comp
        (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
    · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
      let rest : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
          (fun t ↦ pre.2.1 t),
          (fun t ↦ pre.2.2 t))
      have hrest : Measurable rest := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest
      exact (((measurable_const.sub hθ).norm.pow_const 2).const_mul 4).aestronglyMeasurable
    · exact hf_int_ω
  have hterm_int (i : Fin N) :
      Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
        (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω)) μ := by
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    have h4_int : Integrable (fun ω ↦ 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) μ := by
      simpa [hf_eq] using hf_int_ω
    refine h4_int.mono' (hb_meas.aestronglyMeasurable.mul h4_int.1) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _)]
    have hpos : 0 ≤ 4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    rw [abs_of_nonneg hpos]
    exact mul_le_of_le_one_left hpos (erasureIndicator_le_one _)
  calc
    (∫ ω, ‖∑ i : Fin N, d_i i ω‖ ^ 2 ∂μ)
        ≤ ∫ ω, (N : ℝ) * ∑ i : Fin N, erasureIndicator (ω.2.2 k i) *
            (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) ∂μ :=
          integral_mono_ae hsum_int
            ((integrable_finsetSum Finset.univ fun i _ ↦ hterm_int i).const_mul _)
            (ae_of_all _ hpt)
    _ = (N : ℝ) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) *
          (4 * δSqAt Φ rμ γ Q θ₀ α θStar k ω) ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
    _ = (N : ℝ) * ∑ _ : Fin N, p * (4 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [← hf_eq]
          rw [integral_erasure_mul_pref_eq (f := fPre) i hfPre_int]
          simp_rw [hf_eq]
          rw [integral_const_mul]
    _ = 4 * p * (N : ℝ) ^ 2 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring

/-- Tight second-moment bound for the unquantized aggregated direction
$\mathbf{g}_N(\theta_k) = \frac{1}{N} \sum_{i=1}^N b_{i,k} \mathbf{g}_{i,k}(\theta_k)$: for $k
\ge \tau$,
$\mathbb{E}[\|\mathbf{g}_N(\theta_k)\|^2] \le 8 p \mathbb{E}[\delta_k^2] +
32 \frac{\sigma^2 p}{N} + 8 p^2 \sigma^2 \alpha^{2q}$. -/
theorem integral_norm_unquantizedFedDirAt_sq_le {N m : ℕ} (hN : 1 ≤ N)
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (π : S → ℝ) (s₀ : S) {Ωq : Type*}
    [MeasurableSpace Ωq] {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα₀ : 0 ≤ α)
    (θStar : EuclideanSpace ℝ (Fin m)) (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {q τ k : ℕ}
    (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q)) (hk : τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ‖((N : ℝ)⁻¹) • ∑ i : Fin N,
        erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    8 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      32 * (max 1 (max rbar ‖θStar‖)) ^ 2 * p / (N : ℝ) +
      8 * p ^ 2 * (max 1 (max rbar ‖θStar‖)) ^ 2 * α ^ (2 * q) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  let U₁ : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • tdDir Φ γ θStar (obsAt rμ ω i k)
  let U₂ : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      (localTDAt Φ rμ γ Q θ₀ α ω i k - tdDir Φ γ θStar (obsAt rμ ω i k))
  let gN : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k
  have hgN_split (ω : QFedTDProbSpace N S Ωq) : gN ω = ((N : ℝ)⁻¹) • (U₁ ω + U₂ ω) := by
    dsimp only [gN, U₁, U₂]
    simp only [localTDAt_def]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, add_sub_cancel]
  have hgN_memLp : MemLp gN 2 μ := by
    refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ ?_) ((N : ℝ)⁻¹)
    have hloc := memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine hloc.norm.mono' (hb_meas.aestronglyMeasurable.smul hloc.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)
  have hU₁_memLp : MemLp U₁ 2 μ := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have hstar_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
        tdDir Φ γ θStar (obsAt rμ ω i k)) :=
      (measurable_tdDir_traj Φ rμ γ θStar k).comp ((measurable_pi_apply i).comp measurable_fst)
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine MemLp.of_bound (hb_meas.aestronglyMeasurable.smul hstar_meas.aestronglyMeasurable)
      (2 * ‖θStar‖ + rbar) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _) |>.trans
      (norm_tdDir_le hΦ hγ₀ hγ₁ θStar (o := obsAt rμ ω i k) (hr (ω.1 i k)))
  have hU₂_memLp : MemLp U₂ 2 μ := by
    have heq : U₂ = fun ω ↦ (N : ℝ) • gN ω - U₁ ω := by
      funext ω
      rw [hgN_split, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul, add_sub_cancel_left]
    rw [heq]
    exact (hgN_memLp.const_smul (N : ℝ)).sub hU₁_memLp
  have hpt (ω : QFedTDProbSpace N S Ωq) :
      ‖gN ω‖ ^ 2 ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * ‖U₁ ω‖ ^ 2 + 2 * ‖U₂ ω‖ ^ 2) := by
    rw [hgN_split, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    exact mul_le_mul_of_nonneg_left
      ((norm_add_sq_le_two_mul (U₁ ω) (U₂ ω)).trans_eq (by ring)) (by positivity)
  have hU₁_bd := integral_norm_sum_erasure_tdDir_star_sq_le (N := N) hΦ Pμ hP hr hγ₀ hγ₁
    π s₀ (μq := μq) hα₀ θStar hθStar hp0 hp1 htau hk
  have hU₂_bd := integral_norm_sum_erasure_tdDir_diff_sq_le (N := N) hΦ Pμ hP rμ hγ₀ hγ₁
    s₀ hQ θ₀ α θStar hp0 hp1 k
  calc
    (∫ ω, ‖gN ω‖ ^ 2 ∂μ)
        ≤ ∫ ω, ((N : ℝ) ^ 2)⁻¹ * (2 * ‖U₁ ω‖ ^ 2 + 2 * ‖U₂ ω‖ ^ 2) ∂μ :=
          integral_mono_ae hgN_memLp.norm.integrable_sq
            (((hU₁_memLp.norm.integrable_sq.const_mul 2).add
              (hU₂_memLp.norm.integrable_sq.const_mul 2)).const_mul _)
            (ae_of_all _ hpt)
    _ = ((N : ℝ) ^ 2)⁻¹ * (2 * (∫ ω, ‖U₁ ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖U₂ ω‖ ^ 2 ∂μ)) := by
          rw [integral_const_mul,
            integral_add (hU₁_memLp.norm.integrable_sq.const_mul 2)
              (hU₂_memLp.norm.integrable_sq.const_mul 2),
            integral_const_mul, integral_const_mul]
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * (2 * (16 * σ ^ 2 * (N : ℝ) * p +
            4 * (N : ℝ) ^ 2 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
          2 * (4 * p * (N : ℝ) ^ 2 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left hU₁_bd zero_le_two
          · exact mul_le_mul_of_nonneg_left hU₂_bd zero_le_two
    _ = 8 * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          32 * σ ^ 2 * p / (N : ℝ) + 8 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by
          field_simp [hN_pos.ne']
          ring

/-- Bound on $T_{31}$ in Lemma 2:
$\mathbb{E}[\|\frac{1}{N} \sum_{i=1}^N b_{i,k} (\mathbf{h}_{i,k}(\theta_k) -
\mathbf{g}_{i,k}(\theta_k))\|^2] \le
\frac{\zeta p}{N} (16 \mathbb{E}[\delta_k^2] + 24 \sigma^2)$. -/
theorem integral_norm_aggDirQuantErr_sq_bound {N m : ℕ} (hN : 1 ≤ N)
    {Φ : Matrix S (Fin m) ℝ} (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ)
    (hP : IsStochasticMatrix Pμ) {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq]
    {μq : Measure Ωq} [IsProbabilityMeasure μq]
    {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)} {ζ : ℝ}
    (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m)) (α : ℝ)
    (θStar : EuclideanSpace ℝ (Fin m)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ‖((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    ζ * p / (N : ℝ) *
      (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
        24 * (max 1 (max rbar ‖θStar‖)) ^ 2) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hrbar_le_σ : rbar ≤ σ := (le_max_left _ _).trans (le_max_right _ _)
  have hθStar_le_σ : ‖θStar‖ ≤ σ := (le_max_right _ _).trans (le_max_right _ _)
  have hσ_ge1 : 1 ≤ σ := le_max_left _ _
  have hq := integral_norm_aggDirQuantErr_sq_le (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k
  have hloc_sq (i : Fin N) (ω : QFedTDProbSpace N S Ωq) :
      ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ≤
        16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 := by
    rw [localTDAt_def]
    have hrbar_nn : 0 ≤ rbar := (abs_nonneg (rμ s₀)).trans (hr s₀)
    have hθ_sq : ‖θStar‖ ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hθStar_le_σ 2
    have hr_sq : rbar ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hrbar_nn hrbar_le_σ 2
    have h1 := norm_tdDir_sq_le hΦ hγ₀ hγ₁
      (qfedTDIterate Φ rμ γ Q θ₀ α k ω) (o := obsAt rμ ω i k) (hr (ω.1 i k))
    have h2 : ‖qfedTDIterate Φ rμ γ Q θ₀ α k ω‖ ^ 2 ≤
        2 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 2 * ‖θStar‖ ^ 2 := by
      rw [δSqAt_def]
      have hsplit : qfedTDIterate Φ rμ γ Q θ₀ α k ω =
          -(θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω) + θStar := by abel
      conv_lhs => rw [hsplit]
      exact (norm_add_sq_le_two_mul (-(θStar - qfedTDIterate Φ rμ γ Q θ₀ α k ω)) θStar).trans_eq
        (by rw [norm_neg]; ring)
    linarith
  let fPre : QFedTDPrefixSpace N S Ωq k → ℝ := fun pre ↦
    let θk := qfedTDPrefixIter Φ rμ γ Q θ₀ α k
      (fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩)
      (fun t ↦ pre.2.1 t)
      (fun t ↦ pre.2.2 t)
    16 * ‖θStar - θk‖ ^ 2 + 24 * σ ^ 2
  have hf_eq (ω : QFedTDProbSpace N S Ωq) :
      fPre (qfedTDStepSplit N k ω).1 =
        16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 := by
    dsimp only [fPre]
    rw [qfedTDStepSplit_def, δSqAt_def, qfedTDIterate_eq_qfedTDPrefixIter]
  have hf_int_ω : Integrable (fun ω ↦ fPre (qfedTDStepSplit N k ω).1) μ := by
    simp_rw [hf_eq]
    have hi := integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k
    exact (hi.const_mul 16).add (integrable_const _)
  have hfPre_int : Integrable fPre (qfedTDPrefixMeasure N Pμ hP s₀ μq p hp0 hp1 k) := by
    have hfst : (fun ω : QFedTDProbSpace N S Ωq ↦ (qfedTDStepSplit N k ω).1) =
        Prod.fst ∘ qfedTDStepSplit N k := rfl
    rw [← qfedTDMeasure_map_stepSplit_fst, hfst]
    refine (integrable_map_measure ?_
      (measurable_fst.comp
        (measurable_qfedTDStepSplit N (S := S) (Ωq := Ωq) k)).aemeasurable).mpr ?_
    · rw [← hfst, qfedTDMeasure_map_stepSplit_fst]
      let rest : QFedTDPrefixSpace N S Ωq k →
          (Fin N → Fin (k + 1) → S) × (Fin k → Fin N → Ωq) × (Fin k → Fin N → Bool) :=
        fun pre ↦ ((fun j t ↦ pre.1 j ⟨t.1, Nat.lt_succ_of_lt t.2⟩),
          (fun t ↦ pre.2.1 t),
          (fun t ↦ pre.2.2 t))
      have hrest : Measurable rest := by
        refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
        · exact Measurable.of_eval fun j ↦ Measurable.of_eval fun t ↦
            (measurable_pi_apply _).comp ((measurable_pi_apply j).comp measurable_fst)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_fst.comp measurable_snd)
        · exact Measurable.of_eval fun t ↦
            (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
      have hθ := (measurable_qfedTDPrefixIter Φ rμ γ hQ.measurable_uncurry θ₀ α k).comp hrest
      exact (((measurable_const.sub hθ).norm.pow_const 2).const_mul 16
        |>.add measurable_const).aestronglyMeasurable
    · exact hf_int_ω
  have heras_loc (i : Fin N) :
      (∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ) ≤
        p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
    have hL_int : Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) ^ 2 *
        ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2) μ := by
      have hloc :=
        (memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i).norm.integrable_sq
      have hb_meas :
          Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i) ^ 2) :=
        ((measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))).pow_const 2
      refine hloc.mono' (hb_meas.aestronglyMeasurable.mul hloc.1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
      have hb_le : erasureIndicator (ω.2.2 k i) ^ 2 ≤ 1 := by
        nlinarith [erasureIndicator_nonneg (ω.2.2 k i), erasureIndicator_le_one (ω.2.2 k i)]
      exact mul_le_of_le_one_left (sq_nonneg _) hb_le
    have hR_int : Integrable (fun ω ↦ erasureIndicator (ω.2.2 k i) *
        fPre (qfedTDStepSplit N k ω).1) μ := by
      have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))
      refine hf_int_ω.mono' (hb_meas.aestronglyMeasurable.mul hf_int_ω.1) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (erasureIndicator_nonneg _), hf_eq]
      have hpos : 0 ≤ 16 * δSqAt Φ rμ γ Q θ₀ α θStar k ω + 24 * σ ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [abs_of_nonneg hpos]
      exact mul_le_of_le_one_left hpos (erasureIndicator_le_one _)
    calc
      (∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 * ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ)
          ≤ ∫ ω, erasureIndicator (ω.2.2 k i) * fPre (qfedTDStepSplit N k ω).1 ∂μ :=
            integral_mono_ae hL_int hR_int (ae_of_all _ fun ω ↦ by
              dsimp only
              rw [erasureIndicator_sq, hf_eq]
              exact mul_le_mul_of_nonneg_left (hloc_sq i ω) (erasureIndicator_nonneg _))
      _ = p * ∫ ω, fPre (qfedTDStepSplit N k ω).1 ∂μ :=
            integral_erasure_mul_pref_eq (f := fPre) i hfPre_int
      _ = p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
            simp_rw [hf_eq]
            have hi := integrable_δSqAt (N := N) Φ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α θStar hp0 hp1 k
            rw [integral_add (hi.const_mul 16) (integrable_const _), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hsum_le :
      (∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
        ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ) ≤
      (N : ℝ) * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by
    calc
      (∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
          ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ)
          ≤ ∑ _ : Fin N,
              (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
            Finset.sum_le_sum fun i _ ↦ heras_loc i
      _ = (N : ℝ) * (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  calc
    (∫ ω, ‖((N : ℝ)⁻¹) • ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
        (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)‖ ^ 2 ∂μ)
        ≤ (ζ / (N : ℝ) ^ 2) * ∑ i : Fin N, ∫ ω, erasureIndicator (ω.2.2 k i) ^ 2 *
            ‖localTDAt Φ rμ γ Q θ₀ α ω i k‖ ^ 2 ∂μ := hq
    _ ≤ (ζ / (N : ℝ) ^ 2) * ((N : ℝ) *
          (p * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2))) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg hQ.zeta_nonneg (sq_nonneg _))
    _ = ζ * p / (N : ℝ) *
          (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2) := by
        field_simp [hN_pos.ne']

/-- **Lemma 2 (, Key Technical Result)**:
For $k \ge \tau$, where $\tau$ is the $\alpha^q$-mixing time (`IsTDMixingTime`),
$$\mathbb{E}[\|\mathbf{v}_k\|^2] \le 60 \zeta' p \mathbb{E}[\delta_k^2] +
12 \sigma^2 p \left(10 \frac{\zeta'}{N} + \alpha^{2q}\right),$$
where $\zeta' = \max\{1, \zeta\}$ and $\sigma = \max\{1, \bar{r}, \|\theta^*\|\}$. -/
theorem lemma_claim_1 {N m : ℕ} (hN : 1 ≤ N) {Φ : Matrix S (Fin m) ℝ}
    (hΦ : IsNormalizedFeatures Φ) (Pμ : Matrix S S ℝ) (hP : IsStochasticMatrix Pμ)
    {rμ : S → ℝ} {rbar : ℝ} (hr : ∀ s, |rμ s| ≤ rbar) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (π : S → ℝ) (s₀ : S) {Ωq : Type*} [MeasurableSpace Ωq] {μq : Measure Ωq}
    [IsProbabilityMeasure μq] {Q : EuclideanSpace ℝ (Fin m) → Ωq → EuclideanSpace ℝ (Fin m)}
    {ζ : ℝ} (hQ : IsUnbiasedQuantizer μq Q ζ) (θ₀ : EuclideanSpace ℝ (Fin m))
    {α : ℝ} (hα₀ : 0 ≤ α) (θStar : EuclideanSpace ℝ (Fin m))
    (hθStar : steadyTDDir Φ Pμ rμ γ π θStar = 0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {q τ k : ℕ} (htau : IsTDMixingTime Φ Pμ rμ γ π τ (α ^ q)) (hk : τ ≤ k) :
    (∫ ω : QFedTDProbSpace N S Ωq,
      ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2
      ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) ≤
    60 * (max 1 ζ) * p *
      (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1) +
      12 * (max 1 (max rbar ‖θStar‖)) ^ 2 * p *
        (10 * (max 1 ζ) / (N : ℝ) + α ^ (2 * q)) := by
  let μ := qfedTDMeasure N Pμ hP s₀ μq p hp0 hp1
  let ζ' := max 1 ζ
  let σ := max 1 (max rbar ‖θStar‖)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hζ'_ge1 : 1 ≤ ζ' := le_max_left 1 ζ
  have hζ_le : ζ ≤ ζ' := le_max_right 1 ζ
  let U₁ : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∑ i : Fin N, erasureIndicator (ω.2.2 k i) • tdDir Φ γ θStar (obsAt rμ ω i k)
  let U₂ : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      (localTDAt Φ rμ γ Q θ₀ α ω i k - tdDir Φ γ θStar (obsAt rμ ω i k))
  let U₃ : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ∑ i : Fin N, erasureIndicator (ω.2.2 k i) •
      (quantTDAt Φ rμ γ Q θ₀ α ω i k - localTDAt Φ rμ γ Q θ₀ α ω i k)
  let G_err : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m) := fun ω ↦
    ((N : ℝ)⁻¹) • U₃ ω
  have hv_split (ω : QFedTDProbSpace N S Ωq) :
      aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) =
        ((N : ℝ)⁻¹) • (U₁ ω + U₂ ω + U₃ ω) := by
    dsimp only [U₁, U₂, U₃]
    rw [aggDirAt_def]
    simp only [quantTDAt_def, localTDAt_def]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add, ← smul_add, add_sub_cancel, add_sub_cancel]
  have hU₁_memLp : MemLp U₁ 2 μ := by
    refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
    have hstar_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦
        tdDir Φ γ θStar (obsAt rμ ω i k)) :=
      (measurable_tdDir_traj Φ rμ γ θStar k).comp ((measurable_pi_apply i).comp measurable_fst)
    have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
      (measurable_of_countable erasureIndicator).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
          (measurable_snd.comp measurable_snd)))
    refine MemLp.of_bound (hb_meas.aestronglyMeasurable.smul hstar_meas.aestronglyMeasurable)
      (2 * ‖θStar‖ + rbar) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _) |>.trans
      (norm_tdDir_le hΦ hγ₀ hγ₁ θStar (o := obsAt rμ ω i k) (hr (ω.1 i k)))
  have hG_err_memLp : MemLp G_err 2 μ := by
    have heq : (G_err : QFedTDProbSpace N S Ωq → EuclideanSpace ℝ (Fin m)) = fun ω ↦
        aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
          ((N : ℝ)⁻¹) • ∑ i : Fin N,
            erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k := by
      funext ω
      dsimp only [G_err, U₃]
      rw [aggDirAt_def]
      simp only [quantTDAt_def, localTDAt_def]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
    have hgN_memLp : MemLp (fun ω : QFedTDProbSpace N S Ωq ↦
        ((N : ℝ)⁻¹) • ∑ i : Fin N,
          erasureIndicator (ω.2.2 k i) • localTDAt Φ rμ γ Q θ₀ α ω i k) 2 μ := by
      refine MemLp.const_smul (memLp_finsetSum Finset.univ fun i _ ↦ ?_) ((N : ℝ)⁻¹)
      have hloc := memLp_localTDAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k i
      have hb_meas : Measurable (fun ω : QFedTDProbSpace N S Ωq ↦ erasureIndicator (ω.2.2 k i)) :=
        (measurable_of_countable erasureIndicator).comp
          ((measurable_pi_apply i).comp ((measurable_pi_apply k).comp
            (measurable_snd.comp measurable_snd)))
      refine hloc.norm.mono' (hb_meas.aestronglyMeasurable.smul hloc.aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (erasureIndicator_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (erasureIndicator_le_one _)
    rw [heq]
    exact (memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).sub hgN_memLp
  have hU₂_memLp : MemLp U₂ 2 μ := by
    have heq : U₂ = fun ω ↦
        (N : ℝ) • aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω) -
          U₁ ω - (N : ℝ) • G_err ω := by
      funext ω
      dsimp [G_err]
      rw [hv_split, smul_add, smul_add, smul_smul, mul_inv_cancel₀ hN_pos.ne', one_smul]
      abel
    rw [heq]
    exact (((memLp_aggDirAt (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k).const_smul
      (N : ℝ)).sub hU₁_memLp).sub (hG_err_memLp.const_smul (N : ℝ))
  have hpt (ω : QFedTDProbSpace N S Ωq) :
      ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ≤
        3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₁ ω‖ ^ 2 +
          3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₂ ω‖ ^ 2 +
          3 * ‖G_err ω‖ ^ 2 := by
    rw [hv_split, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    have h3 := norm_add_three_sq_le_three_mul (U₁ ω) (U₂ ω) (U₃ ω)
    have hG : ‖G_err ω‖ ^ 2 = ((N : ℝ) ^ 2)⁻¹ * ‖U₃ ω‖ ^ 2 := by
      dsimp [G_err]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow]
    nlinarith [inv_nonneg.mpr (sq_nonneg (N : ℝ))]
  have hU₁_bd := integral_norm_sum_erasure_tdDir_star_sq_le (N := N) hΦ Pμ hP hr hγ₀ hγ₁
    π s₀ (μq := μq) hα₀ θStar hθStar hp0 hp1 htau hk
  have hU₂_bd := integral_norm_sum_erasure_tdDir_diff_sq_le (N := N) hΦ Pμ hP rμ hγ₀ hγ₁
    s₀ hQ θ₀ α θStar hp0 hp1 k
  have hG_err_bd := integral_norm_aggDirQuantErr_sq_bound hN hΦ Pμ hP hr hγ₀ hγ₁
    s₀ hQ θ₀ α θStar hp0 hp1 k
  have hδ_nn : 0 ≤ ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hmain_int :
      (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ) ≤
        3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₁ ω‖ ^ 2 ∂μ) +
          3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₂ ω‖ ^ 2 ∂μ) +
          3 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := by
    have hi1 := (hU₁_memLp.norm.integrable_sq).const_mul (3 * ((N : ℝ) ^ 2)⁻¹)
    have hi2 := (hU₂_memLp.norm.integrable_sq).const_mul (3 * ((N : ℝ) ^ 2)⁻¹)
    have hi3 := (hG_err_memLp.norm.integrable_sq).const_mul 3
    have hi12 : Integrable (fun ω ↦ 3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₁ ω‖ ^ 2 +
        3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₂ ω‖ ^ 2) μ := hi1.add hi2
    calc
      (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ)
          ≤ ∫ ω, (3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₁ ω‖ ^ 2 +
              3 * ((N : ℝ) ^ 2)⁻¹ * ‖U₂ ω‖ ^ 2 + 3 * ‖G_err ω‖ ^ 2) ∂μ :=
            integral_mono_ae
              (integrable_norm_aggDirAt_sq (N := N) hΦ Pμ hP rμ hγ₀ hγ₁ s₀ hQ θ₀ α hp0 hp1 k)
              (hi12.add hi3) (ae_of_all _ hpt)
      _ = 3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₁ ω‖ ^ 2 ∂μ) +
            3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₂ ω‖ ^ 2 ∂μ) +
            3 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := by
            rw [integral_add hi12 hi3, integral_add hi1 hi2,
              integral_const_mul, integral_const_mul, integral_const_mul]
  have hsimp :
      3 * ((N : ℝ) ^ 2)⁻¹ * (16 * σ ^ 2 * (N : ℝ) * p +
          4 * (N : ℝ) ^ 2 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
        3 * ((N : ℝ) ^ 2)⁻¹ * (4 * p * (N : ℝ) ^ 2 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
        3 * (ζ * p / (N : ℝ) * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) =
      (12 + 48 * ζ / (N : ℝ)) * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
        (48 + 72 * ζ) * σ ^ 2 * p / (N : ℝ) +
        12 * p ^ 2 * σ ^ 2 * α ^ (2 * q) := by
    field_simp [hN_pos.ne']
    ring
  have hc1 : (12 + 48 * ζ / (N : ℝ)) * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) ≤
      60 * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) := by
    have hdiv : ζ / (N : ℝ) ≤ ζ := div_le_self hQ.zeta_nonneg hN_ge1
    have h1 : 12 + 48 * ζ / (N : ℝ) ≤ 60 * ζ' := by
      calc
        12 + 48 * ζ / (N : ℝ) ≤ 12 + 48 * ζ :=
              add_le_add_right
                ((mul_div_assoc 48 ζ (N : ℝ)).trans_le
                  (mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 48))) 12
        _ ≤ 12 * ζ' + 48 * ζ' := add_le_add
              (by linarith)
              (mul_le_mul_of_nonneg_left hζ_le (by norm_num))
        _ = 60 * ζ' := by ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp0) hδ_nn
  have hc2 : (48 + 72 * ζ) * σ ^ 2 * p / (N : ℝ) ≤ 120 * ζ' * σ ^ 2 * p / (N : ℝ) := by
    have h1 : 48 + 72 * ζ ≤ 120 * ζ' := by linarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (sq_nonneg σ)) hp0)
      hN_pos.le
  have hc3 : 12 * p ^ 2 * σ ^ 2 * α ^ (2 * q) ≤ 12 * σ ^ 2 * p * α ^ (2 * q) := by
    have hp_sq : p ^ 2 ≤ p := by nlinarith
    have h1 : 12 * p ^ 2 * σ ^ 2 ≤ 12 * σ ^ 2 * p := by
      nlinarith [hp_sq, sq_nonneg σ]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hα₀ (2 * q))
  have hrhs :
      12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) =
        120 * ζ' * σ ^ 2 * p / (N : ℝ) + 12 * σ ^ 2 * p * α ^ (2 * q) := by ring
  calc
    (∫ ω, ‖aggDirAt Φ rμ γ Q ω k (qfedTDIterate Φ rμ γ Q θ₀ α k ω)‖ ^ 2 ∂μ)
        ≤ 3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₁ ω‖ ^ 2 ∂μ) +
            3 * ((N : ℝ) ^ 2)⁻¹ * (∫ ω, ‖U₂ ω‖ ^ 2 ∂μ) +
            3 * (∫ ω, ‖G_err ω‖ ^ 2 ∂μ) := hmain_int
    _ ≤ 3 * ((N : ℝ) ^ 2)⁻¹ * (16 * σ ^ 2 * (N : ℝ) * p +
            4 * (N : ℝ) ^ 2 * p ^ 2 * σ ^ 2 * α ^ (2 * q)) +
          3 * ((N : ℝ) ^ 2)⁻¹ * (4 * p * (N : ℝ) ^ 2 * ∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          3 * (ζ * p / (N : ℝ) * (16 * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) + 24 * σ ^ 2)) :=
        add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left hU₁_bd (by positivity))
          (mul_le_mul_of_nonneg_left hU₂_bd (by positivity)))
          (mul_le_mul_of_nonneg_left hG_err_bd zero_le_three)
    _ ≤ 60 * ζ' * p * (∫ ω, δSqAt Φ rμ γ Q θ₀ α θStar k ω ∂μ) +
          12 * σ ^ 2 * p * (10 * ζ' / (N : ℝ) + α ^ (2 * q)) := by
        linarith [hc1, hc2, hc3, hrhs, hsimp]

end DirectionSecondMoment

end Papers.arxiv_2305_08104
