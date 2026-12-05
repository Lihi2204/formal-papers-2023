module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2311_12652/README.md. -/

public import Papers.arxiv_2311_12652.DescentLemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-! # Lyapunov Potential Descent and Horizon Telescoping for FedDRO
Formalizes state-independent inner-embedding tracking, one-step Lyapunov potential descent,
communication-block and horizon-summed client-drift bounds (Term XIII and synchronization-round
sums), and horizon-$T$ telescoped potential bounds on `(FedDROHistSpace, fedDROHistMeasure)` for
Algorithm 2 (`FedDRO`, arXiv:2311.12652v1, Appendix G, Lemmas G.5–G.6 and Theorem G.7). -/
public section
open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace
namespace Papers.arxiv_2311_12652
universe u₁ u₂
local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)
local notation "avg_" => clientAverage
attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure
/-! ## Section 1: Constants and State-Independent Inner Noise -/
/-- State-independent inner stochastic noise condition on $g_k(x; \zeta) - g_k(x)$. -/
def IsStateIndepInnerNoise {K d d_g : ℕ} {Ω_g : Type*} (g : Fin K → ℝ^d → ℝ^d_g) (gStoch : Fin K →
  ℝ^d → Ω_g → ℝ^d_g) : Prop := ∀ k x₁ x₂ ζ, gStoch k x₁ ζ - g k x₁ = gStoch k x₂ ζ - g k x₂
/-- Simp characterization of `IsStateIndepInnerNoise`. -/
@[simp] theorem isStateIndepInnerNoise_iff {K d d_g : ℕ} {Ω_g : Type*} (g : Fin K → ℝ^d → ℝ^d_g)
    (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g) : IsStateIndepInnerNoise g gStoch ↔ ∀ k x₁ x₂ ζ, gStoch k
    x₁ ζ - g k x₁ = gStoch k x₂ ζ - g k x₂ := by rfl
/-- Deterministic inner evaluations $g_k(x; \zeta) = g_k(x)$ satisfy `IsStateIndepInnerNoise`. -/
theorem isStateIndepInnerNoise_of_det {K d d_g : ℕ} {Ω_g : Type*} (g : Fin K → ℝ^d → ℝ^d_g) :
    IsStateIndepInnerNoise g (fun k x (_ : Ω_g) ↦ g k x) := fun _ _ _ _ ↦ by simp
/-- Momentum scaling constant $c_\beta = 4 \max(B_g^2, B_g^4) L_f^2$. -/
noncomputable def repairedCBeta (B_g L_f : ℝ) : ℝ := 4 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2
/-- Unfolding lemma for `repairedCBeta`. -/
theorem repairedCBeta_def (B_g L_f : ℝ) : repairedCBeta B_g L_f = 4 * max (B_g ^ 2) (B_g ^ 4) * L_f
    ^ 2 := by rfl
/-- Positivity of `repairedCBeta` when $B_g > 0$ and $L_f > 0$. -/
theorem repairedCBeta_pos {B_g L_f : ℝ} (hBg : 0 < B_g) (hLf : 0 < L_f) : 0 < repairedCBeta B_g L_f
    := by rw [repairedCBeta_def]; positivity
/-- `4 * B_g ^ 2 * L_f ^ 2` is bounded above by `repairedCBeta B_g L_f`. -/
theorem four_mul_bg_sq_le_repairedCBeta (B_g L_f : ℝ) : 4 * B_g ^ 2 * L_f ^ 2 ≤ repairedCBeta B_g
    L_f := by
  rw [repairedCBeta_def]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    (sq_nonneg L_f)
/-- Reduction of `repairedCBeta` to $4 B_g^4 L_f^2$ when $1 \le B_g$. -/
@[simp] theorem repairedCBeta_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_f : ℝ) : repairedCBeta B_g
    L_f = 4 * B_g ^ 4 * L_f ^ 2 := by
  rw [repairedCBeta_def, max_eq_right (pow_le_pow_right₀ hBg (by decide))]
/-- Composite drift constant $10 L_h^2 + B_f^2 L_g^2 + 40 \max(B_g^2, B_g^4) L_f^2$. -/
noncomputable def barLfg (L_h B_f L_g B_g L_f : ℝ) : ℝ := 10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 + 40 *
  max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2
/-- Unfolding lemma for `barLfg`. -/
theorem barLfg_def (L_h B_f L_g B_g L_f : ℝ) : barLfg L_h B_f L_g B_g L_f = 10 * L_h ^ 2 + B_f ^ 2 *
    L_g ^ 2 + 40 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2 := by rfl
/-- Positivity of `barLfg` when $L_h > 0$. -/
theorem barLfg_pos {L_h B_f L_g B_g L_f : ℝ} (hLh : 0 < L_h) : 0 < barLfg L_h B_f L_g B_g L_f := by
  rw [barLfg_def]; positivity
/-- Reduction of `barLfg` when $1 \le B_g$. -/
@[simp] theorem barLfg_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) : barLfg L_h B_f
    L_g B_g L_f = 10 * L_h ^ 2 + B_f ^ 2 * L_g ^ 2 + 40 * B_g ^ 4 * L_f ^ 2 := by
  rw [barLfg_def, max_eq_right (pow_le_pow_right₀ hBg (by decide))]
/-- Relaxed composite drift constant $10 L_h^2 + 20 B_f^2 L_g^2 + 40 \max(B_g^2, B_g^4) L_f^2$. -/
noncomputable def barLfgThm7 (L_h B_f L_g B_g L_f : ℝ) : ℝ := 10 * L_h ^ 2 + 20 * B_f ^ 2 * L_g ^ 2
  + 40 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2
/-- Unfolding lemma for `barLfgThm7`. -/
theorem barLfgThm7_def (L_h B_f L_g B_g L_f : ℝ) : barLfgThm7 L_h B_f L_g B_g L_f = 10 * L_h ^ 2 +
    20 * B_f ^ 2 * L_g ^ 2 + 40 * max (B_g ^ 2) (B_g ^ 4) * L_f ^ 2 := by rfl
/-- `barLfg` is bounded above by `barLfgThm7`. -/
theorem barLfg_le_barLfgThm7 (L_h B_f L_g B_g L_f : ℝ) : barLfg L_h B_f L_g B_g L_f ≤ barLfgThm7 L_h
    B_f L_g B_g L_f := by
  rw [barLfg_def, barLfgThm7_def]; nlinarith [mul_nonneg (sq_nonneg B_f) (sq_nonneg L_g)]
/-- Reduction of `barLfgThm7` when $1 \le B_g$. -/
@[simp] theorem barLfgThm7_of_one_le_bg {B_g : ℝ} (hBg : 1 ≤ B_g) (L_h B_f L_g L_f : ℝ) : barLfgThm7
    L_h B_f L_g B_g L_f = 10 * L_h ^ 2 + 20 * B_f ^ 2 * L_g ^ 2 + 40 * B_g ^ 4 * L_f ^ 2 := by
  rw [barLfgThm7_def, max_eq_right (pow_le_pow_right₀ hBg (by decide))]
/-! ## Product-Measure and Real Algebraic Helpers -/
private lemma integral_inner_pi_zero_aux {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i,
    MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} {i j :
    ι} (hij : i ≠ j) {u : α i → ℝ^m} {v : α j → ℝ^m} (hu : Integrable u (μ i)) (hv : Integrable v (μ
    j)) (hu0 : (∫ a, u a ∂(μ i)) = 0) : (∫ ξ : ∀ k, α k, inner ℝ (u (ξ i)) (v (ξ j)) ∂(Measure.pi
    μ)) = 0 := by
  classical
  let g (r : Fin m) : ∀ k, α k → ℝ := fun k x ↦ if hk : k = i then u (hk ▸ x) r else if hk' : k = j
    then v (hk' ▸ x) r else 1
  have hprod : ∀ r (ξ : ∀ k, α k), v (ξ j) r * u (ξ i) r = ∏ k, g r k (ξ k) := fun r ξ ↦ by
    have hj : j ∈ Finset.univ \ ({i} : Finset ι) :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simpa using hij.symm⟩
    rw [Finset.prod_eq_mul_prod_sdiff_singleton (s := Finset.univ) (f := fun k ↦ g r k (ξ k)) i
      (fun h ↦ absurd (Finset.mem_univ i) h), Finset.prod_eq_mul_prod_sdiff_singleton
      (s := Finset.univ \ {i}) (f := fun k ↦ g r k (ξ k)) j (fun h ↦ absurd hj h),
      Finset.prod_eq_one fun k hk ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at hk; simp [g, hk.1.2, hk.2],
      mul_one]; simp [g, hij.symm, mul_comm]
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum Finset.univ fun r _ ↦ by
    simp_rw [hprod r]; refine MeasureTheory.Integrable.fintype_prod_dep (μ := μ) fun k ↦ ?_
    dsimp [g]; split_ifs with hk hk'
    · subst hk; exact (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp hu
    · subst hk'; exact (EuclideanSpace.proj (𝕜 := ℝ) r).integrable_comp hv
    · exact integrable_const 1]
  refine Finset.sum_eq_zero fun r _ ↦ ?_; simp_rw [hprod r, integral_fintype_prod_eq_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [show g r i = fun a ↦ u a r from funext fun a ↦ by simp [g]]
  have := (EuclideanSpace.proj (𝕜 := ℝ) r).integral_comp_comm hu; rwa [hu0, map_zero] at this
private lemma integral_norm_sum_pi_sq {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace
    (α i)] {μ : ∀ i, Measure (α i)} [∀ i, IsProbabilityMeasure (μ i)] {m : ℕ} {φ : ∀ i, α i → ℝ^m}
    (hm : ∀ i, StronglyMeasurable (φ i)) (h2 : ∀ i, Integrable (fun a ↦ ‖φ i a‖ ^ 2) (μ i)) (h0 : ∀
    i, (∫ a, φ i a ∂(μ i)) = 0) : (∫ ξ : ∀ i, α i, ‖∑ i : ι, φ i (ξ i)‖ ^ 2 ∂(Measure.pi μ)) = ∑ i :
    ι, ∫ a, ‖φ i a‖ ^ 2 ∂(μ i) := by
  have hInt : ∀ i j : ι, Integrable (fun ξ : ∀ k, α k ↦ inner ℝ (φ i (ξ i)) (φ j (ξ j))) (Measure.pi
    μ) := fun i j ↦ integrable_inner_of_sq ((hm i).comp_measurable (measurable_pi_apply i)) ((hm
    j).comp_measurable (measurable_pi_apply j)) (integrable_comp_eval (μ := μ) (i := i) (h2 i))
    (integrable_comp_eval (μ := μ) (i := j) (h2 j))
  simp_rw [show ∀ ξ : ∀ k, α k, ‖∑ i : ι, φ i (ξ i)‖ ^ 2 =
    ∑ i : ι, ∑ j : ι, inner ℝ (φ i (ξ i)) (φ j (ξ j)) from fun _ ↦ by
      rw [← real_inner_self_eq_norm_sq, sum_inner]; simp_rw [inner_sum]]
  rw [integral_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hInt i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hInt i j, Finset.sum_eq_single i (fun j _ hji ↦
    integral_inner_pi_zero_aux hji.symm (integrable_of_norm_sq (hm i) (h2 i)) (integrable_of_norm_sq
    (hm j) (h2 j)) (h0 i)) (by simp)]; simp_rw [real_inner_self_eq_norm_sq]
  exact integral_comp_eval (μ := μ) (i := i) ((hm i).norm.pow 2).aestronglyMeasurable
private lemma client_avg_pi_props {α : Type*} [MeasurableSpace α] {n m : ℕ} (hn : 0 < n) {μ : Fin n
    → Measure α} [∀ i, IsProbabilityMeasure (μ i)] {φ : Fin n → α → ℝ^m} {C : ℝ} (hm : ∀ i,
    StronglyMeasurable (φ i)) (h2 : ∀ i, Integrable (fun a ↦ ‖φ i a‖ ^ 2) (μ i)) (h0 : ∀ i, (∫ a, φ
    i a ∂(μ i)) = 0) (hbd : ∀ i, (∫ a, ‖φ i a‖ ^ 2 ∂(μ i)) ≤ C) : StronglyMeasurable (fun ξ : Fin n
    → α ↦ avg_ (fun i ↦ φ i (ξ i))) ∧ Integrable (fun ξ : Fin n → α ↦ ‖avg_ (fun i ↦ φ i (ξ i))‖ ^
    2) (Measure.pi μ) ∧ (∫ ξ : Fin n → α, avg_ (fun i ↦ φ i (ξ i)) ∂(Measure.pi μ)) = 0 ∧ (∫ ξ : Fin
    n → α, ‖avg_ (fun i ↦ φ i (ξ i))‖ ^ 2 ∂(Measure.pi μ)) ≤ C / (n : ℝ) := by
  have hsm : ∀ i : Fin n, StronglyMeasurable (fun ξ : Fin n → α ↦ φ i (ξ i)) := fun i ↦ (hm
    i).comp_measurable (measurable_pi_apply i)
  refine ⟨stronglyMeasurable_clientAverage hsm, integrable_norm_clientAverage_sq hsm fun i ↦
    integrable_comp_eval (μ := μ) (i := i) (h2 i), ?_, ?_⟩
  · simp_rw [clientAverage_def]; rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦
      integrable_comp_eval (μ := μ) (i := i) (integrable_of_norm_sq (hm i) (h2 i))]
    have hi : ∀ i : Fin n, (∫ ξ : Fin n → α, φ i (ξ i) ∂(Measure.pi μ)) = 0 := fun i ↦
      (integral_comp_eval (μ := μ) (i := i) (hm i).aestronglyMeasurable).trans (h0 i)
    simp [hi]
  · simp_rw [clientAverage_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul,
      integral_norm_sum_pi_sq hm h2 h0]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbd i) (sq_nonneg _)).trans_eq
      (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [Nat.cast_ne_zero.mpr hn.ne'])
private lemma one_sub_sq_le_one_and_sub {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    (1 - β) ^ 2 ≤ 1 ∧ (1 - β) ^ 2 ≤ 1 - β := ⟨by nlinarith, by nlinarith⟩
private lemma le_of_cβ_le_one (a : ℝ) {c : ℝ} (hc : c ≤ 1) (ha : 0 ≤ a) : a * c ≤ a := by
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hc ha
private lemma mul_cβ_div_le {c : ℝ} (hc : c ≤ 1) {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
  : a * c * b / d ≤ a * b / d := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
  (le_of_cβ_le_one a hc ha) hb) hd
private lemma div_mul_bounds {I : ℕ} (hI : 0 < I) (t : ℕ) : (t / I) * I ≤ t ∧ t < (t / I) * I + I ∧
    t - (t / I) * I = t % I := by
  have := Nat.div_add_mod t I; have := Nat.mod_lt t hI; have := Nat.mul_comm I (t / I)
  exact ⟨Nat.div_mul_le_self t I, by omega, by omega⟩
private lemma two_mul_sum_range_sq_le (m : ℕ) (hm : 1 ≤ m) : 2 * (∑ r ∈ Finset.range m, (r : ℝ) ^ 2)
    ≤ ((m : ℝ) - 1) ^ 2 * (m : ℝ) := by
  induction m with
  | zero => exact absurd hm (by decide)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hp; · simp
    rw [Finset.sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one]
    nlinarith [ih hp,
      mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hp : (1 : ℝ) ≤ m)) (Nat.cast_nonneg m)]
private lemma two_mul_sum_mod_sq_le {I : ℕ} (hI : 0 < I) : ∀ T : ℕ, 2 * (∑ t ∈ Finset.range T, ((t %
    I : ℕ) : ℝ) ^ 2) ≤ ((I : ℝ) - 1) ^ 2 * (T : ℝ) := by
  have hbase : ∀ m ≤ I, 2 * (∑ t ∈ Finset.range m, ((t % I : ℕ) : ℝ) ^ 2) ≤
      ((I : ℝ) - 1) ^ 2 * (m : ℝ) := fun m hmI ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos; · simp
    rw [Finset.sum_congr rfl fun t ht ↦ by
      rw [Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp ht) hmI)]]
    exact (two_mul_sum_range_sq_le m hm_pos).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (sub_nonneg.mpr (Nat.one_le_cast.mpr hm_pos))
      (by linarith [show (m : ℝ) ≤ I from Nat.cast_le.mpr hmI]) 2) (Nat.cast_nonneg m))
  intro T; induction T using Nat.strong_induction_on with | ind T ih =>
    by_cases hTI : T ≤ I; · exact hbase T hTI
    push Not at hTI; obtain ⟨m, rfl⟩ : ∃ m, T = I + m := ⟨T - I, (Nat.add_sub_of_le hTI.le).symm⟩
    rw [Finset.sum_range_add, mul_add, show ∑ x ∈ Finset.range m, (((I + x) % I : ℕ) : ℝ) ^ 2 =
      ∑ x ∈ Finset.range m, ((x % I : ℕ) : ℝ) ^ 2 from Finset.sum_congr rfl fun x _ ↦ by
        rw [Nat.add_mod_left], Nat.cast_add]; linarith [hbase I le_rfl, ih m (by omega)]
private lemma card_sync_steps_le {I : ℕ} (T : ℕ) : (((Finset.range T).filter (fun t ↦ (t + 1) % I =
    0)).card : ℝ) ≤ (T : ℝ) / (I : ℝ) := by
  have hpos : ∀ t, (t + 1) % I = 0 → 0 < (t + 1) / I := fun t ht0 ↦ by
    by_contra h0; push Not at h0; have hdm := Nat.div_add_mod (t + 1) I
    rw [Nat.eq_zero_of_le_zero h0, ht0] at hdm; omega
  refine (Nat.cast_le.mpr ((Finset.card_le_card_of_injOn (fun t ↦ (t + 1) / I - 1) (fun t ht ↦ ?_)
    fun t₁ ht₁ t₂ ht₂ heq ↦ ?_).trans_eq (Finset.card_range (T / I)))).trans Nat.cast_div_le
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.coe_range,
      Set.mem_Iio] at ht ⊢
    have := Nat.div_le_div_right (c := I) (show t + 1 ≤ T by omega); have := hpos t ht.2; omega
  · dsimp only at heq; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht₁ ht₂
    have := hpos t₁ ht₁.2; have := hpos t₂ ht₂.2
    have hmEq : I * ((t₁ + 1) / I) = I * ((t₂ + 1) / I) := congrArg (I * ·) (by omega)
    have hdm₁ := Nat.div_add_mod (t₁ + 1) I; have hdm₂ := Nat.div_add_mod (t₂ + 1) I
    rw [ht₁.2, add_zero] at hdm₁; rw [ht₂.2, add_zero] at hdm₂; omega
private lemma sum_range_sub_eq (V : ℕ → ℝ) (T : ℕ) : ∑ t ∈ Finset.range T, (V (t + 1) - V t) = V T -
    V 0 := by
  induction T with | zero => simp | succ T ih => rw [Finset.sum_range_succ, ih]; ring
private lemma sum_linear_step (f d j : ℕ → ℝ) (a b c : ℝ) (T : ℕ) : ∑ t ∈ Finset.range T, (a * f t +
    b * d t + j t + c) = a * (∑ t ∈ Finset.range T, f t) + b * (∑ t ∈ Finset.range T, d t) + (∑ t ∈
    Finset.range T, j t) + (T : ℝ) * c := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
section FedDROProcess
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} {f : ℝ^d_g → ℝ} {gradHStoch : Fin K →
  ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g} {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g
  →L[ℝ] ℝ^d)} {η β : ℕ → ℝ} {I : ℕ} {x₀ : ℝ^d} {y₀ : ℝ^d_g} [MeasurableSpace Ω_h] [MeasurableSpace
  Ω_g] {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g} [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g} {L_f L_h L_g
  B_f B_g σ_h σ_g Δ_h Δ_g : ℝ}
local notation "gH_" => gradHStoch
local notation "aJ_" => adjJacGStoch
local notation "Φ_" => fedCompositeObj h f g
local notation "cB_" => repairedCBeta B_g L_f
local notation "mBg_" => max (B_g ^ 2) (B_g ^ 4)
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
local notation "BG_" => FedDROBatchGSpace K b_g Ω_g
local notation "X_" => fedDROX (b_h := b_h) (b_g := b_g) f gH_ gStoch aJ_ η β I x₀ y₀
local notation "bX_" => fedDROBarX (b_h := b_h) (b_g := b_g) f gH_ gStoch aJ_ η β I x₀ y₀
local notation "bY_" => fedDROBarY (b_h := b_h) (b_g := b_g) f gH_ gStoch aJ_ η β I x₀ y₀
local notation "XN_" => fedDROXNextPair (b_h := b_h) (b_g := b_g) (f := f) (gradHStoch := gH_)
  (gStoch := gStoch) (adjJacGStoch := aJ_) (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
local notation "μH_" => fedDROHistMeasure b_h b_g μ_h μ_g
local notation "μBG_" => fedDROBatchGMeasure b_g μ_g
local notation "Pot_" => fedDROPotVal b_h b_g f gH_ gStoch aJ_ η β I x₀ y₀ μ_h μ_g h g
local notation "LΦ_" => phiSmoothConst L_h B_f L_g B_g L_f
local notation "DSum_" t:max => ∑ k : Fin K, ∫ ω, ‖X_ t ω k - bX_ t ω‖ ^ 2 ∂(μH_ t)
local notation "D_" t:max => (K : ℝ)⁻¹ * (DSum_ t)
local notation "YErr_" t:max => ∫ ω, ‖bY_ t ω - avg_ (fun k ↦ g k (X_ t ω k))‖ ^ 2 ∂(μH_ t)
local notation "CAvg_" t:max => ∫ ω, ‖avg_ (fedDROGradPhiCond (b_h := b_h) (b_g := b_g) f gH_ gStoch
  aJ_ η β I x₀ y₀ h g t ω)‖ ^ 2 ∂(μH_ t)
local notation "GPhi_" t:max => ∫ ω, ‖gradient Φ_ (bX_ t ω)‖ ^ 2 ∂(μH_ t)
local notation "Var1_" => σ_h ^ 2 / (b_h : ℝ) + B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ)
local notation "Het1_" => Δ_h ^ 2 + B_f ^ 2 * Δ_g ^ 2
local notation "VH3_" => (3 / 2) * Var1_ + (9 / 2) * Het1_
local notation "M18_" => 18 * L_h ^ 2 + 18 * B_f ^ 2 * L_g ^ 2
local notation "Ico_" t:max => Finset.Ico ((t / I) * I) t
local notation "rem_" t:max => ((t - (t / I) * I : ℕ) : ℝ)
local notation "cβ_" t:max => (1 - β (t + 1)) ^ 2
local notation "I1_" => ((I : ℝ) - 1) ^ 2
local notation "Kbg_" => (b_g : ℝ) * (K : ℝ)
local notation "Kbg2_" => (b_g : ℝ) * (K : ℝ) ^ 2
local notation "yCAvg_" t:max => 8 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 / Kbg_ * (CAvg_ t)
local notation "yDr_" t:max cD:max => (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 *
  L_g ^ 2) / Kbg2_ * (DSum_ t)
local notation "yTail_" hd:max t:max => hd + 4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * σ_h ^ 2 / ((b_h :
  ℝ) * (K : ℝ)) + (2 * (β (t + 1)) ^ 2 + 4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * B_f ^ 2) * σ_g ^ 2 /
  Kbg_ + 48 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * Δ_h ^ 2 / Kbg_ + 48 * (η t) ^ 2 * (cβ_ t) * B_f ^ 2 *
  B_g ^ 2 * Δ_g ^ 2 / Kbg_
local notation "ηBd1_" => Kbg_ / (2 * (LΦ_ * Kbg_ + 8 * B_g ^ 2))
local notation "ηBd2_" => (Kbg_ * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * mBg_ * L_f ^ 2)) / (B_g ^ 2
  * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2))
local notation "ηBdD_" => 1 / (3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2))
local notation "A2_" => 2 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2 + 8 * mBg_ * L_f ^ 2
local notation "At_" => (37 / 6) * L_h ^ 2 + (13 / 12) * B_f ^ 2 * L_g ^ 2 + (14 / 3) * mBg_ * L_f ^
  2
local notation "SJc_" => 2 * B_g ^ 2 / Kbg_
local notation "vSh1_" e:max => 2 * e ^ 2 * LΦ_ * σ_h ^ 2 / ((K : ℝ) * (b_h : ℝ))
local notation "vSh2_" e:max => 4 * e ^ 2 * B_g ^ 2 * σ_h ^ 2 / ((b_h : ℝ) * (K : ℝ))
local notation "vSg1_" e:max => 2 * e ^ 2 * LΦ_ * B_f ^ 2 * σ_g ^ 2 / Kbg_
local notation "vSg2_" e:max => e ^ 2 * (2 * cB_ ^ 2 + 4 * B_f ^ 2 * B_g ^ 2) * σ_g ^ 2 / Kbg_
local notation "vDh_" e:max => 48 * e ^ 2 * B_g ^ 2 * Δ_h ^ 2 / Kbg_
local notation "vDg_" e:max => 48 * e ^ 2 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 / Kbg_
local notation "PotStep_" hd:max e:max => hd + (vSh1_ e) + (vSh2_ e) + (vSg1_ e) + (vSg2_ e) + (vDh_
  e) + (vDg_ e)
local notation "Drift5_" => 5 * σ_h ^ 2 / (b_h : ℝ) + 5 * B_f ^ 2 * σ_g ^ 2 / (b_g : ℝ) + 15 * Δ_h ^
  2 + 15 * B_f ^ 2 * Δ_g ^ 2
local notation "PotTel_" hd:max e:max L:max T:max => hd + e ^ 3 * I1_ * (L / (b_h : ℝ)) * σ_h ^ 2 *
  (T : ℝ) + (vSh1_ e) * (T : ℝ) + (vSh2_ e) * (T : ℝ) + e ^ 3 * I1_ * (B_f ^ 2 * L / (b_g : ℝ)) *
  σ_g ^ 2 * (T : ℝ) + (vSg1_ e) * (T : ℝ) + (vSg2_ e) * (T : ℝ) + e ^ 3 * I1_ * (3 * L) * Δ_h ^ 2 *
  (T : ℝ) + (vDh_ e) * (T : ℝ) + e ^ 3 * I1_ * (3 * B_f ^ 2 * L) * Δ_g ^ 2 * (T : ℝ) + (vDg_ e) * (T
  : ℝ)
local notation "TelPhi_" η₀:max T:max => -(η₀ / 2) * (∑ t ∈ Finset.range T, GPhi_ t)
local notation "SyncTel_" η₀:max T:max => η₀ ^ 2 * I1_ / ((b_g : ℝ) * (K : ℝ) * (I : ℝ)) * (10 * B_g
  ^ 2 / (b_h : ℝ) * σ_h ^ 2 + 10 * B_f ^ 2 * B_g ^ 2 / (b_g : ℝ) * σ_g ^ 2 + 30 * B_g ^ 2 * Δ_h ^ 2
  + 30 * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2) * (T : ℝ)
omit [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma dsum_nn (t : ℕ) : 0 ≤ DSum_ t := Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
  sq_nonneg _
omit [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma d_nn (t : ℕ) : 0 ≤ D_ t := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (dsum_nn t)
/-! ## Section 2: State-Independent Inner-Embedding Tracking -/
section StateIndepTracking
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g) (hVar : BoundedVarAssump μ_h
  μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g)
include hSLip hVar
omit [∀ k, IsProbabilityMeasure (μ_h k)] hSLip in
private lemma y_tracking_slice_bound_stateIndep (hK : 0 < K) (hb_g : 0 < b_g) (hIndep :
    IsStateIndepInnerNoise g gStoch) (t : ℕ) (p : H_ t × (FedDROBatchHSpace K b_h Ω_h × BG_)) : (∫ ζ
    : BG_, ‖bY_ (t + 1) (p.1, (p.2, ζ)) - avg_ (fun k ↦ g k (XN_ t p k))‖ ^ 2 ∂μBG_) ≤ (cβ_ t) *
    ‖bY_ t p.1 - avg_ (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 + 2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / Kbg_ := by
  let cPrev : ℝ^d_g := (1 - β (t + 1)) • (bY_ t p.1 - avg_ (fun k ↦ g k (X_ t p.1 k)))
  let δCurr : Fin K → Ω_g → ℝ^d_g := fun k a ↦ gStoch k (XN_ t p k) a - g k (XN_ t p k)
  let wCurr : BG_ → ℝ^d_g := fun ζ ↦ avg_ (fun k ↦ avg_ (fun j ↦ δCurr k (ζ k j)))
  let wTot : BG_ → ℝ^d_g := fun ζ ↦ β (t + 1) • wCurr ζ
  have hψ := fun k : Fin K ↦ client_avg_pi_props hb_g (μ := fun _ : Fin b_g ↦ μ_g k)
    (φ := fun _ ↦ δCurr k) (fun _ ↦ (hVar.meas_g k (XN_ t p k)).sub stronglyMeasurable_const)
    (fun _ ↦ hVar.int_var_g k _) (fun _ ↦ by
      dsimp only [δCurr]; rw [integral_sub (hVar.integrable_gStoch k _) (integrable_const _),
        hVar.unbiased_g, integral_const, probReal_univ, one_smul, sub_self])
    (fun _ ↦ hVar.var_g k _)
  obtain ⟨hmwCurr, hi2wCurr, h0wCurr, hvarCurr⟩ := client_avg_pi_props hK (fun k ↦ (hψ k).1) (fun k
    ↦ (hψ k).2.1) (fun k ↦ (hψ k).2.2.1) (fun k ↦ (hψ k).2.2.2)
  rw [← fedDROBatchGMeasure_def] at hi2wCurr h0wCurr hvarCurr; rw [div_div] at hvarCurr
  have hmwTot : StronglyMeasurable wTot := hmwCurr.const_smul (β (t + 1))
  have hi2wTot : Integrable (fun ζ ↦ ‖wTot ζ‖ ^ 2) μBG_ := integrable_norm_smul_sq _ hi2wCurr
  have hpt : ∀ ζ : BG_, bY_ (t + 1) (p.1, (p.2, ζ)) - avg_ (fun k ↦ g k (XN_ t p k)) =
      cPrev + wTot ζ := fun ζ ↦ by
    let Y_ := fedDROY (b_h := b_h) (b_g := b_g) f gH_ gStoch aJ_ η β I x₀ y₀
    rw [fedDROBarY_def, ← clientAverage_sub]
    have hk : ∀ k, Y_ (t + 1) (p.1, (p.2, ζ)) k - g k (XN_ t p k) = (1 - β (t + 1)) •
        (Y_ t p.1 k - g k (X_ t p.1 k)) + β (t + 1) • avg_ (fun j ↦ δCurr k (ζ k j)) := fun k ↦ by
      dsimp only [Y_]; rw [fedDROY_succ, fedDROX_succ_eq_nextPair, localEmbeddingUpdate_sub_eq (β (t
        + 1)) _ (g k (X_ t p.1 k)) (g k (XN_ t p k))]
      have hzero : (g k (X_ t p.1 k) - g k (XN_ t p k)) - (avg_ (fun j ↦
          gStoch k (X_ t p.1 k) (ζ k j)) - avg_ (fun j ↦ gStoch k (XN_ t p k) (ζ k j))) = 0 := by
        rw [← clientAverage_sub, show (fun j ↦ gStoch k (X_ t p.1 k) (ζ k j) - gStoch k (XN_ t p k)
          (ζ k j)) = fun _ ↦ g k (X_ t p.1 k) - g k (XN_ t p k) from funext fun j ↦
          sub_eq_sub_iff_sub_eq_sub.mp ((isStateIndepInnerNoise_iff g gStoch).mp hIndep k (X_ t p.1
          k) (XN_ t p k) (ζ k j)), clientAverage_const hb_g, sub_self]
      rw [hzero, smul_zero, zero_add]; dsimp only [δCurr]
      rw [clientAverage_sub, clientAverage_const hb_g]
    rw [show (fun k ↦ Y_ (t + 1) (p.1, (p.2, ζ)) k - g k (XN_ t p k)) = _ from funext hk,
      clientAverage_add, clientAverage_smul, clientAverage_sub, clientAverage_smul]; rfl
  have horth : (∫ ζ : BG_, ‖bY_ (t + 1) (p.1, (p.2, ζ)) - avg_ (fun k ↦ g k (XN_ t p k))‖ ^ 2
      ∂μBG_) = ‖cPrev‖ ^ 2 + ∫ ζ, ‖wTot ζ‖ ^ 2 ∂μBG_ := by
    simp_rw [hpt, norm_add_sq_real]
    have hiCross : Integrable (fun ζ ↦ 2 * inner ℝ cPrev (wTot ζ)) μBG_ := (integrable_inner_of_sq
      (u := fun _ ↦ cPrev) stronglyMeasurable_const hmwTot (integrable_const _) hi2wTot).const_mul 2
    have h1 : Integrable (fun ζ ↦ ‖cPrev‖ ^ 2 + 2 * inner ℝ cPrev (wTot ζ)) μBG_ :=
      (integrable_const _).add hiCross
    rw [integral_add h1 hi2wTot, integral_add (integrable_const _) hiCross, integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_inner (integrable_of_norm_sq hmwTot hi2wTot),
      show (∫ ζ, wTot ζ ∂μBG_) = 0 by dsimp only [wTot]; rw [integral_smul, h0wCurr, smul_zero],
      inner_zero_right, mul_zero, add_zero]
  rw [horth, show ‖cPrev‖ ^ 2 = (cβ_ t) * ‖bY_ t p.1 - avg_ (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 by
      dsimp only [cPrev]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs],
    show (∫ ζ, ‖wTot ζ‖ ^ 2 ∂μBG_) = (β (t + 1)) ^ 2 * ∫ ζ, ‖wCurr ζ‖ ^ 2 ∂μBG_ by
      dsimp only [wTot]; simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]]
  dsimp only [wCurr]; linarith [mul_le_mul_of_nonneg_left hvarCurr (sq_nonneg (β (t + 1))),
    (by positivity : 0 ≤ (β (t + 1)) ^ 2 * (σ_g ^ 2 / Kbg_)),
    show 2 * ((β (t + 1)) ^ 2 * (σ_g ^ 2 / Kbg_)) = 2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / Kbg_ by ring]
/-- One-step inner-embedding tracking recursion under `IsStateIndepInnerNoise`. -/
theorem integral_y_tracking_succ_bound_stateIndep (hK : 0 < K) (hb_g : 0 < b_g) (hIndep :
    IsStateIndepInnerNoise g gStoch) (t : ℕ) : YErr_ (t + 1) ≤ (cβ_ t) * (YErr_ t) + 2 * (β (t + 1))
    ^ 2 * σ_g ^ 2 / Kbg_ := by
  let νB := (fedDROBatchHMeasure b_h μ_h).prod μBG_; let νGrad := (μH_ t).prod νB
  let hmp := measurePreserving_prodAssoc (μH_ t) νB μBG_
  let P_ := H_ t × (FedDROBatchHSpace K b_h Ω_h × BG_)
  let Track : P_ × BG_ → ℝ := fun q ↦ ‖bY_ (t + 1) (q.1.1, (q.1.2, q.2)) - avg_ (fun k ↦ g k (XN_ t
    q.1 k))‖ ^ 2
  have hTrackEq : (fun ω' : H_ (t + 1) ↦ ‖bY_ (t + 1) ω' - avg_ (fun k ↦ g k (X_ (t + 1) ω' k))‖ ^
    2) = fun ω' ↦ Track (MeasurableEquiv.prodAssoc.symm ω') := funext fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ ↦ rfl
  have hiTrack : Integrable Track (νGrad.prod μBG_) := by
    have h0 := integrable_norm_tracking_sq (b_h := b_h) (b_g := b_g) (η := η) (β := β) (I := I) (x₀
      := x₀) (y₀ := y₀) hSLip hVar (t + 1)
    rw [fedDROHistMeasure_succ, fedDROStepMeasure_def, hTrackEq] at h0
    exact (hmp.symm.integrable_comp_emb MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mp h0
  have hiPrev : Integrable (fun p : P_ ↦ ‖bY_ t p.1 - avg_ (fun k ↦ g k (X_ t p.1 k))‖ ^ 2) νGrad :=
    (integrable_norm_tracking_sq hSLip hVar t).comp_fst νB
  rw [show YErr_ (t + 1) = ∫ p : P_, ∫ ζ : BG_, Track (p, ζ) ∂μBG_ ∂νGrad by
    rw [fedDROHistMeasure_succ, fedDROStepMeasure_def, hTrackEq, hmp.symm.integral_comp' (g :=
      Track), integral_prod _ hiTrack]]
  have hmono : (∫ p : P_, ∫ ζ : BG_, Track (p, ζ) ∂μBG_ ∂νGrad) ≤ ∫ p : P_, ((cβ_ t) * ‖bY_ t p.1 -
    avg_ (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 + 2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / Kbg_) ∂νGrad :=
    integral_mono hiTrack.integral_prod_left ((hiPrev.const_mul _).add (integrable_const _))
    (y_tracking_slice_bound_stateIndep hVar hK hb_g hIndep t)
  rw [integral_add (hiPrev.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmono
  simpa only [show (∫ p : P_, ‖bY_ t p.1 - avg_ (fun k ↦ g k (X_ t p.1 k))‖ ^ 2 ∂νGrad) = YErr_ t by
    dsimp only [νGrad]; rw [integral_fun_fst (μ := μH_ t) (ν := νB) (fun ω ↦ ‖bY_ t ω - avg_ (fun k
      ↦ g k (X_ t ω k))‖ ^ 2), probReal_univ, one_smul]] using hmono
private lemma descent_y_stateIndep_aux (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hIndep :
    IsStateIndepInnerNoise g gStoch) {cD : ℝ} (hcD : 0 ≤ cD) (t : ℕ) : YErr_ (t + 1) ≤ yTail_ ((cβ_
    t) * (YErr_ t) + (yCAvg_ t) + (yDr_ t cD)) t := by
  have hbase := integral_y_tracking_succ_bound_stateIndep (b_h := b_h) (η := η) (β := β) (I := I)
    (x₀ := x₀) (y₀ := y₀) hSLip hVar hK hb_g hIndep t
  have hCAvg : 0 ≤ yCAvg_ t := mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hD : 0 ≤ yDr_ t cD := mul_nonneg (by positivity) (dsum_nn t)
  have hextra : 0 ≤ (yTail_ 0 t) - 2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / Kbg_ :=
    (by ring : 4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * σ_h ^ 2 / ((b_h : ℝ) * (K : ℝ)) +
      4 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * B_f ^ 2 * σ_g ^ 2 / Kbg_ +
      48 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * Δ_h ^ 2 / Kbg_ +
      48 * (η t) ^ 2 * (cβ_ t) * B_f ^ 2 * B_g ^ 2 * Δ_g ^ 2 / Kbg_ =
      (yTail_ 0 t) - 2 * (β (t + 1)) ^ 2 * σ_g ^ 2 / Kbg_) ▸ by positivity
  linarith [hbase, hCAvg, hD, hextra,
    show yTail_ ((cβ_ t) * (YErr_ t) + (yCAvg_ t) + (yDr_ t cD)) t =
      (cβ_ t) * (YErr_ t) + (yCAvg_ t) + (yDr_ t cD) + (yTail_ 0 t) by ring]
/-- Tightened inner-embedding tracking bound under `IsStateIndepInnerNoise`, valid for all $t$. -/
theorem descent_y_of_stateIndepNoise_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hIndep :
  IsStateIndepInnerNoise g gStoch) (t : ℕ) : YErr_ (t + 1) ≤ yTail_ ((cβ_ t) * (YErr_ t) + (yCAvg_
  t) + (yDr_ t 16)) t := descent_y_stateIndep_aux hSLip hVar hK hb_h hb_g hIndep (by norm_num) t
/-- One-step inner-embedding tracking bound under `IsStateIndepInnerNoise` with $(96, 96)$ drift. -/
theorem descent_y_of_stateIndepNoise (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hIndep :
  IsStateIndepInnerNoise g gStoch) (t : ℕ) : YErr_ (t + 1) ≤ yTail_ ((cβ_ t) * (YErr_ t) + (yCAvg_
  t) + (yDr_ t 96)) t := descent_y_stateIndep_aux hSLip hVar hK hb_h hb_g hIndep (by norm_num) t
/-! ## Section 3: One-Step Lyapunov Potential Descent -/
omit [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)] hSLip hVar in
private lemma sync_jump_step_le (hK : 0 < K) (hb_g : 0 < b_g) {t : ℕ} (hη0 : 0 ≤ η t) (hβ_eq : β (t
    + 1) = cB_ * η t) (hβ_le : β (t + 1) ≤ 1) : (if (t + 1) % I = 0 then 2 * (cβ_ t) * B_g ^ 2 /
    Kbg2_ * (DSum_ t) else 0) ≤ if (t + 1) % I = 0 then SJc_ * (D_ t) else 0 := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hbg_pos : (0 : ℝ) < b_g := Nat.cast_pos.mpr hb_g
  have hc1 := (one_sub_sq_le_one_and_sub
    (by rw [hβ_eq]; exact mul_nonneg (by rw [repairedCBeta_def]; positivity) hη0) hβ_le).1
  split_ifs
  · exact (mul_le_mul_of_nonneg_right (mul_cβ_div_le hc1 zero_le_two (sq_nonneg B_g)
      (by positivity)) (dsum_nn t)).trans_eq (by field_simp [hKpos.ne', hbg_pos.ne'])
  · exact le_rfl
omit [∀ k, IsProbabilityMeasure (μ_h k)] in
private lemma descent_potential_aux (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) {t : ℕ} (hη0 : 0
    ≤ η t) (hβ_eq : β (t + 1) = cB_ * η t) (hβ_le : β (t + 1) ≤ 1) (hη1 : η t ≤ ηBd1_) (hη2 : η t ≤
    ηBd2_) {a₁ a₂ b₁ b₂ b₃ cD J J' : ℝ} (hcD : 0 ≤ cD) (hb₁ : a₁ + cD / 96 = b₁) (hb₂ : a₂ + 2 * cD
    / 96 = b₂) (hb₃ : 4 + 4 * cD / 96 = b₃) (hPhi : (∫ ω', Φ_ (bX_ (t + 1) ω') ∂(μH_ (t + 1))) - (∫
    ω, Φ_ (bX_ t ω) ∂(μH_ t)) ≤ -(η t / 2) * (GPhi_ t) - (η t / 2 - (η t) ^ 2 * LΦ_) * (CAvg_ t) + η
    t * (a₁ * L_h ^ 2 + a₂ * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (D_ t) + 4 * B_g ^ 2 * L_f
    ^ 2 * η t * (YErr_ t) + vSh1_(η t) + 2 * (η t) ^ 2 * LΦ_ * B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) *
    (b_g : ℝ))) (hY : YErr_(t + 1) ≤ yTail_((cβ_ t) * (YErr_ t) + (yCAvg_ t) + (yDr_ t cD) + J)t)
    (hJ : J ≤ J') : Pot_ (t + 1) - Pot_ t ≤ PotStep_ (-(η t / 2) * (GPhi_ t) + η t * (b₁ * L_h ^ 2 +
    b₂ * B_f ^ 2 * L_g ^ 2 + b₃ * mBg_ * L_f ^ 2) * (D_ t) + J') (η t) := by
  rw [fedDROPotVal_def, fedDROPotVal_def, potentialFn_def, potentialFn_def]
  simp_rw [← fedDROBarX_def]; rw [add_sub_add_comm]
  have hBg : 0 < B_g := (hSLip.msLip_g ⟨0, hK⟩).1; have hLh : 0 < L_h := (hSLip.smooth_h ⟨0,
    hK⟩).2.1
  have hLΦ : 0 < LΦ_ := (isLipschitzSmoothScalar_fedCompositeObj hK (hSLip.toLipAssump hVar)).2.1
  have hy0 : 0 ≤ YErr_ t := integral_nonneg fun _ ↦ sq_nonneg _
  have hcavg : 0 ≤ CAvg_ t := integral_nonneg fun _ ↦ sq_nonneg _
  have hdsum : 0 ≤ DSum_ t := dsum_nn t
  have hK_ : (0 : ℝ) < K := Nat.cast_pos.mpr hK; have hbh : (0 : ℝ) < b_h := Nat.cast_pos.mpr hb_h
  have hbg : (0 : ℝ) < b_g := Nat.cast_pos.mpr hb_g; have hKbg : 0 < Kbg_ := mul_pos hbg hK_
  set y0 := YErr_ t; set y1 := YErr_ (t + 1); set gphi := GPhi_ t
  set cavg := CAvg_ t; set dsum := DSum_ t
  set phiDiff := (∫ ω', Φ_ (bX_ (t + 1) ω') ∂(μH_ (t + 1))) - ∫ ω, Φ_ (bX_ t ω) ∂(μH_ t)
  have hdt : 0 ≤ (K : ℝ)⁻¹ * dsum := mul_nonneg (inv_nonneg.mpr hK_.le) hdsum
  obtain ⟨hc1, hcsub⟩ := one_sub_sq_le_one_and_sub
    (by rw [hβ_eq]; exact mul_nonneg (by rw [repairedCBeta_def]; positivity) hη0) hβ_le
  have hY_term : 4 * B_g ^ 2 * L_f ^ 2 * η t * y0 + ((cβ_ t) * y0 - y0) ≤ 0 := by
    have hcb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (four_mul_bg_sq_le_repairedCBeta B_g L_f) hη0) hy0
    rw [← hβ_eq] at hcb; linarith [mul_le_mul_of_nonneg_right hcsub hy0,
      show β (t + 1) * y0 + ((1 - β (t + 1)) * y0 - y0) = 0 by ring]
  have hCAvg_term : -(η t / 2 - (η t) ^ 2 * LΦ_) * cavg +
      8 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 / Kbg_ * cavg ≤ 0 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (LΦ_ * Kbg_ + 8 * B_g ^ 2))).mp hη1
    have h2 : (η t) ^ 2 * LΦ_ + 8 * (η t) ^ 2 * B_g ^ 2 / Kbg_ ≤ η t / 2 :=
      (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((by field_simp [hKbg.ne'] :
          ((η t) ^ 2 * LΦ_ + 8 * (η t) ^ 2 * B_g ^ 2 / Kbg_) * 2 = η t * (η t * (2 * (LΦ_ * Kbg_ + 8
            * B_g ^ 2))) / Kbg_).trans_le
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hη0) hKbg.le).trans_eq
          (mul_div_cancel_right₀ (η t) hKbg.ne')))
    have hyc := mul_le_mul_of_nonneg_right (mul_cβ_div_le hc1 (a := 8 * (η t) ^ 2) (by positivity)
      (sq_nonneg B_g) hKbg.le) hcavg
    linarith [mul_le_mul_of_nonneg_right h2 hcavg, show -(η t / 2 - (η t) ^ 2 * LΦ_) * cavg +
      8 * (η t) ^ 2 * B_g ^ 2 / Kbg_ * cavg =
      ((η t) ^ 2 * LΦ_ + 8 * (η t) ^ 2 * B_g ^ 2 / Kbg_) * cavg - (η t / 2) * cavg by ring]
  have hDrift : η t * (a₁ * L_h ^ 2 + a₂ * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) *
      ((K : ℝ)⁻¹ * dsum) + (η t) ^ 2 * (cβ_ t) * B_g ^ 2 *
      (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg2_ * dsum ≤ η t * (b₁ * L_h ^ 2 +
      b₂ * B_f ^ 2 * L_g ^ 2 + b₃ * mBg_ * L_f ^ 2) * ((K : ℝ)⁻¹ * dsum) := by
    have h1 := (le_div_iff₀
      (by positivity : 0 < B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2))).mp hη2
    have h2 : (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg2_ * dsum
      ≤ (η t) ^ 2 * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg_ * ((K : ℝ)⁻¹ * dsum) :=
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_of_cβ_le_one ((η t) ^ 2) hc1 (sq_nonneg (η t))) (sq_nonneg
      B_g)) (by positivity : 0 ≤ cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2)) (by positivity))
      hdsum).trans_eq (by field_simp [hK_.ne', hbg.ne'])
    have h3 : (η t) ^ 2 * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg_ *
        ((K : ℝ)⁻¹ * dsum) ≤ η t * (cD / 96) * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 +
        4 * mBg_ * L_f ^ 2) * ((K : ℝ)⁻¹ * dsum) :=
      mul_le_mul_of_nonneg_right ((by ring : (η t) ^ 2 * B_g ^ 2 *
        (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg_ = η t * (cD / 96) *
        (η t * (B_g ^ 2 * (96 * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2))) / Kbg_).trans_le
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (a := η t * (cD / 96))
          (by positivity)) hKbg.le).trans_eq (by field_simp [hKbg.ne']))) hdt
    have h6 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (le_refl (a₁ * L_h
      ^ 2 + a₂ * B_f ^ 2 * L_g ^ 2)) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_max_right (B_g ^ 2) (B_g ^ 4)) (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg L_f))) hη0) hdt
    subst hb₁ hb₂ hb₃; linarith [show η t * (a₁ * L_h ^ 2 + a₂ * B_f ^ 2 * L_g ^ 2 +
      4 * mBg_ * L_f ^ 2) * ((K : ℝ)⁻¹ * dsum) + η t * (cD / 96) * (L_h ^ 2 + 2 * B_f ^ 2 *
      L_g ^ 2 + 4 * mBg_ * L_f ^ 2) * ((K : ℝ)⁻¹ * dsum) = η t * ((a₁ + cD / 96) * L_h ^ 2 +
      (a₂ + 2 * cD / 96) * B_f ^ 2 * L_g ^ 2 + (4 + 4 * cD / 96) * mBg_ * L_f ^ 2) *
      ((K : ℝ)⁻¹ * dsum) by ring]
  have hu : 0 ≤ 1 - cβ_ t := sub_nonneg.mpr hc1
  have hTail : (yTail_ 0 t) ≤ (vSh2_ (η t)) + (vSg2_ (η t)) + (vDh_ (η t)) + (vDg_ (η t)) := by
    have hdiff : ((vSh2_ (η t)) + (vSg2_ (η t)) + (vDh_ (η t)) + (vDg_ (η t))) - (yTail_ 0 t) = (1 -
      cβ_ t) * ((vSh2_ (η t)) + 4 * (η t) ^ 2 * B_f ^ 2 * B_g ^ 2 * σ_g ^ 2 / Kbg_ + (vDh_ (η t)) +
      (vDg_ (η t))) := by rw [hβ_eq]; ring
    linarith [hdiff, (by positivity : 0 ≤ (1 - cβ_ t) * ((vSh2_ (η t)) +
      4 * (η t) ^ 2 * B_f ^ 2 * B_g ^ 2 * σ_g ^ 2 / Kbg_ + (vDh_ (η t)) + (vDg_ (η t))))]
  linarith [hPhi, hY, hJ, hY_term, hCAvg_term, hDrift, hTail,
    show 2 * (η t) ^ 2 * LΦ_ * B_f ^ 2 * σ_g ^ 2 / ((K : ℝ) * (b_g : ℝ)) = vSg1_ (η t) by ring,
    show yTail_ ((cβ_ t) * y0 + (8 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 / Kbg_ * cavg) +
      ((η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg2_ * dsum) + J)
      t = (cβ_ t) * y0 + 8 * (η t) ^ 2 * (cβ_ t) * B_g ^ 2 / Kbg_ * cavg +
      (η t) ^ 2 * (cβ_ t) * B_g ^ 2 * (cD * L_h ^ 2 + cD * B_f ^ 2 * L_g ^ 2) / Kbg2_ * dsum +
      J + (yTail_ 0 t) by ring]
/-- One-step Lyapunov potential descent bound valid for all $B_g > 0$ and all $t \in \mathbb{N}$. -/
theorem descent_potential_repaired (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (hK : 0 < K) (hb_h : 0 <
  b_h) (hb_g : 0 < b_g) {t : ℕ} (hη0 : 0 ≤ η t) (hβ_eq : β (t + 1) = cB_ * η t) (hβ_le : β (t + 1) ≤
  1) (hη1 : η t ≤ ηBd1_) (hη2 : η t ≤ ηBd2_) : Pot_ (t + 1) - Pot_ t ≤ PotStep_ (-(η t / 2) * (GPhi_
  t) + η t * A2_ * (D_ t) + (if (t + 1) % I = 0 then SJc_ * (D_ t) else 0)) (η t) :=
  descent_potential_aux hSLip hVar hK hb_h hb_g hη0 hβ_eq hβ_le hη1 hη2 (by norm_num) (a₁ := 1) (a₂
  := 2) (by norm_num) (by norm_num) (by norm_num)
  (by simpa only [one_mul] using descent_phi_repaired hSLip hVar hK hb_h hb_g t hη0)
  (descent_y_repaired hSLip hVar hHet hK hb_h hb_g t) (sync_jump_step_le hK hb_g hη0 hβ_eq hβ_le)
/-- Tightened one-step Lyapunov potential descent bound with $(\frac{37}{6}, \frac{13}{12},
\frac{14}{3})$ client-drift weights. -/
theorem descent_potential_repaired_tight (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (hK : 0 < K) (hb_h
  : 0 < b_h) (hb_g : 0 < b_g) {t : ℕ} (hη0 : 0 ≤ η t) (hβ_eq : β (t + 1) = cB_ * η t) (hβ_le : β (t
  + 1) ≤ 1) (hη1 : η t ≤ ηBd1_) (hη2 : η t ≤ ηBd2_) : Pot_ (t + 1) - Pot_ t ≤ PotStep_ (-(η t / 2) *
  (GPhi_ t) + η t * At_ * (D_ t) + (if (t + 1) % I = 0 then SJc_ * (D_ t) else 0)) (η t) :=
  descent_potential_aux hSLip hVar hK hb_h hb_g hη0 hβ_eq hβ_le hη1 hη2 (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (descent_phi_repaired_tight hSLip hVar hK hb_h hb_g t hη0)
  (descent_y_repaired_tight hSLip hVar hHet hK hb_h hb_g t) (sync_jump_step_le hK hb_g hη0 hβ_eq
  hβ_le)
/-- One-step Lyapunov potential descent bound on non-synchronization steps when $1 \le B_g$. -/
theorem descent_potential_of_not_sync (hHet : BoundedHeteroAssump h g Δ_h Δ_g) (hK : 0 < K) (hb_h :
    0 < b_h) (hb_g : 0 < b_g) (hBg1 : 1 ≤ B_g) {t : ℕ} (hns : (t + 1) % I ≠ 0) (hη0 : 0 ≤ η t)
    (hβ_eq : β (t + 1) = 4 * B_g ^ 4 * L_f ^ 2 * η t) (hβ_le : β (t + 1) ≤ 1) (hη1 : η t ≤ ηBd1_)
    (hη2 : η t ≤ (Kbg_ * (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2)) / (B_g ^ 2 * (96
    * L_h ^ 2 + 96 * B_f ^ 2 * L_g ^ 2))) : Pot_ (t + 1) - Pot_ t ≤ -(η t / 2) * (GPhi_ t) + η t *
    (2 * L_h ^ 2 + 4 * B_f ^ 2 * L_g ^ 2 + 8 * B_g ^ 4 * L_f ^ 2) * (D_ t) + (vSh1_ (η t)) + (vSh2_
    (η t)) + (vSg1_ (η t)) + (η t) ^ 2 * (2 * (4 * B_g ^ 4 * L_f ^ 2) ^ 2 + 4 * B_f ^ 2 * B_g ^ 2) *
    σ_g ^ 2 / Kbg_ + (vDh_ (η t)) + (vDg_ (η t)) := by
  have hmax : mBg_ = B_g ^ 4 := max_eq_right (pow_le_pow_right₀ hBg1 (by decide))
  have hcb : cB_ = 4 * B_g ^ 4 * L_f ^ 2 := repairedCBeta_of_one_le_bg hBg1 L_f
  have hr := descent_potential_repaired (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) hSLip hVar
    hHet hK hb_h hb_g hη0 (by rwa [hcb]) hβ_le hη1 (by rwa [hmax])
  rwa [hmax, hcb, ite_eq_right_iff.mpr fun h ↦ absurd h hns, add_zero] at hr
/-- One-step Lyapunov potential descent bound under `IsStateIndepInnerNoise` for all $t$. -/
theorem descent_potential_stateIndep (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hIndep :
    IsStateIndepInnerNoise g gStoch) {t : ℕ} (hη0 : 0 ≤ η t) (hβ_eq : β (t + 1) = cB_ * η t) (hβ_le
    : β (t + 1) ≤ 1) (hη1 : η t ≤ ηBd1_) (hη2 : η t ≤ ηBd2_) : Pot_ (t + 1) - Pot_ t ≤ PotStep_ (-(η
    t / 2) * (GPhi_ t) + η t * A2_ * (D_ t)) (η t) := by
  simpa only [add_zero] using descent_potential_aux hSLip hVar hK hb_h hb_g hη0 hβ_eq hβ_le hη1 hη2
    (cD := 96) (J := 0) (J' := 0) (by norm_num) (a₁ := 1) (a₂ := 2) (by norm_num) (by norm_num)
    (by norm_num) (by simpa only [one_mul] using descent_phi_repaired hSLip hVar hK hb_h hb_g t hη0)
    ((descent_y_of_stateIndepNoise (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) (Δ_h := Δ_h)
    (Δ_g := Δ_g) hSLip hVar hK hb_h hb_g hIndep t).trans_eq (by abel)) le_rfl
/-- Tightened one-step Lyapunov potential descent bound under `IsStateIndepInnerNoise`. -/
theorem descent_potential_stateIndep_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hIndep :
    IsStateIndepInnerNoise g gStoch) {t : ℕ} (hη0 : 0 ≤ η t) (hβ_eq : β (t + 1) = cB_ * η t) (hβ_le
    : β (t + 1) ≤ 1) (hη1 : η t ≤ ηBd1_) (hη2 : η t ≤ ηBd2_) : Pot_ (t + 1) - Pot_ t ≤ PotStep_ (-(η
    t / 2) * (GPhi_ t) + η t * At_ * (D_ t)) (η t) := by
  simpa only [add_zero] using descent_potential_aux hSLip hVar hK hb_h hb_g hη0 hβ_eq hβ_le hη1 hη2
    (cD := 16) (J := 0) (J' := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (descent_phi_repaired_tight hSLip hVar hK hb_h hb_g t hη0) ((descent_y_of_stateIndepNoise_tight
    (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀) (Δ_h := Δ_h) (Δ_g := Δ_g) hSLip hVar hK hb_h
    hb_g hIndep t).trans_eq (by abel)) le_rfl
end StateIndepTracking
/-! ## Section 4: Communication-Block, Horizon-Summed, and Synchronization Drift Bounds -/
section DriftBounds
variable (hSLip : StochLipAssump μ_g h f g gStoch L_f L_h L_g B_f B_g) (hVar : BoundedVarAssump μ_h
  μ_g h g gradHStoch gStoch adjJacGStoch σ_h σ_g) (hHet : BoundedHeteroAssump h g Δ_h Δ_g)
include hSLip hVar hHet
omit hVar hHet [MeasurableSpace Ω_h] [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure
  (μ_g k)] in
private lemma eta_sq_mul_18_le_ninth (hK : 0 < K) (hI : 0 < I) {η₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη_drift :
    η₀ ≤ ηBdD_) : η₀ ^ 2 * (I : ℝ) ^ 2 * M18_ ≤ 1 / 9 := by
  let M := 24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2
  have hLh : 0 < L_h := (hSLip.smooth_h ⟨0, hK⟩).2.1; have hM : 0 < M := by positivity
  have hden : 0 < 3 * (I : ℝ) * Real.sqrt M := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr hI))
    (Real.sqrt_pos.mpr hM)
  have hsq := pow_le_pow_left₀ (mul_nonneg hη₀ hden.le) ((le_div_iff₀ hden).mp hη_drift) 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hM.le] at hsq
  have hM18 : M18_ ≤ M := by
    dsimp only [M]; linarith [sq_nonneg L_h, mul_nonneg (sq_nonneg B_f) (sq_nonneg L_g)]
  linarith [mul_le_mul_of_nonneg_left hM18 (by positivity : 0 ≤ η₀ ^ 2 * (I : ℝ) ^ 2)]
private lemma drift_step_const_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀
    : ℝ} (hη_const : ∀ r, η r = η₀) (t : ℕ) : D_ t ≤ (I : ℝ) * M18_ * η₀ ^ 2 * (∑ ℓ ∈ Ico_ t, D_ ℓ)
    + ((t % I : ℕ) : ℝ) ^ 2 * η₀ ^ 2 * VH3_ := by
  have hc := client_drift_bound_tight (η := η) (β := β) (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK
    hb_h hb_g hI t
  rw [show ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 * (D_ ℓ) = η₀ ^ 2 * ∑ ℓ ∈ Ico_ t, D_ ℓ by
        rw [Finset.sum_congr rfl fun ℓ _ ↦ by rw [hη_const], ← Finset.mul_sum],
      show ∑ ℓ ∈ Ico_ t, (η ℓ) ^ 2 = (rem_ t) * η₀ ^ 2 by simp_rw [hη_const, Finset.sum_const,
        nsmul_eq_mul, Nat.card_Ico]] at hc
  have hrI : rem_ t ≤ (I : ℝ) := (sub_div_mul_le_pred hI t).trans (by linarith)
  have hD_ico : 0 ≤ ∑ ℓ ∈ Ico_ t, D_ ℓ := Finset.sum_nonneg fun ℓ _ ↦ d_nn ℓ
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrI (by positivity : 0 ≤ M18_))
    (mul_nonneg (sq_nonneg η₀) hD_ico)
  rw [show rem_ t = ((t % I : ℕ) : ℝ) from congrArg Nat.cast (div_mul_bounds hI t).2.2] at hc h1
  have hr : ((t % I : ℕ) : ℝ) * ((3 / 2) * Var1_) * (((t % I : ℕ) : ℝ) * η₀ ^ 2) + ((t % I : ℕ) : ℝ)
    * ((9 / 2) * Het1_) * (((t % I : ℕ) : ℝ) * η₀ ^ 2) = ((t % I : ℕ) : ℝ) ^ 2 * η₀ ^ 2 * VH3_
    := by ring
  linarith [hc, h1, hr, show (I : ℝ) * M18_ * (η₀ ^ 2 * ∑ ℓ ∈ Ico_ t, D_ ℓ) =
    (I : ℝ) * M18_ * η₀ ^ 2 * ∑ ℓ ∈ Ico_ t, D_ ℓ by ring]
/-- Uniform per-iteration client-drift bound valid for every $t \in \mathbb{N}$. -/
theorem drift_step_uniform_bound (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀ :
    ℝ} (hη_const : ∀ r, η r = η₀) (hη₀ : 0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (t : ℕ) : D_ t ≤ η₀ ^ 2 *
    I1_ * Drift5_ := by
  let S := Finset.Icc ((t / I) * I) t
  have htS : t ∈ S := Finset.mem_Icc.mpr ⟨Nat.div_mul_le_self t I, le_rfl⟩
  let M : ℝ := S.sup' ⟨t, htS⟩ (fun m ↦ D_ m)
  have hM_nn : 0 ≤ M := (d_nn t).trans (Finset.le_sup' (f := fun m ↦ D_ m) htS)
  have hninth := eta_sq_mul_18_le_ninth hSLip hK hI hη₀ hη_drift
  have hm_bd : ∀ m ∈ S, D_ m ≤ (1 / 9) * M + η₀ ^ 2 * I1_ * VH3_ := fun m hm ↦ by
    have hmI := Finset.mem_Icc.mp hm
    have hsub : Ico_ m ⊆ S := fun ℓ hℓ ↦ by
      have hℓ' := Finset.mem_Ico.mp hℓ
      have hdiv : t / I ≤ m / I := by
        simpa only [Nat.mul_div_cancel _ hI] using Nat.div_le_div_right (c := I) hmI.1
      exact Finset.mem_Icc.mpr ⟨(Nat.mul_le_mul_right I hdiv).trans hℓ'.1, hℓ'.2.le.trans hmI.2⟩
    have hrem : ((m % I : ℕ) : ℝ) ≤ (I : ℝ) - 1 := (div_mul_bounds hI m).2.2 ▸ sub_div_mul_le_pred
      hI m
    have hcard : ((Ico_ m).card : ℝ) ≤ (I : ℝ) := Nat.card_Ico _ _ ▸ (sub_div_mul_le_pred hI
      m).trans (by linarith)
    have hsumD : ∑ ℓ ∈ Ico_ m, D_ ℓ ≤ (I : ℝ) * M := ((Finset.sum_le_sum fun ℓ hℓ ↦ Finset.le_sup'
      (f := fun r ↦ D_ r) (hsub hℓ)).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])).trans
      (mul_le_mul_of_nonneg_right hcard hM_nn)
    have hq : (I : ℝ) * M18_ * η₀ ^ 2 * (∑ ℓ ∈ Ico_ m, D_ ℓ) ≤ (1 / 9) * M :=
      (mul_le_mul_of_nonneg_left hsumD (by positivity : 0 ≤ (I : ℝ) * M18_ * η₀ ^ 2)).trans
        ((by ring : (I : ℝ) * M18_ * η₀ ^ 2 * ((I : ℝ) * M) =
          η₀ ^ 2 * (I : ℝ) ^ 2 * M18_ * M).trans_le (mul_le_mul_of_nonneg_right hninth hM_nn))
    have hr : ((m % I : ℕ) : ℝ) ^ 2 * η₀ ^ 2 * VH3_ ≤ η₀ ^ 2 * I1_ * VH3_ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
      hrem 2) (sq_nonneg η₀)) (by positivity)).trans_eq (by ring)
    linarith [drift_step_const_tight (η := η) (β := β) (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK hb_h
      hb_g hI hη_const m, hq, hr]
  have hDt : D_ t ≤ η₀ ^ 2 * I1_ * ((27 / 16) * Var1_ + (81 / 16) * Het1_) := by
    linarith [Finset.le_sup' (f := fun m ↦ D_ m) htS, Finset.sup'_le ⟨t, htS⟩ _ hm_bd]
  have h5 : (27 / 16) * Var1_ + (81 / 16) * Het1_ ≤ Drift5_ := by
    simp only [mul_div_assoc]; linarith [show 0 ≤ σ_h ^ 2 / (b_h : ℝ) by positivity,
      show 0 ≤ B_f ^ 2 * (σ_g ^ 2 / (b_g : ℝ)) by positivity, sq_nonneg Δ_h,
      show 0 ≤ B_f ^ 2 * Δ_g ^ 2 by positivity]
  exact hDt.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
/-- Horizon-$T$ client-drift sum bound (Term XIII) under constant step size $\eta^r = \eta_0$. -/
theorem sum_drift_bound (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀ : ℝ}
    (hη_const : ∀ r, η r = η₀) (hη₀ : 0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : ∑ t ∈ Finset.range
    T, D_ t ≤ η₀ ^ 2 * I1_ * Drift5_ * (T : ℝ) := by
  refine (Finset.sum_le_sum fun t _ ↦ drift_step_uniform_bound (η := η) (β := β) (x₀ := x₀) (y₀ :=
    y₀) hSLip hVar hHet hK hb_h hb_g hI hη_const hη₀ hη_drift t).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
/-- Synchronization-step drift sum bound over $T$ rounds gaining factor $1 / I$. -/
theorem sum_sync_drift_bound (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀ : ℝ}
    (hη_const : ∀ r, η r = η₀) (hη₀ : 0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : ∑ t ∈ Finset.range
    T, (if (t + 1) % I = 0 then D_ t else 0) ≤ η₀ ^ 2 * I1_ / (I : ℝ) * Drift5_ * (T : ℝ) := by
  rw [← Finset.sum_filter]; refine (Finset.sum_le_sum fun t _ ↦ drift_step_uniform_bound (η := η) (β
    := β) (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK hb_h hb_g hI hη_const hη₀ hη_drift t).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_sync_steps_le T) (by positivity)).trans_eq (by ring)
/-- Tightened horizon-$T$ client-drift sum bound retaining within-block quadratic remainder sums. -/
theorem sum_drift_bound_tight (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀ : ℝ}
    (hη_const : ∀ r, η r = η₀) (hη₀ : 0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : ∑ t ∈ Finset.range
    T, D_ t ≤ η₀ ^ 2 * I1_ * ((27 / 32) * Var1_ + (81 / 32) * Het1_) * (T : ℝ) := by
  let ST : ℝ := ∑ t ∈ Finset.range T, D_ t
  have hST_nn : 0 ≤ ST := Finset.sum_nonneg fun r _ ↦ d_nn r
  have hfubini : (∑ t ∈ Finset.range T, ∑ ℓ ∈ Ico_ t, D_ ℓ) ≤ (I : ℝ) * ST := by
    rw [Finset.sum_congr rfl fun t ht ↦ show ∑ ℓ ∈ Ico_ t, D_ ℓ = ∑ ℓ ∈ Finset.range T,
      if ℓ ∈ Ico_ t then D_ ℓ else 0 by
        rw [← Finset.sum_filter]; congr 1; ext ℓ
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
        have := Finset.mem_range.mp ht; omega, Finset.sum_comm]
    dsimp only [ST]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (d_nn ℓ)
    have hsub : (Finset.range T).filter (fun t ↦ ℓ ∈ Ico_ t) ⊆ Finset.Ico ℓ (ℓ + I) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at ht ⊢
      have := (div_mul_bounds hI t).2.1; omega
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans_eq (by simp)
  have hsum_step : ST ≤ (I : ℝ) * M18_ * η₀ ^ 2 * (∑ t ∈ Finset.range T, ∑ ℓ ∈ Ico_ t, D_ ℓ) + (∑ t
    ∈ Finset.range T, ((t % I : ℕ) : ℝ) ^ 2) * η₀ ^ 2 * VH3_ := (Finset.sum_le_sum fun t _ ↦
    drift_step_const_tight (η := η) (β := β) (x₀ := x₀) (y₀ := y₀) hSLip hVar hHet hK hb_h hb_g hI
    hη_const t).trans_eq
    (by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul])
  have hquad :
      (I : ℝ) * M18_ * η₀ ^ 2 * (∑ t ∈ Finset.range T, ∑ ℓ ∈ Ico_ t, D_ ℓ) ≤ (1 / 9) * ST :=
    (mul_le_mul_of_nonneg_left hfubini (by positivity : 0 ≤ (I : ℝ) * M18_ * η₀ ^ 2)).trans
      ((by ring : (I : ℝ) * M18_ * η₀ ^ 2 * ((I : ℝ) * ST) =
        η₀ ^ 2 * (I : ℝ) ^ 2 * M18_ * ST).trans_le
        (mul_le_mul_of_nonneg_right (eta_sq_mul_18_le_ninth hSLip hK hI hη₀ hη_drift) hST_nn))
  have hmod_le := mul_le_mul_of_nonneg_right (two_mul_sum_mod_sq_le hI T)
    (by positivity : 0 ≤ (1 / 2) * η₀ ^ 2 * VH3_)
  change ST ≤ _; linarith [show (2 * ∑ t ∈ Finset.range T, ((t % I : ℕ) : ℝ) ^ 2) *
      ((1 / 2) * η₀ ^ 2 * VH3_) = (∑ t ∈ Finset.range T, ((t % I : ℕ) : ℝ) ^ 2) * η₀ ^ 2 * VH3_ by
        ring, show (I1_ * (T : ℝ)) * ((1 / 2) * η₀ ^ 2 * VH3_) =
      (8 / 9) * (η₀ ^ 2 * I1_ * ((27 / 32) * Var1_ + (81 / 32) * Het1_) * (T : ℝ)) by ring]
/-! ## Section 5: Horizon-$T$ Potential Function Telescoping -/
private lemma sum_sync_jump_le (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀ : ℝ}
    (hη_const : ∀ r, η r = η₀) (hη₀ : 0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : (∑ t ∈ Finset.range
    T, if (t + 1) % I = 0 then SJc_ * (D_ t) else 0) ≤ SyncTel_ η₀ T := by
  rw [show (∑ t ∈ Finset.range T, if (t + 1) % I = 0 then SJc_ * (D_ t) else 0) =
      SJc_ * ∑ t ∈ Finset.range T, (if (t + 1) % I = 0 then D_ t else 0) by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring]
  refine (mul_le_mul_of_nonneg_left (sum_sync_drift_bound (η := η) (β := β) (x₀ := x₀) (y₀ := y₀)
    hSLip hVar hHet hK hb_h hb_g hI hη_const hη₀ hη_drift T) (by positivity)).trans_eq ?_
  field_simp [Nat.cast_ne_zero.mpr hK.ne', Nat.cast_ne_zero.mpr hb_g.ne', Nat.cast_ne_zero.mpr
    hI.ne']; ring
private lemma potential_telescope_aux (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I)
    {η₀ Lbar Jtot : ℝ} (hLbar : barLfg L_h B_f L_g B_g L_f ≤ Lbar) (hη_const : ∀ r, η r = η₀) (hη₀ :
    0 ≤ η₀) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) {J : ℕ → ℝ} (hstep : ∀ t ∈ Finset.range T, Pot_ (t + 1)
    - Pot_ t ≤ PotStep_(-(η₀ / 2) * (GPhi_ t) + η₀ * At_ * (D_ t) + J t)η₀) (hJsum : ∑ t ∈
    Finset.range T, J t ≤ Jtot) : Pot_ T - Pot_ 0 ≤ (PotTel_ (TelPhi_ η₀ T) η₀ Lbar T) + Jtot := by
  let Cstep := (vSh1_ η₀) + (vSh2_ η₀) + (vSg1_ η₀) + (vSg2_ η₀) + (vDh_ η₀) + (vDg_ η₀)
  have htel : Pot_ T - Pot_ 0 ≤ (TelPhi_ η₀ T) + (η₀ * At_) * (∑ t ∈ Finset.range T, D_ t) +
      (∑ t ∈ Finset.range T, J t) + (T : ℝ) * Cstep := by
    rw [← sum_range_sub_eq Pot_ T]; refine (Finset.sum_le_sum fun t ht ↦ (hstep t ht).trans_eq
      (by dsimp only [Cstep]; abel)).trans_eq (sum_linear_step (fun t ↦ GPhi_ t) (fun t ↦ D_ t) J
      (-(η₀ / 2)) (η₀ * At_) Cstep T)
  have hAt_Lbar : (27 / 32) * At_ ≤ Lbar :=
    le_trans (by rw [barLfg_def]; linarith [sq_nonneg L_h, (by positivity : 0 ≤ B_f ^ 2 * L_g ^ 2),
      (by positivity : 0 ≤ mBg_ * L_f ^ 2)]) hLbar
  have hd := mul_le_mul_of_nonneg_left (sum_drift_bound_tight (η := η) (β := β) (x₀ := x₀) (y₀ :=
    y₀) hSLip hVar hHet hK hb_h hb_g hI hη_const hη₀ hη_drift T) (mul_nonneg hη₀
    (by positivity : 0 ≤ At_))
  have hVH : (27 / 32) * At_ * Var1_ + (81 / 32) * At_ * Het1_ ≤
      Lbar * Var1_ + 3 * Lbar * Het1_ := by
    linarith [mul_le_mul_of_nonneg_right hAt_Lbar (by positivity : 0 ≤ Var1_),
      mul_le_mul_of_nonneg_right hAt_Lbar (by positivity : 0 ≤ Het1_)]
  have htot := hd.trans ((by ring : (η₀ * At_) * (η₀ ^ 2 * I1_ *
      ((27 / 32) * Var1_ + (81 / 32) * Het1_) * (T : ℝ)) = η₀ ^ 3 * I1_ *
      ((27 / 32) * At_ * Var1_ + (81 / 32) * At_ * Het1_) * (T : ℝ)).trans_le
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVH (by positivity)) (Nat.cast_nonneg
      T)))
  have hId : η₀ ^ 3 * I1_ * (Lbar * Var1_ + 3 * Lbar * Het1_) * (T : ℝ) + (T : ℝ) * Cstep = PotTel_
    0 η₀ Lbar T := by dsimp only [Cstep]; ring
  linarith only [htel, htot, hJsum, hId,
    show (TelPhi_ η₀ T) + PotTel_ 0 η₀ Lbar T = PotTel_ (TelPhi_ η₀ T) η₀ Lbar T by abel]
omit hSLip hVar hHet [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [∀ k, IsProbabilityMeasure (μ_h k)]
  [∀ k, IsProbabilityMeasure (μ_g k)] in
private lemma potTel_mono {hd e L₁ L₂ : ℝ} (he : 0 ≤ e) (hL : L₁ ≤ L₂) (T : ℕ) : PotTel_ hd e L₁ T ≤
    PotTel_ hd e L₂ T := by
  have hd1 : 0 ≤ L₂ - L₁ := sub_nonneg.mpr hL
  linarith [(by ring : (PotTel_ hd e L₂ T) - (PotTel_ hd e L₁ T) =
    e ^ 3 * I1_ * (L₂ - L₁) * (Var1_ + 3 * Het1_) * (T : ℝ)),
    (by positivity : 0 ≤ e ^ 3 * I1_ * (L₂ - L₁) * (Var1_ + 3 * Het1_) * (T : ℝ))]
/-- Horizon-$T$ telescoped Lyapunov potential bound using `barLfg` for all $B_g > 0$. -/
theorem potential_telescope_repaired (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I) {η₀
    : ℝ} (hη_const : ∀ r, η r = η₀) (hβ_const : ∀ r, β (r + 1) = cB_ * η₀) (hη₀ : 0 ≤ η₀) (hβ_le :
    cB_ * η₀ ≤ 1) (hη1 : η₀ ≤ ηBd1_) (hη2 : η₀ ≤ ηBd2_) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : Pot_ T -
    Pot_ 0 ≤ (PotTel_ (TelPhi_ η₀ T) η₀ (barLfg L_h B_f L_g B_g L_f) T) + (SyncTel_ η₀ T) :=
  potential_telescope_aux hSLip hVar hHet hK hb_h hb_g hI le_rfl hη_const hη₀ hη_drift T
    (fun t _ ↦ by
      have hr := descent_potential_repaired_tight (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
        hSLip hVar hHet hK hb_h hb_g (t := t) (by rwa [hη_const]) (by rw [hβ_const, hη_const])
        (by rwa [hβ_const]) (by rwa [hη_const]) (by rwa [hη_const])
      rwa [hη_const t] at hr)
    (sum_sync_jump_le hSLip hVar hHet hK hb_h hb_g hI hη_const hη₀ hη_drift T)
/-- Horizon-$T$ telescoped Lyapunov potential bound using `barLfgThm7` ($20 B_f^2 L_g^2$). -/
theorem potential_telescope_repaired_thm7 (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 <
  I) {η₀ : ℝ} (hη_const : ∀ r, η r = η₀) (hβ_const : ∀ r, β (r + 1) = cB_ * η₀) (hη₀ : 0 ≤ η₀)
  (hβ_le : cB_ * η₀ ≤ 1) (hη1 : η₀ ≤ ηBd1_) (hη2 : η₀ ≤ ηBd2_) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) :
  Pot_ T - Pot_ 0 ≤ (PotTel_ (TelPhi_ η₀ T) η₀ (barLfgThm7 L_h B_f L_g B_g L_f) T) + (SyncTel_ η₀ T)
  := (potential_telescope_repaired hSLip hVar hHet hK hb_h hb_g hI hη_const hβ_const hη₀ hβ_le hη1
  hη2 hη_drift T).trans (add_le_add (potTel_mono hη₀ (barLfg_le_barLfgThm7 _ _ _ _ _) T) le_rfl)
/-- Horizon-$T$ telescoped potential bound under `IsStateIndepInnerNoise` using `barLfg`. -/
theorem potential_telescope_stateIndep (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 < I)
    (hIndep : IsStateIndepInnerNoise g gStoch) {η₀ : ℝ} (hη_const : ∀ r, η r = η₀) (hβ_const : ∀ r,
    β (r + 1) = cB_ * η₀) (hη₀ : 0 ≤ η₀) (hβ_le : cB_ * η₀ ≤ 1) (hη1 : η₀ ≤ ηBd1_) (hη2 : η₀ ≤
    ηBd2_) (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : Pot_ T - Pot_ 0 ≤ PotTel_ (TelPhi_ η₀ T) η₀ (barLfg L_h
    B_f L_g B_g L_f) T := by
  simpa only [add_zero] using potential_telescope_aux hSLip hVar hHet hK hb_h hb_g hI le_rfl
    hη_const hη₀ hη_drift T (J := fun _ ↦ 0) (Jtot := 0) (fun t _ ↦ by
      have hs := descent_potential_stateIndep_tight (η := η) (β := β) (I := I) (x₀ := x₀) (y₀ := y₀)
        (Δ_h := Δ_h) (Δ_g := Δ_g) hSLip hVar hK hb_h hb_g hIndep (t := t) (by rwa [hη_const])
        (by rw [hβ_const, hη_const]) (by rwa [hβ_const]) (by rwa [hη_const]) (by rwa [hη_const])
      simpa only [hη_const t, add_zero] using hs) (by simp)
/-- Horizon-$T$ telescoped potential bound under `IsStateIndepInnerNoise` using `barLfgThm7`. -/
theorem potential_telescope_stateIndep_thm7 (hK : 0 < K) (hb_h : 0 < b_h) (hb_g : 0 < b_g) (hI : 0 <
  I) (hIndep : IsStateIndepInnerNoise g gStoch) {η₀ : ℝ} (hη_const : ∀ r, η r = η₀) (hβ_const : ∀ r,
  β (r + 1) = cB_ * η₀) (hη₀ : 0 ≤ η₀) (hβ_le : cB_ * η₀ ≤ 1) (hη1 : η₀ ≤ ηBd1_) (hη2 : η₀ ≤ ηBd2_)
  (hη_drift : η₀ ≤ ηBdD_) (T : ℕ) : Pot_ T - Pot_ 0 ≤ PotTel_ (TelPhi_ η₀ T) η₀ (barLfgThm7 L_h B_f
  L_g B_g L_f) T := (potential_telescope_stateIndep hSLip hVar hHet hK hb_h hb_g hI hIndep hη_const
  hβ_const hη₀ hβ_le hη1 hη2 hη_drift T).trans (potTel_mono hη₀ (barLfg_le_barLfgThm7 _ _ _ _ _) T)
end DriftBounds
end FedDROProcess
end Papers.arxiv_2311_12652
