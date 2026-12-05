module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/


public import Papers.arxiv_2306_12116.ThetaEulerScheme
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Papers.arxiv_2306_12116.MTEMStability
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Integral.Elementary

/-!
# Shared L² Integrability and Exponential Induction for the θ-EM Method (`arXiv:2306.12116v1`)

Develops the shared discrete `L²` integrability, martingale second-moment identity, and
exponential induction engine used in Section 3 (`main.tex:209-424`) of Guangqiang Lan and
Qi Liu, *"Mean square exponential stability of numerical methods for stochastic differential
delay equations"* (`arXiv:2306.12116v1`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116


/-- Shared recovery-constant bounds for `θ`-EM stability proofs
(`Theorem 21` and `Theorem num1`). -/
theorem thetaEuler_recovery_constants {d : ℕ} [NeZero d]
    {a b : Fin d → Fin d → ℝ} {p : Fin d → ℝ}
    (ha_nn : ∀ i j, i ≠ j → 0 ≤ a i j) (hb_nn : ∀ i j, 0 ≤ b i j) (hp_pos : ∀ i, 0 < p i)
    {ε' β : ℝ} (hε'_pos : 0 < ε') (hε'_lt : (d : ℝ) * ε' < 1) (hβ_pos : 0 < β) (τ : ℝ≥0) :
    let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
    let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
    let δ_rec := (1 - (d : ℝ) * ε') / (C_a + Real.exp (β * (τ : ℝ)) * C_b + 1)
    0 ≤ C_a ∧ 0 ≤ C_b ∧ 0 < δ_rec ∧
      ∀ {θ Δ : ℝ}, 0 ≤ θ → θ ≤ 1 → 0 < Δ → Δ ≤ δ_rec →
        (d : ℝ) * ε' + θ * Δ * (C_a + Real.exp (β * (τ : ℝ)) * C_b) ≤ 1 ∧
        0 < 1 - θ * Δ * (C_a + C_b) := by
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  have hCa_nn : 0 ≤ C_a := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r hr ↦
    div_nonneg (mul_nonneg (ha_nn i r (Finset.mem_erase.mp hr).1.symm) (hp_pos r).le) (hp_pos i).le
  have hCb_nn : 0 ≤ C_b := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
    div_nonneg (mul_nonneg (hb_nn i r) (hp_pos r).le) (hp_pos i).le
  let δ_rec : ℝ := (1 - (d : ℝ) * ε') / (C_a + Real.exp (β * (τ : ℝ)) * C_b + 1)
  have hδ_rec_pos : 0 < δ_rec := div_pos (sub_pos.mpr hε'_lt) (by positivity)
  refine ⟨hCa_nn, hCb_nn, hδ_rec_pos, fun {θ Δ} hθ_nn hθ_le1 hΔ_pos hΔ_rec ↦ ?_⟩
  have hden_pos : 0 < C_a + Real.exp (β * (τ : ℝ)) * C_b + 1 := by positivity
  have h1 : Δ * (C_a + Real.exp (β * (τ : ℝ)) * C_b) ≤ 1 - (d : ℝ) * ε' := by
    have h2 := (le_div_iff₀ hden_pos).mp hΔ_rec
    nlinarith
  have hnn : 0 ≤ Δ * (C_a + Real.exp (β * (τ : ℝ)) * C_b) := by positivity
  have hrec : (d : ℝ) * ε' + θ * Δ * (C_a + Real.exp (β * (τ : ℝ)) * C_b) ≤ 1 := by nlinarith
  have hexp1 : 1 ≤ Real.exp (β * (τ : ℝ)) := Real.one_le_exp (mul_nonneg hβ_pos.le τ.coe_nonneg)
  have h1' : θ * Δ * C_b ≤ θ * Δ * Real.exp (β * (τ : ℝ)) * C_b := by
    calc θ * Δ * C_b = θ * Δ * 1 * C_b := by ring
      _ ≤ θ * Δ * Real.exp (β * (τ : ℝ)) * C_b := by gcongr
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
  exact ⟨hrec, by nlinarith [mul_pos hd_pos hε'_pos]⟩


/-! ### 3. Shared L² Integrability, Martingale Identity, and Exponential Induction -/

section SharedThetaStability

theorem coord_memLp_of_memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ_sm : StronglyMeasurable[m'] Z) (hZ_lp : MemLp Z 2 P) (i : Fin d) :
    MemLp (fun ω ↦ (Z ω).ofLp i) 2 P :=
  hZ_lp.mono (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hZ_sm
    |>.mono hm').aestronglyMeasurable) (.of_forall fun ω ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (Z ω) i)

theorem thetaEuler_nonpos_props {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {θ Δ : ℝ} {mBar : ℕ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X)
    {k : ℤ} (hk1 : -(mBar : ℤ) ≤ k) (hk2 : k ≤ 0) :
    StronglyMeasurable[ℱ 0] (X k) ∧ MemLp (X k) 2 P ∧ ∀ ω, ‖X k ω‖ ≤ ‖ξ ω‖ := by
  have heq : X k = fun ω ↦ ξ ω (clampDelayTime τ ((k : ℝ) * Δ)) :=
    funext fun ω ↦ (isThetaEulerScheme_iff.mp hX).2.1 k hk1 hk2 ω
  have hsm : StronglyMeasurable[ℱ 0] (X k) := by
    rw [heq]
    exact (continuous_eval_const (clampDelayTime τ ((k : ℝ) * Δ))).comp_stronglyMeasurable
      (boundedInitialHistory_iff.mp hξ).1
  obtain ⟨M, hM⟩ := (boundedInitialHistory_iff.mp hξ).2
  have hmem : MemLp (X k) 2 P :=
    MemLp.of_bound (hsm.mono (ℱ.le 0)).aestronglyMeasurable M
      (.of_forall fun ω ↦ by rw [heq]; exact ((ξ ω).norm_coe_le_norm _).trans (hM ω))
  exact ⟨hsm, hmem, fun ω ↦ by rw [heq]; exact (ξ ω).norm_coe_le_norm _⟩

theorem thetaEuler_F0_memLp {d m : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {θ Δ : ℝ} (hΔ_pos : 0 < Δ)
    {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) :
    MemLp (thetaEulerAux τf f θ Δ X 0) 2 P := by
  let j₀ := delayGridIdx τf Δ (0 : ℤ)
  obtain ⟨hj0_lo, hj0_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq 0
  obtain ⟨hx0_sm, _, hx0_le⟩ := thetaEuler_nonpos_props (P := P) hξ hX (by omega) le_rfl
  obtain ⟨hxj0_sm, _, hxj0_le⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj0_lo hj0_hi
  obtain ⟨M, hM⟩ := (boundedInitialHistory_iff.mp hξ).2
  let R : ℝ := max M 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨L, hL_pos, hLip⟩ := assumption21_iff.mp h21 R hR_pos
  have hf_cont := (continuous_of_assumption21 h21).1
  have hF0_eq : thetaEulerAux τf f θ Δ X 0 =
      fun ω ↦ X (0 : ℤ) ω - (θ * Δ) • f (X (0 : ℤ) ω) (X j₀ ω) :=
    funext fun ω ↦ thetaEulerAux_apply _ _ _ _ _ _ ω
  have hF0_sm : StronglyMeasurable[ℱ 0] (thetaEulerAux τf f θ Δ X 0) := by
    rw [hF0_eq]
    exact hx0_sm.sub ((hf_cont.stronglyMeasurable.comp_measurable
      (hx0_sm.prodMk hxj0_sm).measurable).const_smul (θ * Δ))
  refine MemLp.of_bound (hF0_sm.mono (ℱ.le 0)).aestronglyMeasurable
    (R + |θ * Δ| * (‖f 0 0‖ + L * (2 * R))) (.of_forall fun ω ↦ ?_)
  have hx0R : ‖X (0 : ℤ) ω‖ ≤ R := (hx0_le ω).trans ((hM ω).trans (le_max_left _ _))
  have hxj0R : ‖X j₀ ω‖ ≤ R := (hxj0_le ω).trans ((hM ω).trans (le_max_left _ _))
  have hf_bd : ‖f (X (0 : ℤ) ω) (X j₀ ω)‖ ≤ ‖f 0 0‖ + L * (2 * R) := by
    have h1 := (hLip (X (0 : ℤ) ω) (X j₀ ω) 0 0 hx0R hxj0R (by simp [hR_pos.le])
      (by simp [hR_pos.le])).1
    simp only [sub_zero] at h1
    have h2 : ‖f (X (0 : ℤ) ω) (X j₀ ω)‖ ≤ ‖f 0 0‖ + ‖f (X (0 : ℤ) ω) (X j₀ ω) - f 0 0‖ := by
      calc ‖f (X (0 : ℤ) ω) (X j₀ ω)‖
          = ‖f 0 0 + (f (X (0 : ℤ) ω) (X j₀ ω) - f 0 0)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    have h3 : L * (‖X (0 : ℤ) ω‖ + ‖X j₀ ω‖) ≤ L * (2 * R) :=
      mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
    linarith
  rw [hF0_eq]
  calc ‖X (0 : ℤ) ω - (θ * Δ) • f (X (0 : ℤ) ω) (X j₀ ω)‖
      ≤ ‖X (0 : ℤ) ω‖ + ‖(θ * Δ) • f (X (0 : ℤ) ω) (X j₀ ω)‖ := norm_sub_le _ _
    _ ≤ R + |θ * Δ| * (‖f 0 0‖ + L * (2 * R)) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add hx0R (mul_le_mul_of_nonneg_left hf_bd (abs_nonneg _))

private lemma thetaEuler_step_F {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {θ Δ : ℝ} {mBar : ℕ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) (k : ℕ) (ω : Ω) :
    thetaEulerAux τf f θ Δ X (k + 1) ω =
      thetaEulerAux τf f θ Δ X k ω +
        Δ • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) +
        ∑ l : Fin m, (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω) •
          g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) l := by
  have hstep := (isThetaEulerScheme_iff.mp hX).2.2 k ω
  simp only [thetaEulerAux_apply, Nat.cast_add, Nat.cast_one]
  rw [smul_add, smul_smul, smul_smul] at hstep
  have hcomb : (Δ * (1 - θ)) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) +
      (θ * Δ) • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) =
      Δ • f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) := by
    rw [← add_smul]; congr 1; ring
  nth_rw 1 [hstep]
  rw [← hcomb, mul_comm Δ θ]
  abel

theorem thetaEuler_gk_memLp {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Δ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {a b : Fin d → Fin d → ℝ}
    (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} (k : ℕ) (j : ℤ)
    (hxk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ))) (hxk_lp : MemLp (X (k : ℤ)) 2 P)
    (hxj_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (X j)) (hxj_lp : MemLp (X j) 2 P)
    (hf_lp : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) 2 P) :
    ∀ l : Fin m, StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ g (X (k : ℤ) ω) (X j ω) l) ∧
      MemLp (fun ω ↦ g (X (k : ℤ) ω) (X j ω) l) 2 P := by
  have hg_cont := (continuous_of_assumption21 h21).2
  obtain ⟨_, hb_nn, hmain⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  let K_g : ℝ :=
    (∑ i : Fin d, ∑ r : Fin d, |a i r|) + (∑ i : Fin d, ∑ r : Fin d, b i r) + 2 * (d : ℝ) + 1
  have hKg_pos : 0 < K_g := by
    have h1 : 0 ≤ ∑ i : Fin d, ∑ r : Fin d, |a i r| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ ∑ i : Fin d, ∑ r : Fin d, b i r :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ hb_nn i r
    dsimp [K_g]; positivity
  have hdom_lp :
      MemLp (fun ω ↦ Real.sqrt K_g * (‖X (k : ℤ) ω‖ + ‖X j ω‖ +
        ‖f (X (k : ℤ) ω) (X j ω)‖)) 2 P :=
    ((hxk_lp.norm.add hxj_lp.norm).add hf_lp.norm).const_mul (Real.sqrt K_g)
  intro l
  have hsm : StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ g (X (k : ℤ) ω) (X j ω) l) :=
    (hg_cont l).stronglyMeasurable.comp_measurable (hxk_sm.prodMk hxj_sm).measurable
  refine ⟨hsm, hdom_lp.mono (hsm.mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)⟩
  let x := X (k : ℤ) ω
  let y := X j ω
  have hcoord_sq (v : EuclideanSpace ℝ (Fin d)) (r : Fin d) : (v.ofLp r) ^ 2 ≤ ‖v‖ ^ 2 := by
    simpa [sq_abs] using sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _)]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v r)
  have hpt_i (i : Fin d) :
      ((g x y l).ofLp i) ^ 2 ≤ (∑ r : Fin d, |a i r|) * ‖x‖ ^ 2 +
        (∑ r : Fin d, b i r) * ‖y‖ ^ 2 + ‖x‖ ^ 2 + ‖f x y‖ ^ 2 := by
    have h1 : ((g x y l).ofLp i) ^ 2 ≤ ∑ l' : Fin m, ((g x y l').ofLp i) ^ 2 :=
      Finset.single_le_sum (f := fun l' ↦ ((g x y l').ofLp i) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
    have h2 := hmain x y i
    have ha_sum : ∑ r : Fin d, a i r * (x.ofLp r) ^ 2 ≤ (∑ r : Fin d, |a i r|) * ‖x‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hcoord_sq x r) (abs_nonneg _))
    have hb_sum : ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 ≤ (∑ r : Fin d, b i r) * ‖y‖ ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hcoord_sq y r) (hb_nn i r)
    have hxf : -2 * x.ofLp i * (f x y).ofLp i ≤ ‖x‖ ^ 2 + ‖f x y‖ ^ 2 := by
      have ham : -2 * x.ofLp i * (f x y).ofLp i ≤ (x.ofLp i) ^ 2 + ((f x y).ofLp i) ^ 2 := by
        nlinarith [sq_nonneg (x.ofLp i + (f x y).ofLp i)]
      exact ham.trans (add_le_add (hcoord_sq x i) (hcoord_sq (f x y) i))
    linarith
  have hsum_i : ‖g x y l‖ ^ 2 ≤ K_g * (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 := by
    have hnorm_eq : ‖g x y l‖ ^ 2 = ∑ i : Fin d, ((g x y l).ofLp i) ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq]
    have hbd1 : ‖g x y l‖ ^ 2 ≤
        ((∑ i : Fin d, ∑ r : Fin d, |a i r|) + (d : ℝ)) * ‖x‖ ^ 2 +
          (∑ i : Fin d, ∑ r : Fin d, b i r) * ‖y‖ ^ 2 + (d : ℝ) * ‖f x y‖ ^ 2 := by
      rw [hnorm_eq]
      refine (Finset.sum_le_sum fun i _ ↦ hpt_i i).trans_eq ?_
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul]
      ring
    have hx_le : ‖x‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg y, norm_nonneg (f x y)]) 2
    have hy_le : ‖y‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x, norm_nonneg (f x y)]) 2
    have hf_le : ‖f x y‖ ^ 2 ≤ (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x, norm_nonneg y]) 2
    have h1 : 0 ≤ (∑ i : Fin d, ∑ r : Fin d, |a i r|) + (d : ℝ) := by positivity
    have h2 : 0 ≤ ∑ i : Fin d, ∑ r : Fin d, b i r :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦ hb_nn i r
    have h3 : (0 : ℝ) ≤ (d : ℝ) := by positivity
    calc ‖g x y l‖ ^ 2
        ≤ ((∑ i : Fin d, ∑ r : Fin d, |a i r|) + (d : ℝ)) * (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 +
            (∑ i : Fin d, ∑ r : Fin d, b i r) * (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 +
            (d : ℝ) * (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 :=
          hbd1.trans (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hx_le h1) (mul_le_mul_of_nonneg_left hy_le h2))
            (mul_le_mul_of_nonneg_left hf_le h3))
      _ ≤ K_g * (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 := by
          dsimp [K_g]
          have hnn : 0 ≤ (‖x‖ + ‖y‖ + ‖f x y‖) ^ 2 := sq_nonneg _
          nlinarith [show (∑ i : Fin d, ∑ r : Fin d, |a i r|) + (d : ℝ) +
            (∑ i : Fin d, ∑ r : Fin d, b i r) + (d : ℝ) ≤
            (∑ i : Fin d, ∑ r : Fin d, |a i r|) + (∑ i : Fin d, ∑ r : Fin d, b i r) +
              2 * (d : ℝ) + 1 by linarith]
  have hsq : ‖g x y l‖ ^ 2 ≤ (Real.sqrt K_g * (‖x‖ + ‖y‖ + ‖f x y‖)) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt hKg_pos.le]
  have hnorm_le := sq_le_sq.mp hsq
  rw [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))] at hnorm_le
  rwa [Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))]

theorem thetaEuler_step_F_props {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ}
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {θ Δ : ℝ} (hΔ_pos : 0 < Δ) {mBar : ℕ} {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X) (k : ℕ)
    (hxk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (X (k : ℤ))) (hxk_lp : MemLp (X (k : ℤ)) 2 P)
    (hFk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (thetaEulerAux τf f θ Δ X k))
    (hFk_lp : MemLp (thetaEulerAux τf f θ Δ X k) 2 P)
    (hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)]
      (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)))
    (hf_lp : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) 2 P)
    (hg_props : ∀ l : Fin m,
      StronglyMeasurable[ℱ (gridTime Δ k)]
        (fun ω ↦ g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) l) ∧
      MemLp (fun ω ↦ g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω) l) 2 P) :
    let F := thetaEulerAux τf f θ Δ X
    let j := delayGridIdx τf Δ (k : ℤ)
    StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (F (k + 1)) ∧ MemLp (F (k + 1)) 2 P ∧
      ∀ i : Fin d, ∫ ω, ((F (k + 1) ω).ofLp i) ^ 2 ∂P =
        ∫ ω, ((F k ω).ofLp i) ^ 2 ∂P +
          Δ * ∫ ω, (2 * (X (k : ℤ) ω).ofLp i * (f (X (k : ℤ) ω) (X j ω)).ofLp i +
            ∑ l : Fin m, ((g (X (k : ℤ) ω) (X j ω) l).ofLp i) ^ 2 +
            (1 - 2 * θ) * Δ * ((f (X (k : ℤ) ω) (X j ω)).ofLp i) ^ 2) ∂P := by
  classical
  have := hB.isProbabilityMeasure
  let F := thetaEulerAux τf f θ Δ X
  let j := delayGridIdx τf Δ (k : ℤ)
  let f_k ω := f (X (k : ℤ) ω) (X j ω)
  let g_k l ω := g (X (k : ℤ) ω) (X j ω) l
  let ΔB l ω := B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω
  have hst : gridTime Δ k ≤ gridTime Δ (k + 1) := gridTime_le_succ hΔ_pos.le k
  have htime : (gridTime Δ (k + 1) : ℝ) - (gridTime Δ k : ℝ) = Δ := by
    rw [coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]; push_cast; ring
  have hΔB_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (ΔB l) :=
    ((hB.coord_isFilteredPreBrownianReal l).adapted (gridTime Δ (k + 1))).stronglyMeasurable.sub
      (((hB.coord_isFilteredPreBrownianReal l).adapted (gridTime Δ k)).mono
        (ℱ.mono hst) le_rfl).stronglyMeasurable
  have hΔB_lp (l : Fin m) : MemLp (ΔB l) 2 P :=
    ((hB.coord_isFilteredPreBrownianReal l).toIsPreBrownianReal.hasLaw_sub_of_le hst).memLp
      (memLp_id_gaussianReal' 2 (by simp))
  have heq_F : F (k + 1) = fun ω ↦ F k ω + Δ • f_k ω + ∑ l : Fin m, ΔB l ω • g_k l ω :=
    funext fun ω ↦ thetaEuler_step_F hX k ω
  have hF_sm : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (F (k + 1)) := by
    rw [heq_F]
    refine ((hFk_sm.mono (ℱ.mono hst)).add ((hf_sm.mono (ℱ.mono hst)).const_smul Δ)).add ?_
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
      (hΔB_sm l).smul ((hg_props l).1.mono (ℱ.mono hst))
  have hterm_lp (l : Fin m) : MemLp (fun ω ↦ ΔB l ω • g_k l ω) 2 P := by
    have hind : IndepFun (g_k l) (ΔB l) P :=
      (IndepFun_iff_Indep _ _ _).mpr <| indep_of_indep_of_le_left
        ((hB.coord_isFilteredPreBrownianReal l).indep_sub hst).symm
        (hg_props l).1.measurable.comap_le
    have hint_sq : Integrable (fun ω ↦ ‖g_k l ω‖ ^ 2 * (ΔB l ω) ^ 2) P :=
      (hind.comp (continuous_norm.pow 2).measurable (continuous_pow 2).measurable).integrable_mul
        ((hg_props l).2.integrable_norm_pow (by norm_num)) (hΔB_lp l).integrable_sq
    refine (memLp_two_iff_integrable_sq_norm (((hΔB_sm l).smul ((hg_props l).1.mono
      (ℱ.mono hst))).mono (ℱ.le _)).aestronglyMeasurable).mpr ?_
    exact hint_sq.congr (.of_forall fun ω ↦ by
      change ‖g_k l ω‖ ^ 2 * (ΔB l ω) ^ 2 = ‖ΔB l ω • g_k l ω‖ ^ 2
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm])
  have hF_lp : MemLp (F (k + 1)) 2 P := by
    rw [heq_F]
    exact (hFk_lp.add (hf_lp.const_smul Δ)).add
      (memLp_finsetSum Finset.univ fun l _ ↦ hterm_lp l)
  refine ⟨hF_sm, hF_lp, fun i ↦ ?_⟩
  let x_i ω := (X (k : ℤ) ω).ofLp i
  let F_i ω := (F k ω).ofLp i
  let f_i ω := (f_k ω).ofLp i
  let a_i ω := F_i ω + Δ * f_i ω
  let g_i l ω := (g_k l ω).ofLp i
  have hx_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] x_i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hxk_sm
  have hF_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] F_i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hFk_sm
  have hf_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] f_i :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable hf_sm
  have ha_i_sm : StronglyMeasurable[ℱ (gridTime Δ k)] a_i := hF_i_sm.add (hf_i_sm.const_mul Δ)
  have hg_i_sm (l : Fin m) : StronglyMeasurable[ℱ (gridTime Δ k)] (g_i l) :=
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp_stronglyMeasurable (hg_props l).1
  have hx_i_lp : MemLp x_i 2 P := coord_memLp_of_memLp (ℱ.le _) hxk_sm hxk_lp i
  have hF_i_lp : MemLp F_i 2 P := coord_memLp_of_memLp (ℱ.le _) hFk_sm hFk_lp i
  have hf_i_lp : MemLp f_i 2 P := coord_memLp_of_memLp (ℱ.le _) hf_sm hf_lp i
  have ha_i_lp : MemLp a_i 2 P := hF_i_lp.add (hf_i_lp.const_mul Δ)
  have hg_i_lp (l : Fin m) : MemLp (g_i l) 2 P :=
    coord_memLp_of_memLp (ℱ.le _) (hg_props l).1 (hg_props l).2 i
  have hgd_lp (l : Fin m) : MemLp (fun ω ↦ g_i l ω * ΔB l ω) 2 P :=
    (hB.coord_isFilteredPreBrownianReal l).memLp_mul_sub hst (hg_i_sm l) (hg_i_lp l)
  have hexpand (ω : Ω) : ((F (k + 1) ω).ofLp i) ^ 2 =
      a_i ω ^ 2 + (∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) +
        ∑ l₁ : Fin m, ∑ l₂ : Fin m, (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω) := by
    have hcoord : (F (k + 1) ω).ofLp i = a_i ω + ∑ l : Fin m, g_i l ω * ΔB l ω := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) (congrFun heq_F ω)
      simpa [a_i, F_i, f_i, g_i, ΔB, mul_comm] using h0
    rw [hcoord, add_sq, sq (∑ l : Fin m, g_i l ω * ΔB l ω), Finset.mul_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, mul_assoc]
  have hint_a : Integrable (fun ω ↦ a_i ω ^ 2) P := ha_i_lp.integrable_sq
  have hint_mid (l : Fin m) : Integrable (fun ω ↦ 2 * (a_i ω * g_i l ω) * ΔB l ω) P := by
    simpa [mul_assoc] using (ha_i_lp.integrable_mul (hgd_lp l)).const_mul 2
  have hint_cross (l₁ l₂ : Fin m) :
      Integrable (fun ω ↦ (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) P :=
    (hgd_lp l₁).integrable_mul (hgd_lp l₂)
  have hzero_mid (l : Fin m) : ∫ ω, 2 * (a_i ω * g_i l ω) * ΔB l ω ∂P = 0 :=
    (hB.coord_isFilteredPreBrownianReal l).integral_mul_sub_eq_zero hst
      ((ha_i_sm.mul (hg_i_sm l)).const_mul 2)
  have hdiag (l : Fin m) :
      ∫ ω, (g_i l ω * ΔB l ω) * (g_i l ω * ΔB l ω) ∂P = Δ * ∫ ω, g_i l ω ^ 2 ∂P := by
    have h1 : (fun ω ↦ (g_i l ω * ΔB l ω) * (g_i l ω * ΔB l ω)) =
        fun ω ↦ (g_i l ω * (B l (gridTime Δ (k + 1)) ω - B l (gridTime Δ k) ω)) ^ 2 := by
      ext ω; ring
    rw [h1, (hB.coord_isFilteredPreBrownianReal l).integral_sq_mul_sub hst (hg_i_sm l), htime,
      mul_comm]
  have hoff (l₁ l₂ : Fin m) (hne : l₁ ≠ l₂) :
      ∫ ω, (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω) ∂P = 0 := by
    have hsm_gg : StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ g_i l₁ ω * g_i l₂ ω) :=
      (hg_i_sm l₁).mul (hg_i_sm l₂)
    have hm_dd : Measurable[MeasurableSpace.comap (fun ω l ↦ ΔB l ω) inferInstance]
        (fun ω ↦ ΔB l₁ ω * ΔB l₂ ω) :=
      ((measurable_pi_apply l₁).comp (comap_measurable (fun ω l ↦ ΔB l ω))).mul
        ((measurable_pi_apply l₂).comp (comap_measurable (fun ω l ↦ ΔB l ω)))
    have hind : IndepFun (fun ω ↦ g_i l₁ ω * g_i l₂ ω) (fun ω ↦ ΔB l₁ ω * ΔB l₂ ω) P :=
      (IndepFun_iff_Indep _ _ P).mpr <| (indep_of_indep_of_le_right
        (indep_of_indep_of_le_left (hB.2.2.2 hst).2 hm_dd.comap_le)
        hsm_gg.measurable.comap_le).symm
    have hrew : (fun ω ↦ (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) =
        fun ω ↦ (g_i l₁ ω * g_i l₂ ω) * (ΔB l₁ ω * ΔB l₂ ω) := by ext ω; ring
    rw [hrew, hind.integral_fun_mul_eq_mul_integral ((hsm_gg.mono (ℱ.le _)).aestronglyMeasurable)
      ((hΔB_lp l₁).integrable_mul (hΔB_lp l₂)).aestronglyMeasurable,
      ((hB.2.2.2 hst).1.indepFun hne).integral_fun_mul_eq_mul_integral
        (hΔB_lp l₁).aestronglyMeasurable (hΔB_lp l₂).aestronglyMeasurable]
    have hd1_zero : ∫ ω, ΔB l₁ ω ∂P = 0 :=
      ((hB.coord_isFilteredPreBrownianReal l₁).toIsPreBrownianReal.hasLaw_sub_of_le
        hst).integral_eq.trans integral_id_gaussianReal
    rw [hd1_zero, zero_mul, mul_zero]
  have heq_int : ∫ ω, ((F (k + 1) ω).ofLp i) ^ 2 ∂P =
      ∫ ω, a_i ω ^ 2 ∂P + Δ * ∑ l : Fin m, ∫ ω, g_i l ω ^ 2 ∂P := by
    simp_rw [hexpand]
    have hint_mid_sum : Integrable (fun ω ↦ ∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) P :=
      integrable_finsetSum Finset.univ fun l _ ↦ hint_mid l
    have hint_left :
        Integrable (fun ω ↦ a_i ω ^ 2 + ∑ l : Fin m, 2 * (a_i ω * g_i l ω) * ΔB l ω) P :=
      hint_a.add hint_mid_sum
    have hint_right : Integrable (fun ω ↦ ∑ l₁ : Fin m, ∑ l₂ : Fin m,
        (g_i l₁ ω * ΔB l₁ ω) * (g_i l₂ ω * ΔB l₂ ω)) P :=
      integrable_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂
    rw [integral_add hint_left hint_right, integral_add hint_a hint_mid_sum,
      integral_finsetSum Finset.univ fun l _ ↦ hint_mid l,
      Finset.sum_eq_zero (fun l _ ↦ hzero_mid l), add_zero,
      integral_finsetSum Finset.univ fun l₁ _ ↦
        integrable_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun l₂ _ ↦ hint_cross l₁ l₂,
      Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ hoff l₁ l₂ hne.symm)
        (fun hl ↦ absurd (Finset.mem_univ l₁) hl)]
    exact hdiag l₁
  have ha_sq (ω : Ω) : a_i ω ^ 2 =
      F_i ω ^ 2 + Δ * (2 * x_i ω * f_i ω + (1 - 2 * θ) * Δ * f_i ω ^ 2) := by
    have hFi : F_i ω = x_i ω - θ * Δ * f_i ω := by
      simp [F_i, F, thetaEulerAux_apply, x_i, f_i, f_k, j]
    dsimp [a_i]; rw [hFi]; ring
  have hint_F : Integrable (fun ω ↦ F_i ω ^ 2) P := hF_i_lp.integrable_sq
  have hint_xf : Integrable (fun ω ↦ 2 * x_i ω * f_i ω) P := by
    simpa [mul_assoc] using (hx_i_lp.integrable_mul hf_i_lp).const_mul 2
  have hint_gs : Integrable (fun ω ↦ ∑ l : Fin m, g_i l ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun l _ ↦ (hg_i_lp l).integrable_sq
  have hint_ff : Integrable (fun ω ↦ (1 - 2 * θ) * Δ * f_i ω ^ 2) P :=
    hf_i_lp.integrable_sq.const_mul _
  have hint_rhs1 : Integrable (fun ω ↦
      Δ * (2 * x_i ω * f_i ω + (1 - 2 * θ) * Δ * f_i ω ^ 2)) P :=
    (hint_xf.add hint_ff).const_mul Δ
  have ha_int : ∫ ω, a_i ω ^ 2 ∂P = ∫ ω, F_i ω ^ 2 ∂P +
      Δ * (∫ ω, 2 * x_i ω * f_i ω ∂P + ∫ ω, (1 - 2 * θ) * Δ * f_i ω ^ 2 ∂P) := by
    simp_rw [ha_sq]
    rw [integral_add hint_F hint_rhs1, integral_const_mul, integral_add hint_xf hint_ff]
  have hsum_int : ∫ ω, (2 * x_i ω * f_i ω + ∑ l : Fin m, g_i l ω ^ 2 +
      (1 - 2 * θ) * Δ * f_i ω ^ 2) ∂P =
      ∫ ω, 2 * x_i ω * f_i ω ∂P + (∑ l : Fin m, ∫ ω, g_i l ω ^ 2 ∂P) +
        ∫ ω, (1 - 2 * θ) * Δ * f_i ω ^ 2 ∂P := by
    rw [integral_add (f := fun ω ↦ 2 * x_i ω * f_i ω + ∑ l : Fin m, g_i l ω ^ 2)
      (g := fun ω ↦ (1 - 2 * θ) * Δ * f_i ω ^ 2) (hint_xf.add hint_gs) hint_ff,
      integral_add (f := fun ω ↦ 2 * x_i ω * f_i ω)
        (g := fun ω ↦ ∑ l : Fin m, g_i l ω ^ 2) hint_xf hint_gs,
      integral_finsetSum Finset.univ fun l _ ↦ (hg_i_lp l).integrable_sq]
  change ∫ ω, ((F (k + 1) ω).ofLp i) ^ 2 ∂P = _
  rw [heq_int, ha_int, hsum_int]
  ring

private lemma thetaEuler_X_coord_bound {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    (ha_neg : ∀ i, a i i < 0) {p : Fin d → ℝ} (hp_pos : ∀ i, 0 < p i)
    {θ Δ : ℝ} (hθ_nn : 0 ≤ θ) (hΔ_pos : 0 < Δ) (x y : EuclideanSpace ℝ (Fin d)) :
    let z := x - (θ * Δ) • f x y
    let S := fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ r : Fin d, (v.ofLp r) ^ 2 / p r
    let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
    let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
    (1 - θ * Δ * C_a) * S x ≤ S z +
      θ * Δ * ∑ i : Fin d, ∑ r : Fin d, (b i r * p r / p i) * ((y.ofLp r) ^ 2 / p r) ∧
      (1 - θ * Δ * C_a) * S x ≤ S z + (θ * Δ * C_b) * S y := by
  obtain ⟨ha_nn, hb_nn, hmain⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  have hθΔ : 0 ≤ θ * Δ := mul_nonneg hθ_nn hΔ_pos.le
  let z := x - (θ * Δ) • f x y
  let S := fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ r : Fin d, (v.ofLp r) ^ 2 / p r
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  have hcoord (i : Fin d) :
      (x.ofLp i) ^ 2 / p i ≤ (z.ofLp i) ^ 2 / p i +
        θ * Δ * ∑ r ∈ Finset.univ.erase i, (a i r * p r / p i) * ((x.ofLp r) ^ 2 / p r) +
        θ * Δ * ∑ r : Fin d, (b i r * p r / p i) * ((y.ofLp r) ^ 2 / p r) := by
    have hden_ge : 1 ≤ 1 - θ * Δ * a i i := by nlinarith [ha_neg i]
    have hpi : 0 < p i := hp_pos i
    have hpi_den : p i ≤ p i * (1 - θ * Δ * a i i) := le_mul_of_one_le_right hpi.le hden_ge
    have hz_eq : (z.ofLp i) ^ 2 = (x.ofLp i) ^ 2 - 2 * (θ * Δ) * (x.ofLp i * (f x y).ofLp i) +
        (θ * Δ * (f x y).ofLp i) ^ 2 := by
      simp only [z, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hkh := hmain x y i
    have hgs : 0 ≤ ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_er := Finset.add_sum_erase Finset.univ (fun r ↦ a i r * (x.ofLp r) ^ 2)
      (Finset.mem_univ i)
    have h_er_mul := mul_le_mul_of_nonneg_left (show 2 * x.ofLp i * (f x y).ofLp i ≤
      a i i * (x.ofLp i) ^ 2 + ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 +
        ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 by linarith) hθΔ
    have hnum_le : (1 - θ * Δ * a i i) * (x.ofLp i) ^ 2 ≤ (z.ofLp i) ^ 2 +
        θ * Δ * ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 +
        θ * Δ * ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 := by
      nlinarith [sq_nonneg (θ * Δ * (f x y).ofLp i)]
    have hrhs_nn : 0 ≤ (z.ofLp i) ^ 2 + θ * Δ * ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 +
        θ * Δ * ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 := by
      have s1 : 0 ≤ ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 :=
        Finset.sum_nonneg fun r hr ↦
          mul_nonneg (ha_nn i r (Finset.mem_erase.mp hr).1.symm) (sq_nonneg _)
      have s2 : 0 ≤ ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 :=
        Finset.sum_nonneg fun r _ ↦ mul_nonneg (hb_nn i r) (sq_nonneg _)
      positivity
    have hdiv1 : (x.ofLp i) ^ 2 / p i ≤
        ((z.ofLp i) ^ 2 + θ * Δ * ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 +
          θ * Δ * ∑ r : Fin d, b i r * (y.ofLp r) ^ 2) / p i := by
      calc (x.ofLp i) ^ 2 / p i
          = ((1 - θ * Δ * a i i) * (x.ofLp i) ^ 2) / (p i * (1 - θ * Δ * a i i)) := by
            have hne : 1 - θ * Δ * a i i ≠ 0 := by linarith
            field_simp [hpi.ne', hne]
        _ ≤ _ := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left hrhs_nn hpi hpi_den
    have heq_a : (∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2) / p i =
        ∑ r ∈ Finset.univ.erase i, (a i r * p r / p i) * ((x.ofLp r) ^ 2 / p r) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpr := (hp_pos r).ne'
      field_simp [hpi.ne', hpr]
    have heq_b : (∑ r : Fin d, b i r * (y.ofLp r) ^ 2) / p i =
        ∑ r : Fin d, (b i r * p r / p i) * ((y.ofLp r) ^ 2 / p r) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hpr := (hp_pos r).ne'
      field_simp [hpi.ne', hpr]
    calc (x.ofLp i) ^ 2 / p i
        ≤ (z.ofLp i) ^ 2 / p i + θ * Δ * ((∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2) /
            p i) + θ * Δ * ((∑ r : Fin d, b i r * (y.ofLp r) ^ 2) / p i) := by
          refine hdiv1.trans_eq ?_; ring
      _ = _ := by rw [heq_a, heq_b]
  have hS_bd (v : EuclideanSpace ℝ (Fin d)) (r : Fin d) : (v.ofLp r) ^ 2 / p r ≤ S v :=
    Finset.single_le_sum (f := fun s ↦ (v.ofLp s) ^ 2 / p s)
      (fun s _ ↦ div_nonneg (sq_nonneg _) (hp_pos s).le) (Finset.mem_univ r)
  have hsum_all := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hcoord i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have ha_le : ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i,
      (a i r * p r / p i) * ((x.ofLp r) ^ 2 / p r) ≤ C_a * S x := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hS_bd x r) ?_
    exact div_nonneg (mul_nonneg (ha_nn i r (Finset.mem_erase.mp hr).1.symm) (hp_pos r).le)
      (hp_pos i).le
  have hb_le : ∑ i : Fin d, ∑ r : Fin d, (b i r * p r / p i) * ((y.ofLp r) ^ 2 / p r) ≤
      C_b * S y := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hS_bd y r) ?_
    exact div_nonneg (mul_nonneg (hb_nn i r) (hp_pos r).le) (hp_pos i).le
  have h1 : (1 - θ * Δ * C_a) * S x ≤ S z +
      θ * Δ * ∑ i : Fin d, ∑ r : Fin d, (b i r * p r / p i) * ((y.ofLp r) ^ 2 / p r) := by
    nlinarith
  exact ⟨h1, h1.trans (by nlinarith)⟩

theorem thetaEuler_X_memLp_of_F {d m : ℕ} [NeZero d] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {τf : ℝ≥0 → ℝ}
    (hτ_nn : ∀ t, 0 ≤ τf t)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    (ha_neg : ∀ i, a i i < 0) {p : Fin d → ℝ} (hp_pos : ∀ i, 0 < p i)
    {θ Δ : ℝ} (hθ_nn : 0 ≤ θ) (hΔ_pos : 0 < Δ)
    (hCaCb : 0 < 1 - θ * Δ * ((∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i) +
      ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i))
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ}
    (hX_sm : StronglyMeasurable[ℱ (gridTime Δ (k + 1))] (X ((k + 1 : ℕ) : ℤ)))
    (hF_lp : MemLp (thetaEulerAux τf f θ Δ X (k + 1)) 2 P)
    (hXj_lp : delayGridIdx τf Δ ((k : ℤ) + 1) ≤ (k : ℤ) →
      MemLp (X (delayGridIdx τf Δ ((k : ℤ) + 1))) 2 P) :
    MemLp (X ((k + 1 : ℕ) : ℤ)) 2 P := by
  have ⟨_, hb_nn, _⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  let p_min := Finset.univ.inf' Finset.univ_nonempty p
  let p_max := Finset.univ.sup' Finset.univ_nonempty p
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  have hp_max_pos : 0 < p_max := hp_min_pos.trans_le
    ((Finset.inf'_le p (Finset.mem_univ 0)).trans (Finset.le_sup' p (Finset.mem_univ 0)))
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  let c := 1 - θ * Δ * (C_a + C_b)
  have hc_pos : 0 < c := hCaCb
  have hCb_nn : 0 ≤ C_b := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
    div_nonneg (mul_nonneg (hb_nn i r) (hp_pos r).le) (hp_pos i).le
  let S := fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ r : Fin d, (v.ofLp r) ^ 2 / p r
  have hnorm_S (v : EuclideanSpace ℝ (Fin d)) : ‖v‖ ^ 2 ≤ p_max * S v := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have hpr := (hp_pos r).ne'
    calc (v.ofLp r) ^ 2 = p r * ((v.ofLp r) ^ 2 / p r) := by field_simp [hpr]
      _ ≤ p_max * ((v.ofLp r) ^ 2 / p r) :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' p (Finset.mem_univ r))
            (div_nonneg (sq_nonneg _) (hp_pos r).le)
  have hS_norm (v : EuclideanSpace ℝ (Fin d)) : S v ≤ p_min⁻¹ * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp_min_pos (Finset.inf'_le p (Finset.mem_univ r)))
      (sq_nonneg _)
  let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
  have hj'_le : j' ≤ (k : ℤ) + 1 := by
    dsimp [j']; rw [delayGridIdx_apply]
    have hfl : (0 : ℤ) ≤ Int.floor (τf (gridTime Δ ((k : ℤ) + 1).toNat) / Δ) :=
      Int.floor_nonneg.mpr (div_nonneg (hτ_nn _) hΔ_pos.le)
    omega
  let Y : Ω → EuclideanSpace ℝ (Fin d) := if hj : j' ≤ (k : ℤ) then X j' else 0
  have hY_lp : MemLp Y 2 P := by
    by_cases hj : j' ≤ (k : ℤ)
    · dsimp only [Y]; rw [dite_eq_left hj]; exact hXj_lp hj
    · simp [Y, hj]
  let A : ℝ := p_max / (c * p_min)
  let B : ℝ := p_max * (θ * Δ * C_b) / (c * p_min)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hdom : MemLp (fun ω ↦ Real.sqrt A * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ +
      Real.sqrt B * ‖Y ω‖) 2 P :=
    (hF_lp.norm.const_mul (Real.sqrt A)).add (hY_lp.norm.const_mul (Real.sqrt B))
  refine hdom.mono (hX_sm.mono (ℱ.le _)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  have hS1 : c * S (X ((k + 1 : ℕ) : ℤ) ω) ≤
      p_min⁻¹ * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ ^ 2 +
        (θ * Δ * C_b) * (p_min⁻¹ * ‖Y ω‖ ^ 2) := by
    have hS_nn : 0 ≤ S (X ((k + 1 : ℕ) : ℤ) ω) :=
      Finset.sum_nonneg fun r _ ↦ div_nonneg (sq_nonneg _) (hp_pos r).le
    have hF_eq : thetaEulerAux τf f θ Δ X (k + 1) ω =
        X ((k + 1 : ℕ) : ℤ) ω - (θ * Δ) • f (X ((k + 1 : ℕ) : ℤ) ω) (X j' ω) := by
      simp [thetaEulerAux_apply, j']
    have hbd := (thetaEuler_X_coord_bound h22 ha_neg hp_pos hθ_nn hΔ_pos
      (X ((k + 1 : ℕ) : ℤ) ω) (X j' ω)).2
    rw [← hF_eq] at hbd
    by_cases hj : j' ≤ (k : ℤ)
    · have hbc : c ≤ 1 - θ * Δ * C_a := by
        dsimp [c, C_a, C_b]; nlinarith [mul_nonneg hθ_nn hΔ_pos.le]
      have hY_eq : Y ω = X j' ω := by simp [Y, hj]
      calc c * S (X ((k + 1 : ℕ) : ℤ) ω)
          ≤ (1 - θ * Δ * C_a) * S (X ((k + 1 : ℕ) : ℤ) ω) :=
            mul_le_mul_of_nonneg_right hbc hS_nn
        _ ≤ S (thetaEulerAux τf f θ Δ X (k + 1) ω) + (θ * Δ * C_b) * S (Y ω) := by
            rw [hY_eq]; exact hbd
        _ ≤ _ := add_le_add (hS_norm _) (mul_le_mul_of_nonneg_left (hS_norm _)
            (mul_nonneg (mul_nonneg hθ_nn hΔ_pos.le) hCb_nn))
    · have hj_eq : j' = ((k + 1 : ℕ) : ℤ) := by omega
      rw [hj_eq] at hbd
      have h1 : c * S (X ((k + 1 : ℕ) : ℤ) ω) ≤ S (thetaEulerAux τf f θ Δ X (k + 1) ω) := by
        dsimp [c, C_a, C_b] at *; linarith
      have h2 : 0 ≤ (θ * Δ * C_b) * (p_min⁻¹ * ‖Y ω‖ ^ 2) := by positivity
      exact h1.trans ((hS_norm _).trans (by linarith))
  have hdiv : S (X ((k + 1 : ℕ) : ℤ) ω) ≤
      (p_min⁻¹ * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ ^ 2 +
        (θ * Δ * C_b) * (p_min⁻¹ * ‖Y ω‖ ^ 2)) / c := (le_div_iff₀ hc_pos).mpr (by linarith)
  have hmul := (hnorm_S (X ((k + 1 : ℕ) : ℤ) ω)).trans
    (mul_le_mul_of_nonneg_left hdiv hp_max_pos.le)
  have hrew : p_max * ((p_min⁻¹ * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ ^ 2 +
      (θ * Δ * C_b) * (p_min⁻¹ * ‖Y ω‖ ^ 2)) / c) =
      A * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ ^ 2 + B * ‖Y ω‖ ^ 2 := by
    dsimp [A, B]; field_simp [hc_pos.ne', hp_min_pos.ne']
  have hsq_add : A * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ ^ 2 + B * ‖Y ω‖ ^ 2 ≤
      (Real.sqrt A * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖ + Real.sqrt B * ‖Y ω‖) ^ 2 := by
    rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
    linarith [show 0 ≤ 2 * (Real.sqrt A * ‖thetaEulerAux τf f θ Δ X (k + 1) ω‖) *
      (Real.sqrt B * ‖Y ω‖) by positivity]
  have h1 := sq_le_sq.mp (hmul.trans (hrew.le.trans hsq_add))
  rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at h1
  rwa [Real.norm_of_nonneg (by positivity)]

private lemma thetaEuler_F_step_integral_le {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {a b : Fin d → Fin d → ℝ}
    (h22 : ComponentwiseKhasminskiiMatrix f g a b) {a' b' : Fin d → Fin d → ℝ}
    {θ Δ C : ℝ} (hΔ_pos : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X)
    (hX_lp : ∀ k : ℕ, MemLp (X (k : ℤ)) 2 P)
    (hf_lp : ∀ k : ℕ, MemLp (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) 2 P)
    (hstep_pt : ∀ (k : ℕ) (i : Fin d) (ω : Ω),
      let f_k := f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      let g_k := g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      2 * (X (k : ℤ) ω).ofLp i * f_k.ofLp i + ∑ l : Fin m, ((g_k l).ofLp i) ^ 2 +
          (1 - 2 * θ) * Δ * (f_k.ofLp i) ^ 2 ≤
        -C * ((thetaEulerAux τf f θ Δ X k ω).ofLp i) ^ 2 +
          ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          ∑ r : Fin d, b' i r * ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2) (k : ℕ) :
    let F := thetaEulerAux τf f θ Δ X
    StronglyMeasurable[ℱ (gridTime Δ k)] (F k) ∧ MemLp (F k) 2 P ∧
      ∀ i : Fin d, ∫ ω, ((F (k + 1) ω).ofLp i) ^ 2 ∂P ≤
        (1 - C * Δ) * ∫ ω, ((F k ω).ofLp i) ^ 2 ∂P +
          Δ * ∑ r ∈ Finset.univ.erase i, a' i r * ∫ ω, ((X (k : ℤ) ω).ofLp r) ^ 2 ∂P +
          Δ * ∑ r : Fin d, b' i r * ∫ ω, ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2 ∂P := by
  have := hB.isProbabilityMeasure
  let F := thetaEulerAux τf f θ Δ X
  let j := delayGridIdx τf Δ (k : ℤ)
  have hX_sm := (isThetaEulerScheme_iff.mp hX).1
  obtain ⟨hj_lo, hj_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq k
  have hxj : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P := by
    by_cases hj0 : j ≤ 0
    · obtain ⟨hsm0, hlp0, _⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj_lo hj0
      exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
    · have hj_eq : (j.toNat : ℤ) = j := by omega
      have hle_t : gridTime Δ j.toNat ≤ gridTime Δ k := by
        rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.toNat ≤ k)) hΔ_pos.le
      rw [← hj_eq]
      exact ⟨(hX_sm j.toNat).mono (ℱ.mono hle_t), hX_lp j.toNat⟩
  obtain ⟨hxj_sm, hxj_lp⟩ := hxj
  have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) :=
    (continuous_of_assumption21 h21).1.stronglyMeasurable.comp_measurable
      ((hX_sm k).prodMk hxj_sm).measurable
  have hFeq : F k = fun ω ↦ X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X j ω) :=
    funext fun ω ↦ thetaEulerAux_apply _ _ _ _ _ _ ω
  have hFk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (F k) := by
    rw [hFeq]; exact (hX_sm k).sub (hf_sm.const_smul (θ * Δ))
  have hFk_lp : MemLp (F k) 2 P := by
    rw [hFeq]; exact (hX_lp k).sub ((hf_lp k).const_smul (θ * Δ))
  have hg_props := thetaEuler_gk_memLp h21 h22 k j (hX_sm k) (hX_lp k) hxj_sm hxj_lp (hf_lp k)
  obtain ⟨_, _, hF_id⟩ :=
    thetaEuler_step_F_props hB hΔ_pos hX k (hX_sm k) (hX_lp k) hFk_sm hFk_lp hf_sm
      (hf_lp k) hg_props
  refine ⟨hFk_sm, hFk_lp, fun i ↦ ?_⟩
  rw [hF_id i]
  have hxk_sq (r : Fin d) : Integrable (fun ω ↦ ((X (k : ℤ) ω).ofLp r) ^ 2) P :=
    (coord_memLp_of_memLp (ℱ.le _) (hX_sm k) (hX_lp k) r).integrable_sq
  have hxj_sq (r : Fin d) : Integrable (fun ω ↦ ((X j ω).ofLp r) ^ 2) P :=
    (coord_memLp_of_memLp (ℱ.le _) hxj_sm hxj_lp r).integrable_sq
  have hFk_sq : Integrable (fun ω ↦ ((F k ω).ofLp i) ^ 2) P :=
    (coord_memLp_of_memLp (ℱ.le _) hFk_sm hFk_lp i).integrable_sq
  have hxi_lp := coord_memLp_of_memLp (ℱ.le _) (hX_sm k) (hX_lp k) i
  have hfi_lp := coord_memLp_of_memLp (ℱ.le _) hf_sm (hf_lp k) i
  have hint_lhs : Integrable (fun ω ↦
      2 * (X (k : ℤ) ω).ofLp i * (f (X (k : ℤ) ω) (X j ω)).ofLp i +
      ∑ l : Fin m, ((g (X (k : ℤ) ω) (X j ω) l).ofLp i) ^ 2 +
      (1 - 2 * θ) * Δ * ((f (X (k : ℤ) ω) (X j ω)).ofLp i) ^ 2) P := by
    have h1 : Integrable (fun ω ↦
        2 * (X (k : ℤ) ω).ofLp i * (f (X (k : ℤ) ω) (X j ω)).ofLp i) P := by
      simpa only [Pi.mul_apply, mul_assoc] using (hxi_lp.integrable_mul hfi_lp).const_mul 2
    have h2 : Integrable (fun ω ↦ ∑ l : Fin m, ((g (X (k : ℤ) ω) (X j ω) l).ofLp i) ^ 2) P :=
      integrable_finsetSum Finset.univ fun l _ ↦
        (coord_memLp_of_memLp (ℱ.le _) (hg_props l).1 (hg_props l).2 i).integrable_sq
    have h3 : Integrable (fun ω ↦
        (1 - 2 * θ) * Δ * ((f (X (k : ℤ) ω) (X j ω)).ofLp i) ^ 2) P :=
      hfi_lp.integrable_sq.const_mul ((1 - 2 * θ) * Δ)
    exact (h1.add h2).add h3
  have hint_rhs : Integrable (fun ω ↦ -C * ((F k ω).ofLp i) ^ 2 +
      ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
      ∑ r : Fin d, b' i r * ((X j ω).ofLp r) ^ 2) P :=
    ((hFk_sq.const_mul (-C)).add (integrable_finsetSum _ fun r _ ↦ (hxk_sq r).const_mul _)).add
      (integrable_finsetSum _ fun r _ ↦ (hxj_sq r).const_mul _)
  have hmono := integral_mono hint_lhs hint_rhs fun ω ↦ hstep_pt k i ω
  have hrew_rhs : ∫ ω, (-C * ((F k ω).ofLp i) ^ 2 +
      ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
      ∑ r : Fin d, b' i r * ((X j ω).ofLp r) ^ 2) ∂P =
      -C * ∫ ω, ((F k ω).ofLp i) ^ 2 ∂P +
        ∑ r ∈ Finset.univ.erase i, a' i r * ∫ ω, ((X (k : ℤ) ω).ofLp r) ^ 2 ∂P +
        ∑ r : Fin d, b' i r * ∫ ω, ((X j ω).ofLp r) ^ 2 ∂P := by
    rw [integral_add (f := fun ω ↦ -C * ((F k ω).ofLp i) ^ 2 +
        ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2)
        (g := fun ω ↦ ∑ r : Fin d, b' i r * ((X j ω).ofLp r) ^ 2)
        ((hFk_sq.const_mul (-C)).add (integrable_finsetSum _ fun r _ ↦ (hxk_sq r).const_mul _))
        (integrable_finsetSum _ fun r _ ↦ (hxj_sq r).const_mul _),
      integral_add (f := fun ω ↦ -C * ((F k ω).ofLp i) ^ 2)
        (g := fun ω ↦ ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2)
        (hFk_sq.const_mul (-C)) (integrable_finsetSum _ fun r _ ↦ (hxk_sq r).const_mul _),
      integral_const_mul, integral_finsetSum _ (fun r _ ↦ (hxk_sq r).const_mul _),
      integral_finsetSum _ (fun r _ ↦ (hxj_sq r).const_mul _)]
    simp_rw [integral_const_mul]
  have hmul_le := mul_le_mul_of_nonneg_left (hmono.trans_eq hrew_rhs) hΔ_pos.le
  linarith

private lemma thetaEuler_F_exp_ind {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {a a' b' : Fin d → Fin d → ℝ} {ε : ℝ} {p : Fin d → ℝ}
    (hp_pos : ∀ i, 0 < p i) (ha'_nn : ∀ i r, i ≠ r → 0 ≤ a' i r) (hb'_nn : ∀ i r, 0 ≤ b' i r)
    {Δ ε' α C β K₁ : ℝ} (hΔ_pos : 0 < Δ) {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    (hε'_pos : 0 < ε') (hαC : α < C) (hβ_nn : 0 ≤ β) (hK₁_pos : 0 < K₁)
    (hstep_exp : ∀ i : Fin d, (-ε' * β - ε * a i i) * Real.exp (α * Δ) ≤ ε' * (α - β))
    (hcs_margin : ∀ i : Fin d,
      ε * a i i * p i + ∑ r ∈ Finset.univ.erase i, a' i r * p r +
        ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b' i r * p r ≤ -ε' * β * p i)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)} {F : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hF0 : ∀ i : Fin d, ∫ ω, ((F 0 ω).ofLp i) ^ 2 ∂P ≤ K₁ * ε' * p i)
    (hF_step : ∀ (k : ℕ) (i : Fin d), ∫ ω, ((F (k + 1) ω).ofLp i) ^ 2 ∂P ≤
      (1 - C * Δ) * ∫ ω, ((F k ω).ofLp i) ^ 2 ∂P +
        Δ * ∑ r ∈ Finset.univ.erase i, a' i r * ∫ ω, ((X (k : ℤ) ω).ofLp r) ^ 2 ∂P +
        Δ * ∑ r : Fin d, b' i r * ∫ ω, ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2 ∂P)
    (hX_nonpos : ∀ {k : ℤ}, -(mBar : ℤ) ≤ k → k ≤ 0 → ∀ i : Fin d,
      ∫ ω, ((X k ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (k : ℝ) * Δ))
    {n : ℕ} (hX_le : ∀ m ≤ n, ∀ i : Fin d,
      ∫ ω, ((X (m : ℤ) ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (m : ℝ) * Δ)) (i : Fin d) :
    ∫ ω, ((F (n + 1) ω).ofLp i) ^ 2 ∂P ≤ K₁ * ε' * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
  let M (l : ℕ) : ℝ := ∫ ω, ((F l ω).ofLp i) ^ 2 ∂P
  let u (l : ℕ) : ℝ := Real.exp (α * (l : ℝ) * Δ) * M l
  have hR_le : 1 - C * Δ ≤ Real.exp (-α * Δ) := by
    have hαCΔ : α * Δ ≤ C * Δ := mul_le_mul_of_nonneg_right hαC.le hΔ_pos.le
    linarith [Real.add_one_le_exp (-α * Δ)]
  have hstep_diff (l : ℕ) (hl : l ≤ n) :
      u (l + 1) - u l ≤ K₁ * p i * ε' * (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) -
        Real.exp ((α - β) * (l : ℝ) * Δ)) := by
    let j := delayGridIdx τf Δ (l : ℤ)
    obtain ⟨hj_lo, _⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq l
    have hj_exp : Real.exp (-β * (j : ℝ) * Δ) ≤
        Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ) := by
      have hfl : (l : ℝ) - (j : ℝ) = (Int.floor (τf (gridTime Δ l) / Δ) : ℝ) := by
        dsimp [j]; rw [delayGridIdx_apply, Int.toNat_natCast]; push_cast; ring
      have hτ_bd : ((l : ℝ) - (j : ℝ)) * Δ ≤ (τ : ℝ) := by
        rw [hfl]
        exact ((mul_le_mul_of_nonneg_right (Int.floor_le _) hΔ_pos.le).trans_eq
          (div_mul_cancel₀ _ hΔ_pos.ne')).trans ((boundedDelay_iff.mp hτf).2 _).2
      have hmul : β * (((l : ℝ) - (j : ℝ)) * Δ) ≤ β * (τ : ℝ) :=
        mul_le_mul_of_nonneg_left hτ_bd hβ_nn
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hXj (r : Fin d) : ∫ ω, ((X j ω).ofLp r) ^ 2 ∂P ≤
        K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ)) := by
      have hj_raw : ∫ ω, ((X j ω).ofLp r) ^ 2 ∂P ≤ K₁ * p r * Real.exp (-β * (j : ℝ) * Δ) := by
        by_cases hj0 : j ≤ 0
        · exact hX_nonpos hj_lo hj0 r
        · have hj_eq : (j.toNat : ℤ) = j := by omega
          have hj_real : (j.toNat : ℝ) = (j : ℝ) := by exact_mod_cast hj_eq
          have hj_le_l : j.toNat ≤ n := by
            have := (delayGridIdx_bounds hτf hΔ_pos hτ_eq l).2; omega
          simpa [hj_eq, hj_real] using hX_le j.toNat hj_le_l r
      exact hj_raw.trans (mul_le_mul_of_nonneg_left hj_exp (mul_nonneg hK₁_pos.le (hp_pos r).le))
    have h1 : M (l + 1) - Real.exp (-α * Δ) * M l ≤
        Δ * ∑ r ∈ Finset.univ.erase i, a' i r * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) +
          Δ * ∑ r : Fin d, b' i r *
            (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) := by
      have h_ab := add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ.erase i) fun r hr ↦
          mul_le_mul_of_nonneg_left (hX_le l hl r)
            (ha'_nn i r (Finset.mem_erase.mp hr).1.symm)) hΔ_pos.le)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun r _ ↦
          mul_le_mul_of_nonneg_left (hXj r) (hb'_nn i r)) hΔ_pos.le)
      have hRC : (1 - C * Δ) * M l ≤ Real.exp (-α * Δ) * M l :=
        mul_le_mul_of_nonneg_right hR_le (integral_nonneg fun _ ↦ sq_nonneg _)
      have hstep := hF_step l i
      dsimp only [M] at hstep ⊢
      linarith
    have hmargin : ∑ r ∈ Finset.univ.erase i, a' i r * p r +
        ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b' i r * p r ≤ (-ε' * β - ε * a i i) * p i := by
      linarith [hcs_margin i]
    have hrew : Δ * ∑ r ∈ Finset.univ.erase i, a' i r * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) +
          Δ * ∑ r : Fin d, b' i r *
            (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) =
        Δ * K₁ * Real.exp (-β * (l : ℝ) * Δ) * (∑ r ∈ Finset.univ.erase i, a' i r * p r +
          ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b' i r * p r) := by
      have s1 : ∑ r ∈ Finset.univ.erase i, a' i r * (K₁ * p r * Real.exp (-β * (l : ℝ) * Δ)) =
          K₁ * Real.exp (-β * (l : ℝ) * Δ) * ∑ r ∈ Finset.univ.erase i, a' i r * p r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have s2 : ∑ r : Fin d, b' i r *
            (K₁ * p r * (Real.exp (β * (τ : ℝ)) * Real.exp (-β * (l : ℝ) * Δ))) =
          K₁ * Real.exp (-β * (l : ℝ) * Δ) *
            ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b' i r * p r := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [s1, s2]; ring
    have hu_eq : u (l + 1) - u l =
        Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * (M (l + 1) - Real.exp (-α * Δ) * M l) := by
      have h_e : Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-α * Δ) =
          Real.exp (α * (l : ℝ) * Δ) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      dsimp [u]; rw [mul_sub, ← mul_assoc, h_e]
    have hexp_a : Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ) =
        Real.exp (α * Δ) * Real.exp ((α - β) * (l : ℝ) * Δ) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hexp_b : (α - β) * Δ ≤ Real.exp ((α - β) * Δ) - 1 := by
      linarith [Real.add_one_le_exp ((α - β) * Δ)]
    have hexp_c : Real.exp ((α - β) * (l : ℝ) * Δ) * (Real.exp ((α - β) * Δ) - 1) =
        Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) - Real.exp ((α - β) * (l : ℝ) * Δ) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; push_cast; ring
    have hKpi_nn : 0 ≤ K₁ * p i := mul_nonneg hK₁_pos.le (hp_pos i).le
    calc u (l + 1) - u l
        ≤ Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * (Δ * K₁ * Real.exp (-β * (l : ℝ) * Δ) *
            ((-ε' * β - ε * a i i) * p i)) := by
          rw [hu_eq]; exact mul_le_mul_of_nonneg_left (h1.trans (hrew.le.trans
            (mul_le_mul_of_nonneg_left hmargin (by positivity)))) (Real.exp_pos _).le
      _ = K₁ * p i * Δ * Real.exp ((α - β) * (l : ℝ) * Δ) *
            ((-ε' * β - ε * a i i) * Real.exp (α * Δ)) := by
          calc _ = Δ * K₁ * (Real.exp (α * ((l + 1 : ℕ) : ℝ) * Δ) * Real.exp (-β * (l : ℝ) * Δ)) *
                  ((-ε' * β - ε * a i i) * p i) := by ring
            _ = _ := by rw [hexp_a]; ring
      _ ≤ K₁ * p i * Δ * Real.exp ((α - β) * (l : ℝ) * Δ) * (ε' * (α - β)) :=
          mul_le_mul_of_nonneg_left (hstep_exp i)
            (mul_nonneg (mul_nonneg hKpi_nn hΔ_pos.le) (Real.exp_pos _).le)
      _ = K₁ * p i * ε' * Real.exp ((α - β) * (l : ℝ) * Δ) * ((α - β) * Δ) := by ring
      _ ≤ K₁ * p i * ε' * Real.exp ((α - β) * (l : ℝ) * Δ) * (Real.exp ((α - β) * Δ) - 1) :=
          mul_le_mul_of_nonneg_left hexp_b
            (mul_nonneg (mul_nonneg hKpi_nn hε'_pos.le) (Real.exp_pos _).le)
      _ = _ := by rw [mul_assoc (K₁ * p i * ε'), hexp_c]
  have hsum_tele : u (n + 1) - u 0 ≤
      K₁ * p i * ε' * (Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) - 1) := by
    have hl : u (n + 1) - u 0 = ∑ l ∈ Finset.range (n + 1), (u (l + 1) - u l) := by
      simpa using (Finset.sum_range_sub u (n + 1)).symm
    have hr : K₁ * p i * ε' * (Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) - 1) =
        ∑ l ∈ Finset.range (n + 1), K₁ * p i * ε' *
          (Real.exp ((α - β) * ((l + 1 : ℕ) : ℝ) * Δ) - Real.exp ((α - β) * (l : ℝ) * Δ)) := by
      rw [← Finset.mul_sum,
        Finset.sum_range_sub (fun l ↦ Real.exp ((α - β) * (l : ℝ) * Δ)) (n + 1)]; simp
    rw [hl, hr]
    exact Finset.sum_le_sum fun l hl' ↦
      hstep_diff l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl'))
  have hu0 : u 0 ≤ K₁ * p i * ε' := by
    dsimp [u, M]
    simpa [mul_zero, zero_mul, Real.exp_zero, one_mul] using (hF0 i).trans_eq (by ring)
  have hu_succ : u (n + 1) ≤ K₁ * p i * ε' * Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ) := by
    linarith
  have hepos : 0 < Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) := Real.exp_pos _
  calc ∫ ω, ((F (n + 1) ω).ofLp i) ^ 2 ∂P
      = u (n + 1) / Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) := by
        dsimp [u, M]; field_simp [hepos.ne']
    _ ≤ (K₁ * p i * ε' * Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ)) /
          Real.exp (α * ((n + 1 : ℕ) : ℝ) * Δ) := div_le_div_of_nonneg_right hu_succ hepos.le
    _ = K₁ * ε' * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
        rw [mul_div_assoc, ← Real.exp_sub]
        have hexp : Real.exp ((α - β) * ((n + 1 : ℕ) : ℝ) * Δ - α * ((n + 1 : ℕ) : ℝ) * Δ) =
            Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by congr 1; push_cast; ring
        rw [hexp]; ring

private lemma thetaEuler_X_succ_S_le {d m : ℕ} [NeZero d] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    (ha_neg : ∀ i, a i i < 0) {p : Fin d → ℝ} (hp_pos : ∀ i, 0 < p i)
    {θ Δ ε' β K₁ : ℝ} (hθ_nn : 0 ≤ θ) (hΔ_pos : 0 < Δ)
    {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    (hε'_pos : 0 < ε') (hβ_pos : 0 < β) (hK₁_pos : 0 < K₁)
    (hrecovery_Δ : (d : ℝ) * ε' + θ * Δ *
      ((∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i) +
        Real.exp (β * (τ : ℝ)) * (∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i)) ≤ 1)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X)
    (hX_lp : ∀ k : ℕ, MemLp (X (k : ℤ)) 2 P)
    (hX_nonpos : ∀ {k : ℤ}, -(mBar : ℤ) ≤ k → k ≤ 0 → ∀ i : Fin d,
      ∫ ω, ((X k ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (k : ℝ) * Δ))
    {n : ℕ} (hX_le : ∀ m ≤ n, ∀ i : Fin d,
      ∫ ω, ((X (m : ℤ) ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (m : ℝ) * Δ))
    (hFn1_sm : StronglyMeasurable[ℱ (gridTime Δ (n + 1))] (thetaEulerAux τf f θ Δ X (n + 1)))
    (hFn1_lp : MemLp (thetaEulerAux τf f θ Δ X (n + 1)) 2 P)
    (hFn1_bd : ∀ i : Fin d, ∫ ω, ((thetaEulerAux τf f θ Δ X (n + 1) ω).ofLp i) ^ 2 ∂P ≤
      K₁ * ε' * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) (i : Fin d) :
    ∫ ω, ((X ((n + 1 : ℕ) : ℤ) ω).ofLp i) ^ 2 ∂P ≤
      K₁ * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
  obtain ⟨ha_nn, hb_nn, _⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  let F := thetaEulerAux τf f θ Δ X
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  have hCa_nn : 0 ≤ C_a := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r hr ↦
    div_nonneg (mul_nonneg (ha_nn i r (Finset.mem_erase.mp hr).1.symm) (hp_pos r).le) (hp_pos i).le
  have hCb_nn : 0 ≤ C_b := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun r _ ↦
    div_nonneg (mul_nonneg (hb_nn i r) (hp_pos r).le) (hp_pos i).le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast NeZero.pos d
  have hexp1 : 1 ≤ Real.exp (β * (τ : ℝ)) := Real.one_le_exp (mul_nonneg hβ_pos.le τ.coe_nonneg)
  have hCb_exp : θ * Δ * C_b ≤ θ * Δ * Real.exp (β * (τ : ℝ)) * C_b := by
    calc θ * Δ * C_b = θ * Δ * 1 * C_b := by ring
      _ ≤ θ * Δ * Real.exp (β * (τ : ℝ)) * C_b := by gcongr
  have h1Ca_pos : 0 < 1 - θ * Δ * C_a := by
    have h1 : 0 ≤ θ * Δ * Real.exp (β * (τ : ℝ)) * C_b := by positivity
    dsimp [C_a, C_b] at hrecovery_Δ ⊢
    nlinarith [mul_pos hd_pos hε'_pos]
  let S := fun v : EuclideanSpace ℝ (Fin d) ↦ ∑ r : Fin d, (v.ofLp r) ^ 2 / p r
  let j' := delayGridIdx τf Δ ((n + 1 : ℕ) : ℤ)
  have hF_eq (ω : Ω) : F (n + 1) ω =
      X ((n + 1 : ℕ) : ℤ) ω - (θ * Δ) • f (X ((n + 1 : ℕ) : ℤ) ω) (X j' ω) := by
    simp [F, thetaEulerAux_apply, j']
  have hX_sm := (isThetaEulerScheme_iff.mp hX).1
  have hS_int (Z : Ω → EuclideanSpace ℝ (Fin d))
      (hZ_int : ∀ r : Fin d, Integrable (fun ω ↦ ((Z ω).ofLp r) ^ 2) P) :
      Integrable (fun ω ↦ S (Z ω)) P ∧
        ∫ ω, S (Z ω) ∂P = ∑ r : Fin d, (∫ ω, ((Z ω).ofLp r) ^ 2 ∂P) / p r := by
    have h1 : ∀ r : Fin d, Integrable (fun ω ↦ ((Z ω).ofLp r) ^ 2 / p r) P :=
      fun r ↦ (hZ_int r).div_const (p r)
    refine ⟨integrable_finsetSum Finset.univ fun r _ ↦ h1 r, ?_⟩
    rw [integral_finsetSum Finset.univ fun r _ ↦ h1 r]
    exact Finset.sum_congr rfl fun r _ ↦ integral_div (p r) _
  obtain ⟨hSX_int, hSX_eq⟩ := hS_int (X ((n + 1 : ℕ) : ℤ)) fun r ↦
    (coord_memLp_of_memLp (ℱ.le _) (hX_sm (n + 1)) (hX_lp (n + 1)) r).integrable_sq
  obtain ⟨hSF_int, hSF_eq⟩ := hS_int (F (n + 1)) fun r ↦
    (coord_memLp_of_memLp (ℱ.le _) hFn1_sm hFn1_lp r).integrable_sq
  have hESF : ∫ ω, S (F (n + 1) ω) ∂P ≤
      (d : ℝ) * ε' * K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
    rw [hSF_eq]
    calc ∑ r : Fin d, (∫ ω, ((F (n + 1) ω).ofLp r) ^ 2 ∂P) / p r
        ≤ ∑ r : Fin d, (K₁ * ε' * p r * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) / p r :=
          Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_right (hFn1_bd r) (hp_pos r).le
      _ = ∑ _r : Fin d, K₁ * ε' * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) :=
          Finset.sum_congr rfl fun r _ ↦ by have hpr := (hp_pos r).ne'; field_simp [hpr]
      _ = (d : ℝ) * ε' * K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hESX : ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P ≤
      K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
    obtain ⟨hj'_lo, hj'_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq (n + 1)
    by_cases hj'n : j' ≤ (n : ℤ)
    · have hXj : StronglyMeasurable[ℱ (gridTime Δ n)] (X j') ∧ MemLp (X j') 2 P := by
        by_cases hj0 : j' ≤ 0
        · obtain ⟨hsm0, hlp0, _⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj'_lo hj0
          exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
        · have hj_eq : (j'.toNat : ℤ) = j' := by omega
          have hle_t : gridTime Δ j'.toNat ≤ gridTime Δ n := by
            rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j'.toNat ≤ n)) hΔ_pos.le
          rw [← hj_eq]
          exact ⟨(hX_sm j'.toNat).mono (ℱ.mono hle_t), hX_lp j'.toNat⟩
      have hXj_sq (r : Fin d) : Integrable (fun ω ↦ ((X j' ω).ofLp r) ^ 2) P :=
        (coord_memLp_of_memLp (ℱ.le _) hXj.1 hXj.2 r).integrable_sq
      have hpt (ω : Ω) : (1 - θ * Δ * C_a) * S (X ((n + 1 : ℕ) : ℤ) ω) ≤ S (F (n + 1) ω) +
          θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
            (b i r * p r / p i) * (((X j' ω).ofLp r) ^ 2 / p r) := by
        have h := (thetaEuler_X_coord_bound h22 ha_neg hp_pos hθ_nn hΔ_pos
          (X ((n + 1 : ℕ) : ℤ) ω) (X j' ω)).1
        simpa only [← hF_eq ω] using h
      have hR_int : Integrable (fun ω ↦ S (F (n + 1) ω) + θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
          (b i r * p r / p i) * (((X j' ω).ofLp r) ^ 2 / p r)) P :=
        hSF_int.add ((integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun r _ ↦
            ((hXj_sq r).div_const (p r)).const_mul _).const_mul _)
      have hmono := integral_mono (hSX_int.const_mul _) hR_int hpt
      have hL_eq : ∫ ω, (1 - θ * Δ * C_a) * S (X ((n + 1 : ℕ) : ℤ) ω) ∂P =
          (1 - θ * Δ * C_a) * ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P := integral_const_mul _ _
      have hR_eq : ∫ ω, (S (F (n + 1) ω) + θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
            (b i r * p r / p i) * (((X j' ω).ofLp r) ^ 2 / p r)) ∂P =
          ∫ ω, S (F (n + 1) ω) ∂P + θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
            (b i r * p r / p i) * ((∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P) / p r) := by
        rw [integral_add hSF_int ((integrable_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦
              ((hXj_sq r).div_const (p r)).const_mul _).const_mul _),
          integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
            integrable_finsetSum Finset.univ fun r _ ↦
              ((hXj_sq r).div_const (p r)).const_mul _]
        congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun r _ ↦ ((hXj_sq r).div_const (p r)).const_mul _]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, integral_div (p r)]
      have hj'_exp : Real.exp (-β * (j' : ℝ) * Δ) ≤
          Real.exp (β * (τ : ℝ)) * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
        have hfl : ((n + 1 : ℕ) : ℝ) - (j' : ℝ) =
            (Int.floor (τf (gridTime Δ (n + 1)) / Δ) : ℝ) := by
          dsimp [j']; rw [delayGridIdx_apply]; push_cast; simp
        have hτ_bd : (((n + 1 : ℕ) : ℝ) - (j' : ℝ)) * Δ ≤ (τ : ℝ) := by
          rw [hfl]
          exact ((mul_le_mul_of_nonneg_right (Int.floor_le _) hΔ_pos.le).trans_eq
            (div_mul_cancel₀ _ hΔ_pos.ne')).trans ((boundedDelay_iff.mp hτf).2 _).2
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
      have hXj_bd (r : Fin d) : (∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P) / p r ≤
          K₁ * Real.exp (β * (τ : ℝ)) * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by
        have hraw : ∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P ≤ K₁ * p r * Real.exp (-β * (j' : ℝ) * Δ) := by
          by_cases hj0 : j' ≤ 0
          · exact hX_nonpos hj'_lo hj0 r
          · have hj_eq : (j'.toNat : ℤ) = j' := by omega
            have hj_real : (j'.toNat : ℝ) = (j' : ℝ) := by exact_mod_cast hj_eq
            simpa [hj_eq, hj_real] using hX_le j'.toNat (by omega) r
        have h1 : ∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P ≤
            p r * (K₁ * Real.exp (β * (τ : ℝ)) * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) :=
          hraw.trans (by nlinarith [mul_nonneg hK₁_pos.le (hp_pos r).le, hj'_exp])
        exact (div_le_iff₀ (hp_pos r)).mpr (h1.trans_eq (by ring))
      have hb_sum : θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
            (b i r * p r / p i) * ((∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P) / p r) ≤
          θ * Δ * C_b * (K₁ * Real.exp (β * (τ : ℝ)) * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) := by
        have hsum : ∑ i : Fin d, ∑ r : Fin d,
              (b i r * p r / p i) * ((∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P) / p r) ≤
            C_b * (K₁ * Real.exp (β * (τ : ℝ)) * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) := by
          dsimp [C_b]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hXj_bd r)
            (div_nonneg (mul_nonneg (hb_nn i r) (hp_pos r).le) (hp_pos i).le)
        nlinarith [mul_nonneg hθ_nn hΔ_pos.le]
      have hcoef : (d : ℝ) * ε' + θ * Δ * C_b * Real.exp (β * (τ : ℝ)) ≤ 1 - θ * Δ * C_a := by
        dsimp [C_a, C_b] at hrecovery_Δ ⊢; linarith
      have hfinal : (1 - θ * Δ * C_a) * ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P ≤
          (1 - θ * Δ * C_a) * (K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) := by
        calc (1 - θ * Δ * C_a) * ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P
            ≤ ∫ ω, S (F (n + 1) ω) ∂P + θ * Δ * ∑ i : Fin d, ∑ r : Fin d,
                (b i r * p r / p i) * ((∫ ω, ((X j' ω).ofLp r) ^ 2 ∂P) / p r) := by
              rw [← hL_eq, ← hR_eq]; exact hmono
          _ ≤ ((d : ℝ) * ε' + θ * Δ * C_b * Real.exp (β * (τ : ℝ))) *
                (K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hK₁_pos.le (Real.exp_pos _).le)
      exact le_of_mul_le_mul_left hfinal h1Ca_pos
    · have hj'_eq : j' = ((n + 1 : ℕ) : ℤ) := by
        change j' ≤ (n : ℤ) + 1 at hj'_hi; omega
      have hc_pos : 0 < 1 - θ * Δ * (C_a + C_b) := by
        dsimp [C_a, C_b] at hrecovery_Δ hCb_exp ⊢; nlinarith [mul_pos hd_pos hε'_pos]
      have hpt (ω : Ω) : (1 - θ * Δ * (C_a + C_b)) * S (X ((n + 1 : ℕ) : ℤ) ω) ≤
        S (F (n + 1) ω) := by
        have h := (thetaEuler_X_coord_bound h22 ha_neg hp_pos hθ_nn hΔ_pos
          (X ((n + 1 : ℕ) : ℤ) ω) (X j' ω)).2
        rw [← hF_eq ω, hj'_eq] at h; linarith
      have hmono := integral_mono (hSX_int.const_mul _) hSF_int hpt
      rw [integral_const_mul] at hmono
      have hcoef : (d : ℝ) * ε' ≤ 1 - θ * Δ * (C_a + C_b) := by
        dsimp [C_a, C_b] at hrecovery_Δ hCb_exp ⊢; linarith
      have hfinal : (1 - θ * Δ * (C_a + C_b)) * ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P ≤
          (1 - θ * Δ * (C_a + C_b)) * (K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) :=
        calc (1 - θ * Δ * (C_a + C_b)) * ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P
            ≤ ∫ ω, S (F (n + 1) ω) ∂P := hmono
          _ ≤ (d : ℝ) * ε' * (K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) := by
              linarith [hESF]
          _ ≤ (1 - θ * Δ * (C_a + C_b)) * (K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ)) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg hK₁_pos.le (Real.exp_pos _).le)
      exact le_of_mul_le_mul_left hfinal hc_pos
  have hterm_le : (∫ ω, ((X ((n + 1 : ℕ) : ℤ) ω).ofLp i) ^ 2 ∂P) / p i ≤
      ∫ ω, S (X ((n + 1 : ℕ) : ℤ) ω) ∂P := by
    rw [hSX_eq]
    exact Finset.single_le_sum (f := fun r ↦ (∫ ω, ((X ((n + 1 : ℕ) : ℤ) ω).ofLp r) ^ 2 ∂P) / p r)
      (fun r _ ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (hp_pos r).le) (Finset.mem_univ i)
  have hres := (div_le_iff₀ (hp_pos i)).mp (hterm_le.trans hESX)
  calc ∫ ω, ((X ((n + 1 : ℕ) : ℤ) ω).ofLp i) ^ 2 ∂P
      ≤ K₁ * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) * p i := hres
    _ = K₁ * p i * Real.exp (-β * ((n + 1 : ℕ) : ℝ) * Δ) := by ring

theorem thetaEuler_mses_of_step_bound {d m : ℕ} [NeZero d] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : Fin m → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {a b : Fin d → Fin d → ℝ}
    (h22 : ComponentwiseKhasminskiiMatrix f g a b) (ha_neg : ∀ i, a i i < 0)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p)
    {a' b' : Fin d → Fin d → ℝ} (ha'_nn : ∀ i r, i ≠ r → 0 ≤ a' i r)
    (hb'_nn : ∀ i r, 0 ≤ b' i r) {θ Δ : ℝ} (hθ_nn : 0 ≤ θ) (hΔ_pos : 0 < Δ)
    {mBar : ℕ} (hτ_eq : (τ : ℝ) = (mBar : ℝ) * Δ)
    {X : ℤ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X)
    {ε' α C β : ℝ} (hε'_pos : 0 < ε') (hαC : α < C) (hβ_pos : 0 < β)
    (hstep_exp : ∀ i : Fin d, (-ε' * β - ε * a i i) * Real.exp (α * Δ) ≤ ε' * (α - β))
    (hcs_margin : ∀ i : Fin d,
      ε * a i i * p i + ∑ r ∈ Finset.univ.erase i, a' i r * p r +
        ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b' i r * p r ≤ -ε' * β * p i)
    (hrecovery_Δ : (d : ℝ) * ε' + θ * Δ *
      ((∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i) +
        Real.exp (β * (τ : ℝ)) * (∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i)) ≤ 1)
    (hX_lp : ∀ k : ℕ, MemLp (X (k : ℤ)) 2 P)
    (hf_lp : ∀ k : ℕ, MemLp (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) 2 P)
    (hstep_pt : ∀ (k : ℕ) (i : Fin d) (ω : Ω),
      let f_k := f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      let g_k := g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      2 * (X (k : ℤ) ω).ofLp i * f_k.ofLp i + ∑ l : Fin m, ((g_k l).ofLp i) ^ 2 +
          (1 - 2 * θ) * Δ * (f_k.ofLp i) ^ 2 ≤
        -C * ((thetaEulerAux τf f θ Δ X k ω).ofLp i) ^ 2 +
          ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          ∑ r : Fin d, b' i r * ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2) :
    IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X := by
  have := hB.isProbabilityMeasure
  obtain ⟨_, _, _, hp_pos, _⟩ := conditionChangshu3_iff.mp hcs3
  let F := thetaEulerAux τf f θ Δ X
  have hF_props := fun k ↦ thetaEuler_F_step_integral_le hB hτf hξ h21 h22 hΔ_pos hτ_eq hX hX_lp
    hf_lp hstep_pt k
  let p_min := Finset.univ.inf' Finset.univ_nonempty p
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  let K₁ : ℝ := max (max (∫ ω, ‖ξ ω‖ ^ 2 ∂P) ((∫ ω, ‖F 0 ω‖ ^ 2 ∂P) / ε')) 1 / p_min
  have hK₁_pos : 0 < K₁ := by positivity
  have hF0_bd (i : Fin d) : ∫ ω, ((F 0 ω).ofLp i) ^ 2 ∂P ≤ K₁ * ε' * p i := by
    have hpt (ω : Ω) : ((F 0 ω).ofLp i) ^ 2 ≤ ‖F 0 ω‖ ^ 2 := by
      have h1 : |(F 0 ω).ofLp i| ≤ ‖F 0 ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F 0 ω) i
      simpa [sq_abs] using sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _)])
    have hint := integral_mono (coord_memLp_of_memLp (ℱ.le _) (hF_props 0).1
      (hF_props 0).2.1 i).integrable_sq ((hF_props 0).2.1.integrable_norm_pow (by norm_num)) hpt
    have hKm : max (max (∫ ω, ‖ξ ω‖ ^ 2 ∂P) ((∫ ω, ‖F 0 ω‖ ^ 2 ∂P) / ε')) 1 = K₁ * p_min := by
      dsimp [K₁]; field_simp [hp_min_pos.ne']
    have hKp : ∫ ω, ‖F 0 ω‖ ^ 2 ∂P ≤ K₁ * ε' * p_min :=
      ((div_le_iff₀ hε'_pos).mp ((le_max_right _ _).trans ((le_max_left _ 1).trans
        hKm.le))).trans_eq (by ring)
    exact hint.trans (hKp.trans (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ i))
      (mul_nonneg hK₁_pos.le hε'_pos.le)))
  have h_nonpos {k : ℤ} (hlo : -(mBar : ℤ) ≤ k) (hhi : k ≤ 0) (i : Fin d) :
      ∫ ω, ((X k ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (k : ℝ) * Δ) := by
    obtain ⟨hsmk, hlpk, hnormk⟩ := thetaEuler_nonpos_props (P := P) hξ hX hlo hhi
    have hpt (ω : Ω) : ((X k ω).ofLp i) ^ 2 ≤ ‖ξ ω‖ ^ 2 := by
      have h1 : |(X k ω).ofLp i| ≤ ‖X k ω‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (X k ω) i
      simpa [sq_abs] using sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _)]; exact h1.trans (hnormk ω))
    have hint := integral_mono (coord_memLp_of_memLp (ℱ.le _) hsmk hlpk i).integrable_sq
      (hξ.memLp.integrable_norm_pow (by norm_num)) hpt
    have hKm : max (max (∫ ω, ‖ξ ω‖ ^ 2 ∂P) ((∫ ω, ‖F 0 ω‖ ^ 2 ∂P) / ε')) 1 = K₁ * p_min := by
      dsimp [K₁]; field_simp [hp_min_pos.ne']
    have hKp : ∫ ω, ‖ξ ω‖ ^ 2 ∂P ≤ K₁ * p i :=
      (le_max_left _ _).trans ((le_max_left _ 1).trans (hKm.le.trans
        (mul_le_mul_of_nonneg_left (Finset.inf'_le p (Finset.mem_univ i)) hK₁_pos.le)))
    have hexp : 1 ≤ Real.exp (-β * (k : ℝ) * Δ) := Real.one_le_exp_iff.mpr (by
      have hkn : 0 ≤ -(k : ℝ) := neg_nonneg.mpr (by exact_mod_cast hhi)
      exact (mul_nonneg hkn (mul_nonneg hβ_pos.le hΔ_pos.le)).trans_eq (by ring))
    exact (hint.trans hKp).trans (le_mul_of_one_le_right (mul_nonneg hK₁_pos.le (hp_pos i).le) hexp)
  have h_ind : ∀ n : ℕ, ∀ i : Fin d,
      ∫ ω, ((X (n : ℤ) ω).ofLp i) ^ 2 ∂P ≤ K₁ * p i * Real.exp (-β * (n : ℝ) * Δ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => intro i; simpa using h_nonpos (by omega) le_rfl i
      | succ n =>
        have hF_bd := thetaEuler_F_exp_ind hτf hp_pos ha'_nn hb'_nn hΔ_pos hτ_eq hε'_pos hαC
          hβ_pos.le hK₁_pos hstep_exp hcs_margin hF0_bd (fun l ↦ (hF_props l).2.2) h_nonpos
          (fun m hm ↦ ih m (Nat.lt_succ_of_le hm))
        exact fun i ↦ thetaEuler_X_succ_S_le hτf hξ h22 ha_neg hp_pos hθ_nn hΔ_pos hτ_eq hε'_pos
          hβ_pos hK₁_pos hrecovery_Δ hX hX_lp h_nonpos (fun m hm ↦ ih m (Nat.lt_succ_of_le hm))
          (hF_props (n + 1)).1 (hF_props (n + 1)).2.1 hF_bd i
  have hmses : IsDiscreteMSES P Δ β X := by
    let C_mses : ℝ := K₁ * ∑ i : Fin d, p i
    refine isDiscreteMSES_iff.mpr ⟨hβ_pos, fun n ↦ (hX_lp n).integrable_norm_pow (by norm_num),
      C_mses, mul_pos hK₁_pos (Finset.sum_pos (fun i _ ↦ hp_pos i) Finset.univ_nonempty),
      fun n ↦ ?_⟩
    have hnorm_eq :
        ∫ ω, ‖X (n : ℤ) ω‖ ^ 2 ∂P = ∑ i : Fin d, ∫ ω, ((X (n : ℤ) ω).ofLp i) ^ 2 ∂P := by
      simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
      exact integral_finsetSum Finset.univ fun i _ ↦
        (coord_memLp_of_memLp (ℱ.le _) ((isThetaEulerScheme_iff.mp hX).1 n)
          (hX_lp n) i).integrable_sq
    rw [hnorm_eq]
    exact (Finset.sum_le_sum fun i _ ↦ h_ind n i).trans_eq (by
      rw [← Finset.sum_mul]; congr 1; dsimp [C_mses]; rw [Finset.mul_sum])
  exact ⟨hmses, isDiscreteASES_of_isDiscreteMSES hΔ_pos hmses⟩

end SharedThetaStability

end Papers.arxiv_2306_12116

end
end
