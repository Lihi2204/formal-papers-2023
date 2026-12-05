module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.Convergence
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Asymptotic Tracking and Operation-Count Thresholds (Theorems 3--4 and Corollary 1)

Unrolled recurrence `aSeq_unroll`, asymptotic tracking error bound (Theorem 3), and finite- and
infinite-horizon operation-count thresholds (Theorem 4 and Corollary 1) for Algorithm 1
(`arXiv:2312.00646v1`, Section 5 and Appendix C).

## Main declarations

- `FeedbackProblem.aSeq_unroll`: closed-form expansion of $a_\ell \rho_\ell^{r_\ell - 1}$
  (`5-Convergence.tex:317, 385`).
- `theorem3_asymptotic_tracking`: **Theorem 3** (`5-Convergence.tex:298-313`).
- `theorem4_finite_horizon_operations`: **Theorem 4** (`5-Convergence.tex:365-381`).
- `corollary1_infinite_horizon_operations`: **Corollary 1** (`5-Convergence.tex:409-419`).

## Source correspondence

- `5-Convergence.tex`
  (`arXiv:2312.00646v1`)
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Unrolled Recurrence, Theorem 3, Theorem 4, and Corollary 1 -/

section AsymptoticAndOperations

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- Exact unrolled product-sum expansion of $a_\ell \rho_\ell^{r_\ell - 1}$
(`5-Convergence.tex:317, 385`). -/
theorem FeedbackProblem.aSeq_unroll (P : FeedbackProblem N nBlock mBlock) (p LtTime Δ : ℝ)
    (σ : ℕ → ℝ) (r : ℕ → ℕ) (B : ℕ) (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) =
      P.aZeroAt p B γ * ∏ θ ∈ Finset.range (ℓ + 1), P.rhoAt p B γ θ ^ ((r θ : ℤ) - 1) +
        ∑ τ ∈ Finset.Icc 1 ℓ,
          P.VAt p LtTime Δ σ B γ τ *
            ∏ ψ ∈ Finset.Icc τ ℓ, P.rhoAt p B γ ψ ^ ((r ψ : ℤ) - 1) := by
  induction ℓ with
  | zero => simp [P.aSeq_zero]
  | succ m ih =>
    rw [P.aSeq_succ, add_mul, ih, add_mul, mul_assoc, ← Finset.prod_range_succ,
      Finset.sum_Icc_succ_top (Nat.succ_pos m), Finset.Icc_self, Finset.prod_singleton,
      Finset.sum_mul, add_assoc]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    rw [mul_assoc, ← Finset.prod_Icc_succ_top (Nat.le_succ_of_le (Finset.mem_Icc.mp hτ).2)]

/-- Uniform geometric-series upper bound on $a_\ell \rho_\ell^{r_\ell - 1}$ when all epoch
variation increments are bounded by `V` and all per-epoch contraction factors by `q ∈ (0, 1)`. -/
private lemma aSeq_mul_rho_le_geom {p LtTime Δ V q : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    {γ : ℕ → ℝ} {ℓ : ℕ} (hV : 0 ≤ V) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (ha₀ : P.aZeroAt p B γ ≤ V) (hV_le : ∀ j ≤ ℓ, P.VAt p LtTime Δ σ B γ j ≤ V)
    (hρ_nn : ∀ j ≤ ℓ, 0 ≤ P.rhoAt p B γ j ^ ((r j : ℤ) - 1))
    (hρ_le : ∀ j ≤ ℓ, P.rhoAt p B γ j ^ ((r j : ℤ) - 1) ≤ q)
    (ha_nn : ∀ j ≤ ℓ, 0 ≤ P.aSeq p LtTime Δ σ r B γ j) :
    P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) ≤
      V * q * ((1 - q ^ (ℓ + 1)) / (1 - q)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction ℓ with
  | zero =>
    rw [P.aSeq_zero, pow_one, div_self h1q.ne', mul_one]
    exact mul_le_mul ha₀ (hρ_le 0 le_rfl) (hρ_nn 0 le_rfl) hV
  | succ m ih =>
    have ihm := ih (fun j hj ↦ hV_le j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hρ_nn j (Nat.le_succ_of_le hj)) (fun j hj ↦ hρ_le j (Nat.le_succ_of_le hj))
      (fun j hj ↦ ha_nn j (Nat.le_succ_of_le hj))
    have hsum : P.aSeq p LtTime Δ σ r B γ (m + 1) ≤ V * q * ((1 - q ^ (m + 1)) / (1 - q)) + V := by
      rw [P.aSeq_succ]; exact add_le_add ihm (hV_le (m + 1) le_rfl)
    have hmul : P.aSeq p LtTime Δ σ r B γ (m + 1) * P.rhoAt p B γ (m + 1) ^ ((r (m + 1) : ℤ) - 1) ≤
        (V * q * ((1 - q ^ (m + 1)) / (1 - q)) + V) * q :=
      mul_le_mul hsum (hρ_le (m + 1) le_rfl) (hρ_nn (m + 1) le_rfl)
        (add_nonneg (mul_nonneg (mul_nonneg hV hq0) (div_nonneg (sub_nonneg.mpr
          (pow_le_one₀ hq0 hq1.le)) h1q.le)) hV)
    refine hmul.trans_eq ?_
    field_simp [h1q.ne']; ring

private lemma rho_bounds_of_gammaMaxAt {T : ℕ} {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    {γ : ℕ → ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {ℓ : ℕ} (hℓ : ℓ ≤ T) (hγ0 : 0 < γ ℓ) (hγ : γ ℓ < P.gammaMaxAt p LtTime Δ σ r B γ ℓ) :
    0 < P.rhoAt p B γ ℓ ∧ P.rhoAt p B γ ℓ < 1 := by
  have hunpack : γ ℓ < 2 / ((1 + (B : ℝ)) * P.Lx ℓ + (1 + (B : ℝ) * (N : ℝ)) * ‖P.C‖ ^ 2 * P.Ly ℓ) ∧
      γ ℓ < 1 / (2 * P.cAt p B γ ℓ) := by
    cases ℓ with
    | zero =>
      have hu := gammaMax_unpack (by simpa [P.gammaMaxAt_zero, P.gammaMaxZero_def] using hγ)
      exact ⟨hu.2.1, hu.2.2.2.2.1⟩
    | succ m =>
      have hu := gammaMax_unpack (by simpa [P.gammaMaxAt_succ] using hγ)
      exact ⟨hu.2.1, hu.2.2.2.2.1⟩
  have hc0 := P.cAt_pos hConv hC hℓ (P.DAt_pos hConv hC hℓ hunpack.1)
  exact ⟨P.rhoAt_pos hc0 hunpack.2, P.rhoAt_lt_one hγ0 hc0⟩

/-- **Theorem 3** (`\label{thm:3}`, `5-Convergence.tex:298-313`): infinite-horizon asymptotic
tracking error bound $\limsup_{\ell \to \infty} \alpha(\eta_\ell; t_\ell) \le
V_\infty \frac{\rho_\infty}{1 - \rho_\infty}$. -/
theorem theorem3_asymptotic_tracking {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    (hConv : P.HasConvexObjectivesInf p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariationInf LtTime Δ σ) (hTS : HasTimescaleSeparationInf r B)
    {sched : AsyncSchedule N} (hAsync : IsPartiallyAsynchronous sched B) {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    (hLip : ∀ ℓ : ℕ, 2 / ((B : ℝ) * (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2)) ≤ 1)
    (hγ : ∀ ℓ : ℕ, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ r B γ ℓ)
    (hr2 : ∀ ℓ : ℕ, 2 ≤ r ℓ)
    (hVbdd : BddAbove (Set.range (P.VAt p LtTime Δ σ B γ)))
    (hρ_lt_one : sSup (Set.range (P.rhoAt p B γ)) < 1) :
    let V_inf := max (P.aZeroAt p B γ) (sSup (Set.range (P.VAt p LtTime Δ σ B γ)))
    let ρ_inf := sSup (Set.range (P.rhoAt p B γ))
    Filter.limsup (fun ℓ ↦ alphaMetric P (activeEpoch r B) γ sched x₀ ℓ (eta r B ℓ))
      Filter.atTop ≤ V_inf * (ρ_inf / (1 - ρ_inf)) := by
  intro V_inf ρ_inf
  have hρ_all : ∀ ℓ : ℕ, 0 < P.rhoAt p B γ ℓ ∧ P.rhoAt p B γ ℓ < 1 := fun ℓ ↦
    rho_bounds_of_gammaMaxAt (hConv.toFinite ℓ) hC le_rfl (hγ ℓ).1 (hγ ℓ).2
  have hρbdd : BddAbove (Set.range (P.rhoAt p B γ)) :=
    ⟨1, fun _ ⟨ℓ, hℓ⟩ ↦ hℓ ▸ (hρ_all ℓ).2.le⟩
  have hρ_le_inf : ∀ ℓ : ℕ, P.rhoAt p B γ ℓ ≤ ρ_inf :=
    fun ℓ ↦ le_csSup hρbdd ⟨ℓ, rfl⟩
  have hρ_inf_pos : 0 < ρ_inf := (hρ_all 0).1.trans_le (hρ_le_inf 0)
  have hV_inf_pos : 0 < V_inf :=
    (P.aZeroAt_pos (hConv.toFinite 0) hC).trans_le (le_max_left _ _)
  have hbound : ∀ ℓ : ℕ, alphaMetric P (activeEpoch r B) γ sched x₀ ℓ (eta r B ℓ) ≤
      V_inf * (ρ_inf / (1 - ρ_inf)) := by
    intro ℓ
    have ht2 := (theorem2_time_varying_convergence (hConv.toFinite ℓ) hC (hTime.toFinite ℓ)
      (hTS.toFinite ℓ) hAsync hx₀ (fun j _ ↦ hLip j) (fun j _ ↦ hγ j) ℓ le_rfl).1
    rw [← eta_eq_etaBefore_add] at ht2
    have hρpow : ∀ j ≤ ℓ, P.rhoAt p B γ j ^ ((r j : ℤ) - 1) ≤ ρ_inf := fun j _ ↦ by
      have hsub : ((r j : ℤ) - 1) = ((r j - 1 : ℕ) : ℤ) := by have := hr2 j; omega
      rw [hsub, zpow_natCast]
      calc P.rhoAt p B γ j ^ (r j - 1) ≤ ρ_inf ^ (r j - 1) :=
            pow_le_pow_left₀ (hρ_all j).1.le (hρ_le_inf j) _
        _ ≤ ρ_inf ^ 1 := pow_le_pow_of_le_one hρ_inf_pos.le hρ_lt_one.le (by have := hr2 j; omega)
        _ = ρ_inf := pow_one _
    have hgeom := aSeq_mul_rho_le_geom (P := P) (p := p) (LtTime := LtTime) (Δ := Δ) (σ := σ)
      (r := r) (B := B) (γ := γ) (ℓ := ℓ) hV_inf_pos.le hρ_inf_pos.le hρ_lt_one (le_max_left _ _)
      (fun j _ ↦ (le_csSup hVbdd ⟨j, rfl⟩).trans (le_max_right _ _))
      (fun j _ ↦ (zpow_pos (hρ_all j).1 _).le) hρpow (fun j hj ↦ by
        have h1 := (theorem2_time_varying_convergence (hConv.toFinite ℓ) hC (hTime.toFinite ℓ)
          (hTS.toFinite ℓ) hAsync hx₀ (fun i _ ↦ hLip i) (fun i _ ↦ hγ i) j hj).1
        have hnn := alphaMetric_nonneg (hConv.toFinite ℓ) hC hx₀ hj (epochOf := activeEpoch r B)
          (γ := γ) (sched := sched) (etaBefore r B j + r j * B)
        exact nonneg_of_mul_nonneg_left (hnn.trans h1) (zpow_pos (hρ_all j).1 _))
    have hfrac : (1 - ρ_inf ^ (ℓ + 1)) / (1 - ρ_inf) ≤ 1 / (1 - ρ_inf) :=
      div_le_div_of_nonneg_right (by linarith only [pow_pos hρ_inf_pos (ℓ + 1)])
        (sub_pos.mpr hρ_lt_one).le
    calc alphaMetric P (activeEpoch r B) γ sched x₀ ℓ (eta r B ℓ)
        ≤ V_inf * ρ_inf * ((1 - ρ_inf ^ (ℓ + 1)) / (1 - ρ_inf)) := ht2.trans hgeom
      _ ≤ V_inf * ρ_inf * (1 / (1 - ρ_inf)) :=
          mul_le_mul_of_nonneg_left hfrac (mul_nonneg hV_inf_pos.le hρ_inf_pos.le)
      _ = V_inf * (ρ_inf / (1 - ρ_inf)) := by ring
  refine Filter.limsup_le_of_le ⟨0, fun a ha ↦ by
    obtain ⟨ℓ, hℓ⟩ := (Filter.eventually_map.mp ha).exists
    exact (alphaMetric_nonneg (hConv.toFinite ℓ) hC hx₀ le_rfl (eta r B ℓ)).trans hℓ⟩
    (Filter.Eventually.of_forall hbound)

/-- **Theorem 4** (`\label{thm:4}`, `5-Convergence.tex:365-381`): finite-horizon lower bound on
the constant per-epoch block count $r$ guaranteeing $\alpha(\eta_\ell; t_\ell) \le \phi$ for
every $\ell \le T$. -/
theorem theorem4_finite_horizon_operations {T : ℕ} {p LtTime Δ φ : ℝ} {σ : ℕ → ℝ}
    {r_const B : ℕ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariation T LtTime Δ σ) {sched : AsyncSchedule N}
    (hAsync : IsPartiallyAsynchronous sched B) {γ : ℕ → ℝ} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (hφ : 0 < φ) (hr2 : 2 ≤ r_const)
    (hLip : ∀ ℓ ≤ T, 2 / ((B : ℝ) * (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2)) ≤ 1)
    (hγ : ∀ ℓ ≤ T, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ (fun _ ↦ r_const) B γ ℓ)
    (hr_thresh :
      let Vmax := max (P.aZeroAt p B γ)
        ((Finset.range (T + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
          (P.VAt p LtTime Δ σ B γ))
      let rhomax :=
        (Finset.range (T + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
          (P.rhoAt p B γ)
      1 + Real.log ((Vmax * rhomax ^ ((T + 2) * (r_const - 1)) + φ) / (Vmax + φ)) /
          Real.log rhomax ≤ (r_const : ℝ)) :
    ∀ ℓ ≤ T, alphaMetric P (activeEpoch (fun _ ↦ r_const) B) γ sched x₀ ℓ
      (eta (fun _ ↦ r_const) B ℓ) ≤ φ := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  have hTS : HasTimescaleSeparation T (fun _ ↦ r_const) B :=
    (hasTimescaleSeparation_def _ _ _).mpr ⟨hB, fun _ _ ↦ by omega⟩
  have hne : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
  set Vmax := max (P.aZeroAt p B γ) ((Finset.range (T + 1)).sup' hne (P.VAt p LtTime Δ σ B γ))
  set rhomax := (Finset.range (T + 1)).sup' hne (P.rhoAt p B γ)
  have hρ_all : ∀ j ≤ T, 0 < P.rhoAt p B γ j ∧ P.rhoAt p B γ j < 1 := fun j hj ↦
    rho_bounds_of_gammaMaxAt hConv hC hj (hγ j hj).1 (hγ j hj).2
  have hρ_le : ∀ j ≤ T, P.rhoAt p B γ j ≤ rhomax := fun j hj ↦
    Finset.le_sup' (P.rhoAt p B γ) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hV_le : ∀ j ≤ T, P.VAt p LtTime Δ σ B γ j ≤ Vmax := fun j hj ↦
    (Finset.le_sup' (P.VAt p LtTime Δ σ B γ)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_max_right _ _)
  have hrhomax_pos : 0 < rhomax := (hρ_all 0 (Nat.zero_le T)).1.trans_le (hρ_le 0 (Nat.zero_le T))
  have hrhomax_lt : rhomax < 1 :=
    (Finset.sup'_lt_iff hne).mpr fun j hj ↦
      (hρ_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).2
  have hVmax_pos : 0 < Vmax := (P.aZeroAt_pos hConv hC).trans_le (le_max_left _ _)
  set q : ℝ := rhomax ^ (r_const - 1)
  have hq0 : 0 < q := pow_pos hrhomax_pos _
  have hq1 : q < 1 := pow_lt_one₀ hrhomax_pos.le hrhomax_lt (by omega)
  have hlog_neg : Real.log rhomax < 0 := Real.log_neg hrhomax_pos hrhomax_lt
  have hq_le : q ≤ (Vmax * q ^ (T + 2) + φ) / (Vmax + φ) := by
    have h1 : Real.log ((Vmax * rhomax ^ ((T + 2) * (r_const - 1)) + φ) / (Vmax + φ)) /
        Real.log rhomax ≤ ((r_const - 1 : ℕ) : ℝ) := by
      have hcast : ((r_const - 1 : ℕ) : ℝ) = (r_const : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r_const), Nat.cast_one]
      linarith only [hr_thresh, hcast]
    have h2 : ((r_const - 1 : ℕ) : ℝ) * Real.log rhomax ≤
        Real.log ((Vmax * rhomax ^ ((T + 2) * (r_const - 1)) + φ) / (Vmax + φ)) := by
      have := (mul_le_mul_of_nonpos_right h1 hlog_neg.le)
      rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
    rw [← Real.log_pow, show rhomax ^ ((T + 2) * (r_const - 1)) = q ^ (T + 2) by
      dsimp only [q]; rw [← pow_mul, mul_comm]] at h2
    exact (Real.log_le_log_iff hq0 (by positivity)).mp h2
  have hgeom_le_φ : Vmax * q * ((1 - q ^ (T + 1)) / (1 - q)) ≤ φ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < Vmax + φ)).mp hq_le
    rw [mul_div_assoc', div_le_iff₀ (sub_pos.mpr hq1)]
    rw [pow_succ'] at hmul
    linarith only [hmul]
  intro ℓ hℓ
  have ht2 := (theorem2_time_varying_convergence hConv hC hTime hTS hAsync hx₀ hLip hγ ℓ hℓ).1
  rw [← eta_eq_etaBefore_add] at ht2
  have hρpow : ∀ j ≤ ℓ, P.rhoAt p B γ j ^ ((r_const : ℤ) - 1) ≤ q := fun j hj ↦ by
    have hsub : ((r_const : ℤ) - 1) = ((r_const - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
    exact pow_le_pow_left₀ (hρ_all j (hj.trans hℓ)).1.le (hρ_le j (hj.trans hℓ)) _
  have hgeom := aSeq_mul_rho_le_geom (P := P) (p := p) (LtTime := LtTime) (Δ := Δ) (σ := σ)
    (r := fun _ ↦ r_const) (B := B) (γ := γ) (ℓ := ℓ) hVmax_pos.le hq0.le hq1 (le_max_left _ _)
    (fun j hj ↦ hV_le j (hj.trans hℓ))
    (fun j hj ↦ (zpow_pos (hρ_all j (hj.trans hℓ)).1 _).le) hρpow (fun j hj ↦ by
      have h1 := (theorem2_time_varying_convergence hConv hC hTime hTS hAsync hx₀ hLip hγ j
        (hj.trans hℓ)).1
      have hnn := alphaMetric_nonneg hConv hC hx₀ (hj.trans hℓ)
        (epochOf := activeEpoch (fun _ ↦ r_const) B) (γ := γ) (sched := sched)
        (etaBefore (fun _ ↦ r_const) B j + r_const * B)
      exact nonneg_of_mul_nonneg_left (hnn.trans h1) (zpow_pos (hρ_all j (hj.trans hℓ)).1 _))
  have hmono : (1 - q ^ (ℓ + 1)) / (1 - q) ≤ (1 - q ^ (T + 1)) / (1 - q) :=
    div_le_div_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_succ hℓ)) 1)
      (sub_pos.mpr hq1).le
  exact (ht2.trans hgeom).trans
    ((mul_le_mul_of_nonneg_left hmono (mul_nonneg hVmax_pos.le hq0.le)).trans hgeom_le_φ)

/-- **Corollary 1** (`\label{cor:1}`, `5-Convergence.tex:409-419`): infinite-horizon lower bound
on the constant per-epoch block count $r$ guaranteeing $\alpha(\eta_\ell; t_\ell) \le \phi$ for
every $\ell \ge 0$. -/
theorem corollary1_infinite_horizon_operations {p LtTime Δ φ : ℝ} {σ : ℕ → ℝ} {r_const B : ℕ}
    (hConv : P.HasConvexObjectivesInf p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariationInf LtTime Δ σ) {sched : AsyncSchedule N}
    (hAsync : IsPartiallyAsynchronous sched B) {γ : ℕ → ℝ} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (hφ : 0 < φ) (hr2 : 2 ≤ r_const)
    (hLip : ∀ ℓ : ℕ, 2 / ((B : ℝ) * (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2)) ≤ 1)
    (hγ : ∀ ℓ : ℕ, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ (fun _ ↦ r_const) B γ ℓ)
    (hVbdd : BddAbove (Set.range (P.VAt p LtTime Δ σ B γ)))
    (hρ_lt_one : sSup (Set.range (P.rhoAt p B γ)) < 1)
    (hr_thresh :
      let V_inf := max (P.aZeroAt p B γ) (sSup (Set.range (P.VAt p LtTime Δ σ B γ)))
      let ρ_inf := sSup (Set.range (P.rhoAt p B γ))
      1 + Real.log (φ / (V_inf + φ)) / Real.log ρ_inf ≤ (r_const : ℝ)) :
    ∀ ℓ : ℕ, alphaMetric P (activeEpoch (fun _ ↦ r_const) B) γ sched x₀ ℓ
      (eta (fun _ ↦ r_const) B ℓ) ≤ φ := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  have hTS : HasTimescaleSeparationInf (fun _ ↦ r_const) B :=
    (hasTimescaleSeparationInf_def _ _).mpr ⟨hB, fun _ ↦ by omega⟩
  set V_inf := max (P.aZeroAt p B γ) (sSup (Set.range (P.VAt p LtTime Δ σ B γ)))
  set ρ_inf := sSup (Set.range (P.rhoAt p B γ))
  have hρ_all : ∀ ℓ : ℕ, 0 < P.rhoAt p B γ ℓ ∧ P.rhoAt p B γ ℓ < 1 := fun ℓ ↦
    rho_bounds_of_gammaMaxAt (hConv.toFinite ℓ) hC le_rfl (hγ ℓ).1 (hγ ℓ).2
  have hρbdd : BddAbove (Set.range (P.rhoAt p B γ)) :=
    ⟨1, fun _ ⟨ℓ, hℓ⟩ ↦ hℓ ▸ (hρ_all ℓ).2.le⟩
  have hρ_le_inf : ∀ ℓ : ℕ, P.rhoAt p B γ ℓ ≤ ρ_inf := fun ℓ ↦ le_csSup hρbdd ⟨ℓ, rfl⟩
  have hρ_inf_pos : 0 < ρ_inf := (hρ_all 0).1.trans_le (hρ_le_inf 0)
  have hV_inf_pos : 0 < V_inf := (P.aZeroAt_pos (hConv.toFinite 0) hC).trans_le (le_max_left _ _)
  set q : ℝ := ρ_inf ^ (r_const - 1)
  have hq0 : 0 < q := pow_pos hρ_inf_pos _
  have hq1 : q < 1 := pow_lt_one₀ hρ_inf_pos.le hρ_lt_one (by omega)
  have hlog_neg : Real.log ρ_inf < 0 := Real.log_neg hρ_inf_pos hρ_lt_one
  have hq_le : q ≤ φ / (V_inf + φ) := by
    have h1 : Real.log (φ / (V_inf + φ)) / Real.log ρ_inf ≤ ((r_const - 1 : ℕ) : ℝ) := by
      have hcast : ((r_const - 1 : ℕ) : ℝ) = (r_const : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ r_const), Nat.cast_one]
      linarith only [hr_thresh, hcast]
    have h2 : ((r_const - 1 : ℕ) : ℝ) * Real.log ρ_inf ≤ Real.log (φ / (V_inf + φ)) := by
      have := mul_le_mul_of_nonpos_right h1 hlog_neg.le
      rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
    rw [← Real.log_pow] at h2
    exact (Real.log_le_log_iff hq0 (by positivity)).mp h2
  have hlim_le_φ : V_inf * q * (1 / (1 - q)) ≤ φ := by
    have hmul := (le_div_iff₀ (by positivity : 0 < V_inf + φ)).mp hq_le
    rw [mul_one_div, div_le_iff₀ (sub_pos.mpr hq1)]; linarith only [hmul]
  intro ℓ
  have ht2 := (theorem2_time_varying_convergence (hConv.toFinite ℓ) hC (hTime.toFinite ℓ)
    (hTS.toFinite ℓ) hAsync hx₀ (fun j _ ↦ hLip j) (fun j _ ↦ hγ j) ℓ le_rfl).1
  rw [← eta_eq_etaBefore_add] at ht2
  have hρpow : ∀ j ≤ ℓ, P.rhoAt p B γ j ^ ((r_const : ℤ) - 1) ≤ q := fun j _ ↦ by
    have hsub : ((r_const : ℤ) - 1) = ((r_const - 1 : ℕ) : ℤ) := by omega
    rw [hsub, zpow_natCast]
    exact pow_le_pow_left₀ (hρ_all j).1.le (hρ_le_inf j) _
  have hgeom := aSeq_mul_rho_le_geom (P := P) (p := p) (LtTime := LtTime) (Δ := Δ) (σ := σ)
    (r := fun _ ↦ r_const) (B := B) (γ := γ) (ℓ := ℓ) hV_inf_pos.le hq0.le hq1 (le_max_left _ _)
    (fun j _ ↦ (le_csSup hVbdd ⟨j, rfl⟩).trans (le_max_right _ _))
    (fun j _ ↦ (zpow_pos (hρ_all j).1 _).le) hρpow (fun j hj ↦ by
      have h1 := (theorem2_time_varying_convergence (hConv.toFinite ℓ) hC (hTime.toFinite ℓ)
        (hTS.toFinite ℓ) hAsync hx₀ (fun i _ ↦ hLip i) (fun i _ ↦ hγ i) j hj).1
      have hnn := alphaMetric_nonneg (hConv.toFinite ℓ) hC hx₀ hj
        (epochOf := activeEpoch (fun _ ↦ r_const) B) (γ := γ) (sched := sched)
        (etaBefore (fun _ ↦ r_const) B j + r_const * B)
      exact nonneg_of_mul_nonneg_left (hnn.trans h1) (zpow_pos (hρ_all j).1 _))
  have hfrac : (1 - q ^ (ℓ + 1)) / (1 - q) ≤ 1 / (1 - q) :=
    div_le_div_of_nonneg_right (by linarith only [pow_pos hq0 (ℓ + 1)]) (sub_pos.mpr hq1).le
  exact (ht2.trans hgeom).trans
    ((mul_le_mul_of_nonneg_left hfrac (mul_nonneg hV_inf_pos.le hq0.le)).trans hlim_le_φ)

end AsymptoticAndOperations

end Papers.arxiv_2312_00646
