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

public import Papers.arxiv_2312_00646.EpochContraction

/-!
# Static and Finite-Horizon Convergence Theorems (Theorems 1 and 2)

Static linear convergence (Theorem 1) and finite-horizon time-varying tracking (Theorem 2) for
Algorithm 1 (`arXiv:2312.00646v1`, Section 5 and Appendices B--C).

## Main declarations

- `theorem1_static_convergence_of_epochOf`, `theorem1_static_convergence`: **Theorem 1**
  (`5-Convergence.tex:67-90`).
- `theorem2_time_varying_convergence_blocks`, `theorem2_time_varying_convergence`: **Theorem 2**
  (`5-Convergence.tex:202-217`).

## Source correspondence

- `5-Convergence.tex`, `Lemmas/Thm1.tex`, `Lemmas/Thm2.tex`
  (`arXiv:2312.00646v1`)
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

section Helpers

private lemma zpow_le_zpow_sub_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (s : ℕ) :
    ρ ^ (s : ℤ) ≤ ρ ^ ((s : ℤ) - 1) := by
  calc ρ ^ (s : ℤ) = ρ ^ ((s : ℤ) - 1) * ρ := by
        rw [← zpow_add_one₀ hρ0.ne', sub_add_cancel]
    _ ≤ ρ ^ ((s : ℤ) - 1) := mul_le_of_le_one_right (zpow_pos hρ0 _).le hρ1.le

private lemma one_le_zpow_pred_of_le_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {s : ℕ}
    (hs : s ≤ 1) : (1 : ℝ) ≤ ρ ^ ((s : ℤ) - 1) := by
  interval_cases s
  · simpa using (one_le_inv₀ hρ0).mpr hρ1.le
  · simp

private lemma bZeroAt_div_aZeroAt_le {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    (P : FeedbackProblem N nBlock mBlock) {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B : ℕ} {γ : ℕ → ℝ} :
    P.bZeroAt p B γ / P.aZeroAt p B γ ≤
      P.DAt B γ 0 /
        (8 * P.EAt B 0 * (P.GAt p B 0 / P.FAt p B 0 + P.EAt B 0 / P.DAt B γ 0) *
          P.FAt p B 0) := by
  have ha0 := P.aZeroAt_pos hConv hC (p := p) (B := B) (γ := γ)
  rw [P.bZeroAt_def, bZero_def, mul_div_cancel_right₀ _ ha0.ne']

end Helpers

/-! ### Theorem 1: Static Convergence (`5-Convergence.tex:67-90`) -/

section Theorem1

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- **Theorem 1** (`\label{thm:1}`, `5-Convergence.tex:67-90`), parameterized by any epoch schedule
agreeing with epoch `0` on `[0, r₀ * B)`. -/
theorem theorem1_static_convergence_of_epochOf {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) (r₀ : ℕ)
    (hepoch : ∀ t < r₀ * B, epochOf t = 0) (hγ0 : 0 < γ 0) (hγ : γ 0 < P.gammaMaxZero p B γ) :
    alphaMetric P epochOf γ sched x₀ 0 (r₀ * B) ≤
        P.aZeroAt p B γ * P.rhoAt p B γ 0 ^ ((r₀ : ℤ) - 1) ∧
      betaMetric P epochOf γ sched x₀ B (r₀ * B) ≤
        P.bZeroAt p B γ * P.rhoAt p B γ 0 ^ ((r₀ : ℤ) - 1) ∧
      deltaMetric P epochOf γ sched x₀ B (r₀ * B) ≤
        P.dZeroAt p B γ * P.rhoAt p B γ 0 ^ ((r₀ : ℤ) - 1) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  have h0 : 0 ≤ T := Nat.zero_le T
  have hγ' : γ 0 < gammaMax N B (P.Lx 0) (P.Ly 0) ‖P.C‖ (P.DAt B γ 0) (P.EAt B 0)
      (P.FAt p B 0) (P.GAt p B 0) (P.cAt p B γ 0) (P.aZeroAt p B γ) (P.bZeroAt p B γ) := by
    rwa [← P.gammaMaxZero_def]
  obtain ⟨h1, h2, _, _, h5, _, _, h8⟩ := gammaMax_unpack hγ'
  set D := P.DAt B γ 0; set Drep := P.DAtRepaired B γ 0; set E := P.EAt B 0
  set F := P.FAt p B 0; set G := P.GAt p B 0; set c := P.cAt p B γ 0
  set ρ := P.rhoAt p B γ 0; set a₀ := P.aZeroAt p B γ; set b₀ := P.bZeroAt p B γ; set g := γ 0
  have hD0 : 0 < D := P.DAt_pos hConv hC h0 h2
  have hE0 : 0 < E := P.EAt_pos hConv hC hB h0; have hF0 : 0 < F := P.FAt_pos hConv hC h0 (B := B)
  have hc0 : 0 < c := P.cAt_pos hConv hC h0 hD0; have hρ_half : 1 / 2 < ρ := P.rhoAt_gt_half hc0 h5
  have hρ0 : 0 < ρ := P.rhoAt_pos hc0 h5; have hρ1 : ρ < 1 := P.rhoAt_lt_one hγ0 hc0
  have ha0 : 0 < a₀ := P.aZeroAt_pos hConv hC; have hb0 : 0 < b₀ := P.bZeroAt_pos hConv hC hB hD0
  have hba := bZeroAt_div_aZeroAt_le P hConv hC (p := p) (B := B) (γ := γ)
  have hα0 : alphaMetric P epochOf γ sched x₀ 0 0 ≤ a₀ :=
    (lemma12_alpha_bound hConv hC hx₀ B
      (by dsimp only [a₀]; rw [P.aZeroAt_def, aZero_def]; exact le_max_left _ _)).1
  have hβ0 : betaMetric P epochOf γ sched x₀ B 0 = 0 := betaMetric_zero ..
  have hstep1 : 1 ≤ r₀ →
      alphaMetric P epochOf γ sched x₀ 0 B ≤ a₀ * ρ ^ (1 : ℤ) ∧
        betaMetric P epochOf γ sched x₀ B B ≤ b₀ * ρ ^ (1 : ℤ) := by
    intro hr1
    have hep0 : ∀ t ∈ Finset.Ico 0 (0 + B), epochOf t = 0 := fun t ht ↦
      hepoch t ((Finset.mem_Ico.mp ht).2.trans_le (by simpa using Nat.mul_le_mul_right B hr1))
    have hβ1 : betaMetric P epochOf γ sched x₀ B B ≤ b₀ * ρ ^ (1 : ℤ) := by
      simpa using beta_step_contract hConv hC hAsync hx₀ (0 : ℤ) h0 hep0 hγ0 ha0 hb0 hγ'
        (by simpa using hα0) (by simpa [hβ0] using hb0.le)
    have ⟨_, hDrep_lb⟩ := gamma_mul_E_div_D_lt_one_fourteenth hConv hC hB h0 hγ0 ha0 hb0 hγ' hba
    have hDrep0 : 0 < Drep := lt_trans (by positivity) hDrep_lb
    set F' : ℝ := (2 / 3) * F
    have hF'0 : 0 < F' := by positivity
    have hdesc := alphaMetric_add_B_le hConv hC hAsync hx₀ h0 hep0 hγ0
    have hlem11 := lemma11_more_bound_scaled hConv hC hAsync hx₀ h0 hep0 hγ0 h8 h1
    simp only [zero_add, hβ0, mul_zero, add_zero] at hdesc hlem11
    have hβB_le : betaMetric P epochOf γ sched x₀ B B ≤
        (g / Drep) * (alphaMetric P epochOf γ sched x₀ 0 0 -
          alphaMetric P epochOf γ sched x₀ 0 B) := by
      have hm := mul_le_mul_of_nonneg_left (by linarith only [hdesc] :
        (Drep / g) * betaMetric P epochOf γ sched x₀ B B ≤
          alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B)
        (div_pos hγ0 hDrep0).le
      rwa [show (g / Drep) * ((Drep / g) * betaMetric P epochOf γ sched x₀ B B) =
        betaMetric P epochOf γ sched x₀ B B by field_simp [hγ0.ne', hDrep0.ne']] at hm
    have hαB_mul : (1 + g * Drep / F') * alphaMetric P epochOf γ sched x₀ 0 B ≤ a₀ := by
      have h1' := mul_le_mul_of_nonneg_left hβB_le (div_nonneg hF'0.le (sq_nonneg g))
      have h2' : alphaMetric P epochOf γ sched x₀ 0 B ≤ (F' / (g * Drep)) *
          (alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B) := by
        linarith only [hlem11, h1', show (F' / g ^ 2) * ((g / Drep) *
            (alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B)) =
          (F' / (g * Drep)) *
            (alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B) by
          field_simp [hγ0.ne', hDrep0.ne']]
      have hm := mul_le_mul_of_nonneg_left h2' (by positivity : 0 ≤ g * Drep / F')
      have hid : (g * Drep / F') * ((F' / (g * Drep)) *
          (alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B)) =
        alphaMetric P epochOf γ sched x₀ 0 0 - alphaMetric P epochOf γ sched x₀ 0 B := by
        field_simp [hγ0.ne', hDrep0.ne', hF'0.ne']
      linarith only [hm, hid, hα0]
    have hden_ge : 1 + g * D / F ≤ 1 + g * Drep / F' := by
      have h1' : g * D / F ≤ g * ((13 / 14 : ℝ) * D) / F' := by
        have : g * ((13 / 14 : ℝ) * D) / F' = (39 / 28 : ℝ) * (g * D / F) := by
          dsimp only [F']; ring
        linarith only [this, div_pos (mul_pos hγ0 hD0) hF0]
      have h2' : g * ((13 / 14 : ℝ) * D) / F' ≤ g * Drep / F' := by gcongr
      linarith only [h1', h2']
    have hinv_le : 1 / (1 + g * D / F) ≤ ρ := by
      have hlhs : 1 / (1 + g * D / F) = 1 - g * D / (F + g * D) := by
        field_simp [hF0.ne', (by positivity : F + g * D ≠ 0)]; ring
      have hrhs : ρ = 1 - g * D / (2 * F + 2 * D) := by
        dsimp only [ρ, g, D, F]; rw [P.rhoAt_def, rhoConst_def, P.cAt_def, cConst_def]; ring
      rw [hlhs, hrhs]
      linarith only [div_le_div_of_nonneg_left (mul_pos hγ0 hD0).le (by positivity)
        (by nlinarith only [hF0, h8, hD0] : F + g * D ≤ 2 * F + 2 * D)]
    have hα1 : alphaMetric P epochOf γ sched x₀ 0 B ≤ a₀ * ρ ^ (1 : ℤ) := by
      rw [zpow_one]
      calc alphaMetric P epochOf γ sched x₀ 0 B
          ≤ a₀ / (1 + g * Drep / F') :=
            (le_div_iff₀ (by positivity)).mpr (by linarith only [hαB_mul])
        _ ≤ a₀ / (1 + g * D / F) := div_le_div_of_nonneg_left ha0.le (by positivity) hden_ge
        _ = a₀ * (1 / (1 + g * D / F)) := by ring
        _ ≤ a₀ * ρ := mul_le_mul_of_nonneg_left hinv_le ha0.le
    exact ⟨hα1, hβ1⟩
  have hshift : ∀ s ≤ r₀,
      alphaMetric P epochOf γ sched x₀ 0 (s * B) ≤ a₀ * ρ ^ (s : ℤ) ∧
        betaMetric P epochOf γ sched x₀ B (s * B) ≤ b₀ * ρ ^ (s : ℤ) := by
    intro s
    induction s using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      match n with
      | 0 => simpa [hβ0] using ⟨hα0, hb0.le⟩
      | 1 => simpa using hstep1 hn
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega); have hm1 := ih (m + 1) (by omega) (by omega)
        have hep₁ : ∀ t ∈ Finset.Ico (m * B) (m * B + B), epochOf t = 0 := fun t ht ↦
          hepoch t ((Finset.mem_Ico.mp ht).2.trans_le (by
            have : (m + 1) * B ≤ r₀ * B := Nat.mul_le_mul_right B (by omega)
            linarith only [this]))
        have hep₂ : ∀ t ∈ Finset.Ico (m * B + B) (m * B + B + B), epochOf t = 0 := fun t ht ↦
          hepoch t ((Finset.mem_Ico.mp ht).2.trans_le (by
            have : (m + 2) * B ≤ r₀ * B := Nat.mul_le_mul_right B hn
            linarith only [this]))
        have hα_next := alpha_step_contract hConv hC hAsync hx₀ ((m : ℤ) + 1) h0 hep₁ hep₂
          hγ0 ha0 hb0 hγ' hba (by simpa [add_mul, one_mul] using hm1.1)
          (by simpa using hm0.1) (by simpa using hm0.2)
        have hβ_next := beta_step_contract hConv hC hAsync hx₀ ((m : ℤ) + 1) h0 hep₂
          hγ0 ha0 hb0 hγ' (by simpa [add_mul, one_mul] using hm1.1)
          (by simpa [add_mul, one_mul] using hm1.2)
        rw [show m * B + B + B = (m + 2) * B by ring,
          show (m : ℤ) + 1 + 1 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hα_next hβ_next
        exact ⟨hα_next, hβ_next⟩
  have hα_all : ∀ s ≤ r₀, alphaMetric P epochOf γ sched x₀ 0 (s * B) ≤ a₀ * ρ ^ ((s : ℤ) - 1) :=
    fun s hs ↦ (hshift s hs).1.trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_sub_one hρ0 hρ1 s) ha0.le)
  have hβ_all : ∀ s ≤ r₀, betaMetric P epochOf γ sched x₀ B (s * B) ≤ b₀ * ρ ^ ((s : ℤ) - 1) :=
    fun s hs ↦ (hshift s hs).2.trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_sub_one hρ0 hρ1 s) hb0.le)
  have hδ := delta_bound_from_beta hC hAsync (epochOf := epochOf) (γ := γ) (x₀ := x₀) (k₀ := 0)
    (r_blk := r₀) hb0.le hρ_half hρ1 (by simpa using hβ_all)
    (fun _ _ s _ hs ↦ by simpa using (hshift s hs).2)
    (fun hr ↦ by
      have : 0 + r₀ * B - B = 0 := by interval_cases r₀ <;> omega
      rw [this, hβ0]; exact hb0.le)
    (fun hr ↦ by
      have h1 := (hshift r₀ le_rfl).2
      have hpow : ρ ^ (r₀ : ℤ) ≤ 1 := by interval_cases r₀ <;> simp [hρ1.le]
      simpa using h1.trans (mul_le_of_le_one_right hb0.le hpow))
    (fun _ hr ↦ by
      have : 0 + r₀ - 1 = 0 := by omega
      rw [this, betaMetric_zero]; exact hb0.le)
  rw [zero_add, ← P.dZeroAt_def] at hδ
  exact ⟨hα_all r₀ le_rfl, hβ_all r₀ le_rfl, hδ⟩

/-- **Theorem 1** (`\label{thm:1}`, `5-Convergence.tex:67-90`): linear convergence of
$\alpha(r_0 B; t_0)$, $\beta(r_0 B)$, and $\delta(r_0 B)$ for the static epoch-$0$ problem. -/
theorem theorem1_static_convergence {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N} {B : ℕ}
    (hAsync : IsPartiallyAsynchronous sched B) {γ₀ : ℝ} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (r₀ : ℕ) (hγ0 : 0 < γ₀)
    (hγ : γ₀ < P.gammaMaxZero p B (fun _ ↦ γ₀)) :
    alphaMetric P (fun _ ↦ 0) (fun _ ↦ γ₀) sched x₀ 0 (r₀ * B) ≤
        P.aZeroAt p B (fun _ ↦ γ₀) * P.rhoAt p B (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) ∧
      betaMetric P (fun _ ↦ 0) (fun _ ↦ γ₀) sched x₀ B (r₀ * B) ≤
        P.bZeroAt p B (fun _ ↦ γ₀) * P.rhoAt p B (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) ∧
      deltaMetric P (fun _ ↦ 0) (fun _ ↦ γ₀) sched x₀ B (r₀ * B) ≤
        P.dZeroAt p B (fun _ ↦ γ₀) * P.rhoAt p B (fun _ ↦ γ₀) 0 ^ ((r₀ : ℤ) - 1) :=
  theorem1_static_convergence_of_epochOf hConv hC hAsync hx₀ r₀ (fun _ _ ↦ rfl) hγ0 hγ

end Theorem1

/-! ### Theorem 2: Time-Varying Tracking Convergence (`5-Convergence.tex:202-217`) -/

section Theorem2

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- Epoch-transition jump bound $\alpha(k; t_{\ell+1}) \le \alpha(k; t_\ell) + 2 \Delta L_t$. -/
private lemma alphaMetric_succ_epoch_le {T : ℕ} {p LtTime Δ : ℝ} {σ : ℕ → ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariation T LtTime Δ σ) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {sched : AsyncSchedule N} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ : ℕ} (hℓ : ℓ < T) (k : ℕ) :
    alphaMetric P epochOf γ sched x₀ (ℓ + 1) k ≤
      alphaMetric P epochOf γ sched x₀ ℓ k + 2 * Δ * LtTime := by
  have hT := (P.hasBoundedTimeVariation_def T LtTime Δ σ).mp hTime
  have hLt := hT.1; have hspec := hT.2.2.2 ℓ hℓ
  have hxk := trueX_mem_xSet hC hx₀ (epochOf := epochOf) (γ := γ) (sched := sched) k
  have hyk := trueY_mem_ySet hC hx₀ (epochOf := epochOf) (γ := γ) (sched := sched) k
  have hxs1 := P.xStar_mem hConv hC (by omega : ℓ + 1 ≤ T)
  have hys1 := P.yStar_mem hConv hC (by omega : ℓ + 1 ≤ T)
  have h1 : P.obj (ℓ + 1) (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) -
      P.obj ℓ (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) ≤ Δ * LtTime :=
    (le_abs_self _).trans ((hspec.2.1 _ hxk _ hyk).trans
      ((mul_le_mul_of_nonneg_left hspec.2.2 hLt.le).trans_eq (mul_comm _ _)))
  have h2 : P.obj ℓ (P.xStar (ℓ + 1)) (P.yStar (ℓ + 1)) -
      P.obj (ℓ + 1) (P.xStar (ℓ + 1)) (P.yStar (ℓ + 1)) ≤ Δ * LtTime := by
    have hab := (hspec.2.1 _ hxs1 _ hys1).trans
      ((mul_le_mul_of_nonneg_left hspec.2.2 hLt.le).trans_eq (mul_comm _ _))
    rw [abs_sub_comm] at hab; exact (le_abs_self _).trans hab
  have hopt : P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) ≤ P.obj ℓ (P.xStar (ℓ + 1)) (P.yStar (ℓ + 1)) := by
    simpa [P.yStar_def] using P.obj_xStar_le hConv hC (by omega : ℓ ≤ T) hxs1
  rw [alphaMetric_def, alphaMetric_def]; linarith only [h1, h2, hopt]

/-- Coarse one-block cost-change bound $\alpha(k + B; t_\ell) - \alpha(k; t_\ell) \le
(M_{x,\ell} + M_{y,\ell}\lVert C\rVert) B \mathrm{diam}(\mathcal{X}) +
\frac{1}{2}(L_{x,\ell} + L_{y,\ell}\lVert C\rVert^2) B^2 \mathrm{diam}(\mathcal{X})^2$. -/
private lemma alphaMetric_add_B_coarse_le {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) {B ℓ : ℕ} (hB : 0 < B) (hℓ : ℓ ≤ T) (k : ℕ) :
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      alphaMetric P epochOf γ sched x₀ ℓ k +
        (P.Mx ℓ + P.My ℓ * ‖P.C‖) * (B : ℝ) * Metric.diam P.xSet +
        (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2) * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 / 2 := by
  set xk := trueX P epochOf γ sched x₀ k; set xkB := trueX P epochOf γ sched x₀ (k + B)
  set yk := trueY P epochOf γ sched x₀ k; set ykB := trueY P epochOf γ sched x₀ (k + B)
  have hxk : xk ∈ P.xSet := trueX_mem_xSet hC hx₀ k
  have hxkB : xkB ∈ P.xSet := trueX_mem_xSet hC hx₀ (k + B)
  have hyk : yk ∈ P.yBox := trueY_mem_yBox hC hx₀ k
  have hykB : ykB ∈ P.yBox := trueY_mem_yBox hC hx₀ (k + B)
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hdiam_nn : 0 ≤ Metric.diam P.xSet := Metric.diam_nonneg
  have hdx : ‖xkB - xk‖ ≤ (B : ℝ) * Metric.diam P.xSet := by
    have h1 : ‖xkB - xk‖ ≤ Metric.diam P.xSet :=
      (dist_eq_norm xkB xk).symm.trans_le
        (Metric.dist_le_diam_of_mem (P.isBounded_xSet hC) hxkB hxk)
    nlinarith only [h1, hB1, hdiam_nn]
  have hdy : ‖ykB - yk‖ ≤ ‖P.C‖ * ((B : ℝ) * Metric.diam P.xSet) := by
    have heq : ykB - yk = P.C (xkB - xk) := by
      rw [map_sub]; simp only [ykB, yk, trueY_def, xkB, xk]
    rw [heq]; exact (P.C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdx (norm_nonneg P.C))
  have hf := P.f_step_le hConv hC hℓ hxk
    (by simpa [add_sub_cancel] using hxkB : xk + (xkB - xk) ∈ P.xSet)
  have hg := P.g_step_le hConv hC hℓ hyk
    (by simpa [add_sub_cancel] using hykB : yk + (ykB - yk) ∈ P.yBox)
  simp only [add_sub_cancel] at hf hg
  have hinf : ⟪xkB - xk, gradient (P.f ℓ) xk⟫_ℝ ≤ P.Mx ℓ * ((B : ℝ) * Metric.diam P.xSet) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hdx (P.norm_gradient_f_le hConv hC hℓ hxk)
      (norm_nonneg _) (by positivity)) |>.trans_eq (mul_comm _ _)
  have hing : ⟪ykB - yk, gradient (P.g ℓ) yk⟫_ℝ ≤
      P.My ℓ * (‖P.C‖ * ((B : ℝ) * Metric.diam P.xSet)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hdy (P.norm_gradient_g_le hConv hC hℓ hyk)
      (norm_nonneg _) (by positivity)) |>.trans_eq (mul_comm _ _)
  have hdx2 : ‖xkB - xk‖ ^ 2 ≤ ((B : ℝ) * Metric.diam P.xSet) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdx 2
  have hdy2 : ‖ykB - yk‖ ^ 2 ≤ (‖P.C‖ * ((B : ℝ) * Metric.diam P.xSet)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hdy 2
  have hLx := (P.Lx_pos hConv hC hℓ).le; have hLy := (P.Ly_pos hConv hC hℓ).le
  simp only [alphaMetric_def, P.obj_def]
  dsimp only [xk, xkB, yk, ykB] at hf hg
  nlinarith only [hf, hg, hinf, hing, mul_le_mul_of_nonneg_left hdx2 (div_nonneg hLx zero_le_two),
    mul_le_mul_of_nonneg_left hdy2 (div_nonneg hLy zero_le_two)]

/-- **Theorem 2** (`\label{thm:2}`, `5-Convergence.tex:202-217`), blockwise form covering all
intermediate block counts $s \le r_\ell$ within every epoch $\ell \le T$. -/
theorem theorem2_time_varying_convergence_blocks {T : ℕ} {p LtTime Δ : ℝ} {σ : ℕ → ℝ}
    {r : ℕ → ℕ} {B : ℕ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariation T LtTime Δ σ) (hTS : HasTimescaleSeparation T r B)
    {sched : AsyncSchedule N} (hAsync : IsPartiallyAsynchronous sched B) {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    (hLip : ∀ ℓ ≤ T, 2 / ((B : ℝ) * (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2)) ≤ 1)
    (hγ : ∀ ℓ ≤ T, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ r B γ ℓ) :
    ∀ ℓ ≤ T, ∀ s ≤ r ℓ,
      alphaMetric P (activeEpoch r B) γ sched x₀ ℓ (etaBefore r B ℓ + s * B) ≤
          P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((s : ℤ) - 1) ∧
        betaMetric P (activeEpoch r B) γ sched x₀ B (etaBefore r B ℓ + s * B) ≤
          (if ℓ = 0 then P.bZeroAt p B γ else P.bAt B) * P.rhoAt p B γ ℓ ^ ((s : ℤ) - 1) ∧
        deltaMetric P (activeEpoch r B) γ sched x₀ B (etaBefore r B ℓ + s * B) ≤
          (if ℓ = 0 then P.dZeroAt p B γ else P.dAt B) * P.rhoAt p B γ ℓ ^ ((s : ℤ) - 1) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  intro ℓ
  induction ℓ with
  | zero =>
    intro h0 s hs
    simp only [etaBefore_zero, zero_add, P.aSeq_zero, ↓reduceIte]
    have hep : ∀ t < s * B, activeEpoch r B t = 0 := fun t ht ↦
      activeEpoch_eq_of_mem_Ico (by simp)
        (ht.trans_le (by
          rw [eta_eq_etaBefore_add, etaBefore_zero, zero_add]
          exact Nat.mul_le_mul_right B hs))
    exact theorem1_static_convergence_of_epochOf hConv hC hAsync hx₀ s hep (hγ 0 h0).1
      (by simpa [P.gammaMaxAt_zero] using (hγ 0 h0).2)
  | succ m ih =>
    intro hm1
    have hm : m ≤ T := Nat.le_of_succ_le hm1
    have hprev := (ih hm (r m) le_rfl).1
    rw [← eta_eq_etaBefore_add] at hprev
    have hγm1 := hγ (m + 1) hm1
    have hγ0 : 0 < γ (m + 1) := hγm1.1
    have hγ' : γ (m + 1) < gammaMax N B (P.Lx (m + 1)) (P.Ly (m + 1)) ‖P.C‖
        (P.DAt B γ (m + 1)) (P.EAt B (m + 1)) (P.FAt p B (m + 1)) (P.GAt p B (m + 1))
        (P.cAt p B γ (m + 1)) (P.aSeq p LtTime Δ σ r B γ (m + 1)) (P.bAt B) := by
      simpa [P.gammaMaxAt_succ] using hγm1.2
    obtain ⟨_, h2, _, _, h5, _, _, _⟩ := gammaMax_unpack hγ'
    set D := P.DAt B γ (m + 1); set E := P.EAt B (m + 1); set F := P.FAt p B (m + 1)
    set G := P.GAt p B (m + 1); set c := P.cAt p B γ (m + 1); set ρ := P.rhoAt p B γ (m + 1)
    set a := P.aSeq p LtTime Δ σ r B γ (m + 1); set b := P.bAt B
    set k₀ := etaBefore r B (m + 1)
    have hD0 : 0 < D := P.DAt_pos hConv hC hm1 h2
    have hD1 : D < 1 := P.DAt_lt_one (B := B) hConv hC hm1 hγ0
    have hE0 : 0 < E := P.EAt_pos hConv hC hB hm1
    have hF13 : 13 ≤ F := P.FAt_ge_thirteen hConv hC hm1 (B := B)
    have hF0 : 0 < F := lt_of_lt_of_le (by norm_num) hF13
    have hG0 : 0 < G := P.GAt_pos hConv hC hB hm1
    have hc0 : 0 < c := P.cAt_pos hConv hC hm1 hD0
    have hρ_half : 1 / 2 < ρ := P.rhoAt_gt_half hc0 h5
    have hρ0 : 0 < ρ := P.rhoAt_pos hc0 h5; have hρ1 : ρ < 1 := P.rhoAt_lt_one hγ0 hc0
    have hb0 : 0 < b := P.bAt_pos hC hB
    have hprev_nn : 0 ≤ P.aSeq p LtTime Δ σ r B γ m * P.rhoAt p B γ m ^ ((r m : ℤ) - 1) :=
      (alphaMetric_nonneg hConv hC hx₀ hm (eta r B m)).trans hprev
    have hV0 : 0 < P.VAt p LtTime Δ σ B γ (m + 1) := P.VAt_pos hConv hC hTime hB hm1 hD0
    have ha0 : 0 < a := by dsimp only [a]; rw [P.aSeq_succ]; linarith only [hprev_nn, hV0]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
    have hBr : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hLx := P.Lx_pos hConv hC hm1; have hLy := (P.Ly_pos hConv hC hm1).le
    have hBL_ge : 2 ≤ (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) := by
      have h1 := (div_le_one (by positivity :
        0 < (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2))).mp (hLip (m + 1) hm1)
      linarith only [h1]
    have hE_ge_one : 1 ≤ E := by
      dsimp only [E]; rw [P.EAt_def, EConst_def]
      have hLyC : 0 ≤ P.Ly (m + 1) * ‖P.C‖ ^ 2 := by positivity
      have h1 : P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2 ≤
          P.Lx (m + 1) + P.Ly (m + 1) * (N : ℝ) * ‖P.C‖ ^ 2 := by nlinarith only [hN1, hLyC]
      have hL1 : 0 ≤ P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2 := by positivity
      have h2 : (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) ≤
          (N : ℝ) * (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * (N : ℝ) * ‖P.C‖ ^ 2) :=
        calc (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2)
            ≤ (N : ℝ) * ((B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2)) :=
              le_mul_of_one_le_left (mul_nonneg hBr.le hL1) hN1
          _ = (N : ℝ) * (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) := by ring
          _ ≤ (N : ℝ) * (B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * (N : ℝ) * ‖P.C‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [hBL_ge, h2]
    have hED : 1 ≤ E / D := (one_le_div hD0).mpr (by linarith only [hD1, hE_ge_one])
    have hH_pos : 0 < G / F + E / D := by positivity
    have hcoef_ge_one : 1 ≤ 8 * E * (G / F + E / D) * F / D := by
      have h1 : 8 * (E / D) * (E / D) * F ≤ 8 * E * (G / F + E / D) * F / D := by
        have hlt : E / D ≤ G / F + E / D := le_add_of_nonneg_left (div_pos hG0 hF0).le
        calc 8 * (E / D) * (E / D) * F = 8 * E * (E / D) * F / D := by ring
          _ ≤ 8 * E * (G / F + E / D) * F / D := by gcongr
      have hED2 : 1 ≤ (E / D) * (E / D) := by nlinarith only [hED]
      nlinarith only [h1, hED2, hF13]
    have hT := (P.hasBoundedTimeVariation_def T LtTime Δ σ).mp hTime
    have hLt := hT.1; have hΔ := hT.2.1; have hσ := hT.2.2.1 (m + 1) hm1
    have hLJ := P.LJ_pos hConv hC hm1; have hMx := P.Mx_pos hConv hC hm1
    have hMy := P.My_pos hConv hC hm1; have hdiam := P.diam_xSet_pos hC
    have hba : b / a ≤ D / (8 * E * (G / F + E / D) * F) := by
      have hV_lb : (8 * E * (G / F + E / D) * F / D) * b ≤ P.VAt p LtTime Δ σ B γ (m + 1) := by
        rw [P.VAt_def, VConst_def]; dsimp only [b]; rw [P.bAt_def, bConst_def]
        have hlast : (8 * E * (G / F + E / D) * F / D) * ((B : ℝ) * Metric.diam P.xSet ^ 2) ≤
            8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 *
              (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / (2 * D) := by
          have hid : 8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 *
                (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / (2 * D) =
              ((8 * E * (G / F + E / D) * F / D) * ((B : ℝ) * Metric.diam P.xSet ^ 2)) *
                ((B : ℝ) * (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / 2) := by ring
          rw [hid]
          exact le_mul_of_one_le_right (by positivity) (by linarith only [hBL_ge])
        have hpos_terms : 0 ≤ 2 * Δ * LtTime + P.LJ (m + 1) * σ (m + 1) * (1 + ‖P.C‖) +
            (P.Mx (m + 1) + P.My (m + 1) * ‖P.C‖) * (B : ℝ) * Metric.diam P.xSet := by positivity
        dsimp only [D, E, F, G] at hlast
        linarith only [hlast, hpos_terms]
      have ha_lb : (8 * E * (G / F + E / D) * F / D) * b ≤ a := by
        dsimp only [a]; rw [P.aSeq_succ]; linarith only [hprev_nn, hV_lb]
      rw [div_le_div_iff₀ ha0 (by positivity)]
      have hm_mul := mul_le_mul_of_nonneg_left ha_lb hD0.le
      have hid : D * ((8 * E * (G / F + E / D) * F / D) * b) =
          b * (8 * E * (G / F + E / D) * F) := by field_simp [hD0.ne']
      linarith only [hm_mul, hid]
    have hprev_k0 : alphaMetric P (activeEpoch r B) γ sched x₀ m k₀ ≤
        P.aSeq p LtTime Δ σ r B γ m * P.rhoAt p B γ m ^ ((r m : ℤ) - 1) := by
      simpa only [k₀, etaBefore_succ] using hprev
    have hα_k0 : alphaMetric P (activeEpoch r B) γ sched x₀ (m + 1) k₀ ≤ a := by
      have hjump := alphaMetric_succ_epoch_le hConv hC hTime hx₀ (by omega : m < T) k₀
        (epochOf := activeEpoch r B) (γ := γ) (sched := sched)
      dsimp only [a]; rw [P.aSeq_succ, P.VAt_def, VConst_def]
      have hpos : 0 ≤ P.LJ (m + 1) * σ (m + 1) * (1 + ‖P.C‖) +
          (P.Mx (m + 1) + P.My (m + 1) * ‖P.C‖) * (B : ℝ) * Metric.diam P.xSet +
          8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 *
            (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / (2 * D) := by positivity
      dsimp only [D, E, F, G] at hpos
      linarith only [hjump, hprev_k0, hpos]
    have hα_k1 : alphaMetric P (activeEpoch r B) γ sched x₀ (m + 1) (k₀ + B) ≤ a := by
      have hjump := alphaMetric_succ_epoch_le hConv hC hTime hx₀ (by omega : m < T) k₀
        (epochOf := activeEpoch r B) (γ := γ) (sched := sched)
      have hcoarse := alphaMetric_add_B_coarse_le hConv hC hx₀ hB hm1 k₀
        (epochOf := activeEpoch r B) (γ := γ) (sched := sched)
      have hquad_le : (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) * (B : ℝ) ^ 2 *
            Metric.diam P.xSet ^ 2 / 2 ≤
          8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 *
            (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / (2 * D) := by
        have hid : 8 * E * (G / F + E / D) * F * (B : ℝ) ^ 2 * Metric.diam P.xSet ^ 2 *
              (P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) / (2 * D) =
            (8 * E * (G / F + E / D) * F / D) *
              ((P.Lx (m + 1) + P.Ly (m + 1) * ‖P.C‖ ^ 2) * (B : ℝ) ^ 2 *
                Metric.diam P.xSet ^ 2 / 2) := by ring
        rw [hid]; exact le_mul_of_one_le_left (by positivity) hcoef_ge_one
      dsimp only [D, E, F, G] at hquad_le
      dsimp only [a]; rw [P.aSeq_succ, P.VAt_def, VConst_def]
      linarith only [hjump, hcoarse, hprev_k0, hquad_le,
        (by positivity : 0 ≤ P.LJ (m + 1) * σ (m + 1) * (1 + ‖P.C‖))]
    have hep_blk : ∀ {j : ℕ}, j + 1 ≤ r (m + 1) →
        ∀ t ∈ Finset.Ico (k₀ + j * B) (k₀ + j * B + B), activeEpoch r B t = m + 1 := by
      intro j hj t ht
      rw [Finset.mem_Ico] at ht
      refine activeEpoch_eq_of_mem_Ico (Nat.le_trans (Nat.le_add_right k₀ (j * B)) ht.1)
        (ht.2.trans_le ?_)
      rw [eta_eq_etaBefore_add]
      have : (j + 1) * B ≤ r (m + 1) * B := Nat.mul_le_mul_right B hj
      linarith only [this]
    have hαβ : ∀ s ≤ r (m + 1),
        alphaMetric P (activeEpoch r B) γ sched x₀ (m + 1) (k₀ + s * B) ≤ a * ρ ^ ((s : ℤ) - 1) ∧
          betaMetric P (activeEpoch r B) γ sched x₀ B (k₀ + s * B) ≤ b * ρ ^ ((s : ℤ) - 1) := by
      intro s
      induction s using Nat.strongRecOn with
      | ind n ihn =>
        intro hn
        match n with
        | 0 =>
          have h1 := one_le_zpow_pred_of_le_one hρ0 hρ1 (s := 0) (by decide)
          exact ⟨by simpa using hα_k0.trans (le_mul_of_one_le_right ha0.le h1), by
            simpa using (betaMetric_le_bConst hC hx₀ B k₀).trans
              (le_mul_of_one_le_right hb0.le h1)⟩
        | 1 =>
          simpa using ⟨hα_k1, betaMetric_le_bConst hC hx₀ B (k₀ + B)⟩
        | j + 2 =>
          have hj0 := ihn j (by omega) (by omega); have hj1 := ihn (j + 1) (by omega) (by omega)
          have hep₁ := hep_blk (j := j) (by omega)
          have hep₂ : ∀ t ∈ Finset.Ico (k₀ + j * B + B) (k₀ + j * B + B + B),
              activeEpoch r B t = m + 1 := by
            simpa [add_mul, one_mul, add_assoc] using hep_blk (j := j + 1) hn
          have hα_n := alpha_step_contract hConv hC hAsync hx₀ (j : ℤ) hm1 hep₁ hep₂ hγ0 ha0 hb0
            hγ' hba (by simpa [add_mul, one_mul, add_assoc] using hj1.1) hj0.1 hj0.2
          have hβ_n := beta_step_contract hConv hC hAsync hx₀ (j : ℤ) hm1 hep₂ hγ0 ha0 hb0 hγ'
            (by simpa [add_mul, one_mul, add_assoc] using hj1.1)
            (by simpa [add_mul, one_mul, add_assoc] using hj1.2)
          rw [show k₀ + j * B + B + B = k₀ + (j + 2) * B by ring,
            show (j : ℤ) + 1 = ((j + 2 : ℕ) : ℤ) - 1 by push_cast; ring] at hα_n hβ_n
          exact ⟨hα_n, hβ_n⟩
    have hβ_shift : (B = 1 ∨ B = 2) → ∀ s, 1 ≤ s → s ≤ r (m + 1) →
        betaMetric P (activeEpoch r B) γ sched x₀ B (k₀ + s * B) ≤ b * ρ ^ (s : ℤ) := by
      intro hB12 s hs1 hsr
      match s with
      | 0 => omega
      | 1 =>
        have hstep := beta_step_contract_extra hConv hC hAsync hx₀ (0 : ℤ) hm1 hB12 hED
          (by simpa using hep_blk (j := 0) hsr) hγ0 ha0 hb0 hγ'
          (by simpa using hα_k0) (by simpa using betaMetric_le_bConst hC hx₀ B k₀)
        have hρ2_le : ρ ^ ((0 : ℤ) + 2) ≤ ρ ^ (1 : ℤ) := by
          simpa using zpow_le_zpow_sub_one hρ0 hρ1 2
        simpa using hstep.trans (mul_le_mul_of_nonneg_left hρ2_le hb0.le)
      | j + 2 =>
        have hprev' := hαβ (j + 1) (by omega)
        have hstep := beta_step_contract_extra hConv hC hAsync hx₀ (j : ℤ) hm1 hB12 hED
          (hep_blk (j := j + 1) hsr) hγ0 ha0 hb0 hγ'
          (by simpa [add_assoc] using hprev'.1) (by simpa [add_assoc] using hprev'.2)
        rw [show k₀ + (j + 1) * B + B = k₀ + (j + 2) * B by ring,
          show (j : ℤ) + 2 = ((j + 2 : ℕ) : ℤ) by push_cast; ring] at hstep
        exact hstep
    intro s hs
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hδ := delta_bound_from_beta hC hAsync (epochOf := activeEpoch r B) (γ := γ) (x₀ := x₀)
      (k₀ := k₀) (r_blk := s) hb0.le hρ_half hρ1
      (fun j hj ↦ (hαβ j (hj.trans hs)).2)
      (fun hB12 _ j hj1 hjs ↦ hβ_shift hB12 j hj1 (hjs.trans hs))
      (fun _ ↦ betaMetric_le_bConst hC hx₀ B _)
      (fun _ ↦ betaMetric_le_bConst hC hx₀ B _)
      (fun hB1 _ ↦ by subst hB1; exact betaMetric_le_bConst hC hx₀ 1 _)
    rw [← P.dAt_def] at hδ
    exact ⟨(hαβ s hs).1, (hαβ s hs).2, hδ⟩

/-- **Theorem 2** (`\label{thm:2}`, `5-Convergence.tex:202-217`): finite-horizon convergence
bounds on $\alpha(\eta_\ell; t_\ell)$, $\beta(\eta_\ell)$, and $\delta(\eta_\ell)$ for all
epochs $\ell \le T$. -/
theorem theorem2_time_varying_convergence {T : ℕ} {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ}
    {B : ℕ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariation T LtTime Δ σ) (hTS : HasTimescaleSeparation T r B)
    {sched : AsyncSchedule N} (hAsync : IsPartiallyAsynchronous sched B) {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    (hLip : ∀ ℓ ≤ T, 2 / ((B : ℝ) * (P.Lx ℓ + P.Ly ℓ * ‖P.C‖ ^ 2)) ≤ 1)
    (hγ : ∀ ℓ ≤ T, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ r B γ ℓ) :
    ∀ ℓ ≤ T,
      alphaMetric P (activeEpoch r B) γ sched x₀ ℓ (etaBefore r B ℓ + r ℓ * B) ≤
          P.aSeq p LtTime Δ σ r B γ ℓ * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) ∧
        betaMetric P (activeEpoch r B) γ sched x₀ B (etaBefore r B ℓ + r ℓ * B) ≤
          (if ℓ = 0 then P.bZeroAt p B γ else P.bAt B) * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) ∧
        deltaMetric P (activeEpoch r B) γ sched x₀ B (etaBefore r B ℓ + r ℓ * B) ≤
          (if ℓ = 0 then P.dZeroAt p B γ else P.dAt B) * P.rhoAt p B γ ℓ ^ ((r ℓ : ℤ) - 1) :=
  fun ℓ hℓ ↦ theorem2_time_varying_convergence_blocks hConv hC hTime hTS hAsync hx₀ hLip hγ ℓ hℓ
    (r ℓ) le_rfl

end Theorem2

end Papers.arxiv_2312_00646
