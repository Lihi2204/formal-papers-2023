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

public import Papers.arxiv_2312_00646.EpochConstants

/-!
# Epoch Contraction Steps and Admissible Stepsize Existence

Single-epoch contraction steps for $\alpha$, $\beta$, and $\delta$ using repaired Lemma 6
($D^{\mathrm{rep}}_\ell$) and scaled Lemma 11, together with existence of admissible stepsize
sequences (`arXiv:2312.00646v1`, Section 5 and Appendices B--C).

## Source correspondence

- `5-Convergence.tex` (`\eqref{eq:bigone_dande}`--`\eqref{eq:bigone_candrhoandbandd}`),
  `Lemmas/Thm1.tex`, `Lemmas/Thm2.tex` (`arXiv:2312.00646v1`)
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Generic Epoch Contraction Engine -/

section EpochContraction

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

/-- Two-step contraction for $\alpha$ inside an epoch $\ell$ using repaired Lemma 6 and scaled
Lemma 11 (`Lemmas/Thm1.tex`, `Lemmas/Thm2.tex`). Shift-invariant in any integer exponent `s`. -/
theorem alpha_step_contract {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N} {B : ℕ}
    (hAsync : IsPartiallyAsynchronous sched B) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) {ℓ k : ℕ} {a b : ℝ} (s : ℤ) (hℓ : ℓ ≤ T)
    (hepoch₁ : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hepoch₂ : ∀ t ∈ Finset.Ico (k + B) (k + B + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (ha : 0 < a) (hb : 0 < b)
    (hγ : γ ℓ < gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.DAt B γ ℓ) (P.EAt B ℓ)
      (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ) a b)
    (hba : b / a ≤ P.DAt B γ ℓ /
      (8 * P.EAt B ℓ * (P.GAt p B ℓ / P.FAt p B ℓ + P.EAt B ℓ / P.DAt B γ ℓ) * P.FAt p B ℓ))
    (hα₁ : alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤ a * P.rhoAt p B γ ℓ ^ s)
    (hα₀ : alphaMetric P epochOf γ sched x₀ ℓ k ≤ a * P.rhoAt p B γ ℓ ^ (s - 1))
    (hβ₀ : betaMetric P epochOf γ sched x₀ B k ≤ b * P.rhoAt p B γ ℓ ^ (s - 1)) :
    alphaMetric P epochOf γ sched x₀ ℓ (k + B + B) ≤ a * P.rhoAt p B γ ℓ ^ (s + 1) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  obtain ⟨h1, h2, _, _, h5, h6, _, h8⟩ := gammaMax_unpack hγ
  set D := P.DAt B γ ℓ; set Drep := P.DAtRepaired B γ ℓ; set E := P.EAt B ℓ
  set F := P.FAt p B ℓ; set G := P.GAt p B ℓ; set c := P.cAt p B γ ℓ
  set ρ := P.rhoAt p B γ ℓ; set g := γ ℓ
  have hD0 : 0 < D := P.DAt_pos hConv hC hℓ h2
  have hD1 : D < 1 := P.DAt_lt_one (B := B) hConv hC hℓ hγ0
  have hE0 : 0 < E := P.EAt_pos hConv hC hB hℓ
  have hF13 : 13 ≤ F := P.FAt_ge_thirteen hConv hC hℓ (B := B)
  have hF0 : 0 < F := lt_of_lt_of_le (by norm_num) hF13
  have hG0 : 0 < G := P.GAt_pos hConv hC hB hℓ; have hc0 : 0 < c := P.cAt_pos hConv hC hℓ hD0
  have hρ0 : 0 < ρ := P.rhoAt_pos hc0 h5
  have ⟨_, hDrep_lb⟩ := gamma_mul_E_div_D_lt_one_fourteenth hConv hC hB hℓ hγ0 ha hb hγ hba
  have hDrep0 : 0 < Drep := lt_trans (by positivity) hDrep_lb
  set F' : ℝ := (2 / 3) * F; set G' : ℝ := (1 / 2) * G
  set H : ℝ := G / F + E / D; set H' : ℝ := G' / F' + E / Drep
  have hF'0 : 0 < F' := by positivity
  have hH'0 : 0 < H' := by positivity
  have hH'_le : H' ≤ (14 / 13 : ℝ) * H := by
    have hGF : G' / F' ≤ (14 / 13 : ℝ) * (G / F) := by
      linarith only [show G' / F' = (3 / 4 : ℝ) * (G / F) by dsimp only [F', G']; ring,
        div_pos hG0 hF0]
    have hED : E / Drep ≤ (14 / 13 : ℝ) * (E / D) := by
      rw [show (14 / 13 : ℝ) * (E / D) = E / ((13 / 14 : ℝ) * D) by ring]
      exact div_le_div_of_nonneg_left hE0.le (by positivity) hDrep_lb.le
    dsimp only [H, H']; linarith only [hGF, hED]
  have hgHc : g * (H * c) < D / (8 * F) := by
    rw [lt_div_iff₀ (by positivity : 0 < 8 * F)]
    linarith only [(lt_div_iff₀ (by positivity : 0 < 8 * F * H * c)).mp h6]
  have hgH'_lt_one : g * H' < 1 := by
    have hDFc : D / (F * c) < 28 / 13 := by
      have hc_eq : c = D / (2 * F + 2 * D) := by dsimp only [c, D, F]; rw [P.cAt_def, cConst_def]
      have hDF : D / F < 1 / 13 := by
        rw [div_lt_div_iff₀ hF0 (by norm_num)]; linarith only [hD1, hF13]
      linarith only [hDF, show D / (F * c) = 2 + 2 * (D / F) by
        rw [hc_eq]; field_simp [hD0.ne', hF0.ne', (by positivity : 2 * F + 2 * D ≠ 0)]]
    have hgH : g * H < 7 / 26 := by
      linarith only [(lt_div_iff₀ hc0).mpr (by linarith only [hgHc] : g * H * c < D / (8 * F)),
        show (D / (8 * F)) / c = (D / (F * c)) / 8 by field_simp [hF0.ne', hc0.ne'], hDFc]
    linarith only [mul_le_mul_of_nonneg_left hH'_le hγ0.le, hgH]
  set α₀ := alphaMetric P epochOf γ sched x₀ ℓ k
  set α₁ := alphaMetric P epochOf γ sched x₀ ℓ (k + B)
  set α₂ := alphaMetric P epochOf γ sched x₀ ℓ (k + B + B)
  set β₀ := betaMetric P epochOf γ sched x₀ B k
  set β₁ := betaMetric P epochOf γ sched x₀ B (k + B)
  set β₂ := betaMetric P epochOf γ sched x₀ B (k + B + B)
  have hstep2 : (1 + g * Drep / F') * α₂ ≤ (1 - g * H') * α₁ + g * H' * (α₀ + E * β₀) := by
    have hβ₂_le : β₂ ≤ (g / Drep) * (α₁ - α₂ + E * β₁) := by
      have hm := mul_le_mul_of_nonneg_left (by
        linarith only [alphaMetric_add_B_le hConv hC hAsync hx₀ hℓ hepoch₂ hγ0] :
        (Drep / g) * β₂ ≤ α₁ - α₂ + E * β₁) (div_pos hγ0 hDrep0).le
      rwa [show (g / Drep) * ((Drep / g) * β₂) = β₂ by field_simp [hγ0.ne', hDrep0.ne']] at hm
    have hβ₁_le : β₁ ≤ (g / Drep) * (α₀ - α₁ + E * β₀) := by
      have hm := mul_le_mul_of_nonneg_left (by
        linarith only [alphaMetric_add_B_le hConv hC hAsync hx₀ hℓ hepoch₁ hγ0] :
        (Drep / g) * β₁ ≤ α₀ - α₁ + E * β₀) (div_pos hγ0 hDrep0).le
      rwa [show (g / Drep) * ((Drep / g) * β₁) = β₁ by field_simp [hγ0.ne', hDrep0.ne']] at hm
    have hlem11 : α₂ ≤ (F' / g ^ 2) * β₂ + (G' / g) * β₁ :=
      lemma11_more_bound_scaled hConv hC hAsync hx₀ hℓ hepoch₂ hγ0 h8 h1
    have h1' := mul_le_mul_of_nonneg_left hβ₂_le (div_nonneg hF'0.le (sq_nonneg g))
    have h2' := mul_le_mul_of_nonneg_left hβ₁_le (by positivity : 0 ≤ (F' / g) * H')
    have hmul := mul_le_mul_of_nonneg_left (by
      linarith only [hlem11, h1', h2',
        show (F' / g ^ 2) * ((g / Drep) * (α₁ - α₂ + E * β₁)) + (G' / g) * β₁ =
          (F' / (g * Drep)) * (α₁ - α₂) + (F' / g) * H' * β₁ by
          dsimp only [H']; field_simp [hγ0.ne', hDrep0.ne', hF'0.ne']; ring,
        show (F' / g) * H' * ((g / Drep) * (α₀ - α₁ + E * β₀)) =
          (F' / Drep) * H' * (α₀ - α₁ + E * β₀) by field_simp [hγ0.ne', hDrep0.ne']] :
      α₂ ≤ (F' / (g * Drep)) * (α₁ - α₂) + (F' / Drep) * H' * (α₀ - α₁ + E * β₀))
      (by positivity : 0 ≤ g * Drep / F')
    linarith only [hmul, show (g * Drep / F') * ((F' / (g * Drep)) * (α₁ - α₂) +
        (F' / Drep) * H' * (α₀ - α₁ + E * β₀)) = (α₁ - α₂) + g * H' * (α₀ - α₁ + E * β₀) by
      field_simp [hγ0.ne', hDrep0.ne', hF'0.ne']]
  have haρs : 0 < a * ρ ^ s := mul_pos ha (zpow_pos hρ0 s)
  have hstep3 : (1 + g * Drep / F') * α₂ ≤
      (1 - g * H' + g * H' * (1 + E * (b / a)) * ρ⁻¹) * (a * ρ ^ s) := by
    linarith only [hstep2,
      mul_le_mul_of_nonneg_left hα₁ (by linarith only [hgH'_lt_one] : 0 ≤ 1 - g * H'),
      mul_le_mul_of_nonneg_left (add_le_add hα₀ (mul_le_mul_of_nonneg_left hβ₀ hE0.le))
        (by positivity : 0 ≤ g * H'),
      show (1 - g * H') * (a * ρ ^ s) + g * H' * (a * ρ ^ (s - 1) + E * (b * ρ ^ (s - 1))) =
        (1 - g * H' + g * H' * (1 + E * (b / a)) * ρ⁻¹) * (a * ρ ^ s) by
        rw [zpow_sub₀ hρ0.ne', zpow_one, div_eq_mul_inv]; field_simp [ha.ne']]
  set u : ℝ := g * D / F; have hu0 : 0 < u := by positivity
  have hnum_le : 1 - g * H' + g * H' * (1 + E * (b / a)) * ρ⁻¹ ≤ 1 + (7 / 13 : ℝ) * u := by
    have hinv_step : 1 - g * H' + g * H' * (1 + E * (b / a)) * ρ⁻¹ ≤
        1 + 2 * g ^ 2 * c * H' + g * H' * (1 + 2 * c * g) * E * (b / a) := by
      linarith only [mul_le_mul_of_nonneg_left (P.inv_rhoAt_le hγ0 hc0 h5)
        (by positivity : 0 ≤ g * H' * (1 + E * (b / a)))]
    have ht1 : 2 * g ^ 2 * c * H' ≤ (7 / 26 : ℝ) * u :=
      calc 2 * g ^ 2 * c * H' ≤ 2 * g ^ 2 * c * ((14 / 13 : ℝ) * H) :=
            mul_le_mul_of_nonneg_left hH'_le (by positivity)
        _ = (28 / 13 : ℝ) * g * (g * (H * c)) := by ring
        _ ≤ (28 / 13 : ℝ) * g * (D / (8 * F)) := mul_le_mul_of_nonneg_left hgHc.le (by positivity)
        _ = (7 / 26 : ℝ) * u := by dsimp only [u]; ring
    have hcg : 1 + 2 * c * g ≤ 2 := by
      linarith only [(lt_div_iff₀ (by positivity : 0 < 2 * c)).mp h5]
    have hHEba : H * (E * (b / a)) ≤ D / (8 * F) := by
      rw [le_div_iff₀ (by positivity : 0 < 8 * F)]
      linarith only [(le_div_iff₀ (by positivity : 0 < 8 * E * H * F)).mp hba]
    have ht2 : g * H' * (1 + 2 * c * g) * E * (b / a) ≤ (7 / 26 : ℝ) * u :=
      calc g * H' * (1 + 2 * c * g) * E * (b / a)
          ≤ g * ((14 / 13 : ℝ) * H) * 2 * E * (b / a) := by gcongr
        _ = (28 / 13 : ℝ) * g * (H * (E * (b / a))) := by ring
        _ ≤ (28 / 13 : ℝ) * g * (D / (8 * F)) := mul_le_mul_of_nonneg_left hHEba (by positivity)
        _ = (7 / 26 : ℝ) * u := by dsimp only [u]; ring
    linarith only [hinv_step, ht1, ht2]
  have hfrac_le : (1 + (7 / 13 : ℝ) * u) / (1 + g * Drep / F') ≤ ρ := by
    have hden_ge : 1 + (39 / 28 : ℝ) * u ≤ 1 + g * Drep / F' := by
      have h2' : g * ((13 / 14 : ℝ) * D) / F' ≤ g * Drep / F' := by gcongr
      linarith only [h2', show (39 / 28 : ℝ) * u = g * ((13 / 14 : ℝ) * D) / F' by
        dsimp only [u, F']; ring]
    have h1' := div_le_div_of_nonneg_left (by positivity : 0 ≤ 1 + (7 / 13 : ℝ) * u)
      (by positivity) hden_ge
    have h2' : (1 + (7 / 13 : ℝ) * u) / (1 + (39 / 28 : ℝ) * u) ≤ (1 + u / 2) / (1 + u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hu0]
    have h3' : (1 + u / 2) / (1 + u) ≤ ρ := by
      rw [show (1 + u / 2) / (1 + u) = 1 - g * D / (2 * F + 2 * g * D) by
            dsimp only [u]
            field_simp [hF0.ne', (by positivity : F + g * D ≠ 0),
              (by positivity : 2 * F + 2 * g * D ≠ 0)]; ring,
          show ρ = 1 - g * D / (2 * F + 2 * D) by
            dsimp only [ρ, g, D, F]; rw [P.rhoAt_def, rhoConst_def, P.cAt_def, cConst_def]; ring]
      linarith only [div_le_div_of_nonneg_left (mul_pos hγ0 hD0).le (by positivity)
        (by nlinarith only [h8, hD0] : 2 * F + 2 * g * D ≤ 2 * F + 2 * D)]
    linarith only [h1', h2', h3']
  have hα₂_le : α₂ ≤ ((1 + (7 / 13 : ℝ) * u) / (1 + g * Drep / F')) * (a * ρ ^ s) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 1 + g * Drep / F')]
    linarith only [hstep3, mul_le_mul_of_nonneg_right hnum_le haρs.le]
  rw [show a * ρ ^ (s + 1) = ρ * (a * ρ ^ s) by rw [zpow_add₀ hρ0.ne', zpow_one]; ring]
  exact hα₂_le.trans (mul_le_mul_of_nonneg_right hfrac_le haρs.le)

private lemma beta_step_raw {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N} {B : ℕ}
    (hAsync : IsPartiallyAsynchronous sched B) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) {ℓ k : ℕ} {a b : ℝ} (s : ℤ)
    (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (ha : 0 < a) (hb : 0 < b)
    (hγ : γ ℓ < gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.DAt B γ ℓ) (P.EAt B ℓ)
      (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ) a b)
    (hα : alphaMetric P epochOf γ sched x₀ ℓ k ≤ a * P.rhoAt p B γ ℓ ^ s)
    (hβ : betaMetric P epochOf γ sched x₀ B k ≤ b * P.rhoAt p B γ ℓ ^ s) :
    betaMetric P epochOf γ sched x₀ B (k + B) ≤
      ((P.DAt B γ ℓ - γ ℓ * P.EAt B ℓ) / P.DAtRepaired B γ ℓ) *
        (b * P.rhoAt p B γ ℓ ^ (s + 1)) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  obtain ⟨_, h2, h3, _, h5, _, h7, _⟩ := gammaMax_unpack hγ
  set D := P.DAt B γ ℓ; set Drep := P.DAtRepaired B γ ℓ
  set E := P.EAt B ℓ; set c := P.cAt p B γ ℓ; set ρ := P.rhoAt p B γ ℓ; set g := γ ℓ
  have hD0 : 0 < D := P.DAt_pos hConv hC hℓ h2; have hE0 : 0 < E := P.EAt_pos hConv hC hB hℓ
  have hc0 : 0 < c := P.cAt_pos hConv hC hℓ hD0; have hρ0 : 0 < ρ := P.rhoAt_pos hc0 h5
  have hDE : 0 < D - g * E := by linarith only [(lt_div_iff₀ hE0).mp h3]
  have hDrep0 : 0 < Drep := lt_of_lt_of_le hDE (P.DAt_sub_mul_EAt_le_DAtRepaired B hγ0.le)
  have hquad : g * (a / b + E) ≤ (D - g * E) * ρ := by
    simpa [ρ, P.rhoAt_def, rhoConst_def] using gamma_quad_le hD0 hE0 hc0 ha hb h7
  have h2' : betaMetric P epochOf γ sched x₀ B (k + B) ≤ ((g / Drep) * (a + E * b)) * ρ ^ s := by
    have h1 : (Drep / g) * betaMetric P epochOf γ sched x₀ B (k + B) ≤ (a + E * b) * ρ ^ s := by
      linarith only [alphaMetric_add_B_le hConv hC hAsync hx₀ hℓ hepoch hγ0,
        alphaMetric_nonneg hConv hC hx₀ hℓ (epochOf := epochOf) (γ := γ) (sched := sched) (k + B),
        hα, mul_le_mul_of_nonneg_left hβ hE0.le]
    have hm := mul_le_mul_of_nonneg_left h1 (div_pos hγ0 hDrep0).le
    rw [show (g / Drep) * ((Drep / g) * betaMetric P epochOf γ sched x₀ B (k + B)) =
      betaMetric P epochOf γ sched x₀ B (k + B) by field_simp [hγ0.ne', hDrep0.ne']] at hm
    linarith only [hm]
  have h3' : (g / Drep) * (a + E * b) ≤ ((D - g * E) / Drep) * (b * ρ) := by
    rw [show (g / Drep) * (a + E * b) = g * (a + E * b) / Drep by ring,
      show ((D - g * E) / Drep) * (b * ρ) = (D - g * E) * (b * ρ) / Drep by ring]
    exact div_le_div_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_right hquad hb.le,
      show g * (a / b + E) * b = g * (a + E * b) by field_simp [hb.ne']]) hDrep0.le
  calc betaMetric P epochOf γ sched x₀ B (k + B)
      ≤ (((D - g * E) / Drep) * (b * ρ)) * ρ ^ s :=
        h2'.trans (mul_le_mul_of_nonneg_right h3' (zpow_pos hρ0 s).le)
    _ = ((D - g * E) / Drep) * (b * ρ ^ (s + 1)) := by rw [zpow_add₀ hρ0.ne', zpow_one]; ring

/-- One-step contraction for $\beta$ inside an epoch $\ell$ using repaired Lemma 6 and the
quadratic root inequality (`Lemmas/Thm1.tex`, `Lemmas/Thm2.tex`). -/
theorem beta_step_contract {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N} {B : ℕ}
    (hAsync : IsPartiallyAsynchronous sched B) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) {ℓ k : ℕ} {a b : ℝ} (s : ℤ)
    (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (ha : 0 < a) (hb : 0 < b)
    (hγ : γ ℓ < gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.DAt B γ ℓ) (P.EAt B ℓ)
      (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ) a b)
    (hα : alphaMetric P epochOf γ sched x₀ ℓ k ≤ a * P.rhoAt p B γ ℓ ^ s)
    (hβ : betaMetric P epochOf γ sched x₀ B k ≤ b * P.rhoAt p B γ ℓ ^ s) :
    betaMetric P epochOf γ sched x₀ B (k + B) ≤ b * P.rhoAt p B γ ℓ ^ (s + 1) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  obtain ⟨_, h2, h3, _, h5, _, _, _⟩ := gammaMax_unpack hγ
  have hD0 := P.DAt_pos hConv hC hℓ h2; have hE0 := P.EAt_pos hConv hC hB hℓ
  have hρ0 := P.rhoAt_pos (P.cAt_pos hConv hC hℓ hD0) h5
  have hDE : 0 < P.DAt B γ ℓ - γ ℓ * P.EAt B ℓ := by linarith only [(lt_div_iff₀ hE0).mp h3]
  have hrep := P.DAt_sub_mul_EAt_le_DAtRepaired B hγ0.le (γ := γ) (ℓ := ℓ)
  exact (beta_step_raw hConv hC hAsync hx₀ s hℓ hepoch hγ0 ha hb hγ hα hβ).trans
    (mul_le_of_le_one_left (mul_nonneg hb.le (zpow_pos hρ0 _).le)
      ((div_le_one (lt_of_lt_of_le hDE hrep)).mpr hrep))

/-- Strengthened $\beta$-contraction gaining an extra $\rho$ factor when $B \in \{1, 2\}$ and
$1 \le E_\ell / D_\ell$, needed for the two-window Lemma 9 bound in Theorem 2. -/
theorem beta_step_contract_extra {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N} {B : ℕ}
    (hAsync : IsPartiallyAsynchronous sched B) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) {ℓ k : ℕ} {a b : ℝ} (s : ℤ)
    (hℓ : ℓ ≤ T) (hB12 : B = 1 ∨ B = 2) (hED : 1 ≤ P.EAt B ℓ / P.DAt B γ ℓ)
    (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (ha : 0 < a) (hb : 0 < b)
    (hγ : γ ℓ < gammaMax N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.DAt B γ ℓ) (P.EAt B ℓ)
      (P.FAt p B ℓ) (P.GAt p B ℓ) (P.cAt p B γ ℓ) a b)
    (hα : alphaMetric P epochOf γ sched x₀ ℓ k ≤ a * P.rhoAt p B γ ℓ ^ s)
    (hβ : betaMetric P epochOf γ sched x₀ B k ≤ b * P.rhoAt p B γ ℓ ^ s) :
    betaMetric P epochOf γ sched x₀ B (k + B) ≤ b * P.rhoAt p B γ ℓ ^ (s + 2) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  obtain ⟨_, h2, h3, _, h5, _, _, _⟩ := gammaMax_unpack hγ
  set D := P.DAt B γ ℓ; set Drep := P.DAtRepaired B γ ℓ
  set E := P.EAt B ℓ; set c := P.cAt p B γ ℓ; set ρ := P.rhoAt p B γ ℓ; set g := γ ℓ
  have hD0 : 0 < D := P.DAt_pos hConv hC hℓ h2
  have hD1 : D < 1 := P.DAt_lt_one (B := B) hConv hC hℓ hγ0
  have hE0 : 0 < E := P.EAt_pos hConv hC hB hℓ; have hc0 : 0 < c := P.cAt_pos hConv hC hℓ hD0
  have hc26 : c < 1 / 26 := P.cAt_lt_one_div_twentySix hConv hC hℓ hD0 hD1
  have hρ0 : 0 < ρ := P.rhoAt_pos hc0 h5
  have hDE : 0 < D - g * E := by linarith only [(lt_div_iff₀ hE0).mp h3]
  have hDrep0 : 0 < Drep := lt_of_lt_of_le hDE (P.DAt_sub_mul_EAt_le_DAtRepaired B hγ0.le)
  have hratio : (D - g * E) / Drep ≤ ρ := by
    rw [show ρ = 1 - g * c by dsimp only [ρ, g, c]; rw [P.rhoAt_def, rhoConst_def]]
    rcases hB12 with rfl | rfl
    · rw [show Drep = D from P.DAtRepaired_one γ ℓ, sub_div, div_self hD0.ne']
      linarith only [mul_le_mul_of_nonneg_left (by linarith only [hc26, hED] : c ≤ E / D) hγ0.le,
        show g * (E / D) = g * E / D by ring]
    · have hDrep_eq : Drep = D - g * E / 2 := by
        dsimp only [Drep, D, E]; rw [P.DAtRepaired_def, P.EAt_def, EConst_def]; norm_num; ring
      have hsplit : (D - g * E) / Drep = 1 - (g * E / 2) / Drep := by
        rw [← div_self hDrep0.ne', ← sub_div, hDrep_eq]; ring
      have hcmp : g * E / (2 * D) ≤ (g * E / 2) / Drep := by
        rw [show g * E / (2 * D) = (g * E / 2) / D by ring]
        exact div_le_div_of_nonneg_left (by positivity) hDrep0
          (by rw [hDrep_eq]; linarith only [mul_pos hγ0 hE0])
      have hc_half : c ≤ E / (2 * D) := by
        have : (1 / 2 : ℝ) ≤ E / (2 * D) := by rw [div_mul_eq_div_div_swap]; linarith only [hED]
        linarith only [hc26, this]
      linarith only [hsplit, hcmp, mul_le_mul_of_nonneg_left hc_half hγ0.le,
        show g * (E / (2 * D)) = g * E / (2 * D) by ring]
  calc betaMetric P epochOf γ sched x₀ B (k + B)
      ≤ ((D - g * E) / Drep) * (b * ρ ^ (s + 1)) :=
        beta_step_raw hConv hC hAsync hx₀ s hℓ hepoch hγ0 ha hb hγ hα hβ
    _ ≤ ρ * (b * ρ ^ (s + 1)) :=
        mul_le_mul_of_nonneg_right hratio (mul_nonneg hb.le (zpow_pos hρ0 _).le)
    _ = b * (ρ ^ (s + 1) * ρ) := by ring
    _ = b * ρ ^ (s + 2) := by rw [← zpow_add_one₀ hρ0.ne', show s + 1 + 1 = s + 2 by ring]

/-- Derives $\delta(k_0 + r_{\mathrm{blk}} B) \le d \rho^{r_{\mathrm{blk}} - 1}$ from the
window bounds on $\beta$, handling $B = 1$, $B = 2$, and $B \ge 3$ uniformly. -/
theorem delta_bound_from_beta (hC : P.HasPolyhedralConstraints) {sched : AsyncSchedule N}
    {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} {k₀ r_blk : ℕ} {b ρ : ℝ}
    (hb : 0 ≤ b) (hρ_half : 1 / 2 < ρ) (hρ1 : ρ < 1)
    (hβ_all : ∀ s ≤ r_blk,
      betaMetric P epochOf γ sched x₀ B (k₀ + s * B) ≤ b * ρ ^ ((s : ℤ) - 1))
    (hβ_shift : (B = 1 ∨ B = 2) → 2 ≤ r_blk → ∀ s, 1 ≤ s → s ≤ r_blk →
      betaMetric P epochOf γ sched x₀ B (k₀ + s * B) ≤ b * ρ ^ (s : ℤ))
    (hβ_prev0 : r_blk ≤ 1 → betaMetric P epochOf γ sched x₀ B (k₀ + r_blk * B - B) ≤ b)
    (hβ_curr0 : r_blk ≤ 1 → betaMetric P epochOf γ sched x₀ B (k₀ + r_blk * B) ≤ b)
    (hβ_one0 : B = 1 → r_blk ≤ 1 → betaMetric P epochOf γ sched x₀ 1 (k₀ + r_blk - 1) ≤ b) :
    deltaMetric P epochOf γ sched x₀ B (k₀ + r_blk * B) ≤
      dConst B (totalOutputDim mBlock) ‖P.C‖ b * ρ ^ ((r_blk : ℤ) - 1) := by
  have hB : 0 < B := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  have hρ0 : 0 < ρ := by linarith only [hρ_half]
  have hNm : (N : ℝ) ≤ (totalOutputDim mBlock : ℝ) := by exact_mod_cast P.N_le_totalOutputDim hC
  have hm1 : (1 : ℝ) ≤ (totalOutputDim mBlock : ℝ) := by exact_mod_cast P.totalOutputDim_pos hC
  rw [dConst_def]
  by_cases hr : r_blk ≤ 1
  · have hρ_ge_one : (1 : ℝ) ≤ ρ ^ ((r_blk : ℤ) - 1) := by
      interval_cases r_blk
      · simpa using (one_le_inv₀ hρ0).mpr hρ1.le
      · simp
    by_cases hB1 : B = 1
    · subst hB1
      have h9 := lemma9_q_bound_one P epochOf γ hAsync x₀ (k₀ + r_blk * 1)
      simp only [mul_one, Nat.cast_one, one_pow, one_mul] at h9 ⊢
      have h1 := h9.trans (mul_le_mul_of_nonneg_left (hβ_one0 rfl hr) (sq_nonneg _))
      exact (h1.trans (by nlinarith only [hm1, mul_nonneg (sq_nonneg ‖P.C‖) hb])).trans
        (le_mul_of_one_le_right (by positivity) hρ_ge_one)
    · have hB2r : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 2 ≤ B)
      have h1 := (lemma9_q_bound_sharp P epochOf γ hAsync x₀ (k₀ + r_blk * B)).trans
        (mul_le_mul_of_nonneg_left (add_le_add (hβ_prev0 hr) (hβ_curr0 hr)) (by positivity))
      have hBN : 2 * (B : ℝ) * (N : ℝ) ≤ (B : ℝ) ^ 2 * (totalOutputDim mBlock : ℝ) :=
        calc 2 * (B : ℝ) * (N : ℝ) ≤ (B : ℝ) * (B : ℝ) * (totalOutputDim mBlock : ℝ) := by gcongr
          _ = (B : ℝ) ^ 2 * (totalOutputDim mBlock : ℝ) := by ring
      exact (h1.trans (by
        linarith only [mul_le_mul_of_nonneg_right hBN (by positivity : 0 ≤ ‖P.C‖ ^ 2 * b)])).trans
        (le_mul_of_one_le_right (by positivity) hρ_ge_one)
  · have hr2 : 2 ≤ r_blk := by omega
    have hsub_eq : k₀ + r_blk * B - B = k₀ + (r_blk - 1) * B := by
      have : r_blk * B = (r_blk - 1) * B + B :=
        calc r_blk * B = (r_blk - 1 + 1) * B := by rw [Nat.sub_add_cancel (by omega)]
          _ = (r_blk - 1) * B + B := by rw [add_mul, one_mul]
      omega
    have hz_pred : (((r_blk - 1 : ℕ) : ℤ)) = (r_blk : ℤ) - 1 := by omega
    have hρz_nn : 0 ≤ ρ ^ ((r_blk : ℤ) - 1) := (zpow_pos hρ0 _).le
    have hCbρ_nn : 0 ≤ ‖P.C‖ ^ 2 * b * ρ ^ ((r_blk : ℤ) - 1) := by positivity
    by_cases hB1 : B = 1
    · subst hB1
      have h9 := lemma9_q_bound_one P epochOf γ hAsync x₀ (k₀ + r_blk * 1)
      rw [show k₀ + r_blk * 1 - 1 = k₀ + (r_blk - 1) * 1 by omega] at h9
      have hβs := hβ_shift (Or.inl rfl) hr2 (r_blk - 1) (by omega) (by omega)
      rw [hz_pred] at hβs
      have h1 := h9.trans (mul_le_mul_of_nonneg_left hβs (sq_nonneg _))
      push_cast; nlinarith only [h1, hm1, hCbρ_nn]
    · by_cases hB2 : B = 2
      · subst hB2
        have h9 := lemma9_q_bound_sharp P epochOf γ hAsync x₀ (k₀ + r_blk * 2)
        rw [hsub_eq] at h9
        have hβ1 := hβ_shift (Or.inr rfl) hr2 (r_blk - 1) (by omega) (by omega)
        have hβ2 := hβ_shift (Or.inr rfl) hr2 r_blk (by omega) le_rfl
        rw [hz_pred] at hβ1
        have hρ_le : ρ ^ (r_blk : ℤ) ≤ ρ ^ ((r_blk : ℤ) - 1) :=
          calc ρ ^ (r_blk : ℤ) = ρ ^ ((r_blk : ℤ) - 1) * ρ := by
                rw [← zpow_add_one₀ hρ0.ne', sub_add_cancel]
            _ ≤ ρ ^ ((r_blk : ℤ) - 1) := mul_le_of_le_one_right hρz_nn hρ1.le
        have hsum : betaMetric P epochOf γ sched x₀ 2 (k₀ + (r_blk - 1) * 2) +
            betaMetric P epochOf γ sched x₀ 2 (k₀ + r_blk * 2) ≤ 2 * b * ρ ^ ((r_blk : ℤ) - 1) := by
          linarith only [hβ1, hβ2, mul_le_mul_of_nonneg_left hρ_le hb]
        have h1 := h9.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        push_cast at h1 ⊢; nlinarith only [h1, hNm, hCbρ_nn]
      · have hB3 : (3 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 3 ≤ B)
        have h9 := lemma9_q_bound_sharp P epochOf γ hAsync x₀ (k₀ + r_blk * B)
        rw [hsub_eq] at h9
        have hβ1 := hβ_all (r_blk - 1) (by omega); have hβ2 := hβ_all r_blk le_rfl
        rw [show ρ ^ (((r_blk - 1 : ℕ) : ℤ) - 1) = ρ ^ ((r_blk : ℤ) - 1) * ρ⁻¹ by
          rw [hz_pred, zpow_sub₀ hρ0.ne', zpow_one, div_eq_mul_inv]] at hβ1
        have hinv_lt : ρ⁻¹ + 1 ≤ (B : ℝ) := by
          have : ρ⁻¹ < 2 := by rw [inv_eq_one_div, div_lt_iff₀ hρ0]; linarith only [hρ_half]
          linarith only [this, hB3]
        have hsum : betaMetric P epochOf γ sched x₀ B (k₀ + (r_blk - 1) * B) +
            betaMetric P epochOf γ sched x₀ B (k₀ + r_blk * B) ≤
              (B : ℝ) * b * ρ ^ ((r_blk : ℤ) - 1) := by
          linarith only [hβ1, hβ2, mul_le_mul_of_nonneg_right hinv_lt (mul_nonneg hb hρz_nn)]
        have h1 := h9.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
        nlinarith only [h1, hNm, mul_nonneg (sq_nonneg (B : ℝ)) hCbρ_nn]

end EpochContraction

/-! ### Non-Vacuity: Existence of Admissible Stepsizes -/

section AdmissibleGamma

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}

private noncomputable def gammaMaxLB (N B : ℕ) (Lx Ly Cnorm E F G R : ℝ) : ℝ :=
  min (2 / ((3 * (N : ℝ) + 1) * (B : ℝ) * Lx + (3 * (N : ℝ) ^ 2 + 1) * (B : ℝ) * Cnorm ^ 2 * Ly))
    (min (1 / ((1 + (B : ℝ)) * Lx + (1 + (B : ℝ) * (N : ℝ)) * Cnorm ^ 2 * Ly))
      (min ((1 / 2) / E) (min ((G / F + 2 * E)⁻¹)
        (min (1 / (4 * (G / F + 2 * E))) (min ((1 / 2) / (R + 2 * E + 1)) (1 / 2))))))

private lemma gammaMaxLB_pos {B : ℕ} {Lx Ly Cnorm E F G R : ℝ}
    (hB : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) (hE : 0 < E) (hF : 0 < F)
    (hG : 0 < G) (hR0 : 0 ≤ R) : 0 < gammaMaxLB N B Lx Ly Cnorm E F G R := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  dsimp only [gammaMaxLB]
  refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by norm_num))))))

private lemma DAt_ge_half_of_le_gammaMaxLB {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B ℓ : ℕ} {γ : ℕ → ℝ} {R : ℝ} (hℓ : ℓ ≤ T)
    (hγ : γ ℓ ≤ gammaMaxLB N B (P.Lx ℓ) (P.Ly ℓ) ‖P.C‖ (P.EAt B ℓ) (P.FAt p B ℓ)
      (P.GAt p B ℓ) R) : 1 / 2 ≤ P.DAt B γ ℓ := by
  have hLx := P.Lx_pos hConv hC hℓ; have hLy := (P.Ly_pos hConv hC hℓ).le
  rw [P.DAt_def, DConst_def]
  linarith only [(le_div_iff₀ (by positivity :
    0 < (1 + (B : ℝ)) * P.Lx ℓ + (1 + (B : ℝ) * (N : ℝ)) * ‖P.C‖ ^ 2 * P.Ly ℓ)).mp
      (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))]

private lemma gammaMaxLB_le_gammaMax {B : ℕ} {Lx Ly Cnorm D E F G a b R : ℝ}
    (hB : 0 < B) (hLx : 0 < Lx) (hLy : 0 < Ly) (hE : 0 < E) (hF13 : 13 ≤ F)
    (hG : 0 < G) (ha : 0 < a) (hb : 0 < b) (hD_lb : 1 / 2 ≤ D) (hD_ub : D ≤ 1)
    (hR : a / b ≤ R) (hR0 : 0 ≤ R) :
    gammaMaxLB N B Lx Ly Cnorm E F G R ≤
      gammaMax N B Lx Ly Cnorm D E F G (cConst D F) a b := by
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  have hF0 : 0 < F := by linarith only [hF13]
  have hD0 : 0 < D := by linarith only [hD_lb]
  have hc0 : 0 < cConst D F := by rw [cConst_def]; positivity
  have hc1 : cConst D F < 1 := by
    rw [cConst_def, div_lt_one (by linarith only [hF0, hD0])]; linarith only [hF13, hD0]
  have hH_ub : G / F + E / D ≤ G / F + 2 * E := by
    have : E / D ≤ 2 * E := by rw [div_le_iff₀ hD0]; nlinarith only [hD_lb, hE]
    linarith only [this]
  have hH0 : 0 < G / F + E / D := by positivity
  rw [gammaMaxLB, gammaMax_def]; simp only [le_min_iff, min_le_iff]
  refine ⟨Or.inl le_rfl, Or.inr (Or.inl (div_le_div_of_nonneg_right (by norm_num) (by positivity))),
    Or.inr (Or.inr (Or.inl (div_le_div_of_nonneg_right hD_lb hE.le))),
    Or.inr (Or.inr (Or.inr (Or.inl (inv_anti₀ hH0 hH_ub)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith only [hc1])))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr le_rfl)))))⟩
  · rw [show D / (8 * F * (G / F + E / D) * cConst D F) =
        (2 * F + 2 * D) / (8 * F * (G / F + E / D)) by
      rw [cConst_def]; field_simp [hD0.ne', hF0.ne', hH0.ne', (by positivity : 2 * F + 2 * D ≠ 0)],
      div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hF0, hD0, hH0, hH_ub]
  · set Bcoef : ℝ := a / b + 2 * E + D * cConst D F
    have hdisc := gammaMax_disc_pos hD0 hE hc0 ha hb
    have hBcoef_pos : 0 < Bcoef := by dsimp only [Bcoef]; positivity
    have hsqrt_le : Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F) ≤ Bcoef :=
      Real.sqrt_le_iff.mpr ⟨hBcoef_pos.le, by nlinarith only [mul_pos hD0 (mul_pos hE hc0)]⟩
    have hden_pos : 0 < Bcoef + Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F) :=
      add_pos_of_pos_of_nonneg hBcoef_pos (Real.sqrt_nonneg _)
    rw [show (Bcoef - Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F)) / (2 * E * cConst D F) =
          2 * D / (Bcoef + Real.sqrt (Bcoef ^ 2 - 4 * D * E * cConst D F)) by
        rw [div_eq_div_iff (by positivity) hden_pos.ne']; nlinarith only [Real.sq_sqrt hdisc.le],
      div_le_div_iff₀ (by positivity) hden_pos]
    have hB_ub : Bcoef ≤ R + 2 * E + 1 := by
      dsimp only [Bcoef]; nlinarith only [hR, hD0, hD_ub, hc0, hc1]
    nlinarith only [hD_lb, hB_ub, hsqrt_le, hR0, hE]

/-- Existence of an admissible constant stepsize $\gamma_0 \in (0, \gamma_{\max,0})$ for
Theorem 1 (`5-Convergence.tex:72`). -/
theorem exists_admissible_gamma_zero {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p)
    (hC : P.HasPolyhedralConstraints) {B : ℕ} (hB : 0 < B) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < P.gammaMaxZero p B (fun _ ↦ γ₀) := by
  have h0 : 0 ≤ T := Nat.zero_le T
  have hLx := P.Lx_pos hConv hC h0; have hLy := P.Ly_pos hConv hC h0
  have hE := P.EAt_pos hConv hC hB h0; have hF13 := P.FAt_ge_thirteen hConv hC h0 (B := B)
  have hF := P.FAt_pos hConv hC h0 (B := B); have hG := P.GAt_pos hConv hC hB h0
  set R : ℝ := 16 * P.EAt B 0 * (P.GAt p B 0 / P.FAt p B 0 + 2 * P.EAt B 0) * P.FAt p B 0
  set L : ℝ := gammaMaxLB N B (P.Lx 0) (P.Ly 0) ‖P.C‖ (P.EAt B 0) (P.FAt p B 0) (P.GAt p B 0) R
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hLpos : 0 < L := gammaMaxLB_pos hB hLx hLy hE hF hG hR0
  refine ⟨L / 2, half_pos hLpos, ?_⟩
  set γc : ℕ → ℝ := fun _ ↦ L / 2
  have hD_lb := DAt_ge_half_of_le_gammaMaxLB hConv hC h0 (γ := γc) (half_le_self hLpos.le)
  have hD_ub := (P.DAt_lt_one (B := B) hConv hC h0 (γ := γc) (half_pos hLpos)).le
  have hD0 : 0 < P.DAt B γc 0 := by linarith only [hD_lb]
  have ha0 := P.aZeroAt_pos hConv hC (p := p) (B := B) (γ := γc)
  have hb0 := P.bZeroAt_pos hConv hC hB hD0 (p := p)
  have hab_le_R : P.aZeroAt p B γc / P.bZeroAt p B γc ≤ R := by
    rw [show P.aZeroAt p B γc / P.bZeroAt p B γc = 8 * P.EAt B 0 *
          (P.GAt p B 0 / P.FAt p B 0 + P.EAt B 0 / P.DAt B γc 0) * P.FAt p B 0 / P.DAt B γc 0 by
      rw [P.bZeroAt_def, bZero_def]; field_simp [ha0.ne', hD0.ne', (by positivity :
        8 * P.EAt B 0 * (P.GAt p B 0 / P.FAt p B 0 + P.EAt B 0 / P.DAt B γc 0) * P.FAt p B 0 ≠ 0)]]
    have hED : P.EAt B 0 / P.DAt B γc 0 ≤ 2 * P.EAt B 0 := by
      rw [div_le_iff₀ hD0]; nlinarith only [hD_lb, hE]
    calc _ ≤ 8 * P.EAt B 0 * (P.GAt p B 0 / P.FAt p B 0 + 2 * P.EAt B 0) *
            P.FAt p B 0 / (1 / 2) := by gcongr
      _ = R := by dsimp only [R]; ring
  rw [P.gammaMaxZero_def, P.cAt_def]
  exact (half_lt_self hLpos).trans_le (gammaMaxLB_le_gammaMax (N := N) (B := B) (Cnorm := ‖P.C‖)
    hB hLx hLy hE hF13 hG ha0 hb0 hD_lb hD_ub hab_le_R hR0)

private lemma aSeq_congr {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    {γ₁ γ₂ : ℕ → ℝ} {ℓ : ℕ} (h : ∀ j ≤ ℓ, γ₁ j = γ₂ j) :
    P.aSeq p LtTime Δ σ r B γ₁ ℓ = P.aSeq p LtTime Δ σ r B γ₂ ℓ := by
  induction ℓ with
  | zero => simp only [P.aSeq_zero, P.aZeroAt_def, P.DAt_def, h 0 le_rfl]
  | succ m ih =>
    simp only [P.aSeq_succ, P.rhoAt_def, P.cAt_def, P.VAt_def, P.DAt_def,
      ih (fun j hj ↦ h j (Nat.le_succ_of_le hj)), h m (Nat.le_succ m), h (m + 1) le_rfl]

private lemma gammaMaxAt_congr {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    {γ₁ γ₂ : ℕ → ℝ} {ℓ : ℕ} (h : ∀ j ≤ ℓ, γ₁ j = γ₂ j) :
    P.gammaMaxAt p LtTime Δ σ r B γ₁ ℓ = P.gammaMaxAt p LtTime Δ σ r B γ₂ ℓ := by
  cases ℓ with
  | zero =>
    simp only [P.gammaMaxAt_zero, P.gammaMaxZero_def, P.aZeroAt_def, P.bZeroAt_def,
      P.cAt_def, P.DAt_def, h 0 le_rfl]
  | succ m =>
    simp only [P.gammaMaxAt_succ, P.cAt_def, P.DAt_def, aSeq_congr h, h (m + 1) le_rfl]

/-- Existence of an admissible stepsize sequence $\gamma : \mathbb{N} \to \mathbb{R}$ satisfying
$0 < \gamma_\ell < \gamma_{\max,\ell}$ for all $\ell \ge 0$ (`5-Convergence.tex:206`). -/
theorem exists_admissible_gamma_seq {p LtTime Δ : ℝ} {σ : ℕ → ℝ} {r : ℕ → ℕ} {B : ℕ}
    (hConv : P.HasConvexObjectivesInf p) (hC : P.HasPolyhedralConstraints)
    (hTime : P.HasBoundedTimeVariationInf LtTime Δ σ) (hB : 0 < B) :
    ∃ γ : ℕ → ℝ, ∀ ℓ : ℕ, 0 < γ ℓ ∧ γ ℓ < P.gammaMaxAt p LtTime Δ σ r B γ ℓ := by
  classical
  have hstep : ∀ (n : ℕ) (γp : ℕ → ℝ),
      0 ≤ P.aSeq p LtTime Δ σ r B γp n * P.rhoAt p B γp n ^ ((r n : ℤ) - 1) →
      ∃ g : ℝ, 0 < g ∧
        let γn : ℕ → ℝ := fun j ↦ if j ≤ n then γp j else g
        g < P.gammaMaxAt p LtTime Δ σ r B γn (n + 1) ∧
          0 ≤ P.aSeq p LtTime Δ σ r B γn (n + 1) *
            P.rhoAt p B γn (n + 1) ^ ((r (n + 1) : ℤ) - 1) := by
    intro n γp hprev_nn
    have hCf := hConv.toFinite (n + 1); have hTf := hTime.toFinite (n + 1)
    have hLx := P.Lx_pos hCf hC le_rfl; have hLy := P.Ly_pos hCf hC le_rfl
    have hE := P.EAt_pos hCf hC hB le_rfl; have hF13 := P.FAt_ge_thirteen hCf hC le_rfl (B := B)
    have hF := P.FAt_pos hCf hC le_rfl (B := B); have hG := P.GAt_pos hCf hC hB le_rfl
    have hb := P.bAt_pos hC hB
    set prev := P.aSeq p LtTime Δ σ r B γp n * P.rhoAt p B γp n ^ ((r n : ℤ) - 1)
    set Vhalf := VConst B Δ LtTime (P.LJ (n + 1)) (σ (n + 1)) ‖P.C‖ (P.Mx (n + 1))
      (P.My (n + 1)) (Metric.diam P.xSet) (P.Lx (n + 1)) (P.Ly (n + 1)) (1 / 2)
      (P.EAt B (n + 1)) (P.FAt p B (n + 1)) (P.GAt p B (n + 1))
    have hVhalf_pos : 0 < Vhalf := by
      have hT := (P.hasBoundedTimeVariation_def (n + 1) LtTime Δ σ).mp hTf
      have hLJ := P.LJ_pos hCf hC le_rfl; have hMx := P.Mx_pos hCf hC le_rfl
      have hMy := P.My_pos hCf hC le_rfl; have hdiam := P.diam_xSet_pos hC
      have hσ := hT.2.2.1 (n + 1) le_rfl; have hLt := hT.1; have hΔ := hT.2.1
      dsimp only [Vhalf]; rw [VConst_def]; positivity
    set R := (prev + Vhalf) / P.bAt B
    have hR0 : 0 ≤ R := div_nonneg (add_nonneg hprev_nn hVhalf_pos.le) hb.le
    set L := gammaMaxLB N B (P.Lx (n + 1)) (P.Ly (n + 1)) ‖P.C‖
      (P.EAt B (n + 1)) (P.FAt p B (n + 1)) (P.GAt p B (n + 1)) R
    have hLpos : 0 < L := gammaMaxLB_pos hB hLx hLy hE hF hG hR0
    refine ⟨L / 2, half_pos hLpos, ?_⟩
    set γn : ℕ → ℝ := fun j ↦ if j ≤ n then γp j else L / 2
    have hγn_at : γn (n + 1) = L / 2 := by simp [γn]
    have hD_lb := DAt_ge_half_of_le_gammaMaxLB hCf hC le_rfl (γ := γn)
      (hγn_at.trans_le (half_le_self hLpos.le))
    have hD_ub := (P.DAt_lt_one (B := B) hCf hC le_rfl (hγn_at ▸ half_pos hLpos)).le
    have hD0 : 0 < P.DAt B γn (n + 1) := by linarith only [hD_lb]
    have hprev_eq : P.aSeq p LtTime Δ σ r B γn n * P.rhoAt p B γn n ^ ((r n : ℤ) - 1) = prev := by
      have hcg : ∀ j ≤ n, γn j = γp j := fun j hj ↦ by simp [γn, hj]
      rw [aSeq_congr hcg, show P.rhoAt p B γn n = P.rhoAt p B γp n by
        simp only [P.rhoAt_def, P.cAt_def, P.DAt_def, hcg n le_rfl]]
    have hV_le : P.VAt p LtTime Δ σ B γn (n + 1) ≤ Vhalf := by
      rw [P.VAt_def, VConst_def]; dsimp only [Vhalf]; rw [VConst_def]
      have hdiam := P.diam_xSet_pos hC
      have h2 : 8 * P.EAt B (n + 1) * (P.GAt p B (n + 1) / P.FAt p B (n + 1) +
            P.EAt B (n + 1) / P.DAt B γn (n + 1)) * P.FAt p B (n + 1) * (B : ℝ) ^ 2 *
            Metric.diam P.xSet ^ 2 * (P.Lx (n + 1) + P.Ly (n + 1) * ‖P.C‖ ^ 2) /
            (2 * P.DAt B γn (n + 1)) ≤
          8 * P.EAt B (n + 1) * (P.GAt p B (n + 1) / P.FAt p B (n + 1) +
            P.EAt B (n + 1) / (1 / 2)) * P.FAt p B (n + 1) * (B : ℝ) ^ 2 *
            Metric.diam P.xSet ^ 2 * (P.Lx (n + 1) + P.Ly (n + 1) * ‖P.C‖ ^ 2) /
            (2 * (1 / 2)) := by gcongr
      linarith only [h2]
    have ha_pos : 0 < P.aSeq p LtTime Δ σ r B γn (n + 1) := by
      rw [P.aSeq_succ, hprev_eq]; linarith only [hprev_nn, P.VAt_pos hCf hC hTf hB le_rfl hD0]
    have hab_le_R : P.aSeq p LtTime Δ σ r B γn (n + 1) / P.bAt B ≤ R := by
      dsimp only [R]; rw [P.aSeq_succ, hprev_eq]; gcongr
    have hlt_max : L / 2 < P.gammaMaxAt p LtTime Δ σ r B γn (n + 1) := by
      rw [P.gammaMaxAt_succ, P.cAt_def]
      exact (half_lt_self hLpos).trans_le (gammaMaxLB_le_gammaMax (N := N) (B := B)
        (Cnorm := ‖P.C‖) hB hLx hLy hE hF13 hG ha_pos hb hD_lb hD_ub hab_le_R hR0)
    have h5 := (gammaMax_unpack (P.gammaMaxAt_succ .. ▸ hγn_at ▸ hlt_max)).2.2.2.2.1
    exact ⟨hlt_max, mul_nonneg ha_pos.le
      (zpow_pos (P.rhoAt_pos (P.cAt_pos hCf hC le_rfl hD0) h5) _).le⟩
  obtain ⟨γ₀, hγ₀_pos, hγ₀_lt⟩ := exists_admissible_gamma_zero (P := P) (hConv.toFinite 0) hC hB
  have hbase_nn : 0 ≤ P.aSeq p LtTime Δ σ r B (fun _ ↦ γ₀) 0 *
      P.rhoAt p B (fun _ ↦ γ₀) 0 ^ ((r 0 : ℤ) - 1) := by
    have hCf := hConv.toFinite 0
    have h2 := (gammaMax_unpack (P.gammaMaxZero_def .. ▸ hγ₀_lt)).2.1
    have h5 := (gammaMax_unpack (P.gammaMaxZero_def .. ▸ hγ₀_lt)).2.2.2.2.1
    rw [P.aSeq_zero]
    exact mul_nonneg (P.aZeroAt_pos hCf hC).le (zpow_pos (P.rhoAt_pos
      (P.cAt_pos hCf hC le_rfl (P.DAt_pos (γ := fun _ ↦ γ₀) hCf hC le_rfl h2)) h5) _).le
  let build : ∀ n : ℕ, { f : ℕ → ℝ //
      (∀ j ≤ n, 0 < f j ∧ f j < P.gammaMaxAt p LtTime Δ σ r B f j) ∧
      0 ≤ P.aSeq p LtTime Δ σ r B f n * P.rhoAt p B f n ^ ((r n : ℤ) - 1) } :=
    Nat.rec ⟨fun _ ↦ γ₀, fun j hj ↦ by
        obtain rfl : j = 0 := Nat.le_zero.mp hj
        exact ⟨hγ₀_pos, by simpa [P.gammaMaxAt_zero] using hγ₀_lt⟩, hbase_nn⟩
      fun n ih ↦
        let g := Classical.choose (hstep n ih.1 ih.2.2)
        have hg := Classical.choose_spec (hstep n ih.1 ih.2.2)
        ⟨fun j ↦ if j ≤ n then ih.1 j else g, fun j hj ↦ by
          by_cases hjn : j ≤ n
          · have hcg : ∀ i ≤ j, (if i ≤ n then ih.1 i else g) = ih.1 i :=
              fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ (h (hi.trans hjn)).elim
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hjn).elim, gammaMaxAt_congr hcg]
            exact ih.2.1 j hjn
          · obtain rfl : j = n + 1 := by omega
            simp only [Nat.not_succ_le_self, ↓reduceIte]; exact ⟨hg.1, hg.2.1⟩, hg.2.2⟩
  have hbuild_agree : ∀ {m n j : ℕ}, j ≤ m → m ≤ n → (build n).1 j = (build m).1 j := by
    intro m n j hjm hmn
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ k hmk ih =>
      change (if j ≤ k then (build k).1 j else _) = (build m).1 j
      rw [ite_eq_left_iff.mpr fun h ↦ (h (hjm.trans hmk)).elim, ih]
  refine ⟨fun ℓ ↦ (build ℓ).1 ℓ, fun ℓ ↦ ?_⟩
  rw [gammaMaxAt_congr (fun j hj ↦ (hbuild_agree le_rfl hj).symm)]
  exact (build ℓ).2.1 ℓ le_rfl

end AdmissibleGamma

end Papers.arxiv_2312_00646
