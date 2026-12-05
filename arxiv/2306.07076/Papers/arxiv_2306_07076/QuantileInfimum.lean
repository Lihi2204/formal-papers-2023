module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.DiskMassBound

/-!
# Radial-Quantile Infimum Reformulations of $T^*_{c_2}$

Formalizes Corollary 2.4 (2) (`corapplica1` (2), `\eqref{atheta}`, `\eqref{tdeuxd}`) and its
centered radial specialization in Section 2 of Patrick Maheux, *"Upper bounds for the blow-up time
of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksUpperBoundTwoPoint_eq_quantile_inf`:
  centerwise quantile identity
  $T^*_{c_2}(z) = \frac{1}{4 \ln(1 + (M - 8\pi)/(2M))}
  \inf_{\theta \in (0, 1)} \frac{[g_z^\leftarrow(a^\theta)]^2}{1 - \theta}$.
* `Papers.arxiv_2306_07076.pksUpperBoundTwo_eq_quantile_inf`:
  global quantile identity for $T^*_{c_2}(n_0)$ over $(z, \theta) \in \mathbb{R}^2 \times (0, 1)$.
* `Papers.arxiv_2306_07076.pksUpperBoundTwo_eq_quantile_inf_of_radiallyNonincreasingAt`:
  single-center quantile formula for $T^*_{c_2}(n_0)$ when $n_0$ is radially non-increasing around
  $z_0$.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * `corapplica1` (2), `\eqref{atheta}`, `\eqref{tdeuxd}` (`lines 1047–1094`, `1384–1530`):
    `pksUpperBoundTwoPoint_eq_quantile_inf`, `pksUpperBoundTwo_eq_quantile_inf`,
    `pksUpperBoundTwo_eq_quantile_inf_of_radiallyNonincreasingAt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### Radial-Quantile Infimum Formulas for `T^*_{c_2}` -/

section QuantileInfimum

/-- **Quantile reformulation at a fixed center `z`:** expresses $T^*_{c_2}(z)$ as an infimum
over radial quantiles $\theta \in (0, 1)$. -/
theorem pksUpperBoundTwoPoint_eq_quantile_inf {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) (z : EuclideanSpace ℝ (Fin 2)) :
    (pksUpperBoundTwoPoint n₀ z).toReal =
      (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
        (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
        sInf ((fun θ : ℝ ↦
          pksRadialQuantile n₀ z
            (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ θ) ^ 2 /
            (1 - θ)) '' Set.Ioo 0 1) ∧
      pksUpperBoundTwoPoint n₀ z = ENNReal.ofReal
        ((4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
          sInf ((fun θ : ℝ ↦
            pksRadialQuantile n₀ z
              (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ θ) ^ 2 /
              (1 - θ)) '' Set.Ioo 0 1)) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set L : ℝ := pksThresholdMass M
  set a : ℝ := pksThresholdRatio M
  have hM_pos : 0 < M := by linarith [pi_pos]
  have hL_pos : 0 < L := pksThresholdMass_pos hM
  have ha_pos : 0 < a := pksThresholdRatio_pos hM
  have ha_lt : a < 1 := pksThresholdRatio_lt_one hM
  have hlog_inv : Real.log (1 + (M - 8 * π) / (2 * M)) = -Real.log a := by
    rw [← inv_pksThresholdRatio hM, Real.log_inv]
  have hlog_pos : 0 < Real.log (1 + (M - 8 * π) / (2 * M)) := log_inv_pksThresholdRatio_pos hM
  have ha_neg : Real.log a < 0 := Real.log_neg ha_pos ha_lt
  have ha_mul_M : a * M = L := by
    rw [show a = pksThresholdRatio M from rfl, pksThresholdRatio_eq_div hM_pos.ne',
      div_mul_cancel₀ _ hM_pos.ne']
  set S_q : Set ℝ := (fun θ : ℝ ↦ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1
  have hS_ne : S_q.Nonempty := ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩
  set c : ℝ := (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (by positivity) hlog_pos)
  set Ttilde : ℝ := c * sInf S_q
  have hTtilde_nn : 0 ≤ Ttilde := mul_nonneg hc_pos.le (Real.sInf_nonneg fun y hy ↦ by
    rcases hy with ⟨θ, hθ, rfl⟩
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hθ.2.le))
  have h_le_tilde : (pksUpperBoundTwoPoint n₀ z).toReal ≤ Ttilde := by
    have h_forall : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (pksUpperBoundTwoPoint n₀ z).toReal / c ≤
          pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ) := by
      intro θ hθ
      have hm0 : 0 < a ^ θ := Real.rpow_pos_of_pos ha_pos θ
      have hm1 : a ^ θ < 1 := Real.rpow_lt_one ha_pos.le ha_lt hθ.1
      have hgt_a : a < a ^ θ := by
        nth_rw 1 [← Real.rpow_one a]
        exact Real.rpow_lt_rpow_of_exponent_gt ha_pos ha_lt hθ.2
      set ρ_star : ℝ := pksRadialQuantile n₀ z (a ^ θ)
      have hρ_pos : 0 < ρ_star := pksRadialQuantile_pos hn₀_int hM_pos z hm0 hm1
      have hcdf_eq : pksRadialCdf n₀ z ρ_star = a ^ θ :=
        pksRadialCdf_pksRadialQuantile hn₀_int hM_pos z hm0 hm1
      have hmass_eq : pksDiskMass n₀ z ρ_star = M * a ^ θ := by
        rw [pksRadialCdf_def, div_eq_iff hM_pos.ne'] at hcdf_eq
        linarith
      have hL_lt : L < pksDiskMass n₀ z ρ_star := by
        rw [hmass_eq, ← ha_mul_M, mul_comm a M]
        exact mul_lt_mul_of_pos_left hgt_a hM_pos
      have h_iInf : pksUpperBoundTwoPoint n₀ z ≤ ENNReal.ofReal
          (ρ_star ^ 2 / (4 * Real.log (pksDiskMass n₀ z ρ_star / L))) := by
        rw [pksUpperBoundTwoPoint_def]
        refine le_trans (iInf_le _ ⟨ρ_star, hρ_pos⟩) ?_
        split_ifs with hcond
        · exact le_rfl
        · exact absurd hL_lt hcond
      have hlog_eq : Real.log (pksDiskMass n₀ z ρ_star / L) =
          (1 - θ) * Real.log (1 + (M - 8 * π) / (2 * M)) := by
        have hdiv_eq : pksDiskMass n₀ z ρ_star / L = a ^ (θ - 1) := by
          rw [hmass_eq, ← ha_mul_M, mul_comm a M,
            mul_div_mul_left _ _ hM_pos.ne', Real.rpow_sub ha_pos, Real.rpow_one]
        rw [hdiv_eq, Real.log_rpow ha_pos, hlog_inv]
        ring
      have hterm_eq : ρ_star ^ 2 / (4 * Real.log (pksDiskMass n₀ z ρ_star / L)) =
          c * (ρ_star ^ 2 / (1 - θ)) := by
        rw [hlog_eq]
        dsimp only [c]
        have h1θ : 1 - θ ≠ 0 := (sub_pos.mpr hθ.2).ne'
        have hlogne : Real.log (1 + (M - 8 * π) / (2 * M)) ≠ 0 := hlog_pos.ne'
        field_simp
      have hreal := ENNReal.toReal_le_of_le_ofReal
        (mul_nonneg hc_pos.le (div_nonneg (sq_nonneg ρ_star) (sub_pos.mpr hθ.2).le))
        (hterm_eq ▸ h_iInf)
      exact (div_le_iff₀' hc_pos).mpr hreal
    have hinf_le : (pksUpperBoundTwoPoint n₀ z).toReal / c ≤ sInf S_q :=
      le_csInf hS_ne fun y hy ↦ by
        rcases hy with ⟨θ, hθ, rfl⟩
        exact h_forall θ hθ
    exact (div_le_iff₀' hc_pos).mp hinf_le
  have h_tilde_le_ENN : ENNReal.ofReal Ttilde ≤ pksUpperBoundTwoPoint n₀ z := by
    rw [pksUpperBoundTwoPoint_def]
    refine le_iInf fun ρ ↦ ?_
    have hρ_pos : 0 < ρ.1 := ρ.2
    split_ifs with hLρ
    · refine ENNReal.ofReal_le_ofReal ?_
      change L < pksDiskMass n₀ z ρ.1 at hLρ
      have hcase_lt1 : ∀ r > 0, L < pksDiskMass n₀ z r → pksRadialCdf n₀ z r < 1 →
          Ttilde ≤ r ^ 2 / (4 * Real.log (pksDiskMass n₀ z r / L)) := by
        intro r hr_pos hLr hcdf_lt
        have hcdf_gt : a < pksRadialCdf n₀ z r := by
          rw [pksRadialCdf_def, lt_div_iff₀ hM_pos]
          linarith [ha_mul_M]
        have hcdf_pos : 0 < pksRadialCdf n₀ z r := ha_pos.trans hcdf_gt
        set θ : ℝ := Real.log (pksRadialCdf n₀ z r) / Real.log a
        have hθ_pos : 0 < θ :=
          div_pos_of_neg_of_neg (Real.log_neg hcdf_pos hcdf_lt) ha_neg
        have hθ_lt : θ < 1 := by
          rw [div_lt_one_of_neg ha_neg]
          exact Real.log_lt_log ha_pos hcdf_gt
        have ha_pow : a ^ θ = pksRadialCdf n₀ z r := by
          rw [Real.rpow_def_of_pos ha_pos, mul_div_cancel₀ _ ha_neg.ne,
            Real.exp_log hcdf_pos]
        have hq_le : pksRadialQuantile n₀ z (a ^ θ) ≤ r := by
          rw [pksRadialQuantile_le_iff hn₀_int hn₀_nn hM_pos z (ha_pow ▸ hcdf_pos)
            (ha_pow ▸ hcdf_lt) hr_pos, ha_pow]
        have h1θ_eq : 1 - θ = Real.log (pksDiskMass n₀ z r / L) /
            Real.log (1 + (M - 8 * π) / (2 * M)) := by
          have hdiv_eq : pksDiskMass n₀ z r / L = pksRadialCdf n₀ z r / a := by
            rw [pksRadialCdf_def, ← ha_mul_M]
            change pksDiskMass n₀ z r / (a * M) = pksDiskMass n₀ z r / M / a
            have hMne : M ≠ 0 := hM_pos.ne'
            have hane : a ≠ 0 := ha_pos.ne'
            field_simp
          rw [hdiv_eq, Real.log_div hcdf_pos.ne' ha_pos.ne', hlog_inv]
          dsimp only [θ]
          have hlogane : Real.log a ≠ 0 := ha_neg.ne
          field_simp
          ring
        have hS_le : sInf S_q ≤ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ) :=
          csInf_le
            ⟨0, fun _ ⟨_, h, heq⟩ ↦ heq ▸ div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.2.le)⟩
            ⟨θ, ⟨hθ_pos, hθ_lt⟩, rfl⟩
        calc Ttilde = c * sInf S_q := rfl
          _ ≤ c * (pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) :=
              mul_le_mul_of_nonneg_left hS_le hc_pos.le
          _ ≤ c * (r ^ 2 / (1 - θ)) := by
              have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
              have hq_nn : 0 ≤ pksRadialQuantile n₀ z (a ^ θ) :=
                (pksRadialQuantile_pos hn₀_int hM_pos z (ha_pow ▸ hcdf_pos)
                  (ha_pow ▸ hcdf_lt)).le
              gcongr
          _ = r ^ 2 / (4 * Real.log (pksDiskMass n₀ z r / L)) := by
              rw [h1θ_eq]
              dsimp only [c]
              set A₁ : ℝ := Real.log (1 + (M - 8 * π) / (2 * M))
              set A₂ : ℝ := Real.log (pksDiskMass n₀ z r / L)
              have hA₁ : A₁ ≠ 0 := hlog_pos.ne'
              have hA₂ : A₂ ≠ 0 := (Real.log_pos ((one_lt_div hL_pos).mpr hLr)).ne'
              field_simp
      have hcdf_le1 : pksRadialCdf n₀ z ρ.1 ≤ 1 :=
        pksRadialCdf_le_one hn₀_int hn₀_nn hM_pos z ρ.1
      rcases lt_or_eq_of_le hcdf_le1 with hlt1 | heq1
      · exact hcase_lt1 ρ.1 hρ_pos hLρ hlt1
      · set S1 : Set ℝ := {r : ℝ | 0 < r ∧ pksRadialCdf n₀ z r = 1}
        have hS1_ne : S1.Nonempty := ⟨ρ.1, hρ_pos, heq1⟩
        set ρ₀ : ℝ := sInf S1
        have hρ₀_pos : 0 < ρ₀ := by
          have h0 : pksRadialCdf n₀ z 0 = 0 := pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl
          have hev : ∀ᶠ r in 𝓝 0, pksRadialCdf n₀ z r < 1 :=
            (continuous_pksRadialCdf hn₀_int z).continuousAt.eventually
              (by rw [h0]; exact Iio_mem_nhds zero_lt_one)
          obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hev
          refine hδ_pos.trans_le (le_csInf hS1_ne fun r hr ↦ ?_)
          by_contra hlt
          push Not at hlt
          have hlt1' := hδ (by rwa [Real.dist_eq, sub_zero, abs_of_pos hr.1])
          linarith [hr.2]
        have hρ₀_le : ρ₀ ≤ ρ.1 := csInf_le (s := S1) ⟨0, fun _ h ↦ h.1.le⟩ ⟨hρ_pos, heq1⟩
        have hρ₀_eq : pksRadialCdf n₀ z ρ₀ = 1 := by
          have hS1_eq : S1 = {r : ℝ | 0 ≤ r ∧ pksRadialCdf n₀ z r = 1} := by
            ext r
            simp only [S1, Set.mem_ofPred_eq]
            refine ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨?_, h.2⟩⟩
            rcases eq_or_lt_of_le h.1 with rfl | hpos
            · have := pksRadialCdf_eq_zero_of_nonpos n₀ z le_rfl
              linarith
            · exact hpos
          have hclosed : IsClosed S1 := by
            rw [hS1_eq]
            exact isClosed_Ici.inter
              (isClosed_eq (continuous_pksRadialCdf hn₀_int z) continuous_const)
          have hmem := hclosed.csInf_mem hS1_ne ⟨0, fun _ h ↦ h.1.le⟩
          exact hmem.2
        have hmass_eq_M : pksDiskMass n₀ z ρ.1 = M := by
          rw [pksRadialCdf_def, div_eq_one_iff_eq hM_pos.ne'] at heq1
          exact heq1
        let seq : ℕ → ℝ := fun n ↦ (1 - ((n : ℝ) + 2)⁻¹) * ρ₀
        have hseq_pos (n : ℕ) : 0 < seq n := by
          have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have hinv : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
          exact mul_pos (sub_pos.mpr hinv) hρ₀_pos
        have hseq_lt (n : ℕ) : seq n < ρ₀ := by
          have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := by positivity
          nlinarith
        have hseq_cdf_lt (n : ℕ) : pksRadialCdf n₀ z (seq n) < 1 := by
          refine lt_of_le_of_ne
            (pksRadialCdf_le_one hn₀_int hn₀_nn hM_pos z (seq n)) fun h1 ↦ ?_
          have hle := csInf_le (s := S1) ⟨0, fun _ h ↦ h.1.le⟩ ⟨hseq_pos n, h1⟩
          linarith [hseq_lt n]
        have hseq_tend : Tendsto seq atTop (𝓝 ρ₀) := by
          have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 :
              Tendsto (fun n : ℕ ↦ (1 - ((n : ℝ) + 2)⁻¹) * ρ₀) atTop (𝓝 ((1 - 0) * ρ₀)) :=
            (tendsto_const_nhds.sub hinv0).mul tendsto_const_nhds
          simpa using h1
        have hmass_tend : Tendsto (fun n : ℕ ↦ pksDiskMass n₀ z (seq n)) atTop (𝓝 M) := by
          have hM0 : pksDiskMass n₀ z ρ₀ = M := by
            rw [pksRadialCdf_def, div_eq_one_iff_eq hM_pos.ne'] at hρ₀_eq
            exact hρ₀_eq
          rw [← hM0]
          exact (continuous_pksDiskMass hn₀_int z).continuousAt.tendsto.comp hseq_tend
        have hlog_M_pos : 0 < Real.log (M / L) :=
          Real.log_pos ((one_lt_div hL_pos).mpr (pksThresholdMass_lt_self hM))
        have hterm_tend : Tendsto (fun n : ℕ ↦
            seq n ^ 2 / (4 * Real.log (pksDiskMass n₀ z (seq n) / L))) atTop
            (𝓝 (ρ₀ ^ 2 / (4 * Real.log (M / L)))) := by
          refine (hseq_tend.pow 2).div ?_ (mul_ne_zero (by positivity) hlog_M_pos.ne')
          refine tendsto_const_nhds.mul ?_
          exact (Real.continuousAt_log (div_pos hM_pos hL_pos).ne').tendsto.comp
            (hmass_tend.div_const L)
        have hL_lt_M : L < M := pksThresholdMass_lt_self hM
        have hev_le : ∀ᶠ n : ℕ in atTop,
            Ttilde ≤ seq n ^ 2 / (4 * Real.log (pksDiskMass n₀ z (seq n) / L)) := by
          filter_upwards [hmass_tend.eventually (Ioi_mem_nhds hL_lt_M)] with n hn
          exact hcase_lt1 (seq n) (hseq_pos n) hn (hseq_cdf_lt n)
        have hTtilde_le_ρ₀ : Ttilde ≤ ρ₀ ^ 2 / (4 * Real.log (M / L)) :=
          le_of_tendsto_of_tendsto tendsto_const_nhds hterm_tend hev_le
        refine hTtilde_le_ρ₀.trans ?_
        rw [hmass_eq_M]
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hρ₀_le) (by positivity)
    · exact le_top
  have h_eq_ENN : pksUpperBoundTwoPoint n₀ z = ENNReal.ofReal Ttilde :=
    le_antisymm
      (by
        rw [← ENNReal.ofReal_toReal (pksUpperBoundTwoPoint_lt_top hn₀_int hM z).ne]
        exact ENNReal.ofReal_le_ofReal h_le_tilde)
      h_tilde_le_ENN
  have h_toReal : (pksUpperBoundTwoPoint n₀ z).toReal = Ttilde := by
    rw [h_eq_ENN, ENNReal.toReal_ofReal hTtilde_nn]
  dsimp only [Ttilde, c, S_q, a, M] at h_toReal h_eq_ENN ⊢
  exact ⟨h_toReal, h_eq_ENN⟩

/-- **Global quantile reformulation of `T^*_{c_2}`:** expresses $T^*_{c_2}(n_0)$ as an infimum
over centers and radial quantiles $(z, \theta) \in \mathbb{R}^2 \times (0, 1)$. -/
theorem pksUpperBoundTwo_eq_quantile_inf {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) :
    (pksUpperBoundTwo n₀).toReal =
      (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
        (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
        sInf ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
          pksRadialQuantile n₀ p.1
            (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ p.2) ^ 2 /
            (1 - p.2)) '' (Set.univ ×ˢ Set.Ioo 0 1)) ∧
      pksUpperBoundTwo n₀ = ENNReal.ofReal
        ((4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
          sInf ((fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            pksRadialQuantile n₀ p.1
              (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ p.2) ^ 2 /
              (1 - p.2)) '' (Set.univ ×ˢ Set.Ioo 0 1))) := by
  set M : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x
  set a : ℝ := pksThresholdRatio M
  set c : ℝ := (4 * Real.log (1 + (M - 8 * π) / (2 * M)))⁻¹
  have hc_pos : 0 < c :=
    inv_pos.mpr (mul_pos (by positivity) (log_inv_pksThresholdRatio_pos hM))
  set S_all : Set ℝ :=
    (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      pksRadialQuantile n₀ p.1 (a ^ p.2) ^ 2 / (1 - p.2)) '' (Set.univ ×ˢ Set.Ioo 0 1)
  have hS_ne : S_all.Nonempty :=
    ⟨_, ⟨(0, 1 / 2), ⟨Set.mem_univ _, by norm_num, by norm_num⟩, rfl⟩⟩
  have hS_nn : 0 ≤ sInf S_all := Real.sInf_nonneg fun y hy ↦ by
    rcases hy with ⟨p, hp, rfl⟩
    exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hp.2.2.le)
  have h_le1 : pksUpperBoundTwo n₀ ≤ ENNReal.ofReal (c * sInf S_all) := by
    have h_forall : ∀ z : EuclideanSpace ℝ (Fin 2), ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (pksUpperBoundTwo n₀).toReal / c ≤ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ) := by
      intro z θ hθ
      have hz_le : pksUpperBoundTwo n₀ ≤ pksUpperBoundTwoPoint n₀ z := by
        rw [pksUpperBoundTwo_def]; exact iInf_le _ z
      have hreal_le : (pksUpperBoundTwo n₀).toReal ≤ (pksUpperBoundTwoPoint n₀ z).toReal :=
        ENNReal.toReal_mono (pksUpperBoundTwoPoint_lt_top hn₀_int hM z).ne hz_le
      have hz_eq := (pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM z).1
      have hS_z_le : sInf ((fun θ : ℝ ↦ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) ''
          Set.Ioo 0 1) ≤ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ) :=
        csInf_le
          ⟨0, fun _ ⟨_, h, heq⟩ ↦ heq ▸ div_nonneg (sq_nonneg _) (sub_nonneg.mpr h.2.le)⟩
          ⟨θ, hθ, rfl⟩
      rw [div_le_iff₀' hc_pos]
      have hmul : c * sInf ((fun θ : ℝ ↦ pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) ''
          Set.Ioo 0 1) ≤ c * (pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) :=
        mul_le_mul_of_nonneg_left hS_z_le hc_pos.le
      dsimp only [c, a, M] at hmul ⊢
      exact hreal_le.trans (hz_eq.trans_le hmul)
    have hinf_le : (pksUpperBoundTwo n₀).toReal / c ≤ sInf S_all :=
      le_csInf hS_ne fun y hy ↦ by
        rcases hy with ⟨⟨z, θ⟩, hp, rfl⟩
        exact h_forall z θ hp.2
    have hreal : (pksUpperBoundTwo n₀).toReal ≤ c * sInf S_all :=
      (div_le_iff₀' hc_pos).mp hinf_le
    rw [← ENNReal.ofReal_toReal (pksUpperBoundTwo_lt_top hn₀_int hM).ne]
    exact ENNReal.ofReal_le_ofReal hreal
  have h_le2 : ENNReal.ofReal (c * sInf S_all) ≤ pksUpperBoundTwo n₀ := by
    rw [pksUpperBoundTwo_def]
    refine le_iInf fun z ↦ ?_
    have hz_eq := (pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM z).2
    have hmul : c * sInf S_all ≤ c * sInf ((fun θ : ℝ ↦
        pksRadialQuantile n₀ z (a ^ θ) ^ 2 / (1 - θ)) '' Set.Ioo 0 1) := by
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      refine csInf_le_csInf ⟨0, fun _ ⟨_, hp, heq⟩ ↦ heq ▸ div_nonneg (sq_nonneg _)
          (sub_nonneg.mpr hp.2.2.le)⟩ ⟨_, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩ ?_
      rintro _ ⟨θ, hθ, rfl⟩
      exact ⟨(z, θ), ⟨Set.mem_univ _, hθ⟩, rfl⟩
    have henn := ENNReal.ofReal_le_ofReal hmul
    dsimp only [c, a, M] at henn ⊢
    exact henn.trans hz_eq.symm.le
  have h_eq : pksUpperBoundTwo n₀ = ENNReal.ofReal (c * sInf S_all) := le_antisymm h_le1 h_le2
  have h_toReal : (pksUpperBoundTwo n₀).toReal = c * sInf S_all := by
    rw [h_eq, ENNReal.toReal_ofReal (mul_nonneg hc_pos.le hS_nn)]
  dsimp only [c, S_all, a, M] at h_toReal h_eq ⊢
  exact ⟨h_toReal, h_eq⟩

/-- **Centered radial quantile formula for `T^*_{c_2}`**: if `n₀ ∈ L¹(ℝ²)` is a.e. nonnegative,
has supercritical mass `M > 8π`, and is radially non-increasing around `z₀`, then
`pksUpperBoundTwo n₀` reduces to the single-variable quantile infimum centered at `z₀`. -/
theorem pksUpperBoundTwo_eq_quantile_inf_of_radiallyNonincreasingAt
    {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hn₀_int : Integrable n₀) (hn₀_nn : 0 ≤ᵐ[volume] n₀)
    (hM : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) {z₀ : EuclideanSpace ℝ (Fin 2)}
    (hrd : IsRadiallyNonincreasingAt n₀ z₀) :
    (pksUpperBoundTwo n₀).toReal =
      (4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
        (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
        sInf ((fun θ : ℝ ↦
          pksRadialQuantile n₀ z₀
            (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ θ) ^ 2 /
            (1 - θ)) '' Set.Ioo 0 1) ∧
      pksUpperBoundTwo n₀ = ENNReal.ofReal
        ((4 * Real.log (1 + ((∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) - 8 * π) /
          (2 * ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x)))⁻¹ *
          sInf ((fun θ : ℝ ↦
            pksRadialQuantile n₀ z₀
              (pksThresholdRatio (∫ x : EuclideanSpace ℝ (Fin 2), n₀ x) ^ θ) ^ 2 /
              (1 - θ)) '' Set.Ioo 0 1)) := by
  rw [pksUpperBoundTwo_eq_center_of_radiallyNonincreasingAt hn₀_int hM hrd]
  exact pksUpperBoundTwoPoint_eq_quantile_inf hn₀_int hn₀_nn hM z₀

end QuantileInfimum

end Papers.arxiv_2306_07076

end
