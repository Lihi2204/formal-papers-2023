module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alissen Peterson, Jhoana P. Romero-Leiton,
   Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the Impact of Mutations and
   Horizontal Gene Transfer on the AMR Control: A Mathematical Model", arXiv:2302.02280,
   https://arxiv.org/abs/2302.02280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02280.Stability

/-!
# Parameter Stability Regions and *E. coli* Case Study Witnesses

Formalization of the five parameter stability regions $\mathbf{R}_1$–$\mathbf{R}_5$ in the
$(R_s, R_r)$ plane and concrete *E. coli* surveillance parameter witnesses from Section 5, under
standard Lean axioms.

## Main declarations

* **Stability regions**: `table2_regionR1`, `table2_regionR2`, `table2_regionR3`,
  `table2_regionR4`, `table2_regionR5`.
* **Section 5 *E. coli* parameter witnesses**: `witness_northEurope_gentamicin_R1`,
  `witness_regionR2`, `witness_regionR3`, `witness_regionR4`,
  `witness_southEurope_amoxicillin_RISH_R5`.

## Source correspondence

* `Main.tex` (`arXiv:2302.02280v2`):
  * Section 3.2: regions
    $\mathbf{R}_1$–$\mathbf{R}_5$ and qualitative equilibrium regimes.
  * Section 5: dimensional *E. coli* parameter benchmarks
    across European regions, antibiotics, and host immune categories.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2302_02280

/-! ## 6. Stability Regions and Section 5 Parameter Witnesses -/

section StabilityRegionsAndWitnesses

/-- Region $\mathbf{R}_1$ ($R_s < 1, R_r < 1$): $\mathbf{P}_0$ is the unique equilibrium in
`omegaRegion` and is locally asymptotically stable both in $\mathbb{R}^2$ and in `omegaRegion`. -/
theorem table2_regionR1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₀ : 0 ≤ h1) (hh1₁ : h1 < 1) (hh2₀ : 0 ≤ h2) (hh2₁ : h2 < 1)
    (hRs : thresholdRs betas alpha gamma q h1 < 1) (hRr : thresholdRr betar gamma < 1) :
    ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion eqP0 ∧
      ¬ (eqP1 betar gamma ∈ omegaRegion ∧ eqP1 betar gamma ≠ eqP0) ∧
      ∀ p ∈ omegaRegion, amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) ↔
        p = eqP0 := by
  have hh1 : h1 ∈ Icc (0 : ℝ) 1 := ⟨hh1₀, hh1₁.le⟩
  have hh2 : h2 ∈ Icc (0 : ℝ) 1 := ⟨hh2₀, hh2₁.le⟩
  refine ⟨(isLocallyAsymptoticallyStable_eqP0_iff hbs hbr ha hg hq hh1 hh2).mpr ⟨hRs, hRr⟩,
    (isLocallyAsymptoticallyStableIn_omegaRegion_eqP0_iff hbs hbr ha hg hq hh1 hh2).mpr
      ⟨hRs.le, hRr.le⟩,
    fun h ↦ by linarith [(eqP1_mem_omegaRegion_and_ne_eqP0_iff hbr hg).mp h], fun p hp ↦ ?_⟩
  rw [amrDimlessField_eq_zero_mem_omegaRegion_iff hbs hbr hbeta ha hg hq hh1₁ hh2₁ hp]
  constructor
  · rintro (rfl | ⟨h, _⟩ | ⟨h, _⟩)
    · rfl
    · linarith
    · linarith
  · exact Or.inl

/-- Region $\mathbf{R}_2$ ($R_s < 1, R_r > 1$): $\mathbf{P}_0$ is unstable, $\mathbf{P}_1 \in
\Omega$ is locally asymptotically stable, and $\mathbf{P}^*$ does not exist in $\Omega$. -/
theorem table2_regionR2 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₀ : 0 ≤ h1) (hh1₁ : h1 < 1) (hh2₀ : 0 ≤ h2) (hh2₁ : h2 < 1)
    (hRs : thresholdRs betas alpha gamma q h1 < 1) (hRr : 1 < thresholdRr betar gamma) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion eqP0 ∧
      (eqP1 betar gamma ∈ omegaRegion ∧ 0 < (eqP1 betar gamma).2) ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqP1 betar gamma) ∧
      ∀ p ∈ omegaRegion, amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) ↔
        p = eqP0 ∨ p = eqP1 betar gamma := by
  have hh1 : h1 ∈ Icc (0 : ℝ) 1 := ⟨hh1₀, hh1₁.le⟩
  have hh2 : h2 ∈ Icc (0 : ℝ) 1 := ⟨hh2₀, hh2₁.le⟩
  have hhs := thresholdHs_nonneg ha hg hq.le hh1₁.le hh2₁.le
  have hcond : (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma :=
    ((div_lt_one (by linarith)).mpr (by linarith)).trans hRr
  refine ⟨not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1₁.le hh2₁.le (Or.inr hRr.le),
    not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1₁.le (Or.inr hRr),
    (eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr,
    isLocallyAsymptoticallyStable_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr hcond,
    isLocallyAsymptoticallyStableIn_omegaRegion_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr hcond,
    fun p hp ↦ ?_⟩
  rw [amrDimlessField_eq_zero_mem_omegaRegion_iff hbs hbr hbeta ha hg hq hh1₁ hh2₁ hp]
  constructor
  · rintro (rfl | ⟨_, rfl⟩ | ⟨h, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · linarith
  · exact fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (Or.inl ⟨hRr, h1⟩)

/-- Region $\mathbf{R}_3$ ($R_s > 1, R_r > (R_s + h_s) / (1 + h_s)$): $\mathbf{P}_0$ is
unstable, $\mathbf{P}_1 \in \Omega$ is locally asymptotically stable, and $\mathbf{P}^*$ does
not exist in $\Omega$. -/
theorem table2_regionR3 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₀ : 0 ≤ h1) (hh1₁ : h1 < 1) (hh2₀ : 0 ≤ h2) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hRr : (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion eqP0 ∧
      (eqP1 betar gamma ∈ omegaRegion ∧ 0 < (eqP1 betar gamma).2) ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqP1 betar gamma) ∧
      ∀ p ∈ omegaRegion, amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) ↔
        p = eqP0 ∨ p = eqP1 betar gamma := by
  have hh1 : h1 ∈ Icc (0 : ℝ) 1 := ⟨hh1₀, hh1₁.le⟩
  have hh2 : h2 ∈ Icc (0 : ℝ) 1 := ⟨hh2₀, hh2₁.le⟩
  have hhs := thresholdHs_nonneg ha hg hq.le hh1₁.le hh2₁.le
  have hRr_gt : 1 < thresholdRr betar gamma :=
    ((one_lt_div (by linarith)).mpr (by linarith)).trans hRr
  have hnot_cond : ¬ (thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1) := by
    have := (div_lt_iff₀ (by linarith : 0 < 1 + thresholdHs alpha gamma q h1 h2)).mp hRr
    linarith
  refine ⟨not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1₁.le hh2₁.le (Or.inr hRr_gt.le),
    not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1₁.le (Or.inr hRr_gt),
    (eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr_gt,
    isLocallyAsymptoticallyStable_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr_gt hRr,
    isLocallyAsymptoticallyStableIn_omegaRegion_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr_gt hRr,
    fun p hp ↦ ?_⟩
  rw [amrDimlessField_eq_zero_mem_omegaRegion_iff hbs hbr hbeta ha hg hq hh1₁ hh2₁ hp]
  constructor
  · rintro (rfl | ⟨_, rfl⟩ | ⟨_, hc, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hnot_cond hc).elim
  · exact fun h ↦ h.elim Or.inl fun h1 ↦ Or.inr (Or.inl ⟨hRr_gt, h1⟩)

/-- Region $\mathbf{R}_4$ ($R_s > 1, 1 < R_r < (R_s + h_s) / (1 + h_s)$): $\mathbf{P}_0$ and
$\mathbf{P}_1$ are unstable, while the interior coexistence equilibrium $\mathbf{P}^*$ exists
and is locally asymptotically stable. -/
theorem table2_regionR4 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₀ : 0 ≤ h1) (hh1₁ : h1 < 1) (hh2₀ : 0 ≤ h2) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1) (hRr1 : 1 < thresholdRr betar gamma)
    (hRr2 : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (1 + thresholdHs alpha gamma q h1 h2)) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion eqP0 ∧
      (eqP1 betar gamma ∈ omegaRegion ∧ 0 < (eqP1 betar gamma).2) ∧
      ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) ∧
      ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqP1 betar gamma) ∧
      (eqPStar betas betar alpha gamma q h1 h2 ∈ omegaRegion ∧
        0 < (eqPStar betas betar alpha gamma q h1 h2).1 ∧
        0 < (eqPStar betas betar alpha gamma q h1 h2).2) ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqPStar betas betar alpha gamma q h1 h2) ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqPStar betas betar alpha gamma q h1 h2) := by
  have hh1 : h1 ∈ Icc (0 : ℝ) 1 := ⟨hh1₀, hh1₁.le⟩
  have hh2 : h2 ∈ Icc (0 : ℝ) 1 := ⟨hh2₀, hh2₁.le⟩
  have hhs := thresholdHs_nonneg ha hg hq.le hh1₁.le hh2₁.le
  have hRr2' : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (thresholdHs alpha gamma q h1 h2 + 1) := by
    rwa [add_comm (thresholdHs alpha gamma q h1 h2) 1]
  have hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 := by
    have := (lt_div_iff₀ (by linarith : 0 < thresholdHs alpha gamma q h1 h2 + 1)).mp hRr2'
    linarith
  have heq := eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond
  exact ⟨not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1₁.le hh2₁.le (Or.inr hRr1.le),
    not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1₁.le (Or.inr hRr1),
    (eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg).mpr hRr1,
    not_isLyapunovStable_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr1 hRr2,
    not_isLyapunovStableIn_omegaRegion_eqP1 hbs hbr ha hg hq.le hh1 hh2 hRr1 hRr2,
    ⟨heq.2.1, heq.2.2.1, heq.2.2.2.1⟩,
    isLocallyAsymptoticallyStable_eqPStar hbs hbr hbeta ha hg hq hh1₁ hh2₁ hRs hRr2',
    isLocallyAsymptoticallyStableIn_omegaRegion_eqPStar hbs hbr hbeta ha hg hq hh1₁
      hh2₁ hRs hRr2'⟩

/-- Region $\mathbf{R}_5$ ($R_s > 1, R_r < 1$): $\mathbf{P}_0$ is unstable, $\mathbf{P}_1$ does
not enter $\Omega \setminus \{\mathbf{P}_0\}$, and $\mathbf{P}^*$ is an interior locally
asymptotically stable equilibrium. -/
theorem table2_regionR5 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1) (hRr : thresholdRr betar gamma < 1) :
    ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ¬ IsLyapunovStableIn (amrDimlessField betas betar alpha gamma q h1 h2) omegaRegion eqP0 ∧
      ¬ (eqP1 betar gamma ∈ omegaRegion ∧ eqP1 betar gamma ≠ eqP0) ∧
      (eqPStar betas betar alpha gamma q h1 h2 ∈ omegaRegion ∧
        0 < (eqPStar betas betar alpha gamma q h1 h2).1 ∧
        0 < (eqPStar betas betar alpha gamma q h1 h2).2) ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqPStar betas betar alpha gamma q h1 h2) ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqPStar betas betar alpha gamma q h1 h2) := by
  have hhs := thresholdHs_nonneg ha hg hq.le hh1₁.le hh2₁.le
  have hRr2' : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (thresholdHs alpha gamma q h1 h2 + 1) :=
    hRr.trans ((one_lt_div (by linarith)).mpr (by linarith))
  have hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 := by
    have := (lt_div_iff₀ (by linarith : 0 < thresholdHs alpha gamma q h1 h2 + 1)).mp hRr2'
    linarith
  have heq := eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond
  exact ⟨not_isLyapunovStable_eqP0 hbs hbr ha hg hq.le hh1₁.le hh2₁.le (Or.inl hRs.le),
    not_isLyapunovStableIn_omegaRegion_eqP0 hbs hbr ha hg hq.le hh1₁.le (Or.inl hRs),
    fun h ↦ by linarith [(eqP1_mem_omegaRegion_and_ne_eqP0_iff hbr hg).mp h],
    ⟨heq.2.1, heq.2.2.1, heq.2.2.2.1⟩,
    isLocallyAsymptoticallyStable_eqPStar hbs hbr hbeta ha hg hq hh1₁ hh2₁ hRs hRr2',
    isLocallyAsymptoticallyStableIn_omegaRegion_eqPStar hbs hbr hbeta ha hg hq hh1₁
      hh2₁ hRs hRr2'⟩

/-- Section 5 *E. coli* witness in $\mathbf{R}_1$: North Europe Gentamicin parameters satisfy
$R_s < 1$ and $R_r < 1$, placing $\mathbf{P}_0$ in the locally asymptotically stable regime. -/
theorem witness_northEurope_gentamicin_R1 :
    let betaS : ℝ := 8; let betaR : ℝ := 64 / 100; let alphaBar : ℝ := 92 / 100
    let qBar : ℝ := 88 / 1000; let Lambda : ℝ := 8; let gammaBar : ℝ := 24 / 10
    let a : ℝ := 1; let K : ℝ := 100000; let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    let betas := dimlessBetaS betaS a K; let betar := dimlessBetaR betaR a K
    let alpha := dimlessAlpha alphaBar Lambda a K; let gamma := dimlessGamma gammaBar a K
    let q := dimlessQ qBar Lambda a K
    thresholdRs betas alpha gamma q h1 < 1 ∧ thresholdRr betar gamma < 1 ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion eqP0 := by
  intro betaS betaR alphaBar qBar Lambda gammaBar a K h1 h2 betas betar alpha gamma q
  have hRs : thresholdRs betas alpha gamma q h1 < 1 := by
    simp only [betas, alpha, gamma, q, dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRs_def, betaS, alphaBar, qBar, Lambda, gammaBar, a, K, h1]
    norm_num
  have hRr : thresholdRr betar gamma < 1 := by
    simp only [betar, gamma, dimlessBetaR_def, dimlessGamma_def, thresholdRr_def,
      betaR, gammaBar, a, K]
    norm_num
  have h := table2_regionR1 (betas := betas) (betar := betar) (alpha := alpha) (gamma := gamma)
    (q := q) (h1 := h1) (h2 := h2) (by norm_num [betas, dimlessBetaS_def, betaS, a, K])
    (by norm_num [betar, dimlessBetaR_def, betaR, a, K])
    (by norm_num [betas, betar, dimlessBetaS_def, dimlessBetaR_def, betaS, betaR, a, K])
    (by norm_num [alpha, dimlessAlpha_def, alphaBar, Lambda, a, K])
    (by norm_num [gamma, dimlessGamma_def, gammaBar, a, K])
    (by norm_num [q, dimlessQ_def, qBar, Lambda, a, K])
    (by norm_num [h1]) (by norm_num [h1]) (by norm_num [h2]) (by norm_num [h2]) hRs hRr
  exact ⟨hRs, hRr, h.1, h.2.1⟩

private lemma unit_witness_pos {bs br : ℝ} (hbs : 0 < bs) (hbr : 0 < br) (hbrs : br ≤ bs) :
    0 < dimlessBetaS bs 1 1 ∧ 0 < dimlessBetaR br 1 1 ∧
      dimlessBetaR br 1 1 ≤ dimlessBetaS bs 1 1 ∧ 0 < dimlessAlpha 1 1 1 1 ∧
      0 < dimlessGamma 1 1 1 ∧ 0 < dimlessQ 1 1 1 1 := by
  simp only [dimlessBetaS_def, dimlessBetaR_def, dimlessAlpha_def, dimlessGamma_def, dimlessQ_def]
  exact ⟨by linarith, by linarith, by linarith, by norm_num, by norm_num, by norm_num⟩

/-- Section 5 witness in $\mathbf{R}_2$ ($R_s < 1 < R_r$, $\beta_R \le \beta_S$):
$\mathbf{P}_0$ is unstable and $\mathbf{P}_1 \in \Omega$ is locally asymptotically stable. -/
theorem witness_regionR2 :
    let betas := dimlessBetaS 2 1 1; let betar := dimlessBetaR 2 1 1
    let alpha := dimlessAlpha 1 1 1 1; let gamma := dimlessGamma 1 1 1
    let q := dimlessQ 1 1 1 1; let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    thresholdRs betas alpha gamma q h1 < 1 ∧ 1 < thresholdRr betar gamma ∧
      ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) := by
  intro betas betar alpha gamma q h1 h2
  obtain ⟨hbs, hbr, hbrs, ha, hg, hq⟩ :=
    unit_witness_pos (bs := 2) (br := 2) (by norm_num) (by norm_num) le_rfl
  have hRs : thresholdRs betas alpha gamma q h1 < 1 := by
    simp only [betas, alpha, gamma, q, dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRs_def, h1]
    norm_num
  have hRr : 1 < thresholdRr betar gamma := by
    simp only [betar, gamma, dimlessBetaR_def, dimlessGamma_def, thresholdRr_def]; norm_num
  have h := table2_regionR2 (h2 := h2) hbs hbr hbrs ha hg hq (by norm_num [h1]) (by norm_num [h1])
    (by norm_num [h2]) (by norm_num [h2]) hRs hRr
  exact ⟨hRs, hRr, h.1, h.2.2.2.1⟩

/-- Section 5 witness in $\mathbf{R}_3$ ($1 < R_s, (R_s + h_s)/(1 + h_s) < R_r$, $\beta_R \le
\beta_S$): $\mathbf{P}_0$ is unstable and $\mathbf{P}_1 \in \Omega$ is locally asymptotically
stable. -/
theorem witness_regionR3 :
    let betas := dimlessBetaS 3 1 1; let betar := dimlessBetaR 3 1 1
    let alpha := dimlessAlpha 1 1 1 1; let gamma := dimlessGamma 1 1 1
    let q := dimlessQ 1 1 1 1; let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    1 < thresholdRs betas alpha gamma q h1 ∧
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma ∧
      ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2) eqP0 ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) := by
  intro betas betar alpha gamma q h1 h2
  obtain ⟨hbs, hbr, hbrs, ha, hg, hq⟩ :=
    unit_witness_pos (bs := 3) (br := 3) (by norm_num) (by norm_num) le_rfl
  have hRs : 1 < thresholdRs betas alpha gamma q h1 := by
    simp only [betas, alpha, gamma, q, dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRs_def, h1]
    norm_num
  have hRr : (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      (1 + thresholdHs alpha gamma q h1 h2) < thresholdRr betar gamma := by
    simp only [betas, betar, alpha, gamma, q, dimlessBetaS_def, dimlessBetaR_def,
      dimlessAlpha_def, dimlessGamma_def, dimlessQ_def, thresholdRs_def, thresholdHs_def,
      thresholdRr_def, h1, h2]
    norm_num
  have h := table2_regionR3 hbs hbr hbrs ha hg hq (by norm_num [h1]) (by norm_num [h1])
    (by norm_num [h2]) (by norm_num [h2]) hRs hRr
  exact ⟨hRs, hRr, h.1, h.2.2.2.1⟩

/-- Section 5 witness in $\mathbf{R}_4$ ($1 < R_s, 1 < R_r < (R_s + h_s)/(1 + h_s)$, $\beta_R \le
\beta_S$): $\mathbf{P}_0$ and $\mathbf{P}_1$ are unstable, while $\mathbf{P}^*$ exists in
$\Omega$ and is locally asymptotically stable. -/
theorem witness_regionR4 :
    let betas := dimlessBetaS 5 1 1; let betar := dimlessBetaR (3 / 2) 1 1
    let alpha := dimlessAlpha 1 1 1 1; let gamma := dimlessGamma 1 1 1
    let q := dimlessQ 1 1 1 1; let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    1 < thresholdRs betas alpha gamma q h1 ∧ 1 < thresholdRr betar gamma ∧
      thresholdRr betar gamma <
        (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
          (1 + thresholdHs alpha gamma q h1 h2) ∧
      ¬ ODE.IsLyapunovStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqP1 betar gamma) ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqPStar betas betar alpha gamma q h1 h2) := by
  intro betas betar alpha gamma q h1 h2
  obtain ⟨hbs, hbr, hbrs, ha, hg, hq⟩ :=
    unit_witness_pos (bs := 5) (br := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hRs : 1 < thresholdRs betas alpha gamma q h1 := by
    simp only [betas, alpha, gamma, q, dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRs_def, h1]
    norm_num
  have hRr1 : 1 < thresholdRr betar gamma := by
    simp only [betar, gamma, dimlessBetaR_def, dimlessGamma_def, thresholdRr_def]; norm_num
  have hRr2 : thresholdRr betar gamma <
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
        (1 + thresholdHs alpha gamma q h1 h2) := by
    simp only [betas, betar, alpha, gamma, q, dimlessBetaS_def, dimlessBetaR_def,
      dimlessAlpha_def, dimlessGamma_def, dimlessQ_def, thresholdRs_def, thresholdHs_def,
      thresholdRr_def, h1, h2]
    norm_num
  have h := table2_regionR4 hbs hbr hbrs ha hg hq (by norm_num [h1]) (by norm_num [h1])
    (by norm_num [h2]) (by norm_num [h2]) hRs hRr1 hRr2
  exact ⟨hRs, hRr1, hRr2, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- Section 5 *E. coli* witness in $\mathbf{R}_5$: South Europe Amoxicillin RISH parameters
satisfy $R_s > 1$ and $R_r < 1$, giving an interior locally asymptotically stable coexistence
equilibrium $\mathbf{P}^* \in \Omega$. -/
theorem witness_southEurope_amoxicillin_RISH_R5 :
    let betaS : ℝ := 8; let betaR : ℝ := 64 / 100; let alphaBar : ℝ := 36 / 100
    let qBar : ℝ := 64 / 100; let Lambda : ℝ := 8; let gammaBar : ℝ := 24 / 10
    let a : ℝ := 1; let K : ℝ := 100000; let h1 : ℝ := 1 / 2; let h2 : ℝ := 1 / 2
    let betas := dimlessBetaS betaS a K; let betar := dimlessBetaR betaR a K
    let alpha := dimlessAlpha alphaBar Lambda a K; let gamma := dimlessGamma gammaBar a K
    let q := dimlessQ qBar Lambda a K
    1 < thresholdRs betas alpha gamma q h1 ∧ thresholdRr betar gamma < 1 ∧
      eqPStar betas betar alpha gamma q h1 h2 ∈ omegaRegion ∧
      ODE.IsLocallyAsymptoticallyStable (amrDimlessField betas betar alpha gamma q h1 h2)
        (eqPStar betas betar alpha gamma q h1 h2) ∧
      IsLocallyAsymptoticallyStableIn (amrDimlessField betas betar alpha gamma q h1 h2)
        omegaRegion (eqPStar betas betar alpha gamma q h1 h2) := by
  intro betaS betaR alphaBar qBar Lambda gammaBar a K h1 h2 betas betar alpha gamma q
  have hRs : 1 < thresholdRs betas alpha gamma q h1 := by
    simp only [betas, alpha, gamma, q, dimlessBetaS_def, dimlessAlpha_def, dimlessGamma_def,
      dimlessQ_def, thresholdRs_def, betaS, alphaBar, qBar, Lambda, gammaBar, a, K, h1]
    norm_num
  have hRr : thresholdRr betar gamma < 1 := by
    simp only [betar, gamma, dimlessBetaR_def, dimlessGamma_def, thresholdRr_def,
      betaR, gammaBar, a, K]
    norm_num
  have h := table2_regionR5 (betas := betas) (betar := betar) (alpha := alpha) (gamma := gamma)
    (q := q) (h1 := h1) (h2 := h2) (by norm_num [betas, dimlessBetaS_def, betaS, a, K])
    (by norm_num [betar, dimlessBetaR_def, betaR, a, K])
    (by norm_num [betas, betar, dimlessBetaS_def, dimlessBetaR_def, betaS, betaR, a, K])
    (by norm_num [alpha, dimlessAlpha_def, alphaBar, Lambda, a, K])
    (by norm_num [gamma, dimlessGamma_def, gammaBar, a, K])
    (by norm_num [q, dimlessQ_def, qBar, Lambda, a, K])
    (by norm_num [h1]) (by norm_num [h2]) hRs hRr
  exact ⟨hRs, hRr, h.2.2.2.1.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end StabilityRegionsAndWitnesses

end Papers.arxiv_2302_02280

end
