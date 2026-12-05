module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Abolpour, MohammadJavad Salehi, Antti
   Tölli, "Cache-Aided Communications in MISO Networks with Dynamic User Behavior",
   arXiv:2310.13298 (v1), https://arxiv.org/abs/2310.13298. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13298.DoFAnalysis
public import Papers.arxiv_2310_13298.DualOptimization

/-!
# Profile Distribution Benchmarks, Scaling Limits, and Joint Non-Vacuity

This module formalizes the profile distribution mean and variance $\sigma^2$, the unicast fallback
effective $\mathrm{DoF}$, the small-$\hat{\eta}$ $\sigma$-invariance theorem, the small-antenna
optimal profile count scaling bound, exact Figure 4 $\mathrm{DoF}$ benchmarks, Figure 5
`Optimal`/`no-CC` baselines and representative unique-partition $\mathrm{DoF}_M$ benchmarks, and
a joint intended-domain non-vacuity witness under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2310.13298».profileAvg`, `Papers.«arxiv-2310.13298».profileVariance`,
  `Papers.«arxiv-2310.13298».profileVariance_nonneg`,
  `Papers.«arxiv-2310.13298».profileVariance_eq_zero_of_uniform`,
  `Papers.«arxiv-2310.13298».profileVariance_eq_zero_iff`,
  `Papers.«arxiv-2310.13298».profileVariance_eq_second_moment_sub_sq`: profile mean and variance.
* `Papers.«arxiv-2310.13298».effectiveDoF`, `Papers.«arxiv-2310.13298».effectiveDoF_ge_alpha`,
  `Papers.«arxiv-2310.13298».effectiveDoF_eq_dof_of_ge`: unicast fallback effective $\mathrm{DoF}$.
* `Papers.«arxiv-2310.13298».small_etaHat_dof_invariance`,
  `Papers.«arxiv-2310.13298».small_antenna_optimal_profile_count_dof`: $\sigma$-invariance and
  small-antenna profile count scaling.
* `Papers.«arxiv-2310.13298».fig4Sigma033Eta5`, `Papers.«arxiv-2310.13298».fig4Sigma3Eta5`,
  `Papers.«arxiv-2310.13298».fig4_profileVariance_benchmarks`,
  `Papers.«arxiv-2310.13298».fig4_sigma0_dof_benchmarks`,
  `Papers.«arxiv-2310.13298».fig4_sigma033_and_sigma3_dof_benchmarks`: Figure 4 benchmarks.
* `Papers.«arxiv-2310.13298».optimalUniformDoF`, `Papers.«arxiv-2310.13298».noCCDoF`,
  `Papers.«arxiv-2310.13298».fig5Sigma089Eta5`, `Papers.«arxiv-2310.13298».fig5Sigma10Eta5`,
  `Papers.«arxiv-2310.13298».fig5_baseline_and_variance_benchmarks`,
  `Papers.«arxiv-2310.13298».fig5_dofM_representative_benchmarks`,
  `Papers.«arxiv-2310.13298».fig5_sigma10_collapse_to_noCC`: Figure 5 baselines, representative
  unique-partition $\mathrm{DoF}_M$ benchmarks, and $\sigma = 10$ collapse to `no-CC`.
* `Papers.«arxiv-2310.13298».nonvacEta`, `Papers.«arxiv-2310.13298».nonvacChannel`,
  `Papers.«arxiv-2310.13298».nonvacLam`, `Papers.«arxiv-2310.13298».nonvacCCUsers`,
  `Papers.«arxiv-2310.13298».nonvacCCUsers_nonempty`, `Papers.«arxiv-2310.13298».nonvacInterferers`,
  `Papers.«arxiv-2310.13298».dynamic_miso_joint_nonvacuity`: joint network non-vacuity witness.

## Source correspondence

Sections V, VII-A (Figures 4–5), and VII-B (Table IV), and the joint model across Sections III,
V, and VI.
-/

@[expose] public section

namespace Papers.arxiv_2310_13298

open scoped ComplexOrder Matrix

/-! ### Profile Distribution Mean, Variance, and Effective DoF -/

/-- Average number of active users per caching profile $\eta_{\mathrm{avg}} = K / P$. -/
def profileAvg (P : ℕ) (η : ℕ → ℕ) : ℚ := (totalActiveUsers P η : ℚ) / P

/-- Definitional unfolding of `profileAvg`. -/
lemma profileAvg_def (P : ℕ) (η : ℕ → ℕ) : profileAvg P η = (totalActiveUsers P η : ℚ) / P := rfl

/-- Variance $\sigma^2 = \frac{1}{P} \sum_{p=1}^P (\eta_p - \eta_{\mathrm{avg}})^2$ of the
active user distribution across $P$ caching profiles. -/
def profileVariance (P : ℕ) (η : ℕ → ℕ) : ℚ :=
  (∑ p ∈ Finset.Icc 1 P, ((η p : ℚ) - profileAvg P η) ^ 2) / P

/-- Definitional unfolding of `profileVariance`. -/
lemma profileVariance_def (P : ℕ) (η : ℕ → ℕ) :
    profileVariance P η = (∑ p ∈ Finset.Icc 1 P, ((η p : ℚ) - profileAvg P η) ^ 2) / P := rfl

/-- The profile distribution variance $\sigma^2$ is always non-negative. -/
theorem profileVariance_nonneg (P : ℕ) (η : ℕ → ℕ) : 0 ≤ profileVariance P η := by
  rw [profileVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg P)

/-- Under a uniform profile assignment ($\eta_p = \hat{\eta}$ for all $p \in [P]$), the profile
variance $\sigma^2$ vanishes. -/
theorem profileVariance_eq_zero_of_uniform {P ηHat : ℕ} {η : ℕ → ℕ}
    (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat) : profileVariance P η = 0 := by
  rw [profileVariance_def]
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  · have havg : profileAvg P η = (ηHat : ℚ) := by
      rw [profileAvg_def, totalActiveUsers_of_uniform hunif, Nat.cast_mul,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hP.ne')]
    rw [Finset.sum_eq_zero fun p hp ↦ by rw [hunif p hp, havg, sub_self, sq, mul_zero], zero_div]

/-- For $P > 0$, the profile variance $\sigma^2$ vanishes if and only if every profile length
equals the mean $\eta_{\mathrm{avg}}$. -/
theorem profileVariance_eq_zero_iff {P : ℕ} {η : ℕ → ℕ} (hP : 0 < P) :
    profileVariance P η = 0 ↔ ∀ p ∈ Finset.Icc 1 P, (η p : ℚ) = profileAvg P η := by
  rw [profileVariance_def, div_eq_zero_iff, or_iff_left (Nat.cast_ne_zero.mpr hP.ne'),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact forall₂_congr fun _ _ ↦ by rw [sq_eq_zero_iff, sub_eq_zero]

/-- Parallel-axis identity for the profile variance when $P > 0$:
$\sigma^2 = \frac{1}{P} \sum_{p=1}^P \eta_p^2 - \eta_{\mathrm{avg}}^2$. -/
theorem profileVariance_eq_second_moment_sub_sq {P : ℕ} {η : ℕ → ℕ} (hP : 0 < P) :
    profileVariance P η = (∑ p ∈ Finset.Icc 1 P, (η p : ℚ) ^ 2) / P - (profileAvg P η) ^ 2 := by
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have hsum1 : ∑ p ∈ Finset.Icc 1 P, (η p : ℚ) = (P : ℚ) * profileAvg P η := by
    rw [profileAvg_def, mul_div_cancel₀ _ hP_ne, totalActiveUsers_def, Nat.cast_sum]
  have hcard : ((Finset.Icc 1 P).card : ℚ) = P := by rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hsum2 :
      ∑ p ∈ Finset.Icc 1 P, ((η p : ℚ) - profileAvg P η) ^ 2 =
        (∑ p ∈ Finset.Icc 1 P, (η p : ℚ) ^ 2) - (P : ℚ) * (profileAvg P η) ^ 2 := by
    rw [Finset.sum_congr rfl fun _ _ ↦ (by ring :
        ((_ : ℚ) - profileAvg P η) ^ 2 = _ ^ 2 - 2 * profileAvg P η * _ + profileAvg P η ^ 2),
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul, hsum1, hcard]
    ring
  rw [profileVariance_def, hsum2, sub_div, mul_div_cancel_left₀ _ hP_ne]

/-- Effective $\mathrm{DoF}$ combining the coded-caching scheme with unicast fallback: if the
coded-caching $\mathrm{DoF}$ drops below $\alpha$, unicast transmission attains $\alpha$. -/
def effectiveDoF (dof : ℚ) (α : ℕ) : ℚ := max dof (α : ℚ)

/-- Definitional unfolding of `effectiveDoF`. -/
lemma effectiveDoF_def (dof : ℚ) (α : ℕ) : effectiveDoF dof α = max dof (α : ℚ) := rfl

/-- Unicast fallback guarantees that the effective $\mathrm{DoF}$ is always at least $\alpha$. -/
theorem effectiveDoF_ge_alpha (dof : ℚ) (α : ℕ) : (α : ℚ) ≤ effectiveDoF dof α :=
  le_max_right dof (α : ℚ)

/-- When the coded-caching $\mathrm{DoF}$ meets or exceeds $\alpha$, the effective $\mathrm{DoF}$
coincides with the coded-caching $\mathrm{DoF}$. -/
theorem effectiveDoF_eq_dof_of_ge {dof : ℚ} {α : ℕ} (h : (α : ℚ) ≤ dof) :
    effectiveDoF dof α = dof := max_eq_left h

/-! ### Small-$\hat{\eta}$ $\sigma$-Invariance and Small-Antenna Scaling -/

private lemma ccProfileLength_eq_of_le {P ηHat : ℕ} {η : ℕ → ℕ}
    (hη : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η p) {p : ℕ} (hp : p ∈ Finset.Icc 1 P) :
    ccProfileLength ηHat η p = ηHat := by
  rw [ccProfileLength_def]; exact min_eq_left (hη p hp)

private lemma ccUsersCount_eq_of_le {P ηHat : ℕ} {η : ℕ → ℕ}
    (hη : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η p) : ccUsersCount P ηHat η = P * ηHat := by
  rw [ccUsersCount_def, Finset.sum_congr rfl fun p hp ↦ ccProfileLength_eq_of_le hη hp,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private lemma ucUsersCount_eq_of_le {P ηHat : ℕ} {η₁ η₂ : ℕ → ℕ}
    (hK : totalActiveUsers P η₁ = totalActiveUsers P η₂)
    (hη₁ : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η₁ p) (hη₂ : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η₂ p) :
    ucUsersCount P ηHat η₁ = ucUsersCount P ηHat η₂ := by
  have h1 := ccUsersCount_add_ucUsersCount P ηHat η₁
  have h2 := ccUsersCount_add_ucUsersCount P ηHat η₂
  have hc1 := ccUsersCount_eq_of_le hη₁
  have hc2 := ccUsersCount_eq_of_le hη₂
  omega

/-- Small-$\hat{\eta}$ $\sigma$-invariance: whenever $\hat{\eta} \le \eta_1(p)$ and
$\hat{\eta} \le \eta_2(p)$ for every $p \in [P]$ with identical total active user counts
$K(\eta_1) = K(\eta_2)$, both coded-caching delivery strategies achieve identical $\mathrm{DoF}$
regardless of profile variance $\sigma^2$ (for $2 \le Q \le P$, and $\hat{\eta} > 0$ for the
second strategy). -/
theorem small_etaHat_dof_invariance {P tBar Q α β ηHat : ℕ} {η₁ η₂ : ℕ → ℕ}
    (hQ : 2 ≤ Q) (hQP : Q ≤ P) (hK : totalActiveUsers P η₁ = totalActiveUsers P η₂)
    (hη₁ : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η₁ p) (hη₂ : ∀ p ∈ Finset.Icc 1 P, ηHat ≤ η₂ p) :
    dofStrategyA P tBar Q α β ηHat η₁ = dofStrategyA P tBar Q α β ηHat η₂ ∧
      (0 < ηHat → dofStrategyB P tBar Q α ηHat η₁ = dofStrategyB P tBar Q α ηHat η₂) := by
  have hCC := (ccUsersCount_eq_of_le hη₁).trans (ccUsersCount_eq_of_le hη₂).symm
  have hUC := ucUsersCount_eq_of_le hK hη₁ hη₂
  have hJUA : ucTransmittedSubpacketsA P tBar Q β ηHat η₁ =
      ucTransmittedSubpacketsA P tBar Q β ηHat η₂ := by
    simp only [ucTransmittedSubpacketsA_def, hUC]
  have hTUA : ucTotalTransmissionsA P tBar Q α β ηHat η₁ =
      ucTotalTransmissionsA P tBar Q α β ηHat η₂ := by
    simp only [ucTotalTransmissionsA_def, hUC, hJUA]
  have hact : ∀ r ∈ Finset.Icc 1 (P - Q + 1),
      activeWindowCountA β ηHat η₁ r = activeWindowCountA β ηHat η₂ r := fun r hr ↦ by
    have hrP : r ∈ Finset.Icc 1 P := Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hr).1, by have := (Finset.mem_Icc.mp hr).2; omega⟩
    simp only [activeWindowCountA_def, windowCountA_def, ccProfileLength_eq_of_le hη₁ hrP,
      ccProfileLength_eq_of_le hη₂ hrP]
  refine ⟨?_, fun hηHat ↦ ?_⟩
  · rw [dofStrategyA_def, dofStrategyA_def, hK, hCC, hJUA, hTUA, hUC]
    split_ifs
    · congr 1; exact Finset.sum_congr rfl fun r hr ↦ by rw [hact r hr]
    · congr 2; exact Finset.sum_congr rfl fun r hr ↦ by rw [hact r hr]
  · have hNM := (ccActiveQuintuplesB_eq_of_pos (tBar := tBar) (α := α) hQ hQP hηHat
        fun p hp ↦ lt_of_lt_of_le hηHat (hη₁ p hp)).trans
      (ccActiveQuintuplesB_eq_of_pos (tBar := tBar) (α := α) hQ hQP hηHat
        fun p hp ↦ lt_of_lt_of_le hηHat (hη₂ p hp)).symm
    have hJUB : ucTransmittedSubpacketsB P tBar Q α ηHat η₁ =
        ucTransmittedSubpacketsB P tBar Q α ηHat η₂ := by
      simp only [ucTransmittedSubpacketsB_def, hUC]
    have hTUB : ucTotalTransmissionsB P tBar Q α ηHat η₁ =
        ucTotalTransmissionsB P tBar Q α ηHat η₂ := by
      simp only [ucTotalTransmissionsB_def, hUC, hJUB]
    rw [dofStrategyB_def, dofStrategyB_def, hK, hCC, hUC, hNM, hJUB, hTUB]

/-- Small-antenna optimal profile count scaling: in the uniform regime with $\alpha \le \hat{\eta}$,
$\bar{t} > 0$, $\bar{t} + 1 \le P$, and $\gamma = \bar{t} / P$, the optimal first-strategy
$\mathrm{DoF}$ $\alpha (P \gamma + 1)$ is bounded above by $K \gamma + \alpha$, with equality
if and only if $P \alpha = K$ (i.e., $\alpha = \hat{\eta}$). -/
theorem small_antenna_optimal_profile_count_dof (P tBar α ηHat : ℕ) (η : ℕ → ℕ) (γ : ℚ)
    (hP : 0 < P) (htBar : 0 < tBar) (hηHat : 0 < ηHat) (hα_le : α ≤ ηHat)
    (htP : tBar + 1 ≤ P) (hunif : ∀ p ∈ Finset.Icc 1 P, η p = ηHat)
    (hγ : γ = (tBar : ℚ) / P) :
    dofStrategyA P tBar (tBar + 1) α α ηHat η ≤ (totalActiveUsers P η : ℚ) * γ + α ∧
      (dofStrategyA P tBar (tBar + 1) α α ηHat η = (totalActiveUsers P η : ℚ) * γ + α ↔
        P * α = totalActiveUsers P η) := by
  rw [rem_optimal_uniform_regime1 P tBar α ηHat η hP hηHat hα_le htP hunif γ hγ,
    totalActiveUsers_of_uniform hunif]
  have hP_ne : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hP.ne'
  have ht_pos : (0 : ℚ) < (tBar : ℚ) := Nat.cast_pos.mpr htBar
  have hα_leQ : (α : ℚ) ≤ (ηHat : ℚ) := Nat.cast_le.mpr hα_le
  subst hγ
  have hL : (α : ℚ) * ((P : ℚ) * ((tBar : ℚ) / (P : ℚ)) + 1) =
      (α : ℚ) * (tBar : ℚ) + (α : ℚ) := by field_simp
  have hR : ((P * ηHat : ℕ) : ℚ) * ((tBar : ℚ) / (P : ℚ)) + (α : ℚ) =
      (ηHat : ℚ) * (tBar : ℚ) + (α : ℚ) := by push_cast; field_simp
  rw [hL, hR]
  refine ⟨by nlinarith, ⟨fun heq ↦ ?_, fun hmul ↦ ?_⟩⟩
  · have hα_eq : (α : ℚ) = (ηHat : ℚ) := by nlinarith
    rw [Nat.cast_injective hα_eq]
  · rw [Nat.mul_left_cancel hP hmul]

/-! ### Figure 4 Variance and Exact DoF Benchmarks -/

/-- Slightly non-uniform 5-profile length vector $\eta = (7, 6, 6, 6, 5)$ with $K = 30$ users and
standard deviation $\sigma = \sqrt{2 / 5} \approx 0.63$. -/
def fig4Sigma033Eta5 : ℕ → ℕ
  | 1 => 7 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 5 | _ => 0

/-- Definitional unfolding of `fig4Sigma033Eta5`. -/
lemma fig4Sigma033Eta5_def (p : ℕ) :
    fig4Sigma033Eta5 p =
      match p with | 1 => 7 | 2 => 6 | 3 => 6 | 4 => 6 | 5 => 5 | _ => 0 := rfl

/-- Strongly non-uniform 5-profile length vector $\eta = (9, 8, 5, 5, 3)$ with $K = 30$ users and
standard deviation $\sigma = \sqrt{24 / 5} \approx 2.19$. -/
def fig4Sigma3Eta5 : ℕ → ℕ
  | 1 => 9 | 2 => 8 | 3 => 5 | 4 => 5 | 5 => 3 | _ => 0

/-- Definitional unfolding of `fig4Sigma3Eta5`. -/
lemma fig4Sigma3Eta5_def (p : ℕ) :
    fig4Sigma3Eta5 p =
      match p with | 1 => 9 | 2 => 8 | 3 => 5 | 4 => 5 | 5 => 3 | _ => 0 := rfl

private lemma dofA {P tBar Q α β ηHat : ℕ} {η : ℕ → ℕ} (jm ju tm tu : ℕ)
    (ht : tBar + 1 ≤ Q) (hJM : ccTransmittedSubpacketsA P tBar Q β ηHat η = jm)
    (hJU : ucTransmittedSubpacketsA P tBar Q β ηHat η = ju)
    (hTM : ccTotalTransmissionsA P tBar Q β ηHat η = tm)
    (hTU : ucTotalTransmissionsA P tBar Q α β ηHat η = tu) :
    dofStrategyA P tBar Q α β ηHat η = ((jm : ℚ) + (ju : ℚ)) / ((tm : ℚ) + (tu : ℚ)) := by
  rw [← thm_dof_strategyA P tBar Q α β ηHat η ht, achievableDoF_def, hJM, hJU, hTM, hTU]

private lemma dofB {P tBar Q α ηHat : ℕ} {η : ℕ → ℕ} (jm ju tm tu : ℕ)
    (ht : tBar + 2 ≤ Q) (hQ : 2 ≤ Q) (hQP : Q ≤ P) (hηHat : 0 < ηHat)
    (hη_pos : ∀ p ∈ Finset.Icc 1 P, 0 < η p)
    (hJM : ccTransmittedSubpacketsB P tBar Q α ηHat η = jm)
    (hJU : ucTransmittedSubpacketsB P tBar Q α ηHat η = ju)
    (hTM : P * ηHat * (P - 1).choose (Q - 1) * nu2 Q tBar * nu1 Q tBar = tm)
    (hTU : ucTotalTransmissionsB P tBar Q α ηHat η = tu) :
    dofStrategyB P tBar Q α ηHat η = ((jm : ℚ) + (ju : ℚ)) / ((tm : ℚ) + (tu : ℚ)) := by
  rw [← thm_dof_strategyB P tBar Q α ηHat η ht, achievableDoF_def, hJM, hJU, hTU,
    ccTotalTransmissionsB_def, ccActiveQuintuplesB_eq_of_pos hQ hQP hηHat hη_pos, hTM]

/-- Exact total user count $K = 30$ and variances $\sigma^2 \in \{0, 2/5, 24/5\}$ across the three
5-profile benchmark distributions. -/
theorem fig4_profileVariance_benchmarks :
    totalActiveUsers 5 benchmarkUniformEta5 = 30 ∧
      profileVariance 5 benchmarkUniformEta5 = 0 ∧
      totalActiveUsers 5 fig4Sigma033Eta5 = 30 ∧
      profileVariance 5 fig4Sigma033Eta5 = 2 / 5 ∧
      totalActiveUsers 5 fig4Sigma3Eta5 = 30 ∧
      profileVariance 5 fig4Sigma3Eta5 = 24 / 5 := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hK2 : totalActiveUsers 5 fig4Sigma033Eta5 = 30 := by decide
  have hK3 : totalActiveUsers 5 fig4Sigma3Eta5 = 30 := by decide
  refine ⟨by decide, ?_, hK2, ?_, hK3, ?_⟩
  · exact profileVariance_eq_zero_of_uniform (ηHat := 6) fun _ _ ↦ rfl
  · rw [profileVariance_def, profileAvg_def, hK2, hIcc]; norm_num [fig4Sigma033Eta5_def]
  · rw [profileVariance_def, profileAvg_def, hK3, hIcc]; norm_num [fig4Sigma3Eta5_def]

/-- Exact $\mathrm{DoF}$ and unicast-fallback benchmarks for the uniform profile distribution
$(6, 6, 6, 6, 6)$ ($\sigma = 0$) with $P = 5, \bar{t} = 1, \alpha = 8$. -/
theorem fig4_sigma0_dof_benchmarks :
    dofStrategyA 5 1 5 8 2 2 benchmarkUniformEta5 = 60 / 7 ∧
      dofStrategyA 5 1 3 8 3 3 benchmarkUniformEta5 = 135 / 16 ∧
      dofStrategyB 5 1 4 8 3 benchmarkUniformEta5 = 176 / 19 ∧
      dofStrategyA 5 1 3 8 4 4 benchmarkUniformEta5 = 72 / 7 ∧
      dofStrategyB 5 1 3 8 5 benchmarkUniformEta5 = 195 / 19 ∧
      dofStrategyA 5 1 2 8 6 6 benchmarkUniformEta5 = 12 ∧
      dofStrategyB 5 1 3 8 6 benchmarkUniformEta5 = 14 ∧
      effectiveDoF (dofStrategyA 5 1 2 8 2 2 benchmarkUniformEta5) 8 = 8 := by
  have hpos : ∀ p ∈ Finset.Icc 1 5, 0 < benchmarkUniformEta5 p := by decide
  have hA22 : dofStrategyA 5 1 2 8 2 2 benchmarkUniformEta5 = 6 := by
    rw [dofA 80 160 20 20] <;> first | (norm_num; done) | decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dofA 80 160 8 20] <;> first | (norm_num; done) | decide
  · rw [dofA 540 540 60 68] <;> first | (norm_num; done) | decide
  · rw [dofB 3960 3960 360 495] <;> first | exact hpos | (norm_num; done) | decide
  · rw [dofA 960 480 80 60] <;> first | (norm_num; done) | decide
  · rw [dofB 3900 780 300 156] <;> first | exact hpos | (norm_num; done) | decide
  · rw [dofA 720 0 60 0] <;> first | (norm_num; done) | decide
  · rw [dofB 5040 0 360 0] <;> first | exact hpos | (norm_num; done) | decide
  · rw [hA22, effectiveDoF_def]; norm_num

/-- Exact $\mathrm{DoF}$ benchmarks differentiating the non-uniform profile distributions
`fig4Sigma033Eta5` ($\sigma \approx 0.63$) and `fig4Sigma3Eta5` ($\sigma \approx 2.19$) for
$P = 5, \bar{t} = 1, \alpha = 8$. -/
theorem fig4_sigma033_and_sigma3_dof_benchmarks :
    dofStrategyB 5 1 3 8 6 fig4Sigma033Eta5 = 105 / 11 ∧
      dofStrategyB 5 1 3 8 7 fig4Sigma033Eta5 = 90 / 7 ∧
      dofStrategyA 5 1 2 8 7 7 fig4Sigma033Eta5 = 12 ∧
      dofStrategyA 5 1 3 8 4 4 fig4Sigma3Eta5 = 720 / 73 ∧
      dofStrategyB 5 1 3 8 6 fig4Sigma3Eta5 = 105 / 11 ∧
      dofStrategyB 5 1 3 8 7 fig4Sigma3Eta5 = 9 ∧
      dofStrategyA 5 1 2 8 8 9 fig4Sigma3Eta5 = 80 / 7 := by
  have hpos033 : ∀ p ∈ Finset.Icc 1 5, 0 < fig4Sigma033Eta5 p := by decide
  have hpos3 : ∀ p ∈ Finset.Icc 1 5, 0 < fig4Sigma3Eta5 p := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dofB 4872 168 360 168] <;> first | exact hpos033 | (norm_num; done) | decide
  · rw [dofB 5400 0 420 0] <;> first | exact hpos033 | (norm_num; done) | decide
  · rw [dofA 840 0 70 0] <;> first | (norm_num; done) | decide
  · rw [dofA 912 528 80 66] <;> first | (norm_num; done) | decide
  · rw [dofB 4200 840 360 168] <;> first | exact hpos3 | (norm_num; done) | decide
  · rw [dofB 4860 540 420 180] <;> first | exact hpos3 | (norm_num; done) | decide
  · rw [dofA 960 0 84 0] <;> first | (norm_num; done) | decide

/-! ### Figure 5 Baselines, Representative $\mathrm{DoF}_M$, and $\sigma = 10$ Collapse -/

/-- Optimal uniform shared-cache $\mathrm{DoF}$ baseline from Remark 2: $\alpha (P \gamma + 1)$
when $\alpha \le \hat{\eta}$, and $K \gamma + \alpha$ (with $K = P \hat{\eta}$) when
$\alpha > \hat{\eta}$. -/
def optimalUniformDoF (P α ηHat : ℕ) (γ : ℚ) : ℚ :=
  if α ≤ ηHat then (α : ℚ) * ((P : ℚ) * γ + 1) else ((P * ηHat : ℕ) : ℚ) * γ + (α : ℚ)

/-- Definitional unfolding of `optimalUniformDoF`. -/
lemma optimalUniformDoF_def (P α ηHat : ℕ) (γ : ℚ) :
    optimalUniformDoF P α ηHat γ =
      if α ≤ ηHat then (α : ℚ) * ((P : ℚ) * γ + 1)
      else ((P * ηHat : ℕ) : ℚ) * γ + (α : ℚ) := rfl

/-- Baseline $\mathrm{DoF}$ without coded caching (`no-CC`), equal to $\min(\alpha, K)$. -/
def noCCDoF (α K : ℕ) : ℚ := (min α K : ℕ)

/-- Definitional unfolding of `noCCDoF`. -/
lemma noCCDoF_def (α K : ℕ) : noCCDoF α K = (min α K : ℕ) := rfl

/-- Unique non-increasing 5-profile user length vector $\eta = (7, 7, 6, 5, 5)$ with $K = 30$
users and variance $\sigma^2 = 4/5$ ($\sigma = \sqrt{4/5} \approx 0.8944$). -/
def fig5Sigma089Eta5 : ℕ → ℕ
  | 1 => 7 | 2 => 7 | 3 => 6 | 4 => 5 | 5 => 5 | _ => 0

/-- Definitional unfolding of `fig5Sigma089Eta5`. -/
lemma fig5Sigma089Eta5_def (p : ℕ) :
    fig5Sigma089Eta5 p =
      match p with | 1 => 7 | 2 => 7 | 3 => 6 | 4 => 5 | 5 => 5 | _ => 0 := rfl

/-- Extreme non-uniform 5-profile user length vector $\eta = (26, 1, 1, 1, 1)$ with $K = 30$ users
and maximum positive-profile variance $\sigma^2 = 100$ ($\sigma = 10$). -/
def fig5Sigma10Eta5 : ℕ → ℕ
  | 1 => 26 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0

/-- Definitional unfolding of `fig5Sigma10Eta5`. -/
lemma fig5Sigma10Eta5_def (p : ℕ) :
    fig5Sigma10Eta5 p =
      match p with | 1 => 26 | 2 => 1 | 3 => 1 | 4 => 1 | 5 => 1 | _ => 0 := rfl

/-- Exact `Optimal` uniform baselines ($14$ for $\alpha = 8$, $10$ for $\alpha = 5$) and `no-CC`
($\min(\alpha, K)$) baselines together with total user counts $K = 30$ and variances
$\sigma^2 \in \{0, 4/5, 100\}$ for the representative 5-profile partitions at
$K = 30, \gamma = 1/5, P = 5, \eta_{\mathrm{avg}} = 6, \alpha \in \{5, 8\}$. -/
theorem fig5_baseline_and_variance_benchmarks :
    optimalUniformDoF 5 8 6 (1 / 5) = 14 ∧
      noCCDoF 8 30 = 8 ∧
      optimalUniformDoF 5 5 6 (1 / 5) = 10 ∧
      noCCDoF 5 30 = 5 ∧
      totalActiveUsers 5 benchmarkUniformEta5 = 30 ∧
      profileVariance 5 benchmarkUniformEta5 = 0 ∧
      totalActiveUsers 5 fig5Sigma089Eta5 = 30 ∧
      profileVariance 5 fig5Sigma089Eta5 = 4 / 5 ∧
      totalActiveUsers 5 fig5Sigma10Eta5 = 30 ∧
      profileVariance 5 fig5Sigma10Eta5 = 100 := by
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  have hK1 : totalActiveUsers 5 benchmarkUniformEta5 = 30 := by decide
  have hK2 : totalActiveUsers 5 fig5Sigma089Eta5 = 30 := by decide
  have hK3 : totalActiveUsers 5 fig5Sigma10Eta5 = 30 := by decide
  refine ⟨by norm_num [optimalUniformDoF_def], by simp [noCCDoF_def],
    by norm_num [optimalUniformDoF_def], by simp [noCCDoF_def], hK1, ?_, hK2, ?_, hK3, ?_⟩
  · exact profileVariance_eq_zero_of_uniform (ηHat := 6) fun _ _ ↦ rfl
  · rw [profileVariance_def, profileAvg_def, hK2, hIcc]; norm_num [fig5Sigma089Eta5_def]
  · rw [profileVariance_def, profileAvg_def, hK3, hIcc]; norm_num [fig5Sigma10Eta5_def]

/-- Representative exact unique-partition $\mathrm{DoF}_M$ benchmarks for $K = 30, \gamma = 1/5,
P = 5, \bar{t} = 1$, and $\alpha \in \{5, 8\}$ at $\sigma = 0$ (`benchmarkUniformEta5`),
$\sigma = \sqrt{4/5}$ (`fig5Sigma089Eta5`), and $\sigma = 10$ (`fig5Sigma10Eta5`). -/
theorem fig5_dofM_representative_benchmarks :
    dofStrategyB 5 1 3 8 6 benchmarkUniformEta5 = 14 ∧
      dofStrategyA 5 1 2 5 5 6 benchmarkUniformEta5 = 10 ∧
      dofStrategyB 5 1 3 8 7 fig5Sigma089Eta5 = 90 / 7 ∧
      dofStrategyA 5 1 2 5 5 7 fig5Sigma089Eta5 = 100 / 11 ∧
      effectiveDoF (dofStrategyA 5 1 2 8 8 26 fig5Sigma10Eta5) 8 = 8 ∧
      effectiveDoF (dofStrategyA 5 1 2 5 5 26 fig5Sigma10Eta5) 5 = 5 := by
  have hposU : ∀ p ∈ Finset.Icc 1 5, 0 < benchmarkUniformEta5 p := by decide
  have hpos089 : ∀ p ∈ Finset.Icc 1 5, 0 < fig5Sigma089Eta5 p := by decide
  have h10_8 : dofStrategyA 5 1 2 8 8 26 fig5Sigma10Eta5 = 120 / 19 := by
    rw [dofA 960 0 152 0] <;> first | (norm_num; done) | decide
  have h10_5 : dofStrategyA 5 1 2 5 5 26 fig5Sigma10Eta5 = 300 / 67 := by
    rw [dofA 600 0 134 0] <;> first | (norm_num; done) | decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dofB 5040 0 360 0] <;> first | exact hposU | (norm_num; done) | decide
  · rw [dofA 600 0 60 0] <;> first | (norm_num; done) | decide
  · rw [dofB 5400 0 420 0] <;> first | exact hpos089 | (norm_num; done) | decide
  · rw [dofA 600 0 66 0] <;> first | (norm_num; done) | decide
  · rw [h10_8, effectiveDoF_def]; norm_num
  · rw [h10_5, effectiveDoF_def]; norm_num

private lemma le_mul_ceilDiv (a b : ℕ) (hb : 0 < b) : a ≤ b * ceilDiv a b := by
  rw [ceilDiv_def]
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b ≤ b - 1 := Nat.le_pred_of_lt (Nat.mod_lt _ hb)
  omega

private lemma ucTransmittedSubpacketsA_le_mul_ucTotalTransmissionsA
    (P tBar Q α β ηHat : ℕ) (η : ℕ → ℕ) (hα : 0 < α) :
    ucTransmittedSubpacketsA P tBar Q β ηHat η ≤ α * ucTotalTransmissionsA P tBar Q α β ηHat η := by
  rw [ucTotalTransmissionsA_def]
  split_ifs with h0
  · simp [ucTransmittedSubpacketsA_eq_zero_of_ucUsersCount_eq_zero h0]
  · have hb_pos : 0 < min (ucUsersCount P ηHat η) α := lt_min (Nat.pos_of_ne_zero h0) hα
    exact (le_mul_ceilDiv _ _ hb_pos).trans (Nat.mul_le_mul_right _ (min_le_right _ _))

private lemma ucTransmittedSubpacketsB_le_mul_ucTotalTransmissionsB
    (P tBar Q α ηHat : ℕ) (η : ℕ → ℕ) (hα : 0 < α) :
    ucTransmittedSubpacketsB P tBar Q α ηHat η ≤ α * ucTotalTransmissionsB P tBar Q α ηHat η := by
  rw [ucTotalTransmissionsB_def]
  split_ifs with h0
  · simp [ucTransmittedSubpacketsB_eq_zero_of_ucUsersCount_eq_zero h0]
  · have hb_pos : 0 < min (ucUsersCount P ηHat η) α := lt_min (Nat.pos_of_ne_zero h0) hα
    exact (le_mul_ceilDiv _ _ hb_pos).trans (Nat.mul_le_mul_right _ (min_le_right _ _))

private lemma achievableDoF_le_of_mul_le {JM JU TM TU α : ℕ}
    (hM : JM ≤ α * TM) (hU : JU ≤ α * TU) :
    achievableDoF JM JU TM TU ≤ (α : ℚ) := by
  rw [achievableDoF_def]
  have hden : (0 : ℚ) ≤ (TM : ℚ) + (TU : ℚ) := by positivity
  rcases eq_or_lt_of_le hden with h0 | hpos
  · rw [← h0, div_zero]; exact Nat.cast_nonneg α
  · rw [div_le_iff₀ hpos]
    exact_mod_cast show JM + JU ≤ α * (TM + TU) by
      rw [Nat.mul_add]
      exact Nat.add_le_add hM hU

/-- At maximum positive-profile variance $\sigma = 10$ (`fig5Sigma10Eta5`), for every feasible
design configuration $(\hat{\eta}, Q, \beta)$ with $\alpha \in \{5, 8\}$, both Strategy A and
Strategy B fall back via `effectiveDoF` to the exact `no-CC` baseline $\alpha$. -/
theorem fig5_sigma10_collapse_to_noCC {Q α β ηHat : ℕ} (hα : α = 5 ∨ α = 8)
    (hQP : Q ≤ 5) (hβ : 0 < β) (hrem : Remark1Conditions 1 Q α β ηHat) :
    effectiveDoF (dofStrategyA 5 1 Q α β ηHat fig5Sigma10Eta5) α = α ∧
      (3 ≤ Q → ¬ ηHat ∣ α → Q ≤ 1 + ceilDiv α ηHat →
        effectiveDoF (dofStrategyB 5 1 Q α ηHat fig5Sigma10Eta5) α = α) := by
  rcases hrem with ⟨hQ2, hQ_ceil, hβ_min⟩
  have hβ_α : β ≤ α := hβ_min.trans (min_le_left _ _)
  have hβ_η : β ≤ ηHat := hβ_min.trans (min_le_right _ _)
  have hη_pos : 0 < ηHat := lt_of_lt_of_le hβ hβ_η
  have hα_pos : 0 < α := lt_of_lt_of_le hβ hβ_α
  have hKM : ccUsersCount 5 ηHat fig5Sigma10Eta5 = min ηHat 26 + 4 := by
    have hIcc5 : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
    rw [ccUsersCount_def, hIcc5,
      Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : 2 ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : 3 ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : 4 ∉ ({5} : Finset ℕ)),
      Finset.sum_singleton]
    have h1 : ccProfileLength ηHat fig5Sigma10Eta5 1 = min ηHat 26 := rfl
    have h2 : ccProfileLength ηHat fig5Sigma10Eta5 2 = 1 := min_eq_right hη_pos
    have h3 : ccProfileLength ηHat fig5Sigma10Eta5 3 = 1 := min_eq_right hη_pos
    have h4 : ccProfileLength ηHat fig5Sigma10Eta5 4 = 1 := min_eq_right hη_pos
    have h5 : ccProfileLength ηHat fig5Sigma10Eta5 5 = 1 := min_eq_right hη_pos
    rw [h1, h2, h3, h4, h5]
    omega
  have hd_ge_β : β ≤ min ηHat 26 := le_min hβ_η (hβ_α.trans (by rcases hα with rfl | rfl <;> omega))
  have hact1 : activeWindowCountA β ηHat fig5Sigma10Eta5 1 = min ηHat 26 := by
    have hpos1 : 0 < ccProfileLength ηHat fig5Sigma10Eta5 1 := by
      simp [ccProfileLength_def, fig5Sigma10Eta5_def]; omega
    rw [activeWindowCountA_eq_windowCountA_of_pos hpos1, windowCountA_def, ccProfileLength_def,
      fig5Sigma10Eta5_def]
    exact max_eq_right hd_ge_β
  have hact_tail : ∀ r ∈ ({2, 3, 4} : Finset ℕ),
      activeWindowCountA β ηHat fig5Sigma10Eta5 r = β := fun r hr ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    have hr1 : fig5Sigma10Eta5 r = 1 := by rcases hr with rfl | rfl | rfl <;> rfl
    have hposr : 0 < ccProfileLength ηHat fig5Sigma10Eta5 r := by
      simp [ccProfileLength_def, hr1]; omega
    rw [activeWindowCountA_eq_windowCountA_of_pos hposr, windowCountA_def, ccProfileLength_def,
      hr1, min_eq_right (by omega : 1 ≤ ηHat)]
    exact max_eq_left hβ
  have hQ_ceil_mul : (Q - 1) * β ≤ α + β - 1 := by
    have hsub : Q - 1 ≤ ceilDiv α β := by omega
    rwa [ceilDiv_def, Nat.le_div_iff_mul_le hβ] at hsub
  have hA_cc :
      ccTransmittedSubpacketsA 5 1 Q β ηHat fig5Sigma10Eta5 ≤
        α * ccTotalTransmissionsA 5 1 Q β ηHat fig5Sigma10Eta5 := by
    rw [ccTransmittedSubpacketsA_def, ccTotalTransmissionsA_def, hKM]
    rcases show Q = 2 ∨ Q = 3 ∨ Q = 4 ∨ Q = 5 by omega with rfl | rfl | rfl | rfl
    · have hIcc : Finset.Icc 1 (5 - 2 + 1) = {1, 2, 3, 4} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : 2 ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : 3 ∉ ({4} : Finset ℕ)), Finset.sum_singleton, hact1,
        hact_tail 2 (by decide), hact_tail 3 (by decide), hact_tail 4 (by decide)]
      norm_num [nu2_def]
      rcases hα with rfl | rfl <;> nlinarith
    · have hIcc : Finset.Icc 1 (5 - 3 + 1) = {1, 2, 3} := by decide
      have hc42 : Nat.choose 4 2 = 6 := by decide
      rw [hIcc]
      simp only [Finset.sum_insert (by decide : 1 ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : 2 ∉ ({3} : Finset ℕ)), Finset.sum_singleton, hact1,
        hact_tail 2 (by decide), hact_tail 3 (by decide), hc42]
      norm_num [nu2_def]
      rcases hα with rfl | rfl
      · have hβ_ub : β ≤ 4 := by omega
        nlinarith [hd_ge_β, hβ_ub]
      · have hβ_ub : β ≤ 7 := by omega
        nlinarith [hd_ge_β, hβ_ub]
    · have hIcc : Finset.Icc 1 (5 - 4 + 1) = {1, 2} := by decide
      rw [hIcc]
      simp only [Finset.sum_insert (by decide : 1 ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, hact1, hact_tail 2 (by decide)]
      norm_num [nu2_def]
      rcases hα with rfl | rfl
      · have hβ_ub : β ≤ 2 := by omega
        nlinarith [hd_ge_β, hβ_ub]
      · have hβ_ub : β ≤ 3 := by omega
        nlinarith [hd_ge_β, hβ_ub]
    · have hIcc : Finset.Icc 1 (5 - 5 + 1) = {1} := by decide
      rw [hIcc, Finset.sum_singleton, hact1]
      norm_num [nu2_def]
      rcases hα with rfl | rfl
      · have hβ_ub : β ≤ 1 := by omega
        nlinarith [hd_ge_β, hβ_ub]
      · have hβ_ub : β ≤ 2 := by omega
        nlinarith [hd_ge_β, hβ_ub]
  have hA_le : dofStrategyA 5 1 Q α β ηHat fig5Sigma10Eta5 ≤ α := by
    rw [← thm_dof_strategyA 5 1 Q α β ηHat fig5Sigma10Eta5 (by omega)]
    exact achievableDoF_le_of_mul_le hA_cc
      (ucTransmittedSubpacketsA_le_mul_ucTotalTransmissionsA 5 1 Q α β ηHat fig5Sigma10Eta5 hα_pos)
  refine ⟨by rw [effectiveDoF_def]; exact max_eq_right hA_le, fun hQ3 hndvd hQB_ceil ↦ ?_⟩
  have hη2 : 2 ≤ ηHat := by
    rcases Nat.lt_trichotomy ηHat 1 with h0 | rfl | hgt
    · omega
    · exact absurd (one_dvd α) hndvd
    · exact hgt
  have hpos10 : ∀ p ∈ Finset.Icc 1 5, 0 < fig5Sigma10Eta5 p := by decide
  have hB_cc :
      ccTransmittedSubpacketsB 5 1 Q α ηHat fig5Sigma10Eta5 ≤
        α * ccTotalTransmissionsB 5 1 Q ηHat (strategyBIPlus 5 α ηHat fig5Sigma10Eta5) := by
    rw [ccTransmittedSubpacketsB_def, ccTotalTransmissionsB_def,
      ccActiveQuintuplesB_eq_of_pos (by omega) hQP hη_pos hpos10, hKM]
    have hcore : (min ηHat 26 + 4) * (ηHat + α) ≤ 5 * α * ηHat := by
      rcases hα with rfl | rfl
      · have hQB_mul : 2 * ηHat ≤ 5 + ηHat - 1 := by
          have hsub : 2 ≤ ceilDiv 5 ηHat := by omega
          rwa [ceilDiv_def, Nat.le_div_iff_mul_le hη_pos] at hsub
        have hη_ub : ηHat ≤ 4 := by omega
        have hmin_eq : min ηHat 26 = ηHat := min_eq_left (by omega)
        rw [hmin_eq]
        interval_cases ηHat <;> norm_num
      · rcases le_or_gt ηHat 26 with hle26 | hgt26
        · rw [min_eq_left hle26]
          nlinarith
        · rw [min_eq_right hgt26.le]
          omega
    have hmul := Nat.mul_le_mul_right ((5 - 1).choose (Q - 1) * nu2 Q 1 * nu1 Q 1) hcore
    nlinarith only [hmul]
  have hB_le : dofStrategyB 5 1 Q α ηHat fig5Sigma10Eta5 ≤ α := by
    rw [← thm_dof_strategyB 5 1 Q α ηHat fig5Sigma10Eta5 (by omega)]
    exact achievableDoF_le_of_mul_le hB_cc
      (ucTransmittedSubpacketsB_le_mul_ucTotalTransmissionsB 5 1 Q α ηHat fig5Sigma10Eta5 hα_pos)
  rw [effectiveDoF_def]
  exact max_eq_right hB_le

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Non-uniform 3-profile user length vector $\eta = (3, 2, 1)$ with $K = 6$ active users. -/
def nonvacEta : ℕ → ℕ
  | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0

/-- Definitional unfolding of `nonvacEta`. -/
lemma nonvacEta_def (p : ℕ) :
    nonvacEta p = match p with | 1 => 3 | 2 => 2 | 3 => 1 | _ => 0 := rfl

/-- Explicit non-orthogonal 4-antenna complex channel vectors for the 6-user dynamic MISO
network. -/
noncomputable def nonvacChannel : ℕ → EuclideanSpace ℂ (Fin 4)
  | 1 => WithLp.toLp 2 ![1, 1, 0, 0] | 2 => WithLp.toLp 2 ![0, 1, 1, 0]
  | 3 => WithLp.toLp 2 ![0, 0, 1, 1] | 4 => WithLp.toLp 2 ![1, 0, 1, 0]
  | 5 => WithLp.toLp 2 ![1, 0, 0, 1] | 6 => WithLp.toLp 2 ![0, 1, 0, 1]
  | _ => 0

/-- Definitional unfolding of `nonvacChannel`. -/
lemma nonvacChannel_def (k : ℕ) :
    nonvacChannel k =
      match k with
      | 1 => WithLp.toLp 2 ![1, 1, 0, 0] | 2 => WithLp.toLp 2 ![0, 1, 1, 0]
      | 3 => WithLp.toLp 2 ![0, 0, 1, 1] | 4 => WithLp.toLp 2 ![1, 0, 1, 0]
      | 5 => WithLp.toLp 2 ![1, 0, 0, 1] | 6 => WithLp.toLp 2 ![0, 1, 0, 1]
      | _ => 0 := rfl

/-- Positive dual multipliers $(\lambda_1, \lambda_2) = (3/5, 1)$ achieving exact fixed-point
target dual SINR $\omega = 1$ for user $1$ with interferer $\{2\}$. -/
noncomputable def nonvacLam : ℕ → ℝ
  | 1 => 3 / 5 | _ => 1

/-- Definitional unfolding of `nonvacLam`. -/
lemma nonvacLam_def (k : ℕ) : nonvacLam k = match k with | 1 => 3 / 5 | _ => 1 := rfl

/-- Served CC user sets across the 6 transmissions of Strategy A for `nonvacEta`. -/
def nonvacCCUsers (n : ℕ) : Finset ℕ :=
  match n with | 0 | 1 => {1, 2, 4, 5} | 2 | 3 => {1, 2, 6} | _ => {4, 5, 6}

/-- Definitional unfolding of `nonvacCCUsers`. -/
lemma nonvacCCUsers_def (n : ℕ) :
    nonvacCCUsers n =
      match n with | 0 | 1 => {1, 2, 4, 5} | 2 | 3 => {1, 2, 6} | _ => {4, 5, 6} := rfl

/-- Every CC transmission user set `nonvacCCUsers n` is non-empty. -/
lemma nonvacCCUsers_nonempty (n : ℕ) : (nonvacCCUsers n).Nonempty := by
  rcases n with _ | _ | _ | _ | _ <;> simp [nonvacCCUsers_def]

/-- Interfering user sets $\mathcal{G}_k^\Lambda$ in CC transmissions of the 6-user network. -/
def nonvacInterferers (k : ℕ) : Finset ℕ :=
  match k with | 1 => {2} | 2 => {1} | 4 => {5} | 5 => {4} | _ => ∅

/-- Definitional unfolding of `nonvacInterferers`. -/
lemma nonvacInterferers_def (k : ℕ) :
    nonvacInterferers k =
      match k with | 1 => {2} | 2 => {1} | 4 => {5} | 5 => {4} | _ => ∅ := rfl

private lemma nonvacChannel_ne_zero {k : ℕ} (hk : k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ)) :
    nonvacChannel k ≠ 0 := by
  intro h0
  have hi : ∀ i : Fin 4, nonvacChannel k i = 0 := fun i ↦ congrArg (· i) h0
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
    [have h := hi 0; have h := hi 1; have h := hi 2;
     have h := hi 0; have h := hi 0; have h := hi 1] <;>
    norm_num [nonvacChannel_def] at h

private lemma nonvacChannel_ne_zero_of_mem_ccUsers {n k : ℕ} (hk : k ∈ nonvacCCUsers n) :
    nonvacChannel k ≠ 0 := by
  refine nonvacChannel_ne_zero ?_
  rcases n with _ | _ | _ | _ | _ <;>
    simp only [nonvacCCUsers_def, Finset.mem_insert, Finset.mem_singleton] at hk ⊢ <;> omega

private lemma inner_normalizedBeamformer_ne_zero {L : ℕ} {User : Type*} [DecidableEq User]
    (G : Finset User) (h : User → EuclideanSpace ℂ (Fin L)) {lam : User → ℝ} {k : User}
    (hlam : ∀ j ∈ insert k G, 0 ≤ lam j) (hk : h k ≠ 0) :
    inner ℂ (h k) (normalizedBeamformer G h lam k) ≠ 0 := by
  let v : EuclideanSpace ℂ (Fin L) :=
    WithLp.toLp 2 ((dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp)
  have hv_ofLp : v.ofLp = (dualCovarianceMatrix (insert k G) h lam)⁻¹ *ᵥ (h k).ofLp := rfl
  have hinner_v : inner ℂ (h k) v = (dualQuadraticForm (insert k G) h lam k : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hv_ofLp]
    exact dualQuadraticForm_complex_eq (insert k G) h hlam k
  have hq_ne : (dualQuadraticForm (insert k G) h lam k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (dualQuadraticForm_pos (insert k G) h hlam hk).ne'
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, inner_zero_right] at hinner_v; exact hq_ne hinner_v.symm
  rw [normalizedBeamformer_def]
  change inner ℂ (h k) (‖v‖⁻¹ • v) ≠ 0
  rw [← Complex.coe_smul, inner_smul_right, hinner_v]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hv_ne))) hq_ne

/-- Joint intended-domain non-vacuity theorem: instantiates a non-degenerate 3-profile
non-uniform dynamic MISO network ($P = 3, \bar{t} = 1, L = 4, \alpha = 3, \beta = 2,
\hat{\eta} = 2, Q = 2, \eta = (3, 2, 1), K = 6, K_M = 5, K_U = 1, N_0 = 1$) with non-orthogonal
complex channels and positive dual multipliers, simultaneously verifying parameter feasibility,
$\mathrm{DoF} > 1$ with SIC-free transmission set cardinality equality, positive definiteness of
$\boldsymbol{\Sigma}$, exact fixed-point dual SINR attainment ($\omega = 1$), and strictly positive
symmetric rate $R_{\mathrm{sym}} > 0$. -/
theorem dynamic_miso_joint_nonvacuity :
    totalActiveUsers 3 nonvacEta = 6 ∧
      ccUsersCount 3 2 nonvacEta = 5 ∧
      ucUsersCount 3 2 nonvacEta = 1 ∧
      inner ℂ (nonvacChannel 1) (nonvacChannel 2) ≠ 0 ∧
      Remark1Conditions 1 2 3 2 2 ∧
      1 < dofStrategyA 3 1 2 3 2 2 nonvacEta ∧
      (transmissionSetA 3 1 2 2 2 nonvacEta).card =
        ccTotalTransmissionsA 3 1 2 2 2 nonvacEta ∧
      (dualCovarianceMatrix ({1, 2} : Finset ℕ) nonvacChannel nonvacLam).PosDef ∧
      dualLambdaUpdate ({2} : Finset ℕ) nonvacChannel nonvacLam 1 1 = nonvacLam 1 ∧
      dualSinr ({2} : Finset ℕ) nonvacChannel nonvacLam 1
        (normalizedBeamformer ({2} : Finset ℕ) nonvacChannel nonvacLam 1) = 1 ∧
      0 < symmetricRate
        (ccTotalTransmissionsA 3 1 2 2 2 nonvacEta)
        (ucTotalTransmissionsA 3 1 2 3 2 2 nonvacEta)
        (fun n ↦ transmissionRate (nonvacCCUsers n) (nonvacCCUsers_nonempty n)
          (fun k ↦ sinr (nonvacChannel k)
            (fun j ↦ normalizedBeamformer (nonvacInterferers j) nonvacChannel nonvacLam j)
            (nonvacInterferers k) 1 k))
        (fun _ ↦ transmissionRate ({3} : Finset ℕ) ⟨3, Finset.mem_singleton_self 3⟩
          (fun k ↦ sinr (nonvacChannel k)
            (fun j ↦ normalizedBeamformer ∅ nonvacChannel nonvacLam j) ∅ 1 k)) := by
  have hlam_nonneg : ∀ j, 0 ≤ nonvacLam j := fun j ↦ by
    cases j with | zero => norm_num [nonvacLam_def] | succ n => cases n <;> norm_num [nonvacLam_def]
  have h1_ne : nonvacChannel 1 ≠ 0 := nonvacChannel_ne_zero (by decide)
  have hinner12 : inner ℂ (nonvacChannel 1) (nonvacChannel 2) ≠ 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, nonvacChannel_def, nonvacChannel_def]
    simp [dotProduct, Fin.sum_univ_four]
  have hdof : 1 < dofStrategyA 3 1 2 3 2 2 nonvacEta := by
    rw [dofA 20 4 6 4] <;> first | (norm_num; done) | decide
  have hq : dualQuadraticForm ({2} : Finset ℕ) nonvacChannel nonvacLam 1 = 5 / 3 := by
    set M := dualCovarianceMatrix ({2} : Finset ℕ) nonvacChannel nonvacLam
    let _ := (dualCovarianceMatrix_isUnit ({2} : Finset ℕ) nonvacChannel
      fun j _ ↦ hlam_nonneg j).invertible
    let u : Fin 4 → ℂ := ![1, 2 / 3, -1 / 3, 0]
    have hdot : star (nonvacChannel 2).ofLp ⬝ᵥ u = (1 / 3 : ℂ) := by
      simp [nonvacChannel_def, u, dotProduct, Fin.sum_univ_four]; norm_num
    have hMu : M *ᵥ u = (nonvacChannel 1).ofLp := by
      dsimp only [M]
      rw [dualCovarianceMatrix_def, Finset.sum_singleton, Matrix.add_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, rankOneHermitian_def, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hdot]
      ext i; fin_cases i <;> simp [nonvacLam_def, nonvacChannel_def, u] <;> norm_num
    rw [dualQuadraticForm_def, show M⁻¹ *ᵥ (nonvacChannel 1).ofLp = u by
      rw [← hMu, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible M, Matrix.one_mulVec]]
    simp [nonvacChannel_def, u, dotProduct, Fin.sum_univ_four]; norm_num
  have hfp : dualLambdaUpdate ({2} : Finset ℕ) nonvacChannel nonvacLam 1 1 = nonvacLam 1 := by
    rw [dualLambdaUpdate_fixedPoint_iff (by decide) nonvacChannel (fun j _ ↦ hlam_nonneg j)
      h1_ne (by norm_num), hq]
    norm_num [nonvacLam_def]
  refine ⟨by decide, by decide, by decide, hinner12, by rw [Remark1Conditions_def]; decide, hdof,
    card_transmissionSetA_eq_ccTotalTransmissionsA 3 1 2 2 2 nonvacEta,
    dualCovarianceMatrix_posDef {1, 2} nonvacChannel fun j _ ↦ hlam_nonneg j,
    hfp, normalizedBeamformer_dualSinr_eq_of_fixedPoint (by decide) nonvacChannel
      (fun j _ ↦ hlam_nonneg j) h1_ne (by norm_num) hfp, ?_⟩
  refine symmetricRate_pos ?_ ?_ ?_
  · rw [show ccTotalTransmissionsA 3 1 2 2 2 nonvacEta = 6 by decide,
      show ucTotalTransmissionsA 3 1 2 3 2 2 nonvacEta = 4 by decide]; omega
  · exact fun n ↦ transmissionRate_pos _ _ _ fun k hk ↦ sinr_pos _ _ _ (by norm_num)
      (inner_normalizedBeamformer_ne_zero (nonvacInterferers k) nonvacChannel
        (fun j _ ↦ hlam_nonneg j) (nonvacChannel_ne_zero_of_mem_ccUsers hk))
  · exact fun _ ↦ transmissionRate_pos _ _ _ fun k hk ↦ by
      rw [Finset.mem_singleton] at hk; subst hk
      exact sinr_pos _ _ _ (by norm_num) (inner_normalizedBeamformer_ne_zero ∅ nonvacChannel
        (fun j _ ↦ hlam_nonneg j) (nonvacChannel_ne_zero (by decide)))

end Papers.arxiv_2310_13298

end
