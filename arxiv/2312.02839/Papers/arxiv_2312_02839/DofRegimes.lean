module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad NaseriTehrani, MohammadJavad
   Salehi, Antti Tölli, "Low-complexity Linear Multicast Beamforming for Cache-aided MIMO
   Communications", arXiv:2312.02839 (v1), https://arxiv.org/abs/2312.02839v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_02839.Beamforming
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section IV DoF Regimes, Non-Vacuity Witnesses, and Formalization Notes (`arXiv:2312.02839v1`)

Formalization of the Section IV (`SIMULATION_RESULTS.tex`, Figures 1–3) degrees-of-freedom
regimes, sub-stream splitting thresholds, baseline comparisons, joint multi-user MIMO-CC
non-vacuity witnesses (including an active-power KKT-LMMSE instance), and five genuine-carrier
source-discrepancy counterexamples (see `Papers/arxiv_2312_02839/README.md`,
`## Formalization Notes`) for Mohammad NaseriTehrani, MohammadJavad Salehi, and Antti Tölli,
*Low-complexity Linear Multicast Beamforming for Cache-aided MIMO Communications*
(`arXiv:2312.02839v1`), under standard Lean axioms.

## Main declarations

- **Section IV DoF Regimes, Sub-Stream Splitting & Baseline Gaps (`SIMULATION_RESULTS.tex`)**:
  `Papers.arxiv_2312_02839.fig1_L3_dof_regime`,
  `Papers.arxiv_2312_02839.fig1_L4_dof_regime`,
  `Papers.arxiv_2312_02839.fig2_L6_G3_dof_regime`,
  `Papers.arxiv_2312_02839.fig2_L7_G4_dof_regime`,
  `Papers.arxiv_2312_02839.fig2_zero_cache_dof_gap`,
  `Papers.arxiv_2312_02839.fig3_L2_G2_substream_regime`,
  `Papers.arxiv_2312_02839.fig3_L8_G4_substream_regime`,
  `Papers.arxiv_2312_02839.fig3_L5_G4_insufficient_tx_antennas`,
  `Papers.arxiv_2312_02839.fig3_G4_Omega3_tx_threshold`.
- **Joint Multi-User MIMO-CC Non-Vacuity Witnesses**:
  `Papers.arxiv_2312_02839.exists_nondegenerate_mimo_cc_instance`,
  `Papers.arxiv_2312_02839.exists_nondegenerate_kkt_lmmse_instance`.
- **Five Genuine-Carrier Source-Discrepancy Counterexamples (`README.md`, Formalization Notes)**:
  `Papers.arxiv_2312_02839.sca_slope_sign_counterexample`,
  `Papers.arxiv_2312_02839.kkt_precoder_weight_counterexample`,
  `Papers.arxiv_2312_02839.dual_v_normalization_counterexample`,
  `Papers.arxiv_2312_02839.uplink_downlink_noise_factor_counterexample`,
  `Papers.arxiv_2312_02839.subgradient_rate_counterexample`.

## Source correspondence

- `SIMULATION_RESULTS.tex` (`arXiv:2312.02839v1`, Section IV):
  - Figure 1 (`L ∈ {3, 4}, G = 2, Ω = 3, t = 1`): `fig1_L3_dof_regime`, `fig1_L4_dof_regime`.
  - Figure 2 (`L ∈ {6, 7}, G ∈ {3, 4}, Ω = 4, t = 2` vs. `t = 0`): `fig2_L6_G3_dof_regime`,
    `fig2_L7_G4_dof_regime`, `fig2_zero_cache_dof_gap`.
  - Figure 3 (`(L = G = 2, Ω = 2, t = 1)`, `(L ∈ {5, 8}, G = 4, Ω = 3, t = 1)`, and `q = 1`
    baseline): `fig3_L2_G2_substream_regime`, `fig3_L8_G4_substream_regime`,
    `fig3_L5_G4_insufficient_tx_antennas`, `fig3_G4_Omega3_tx_threshold`.
- `Multi-Group_Multicast_Communication_in_Coded_caching.tex`
  (`arXiv:2312.02839v1`, Section III; see `README.md`, `## Formalization Notes`, Notes 1–5):
  - Note 1, line 38 (`\bar{\alpha}_{k,\mathcal{T}}^i`): `sca_slope_sign_counterexample`.
  - Note 2, lines 69–70 (Eq. `(11)`): `kkt_precoder_weight_counterexample`.
  - Note 3, line 73 (Eq. `(14)`): `dual_v_normalization_counterexample`.
  - Note 4, line 75 (Eq. `(16)`): `uplink_downlink_noise_factor_counterexample`.
  - Note 5, line 86 (Eq. `(18)`): `subgradient_rate_counterexample`.
-/

public section

namespace Papers.arxiv_2312_02839

open scoped InnerProductSpace Matrix

/-! ### 1. Section IV DoF Regimes, Sub-Stream Splitting, and Baseline Gaps -/

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp : (1 : ℝ) + 1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
  linarith

private lemma substreamCount_eq_of_le {t Ω q : ℕ} {β : ℝ}
    (hlow : ((q - 1 : ℕ) : ℝ) < β / (Nat.choose (Ω - 1) t : ℝ))
    (hhigh : β / (Nat.choose (Ω - 1) t : ℝ) ≤ (q : ℝ)) :
    substreamCount t Ω β = q := by
  rw [substreamCount_def]
  exact Nat.ceil_eq_iff (by
    rintro rfl
    simp only [Nat.cast_zero] at hhigh
    have hlt : ((0 - 1 : ℕ) : ℝ) < (0 : ℝ) := lt_of_lt_of_le hlow hhigh
    norm_num at hlt) |>.mpr ⟨hlow, hhigh⟩

private lemma maxDof_eq_of_bound {K t L G Ωstar : ℕ} {v : ℝ}
    (hlow : t + 1 ≤ Ωstar) (hhigh : Ωstar ≤ min K (t + L))
    (hv : dofObjective Ωstar (maxPerUserStreams L G t Ωstar) = v)
    (hub : ∀ Ω ∈ Finset.Icc (t + 1) (min K (t + L)),
      dofObjective Ω (maxPerUserStreams L G t Ω) ≤ v) :
    maxDof K t L G = v := by
  have hmem : Ωstar ∈ Finset.Icc (t + 1) (min K (t + L)) :=
    Finset.mem_Icc.mpr ⟨hlow, hhigh⟩
  have hne : (Finset.Icc (t + 1) (min K (t + L))).Nonempty := ⟨Ωstar, hmem⟩
  rw [maxDof_def]
  split_ifs
  refine le_antisymm (Finset.sup'_le hne _ hub) ?_
  rw [← hv]
  exact Finset.le_sup' (fun Ω ↦ dofObjective Ω (maxPerUserStreams L G t Ω)) hmem

/-- Figure 1 (`SIMULATION_RESULTS.tex`, line 8), `L = 3, G = 2, t = 1, Ω = 3, K = 10`:
each user attains `β = 2` streams, total DoF is `6 = maxDof 10 1 3 2`, and `q = 1` sub-stream
suffices (`choose (3 - 1) 1 = 2`). -/
theorem fig1_L3_dof_regime :
    maxPerUserStreams 3 2 1 3 = 2 ∧ dofObjective 3 2 = 6 ∧
      maxDof 10 1 3 2 = 6 ∧ substreamCount 1 3 2 = 1 := by
  have hβ : maxPerUserStreams 3 2 1 3 = 2 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  have hdof : dofObjective 3 2 = 6 := by simp only [dofObjective_def]; norm_num
  have hmax : maxDof 10 1 3 2 = 6 := by
    refine maxDof_eq_of_bound (Ωstar := 3) (by omega) (by omega) (by rw [hβ, hdof]) ?_
    intro Ω hΩ; rw [Finset.mem_Icc] at hΩ; rcases hΩ with ⟨h1, h2⟩; norm_num at h1 h2
    interval_cases Ω <;> simp only [dofObjective_def, maxPerUserStreams_def,
      Nat.choose] <;> norm_num
  have hq : substreamCount 1 3 2 = 1 := by
    refine substreamCount_eq_of_le ?_ ?_ <;> simp only [Nat.choose] <;> norm_num
  exact ⟨hβ, hdof, hmax, hq⟩

/-- Figure 1 (`SIMULATION_RESULTS.tex`, lines 8–11), `L = 4, G = 2, t = 1, Ω = 3, K = 10`:
keeping `Ω = 3` fixed preserves `β = 2` streams per user, DoF `6`, and `q = 1` sub-stream while
leaving surplus spatial degrees of freedom (`maxDof 10 1 4 2 = 48 / 7` at `Ω = 4`). -/
theorem fig1_L4_dof_regime :
    maxPerUserStreams 4 2 1 3 = 2 ∧ dofObjective 3 2 = 6 ∧
      dofObjective 3 (maxPerUserStreams 4 2 1 3) = 6 ∧
      substreamCount 1 3 2 = 1 ∧ maxDof 10 1 4 2 = 48 / 7 := by
  have hβ : maxPerUserStreams 4 2 1 3 = 2 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  have hdof : dofObjective 3 2 = 6 := by simp only [dofObjective_def]; norm_num
  have hq : substreamCount 1 3 2 = 1 := by
    refine substreamCount_eq_of_le ?_ ?_ <;> simp only [Nat.choose] <;> norm_num
  have hmax : maxDof 10 1 4 2 = 48 / 7 := by
    refine maxDof_eq_of_bound (Ωstar := 4) (by omega) (by omega)
      (by simp only [dofObjective_def, maxPerUserStreams_def, Nat.choose]; norm_num) ?_
    intro Ω hΩ; rw [Finset.mem_Icc] at hΩ; rcases hΩ with ⟨h1, h2⟩; norm_num at h1 h2
    interval_cases Ω <;> simp only [dofObjective_def, maxPerUserStreams_def,
      Nat.choose] <;> norm_num
  exact ⟨hβ, hdof, by rw [hβ, hdof], hq, hmax⟩

/-- Figure 2 (`SIMULATION_RESULTS.tex`, lines 14–16), `L = 6, G = 3, t = 2, Ω = 4, K = 10`:
each served user receives `β = 3` streams, achieving total DoF `12` at `Ω = 4` with `q = 1`
sub-stream (`choose (4 - 1) 2 = 3`), and overall `maxDof 10 2 6 3 = 180 / 13`. -/
theorem fig2_L6_G3_dof_regime :
    maxPerUserStreams 6 3 2 4 = 3 ∧ dofObjective 4 3 = 12 ∧
      dofObjective 4 (maxPerUserStreams 6 3 2 4) = 12 ∧
      substreamCount 2 4 3 = 1 ∧ maxDof 10 2 6 3 = 180 / 13 := by
  have hβ : maxPerUserStreams 6 3 2 4 = 3 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  have hdof : dofObjective 4 3 = 12 := by simp only [dofObjective_def]; norm_num
  have hq : substreamCount 2 4 3 = 1 := by
    refine substreamCount_eq_of_le ?_ ?_ <;> simp only [Nat.choose] <;> norm_num
  have hmax : maxDof 10 2 6 3 = 180 / 13 := by
    refine maxDof_eq_of_bound (Ωstar := 5) (by omega) (by omega)
      (by simp only [dofObjective_def, maxPerUserStreams_def, Nat.choose]; norm_num) ?_
    intro Ω hΩ; rw [Finset.mem_Icc] at hΩ; rcases hΩ with ⟨h1, h2⟩; norm_num at h1 h2
    interval_cases Ω <;> simp only [dofObjective_def, maxPerUserStreams_def,
      Nat.choose] <;> norm_num
  exact ⟨hβ, hdof, by rw [hβ, hdof], hq, hmax⟩

/-- Figure 2 (`SIMULATION_RESULTS.tex`, lines 14–16), `L = 7, t = 2, Ω = 4`:
increasing `(L, G)` from `(6, 3)` to `(7, 4)` raises `maxPerUserStreams` from `3` to `4` (and total
DoF at `Ω = 4` from `12` to `16`), whereas `(L, G) = (7, 3)` remains receiver-limited at
`β = 3` and DoF `12`. -/
theorem fig2_L7_G4_dof_regime :
    maxPerUserStreams 7 4 2 4 = 4 ∧ dofObjective 4 4 = 16 ∧
      maxPerUserStreams 7 3 2 4 = 3 ∧ dofObjective 4 3 = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [maxPerUserStreams_def, dofObjective_def, Nat.choose] <;> norm_num

/-- Figure 2 (`SIMULATION_RESULTS.tex`, lines 16–17) zero-cache baseline (`t = 0`):
conventional MIMO without coded caching on `K = 10, L = 6, G = 3` has `maxDof 10 0 6 3 = 6`,
strictly half the `Ω = 4` DoF `12` of the `t = 2` coded-caching design. -/
theorem fig2_zero_cache_dof_gap :
    maxDof 10 0 6 3 = 6 ∧ maxDof 10 0 6 3 < dofObjective 4 (maxPerUserStreams 6 3 2 4) ∧
      maxDof 10 0 6 3 < maxDof 10 2 6 3 := by
  have hzero : maxDof 10 0 6 3 = 6 := by
    refine maxDof_eq_of_bound (Ωstar := 2) (by omega) (by omega)
      (by simp only [dofObjective_def, maxPerUserStreams_def, Nat.choose]; norm_num) ?_
    intro Ω hΩ; rw [Finset.mem_Icc] at hΩ; rcases hΩ with ⟨h1, h2⟩; norm_num at h1 h2
    interval_cases Ω <;> simp only [dofObjective_def, maxPerUserStreams_def,
      Nat.choose] <;> norm_num
  have hcc : dofObjective 4 (maxPerUserStreams 6 3 2 4) = 12 := fig2_L6_G3_dof_regime.2.2.1
  have hmax : maxDof 10 2 6 3 = 180 / 13 := fig2_L6_G3_dof_regime.2.2.2.2
  refine ⟨hzero, ?_, ?_⟩ <;> linarith

/-- Figure 3 (`SIMULATION_RESULTS.tex`, lines 20–27), `K = 10, L = 2, G = 2, t = 1, Ω = 2`:
`maxPerUserStreams 2 2 1 2 = 2`, `maxDof 10 1 2 2 = 4`, and `substreamCount 1 2 2 = 2`, whereas the
single-stream baseline `q = 1` (`β = choose (2 - 1) 1 = 1`) achieves only DoF `2` (a DoF gap of
`2`). -/
theorem fig3_L2_G2_substream_regime :
    maxPerUserStreams 2 2 1 2 = 2 ∧ dofObjective 2 2 = 4 ∧
      maxDof 10 1 2 2 = 4 ∧ substreamCount 1 2 2 = 2 ∧
      dofObjective 2 (Nat.choose (2 - 1) 1 : ℝ) = 2 ∧
      dofObjective 2 2 - dofObjective 2 (Nat.choose (2 - 1) 1 : ℝ) = 2 := by
  have hβ : maxPerUserStreams 2 2 1 2 = 2 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  have hdof : dofObjective 2 2 = 4 := by simp only [dofObjective_def]; norm_num
  have hmax : maxDof 10 1 2 2 = 4 := by
    refine maxDof_eq_of_bound (Ωstar := 2) (by omega) (by omega) (by rw [hβ, hdof]) ?_
    intro Ω hΩ; rw [Finset.mem_Icc] at hΩ; rcases hΩ with ⟨h1, h2⟩; norm_num at h1 h2
    interval_cases Ω <;> simp only [dofObjective_def, maxPerUserStreams_def,
      Nat.choose] <;> norm_num
  have hq : substreamCount 1 2 2 = 2 := by
    refine substreamCount_eq_of_le ?_ ?_ <;> simp only [Nat.choose] <;> norm_num
  have hbase : dofObjective 2 (Nat.choose (2 - 1) 1 : ℝ) = 2 := by
    simp only [dofObjective_def, Nat.choose]; norm_num
  exact ⟨hβ, hdof, hmax, hq, hbase, by linarith⟩

/-- Figure 3 (`SIMULATION_RESULTS.tex`, lines 20–27), `K = 10, L = 8, G = 4, t = 1, Ω = 3`:
`maxPerUserStreams 8 4 1 3 = 4`, `dofObjective 3 4 = 12`, and `substreamCount 1 3 4 = 2`, whereas
the `q = 1` baseline (`β = choose (3 - 1) 1 = 2`) achieves only DoF `6` (a DoF gap of `6`). -/
theorem fig3_L8_G4_substream_regime :
    maxPerUserStreams 8 4 1 3 = 4 ∧ dofObjective 3 4 = 12 ∧
      dofObjective 3 (maxPerUserStreams 8 4 1 3) = 12 ∧ substreamCount 1 3 4 = 2 ∧
      dofObjective 3 (Nat.choose (3 - 1) 1 : ℝ) = 6 ∧
      dofObjective 3 4 - dofObjective 3 (Nat.choose (3 - 1) 1 : ℝ) = 6 := by
  have hβ : maxPerUserStreams 8 4 1 3 = 4 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  have hdof : dofObjective 3 4 = 12 := by simp only [dofObjective_def]; norm_num
  have hq : substreamCount 1 3 4 = 2 := by
    refine substreamCount_eq_of_le ?_ ?_ <;> simp only [Nat.choose] <;> norm_num
  have hbase : dofObjective 3 (Nat.choose (3 - 1) 1 : ℝ) = 6 := by
    simp only [dofObjective_def, Nat.choose]; norm_num
  exact ⟨hβ, hdof, by rw [hβ, hdof], hq, hbase, by linarith⟩

/-- Figure 3 (`SIMULATION_RESULTS.tex`, lines 28–33), `L = 5, G = 4, t = 1, Ω = 3`:
with only `L = 5` transmit antennas, `maxPerUserStreams 5 4 1 3 = 10 / 3 < 4` (total DoF `10`),
failing to reach the receiver-limited `4` streams per user. -/
theorem fig3_L5_G4_insufficient_tx_antennas :
    maxPerUserStreams 5 4 1 3 = 10 / 3 ∧ maxPerUserStreams 5 4 1 3 < 4 ∧
      dofObjective 3 (maxPerUserStreams 5 4 1 3) = 10 := by
  have hβ : maxPerUserStreams 5 4 1 3 = 10 / 3 := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  refine ⟨hβ, by linarith, ?_⟩
  rw [hβ, dofObjective_def]; norm_num

/-- Figure 3 (`SIMULATION_RESULTS.tex`, lines 31–33) transmit-antenna threshold for
`G = 4, t = 1, Ω = 3`: attaining `4` parallel streams per user requires `6 ≤ L` transmit
antennas. -/
theorem fig3_G4_Omega3_tx_threshold (L : ℕ) :
    4 ≤ maxPerUserStreams L 4 1 3 ↔ 6 ≤ L := by
  have hβ : maxPerUserStreams L 4 1 3 = min 4 (((L : ℝ) * 2) / 3) := by
    simp only [maxPerUserStreams_def, Nat.choose]; norm_num
  rw [hβ, le_min_iff]
  constructor
  · rintro ⟨_, hL⟩
    have hL' : (6 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast hL'
  · intro hL
    have hL' : (6 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    refine ⟨le_rfl, by linarith⟩

/-! ### 2. Joint Multi-User MIMO-CC Non-Vacuity Witness -/

private def witnessNet : MimoCodedCachingNetwork where
  K := 4
  N := 4
  t := 1
  L := 3
  G := 2
  Ω := 3
  P_T := 2
  N0 := 1
  hK := by decide
  ht := by decide
  hΩ_low := by decide
  hΩ_high := by decide
  hG := by decide
  hL := by decide
  hPT := by norm_num
  hN0 := by norm_num

private def witnessSlot : Finset (Fin 4) := {0, 1, 2}

private lemma witness_multicastGroups :
    multicastGroups witnessSlot 1 = {{0, 1}, {0, 2}, {1, 2}} := by decide

private lemma witness_desiredGroups_0 : desiredGroups witnessSlot 1 0 = {{0, 1}, {0, 2}} := by
  decide

private lemma witness_desiredGroups_1 : desiredGroups witnessSlot 1 1 = {{0, 1}, {1, 2}} := by
  decide

private lemma witness_desiredGroups_2 : desiredGroups witnessSlot 1 2 = {{0, 2}, {1, 2}} := by
  decide

private def witnessChannel : Fin 4 → Matrix (Fin 2) (Fin 3) ℂ
  | 0 => Matrix.of ![![1, 0, 0], ![0, 1, 0]]
  | 1 => Matrix.of ![![1, 0, 0], ![0, 0, 1]]
  | 2 => Matrix.of ![![0, 1, 0], ![0, 0, 1]]
  | 3 => Matrix.of ![![1, 0, 0], ![0, 1, 0]]

private noncomputable def witnessBeamformers : TxBeamformers 4 3 1 :=
  fun T _ ↦
    if T = ({0, 1} : Finset (Fin 4)) then WithLp.toLp 2 ![(1 / 2 : ℂ), 0, 0]
    else if T = ({0, 2} : Finset (Fin 4)) then WithLp.toLp 2 ![0, (1 / 2 : ℂ), 0]
    else if T = ({1, 2} : Finset (Fin 4)) then WithLp.toLp 2 ![0, 0, (1 / 2 : ℂ)]
    else 0

private lemma witness_sum_multicastGroups {α : Type*} [AddCommMonoid α]
    (f : Finset (Fin 4) → α) :
    ∑ T ∈ multicastGroups witnessSlot 1, f T = f {0, 1} + f {0, 2} + f {1, 2} := by
  rw [witness_multicastGroups, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma witness_beam_01 :
    witnessBeamformers {0, 1} 0 = WithLp.toLp 2 ![(1 / 2 : ℂ), 0, 0] := by
  simp [witnessBeamformers]

private lemma witness_beam_02 :
    witnessBeamformers {0, 2} 0 = WithLp.toLp 2 ![0, (1 / 2 : ℂ), 0] := by
  have h : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
  simp [witnessBeamformers, h]

private lemma witness_beam_12 :
    witnessBeamformers {1, 2} 0 = WithLp.toLp 2 ![0, 0, (1 / 2 : ℂ)] := by
  have h1 : ({1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
  have h2 : ({1, 2} : Finset (Fin 4)) ≠ {0, 2} := by decide
  simp [witnessBeamformers, h1, h2]

private lemma witness_erase_01 :
    ((multicastGroups witnessSlot 1) ×ˢ (Finset.univ : Finset (Fin 1))).erase ({0, 1}, 0) =
      {({0, 2}, 0), ({1, 2}, 0)} := by decide

private lemma witness_erase_02 :
    ((multicastGroups witnessSlot 1) ×ˢ (Finset.univ : Finset (Fin 1))).erase ({0, 2}, 0) =
      {({0, 1}, 0), ({1, 2}, 0)} := by decide

private lemma witness_erase_12 :
    ((multicastGroups witnessSlot 1) ×ˢ (Finset.univ : Finset (Fin 1))).erase ({1, 2}, 0) =
      {({0, 1}, 0), ({0, 2}, 0)} := by decide

private lemma witness_sum_pair {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {a b : α} (hab : a ≠ b) (f : α → β) :
    ∑ p ∈ ({a, b} : Finset α), f p = f a + f b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

private lemma witness_totalTxPower : totalTxPower witnessSlot 1 witnessBeamformers = 3 / 4 := by
  rw [totalTxPower_def, witness_sum_multicastGroups]
  simp [witness_beam_01, witness_beam_02, witness_beam_12,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  norm_num

private lemma witness_rxCovMatrix_eq (k : Fin 4) (hk : k ∈ witnessSlot) :
    rxCovMatrix (witnessChannel k) witnessSlot 1 1 witnessBeamformers =
      ((5 / 4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [rxCovMatrix_def, witness_sum_multicastGroups]
  fin_cases hk <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three] <;>
    norm_num

private lemma witness_rxCovMatrix_inv (k : Fin 4) (hk : k ∈ witnessSlot) :
    (rxCovMatrix (witnessChannel k) witnessSlot 1 1 witnessBeamformers)⁻¹ =
      ((4 / 5 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [witness_rxCovMatrix_eq k hk]
  refine Matrix.inv_eq_right_inv ?_
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma witness_sinr_and_mse (k : Fin 4) (hk : k ∈ witnessSlot)
    (T : Finset (Fin 4)) (hT : T ∈ desiredGroups witnessSlot 1 k) (i : Fin 1) :
    sinr (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i
        (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) = 1 / 4 ∧
      mse (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i
        (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) = 4 / 5 := by
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [sinr_def, mse_def, interferenceNoisePower_def, lmmseCombiner_def,
    witness_rxCovMatrix_inv k hk]
  fin_cases hk
  · rw [witness_desiredGroups_0, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [witness_erase_01, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [witness_erase_02, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
  · rw [witness_desiredGroups_1, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [witness_erase_01, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [witness_erase_12, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
  · rw [witness_desiredGroups_2, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl
    · rw [witness_erase_02, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num
    · rw [witness_erase_12, witness_sum_pair (by decide)]
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_beam_12,
        EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      norm_num

/-- Joint non-vacuity witness for the multi-user MIMO coded-caching architecture: exhibits a
concrete nontrivial network (`K = 4, N = 4, t = 1, L = 3, G = 2, Ω = 3, P_T = 2, N0 = 1`),
scheduled slot `S = {0, 1, 2} ∈ net.deliverySlots`, nonzero full-rank channels `H`, nonzero
power-feasible transmit beamformers `w`, and LMMSE receive combiners `u` achieving strictly
positive SINRs, worst-case sum-rate, symmetric delivery rate, and SCA epigraph feasibility. -/
theorem exists_nondegenerate_mimo_cc_instance :
    ∃ (net : MimoCodedCachingNetwork) (S : Finset (Fin net.K)) (hS : S.Nonempty)
      (hG : ∀ k ∈ S, (desiredGroups S net.t k).Nonempty)
      (H : Fin net.K → Matrix (Fin net.G) (Fin net.L) ℂ)
      (w : TxBeamformers net.K net.L 1),
      net.K = 4 ∧ net.N = 4 ∧ net.t = 1 ∧ net.L = 3 ∧ net.G = 2 ∧ net.Ω = 3 ∧
      net.P_T = 2 ∧ net.N0 = 1 ∧ S ∈ net.deliverySlots ∧
      (∀ k : Fin net.K, H k ≠ 0) ∧ w ≠ 0 ∧
      totalTxPower S net.t w ≤ net.P_T ∧
      let u : RxCombiners net.K net.G 1 :=
        fun k T i ↦ lmmseCombiner (H k) S net.t net.N0 w T i
      (∀ k ∈ S, ∀ T ∈ desiredGroups S net.t k, ∀ i : Fin 1,
        0 < sinr (H k) S net.t net.N0 w T i (u k T i)) ∧
      0 < worstCaseSumRate H S hS net.t hG net.N0 w u ∧
      0 < symmetricRate net net.deliverySlots
        (fun _ ↦ worstCaseSumRate H S hS net.t hG net.N0 w u) ∧
      ∃ (tBar rRate : Fin net.K → Finset (Fin net.K) → Fin 1 → ℝ)
        (r : Fin net.K → Fin 1 → ℝ) (r_c : ℝ),
        0 < r_c ∧ IsScaEpigraphFeasible H S net.t net.P_T net.N0 tBar w u r_c r rRate := by
  have hS : witnessSlot.Nonempty := ⟨0, by decide⟩
  have hG : ∀ k ∈ witnessSlot, (desiredGroups witnessSlot 1 k).Nonempty := by
    intro k hk; fin_cases hk
    · exact ⟨{0, 1}, by rw [witness_desiredGroups_0]; simp⟩
    · exact ⟨{0, 1}, by rw [witness_desiredGroups_1]; simp⟩
    · exact ⟨{0, 2}, by rw [witness_desiredGroups_2]; simp⟩
  refine ⟨witnessNet, witnessSlot, hS, hG, witnessChannel, witnessBeamformers,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact (MimoCodedCachingNetwork.mem_deliverySlots witnessNet witnessSlot).mpr (by decide)
  · intro k; fin_cases k <;> intro h0
    · have h00 : witnessChannel 0 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
    · have h00 : witnessChannel 1 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
    · have h01 : witnessChannel 2 0 1 = 0 := congr_fun (congr_fun h0 0) 1
      simp [witnessChannel] at h01
    · have h00 : witnessChannel 3 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
  · intro hw
    have h0 : witnessBeamformers {0, 1} 0 = 0 := congr_fun (congr_fun hw {0, 1}) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [witnessBeamformers] at h1
  · change totalTxPower witnessSlot 1 witnessBeamformers ≤ 2
    linarith [witness_totalTxPower]
  · change (∀ k ∈ witnessSlot, ∀ T ∈ desiredGroups witnessSlot 1 k, ∀ i : Fin 1,
      0 < sinr (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i
        (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i)) ∧
      0 < worstCaseSumRate witnessChannel witnessSlot hS 1 hG 1 witnessBeamformers
        (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) ∧
      0 < symmetricRate witnessNet witnessNet.deliverySlots
        (fun _ ↦ worstCaseSumRate witnessChannel witnessSlot hS 1 hG 1 witnessBeamformers
          (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i)) ∧
      ∃ (tBar rRate : Fin 4 → Finset (Fin 4) → Fin 1 → ℝ)
        (r : Fin 4 → Fin 1 → ℝ) (r_c : ℝ),
        0 < r_c ∧ IsScaEpigraphFeasible witnessChannel witnessSlot 1 2 1 tBar
          witnessBeamformers
          (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i)
          r_c r rRate
    have hsinr : ∀ k ∈ witnessSlot, ∀ T ∈ desiredGroups witnessSlot 1 k, ∀ i : Fin 1,
        0 < sinr (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i
          (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) := by
      intro k hk T hT i; rw [(witness_sinr_and_mse k hk T hT i).1]; norm_num
    have hrate : ∀ k ∈ witnessSlot, ∀ T ∈ desiredGroups witnessSlot 1 k, ∀ i : Fin 1,
        0 < substreamRate (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i
          (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) := by
      intro k hk T hT i; rw [substreamRate_def, (witness_sinr_and_mse k hk T hT i).1]
      exact Real.logb_pos (by norm_num) (by norm_num)
    have hworst : 0 < worstCaseSumRate witnessChannel witnessSlot hS 1 hG 1 witnessBeamformers
        (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) := by
      rw [worstCaseSumRate_def, Finset.lt_inf'_iff]
      intro k _; rw [Fin.sum_univ_one, Finset.lt_inf'_iff]
      intro T hT; exact hrate k.1 k.2 T hT 0
    refine ⟨hsinr, hworst,
      symmetricRate_pos witnessNet witnessNet.deliverySlots_nonempty (fun _ _ ↦ hworst),
      fun _ _ _ ↦ 0, fun _ _ _ ↦ 1 / 5, fun _ _ ↦ 1 / 5, 1 / 5, by norm_num,
      by linarith [witness_totalTxPower], fun _ _ ↦ by simp, ?_⟩
    intro k hk T hT i
    refine ⟨le_rfl, ?_⟩
    rw [(witness_sinr_and_mse k hk T hT i).2, scaTangent_def, scaSlope_def, scaIntercept_def]
    simp only [neg_zero, Real.rpow_zero, mul_one, zero_mul, add_zero]
    linarith [log_two_lt_one]

private noncomputable def witnessKktNet : MimoCodedCachingNetwork where
  K := 4
  N := 4
  t := 1
  L := 3
  G := 2
  Ω := 3
  P_T := 3 / 4
  N0 := 1
  hK := by decide
  ht := by decide
  hΩ_low := by decide
  hΩ_high := by decide
  hG := by decide
  hL := by decide
  hPT := by norm_num
  hN0 := by norm_num

private noncomputable def witnessKktDual : DualMultipliers 4 1 where
  lam := fun _ _ _ ↦ 1 / (6 * Real.log 2)
  zeta := fun _ ↦ 1 / 3
  v := fun _ _ _ ↦ 1 / 6
  mu := 16 / (75 * Real.log 2)

private noncomputable def witnessKktDir (T : Finset (Fin 4)) : EuclideanSpace ℂ (Fin 3) :=
  if T = ({0, 1} : Finset (Fin 4)) then WithLp.toLp 2 ![(2 / 5 : ℂ), 0, 0]
  else if T = ({0, 2} : Finset (Fin 4)) then WithLp.toLp 2 ![0, (2 / 5 : ℂ), 0]
  else if T = ({1, 2} : Finset (Fin 4)) then WithLp.toLp 2 ![0, 0, (2 / 5 : ℂ)]
  else 0

private lemma witness_kktDir_01 :
    witnessKktDir {0, 1} = WithLp.toLp 2 ![(2 / 5 : ℂ), 0, 0] := by
  simp [witnessKktDir]

private lemma witness_kktDir_02 :
    witnessKktDir {0, 2} = WithLp.toLp 2 ![0, (2 / 5 : ℂ), 0] := by
  have h : ({0, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
  simp [witnessKktDir, h]

private lemma witness_kktDir_12 :
    witnessKktDir {1, 2} = WithLp.toLp 2 ![0, 0, (2 / 5 : ℂ)] := by
  have h1 : ({1, 2} : Finset (Fin 4)) ≠ {0, 1} := by decide
  have h2 : ({1, 2} : Finset (Fin 4)) ≠ {0, 2} := by decide
  simp [witnessKktDir, h1, h2]

private lemma witness_H_conj_lmmse (k : Fin 4) (hk : k ∈ witnessSlot)
    (T : Finset (Fin 4)) (hT : T ∈ desiredGroups witnessSlot 1 k) :
    (witnessChannel k).conjTranspose.toEuclideanLin
        (lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T 0) =
      witnessKktDir T := by
  rw [lmmseCombiner_def, witness_rxCovMatrix_inv k hk]
  fin_cases hk
  · rw [witness_desiredGroups_0, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> ext r <;> fin_cases r <;>
      simp [witnessChannel, witness_beam_01, witness_beam_02, witness_kktDir_01,
        witness_kktDir_02, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [witness_desiredGroups_1, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> ext r <;> fin_cases r <;>
      simp [witnessChannel, witness_beam_01, witness_beam_12, witness_kktDir_01,
        witness_kktDir_12, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  · rw [witness_desiredGroups_2, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> ext r <;> fin_cases r <;>
      simp [witnessChannel, witness_beam_02, witness_beam_12, witness_kktDir_02,
        witness_kktDir_12, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma witness_sum_slot {α : Type*} [AddCommMonoid α] (f : Fin 4 → α) :
    ∑ k ∈ witnessSlot, f k = f 0 + f 1 + f 2 := by
  change ∑ k ∈ ({0, 1, 2} : Finset (Fin 4)), f k = f 0 + f 1 + f 2
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

private lemma witness_kkt_stat_w :
    ∀ T ∈ multicastGroups witnessSlot 1, ∀ i : Fin 1,
      Matrix.toEuclideanLin
        (kktPrecoderMatrix witnessChannel witnessSlot 1 witnessKktDual.lam witnessKktDual.mu
          (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i))
        (witnessBeamformers T i) =
        kktPrecoderVector witnessChannel witnessKktDual.lam
          (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i)
          T i := by
  have h01 : (witnessChannel 0).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 0) witnessSlot 1 1 witnessBeamformers {0, 1} 0) =
      WithLp.toLp 2 ![(2 / 5 : ℂ), 0, 0] := by
    rw [witness_H_conj_lmmse 0 (by decide) {0, 1} (by rw [witness_desiredGroups_0]; simp),
      witness_kktDir_01]
  have h02 : (witnessChannel 0).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 0) witnessSlot 1 1 witnessBeamformers {0, 2} 0) =
      WithLp.toLp 2 ![0, (2 / 5 : ℂ), 0] := by
    rw [witness_H_conj_lmmse 0 (by decide) {0, 2} (by rw [witness_desiredGroups_0]; simp),
      witness_kktDir_02]
  have h10 : (witnessChannel 1).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 1) witnessSlot 1 1 witnessBeamformers {0, 1} 0) =
      WithLp.toLp 2 ![(2 / 5 : ℂ), 0, 0] := by
    rw [witness_H_conj_lmmse 1 (by decide) {0, 1} (by rw [witness_desiredGroups_1]; simp),
      witness_kktDir_01]
  have h12 : (witnessChannel 1).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 1) witnessSlot 1 1 witnessBeamformers {1, 2} 0) =
      WithLp.toLp 2 ![0, 0, (2 / 5 : ℂ)] := by
    rw [witness_H_conj_lmmse 1 (by decide) {1, 2} (by rw [witness_desiredGroups_1]; simp),
      witness_kktDir_12]
  have h20 : (witnessChannel 2).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 2) witnessSlot 1 1 witnessBeamformers {0, 2} 0) =
      WithLp.toLp 2 ![0, (2 / 5 : ℂ), 0] := by
    rw [witness_H_conj_lmmse 2 (by decide) {0, 2} (by rw [witness_desiredGroups_2]; simp),
      witness_kktDir_02]
  have h21 : (witnessChannel 2).conjTranspose.toEuclideanLin
      (lmmseCombiner (witnessChannel 2) witnessSlot 1 1 witnessBeamformers {1, 2} 0) =
      WithLp.toLp 2 ![0, 0, (2 / 5 : ℂ)] := by
    rw [witness_H_conj_lmmse 2 (by decide) {1, 2} (by rw [witness_desiredGroups_2]; simp),
      witness_kktDir_12]
  have hM : kktPrecoderMatrix witnessChannel witnessSlot 1 witnessKktDual.lam witnessKktDual.mu
      (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i) =
      ((4 / (15 * Real.log 2) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [kktPrecoderMatrix_def, witness_sum_slot, witness_desiredGroups_0, witness_desiredGroups_1,
      witness_desiredGroups_2,
      witness_sum_pair (by decide : ({0, 1} : Finset (Fin 4)) ≠ {0, 2}),
      witness_sum_pair (by decide : ({0, 1} : Finset (Fin 4)) ≠ {1, 2}),
      witness_sum_pair (by decide : ({0, 2} : Finset (Fin 4)) ≠ {1, 2})]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [h01, h02, h10, h12, h20, h21]
    ext r c; fin_cases r <;> fin_cases c <;>
      simp [witnessKktDual] <;> ring
  intro T hT i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  rw [hM, kktPrecoderVector_def]
  rw [witness_multicastGroups, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hT
  rcases hT with rfl | rfl | rfl
  · rw [witness_sum_pair (by decide : (0 : Fin 4) ≠ 1), h01, h10]
    ext r; fin_cases r <;>
      simp [witnessKktDual, witness_beam_01, Matrix.toEuclideanLin]; ring
  · rw [witness_sum_pair (by decide : (0 : Fin 4) ≠ 2), h02, h20]
    ext r; fin_cases r <;>
      simp [witnessKktDual, witness_beam_02, Matrix.toEuclideanLin]; ring
  · rw [witness_sum_pair (by decide : (1 : Fin 4) ≠ 2), h12, h21]
    ext r; fin_cases r <;>
      simp [witnessKktDual, witness_beam_12, Matrix.toEuclideanLin]; ring

/-- Joint non-vacuity witness for the KKT stationarity system (`IsKktStationary`) with LMMSE
receive combiners and an active transmit power constraint: exhibits a concrete multi-user MIMO-CC
network (`K = 4, N = 4, t = 1, L = 3, G = 2, Ω = 3, P_T = 3 / 4, N0 = 1`), scheduled slot
`S = {0, 1, 2} ∈ net.deliverySlots` (`S.card = 3`), nonzero channels `H`, nonzero transmit
beamformers `w` satisfying `totalTxPower S net.t w = net.P_T`, LMMSE receive combiners `u`,
strictly positive common rate `r_c > 0`, and dual multipliers `dual` with `0 < dual.mu` satisfying
all primal, dual, stationarity, and complementary slackness conditions of `IsKktStationary`. -/
theorem exists_nondegenerate_kkt_lmmse_instance :
    ∃ (net : MimoCodedCachingNetwork) (S : Finset (Fin net.K))
      (H : Fin net.K → Matrix (Fin net.G) (Fin net.L) ℂ)
      (tBar : Fin net.K → Finset (Fin net.K) → Fin 1 → ℝ)
      (dual : DualMultipliers net.K 1)
      (w : TxBeamformers net.K net.L 1)
      (r_c : ℝ) (r : Fin net.K → Fin 1 → ℝ)
      (tRate : Fin net.K → Finset (Fin net.K) → Fin 1 → ℝ),
      net.K = 4 ∧ net.N = 4 ∧ net.t = 1 ∧ net.L = 3 ∧ net.G = 2 ∧ net.Ω = 3 ∧
      net.P_T = 3 / 4 ∧ net.N0 = 1 ∧ S ∈ net.deliverySlots ∧ S.card = 3 ∧
      (∀ k : Fin net.K, H k ≠ 0) ∧ w ≠ 0 ∧
      totalTxPower S net.t w = net.P_T ∧
      0 < r_c ∧ 0 < dual.mu ∧
      let u : RxCombiners net.K net.G 1 :=
        fun k T i ↦ lmmseCombiner (H k) S net.t net.N0 w T i
      IsKktStationary H S net.t net.P_T net.N0 tBar dual w u r_c r tRate := by
  let rc : ℝ := 1 / (5 * Real.log 2)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog_pos
  have htan : scaTangent 0 rc = 4 / 5 := by
    simp only [rc, scaTangent_def, scaSlope_def, scaIntercept_def, neg_zero, Real.rpow_zero,
      mul_one, zero_mul, add_zero]
    field_simp
    ring
  refine ⟨witnessKktNet, witnessSlot, witnessChannel, fun _ _ _ ↦ 0, witnessKktDual,
    witnessBeamformers, rc, fun _ _ ↦ rc, fun _ _ _ ↦ rc,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, by decide, ?_, ?_,
    witness_totalTxPower, by dsimp only [rc]; positivity,
      by dsimp only [witnessKktDual]; positivity,
    ?_⟩
  · exact (MimoCodedCachingNetwork.mem_deliverySlots witnessKktNet witnessSlot).mpr (by decide)
  · intro k; fin_cases k <;> intro h0
    · have h00 : witnessChannel 0 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
    · have h00 : witnessChannel 1 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
    · have h01 : witnessChannel 2 0 1 = 0 := congr_fun (congr_fun h0 0) 1
      simp [witnessChannel] at h01
    · have h00 : witnessChannel 3 0 0 = 0 := congr_fun (congr_fun h0 0) 0
      simp [witnessChannel] at h00
  · intro hw
    have h0 : witnessBeamformers {0, 1} 0 = 0 := congr_fun (congr_fun hw {0, 1}) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp h0) 0
    simp [witnessBeamformers] at h1
  · change IsKktStationary witnessChannel witnessSlot 1 (3 / 4) 1 (fun _ _ _ ↦ 0)
      witnessKktDual witnessBeamformers
      (fun k T i ↦ lmmseCombiner (witnessChannel k) witnessSlot 1 1 witnessBeamformers T i)
      rc (fun _ _ ↦ rc) (fun _ _ _ ↦ rc)
    refine
      { primalFeasible := ⟨le_of_eq witness_totalTxPower, fun _ _ ↦ by simp, ?_⟩
        lam_nonneg := fun _ _ _ _ _ ↦ by dsimp only [witnessKktDual]; positivity
        zeta_nonneg := fun _ _ ↦ by dsimp only [witnessKktDual]; positivity
        v_nonneg := fun _ _ _ _ _ ↦ by dsimp only [witnessKktDual]; positivity
        mu_nonneg := by dsimp only [witnessKktDual]; positivity
        stat_rc := by
          rw [witness_sum_slot]
          dsimp only [witnessKktDual]
          norm_num
        stat_r := fun k hk _ ↦ by
          fin_cases hk
          · rw [witness_desiredGroups_0, witness_sum_pair (by decide)]
            dsimp only [witnessKktDual]; norm_num
          · rw [witness_desiredGroups_1, witness_sum_pair (by decide)]
            dsimp only [witnessKktDual]; norm_num
          · rw [witness_desiredGroups_2, witness_sum_pair (by decide)]
            dsimp only [witnessKktDual]; norm_num
        stat_t := fun _ _ _ _ _ ↦ by
          dsimp only [witnessKktDual]
          rw [scaSlope_def]
          simp only [neg_zero, Real.rpow_zero, mul_one]
          field_simp
          ring
        stat_w := witness_kkt_stat_w
        comp_power := by rw [witness_totalTxPower]; ring
        comp_zeta := fun _ _ ↦ by simp
        comp_v := fun _ _ _ _ _ ↦ by simp
        comp_lam := fun k hk T hT i ↦ by
          rw [(witness_sinr_and_mse k hk T hT i).2, htan]
          ring }
    · intro k hk T hT i
      refine ⟨le_rfl, ?_⟩
      rw [(witness_sinr_and_mse k hk T hT i).2, htan]

/-! ### 3. Source-Discrepancy Counterexamples (`README.md`, Formalization Notes) -/

/-- Note 1 (`Multi-Group_Multicast_Communication_in_Coded_caching.tex`, line 38; see `README.md`,
`## Formalization Notes`): with the printed positive slope `+(ln 2) 2^{-t̄}`, the affine
approximation at `t̄ = 0, t = 1` evaluates to `ln 2 + 1 > 1/2 = 2^{-1}`, violating the concave
lower-bound inequality `2^{-t} ≥ ᾱ t + ψ̄`. -/
theorem sca_slope_sign_counterexample :
    let tBar : ℝ := 0
    let tRate : ℝ := 1
    let alphaPrinted : ℝ := Real.log 2 * (2 : ℝ) ^ (-tBar)
    ¬ ((2 : ℝ) ^ (-tRate) ≥ alphaPrinted * tRate + scaIntercept tBar) := by
  dsimp only; rw [scaIntercept_def]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num; linarith

private noncomputable def note23Dual : DualMultipliers 2 1 where
  lam := fun k T _ ↦ if k = 0 ∧ T = ({0} : Finset (Fin 2)) then 1 / Real.log 2 else 0
  zeta := fun k ↦ if k = 0 then 1 else 0
  v := fun k T _ ↦ if k = 0 ∧ T = ({0} : Finset (Fin 2)) then 1 else 0
  mu := 0

private noncomputable def note23W : TxBeamformers 2 1 1 :=
  fun T _ ↦ if T = ({0} : Finset (Fin 2)) then WithLp.toLp 2 ![(1 : ℂ)] else 0

private noncomputable def note23U : RxCombiners 2 1 1 :=
  fun k T _ ↦ if k = 0 ∧ T = ({0} : Finset (Fin 2)) then WithLp.toLp 2 ![(1 : ℂ)] else 0

private lemma note23_kkt_stationary :
    IsKktStationary (fun _ : Fin 2 ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ))
      ({0, 1} : Finset (Fin 2)) 0 1 1 (fun _ _ _ ↦ 0) note23Dual
      note23W note23U 0 (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog_pos
  have hdg0 : desiredGroups ({0, 1} : Finset (Fin 2)) 0 0 = {{0}} := by decide
  have hdg1 : desiredGroups ({0, 1} : Finset (Fin 2)) 0 1 = {{1}} := by decide
  have hmg : multicastGroups ({0, 1} : Finset (Fin 2)) 0 = {{0}, {1}} := by decide
  refine
    { primalFeasible := ⟨?_, fun _ _ ↦ by simp, ?_⟩
      lam_nonneg := fun k hk T hT i ↦ by
        dsimp only [note23Dual]; split_ifs <;> positivity
      zeta_nonneg := fun k hk ↦ by fin_cases hk <;> simp [note23Dual]
      v_nonneg := fun k hk T hT i ↦ by
        dsimp only [note23Dual]; split_ifs <;> positivity
      mu_nonneg := le_rfl
      stat_rc := by simp [note23Dual]
      stat_r := fun k hk i ↦ by fin_cases hk <;> simp [hdg0, hdg1, note23Dual]
      stat_t := ?_
      stat_w := ?_
      comp_power := by simp [note23Dual]
      comp_zeta := fun _ _ ↦ by simp
      comp_v := fun _ _ _ _ _ ↦ by simp
      comp_lam := ?_ }
  · simp [totalTxPower_def, hmg, note23W, EuclideanSpace.norm_sq_eq]
  · have hnorm1 : ‖(WithLp.toLp 2 ![(1 : ℂ)] : EuclideanSpace ℂ (Fin 1))‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    intro k hk T hT i; fin_cases i; fin_cases hk
    · rw [hdg0, Finset.mem_singleton] at hT; subst hT
      refine ⟨le_rfl, ?_⟩
      simp [mse_def, interferenceNoisePower_def, hmg, note23W, note23U, scaTangent_def,
        scaSlope_def, scaIntercept_def, hnorm1]
    · rw [hdg1, Finset.mem_singleton] at hT; subst hT
      refine ⟨le_rfl, ?_⟩
      simp [mse_def, interferenceNoisePower_def, hmg, note23W, note23U, scaTangent_def,
        scaSlope_def, scaIntercept_def]
  · intro k hk T hT i; fin_cases hk
    · rw [hdg0, Finset.mem_singleton] at hT; subst hT
      simp [note23Dual, scaSlope_def, hlog_ne]
    · rw [hdg1, Finset.mem_singleton] at hT; subst hT
      simp [note23Dual, scaSlope_def]
  · intro T hT i; fin_cases i
    rw [hmg, Finset.mem_insert, Finset.mem_singleton] at hT
    rcases hT with rfl | rfl <;> ext r <;> fin_cases r <;>
      simp [kktPrecoderMatrix_def, kktPrecoderVector_def, hdg0, hdg1, note23Dual,
        note23W, note23U, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
  · have hnorm1 : ‖(WithLp.toLp 2 ![(1 : ℂ)] : EuclideanSpace ℂ (Fin 1))‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    intro k hk T hT i; fin_cases i; fin_cases hk
    · rw [hdg0, Finset.mem_singleton] at hT; subst hT
      simp [mse_def, interferenceNoisePower_def, hmg, note23W, note23U, scaTangent_def,
        scaSlope_def, scaIntercept_def, hnorm1]
    · rw [hdg1, Finset.mem_singleton] at hT; subst hT
      simp [note23Dual]

/-- Note 2 (`Multi-Group_Multicast_Communication_in_Coded_caching.tex`, lines 69–70,
Eq. `(11)`; see `README.md`, `## Formalization Notes`): the printed KKT precoder matrix omits the
dual multipliers `λ_{k,\mathcal{T}}^i` inside the Gram sum, failing stationarity on a concrete
two-user KKT point. -/
theorem kkt_precoder_weight_counterexample :
    ∃ (H : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (S : Finset (Fin 2))
      (tBar : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ) (dual : DualMultipliers 2 1)
      (w : TxBeamformers 2 1 1) (u : RxCombiners 2 1 1)
      (r_c : ℝ) (r : Fin 2 → Fin 1 → ℝ) (tRate : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ),
      S = {0, 1} ∧ IsKktStationary H S 0 1 1 tBar dual w u r_c r tRate ∧
      ((∑ k ∈ S, ∑ Tbar ∈ desiredGroups S 0 k, ∑ j : Fin 1,
          outerSelf ((H k).conjTranspose.toEuclideanLin (u k Tbar j))) +
        (dual.mu : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).toEuclideanLin (w {0} 0) ≠
        kktPrecoderVector H dual.lam u {0} 0 := by
  refine ⟨fun _ ↦ 1, {0, 1}, fun _ _ _ ↦ 0, note23Dual, note23W, note23U,
    0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, rfl, note23_kkt_stationary, ?_⟩
  have hdg0 : desiredGroups ({0, 1} : Finset (Fin 2)) 0 0 = {{0}} := by decide
  have hdg1 : desiredGroups ({0, 1} : Finset (Fin 2)) 0 1 = {{1}} := by decide
  intro heq
  have h0 := congr_fun (congr_arg WithLp.ofLp heq) 0
  have h0' : Complex.log (2 : ℂ) = 1 := by
    simpa [kktPrecoderVector_def, hdg0, hdg1, note23Dual, note23W, note23U,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using h0
  have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by simp
  rw [hlog2, ← Complex.ofReal_one, Complex.ofReal_inj] at h0'
  linarith [log_two_lt_one]

/-- Note 3 (`Multi-Group_Multicast_Communication_in_Coded_caching.tex`, line 73, Eq. `(14)`;
see `README.md`, `## Formalization Notes`): KKT stationarity enforces `∑_{k ∈ S} ζ_k = 1` across
all served users rather than `(1 / q) ∑_{T, i} v_{k,T}^i = 1` for each individual user `k ∈ S`. -/
theorem dual_v_normalization_counterexample :
    ∃ (H : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (S : Finset (Fin 2))
      (tBar : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ) (dual : DualMultipliers 2 1)
      (w : TxBeamformers 2 1 1) (u : RxCombiners 2 1 1)
      (r_c : ℝ) (r : Fin 2 → Fin 1 → ℝ) (tRate : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ),
      S = {0, 1} ∧ IsKktStationary H S 0 1 1 tBar dual w u r_c r tRate ∧
      ¬ (∀ k ∈ S, ((1 : ℝ) / (1 : ℝ)) *
        ∑ T ∈ desiredGroups S 0 k, ∑ i : Fin 1, dual.v k T i = 1) := by
  refine ⟨fun _ ↦ 1, {0, 1}, fun _ _ _ ↦ 0, note23Dual, note23W, note23U,
    0, fun _ _ ↦ 0, fun _ _ _ ↦ 0, rfl, note23_kkt_stationary, ?_⟩
  have hdg1 : desiredGroups ({0, 1} : Finset (Fin 2)) 0 1 = {{1}} := by decide
  intro hall
  have h1 := hall 1 (by decide)
  simp [hdg1, note23Dual] at h1

private noncomputable def note4Dual : DualMultipliers 2 1 where
  lam := fun k T _ ↦ if k = 0 ∧ T = ({0} : Finset (Fin 2)) then 1 / Real.log 2 else 0
  zeta := fun k ↦ if k = 0 then 1 else 0
  v := fun k T _ ↦ if k = 0 ∧ T = ({0} : Finset (Fin 2)) then 1 else 0
  mu := 2 / (9 * Real.log 2)

private noncomputable def note4W : TxBeamformers 2 1 1 :=
  fun T _ ↦ if T = ({0} : Finset (Fin 2)) then WithLp.toLp 2 ![(1 : ℂ)] else 0

private lemma note4_lmmse_zero :
    lmmseCombiner (1 : Matrix (Fin 1) (Fin 1) ℂ) ({0} : Finset (Fin 2)) 0 2
      note4W {0} 0 = WithLp.toLp 2 ![(1 / 3 : ℂ)] := by
  have hmg : multicastGroups ({0} : Finset (Fin 2)) 0 = {{0}} := by decide
  have hcov : rxCovMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ({0} : Finset (Fin 2)) 0 2
      note4W = ((3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    ext r c; fin_cases r; fin_cases c
    simp [rxCovMatrix_def, hmg, note4W, Matrix.toEuclideanLin]
    norm_num
  have hinv : (rxCovMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) ({0} : Finset (Fin 2)) 0 2
      note4W)⁻¹ = ((1 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [hcov]; refine Matrix.inv_eq_right_inv ?_
    ext r c; fin_cases r; fin_cases c; simp
  ext r; fin_cases r
  simp [lmmseCombiner_def, hinv, note4W, Matrix.toEuclideanLin]

/-- Note 4 (`Multi-Group_Multicast_Communication_in_Coded_caching.tex`, line 75, Eq. `(16)`;
see `README.md`, `## Formalization Notes`): the printed uplink-downlink power multiplier omits the
receiver noise variance `N_0`, yielding half the true multiplier when `N_0 = 2, P_T = 1`. -/
theorem uplink_downlink_noise_factor_counterexample :
    ∃ (H : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ) (S : Finset (Fin 2))
      (tBar : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ) (dual : DualMultipliers 2 1)
      (w : TxBeamformers 2 1 1)
      (r_c : ℝ) (r : Fin 2 → Fin 1 → ℝ) (tRate : Fin 2 → Finset (Fin 2) → Fin 1 → ℝ),
      S = {0} ∧
      let u : RxCombiners 2 1 1 := fun k T i ↦ lmmseCombiner (H k) S 0 2 w T i
      totalTxPower S 0 w = 1 ∧
      IsKktStationary H S 0 1 2 tBar dual w u r_c r tRate ∧
      dual.mu ≠ ((1 : ℝ) / 1) *
        ∑ k ∈ S, ∑ T ∈ desiredGroups S 0 k, ∑ i : Fin 1, dual.lam k T i * ‖u k T i‖ ^ 2 := by
  let H : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
  let S : Finset (Fin 2) := {0}
  let rc : ℝ := 1 / (3 * Real.log 2)
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt hlog_pos
  have hdg0 : desiredGroups S 0 0 = {{0}} := by decide
  have hmg : multicastGroups S 0 = {{0}} := by decide
  have hp : totalTxPower S 0 note4W = 1 := by
    simp [S, totalTxPower_def, hmg, note4W, EuclideanSpace.norm_sq_eq]
  have hmse : mse (1 : Matrix (Fin 1) (Fin 1) ℂ) S 0 2 note4W {0} 0
      (lmmseCombiner (1 : Matrix (Fin 1) (Fin 1) ℂ) S 0 2 note4W {0} 0) = 2 / 3 := by
    rw [note4_lmmse_zero]
    simp [mse_def, interferenceNoisePower_def, hmg, note4W,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_sq_eq,
      Matrix.toEuclideanLin, dotProduct]
    norm_num
  have htan : scaTangent 0 rc = 2 / 3 := by
    simp only [rc, scaTangent_def, scaSlope_def, scaIntercept_def, neg_zero, Real.rpow_zero,
      mul_one, zero_mul, add_zero]
    field_simp; ring
  refine ⟨H, S, fun _ _ _ ↦ 0, note4Dual, note4W, rc, fun _ _ ↦ rc, fun _ _ _ ↦ rc,
    rfl, hp, ?_, ?_⟩
  · refine
      { primalFeasible := ⟨by linarith, fun _ _ ↦ by simp, ?_⟩
        lam_nonneg := fun k hk T hT i ↦ by
          dsimp only [note4Dual]; split_ifs <;> positivity
        zeta_nonneg := fun k hk ↦ by
          rw [Finset.mem_singleton] at hk; subst hk; simp [note4Dual]
        v_nonneg := fun k hk T hT i ↦ by
          dsimp only [note4Dual]; split_ifs <;> positivity
        mu_nonneg := by dsimp [note4Dual]; positivity
        stat_rc := by simp [S, note4Dual]
        stat_r := fun k hk i ↦ by
          rw [Finset.mem_singleton] at hk; subst hk; simp [hdg0, note4Dual]
        stat_t := fun k hk T hT i ↦ by
          rw [Finset.mem_singleton] at hk; subst hk
          rw [hdg0, Finset.mem_singleton] at hT; subst hT
          simp [note4Dual, scaSlope_def, hlog_ne]
        stat_w := ?_
        comp_power := by simp [hp]
        comp_zeta := fun _ _ ↦ by simp
        comp_v := fun _ _ _ _ _ ↦ by simp
        comp_lam := ?_ }
    · intro k hk T hT i
      rw [Finset.mem_singleton] at hk; subst hk
      rw [hdg0, Finset.mem_singleton] at hT; subst hT
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨le_rfl, by dsimp only [H]; rw [hmse, htan]⟩
    · intro T hT i
      rw [hmg, Finset.mem_singleton] at hT; subst hT
      obtain rfl : i = 0 := Subsingleton.elim i 0
      ext r; fin_cases r
      dsimp only [H]
      simp [kktPrecoderMatrix_def, kktPrecoderVector_def, S, hdg0, note4_lmmse_zero,
        note4Dual, note4W, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct]
      ring
    · intro k hk T hT i
      rw [Finset.mem_singleton] at hk; subst hk
      rw [hdg0, Finset.mem_singleton] at hT; subst hT
      obtain rfl : i = 0 := Subsingleton.elim i 0
      dsimp only [H]; rw [hmse, htan]; ring
  · dsimp only [H]
    simp only [S, Finset.sum_singleton, hdg0, Finset.univ_unique, Fin.default_eq_zero,
      note4_lmmse_zero, note4Dual, EuclideanSpace.norm_sq_eq,
      Matrix.cons_val_zero]
    norm_num [div_eq_mul_inv]

/-- Note 5 (`Multi-Group_Multicast_Communication_in_Coded_caching.tex`, line 86, Eq. `(18)`;
see `README.md`, `## Formalization Notes`): for multi-stream transmission `q ≥ 2`, the subgradient
`∂ℒ / ∂v_{k,\mathcal{T}}^i` equals `r_k^i + log_2(ε_{k,\mathcal{T}}^i)` rather than
`r_c + log_2(ε_{k,\mathcal{T}}^i)`. -/
theorem subgradient_rate_counterexample :
    let r_k : Fin 2 → ℝ := ![1, 1]
    let r_c : ℝ := 2
    let eps : ℝ := 1 / 2
    subgradientV (r_k 0) eps = 0 ∧ r_c + Real.logb 2 eps ≠ 0 := by
  dsimp only
  have hlogb : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
    have hhalf : ((1 : ℝ) / 2) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    rw [hhalf, Real.logb_rpow (by norm_num) (by norm_num)]
  rw [subgradientV_def]
  simp only [Matrix.cons_val_zero, hlogb]
  constructor <;> norm_num

end Papers.arxiv_2312_02839
