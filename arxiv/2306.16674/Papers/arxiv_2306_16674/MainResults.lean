module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Yeh, Jing Yu, Yuanyuan Shi,
   Adam Wierman, "Online learning for robust voltage control under uncertain grid topology",
   arXiv:2306.16674 (v4), https://arxiv.org/abs/2306.16674, DOI:
   https://doi.org/10.1109/TSG.2024.3383804. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2306_16674.Framework
public import Papers.arxiv_2306_16674.Oracle

/-!
# Online Robust Voltage Control: Algorithm 1 and Main Finite-Mistake Guarantees

Formalizes Algorithm 1 and Theorem 1
(`\label{thm:main}`, both finite-horizon and infinite-horizon, for unknown and known noise
variability $\eta^\star$), the nested convex body chasing competitive ratios from Sections III.C
and V.A, and a non-degenerate 2-branch-bus radial feeder intended-domain witness for Christopher
Yeh, Jing Yu, Yuanyuan Shi, and Adam Wierman, *Online learning for robust voltage control under
uncertain grid topology* (`arXiv:2306.16674v4`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_16674.voltageMistakeIndicator`,
  `Papers.arxiv_2306_16674.voltageMistakeCount`,
  `Papers.arxiv_2306_16674.postControlMistakeCount`,
  `Papers.arxiv_2306_16674.voltageMistakeCount_le_postControlMistakeCount_add_one`,
  `Papers.arxiv_2306_16674.sum_range_voltageMistakeIndicator_eq_voltageMistakeCount`,
  `Papers.arxiv_2306_16674.sum_range_postControl_indicator_eq_postControlMistakeCount`.
- `Papers.arxiv_2306_16674.IsRobustOnlineVoltageRun`,
  `Papers.arxiv_2306_16674.thm_main_post_control`,
  `Papers.arxiv_2306_16674.thm_main_fin`,
  `Papers.arxiv_2306_16674.thm_main`,
  `Papers.arxiv_2306_16674.thm_main_of_qc_zero`.
- `Papers.arxiv_2306_16674.IsRobustOnlineVoltageRunKnownEta`,
  `Papers.arxiv_2306_16674.thm_main_known_eta_post_control`,
  `Papers.arxiv_2306_16674.thm_main_known_eta_fin`,
  `Papers.arxiv_2306_16674.thm_main_known_eta`,
  `Papers.arxiv_2306_16674.thm_main_known_eta_of_qc_zero`.
- `Papers.arxiv_2306_16674.greedyProjCompetitiveRatio`,
  `Papers.arxiv_2306_16674.steinerCompetitiveRatio`,
  `Papers.arxiv_2306_16674.twoBusParent`,
  `Papers.arxiv_2306_16674.twoBusParent_acc`,
  `Papers.arxiv_2306_16674.twoBusXstar`,
  `Papers.arxiv_2306_16674.twoBusVpar`,
  `Papers.arxiv_2306_16674.twoBusIntendedDomainWitness`.

## Source correspondence

- Algorithm 1 (`03_main_results_unknowneta.tex`:106--171): `IsRobustOnlineVoltageRun`,
  `IsRobustOnlineVoltageRunKnownEta`.
- Theorem 1 (`03_main_results_unknowneta.tex`:177--182):
  `thm_main_post_control`, `thm_main_fin`, `thm_main`, `thm_main_of_qc_zero`,
  `thm_main_known_eta_post_control`, `thm_main_known_eta_fin`, `thm_main_known_eta`,
  `thm_main_known_eta_of_qc_zero`.
- Greedy projection and Steiner point competitive ratios (`03_main_results_unknowneta.tex`:188,
  `05_experiments.tex`:55--61): `greedyProjCompetitiveRatio`,
  `steinerCompetitiveRatio`.

## Formalization notes

See `Papers/arxiv_2306_16674/README.md` (`## Formalization Notes`) for the $t = 0$ initialization
condition in the consistent set `consistentSetInit` when $q^c(0) \ne 0$; `thm_main_of_qc_zero`
and `thm_main_known_eta_of_qc_zero` specialize to the literal consistent set when $q^c(0) = 0$.
-/

public section

namespace Papers.arxiv_2306_16674

open Matrix BigOperators Optimization

/-! ### 1. Mistake Indicators and Voltage Violation Counts -/

section MistakeCounts

variable {n : ℕ}

/-- Real-valued indicator $\mathbb{I}[v(t) \notin [\underline{v}, \overline{v}]]$ taking value `0`
inside the safe voltage band and `1` outside. -/
noncomputable def voltageMistakeIndicator (vMin vMax : Fin n → ℝ) (vt : Fin n → ℝ) : ℝ :=
  @ite _ (vt ∈ Set.Icc vMin vMax) (Classical.propDecidable _) 0 1

theorem voltageMistakeIndicator_def (vMin vMax : Fin n → ℝ) (vt : Fin n → ℝ) :
    voltageMistakeIndicator vMin vMax vt =
      @ite _ (vt ∈ Set.Icc vMin vMax) (Classical.propDecidable _) 0 1 := by rfl

theorem voltageMistakeIndicator_nonneg (vMin vMax : Fin n → ℝ) (vt : Fin n → ℝ) :
    0 ≤ voltageMistakeIndicator vMin vMax vt := by
  rw [voltageMistakeIndicator_def]
  split_ifs <;> norm_num

theorem voltageMistakeIndicator_le_one (vMin vMax : Fin n → ℝ) (vt : Fin n → ℝ) :
    voltageMistakeIndicator vMin vMax vt ≤ 1 := by
  rw [voltageMistakeIndicator_def]
  split_ifs <;> norm_num

theorem voltageMistakeIndicator_eq_zero_of_mem {vMin vMax vt : Fin n → ℝ}
    (h : vt ∈ Set.Icc vMin vMax) : voltageMistakeIndicator vMin vMax vt = 0 := by
  rw [voltageMistakeIndicator_def]
  split_ifs
  rfl

theorem voltageMistakeIndicator_eq_one_of_not_mem {vMin vMax vt : Fin n → ℝ}
    (h : vt ∉ Set.Icc vMin vMax) : voltageMistakeIndicator vMin vMax vt = 1 := by
  rw [voltageMistakeIndicator_def]
  split_ifs
  rfl

/-- Number of voltage limit violations at steps $0, 1, \dots, T$. -/
noncomputable def voltageMistakeCount (vMin vMax : Fin n → ℝ) (v : ℕ → Fin n → ℝ) (T : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun t ↦ v t ∉ Set.Icc vMin vMax) (fun _ ↦ Classical.propDecidable _)
    (Finset.range (T + 1))).card

theorem voltageMistakeCount_def (vMin vMax : Fin n → ℝ) (v : ℕ → Fin n → ℝ) (T : ℕ) :
    voltageMistakeCount vMin vMax v T =
      (@Finset.filter ℕ (fun t ↦ v t ∉ Set.Icc vMin vMax) (fun _ ↦ Classical.propDecidable _)
        (Finset.range (T + 1))).card := by rfl

/-- Number of post-control voltage limit violations at steps $1, 2, \dots, T$ (indexed by
$t \in \{0, \dots, T - 1\}$ via $v(t + 1)$). -/
noncomputable def postControlMistakeCount (vMin vMax : Fin n → ℝ) (v : ℕ → Fin n → ℝ)
    (T : ℕ) : ℕ :=
  (@Finset.filter ℕ (fun t ↦ v (t + 1) ∉ Set.Icc vMin vMax) (fun _ ↦ Classical.propDecidable _)
    (Finset.range T)).card

theorem postControlMistakeCount_def (vMin vMax : Fin n → ℝ) (v : ℕ → Fin n → ℝ) (T : ℕ) :
    postControlMistakeCount vMin vMax v T =
      (@Finset.filter ℕ (fun t ↦ v (t + 1) ∉ Set.Icc vMin vMax)
        (fun _ ↦ Classical.propDecidable _) (Finset.range T)).card := by rfl

/-- The sum of voltage mistake indicators over $t \in \{0, \dots, T\}$ equals the integer
`voltageMistakeCount`. -/
theorem sum_range_voltageMistakeIndicator_eq_voltageMistakeCount (vMin vMax : Fin n → ℝ)
    (v : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range (T + 1), voltageMistakeIndicator vMin vMax (v t) =
      (voltageMistakeCount vMin vMax v T : ℝ) := by
  classical
  rw [voltageMistakeCount_def]
  have hfilter :
      (@Finset.filter ℕ (fun t ↦ v t ∉ Set.Icc vMin vMax) (fun _ ↦ Classical.propDecidable _)
        (Finset.range (T + 1))) =
      (Finset.range (T + 1)).filter (fun t ↦ v t ∉ Set.Icc vMin vMax) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : v t ∈ Set.Icc vMin vMax
  · simp [voltageMistakeIndicator_eq_zero_of_mem h, h]
  · simp [voltageMistakeIndicator_eq_one_of_not_mem h, h]

/-- The sum of post-control voltage mistake indicators over $t \in \{0, \dots, T - 1\}$ equals
`postControlMistakeCount`. -/
theorem sum_range_postControl_indicator_eq_postControlMistakeCount (vMin vMax : Fin n → ℝ)
    (v : ℕ → Fin n → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, voltageMistakeIndicator vMin vMax (v (t + 1)) =
      (postControlMistakeCount vMin vMax v T : ℝ) := by
  classical
  rw [postControlMistakeCount_def]
  have hfilter :
      (@Finset.filter ℕ (fun t ↦ v (t + 1) ∉ Set.Icc vMin vMax)
        (fun _ ↦ Classical.propDecidable _) (Finset.range T)) =
      (Finset.range T).filter (fun t ↦ v (t + 1) ∉ Set.Icc vMin vMax) :=
    Finset.filter_congr_decidable _ _ _
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h : v (t + 1) ∈ Set.Icc vMin vMax
  · simp [voltageMistakeIndicator_eq_zero_of_mem h, h]
  · simp [voltageMistakeIndicator_eq_one_of_not_mem h, h]

/-- Total voltage violations over $0, \dots, T$ exceed post-control violations over $1, \dots, T$
by at most $1$ (the uncontrolled initial voltage $v(0)$). -/
theorem voltageMistakeCount_le_postControlMistakeCount_add_one (vMin vMax : Fin n → ℝ)
    (v : ℕ → Fin n → ℝ) (T : ℕ) :
    voltageMistakeCount vMin vMax v T ≤ postControlMistakeCount vMin vMax v T + 1 := by
  have hreal : (voltageMistakeCount vMin vMax v T : ℝ) ≤
      (postControlMistakeCount vMin vMax v T : ℝ) + 1 := by
    rw [← sum_range_voltageMistakeIndicator_eq_voltageMistakeCount,
      ← sum_range_postControl_indicator_eq_postControlMistakeCount, Finset.sum_range_succ']
    linarith [voltageMistakeIndicator_le_one vMin vMax (v 0)]
  exact_mod_cast hreal

private theorem voltage_eq_mulVec_add_vpar {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ}
    (hv0 : v 0 = Xstar *ᵥ qc 0 + vpar 0)
    (hv_step : ∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t))
    (hqc_step : ∀ t : ℕ, qc (t + 1) = qc t + u t) :
    ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t := by
  intro t
  induction t with
  | zero => exact hv0
  | succ k ih =>
    rw [hv_step k, ih, hqc_step k, mulVec_add]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

private theorem infinite_mistake_bounds_of_fin_bound {vMin vMax : Fin n → ℝ}
    {v : ℕ → Fin n → ℝ} {B : ℝ} (hB0 : 0 ≤ B)
    (hfin : ∀ T : ℕ, (voltageMistakeCount vMin vMax v T : ℝ) ≤ B) :
    Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) ∧
      (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤ B ∧
      {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite ∧
      ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤ B := by
  classical
  have hsum_le : ∀ T : ℕ, ∑ t ∈ Finset.range T, voltageMistakeIndicator vMin vMax (v t) ≤ B := by
    intro T
    cases T with
    | zero => simpa using hB0
    | succ m =>
      rw [sum_range_voltageMistakeIndicator_eq_voltageMistakeCount]
      exact hfin m
  have hsumm : Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) :=
    summable_of_sum_range_le (fun t ↦ voltageMistakeIndicator_nonneg vMin vMax (v t)) hsum_le
  have htsum : (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤ B :=
    Real.tsum_le_of_sum_range_le (fun t ↦ voltageMistakeIndicator_nonneg vMin vMax (v t)) hsum_le
  have hcard_le : ∀ S : Finset ℕ, (S : Set ℕ) ⊆ {t : ℕ | v t ∉ Set.Icc vMin vMax} →
      (S.card : ℝ) ≤ B := by
    intro S hS
    let T := S.sup id
    have hsub : S ⊆ (Finset.range (T + 1)).filter (fun t ↦ v t ∉ Set.Icc vMin vMax) := by
      intro t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hS ht⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
    have hcount : ((Finset.range (T + 1)).filter (fun t ↦ v t ∉ Set.Icc vMin vMax)).card =
        voltageMistakeCount vMin vMax v T := by
      rw [voltageMistakeCount_def]
      congr 1
      ext x
      simp
    have hle_nat : S.card ≤ voltageMistakeCount vMin vMax v T := by
      rw [← hcount]
      exact Finset.card_le_card hsub
    exact le_trans (Nat.cast_le.mpr hle_nat) (hfin T)
  have hset_fin : {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.floor B + 1)
    have hle : (S.card : ℝ) ≤ B := hcard_le S hSsub
    rw [hScard, Nat.cast_add, Nat.cast_one] at hle
    linarith [Nat.lt_floor_add_one B]
  have hncard : ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤ B := by
    rw [Set.ncard_eq_toFinset_card _ hset_fin]
    exact hcard_le hset_fin.toFinset fun t ht ↦ hset_fin.mem_toFinset.mp ht
  exact ⟨hsumm, htsum, hset_fin, hncard⟩

end MistakeCounts

/-! ### 2. Algorithm 1 Closed-Loop Execution and Theorem 1 (Unknown $\eta^\star$) -/

section UnknownEtaMain

variable {n : ℕ}

/-- Infinite-horizon closed-loop execution of Algorithm 1 (unknown $\eta^\star$), coupling a
$\gamma$-competitive nested convex body chasing algorithm on the repaired consistent parameter sets
$P_t^{\mathrm{init}}$ in $\mathbb{R}^{1 + n(n+1)/2}$ with the predictive robust voltage control
oracle. -/
def IsRobustOnlineVoltageRun (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηmax δ ε γ : ℝ) (hδ : 0 < δ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ηhat ξ : ℕ → ℝ) : Prop :=
  qc 0 ∈ Set.Icc qMin qMax ∧
  v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
  (∀ t : ℕ, ((Xhat t : Matrix (Fin n) (Fin n) ℝ), ηhat t) ∈
    consistentSetInit 𝒳 𝒱par ηmax t v u qc) ∧
  IsGammaCompetitiveInfDist
    (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax))
    (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax t v u qc))
    (fun t ↦ paramToEuclidean n δ hδ (Xhat t, ηhat t)) γ ∧
  (∀ t : ℕ, IsSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
    (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ (u t) (ξ t)) ∧
  (∀ t : ℕ,
    (∃ u₀ : Fin n → ℝ, IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ u₀) →
    IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ (u t)) ∧
  (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
  (∀ t : ℕ, qc (t + 1) = qc t + u t)

theorem isRobustOnlineVoltageRun_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηmax δ ε γ : ℝ) (hδ : 0 < δ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ηhat ξ : ℕ → ℝ) :
    IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ v u qc
        Xhat ηhat ξ =
      (qc 0 ∈ Set.Icc qMin qMax ∧
       v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
       (∀ t : ℕ, ((Xhat t : Matrix (Fin n) (Fin n) ℝ), ηhat t) ∈
         consistentSetInit 𝒳 𝒱par ηmax t v u qc) ∧
       IsGammaCompetitiveInfDist
         (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax))
         (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax t v u qc))
         (fun t ↦ paramToEuclidean n δ hδ (Xhat t, ηhat t)) γ ∧
       (∀ t : ℕ, IsSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
         (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t)
         (robustnessMargin δ ε qMin qMax) δ (u t) (ξ t)) ∧
       (∀ t : ℕ,
         (∃ u₀ : Fin n → ℝ, IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
           (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ u₀) →
         IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
           (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ (u t)) ∧
       (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
       (∀ t : ℕ, qc (t + 1) = qc t + u t)) := by rfl

@[simp]
theorem isRobustOnlineVoltageRun_iff (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηmax δ ε γ : ℝ) (hδ : 0 < δ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ηhat ξ : ℕ → ℝ) :
    IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ v u qc
        Xhat ηhat ξ ↔
      qc 0 ∈ Set.Icc qMin qMax ∧
      v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
      (∀ t : ℕ, ((Xhat t : Matrix (Fin n) (Fin n) ℝ), ηhat t) ∈
        consistentSetInit 𝒳 𝒱par ηmax t v u qc) ∧
      IsGammaCompetitiveInfDist
        (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax))
        (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax t v u qc))
        (fun t ↦ paramToEuclidean n δ hδ (Xhat t, ηhat t)) γ ∧
      (∀ t : ℕ, IsSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t)
        (robustnessMargin δ ε qMin qMax) δ (u t) (ξ t)) ∧
      (∀ t : ℕ,
        (∃ u₀ : Fin n → ℝ, IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
          (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ u₀) →
        IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
          (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ (u t)) ∧
      (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
      (∀ t : ℕ, qc (t + 1) = qc t + u t) := Iff.rfl

/-- Finite-horizon post-control mistake bound for Algorithm 1 (unknown $\eta^\star$): the number of
post-control voltage violations over $t = 1, \dots, T$ is at most
$(\gamma / \rho) \, \mathrm{diam}_{\triangle,\delta}(\mathcal{X} \times [0, \bar\eta])$. -/
theorem thm_main_post_control {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax δ ε γ : ℝ} {hδ : 0 < δ}
    {Xhat : ℕ → SymmMatrix n} {ηhat ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ
      v u qc Xhat ηhat ξ)
    (T : ℕ) :
    (postControlMistakeCount vMin vMax v T : ℝ) ≤
      (γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) := by
  obtain ⟨hqc0, hv0, hcons, hcomp, hslack, hfeas_sel, hv_step, hqc_step⟩ :=
    (isRobustOnlineVoltageRun_iff ..).mp hrun
  obtain ⟨h𝒳_comp, _, _, hXstar_mem⟩ := (isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp hAs2
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hv_all : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t :=
    voltage_eq_mulVec_add_vpar hv0 hv_step hqc_step
  have hqc_all : ∀ t : ℕ, qc t ∈ Set.Icc qMin qMax := by
    intro t
    induction t with
    | zero => exact hqc0
    | succ k _ =>
      rw [hqc_step k]
      exact ((isSlackOracleFeasible_iff ..).mp (hslack k)).2.1
  have hPInf_ne :
      (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax t v u qc)).Nonempty := by
    refine ⟨paramToEuclidean n δ hδ (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem), ηstar),
      Set.mem_iInter.mpr fun t ↦ ?_⟩
    rw [paramSetToEuclid_def]
    refine ⟨(mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem), ηstar), ?_, rfl⟩
    change ((mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem) : Matrix (Fin n) (Fin n) ℝ),
      ηstar) ∈ consistentSetInit 𝒳 𝒱par ηmax t v u qc
    rw [coe_mkSymmMatrix]
    exact trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv_all hqc_step t
  have hPInf_sub :
      (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSetInit 𝒳 𝒱par ηmax t v u qc)) ⊆
        paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
    Set.Subset.trans (Set.iInter_subset _ 0)
      (paramSetToEuclid_consistentSetInit_subset_initial hδ 𝒳 𝒱par ηmax 0 v u qc)
  have hK_comp : IsCompact (𝒳 ×ˢ Set.Icc 0 ηmax) := h𝒳_comp.prod isCompact_Icc
  have hK_bdd : Bornology.IsBounded (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax)) :=
    (isCompact_paramSetToEuclid hδ hK_comp).isBounded
  have hcomp_diam := isGammaCompetitive_of_infDist hγ hPInf_ne hPInf_sub hK_bdd hcomp
  have hdiam_eq :
      Metric.diam (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax)) =
        triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
    metric_diam_paramSetToEuclid hδ (fun p hp ↦ isSymm_of_mem_modelSet hAs2 hp.1) hK_comp
  have hncbc :
      ∑ t ∈ Finset.range T,
        ‖paramToEuclidean n δ hδ (Xhat (t + 1), ηhat (t + 1)) -
          paramToEuclidean n δ hδ (Xhat t, ηhat t)‖ ≤
        γ * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) := by
    have hT := (isGammaCompetitiveOn_iff ..).mp ((isGammaCompetitive_iff ..).mp hcomp_diam T)
    rw [hdiam_eq] at hT
    simpa only [dist_eq_norm] using hT
  have hmove :
      ∑ t ∈ Finset.range T,
        triDeltaNorm δ ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) (ηhat (t + 1) - ηhat t) ≤
        γ * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
    lemma_ncbc_competitive hδ T (fun t ↦ (Xhat t, ηhat t)) hncbc
  let ρ := robustnessMargin δ ε qMin qMax
  have hρ_pos : 0 < ρ := robustnessMargin_pos hδ hε qMin qMax
  have hstep_bound : ∀ t : ℕ,
      ρ * voltageMistakeIndicator vMin vMax (v (t + 1)) ≤
        triDeltaNorm δ ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) (ηhat (t + 1) - ηhat t) := by
    intro t
    by_cases hv_mem : v (t + 1) ∈ Set.Icc vMin vMax
    · rw [voltageMistakeIndicator_eq_zero_of_mem hv_mem, mul_zero]
      exact triDeltaNorm_nonneg δ _ _
    · rw [voltageMistakeIndicator_eq_one_of_not_mem hv_mem, mul_one]
      have hfeas_exists :=
        thm_oracle_feasible_of_mem_consistentSetInit hAs3 (hcons t) (hqc_all t) hδ
      have hu_feas := hfeas_sel t hfeas_exists
      obtain ⟨hXt_mem, _, _, _, _⟩ := mem_consistentSetInit.mp (hcons t)
      obtain ⟨hXsucc_mem, hηsucc0, hηsucc1, _, hsucc_step⟩ :=
        mem_consistentSetInit.mp (hcons (t + 1))
      have hw : ‖v (t + 1) - v t - (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t‖ ≤
          ηhat (t + 1) := (hsucc_step t (Nat.lt_succ_self t)).1
      by_contra hlt
      have hle : triDeltaNorm δ ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) (ηhat (t + 1) - ηhat t) ≤ ρ :=
        le_of_lt (lt_of_not_ge hlt)
      have hsafe := thm_oracle_robust hAs2 hXt_mem hXsucc_mem ⟨hηsucc0, hηsucc1⟩
        (le_of_lt hρ_pos) hδ hu_feas hle hw
      have hveq :
          v t + (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t +
            (v (t + 1) - v t - (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t) = v (t + 1) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hveq] at hsafe
      exact hv_mem hsafe
  have hsum_step :
      ρ * (postControlMistakeCount vMin vMax v T : ℝ) ≤
        γ * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) := by
    rw [← sum_range_postControl_indicator_eq_postControlMistakeCount, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun t _ ↦ hstep_bound t) hmove
  have hdiv :
      (postControlMistakeCount vMin vMax v T : ℝ) ≤
        (γ * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax)) / ρ :=
    (le_div_iff₀' hρ_pos).mpr hsum_step
  simpa only [div_mul_eq_mul_div] using hdiv

/-- Finite-horizon version of **Theorem 1** (unknown $\eta^\star$): total voltage violations over
$t = 0, \dots, T$ are bounded by
$(2\gamma / \rho) \, \mathrm{diam}_{\triangle,\delta}(\mathcal{X} \times [0, \bar\eta]) + 1$. -/
theorem thm_main_fin {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax δ ε γ : ℝ} {hδ : 0 < δ}
    {Xhat : ℕ → SymmMatrix n} {ηhat ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ
      v u qc Xhat ηhat ξ)
    (T : ℕ) :
    (voltageMistakeCount vMin vMax v T : ℝ) ≤
      (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 := by
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hρ_pos : 0 < robustnessMargin δ ε qMin qMax := robustnessMargin_pos hδ hε qMin qMax
  have hpost := thm_main_post_control hAs1 hAs2 hAs3 hγ hrun T
  have hcnt : (voltageMistakeCount vMin vMax v T : ℝ) ≤
      (postControlMistakeCount vMin vMax v T : ℝ) + 1 := by
    exact_mod_cast voltageMistakeCount_le_postControlMistakeCount_add_one vMin vMax v T
  have hnonneg :
      0 ≤ (γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
    mul_nonneg (div_nonneg hγ (le_of_lt hρ_pos)) (triDeltaDiam_nonneg δ _)
  have htwo :
      (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) =
        2 * ((γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax)) := by
    ring
  linarith

/-- **Theorem 1** (infinite horizon, unknown $\eta^\star$): Under Assumptions 1--3, Algorithm 1
incurs only finitely many voltage limit violations over $t \in \mathbb{N}$, with total violation
count (both as an infinite sum of indicators and as the set cardinality `Set.ncard`) at most
$(2\gamma / \rho) \, \mathrm{diam}_{\triangle,\delta}(\mathcal{X} \times [0, \bar\eta]) + 1$. -/
theorem thm_main {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax δ ε γ : ℝ} {hδ : 0 < δ}
    {Xhat : ℕ → SymmMatrix n} {ηhat ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ
      v u qc Xhat ηhat ξ) :
    Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) ∧
      (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤
        (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 ∧
      {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite ∧
      ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤
        (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 := by
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hρ_pos : 0 < robustnessMargin δ ε qMin qMax := robustnessMargin_pos hδ hε qMin qMax
  have hB0 : 0 ≤
      (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 := by
    have hmul : 0 ≤ (2 * γ / robustnessMargin δ ε qMin qMax) *
        triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hρ_pos)) (triDeltaDiam_nonneg δ _)
    linarith
  exact infinite_mistake_bounds_of_fin_bound hB0 (thm_main_fin hAs1 hAs2 hAs3 hγ hrun)

/-- Specialization of **Theorem 1** (unknown $\eta^\star$) to the literal consistent set
`consistentSet` when $q^c(0) = 0$. -/
theorem thm_main_of_qc_zero {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)} {𝒱par : Set (Fin n → ℝ)}
    {Xstar : Matrix (Fin n) (Fin n) ℝ} {vpar v u qc : ℕ → Fin n → ℝ}
    {qMin qMax vMin vMax : Fin n → ℝ} {ηstar ηmax δ ε γ : ℝ} (hδ : 0 < δ)
    {Xhat : ℕ → SymmMatrix n} {ηhat ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hγ : 0 ≤ γ)
    (hqc0 : qc 0 = 0)
    (hqc0_mem : qc 0 ∈ Set.Icc qMin qMax)
    (hv0 : v 0 = Xstar *ᵥ qc 0 + vpar 0)
    (hcons : ∀ t : ℕ, ((Xhat t : Matrix (Fin n) (Fin n) ℝ), ηhat t) ∈
      consistentSet 𝒳 𝒱par ηmax t v u qc)
    (hcomp : IsGammaCompetitiveInfDist
      (paramSetToEuclid n δ hδ (𝒳 ×ˢ Set.Icc 0 ηmax))
      (⋂ t : ℕ, paramSetToEuclid n δ hδ (consistentSet 𝒳 𝒱par ηmax t v u qc))
      (fun t ↦ paramToEuclidean n δ hδ (Xhat t, ηhat t)) γ)
    (hslack : ∀ t : ℕ, IsSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t)
      (robustnessMargin δ ε qMin qMax) δ (u t) (ξ t))
    (hfeas_sel : ∀ t : ℕ,
      (∃ u₀ : Fin n → ℝ, IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ u₀) →
      IsOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) (ηhat t) (robustnessMargin δ ε qMin qMax) δ (u t))
    (hv_step : ∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t))
    (hqc_step : ∀ t : ℕ, qc (t + 1) = qc t + u t) :
    Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) ∧
      (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤
        (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 ∧
      {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite ∧
      ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤
        (2 * γ / robustnessMargin δ ε qMin qMax) * triDeltaDiam δ (𝒳 ×ˢ Set.Icc 0 ηmax) + 1 := by
  obtain ⟨_, _, hvpar_mem, _, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hv0_mem : v 0 ∈ 𝒱par := by
    rw [hv0, hqc0, mulVec_zero, zero_add]
    exact hvpar_mem 0
  have heq : ∀ t : ℕ,
      consistentSetInit 𝒳 𝒱par ηmax t v u qc = consistentSet 𝒳 𝒱par ηmax t v u qc :=
    fun t ↦ consistentSetInit_eq_consistentSet_of_qc_zero hqc0 hv0_mem
  have hrun : IsRobustOnlineVoltageRun 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηmax δ ε γ hδ
      v u qc Xhat ηhat ξ := by
    refine ⟨hqc0_mem, hv0, fun t ↦ ?_, ?_, hslack, hfeas_sel, hv_step, hqc_step⟩
    · rw [heq t]; exact hcons t
    · simpa only [heq] using hcomp
  exact thm_main hAs1 hAs2 hAs3 hγ hrun

end UnknownEtaMain

/-! ### 3. Algorithm 1 Closed-Loop Execution and Theorem 1 (Known $\eta^\star$) -/

section KnownEtaMain

variable {n : ℕ}

/-- Infinite-horizon closed-loop execution of Algorithm 1 when the noise bound $\eta^\star$ is
known, chasing the consistent symmetric matrix sets `consistentSetKnownEtaInit` in
$\mathbb{R}^{n(n+1)/2}$ with the known-$\eta^\star$ predictive robust control oracle. -/
def IsRobustOnlineVoltageRunKnownEta (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)) (𝒱par : Set (Fin n → ℝ))
    (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηstar ηmax ε γ : ℝ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ξ : ℕ → ℝ) : Prop :=
  qc 0 ∈ Set.Icc qMin qMax ∧
  v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
  (∀ t : ℕ, (Xhat t : Matrix (Fin n) (Fin n) ℝ) ∈
    consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc) ∧
  IsGammaCompetitiveInfDist
    (symmSetToEuclid n 𝒳)
    (⋂ t : ℕ, symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc))
    (fun t ↦ symmToEuclidean n (Xhat t)) γ ∧
  (∀ t : ℕ, IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
    (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) (u t) (ξ t)) ∧
  (∀ t : ℕ,
    (∃ u₀ : Fin n → ℝ, IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) u₀) →
    IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) (u t)) ∧
  (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
  (∀ t : ℕ, qc (t + 1) = qc t + u t)

theorem isRobustOnlineVoltageRunKnownEta_def (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηstar ηmax ε γ : ℝ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ξ : ℕ → ℝ) :
    IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
        v u qc Xhat ξ =
      (qc 0 ∈ Set.Icc qMin qMax ∧
       v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
       (∀ t : ℕ, (Xhat t : Matrix (Fin n) (Fin n) ℝ) ∈
         consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc) ∧
       IsGammaCompetitiveInfDist
         (symmSetToEuclid n 𝒳)
         (⋂ t : ℕ, symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc))
         (fun t ↦ symmToEuclidean n (Xhat t)) γ ∧
       (∀ t : ℕ, IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
         (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar
         (robustnessMarginKnown ε qMin qMax) (u t) (ξ t)) ∧
       (∀ t : ℕ,
         (∃ u₀ : Fin n → ℝ, IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
           (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) u₀) →
         IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
           (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) (u t)) ∧
       (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
       (∀ t : ℕ, qc (t + 1) = qc t + u t)) := by rfl

@[simp]
theorem isRobustOnlineVoltageRunKnownEta_iff (𝒳 : Set (Matrix (Fin n) (Fin n) ℝ))
    (𝒱par : Set (Fin n → ℝ)) (Xstar : Matrix (Fin n) (Fin n) ℝ) (vpar : ℕ → Fin n → ℝ)
    (qMin qMax vMin vMax : Fin n → ℝ) (ηstar ηmax ε γ : ℝ)
    (v u qc : ℕ → Fin n → ℝ) (Xhat : ℕ → SymmMatrix n) (ξ : ℕ → ℝ) :
    IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
        v u qc Xhat ξ ↔
      qc 0 ∈ Set.Icc qMin qMax ∧
      v 0 = Xstar *ᵥ qc 0 + vpar 0 ∧
      (∀ t : ℕ, (Xhat t : Matrix (Fin n) (Fin n) ℝ) ∈
        consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc) ∧
      IsGammaCompetitiveInfDist
        (symmSetToEuclid n 𝒳)
        (⋂ t : ℕ, symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc))
        (fun t ↦ symmToEuclidean n (Xhat t)) γ ∧
      (∀ t : ℕ, IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar
        (robustnessMarginKnown ε qMin qMax) (u t) (ξ t)) ∧
      (∀ t : ℕ,
        (∃ u₀ : Fin n → ℝ, IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
          (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) u₀) →
        IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
          (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) (u t)) ∧
      (∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t)) ∧
      (∀ t : ℕ, qc (t + 1) = qc t + u t) := Iff.rfl

/-- Finite-horizon post-control mistake bound for Algorithm 1 with known $\eta^\star$: the number
of post-control voltage violations over $t = 1, \dots, T$ is at most
$(\gamma / \rho_{\mathrm{known}}) \, \mathrm{diam}_\triangle(\mathcal{X})$. -/
theorem thm_main_known_eta_post_control {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε γ : ℝ} {Xhat : ℕ → SymmMatrix n} {ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hqRange : 0 < l2Norm (qMax - qMin))
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
      v u qc Xhat ξ)
    (T : ℕ) :
    (postControlMistakeCount vMin vMax v T : ℝ) ≤
      (γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 := by
  obtain ⟨hqc0, hv0, hcons, hcomp, hslack, hfeas_sel, hv_step, hqc_step⟩ :=
    (isRobustOnlineVoltageRunKnownEta_iff ..).mp hrun
  obtain ⟨h𝒳_comp, _, _, hXstar_mem⟩ := (isCompactConvexPsdModelSet_iff 𝒳 Xstar).mp hAs2
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hv_all : ∀ t : ℕ, v t = Xstar *ᵥ qc t + vpar t :=
    voltage_eq_mulVec_add_vpar hv0 hv_step hqc_step
  have hqc_all : ∀ t : ℕ, qc t ∈ Set.Icc qMin qMax := by
    intro t
    induction t with
    | zero => exact hqc0
    | succ k _ =>
      rw [hqc_step k]
      exact ((isKnownEtaSlackOracleFeasible_iff ..).mp (hslack k)).2.1
  have hPInf_ne :
      (⋂ t : ℕ, symmSetToEuclid n
        (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc)).Nonempty := by
    refine ⟨symmToEuclidean n (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem)),
      Set.mem_iInter.mpr fun t ↦ ?_⟩
    rw [symmSetToEuclid_def]
    refine ⟨mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem), ?_, rfl⟩
    change (mkSymmMatrix (isSymm_of_mem_modelSet hAs2 hXstar_mem) : Matrix (Fin n) (Fin n) ℝ) ∈
      consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc
    rw [coe_mkSymmMatrix, consistentSetKnownEtaInit_def]
    exact trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv_all hqc_step t
  have hPInf_sub :
      (⋂ t : ℕ, symmSetToEuclid n (consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc)) ⊆
        symmSetToEuclid n 𝒳 :=
    Set.Subset.trans (Set.iInter_subset _ 0)
      (symmSetToEuclid_consistentSetKnownEtaInit_subset_initial 𝒳 𝒱par ηstar ηmax 0 v u qc)
  have hK_bdd : Bornology.IsBounded (symmSetToEuclid n 𝒳) :=
    (isCompact_symmSetToEuclid h𝒳_comp).isBounded
  have hcomp_diam := isGammaCompetitive_of_infDist hγ hPInf_ne hPInf_sub hK_bdd hcomp
  have hdiam_eq : Metric.diam (symmSetToEuclid n 𝒳) = triDiam 𝒳 :=
    metric_diam_symmSetToEuclid (fun X hX ↦ isSymm_of_mem_modelSet hAs2 hX) h𝒳_comp
  have hncbc :
      ∑ t ∈ Finset.range T,
        ‖symmToEuclidean n (Xhat (t + 1)) - symmToEuclidean n (Xhat t)‖ ≤ γ * triDiam 𝒳 := by
    have hT := (isGammaCompetitiveOn_iff ..).mp ((isGammaCompetitive_iff ..).mp hcomp_diam T)
    rw [hdiam_eq] at hT
    simpa only [dist_eq_norm] using hT
  have hmove :
      ∑ t ∈ Finset.range T,
        triNorm ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) ≤ γ * triDiam 𝒳 :=
    lemma_ncbc_competitive_known_eta T Xhat hncbc
  let ρ := robustnessMarginKnown ε qMin qMax
  have hρ_pos : 0 < ρ := robustnessMarginKnown_pos hε hqRange
  have hstep_bound : ∀ t : ℕ,
      ρ * voltageMistakeIndicator vMin vMax (v (t + 1)) ≤
        triNorm ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) := by
    intro t
    by_cases hv_mem : v (t + 1) ∈ Set.Icc vMin vMax
    · rw [voltageMistakeIndicator_eq_zero_of_mem hv_mem, mul_zero]
      exact triNorm_nonneg _
    · rw [voltageMistakeIndicator_eq_one_of_not_mem hv_mem, mul_one]
      obtain ⟨hXt_mem, hη0, hη1, hinit, hstep⟩ := mem_consistentSetKnownEtaInit.mp (hcons t)
      have hvpar_t : v t - (Xhat t : Matrix (Fin n) (Fin n) ℝ) *ᵥ qc t ∈ 𝒱par := by
        cases t with
        | zero => exact hinit
        | succ m => exact (hstep m (Nat.lt_succ_self m)).2
      have horacle := thm_oracle_known_eta hAs2 hAs3 hXt_mem ⟨hη0, hη1⟩ (hqc_all t) hvpar_t
        hqRange
      have hu_feas := hfeas_sel t horacle.1
      obtain ⟨hXsucc_mem, _, _, _, hsucc_step⟩ := mem_consistentSetKnownEtaInit.mp (hcons (t + 1))
      have hw : ‖v (t + 1) - v t - (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t‖ ≤ ηstar :=
        (hsucc_step t (Nat.lt_succ_self t)).1
      by_contra hlt
      have hle : triNorm ((Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) -
          (Xhat t : Matrix (Fin n) (Fin n) ℝ)) ≤ ρ := le_of_lt (lt_of_not_ge hlt)
      have hsafe := horacle.2.2 (u t) hu_feas (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ)
        hXsucc_mem hle (v (t + 1) - v t - (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t) hw
      have hveq :
          v t + (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t +
            (v (t + 1) - v t - (Xhat (t + 1) : Matrix (Fin n) (Fin n) ℝ) *ᵥ u t) = v (t + 1) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
      rw [hveq] at hsafe
      exact hv_mem hsafe
  have hsum_step : ρ * (postControlMistakeCount vMin vMax v T : ℝ) ≤ γ * triDiam 𝒳 := by
    rw [← sum_range_postControl_indicator_eq_postControlMistakeCount, Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun t _ ↦ hstep_bound t) hmove
  have hdiv : (postControlMistakeCount vMin vMax v T : ℝ) ≤ (γ * triDiam 𝒳) / ρ :=
    (le_div_iff₀' hρ_pos).mpr hsum_step
  simpa only [div_mul_eq_mul_div] using hdiv

/-- Finite-horizon version of **Theorem 1** (known $\eta^\star$): total voltage violations over
$t = 0, \dots, T$ are bounded by
$(2\gamma / \rho_{\mathrm{known}}) \, \mathrm{diam}_\triangle(\mathcal{X}) + 1$. -/
theorem thm_main_known_eta_fin {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε γ : ℝ} {Xhat : ℕ → SymmMatrix n} {ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hqRange : 0 < l2Norm (qMax - qMin))
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
      v u qc Xhat ξ)
    (T : ℕ) :
    (voltageMistakeCount vMin vMax v T : ℝ) ≤
      (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 := by
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hρ_pos : 0 < robustnessMarginKnown ε qMin qMax := robustnessMarginKnown_pos hε hqRange
  have hpost := thm_main_known_eta_post_control hAs1 hAs2 hAs3 hqRange hγ hrun T
  have hcnt : (voltageMistakeCount vMin vMax v T : ℝ) ≤
      (postControlMistakeCount vMin vMax v T : ℝ) + 1 := by
    exact_mod_cast voltageMistakeCount_le_postControlMistakeCount_add_one vMin vMax v T
  have hnonneg : 0 ≤ (γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 :=
    mul_nonneg (div_nonneg hγ (le_of_lt hρ_pos)) (triDiam_nonneg 𝒳)
  have htwo :
      (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 =
        2 * ((γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳) := by
    ring
  linarith

/-- **Theorem 1** (infinite horizon, known $\eta^\star$): Under Assumptions 1--3 and nontrivial
control range $\|\overline{q} - \underline{q}\|_2 > 0$, Algorithm 1 incurs finitely many voltage
violations, bounded by
$(2\gamma / \rho_{\mathrm{known}}) \, \mathrm{diam}_\triangle(\mathcal{X}) + 1$. -/
theorem thm_main_known_eta {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε γ : ℝ} {Xhat : ℕ → SymmMatrix n} {ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hqRange : 0 < l2Norm (qMax - qMin))
    (hγ : 0 ≤ γ)
    (hrun : IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
      v u qc Xhat ξ) :
    Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) ∧
      (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤
        (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 ∧
      {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite ∧
      ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤
        (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 := by
  obtain ⟨_, _, _, hε, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hρ_pos : 0 < robustnessMarginKnown ε qMin qMax := robustnessMarginKnown_pos hε hqRange
  have hB0 : 0 ≤ (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 := by
    have hmul : 0 ≤ (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 :=
      mul_nonneg (div_nonneg (by linarith) (le_of_lt hρ_pos)) (triDiam_nonneg 𝒳)
    linarith
  exact infinite_mistake_bounds_of_fin_bound hB0
    (thm_main_known_eta_fin hAs1 hAs2 hAs3 hqRange hγ hrun)

/-- Specialization of **Theorem 1** (known $\eta^\star$) to the literal `consistentSet` slice when
$q^c(0) = 0$. -/
theorem thm_main_known_eta_of_qc_zero {𝒳 : Set (Matrix (Fin n) (Fin n) ℝ)}
    {𝒱par : Set (Fin n → ℝ)} {Xstar : Matrix (Fin n) (Fin n) ℝ}
    {vpar v u qc : ℕ → Fin n → ℝ} {qMin qMax vMin vMax : Fin n → ℝ}
    {ηstar ηmax ε γ : ℝ} {Xhat : ℕ → SymmMatrix n} {ξ : ℕ → ℝ}
    (hAs1 : IsBoundedNoiseDiff vpar ηstar ηmax)
    (hAs2 : IsCompactConvexPsdModelSet 𝒳 Xstar)
    (hAs3 : HasRobustFeasibleControl 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε)
    (hqRange : 0 < l2Norm (qMax - qMin))
    (hγ : 0 ≤ γ)
    (hqc0 : qc 0 = 0)
    (hqc0_mem : qc 0 ∈ Set.Icc qMin qMax)
    (hv0 : v 0 = Xstar *ᵥ qc 0 + vpar 0)
    (hcons : ∀ t : ℕ, (Xhat t : Matrix (Fin n) (Fin n) ℝ) ∈
      {X | (X, ηstar) ∈ consistentSet 𝒳 𝒱par ηmax t v u qc})
    (hcomp : IsGammaCompetitiveInfDist
      (symmSetToEuclid n 𝒳)
      (⋂ t : ℕ, symmSetToEuclid n {X | (X, ηstar) ∈ consistentSet 𝒳 𝒱par ηmax t v u qc})
      (fun t ↦ symmToEuclidean n (Xhat t)) γ)
    (hslack : ∀ t : ℕ, IsKnownEtaSlackOracleFeasible qMin qMax vMin vMax (qc t) (v t)
      (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar
      (robustnessMarginKnown ε qMin qMax) (u t) (ξ t))
    (hfeas_sel : ∀ t : ℕ,
      (∃ u₀ : Fin n → ℝ, IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) u₀) →
      IsKnownEtaOracleFeasible qMin qMax vMin vMax (qc t) (v t)
        (Xhat t : Matrix (Fin n) (Fin n) ℝ) ηstar (robustnessMarginKnown ε qMin qMax) (u t))
    (hv_step : ∀ t : ℕ, v (t + 1) = v t + Xstar *ᵥ u t + (vpar (t + 1) - vpar t))
    (hqc_step : ∀ t : ℕ, qc (t + 1) = qc t + u t) :
    Summable (fun t ↦ voltageMistakeIndicator vMin vMax (v t)) ∧
      (∑' t : ℕ, voltageMistakeIndicator vMin vMax (v t)) ≤
        (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 ∧
      {t : ℕ | v t ∉ Set.Icc vMin vMax}.Finite ∧
      ({t : ℕ | v t ∉ Set.Icc vMin vMax}.ncard : ℝ) ≤
        (2 * γ / robustnessMarginKnown ε qMin qMax) * triDiam 𝒳 + 1 := by
  obtain ⟨_, _, hvpar_mem, _, _⟩ :=
    (hasRobustFeasibleControl_iff 𝒳 𝒱par vpar qMin qMax vMin vMax ηmax ε).mp hAs3
  have hv0_mem : v 0 ∈ 𝒱par := by
    rw [hv0, hqc0, mulVec_zero, zero_add]
    exact hvpar_mem 0
  have heq : ∀ t : ℕ,
      consistentSetKnownEtaInit 𝒳 𝒱par ηstar ηmax t v u qc =
        {X | (X, ηstar) ∈ consistentSet 𝒳 𝒱par ηmax t v u qc} := by
    intro t
    rw [consistentSetKnownEtaInit_def,
      consistentSetInit_eq_consistentSet_of_qc_zero hqc0 hv0_mem]
  have hrun : IsRobustOnlineVoltageRunKnownEta 𝒳 𝒱par Xstar vpar qMin qMax vMin vMax ηstar ηmax ε γ
      v u qc Xhat ξ := by
    refine ⟨hqc0_mem, hv0, fun t ↦ ?_, ?_, hslack, hfeas_sel, hv_step, hqc_step⟩
    · rw [heq t]; exact hcons t
    · simpa only [heq] using hcomp
  exact thm_main_known_eta hAs1 hAs2 hAs3 hqRange hγ hrun

end KnownEtaMain

/-! ### 4. NCBC Competitive Ratios and Non-Degenerate 2-Bus Intended-Domain Witness -/

section CompetitiveRatiosAndWitness

/-- Competitive ratio $\gamma_{\mathrm{proj}}(m) = \pi (m - 1) m^{m / 2}$ of the greedy
projection algorithm for nested convex body chasing in $\mathbb{R}^m$. -/
noncomputable def greedyProjCompetitiveRatio (m : ℕ) : ℝ :=
  Real.pi * ((m : ℝ) - 1) * (m : ℝ) ^ ((m : ℝ) / 2)

theorem greedyProjCompetitiveRatio_def (m : ℕ) :
    greedyProjCompetitiveRatio m = Real.pi * ((m : ℝ) - 1) * (m : ℝ) ^ ((m : ℝ) / 2) := by rfl

/-- Competitive ratio $\gamma_{\mathrm{Steiner}}(m) = m / 2$ of the Steiner point algorithm for
nested convex body chasing in $\mathbb{R}^m$. -/
noncomputable def steinerCompetitiveRatio (m : ℕ) : ℝ :=
  (m : ℝ) / 2

theorem steinerCompetitiveRatio_def (m : ℕ) :
    steinerCompetitiveRatio m = (m : ℝ) / 2 := by rfl

/-- Parent map for a 2-branch-bus radial feeder (3 buses including the slack root): bus `0`
connects to the slack bus (`none`), and bus `1` has parent bus `0` (`some 0`). -/
def twoBusParent : Fin 2 → Option (Fin 2) :=
  fun j ↦ if j = 0 then none else some 0

theorem twoBusParent_def :
    twoBusParent = fun j : Fin 2 ↦ if j = 0 then none else some 0 := by rfl

/-- Well-foundedness of the parent relation on the 2-branch-bus radial feeder `twoBusParent`. -/
theorem twoBusParent_acc : ∀ j : Fin 2, Acc (fun i k ↦ twoBusParent k = some i) j := by
  have h0 : Acc (fun i k ↦ twoBusParent k = some i) 0 :=
    Acc.intro 0 fun i h ↦ by simp [twoBusParent_def] at h
  intro j
  fin_cases j
  · exact h0
  · refine Acc.intro 1 fun i h ↦ ?_
    have hi : i = 0 := by
      have : some (0 : Fin 2) = some i := by simpa [twoBusParent_def] using h
      exact (Option.some.inj this).symm
    subst hi
    exact h0

/-- Radial reactance matrix $X^\star = \begin{pmatrix} 2 & 2 \\ 2 & 4 \end{pmatrix}$ of the
2-branch-bus feeder with unit line reactances $x_{01} = x_{12} = 1$, built via
`Optimization.linDistFlowMatrix`. -/
def twoBusXstar : Matrix (Fin 2) (Fin 2) ℝ :=
  linDistFlowMatrix twoBusParent twoBusParent_acc (fun _ ↦ 1)

theorem twoBusXstar_def :
    twoBusXstar = linDistFlowMatrix twoBusParent twoBusParent_acc (fun _ ↦ 1) := by rfl

/-- Symmetry of the 2-branch-bus radial reactance matrix `twoBusXstar`. -/
theorem twoBusXstar_isSymm : twoBusXstar.IsSymm := by
  rw [twoBusXstar_def]
  exact isSymm_linDistFlowMatrix twoBusParent twoBusParent_acc (fun _ ↦ 1)

/-- Alternating exogenous partial voltage sequence
$v^{\mathrm{par}}(t) = \pm \frac{1}{4}\mathbf{1}_2$ for the 2-branch-bus radial feeder witness. -/
noncomputable def twoBusVpar : ℕ → Fin 2 → ℝ :=
  fun t _ ↦ if Even t then (1 / 4 : ℝ) else (-1 / 4 : ℝ)

theorem twoBusVpar_def :
    twoBusVpar = fun t _ ↦ if Even t then (1 / 4 : ℝ) else (-1 / 4 : ℝ) := by rfl

private theorem twoBusAncestors_zero :
    treeAncestors twoBusParent twoBusParent_acc (0 : Fin 2) = {(0 : Fin 2)} :=
  treeAncestors_eq_of_parent_none twoBusParent_acc (by simp [twoBusParent_def])

private theorem twoBusAncestors_one :
    treeAncestors twoBusParent twoBusParent_acc (1 : Fin 2) = {(1 : Fin 2), (0 : Fin 2)} := by
  rw [treeAncestors_eq_of_parent_some twoBusParent_acc (p := (0 : Fin 2))
    (by simp [twoBusParent_def]), twoBusAncestors_zero]

private theorem twoBusXstar_00 : twoBusXstar 0 0 = 2 := by
  rw [twoBusXstar_def, linDistFlowMatrix_apply, twoBusAncestors_zero]
  norm_num

private theorem twoBusXstar_01 : twoBusXstar 0 1 = 2 := by
  rw [twoBusXstar_def, linDistFlowMatrix_apply, twoBusAncestors_zero, twoBusAncestors_one]
  have hinter : ({(0 : Fin 2)} ∩ {(1 : Fin 2), (0 : Fin 2)} : Finset (Fin 2)) = {(0 : Fin 2)} := by
    decide
  rw [hinter]
  norm_num

/-- **Non-Degenerate 2-Branch-Bus Radial Feeder Intended-Domain Witness**: Verifies joint
satisfiability of all hypotheses of `thm_main` and `thm_main_known_eta` on a 2-branch-bus radial
feeder with strictly positive off-diagonal coupling ($X^\star_{01} = 2$), positive definite
$X^\star$, non-singleton uncertainty set $\mathcal{X}_{1/4}$ of strictly positive diameter,
standing Assumptions 1--3, and infinite-horizon closed-loop runs of Algorithm 1 for both unknown
and known $\eta^\star$. -/
theorem twoBusIntendedDomainWitness :
    twoBusXstar 0 1 = 2 ∧
      twoBusXstar.PosDef ∧
      0 < triDiam (uncertaintySetAlpha twoBusXstar (1 / 4)) ∧
      IsBoundedNoiseDiff twoBusVpar (1 / 2) 1 ∧
      IsCompactConvexPsdModelSet (uncertaintySetAlpha twoBusXstar (1 / 4)) twoBusXstar ∧
      HasRobustFeasibleControl (uncertaintySetAlpha twoBusXstar (1 / 4))
        (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusVpar
        (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) 1 (1 / 2) ∧
      IsRobustOnlineVoltageRun (uncertaintySetAlpha twoBusXstar (1 / 4))
        (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusXstar twoBusVpar
        (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) 1 1 (1 / 2) 1 zero_lt_one
        twoBusVpar 0 0 (fun _ ↦ mkSymmMatrix twoBusXstar_isSymm) (fun _ ↦ 1 / 2) 0 ∧
      IsRobustOnlineVoltageRunKnownEta (uncertaintySetAlpha twoBusXstar (1 / 4))
        (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusXstar twoBusVpar
        (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) (1 / 2) 1 (1 / 2) 1
        twoBusVpar 0 0 (fun _ ↦ mkSymmMatrix twoBusXstar_isSymm) 0 ∧
      0 < l2Norm ((fun _ : Fin 2 ↦ (2 : ℝ)) - (fun _ ↦ (-2 : ℝ))) := by
  have hcone : twoBusXstar ∈ psdNonnegCone 2 := by
    rw [twoBusXstar_def]
    exact linDistFlowMatrix_mem_psdNonnegCone twoBusParent twoBusParent_acc fun _ ↦ zero_le_one
  have hpd : twoBusXstar.PosDef := by
    rw [twoBusXstar_def]
    exact linDistFlowMatrix_posDef twoBusParent twoBusParent_acc fun _ ↦ zero_lt_one
  have hdiag : ∀ i j : Fin 2, twoBusXstar i j ≤ twoBusXstar i i := by
    rw [twoBusXstar_def]
    exact linDistFlowMatrix_le_diag twoBusParent twoBusParent_acc fun _ ↦ zero_le_one
  have hAs1 : IsBoundedNoiseDiff twoBusVpar (1 / 2) 1 := by
    refine (isBoundedNoiseDiff_iff ..).mpr ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Pi.sub_apply, twoBusVpar_def]
    by_cases ht : Even t
    · have hnot : ¬ Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp only [ht, hnot, ↓reduceIte]
      norm_num
    · have hev : Even (t + 1) := by simpa [Nat.even_add_one] using ht
      simp only [ht, hev, ↓reduceIte]
      norm_num
  have hAs2 : IsCompactConvexPsdModelSet (uncertaintySetAlpha twoBusXstar (1 / 4)) twoBusXstar :=
    (isCompactConvexPsdModelSet_iff ..).mpr
      ⟨isCompact_uncertaintySetAlpha twoBusXstar (1 / 4),
        convex_uncertaintySetAlpha twoBusXstar (1 / 4),
        fun _ hX ↦ (mem_uncertaintySetAlpha.mp hX).1,
        self_mem_uncertaintySetAlpha hcone hdiag (by norm_num)⟩
  have hAs3 : HasRobustFeasibleControl (uncertaintySetAlpha twoBusXstar (1 / 4))
      (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusVpar
      (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) 1 (1 / 2) := by
    refine (hasRobustFeasibleControl_iff ..).mpr
      ⟨isCompact_Icc, convex_Icc _ _, fun t ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩, by norm_num, ?_⟩
    · rw [twoBusVpar_def]
      by_cases ht : Even t <;> simp [ht] <;> norm_num
    · rw [twoBusVpar_def]
      by_cases ht : Even t <;> simp [ht] <;> norm_num
    · intro vp hvp X _
      refine ⟨0, ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
      simp only [mulVec_zero, zero_add]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have h1 : (-1 : ℝ) ≤ vp i := hvp.1 i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
      · have h1 : vp i ≤ 1 := hvp.2 i
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
        linarith
  have hdiam_pos : 0 < triDiam (uncertaintySetAlpha twoBusXstar (1 / 4)) := by
    rw [triDiam_uncertaintySetAlpha_eq hcone hdiag (by norm_num) (by norm_num)]
    have hnorm_pos : 0 < triNorm twoBusXstar := by
      rw [triNorm_def, Real.sqrt_pos, triNormSq_def]
      let p00 : TauCeti.upperTriangle 2 := ⟨((0 : Fin 2), (0 : Fin 2)), le_rfl⟩
      have hle : twoBusXstar p00.1.1 p00.1.2 ^ 2 ≤
          ∑ p : TauCeti.upperTriangle 2, twoBusXstar p.1.1 p.1.2 ^ 2 :=
        Finset.single_le_sum (f := fun p : TauCeti.upperTriangle 2 ↦ twoBusXstar p.1.1 p.1.2 ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p00)
      have hpos_sq : (0 : ℝ) < twoBusXstar p00.1.1 p00.1.2 ^ 2 := by
        change (0 : ℝ) < twoBusXstar 0 0 ^ 2
        rw [twoBusXstar_00]
        norm_num
      exact lt_of_lt_of_le hpos_sq hle
    linarith
  have hv_dyn : ∀ t : ℕ, twoBusVpar t = twoBusXstar *ᵥ (0 : ℕ → Fin 2 → ℝ) t + twoBusVpar t := by
    intro t; simp [mulVec_zero]
  have hqc_dyn : ∀ t : ℕ, (0 : ℕ → Fin 2 → ℝ) (t + 1) = (0 : ℕ → Fin 2 → ℝ) t + 0 := by
    intro t; simp
  have hqc_zero_mem : (0 : Fin 2 → ℝ) ∈ Set.Icc (fun _ : Fin 2 ↦ (-2 : ℝ)) (fun _ ↦ 2) :=
    ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩
  have hvpar_range :
      ∀ t : ℕ, ∀ i : Fin 2, (-1 / 4 : ℝ) ≤ twoBusVpar t i ∧ twoBusVpar t i ≤ 1 / 4 := by
    intro t i
    rw [twoBusVpar_def]
    by_cases ht : Even t <;> simp [ht] <;> norm_num
  have horacle_unk : ∀ t : ℕ,
      IsOracleFeasible (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10)
        0 (twoBusVpar t) twoBusXstar (1 / 2)
        (robustnessMargin 1 (1 / 2) (fun _ : Fin 2 ↦ (-2 : ℝ)) (fun _ ↦ 2)) 1 0 := by
    intro t
    have hbuf :
        oracleBuffer (1 / 2)
          (robustnessMargin 1 (1 / 2) (fun _ : Fin 2 ↦ (-2 : ℝ)) (fun _ ↦ 2)) 1
          ((0 : Fin 2 → ℝ) - 0) ≤ (1 : ℝ) + 1 / 2 :=
      oracleBuffer_le_etamax_add_eps (by norm_num) zero_lt_one (by norm_num)
        hqc_zero_mem hqc_zero_mem
    rw [sub_self] at hbuf
    refine (isOracleFeasible_iff ..).mpr ⟨by simpa using hqc_zero_mem, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hv_lo := (hvpar_range t i).1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mulVec_zero,
        Pi.zero_apply, add_zero]
      linarith
    · have hv_hi := (hvpar_range t i).2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        mulVec_zero, Pi.zero_apply, add_zero]
      linarith
  have hrun_unk :
      IsRobustOnlineVoltageRun (uncertaintySetAlpha twoBusXstar (1 / 4))
        (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusXstar twoBusVpar
        (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) 1 1 (1 / 2) 1 zero_lt_one
        twoBusVpar 0 0 (fun _ ↦ mkSymmMatrix twoBusXstar_isSymm) (fun _ ↦ 1 / 2) 0 := by
    refine ⟨hqc_zero_mem, hv_dyn 0, fun t ↦ ?_, (isGammaCompetitiveInfDist_iff ..).mpr fun T ↦ ?_,
      fun t ↦ ?_, fun t _ ↦ ?_, fun t ↦ ?_, hqc_dyn⟩
    · rw [coe_mkSymmMatrix]
      exact trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv_dyn hqc_dyn t
    · simp only [dist_self, Finset.sum_const_zero, one_mul]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Metric.infDist_nonneg)
    · rw [coe_mkSymmMatrix]
      exact (isSlackOracleFeasible_zero_iff ..).mpr (horacle_unk t)
    · rw [coe_mkSymmMatrix]
      exact horacle_unk t
    · simp [mulVec_zero]
  have horacle_known : ∀ t : ℕ,
      IsKnownEtaOracleFeasible (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10)
        0 (twoBusVpar t) twoBusXstar (1 / 2)
        (robustnessMarginKnown (1 / 2) (fun _ : Fin 2 ↦ (-2 : ℝ)) (fun _ ↦ 2)) 0 := by
    intro t
    refine (isKnownEtaOracleFeasible_iff ..).mpr ⟨by simpa using hqc_zero_mem, fun i ↦ ?_,
      fun i ↦ ?_⟩
    · have hv_lo := (hvpar_range t i).1
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, mulVec_zero,
        Pi.zero_apply, add_zero, l2Norm_zero, mul_zero]
      linarith
    · have hv_hi := (hvpar_range t i).2
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
        mulVec_zero, Pi.zero_apply, add_zero, l2Norm_zero, mul_zero]
      linarith
  have hrun_known :
      IsRobustOnlineVoltageRunKnownEta (uncertaintySetAlpha twoBusXstar (1 / 4))
        (Set.Icc (fun _ ↦ (-1 : ℝ)) (fun _ ↦ 1)) twoBusXstar twoBusVpar
        (fun _ ↦ -2) (fun _ ↦ 2) (fun _ ↦ -10) (fun _ ↦ 10) (1 / 2) 1 (1 / 2) 1
        twoBusVpar 0 0 (fun _ ↦ mkSymmMatrix twoBusXstar_isSymm) 0 := by
    refine ⟨hqc_zero_mem, hv_dyn 0, fun t ↦ ?_, (isGammaCompetitiveInfDist_iff ..).mpr fun T ↦ ?_,
      fun t ↦ ?_, fun t _ ↦ ?_, fun t ↦ ?_, hqc_dyn⟩
    · rw [coe_mkSymmMatrix, consistentSetKnownEtaInit_def]
      exact trueParam_mem_consistentSetInit hAs1 hAs2 hAs3 hv_dyn hqc_dyn t
    · simp only [dist_self, Finset.sum_const_zero, one_mul]
      exact Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Metric.infDist_nonneg)
    · rw [coe_mkSymmMatrix]
      exact (isKnownEtaSlackOracleFeasible_zero_iff ..).mpr (horacle_known t)
    · rw [coe_mkSymmMatrix]
      exact horacle_known t
    · simp [mulVec_zero]
  have hqRange_pos : 0 < l2Norm ((fun _ : Fin 2 ↦ (2 : ℝ)) - (fun _ ↦ (-2 : ℝ))) := by
    rw [l2Norm_eq_sqrt_sum_sq, Real.sqrt_pos, Fin.sum_univ_two]
    norm_num
  exact ⟨twoBusXstar_01, hpd, hdiam_pos, hAs1, hAs2, hAs3, hrun_unk, hrun_known, hqRange_pos⟩

end CompetitiveRatiosAndWitness

end Papers.arxiv_2306_16674
