module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02221.WijsmanLacunary

/-!
# Lacunary Uniform Integrability Comparisons, Counterexamples, and Intended-Domain Witnesses

This module completes the formalization of Section 3 of Maria del Pilar Romero
de la Rosa, *On set-convergence statistically modulated* (`arXiv:2307.02221`), in Lean with standard
axioms:

1. Positive criteria and sharp separations between classical Wijsman uniform integrability (`WI`),
   literal unnormalized lacunary uniform integrability (`WI_θ`), and block-length-normalized
   lacunary uniform integrability (`WI_θ^norm`), including `WI ⊆ WI_θ^norm` whenever `θ (t + 1)`
   is bounded by a constant multiple of `lacunaryStep θ t` (with `powTwoLacunary` as an explicit
   instance) and a failure witness showing `WI ⊈ WI_{sqLacunary}^norm` via `dyadicSpikeSetSeq`.
2. Strict separation `WI_θ ⊂ WI_θ^norm` and `WN_θ ⊈ WI_θ` via `unboundedLacunarySpikeSeq` on
   `powTwoLacunary`.
3. Discrete-space counterexamples on `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$) showing that
   the lacunary Tauberian converse `WS_θ^f ∩ WI_θ ⊆ WN_θ^f → f` $\theta$-compatible requires a
   non-isolated point in the underlying metric space.
4. Concrete joint intended-domain witness on $\mathbb{R}$ (`powTwoLacunary_rpow_half_witness_real`)
   simultaneously inhabiting `IsLacunarySeq`, `IsLacunaryCompatibleModulus`, `WN_θ^f`, `WS_θ^f`,
   `WI_θ`, and `WI_θ^norm` without classical Wijsman convergence.

## Main declarations

* `Papers.arxiv_2307_02221.wijsmanLacunaryUIClass_subset_normUIClass`,
  `Papers.arxiv_2307_02221.IsWijsmanBounded.isWijsmanNormLacunaryUI`,
  `Papers.arxiv_2307_02221.IsWijsmanLacunaryCesaroConv.isWijsmanNormLacunaryUI`,
  `Papers.arxiv_2307_02221.isWijsmanNormLacunaryUI_of_isWijsmanUniformlyIntegrable_of_le_mul_step`
  (prefix-to-step bound),
  `Papers.arxiv_2307_02221.wijsmanUIClass_subset_normLacunaryUIClass_powTwoLacunary`,
  `Papers.arxiv_2307_02221.not_isWijsmanNormLacunaryUI_sqLacunary_dyadicSpikeSetSeq`,
  `Papers.arxiv_2307_02221.not_wijsmanUI_subset_wijsmanNormLacunaryUI_sqLacunary`.
* `Papers.arxiv_2307_02221.unboundedLacunarySpikeSeq`,
  `Papers.arxiv_2307_02221.isWijsmanLacunaryCesaroConv_unboundedLacunarySpikeSeq`,
  `Papers.arxiv_2307_02221.isWijsmanNormLacunaryUI_unboundedLacunarySpikeSeq`,
  `Papers.arxiv_2307_02221.not_isWijsmanLacunaryUI_unboundedLacunarySpikeSeq`,
  `Papers.arxiv_2307_02221.not_wijsmanLacunaryCesaroClass_subset_uiClass`,
  `Papers.arxiv_2307_02221.wijsmanLacunaryUIClass_ssubset_normUIClass`.
* `Papers.arxiv_2307_02221.wijsmanLacunaryModulusStatClass_subset_cesaroClass_twoPointReal`,
  `Papers.arxiv_2307_02221.wijsmanLacunaryModulusStatClass_inter_ui_subset_twoPointReal`,
  `Papers.arxiv_2307_02221.wijsmanLacunaryModulusStatClass_inter_normUI_subset_twoPointReal`,
  `Papers.arxiv_2307_02221.counterexample_twoPointReal_lacunary_inter_subset_cesaro`.
* `Papers.arxiv_2307_02221.powTwoLacunary_rpow_half_witness_real`.

## Source correspondence

Corresponds to the uniform-integrability and Tauberian-converse parts of Section 3 (`main.tex`
lines 493–553) of Romero de la Rosa (`arXiv:2307.02221`):
* Lines 495–507: comparison of $WI$, literal $WI_\theta$ (defined on line 497 without the $1/h_t$
  block-length factor, so `WN_θ ⊈ WI_θ` while `WI_θ ⊂ WI_θ^norm` is strict and `WN_θ ⊆ WI_θ^norm`
  holds generally), and normalized $WI_\theta^{\mathrm{norm}}$ (where
  $WI \subseteq WI_\theta^{\mathrm{norm}}$ holds under $\limsup_t \theta_{t+1} / h_t < \infty$ and
  fails when $h_t / \theta_{t+1} \to 0$;
  `isWijsmanNormLacunaryUI_of_isWijsmanUniformlyIntegrable_of_le_mul_step`,
  `not_wijsmanUI_subset_wijsmanNormLacunaryUI_sqLacunary`,
  `not_wijsmanLacunaryCesaroClass_subset_uiClass`,
  `wijsmanLacunaryUIClass_ssubset_normUIClass`).
* Lines 526–553: necessity of an accumulation point `∃ x₀ : X, AccPt x₀ (Filter.principal Set.univ)`
  for the converse $WS_\theta^f \cap WI_\theta \subseteq WN_\theta^f \implies f$
  $\theta$-compatible (witnessed by `counterexample_twoPointReal_lacunary_inter_subset_cesaro` on
  `TwoPointReal`, complementing `isLacunaryCompatibleModulus_of_stat_inter_ui_subset_cesaro` in
  `WijsmanLacunary`), and non-vacuity witness on $\mathbb{R}$
  (`powTwoLacunary_rpow_half_witness_real`).
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2307_02221

/-! ### 1. Positive and negative comparisons between `WI`, `WI_θ`, and `WI_θ^norm` -/

section LacunaryUIComparison

/-- Class inclusion `WI_θ ⊆ WI_θ^norm` for every lacunary sequence `θ`. -/
theorem wijsmanLacunaryUIClass_subset_normUIClass (X : Type*) [PseudoMetricSpace X] {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) : wijsmanLacunaryUIClass X θ ⊆ wijsmanNormLacunaryUIClass X θ :=
  fun _ h ↦ h.isWijsmanNormLacunaryUI hθ

/-- Every Wijsman bounded sequence belongs to block-normalized `IsWijsmanNormLacunaryUI θ` along
any lacunary sequence `θ`. -/
theorem IsWijsmanBounded.isWijsmanNormLacunaryUI {X : Type*} [PseudoMetricSpace X] {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {A : ℕ → TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanBounded A) :
    IsWijsmanNormLacunaryUI θ A :=
  h.isWijsmanLacunaryUI.isWijsmanNormLacunaryUI hθ

/-- Every Wijsman $\theta$-lacunary strong Cesàro convergent sequence along a lacunary sequence
`θ` is block-length-normalized Wijsman $\theta$-lacunary uniformly integrable (`WI_θ^norm`). -/
theorem IsWijsmanLacunaryCesaroConv.isWijsmanNormLacunaryUI {X : Type*} [PseudoMetricSpace X]
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {A : ℕ → TopologicalSpace.NonemptyCloseds X}
    {L : TopologicalSpace.NonemptyCloseds X} (h : IsWijsmanLacunaryCesaroConv θ A L) :
    IsWijsmanNormLacunaryUI θ A :=
  fun x ↦ (h x).isNormLacunaryUniformlyIntegrable hθ

/-- **Prefix-to-step ratio criterion (`WI ⊆ WI_θ^norm`)**: if `θ` is lacunary and there exist
`C > 0` and `T` such that `θ (t + 1) ≤ C * h_t` for all `t ≥ T`, then every Wijsman uniformly
integrable sequence (`WI`) is block-length-normalized $\theta$-lacunary uniformly integrable
(`WI_θ^norm`). -/
theorem isWijsmanNormLacunaryUI_of_isWijsmanUniformlyIntegrable_of_le_mul_step
    {X : Type*} [PseudoMetricSpace X] {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {C : ℝ} (hC : 0 < C)
    (hstep : ∀ᶠ t : ℕ in Filter.atTop, (θ (t + 1) : ℝ) ≤ C * (lacunaryStep θ t : ℝ))
    {A : ℕ → TopologicalSpace.NonemptyCloseds X} (hA : IsWijsmanUniformlyIntegrable A) :
    IsWijsmanNormLacunaryUI θ A := by
  intro x
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hstep
  have hx := isUniformlyIntegrable_iff_forall_pos.mp (hA x)
  rw [isNormLacunaryUniformlyIntegrable_iff_forall_pos]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp (hx (ε / (2 * C)) (by positivity))
  let M₂ : ℝ := ∑ k ∈ Finset.Icc 1 (θ T), ‖Metric.infDist x (A k : Set X)‖
  refine ⟨max M₁ (M₂ + 1), fun M hM t ↦ ?_⟩
  rcases lt_or_ge t T with htT | htT
  · have hempty : (lacunaryBlock θ t).filter
        (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun k hk ↦ ?_
      have hk_mem : k ∈ Finset.Icc 1 (θ T) := by
        rw [← hθ.biUnion_range_lacunaryBlock T]
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htT, hk⟩
      have hk_le : ‖Metric.infDist x (A k : Set X)‖ ≤ M₂ :=
        Finset.single_le_sum (f := fun j ↦ ‖Metric.infDist x (A j : Set X)‖)
          (fun _ _ ↦ norm_nonneg _) hk_mem
      have hk_lt_M : ‖Metric.infDist x (A k : Set X)‖ < M := by
        linarith [le_max_right M₁ (M₂ + 1)]
      exact not_le_of_gt hk_lt_M
    rw [hempty, Finset.sum_empty, zero_div]
    exact hε.le
  · have hθ_pos_nat : 1 ≤ θ (t + 1) := by
      calc 1 ≤ lacunaryStep θ t := hθ.step_pos t
        _ ≤ θ (t + 1) := Nat.sub_le _ _
    have hsub : (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖) ⊆
        (Finset.Icc 1 (θ (t + 1))).filter
          (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖) := by
      intro k hk
      rw [Finset.mem_filter, mem_lacunaryBlock] at hk
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hk.1.2⟩, hk.2⟩
    have hsum_le :
        ∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖),
          ‖Metric.infDist x (A k : Set X)‖ ≤
        ∑ k ∈ (Finset.Icc 1 (θ (t + 1))).filter
          (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖),
          ‖Metric.infDist x (A k : Set X)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
    have hM_ge1 : M₁ ≤ M := (le_max_left M₁ (M₂ + 1)).trans hM
    have hpref_lt := hM₁ M hM_ge1 (θ (t + 1)) hθ_pos_nat
    have hθ_pos : (0 : ℝ) < (θ (t + 1) : ℝ) := Nat.cast_pos.mpr hθ_pos_nat
    have hstep_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := Nat.cast_pos.mpr (hθ.step_pos t)
    have hpref_mul :
        ∑ k ∈ (Finset.Icc 1 (θ (t + 1))).filter
          (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖),
          ‖Metric.infDist x (A k : Set X)‖ ≤
        (ε / (2 * C)) * (θ (t + 1) : ℝ) := ((div_lt_iff₀ hθ_pos).mp hpref_lt).le
    have hratio_le :
        (∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖Metric.infDist x (A k : Set X)‖),
          ‖Metric.infDist x (A k : Set X)‖) / (lacunaryStep θ t : ℝ) ≤
        ((ε / (2 * C)) * (θ (t + 1) : ℝ)) / (lacunaryStep θ t : ℝ) :=
      div_le_div_of_nonneg_right (hsum_le.trans hpref_mul) hstep_pos.le
    have hbound_t :
        ((ε / (2 * C)) * (θ (t + 1) : ℝ)) / (lacunaryStep θ t : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hstep_pos]
      have hC_step := mul_le_mul_of_nonneg_left (hT t htT) (by positivity : 0 ≤ ε / (2 * C))
      calc (ε / (2 * C)) * (θ (t + 1) : ℝ)
          ≤ (ε / (2 * C)) * (C * (lacunaryStep θ t : ℝ)) := hC_step
        _ = (ε / 2) * (lacunaryStep θ t : ℝ) := by field_simp [hC.ne']
    exact (hratio_le.trans hbound_t).trans (half_le_self hε.le)

/-- For the dyadic lacunary sequence `powTwoLacunary` (`θ (t + 1) = 2 * h_t` for `t ≥ 1`),
`WI ⊆ WI_{powTwoLacunary}^norm`. -/
theorem wijsmanUIClass_subset_normLacunaryUIClass_powTwoLacunary
    (X : Type*) [PseudoMetricSpace X] :
    wijsmanUIClass X ⊆ wijsmanNormLacunaryUIClass X powTwoLacunary := by
  intro A hA
  refine isWijsmanNormLacunaryUI_of_isWijsmanUniformlyIntegrable_of_le_mul_step
    isLacunarySeq_powTwoLacunary (C := 2) zero_lt_two ?_ hA
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [lacunaryStep_apply, powTwoLacunary_succ]
  have hsub : 2 ^ (m + 1 + 1) - 2 ^ (m + 1) = 2 ^ (m + 1) := by
    have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
    rw [h2, Nat.add_sub_cancel]
  rw [hsub]
  push_cast
  ring_nf
  exact le_rfl

/-- `dyadicSpikeSetSeq` fails block-normalized Wijsman `sqLacunary`-lacunary uniform
integrability (`WI_{sqLacunary}^norm`): for `t = 2 ^ m - 1` (`m ≥ 1`), block `I_t` contains
`4 ^ m = (2 ^ m) ^ 2 = sqLacunary (2 ^ m)` where the spike norm is `2 ^ m` while
`lacunaryStep sqLacunary t = 2 * 2 ^ m - 1 < 2 * 2 ^ m`, so the normalized tail sum exceeds
`1 / 2` for arbitrarily large cutoffs `M`. -/
theorem not_isWijsmanNormLacunaryUI_sqLacunary_dyadicSpikeSetSeq :
    ¬ IsWijsmanNormLacunaryUI sqLacunary dyadicSpikeSetSeq := by
  intro hui
  obtain ⟨M₀, hM₀⟩ := isNormLacunaryUniformlyIntegrable_iff_forall_pos.mp (hui 0) (1 / 4)
    (by norm_num)
  let M : ℝ := max M₀ 1
  let m : ℕ := ⌈M⌉₊ + 1
  have hm1 : 1 ≤ m := Nat.le_add_left 1 _
  have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hm_gt_M : M < (2 : ℝ) ^ m := by
    have hceil : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have hm_coe : (m : ℝ) = (⌈M⌉₊ : ℝ) + 1 := by dsimp [m]; push_cast; rfl
    have hnat : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  let t : ℕ := 2 ^ m - 1
  have ht_succ : t + 1 = 2 ^ m := Nat.sub_add_cancel h2m_pos
  have h4eq : 4 ^ m = sqLacunary (t + 1) := by
    rw [ht_succ, sqLacunary_apply, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hmem_block : 4 ^ m ∈ lacunaryBlock sqLacunary t := by
    rw [mem_lacunaryBlock, h4eq]
    exact ⟨isLacunarySeq_sqLacunary.strictMono (Nat.lt_succ_self t), le_rfl⟩
  have hval : ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq (4 ^ m) : Set ℝ)‖ = (2 : ℝ) ^ m := by
    rw [dyadicSpikeSetSeq_four_pow hm1, TopologicalSpace.NonemptyCloseds.coe_singleton,
      Metric.infDist_singleton, Real.dist_eq, zero_sub, abs_neg,
      Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (by positivity)]
  have hmem_filt : 4 ^ m ∈ (lacunaryBlock sqLacunary t).filter
      (fun k ↦ M ≤ ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖) :=
    Finset.mem_filter.mpr ⟨hmem_block, by rw [hval]; exact hm_gt_M.le⟩
  have hsingle : (2 : ℝ) ^ m ≤ ∑ k ∈ (lacunaryBlock sqLacunary t).filter
      (fun k ↦ M ≤ ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖),
      ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖ := by
    calc (2 : ℝ) ^ m
        = ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq (4 ^ m) : Set ℝ)‖ := hval.symm
      _ ≤ ∑ k ∈ (lacunaryBlock sqLacunary t).filter
            (fun k ↦ M ≤ ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖),
            ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖ :=
          Finset.single_le_sum (f := fun k ↦ ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖)
            (fun _ _ ↦ norm_nonneg _) hmem_filt
  have hstep_pos : (0 : ℝ) < (lacunaryStep sqLacunary t : ℝ) :=
    Nat.cast_pos.mpr (isLacunarySeq_sqLacunary.step_pos t)
  have hstep_le : (lacunaryStep sqLacunary t : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    have hnat : lacunaryStep sqLacunary t ≤ 2 * 2 ^ m := by
      rw [lacunaryStep_apply, sqLacunary_apply, sqLacunary_apply, ht_succ]
      have hsq : t ^ 2 + 2 * t + 1 = (2 ^ m) ^ 2 := by
        calc t ^ 2 + 2 * t + 1 = (t + 1) ^ 2 := by ring
          _ = (2 ^ m) ^ 2 := by rw [ht_succ]
      omega
    exact_mod_cast hnat
  have hratio_ge : (1 / 2 : ℝ) ≤
      (∑ k ∈ (lacunaryBlock sqLacunary t).filter
        (fun k ↦ M ≤ ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖),
        ‖Metric.infDist (0 : ℝ) (dyadicSpikeSetSeq k : Set ℝ)‖) /
        (lacunaryStep sqLacunary t : ℝ) := by
    rw [le_div_iff₀ hstep_pos]
    linarith [hstep_le, hsingle]
  have hbound := hM₀ M (le_max_left M₀ 1) t
  linarith

/-- Failure of `WI ⊆ WI_θ^norm` when `h_t / θ (t + 1) → 0`: on `ℝ` with `θ = sqLacunary`,
`dyadicSpikeSetSeq` belongs to `wijsmanUIClass ℝ` (`WI`) yet lies outside
`wijsmanNormLacunaryUIClass ℝ sqLacunary` (`WI_{sqLacunary}^norm`). -/
theorem not_wijsmanUI_subset_wijsmanNormLacunaryUI_sqLacunary :
    ¬ (wijsmanUIClass ℝ ⊆ wijsmanNormLacunaryUIClass ℝ sqLacunary) := fun hsub ↦
  not_isWijsmanNormLacunaryUI_sqLacunary_dyadicSpikeSetSeq
    (hsub isWijsmanUniformlyIntegrable_dyadicSpikeSetSeq)

end LacunaryUIComparison

/-! ### 2. Strict separation `WI_θ ⊂ WI_θ^norm` and `WN_θ ⊈ WI_θ` -/

section UnnormalizedSeparation

/-- Unbounded sparse-spike singleton sequence in `TopologicalSpace.NonemptyCloseds ℝ` equal to
`{t}` at `n = powTwoLacunary (t + 1)` (`t ≥ 1`) and `{0}` elsewhere. It belongs to both $WN_\theta$
and $WI_\theta^{\mathrm{norm}}$ for `θ = powTwoLacunary`, yet fails unnormalized $WI_\theta$. -/
noncomputable def unboundedLacunarySpikeSeq (n : ℕ) : TopologicalSpace.NonemptyCloseds ℝ :=
  @dite _ (∃ t : ℕ, 1 ≤ t ∧ n = powTwoLacunary (t + 1)) (Classical.propDecidable _)
    (fun h ↦ TopologicalSpace.NonemptyCloseds.singleton
      (@Nat.find (fun t : ℕ ↦ 1 ≤ t ∧ n = powTwoLacunary (t + 1))
        (fun _ ↦ Classical.propDecidable _) h : ℝ))
    (fun _ ↦ TopologicalSpace.NonemptyCloseds.singleton 0)

/-- Definitional unfolding of `unboundedLacunarySpikeSeq`. -/
lemma unboundedLacunarySpikeSeq_def (n : ℕ) :
    unboundedLacunarySpikeSeq n =
      @dite _ (∃ t : ℕ, 1 ≤ t ∧ n = powTwoLacunary (t + 1)) (Classical.propDecidable _)
        (fun h ↦ TopologicalSpace.NonemptyCloseds.singleton
          (@Nat.find (fun t : ℕ ↦ 1 ≤ t ∧ n = powTwoLacunary (t + 1))
            (fun _ ↦ Classical.propDecidable _) h : ℝ))
        (fun _ ↦ TopologicalSpace.NonemptyCloseds.singleton 0) :=
  rfl

private lemma unboundedLacunarySpikeSeq_at_powTwo {t : ℕ} (ht : 1 ≤ t) :
    unboundedLacunarySpikeSeq (powTwoLacunary (t + 1)) =
      TopologicalSpace.NonemptyCloseds.singleton (t : ℝ) := by
  classical
  have hex : ∃ s : ℕ, 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1) := ⟨t, ht, rfl⟩
  rw [unboundedLacunarySpikeSeq_def]
  have hdite :
      @dite _ (∃ s : ℕ, 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1))
        (Classical.propDecidable _)
        (fun h ↦ TopologicalSpace.NonemptyCloseds.singleton
          (@Nat.find (fun s : ℕ ↦ 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1))
            (fun _ ↦ Classical.propDecidable _) h : ℝ))
        (fun _ ↦ TopologicalSpace.NonemptyCloseds.singleton 0) =
      TopologicalSpace.NonemptyCloseds.singleton
        (@Nat.find (fun s : ℕ ↦ 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1))
          (fun _ ↦ Classical.propDecidable _) hex : ℝ) := by
    split_ifs
    rfl
  rw [hdite]
  have hspec :=
    @Nat.find_spec (fun s : ℕ ↦ 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1))
      (fun _ ↦ Classical.propDecidable _) hex
  have hinj := isLacunarySeq_powTwoLacunary.strictMono.injective hspec.2
  have hfind :
      @Nat.find (fun s : ℕ ↦ 1 ≤ s ∧ powTwoLacunary (t + 1) = powTwoLacunary (s + 1))
        (fun _ ↦ Classical.propDecidable _) hex = t := by
    omega
  rw [hfind]

private lemma unboundedLacunarySpikeSeq_other_in_block {t n : ℕ}
    (hn : n ∈ lacunaryBlock powTwoLacunary t) (hne : n ≠ powTwoLacunary (t + 1)) :
    unboundedLacunarySpikeSeq n = TopologicalSpace.NonemptyCloseds.singleton 0 := by
  classical
  rw [unboundedLacunarySpikeSeq_def]
  split_ifs with h
  · obtain ⟨s, _, hs⟩ := h
    rw [mem_lacunaryBlock, hs] at hn
    have hlt := isLacunarySeq_powTwoLacunary.strictMono.lt_iff_lt.mp hn.1
    have hle := isLacunarySeq_powTwoLacunary.strictMono.le_iff_le.mp hn.2
    have hst : s = t := by omega
    exact False.elim (hne (hs.trans (congrArg (fun k ↦ powTwoLacunary (k + 1)) hst)))
  · rfl

private lemma nat_sq_le_two_pow_succ (t : ℕ) : t ^ 2 ≤ 2 ^ (t + 1) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rcases t with _ | _ | _ | t
    · decide
    · decide
    · decide
    · have h2 : 2 * (t + 3) + 1 ≤ (t + 3) ^ 2 := by nlinarith
      calc (t + 3 + 1) ^ 2 = (t + 3) ^ 2 + (2 * (t + 3) + 1) := by ring
        _ ≤ (t + 3) ^ 2 + (t + 3) ^ 2 := Nat.add_le_add_left h2 _
        _ ≤ 2 ^ (t + 3 + 1) + 2 ^ (t + 3 + 1) := Nat.add_le_add ih ih
        _ = 2 ^ (t + 3 + 1 + 1) := by ring

/-- `unboundedLacunarySpikeSeq` converges to `{0}` in the Wijsman `powTwoLacunary`-lacunary
strong Cesàro sense (hence belongs to both $WN_\theta$ and $WI_\theta^{\mathrm{norm}}$). -/
theorem isWijsmanLacunaryCesaroConv_unboundedLacunarySpikeSeq :
    IsWijsmanLacunaryCesaroConv powTwoLacunary unboundedLacunarySpikeSeq
      (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)) := by
  intro x
  rw [isLacunaryCesaroConv_iff]
  have hupper : Filter.Tendsto (fun t : ℕ ↦ (2 : ℝ) / (t : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 2
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _)) ?_ hupper
  filter_upwards [Filter.eventually_ge_atTop 1] with t ht
  have hmem : powTwoLacunary (t + 1) ∈ lacunaryBlock powTwoLacunary t :=
    mem_lacunaryBlock.mpr ⟨isLacunarySeq_powTwoLacunary.strictMono (Nat.lt_succ_self t), le_rfl⟩
  have hsum_le : ∑ n ∈ lacunaryBlock powTwoLacunary t,
      dist (Metric.infDist x (unboundedLacunarySpikeSeq n : Set ℝ))
        (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) ≤
      (t : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ n ∈ (lacunaryBlock powTwoLacunary t).erase (powTwoLacunary (t + 1)),
        dist (Metric.infDist x (unboundedLacunarySpikeSeq n : Set ℝ))
          (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ)) =
        0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_erase] at hn
      rw [unboundedLacunarySpikeSeq_other_in_block hn.2 hn.1, dist_self]
    rw [hrest, add_zero, unboundedLacunarySpikeSeq_at_powTwo ht]
    simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
      Real.dist_eq]
    calc |(|x - (t : ℝ)| - |x - 0|)|
        ≤ |(x - (t : ℝ)) - (x - 0)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = (t : ℝ) := by
          have heq : (x - (t : ℝ)) - (x - 0) = -(t : ℝ) := by ring
          rw [heq, abs_neg, abs_of_nonneg (Nat.cast_nonneg t)]
  have hstep_eq : (lacunaryStep powTwoLacunary t : ℝ) = (2 : ℝ) ^ t := by
    rw [lacunaryStep_apply, powTwoLacunary_succ]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [powTwoLacunary_succ]
    have hpow : 2 ^ (m + 1 + 1) - 2 ^ (m + 1) = 2 ^ (m + 1) := by
      have h2 : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      rw [h2, Nat.add_sub_cancel]
    rw [hpow]; push_cast; ring
  have hpow_le : (t : ℝ) ^ 2 ≤ (2 : ℝ) ^ (t + 1) := by
    exact_mod_cast nat_sq_le_two_pow_succ t
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  calc (∑ n ∈ lacunaryBlock powTwoLacunary t,
        dist (Metric.infDist x (unboundedLacunarySpikeSeq n : Set ℝ))
          (Metric.infDist x (TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ) : Set ℝ))) /
        (lacunaryStep powTwoLacunary t : ℝ)
      ≤ (t : ℝ) / (2 : ℝ) ^ t := by
        rw [hstep_eq]; exact div_le_div_of_nonneg_right hsum_le h2t_pos.le
    _ ≤ (2 : ℝ) / (t : ℝ) := by
        rw [div_le_div_iff₀ h2t_pos ht_pos]
        have h2pow : (2 : ℝ) ^ (t + 1) = 2 * (2 : ℝ) ^ t := by ring
        linarith [hpow_le]

/-- `unboundedLacunarySpikeSeq` belongs to the block-length-normalized class
$WI_{\theta}^{\mathrm{norm}}$ for `θ = powTwoLacunary`. -/
theorem isWijsmanNormLacunaryUI_unboundedLacunarySpikeSeq :
    IsWijsmanNormLacunaryUI powTwoLacunary unboundedLacunarySpikeSeq :=
  isWijsmanLacunaryCesaroConv_unboundedLacunarySpikeSeq.isWijsmanNormLacunaryUI
    isLacunarySeq_powTwoLacunary

/-- `unboundedLacunarySpikeSeq` fails literal unnormalized Wijsman $\theta$-lacunary uniform
integrability (`WI_θ`) for `θ = powTwoLacunary`. -/
theorem not_isWijsmanLacunaryUI_unboundedLacunarySpikeSeq :
    ¬ IsWijsmanLacunaryUI powTwoLacunary unboundedLacunarySpikeSeq := by
  intro hui
  obtain ⟨M₀, hM₀⟩ := isLacunaryUniformlyIntegrable_iff_forall_pos.mp (hui 0) (1 / 2) (by norm_num)
  let t : ℕ := max 1 (⌈M₀⌉₊ + 1)
  have ht1 : 1 ≤ t := le_max_left 1 (⌈M₀⌉₊ + 1)
  have htM : M₀ ≤ (t : ℝ) :=
    (Nat.le_ceil M₀).trans (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 1 _)))
  have hval : ‖Metric.infDist (0 : ℝ)
      (unboundedLacunarySpikeSeq (powTwoLacunary (t + 1)) : Set ℝ)‖ = (t : ℝ) := by
    rw [unboundedLacunarySpikeSeq_at_powTwo ht1]
    simp only [TopologicalSpace.NonemptyCloseds.coe_singleton, Metric.infDist_singleton,
      Real.dist_eq, zero_sub, abs_neg, Real.norm_eq_abs, abs_abs]
    exact abs_of_nonneg (Nat.cast_nonneg t)
  have hmem : powTwoLacunary (t + 1) ∈ (lacunaryBlock powTwoLacunary t).filter (fun k ↦
      (t : ℝ) ≤ ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖) := by
    rw [Finset.mem_filter, mem_lacunaryBlock]
    refine ⟨⟨isLacunarySeq_powTwoLacunary.strictMono (Nat.lt_succ_self t), le_rfl⟩, ?_⟩
    rw [hval]
  have hsingle : (t : ℝ) ≤ ∑ k ∈ (lacunaryBlock powTwoLacunary t).filter (fun k ↦
      (t : ℝ) ≤ ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖),
      ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖ := by
    calc (t : ℝ)
        = ‖Metric.infDist (0 : ℝ)
            (unboundedLacunarySpikeSeq (powTwoLacunary (t + 1)) : Set ℝ)‖ := hval.symm
      _ ≤ ∑ k ∈ (lacunaryBlock powTwoLacunary t).filter (fun k ↦
            (t : ℝ) ≤ ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖),
            ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖ :=
          Finset.single_le_sum
            (f := fun k ↦ ‖Metric.infDist (0 : ℝ) (unboundedLacunarySpikeSeq k : Set ℝ)‖)
            (fun _ _ ↦ norm_nonneg _) hmem
  have hbound := hM₀ (t : ℝ) htM t
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  linarith

/-- Failure of $WN_\theta \subseteq WI_\theta$ under literal unnormalized $WI_\theta$ on
$\mathbb{R}$ for `θ = powTwoLacunary`. -/
theorem not_wijsmanLacunaryCesaroClass_subset_uiClass :
    ¬ (wijsmanLacunaryCesaroClass ℝ powTwoLacunary ⊆
      wijsmanLacunaryUIClass ℝ powTwoLacunary) := fun hsub ↦
  not_isWijsmanLacunaryUI_unboundedLacunarySpikeSeq
    (hsub ⟨TopologicalSpace.NonemptyCloseds.singleton 0,
      isWijsmanLacunaryCesaroConv_unboundedLacunarySpikeSeq⟩)

/-- Strict inclusion $WI_\theta \subsetneq WI_\theta^{\mathrm{norm}}$ on $\mathbb{R}$ for
`θ = powTwoLacunary`. -/
theorem wijsmanLacunaryUIClass_ssubset_normUIClass :
    wijsmanLacunaryUIClass ℝ powTwoLacunary ⊂ wijsmanNormLacunaryUIClass ℝ powTwoLacunary :=
  ⟨wijsmanLacunaryUIClass_subset_normUIClass ℝ isLacunarySeq_powTwoLacunary, fun hsub ↦
    not_isWijsmanLacunaryUI_unboundedLacunarySpikeSeq
      (hsub isWijsmanNormLacunaryUI_unboundedLacunarySpikeSeq)⟩

end UnnormalizedSeparation

/-! ### 3. Discrete-space counterexample and concrete intended-domain witness -/

section DiscreteCounterexample

/-- On the discrete two-point Euclidean space `TwoPointReal` ($\{0, 1\} \subseteq \mathbb{R}$),
every point-to-set distance difference belongs to $\{0, 1\}$, so
$WS_\theta^f \subseteq WN_\theta^f$ holds unconditionally for every `θ : ℕ → ℕ` and every
`f : ℝ≥0 → ℝ≥0`. -/
theorem wijsmanLacunaryModulusStatClass_subset_cesaroClass_twoPointReal (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) :
    wijsmanLacunaryModulusStatClass TwoPointReal θ f ⊆
      wijsmanLacunaryModulusCesaroClass TwoPointReal θ f := by
  classical
  rintro A ⟨L, hL⟩
  refine ⟨L, fun x ↦ ?_⟩
  rw [isLacunaryModulusCesaroConv_iff]
  have hden := hasLacunaryModulusDensity_iff.mp (hL x (1 / 2) (by norm_num))
  have hsum : ∀ t : ℕ, ∑ k ∈ lacunaryBlock θ t,
      Real.toNNReal (dist (Metric.infDist x (A k : Set TwoPointReal))
        (Metric.infDist x (L : Set TwoPointReal))) =
      (({k : ℕ | (1 / 2 : ℝ) < dist (Metric.infDist x (A k : Set TwoPointReal))
        (Metric.infDist x (L : Set TwoPointReal))} ∩ ↑(lacunaryBlock θ t)).ncard : ℝ≥0) := by
    intro t
    let P : ℕ → Prop := fun k ↦ (1 / 2 : ℝ) < dist (Metric.infDist x (A k : Set TwoPointReal))
      (Metric.infDist x (L : Set TwoPointReal))
    have hterm : ∀ k : ℕ, Real.toNNReal (dist (Metric.infDist x (A k : Set TwoPointReal))
        (Metric.infDist x (L : Set TwoPointReal))) = if P k then (1 : ℝ≥0) else 0 := fun k ↦ by
      have habs : dist (Metric.infDist x (A k : Set TwoPointReal))
          (Metric.infDist x (L : Set TwoPointReal)) =
          |Metric.infDist x (A k : Set TwoPointReal) -
            Metric.infDist x (L : Set TwoPointReal)| := Real.dist_eq _ _
      rcases abs_infDist_sub_infDist_twoPointReal_eq_zero_or_one (A k) L x with h0 | h1
      · have hval : dist (Metric.infDist x (A k : Set TwoPointReal))
            (Metric.infDist x (L : Set TwoPointReal)) = 0 := habs.trans h0
        have hnot : ¬ P k := by dsimp only [P]; rw [hval]; norm_num
        trans (0 : ℝ≥0)
        · rw [hval, Real.toNNReal_zero]
        · exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
      · have hval : dist (Metric.infDist x (A k : Set TwoPointReal))
            (Metric.infDist x (L : Set TwoPointReal)) = 1 := habs.trans h1
        have hpos : P k := by dsimp only [P]; rw [hval]; norm_num
        trans (1 : ℝ≥0)
        · rw [hval, Real.toNNReal_one]
        · exact (ite_eq_left_iff.mpr fun h ↦ absurd hpos h).symm
    have hinter : {k : ℕ | P k} ∩ (lacunaryBlock θ t : Set ℕ) =
        (((lacunaryBlock θ t).filter P : Finset ℕ) : Set ℕ) := by
      rw [Finset.coe_filter]; ext k; simp [mem_lacunaryBlock]; tauto
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), Finset.sum_ite, Finset.sum_const,
      Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one, ← Set.ncard_coe_finset, ← hinter]
  exact hden.congr fun t ↦ by rw [hsum t]

/-- On `TwoPointReal`, $WS_\theta^f \cap WI_\theta \subseteq WN_\theta^f$ holds unconditionally
for every `θ : ℕ → ℕ` and every `f : ℝ≥0 → ℝ≥0`. -/
theorem wijsmanLacunaryModulusStatClass_inter_ui_subset_twoPointReal (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) :
    wijsmanLacunaryModulusStatClass TwoPointReal θ f ∩ wijsmanLacunaryUIClass TwoPointReal θ ⊆
      wijsmanLacunaryModulusCesaroClass TwoPointReal θ f :=
  Set.inter_subset_left.trans (wijsmanLacunaryModulusStatClass_subset_cesaroClass_twoPointReal θ f)

/-- On `TwoPointReal`, $WS_\theta^f \cap WI_\theta^{\mathrm{norm}} \subseteq WN_\theta^f$ holds
unconditionally for every `θ : ℕ → ℕ` and every `f : ℝ≥0 → ℝ≥0`. -/
theorem wijsmanLacunaryModulusStatClass_inter_normUI_subset_twoPointReal (θ : ℕ → ℕ)
    (f : ℝ≥0 → ℝ≥0) :
    wijsmanLacunaryModulusStatClass TwoPointReal θ f ∩
        wijsmanNormLacunaryUIClass TwoPointReal θ ⊆
      wijsmanLacunaryModulusCesaroClass TwoPointReal θ f :=
  Set.inter_subset_left.trans (wijsmanLacunaryModulusStatClass_subset_cesaroClass_twoPointReal θ f)

/-- Counterexample showing why a non-isolated point hypothesis is necessary in the lacunary
Tauberian converse: on `TwoPointReal`, `θ = powTwoLacunary` is lacunary and
`f = Filter.logOneAddModulus` is an unbounded modulus function satisfying
$WS_\theta^f \cap WI_\theta \subseteq WN_\theta^f$ and
$WS_\theta^f \cap WI_\theta^{\mathrm{norm}} \subseteq WN_\theta^f$, yet `f` is not
$\theta$-compatible. -/
theorem counterexample_twoPointReal_lacunary_inter_subset_cesaro :
    IsLacunarySeq powTwoLacunary ∧
      Filter.IsUnboundedModulus Filter.logOneAddModulus ∧
      (wijsmanLacunaryModulusStatClass TwoPointReal powTwoLacunary Filter.logOneAddModulus ∩
          wijsmanLacunaryUIClass TwoPointReal powTwoLacunary ⊆
        wijsmanLacunaryModulusCesaroClass TwoPointReal powTwoLacunary Filter.logOneAddModulus) ∧
      (wijsmanLacunaryModulusStatClass TwoPointReal powTwoLacunary Filter.logOneAddModulus ∩
          wijsmanNormLacunaryUIClass TwoPointReal powTwoLacunary ⊆
        wijsmanLacunaryModulusCesaroClass TwoPointReal powTwoLacunary Filter.logOneAddModulus) ∧
      ¬ IsLacunaryCompatibleModulus powTwoLacunary Filter.logOneAddModulus :=
  ⟨isLacunarySeq_powTwoLacunary, Filter.isUnboundedModulus_logOneAddModulus,
   wijsmanLacunaryModulusStatClass_inter_ui_subset_twoPointReal _ _,
   wijsmanLacunaryModulusStatClass_inter_normUI_subset_twoPointReal _ _,
   not_isLacunaryCompatibleModulus_logOneAddModulus isLacunarySeq_powTwoLacunary⟩

end DiscreteCounterexample

section IntendedDomainWitness

/-- Concrete joint intended-domain witness on `ℝ` for `θ = powTwoLacunary` and
`f = Filter.rpowModulus (1 / 2)`: a non-classically-Wijsman-convergent two-point singleton sequence
lying simultaneously in $WN_\theta^f$, $WS_\theta^f$, $WI_\theta$, and
$WI_\theta^{\mathrm{norm}}$. -/
theorem powTwoLacunary_rpow_half_witness_real :
    ∃ A : ℕ → TopologicalSpace.NonemptyCloseds ℝ,
      ∃ L : TopologicalSpace.NonemptyCloseds ℝ,
        IsLacunarySeq powTwoLacunary ∧
          IsLacunaryCompatibleModulus powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ)) ∧
          IsWijsmanLacunaryModulusCesaroConv powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ)) A L ∧
          IsWijsmanLacunaryModulusStatConv powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ)) A L ∧
          IsWijsmanLacunaryUI powTwoLacunary A ∧
          IsWijsmanNormLacunaryUI powTwoLacunary A ∧
          ¬ IsWijsmanConv A L := by
  classical
  let S : Set ℕ := Set.range (fun k : ℕ ↦ powTwoLacunary (k + 1))
  let A : ℕ → TopologicalSpace.NonemptyCloseds ℝ := twoPointSetSeq (0 : ℝ) 1 S
  let L : TopologicalSpace.NonemptyCloseds ℝ := TopologicalSpace.NonemptyCloseds.singleton (0 : ℝ)
  have hθ : IsLacunarySeq powTwoLacunary := isLacunarySeq_powTwoLacunary
  have hf : IsLacunaryCompatibleModulus powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ)) :=
    isLacunaryCompatibleModulus_rpowModulus hθ ⟨by norm_num, by norm_num⟩
  have hces_id : IsWijsmanLacunaryCesaroConv powTwoLacunary A L := by
    intro x
    rw [isLacunaryCesaroConv_iff]
    let d : ℝ := |dist x 1 - dist x 0|
    have hupper : Filter.Tendsto (fun t : ℕ ↦ d / (lacunaryStep powTwoLacunary t : ℝ))
        Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hθ.tendsto_step_coe
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _)) ?_ hupper
    refine Filter.Eventually.of_forall fun t ↦ ?_
    have hmem : powTwoLacunary (t + 1) ∈ lacunaryBlock powTwoLacunary t :=
      mem_lacunaryBlock.mpr ⟨hθ.strictMono (Nat.lt_succ_self t), le_rfl⟩
    have hsum_eq : ∑ k ∈ lacunaryBlock powTwoLacunary t,
        dist (Metric.infDist x (A k : Set ℝ)) (Metric.infDist x (L : Set ℝ)) = d := by
      rw [← Finset.add_sum_erase _ _ hmem]
      have hfirst : dist (Metric.infDist x (A (powTwoLacunary (t + 1)) : Set ℝ))
          (Metric.infDist x (L : Set ℝ)) = d := by
        rw [Real.dist_eq]
        exact abs_infDist_twoPointSetSeq_sub_of_mem x (k := powTwoLacunary (t + 1)) ⟨t, rfl⟩
      have hrest : ∑ k ∈ (lacunaryBlock powTwoLacunary t).erase (powTwoLacunary (t + 1)),
          dist (Metric.infDist x (A k : Set ℝ)) (Metric.infDist x (L : Set ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_erase, mem_lacunaryBlock] at hk
        have hnotS : k ∉ S := by
          rintro ⟨m, rfl⟩
          have hlt := hθ.strictMono.lt_iff_lt.mp hk.2.1
          have hle := hθ.strictMono.le_iff_le.mp hk.2.2
          have hmt : m = t := by omega
          exact hk.1 (congrArg (fun j ↦ powTwoLacunary (j + 1)) hmt)
        rw [Real.dist_eq]
        exact abs_infDist_twoPointSetSeq_sub_of_notMem x hnotS
      rw [hfirst, hrest, add_zero]
    rw [hsum_eq]
  have hces_mod : IsWijsmanLacunaryModulusCesaroConv powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ))
      A L :=
    (hf.isWijsmanLacunaryModulusCesaroConv_iff hθ).mpr hces_id
  have hstat_mod : IsWijsmanLacunaryModulusStatConv powTwoLacunary (Filter.rpowModulus (1 / 2 : ℝ))
      A L :=
    hces_mod.isWijsmanLacunaryModulusStatConv hf.isModulusFunction
  have hbdd : IsWijsmanBounded A := by
    intro x
    refine ⟨max (dist x 0) (dist x 1), fun n _ ↦ ?_⟩
    by_cases hn : n ∈ S
    · simp only [A, twoPointSetSeq_of_mem hn, TopologicalSpace.NonemptyCloseds.coe_singleton,
        Metric.infDist_singleton]
      exact le_max_right _ _
    · simp only [A, twoPointSetSeq_of_notMem hn, TopologicalSpace.NonemptyCloseds.coe_singleton,
        Metric.infDist_singleton]
      exact le_max_left _ _
  have hnot_conv : ¬ IsWijsmanConv A L := by
    intro hconv
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv.eventually_abs_infDist_sub_lt (0 : ℝ)
      (by norm_num : (0 : ℝ) < 1 / 2))
    have hge : N ≤ powTwoLacunary (N + 1) := hθ.strictMono.id_le (N + 1) |>.trans' (Nat.le_succ N)
    have hlt := hN (powTwoLacunary (N + 1)) hge
    have h1 : |Metric.infDist (0 : ℝ) (A (powTwoLacunary (N + 1)) : Set ℝ) -
        Metric.infDist (0 : ℝ) (L : Set ℝ)| = 1 := by
      have hval := abs_infDist_twoPointSetSeq_sub_self_of_mem (p := (0 : ℝ)) (q := (1 : ℝ))
        (S := S) (k := powTwoLacunary (N + 1)) ⟨N, rfl⟩
      simpa [A, L, Real.dist_eq] using hval
    linarith
  exact ⟨A, L, hθ, hf, hces_mod, hstat_mod, hbdd.isWijsmanLacunaryUI,
    hbdd.isWijsmanNormLacunaryUI hθ, hnot_conv⟩

end IntendedDomainWitness

end Papers.arxiv_2307_02221
