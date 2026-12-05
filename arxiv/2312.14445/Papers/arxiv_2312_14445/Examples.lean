module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14445.ContinuityCriteria
public import Papers.arxiv_2312_14445.Duality
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Examples on Continuity from Below, Martingale Measures, and Supermartingale Decomposition

This module formalizes Example 2 and Remarks 7.4–7.5 from Section 7 of
Bender–Ferrando–Gajewski–Gonzalez (*Superhedging Supermartingales*, `arXiv:2312.14445`) under
standard Lean axioms.

## Main declarations

* Example 2: `ex2TrajPos`, `ex2TrajNeg`, `ex2Space`,
  node classification (`ex2Space_isUpDownNode_zero`, `ex2Space_isTypeIIArbitrageNode_pos_one`,
  `ex2Space_isFlatNode_pos_ge_two`, `ex2Space_isFlatNode_neg_ge_one`), part (a)
  (`ex2Space_isTrajComplete`, `ex2Space_conditionH2`, `ex2Space_assumptionLAE`,
  `ex2Space_isNullSet_pos`, `ex2Space_overlineI0_neg_eq_one`, `ex2Space_no_martingale_measure`,
  `ex2Space_coord_martingale`), part (b) (`ex2Payoff`, `ex2Process`, `ex2Process_isSubmartingale`,
  `ex2Process_isSupermartingale`, `ex2Process_isMartingale`, `ex2Space_overlineI0_tail_neg_eq_one`,
  `ex2Process_no_zero_delta_decomp`), and part (c) (`ex2Payoff_overlineSigma0_eq_zero`,
  `ex2Payoff_overlineI0_eq_half`).
* Remark 7.4: `IsMartingaleMeasure`, `rem74S0`, `rem74SMinus`, `rem74Space`,
  `rem74Space_assumptionLAE`, `rem74Space_overlineI0_zero_eq_one`,
  `rem74Space_overlineI0_minus_eq_half`, `rem74Space_dirac_is_martingale_measure`,
  `rem74Space_unique_martingale_measure`.
* Remark 7.5: `rem75TrajPos`, `rem75Lim`, `rem75Space`,
  `rem75Space_not_isTrajComplete`, `rem75Space_conditionH4`, `rem75Space_conditionH5`,
  `rem75Space_assumptionLAE`, `rem75Space_isNullSet_pos`, `rem75Space_overlineI0_neg_eq_one`,
  `rem75Space_no_martingale_measure`, `mem_trajCompletion_rem75Space_iff`,
  `rem75Completion_not_isNullSet_lim`, `rem75Completion_infinite_martingale_measures`,
  `rem75Completion_martingale_measure_pos_lim`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_14445

open PaperLib.ProbabilityTheory.Superhedging Filter Set MeasureTheory
open scoped BigOperators

/-! ### Shared private helpers -/

private lemma isTrajComplete_of_const_after {𝒮 : TrajectorySpace} {k : ℕ}
    (hconst : ∀ S ∈ 𝒮, ∀ i ≥ k, S i = S k) : IsTrajComplete 𝒮 := by
  rw [isTrajComplete_def]; intro seq hcons
  have heq : diagLimit seq = seq k := by
    ext i; by_cases hik : i ≤ k
    · exact diagLimit_eq_of_le hcons hik
    · have hki : k ≤ i := Nat.le_of_not_ge hik
      rw [diagLimit_apply]
      exact (hconst (seq i) (hcons.1 i) i hki).trans <|
        (diagLimit_eq_of_le hcons hki).symm.trans <|
          (diagLimit_apply seq k).trans (hconst (seq k) (hcons.1 k) i hki).symm
  exact heq ▸ hcons.1 k

private lemma inv_sq_le_eps {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 / ((k + 1 : ℝ) ^ 2) ≤ ε := by
  refine ⟨Nat.ceil ε⁻¹, ?_⟩
  have h1 : ε⁻¹ ≤ ((Nat.ceil ε⁻¹ : ℝ) + 1) ^ 2 := by
    have h0 := Nat.le_ceil ε⁻¹
    nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.ceil ε⁻¹)]
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = ε * ε⁻¹ := (mul_inv_cancel₀ hε.ne').symm
    _ ≤ ε * (((Nat.ceil ε⁻¹ : ℝ) + 1) ^ 2) := mul_le_mul_of_nonneg_left h1 hε.le

private lemma overlineI0_le_of_static_portfolio {𝒮 : TrajectorySpace}
    {f : (ℕ → ℝ) → EReal} {V0 h0 : ℝ} (hV0 : 0 ≤ V0)
    (hnn : ∀ T ∈ 𝒮, 0 ≤ V0 + h0 * delta T 0)
    (hdom : ∀ T ∈ 𝒮, f T ≤ ((V0 + h0 * delta T 0 : ℝ) : EReal)) :
    overlineI0 𝒮 f ≤ (V0 : EReal) := by
  let V : ℕ → ℝ := fun m ↦ if m = 0 then V0 else 0
  let H : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m i _ ↦ if m = 0 ∧ i = 0 then h0 else 0
  have hval : ∀ T n, 1 ≤ n → portfolioVal V0 (H 0) 0 n T = V0 + h0 * delta T 0 := fun T n hn ↦ by
    rw [portfolioVal_def, Finset.sum_eq_single 0]
    · simp [H]
    · intro i _ hi0; simp [H, hi0]
    · intro h0_not; exact absurd (Finset.mem_Ico.mpr ⟨Nat.zero_le 0, hn⟩) h0_not
  have hnp : ∀ m, IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (V m) (H m) := fun m ↦ by
    refine ⟨fun _ _ _ _ _ _ _ ↦ rfl, by dsimp [V]; split_ifs <;> linarith, fun n _ T hT ↦ ?_⟩
    rw [condSpace_zero_const] at hT
    by_cases hm : m = 0
    · subst hm; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa [V] using hV0
      · simpa [V, hval T n hn] using hnn T hT
    · have hH0 : H m = fun _ _ ↦ 0 := by ext i U; simp [H, hm]
      simp [V, hm, hH0]
  have hcov : ∀ T ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0,
      f T ≤ nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) 0 T) := fun T hT ↦ by
    rw [condSpace_zero_const] at hT
    have hev : (fun n ↦ (portfolioVal (V 0) (H 0) 0 n T : EReal)) =ᶠ[atTop]
        fun _ ↦ ((V0 + h0 * delta T 0 : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn; simp [V, hval T n hn]
    have hlim : liminfPortfolio (V 0) (H 0) 0 T = ((V0 + h0 * delta T 0 : ℝ) : EReal) := by
      rw [liminfPortfolio_def, liminf_congr hev, liminf_const]
    exact (hdom T hT).trans (hlim ▸ le_nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) 0 T) 0)
  rw [overlineI0_def]
  refine (overlineI_le_of_cover hnp hcov).trans ?_
  have hfun : (fun m ↦ (V m : EReal)) = fun m ↦ if m = 0 then (V0 : EReal) else 0 := by
    ext m; dsimp [V]; split_ifs <;> simp
  rw [hfun, nonnegSeries_single 0 (EReal.coe_nonneg.mpr hV0)]

private lemma aggregated_step_zero_of_cover {𝒮 : TrajectorySpace} {S0 : ℕ → ℝ}
    (hS0 : S0 ∈ 𝒮) (hud : IsUpDownNode 𝒮 S0 0)
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 (fun _ ↦ 𝒮.s0) 0 (V m) (H m))
    (hfin : nonnegSeries (fun m ↦ (V m : EReal)) ≠ ⊤) :
    ∃ Vtot Htot : ℝ,
      nonnegSeries (fun m ↦ (V m : EReal)) = (Vtot : EReal) ∧
      (∀ T ∈ 𝒮, 0 ≤ Vtot + Htot * delta T 0) ∧
      (∀ T ∈ 𝒮, (∀ k ≥ 1, delta T k = 0) →
        nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) 0 T) =
          ((Vtot + Htot * delta T 0 : ℝ) : EReal)) := by
  have hV_nn : ∀ m, 0 ≤ V m := fun m ↦ (hnp m).2.1
  have hV_sum : Summable V := (nonnegSeries_lt_top_iff hV_nn).mp (lt_top_iff_ne_top.mpr hfin)
  have hS0_c : S0 ∈ condSpace 𝒮 (fun _ ↦ 𝒮.s0) 0 := by rwa [condSpace_zero_const]
  have hH_sum : Summable (fun m ↦ H m 0 S0) :=
    summable_portfolio_coord hnp hV_sum le_rfl hS0_c hud (fun _ _ h ↦ absurd h (by omega))
  have hval1 : ∀ m, ∀ T ∈ 𝒮, portfolioVal (V m) (H m) 0 1 T = V m + H m 0 S0 * delta T 0 := by
    intro m T hT
    have hH_eq : H m 0 T = H m 0 S0 :=
      (hnp m).1 0 le_rfl T (by rwa [condSpace_zero_const]) S0 hS0_c fun i hi ↦ by
        rw [Nat.eq_zero_of_le_zero hi, 𝒮.eval_zero hT, 𝒮.eval_zero hS0]
    rw [portfolioVal_succ (V m) (H m) (le_rfl : 0 ≤ 0) T, portfolioVal_self, hH_eq]
  have hterm_nn : ∀ T ∈ 𝒮, ∀ m, 0 ≤ V m + H m 0 S0 * delta T 0 := fun T hT m ↦ by
    rw [← hval1 m T hT]
    exact (hnp m).2.2 1 (Nat.zero_le 1) T (by rwa [condSpace_zero_const])
  refine ⟨∑' m, V m, ∑' m, H m 0 S0, nonnegSeries_coe_eq_tsum hV_nn hV_sum, fun T hT ↦ ?_,
    fun T hT hflat ↦ ?_⟩
  · rw [← tsum_mul_right, ← hV_sum.tsum_add (hH_sum.mul_right _)]
    exact tsum_nonneg (hterm_nn T hT)
  · have hlim : ∀ m, liminfPortfolio (V m) (H m) 0 T =
        ((V m + H m 0 S0 * delta T 0 : ℝ) : EReal) := fun m ↦ by
      have hev : (fun n ↦ (portfolioVal (V m) (H m) 0 n T : EReal)) =ᶠ[atTop]
          fun _ ↦ ((V m + H m 0 S0 * delta T 0 : ℝ) : EReal) := by
        filter_upwards [eventually_ge_atTop 1] with n hn; congr 1
        rw [portfolioVal_split (V m) (H m) (Nat.zero_le 1) hn T, hval1 m T hT, portfolioVal_def,
          Finset.sum_eq_zero fun i hi ↦ by rw [hflat i (Finset.mem_Ico.mp hi).1, mul_zero],
          add_zero]
      rw [liminfPortfolio_def, liminf_congr hev, liminf_const]
    simp_rw [hlim]
    rw [nonnegSeries_coe_eq_tsum (hterm_nn T hT) (hV_sum.add (hH_sum.mul_right _)),
      hV_sum.tsum_add (hH_sum.mul_right _), tsum_mul_right]

private lemma overlineI0_ge_half_of_opposite_steps {𝒮 : TrajectorySpace}
    {S0 T1 T2 : ℕ → ℝ} {f : (ℕ → ℝ) → EReal}
    (hS0 : S0 ∈ 𝒮) (hud : IsUpDownNode 𝒮 S0 0) (hT1 : T1 ∈ 𝒮) (hT2 : T2 ∈ 𝒮)
    (hflat : ∀ k ≥ 1, delta T1 k = 0) (hopp : delta T1 0 + delta T2 0 = 0)
    (hf1 : (1 : EReal) ≤ f T1) :
    ((1 / 2 : ℝ) : EReal) ≤ overlineI0 𝒮 f := by
  rw [overlineI0_def, overlineI_def]; refine le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  by_cases htop : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨Vtot, Htot, hVeq, hnn, hflat_eq⟩ := aggregated_step_zero_of_cover hS0 hud hnp htop
    rw [hVeq, EReal.coe_le_coe_iff]
    have h2 := hnn T2 hT2
    have h1 := hf1.trans (hcov T1 (by rwa [condSpace_zero_const]))
    rw [hflat_eq T1 hT1 hflat] at h1
    change ((1 : ℝ) : EReal) ≤ _ at h1; rw [EReal.coe_le_coe_iff] at h1
    have hcancel : Htot * delta T1 0 + Htot * delta T2 0 = 0 := by rw [← mul_add, hopp, mul_zero]
    linarith

private lemma martingale_null_on_branches {𝒮 : TrajectorySpace}
    (μ : @Measure 𝒮.carrier ⊤) (hprob : @IsProbabilityMeasure 𝒮.carrier ⊤ μ)
    (hb : ∀ (S : 𝒮.carrier) (k : ℕ), ‖S.1 k‖ ≤ 3)
    (h01 : (∫ S, S.1 1 ∂μ) = (∫ S, S.1 0 ∂μ))
    (h12 : (∫ S in {S : 𝒮.carrier | S.1 1 = 2}, S.1 2 ∂μ) =
      ∫ S in {S : 𝒮.carrier | S.1 1 = 2}, S.1 1 ∂μ)
    (hposA : ∀ S ∈ ({S : 𝒮.carrier | S.1 1 = 2} : Set 𝒮.carrier), 0 < S.1 2 - S.1 1)
    (hnnAc : ∀ S ∈ ({S : 𝒮.carrier | S.1 1 = 2} : Set 𝒮.carrier)ᶜ, 0 ≤ S.1 0 - S.1 1) :
    μ {S : 𝒮.carrier | S.1 1 = 2} = 0 ∧
      μ (Function.support (fun S : 𝒮.carrier ↦ S.1 0 - S.1 1) ∩
        ({S : 𝒮.carrier | S.1 1 = 2} : Set 𝒮.carrier)ᶜ) = 0 := by
  let _ : MeasurableSpace 𝒮.carrier := ⊤
  let A : Set 𝒮.carrier := {S : 𝒮.carrier | S.1 1 = 2}
  have mkInt : ∀ (f : 𝒮.carrier → ℝ) (C : ℝ), (∀ x, ‖f x‖ ≤ C) → Integrable f μ := fun f C hC ↦
    ⟨(show Measurable f from fun _ _ ↦ trivial).stronglyMeasurable.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (Filter.Eventually.of_forall hC)⟩
  have nullOfZero : ∀ (s : Set 𝒮.carrier) (f : 𝒮.carrier → ℝ) (C : ℝ),
      (∀ x, ‖f x‖ ≤ C) → (∀ x ∈ s, 0 ≤ f x) → (∫ x in s, f x ∂μ = 0) →
      μ (Function.support f ∩ s) = 0 := fun s f C hC hnn hz ↦ by
    have hf_nn : 0 ≤ᵐ[μ.restrict s] f := by
      rw [Filter.EventuallyLE, ae_restrict_iff' (by trivial : MeasurableSet s)]
      exact Filter.Eventually.of_forall hnn
    have hnot : ¬ (0 < μ (Function.support f ∩ s)) := by
      rw [← setIntegral_pos_iff_support_of_nonneg_ae hf_nn (mkInt f C hC).integrableOn, hz]
      exact lt_irrefl 0
    exact nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
  have hint_c : ∀ k, Integrable (fun S : 𝒮.carrier ↦ S.1 k) μ := fun k ↦ mkInt _ 3 (fun S ↦ hb S k)
  have hb_diff : ∀ j k (S : 𝒮.carrier), ‖S.1 j - S.1 k‖ ≤ 6 := fun j k S ↦
    (norm_sub_le _ _).trans (by linarith [hb S j, hb S k])
  have hμA : μ A = 0 := by
    have hsub0 : ∫ S in A, (S.1 2 - S.1 1) ∂μ = 0 := by
      rw [integral_sub (hint_c 2).integrableOn (hint_c 1).integrableOn, h12, sub_self]
    have hsupp : Function.support (fun S : 𝒮.carrier ↦ S.1 2 - S.1 1) ∩ A = A :=
      Set.inter_eq_right.mpr fun S hSA ↦ (hposA S hSA).ne'
    rw [← hsupp]
    exact nullOfZero A _ 6 (hb_diff 2 1) (fun S hSA ↦ (hposA S hSA).le) hsub0
  have hsub_compl : ∫ S in Aᶜ, (S.1 0 - S.1 1) ∂μ = 0 := by
    have hsplit := integral_add_compl (f := fun S : 𝒮.carrier ↦ S.1 0 - S.1 1)
      (by trivial : MeasurableSet A) (mkInt _ 6 (hb_diff 0 1))
    rw [setIntegral_measure_zero _ hμA, zero_add,
      integral_sub (hint_c 0) (hint_c 1), h01, sub_self] at hsplit
    exact hsplit
  exact ⟨hμA, nullOfZero Aᶜ _ 6 (hb_diff 0 1) hnnAc hsub_compl⟩

private lemma measure_support_inter_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {f : α → ℝ} (hint : Integrable f μ)
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hz : ∫ x in s, f x ∂μ = 0) :
    μ (Function.support f ∩ s) = 0 := by
  have hf_nn : 0 ≤ᵐ[μ.restrict s] f := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hs]
    exact Filter.Eventually.of_forall hnn
  have hnot : ¬ (0 < μ (Function.support f ∩ s)) := by
    rw [← setIntegral_pos_iff_support_of_nonneg_ae hf_nn hint.integrableOn, hz]
    exact lt_irrefl 0
  exact nonpos_iff_eq_zero.mp (le_of_not_gt hnot)

/-- A probability measure `μ` on `(𝒮.carrier, ⊤)` is a martingale measure for the coordinate
process if each coordinate `S ↦ S j` is `μ`-integrable and `∫_A S (j + 1) dμ = ∫_A S j dμ` holds
for every `j : ℕ` and every `j`-history-determined set `A ⊆ 𝒮.carrier`. -/
def IsMartingaleMeasure (𝒮 : TrajectorySpace) (μ : @Measure 𝒮.carrier ⊤) : Prop :=
  let _ : MeasurableSpace 𝒮.carrier := ⊤
  IsProbabilityMeasure μ ∧
    (∀ j : ℕ, Integrable (fun S : 𝒮.carrier ↦ S.1 j) μ) ∧
    ∀ (j : ℕ) (A : Set 𝒮.carrier),
      (∀ S T : 𝒮.carrier, (∀ k ≤ j, S.1 k = T.1 k) → (S ∈ A ↔ T ∈ A)) →
      (∫ S in A, S.1 (j + 1) ∂μ) = ∫ S in A, S.1 j ∂μ

lemma isMartingaleMeasure_def (𝒮 : TrajectorySpace) (μ : @Measure 𝒮.carrier ⊤) :
    IsMartingaleMeasure 𝒮 μ ↔
      let _ : MeasurableSpace 𝒮.carrier := ⊤
      IsProbabilityMeasure μ ∧
        (∀ j : ℕ, Integrable (fun S : 𝒮.carrier ↦ S.1 j) μ) ∧
        ∀ (j : ℕ) (A : Set 𝒮.carrier),
          (∀ S T : 𝒮.carrier, (∀ k ≤ j, S.1 k = T.1 k) → (S ∈ A ↔ T ∈ A)) →
          (∫ S in A, S.1 (j + 1) ∂μ) = ∫ S in A, S.1 j ∂μ := Iff.rfl

/-! ### Example 2 (`exmp:no_martingale_measure`) -/

/-- Upper-branch trajectory `S^{+, n + 1}` of Example 2: `1` at time `0`, `2` at time `1`, and
`2 + 1 / (n + 1)` from time `2` onward. -/
noncomputable def ex2TrajPos (n : ℕ) : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 2 + 1 / (n + 1 : ℝ)

lemma ex2TrajPos_def (n : ℕ) :
    ex2TrajPos n = fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 2 + 1 / (n + 1 : ℝ) := by
  rfl
@[simp] lemma ex2TrajPos_zero (n : ℕ) : ex2TrajPos n 0 = 1 := by rfl
@[simp] lemma ex2TrajPos_one (n : ℕ) : ex2TrajPos n 1 = 2 := by rfl
@[simp] lemma ex2TrajPos_add_two (n k : ℕ) :
    ex2TrajPos n (k + 2) = 2 + 1 / (n + 1 : ℝ) := by simp [ex2TrajPos]
lemma ex2TrajPos_of_two_le (n : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    ex2TrajPos n i = 2 + 1 / (n + 1 : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact ex2TrajPos_add_two n k

/-- Lower-branch trajectory `S^{-, n + 1}` of Example 2: `1` at time `0` and
`1 - 1 / (n + 1)^2` from time `1` onward. -/
noncomputable def ex2TrajNeg (n : ℕ) : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else 1 - 1 / ((n + 1 : ℝ) ^ 2)

lemma ex2TrajNeg_def (n : ℕ) :
    ex2TrajNeg n = fun i ↦ if i = 0 then 1 else 1 - 1 / ((n + 1 : ℝ) ^ 2) := by rfl
@[simp] lemma ex2TrajNeg_zero (n : ℕ) : ex2TrajNeg n 0 = 1 := by rfl
@[simp] lemma ex2TrajNeg_succ (n k : ℕ) :
    ex2TrajNeg n (k + 1) = 1 - 1 / ((n + 1 : ℝ) ^ 2) := by simp [ex2TrajNeg]
lemma ex2TrajNeg_of_one_le (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    ex2TrajNeg n i = 1 - 1 / ((n + 1 : ℝ) ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi; exact ex2TrajNeg_succ n k

lemma ex2TrajNeg_one_lt_one (n : ℕ) : ex2TrajNeg n 1 < 1 := by
  rw [ex2TrajNeg_succ]; linarith [show (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) by positivity]

lemma ex2TrajPos_ne_ex2TrajNeg (n m : ℕ) : ex2TrajPos n ≠ ex2TrajNeg m := fun h ↦ by
  have h1 := congr_fun h 1; rw [ex2TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m]

lemma ex2TrajNeg_injective : Function.Injective ex2TrajNeg := by
  intro n m h
  have h1 := congr_fun h 1
  simp only [ex2TrajNeg_succ, sub_right_inj, one_div, inv_inj] at h1
  have hsq : ((n + 1 : ℝ) - (m + 1 : ℝ)) * ((n + 1 : ℝ) + (m + 1 : ℝ)) = 0 := by nlinarith
  have hpos : (0 : ℝ) < (n + 1 : ℝ) + (m + 1 : ℝ) := by positivity
  exact Nat.cast_injective (R := ℝ) (by rcases mul_eq_zero.mp hsq with h' | h' <;> linarith)

/-- Trajectory space `𝒮 = 𝒮⁺ ∪ 𝒮⁻` of Example 2 (`exmp:no_martingale_measure`). -/
noncomputable def ex2Space : TrajectorySpace where
  s0 := 1
  carrier := Set.range ex2TrajPos ∪ Set.range ex2TrajNeg
  init_eq := by
    rintro S (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact ex2TrajPos_zero n
    · exact ex2TrajNeg_zero n

@[simp] lemma ex2Space_s0 : ex2Space.s0 = 1 := by rfl
lemma ex2Space_carrier :
    ex2Space.carrier = Set.range ex2TrajPos ∪ Set.range ex2TrajNeg := by rfl
@[simp] lemma mem_ex2Space_iff {S : ℕ → ℝ} :
    S ∈ ex2Space ↔ S ∈ Set.range ex2TrajPos ∨ S ∈ Set.range ex2TrajNeg := by rfl

private lemma delta_ex2TrajPos_zero (n : ℕ) : delta (ex2TrajPos n) 0 = 1 := by
  rw [delta_def, ex2TrajPos_one, ex2TrajPos_zero]; norm_num
private lemma delta_ex2TrajPos_one (n : ℕ) : delta (ex2TrajPos n) 1 = 1 / (n + 1 : ℝ) := by
  rw [delta_def, ex2TrajPos_add_two n 0, ex2TrajPos_one]; ring
private lemma delta_ex2TrajPos_of_two_le (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    delta (ex2TrajPos n) j = 0 := by
  rw [delta_def, ex2TrajPos_of_two_le n (by omega), ex2TrajPos_of_two_le n hj, sub_self]
private lemma delta_ex2TrajNeg_zero (n : ℕ) :
    delta (ex2TrajNeg n) 0 = -(1 / ((n + 1 : ℝ) ^ 2)) := by
  rw [delta_def, ex2TrajNeg_succ n 0, ex2TrajNeg_zero]; ring
private lemma delta_ex2TrajNeg_of_one_le (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    delta (ex2TrajNeg n) j = 0 := by
  rw [delta_def, ex2TrajNeg_of_one_le n (by omega), ex2TrajNeg_of_one_le n hj, sub_self]

private lemma ex2TrajPos_bound (n k : ℕ) : ‖ex2TrajPos n k‖ ≤ 3 := by
  rw [Real.norm_eq_abs, abs_le]
  have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hle1 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  rcases k with _ | _ | k
  · rw [ex2TrajPos_zero]; constructor <;> linarith
  · rw [ex2TrajPos_one]; constructor <;> linarith
  · rw [ex2TrajPos_add_two]; constructor <;> linarith

private lemma ex2TrajNeg_bound (n k : ℕ) : ‖ex2TrajNeg n k‖ ≤ 3 := by
  rw [Real.norm_eq_abs, abs_le]
  have hpos : (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) := by positivity
  have hle1 : (1 : ℝ) / ((n + 1 : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rcases k with _ | k
  · rw [ex2TrajNeg_zero]; constructor <;> linarith
  · rw [ex2TrajNeg_succ]; constructor <;> linarith

private lemma ex2Space_condSpace_pos_one (n : ℕ) :
    condSpace ex2Space (ex2TrajPos n) 1 = Set.range ex2TrajPos := by
  ext T; simp only [mem_condSpace_iff, mem_ex2Space_iff, Set.mem_range]
  refine ⟨?_, fun ⟨m, hm⟩ ↦ ⟨Or.inl ⟨m, hm⟩, fun i hi ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl <;> simp [← hm]⟩⟩
  rintro ⟨⟨m, rfl⟩ | ⟨m, rfl⟩, hagree⟩
  · exact ⟨m, rfl⟩
  · have h1 := hagree 1 le_rfl; rw [ex2TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m]

/-! #### Node classification for Example 2 -/

/-- The initial node `(S, 0)` of `ex2Space` is an up-down node for every `S ∈ ex2Space`. -/
theorem ex2Space_isUpDownNode_zero {S : ℕ → ℝ} (hS : S ∈ ex2Space) :
    IsUpDownNode ex2Space S 0 := by
  rw [isUpDownNode_def, condSpace_zero hS]
  refine ⟨hS, ⟨ex2TrajPos 0, Or.inl ⟨0, rfl⟩, ?_⟩, ⟨ex2TrajNeg 0, Or.inr ⟨0, rfl⟩, ?_⟩⟩
  · rw [delta_ex2TrajPos_zero]; norm_num
  · rw [delta_ex2TrajNeg_zero]; norm_num

/-- Every upper-branch time-`1` node `(ex2TrajPos n, 1)` is a type II arbitrage node. -/
theorem ex2Space_isTypeIIArbitrageNode_pos_one (n : ℕ) :
    IsTypeIIArbitrageNode ex2Space (ex2TrajPos n) 1 := by
  have hmem : ex2TrajPos n ∈ ex2Space := Or.inl ⟨n, rfl⟩
  have hpos : ∀ T ∈ condSpace ex2Space (ex2TrajPos n) 1, 0 < delta T 1 := fun T hT ↦ by
    rw [ex2Space_condSpace_pos_one] at hT; rcases hT with ⟨m, rfl⟩
    rw [delta_ex2TrajPos_one]; positivity
  rw [isTypeIIArbitrageNode_def, isArbitrageNode_def, isArbitrageFreeNode_def]
  refine ⟨⟨hmem, ?_⟩, fun T hT ↦ (hpos T hT).ne'⟩
  rintro (hud | hfl)
  · obtain ⟨_, _, ⟨T, hT, hneg⟩⟩ := (isUpDownNode_def ex2Space (ex2TrajPos n) 1).mp hud
    linarith [hpos T hT]
  · linarith [hpos (ex2TrajPos n) (self_mem_condSpace hmem 1),
      ((isFlatNode_def ex2Space (ex2TrajPos n) 1).mp hfl).2 _ (self_mem_condSpace hmem 1)]

/-- Every upper-branch node `(ex2TrajPos n, j)` with `j ≥ 2` is flat. -/
theorem ex2Space_isFlatNode_pos_ge_two (n : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    IsFlatNode ex2Space (ex2TrajPos n) j := by
  refine ⟨Or.inl ⟨n, rfl⟩, fun T hT ↦ ?_⟩
  have hT1 := condSpace_mono (by omega : 1 ≤ j) hT
  rw [ex2Space_condSpace_pos_one] at hT1; rcases hT1 with ⟨m, rfl⟩
  exact delta_ex2TrajPos_of_two_le m hj

/-- Every lower-branch node `(ex2TrajNeg n, j)` with `j ≥ 1` is flat. -/
theorem ex2Space_isFlatNode_neg_ge_one (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    IsFlatNode ex2Space (ex2TrajNeg n) j := by
  refine ⟨Or.inr ⟨n, rfl⟩, fun T hT ↦ ?_⟩
  rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 := hT.2 1 hj; rw [ex2TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one n]
  · exact delta_ex2TrajNeg_of_one_le m hj

/-! #### Example 2(a): `(L)`-a.e., absence of martingale measures, coordinate martingale -/

/-- `ex2Space` is trajectorially complete because every trajectory is constant from time `2`. -/
theorem ex2Space_isTrajComplete : IsTrajComplete ex2Space :=
  isTrajComplete_of_const_after (k := 2) fun S hS i hi ↦ by
    rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [ex2TrajPos_of_two_le n hi, ex2TrajPos_add_two n 0]
    · rw [ex2TrajNeg_of_one_le n (by omega), ex2TrajNeg_of_one_le n (by omega)]

/-- `ex2Space` satisfies hypothesis `(H.2)`. -/
theorem ex2Space_conditionH2 : ConditionH2 ex2Space := by
  rw [conditionH2_def]; intro S hS j hII
  have ⟨⟨n, hn⟩, hj1⟩ : S ∈ Set.range ex2TrajPos ∧ j = 1 := by
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · exact absurd (Or.inl (ex2Space_isUpDownNode_zero hS)) hII.1.2
    · rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · by_cases hj2 : 2 ≤ j
        · exact absurd (Or.inr (ex2Space_isFlatNode_pos_ge_two n hj2)) hII.1.2
        · exact ⟨⟨n, rfl⟩, by omega⟩
      · exact absurd (Or.inr (ex2Space_isFlatNode_neg_ge_one n hj1)) hII.1.2
  subst hn hj1
  refine ⟨le_rfl, ex2Space_isUpDownNode_zero hS, fun ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := inv_sq_le_eps hε
  have hk_c : ex2TrajNeg k ∈ condSpace ex2Space (ex2TrajPos n) 0 := by
    rw [condSpace_zero hS]; exact Or.inr ⟨k, rfl⟩
  have hnotII : ¬ IsTypeIIArbitrageNode ex2Space (ex2TrajNeg k) 1 :=
    fun h ↦ h.1.2 (Or.inr (ex2Space_isFlatNode_neg_ge_one k le_rfl))
  refine ⟨ex2TrajNeg k, hk_c, ex2TrajNeg k, hk_c, ?_, ?_, hnotII, hnotII⟩
  · rw [ex2TrajNeg_succ k 0, ex2TrajPos_zero]; linarith
  · rw [ex2TrajNeg_succ k 0, ex2TrajPos_zero]
    linarith [show (0 : ℝ) < 1 / ((k + 1 : ℝ) ^ 2) by positivity]

/-- `ex2Space` satisfies Assumption `(L)`-a.e. -/
theorem ex2Space_assumptionLAE : AssumptionLAE ex2Space :=
  (theorem_L ⟨ex2TrajPos 0, Or.inl ⟨0, rfl⟩⟩ ex2Space_isTrajComplete ex2Space_conditionH2).1

/-- The upper branch `Set.range ex2TrajPos` is an `Ī`-null set in `ex2Space`. -/
theorem ex2Space_isNullSet_pos : IsNullSet ex2Space (Set.range ex2TrajPos) := by
  refine isNullSet_subset ?_ (isNullSet_typeIIArbSet ex2Space)
  rintro S ⟨⟨n, rfl⟩, hS⟩; rw [typeIIArbSet_def]
  exact ⟨hS, 1, ex2Space_isTypeIIArbitrageNode_pos_one n⟩

/-- The indicator of the lower branch `Set.range ex2TrajNeg` has outer integral `1`. -/
theorem ex2Space_overlineI0_neg_eq_one :
    overlineI0 ex2Space (indicatorEReal (Set.range ex2TrajNeg)) = 1 := by
  have hsdiff : ex2Space.carrier \ Set.range ex2TrajPos = Set.range ex2TrajNeg := by
    ext S; simp only [Set.mem_sdiff, mem_carrier_iff, mem_ex2Space_iff, Set.mem_range]
    refine ⟨fun ⟨hS, hnot⟩ ↦ hS.resolve_left hnot, fun ⟨n, hn⟩ ↦ ⟨Or.inr ⟨n, hn⟩, ?_⟩⟩
    rintro ⟨m, hm⟩; exact ex2TrajPos_ne_ex2TrajNeg m n (hm.trans hn.symm)
  rw [← hsdiff]
  exact overlineI0_indicator_compl_eq_one_of_propertyL0
    ex2Space_assumptionLAE.1 ex2Space_isNullSet_pos

/-- There is no classical probability measure `μ` on the power set `(ex2Space.carrier, ⊤)` under
which the coordinate process satisfies the martingale identities at times `0 → 1` and on
`{S₁ = 2}` at times `1 → 2`. -/
theorem ex2Space_no_martingale_measure :
    ¬ ∃ μ : @Measure ex2Space.carrier ⊤,
      @IsProbabilityMeasure ex2Space.carrier ⊤ μ ∧
      (∫ S, S.1 1 ∂μ) = (∫ S, S.1 0 ∂μ) ∧
      (∫ S in {S : ex2Space.carrier | S.1 1 = 2}, S.1 2 ∂μ) =
        ∫ S in {S : ex2Space.carrier | S.1 1 = 2}, S.1 1 ∂μ := by
  let _ : MeasurableSpace ex2Space.carrier := ⊤
  rintro ⟨μ, hprob, h01, h12⟩
  let A : Set ex2Space.carrier := {S : ex2Space.carrier | S.1 1 = 2}
  have hb : ∀ (S : ex2Space.carrier) (k : ℕ), ‖S.1 k‖ ≤ 3 := fun S k ↦ by
    rcases S.2 with ⟨n, hn⟩ | ⟨n, hn⟩ <;> rw [← hn]
    · exact ex2TrajPos_bound n k
    · exact ex2TrajNeg_bound n k
  have hposA : ∀ S ∈ A, 0 < S.1 2 - S.1 1 := fun S hSA ↦ by
    rcases S.2 with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [← hn, ex2TrajPos_add_two n 0, ex2TrajPos_one]
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    · have hA : S.1 1 = 2 := hSA; rw [← hn] at hA; linarith [ex2TrajNeg_one_lt_one n]
  have hposAc : ∀ S ∈ Aᶜ, 0 < S.1 0 - S.1 1 := fun S hSAc ↦ by
    rcases S.2 with ⟨n, hn⟩ | ⟨n, hn⟩
    · exfalso; apply hSAc; change S.1 1 = 2; rw [← hn]; exact ex2TrajPos_one n
    · rw [← hn, ex2TrajNeg_zero, ex2TrajNeg_succ n 0]
      linarith [show (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) by positivity]
  obtain ⟨hμA, hμsupp⟩ := martingale_null_on_branches μ hprob hb h01 h12 hposA
    (fun S hSAc ↦ (hposAc S hSAc).le)
  have hμAc : μ Aᶜ = 0 := by
    rwa [Set.inter_eq_right.mpr fun S hSAc ↦ (hposAc S hSAc).ne'] at hμsupp
  have huniv : μ Set.univ ≤ μ A + μ Aᶜ := by
    rw [← Set.union_compl_self A]; exact measure_union_le _ _
  rw [measure_univ, hμA, hμAc, add_zero] at huniv
  exact absurd huniv (by simp)

/-- The coordinate process `(S_j)_{j ≥ 0}` is a trajectorial martingale on `ex2Space`. -/
theorem ex2Space_coord_martingale : IsMartingale ex2Space (fun j S ↦ (S j : EReal)) :=
  isMartingale_coord_of_assumptionLAE ex2Space_assumptionLAE

/-! #### Example 2(b): Martingale without a `δ ≡ 0` supermartingale decomposition -/

/-- Terminal payoff `f(S)` of Example 2(b): `0` on the upper branch and `1 / (n + 1)` on
`ex2TrajNeg n`. -/
noncomputable def ex2Payoff (S : ℕ → ℝ) : ℝ := by
  classical
  exact if h : ∃ n, S = ex2TrajNeg n then 1 / ((Classical.choose h + 1 : ℕ) : ℝ) else 0

lemma ex2Payoff_def (S : ℕ → ℝ) :
    ex2Payoff S =
      (by classical exact if h : ∃ n, S = ex2TrajNeg n then
        1 / ((Classical.choose h + 1 : ℕ) : ℝ) else 0) := by rfl

@[simp] lemma ex2Payoff_pos (n : ℕ) : ex2Payoff (ex2TrajPos n) = 0 := by
  classical
  have hnot : ¬ ∃ m, ex2TrajPos n = ex2TrajNeg m := fun ⟨m, hm⟩ ↦ ex2TrajPos_ne_ex2TrajNeg n m hm
  simp [ex2Payoff, hnot]

@[simp] lemma ex2Payoff_neg (n : ℕ) : ex2Payoff (ex2TrajNeg n) = 1 / (n + 1 : ℝ) := by
  classical
  have hex : ∃ m, ex2TrajNeg n = ex2TrajNeg m := ⟨n, rfl⟩
  have hch : Classical.choose hex = n := (ex2TrajNeg_injective (Classical.choose_spec hex)).symm
  simp [ex2Payoff, hex, hch]

lemma ex2Payoff_nonneg (S : ℕ → ℝ) : 0 ≤ ex2Payoff S := by
  classical
  dsimp [ex2Payoff]; split_ifs
  · positivity
  · exact le_rfl

private lemma ex2TrajNeg_eq_of_eval_one {m n : ℕ} (h1 : ex2TrajNeg m 1 = ex2TrajNeg n 1) :
    m = n := by
  apply ex2TrajNeg_injective; ext i
  rcases i with _ | i; · simp
  · simpa only [ex2TrajNeg_succ] using h1

private lemma hasMaturity_ex2Payoff : HasMaturity ex2Space 1 ex2Payoff := by
  intro S hS T hT
  rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [ex2Space_condSpace_pos_one] at hT; rcases hT with ⟨m, rfl⟩; simp
  · rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 := hT.2 1 le_rfl; rw [ex2TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one n]
    · rw [ex2TrajNeg_eq_of_eval_one (hT.2 1 le_rfl)]

/-- Nondecreasing process `(f_j)_{j ≥ 0}` of Example 2(b): `f_0 = 0` and `f_j = ex2Payoff` for
`j ≥ 1`. -/
noncomputable def ex2Process (j : ℕ) (S : ℕ → ℝ) : ℝ :=
  if j = 0 then 0 else ex2Payoff S

lemma ex2Process_def (j : ℕ) (S : ℕ → ℝ) :
    ex2Process j S = if j = 0 then 0 else ex2Payoff S := by rfl
@[simp] lemma ex2Process_zero (S : ℕ → ℝ) : ex2Process 0 S = 0 := by rfl
@[simp] lemma ex2Process_succ (j : ℕ) (S : ℕ → ℝ) : ex2Process (j + 1) S = ex2Payoff S := by rfl

private lemma isNonAnticipativeSeq_ex2Process : IsNonAnticipativeSeq ex2Space ex2Process := by
  intro j S hS T hT
  rcases j with _ | j; · rfl
  · exact hasMaturity_ex2Payoff S hS T (condSpace_mono (Nat.succ_le_succ (Nat.zero_le j)) hT)

/-- `(ex2Process j)` is a trajectorial submartingale on `ex2Space`. -/
theorem ex2Process_isSubmartingale :
    IsSubmartingale ex2Space (fun j S ↦ (ex2Process j S : EReal)) := by
  rw [isSubmartingale_def]
  refine ⟨fun j S hS T hT ↦ congr_arg Real.toEReal
    (isNonAnticipativeSeq_ex2Process j S hS T hT), fun j ↦ holdsAE_of_forall fun S hS ↦ ?_⟩
  have hle : ∀ T ∈ condSpace ex2Space S j,
      (ex2Process j S : EReal) ≤ (ex2Process (j + 1) T : EReal) := fun T hT ↦ by
    rw [EReal.coe_le_coe_iff]
    rcases j with _ | j
    · exact ex2Payoff_nonneg T
    · rw [ex2Process_succ, ex2Process_succ,
        hasMaturity_ex2Payoff S hS T (condSpace_mono (Nat.succ_le_succ (Nat.zero_le j)) hT)]
  exact (le_underlineSigma_of_const_on_condSpace (f := fun _ ↦ (ex2Process j S : EReal))
    fun _ _ ↦ rfl).trans (underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall hle))

/-- `(ex2Process j)` is a trajectorial supermartingale on `ex2Space`. -/
theorem ex2Process_isSupermartingale :
    IsSupermartingale ex2Space (fun j S ↦ (ex2Process j S : EReal)) := by
  refine isSupermartingale_of_decomposition isNonAnticipativeSeq_ex2Process
    ⟨Set.range ex2TrajPos, ex2Space_isNullSet_pos, fun δ hδ ↦ ?_⟩
  let M : ℝ := (Nat.ceil (δ 0)⁻¹ : ℝ)
  have hstep : ∀ n : ℕ, 1 / (n + 1 : ℝ) ≤ δ 0 + M / ((n + 1 : ℝ) ^ 2) := fun n ↦ by
    by_cases hle : (n + 1 : ℝ) ≤ M
    · have h1 : 1 / (n + 1 : ℝ) = (n + 1 : ℝ) / ((n + 1 : ℝ) ^ 2) := by field_simp
      linarith [hδ 0, div_le_div_of_nonneg_right hle (show 0 ≤ ((n + 1 : ℝ) ^ 2) by positivity)]
    · have hlt : (δ 0)⁻¹ < (n + 1 : ℝ) := (Nat.le_ceil (δ 0)⁻¹).trans_lt (lt_of_not_ge hle)
      have h1 : 1 / (n + 1 : ℝ) < δ 0 := by
        rw [div_lt_iff₀ (by positivity)]
        calc (1 : ℝ) = δ 0 * (δ 0)⁻¹ := (mul_inv_cancel₀ (hδ 0).ne').symm
          _ < δ 0 * (n + 1 : ℝ) := mul_lt_mul_of_pos_left hlt (hδ 0)
      linarith [show 0 ≤ M / ((n + 1 : ℝ) ^ 2) by positivity]
  let H : ℕ → (ℕ → ℝ) → ℝ := fun j _ ↦ if j = 0 then -M else 0
  let inc : (ℕ → ℝ) → ℝ := fun S ↦
    if S 1 < 1 then δ 0 + (-M) * delta S 0 - ex2Payoff S else δ 0
  let A : ℕ → (ℕ → ℝ) → ℝ := fun i S ↦
    if i = 0 then 0 else inc S + ∑ j ∈ Finset.Ico 1 i, δ j
  have hsumδ : ∀ i, ∑ j ∈ Finset.range (i + 1), δ j = δ 0 + ∑ j ∈ Finset.Ico 1 (i + 1), δ j := by
    intro i; induction i with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
        add_assoc]
  refine ⟨H, A, fun _ _ _ _ _ ↦ rfl, ?_, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro i S hS T hT; rcases i with _ | i; · rfl
    have h1 := hT.2 1 (Nat.succ_le_succ (Nat.zero_le i))
    have hd : delta T 0 = delta S 0 := by rw [delta_def, delta_def, h1, hT.2 0 (Nat.zero_le _)]
    have hp := hasMaturity_ex2Payoff S hS T (condSpace_mono (Nat.succ_le_succ (Nat.zero_le i)) hT)
    simp only [A, Nat.succ_ne_zero, ↓reduceIte, inc, h1, hd, hp]
  · intro S hS; refine monotone_nat_of_le_succ fun k ↦ ?_
    rcases k with _ | k
    · simp only [A, ↓reduceIte, Nat.succ_ne_zero, Finset.Ico_self, Finset.sum_empty, add_zero]
      rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · have hnot : ¬ ex2TrajPos n 1 < 1 := by rw [ex2TrajPos_one]; norm_num
        simp only [inc, hnot, ↓reduceIte]; exact (hδ 0).le
      · simp only [inc, ex2TrajNeg_one_lt_one n, ↓reduceIte, delta_ex2TrajNeg_zero, ex2Payoff_neg]
        linarith [hstep n, show -M * -(1 / ((n + 1 : ℝ) ^ 2)) = M / ((n + 1 : ℝ) ^ 2) by ring]
    · simp only [A, Nat.succ_ne_zero, ↓reduceIte]
      rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le k))]; linarith [hδ (k + 1)]
  · rintro S ⟨hS, hnotpos⟩ i
    rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact absurd ⟨n, rfl⟩ hnotpos
    · rcases i with _ | i; · simp [A]
      have hsumH : ∑ j ∈ Finset.range (i + 1), H j (ex2TrajNeg n) * delta (ex2TrajNeg n) j =
          -M * delta (ex2TrajNeg n) 0 := by
        rw [Finset.sum_eq_single 0]
        · simp [H]
        · intro j _ hj0; simp [H, hj0]
        · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos i)) h0
      simp only [ex2Process_succ, ex2Process_zero, hsumH, hsumδ i, A, Nat.succ_ne_zero,
        ↓reduceIte, inc, ex2TrajNeg_one_lt_one n]
      ring

/-- `(ex2Process j)` is a trajectorial martingale on `ex2Space`. -/
theorem ex2Process_isMartingale :
    IsMartingale ex2Space (fun j S ↦ (ex2Process j S : EReal)) :=
  isMartingale_of_isSupermartingale_of_isSubmartingale ex2Space_assumptionLAE
    ex2Process_isSupermartingale ex2Process_isSubmartingale

/-- Every tail `{S^{-, n} | n ≥ n0}` of the lower branch has outer integral `1` in `ex2Space`. -/
theorem ex2Space_overlineI0_tail_neg_eq_one (n0 : ℕ) :
    overlineI0 ex2Space (indicatorEReal {S | ∃ n ≥ n0, S = ex2TrajNeg n}) = 1 := by
  refine le_antisymm ((overlineI_mono (fun T _ ↦ indicatorEReal_mono
    (E₁ := {S | ∃ n ≥ n0, S = ex2TrajNeg n})
    (fun S ⟨n, _, hn⟩ ↦ Or.inr ⟨n, hn.symm⟩) T) _).trans
    (overlineI0_indicator_carrier_le_one ex2Space)) ?_
  rw [overlineI0_def, overlineI_def]; refine le_sInf ?_
  rintro c ⟨V, H, hnp, hcov, rfl⟩
  by_cases htop : nonnegSeries (fun m ↦ (V m : EReal)) = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨Vtot, Htot, hVeq, _, hflat_eq⟩ := aggregated_step_zero_of_cover
      (Or.inr ⟨0, rfl⟩) (ex2Space_isUpDownNode_zero (Or.inr ⟨0, rfl⟩)) hnp htop
    rw [hVeq]; change ((1 : ℝ) : EReal) ≤ (Vtot : EReal); rw [EReal.coe_le_coe_iff]
    have hbound : ∀ n ≥ n0, 1 ≤ Vtot - Htot / ((n + 1 : ℝ) ^ 2) := fun n hn ↦ by
      have hle := hcov (ex2TrajNeg n) (by rw [condSpace_zero_const]; exact Or.inr ⟨n, rfl⟩)
      rw [indicatorEReal_of_mem (E := {S | ∃ n ≥ n0, S = ex2TrajNeg n}) ⟨n, hn, rfl⟩,
        hflat_eq (ex2TrajNeg n) (Or.inr ⟨n, rfl⟩) (fun k hk ↦ delta_ex2TrajNeg_of_one_le n hk),
        delta_ex2TrajNeg_zero] at hle
      change ((1 : ℝ) : EReal) ≤ _ at hle; rw [EReal.coe_le_coe_iff] at hle
      linarith [show Htot * -(1 / ((n + 1 : ℝ) ^ 2)) = -(Htot / ((n + 1 : ℝ) ^ 2)) by ring]
    by_contra hlt; push Not at hlt; have hgap : 0 < 1 - Vtot := sub_pos.mpr hlt
    by_cases hH : 0 ≤ Htot
    · linarith [hbound n0 le_rfl, show 0 ≤ Htot / ((n0 + 1 : ℝ) ^ 2) by positivity]
    · push Not at hH
      obtain ⟨k, hk⟩ := inv_sq_le_eps (div_pos hgap (by linarith : 0 < 2 * (-Htot)))
      let n := max n0 k
      have hle_n : 1 / ((n + 1 : ℝ) ^ 2) ≤ 1 / ((k + 1 : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr (le_max_right n0 k)
              nlinarith [Nat.cast_nonneg (α := ℝ) k])
      have hne : Htot ≠ 0 := hH.ne
      have hdiv : (-Htot) / ((n + 1 : ℝ) ^ 2) ≤ (1 - Vtot) / 2 := by
        calc (-Htot) / ((n + 1 : ℝ) ^ 2) = (-Htot) * (1 / ((n + 1 : ℝ) ^ 2)) := by ring
          _ ≤ (-Htot) * ((1 - Vtot) / (2 * (-Htot))) :=
              mul_le_mul_of_nonneg_left (hle_n.trans hk) (by linarith)
          _ = (1 - Vtot) / 2 := by field_simp
      linarith [hbound n (le_max_left n0 k),
        show -Htot / ((n + 1 : ℝ) ^ 2) = -(Htot / ((n + 1 : ℝ) ^ 2)) by ring]

/-- `(ex2Process j)` admits no trajectorial supermartingale decomposition with `δ ≡ 0`. -/
theorem ex2Process_no_zero_delta_decomp :
    ¬ ∃ (Nf : Set (ℕ → ℝ)) (H A : ℕ → (ℕ → ℝ) → ℝ),
      IsNullSet ex2Space Nf ∧ IsNonAnticipativeSeq ex2Space H ∧
      IsNonAnticipativeSeq ex2Space A ∧
      (∀ S ∈ ex2Space, Monotone (fun i ↦ A i S)) ∧
      (∀ S ∈ ex2Space, A 0 S = 0) ∧
      ∀ S ∈ ex2Space.carrier \ Nf, ∀ i : ℕ,
        ex2Process i S = ex2Process 0 S +
          (∑ j ∈ Finset.range i, H j S * delta S j) - A i S := by
  rintro ⟨Nf, H, A, hNf, hH, _, hA_mono, hA0, hdecomp⟩
  let h0 : ℝ := H 0 (ex2TrajNeg 0)
  let n0 : ℕ := Nat.ceil |h0|
  let E : Set (ℕ → ℝ) := {S | ∃ n ≥ n0, S = ex2TrajNeg n}
  have hsub : E ∩ ex2Space.carrier ⊆ Nf := by
    rintro S ⟨⟨n, hn, rfl⟩, hS⟩; by_contra hnot
    have hid := hdecomp (ex2TrajNeg n) ⟨hS, hnot⟩ 1
    have hH0 : H 0 (ex2TrajNeg n) = h0 :=
      hH 0 (ex2TrajNeg 0) (Or.inr ⟨0, rfl⟩) (ex2TrajNeg n) ⟨hS, fun i hi ↦ by
        rw [Nat.eq_zero_of_le_zero hi, ex2TrajNeg_zero, ex2TrajNeg_zero]⟩
    have hA1 : 0 ≤ A 1 (ex2TrajNeg n) :=
      (hA0 (ex2TrajNeg n) hS) ▸ hA_mono (ex2TrajNeg n) hS (Nat.zero_le 1)
    simp only [ex2Process_succ, ex2Process_zero, ex2Payoff_neg, Finset.sum_range_one, hH0,
      delta_ex2TrajNeg_zero, zero_add] at hid
    have hneg_lt : -h0 < (n + 1 : ℝ) := (neg_le_abs h0).trans_lt <|
      (Nat.le_ceil |h0|).trans_lt (by have : (n0 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith)
    have hstep : h0 * -(1 / ((n + 1 : ℝ) ^ 2)) < 1 / (n + 1 : ℝ) := by
      rw [show h0 * -(1 / ((n + 1 : ℝ) ^ 2)) = (-h0) / ((n + 1 : ℝ) ^ 2) by ring,
        show 1 / (n + 1 : ℝ) = (n + 1 : ℝ) / ((n + 1 : ℝ) ^ 2) by field_simp]
      exact div_lt_div_of_pos_right hneg_lt (by positivity)
    linarith
  have hnullE := isNullSet_subset hsub hNf
  rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def,
    ex2Space_overlineI0_tail_neg_eq_one n0] at hnullE
  exact one_ne_zero hnullE

/-! #### Example 2(c): Strict separation `σ̄₀ f = 0 < 1/2 = Ī₀ f` -/

/-- The initial upper superhedging price `σ̄₀(ex2Payoff)` equals `0`. -/
theorem ex2Payoff_overlineSigma0_eq_zero :
    overlineSigma0 ex2Space (fun S ↦ (ex2Payoff S : EReal)) = 0 := by
  have hae := ((isMartingale_def ex2Space _).mp ex2Process_isMartingale).2 0
  by_contra hne
  refine not_isNullSet_carrier_of_propertyL0
    ex2Space_assumptionLAE.1 (isNullSet_subset ?_ ((holdsAE_def _ _).mp hae))
  rintro S ⟨hS, _⟩
  exact ⟨hS, fun h ↦ hne (by simpa [overlineSigma_zero_eq hS] using h.2)⟩

/-- The initial outer superhedging integral `Ī₀(ex2Payoff)` equals `1/2`. -/
theorem ex2Payoff_overlineI0_eq_half :
    overlineI0 ex2Space (fun S ↦ (ex2Payoff S : EReal)) = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (overlineI0_ge_half_of_opposite_steps
    (Or.inr ⟨0, rfl⟩) (ex2Space_isUpDownNode_zero (Or.inr ⟨0, rfl⟩))
    (Or.inr ⟨0, rfl⟩) (Or.inl ⟨0, rfl⟩) (fun k hk ↦ delta_ex2TrajNeg_of_one_le 0 hk)
    (by rw [delta_ex2TrajNeg_zero, delta_ex2TrajPos_zero]; norm_num)
    (by simp [ex2Payoff_neg]))
  refine overlineI0_le_of_static_portfolio (V0 := 1 / 2) (h0 := -(1 / 2)) (by norm_num) ?_ ?_
  · intro T hT; rcases hT with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [delta_ex2TrajPos_zero]; norm_num
    · rw [delta_ex2TrajNeg_zero]
      linarith [show (0 : ℝ) < 1 / ((n + 1 : ℝ) ^ 2) by positivity]
  · intro T hT; rw [EReal.coe_le_coe_iff]; rcases hT with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [ex2Payoff_pos, delta_ex2TrajPos_zero]; norm_num
    · rw [ex2Payoff_neg, delta_ex2TrajNeg_zero]
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hid : 1 / 2 + -(1 / 2) * -(1 / ((n + 1 : ℝ) ^ 2)) - 1 / (n + 1 : ℝ) =
          (1 - 1 / (n + 1 : ℝ)) ^ 2 / 2 := by field_simp; ring
      linarith [sq_nonneg (1 - 1 / (n + 1 : ℝ))]

/-! ### Remark 7.4: Unique martingale measure with an `Ī₀`-non-null classical null set -/

/-- Constant trajectory `S⁰ ≡ 1` of Remark 7.4. -/
def rem74S0 : ℕ → ℝ := fun _ ↦ 1

lemma rem74S0_def : rem74S0 = fun _ ↦ 1 := by rfl
@[simp] lemma rem74S0_apply (i : ℕ) : rem74S0 i = 1 := by rfl

/-- Downward trajectory `S⁻ = (1, 0, 0, …)` of Remark 7.4. -/
def rem74SMinus : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 0

lemma rem74SMinus_def : rem74SMinus = fun i ↦ if i = 0 then 1 else 0 := by rfl
@[simp] lemma rem74SMinus_zero : rem74SMinus 0 = 1 := by rfl
@[simp] lemma rem74SMinus_succ (k : ℕ) : rem74SMinus (k + 1) = 0 := by rfl

/-- Trajectory space `𝒮 = 𝒮⁺ ∪ {S⁰, S⁻}` of Remark 7.4. -/
noncomputable def rem74Space : TrajectorySpace where
  s0 := 1
  carrier := Set.range ex2TrajPos ∪ {rem74S0, rem74SMinus}
  init_eq := by rintro S (⟨n, rfl⟩ | rfl | rfl) <;> rfl

@[simp] lemma rem74Space_s0 : rem74Space.s0 = 1 := by rfl
lemma rem74Space_carrier :
    rem74Space.carrier = Set.range ex2TrajPos ∪ {rem74S0, rem74SMinus} := by rfl
@[simp] lemma mem_rem74Space_iff {S : ℕ → ℝ} :
    S ∈ rem74Space ↔ S ∈ Set.range ex2TrajPos ∨ S = rem74S0 ∨ S = rem74SMinus := by
  simp only [← mem_carrier_iff, rem74Space_carrier, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff]

lemma rem74S0_mem_rem74Space : rem74S0 ∈ rem74Space := mem_rem74Space_iff.mpr (Or.inr (Or.inl rfl))

private lemma rem74Space_isUpDownNode_zero {S : ℕ → ℝ} (hS : S ∈ rem74Space) :
    IsUpDownNode rem74Space S 0 := by
  rw [isUpDownNode_def, condSpace_zero hS]
  refine ⟨hS, ⟨ex2TrajPos 0, Or.inl ⟨0, rfl⟩, ?_⟩, ⟨rem74SMinus, Or.inr (Or.inr rfl), ?_⟩⟩
  · rw [delta_ex2TrajPos_zero]; norm_num
  · rw [delta_def, rem74SMinus_succ 0, rem74SMinus_zero]; norm_num

private lemma rem74Space_isFlatNode_S0 {j : ℕ} (hj : 1 ≤ j) : IsFlatNode rem74Space rem74S0 j := by
  refine ⟨rem74S0_mem_rem74Space, fun T hT ↦ ?_⟩
  have h1 : T 1 = 1 := hT.2 1 hj
  rcases mem_rem74Space_iff.mp hT.1 with ⟨m, rfl⟩ | rfl | rfl
  · rw [ex2TrajPos_one] at h1; norm_num at h1
  · simp [delta_def]
  · rw [rem74SMinus_succ 0] at h1; norm_num at h1

/-- `rem74Space` satisfies Assumption `(L)`-a.e. -/
theorem rem74Space_assumptionLAE : AssumptionLAE rem74Space := by
  have hcomp : IsTrajComplete rem74Space :=
    isTrajComplete_of_const_after (k := 2) fun S hS i hi ↦ by
      rcases mem_rem74Space_iff.mp hS with ⟨n, rfl⟩ | rfl | rfl
      · rw [ex2TrajPos_of_two_le n hi, ex2TrajPos_add_two n 0]
      · rfl
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega); rfl
  have h2 : ConditionH2 rem74Space := by
    rw [conditionH2_def]; intro S hS j hII
    have hj1 : j = 1 := by
      rcases Nat.eq_zero_or_pos j with rfl | hpos
      · exact absurd (Or.inl (rem74Space_isUpDownNode_zero hS)) hII.1.2
      · rcases mem_rem74Space_iff.mp hS with ⟨n, rfl⟩ | rfl | rfl
        · by_cases hj2 : 2 ≤ j
          · refine absurd (Or.inr ⟨Or.inl ⟨n, rfl⟩, fun T hT ↦ ?_⟩) hII.1.2
            have h1 : T 1 = 2 := hT.2 1 (by omega)
            rcases mem_rem74Space_iff.mp hT.1 with ⟨m, rfl⟩ | rfl | rfl
            · exact delta_ex2TrajPos_of_two_le m hj2
            · rw [rem74S0_apply] at h1; norm_num at h1
            · rw [rem74SMinus_succ 0] at h1; norm_num at h1
          · omega
        · exact absurd (Or.inr (rem74Space_isFlatNode_S0 hpos)) hII.1.2
        · refine absurd (Or.inr ⟨Or.inr (Or.inr rfl), fun T hT ↦ ?_⟩) hII.1.2
          have h1 : T 1 = 0 := hT.2 1 hpos
          rcases mem_rem74Space_iff.mp hT.1 with ⟨m, rfl⟩ | rfl | rfl
          · rw [ex2TrajPos_one] at h1; norm_num at h1
          · rw [rem74S0_apply] at h1; norm_num at h1
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpos; simp [delta_def]
    subst hj1
    refine ⟨le_rfl, rem74Space_isUpDownNode_zero hS, fun ε hε ↦ ?_⟩
    have h0_c : rem74S0 ∈ condSpace rem74Space S 0 := by
      rw [condSpace_zero hS]; exact rem74S0_mem_rem74Space
    have hnotII : ¬ IsTypeIIArbitrageNode rem74Space rem74S0 1 :=
      fun h ↦ h.1.2 (Or.inr (rem74Space_isFlatNode_S0 le_rfl))
    refine ⟨rem74S0, h0_c, rem74S0, h0_c, ?_, ?_, hnotII, hnotII⟩ <;>
      · rw [rem74S0_apply, rem74Space.eval_zero hS, rem74Space_s0]; linarith
  exact (theorem_L ⟨rem74S0, rem74S0_mem_rem74Space⟩ hcomp h2).1

/-- In `rem74Space`, the indicator of `{rem74S0}` has outer integral `1`. -/
theorem rem74Space_overlineI0_zero_eq_one :
    overlineI0 rem74Space (indicatorEReal {rem74S0}) = 1 := by
  refine le_antisymm ((overlineI_mono (fun T _ ↦ indicatorEReal_mono
    (fun S hS ↦ by rw [Set.mem_singleton_iff.mp hS]; exact rem74S0_mem_rem74Space) T) _).trans
    (overlineI0_indicator_carrier_le_one rem74Space)) ?_
  rw [overlineI0_def, overlineI_def]; refine le_sInf ?_
  rintro c ⟨V, H, _, hcov, rfl⟩
  have hlim : ∀ m, liminfPortfolio (V m) (H m) 0 rem74S0 = (V m : EReal) := fun m ↦ by
    have hconst : ∀ n, portfolioVal (V m) (H m) 0 n rem74S0 = V m := fun n ↦ by
      rw [portfolioVal_def, Finset.sum_eq_zero fun _ _ ↦ by simp [delta_def], add_zero]
    simp_rw [liminfPortfolio_def, hconst, liminf_const]
  simpa only [indicatorEReal_of_mem (Set.mem_singleton rem74S0), hlim] using
    hcov rem74S0 (by rw [condSpace_zero_const]; exact rem74S0_mem_rem74Space)

/-- In `rem74Space`, the indicator of `{rem74SMinus}` has outer integral `1/2`. -/
theorem rem74Space_overlineI0_minus_eq_half :
    overlineI0 rem74Space (indicatorEReal {rem74SMinus}) = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ?_ (overlineI0_ge_half_of_opposite_steps
    rem74S0_mem_rem74Space (rem74Space_isUpDownNode_zero rem74S0_mem_rem74Space)
    (mem_rem74Space_iff.mpr (Or.inr (Or.inr rfl))) (Or.inl ⟨0, rfl⟩)
    (fun k hk ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; simp [delta_def])
    (by rw [delta_def, rem74SMinus_succ 0, rem74SMinus_zero, delta_ex2TrajPos_zero]; norm_num)
    (by simp [indicatorEReal_of_mem]))
  refine overlineI0_le_of_static_portfolio (V0 := 1 / 2) (h0 := -(1 / 2)) (by norm_num) ?_ ?_
  · intro T hT; rcases mem_rem74Space_iff.mp hT with ⟨n, rfl⟩ | rfl | rfl
    · rw [delta_ex2TrajPos_zero]; norm_num
    · simp [delta_def]
    · rw [delta_def, rem74SMinus_succ 0, rem74SMinus_zero]; norm_num
  · intro T hT; rcases mem_rem74Space_iff.mp hT with ⟨n, rfl⟩ | rfl | rfl
    · have hne : ex2TrajPos n ≠ rem74SMinus := fun h ↦ by
        have h1 := congr_fun h 1; rw [ex2TrajPos_one, rem74SMinus_succ 0] at h1; norm_num at h1
      rw [indicatorEReal_of_notMem hne, delta_ex2TrajPos_zero]; norm_num
    · have hne : rem74S0 ≠ rem74SMinus := fun h ↦ by
        have h1 := congr_fun h 1; rw [rem74S0_apply, rem74SMinus_succ 0] at h1; norm_num at h1
      rw [indicatorEReal_of_notMem hne]; simp [delta_def]
    · rw [indicatorEReal_of_mem rfl, delta_def, rem74SMinus_succ 0, rem74SMinus_zero]; norm_num

/-- The point mass at `rem74S0` is a martingale probability measure on `(rem74Space.carrier, ⊤)`
satisfying the martingale identity at every time `j : ℕ` and on every subset `A`. -/
theorem rem74Space_dirac_is_martingale_measure :
    let _ : MeasurableSpace rem74Space.carrier := ⊤
    let μ : Measure rem74Space.carrier := Measure.dirac ⟨rem74S0, rem74S0_mem_rem74Space⟩
    IsMartingaleMeasure rem74Space μ ∧
      ∀ (j : ℕ) (A : Set rem74Space.carrier),
        (∫ S in A, S.1 (j + 1) ∂μ) = ∫ S in A, S.1 j ∂μ := by
  let _ : MeasurableSpace rem74Space.carrier := ⊤
  have : MeasurableSingletonClass rem74Space.carrier := ⟨fun _ ↦ trivial⟩
  let pt : rem74Space.carrier := ⟨rem74S0, rem74S0_mem_rem74Space⟩
  have hEq : ∀ (j : ℕ) (A : Set rem74Space.carrier),
      (∫ S in A, S.1 (j + 1) ∂Measure.dirac pt) = ∫ S in A, S.1 j ∂Measure.dirac pt := by
    intro j A
    refine integral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply (by trivial)]
    refine measure_mono_null (s := {S : rem74Space.carrier | ¬ S.1 (j + 1) = S.1 j} ∩ A)
      (t := ({pt}ᶜ : Set rem74Space.carrier)) ?_ (by rw [Measure.dirac_apply]; simp)
    rintro S ⟨hne, _⟩ rfl
    exact hne rfl
  refine ⟨⟨inferInstance, fun _ ↦ integrable_dirac eNorm_lt_top, fun j A _ ↦ hEq j A⟩, hEq⟩

/-- Any martingale probability measure on `(rem74Space.carrier, ⊤)` assigns probability `0` to
`{rem74SMinus}` and probability `1` to `{rem74S0}`. -/
theorem rem74Space_unique_martingale_measure
    (μ : @Measure rem74Space.carrier ⊤)
    (hprob : @IsProbabilityMeasure rem74Space.carrier ⊤ μ)
    (h01 : (∫ S, S.1 1 ∂μ) = (∫ S, S.1 0 ∂μ))
    (h12 : (∫ S in {S : rem74Space.carrier | S.1 1 = 2}, S.1 2 ∂μ) =
      ∫ S in {S : rem74Space.carrier | S.1 1 = 2}, S.1 1 ∂μ) :
    μ {S : rem74Space.carrier | S.1 = rem74SMinus} = 0 ∧
      μ {S : rem74Space.carrier | S.1 = rem74S0} = 1 := by
  let _ : MeasurableSpace rem74Space.carrier := ⊤
  let A : Set rem74Space.carrier := {S : rem74Space.carrier | S.1 1 = 2}
  let B : Set rem74Space.carrier := {S : rem74Space.carrier | S.1 = rem74SMinus}
  let C : Set rem74Space.carrier := {S : rem74Space.carrier | S.1 = rem74S0}
  have hb : ∀ (S : rem74Space.carrier) (k : ℕ), ‖S.1 k‖ ≤ 3 := fun S k ↦ by
    rcases mem_rem74Space_iff.mp S.2 with ⟨n, hn⟩ | hn | hn
    · rw [← hn]; exact ex2TrajPos_bound n k
    · rw [hn, rem74S0_apply, Real.norm_eq_abs]; norm_num
    · rw [hn, Real.norm_eq_abs]; rcases k with _ | k <;> norm_num
  have hposA : ∀ S ∈ A, 0 < S.1 2 - S.1 1 := fun S hSA ↦ by
    rcases mem_rem74Space_iff.mp S.2 with ⟨n, hn⟩ | hn | hn
    · rw [← hn, ex2TrajPos_add_two n 0, ex2TrajPos_one]
      linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    · exfalso; have h1 : S.1 1 = 2 := hSA; rw [hn, rem74S0_apply] at h1; norm_num at h1
    · exfalso; have h1 : S.1 1 = 2 := hSA; rw [hn, rem74SMinus_succ 0] at h1; norm_num at h1
  have hnnAc : ∀ S ∈ Aᶜ, 0 ≤ S.1 0 - S.1 1 := fun S hSAc ↦ by
    rcases mem_rem74Space_iff.mp S.2 with ⟨n, hn⟩ | hn | hn
    · exfalso; apply hSAc; change S.1 1 = 2; rw [← hn]; exact ex2TrajPos_one n
    · rw [hn]; norm_num
    · rw [hn]; norm_num
  obtain ⟨hμA, hμsupp⟩ := martingale_null_on_branches μ hprob hb h01 h12 hposA hnnAc
  have hμB : μ B = 0 := measure_mono_null (fun S hSB ↦ by
    have hS : S.1 = rem74SMinus := hSB
    exact ⟨by change S.1 0 - S.1 1 ≠ 0; rw [hS]; norm_num,
      by change S.1 1 ≠ 2; rw [hS]; norm_num⟩) hμsupp
  refine ⟨hμB, le_antisymm prob_le_one ?_⟩
  have hcov : (Set.univ : Set rem74Space.carrier) ⊆ A ∪ (B ∪ C) := fun S _ ↦ by
    rcases mem_rem74Space_iff.mp S.2 with ⟨n, hn⟩ | hn | hn
    · exact Or.inl (by change S.1 1 = 2; rw [← hn]; exact ex2TrajPos_one n)
    · exact Or.inr (Or.inr hn)
    · exact Or.inr (Or.inl hn)
  calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ ≤ μ (A ∪ (B ∪ C)) := measure_mono hcov
    _ ≤ μ A + (μ B + μ C) := (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
    _ = μ C := by rw [hμA, hμB, zero_add, zero_add]

/-! ### Remark 7.5 (`incompleteExample`) -/

/-- Upper-branch trajectory `\tilde S^{+, n + 1}` of Remark 7.5: `1` at time `0`, `2` for
`1 ≤ i < n + 2`, and `4` for `i ≥ n + 2`. -/
def rem75TrajPos (n : ℕ) : ℕ → ℝ :=
  fun i ↦ if i = 0 then 1 else if i < n + 2 then 2 else 4

lemma rem75TrajPos_def (n : ℕ) :
    rem75TrajPos n = fun i ↦ if i = 0 then 1 else if i < n + 2 then 2 else 4 := by rfl
@[simp] lemma rem75TrajPos_zero (n : ℕ) : rem75TrajPos n 0 = 1 := by rfl
@[simp] lemma rem75TrajPos_one (n : ℕ) : rem75TrajPos n 1 = 2 := by simp [rem75TrajPos]
lemma rem75TrajPos_of_lt (n : ℕ) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < n + 2) :
    rem75TrajPos n i = 2 := by
  have hi0 : i ≠ 0 := by omega
  simp [rem75TrajPos, hi0, hi2]
lemma rem75TrajPos_of_ge (n : ℕ) {i : ℕ} (hi : n + 2 ≤ i) :
    rem75TrajPos n i = 4 := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ i < n + 2 := by omega
  simp [rem75TrajPos, hi0, hnot]

/-- Incomplete trajectory space `\tilde{\mathcal{S}}⁺ ∪ \mathcal{S}⁻` of Remark 7.5. -/
noncomputable def rem75Space : TrajectorySpace where
  s0 := 1
  carrier := Set.range rem75TrajPos ∪ Set.range ex2TrajNeg
  init_eq := by
    rintro S (⟨n, rfl⟩ | ⟨n, rfl⟩)
    · exact rem75TrajPos_zero n
    · exact ex2TrajNeg_zero n

@[simp] lemma rem75Space_s0 : rem75Space.s0 = 1 := by rfl
lemma rem75Space_carrier :
    rem75Space.carrier = Set.range rem75TrajPos ∪ Set.range ex2TrajNeg := by rfl
@[simp] lemma mem_rem75Space_iff {S : ℕ → ℝ} :
    S ∈ rem75Space ↔ S ∈ Set.range rem75TrajPos ∨ S ∈ Set.range ex2TrajNeg := by rfl

private lemma rem75TrajPos_consistent : IsConsistentSeq rem75Space rem75TrajPos := by
  rw [isConsistentSeq_def]
  refine ⟨fun n ↦ Or.inl ⟨n, rfl⟩, fun n i hin ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi1; · rfl
  · rw [rem75TrajPos_of_lt n hi1 (by omega), rem75TrajPos_of_lt (n + 1) hi1 (by omega)]

private lemma diagLimit_rem75TrajPos :
    diagLimit rem75TrajPos = fun i ↦ if i = 0 then 1 else 2 := by
  ext i; rcases Nat.eq_zero_or_pos i with rfl | hi1; · rw [diagLimit_apply]; rfl
  · have hi0 : i ≠ 0 := by omega
    simp only [diagLimit_apply, hi0, ↓reduceIte]; exact rem75TrajPos_of_lt i hi1 (by omega)

/-- `rem75Space` is not trajectorially complete because `(1, 2, 2, …) ∉ rem75Space`. -/
theorem rem75Space_not_isTrajComplete : ¬ IsTrajComplete rem75Space := by
  intro hcomp
  have hmem := (isTrajComplete_def rem75Space).mp hcomp rem75TrajPos rem75TrajPos_consistent
  rw [diagLimit_rem75TrajPos] at hmem
  rcases hmem with ⟨n, hn⟩ | ⟨n, hn⟩
  · have hval := congr_fun hn (n + 2); rw [rem75TrajPos_of_ge n le_rfl] at hval; norm_num at hval
  · have hval := congr_fun hn 1; norm_num at hval
    linarith [show (0 : ℝ) < ((n + 1 : ℝ) ^ 2)⁻¹ by positivity]

private lemma rem75Space_isUpDownNode_zero {S : ℕ → ℝ} (hS : S ∈ rem75Space) :
    IsUpDownNode rem75Space S 0 := by
  rw [isUpDownNode_def, condSpace_zero hS]
  refine ⟨hS, ⟨rem75TrajPos 0, Or.inl ⟨0, rfl⟩, ?_⟩, ⟨ex2TrajNeg 0, Or.inr ⟨0, rfl⟩, ?_⟩⟩
  · rw [delta_def, rem75TrajPos_one, rem75TrajPos_zero]; norm_num
  · rw [delta_ex2TrajNeg_zero]; norm_num

private lemma rem75Space_isTypeIArbitrageNode_pos (n : ℕ) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    IsTypeIArbitrageNode rem75Space (rem75TrajPos n) j := by
  have hcond_ge : ∀ m, j ≤ m + 1 → rem75TrajPos m ∈ condSpace rem75Space (rem75TrajPos n) j :=
    fun m hm ↦ ⟨Or.inl ⟨m, rfl⟩, fun i hi ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | hi1; · rfl
      · rw [rem75TrajPos_of_lt m hi1 (by omega), rem75TrajPos_of_lt n hi1 (by omega)]⟩
  have hnn : ∀ T ∈ condSpace rem75Space (rem75TrajPos n) j, 0 ≤ delta T j := fun T hT ↦ by
    rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2 : rem75TrajPos m j = 2 := by rw [hT.2 j le_rfl, rem75TrajPos_of_lt n hj1 (by omega)]
      have hjm : j < m + 2 := by
        by_contra hge; rw [rem75TrajPos_of_ge m (by omega)] at h2; norm_num at h2
      rw [delta_def, h2]
      by_cases hlt : j + 1 < m + 2
      · rw [rem75TrajPos_of_lt m (by omega) hlt]; norm_num
      · rw [rem75TrajPos_of_ge m (by omega)]; norm_num
    · have h1 := hT.2 1 hj1; rw [rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m]
  rw [isTypeIArbitrageNode_def, isArbitrageNode_def, isArbitrageFreeNode_def]
  refine ⟨⟨Or.inl ⟨n, rfl⟩, ?_⟩, rem75TrajPos j, hcond_ge j (by omega), ?_⟩
  · rintro (hud | hfl)
    · obtain ⟨_, _, ⟨T, hT, hneg⟩⟩ := (isUpDownNode_def rem75Space (rem75TrajPos n) j).mp hud
      linarith [hnn T hT]
    · have hz := ((isFlatNode_def rem75Space (rem75TrajPos n) j).mp hfl).2
        (rem75TrajPos (j - 1)) (hcond_ge (j - 1) (by omega))
      rw [delta_def, rem75TrajPos_of_ge (j - 1) (by omega),
        rem75TrajPos_of_lt (j - 1) hj1 (by omega)] at hz
      norm_num at hz
  · rw [delta_def, rem75TrajPos_of_lt j (by omega) (by omega),
      rem75TrajPos_of_lt j hj1 (by omega), sub_self]

private lemma rem75Space_isGoodNode_neg (n j : ℕ) : IsGoodNode rem75Space (ex2TrajNeg n) j := by
  have hmem : ex2TrajNeg n ∈ rem75Space := Or.inr ⟨n, rfl⟩
  rw [isGoodNode_iff_exists_notMem_arbNodeSet]
  refine ⟨ex2TrajNeg n, self_mem_condSpace hmem j, fun hbad ↦ ?_⟩
  rw [arbNodeSet_def, arbTailSet_def] at hbad
  obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hbad.1
  rw [arbStepSet_def] at hk
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · exact hk.2.1.2 (Or.inl (rem75Space_isUpDownNode_zero hmem))
  · exact hk.2.2 (delta_ex2TrajNeg_of_one_le n hk1)

private lemma rem75Space_not_isGoodNode_pos (n : ℕ) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n + 1) :
    ¬ IsGoodNode rem75Space (rem75TrajPos n) j := by
  rw [isGoodNode_iff_exists_notMem_arbNodeSet]
  rintro ⟨T, hT, hna⟩; apply hna; rw [arbNodeSet_def]; refine ⟨?_, hT⟩
  rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h2 : rem75TrajPos m j = 2 := by rw [hT.2 j le_rfl, rem75TrajPos_of_lt n hj1 (by omega)]
    have hjm : j ≤ m + 1 := by
      by_contra hgt; rw [rem75TrajPos_of_ge m (by omega)] at h2; norm_num at h2
    rw [arbTailSet_def, Set.mem_iUnion₂]
    refine ⟨m + 1, hjm, Or.inl ⟨m, rfl⟩,
      (rem75Space_isTypeIArbitrageNode_pos m (Nat.succ_pos m) le_rfl).1, ?_⟩
    rw [delta_def, rem75TrajPos_of_ge m le_rfl, rem75TrajPos_of_lt m (Nat.succ_pos m) (by omega)]
    norm_num
  · have h1 := hT.2 1 hj1; rw [rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m]

/-- `rem75Space` satisfies hypothesis `(H.4)`. -/
theorem rem75Space_conditionH4 : ConditionH4 rem75Space := by
  rw [conditionH4_def]; intro S hS j _ hud ε hε
  have hj0 : j = 0 := by
    by_contra hne; have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
    rcases hS with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · by_cases hle : j ≤ n + 1
      · exact (rem75Space_isTypeIArbitrageNode_pos n hj1 hle).1.2 (Or.inl hud)
      · refine not_isUpDownNode_and_isFlatNode ⟨hud, Or.inl ⟨n, rfl⟩, fun T hT ↦ ?_⟩
        rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have h4 : rem75TrajPos m (n + 2) = 4 := by
            rw [hT.2 (n + 2) (by omega), rem75TrajPos_of_ge n le_rfl]
          have hmn : m + 2 ≤ n + 2 := by
            by_contra hlt; rw [rem75TrajPos_of_lt m (by omega) (by omega)] at h4; norm_num at h4
          rw [delta_def, rem75TrajPos_of_ge m (by omega), rem75TrajPos_of_ge m (by omega), sub_self]
        · have h1 := hT.2 1 hj1; rw [rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m]
    · refine not_isUpDownNode_and_isFlatNode ⟨hud, Or.inr ⟨n, rfl⟩, fun T hT ↦ ?_⟩
      rcases hT.1 with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h1 := hT.2 1 hj1; rw [rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one n]
      · exact delta_ex2TrajNeg_of_one_le m hj1
  subst hj0
  obtain ⟨k, hk⟩ := inv_sq_le_eps hε
  have hk_c : ex2TrajNeg k ∈ condSpace rem75Space S 0 := by
    rw [condSpace_zero hS]; exact Or.inr ⟨k, rfl⟩
  refine ⟨ex2TrajNeg k, hk_c, ex2TrajNeg k, hk_c,
    rem75Space_isGoodNode_neg k 1, rem75Space_isGoodNode_neg k 1, ?_, ?_⟩
  · rw [ex2TrajNeg_succ k 0, rem75Space.eval_zero hS, rem75Space_s0]; linarith
  · rw [ex2TrajNeg_succ k 0, rem75Space.eval_zero hS, rem75Space_s0]
    linarith [show (0 : ℝ) < 1 / ((k + 1 : ℝ) ^ 2) by positivity]

/-- `rem75Space` satisfies hypothesis `(H.5)`. -/
theorem rem75Space_conditionH5 : ConditionH5 rem75Space := by
  rw [conditionH5_def]; rintro seq hcons ⟨n0, hgood⟩
  let N : ℕ := max n0 1
  have hN1 : 1 ≤ N := le_max_right n0 1
  have hgoodN : IsGoodNode rem75Space (seq N) N := hgood N (le_max_left n0 1)
  have heq : diagLimit seq = seq N := by
    ext i; by_cases hiN : i ≤ N
    · exact diagLimit_eq_of_le hcons hiN
    · have hagree : ∀ k ≤ N, seq i k = seq N k := fun k hk ↦
        (diagLimit_eq_of_le hcons (hk.trans (Nat.le_of_not_ge hiN))).symm.trans
          (diagLimit_eq_of_le hcons hk)
      have hseq_i : seq i = seq N := by
        rcases hcons.1 N with ⟨m, hm⟩ | ⟨m, hm⟩
        · have hm_lt : m + 2 ≤ N := by
            by_contra hlt; rw [← hm] at hgoodN
            exact rem75Space_not_isGoodNode_pos m hN1 (by omega) hgoodN
          rcases hcons.1 i with ⟨m', hm'⟩ | ⟨m', hm'⟩
          · have h4 : rem75TrajPos m' (m + 2) = 4 := by
              rw [hm', hagree (m + 2) hm_lt, ← hm, rem75TrajPos_of_ge m le_rfl]
            have h2 : rem75TrajPos m' (m + 1) = 2 := by
              rw [hm', hagree (m + 1) (by omega), ← hm,
                rem75TrajPos_of_lt m (Nat.succ_pos m) (by omega)]
            have hm'1 : m' ≤ m := by
              by_contra hgt; rw [rem75TrajPos_of_lt m' (by omega) (by omega)] at h4; norm_num at h4
            have hm'2 : m ≤ m' := by
              by_contra hlt'; rw [rem75TrajPos_of_ge m' (by omega)] at h2; norm_num at h2
            rw [← hm', ← hm, Nat.le_antisymm hm'1 hm'2]
          · have h1 := hagree 1 hN1; rw [← hm, ← hm', rem75TrajPos_one] at h1
            linarith [ex2TrajNeg_one_lt_one m']
        · rcases hcons.1 i with ⟨m', hm'⟩ | ⟨m', hm'⟩
          · have h1 := hagree 1 hN1; rw [← hm, ← hm', rem75TrajPos_one] at h1
            linarith [ex2TrajNeg_one_lt_one m]
          · have h1 := hagree 1 hN1; rw [← hm, ← hm'] at h1
            rw [← hm', ← hm, ex2TrajNeg_eq_of_eval_one h1]
      rw [diagLimit_apply, hseq_i]
  exact heq ▸ hcons.1 N

/-- `rem75Space` satisfies Assumption `(L)`-a.e. -/
theorem rem75Space_assumptionLAE : AssumptionLAE rem75Space :=
  cor_L_ae_of_H4_H5 rem75Space_conditionH4 rem75Space_conditionH5
    (Or.inr ⟨0, rfl⟩) (rem75Space_isGoodNode_neg 0 0)

/-- Limit trajectory `(1, 2, 2, …)` added by the trajectorial completion of `rem75Space`. -/
def rem75Lim : ℕ → ℝ := fun i ↦ if i = 0 then 1 else 2

lemma rem75Lim_def : rem75Lim = fun i ↦ if i = 0 then 1 else 2 := by rfl
@[simp] lemma rem75Lim_zero : rem75Lim 0 = 1 := by rfl
@[simp] lemma rem75Lim_succ (i : ℕ) : rem75Lim (i + 1) = 2 := by rfl

/-- The upper branch `Set.range rem75TrajPos` is an `Ī`-null set in `rem75Space`. -/
theorem rem75Space_isNullSet_pos : IsNullSet rem75Space (Set.range rem75TrajPos) := by
  refine isNullSet_subset ?_ (isNullSet_arbTailSet_zero rem75Space)
  rintro S ⟨⟨n, rfl⟩, hS⟩
  rw [arbTailSet_def, Set.mem_iUnion₂]
  refine ⟨n + 1, Nat.zero_le _, hS,
    (rem75Space_isTypeIArbitrageNode_pos n (Nat.succ_pos n) le_rfl).1, ?_⟩
  rw [delta_def, rem75TrajPos_of_ge n le_rfl, rem75TrajPos_of_lt n (Nat.succ_pos n) (by omega)]
  norm_num

/-- The lower branch `Set.range ex2TrajNeg` has outer integral `1` in `rem75Space`. -/
theorem rem75Space_overlineI0_neg_eq_one :
    overlineI0 rem75Space (indicatorEReal (Set.range ex2TrajNeg)) = 1 := by
  have hsdiff : rem75Space.carrier \ Set.range rem75TrajPos = Set.range ex2TrajNeg := by
    ext S; simp only [Set.mem_sdiff, mem_carrier_iff, mem_rem75Space_iff, Set.mem_range]
    refine ⟨fun ⟨hS, hnot⟩ ↦ hS.resolve_left hnot, fun ⟨n, hn⟩ ↦ ⟨Or.inr ⟨n, hn⟩, ?_⟩⟩
    rintro ⟨m, hm⟩
    have h1 := congr_fun (hm.trans hn.symm) 1
    rw [rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one n]
  rw [← hsdiff]
  exact overlineI0_indicator_compl_eq_one_of_propertyL0
    rem75Space_assumptionLAE.1 rem75Space_isNullSet_pos

private lemma martingale_null_on_rem75Pos {𝒮 : TrajectorySpace}
    (hsub : ∀ S ∈ 𝒮, S ∈ Set.range rem75TrajPos ∨ S ∈ Set.range ex2TrajNeg ∨ S = rem75Lim)
    {μ : @Measure 𝒮.carrier ⊤} (hM : IsMartingaleMeasure 𝒮 μ) :
    μ {S : 𝒮.carrier | S.1 ∈ Set.range rem75TrajPos} = 0 := by
  let _ : MeasurableSpace 𝒮.carrier := ⊤
  rcases hM with ⟨_, hint, hmart⟩
  have hsingle : ∀ n : ℕ, μ {S : 𝒮.carrier | S.1 = rem75TrajPos n} = 0 := fun n ↦ by
    let B : Set 𝒮.carrier := {S : 𝒮.carrier | S.1 (n + 1) = 2}
    have hB_det : ∀ S T : 𝒮.carrier, (∀ k ≤ n + 1, S.1 k = T.1 k) → (S ∈ B ↔ T ∈ B) :=
      fun S T hST ↦ by simp only [B, Set.mem_ofPred_eq, hST (n + 1) le_rfl]
    have hB_eq : (∫ S in B, S.1 (n + 2) ∂μ) = ∫ S in B, S.1 (n + 1) ∂μ :=
      hmart (n + 1) B hB_det
    have hsub0 : ∫ S in B, (S.1 (n + 2) - S.1 (n + 1)) ∂μ = 0 := by
      rw [integral_sub (hint (n + 2)).integrableOn (hint (n + 1)).integrableOn, hB_eq, sub_self]
    have hnn : ∀ S ∈ B, 0 ≤ S.1 (n + 2) - S.1 (n + 1) := fun S hSB ↦ by
      have h2 : S.1 (n + 1) = 2 := hSB
      rcases hsub S.1 S.2 with ⟨m, hm⟩ | ⟨m, hm⟩ | hm
      · rw [← hm] at h2 ⊢
        by_cases hlt : n + 2 < m + 2
        · rw [rem75TrajPos_of_lt m (by omega) hlt, h2]; norm_num
        · rw [rem75TrajPos_of_ge m (by omega), h2]; norm_num
      · rw [← hm, ex2TrajNeg_of_one_le m (Nat.succ_pos n)] at h2
        linarith [show (0 : ℝ) < 1 / ((m + 1 : ℝ) ^ 2) by positivity]
      · rw [hm, rem75Lim_succ, rem75Lim_succ]; norm_num
    have hnull := measure_support_inter_eq_zero (by trivial : MeasurableSet B)
      ((hint (n + 2)).sub (hint (n + 1))) hnn hsub0
    refine measure_mono_null (fun S hS ↦ ?_) hnull
    have hEq : S.1 = rem75TrajPos n := hS
    refine ⟨?_, ?_⟩
    · change S.1 (n + 2) - S.1 (n + 1) ≠ 0
      rw [hEq, rem75TrajPos_of_ge n le_rfl, rem75TrajPos_of_lt n (Nat.succ_pos n) (by omega)]
      norm_num
    · change S.1 (n + 1) = 2
      rw [hEq, rem75TrajPos_of_lt n (Nat.succ_pos n) (by omega)]
  have hunion : {S : 𝒮.carrier | S.1 ∈ Set.range rem75TrajPos} =
      ⋃ n : ℕ, {S : 𝒮.carrier | S.1 = rem75TrajPos n} := by
    ext S; simp [Set.mem_range, eq_comm]
  rw [hunion]
  exact measure_iUnion_null hsingle

private lemma martingale_null_on_ex2Neg {𝒮 : TrajectorySpace}
    {μ : @Measure 𝒮.carrier ⊤} (hM : IsMartingaleMeasure 𝒮 μ)
    (hcompl : μ ({S : 𝒮.carrier | S.1 ∈ Set.range ex2TrajNeg}ᶜ) = 0) : False := by
  let _ : MeasurableSpace 𝒮.carrier := ⊤
  rcases hM with ⟨hprob, hint, hmart⟩
  let Nset : Set 𝒮.carrier := {S : 𝒮.carrier | S.1 ∈ Set.range ex2TrajNeg}
  have h01 : (∫ S, S.1 1 ∂μ) = ∫ S, S.1 0 ∂μ := by
    simpa only [Measure.restrict_univ] using hmart 0 Set.univ (fun _ _ _ ↦ Iff.rfl)
  have hsub_neg : ∫ S in Nset, (S.1 0 - S.1 1) ∂μ = 0 := by
    have hsplit := integral_add_compl (f := fun S : 𝒮.carrier ↦ S.1 0 - S.1 1)
      (by trivial : MeasurableSet Nset) ((hint 0).sub (hint 1))
    rw [setIntegral_measure_zero _ hcompl, add_zero,
      integral_sub (hint 0) (hint 1), h01, sub_self] at hsplit
    exact hsplit
  have hpos : ∀ S ∈ Nset, 0 < S.1 0 - S.1 1 := fun S ⟨m, hm⟩ ↦ by
    rw [← hm, ex2TrajNeg_zero, ex2TrajNeg_of_one_le m le_rfl]
    have h := show (0 : ℝ) < 1 / ((m + 1 : ℝ) ^ 2) by positivity
    linarith
  have hsupp : Function.support (fun S : 𝒮.carrier ↦ S.1 0 - S.1 1) ∩ Nset = Nset :=
    Set.inter_eq_right.mpr fun S hS ↦ (hpos S hS).ne'
  have hμN : μ Nset = 0 := by
    rw [← hsupp]
    exact measure_support_inter_eq_zero (by trivial : MeasurableSet Nset)
      ((hint 0).sub (hint 1)) (fun S hS ↦ (hpos S hS).le) hsub_neg
  have h1 : (1 : ENNReal) ≤ 0 := calc
    (1 : ENNReal) = μ Set.univ := measure_univ.symm
    _ ≤ μ (Nset ∪ Nsetᶜ) := measure_mono (by simp)
    _ ≤ μ Nset + μ Nsetᶜ := measure_union_le _ _
    _ = 0 := by rw [hμN, hcompl, add_zero]
  exact not_le_of_gt zero_lt_one h1

/-- There is no martingale probability measure on `(rem75Space.carrier, ⊤)`. -/
theorem rem75Space_no_martingale_measure :
    ¬ ∃ μ : @Measure rem75Space.carrier ⊤, IsMartingaleMeasure rem75Space μ := by
  let _ : MeasurableSpace rem75Space.carrier := ⊤
  rintro ⟨μ, hM⟩
  have hpos0 := martingale_null_on_rem75Pos
    (fun S hS ↦ by rcases hS with h | h; exacts [Or.inl h, Or.inr (Or.inl h)]) hM
  refine martingale_null_on_ex2Neg hM (measure_mono_null (fun S hSc ↦ ?_) hpos0)
  exact S.2.resolve_right hSc

/-- The trajectorial completion `trajCompletion rem75Space` consists precisely of `rem75Space`
together with the single limit trajectory `rem75Lim = (1, 2, 2, …)`. -/
theorem mem_trajCompletion_rem75Space_iff {S : ℕ → ℝ} :
    S ∈ trajCompletion rem75Space ↔ S ∈ rem75Space ∨ S = rem75Lim := by
  constructor
  · intro hS
    rcases mem_trajCompletion_iff.mp hS with ⟨seq, hcons, rfl⟩
    rcases hcons.1 1 with ⟨m0, hm0⟩ | ⟨m0, hm0⟩
    · have hpos : ∀ n ≥ 1, seq n ∈ Set.range rem75TrajPos := fun n hn ↦ by
        rcases hcons.1 n with h | ⟨k, hk⟩
        · exact h
        · exfalso
          have h1 : seq n 1 = seq 1 1 :=
            (diagLimit_eq_of_le hcons hn).symm.trans (diagLimit_eq_of_le hcons le_rfl)
          rw [← hk, ← hm0, rem75TrajPos_one] at h1
          linarith [ex2TrajNeg_one_lt_one k]
      by_cases h4 : ∃ N, diagLimit seq N = 4
      · rcases h4 with ⟨N, hN⟩
        have hN1 : 1 ≤ N := by
          by_contra hlt; obtain rfl : N = 0 := by omega
          have h0 : diagLimit seq 0 = 1 := by
            rw [diagLimit_apply]; exact rem75Space.eval_zero (hcons.1 0)
          linarith
        rcases hpos N hN1 with ⟨m, hm⟩
        have hmN : m + 2 ≤ N := by
          by_contra hlt
          rw [diagLimit_apply, ← hm, rem75TrajPos_of_lt m hN1 (by omega)] at hN
          norm_num at hN
        refine Or.inl (Or.inl ⟨m, ?_⟩)
        ext i
        by_cases hiN : i ≤ N
        · rw [diagLimit_eq_of_le hcons hiN, ← hm]
        · have hagree : ∀ k ≤ N, seq i k = rem75TrajPos m k := fun k hk ↦ by
            rw [← diagLimit_eq_of_le hcons (hk.trans (Nat.le_of_not_ge hiN)),
              diagLimit_eq_of_le hcons hk, ← hm]
          rcases hpos i (by omega) with ⟨m', hm'⟩
          have h4' : rem75TrajPos m' (m + 2) = 4 := by
            rw [hm', hagree (m + 2) hmN, rem75TrajPos_of_ge m le_rfl]
          have h2' : rem75TrajPos m' (m + 1) = 2 := by
            rw [hm', hagree (m + 1) (by omega), rem75TrajPos_of_lt m (Nat.succ_pos m) (by omega)]
          have hle1 : m' ≤ m := by
            by_contra hgt; rw [rem75TrajPos_of_lt m' (by omega) (by omega)] at h4'; norm_num at h4'
          have hle2 : m ≤ m' := by
            by_contra hlt; rw [rem75TrajPos_of_ge m' (by omega)] at h2'; norm_num at h2'
          rw [diagLimit_apply, ← hm', Nat.le_antisymm hle1 hle2]
      · push Not at h4
        refine Or.inr ?_
        ext i
        rcases Nat.eq_zero_or_pos i with rfl | hi1
        · rw [diagLimit_apply]; exact (rem75Space.eval_zero (hcons.1 0)).trans rem75Lim_zero.symm
        · have hi0 : i ≠ 0 := by omega
          rcases hpos i hi1 with ⟨m, hm⟩
          by_cases hlt : i < m + 2
          · rw [diagLimit_apply, ← hm, rem75TrajPos_of_lt m hi1 hlt, rem75Lim_def]; simp [hi0]
          · exfalso; apply h4 i
            rw [diagLimit_apply, ← hm, rem75TrajPos_of_ge m (by omega)]
    · refine Or.inl (Or.inr ⟨m0, ?_⟩)
      ext i
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [diagLimit_apply]
        exact (ex2TrajNeg_zero m0).trans (rem75Space.eval_zero (hcons.1 0)).symm
      · have h1 : seq i 1 = ex2TrajNeg m0 1 := by
          rw [← diagLimit_eq_of_le hcons hi1, diagLimit_eq_of_le hcons le_rfl, ← hm0]
        rcases hcons.1 i with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [← hk, rem75TrajPos_one] at h1; linarith [ex2TrajNeg_one_lt_one m0]
        · have hkm : k = m0 := ex2TrajNeg_injective (by
            have hk1 : ex2TrajNeg k 1 = ex2TrajNeg m0 1 := by rw [hk, h1]
            exact congrArg ex2TrajNeg (ex2TrajNeg_eq_of_eval_one hk1))
          rw [diagLimit_apply, ← hk, hkm]
  · rintro (hS | rfl)
    · exact subset_trajCompletion rem75Space hS
    · exact mem_trajCompletion_iff.mpr
        ⟨rem75TrajPos, rem75TrajPos_consistent, diagLimit_rem75TrajPos.symm⟩

/-- In the trajectorial completion `trajCompletion rem75Space`, the newly added trajectory
`(1, 2, 2, …)` is not an `Ī`-null set (its outer integral is at least `1/2`). -/
theorem rem75Completion_not_isNullSet_lim :
    ¬ IsNullSet (trajCompletion rem75Space) {rem75Lim} := by
  have hhalf : ((1 / 2 : ℝ) : EReal) ≤
      overlineI0 (trajCompletion rem75Space) (indicatorEReal {rem75Lim}) :=
    overlineI0_ge_half_of_opposite_steps
      (subset_trajCompletion rem75Space (Or.inr ⟨0, rfl⟩))
      ((isUpDownNode_trajCompletion_iff (Or.inr ⟨0, rfl⟩) 0).mpr
        (rem75Space_isUpDownNode_zero (Or.inr ⟨0, rfl⟩)))
      (mem_trajCompletion_rem75Space_iff.mpr (Or.inr rfl))
      (subset_trajCompletion rem75Space (Or.inr ⟨0, rfl⟩))
      (fun k hk ↦ by
        have hk0 : k ≠ 0 := by omega
        simp [delta_def, rem75Lim_def, hk0])
      (by rw [delta_ex2TrajNeg_zero]; simp [delta_def, rem75Lim_def]; norm_num)
      (by rw [indicatorEReal_of_mem (Set.mem_singleton rem75Lim)])
  intro hnull
  rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def] at hnull
  rw [hnull] at hhalf
  have hreal : (1 / 2 : ℝ) ≤ 0 := EReal.coe_le_coe_iff.mp hhalf
  norm_num at hreal

/-- Every martingale probability measure on `(trajCompletion rem75Space).carrier` assigns strictly
positive probability to the newly added trajectory `rem75Lim = (1, 2, 2, …)`. -/
theorem rem75Completion_martingale_measure_pos_lim
    (μ : @Measure (trajCompletion rem75Space).carrier ⊤)
    (hM : IsMartingaleMeasure (trajCompletion rem75Space) μ) :
    0 < μ {S : (trajCompletion rem75Space).carrier | S.1 = rem75Lim} := by
  let _ : MeasurableSpace (trajCompletion rem75Space).carrier := ⊤
  by_contra hnot
  have hlim0 : μ {S : (trajCompletion rem75Space).carrier | S.1 = rem75Lim} = 0 :=
    nonpos_iff_eq_zero.mp (le_of_not_gt hnot)
  have hsub : ∀ S ∈ trajCompletion rem75Space,
      S ∈ Set.range rem75TrajPos ∨ S ∈ Set.range ex2TrajNeg ∨ S = rem75Lim := fun S hS ↦ by
    rcases mem_trajCompletion_rem75Space_iff.mp hS with (h | h) | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr h)]
  have hpos0 := martingale_null_on_rem75Pos hsub hM
  refine martingale_null_on_ex2Neg hM ?_
  have hcov : ({S : (trajCompletion rem75Space).carrier | S.1 ∈ Set.range ex2TrajNeg}ᶜ) ⊆
      {S | S.1 ∈ Set.range rem75TrajPos} ∪ {S | S.1 = rem75Lim} := by
    intro S hSc
    rcases hsub S.1 S.2 with h | h | h
    · exact Or.inl h
    · exact absurd h hSc
    · exact Or.inr h
  exact measure_mono_null hcov (measure_union_null hpos0 hlim0)

/-- The trajectorial completion `trajCompletion rem75Space` admits infinitely many distinct
martingale probability measures. -/
theorem rem75Completion_infinite_martingale_measures :
    {μ : @Measure (trajCompletion rem75Space).carrier ⊤ |
      IsMartingaleMeasure (trajCompletion rem75Space) μ}.Infinite := by
  let _ : MeasurableSpace (trajCompletion rem75Space).carrier := ⊤
  have : MeasurableSingletonClass (trajCompletion rem75Space).carrier := ⟨fun _ ↦ trivial⟩
  let ptLim : (trajCompletion rem75Space).carrier :=
    ⟨rem75Lim, mem_trajCompletion_rem75Space_iff.mpr (Or.inr rfl)⟩
  let ptNeg : ℕ → (trajCompletion rem75Space).carrier := fun n ↦
    ⟨ex2TrajNeg n, subset_trajCompletion rem75Space (Or.inr ⟨n, rfl⟩)⟩
  let p : ℕ → ℝ := fun n ↦ 1 / ((n + 1 : ℝ) ^ 2 + 1)
  let q : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) ^ 2) / ((n + 1 : ℝ) ^ 2 + 1)
  let μseq : ℕ → Measure (trajCompletion rem75Space).carrier := fun n ↦
    ENNReal.ofReal (p n) • Measure.dirac ptLim + ENNReal.ofReal (q n) • Measure.dirac (ptNeg n)
  have hp_pos : ∀ n, 0 < p n := fun n ↦ by dsimp [p]; positivity
  have hq_pos : ∀ n, 0 < q n := fun n ↦ by dsimp [q]; positivity
  have hpq : ∀ n, p n + q n = 1 := fun n ↦ by
    dsimp [p, q]; have hden : ((n + 1 : ℝ) ^ 2 + 1) ≠ 0 := by positivity
    field_simp [hden]; ring
  have hmem : ∀ n, IsMartingaleMeasure (trajCompletion rem75Space) (μseq n) := fun n ↦ by
    have hprob : IsProbabilityMeasure (μseq n) := ⟨by
      simp only [μseq, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ← ENNReal.ofReal_add (hp_pos n).le (hq_pos n).le, hpq n, ENNReal.ofReal_one]⟩
    have hint : ∀ j, Integrable (fun S : (trajCompletion rem75Space).carrier ↦ S.1 j) (μseq n) :=
      fun _ ↦ ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    refine ⟨hprob, hint, fun j A hAdet ↦ ?_⟩
    have hsm : ∀ k, StronglyMeasurable (fun S : (trajCompletion rem75Space).carrier ↦ S.1 k) :=
      fun k ↦ (show Measurable (fun S : (trajCompletion rem75Space).carrier ↦ S.1 k) from
        fun _ _ ↦ trivial).stronglyMeasurable
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · by_cases hLim : ptLim ∈ A
      · have hA_univ : A = Set.univ := Set.eq_univ_iff_forall.mpr fun S ↦
          (hAdet S ptLim fun k hk ↦ by
            obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
            exact ((trajCompletion rem75Space).eval_zero S.2).trans
              ((trajCompletion rem75Space).eval_zero ptLim.2).symm).mpr hLim
        rw [hA_univ, Measure.restrict_univ]
        have hcalc : ∀ k, (∫ S, S.1 k ∂μseq n) = p n * ptLim.1 k + q n * (ptNeg n).1 k := fun k ↦ by
          have hi1 : Integrable (fun S : (trajCompletion rem75Space).carrier ↦ S.1 k)
              (ENNReal.ofReal (p n) • Measure.dirac ptLim) :=
            (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
          have hi2 : Integrable (fun S : (trajCompletion rem75Space).carrier ↦ S.1 k)
              (ENNReal.ofReal (q n) • Measure.dirac (ptNeg n)) :=
            (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
          rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
            integral_dirac' _ ptLim (hsm k), integral_dirac' _ (ptNeg n) (hsm k),
            ENNReal.toReal_ofReal (hp_pos n).le, ENNReal.toReal_ofReal (hq_pos n).le,
            smul_eq_mul, smul_eq_mul]
        rw [hcalc 1, hcalc 0]
        change p n * rem75Lim 1 + q n * ex2TrajNeg n 1 = p n * rem75Lim 0 + q n * ex2TrajNeg n 0
        rw [rem75Lim_succ 0, rem75Lim_zero, ex2TrajNeg_of_one_le n le_rfl, ex2TrajNeg_zero]
        dsimp [p, q]
        have hden1 : (n + 1 : ℝ) ^ 2 + 1 ≠ 0 := by positivity
        have hden2 : (n + 1 : ℝ) ^ 2 ≠ 0 := by positivity
        field_simp [hden1, hden2]; ring
      · have hA_empty : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun S hS ↦
          hLim ((hAdet S ptLim fun k hk ↦ by
            obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
            exact ((trajCompletion rem75Space).eval_zero S.2).trans
              ((trajCompletion rem75Space).eval_zero ptLim.2).symm).mp hS)
        rw [hA_empty]; simp
    · have hae : (fun S : (trajCompletion rem75Space).carrier ↦ S.1 (j + 1)) =ᵐ[(μseq n).restrict A]
          fun S ↦ S.1 j := by
        rw [Filter.EventuallyEq, ae_iff]
        have hsub0 : {S : (trajCompletion rem75Space).carrier | ¬ S.1 (j + 1) = S.1 j} ∩ A ⊆
            ({ptLim, ptNeg n}ᶜ : Set _) := by
          rintro S ⟨hne, _⟩ (rfl | rfl)
          · apply hne; change rem75Lim (j + 1) = rem75Lim j
            obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj1); rfl
          · apply hne; change ex2TrajNeg n (j + 1) = ex2TrajNeg n j
            rw [ex2TrajNeg_of_one_le n (by omega), ex2TrajNeg_of_one_le n hj1]
        rw [Measure.restrict_apply (by trivial)]
        refine measure_mono_null hsub0 ?_
        simp [μseq]
      exact integral_congr_ae hae
  have hinj : Function.Injective μseq := fun m n hEq ↦ by
    by_contra hne
    have heval := congrArg (fun ν : Measure _ ↦ ν {ptNeg m}) hEq
    have hneq_lim : ptLim ≠ ptNeg m := fun h ↦ by
      have h1 := congr_fun (congrArg Subtype.val h) 1
      change rem75Lim 1 = ex2TrajNeg m 1 at h1
      rw [rem75Lim_succ 0] at h1; linarith [ex2TrajNeg_one_lt_one m]
    have hneq_neg : ptNeg n ≠ ptNeg m := fun h ↦
      hne (ex2TrajNeg_injective (congrArg Subtype.val h)).symm
    have hq0 : q m ≤ 0 := by simpa [μseq, hneq_lim, hneq_neg] using heval
    exact not_le_of_gt (hq_pos m) hq0
  exact Set.infinite_of_injective_forall_mem hinj hmem

end Papers.arxiv_2312_14445
