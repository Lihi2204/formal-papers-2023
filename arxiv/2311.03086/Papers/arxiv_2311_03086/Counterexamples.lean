module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Adriana C. Briozzo,
   Stanislav N. Kharin, Targyn A. Nauryz, "Mathematical modeling of heat process in a
   cylindrical domain with nonlinear thermal coefficients and a heat source on the axis",
   arXiv:2311.03086v1, https://arxiv.org/abs/2311.03086. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03086.FixedPoint

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples for Formalization Notes

Formal counterexamples and disproofs establishing every divergence documented in
`Papers/arxiv_2311_03086/README.md#formalization-notes` under the paper's genuine standing
assumptions:

1. Incompatibility of the temperature-dependent conductivity law `(e24)` with the power-law
   bounds `(e36)` and `(e38)` on `[0, α₀]` and `[α₀, ∞)`.
2. Failure of Lemma 1 inequalities `(e45-1)` and `(e47)` when `ξ ≤ α₀` (`ξ = 1 / 2 < 1 = α₀`).
3. Counterexamples to the printed Lemma 5 bounds `Phi2Paper` (`ePhi2`) and `Phi1Paper` (`ePhi1`),
   alongside the corrected bounds `Phi1_le_Phi` and `Phi_le_Phi2`.
4. Non-existence of parameters satisfying the repaired `Phi1`/`Phi2` root-bracketing hypothesis
   and lack of solutions under the literal printed hypothesis `hipPhi1Phi2`.
5. Universal violation `1 < A₂` of the printed Theorem 3 contraction hypothesis `A2 < 1`.
6. Invalidity of the similarity arguments printed in Theorem 4 versus the corrected similarity
   coordinate `r² / (4 a² α₀ t)`.

## Main declarations

* `Phi1_le_Phi`, `Phi_le_Phi2`: Repaired Lemma 5 bounds derived directly from Lemma 1.
* `e24_incompatible_with_e36`, `e24_incompatible_with_e38`: Note 1 disproofs.
* `lemma1_prose_e45_e47_fail_below_alpha0`: Note 2 counterexample.
* `exists_counterexample_Phi2Paper`, `exists_counterexample_Phi1Paper`: Note 3 counterexamples.
* `not_exists_hipPhi1Phi2_repaired`, `theorem2_literal_hipPhi1Phi2_no_root`: Note 4 disproofs.
* `A2_paper_gt_one`: Note 5 universal disproof.
* `thm4_paper_similarity_arg_invalid`: Note 6 disproof.
-/

public section

namespace Papers.arxiv_2311_03086

open Filter MeasureTheory Set

open scoped BoundedContinuousFunction Topology

section Helpers

private noncomputable def powL1 (μ val : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  fun _ s => val * s ^ (-μ)

private noncomputable def powN1 (ν val : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  fun _ s => val * s ^ (-ν)

private noncomputable def powL2 (β val : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  fun _ s => val * s ^ β

private noncomputable def powN2 (σ val : ℝ) : (ℝ → ℝ) → ℝ → ℝ :=
  fun _ s => val * s ^ σ

private theorem continuousOn_rpow_Ioc {α₀ p val : ℝ} :
    ContinuousOn (fun s : ℝ => val * s ^ p) (Set.Ioc 0 α₀) :=
  continuousOn_const.mul fun s hs =>
    (Real.continuousAt_rpow_const s p (Or.inl hs.1.ne')).continuousWithinAt

private theorem continuousOn_rpow_Ici {α₀ p val : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (fun s : ℝ => val * s ^ p) (Set.Ici α₀) :=
  continuousOn_const.mul fun s hs =>
    (Real.continuousAt_rpow_const s p (Or.inl (hα₀.trans_le hs).ne')).continuousWithinAt

private theorem pow_hasIntervalBounds (c : GrowthExponents) {αmin αmax : ℝ} (hαmin : 0 < αmin) :
    HasIntervalBounds c (powL1 c.μ c.L1m) (powN1 c.ν c.N1m)
      (powL2 c.β c.L2m) (powN2 c.σ c.N2m) αmin αmax := by
  have hIcc_nonneg : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₁ g₁ : ℝ → ℝ,
      ContinuousOn f₁ (Set.Icc 0 α₀) → ContinuousOn g₁ (Set.Icc 0 α₀) →
      0 ≤ sSup ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) := by
    intro α₀ hmem f₁ g₁ hf₁ hg₁
    have hbdd : BddAbove ((fun τ => |f₁ τ - g₁ τ|) '' Set.Icc 0 α₀) :=
      (isCompact_Icc.image_of_continuousOn (hf₁.sub hg₁).abs).bddAbove
    exact le_trans (abs_nonneg _)
      (le_csSup hbdd ⟨0, Set.left_mem_Icc.2 (hαmin.trans_le hmem.1).le, rfl⟩)
  have hIci_nonneg : ∀ α₀ ∈ Set.Icc αmin αmax, ∀ f₂ g₂ : ℝ → ℝ,
      BddAbove ((fun τ => |f₂ τ|) '' Set.Ici α₀) →
      BddAbove ((fun τ => |g₂ τ|) '' Set.Ici α₀) →
      0 ≤ sSup ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀) := by
    intro α₀ _ f₂ g₂ ⟨M₁, hM₁⟩ ⟨M₂, hM₂⟩
    have hbdd : BddAbove ((fun τ => |f₂ τ - g₂ τ|) '' Set.Ici α₀) := by
      refine ⟨M₁ + M₂, ?_⟩
      rintro y ⟨τ, hτ, rfl⟩
      exact (abs_sub _ _).trans (add_le_add (hM₁ ⟨τ, hτ, rfl⟩) (hM₂ ⟨τ, hτ, rfl⟩))
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨α₀, le_rfl, rfl⟩)
  refine
    { L1_cont := fun _ _ _ _ => continuousOn_rpow_Ioc
      N1_cont := fun _ _ _ _ => continuousOn_rpow_Ioc
      L2_cont := fun _ hmem _ _ _ => continuousOn_rpow_Ici (hαmin.trans_le hmem.1)
      N2_cont := fun _ hmem _ _ _ => continuousOn_rpow_Ici (hαmin.trans_le hmem.1)
      L1_bounds := fun _ _ _ _ η hη =>
        ⟨le_rfl, mul_le_mul_of_nonneg_right c.L1m_le_L1M (Real.rpow_nonneg hη.1.le _)⟩
      N1_bounds := fun _ _ _ _ η hη =>
        ⟨le_rfl, mul_le_mul_of_nonneg_right c.N1m_le_N1M (Real.rpow_nonneg hη.1.le _)⟩
      L2_bounds := fun _ hmem _ _ _ ξ hξ =>
        ⟨le_rfl, mul_le_mul_of_nonneg_right c.L2m_le_L2M
          (Real.rpow_nonneg ((hαmin.trans_le (hmem.1.trans hξ)).le) _)⟩
      N2_bounds := fun _ hmem _ _ _ ξ hξ =>
        ⟨le_rfl, mul_le_mul_of_nonneg_right c.N2m_le_N2M
          (Real.rpow_nonneg ((hαmin.trans_le (hmem.1.trans hξ)).le) _)⟩
      L1_lip := fun α₀ hmem f₁ g₁ hf₁ hg₁ _ _ => by
        dsimp only [powL1]; rw [sub_self, abs_zero]
        exact mul_nonneg c.L1Bar_nonneg (hIcc_nonneg α₀ hmem f₁ g₁ hf₁ hg₁)
      N1_lip := fun α₀ hmem f₁ g₁ hf₁ hg₁ _ _ => by
        dsimp only [powN1]; rw [sub_self, abs_zero]
        exact mul_nonneg c.N1Bar_nonneg (hIcc_nonneg α₀ hmem f₁ g₁ hf₁ hg₁)
      L2_lip := fun α₀ hmem f₂ g₂ _ _ hf₂b hg₂b _ _ => by
        dsimp only [powL2]; rw [sub_self, abs_zero]
        exact mul_nonneg c.L2Bar_nonneg (hIci_nonneg α₀ hmem f₂ g₂ hf₂b hg₂b)
      N2_lip := fun α₀ hmem f₂ g₂ _ _ hf₂b hg₂b _ _ => by
        dsimp only [powN2]; rw [sub_self, abs_zero]
        exact mul_nonneg c.N2Bar_nonneg (hIci_nonneg α₀ hmem f₂ g₂ hf₂b hg₂b) }

private theorem pow_hasFixedAlphaBounds (c : GrowthExponents) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    HasFixedAlphaBounds c (powL1 c.μ c.L1m) (powN1 c.ν c.N1m)
      (powL2 c.β c.L2m) (powN2 c.σ c.N2m) α₀ hα₀ :=
  (pow_hasIntervalBounds c hα₀).toFixed (Set.left_mem_Icc.2 le_rfl) hα₀

private noncomputable def unitThermal (lm : ℝ) (hlm : 0 < lm) : ThermalConstants :=
  ⟨1, 4 * Real.pi, 1, 1, 1, lm, 1,
    one_pos, mul_pos (by norm_num) Real.pi_pos, one_pos, one_pos, one_pos, hlm, one_pos⟩

private theorem unitThermal_a (lm : ℝ) (hlm : 0 < lm) : (unitThermal lm hlm).a = 1 := by
  rw [ThermalConstants.a_def]; dsimp only [unitThermal]; norm_num

private theorem unitThermal_DStar (lm : ℝ) (hlm : 0 < lm) :
    (unitThermal lm hlm).DStar = 1 := by
  rw [ThermalConstants.DStar_def]; dsimp only [unitThermal]; field_simp [Real.pi_ne_zero]

private theorem unitThermal_MStar (lm : ℝ) (hlm : 0 < lm) :
    (unitThermal lm hlm).MStar = lm := by
  rw [ThermalConstants.MStar_def, unitThermal_a]; dsimp only [unitThermal]; norm_num

private noncomputable def stdExponents (L2val B1 B2 : ℝ)
    (hL2 : 0 < L2val) (hB1 : 0 < B1) (hB2 : 0 < B2) : GrowthExponents :=
  ⟨2, 1, 4, 1, 1, 1, 1, 1, L2val, L2val, L2val, L2val, B1, B1, B2, B2,
    by norm_num, one_pos, by norm_num, one_pos, by norm_num,
    one_pos, le_rfl, one_pos, le_rfl, hL2, le_rfl, hL2, le_rfl,
    hB1.le, hB1.le, by linarith, hB2.le, hB2.le, by linarith⟩

private theorem rpow_mu_nu_step {α₀ μ ν : ℝ} (hα₀ : 0 < α₀) :
    α₀ * α₀ ^ (μ - ν + 1) = α₀ ^ (μ - ν + 2) := by
  conv_rhs =>
    rw [show μ - ν + 2 = 1 + (μ - ν + 1) by ring, Real.rpow_add hα₀, Real.rpow_one]

end Helpers

section RepairedLemma5Bounds

/-- Sharp lower bound `Phi1 tc c α₀ ≤ Phi ...` derived from Lemma 1 (`E1_bounds` and
`F2Inf_bounds`). -/
theorem Phi1_le_Phi (tc : ThermalConstants) (c : GrowthExponents)
    {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    (f₁ : C0 α₀) {f₂ : Cb α₀} (hf₂ : f₂ ∈ targetSubset α₀) :
    Phi1 tc c α₀ ≤ Phi tc L₁ N₁ L₂ N₂ α₀ (Set.IccExtend hα₀.le f₁) (Set.IciExtend f₂) := by
  have hE1 := (E1_bounds tc.a_pos hα₀ hb f₁ hα₀.le le_rfl).1
  have hexp1 : α₀ * tc.a * c.N1M / c.L1m * (α₀ ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) =
      tc.a * c.N1M / c.L1m * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) := by
    calc
      α₀ * tc.a * c.N1M / c.L1m * (α₀ ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) =
          tc.a * c.N1M / c.L1m * (α₀ * α₀ ^ (c.μ - c.ν + 1)) / (c.μ - c.ν + 1) := by ring
      _ = tc.a * c.N1M / c.L1m * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) := by
        rw [rpow_mu_nu_step hα₀]
  rw [hexp1] at hE1
  have hD := mul_le_mul_of_nonneg_left hE1 tc.DStar_pos.le
  have hF2 := (F2Inf_bounds tc.a_pos hα₀ hb hf₂).1
  have hlo_pos : 0 < Real.exp (-(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
      α₀ ^ (c.β - c.σ - 2))) / (c.L2M * c.β * α₀ ^ c.β) :=
    div_pos (Real.exp_pos _) (mul_pos (mul_pos c.L2M_pos c.β_pos) (Real.rpow_pos_of_pos hα₀ _))
  have hF2_inv : 1 / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂) ≤
      c.L2M * c.β * α₀ ^ c.β *
        Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) := by
    refine (one_div_le_one_div_of_le hlo_pos hF2).trans_eq ?_
    rw [one_div_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  rw [Phi1_def, Phi_def]
  linarith

/-- Sharp upper bound `Phi ... ≤ Phi2 tc c α₀` derived from Lemma 1 (`E1_bounds` and
`F2Inf_pos_of_raw`). -/
theorem Phi_le_Phi2 (tc : ThermalConstants) (c : GrowthExponents)
    {L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ} {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
    (f₁ : C0 α₀) {f₂ : Cb α₀} (hf₂ : f₂ ∈ targetSubset α₀) :
    Phi tc L₁ N₁ L₂ N₂ α₀ (Set.IccExtend hα₀.le f₁) (Set.IciExtend f₂) ≤ Phi2 tc c α₀ := by
  have hE1 := (E1_bounds tc.a_pos hα₀ hb f₁ hα₀.le le_rfl).2
  have hexp2 : α₀ * tc.a * c.N1m / c.L1M * (α₀ ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) =
      tc.a * c.N1m / c.L1M * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) := by
    calc
      α₀ * tc.a * c.N1m / c.L1M * (α₀ ^ (c.μ - c.ν + 1) / (c.μ - c.ν + 1)) =
          tc.a * c.N1m / c.L1M * (α₀ * α₀ ^ (c.μ - c.ν + 1)) / (c.μ - c.ν + 1) := by ring
      _ = tc.a * c.N1m / c.L1M * α₀ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) := by
        rw [rpow_mu_nu_step hα₀]
  rw [hexp2] at hE1
  have hD := mul_le_mul_of_nonneg_left hE1 tc.DStar_pos.le
  have hF2pos : 0 < F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂) :=
    F2Inf_pos_of_raw tc.a_pos hα₀ _ (hb.L2_cont f₂ hf₂) (hb.N2_cont f₂ hf₂)
      (hb.L2_bounds f₂ hf₂) (hb.N2_bounds f₂ hf₂)
  have hinv_nn : 0 ≤ 1 / F2Inf L₂ N₂ tc.a α₀ (Set.IciExtend f₂) := one_div_nonneg.2 hF2pos.le
  rw [Phi_def, Phi2_def]
  linarith

end RepairedLemma5Bounds

section Erratum1

/-- Physical conductivity `(e24)` is incompatible with the liquid-phase power bound `(e36)` for
every temperature-dependent conductivity function `lam`. -/
theorem e24_incompatible_with_e36 (c : GrowthExponents) {α₀ θm lam0 : ℝ} (hα₀ : 0 < α₀)
    (_hθm : 0 < θm) (_hlam0 : 0 < lam0) (lam : ℝ → ℝ) :
    let L₁ : (ℝ → ℝ) → ℝ → ℝ := fun f η => lam (f η * θm + θm) / lam0
    ¬ (∀ f₁ : C0 α₀, ∀ η ∈ Set.Ioc 0 α₀,
        c.L1m * η ^ (-c.μ) ≤ L₁ (Set.IccExtend hα₀.le f₁) η ∧
          L₁ (Set.IccExtend hα₀.le f₁) η ≤ c.L1M * η ^ (-c.μ)) := by
  intro L₁ hbd
  set K : ℝ := lam θm / lam0
  set u : ℝ := max (1 / α₀) (max 1 ((max K 0 + 1) / c.L1m))
  have hu1 : 1 ≤ u := le_trans (le_max_left _ _) (le_max_right _ _)
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have huα : 1 / α₀ ≤ u := le_max_left _ _
  have huK : (max K 0 + 1) / c.L1m ≤ u := le_trans (le_max_right _ _) (le_max_right _ _)
  set η : ℝ := 1 / u
  have hη_pos : 0 < η := one_div_pos.2 hu_pos
  have hη_le : η ≤ α₀ := by
    rw [show η = u⁻¹ from one_div u]
    exact (inv_le_comm₀ hu_pos hα₀).2 (by simpa [one_div] using huα)
  have h := (hbd (0 : C0 α₀) η ⟨hη_pos, hη_le⟩).1
  have hext : Set.IccExtend hα₀.le (0 : C0 α₀) η = 0 := by
    rw [Set.IccExtend_of_mem hα₀.le (0 : C0 α₀) ⟨hη_pos.le, hη_le⟩]; simp
  have hL : L₁ (Set.IccExtend hα₀.le (0 : C0 α₀)) η = K := by
    dsimp only [L₁, K]; rw [hext, zero_mul, zero_add]
  have hpow : u ≤ η ^ (-c.μ) := by
    rw [Real.rpow_neg hη_pos.le, ← Real.inv_rpow hη_pos.le, show η⁻¹ = u by simp [η]]
    exact (Real.rpow_one u).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hu1 c.one_lt_μ.le)
  have hbig : max K 0 + 1 ≤ c.L1m * η ^ (-c.μ) := by
    calc
      max K 0 + 1 = c.L1m * ((max K 0 + 1) / c.L1m) := by field_simp [c.L1m_pos.ne']
      _ ≤ c.L1m * u := mul_le_mul_of_nonneg_left huK c.L1m_pos.le
      _ ≤ c.L1m * η ^ (-c.μ) := mul_le_mul_of_nonneg_left hpow c.L1m_pos.le
  rw [hL] at h
  linarith [le_max_left K 0]

/-- Physical conductivity `(e24)` is incompatible with the solid-phase power bound `(e38)` for
every temperature-dependent conductivity function `lam`. -/
theorem e24_incompatible_with_e38 (c : GrowthExponents) {α₀ θm lam0 : ℝ} (_hα₀ : 0 < α₀)
    (_hθm : 0 < θm) (_hlam0 : 0 < lam0) (lam : ℝ → ℝ) :
    let L₂ : (ℝ → ℝ) → ℝ → ℝ := fun f ξ => lam (f ξ * θm + θm) / lam0
    ¬ (∀ f₂ ∈ targetSubset α₀, ∀ ξ ∈ Set.Ici α₀,
        c.L2m * ξ ^ c.β ≤ L₂ (Set.IciExtend f₂) ξ ∧
          L₂ (Set.IciExtend f₂) ξ ≤ c.L2M * ξ ^ c.β) := by
  intro L₂ hbd
  let g : Set.Ici α₀ → ℝ := fun ξ => -min 1 (ξ.1 - α₀)
  have hcont : Continuous g :=
    (continuous_const.min (continuous_subtype_val.sub continuous_const)).neg
  have hbd_g : ∀ x y : Set.Ici α₀, dist (g x) (g y) ≤ 1 := fun x y => by
    have hx0 : 0 ≤ min 1 (x.1 - α₀) := le_min zero_le_one (sub_nonneg.2 x.2)
    have hy0 : 0 ≤ min 1 (y.1 - α₀) := le_min zero_le_one (sub_nonneg.2 y.2)
    have hx1 : min 1 (x.1 - α₀) ≤ 1 := min_le_left _ _
    have hy1 : min 1 (y.1 - α₀) ≤ 1 := min_le_left _ _
    rw [Real.dist_eq]; dsimp only [g]; exact abs_le.2 ⟨by linarith, by linarith⟩
  let f₂ : Cb α₀ := BoundedContinuousFunction.mkOfBound ⟨g, hcont⟩ 1 hbd_g
  have hf₂_apply : ∀ ξ : Set.Ici α₀, f₂ ξ = -min 1 (ξ.1 - α₀) := fun ξ => by
    dsimp only [f₂]; rw [BoundedContinuousFunction.mkOfBound_coe]; rfl
  have hf₂_mem : f₂ ∈ targetSubset α₀ := by
    rw [mem_targetSubset_iff]
    refine ⟨?_, ?_⟩
    · rw [hf₂_apply ⟨α₀, le_rfl⟩, sub_self, min_eq_right zero_le_one, neg_zero]
    · have hev : ∀ᶠ ξ : Set.Ici α₀ in atTop, f₂ ξ = -1 := by
        rw [eventually_atTop]
        refine ⟨⟨α₀ + 1, Set.mem_Ici.2 (by linarith)⟩, fun ξ hξ => ?_⟩
        rw [hf₂_apply ξ, min_eq_left (by linarith [show α₀ + 1 ≤ ξ.1 from hξ])]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
  set K : ℝ := lam 0 / lam0
  set ξ : ℝ := max (α₀ + 1) (max 1 ((max K 0 + 1) / c.L2m))
  have hξ_ge1 : α₀ + 1 ≤ ξ := le_max_left _ _
  have hξ_mem : ξ ∈ Set.Ici α₀ := Set.mem_Ici.2 (by linarith)
  have hξ1 : 1 ≤ ξ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hξK : (max K 0 + 1) / c.L2m ≤ ξ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hext : Set.IciExtend f₂ ξ = -1 := by
    rw [Set.IciExtend_of_mem f₂ hξ_mem, hf₂_apply ⟨ξ, hξ_mem⟩,
      min_eq_left (by linarith : 1 ≤ ξ - α₀)]
  have hL : L₂ (Set.IciExtend f₂) ξ = K := by dsimp only [L₂, K]; rw [hext]; ring_nf
  have h := (hbd f₂ hf₂_mem ξ hξ_mem).1
  have hpow : ξ ≤ ξ ^ c.β :=
    (Real.rpow_one ξ).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le hξ1 (by linarith [c.two_lt_β]))
  have hbig : max K 0 + 1 ≤ c.L2m * ξ ^ c.β := by
    calc
      max K 0 + 1 = c.L2m * ((max K 0 + 1) / c.L2m) := by field_simp [c.L2m_pos.ne']
      _ ≤ c.L2m * ξ := mul_le_mul_of_nonneg_left hξK c.L2m_pos.le
      _ ≤ c.L2m * ξ ^ c.β := mul_le_mul_of_nonneg_left hpow c.L2m_pos.le
  rw [hL] at h
  linarith [le_max_left K 0]

end Erratum1

section Erratum2

/-- Counterexample showing that Lemma 1 bounds `(e45-1)` and `(e47)` fail for `ξ ≤ α₀` even
under full `HasFixedAlphaBounds` (`e36`–`e43`) on `[0, α₀]` and `[α₀, ∞)`. -/
theorem lemma1_prose_e45_e47_fail_below_alpha0 :
    ∃ (tc : ThermalConstants) (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
      (α₀ ξ : ℝ) (hα₀ : 0 < α₀) (_ : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
      (f₂ : Cb α₀) (_ : f₂ ∈ targetSubset α₀),
      0 < ξ ∧ ξ ≤ α₀ ∧
      ¬ (E2 L₂ N₂ tc.a α₀ ξ (Set.IciExtend f₂) ≤
          Real.exp (-(α₀ * tc.a / (c.β - c.σ - 1) * (c.N2m / c.L2M) *
            (1 / α₀ ^ (c.β - c.σ - 1) - 1 / ξ ^ (c.β - c.σ - 1))))) ∧
      ¬ (Real.exp (-(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
            α₀ ^ (c.β - c.σ - 2))) / (c.L2M * c.β) *
            (1 / α₀ ^ c.β - 1 / ξ ^ c.β) ≤
          F2 L₂ N₂ tc.a α₀ ξ (Set.IciExtend f₂)) := by
  let tc : ThermalConstants := ⟨1, 1, 1, 1, 1, 1, 1,
    one_pos, one_pos, one_pos, one_pos, one_pos, one_pos, one_pos⟩
  let c : GrowthExponents := ⟨2, 1, 4, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 0, 1, 0,
    by norm_num, one_pos, by norm_num, one_pos, by norm_num,
    one_pos, le_rfl, one_pos, le_rfl, one_pos, by norm_num, one_pos, by norm_num,
    zero_le_one, le_rfl, by norm_num, zero_le_one, le_rfl, by norm_num⟩
  let L₁ : (ℝ → ℝ) → ℝ → ℝ := powL1 2 1
  let N₁ : (ℝ → ℝ) → ℝ → ℝ := powN1 1 1
  let L₂ : (ℝ → ℝ) → ℝ → ℝ := fun _ s => s ^ 4
  let N₂ : (ℝ → ℝ) → ℝ → ℝ := fun _ s => 2 * s
  have ha : tc.a = 1 := by rw [tc.a_def]; norm_num
  have hb : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ 1 one_pos :=
    { L1_cont := fun _ => continuousOn_rpow_Ioc
      N1_cont := fun _ => continuousOn_rpow_Ioc
      L2_cont := fun _ _ => (continuous_pow 4).continuousOn
      N2_cont := fun _ _ => (continuous_const.mul continuous_id).continuousOn
      L1_bounds := fun _ _ _ => ⟨le_rfl, le_rfl⟩
      N1_bounds := fun _ _ _ => ⟨le_rfl, le_rfl⟩
      L2_bounds := fun _ _ ξ hξ => by
        dsimp only [L₂, c]; rw [show ξ ^ (4 : ℝ) = ξ ^ 4 by simp, one_mul]
        exact ⟨le_rfl, by linarith [pow_nonneg (le_trans zero_le_one hξ) 4]⟩
      N2_bounds := fun _ _ ξ hξ => by
        dsimp only [N₂, c]
        have hξ0 : 0 ≤ ξ := le_trans zero_le_one hξ
        rw [Real.rpow_one, one_mul]
        exact ⟨by linarith, le_rfl⟩
      L1_lip := fun _ _ _ _ => by
        dsimp only [L₁, powL1, c]; rw [sub_self, abs_zero, one_mul]; exact dist_nonneg
      N1_lip := fun _ _ _ _ => by
        dsimp only [N₁, powN1, c]; rw [sub_self, abs_zero, zero_mul]
      L2_lip := fun _ _ _ _ _ _ => by
        dsimp only [L₂, c]; rw [sub_self, abs_zero, one_mul]; exact dist_nonneg
      N2_lip := fun _ _ _ _ _ _ => by
        dsimp only [N₂, c]; rw [sub_self, abs_zero, zero_mul] }
  obtain ⟨f₂, hf₂⟩ := nonempty_targetSubset (1 : ℝ)
  have hnot : (0 : ℝ) ∉ Set.uIcc (1 / 2 : ℝ) 1 := by
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]; intro hm; linarith [hm.1]
  refine ⟨tc, c, L₁, N₁, L₂, N₂, 1, 1 / 2, one_pos, hb, f₂, hf₂,
    by norm_num, by norm_num, ?_, ?_⟩
  · have hint_eq : ∀ s ∈ Set.uIcc (1 / 2 : ℝ) 1,
        N₂ (Set.IciExtend f₂) s / L₂ (Set.IciExtend f₂) s = 2 * s ^ (-3 : ℝ) := by
      intro s hs
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
      dsimp only [N₂, L₂]
      rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast]
      field_simp [hs0.ne']
    have hI : ∫ s in (1 / 2 : ℝ)..1, N₂ (Set.IciExtend f₂) s / L₂ (Set.IciExtend f₂) s = 3 := by
      rw [intervalIntegral.integral_congr hint_eq, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
      norm_num
    have hE2 : E2 L₂ N₂ tc.a 1 (1 / 2) (Set.IciExtend f₂) = Real.exp 3 := by
      rw [E2_def, ha, intervalIntegral.integral_symm (1 / 2) 1, hI]; norm_num
    have hrhs : Real.exp (-((1 : ℝ) * tc.a / (c.β - c.σ - 1) * (c.N2m / c.L2M) *
        (1 / (1 : ℝ) ^ (c.β - c.σ - 1) - 1 / (1 / 2 : ℝ) ^ (c.β - c.σ - 1)))) =
        Real.exp (3 / 4) := by dsimp only [c]; rw [ha]; norm_num
    rw [hE2, hrhs, not_le, Real.exp_lt_exp]; norm_num
  · have hE2_ge : ∀ s ∈ Set.Icc (1 / 2 : ℝ) 1, 1 ≤ E2 L₂ N₂ tc.a 1 s (Set.IciExtend f₂) := by
      intro s hs
      rw [E2_def, ha, intervalIntegral.integral_symm s 1, Real.one_le_exp_iff]
      have hint_nn : 0 ≤ ∫ t in s..1, N₂ (Set.IciExtend f₂) t / L₂ (Set.IciExtend f₂) t := by
        refine intervalIntegral.integral_nonneg hs.2 fun t ht => ?_
        have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (hs.1.trans ht.1)
        dsimp only [N₂, L₂]; exact div_nonneg (by linarith) (pow_nonneg ht0.le 4)
      nlinarith
    have hint1 : IntervalIntegrable (fun s : ℝ => s ^ (-5 : ℝ)) volume (1 / 2) 1 :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr hnot)
    have hint2 : IntervalIntegrable
        (fun s => E2 L₂ N₂ tc.a 1 s (Set.IciExtend f₂) / (s * L₂ (Set.IciExtend f₂) s))
        volume (1 / 2) 1 := by
      refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
      have hI : IntervalIntegrable
          (fun t => N₂ (Set.IciExtend f₂) t / L₂ (Set.IciExtend f₂) t) volume (1 / 2) 1 := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by norm_num) ?_
        refine (continuous_const.mul continuous_id).continuousOn.div
          (continuous_pow 4).continuousOn fun t ht => ?_
        exact pow_ne_zero 4 (lt_of_lt_of_le (by norm_num) ht.1).ne'
      have hcont_int : ContinuousOn
          (fun s => ∫ t in (1 : ℝ)..s, N₂ (Set.IciExtend f₂) t / L₂ (Set.IciExtend f₂) t)
          (Set.Icc (1 / 2 : ℝ) 1) := by
        rw [← Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
        exact intervalIntegral.continuousOn_primitive_interval' hI Set.right_mem_uIcc
      have hcont_E2 : ContinuousOn (fun s => E2 L₂ N₂ tc.a 1 s (Set.IciExtend f₂))
          (Set.Icc (1 / 2 : ℝ) 1) := by
        simp_rw [E2_def]
        exact Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hcont_int)
      refine hcont_E2.div (continuousOn_id.mul (continuous_pow 4).continuousOn) fun s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
      dsimp only [L₂]; exact mul_ne_zero hs0.ne' (pow_ne_zero 4 hs0.ne')
    have hmono : (15 / 4 : ℝ) ≤ ∫ s in (1 / 2 : ℝ)..1,
        E2 L₂ N₂ tc.a 1 s (Set.IciExtend f₂) / (s * L₂ (Set.IciExtend f₂) s) := by
      have hI5 : ∫ s in (1 / 2 : ℝ)..1, s ^ (-5 : ℝ) = 15 / 4 := by
        rw [integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]; norm_num
      rw [← hI5]
      refine intervalIntegral.integral_mono_on (by norm_num) hint1 hint2 fun s hs => ?_
      have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
      have hs5 : s ^ (-5 : ℝ) = 1 / (s * L₂ (Set.IciExtend f₂) s) := by
        dsimp only [L₂]
        rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hs0.le, Real.rpow_natCast,
          one_div]
        ring
      rw [hs5]; exact div_le_div_of_nonneg_right (hE2_ge s hs) (mul_pos hs0 (pow_pos hs0 4)).le
    have hF2 : F2 L₂ N₂ tc.a 1 (1 / 2) (Set.IciExtend f₂) ≤ -(15 / 4) := by
      rw [F2_def, intervalIntegral.integral_symm (1 / 2) 1]; linarith
    have hlhs : Real.exp (-(tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) /
          (1 : ℝ) ^ (c.β - c.σ - 2))) / (c.L2M * c.β) *
          (1 / (1 : ℝ) ^ c.β - 1 / (1 / 2 : ℝ) ^ c.β) = -(15 / 8) * Real.exp (-1) := by
      dsimp only [c]; rw [ha]; norm_num; ring
    rw [hlhs, not_le]
    linarith [Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)]

end Erratum2

section Erratum3

/-- Concrete counterexample to the printed upper bound `Phi2Paper` (`ePhi2`) at `α₀ = 1 / 2`. -/
theorem exists_counterexample_Phi2Paper :
    ∃ (tc : ThermalConstants) (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
      (α₀ : ℝ) (hα₀ : 0 < α₀) (_ : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
      (_ : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
      (_ : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
      (f₁ : C0 α₀) (f₂ : Cb α₀) (_ : f₂ ∈ targetSubset α₀),
      Phi2Paper tc c α₀ < Phi tc L₁ N₁ L₂ N₂ α₀ (Set.IccExtend hα₀.le f₁) (Set.IciExtend f₂) := by
  let tc := unitThermal 1 one_pos
  let c := stdExponents (1 / 10000) (1 / 1000) (1 / 10000000000)
    (by norm_num) (by norm_num) (by norm_num)
  have ha : tc.a = 1 := unitThermal_a 1 one_pos
  have hD : tc.DStar = 1 := unitThermal_DStar 1 one_pos
  have hα₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hb := pow_hasFixedAlphaBounds c hα₀
  have hphi_lt : phi tc c (1 / 2) < 1 := by
    rw [phi_def, F1Bar_def, hD, ha]; dsimp only [c, stdExponents]; norm_num
  have hphiHat_lt : phiHat tc c (1 / 2) < 1 := by
    rw [phiHat_def, F2Bar_def, ha]; dsimp only [c, stdExponents]; norm_num
    nlinarith [Real.exp_one_lt_three]
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) :=
    ⟨(phiHat_lt_one_iff tc c hα₀).1 hphiHat_lt, (phi_lt_one_iff tc c hα₀).1 hphi_lt⟩
  have hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c) :=
    (hipQ0_iff_alpha01_lt_alpha02 tc c).2 (lt_trans hmem.1 hmem.2)
  let f₁ : C0 (1 / 2) := f1Sol tc hα₀ hmem.2 hb
  let f₂s : targetSubset (1 / 2) := f2Sol tc hα₀ hmem.1 hb
  refine ⟨tc, c, powL1 c.μ c.L1m, powN1 c.ν c.N1m, powL2 c.β c.L2m, powN2 c.σ c.N2m,
    1 / 2, hα₀, hb, hQ0, hmem, f₁, f₂s.1, f₂s.2, ?_⟩
  have hPhi1 := Phi1_le_Phi tc c hα₀ hb f₁ f₂s.2
  have hPhi2P : Phi2Paper tc c (1 / 2) ≤ 4 / 5 := by
    rw [Phi2Paper_def, hD, ha]; dsimp only [c, stdExponents]; norm_num; rw [Real.exp_neg]
    have hinv : (Real.exp (1 / 4 : ℝ))⁻¹ ≤ (5 / 4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 / 4 : ℝ)])
    linarith
  have hPhi1_gt : (4 / 5 : ℝ) < Phi1 tc c (1 / 2) := by
    rw [Phi1_def, hD, ha]; dsimp only [c, stdExponents]; norm_num
    have he1 : (15 / 16 : ℝ) ≤ Real.exp (-(1 / 16 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 16 : ℝ))]
    linarith [Real.exp_one_lt_three]
  linarith

/-- Concrete counterexample to the printed lower bound `Phi1Paper` (`ePhi1`) at `α₀ = 3`. -/
theorem exists_counterexample_Phi1Paper :
    ∃ (tc : ThermalConstants) (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ)
      (α₀ : ℝ) (hα₀ : 0 < α₀) (_ : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀)
      (_ : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c))
      (_ : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c))
      (f₁ : C0 α₀) (f₂ : Cb α₀) (_ : f₂ ∈ targetSubset α₀),
      Phi tc L₁ N₁ L₂ N₂ α₀ (Set.IccExtend hα₀.le f₁) (Set.IciExtend f₂) < Phi1Paper tc c α₀ := by
  let tc := unitThermal 1 one_pos
  let c := stdExponents (1 / 10 ^ 12) (1 / 10 ^ 6) (1 / 10 ^ 25)
    (by norm_num) (by norm_num) (by norm_num)
  have ha : tc.a = 1 := unitThermal_a 1 one_pos
  have hD : tc.DStar = 1 := unitThermal_DStar 1 one_pos
  have hα₀ : (0 : ℝ) < 3 := by norm_num
  have hb := pow_hasFixedAlphaBounds c hα₀
  have hphi_lt : phi tc c 3 < 1 := by
    rw [phi_def, F1Bar_def, hD, ha]; dsimp only [c, stdExponents]; norm_num
  have hexp6 : Real.exp (1 / 6 : ℝ) < 3 :=
    (Real.exp_lt_exp.2 (by norm_num : (1 / 6 : ℝ) < 1)).trans Real.exp_one_lt_three
  have hphiHat_lt : phiHat tc c 3 < 1 := by
    rw [phiHat_def, F2Bar_def, ha]; dsimp only [c, stdExponents]; norm_num; nlinarith
  have hmem : (3 : ℝ) ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c) :=
    ⟨(phiHat_lt_one_iff tc c hα₀).1 hphiHat_lt, (phi_lt_one_iff tc c hα₀).1 hphi_lt⟩
  have hQ0 : tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c) :=
    (hipQ0_iff_alpha01_lt_alpha02 tc c).2 (lt_trans hmem.1 hmem.2)
  let f₁ : C0 3 := f1Sol tc hα₀ hmem.2 hb
  let f₂s : targetSubset 3 := f2Sol tc hα₀ hmem.1 hb
  refine ⟨tc, c, powL1 c.μ c.L1m, powN1 c.ν c.N1m, powL2 c.β c.L2m, powN2 c.σ c.N2m,
    3, hα₀, hb, hQ0, hmem, f₁, f₂s.1, f₂s.2, ?_⟩
  have hPhi2 := Phi_le_Phi2 tc c hα₀ hb f₁ f₂s.2
  have hPhi2_lt : Phi2 tc c 3 < 1 / 40000 := by
    rw [Phi2_def, hD, ha]; dsimp only [c, stdExponents]; norm_num; rw [Real.exp_neg]
    have he13 : (2.7 : ℝ) ^ 13 < Real.exp 13 := by
      rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num)
    have h40 : (40000 : ℝ) < Real.exp (27 / 2 : ℝ) := by
      have hle : Real.exp (13 : ℝ) ≤ Real.exp (27 / 2 : ℝ) := Real.exp_le_exp.2 (by norm_num)
      linarith [show (40000 : ℝ) < (2.7 : ℝ) ^ 13 by norm_num]
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h40
  have hPhi1P_gt : (1 / 40000 : ℝ) < Phi1Paper tc c 3 := by
    rw [Phi1Paper_def, hD, ha]; dsimp only [c, stdExponents]; norm_num
    have hexp9 : (1 / 19683 : ℝ) < Real.exp (-9 : ℝ) := by
      rw [Real.exp_neg]
      have h9 : Real.exp (9 : ℝ) < 19683 := by
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        calc
          (Real.exp 1) ^ 9 < (3 : ℝ) ^ 9 :=
            pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le (by norm_num)
          _ = 19683 := by norm_num
      rw [← one_div]
      exact one_div_lt_one_div_of_lt (Real.exp_pos _) (by simpa using h9)
    linarith
  linarith

end Erratum3

section Erratum4

/-- No parameters satisfying `α₀₁ < α₀₂` can satisfy the repaired root-bracketing hypothesis
`Phi2(α₀₁) < M* α₀₁² ∧ M* α₀₂² < Phi1(α₀₂)`. -/
theorem not_exists_hipPhi1Phi2_repaired (tc : ThermalConstants) (c : GrowthExponents)
    (h : alpha01 tc c < alpha02 tc c) :
    ¬ (Phi2 tc c (alpha01 tc c) < tc.MStar * (alpha01 tc c) ^ 2 ∧
        tc.MStar * (alpha02 tc c) ^ 2 < Phi1 tc c (alpha02 tc c)) := by
  rintro ⟨h1, h2⟩
  set α₁ := alpha01 tc c
  set α₂ := alpha02 tc c
  have hα₁ : 0 < α₁ := alpha01_pos tc c
  have hM : tc.MStar * α₁ ^ 2 < tc.MStar * α₂ ^ 2 :=
    mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) h) tc.MStar_pos
  have hpow : α₁ ^ (c.μ - c.ν + 2) ≤ α₂ ^ (c.μ - c.ν + 2) :=
    Real.rpow_le_rpow hα₁.le h.le (by linarith [c.ν_lt_μ])
  have hcoef : tc.a * c.N1m / c.L1M ≤ tc.a * c.N1M / c.L1m := by
    have hdiv := div_le_div₀ c.N1M_pos.le c.N1m_le_N1M c.L1m_pos c.L1m_le_L1M
    calc
      tc.a * c.N1m / c.L1M = tc.a * (c.N1m / c.L1M) := by ring
      _ ≤ tc.a * (c.N1M / c.L1m) := mul_le_mul_of_nonneg_left hdiv tc.a_pos.le
      _ = tc.a * c.N1M / c.L1m := by ring
  have hexp_le : tc.a * c.N1m / c.L1M * α₁ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) ≤
      tc.a * c.N1M / c.L1m * α₂ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1) :=
    div_le_div_of_nonneg_right (mul_le_mul hcoef hpow (Real.rpow_nonneg hα₁.le _)
      (div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le) c.L1m_pos.le)) (by linarith [c.ν_lt_μ])
  have hPhi12 : Phi1 tc c α₂ ≤ Phi2 tc c α₁ := by
    rw [Phi1_def, Phi2_def]
    have hsub : 0 ≤ c.L2M * c.β * α₂ ^ c.β *
        Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₂ ^ (c.β - c.σ - 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg c.L2M_pos.le c.β_pos.le)
        (Real.rpow_nonneg (alpha02_pos tc c).le _)) (Real.exp_pos _).le
    have hexp : Real.exp (-(tc.a * c.N1M / c.L1m * α₂ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1))) ≤
        Real.exp (-(tc.a * c.N1m / c.L1M * α₁ ^ (c.μ - c.ν + 2) / (c.μ - c.ν + 1))) :=
      Real.exp_le_exp.2 (neg_le_neg hexp_le)
    linarith [mul_le_mul_of_nonneg_left hexp tc.DStar_pos.le]
  linarith

/-- Under the literal printed hypothesis `hipPhi1Phi2` (`Phi2(α₀₁) < M* α₀₁²` and
`Phi1(α₀₂) < M* α₀₂²`), valid thermal parameters exist where `(hipQ0)` holds yet no root
`α₀ ∈ (α₀₁, α₀₂)` exists. -/
theorem theorem2_literal_hipPhi1Phi2_no_root :
    ∃ (tc : ThermalConstants) (c : GrowthExponents) (L₁ N₁ L₂ N₂ : (ℝ → ℝ) → ℝ → ℝ),
      HasIntervalBounds c L₁ N₁ L₂ N₂ (alpha01 tc c) (alpha02 tc c) ∧
      tc.Q₀ < 2 * Real.pi * tc.lam0 * tc.θm / F1Bar c tc.a (alpha01 tc c) ∧
      (Phi2 tc c (alpha01 tc c) < tc.MStar * (alpha01 tc c) ^ 2 ∧
        Phi1 tc c (alpha02 tc c) < tc.MStar * (alpha02 tc c) ^ 2) ∧
      ∀ α₀ (hα₀_mem : α₀ ∈ Set.Ioo (alpha01 tc c) (alpha02 tc c)) (hα₀ : 0 < α₀)
        (hb' : HasFixedAlphaBounds c L₁ N₁ L₂ N₂ α₀ hα₀),
        Phi tc L₁ N₁ L₂ N₂ α₀ (Set.IccExtend hα₀.le (f1Sol tc hα₀ hα₀_mem.2 hb'))
          (Set.IciExtend (f2Sol tc hα₀ hα₀_mem.1 hb').1) ≠ tc.MStar * α₀ ^ 2 := by
  let tc := unitThermal 5 (by norm_num)
  let c := stdExponents 1 (1 / 10) (1 / 10) one_pos (by norm_num) (by norm_num)
  have ha : tc.a = 1 := unitThermal_a 5 (by norm_num)
  have hD : tc.DStar = 1 := unitThermal_DStar 5 (by norm_num)
  have hM : tc.MStar = 5 := unitThermal_MStar 5 (by norm_num)
  have hphi_lt : phi tc c 1 < 1 := by
    rw [phi_def, F1Bar_def, hD, ha]; dsimp only [c, stdExponents]; norm_num
  have hphiHat_lt : phiHat tc c 1 < 1 := by
    rw [phiHat_def, F2Bar_def, ha]; dsimp only [c, stdExponents]; norm_num
    have hexp : Real.exp (1 / 2 : ℝ) < 3 :=
      (Real.exp_lt_exp.2 (by norm_num : (1 / 2 : ℝ) < 1)).trans Real.exp_one_lt_three
    nlinarith
  have hphiHat_gt : 1 < phiHat tc c (1 / 2) := by
    rw [phiHat_def, F2Bar_def, ha]; dsimp only [c, stdExponents]; norm_num
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h12_lt_a1 : (1 / 2 : ℝ) < alpha01 tc c :=
    (one_lt_phiHat_iff tc c (by norm_num)).1 hphiHat_gt
  have ha1_lt_1 : alpha01 tc c < 1 := (phiHat_lt_one_iff tc c one_pos).1 hphiHat_lt
  have h1_lt_a2 : 1 < alpha02 tc c := (phi_lt_one_iff tc c one_pos).1 hphi_lt
  have ha1_lt_a2 : alpha01 tc c < alpha02 tc c := lt_trans ha1_lt_1 h1_lt_a2
  have hPhi2_le_one : ∀ α₀ : ℝ, 0 < α₀ → Phi2 tc c α₀ ≤ 1 := fun α₀ hα₀ => by
    rw [Phi2_def, hD, one_mul, Real.exp_le_one_iff, neg_nonpos]
    exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N1m_pos.le)
      c.L1M_pos.le) (Real.rpow_nonneg hα₀.le _)) (by linarith [c.ν_lt_μ])
  have hPhi1_le_one : ∀ α₀ : ℝ, 0 < α₀ → Phi1 tc c α₀ ≤ 1 := fun α₀ hα₀ => by
    rw [Phi1_def, hD, one_mul]
    have he1 : Real.exp (-(tc.a * c.N1M / c.L1m * α₀ ^ (c.μ - c.ν + 2) /
        (c.μ - c.ν + 1))) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_nonpos]
      exact div_nonneg (mul_nonneg (div_nonneg (mul_nonneg tc.a_pos.le c.N1M_pos.le)
        c.L1m_pos.le) (Real.rpow_nonneg hα₀.le _)) (by linarith [c.ν_lt_μ])
    have he2 : 0 ≤ c.L2M * c.β * α₀ ^ c.β *
        Real.exp (tc.a / (c.β - c.σ - 1) * (c.N2M / c.L2m) / α₀ ^ (c.β - c.σ - 2)) :=
      mul_nonneg (mul_nonneg (mul_nonneg c.L2M_pos.le c.β_pos.le)
        (Real.rpow_nonneg hα₀.le _)) (Real.exp_pos _).le
    linarith
  refine ⟨tc, c, powL1 c.μ c.L1m, powN1 c.ν c.N1m, powL2 c.β c.L2m, powN2 c.σ c.N2m,
    pow_hasIntervalBounds c (alpha01_pos tc c),
    (hipQ0_iff_alpha01_lt_alpha02 tc c).2 ha1_lt_a2, ⟨?_, ?_⟩, ?_⟩
  · have h5 : (1 : ℝ) < tc.MStar * (alpha01 tc c) ^ 2 := by rw [hM]; nlinarith [h12_lt_a1]
    exact lt_of_le_of_lt (hPhi2_le_one (alpha01 tc c) (alpha01_pos tc c)) h5
  · have h5 : (1 : ℝ) < tc.MStar * (alpha02 tc c) ^ 2 := by
      rw [hM]; nlinarith [lt_trans h12_lt_a1 ha1_lt_a2]
    exact lt_of_le_of_lt (hPhi1_le_one (alpha02 tc c) (alpha02_pos tc c)) h5
  · intro α₀ hα₀_mem hα₀ hb'
    have hle : Phi tc (powL1 c.μ c.L1m) (powN1 c.ν c.N1m) (powL2 c.β c.L2m) (powN2 c.σ c.N2m) α₀
        (Set.IccExtend hα₀.le (f1Sol tc hα₀ hα₀_mem.2 hb'))
        (Set.IciExtend (f2Sol tc hα₀ hα₀_mem.1 hb').1) ≤ 1 :=
      (Phi_le_Phi2 tc c hα₀ hb' (f1Sol tc hα₀ hα₀_mem.2 hb')
        (f2Sol tc hα₀ hα₀_mem.1 hb').2).trans (hPhi2_le_one α₀ hα₀)
    have hlt : (1 : ℝ) < tc.MStar * α₀ ^ 2 := by
      rw [hM]; nlinarith [lt_trans h12_lt_a1 hα₀_mem.1]
    exact ne_of_lt (lt_of_le_of_lt hle hlt)

end Erratum4

section Erratum5

/-- For every valid choice of `tc` and `c` satisfying `α₀₁ < α₀₂` (equivalently `hipQ0`), the
printed Theorem 3 constant `A₂` is strictly greater than `1`. -/
theorem A2_paper_gt_one (tc : ThermalConstants) (c : GrowthExponents)
    (h : alpha01 tc c < alpha02 tc c) :
    1 < 2 * F2Bar c tc.a (alpha01 tc c) * c.L2M * c.β * (alpha02 tc c) ^ c.β *
      Real.exp (tc.a * c.N2M / ((c.β - c.σ - 1) * c.L2m * (alpha01 tc c) ^ (c.β - c.σ - 2))) := by
  set α₁ := alpha01 tc c
  set α₂ := alpha02 tc c
  have hα₁ : 0 < α₁ := alpha01_pos tc c
  have hpow_ne : (alpha01 tc c) ^ c.β ≠ 0 := (Real.rpow_pos_of_pos hα₁ _).ne'
  have hL2m : c.L2m ≠ 0 := c.L2m_pos.ne'
  have h1ne : c.β - c.σ - 1 ≠ 0 := by linarith [c.σ_add_two_lt_β]
  have hpow_ne2 : α₁ ^ (c.β - c.σ - 2) ≠ 0 := (Real.rpow_pos_of_pos hα₁ _).ne'
  have hexp_eq : tc.a * c.N2M / ((c.β - c.σ - 1) * c.L2m * α₁ ^ (c.β - c.σ - 2)) =
      tc.a * c.N2M / (c.L2m * (c.β - (c.σ + 1))) / α₁ ^ (c.β - (c.σ + 2)) := by
    rw [show c.β - (c.σ + 1) = c.β - c.σ - 1 by ring,
      show c.β - (c.σ + 2) = c.β - c.σ - 2 by ring]
    field_simp [hL2m, h1ne, hpow_ne2]
  have heq : 2 * F2Bar c tc.a α₁ * c.L2M * c.β * α₂ ^ c.β *
        Real.exp (tc.a * c.N2M / ((c.β - c.σ - 1) * c.L2m * α₁ ^ (c.β - c.σ - 2))) =
      (α₂ / α₁) ^ c.β * phiHat tc c α₁ := by
    rw [phiHat_def, hexp_eq, Real.div_rpow (alpha02_pos tc c).le hα₁.le]
    dsimp only [α₁, α₂]
    field_simp [hpow_ne]
  rw [heq, phiHat_alpha01 tc c, mul_one]
  exact Real.one_lt_rpow ((one_lt_div hα₁).2 h) c.β_pos

end Erratum5

section Erratum6

/-- The similarity coordinate `(e16)` evaluates to `α₀` along `r = 2 a α₀ √t`, whereas the
printed similarity arguments in Theorem 4 fail to map the free boundary to `α₀` and can fall
outside the solid-phase domain `[α₀, ∞)`. -/
theorem thm4_paper_similarity_arg_invalid :
    (∀ {a α₀ t : ℝ}, 0 < a → 0 < α₀ → 0 < t →
      (2 * a * α₀ * Real.sqrt t) ^ 2 / (4 * a ^ 2 * α₀ * t) = α₀) ∧
    ∃ (tc : ThermalConstants) (α₀ t : ℝ),
      0 < α₀ ∧ 0 < t ∧
      let r : ℝ := 2 * tc.a * α₀ * Real.sqrt t
      r ^ 2 / (4 * α₀ ^ 2 * t) ≠ α₀ ∧ r / (4 * α₀ ^ 2 * t) < α₀ := by
  refine ⟨fun {a α₀ t} ha hα₀ ht => ?_, ?_⟩
  · rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt ht.le]
    field_simp [ha.ne', hα₀.ne', ht.ne']; norm_num
  · let tc : ThermalConstants := ⟨1, 1, 2, 1, 1, 1, 1,
      one_pos, one_pos, by norm_num, one_pos, one_pos, one_pos, one_pos⟩
    have ha : tc.a = 2 := by rw [tc.a_def]; norm_num
    refine ⟨tc, 2, 1, by norm_num, one_pos, ?_⟩
    dsimp only; rw [ha, Real.sqrt_one]; norm_num

end Erratum6

end Papers.arxiv_2311_03086

end
