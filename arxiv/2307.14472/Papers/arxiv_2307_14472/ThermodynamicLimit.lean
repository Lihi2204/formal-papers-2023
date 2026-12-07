module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Bialas, Zdzislaw Burda, Desmond A.
   Johnston, "R\'enyi Entropy of Zeta-Urns", arXiv:2307.14472 (v3),
   https://arxiv.org/abs/2307.14472, DOI: https://doi.org/10.1103/PhysRevE.108.064108. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14472.FiniteEntropy
public import Papers.arxiv_2307_14472.RenyiDensity

import PaperLib.Analysis.SpecialFunctions.RealPolylog
import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
import Mathlib.Analysis.Convex.Deriv

/-!
# Thermodynamic Limit of Zeta-Urn Partition Function, R\'enyi Entropy, and Divergence

Formalizes the rigorous thermodynamic limits as `S → ∞` and `N S / S → r ∈ (0, 1)` from
*R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v3`):

* `tendsto_log_zetaUrnZ_div`: exact saddle-point/condensed thermodynamic potential limit
  `(1 / S) log Z_{S, N S}(β) → φ(β, r)` (`Eq. (phi)`) for all `β : ℝ` and `r ∈ (0, 1)` via a
  finite-sum tilted weight upper bound and truncated Chebyshev--pigeonhole lower bound.
* `tendsto_zetaUrnRenyi_zero_div`, `tendsto_zetaUrnRenyi_ofReal_div`,
  `tendsto_zetaUrnRenyi_one_div`, `tendsto_zetaUrnRenyi_top_div_of_nonneg`,
  `tendsto_max_zetaUrnEnergy_div`, `tendsto_zetaUrnRenyi_top_div_of_neg`,
  `tendsto_zetaUrnRenyi_div`: thermodynamic limits of R\'enyi entropy density `h_λ(β, r)`
  for all extended orders `λ : ℝ≥0∞` (including Griffiths' lemma at `λ = 1` and maximal-energy
  concentration for `λ = ∞`, `β < 0`).
* `tendsto_zetaUrnRenyiDiv_ofReal_div`, `renyiDensity_antitone_order`,
  `renyiDensity_antitoneOn_beta`, `renyiDensity_nonneg`: thermodynamic limit of R\'enyi
  divergence (`Eq. (27)`), nonnegativity, and monotonicity of `renyiDensity` in `λ` and `β ≥ 0`.

## Main declarations

* `tendsto_log_zetaUrnZ_div`.
* `zetaUrnRenyi_top_of_neg`, `tendsto_zetaUrnRenyi_zero_div`, `tendsto_zetaUrnRenyi_ofReal_div`,
  `tendsto_zetaUrnRenyi_one_div`, `tendsto_zetaUrnRenyi_top_div_of_nonneg`,
  `tendsto_max_zetaUrnEnergy_div`, `tendsto_zetaUrnRenyi_top_div_of_neg`,
  `tendsto_zetaUrnRenyi_div`.
* `tendsto_zetaUrnRenyiDiv_ofReal_div`, `renyiDensity_antitone_order`,
  `renyiDensity_antitoneOn_beta`, `renyiDensity_nonneg`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v3`):
  - Eqs. `(\ref{dlimit})`, `(\ref{phi})` (`L199-L228`): `tendsto_log_zetaUrnZ_div`.
  - Eqs. `(\ref{hphi})`--`(\ref{h1})` (`L232-L256`): `tendsto_zetaUrnRenyi_zero_div`,
    `tendsto_zetaUrnRenyi_ofReal_div`, `tendsto_zetaUrnRenyi_one_div`,
    `tendsto_zetaUrnRenyi_top_div_of_nonneg`, `tendsto_zetaUrnRenyi_top_div_of_neg`.
  - Eq. `(27)` (`L524-L531`): `tendsto_zetaUrnRenyiDiv_ofReal_div`.

## Formalization Notes

* At `λ = 1`, `tendsto_zetaUrnRenyi_one_div` converges to the corrected formula
  `renyiDensity 1 β r = φ(β, r) - β * ∂_β φ(β, r)`.
* At `λ = ∞` and `β < 0`, `tendsto_zetaUrnRenyi_top_div_of_neg` converges to
  `φ(β, r) + β * maxEnergyDensity r`.
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators ENNReal Finset Topology
open Filter

/-! ### Tilted Power-Law Weights and Partition Function Upper Bound -/

private noncomputable def tiltedWeight (β α : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-α) ^ (j + 1) / ((j + 1 : ℝ) ^ β)

private lemma tiltedWeight_pos (β α : ℝ) (j : ℕ) : 0 < tiltedWeight β α j := by
  dsimp only [tiltedWeight]; positivity

private lemma tiltedWeight_eq_exp_mul_powerLaw (β α : ℝ) (j : ℕ) :
    tiltedWeight β α j =
      Real.exp (-α * ((j + 1 : ℕ) : ℝ)) * powerLawWeight β (j + 1) := by
  dsimp only [tiltedWeight]
  rw [powerLawWeight_def, div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.exp_nat_mul]
  push_cast; rw [mul_comm (-α)]

private lemma succ_mul_tiltedWeight_eq (β α : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * tiltedWeight β α j =
      Real.exp (-α) ^ (j + 1) / ((j + 1 : ℝ) ^ (β - 1)) := by
  dsimp only [tiltedWeight]
  have hn : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [Real.rpow_sub hn, Real.rpow_one]
  field_simp [(Real.rpow_pos_of_pos hn β).ne', hn.ne']

private lemma zetaUrnZ_mul_exp_le_polylog_pow {S m : ℕ} (hm : 1 ≤ m) (hmS : m ≤ S)
    (β : ℝ) {α : ℝ} (hα : 0 < α) :
    zetaUrnZ S m β * Real.exp (-α * (S : ℝ)) ≤ Real.polylog β (Real.exp (-α)) ^ m := by
  have hS_pos : 1 ≤ S := hm.trans hmS
  let φ : ZetaUrnState S m → (Fin m → Fin S) := fun σ i ↦
    ⟨(zetaUrnStateEquivVec S m σ).1 i - 1, by
      have hi1 : 1 ≤ (zetaUrnStateEquivVec S m σ).1 i := (zetaUrnStateEquivVec S m σ).2.1 i
      have hiS : (zetaUrnStateEquivVec S m σ).1 i ≤ S :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          (zetaUrnStateEquivVec S m σ).2.2
      omega⟩
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ h
    apply (zetaUrnStateEquivVec S m).injective; apply Subtype.ext; ext i
    have hcon := congrArg Fin.val (congrFun h i)
    dsimp only [φ] at hcon
    have h1 := (zetaUrnStateEquivVec S m σ₁).2.1 i
    have h2 := (zetaUrnStateEquivVec S m σ₂).2.1 i
    omega
  have hsum_eq : zetaUrnZ S m β * Real.exp (-α * (S : ℝ)) =
      ∑ σ : ZetaUrnState S m, ∏ i : Fin m, tiltedWeight β α (φ σ i : ℕ) := by
    rw [zetaUrnZ_eq_sum_prod_weight, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hS_sum : (S : ℝ) = ∑ i : Fin m, ((zetaUrnStateEquivVec S m σ).1 i : ℝ) := by
      exact_mod_cast (zetaUrnStateEquivVec S m σ).2.2.symm
    rw [hS_sum, Finset.mul_sum, Real.exp_sum, mul_comm, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi1 : 1 ≤ (zetaUrnStateEquivVec S m σ).1 i := (zetaUrnStateEquivVec S m σ).2.1 i
    have hidx : ((φ σ i : ℕ) + 1) = (zetaUrnStateEquivVec S m σ).1 i := by dsimp only [φ]; omega
    rw [tiltedWeight_eq_exp_mul_powerLaw, hidx]
  have hle_univ :
      (∑ σ : ZetaUrnState S m, ∏ i : Fin m, tiltedWeight β α (φ σ i : ℕ)) ≤
        ∑ t : Fin m → Fin S, ∏ i : Fin m, tiltedWeight β α (t i : ℕ) := by
    have hmap : (∑ σ : ZetaUrnState S m, ∏ i : Fin m, tiltedWeight β α (φ σ i : ℕ)) =
        ∑ t ∈ (Finset.univ : Finset (ZetaUrnState S m)).map ⟨φ, hφ_inj⟩,
          ∏ i : Fin m, tiltedWeight β α (t i : ℕ) := by rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      Finset.prod_nonneg fun _ _ ↦ (tiltedWeight_pos β α _).le
  have hpow_eq : (∑ t : Fin m → Fin S, ∏ i : Fin m, tiltedWeight β α (t i : ℕ)) =
      (∑ j : Fin S, tiltedWeight β α (j : ℕ)) ^ m := by
    rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin S) ↦ tiltedWeight β α (j : ℕ)),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hz : |Real.exp (-α)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hfin_le : (∑ j : Fin S, tiltedWeight β α (j : ℕ)) ≤ Real.polylog β (Real.exp (-α)) := by
    rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ tiltedWeight β α j), Real.polylog_def]
    exact (Real.summable_polylog_term β hz).sum_le_tsum (Finset.range S) fun j _ ↦
      (tiltedWeight_pos β α j).le
  calc zetaUrnZ S m β * Real.exp (-α * (S : ℝ))
      = ∑ σ : ZetaUrnState S m, ∏ i : Fin m, tiltedWeight β α (φ σ i : ℕ) := hsum_eq
    _ ≤ ∑ t : Fin m → Fin S, ∏ i : Fin m, tiltedWeight β α (t i : ℕ) := hle_univ
    _ = (∑ j : Fin S, tiltedWeight β α (j : ℕ)) ^ m := hpow_eq
    _ ≤ Real.polylog β (Real.exp (-α)) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ (tiltedWeight_pos β α _).le) hfin_le m

private lemma log_zetaUrnZ_div_le (β : ℝ) {S m : ℕ} (hm : 1 ≤ m) (hmS : m ≤ S)
    {α : ℝ} (hα : 0 < α) :
    (1 / (S : ℝ)) * Real.log (zetaUrnZ S m β) ≤ α + ((m : ℝ) / S) * generatingFun β α := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hm.trans hmS
  have hZ_pos : 0 < zetaUrnZ S m β := zetaUrnZ_pos hm hmS β
  have hlog := Real.log_le_log (mul_pos hZ_pos (Real.exp_pos _))
    (zetaUrnZ_mul_exp_le_polylog_pow hm hmS β hα)
  rw [Real.log_mul hZ_pos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
    ← generatingFun_def] at hlog
  have hdiv := div_le_div_of_nonneg_right (show Real.log (zetaUrnZ S m β) ≤
    α * (S : ℝ) + (m : ℝ) * generatingFun β α by linarith) hS_pos.le
  rw [one_div, inv_mul_eq_div]
  calc Real.log (zetaUrnZ S m β) / (S : ℝ)
      ≤ (α * (S : ℝ) + (m : ℝ) * generatingFun β α) / (S : ℝ) := hdiv
    _ = α + ((m : ℝ) / S) * generatingFun β α := by field_simp [hS_pos.ne']

/-! ### Truncated Chebyshev and Pigeonhole Lower Bound -/

private lemma zetaUrnZ_ge_single_mul (M m s₁ : ℕ) (hs₁ : 1 ≤ s₁) (β : ℝ) :
    powerLawWeight β s₁ * zetaUrnZ M m β ≤ zetaUrnZ (M + s₁) (m + 1) β := by
  let embFun : ZetaUrnState M m → ZetaUrnState (M + s₁) (m + 1) := fun σ ↦
    (zetaUrnStateEquivVec (M + s₁) (m + 1)).symm
      ⟨Fin.cons s₁ (zetaUrnStateEquivVec M m σ).1,
        Fin.cases hs₁ (zetaUrnStateEquivVec M m σ).2.1, by
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
          rw [(zetaUrnStateEquivVec M m σ).2.2, add_comm]⟩
  have hemb_inj : Function.Injective embFun := by
    intro σ₁ σ₂ h
    have h' := congrArg (zetaUrnStateEquivVec (M + s₁) (m + 1)) h
    dsimp only [embFun] at h'; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    apply (zetaUrnStateEquivVec M m).injective; apply Subtype.ext; ext i
    simpa using congrFun (congrArg Subtype.val h') i.succ
  have hterm_eq : ∀ σ : ZetaUrnState M m,
      powerLawWeight β s₁ * ∏ i : Fin m, powerLawWeight β ((zetaUrnStateEquivVec M m σ).1 i) =
        ∏ i : Fin (m + 1),
          powerLawWeight β ((zetaUrnStateEquivVec (M + s₁) (m + 1) (embFun σ)).1 i) :=
    fun σ ↦ by dsimp only [embFun]; rw [Equiv.apply_symm_apply, Fin.prod_univ_succ]; simp
  rw [zetaUrnZ_eq_sum_prod_weight, zetaUrnZ_eq_sum_prod_weight, Finset.mul_sum]
  simp_rw [hterm_eq]
  have hmap : (∑ σ : ZetaUrnState M m, ∏ i : Fin (m + 1),
        powerLawWeight β ((zetaUrnStateEquivVec (M + s₁) (m + 1) (embFun σ)).1 i)) =
      ∑ σ' ∈ (Finset.univ : Finset (ZetaUrnState M m)).map ⟨embFun, hemb_inj⟩,
        ∏ i : Fin (m + 1), powerLawWeight β ((zetaUrnStateEquivVec (M + s₁) (m + 1) σ').1 i) := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ' _ _ ↦
    Finset.prod_nonneg fun i _ ↦ by rw [powerLawWeight_def]; positivity

private lemma rpow_neg_abs_le_powerLawWeight {s₁ S : ℕ} (hs₁ : 1 ≤ s₁) (hS : s₁ ≤ S) (β : ℝ) :
    (S : ℝ) ^ (-|β|) ≤ powerLawWeight β s₁ := by
  rw [powerLawWeight_def]
  have hs₁_r : (1 : ℝ) ≤ (s₁ : ℝ) := by exact_mod_cast hs₁
  have hS_r : (s₁ : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  by_cases hβ : 0 ≤ β
  · rw [abs_of_nonneg hβ, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hS_r hβ)
  · push Not at hβ
    have h1 : (S : ℝ) ^ (-|β|) ≤ 1 := by
      rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
      exact Or.inr (Real.one_le_rpow (hs₁_r.trans hS_r) (abs_nonneg β))
    exact h1.trans (Real.one_le_rpow hs₁_r (by linarith))

private lemma exists_good_alpha_for_lower (β : ℝ) {r ε : ℝ} (hr : r ∈ Set.Ioo 0 1) (hε : 0 < ε) :
    ∃ α > 0, r < rMap β α ∧
      thermoPotential β r - ε / 2 < α * (r / rMap β α) + r * generatingFun β α := by
  by_cases hgt : critR β < r
  · let α₀ : ℝ := saddleAlpha β r
    have hα₀ : 0 < α₀ := saddleAlpha_pos hgt hr.2
    let f : ℝ → ℝ := fun a ↦ a * (r / rMap β a) + r * generatingFun β a
    have hf_cont : ContinuousAt f α₀ :=
      (continuousAt_id.mul (continuousAt_const.div (hasDerivAt_rMap_alpha β hα₀).continuousAt
        (rMap_pos β hα₀).ne')).add
        (continuousAt_const.mul (hasDerivAt_generatingFun_alpha β hα₀).continuousAt)
    have hf_val : f α₀ = thermoPotential β r := by
      dsimp only [f, α₀]
      rw [rMap_saddleAlpha hgt hr.2, div_self hr.1.ne', mul_one, thermoPotential_of_gt hgt]
    have hmem : ∀ᶠ a in nhdsWithin α₀ (Set.Ioi α₀),
        α₀ < a ∧ thermoPotential β r - ε / 2 < f a :=
      Filter.Eventually.and self_mem_nhdsWithin
        ((hf_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Ioi_mem_nhds (by linarith [hf_val])))
    obtain ⟨α, hα_gt, hlt⟩ := hmem.exists
    have hα : 0 < α := hα₀.trans hα_gt
    exact ⟨α, hα, by rw [← rMap_saddleAlpha hgt hr.2]; exact strictMonoOn_rMap_alpha β hα₀ hα hα_gt,
      hlt⟩
  · push Not at hgt
    have hβ2 : 2 < β := by
      by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; linarith [hr.1]
    have hlim_id : Tendsto (fun a : ℝ ↦ a) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_f : Tendsto (fun a : ℝ ↦ a * (r / rMap β a) + r * generatingFun β a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (thermoPotential β r)) := by
      rw [thermoPotential_of_le hgt]
      have h1 := hlim_id.mul
        ((tendsto_const_nhds (x := r)).div (tendsto_rMap_nhdsGT_zero β) (critR_pos hβ2).ne')
      simpa using h1.add ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
    have hmem : ∀ᶠ a in nhdsWithin 0 (Set.Ioi 0),
        0 < a ∧ thermoPotential β r - ε / 2 < a * (r / rMap β a) + r * generatingFun β a :=
      Filter.Eventually.and self_mem_nhdsWithin (hlim_f.eventually (Ioi_mem_nhds (by linarith)))
    obtain ⟨α, hα, hlt⟩ := hmem.exists
    have him : rMap β α ∈ Set.Ioo (critR β) 1 := by rw [← image_rMap_Ioi]; exact ⟨α, hα, rfl⟩
    exact ⟨α, hα, hgt.trans_lt him.1, hlt⟩

private lemma exists_truncation_for_lower (β : ℝ) {r α ε : ℝ} (hα : 0 < α)
    (hrm : r < rMap β α)
    (hval : thermoPotential β r - ε / 2 < α * (r / rMap β α) + r * generatingFun β α) :
    ∃ K : ℕ, 2 ≤ K ∧
      let Z_K : ℝ := ∑ j : Fin K, tiltedWeight β α (j : ℕ)
      let μ_K : ℝ := (∑ j : Fin K, ((j : ℝ) + 1) * tiltedWeight β α (j : ℕ)) / Z_K
      r * μ_K < 1 ∧ thermoPotential β r - ε / 2 < α * (r * μ_K) + r * Real.log Z_K := by
  have hz_abs : |Real.exp (-α)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
  have hz_mem : Real.exp (-α) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)⟩
  have hsum0 := (Real.summable_polylog_term β hz_abs).hasSum.tendsto_sum_nat
  have hsum1 := (Real.summable_polylog_term (β - 1) hz_abs).hasSum.tendsto_sum_nat
  rw [← Real.polylog_def] at hsum0 hsum1
  let Z : ℕ → ℝ := fun K ↦ ∑ j : Fin K, tiltedWeight β α (j : ℕ)
  let M1 : ℕ → ℝ := fun K ↦ ∑ j : Fin K, ((j : ℝ) + 1) * tiltedWeight β α (j : ℕ)
  have hZ_lim : Tendsto Z atTop (nhds (Real.polylog β (Real.exp (-α)))) := by
    refine hsum0.congr fun K ↦ ?_
    dsimp only [Z]; rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ tiltedWeight β α j)]; rfl
  have hM1_lim : Tendsto M1 atTop (nhds (Real.polylog (β - 1) (Real.exp (-α)))) := by
    refine hsum1.congr fun K ↦ ?_; dsimp only [M1]
    rw [Fin.sum_univ_eq_sum_range (f := fun j ↦ ((j : ℝ) + 1) * tiltedWeight β α j)]
    exact Finset.sum_congr rfl fun j _ ↦ (succ_mul_tiltedWeight_eq β α j).symm
  have hpoly_pos : 0 < Real.polylog β (Real.exp (-α)) := Real.polylog_pos β hz_mem
  have hμ_lim : Tendsto (fun K ↦ M1 K / Z K) atTop (nhds ((rMap β α)⁻¹)) := by
    have h := hM1_lim.div hZ_lim hpoly_pos.ne'; rwa [rMap_def, inv_div]
  have hlogZ_lim : Tendsto (fun K ↦ Real.log (Z K)) atTop (nhds (generatingFun β α)) := by
    rw [generatingFun_def]; exact (Real.continuousAt_log hpoly_pos.ne').tendsto.comp hZ_lim
  have hrμ_lim : Tendsto (fun K ↦ r * (M1 K / Z K)) atTop (nhds (r / rMap β α)) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hμ_lim
  have hobj_lim : Tendsto (fun K ↦ α * (r * (M1 K / Z K)) + r * Real.log (Z K)) atTop
      (nhds (α * (r / rMap β α) + r * generatingFun β α)) :=
    (hrμ_lim.const_mul α).add (hlogZ_lim.const_mul r)
  have hmem : ∀ᶠ K : ℕ in atTop, 2 ≤ K ∧ r * (M1 K / Z K) < 1 ∧
      thermoPotential β r - ε / 2 < α * (r * (M1 K / Z K)) + r * Real.log (Z K) :=
    (eventually_ge_atTop 2).and
      ((hrμ_lim.eventually (Iio_mem_nhds ((div_lt_one (rMap_pos β hα)).mpr hrm))).and
        (hobj_lim.eventually (Ioi_mem_nhds hval)))
  exact hmem.exists

private lemma prod_prob_expect_pair {m K : ℕ} {p y : Fin K → ℝ}
    (hp_sum : ∑ j : Fin K, p j = 1) (hy_mean : ∑ j : Fin K, y j * p j = 0)
    (σ₂ : ℝ) (hσ₂ : σ₂ = ∑ j : Fin K, y j ^ 2 * p j) (i j : Fin m) :
    (∑ t : Fin m → Fin K, y (t i) * y (t j) * ∏ k : Fin m, p (t k)) =
      if j = i then σ₂ else 0 := by
  by_cases hij : j = i
  · subst hij
    let g : Fin m → Fin K → ℝ := fun k a ↦ if k = j then y a ^ 2 * p a else p a
    have hprod : ∀ t : Fin m → Fin K, y (t j) * y (t j) * ∏ k, p (t k) =
        ∏ k : Fin m, g k (t k) := fun t ↦ by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun k ↦ g k (t k)) (Finset.mem_univ j)]
      have hjj : g j (t j) = y (t j) ^ 2 * p (t j) := by simp [g]
      have he : (∏ k ∈ Finset.univ.erase j, p (t k)) =
          ∏ k ∈ Finset.univ.erase j, g k (t k) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [g, Finset.ne_of_mem_erase hk]
      rw [hjj, he]; ring
    simp_rw [hprod]; rw [← Fintype.prod_sum g, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    have h1 : (∑ a : Fin K, g j a) = σ₂ := by simp [g, hσ₂]
    have h2 : (∏ k ∈ Finset.univ.erase j, ∑ a : Fin K, g k a) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by simp [g, Finset.ne_of_mem_erase hk, hp_sum]
    rw [h1, h2, mul_one]; simp
  · let g : (Fin m → Fin K) → Fin m → ℝ := fun t k ↦
      if k = i then y (t k) * p (t k) else if k = j then y (t k) * p (t k) else p (t k)
    have hprod : ∀ t : Fin m → Fin K, y (t i) * y (t j) * ∏ k, p (t k) = ∏ k : Fin m, g t k :=
      fun t ↦ by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩),
          ← Finset.mul_prod_erase _ (g t) (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ (g t) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩)]
        have he : (∏ k ∈ (Finset.univ.erase i).erase j, p (t k)) =
            ∏ k ∈ (Finset.univ.erase i).erase j, g t k :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkj := Finset.ne_of_mem_erase hk
            have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            simp [g, hki, hkj]
        rw [he]; dsimp only [g]; simp only [↓reduceIte, hij]; ring
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun k a ↦
      if k = i then y a * p a else if k = j then y a * p a else p a),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [hij, hy_mean]

private lemma prod_prob_chebyshev_half {m K : ℕ} {p : Fin K → ℝ}
    (hp_nonneg : ∀ j, 0 ≤ p j) (hp_sum : ∑ j : Fin K, p j = 1) (μ σ₂ : ℝ)
    (hμ : μ = ∑ j : Fin K, ((j : ℝ) + 1) * p j)
    (hσ₂ : σ₂ = ∑ j : Fin K, (((j : ℝ) + 1) - μ) ^ 2 * p j)
    {Δ : ℝ} (hΔ : 0 < Δ) (hm_var : (m : ℝ) * σ₂ / Δ ^ 2 ≤ 1 / 2) :
    1 / 2 ≤ ∑ t ∈ Finset.univ.filter
      (fun t : Fin m → Fin K ↦ |∑ i : Fin m, ((t i : ℕ) + 1 : ℝ) - (m : ℝ) * μ| ≤ Δ),
      ∏ i : Fin m, p (t i) := by
  let W : (Fin m → Fin K) → ℝ := fun t ↦ ∏ i : Fin m, p (t i)
  let X : (Fin m → Fin K) → ℝ := fun t ↦ ∑ i : Fin m, ((t i : ℕ) + 1 : ℝ)
  have hW_nn : ∀ t, 0 ≤ W t := fun t ↦ Finset.prod_nonneg fun i _ ↦ hp_nonneg (t i)
  have hW_sum : ∑ t : Fin m → Fin K, W t = 1 := by
    dsimp only [W]; rw [← Fintype.prod_sum (fun (_ : Fin m) (j : Fin K) ↦ p j)]; simp [hp_sum]
  let y : Fin K → ℝ := fun j ↦ ((j : ℝ) + 1) - μ
  have hy_mean : ∑ j : Fin K, y j * p j = 0 := by
    simp only [y, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hp_sum, mul_one, ← hμ,
      sub_self]
  have hvar : ∑ t : Fin m → Fin K, (X t - (m : ℝ) * μ) ^ 2 * W t = (m : ℝ) * σ₂ := by
    have hdiff : ∀ t, X t - (m : ℝ) * μ = ∑ i : Fin m, y (t i) := fun t ↦ by
      simp only [X, y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    have hsq : ∀ t, (X t - (m : ℝ) * μ) ^ 2 * W t =
        ∑ i : Fin m, ∑ j : Fin m, y (t i) * y (t j) * W t := fun t ↦ by
      rw [hdiff, sq, Finset.sum_mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    simp_rw [hsq]; rw [Finset.sum_comm]
    trans ∑ i : Fin m, σ₂
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      trans ∑ j : Fin m, (if j = i then σ₂ else 0)
      · exact Finset.sum_congr rfl fun j _ ↦ prod_prob_expect_pair hp_sum hy_mean σ₂ hσ₂ i j
      · simp
    · simp
  let T : Finset (Fin m → Fin K) := Finset.univ.filter fun t ↦ |X t - (m : ℝ) * μ| ≤ Δ
  have hcomp_le : ∑ t ∈ Tᶜ, W t ≤ 1 / 2 := by
    have hmul_le : Δ ^ 2 * ∑ t ∈ Tᶜ, W t ≤ ∑ t ∈ Tᶜ, (X t - (m : ℝ) * μ) ^ 2 * W t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have hgt : Δ < |X t - (m : ℝ) * μ| := by
        simpa [T, Finset.mem_compl, Finset.mem_filter, not_le] using ht
      have hsq : Δ ^ 2 ≤ (X t - (m : ℝ) * μ) ^ 2 := by
        rw [← sq_abs (X t - (m : ℝ) * μ)]; exact pow_le_pow_left₀ hΔ.le hgt.le 2
      exact mul_le_mul_of_nonneg_right hsq (hW_nn t)
    have hle_tot : ∑ t ∈ Tᶜ, (X t - (m : ℝ) * μ) ^ 2 * W t ≤ (m : ℝ) * σ₂ := by
      rw [← hvar]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun t _ _ ↦
        mul_nonneg (sq_nonneg _) (hW_nn t)
    exact ((le_div_iff₀ (sq_pos_of_pos hΔ)).mpr (by linarith)).trans hm_var
  have hsplit : ∑ t ∈ T, W t + ∑ t ∈ Tᶜ, W t = 1 := by rw [Finset.sum_add_sum_compl, hW_sum]
  linarith

private lemma pigeonhole_zetaUrnZ_lower {S m K : ℕ} (hm : 1 ≤ m) (hK : 1 ≤ K) (β α μ δ : ℝ)
    (hδ : 0 < δ) (hm_cond : (m : ℝ) * μ + δ * (S : ℝ) ≤ (S : ℝ) - 1)
    (hm_var : (m : ℝ) * (∑ j : Fin K, (((j : ℝ) + 1) - μ) ^ 2 *
      (tiltedWeight β α (j : ℕ) / ∑ k : Fin K, tiltedWeight β α (k : ℕ))) /
        (δ * (S : ℝ)) ^ 2 ≤ 1 / 2)
    (hμ : μ = (∑ j : Fin K, ((j : ℝ) + 1) * tiltedWeight β α (j : ℕ)) /
      ∑ k : Fin K, tiltedWeight β α (k : ℕ)) :
    ∃ M : ℕ, 1 ≤ S - M ∧ M + (S - M) = S ∧ (m : ℝ) * μ - δ * (S : ℝ) ≤ (M : ℝ) ∧
      (1 / (2 * (S : ℝ))) *
          (∑ k : Fin K, tiltedWeight β α (k : ℕ)) ^ m * Real.exp (α * (M : ℝ)) ≤
        zetaUrnZ M m β := by
  let Z_K : ℝ := ∑ j : Fin K, tiltedWeight β α (j : ℕ)
  have hZK_pos : 0 < Z_K :=
    Finset.sum_pos (fun j _ ↦ tiltedWeight_pos β α _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  let p : Fin K → ℝ := fun j ↦ tiltedWeight β α (j : ℕ) / Z_K
  have hp_nn : ∀ j, 0 ≤ p j := fun j ↦ div_nonneg (tiltedWeight_pos β α _).le hZK_pos.le
  have hp_sum : ∑ j : Fin K, p j = 1 := by
    dsimp only [p]; rw [← Finset.sum_div, div_self hZK_pos.ne']
  have hμ' : μ = ∑ j : Fin K, ((j : ℝ) + 1) * p j := by
    dsimp only [p]; simp_rw [mul_div_assoc', ← Finset.sum_div]; exact hμ
  have hS_pos : 1 ≤ S := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hμ1 : 1 ≤ μ := by
      rw [hμ']
      calc (1 : ℝ) = ∑ j : Fin K, 1 * p j := by simp [hp_sum]
        _ ≤ ∑ j : Fin K, ((j : ℝ) + 1) * p j :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by linarith [j.isLt]) (hp_nn j)
    have : (1 : ℝ) ≤ (S : ℝ) - 1 := by nlinarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (S : ℝ))
  have hS_r : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  have hcheb := prod_prob_chebyshev_half hp_nn hp_sum μ _ hμ' rfl (mul_pos hδ hS_r) hm_var
  let M_nat : (Fin m → Fin K) → ℕ := fun t ↦ ∑ i : Fin m, ((t i : ℕ) + 1)
  let T : Finset (Fin m → Fin K) := Finset.univ.filter fun t ↦
    |∑ i : Fin m, ((t i : ℕ) + 1 : ℝ) - (m : ℝ) * μ| ≤ δ * (S : ℝ)
  let goodM : Finset ℕ := (Finset.Icc m (S - 1)).filter
    fun M ↦ (m : ℝ) * μ - δ * (S : ℝ) ≤ (M : ℝ)
  have hT_mem : ∀ t ∈ T, M_nat t ∈ goodM := by
    intro t ht
    have hbound : |∑ i : Fin m, ((t i : ℕ) + 1 : ℝ) - (m : ℝ) * μ| ≤ δ * (S : ℝ) :=
      (Finset.mem_filter.mp ht).2
    have hM_cast : (M_nat t : ℝ) = ∑ i : Fin m, ((t i : ℕ) + 1 : ℝ) := by
      dsimp only [M_nat]; push_cast; rfl
    rw [abs_le] at hbound
    have hM_lo : m ≤ M_nat t := by
      calc m = ∑ _ : Fin m, 1 := by simp
        _ ≤ ∑ i : Fin m, ((t i : ℕ) + 1) := Finset.sum_le_sum fun i _ ↦ by omega
    have hM_hi_r : (M_nat t : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hS_pos, Nat.cast_one]; linarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hM_lo, by exact_mod_cast hM_hi_r⟩, by linarith⟩
  have hT_sum_eq :
      ∑ t ∈ T, (∏ i : Fin m, p (t i)) =
        ∑ M ∈ goodM, ∑ t ∈ T.filter (fun t ↦ M_nat t = M), ∏ i : Fin m, p (t i) :=
    (Finset.sum_fiberwise_of_maps_to hT_mem _).symm
  have hgood_ne : goodM.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hT_sum_eq
    linarith
  have hexists_M : ∃ M ∈ goodM, 1 / (2 * (S : ℝ)) ≤
      ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin K ↦ M_nat t = M), ∏ i : Fin m, p (t i) := by
    by_contra hnone; push Not at hnone
    have hcard : (goodM.card : ℝ) ≤ (S : ℝ) := by
      have hle : goodM.card ≤ (Finset.Icc m (S - 1)).card := Finset.card_filter_le _ _
      rw [Nat.card_Icc] at hle; exact_mod_cast hle.trans (by omega : S - 1 + 1 - m ≤ S)
    have hsum_lt : ∑ M ∈ goodM, ∑ t ∈ T.filter (fun t ↦ M_nat t = M), ∏ i : Fin m, p (t i) <
        ∑ _M ∈ goodM, (1 / (2 * (S : ℝ))) := by
      refine Finset.sum_lt_sum (fun M hM ↦ ?_) ⟨hgood_ne.choose, hgood_ne.choose_spec, ?_⟩
      · exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _))
          fun t _ _ ↦ Finset.prod_nonneg fun i _ ↦ hp_nn (t i)).trans (hnone M hM).le
      · exact (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.subset_univ _))
          fun t _ _ ↦ Finset.prod_nonneg fun i _ ↦ hp_nn (t i)).trans_lt
          (hnone _ hgood_ne.choose_spec)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt
    have htop : (goodM.card : ℝ) * (1 / (2 * (S : ℝ))) ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by field_simp [hS_r.ne'])
    linarith [hT_sum_eq]
  obtain ⟨M, hM_mem, hM_prob⟩ := hexists_M
  have hM_mem' := Finset.mem_filter.mp hM_mem
  have hM_icc := Finset.mem_Icc.mp hM_mem'.1
  let emb : {t : Fin m → Fin K // M_nat t = M} → ZetaUrnState M m := fun t ↦
    (zetaUrnStateEquivVec M m).symm
      ⟨fun i ↦ (t.1 i : ℕ) + 1, fun _ ↦ Nat.le_add_left 1 _, t.2⟩
  have hemb_inj : Function.Injective emb := by
    intro t₁ t₂ h
    have h' := congrArg (zetaUrnStateEquivVec M m) h
    dsimp only [emb] at h'; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h'
    apply Subtype.ext; ext i
    have hi := congrFun (congrArg Subtype.val h') i; dsimp only at hi; omega
  have hsum_Z_ge :
      ∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin K ↦ M_nat t = M), ∏ i : Fin m, p (t i) ≤
        zetaUrnZ M m β * Real.exp (-α * (M : ℝ)) / Z_K ^ m := by
    have hsub : (∑ t ∈ Finset.univ.filter (fun t : Fin m → Fin K ↦ M_nat t = M),
          ∏ i : Fin m, p (t i)) =
        ∑ t : {t : Fin m → Fin K // M_nat t = M}, ∏ i : Fin m, p (t.1 i) :=
      Finset.sum_subtype (p := fun t : Fin m → Fin K ↦ M_nat t = M)
        (Finset.univ.filter fun t : Fin m → Fin K ↦ M_nat t = M) (fun _ ↦ by simp)
        (fun t ↦ ∏ i : Fin m, p (t i))
    rw [hsub]
    have hterm_eq : ∀ t : {t : Fin m → Fin K // M_nat t = M},
        ∏ i : Fin m, p (t.1 i) =
          (∏ i : Fin m, powerLawWeight β ((zetaUrnStateEquivVec M m (emb t)).1 i)) *
            Real.exp (-α * (M : ℝ)) / Z_K ^ m := fun t ↦ by
      dsimp only [emb, p]
      rw [Equiv.apply_symm_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      have hM_sum : (M : ℝ) = ∑ i : Fin m, (((t.1 i : ℕ) + 1 : ℕ) : ℝ) := by
        exact_mod_cast t.2.symm
      rw [hM_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [tiltedWeight_eq_exp_mul_powerLaw, mul_comm]
    simp_rw [hterm_eq]; rw [← Finset.sum_div, ← Finset.sum_mul]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      (pow_nonneg hZK_pos.le _)
    rw [zetaUrnZ_eq_sum_prod_weight]
    have hmap : (∑ t : {t : Fin m → Fin K // M_nat t = M},
          ∏ i : Fin m, powerLawWeight β ((zetaUrnStateEquivVec M m (emb t)).1 i)) =
        ∑ σ ∈ (Finset.univ : Finset {t : Fin m → Fin K // M_nat t = M}).map ⟨emb, hemb_inj⟩,
          ∏ i : Fin m, powerLawWeight β ((zetaUrnStateEquivVec M m σ).1 i) := by
      simp [Finset.sum_map]
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun σ _ _ ↦
      Finset.prod_nonneg fun i _ ↦ by rw [powerLawWeight_def]; positivity
  refine ⟨M, by omega, Nat.add_sub_cancel' (by omega), hM_mem'.2, ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (hM_prob.trans hsum_Z_ge) (pow_nonneg hZK_pos.le m)
  rw [div_mul_cancel₀ _ (pow_pos hZK_pos m).ne'] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (α * (M : ℝ))).le
  rw [mul_assoc (zetaUrnZ M m β), ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
    mul_one] at h2
  calc (1 / (2 * (S : ℝ))) * Z_K ^ m * Real.exp (α * (M : ℝ))
      = (1 / (2 * (S : ℝ)) * Z_K ^ m) * Real.exp (α * (M : ℝ)) := by ring
    _ ≤ zetaUrnZ M m β := h2

private lemma eventually_lower_bound_log_zetaUrnZ_div (β : ℝ) {r ε : ℝ}
    (hr : r ∈ Set.Ioo 0 1) (hε : 0 < ε)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    ∀ᶠ S : ℕ in atTop, thermoPotential β r - ε ≤ (1 / (S : ℝ)) * Real.log (zetaUrnZ S (N S) β) := by
  obtain ⟨α, hα, hrm, hval⟩ := exists_good_alpha_for_lower β hr hε
  obtain ⟨K, hK2, hrμ_lt, hobj⟩ := exists_truncation_for_lower β hα hrm hval
  let Z_K : ℝ := ∑ j : Fin K, tiltedWeight β α (j : ℕ)
  let μ : ℝ := (∑ j : Fin K, ((j : ℝ) + 1) * tiltedWeight β α (j : ℕ)) / Z_K
  let σ₂ : ℝ := ∑ j : Fin K, (((j : ℝ) + 1) - μ) ^ 2 * (tiltedWeight β α (j : ℕ) / Z_K)
  have hZK_pos : 0 < Z_K :=
    Finset.sum_pos (fun j _ ↦ tiltedWeight_pos β α _) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let δ : ℝ := min ((1 - r * μ) / 3) (ε / (8 * α))
  have hδ : 0 < δ := lt_min (by linarith) (div_pos hε (by positivity))
  have hinv_lim : Tendsto (fun S : ℕ ↦ (1 : ℝ) / S) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hN_ge2 : ∀ᶠ S : ℕ in atTop, 2 ≤ N S := by
    have hgt := hN_lim.eventually (Ioi_mem_nhds (half_lt_self hr.1))
    have h2S := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop).eventually (Iio_mem_nhds (half_pos hr.1))
    filter_upwards [hN_mem, eventually_ge_atTop 2, hgt, h2S] with S _ hS2 h1 h2
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
    exact_mod_cast ((div_lt_div_iff_of_pos_right hS_pos).mp (h2.trans h1)).le
  have hm_lim : Tendsto (fun S : ℕ ↦ ((N S - 1 : ℕ) : ℝ) / S) atTop (nhds r) := by
    have hsub := hN_lim.sub hinv_lim; rw [sub_zero] at hsub; refine hsub.congr' ?_
    filter_upwards [hN_mem] with S hmem; rw [Nat.cast_sub hmem.1, Nat.cast_one, sub_div]
  have hmean_cond : ∀ᶠ S : ℕ in atTop, ((N S - 1 : ℕ) : ℝ) * μ + δ * (S : ℝ) ≤ (S : ℝ) - 1 := by
    have hlim : Tendsto (fun S : ℕ ↦ ((N S - 1 : ℕ) : ℝ) / S * μ + δ + 1 / (S : ℝ)) atTop
        (nhds (r * μ + δ)) := by
      simpa using ((hm_lim.mul_const μ).add tendsto_const_nhds).add hinv_lim
    have hlt1 : r * μ + δ < 1 := by linarith [min_le_left ((1 - r * μ) / 3) (ε / (8 * α))]
    filter_upwards [eventually_ge_atTop 1, hlim.eventually (Iio_mem_nhds hlt1)] with S hS hlt
    have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hlt.le hS_pos.le
    rw [show (((N S - 1 : ℕ) : ℝ) / S * μ + δ + 1 / (S : ℝ)) * S =
      ((N S - 1 : ℕ) : ℝ) * μ + δ * (S : ℝ) + 1 by field_simp [hS_pos.ne']] at hmul
    linarith
  have hvar_cond : ∀ᶠ S : ℕ in atTop, σ₂ / (δ ^ 2 * (S : ℝ)) ≤ 1 / 2 :=
    ((tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (sq_pos_of_pos hδ)
      tendsto_natCast_atTop_atTop)).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hlog_div : Tendsto (fun S : ℕ ↦ Real.log (S : ℝ) / (S : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun S ↦ by simp [Function.comp_apply]
  have herr_lim : Tendsto
      (fun S : ℕ ↦ α * (((N S - 1 : ℕ) : ℝ) / S * μ) + ((N S - 1 : ℕ) : ℝ) / S * Real.log Z_K -
        α * δ - (Real.log 2 / S + (1 + |β|) * (Real.log (S : ℝ) / (S : ℝ))))
      atTop (nhds (α * (r * μ) + r * Real.log Z_K - α * δ)) := by
    simpa [div_eq_mul_inv] using
      ((((hm_lim.mul_const μ).const_mul α).add (hm_lim.mul_const (Real.log Z_K))).sub
        (tendsto_const_nhds (x := α * δ))).sub
        ((hinv_lim.const_mul (Real.log 2)).add (hlog_div.const_mul (1 + |β|)))
  have hlim_gt : thermoPotential β r - ε < α * (r * μ) + r * Real.log Z_K - α * δ := by
    have hδα : α * δ ≤ ε / 8 := (mul_le_mul_of_nonneg_left (min_le_right _ _) hα.le).trans_eq
      (by field_simp [hα.ne'])
    linarith
  filter_upwards [hN_mem, hN_ge2, hmean_cond, hvar_cond,
    herr_lim.eventually (Ioi_mem_nhds hlim_gt)] with S hmem hN2 hm_cond hv_cond herr_gt
  let m : ℕ := N S - 1
  have hm1 : 1 ≤ m := by omega
  have hmS : m ≤ S := by omega
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hm_var : (m : ℝ) * σ₂ / (δ * (S : ℝ)) ^ 2 ≤ 1 / 2 := by
    have hσ₂_nn : 0 ≤ σ₂ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (tiltedWeight_pos β α _).le hZK_pos.le)
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmS) hσ₂_nn)
      (sq_nonneg _)).trans_eq (by field_simp [hS_pos.ne', hδ.ne'])).trans hv_cond
  obtain ⟨M, hM_sub, hM_add, hM_ge_mean, hZM_lb⟩ :=
    pigeonhole_zetaUrnZ_lower hm1 (by omega : 1 ≤ K) β α μ δ hδ hm_cond hm_var rfl
  have hZS_lb :
      (S : ℝ) ^ (-|β|) * ((1 / (2 * (S : ℝ))) * Z_K ^ m * Real.exp (α * (M : ℝ))) ≤
        zetaUrnZ S (N S) β := by
    have hmul := mul_le_mul (rpow_neg_abs_le_powerLawWeight hM_sub (Nat.sub_le S M) β) hZM_lb
      (by positivity) (by rw [powerLawWeight_def]; positivity)
    have hglue := zetaUrnZ_ge_single_mul M m (S - M) hM_sub β
    rw [hM_add, Nat.sub_add_cancel hmem.1] at hglue; exact hmul.trans hglue
  have hlog_lb := Real.log_le_log (by positivity) hZS_lb
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hS_pos, one_div (2 * (S : ℝ)),
    Real.log_inv, Real.log_mul two_ne_zero hS_pos.ne', Real.log_pow, Real.log_exp] at hlog_lb
  have hdiv := div_le_div_of_nonneg_right (by
    linarith [mul_le_mul_of_nonneg_left hM_ge_mean hα.le] :
    -|β| * Real.log (S : ℝ) + -(Real.log 2 + Real.log (S : ℝ)) +
      (m : ℝ) * Real.log Z_K + α * ((m : ℝ) * μ - δ * (S : ℝ)) ≤
      Real.log (zetaUrnZ S (N S) β)) hS_pos.le
  rw [one_div, inv_mul_eq_div]
  linarith [herr_gt, hdiv, (by field_simp [hS_pos.ne']; ring :
    α * ((m : ℝ) / S * μ) + (m : ℝ) / S * Real.log Z_K - α * δ -
      (Real.log 2 / S + (1 + |β|) * (Real.log (S : ℝ) / (S : ℝ))) =
      (-|β| * Real.log (S : ℝ) + -(Real.log 2 + Real.log (S : ℝ)) +
        (m : ℝ) * Real.log Z_K + α * ((m : ℝ) * μ - δ * (S : ℝ))) / (S : ℝ))]

/-- Thermodynamic limit of the log partition function density (`Eq. (phi)`):
`(1 / S) * log Z_{S, N S}(β) → thermoPotential β r` for every `β : ℝ` and `r ∈ (0, 1)`. -/
theorem tendsto_log_zetaUrnZ_div (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto (fun S : ℕ ↦ (1 / (S : ℝ)) * Real.log (zetaUrnZ S (N S) β)) atTop
      (nhds (thermoPotential β r)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup_alpha : ∃ α > 0, α + r * generatingFun β α < thermoPotential β r + ε / 2 := by
    by_cases hgt : critR β < r
    · exact ⟨saddleAlpha β r, saddleAlpha_pos hgt hr.2,
        by rw [thermoPotential_of_gt hgt]; linarith⟩
    · push Not at hgt
      have hβ2 : 2 < β := by
        by_contra hle; push Not at hle; rw [critR_of_le_two hle] at hgt; linarith [hr.1]
      have hlim : Tendsto (fun α : ℝ ↦ α + r * generatingFun β α)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (thermoPotential β r)) := by
        rw [thermoPotential_of_le hgt]
        have hid : Tendsto (fun α : ℝ ↦ α) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using
          hid.add ((tendsto_generatingFun_nhdsGT_zero_of_one_lt (by linarith)).const_mul r)
      exact (Filter.Eventually.and (p := fun α : ℝ ↦ 0 < α)
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))
        (hlim.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  obtain ⟨α, hα, hα_lt⟩ := hup_alpha
  have hup_lim : Tendsto (fun S : ℕ ↦ α + (N S : ℝ) / S * generatingFun β α) atTop
      (nhds (α + r * generatingFun β α)) := tendsto_const_nhds.add (hN_lim.mul_const _)
  have hup_ev : ∀ᶠ S : ℕ in atTop,
      (1 / (S : ℝ)) * Real.log (zetaUrnZ S (N S) β) ≤ thermoPotential β r + ε / 2 := by
    filter_upwards [hN_mem, hup_lim.eventually (Iio_mem_nhds hα_lt)] with S hmem hS_lt
    exact (log_zetaUrnZ_div_le β hmem.1 hmem.2 hα).trans hS_lt.le
  have hlo_ev := eventually_lower_bound_log_zetaUrnZ_div β hr (half_pos hε) hN_mem hN_lim
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp (hup_ev.and hlo_ev)
  exact ⟨S₀, fun S hS ↦ by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(hS₀ S hS).1, (hS₀ S hS).2]⟩

/-! ### Thermodynamic Limits of R\'enyi Entropy Density -/

private lemma eventually_log_choose_div {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto (fun S : ℕ ↦ (1 / (S : ℝ)) * Real.log (((S - 1).choose (N S - 1)) : ℝ)) atTop
      (nhds (Real.binEntropy r)) := by
  let k : ℕ → ℕ := fun n ↦ N (n + 1) - 1
  have hN_shift : ∀ᶠ n : ℕ in atTop, 1 ≤ N (n + 1) ∧ N (n + 1) ≤ n + 1 :=
    (tendsto_add_atTop_nat 1).eventually hN_mem
  have hratio : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at h; refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hn0]
  have hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (nhds r) := by
    have hshift : Tendsto (fun n : ℕ ↦ (N (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds r) :=
      (tendsto_add_atTop_iff_nat 1).mpr hN_lim
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hlim := (hshift.mul hratio).sub hinv
    rw [mul_one, sub_zero] at hlim; refine hlim.congr' ?_
    filter_upwards [hN_shift, eventually_ge_atTop 1] with n hmem hn
    dsimp only [k]; rw [Nat.cast_sub hmem.1, Nat.cast_one]
    field_simp [show (n : ℝ) ≠ 0 by positivity, show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hbin := Real.tendsto_logb_choose_div_of_tendsto hr hk_lim
  have hratio2 : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    simpa [inv_div] using hratio.inv₀ one_ne_zero
  have hmul_c := (hbin.mul_const (Real.log 2)).mul hratio2
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  rw [div_mul_cancel₀ _ hlog2_ne, mul_one] at hmul_c
  rw [← tendsto_add_atTop_iff_nat 1]; refine hmul_c.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.logb, Nat.add_sub_cancel]
  field_simp [hlog2_ne, show (n : ℝ) ≠ 0 by positivity,
    show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]; rfl

/-- Thermodynamic limit of Hartley entropy density `λ = 0` (`Eq. (h0)`). -/
theorem tendsto_zetaUrnRenyi_zero_div (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 0 β else 0)
      atTop (nhds (renyiDensity 0 β r)) := by
  rw [renyiDensity_zero_eq_binEntropy β hr]
  refine (eventually_log_choose_div hr hN_mem hN_lim).congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), zetaUrnRenyi_zero S (N S) h.1 h.2 β]

/-- Thermodynamic limit of finite-order R\'enyi entropy density `0 < λ ≠ 1` (`Eq. (hphi)`). -/
theorem tendsto_zetaUrnRenyi_ofReal_div {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 (ENNReal.ofReal lam) β else 0)
      atTop (nhds (renyiDensity (ENNReal.ofReal lam) β r)) := by
  rw [renyiDensity_ofReal hlam0 hlam1]
  have hlim := ((tendsto_log_zetaUrnZ_div (lam * β) hr hN_mem hN_lim).sub
    ((tendsto_log_zetaUrnZ_div β hr hN_mem hN_lim).const_mul lam)).div_const (1 - lam)
  refine hlim.congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), zetaUrnRenyi_eq_log_ratio_Z h.1 h.2 hlam0 hlam1 β]
  have hZ1 : 0 < zetaUrnZ S (N S) β := zetaUrnZ_pos h.1 h.2 β
  have hZ2 : 0 < zetaUrnZ S (N S) (lam * β) := zetaUrnZ_pos h.1 h.2 (lam * β)
  rw [Real.log_div hZ2.ne' (Real.rpow_pos_of_pos hZ1 _).ne', Real.log_rpow hZ1]; ring

private lemma griffiths_tendsto_deriv {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {β : ℝ}
    (hf_conv : ∀ᶠ S : ℕ in atTop, ConvexOn ℝ Set.univ (f S))
    (hf_diff : ∀ᶠ S : ℕ in atTop, DifferentiableAt ℝ (f S) β)
    (hf_lim : ∀ b : ℝ, Tendsto (fun S ↦ f S b) atTop (nhds (g b)))
    (hg_diff : DifferentiableAt ℝ g β) :
    Tendsto (fun S ↦ deriv (f S) β) atTop (nhds (deriv g β)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp
    (hasDerivAt_iff_tendsto_slope.mp hg_diff.hasDerivAt) (ε / 2) (half_pos hε)
  let h : ℝ := δ / 2
  have hh : 0 < h := half_pos hδ
  have hh_lt : h < δ := by dsimp only [h]; linarith
  have hpos_slope : |slope g β (β + h) - deriv g β| < ε / 2 := by
    refine hball (show β + h ≠ β by linarith) ?_
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hh]; exact hh_lt
  have hneg_slope : |slope g β (β - h) - deriv g β| < ε / 2 := by
    refine hball (show β - h ≠ β by linarith) ?_
    rw [Real.dist_eq, show (β - h) - β = -h by ring, abs_neg, abs_of_pos hh]; exact hh_lt
  have hlim_hi : Tendsto (fun S ↦ slope (f S) β (β + h)) atTop (nhds (slope g β (β + h))) := by
    simp only [slope_def_field, add_sub_cancel_left]
    exact ((hf_lim (β + h)).sub (hf_lim β)).div_const h
  have hlim_lo : Tendsto (fun S ↦ slope (f S) (β - h) β) atTop (nhds (slope g β (β - h))) := by
    simp only [slope_def_field]
    have heq : ∀ S, (f S β - f S (β - h)) / (β - (β - h)) =
        (f S (β - h) - f S β) / (-h) := fun S ↦ by
      have : β - (β - h) = h := by ring
      rw [this]; ring
    rw [show (g (β - h) - g β) / ((β - h) - β) = (g (β - h) - g β) / (-h) by congr 1; ring]
    exact (((hf_lim (β - h)).sub (hf_lim β)).div_const (-h)).congr fun S ↦ (heq S).symm
  have hev_hi := hlim_hi.eventually
    (Iio_mem_nhds (by linarith [(abs_lt.mp hpos_slope).2] : slope g β (β + h) < deriv g β + ε))
  have hev_lo := hlim_lo.eventually
    (Ioi_mem_nhds (by linarith [(abs_lt.mp hneg_slope).1] : deriv g β - ε < slope g β (β - h)))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp ((hf_conv.and hf_diff).and (hev_hi.and hev_lo))
  refine ⟨S₀, fun S hS ↦ ?_⟩
  obtain ⟨⟨hc, hd⟩, hhi, hlo⟩ := hS₀ S hS
  have h1 : deriv (f S) β ≤ slope (f S) β (β + h) :=
    hc.deriv_le_slope (Set.mem_univ _) (Set.mem_univ _) (by linarith) hd
  have h2 : slope (f S) (β - h) β ≤ deriv (f S) β :=
    hc.slope_le_deriv (Set.mem_univ _) (Set.mem_univ _) (by linarith) hd
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Thermodynamic limit of Shannon entropy density `λ = 1` (repaired `Eq. (h1)`), proved via
Griffiths' lemma on the convex functions `(1 / S) log Z_{S, N S}(·)`. -/
theorem tendsto_zetaUrnRenyi_one_div (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 1 β else 0)
      atTop (nhds (renyiDensity 1 β r)) := by
  rw [renyiDensity_one]
  let f : ℕ → ℝ → ℝ := fun S b ↦ (1 / (S : ℝ)) * Real.log (zetaUrnZ S (N S) b)
  have hf_conv : ∀ᶠ S : ℕ in atTop, ConvexOn ℝ Set.univ (f S) := by
    filter_upwards [hN_mem] with S h
    exact (convexOn_log_zetaUrnZ h.1 h.2).smul (by positivity : (0 : ℝ) ≤ 1 / (S : ℝ))
  have hf_diff : ∀ᶠ S : ℕ in atTop, DifferentiableAt ℝ (f S) β := by
    filter_upwards [hN_mem] with S h
    exact ((hasDerivAt_log_zetaUrnZ h.1 h.2 β).const_mul (1 / (S : ℝ))).differentiableAt
  have hf_lim : ∀ b : ℝ, Tendsto (fun S ↦ f S b) atTop (nhds (thermoPotential b r)) :=
    fun b ↦ tendsto_log_zetaUrnZ_div b hr hN_mem hN_lim
  have hg_diff : DifferentiableAt ℝ (fun b ↦ thermoPotential b r) β :=
    (hasDerivAt_thermoPotential_beta β hr).differentiableAt
  have hlim := (hf_lim β).sub ((griffiths_tendsto_deriv hf_conv hf_diff hf_lim hg_diff).const_mul β)
  refine hlim.congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h),
    zetaUrnRenyi_one_eq_log_Z_sub_beta_deriv S (N S) h.1 h.2 β, mul_sub]
  have hd_eq : deriv (f S) β =
      (1 / (S : ℝ)) * deriv (fun b ↦ Real.log (zetaUrnZ S (N S) b)) β := by
    dsimp only [f]; exact deriv_const_mul _ (hasDerivAt_log_zetaUrnZ h.1 h.2 β).differentiableAt
  rw [hd_eq]; dsimp only [f]; ring

/-- Thermodynamic limit of min-entropy density `λ = ∞` for `β ≥ 0`. -/
theorem tendsto_zetaUrnRenyi_top_div_of_nonneg {β : ℝ} (hβ : 0 ≤ β)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 ∞ β else 0)
      atTop (nhds (renyiDensity ∞ β r)) := by
  rw [renyiDensity_top_of_nonneg hβ]
  have hlog_div : Tendsto (fun S : ℕ ↦ Real.log (S : ℝ) / (S : ℝ)) atTop (nhds 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun S ↦ by simp [Function.comp_apply]
  have hinf_lim : Tendsto
      (fun S : ℕ ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * (β * ⨅ σ : ZetaUrnState S (N S), zetaUrnEnergy σ) else 0)
      atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hlog_div.const_mul β) ?_ ?_
    · filter_upwards [hN_mem] with S h
      rw [dite_eq_left_of_eq_true (eq_true h)]
      have _ : Nonempty (ZetaUrnState S (N S)) := nonempty_zetaUrnState h.1 h.2
      exact mul_nonneg (by positivity)
        (mul_nonneg hβ (le_ciInf fun σ ↦ zetaUrnEnergy_nonneg σ))
    · filter_upwards [hN_mem] with S h
      rw [dite_eq_left_of_eq_true (eq_true h)]
      let i₀ : Fin (N S) := ⟨0, h.1⟩
      let s₀ : Fin (N S) → ℕ := fun i ↦ if i = i₀ then S - N S + 1 else 1
      have hs₀_pos : ∀ i, 1 ≤ s₀ i := fun i ↦ by dsimp only [s₀]; split_ifs <;> omega
      have hs₀_sum : ∑ i : Fin (N S), s₀ i = S := by
        rw [← Finset.add_sum_erase _ s₀ (Finset.mem_univ i₀)]
        have h2 : ∑ i ∈ Finset.univ.erase i₀, s₀ i = N S - 1 := by
          trans ∑ _ ∈ Finset.univ.erase i₀, 1
          · exact Finset.sum_congr rfl fun i hi ↦ by
              dsimp only [s₀]
              exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.ne_of_mem_erase hi)
          · simp [Finset.card_erase_of_mem (Finset.mem_univ i₀)]
        rw [h2]; dsimp only [s₀]; simp only [↓reduceIte]; omega
      let σ₀ : ZetaUrnState S (N S) :=
        (zetaUrnStateEquivVec S (N S)).symm ⟨s₀, hs₀_pos, hs₀_sum⟩
      have hE₀ : zetaUrnEnergy σ₀ ≤ Real.log (S : ℝ) := by
        rw [zetaUrnEnergy_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
        have hvec : (zetaUrnStateEquivVec S (N S) σ₀).1 = s₀ := by
          dsimp only [σ₀]; rw [Equiv.apply_symm_apply]
        have hrest : ∑ i ∈ Finset.univ.erase i₀,
            Real.log ((zetaUrnStateEquivVec S (N S) σ₀).1 i : ℝ) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            rw [hvec]; dsimp only [s₀]
            rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc (Finset.ne_of_mem_erase hi),
              Nat.cast_one, Real.log_one]
        rw [hrest, add_zero, hvec]; dsimp only [s₀]; simp only [↓reduceIte]
        exact Real.log_le_log (by positivity) ((Nat.cast_le (α := ℝ)).mpr (by omega))
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((ciInf_le (Finite.bddBelow_range _) σ₀).trans hE₀) hβ) (by positivity)).trans_eq
        (by ring)
  have htot := (tendsto_log_zetaUrnZ_div β hr hN_mem hN_lim).add hinf_lim
  rw [add_zero] at htot; refine htot.congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h),
    zetaUrnRenyi_top_of_nonneg S (N S) h.1 h.2 hβ, mul_add]

/-! ### Maximal Energy Density Limit and Negative-`β` Min-Entropy -/

private lemma log_nat_le_secant {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    Real.log (s : ℝ) ≤
      Real.log (k : ℝ) + (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) * ((s : ℝ) - k) := by
  by_cases hks : s = k
  · subst hks; simp
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hs0 : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hk_mem : (k : ℝ) ∈ Set.Ioi (0 : ℝ) := hk0
  have hs_mem : (s : ℝ) ∈ Set.Ioi (0 : ℝ) \ {(k : ℝ)} :=
    ⟨hs0, fun h ↦ hks (by exact_mod_cast Set.mem_singleton_iff.mp h)⟩
  have hk1_mem : (k + 1 : ℝ) ∈ Set.Ioi (0 : ℝ) \ {(k : ℝ)} :=
    ⟨Set.mem_Ioi.mpr (by positivity), fun h ↦ by linarith [Set.mem_singleton_iff.mp h]⟩
  have hanti := strictConcaveOn_log_Ioi.concaveOn.slope_anti hk_mem
  rcases lt_or_gt_of_ne hks with hlt | hgt
  · have h1 := hanti hs_mem hk1_mem (by exact_mod_cast hlt.le.trans (Nat.le_succ k))
    rw [slope_def_field, slope_def_field, show (k + 1 : ℝ) - k = 1 by ring, div_one] at h1
    have hneg : (s : ℝ) - k < 0 := sub_neg.mpr (by exact_mod_cast hlt)
    have h2 := mul_le_mul_of_nonpos_left h1 hneg.le
    rw [mul_div_cancel₀ _ hneg.ne, mul_comm] at h2; linarith
  · have h1 := hanti hk1_mem hs_mem (by exact_mod_cast hgt)
    rw [slope_def_field, slope_def_field, show (k + 1 : ℝ) - k = 1 by ring, div_one] at h1
    have hpos : 0 < (s : ℝ) - k := sub_pos.mpr (by exact_mod_cast hgt)
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_div_cancel₀ _ hpos.ne', mul_comm] at h2; linarith

private lemma zetaUrnEnergy_le_secant (k S m : ℕ) (hk : 1 ≤ k) (σ : ZetaUrnState S m) :
    zetaUrnEnergy σ ≤
      (((k + 1 : ℝ) * m - S) * Real.log (k : ℝ) + (S - (k : ℝ) * m) * Real.log (k + 1 : ℝ)) := by
  rw [zetaUrnEnergy_def]
  have hsum_s : (S : ℝ) = ∑ i : Fin m, ((zetaUrnStateEquivVec S m σ).1 i : ℝ) := by
    exact_mod_cast (zetaUrnStateEquivVec S m σ).2.2.symm
  calc ∑ i : Fin m, Real.log ((zetaUrnStateEquivVec S m σ).1 i : ℝ)
      ≤ ∑ i : Fin m, (Real.log (k : ℝ) +
          (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) *
            (((zetaUrnStateEquivVec S m σ).1 i : ℝ) - k)) :=
        Finset.sum_le_sum fun i _ ↦ log_nat_le_secant hk ((zetaUrnStateEquivVec S m σ).2.1 i)
    _ = (m : ℝ) * Real.log (k : ℝ) +
          (Real.log (k + 1 : ℝ) - Real.log (k : ℝ)) * ((S : ℝ) - (m : ℝ) * k) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib, ← hsum_s]
    _ = ((k + 1 : ℝ) * m - S) * Real.log (k : ℝ) + (S - (k : ℝ) * m) * Real.log (k + 1 : ℝ) := by
        ring

private lemma card_filter_lt_fin (m rem : ℕ) (h : rem ≤ m) :
    (Finset.univ.filter (fun i : Fin m ↦ i.1 < rem)).card = rem := by
  have heq : Finset.univ.filter (fun i : Fin m ↦ i.1 < rem) =
      Finset.univ.map ⟨Fin.castLE h, Fin.castLE_injective h⟩ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private lemma exists_state_two_level_energy (S m : ℕ) (hm : 1 ≤ m) (hmS : m ≤ S) :
    ∃ σ₀ : ZetaUrnState S m,
      let q : ℕ := S / m
      zetaUrnEnergy σ₀ =
        (((q + 1 : ℝ) * m - S) * Real.log (q : ℝ) +
          (S - (q : ℝ) * m) * Real.log (q + 1 : ℝ)) := by
  let q : ℕ := S / m
  let rem : ℕ := S % m
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hmS)
  have hrem : rem < m := Nat.mod_lt S (by omega)
  have hdiv : q * m + rem = S := by rw [Nat.mul_comm, Nat.div_add_mod]
  let s₀ : Fin m → ℕ := fun i ↦ if i.1 < rem then q + 1 else q
  have hcard1 : (Finset.univ.filter (fun i : Fin m ↦ i.1 < rem)).card = rem :=
    card_filter_lt_fin m rem hrem.le
  have hcard2 : (Finset.univ.filter (fun i : Fin m ↦ ¬(i.1 < rem))).card = m - rem := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin m ↦ i.1 < rem)
    rw [Finset.card_univ, Fintype.card_fin, hcard1] at htot; omega
  have hs₀_sum : ∑ i : Fin m, s₀ i = S := by
    change ∑ i : Fin m, (if i.1 < rem then q + 1 else q) = S
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard2, smul_eq_mul,
      smul_eq_mul, show rem * (q + 1) + (m - rem) * q = rem + (rem + (m - rem)) * q by ring,
      Nat.add_sub_cancel' hrem.le]
    linarith [Nat.mul_comm m q]
  let σ₀ : ZetaUrnState S m :=
    (zetaUrnStateEquivVec S m).symm ⟨s₀, fun i ↦ by dsimp only [s₀]; split_ifs <;> omega, hs₀_sum⟩
  refine ⟨σ₀, ?_⟩; rw [zetaUrnEnergy_def]
  have hterm : ∀ i : Fin m, Real.log ((zetaUrnStateEquivVec S m σ₀).1 i : ℝ) =
      if i.1 < rem then Real.log (q + 1 : ℝ) else Real.log (q : ℝ) := fun i ↦ by
    dsimp only [σ₀]; rw [Equiv.apply_symm_apply]; dsimp only [s₀]; split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard1, hcard2,
    nsmul_eq_mul, nsmul_eq_mul]
  have hdiv_r : (q : ℝ) * m + rem = S := by exact_mod_cast hdiv
  rw [show (rem : ℝ) = S - (q : ℝ) * m by linarith,
    show ((m - rem : ℕ) : ℝ) = (q + 1 : ℝ) * m - S by rw [Nat.cast_sub hrem.le]; linarith]
  ring

/-- Thermodynamic limit of maximal logarithmic energy density `(1 / S) * max_σ E_σ → E_max(r)`. -/
theorem tendsto_max_zetaUrnEnergy_div {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto (fun S : ℕ ↦ (1 / (S : ℝ)) * ⨆ σ : ZetaUrnState S (N S), zetaUrnEnergy σ) atTop
      (nhds (maxEnergyDensity r)) := by
  let k : ℕ := Nat.floor (1 / r)
  have hk1 : 1 ≤ k := (Nat.le_floor_iff (div_nonneg zero_le_one hr.1.le)).mpr
    (by simpa using (one_le_div hr.1).mpr hr.2.le)
  let f : ℕ → ℝ → ℝ := fun k₀ x ↦
    ((k₀ + 1 : ℝ) * x - 1) * Real.log (k₀ : ℝ) + (1 - (k₀ : ℝ) * x) * Real.log (k₀ + 1 : ℝ)
  have hf_k_lim : Tendsto (fun S ↦ f k ((N S : ℝ) / S)) atTop (nhds (maxEnergyDensity r)) := by
    rw [maxEnergyDensity_def]
    change Tendsto (fun S ↦ f k ((N S : ℝ) / S)) atTop (nhds (f k r))
    exact ((by dsimp only [f]; fun_prop : Continuous (f k)).tendsto r).comp hN_lim
  have hupper_ev : ∀ᶠ S : ℕ in atTop,
      (1 / (S : ℝ)) * (⨆ σ : ZetaUrnState S (N S), zetaUrnEnergy σ) ≤ f k ((N S : ℝ) / S) := by
    filter_upwards [hN_mem] with S h
    have _ : Nonempty (ZetaUrnState S (N S)) := nonempty_zetaUrnState h.1 h.2
    have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (h.1.trans h.2)
    have hsup_le := ciSup_le fun σ ↦ zetaUrnEnergy_le_secant k S (N S) hk1 σ
    calc (1 / (S : ℝ)) * (⨆ σ : ZetaUrnState S (N S), zetaUrnEnergy σ)
        ≤ (1 / (S : ℝ)) * (((k + 1 : ℝ) * N S - S) * Real.log (k : ℝ) +
            (S - (k : ℝ) * N S) * Real.log (k + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsup_le (by positivity)
      _ = f k ((N S : ℝ) / S) := by dsimp only [f]; field_simp [hS_pos.ne']
  have hlo_inv : Tendsto (fun S : ℕ ↦ (S : ℝ) / (N S : ℝ)) atTop (nhds (1 / r)) := by
    refine ((tendsto_const_nhds (x := (1 : ℝ))).div hN_lim hr.1.ne').congr' ?_
    filter_upwards [hN_mem] with S _; dsimp only [Pi.div_apply]; rw [one_div, inv_div]
  have hlo : (k : ℝ) ≤ 1 / r := Nat.floor_le (div_nonneg zero_le_one hr.1.le)
  have hhi : 1 / r < (k : ℝ) + 1 := Nat.lt_floor_add_one (1 / r)
  rcases eq_or_lt_of_le hlo with heq | hgt
  · have hk2 : 2 ≤ k := by
      by_contra hlt; have hk_eq : k = 1 := by omega
      rw [hk_eq, Nat.cast_one, eq_div_iff hr.1.ne', one_mul] at heq; linarith [hr.2]
    have hkr : (k : ℝ) * r = 1 := by rw [heq, div_mul_cancel₀ _ hr.1.ne']
    have hf_km1_lim :
        Tendsto (fun S ↦ f (k - 1) ((N S : ℝ) / S)) atTop (nhds (maxEnergyDensity r)) := by
      rw [maxEnergyDensity_def]
      have hval1 : f (k - 1) r = ((k + 1 : ℝ) * r - 1) * Real.log (k : ℝ) +
          (1 - (k : ℝ) * r) * Real.log (k + 1 : ℝ) := by
        dsimp only [f]; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
        rw [show (k : ℝ) * r - 1 = 0 by linarith, show ((k : ℝ) + 1) * r - 1 = r by linarith,
          show 1 - ((k : ℝ) - 1) * r = r by linarith, show 1 - (k : ℝ) * r = 0 by linarith]; ring
      rw [← hval1]
      exact ((by dsimp only [f]; fun_prop : Continuous (f (k - 1))).tendsto r).comp hN_lim
    have hmin_lim : Tendsto (fun S ↦ min (f k ((N S : ℝ) / S)) (f (k - 1) ((N S : ℝ) / S))) atTop
        (nhds (maxEnergyDensity r)) := by simpa using hf_k_lim.min hf_km1_lim
    have hlo_ev : ∀ᶠ S : ℕ in atTop, min (f k ((N S : ℝ) / S)) (f (k - 1) ((N S : ℝ) / S)) ≤
          (1 / (S : ℝ)) * (⨆ σ : ZetaUrnState S (N S), zetaUrnEnergy σ) := by
      have hmem_inv := hlo_inv.eventually
        (Ioo_mem_nhds (by linarith : (k : ℝ) - 1 < 1 / r) (by linarith : 1 / r < (k : ℝ) + 1))
      filter_upwards [hN_mem, hmem_inv] with S h hq_mem
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (h.1.trans h.2)
      have hN_pos : (0 : ℝ) < (N S : ℝ) := by exact_mod_cast h.1
      obtain ⟨σ₀, hσ₀⟩ := exists_state_two_level_energy S (N S) h.1 h.2
      have hq_lo : k - 1 ≤ S / N S := (Nat.le_div_iff_mul_le h.1).mpr (by
        have h1 : ((k - 1 : ℕ) : ℝ) < (S : ℝ) / (N S : ℝ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]; exact hq_mem.1
        exact_mod_cast ((lt_div_iff₀ hN_pos).mp h1).le)
      have hq_hi : S / N S ≤ k := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h.1).mpr
        (by exact_mod_cast ((div_lt_iff₀ hN_pos).mp hq_mem.2)))
      have hge_min : min (f k ((N S : ℝ) / S)) (f (k - 1) ((N S : ℝ) / S)) ≤
          (1 / (S : ℝ)) * zetaUrnEnergy σ₀ := by
        rw [show (1 / (S : ℝ)) * zetaUrnEnergy σ₀ = f (S / N S) ((N S : ℝ) / S) by
          rw [hσ₀]; dsimp only [f]; field_simp [hS_pos.ne']]
        rcases eq_or_lt_of_le hq_hi with hqk | hq_lt
        · rw [hqk]; exact min_le_left _ _
        · rw [show S / N S = k - 1 by omega]; exact min_le_right _ _
      exact hge_min.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (Finite.bddAbove_range _) σ₀) (by positivity))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin_lim hf_k_lim hlo_ev hupper_ev
  · have hlo_ev : ∀ᶠ S : ℕ in atTop,
        f k ((N S : ℝ) / S) ≤ (1 / (S : ℝ)) * (⨆ σ : ZetaUrnState S (N S), zetaUrnEnergy σ) := by
      have hmem_inv := hlo_inv.eventually (Ioo_mem_nhds hgt hhi)
      filter_upwards [hN_mem, hmem_inv] with S h hq_mem
      have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (h.1.trans h.2)
      have hN_pos : (0 : ℝ) < (N S : ℝ) := by exact_mod_cast h.1
      obtain ⟨σ₀, hσ₀⟩ := exists_state_two_level_energy S (N S) h.1 h.2
      have hq_eq : S / N S = k := Nat.le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h.1).mpr
          (by exact_mod_cast (div_lt_iff₀ hN_pos).mp hq_mem.2)))
        ((Nat.le_div_iff_mul_le h.1).mpr
          (by exact_mod_cast ((lt_div_iff₀ hN_pos).mp hq_mem.1).le))
      rw [show f k ((N S : ℝ) / S) = (1 / (S : ℝ)) * zetaUrnEnergy σ₀ by
        rw [hσ₀, hq_eq]; dsimp only [f]; field_simp [hS_pos.ne']]
      exact mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range _) σ₀) (by positivity)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_k_lim hf_k_lim hlo_ev hupper_ev

/-- Finite-volume min-entropy formula for `β < 0`:
`H_∞(S, N, β) = log Z_{S, N}(β) + β * sup_σ E_σ`. -/
theorem zetaUrnRenyi_top_of_neg (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) {β : ℝ} (hβ : β < 0) :
    zetaUrnRenyi S N hN hNS ∞ β =
      Real.log (zetaUrnZ S N β) + β * ⨆ σ : ZetaUrnState S N, zetaUrnEnergy σ := by
  have _ : Nonempty (ZetaUrnState S N) := nonempty_zetaUrnState hN hNS
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.univ.exists_max_image (zetaUrnEnergy (S := S) (N := N))
    Finset.univ_nonempty
  have hsupE : (⨆ σ : ZetaUrnState S N, zetaUrnEnergy σ) = zetaUrnEnergy σ₀ :=
    le_antisymm (ciSup_le fun σ ↦ hσ₀ σ (Finset.mem_univ _)) (le_ciSup (Finite.bddAbove_range _) σ₀)
  have hsup : (⨆ σ : ZetaUrnState S N, Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) =
      Real.exp (-β * zetaUrnEnergy σ₀) / zetaUrnZ S N β := by
    refine le_antisymm (ciSup_le fun σ ↦ ?_) (le_ciSup (Finite.bddAbove_range
      (fun σ : ZetaUrnState S N ↦ Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β)) σ₀)
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
    nlinarith [hσ₀ σ (Finset.mem_univ _)]
  rw [zetaUrnRenyi_top, hsup, hsupE, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]; ring

/-- Thermodynamic limit of min-entropy density `λ = ∞` for `β < 0`. -/
theorem tendsto_zetaUrnRenyi_top_div_of_neg {β : ℝ} (hβ : β < 0)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 ∞ β else 0)
      atTop (nhds (renyiDensity ∞ β r)) := by
  rw [renyiDensity_top_of_neg hβ]
  refine ((tendsto_log_zetaUrnZ_div β hr hN_mem hN_lim).add
    ((tendsto_max_zetaUrnEnergy_div hr hN_mem hN_lim).const_mul β)).congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), zetaUrnRenyi_top_of_neg S (N S) h.1 h.2 hβ]; ring

/-- Unified thermodynamic limit of R\'enyi entropy density for every extended order
`λ : ℝ≥0∞` and `β : ℝ`. -/
theorem tendsto_zetaUrnRenyi_div (lam : ℝ≥0∞) (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyi S (N S) h.1 h.2 lam β else 0)
      atTop (nhds (renyiDensity lam β r)) := by
  by_cases h0 : lam = 0
  · subst h0; exact tendsto_zetaUrnRenyi_zero_div β hr hN_mem hN_lim
  by_cases h1 : lam = 1
  · subst h1; exact tendsto_zetaUrnRenyi_one_div β hr hN_mem hN_lim
  by_cases htop : lam = ∞
  · subst htop
    rcases le_or_gt 0 β with hβ | hβ
    · exact tendsto_zetaUrnRenyi_top_div_of_nonneg hβ hr hN_mem hN_lim
    · exact tendsto_zetaUrnRenyi_top_div_of_neg hβ hr hN_mem hN_lim
  have hlt : 0 < lam.toReal := ENNReal.toReal_pos h0 htop
  have hne : lam.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff lam).mp h)
  have hcoe : ENNReal.ofReal lam.toReal = lam := ENNReal.ofReal_toReal htop
  simpa [hcoe] using tendsto_zetaUrnRenyi_ofReal_div hlt hne β hr hN_mem hN_lim

/-! ### R\'enyi Divergence Limit, Nonnegativity, and Monotonicity -/

/-- Thermodynamic limit of finite-order R\'enyi divergence density (`Eq. (27)`) for
`0 < λ ≠ 1`. -/
theorem tendsto_zetaUrnRenyiDiv_ofReal_div {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1)
    (β₁ β₂ : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1)
    {N : ℕ → ℕ} (hN_mem : ∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S)
    (hN_lim : Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r)) :
    Tendsto
      (fun S ↦ if h : 1 ≤ N S ∧ N S ≤ S then
        (1 / (S : ℝ)) * zetaUrnRenyiDiv S (N S) h.1 h.2 (ENNReal.ofReal lam) β₁ β₂ else 0)
      atTop (nhds (renyiDivDensity (ENNReal.ofReal lam) β₁ β₂ r)) := by
  rw [renyiDivDensity_ofReal hlam0 hlam1]
  have h1 := tendsto_log_zetaUrnZ_div (lam * β₁ - (lam - 1) * β₂) hr hN_mem hN_lim
  have h2 := tendsto_log_zetaUrnZ_div β₁ hr hN_mem hN_lim
  have h3 := tendsto_log_zetaUrnZ_div β₂ hr hN_mem hN_lim
  have hlim := (((h1.sub (h2.const_mul lam)).add (h3.const_mul (lam - 1))).div_const (lam - 1))
  refine hlim.congr' ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h),
    zetaUrnRenyiDiv_eq_log_ratio_Z h.1 h.2 hlam0 hlam1 β₁ β₂]
  have hZ1 := zetaUrnZ_pos h.1 h.2 β₁
  have hZ2 := zetaUrnZ_pos h.1 h.2 β₂
  have hZ3 := zetaUrnZ_pos h.1 h.2 (lam * β₁ - (lam - 1) * β₂)
  rw [Real.log_div (mul_pos hZ3 (Real.rpow_pos_of_pos hZ2 _)).ne'
      (Real.rpow_pos_of_pos hZ1 _).ne',
    Real.log_mul hZ3.ne' (Real.rpow_pos_of_pos hZ2 _).ne',
    Real.log_rpow hZ2, Real.log_rpow hZ1]
  ring

private lemma exists_canonical_sequence {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    ∃ N : ℕ → ℕ, (∀ᶠ S : ℕ in atTop, 1 ≤ N S ∧ N S ≤ S) ∧
      Tendsto (fun S ↦ (N S : ℝ) / S) atTop (nhds r) := by
  let N : ℕ → ℕ := fun S ↦ Nat.floor (r * (S : ℝ))
  refine ⟨N, ?_, ?_⟩
  · have h1 : ∀ᶠ S : ℕ in atTop, 1 / r ≤ (S : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / r))
    filter_upwards [h1, eventually_ge_atTop 1] with S hS hS1
    have hnn : 0 ≤ r * (S : ℝ) := mul_nonneg hr.1.le (Nat.cast_nonneg _)
    have hlo : 1 ≤ N S := (Nat.le_floor_iff hnn).mpr (by
      calc ((1 : ℕ) : ℝ) = r * (1 / r) := by rw [Nat.cast_one]; field_simp [hr.1.ne']
        _ ≤ r * (S : ℝ) := mul_le_mul_of_nonneg_left hS hr.1.le)
    have hhi : N S ≤ S := by
      have : (N S : ℝ) ≤ r * (S : ℝ) := Nat.floor_le hnn
      exact_mod_cast this.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hr.2.le)
    exact ⟨hlo, hhi⟩
  · have hinv : Tendsto (fun S : ℕ ↦ r - 1 / (S : ℝ)) atTop (nhds r) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
          Tendsto (fun S : ℕ ↦ (1 : ℝ) / S) atTop (nhds 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with S hS
      have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
      have hlt := Nat.lt_floor_add_one (r * (S : ℝ))
      rw [le_div_iff₀ hS_pos, sub_mul, one_div_mul_cancel hS_pos.ne']; linarith
    · filter_upwards [eventually_ge_atTop 1] with S hS
      have hS_pos : (0 : ℝ) < (S : ℝ) := by positivity
      rw [div_le_iff₀ hS_pos]; exact Nat.floor_le (mul_nonneg hr.1.le hS_pos.le)

/-- Asymptotic R\'enyi entropy density `h_λ(β, r)` is antitone in order `λ : ℝ≥0∞`. -/
theorem renyiDensity_antitone_order (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    Antitone (fun lam : ℝ≥0∞ ↦ renyiDensity lam β r) := by
  intro lam₁ lam₂ hlam
  obtain ⟨N, hN_mem, hN_lim⟩ := exists_canonical_sequence hr
  refine le_of_tendsto_of_tendsto (tendsto_zetaUrnRenyi_div lam₂ β hr hN_mem hN_lim)
    (tendsto_zetaUrnRenyi_div lam₁ β hr hN_mem hN_lim) ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  exact mul_le_mul_of_nonneg_left (zetaUrnRenyi_antitone_order S (N S) h.1 h.2 β hlam)
    (by positivity)

/-- Asymptotic R\'enyi entropy density `h_λ(β, r)` is antitone in `β ≥ 0` for every order `λ`. -/
theorem renyiDensity_antitoneOn_beta (lam : ℝ≥0∞) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    AntitoneOn (fun β ↦ renyiDensity lam β r) (Set.Ici 0) := by
  intro β₁ hβ₁ β₂ hβ₂ hβ
  obtain ⟨N, hN_mem, hN_lim⟩ := exists_canonical_sequence hr
  refine le_of_tendsto_of_tendsto (tendsto_zetaUrnRenyi_div lam β₂ hr hN_mem hN_lim)
    (tendsto_zetaUrnRenyi_div lam β₁ hr hN_mem hN_lim) ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h)]
  exact mul_le_mul_of_nonneg_left (zetaUrnRenyi_antitone_beta S (N S) h.1 h.2 lam hβ₁ hβ₂ hβ)
    (by positivity)

/-- Asymptotic R\'enyi entropy density `h_λ(β, r)` is nonnegative for every `λ : ℝ≥0∞`,
`β : ℝ`, and `r ∈ (0, 1)`. -/
theorem renyiDensity_nonneg (lam : ℝ≥0∞) (β : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo 0 1) :
    0 ≤ renyiDensity lam β r := by
  obtain ⟨N, hN_mem, hN_lim⟩ := exists_canonical_sequence hr
  refine ge_of_tendsto (tendsto_zetaUrnRenyi_div lam β hr hN_mem hN_lim) ?_
  filter_upwards [hN_mem] with S h
  rw [dite_eq_left_of_eq_true (eq_true h)]
  refine mul_nonneg (by positivity) ?_
  rw [zetaUrnRenyi_def]; exact InformationTheory.pmfRenyiEntropyReal_nonneg _ _

end Papers.arxiv_2307_14472
