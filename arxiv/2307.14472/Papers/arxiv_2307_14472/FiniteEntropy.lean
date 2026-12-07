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

public import PaperLib.InformationTheory.Entropy.Tsallis
public import PaperLib.InformationTheory.Renyi.Divergence
public import PaperLib.Probability.Combinatorics.SubsetSumEntropy
public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2307_14472.Model

import PaperLib.InformationTheory.Entropy.Shannon
import PaperLib.InformationTheory.Renyi.Entropy
import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite-Volume R\'enyi Entropy, Hill Numbers, and R\'enyi Divergence

Formalizes finite-volume diversity measures and R\'enyi divergences on the zeta-urn Gibbs
ensemble from *R\'enyi Entropy of Zeta-Urns* (`arXiv:2307.14472v3`):

* Finite-volume R\'enyi entropy `zetaUrnRenyi` (`Eqs. (HZ)`, `(HF)`, `(8)`), special orders
  `λ = 0, 1, ∞`, order limits `λ → 0⁺, 1, ∞`, and monotonicity in both `λ` and `β ≥ 0`.
* Hill numbers `zetaUrnHill`, inverse participation ratio `D_2`, uniform case `D_λ(β = 0)`,
  Leinster--Cobbold similarity-sensitive Hill numbers `leinsterCobboldHill` (`Z = I`),
  Tsallis entropy `zetaUrnTsallis`, and Gini--Simpson index `zetaUrnGiniSimpson`.
* Finite-volume R\'enyi divergence `zetaUrnRenyiDiv` (`Eq. (delta)`), and the small-`Δβ`
  heat-capacity quadratic expansion `(λ t² / 2) (log Z)''(β) + o(t²)`.

## Main declarations

* `zetaUrnRenyi`, `zetaUrnRenyi_eq_log_ratio_Z`, `zetaUrnRenyi_eq_qDeriv_freeEnergy`,
  `zetaUrnRenyi_one_eq_log_Z_sub_beta_deriv`, `zetaUrnRenyi_top_of_nonneg`,
  `zetaUrnRenyi_antitone_order`, `zetaUrnRenyi_antitone_beta`.
* `zetaUrnHill`, `leinsterCobboldHill`, `zetaUrnTsallis`, `zetaUrnGiniSimpson`.
* `zetaUrnRenyiDiv`, `zetaUrnRenyiDiv_eq_log_ratio_Z`, `zetaUrnRenyiDiv_self_add_isLittleO`.

## Source correspondence

* `main.tex` (`arXiv:2307.14472v3`):
  - Eq. `(\ref{diversities})` (`L69-L84`): `zetaUrnRenyi`, `zetaUrnTsallis`, `zetaUrnGiniSimpson`.
  - Eqs. `(2)`--`(5)` (`L86-L107`): `zetaUrnHill`, `leinsterCobboldHill`,
    `zetaUrnHill_zero`, `zetaUrnHill_two`, `zetaUrnHill_uniform`.
  - Eqs. `(\ref{HZ})`, `(\ref{HF})`, `(8)` (`L118-L133`): `zetaUrnRenyi_eq_log_ratio_Z`,
    `zetaUrnRenyi_eq_qDeriv_freeEnergy`.
  - Eqs. `(23)`--`(\ref{delta})`, `(26)` (`L497-L523`): `zetaUrnRenyiDiv`,
    `zetaUrnRenyiDiv_eq_log_ratio_Z`, `zetaUrnRenyiDiv_self_add_isLittleO`.

## Formalization Notes

None in this module (finite-volume `H_1` identity holds with the explicit factor `β` as
`H_1 = log Z(β) - β (log Z)'(β)`).
-/

public section

namespace Papers.arxiv_2307_14472

open scoped BigOperators ENNReal Finset Topology
open Filter InformationTheory MeasureTheory

/-! ### Finite-Volume Rényi Entropy -/

/-- Finite-volume R\'enyi entropy `H_λ(S, N, β)` of order `λ : ℝ≥0∞` on `zetaUrnPMF`. -/
noncomputable def zetaUrnRenyi (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S)
    (lam : ℝ≥0∞) (β : ℝ) : ℝ :=
  pmfRenyiEntropyReal lam (zetaUrnPMF S N hN hNS β)

/-- Defining formula for `zetaUrnRenyi`. -/
theorem zetaUrnRenyi_def (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (lam : ℝ≥0∞) (β : ℝ) :
    zetaUrnRenyi S N hN hNS lam β = pmfRenyiEntropyReal lam (zetaUrnPMF S N hN hNS β) := by
  dsimp only [zetaUrnRenyi]

/-- At `λ = 0`, `H_0 = log ((S - 1).choose (N - 1))`. -/
@[simp, grind =]
theorem zetaUrnRenyi_zero (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnRenyi S N hN hNS 0 β = Real.log ((S - 1).choose (N - 1) : ℝ) := by
  rw [zetaUrnRenyi_def, pmfRenyiEntropyReal_zero_fintype, support_zetaUrnPMF,
    Set.ncard_univ, Nat.card_eq_fintype_card, card_zetaUrnState (hN.trans hNS) hN]

/-- At `λ = 1`, `H_1` equals the Shannon entropy `pmfShannonEntropyReal`. -/
@[simp, grind =]
theorem zetaUrnRenyi_one (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnRenyi S N hN hNS 1 β = pmfShannonEntropyReal (zetaUrnPMF S N hN hNS β) := by
  rw [zetaUrnRenyi_def, pmfRenyiEntropyReal_one_fintype]

/-- Exact finite-volume Shannon entropy formula `H_1 = log Z(β) - β (log Z)'(β)`. -/
theorem zetaUrnRenyi_one_eq_log_Z_sub_beta_deriv (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S)
    (β : ℝ) :
    zetaUrnRenyi S N hN hNS 1 β =
      Real.log (zetaUrnZ S N β) - β * deriv (fun b ↦ Real.log (zetaUrnZ S N b)) β := by
  rw [zetaUrnRenyi_def, pmfRenyiEntropyReal_one_of_finite (Set.toFinite _)]
  have hfin : (zetaUrnPMF S N hN hNS β).support.toFinite.toFinset = Finset.univ := by
    ext σ; simp
  rw [hfin]
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  rw [(hasDerivAt_log_zetaUrnZ hN hNS β).deriv]
  have hsum :
      (∑ σ : ZetaUrnState S N,
          -(zetaUrnPMF S N hN hNS β σ).toReal * Real.log (zetaUrnPMF S N hN hNS β σ).toReal) =
        ∑ σ : ZetaUrnState S N,
          (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) *
            (β * zetaUrnEnergy σ + Real.log (zetaUrnZ S N β)) := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [zetaUrnPMF_toReal, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    ring
  rw [hsum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have h1 : (∑ σ : ZetaUrnState S N,
      (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) * (β * zetaUrnEnergy σ)) =
      β * (∑ σ : ZetaUrnState S N, zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ)) /
        zetaUrnZ S N β := by
    have hmul : ∀ σ : ZetaUrnState S N,
        (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) * (β * zetaUrnEnergy σ) =
          (β * (zetaUrnEnergy σ * Real.exp (-β * zetaUrnEnergy σ))) / zetaUrnZ S N β := fun σ ↦ by
      ring
    simp_rw [hmul, ← Finset.sum_div, Finset.mul_sum]
  have h2 : (∑ σ : ZetaUrnState S N,
      (Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) * Real.log (zetaUrnZ S N β)) =
      Real.log (zetaUrnZ S N β) := by
    rw [← Finset.sum_mul, ← Finset.sum_div, ← zetaUrnZ_def, div_self hZ.ne', one_mul]
  rw [h1, h2]
  ring

/-- Exact partition-function ratio identity (`Eq. (HZ)`):
`H_λ = (1 - λ)⁻¹ log (Z(λ β) / Z(β)^λ)`. -/
theorem zetaUrnRenyi_eq_log_ratio_Z {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β : ℝ) :
    zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β =
      (1 - lam)⁻¹ * Real.log (zetaUrnZ S N (lam * β) / (zetaUrnZ S N β) ^ lam) := by
  rw [zetaUrnRenyi_def, pmfRenyiEntropyReal_ofReal_fintype hlam0 hlam1]
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  congr 2
  have hterm : ∀ σ : ZetaUrnState S N,
      (zetaUrnPMF S N hN hNS β σ).toReal ^ lam =
        Real.exp (-(lam * β) * zetaUrnEnergy σ) / (zetaUrnZ S N β) ^ lam := by
    intro σ
    rw [zetaUrnPMF_toReal, Real.div_rpow (Real.exp_pos _).le hZ.le, ← Real.exp_mul]
    congr 2
    ring
  simp_rw [hterm, ← Finset.sum_div, ← zetaUrnZ_def]

/-- Exact free-energy `q`-derivative identity (`Eq. (HF)`):
`H_λ = λ β² (F(λ β) - F(β)) / (λ β - β)`. -/
theorem zetaUrnRenyi_eq_qDeriv_freeEnergy {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) {β : ℝ} (hβ : β ≠ 0) :
    zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β =
      lam * β ^ 2 *
        ((zetaUrnFreeEnergy S N (lam * β) - zetaUrnFreeEnergy S N β) / (lam * β - β)) := by
  rw [zetaUrnRenyi_eq_log_ratio_Z hN hNS hlam0 hlam1 β]
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  have hZlam : 0 < zetaUrnZ S N (lam * β) := zetaUrnZ_pos hN hNS (lam * β)
  rw [Real.log_div hZlam.ne' (Real.rpow_pos_of_pos hZ _).ne',
    Real.log_rpow hZ, zetaUrnFreeEnergy_eq_neg_div_log_Z, zetaUrnFreeEnergy_eq_neg_div_log_Z]
  have hsub : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam1.symm
  have hsub2 : lam * β - β ≠ 0 := by
    rw [← sub_one_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hlam1) hβ
  field_simp [hlam0.ne', hβ, hsub, hsub2]
  ring

/-- At `λ = ∞`, `H_∞ = -log max_σ p_σ`. -/
theorem zetaUrnRenyi_top (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnRenyi S N hN hNS ∞ β =
      -Real.log (⨆ σ : ZetaUrnState S N, Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) := by
  rw [zetaUrnRenyi_def, pmfRenyiEntropyReal_top]
  simp_rw [zetaUrnPMF_toReal]

/-- Min-entropy `H_∞` in terms of `log Z(β)` and minimum energy (for `β ≥ 0`). -/
theorem zetaUrnRenyi_top_of_nonneg (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) {β : ℝ} (hβ : 0 ≤ β) :
    zetaUrnRenyi S N hN hNS ∞ β =
      Real.log (zetaUrnZ S N β) +
        β * ⨅ σ : ZetaUrnState S N, zetaUrnEnergy σ := by
  have _ : Nonempty (ZetaUrnState S N) := nonempty_zetaUrnState hN hNS
  have hZ : 0 < zetaUrnZ S N β := zetaUrnZ_pos hN hNS β
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.univ.exists_min_image (zetaUrnEnergy (S := S) (N := N))
    Finset.univ_nonempty
  have hinf : (⨅ σ : ZetaUrnState S N, zetaUrnEnergy σ) = zetaUrnEnergy σ₀ :=
    le_antisymm (ciInf_le (Finite.bddBelow_range _) σ₀) (le_ciInf fun σ ↦ hσ₀ σ (Finset.mem_univ _))
  have hsup : (⨆ σ : ZetaUrnState S N, Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β) =
      Real.exp (-β * zetaUrnEnergy σ₀) / zetaUrnZ S N β := by
    refine le_antisymm (ciSup_le fun σ ↦ ?_)
      (le_ciSup (Finite.bddAbove_range (fun σ : ZetaUrnState S N ↦
        Real.exp (-β * zetaUrnEnergy σ) / zetaUrnZ S N β)) σ₀)
    refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le
    nlinarith [hσ₀ σ (Finset.mem_univ _)]
  rw [zetaUrnRenyi_top, hsup, hinf, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  ring

/-- Limit `λ → 0⁺` of finite-volume R\'enyi entropy recovers `H_0`. -/
theorem tendsto_zetaUrnRenyi_nhdsGT_zero (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    Tendsto (fun lam : ℝ ↦ zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (zetaUrnRenyi S N hN hNS 0 β)) :=
  tendsto_pmfRenyiEntropyReal_nhdsGT_zero (Set.toFinite _)

/-- Limit `λ → 1` of finite-volume R\'enyi entropy recovers Shannon entropy `H_1`. -/
theorem tendsto_zetaUrnRenyi_nhdsNE_one (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    Tendsto (fun lam : ℝ ↦ zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β)
      (nhdsWithin 1 {1}ᶜ) (nhds (zetaUrnRenyi S N hN hNS 1 β)) :=
  tendsto_pmfRenyiEntropyReal_nhdsNE_one (Set.toFinite _)

/-- Limit `λ → ∞` of finite-volume R\'enyi entropy recovers min-entropy `H_∞`. -/
theorem tendsto_zetaUrnRenyi_atTop (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    Tendsto (fun lam : ℝ ↦ zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β)
      atTop (nhds (zetaUrnRenyi S N hN hNS ∞ β)) :=
  tendsto_pmfRenyiEntropyReal_atTop _

/-! ### Hill Numbers, Leinster--Cobbold, Tsallis, and Monotonicity -/

/-- Hill number (diversity) `D_λ = exp H_λ` of order `λ : ℝ≥0∞`. -/
noncomputable def zetaUrnHill (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S)
    (lam : ℝ≥0∞) (β : ℝ) : ℝ :=
  Real.exp (zetaUrnRenyi S N hN hNS lam β)

/-- Explicit power-sum formula for `D_λ` when `0 < λ` and `λ ≠ 1`. -/
theorem zetaUrnHill_eq_rpow_sum {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β : ℝ) :
    zetaUrnHill S N hN hNS (ENNReal.ofReal lam) β =
      (∑ σ : ZetaUrnState S N, (zetaUrnPMF S N hN hNS β σ).toReal ^ lam) ^ (1 / (1 - lam)) := by
  rw [zetaUrnHill, zetaUrnRenyi_def, pmfRenyiEntropyReal_ofReal_fintype hlam0 hlam1]
  have hsum_pos : 0 < ∑ σ : ZetaUrnState S N, (zetaUrnPMF S N hN hNS β σ).toReal ^ lam := by
    obtain ⟨σ₀⟩ := nonempty_zetaUrnState hN hNS
    refine Finset.sum_pos' (fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _)
      ⟨σ₀, Finset.mem_univ _, Real.rpow_pos_of_pos ?_ _⟩
    rw [zetaUrnPMF_toReal]
    exact div_pos (Real.exp_pos _) (zetaUrnZ_pos hN hNS β)
  rw [one_div, Real.rpow_def_of_pos hsum_pos, mul_comm]

/-- `D_0` equals the number of distinct micro-states `(S - 1).choose (N - 1)`. -/
@[simp]
theorem zetaUrnHill_zero (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnHill S N hN hNS 0 β = ((S - 1).choose (N - 1) : ℝ) := by
  rw [zetaUrnHill, zetaUrnRenyi_zero]
  have hpos : (0 : ℝ) < ((S - 1).choose (N - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  exact Real.exp_log hpos

/-- `D_2` equals the inverse participation ratio `(∑_σ p_σ^2)⁻¹`. -/
theorem zetaUrnHill_two (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnHill S N hN hNS 2 β =
      (∑ σ : ZetaUrnState S N, (zetaUrnPMF S N hN hNS β σ).toReal ^ 2)⁻¹ := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, zetaUrnHill_eq_rpow_sum hN hNS (by norm_num) (by norm_num)]
  norm_num [Real.rpow_neg_one]

/-- At `β = 0` (uniform abundance), `D_λ` equals `#states` for all `λ : ℝ≥0∞`. -/
@[simp]
theorem zetaUrnHill_uniform (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (lam : ℝ≥0∞) :
    zetaUrnHill S N hN hNS lam 0 = ((S - 1).choose (N - 1) : ℝ) := by
  have _ : Nonempty (ZetaUrnState S N) := nonempty_zetaUrnState hN hNS
  have hunif : zetaUrnPMF S N hN hNS 0 = PMF.uniformFintype (ZetaUrnState S N) := by
    ext σ
    have hch : (0 : ℝ) < ((S - 1).choose (N - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    rw [zetaUrnPMF_apply, PMF.uniformFintype_apply, neg_zero, zero_mul, Real.exp_zero,
      zetaUrnZ_zero (hN.trans hNS) hN, ENNReal.ofReal_div_of_pos hch, ENNReal.ofReal_one,
      one_div]
    congr 1
    rw [card_zetaUrnState (hN.trans hNS) hN]
    norm_cast
  rw [zetaUrnHill, zetaUrnRenyi_def, hunif, pmfRenyiEntropyReal_def,
    pmfRenyiEntropy_of_apply_eq_inv_card _ (fun _ ↦ PMF.uniformFintype_apply _),
    card_zetaUrnState (hN.trans hNS) hN]
  have hpos : (0 : ℝ) < ((S - 1).choose (N - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega))),
    Real.exp_log hpos]

/-- Leinster--Cobbold similarity-sensitive Hill number `D_λ^Z` for similarity matrix `Z`. -/
noncomputable def leinsterCobboldHill {X : Type*} [Fintype X] (Z : X → X → ℝ)
    (p : PMF X) (lam : ℝ) : ℝ :=
  (∑ σ : X, (p σ).toReal * (∑ ν : X, Z σ ν * (p ν).toReal) ^ (lam - 1)) ^ (1 / (1 - lam))

/-- When `Z = I` (identity similarity matrix), `leinsterCobboldHill` reduces to `zetaUrnHill`. -/
theorem leinsterCobboldHill_identity_eq_zetaUrnHill {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β : ℝ) :
    leinsterCobboldHill (fun σ ν : ZetaUrnState S N ↦ if σ = ν then (1 : ℝ) else 0)
      (zetaUrnPMF S N hN hNS β) lam =
        zetaUrnHill S N hN hNS (ENNReal.ofReal lam) β := by
  classical
  rw [leinsterCobboldHill, zetaUrnHill_eq_rpow_sum hN hNS hlam0 hlam1 β]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsum : (∑ ν : ZetaUrnState S N,
      (if σ = ν then (1 : ℝ) else 0) * (zetaUrnPMF S N hN hNS β ν).toReal) =
      (zetaUrnPMF S N hN hNS β σ).toReal := by
    simp
  rw [hsum]
  have hp_pos : 0 < (zetaUrnPMF S N hN hNS β σ).toReal := by
    rw [zetaUrnPMF_toReal]
    exact div_pos (Real.exp_pos _) (zetaUrnZ_pos hN hNS β)
  rw [← Real.rpow_one_add' hp_pos.le (by linarith)]
  congr 1
  ring

/-- Tsallis entropy of `zetaUrnPMF` using `InformationTheory.tsallisEntropy`. -/
noncomputable def zetaUrnTsallis (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S)
    (q β : ℝ) : ℝ :=
  tsallisEntropy q (fun σ ↦ (zetaUrnPMF S N hN hNS β σ).toReal)

/-- Gini--Simpson index `1 - ∑_σ p_σ^2` of `zetaUrnPMF`. -/
noncomputable def zetaUrnGiniSimpson (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) : ℝ :=
  1 - ∑ σ : ZetaUrnState S N, (zetaUrnPMF S N hN hNS β σ).toReal ^ 2

/-- At `q = 2`, Tsallis entropy of `zetaUrnPMF` equals the Gini--Simpson index. -/
theorem zetaUrnTsallis_two_eq_giniSimpson (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    zetaUrnTsallis S N hN hNS 2 β = zetaUrnGiniSimpson S N hN hNS β := by
  rw [zetaUrnTsallis, tsallisEntropy_of_ne_one (by norm_num)]
  norm_num [zetaUrnGiniSimpson]

/-- Finite-volume R\'enyi entropy is antitone in order `λ : ℝ≥0∞`. -/
theorem zetaUrnRenyi_antitone_order (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (β : ℝ) :
    Antitone (fun lam : ℝ≥0∞ ↦ zetaUrnRenyi S N hN hNS lam β) :=
  pmfRenyiEntropyReal_anti_of_finite (Set.toFinite _)

private theorem zetaUrnRenyi_ofReal_antitoneOn_beta {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) :
    AntitoneOn (fun β ↦ zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) β) (Set.Ici 0) := by
  let g : ℝ → ℝ := fun b ↦ Real.log (zetaUrnZ S N b)
  let hfun : ℝ → ℝ := fun b ↦ (1 - lam)⁻¹ * (g (lam * b) - lam * g b)
  have heq : (fun b ↦ zetaUrnRenyi S N hN hNS (ENNReal.ofReal lam) b) = hfun := by
    ext b
    rw [zetaUrnRenyi_eq_log_ratio_Z hN hNS hlam0 hlam1 b]
    have hZ : 0 < zetaUrnZ S N b := zetaUrnZ_pos hN hNS b
    have hZlam : 0 < zetaUrnZ S N (lam * b) := zetaUrnZ_pos hN hNS (lam * b)
    simp only [hfun, g]
    rw [Real.log_div hZlam.ne' (Real.rpow_pos_of_pos hZ _).ne', Real.log_rpow hZ]
  rw [heq]
  have hd : ∀ b : ℝ, HasDerivAt hfun
      ((lam / (1 - lam)) * (deriv g (lam * b) - deriv g b)) b := by
    intro b
    have h1 : HasDerivAt (fun x ↦ g (lam * x)) (deriv g (lam * b) * lam) b := by
      have hgl0 := hasDerivAt_log_zetaUrnZ hN hNS (lam * b)
      have hgl : HasDerivAt g (deriv g (lam * b)) (lam * b) := by
        simpa [g, hgl0.deriv] using hgl0
      have hlin : HasDerivAt (fun x ↦ lam * x) lam b := by
        simpa using (hasDerivAt_id b).const_mul lam
      exact hgl.comp b hlin
    have h2 : HasDerivAt (fun x ↦ lam * g x) (lam * deriv g b) b := by
      have hg0 := hasDerivAt_log_zetaUrnZ hN hNS b
      have hg : HasDerivAt g (deriv g b) b := by
        simpa [g, hg0.deriv] using hg0
      exact hg.const_mul lam
    refine ((h1.sub h2).const_mul (1 - lam)⁻¹).congr_deriv ?_
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun b _ ↦ (hd b).continuousAt.continuousWithinAt)
    (fun b _ ↦ (hd b).differentiableAt.differentiableWithinAt) fun b hb ↦ ?_
  rw [interior_Ici, Set.mem_Ioi] at hb
  rw [(hd b).deriv]
  have hmono := energyExpectation_antitone hN hNS
  rcases lt_or_gt_of_ne hlam1 with hlt | hgt
  · have hmul : lam * b ≤ b := by nlinarith
    have hle : deriv g (lam * b) - deriv g b ≤ 0 := sub_nonpos.mpr (hmono hmul)
    exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg hlam0.le (sub_pos.mpr hlt).le) hle
  · have hmul : b ≤ lam * b := by nlinarith
    have hge : 0 ≤ deriv g (lam * b) - deriv g b := sub_nonneg.mpr (hmono hmul)
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hlam0.le (by linarith)) hge

/-- Finite-volume R\'enyi entropy is antitone in `β ≥ 0` for every extended order `λ : ℝ≥0∞`. -/
theorem zetaUrnRenyi_antitone_beta (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S) (lam : ℝ≥0∞) :
    AntitoneOn (fun β ↦ zetaUrnRenyi S N hN hNS lam β) (Set.Ici 0) := by
  by_cases h0 : lam = 0
  · subst h0
    intro β₁ _ β₂ _ _
    simp
  by_cases h1 : lam = 1
  · subst h1
    intro β₁ hβ₁ β₂ hβ₂ hβ
    refine le_of_tendsto_of_tendsto (tendsto_zetaUrnRenyi_nhdsNE_one S N hN hNS β₂)
      (tendsto_zetaUrnRenyi_nhdsNE_one S N hN hNS β₁) ?_
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 : ℝ) < 2)), self_mem_nhdsWithin] with a ha ha1
    exact zetaUrnRenyi_ofReal_antitoneOn_beta hN hNS (by linarith [ha.1]) ha1 hβ₁ hβ₂ hβ
  by_cases htop : lam = ∞
  · subst htop
    intro β₁ hβ₁ β₂ hβ₂ hβ
    refine le_of_tendsto_of_tendsto (tendsto_zetaUrnRenyi_atTop S N hN hNS β₂)
      (tendsto_zetaUrnRenyi_atTop S N hN hNS β₁) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    exact zetaUrnRenyi_ofReal_antitoneOn_beta hN hNS (zero_lt_one.trans ha) ha.ne' hβ₁ hβ₂ hβ
  have hlt : 0 < lam.toReal := ENNReal.toReal_pos h0 htop
  have hne : lam.toReal ≠ 1 := fun h ↦ h1 ((ENNReal.toReal_eq_one_iff lam).mp h)
  have hcoe : ENNReal.ofReal lam.toReal = lam := ENNReal.ofReal_toReal htop
  simpa [hcoe] using zetaUrnRenyi_ofReal_antitoneOn_beta hN hNS hlt hne

/-! ### Finite-Volume Rényi Divergence and Heat-Capacity Expansion -/

/-- Finite-volume R\'enyi divergence `Δ_λ(β₁ | β₂)` between two Gibbs ensembles at inverse
temperatures `β₁, β₂`. -/
noncomputable def zetaUrnRenyiDiv (S N : ℕ) (hN : 1 ≤ N) (hNS : N ≤ S)
    (lam : ℝ≥0∞) (β₁ β₂ : ℝ) : ℝ :=
  (renyiDiv lam (zetaUrnPMF S N hN hNS β₁).toMeasure
    (zetaUrnPMF S N hN hNS β₂).toMeasure).toReal

/-- Exact partition-function formula for finite-volume R\'enyi divergence (`Eq. (delta)`):
`Δ_λ(β₁ | β₂) = (λ - 1)⁻¹ log (Z(λ β₁ - (λ - 1) β₂) Z(β₂)^{λ - 1} / Z(β₁)^λ)`. -/
theorem zetaUrnRenyiDiv_eq_log_ratio_Z {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β₁ β₂ : ℝ) :
    zetaUrnRenyiDiv S N hN hNS (ENNReal.ofReal lam) β₁ β₂ =
      (lam - 1)⁻¹ * Real.log
        (zetaUrnZ S N (lam * β₁ - (lam - 1) * β₂) * (zetaUrnZ S N β₂) ^ (lam - 1) /
          (zetaUrnZ S N β₁) ^ lam) := by
  let μ₁ := (zetaUrnPMF S N hN hNS β₁).toMeasure
  let μ₂ := (zetaUrnPMF S N hN hNS β₂).toMeasure
  have hac : μ₁ ≪ μ₂ := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun σ hσ ↦ ?_
    have h2 : μ₂ {σ} = 0 := measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hσ)) hs
    exfalso
    dsimp only [μ₂] at h2
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at h2
    exact (zetaUrnPMF_pos S N hN hNS β₂ σ).ne' h2
  have hH_eq : hellingerIntegral lam μ₁ μ₂ =
      ENNReal.ofReal
        (zetaUrnZ S N (lam * β₁ - (lam - 1) * β₂) * (zetaUrnZ S N β₂) ^ (lam - 1) /
          (zetaUrnZ S N β₁) ^ lam) := by
    rw [hellingerIntegral_fintype_of_ac hlam0 hac]
    have hZ₁ : 0 < zetaUrnZ S N β₁ := zetaUrnZ_pos hN hNS β₁
    have hZ₂ : 0 < zetaUrnZ S N β₂ := zetaUrnZ_pos hN hNS β₂
    have hfilt : (Finset.univ.filter (fun σ : ZetaUrnState S N ↦ 0 < μ₂ {σ})) = Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, μ₂]
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      exact zetaUrnPMF_pos S N hN hNS β₂ σ
    rw [hfilt]
    have hterm : ∀ σ : ZetaUrnState S N,
        (μ₁ {σ}).toReal ^ lam * (μ₂ {σ}).toReal ^ (1 - lam) =
          Real.exp (-(lam * β₁ - (lam - 1) * β₂) * zetaUrnEnergy σ) *
            (zetaUrnZ S N β₂) ^ (lam - 1) / (zetaUrnZ S N β₁) ^ lam := by
      intro σ
      have hm1 : (μ₁ {σ}).toReal = Real.exp (-β₁ * zetaUrnEnergy σ) / zetaUrnZ S N β₁ := by
        dsimp only [μ₁]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), zetaUrnPMF_toReal]
      have hm2 : (μ₂ {σ}).toReal = Real.exp (-β₂ * zetaUrnEnergy σ) / zetaUrnZ S N β₂ := by
        dsimp only [μ₂]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), zetaUrnPMF_toReal]
      rw [hm1, hm2, Real.div_rpow (Real.exp_pos _).le hZ₁.le,
        Real.div_rpow (Real.exp_pos _).le hZ₂.le, ← Real.exp_mul, ← Real.exp_mul]
      have hpow2 : ((zetaUrnZ S N β₂) ^ (1 - lam))⁻¹ = (zetaUrnZ S N β₂) ^ (lam - 1) := by
        rw [← Real.rpow_neg hZ₂.le, neg_sub]
      rw [div_eq_mul_inv (Real.exp _), div_eq_mul_inv (Real.exp _), hpow2]
      calc
        Real.exp (-β₁ * zetaUrnEnergy σ * lam) * (zetaUrnZ S N β₁ ^ lam)⁻¹ *
            (Real.exp (-β₂ * zetaUrnEnergy σ * (1 - lam)) * zetaUrnZ S N β₂ ^ (lam - 1))
            = (Real.exp (-β₁ * zetaUrnEnergy σ * lam) *
                Real.exp (-β₂ * zetaUrnEnergy σ * (1 - lam))) *
              zetaUrnZ S N β₂ ^ (lam - 1) / zetaUrnZ S N β₁ ^ lam := by ring
        _ = Real.exp (-(lam * β₁ - (lam - 1) * β₂) * zetaUrnEnergy σ) *
              zetaUrnZ S N β₂ ^ (lam - 1) / zetaUrnZ S N β₁ ^ lam := by
            rw [← Real.exp_add]; congr 3; ring
    have hsum_eq : (∑ σ : ZetaUrnState S N,
        ENNReal.ofReal ((μ₁ {σ}).toReal ^ lam * (μ₂ {σ}).toReal ^ (1 - lam))) =
        ENNReal.ofReal
          (zetaUrnZ S N (lam * β₁ - (lam - 1) * β₂) * (zetaUrnZ S N β₂) ^ (lam - 1) /
            (zetaUrnZ S N β₁) ^ lam) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
      congr 1
      simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul, ← zetaUrnZ_def]
    refine Eq.trans (Finset.sum_congr rfl fun σ _ ↦ ?_) hsum_eq
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hlam0.le,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    by_cases h1 : 1 - lam < 0
    · have h2p : 0 < μ₂ {σ} := by
        dsimp only [μ₂]
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
        exact zetaUrnPMF_pos S N hN hNS β₂ σ
      have hrp : μ₂ {σ} ^ (1 - lam) = ENNReal.ofReal ((μ₂ {σ}).toReal ^ (1 - lam)) := by
        conv_lhs => rw [← ENNReal.ofReal_toReal (measure_ne_top μ₂ {σ})]
        rw [← ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos h2p.ne' (measure_ne_top _ _))]
      rw [hrp]
    · push Not at h1
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg h1,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hval_pos : 0 < zetaUrnZ S N (lam * β₁ - (lam - 1) * β₂) *
      (zetaUrnZ S N β₂) ^ (lam - 1) / (zetaUrnZ S N β₁) ^ lam := by
    have hZ₁ := zetaUrnZ_pos hN hNS β₁
    have hZ₂ := zetaUrnZ_pos hN hNS β₂
    have hZ₃ := zetaUrnZ_pos hN hNS (lam * β₁ - (lam - 1) * β₂)
    positivity
  have hnonneg : 0 ≤ (lam - 1)⁻¹ * Real.log
      (zetaUrnZ S N (lam * β₁ - (lam - 1) * β₂) * (zetaUrnZ S N β₂) ^ (lam - 1) /
        (zetaUrnZ S N β₁) ^ lam) := by
    have hp1 : IsProbabilityMeasure μ₁ := PMF.toMeasure.isProbabilityMeasure _
    have hp2 : IsProbabilityMeasure μ₂ := PMF.toMeasure.isProbabilityMeasure _
    rcases lt_or_gt_of_ne hlam1 with hlt | hgt
    · have hle : hellingerIntegral lam μ₁ μ₂ ≤ 1 := hellingerIntegral_le_one hlt.le
      rw [hH_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff zero_le_one] at hle
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith))
        (Real.log_nonpos hval_pos.le hle)
    · have hge : 1 ≤ hellingerIntegral lam μ₁ μ₂ := one_le_hellingerIntegral hgt
      rw [hH_eq, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff hval_pos.le] at hge
      exact mul_nonneg (inv_nonneg.mpr (by linarith)) (Real.log_nonneg hge)
  rw [zetaUrnRenyiDiv, renyiDiv_ofReal hlam0 hlam1, hH_eq, ENNReal.log_ofReal_of_pos hval_pos,
    ← EReal.coe_mul, EReal.real_coe_toENNReal, ENNReal.toReal_ofReal hnonneg]

/-- Heat-capacity quadratic asymptotic `Δ_λ(β | β + t) = (λ t² / 2) (log Z(β))'' + o(t²)`. -/
theorem zetaUrnRenyiDiv_self_add_isLittleO {S N : ℕ} (hN : 1 ≤ N) (hNS : N ≤ S)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≠ 1) (β : ℝ) :
    (fun t : ℝ ↦
        zetaUrnRenyiDiv S N hN hNS (ENNReal.ofReal lam) β (β + t) -
          (lam * t ^ 2 / 2) * deriv (fun b ↦ deriv (fun x ↦ Real.log (zetaUrnZ S N x)) b) β)
      =o[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
  let g : ℝ → ℝ := fun b ↦ Real.log (zetaUrnZ S N b)
  let g' : ℝ → ℝ := fun b ↦ deriv g b
  let g'' : ℝ → ℝ := fun b ↦ deriv g' b
  have hg1 : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x ↦ by
    have hx := hasDerivAt_log_zetaUrnZ hN hNS x
    simpa [g, g', hx.deriv] using hx
  have hg2 : HasDerivAt g' (g'' β) β := by
    have hβ := hasDerivAt_deriv_log_zetaUrnZ hN hNS β
    simpa [g, g', g'', hβ.deriv] using hβ
  have htay : (fun u : ℝ ↦ g (β + u) - (g β + g' β * u + (g'' β / 2) * u ^ 2))
      =o[nhds 0] (fun u : ℝ ↦ u ^ 2) := by
    let err : ℝ → ℝ := fun u ↦ g (β + u) - (g β + g' β * u + (g'' β / 2) * u ^ 2)
    have herr_deriv : ∀ u : ℝ,
        HasDerivAt err (g' (β + u) - (g' β + g'' β * u)) u := by
      intro u
      have harg : HasDerivAt (fun t : ℝ ↦ β + t) 1 u := (hasDerivAt_id u).const_add β
      have hgu : HasDerivAt (fun t : ℝ ↦ g (β + t)) (g' (β + u)) u := by
        simpa [Function.comp_def] using (hg1 (β + u)).comp u harg
      have hlin : HasDerivAt (fun t : ℝ ↦ g β + g' β * t + (g'' β / 2) * t ^ 2)
          (g' β + g'' β * u) u := by
        have h1 : HasDerivAt (fun t : ℝ ↦ g β + g' β * t) (g' β) u := by
          simpa using ((hasDerivAt_id u).const_mul (g' β)).const_add (g β)
        have h2 : HasDerivAt (fun t : ℝ ↦ (g'' β / 2) * t ^ 2) (g'' β * u) u :=
          ((hasDerivAt_pow 2 u).const_mul (g'' β / 2)).congr_deriv (by ring)
        exact h1.add h2
      exact hgu.sub hlin
    have ho1 : (fun u : ℝ ↦ g' (β + u) - (g' β + g'' β * u)) =o[nhdsWithin 0 Set.univ]
        (fun u : ℝ ↦ (u - 0) ^ 1) := by
      have harg0 : HasDerivAt (fun u : ℝ ↦ β + u) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add β
      have hg2_0 : HasDerivAt (fun u : ℝ ↦ g' (β + u)) (g'' β) 0 := by
        have hg2' : HasDerivAt g' (g'' β) (β + 0) := by simpa only [add_zero] using hg2
        simpa [Function.comp_def] using hg2'.comp 0 harg0
      have hl := hg2_0.isLittleO
      rw [nhdsWithin_univ]
      refine hl.congr' (Eventually.of_forall fun u ↦ ?_) (Eventually.of_forall fun u ↦ ?_)
      · simp [sub_zero, smul_eq_mul, mul_comm]; ring
      · dsimp only; rw [pow_one]
    have herr0 : err 0 = 0 := by simp [err]
    have hmain := convex_univ.isLittleO_pow_succ_real (Set.mem_univ (0 : ℝ))
      (fun u _ ↦ (herr_deriv u).hasDerivWithinAt) ho1
    simpa [err, herr0, sub_zero] using hmain
  have h1 : (fun t : ℝ ↦ g (β + t) - (g β + g' β * t + (g'' β / 2) * t ^ 2))
      =o[nhds 0] (fun t : ℝ ↦ t ^ 2) := htay
  have h2 : (fun t : ℝ ↦ g (β - (lam - 1) * t) -
      (g β + g' β * (-(lam - 1) * t) + (g'' β / 2) * (-(lam - 1) * t) ^ 2))
      =o[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
    have hlin : Tendsto (fun t : ℝ ↦ -(lam - 1) * t) (nhds 0) (nhds 0) := by
      simpa using (continuous_const_mul (-(lam - 1))).tendsto (0 : ℝ)
    have hsq : (fun t : ℝ ↦ (-(lam - 1) * t) ^ 2) =O[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
      refine Asymptotics.IsBigO.of_bound ((lam - 1) ^ 2) (Eventually.of_forall fun t ↦ ?_)
      simp only [Real.norm_eq_abs, abs_pow, mul_pow, abs_mul]
      rw [abs_neg, sq_abs (lam - 1)]
    have hcomp := (htay.comp_tendsto hlin).trans_isBigO hsq
    refine hcomp.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    dsimp only [Function.comp_def]
    ring_nf
  have hcomb : (fun t : ℝ ↦
      (lam - 1)⁻¹ * ((g (β - (lam - 1) * t) + (lam - 1) * g (β + t) - lam * g β)) -
        (lam * t ^ 2 / 2) * g'' β) =o[nhds 0] (fun t : ℝ ↦ t ^ 2) := by
    have hsum := h2.add (h1.const_mul_left (lam - 1))
    have hscale := hsum.const_mul_left (lam - 1)⁻¹
    refine hscale.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    have hne : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
    field_simp [hne]
    ring
  refine hcomb.congr' (Eventually.of_forall fun t ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  symm
  rw [zetaUrnRenyiDiv_eq_log_ratio_Z hN hNS hlam0 hlam1]
  have hZ₁ := zetaUrnZ_pos hN hNS β
  have hZ₂ := zetaUrnZ_pos hN hNS (β + t)
  have hZ₃ := zetaUrnZ_pos hN hNS (lam * β - (lam - 1) * (β + t))
  rw [Real.log_div (mul_pos hZ₃ (Real.rpow_pos_of_pos hZ₂ _)).ne'
      (Real.rpow_pos_of_pos hZ₁ _).ne',
    Real.log_mul hZ₃.ne' (Real.rpow_pos_of_pos hZ₂ _).ne',
    Real.log_rpow hZ₂, Real.log_rpow hZ₁]
  have harg : lam * β - (lam - 1) * (β + t) = β - (lam - 1) * t := by ring
  rw [harg]

end Papers.arxiv_2307_14472
