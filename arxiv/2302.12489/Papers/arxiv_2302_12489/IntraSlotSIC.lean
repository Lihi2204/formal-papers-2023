module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chirag Ramesh Srivatsa, Chandra R. Murthy,
   "Channel State Information Based User Censoring in Irregular Repetition Slotted Aloha",
   arXiv:2302.12489 (v1), https://arxiv.org/abs/2302.12489. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12489.RayleighChannel

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Intra-Slot Successive Interference Cancellation and Exact Decoding Probability

Formalization in Lean under standard Lean axioms of the single-slot intra-slot successive
interference cancellation (SIC) decoding process in Censored Irregular Repetition Slotted Aloha
(C-IRSA), combinatorial decoding chain characterization, and the exact closed-form decoding
probability `\theta_r` under truncated exponential channel gains.

## Main declarations

* `Papers.«arxiv-2302.12489».intraSlotSINR`, `Papers.«arxiv-2302.12489».intraSlotSINR_def`,
  `Papers.«arxiv-2302.12489».intraSlotStep`, `Papers.«arxiv-2302.12489».intraSlotStep_def`,
  `Papers.«arxiv-2302.12489».intraSlotDecodedSet`,
  `Papers.«arxiv-2302.12489».intraSlotDecodedSet_def`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_def`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_nonneg`,
  `Papers.«arxiv-2302.12489».intraSlotDecodingProb_le_one`: single-slot iterative SIC model for `r`
  colliding active users with SNR `ρ₀`, SINR threshold `γ_th`, and censor threshold `ν`.
* `Papers.«arxiv-2302.12489».thetaBar`, `Papers.«arxiv-2302.12489».thetaBar_def`,
  `Papers.«arxiv-2302.12489».repairedThetaFormula`,
  `Papers.«arxiv-2302.12489».repairedThetaFormula_def`,
  `Papers.«arxiv-2302.12489».paperThetaFormula`,
  `Papers.«arxiv-2302.12489».paperThetaFormula_def`: auxiliary power `\bar{γ}_{th, k}`, the
  exact intra-slot decoding probability expression `repairedThetaFormula` carrying the combinatorial
  multiplicity `(r - 1)! / (r - k)!`, and the formula `paperThetaFormula` stated in
  `arXiv:2302.12489v1`.
* `Papers.«arxiv-2302.12489».IsDecodingChain`, `Papers.«arxiv-2302.12489».isDecodingChain_def`,
  `Papers.«arxiv-2302.12489».mem_decodedSet_of_isDecodingChain`,
  `Papers.«arxiv-2302.12489».exists_chain_of_mem_decodedSet`: equivalence between decoding a
  reference user via intra-slot SIC and the existence of a valid sequential decoding chain.
* `Papers.«arxiv-2302.12489».intraSlotDecodingProb_eq_repairedThetaFormula`: exact closed-form
  evaluation of `intraSlotDecodingProb` for `1 ≤ r`, `0 < ρ₀`, `1 ≤ γ_th`, and
  `0 ≤ ν ≤ ρ₀⁻¹ * γ_th`.

## Source correspondence

From `UserCSISelfCensoringIRSAArxiv.tex`
(`arXiv:2302.12489v1`):

* Section III, Theorem 1 (Eq. (7)) & Appendix A (Eqs. (14)--(16)):
  `intraSlotSINR`, `intraSlotStep`, `intraSlotDecodedSet`, `intraSlotDecodingProb`, `thetaBar`,
  `repairedThetaFormula`, `paperThetaFormula`, and `intraSlotDecodingProb_eq_repairedThetaFormula`.

## Formalization notes

In Theorem 1 and Appendix A of `arXiv:2302.12489v1`, when passing from ordered channel gains in
Eq. (14) to the multiple integral over i.i.d. truncated exponential variables `t_1, ..., t_r`, the
combinatorial multiplicity `r! / (r - k)!` of selecting and ordering the first `k` decoded users
among `r` users is omitted from `\theta_{rk}`. Consequently,
`\theta_r = (1 / r) ∑_{k=1}^r \theta_{rk}` carries summand coefficient `(r - 1)! / (r - k)!`
(`repairedThetaFormula`) rather than `1 / r` (`paperThetaFormula`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators

namespace Papers.arxiv_2302_12489

/-! ### Intra-slot SIC model and closed-form definitions -/

/-- Signal-to-interference-plus-noise ratio (SINR) of user `m` in a slot where the subset `S` of
users has not yet been decoded. -/
noncomputable def intraSlotSINR {r : ℕ} (ρ₀ : ℝ) (h : Fin r → ℝ) (S : Finset (Fin r))
    (m : Fin r) : ℝ :=
  h m / (ρ₀⁻¹ + ∑ i ∈ S.erase m, h i)

/-- Definitional unfolding of `intraSlotSINR`. -/
theorem intraSlotSINR_def {r : ℕ} (ρ₀ : ℝ) (h : Fin r → ℝ) (S : Finset (Fin r)) (m : Fin r) :
    intraSlotSINR ρ₀ h S m = h m / (ρ₀⁻¹ + ∑ i ∈ S.erase m, h i) := rfl

/-- One intra-slot SIC round: retains the users in `S` whose SINR falls strictly below `γ_th`. -/
noncomputable def intraSlotStep {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ)
    (S : Finset (Fin r)) : Finset (Fin r) :=
  S.filter fun m ↦ ¬ (γ_th ≤ intraSlotSINR ρ₀ h S m)

/-- Definitional unfolding of `intraSlotStep`. -/
theorem intraSlotStep_def {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) (S : Finset (Fin r)) :
    intraSlotStep ρ₀ γ_th h S = S.filter fun m ↦ ¬ (γ_th ≤ intraSlotSINR ρ₀ h S m) := rfl

/-- The subset of users in a degree-`r` slot decoded after `r` rounds of intra-slot SIC. -/
noncomputable def intraSlotDecodedSet {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) : Finset (Fin r) :=
  Finset.univ \ (intraSlotStep ρ₀ γ_th h)^[r] Finset.univ

/-- Definitional unfolding of `intraSlotDecodedSet`. -/
theorem intraSlotDecodedSet_def {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) :
    intraSlotDecodedSet ρ₀ γ_th h = Finset.univ \ (intraSlotStep ρ₀ γ_th h)^[r] Finset.univ := rfl

/-- Probability `θ_r` that a reference packet (indexed as user `0` by symmetry) is decoded via
intra-slot SIC in a degree-`r` slot under i.i.d. `truncExpMeasure ν` channel gains. -/
noncomputable def intraSlotDecodingProb (r : ℕ) (ρ₀ γ_th ν : ℝ) : ℝ :=
  (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν).real
    {h | ∃ hr : 0 < r, ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h}

/-- Definitional unfolding of `intraSlotDecodingProb`. -/
theorem intraSlotDecodingProb_def (r : ℕ) (ρ₀ γ_th ν : ℝ) :
    intraSlotDecodingProb r ρ₀ γ_th ν =
      (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν).real
        {h | ∃ hr : 0 < r, ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} := rfl

/-- `intraSlotDecodingProb` is nonnegative. -/
theorem intraSlotDecodingProb_nonneg (r : ℕ) (ρ₀ γ_th ν : ℝ) :
    0 ≤ intraSlotDecodingProb r ρ₀ γ_th ν :=
  measureReal_nonneg

/-- `intraSlotDecodingProb` is at most `1`. -/
theorem intraSlotDecodingProb_le_one (r : ℕ) (ρ₀ γ_th ν : ℝ) :
    intraSlotDecodingProb r ρ₀ γ_th ν ≤ 1 := by
  have hprob : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  rw [intraSlotDecodingProb_def, measureReal_def]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))).trans_eq
    (by simp)

/-- Auxiliary power quantity `\bar{γ}_{th, k} = (1 + γ_th)^k` appearing in the closed-form
intra-slot SIC decoding probability formula. -/
def thetaBar (γ_th : ℝ) (k : ℕ) : ℝ :=
  (1 + γ_th) ^ k

/-- Definitional unfolding of `thetaBar`. -/
theorem thetaBar_def (γ_th : ℝ) (k : ℕ) :
    thetaBar γ_th k = (1 + γ_th) ^ k := rfl

/-- Exact closed-form intra-slot SIC decoding probability `\theta_r` with the combinatorial
multiplicity `(r - 1)! / (r - k)!` of selecting and ordering the first `k` decoded users. -/
noncomputable def repairedThetaFormula (r : ℕ) (ρ₀ γ_th ν : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 r,
    ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
      Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
        ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
      (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)

/-- Definitional unfolding of `repairedThetaFormula`. -/
theorem repairedThetaFormula_def (r : ℕ) (ρ₀ γ_th ν : ℝ) :
    repairedThetaFormula r ρ₀ γ_th ν =
      ∑ k ∈ Finset.Icc 1 r,
        ((Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - k) : ℝ)) *
          Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
            ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2) := rfl

/-- The unadjusted closed-form intra-slot decoding expression using summand weight `1 / r` instead
of the ordered chain multiplicity `(r - 1)! / (r - k)!`. -/
noncomputable def paperThetaFormula (r : ℕ) (ρ₀ γ_th ν : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 r,
    Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
      ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
      ((r : ℝ) * (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2))

/-- Definitional unfolding of `paperThetaFormula`. -/
theorem paperThetaFormula_def (r : ℕ) (ρ₀ γ_th ν : ℝ) :
    paperThetaFormula r ρ₀ γ_th ν =
      ∑ k ∈ Finset.Icc 1 r,
        Real.exp ((r : ℝ) * ν - ((r - k : ℕ) : ℝ) * ν * thetaBar γ_th k -
          ρ₀⁻¹ * (thetaBar γ_th k - 1)) /
          ((r : ℝ) * (thetaBar γ_th k) ^ ((r : ℝ) - ((k : ℝ) + 1) / 2)) := rfl

/-! ### Combinatorial chain characterization -/

private lemma intraSlotStep_subset {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ)
    (S : Finset (Fin r)) :
    intraSlotStep ρ₀ γ_th h S ⊆ S :=
  Finset.filter_subset _ S

private lemma iterate_intraSlotStep_subset {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) :
    ∀ (d : ℕ) (S : Finset (Fin r)), (intraSlotStep ρ₀ γ_th h)^[d] S ⊆ S
  | 0, _ => Finset.Subset.rfl
  | d + 1, S => by
    rw [Function.iterate_succ_apply']
    exact (intraSlotStep_subset ρ₀ γ_th h _).trans
      (iterate_intraSlotStep_subset ρ₀ γ_th h d S)

private lemma intraSlotStep_unique_winner {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th)
    {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {S : Finset (Fin r)} {m₁ m₂ : Fin r}
    (hm₁ : m₁ ∈ S) (hm₂ : m₂ ∈ S)
    (h₁ : γ_th ≤ intraSlotSINR ρ₀ h S m₁) (h₂ : γ_th ≤ intraSlotSINR ρ₀ h S m₂) :
    m₁ = m₂ := by
  by_contra hne
  have hden₁ : 0 < ρ₀⁻¹ + ∑ i ∈ S.erase m₁, h i :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hρ) (Finset.sum_nonneg fun i _ ↦ hh i)
  have hden₂ : 0 < ρ₀⁻¹ + ∑ i ∈ S.erase m₂, h i :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hρ) (Finset.sum_nonneg fun i _ ↦ hh i)
  have hle₁ : ρ₀⁻¹ + ∑ i ∈ S.erase m₁, h i ≤ h m₁ := by
    have h1' : 1 ≤ h m₁ / (ρ₀⁻¹ + ∑ i ∈ S.erase m₁, h i) :=
      hγ.trans (by simpa [intraSlotSINR_def] using h₁)
    exact (one_le_div hden₁).mp h1'
  have hle₂ : ρ₀⁻¹ + ∑ i ∈ S.erase m₂, h i ≤ h m₂ := by
    have h2' : 1 ≤ h m₂ / (ρ₀⁻¹ + ∑ i ∈ S.erase m₂, h i) :=
      hγ.trans (by simpa [intraSlotSINR_def] using h₂)
    exact (one_le_div hden₂).mp h2'
  have hs₁ : h m₂ ≤ ∑ i ∈ S.erase m₁, h i :=
    Finset.single_le_sum (fun i _ ↦ hh i) (Finset.mem_erase.mpr ⟨Ne.symm hne, hm₂⟩)
  have hs₂ : h m₁ ≤ ∑ i ∈ S.erase m₂, h i :=
    Finset.single_le_sum (fun i _ ↦ hh i) (Finset.mem_erase.mpr ⟨hne, hm₁⟩)
  linarith [inv_pos.mpr hρ]

private lemma intraSlotStep_eq_erase_of_ge {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th)
    {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {S : Finset (Fin r)} {m : Fin r}
    (hm : m ∈ S) (hsinr : γ_th ≤ intraSlotSINR ρ₀ h S m) :
    intraSlotStep ρ₀ γ_th h S = S.erase m := by
  ext x
  simp only [intraSlotStep_def, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hxS, hnot⟩
    refine ⟨?_, hxS⟩
    rintro rfl
    exact hnot hsinr
  · rintro ⟨hne, hxS⟩
    refine ⟨hxS, fun hsinrx ↦ ?_⟩
    exact hne (intraSlotStep_unique_winner hρ hγ hh hxS hm hsinrx hsinr)

/-- An injective sequence `u : Fin (k + 1) ↪ Fin r` of users in a degree-`r` slot forms a valid
intra-slot SIC decoding chain if at each step `j`, user `u j` achieves SINR at least `γ_th` once
previously decoded users `{u i : i < j}` have been cancelled. -/
def IsDecodingChain {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) {k : ℕ}
    (u : Fin (k + 1) ↪ Fin r) : Prop :=
  ∀ j : Fin (k + 1),
    γ_th * (ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h i) ≤ h (u j)

/-- Definitional unfolding of `IsDecodingChain`. -/
theorem isDecodingChain_def {r : ℕ} (ρ₀ γ_th : ℝ) (h : Fin r → ℝ) {k : ℕ}
    (u : Fin (k + 1) ↪ Fin r) :
    IsDecodingChain ρ₀ γ_th h u =
      (∀ j : Fin (k + 1),
        γ_th * (ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h i) ≤
          h (u j)) := rfl

private lemma isDecodingChain_iff_sinr {r : ℕ} {ρ₀ : ℝ} (hρ : 0 < ρ₀) (γ_th : ℝ)
    {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {k : ℕ} (u : Fin (k + 1) ↪ Fin r) :
    IsDecodingChain ρ₀ γ_th h u ↔
      ∀ j : Fin (k + 1),
        γ_th ≤ intraSlotSINR ρ₀ h
          (Finset.univ \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j)).image u) (u j) := by
  refine forall_congr' fun j ↦ ?_
  let S_j : Finset (Fin r) :=
    Finset.univ \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j)).image u
  have herase : S_j.erase (u j) =
      Finset.univ \ (Finset.univ.filter (· ≤ j)).image u := by
    ext x
    simp only [S_j, Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      Finset.mem_filter, true_and, not_exists, not_and]
    constructor
    · rintro ⟨hne, hlt⟩ i hij hiu
      rcases lt_or_eq_of_le hij with hil | rfl
      · exact hlt i hil hiu
      · exact hne hiu.symm
    · intro hle
      refine ⟨fun hux ↦ hle j le_rfl hux.symm, fun i hil hiu ↦ hle i hil.le hiu⟩
  have hden : 0 < ρ₀⁻¹ + ∑ i ∈ S_j.erase (u j), h i :=
    add_pos_of_pos_of_nonneg (inv_pos.mpr hρ) (Finset.sum_nonneg fun i _ ↦ hh i)
  rw [intraSlotSINR_def]
  change γ_th * (ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h i) ≤ h (u j) ↔
    γ_th ≤ h (u j) / (ρ₀⁻¹ + ∑ i ∈ S_j.erase (u j), h i)
  rw [herase, le_div_iff₀ (herase ▸ hden), mul_comm]

private lemma iterate_step_of_isDecodingChain {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀)
    (hγ : 1 ≤ γ_th) {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {k : ℕ}
    (u : Fin (k + 1) ↪ Fin r) (hu : IsDecodingChain ρ₀ γ_th h u) :
    ∀ m ≤ k + 1,
      (intraSlotStep ρ₀ γ_th h)^[m] Finset.univ =
        Finset.univ \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < m)).image u
  | 0, _ => by
    simp
  | m + 1, hm => by
    have hm_le : m ≤ k + 1 := Nat.le_of_succ_le hm
    have ih := iterate_step_of_isDecodingChain hρ hγ hh u hu m hm_le
    rw [Function.iterate_succ_apply', ih]
    let j : Fin (k + 1) := ⟨m, hm⟩
    have hj_mem : u j ∈
        Finset.univ \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < m)).image u := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        true_and, not_exists, not_and]
      intro i him hiu
      have hij : i = j := u.injective hiu
      subst hij
      exact Nat.lt_irrefl m him
    have hlt_eq : (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < m)) =
        (Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j)) := by
      ext i
      simp [j, Fin.lt_def]
    have hsinr : γ_th ≤ intraSlotSINR ρ₀ h
        (Finset.univ \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.val < m)).image u)
        (u j) := by
      rw [hlt_eq]
      exact (isDecodingChain_iff_sinr hρ γ_th hh u).mp hu j
    rw [intraSlotStep_eq_erase_of_ge hρ hγ hh hj_mem hsinr]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      Finset.mem_filter, true_and, not_exists, not_and]
    constructor
    · rintro ⟨hne, hlt⟩ i him hiu
      rcases Nat.lt_succ_iff_lt_or_eq.mp him with him' | him'
      · exact hlt i him' hiu
      · have hij : i = j := Fin.ext him'
        subst hij
        exact hne hiu.symm
    · intro hlt
      refine ⟨fun hux ↦ hlt j (Nat.lt_succ_self m) hux.symm,
        fun i him hiu ↦ hlt i (Nat.lt_succ_of_lt him) hiu⟩

/-- If `u : Fin (k + 1) ↪ Fin r` is a valid intra-slot decoding chain with `k + 1 ≤ r`, then its
final element `u ⟨k, Nat.lt_succ_self k⟩` belongs to `intraSlotDecodedSet ρ₀ γ_th h`. -/
theorem mem_decodedSet_of_isDecodingChain {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀)
    (hγ : 1 ≤ γ_th) {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {k : ℕ} (hk : k + 1 ≤ r)
    (u : Fin (k + 1) ↪ Fin r) (hu : IsDecodingChain ρ₀ γ_th h u) :
    u ⟨k, Nat.lt_succ_self k⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h := by
  rw [intraSlotDecodedSet_def, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
  have hsub : (intraSlotStep ρ₀ γ_th h)^[r] Finset.univ ⊆
      (intraSlotStep ρ₀ γ_th h)^[k + 1] Finset.univ := by
    have hcongr : ∀ a b : ℕ, a = b →
        (intraSlotStep ρ₀ γ_th h)^[a] Finset.univ =
          (intraSlotStep ρ₀ γ_th h)^[b] Finset.univ :=
      fun _ _ hab ↦ hab ▸ rfl
    rw [hcongr r ((r - (k + 1)) + (k + 1)) (by omega),
      Function.iterate_add_apply (intraSlotStep ρ₀ γ_th h) (r - (k + 1)) (k + 1) Finset.univ]
    exact iterate_intraSlotStep_subset ρ₀ γ_th h (r - (k + 1)) _
  have hmem' := hsub hmem
  rw [iterate_step_of_isDecodingChain hρ hγ hh u hu (k + 1) le_rfl,
    Finset.mem_sdiff, Finset.mem_image] at hmem'
  exact hmem'.2 ⟨⟨k, Nat.lt_succ_self k⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self k⟩, rfl⟩

private lemma step_eq_self_or_exists_unique_erase {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀)
    (hγ : 1 ≤ γ_th) {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) (S : Finset (Fin r)) :
    intraSlotStep ρ₀ γ_th h S = S ∨
      ∃! m ∈ S, γ_th ≤ intraSlotSINR ρ₀ h S m ∧ intraSlotStep ρ₀ γ_th h S = S.erase m := by
  by_cases hfix : intraSlotStep ρ₀ γ_th h S = S
  · exact Or.inl hfix
  · right
    have hssub : intraSlotStep ρ₀ γ_th h S ⊂ S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨intraSlotStep_subset ρ₀ γ_th h S, hfix⟩
    obtain ⟨m, hmS, hmnot⟩ := Finset.exists_of_ssubset hssub
    have hsinr : γ_th ≤ intraSlotSINR ρ₀ h S m := by
      by_contra hlt
      exact hmnot (Finset.mem_filter.mpr ⟨hmS, hlt⟩)
    refine ⟨m, ⟨hmS, hsinr, intraSlotStep_eq_erase_of_ge hρ hγ hh hmS hsinr⟩, ?_⟩
    rintro m' ⟨hm'S, hsinr', _⟩
    exact intraSlotStep_unique_winner hρ hγ hh hm'S hmS hsinr' hsinr

/-- Conversely, every user `m₀ ∈ intraSlotDecodedSet ρ₀ γ_th h` admits a valid intra-slot decoding
chain `u : Fin (k + 1) ↪ Fin r` (`k < r`) terminating at `m₀`. -/
theorem exists_chain_of_mem_decodedSet {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀)
    (hγ : 1 ≤ γ_th) {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {m₀ : Fin r}
    (hm₀ : m₀ ∈ intraSlotDecodedSet ρ₀ γ_th h) :
    ∃ (k : ℕ) (_ : k < r) (u : Fin (k + 1) ↪ Fin r),
      u ⟨k, Nat.lt_succ_self k⟩ = m₀ ∧ IsDecodingChain ρ₀ γ_th h u := by
  rw [intraSlotDecodedSet_def, Finset.mem_sdiff] at hm₀
  have hnot : m₀ ∉ (intraSlotStep ρ₀ γ_th h)^[r] Finset.univ := hm₀.2
  have hex : ∀ (t : ℕ) (S : Finset (Fin r)),
      m₀ ∈ S → m₀ ∉ (intraSlotStep ρ₀ γ_th h)^[t] S →
        ∃ (k : ℕ) (_ : k < t) (u : Fin (k + 1) ↪ Fin r),
          (∀ j, u j ∈ S) ∧ u ⟨k, Nat.lt_succ_self k⟩ = m₀ ∧
            ∀ j : Fin (k + 1),
              γ_th ≤ intraSlotSINR ρ₀ h
                (S \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j)).image u) (u j) := by
    intro t
    induction t with
    | zero =>
      intro S hmS hmnot
      exact False.elim (hmnot hmS)
    | succ t ih =>
      intro S hmS hmnot
      rw [Function.iterate_succ_apply] at hmnot
      rcases step_eq_self_or_exists_unique_erase hρ hγ hh S with
        hfix | ⟨w, ⟨hwS, hwsinr, hwerase⟩, _⟩
      · rw [hfix] at hmnot
        obtain ⟨k, hk, u, huS, huk, husinr⟩ := ih S hmS hmnot
        exact ⟨k, Nat.lt_succ_of_lt hk, u, huS, huk, husinr⟩
      · rw [hwerase] at hmnot
        by_cases hwm : w = m₀
        · subst hwm
          refine ⟨0, Nat.succ_pos t, ⟨fun _ ↦ w, fun a b _ ↦ Fin.ext (by omega)⟩,
            fun _ ↦ hwS, rfl, fun j ↦ ?_⟩
          have hj0 : j = 0 := Fin.ext (by omega)
          subst hj0
          have hempty : (Finset.univ.filter (fun i : Fin 1 ↦ i < 0)).image
              (fun _ : Fin 1 ↦ w) = ∅ := by
            simp
          change γ_th ≤ intraSlotSINR ρ₀ h (S \ (Finset.univ.filter (fun i : Fin 1 ↦ i < 0)).image
            (fun _ : Fin 1 ↦ w)) w
          rw [hempty, Finset.sdiff_empty]
          exact hwsinr
        · have hmS' : m₀ ∈ S.erase w := Finset.mem_erase.mpr ⟨Ne.symm hwm, hmS⟩
          obtain ⟨k, hk, u, huS', huk, husinr⟩ := ih (S.erase w) hmS' hmnot
          let u' : Fin (k + 2) → Fin r := Fin.cases w (fun j ↦ u j)
          have hu'_inj : Function.Injective u' := by
            intro a b hab
            induction a using Fin.cases with
            | zero =>
              induction b using Fin.cases with
              | zero => rfl
              | succ b' =>
                have hb_mem : u b' ∈ S.erase w := huS' b'
                have heq : w = u b' := hab
                rw [← heq] at hb_mem
                exact False.elim ((Finset.mem_erase.mp hb_mem).1 rfl)
            | succ a' =>
              induction b using Fin.cases with
              | zero =>
                have ha_mem : u a' ∈ S.erase w := huS' a'
                have heq : u a' = w := hab
                rw [heq] at ha_mem
                exact False.elim ((Finset.mem_erase.mp ha_mem).1 rfl)
              | succ b' =>
                have heq : u a' = u b' := hab
                exact congrArg Fin.succ (u.injective heq)
          let emb : Fin (k + 2) ↪ Fin r := ⟨u', hu'_inj⟩
          refine ⟨k + 1, Nat.succ_lt_succ hk, emb, ?_, ?_, ?_⟩
          · intro j
            induction j using Fin.cases with
            | zero => exact hwS
            | succ j' => exact (Finset.mem_erase.mp (huS' j')).2
          · exact huk
          · intro j
            induction j using Fin.cases with
            | zero =>
              have hempty : (Finset.univ.filter (fun i : Fin (k + 2) ↦ i < 0)).image
                  emb = ∅ := by
                simp
              change γ_th ≤ intraSlotSINR ρ₀ h
                (S \ (Finset.univ.filter (fun i : Fin (k + 2) ↦ i < 0)).image emb) w
              rw [hempty, Finset.sdiff_empty]
              exact hwsinr
            | succ j' =>
              have hsdiff_eq :
                  S \ (Finset.univ.filter (fun i : Fin (k + 2) ↦ i < j'.succ)).image emb =
                    (S.erase w) \ (Finset.univ.filter (fun i : Fin (k + 1) ↦ i < j')).image u := by
                ext x
                simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image,
                  Finset.mem_filter, not_exists, not_and]
                constructor
                · rintro ⟨hxS, hnot'⟩
                  refine ⟨⟨fun hxw ↦
                    hnot' 0 ⟨Finset.mem_univ _, Fin.lt_def.mpr (Nat.succ_pos j'.val)⟩ hxw.symm,
                    hxS⟩, fun i ⟨_, hij⟩ hiu ↦
                    hnot' i.succ ⟨Finset.mem_univ _,
                      Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hij))⟩ hiu⟩
                · rintro ⟨⟨hne, hxS⟩, hnot'⟩
                  refine ⟨hxS, fun i ⟨_, hij⟩ hiu ↦ ?_⟩
                  induction i using Fin.cases with
                  | zero => exact hne hiu.symm
                  | succ i' =>
                    exact hnot' i' ⟨Finset.mem_univ _,
                      Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ (Fin.lt_def.mp hij))⟩ hiu
              change γ_th ≤ intraSlotSINR ρ₀ h
                (S \ (Finset.univ.filter (fun i : Fin (k + 2) ↦ i < j'.succ)).image emb) (u j')
              rw [hsdiff_eq]
              exact husinr j'
  obtain ⟨k, hk, u, _, huk, husinr⟩ := hex r Finset.univ (Finset.mem_univ m₀) hnot
  exact ⟨k, hk, u, huk, (isDecodingChain_iff_sinr hρ γ_th hh u).mpr husinr⟩

private lemma isDecodingChain_unique {r : ℕ} {ρ₀ γ_th : ℝ} (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th)
    {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) {m₀ : Fin r}
    {k₁ k₂ : ℕ} {u₁ : Fin (k₁ + 1) ↪ Fin r} {u₂ : Fin (k₂ + 1) ↪ Fin r}
    (hk₁ : u₁ ⟨k₁, Nat.lt_succ_self k₁⟩ = m₀)
    (hk₂ : u₂ ⟨k₂, Nat.lt_succ_self k₂⟩ = m₀)
    (hu₁ : IsDecodingChain ρ₀ γ_th h u₁)
    (hu₂ : IsDecodingChain ρ₀ γ_th h u₂) :
    k₁ = k₂ ∧ HEq u₁ u₂ := by
  have hprefix : ∀ m (hm₁ : m < k₁ + 1) (hm₂ : m < k₂ + 1),
      u₁ ⟨m, hm₁⟩ = u₂ ⟨m, hm₂⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm₁ hm₂
      rcases m with _ | m
      · have h1 := (isDecodingChain_iff_sinr hρ γ_th hh u₁).mp hu₁ ⟨0, hm₁⟩
        have h2 := (isDecodingChain_iff_sinr hρ γ_th hh u₂).mp hu₂ ⟨0, hm₂⟩
        have he1 :
            (Finset.univ.filter (fun i : Fin (k₁ + 1) ↦ i < ⟨0, hm₁⟩)).image u₁ = ∅ := by
          ext x; simp
        have he2 :
            (Finset.univ.filter (fun i : Fin (k₂ + 1) ↦ i < ⟨0, hm₂⟩)).image u₂ = ∅ := by
          ext x; simp
        rw [he1, Finset.sdiff_empty] at h1
        rw [he2, Finset.sdiff_empty] at h2
        exact intraSlotStep_unique_winner hρ hγ hh (Finset.mem_univ _) (Finset.mem_univ _) h1 h2
      · have h1 := (isDecodingChain_iff_sinr hρ γ_th hh u₁).mp hu₁ ⟨m + 1, hm₁⟩
        have h2 := (isDecodingChain_iff_sinr hρ γ_th hh u₂).mp hu₂ ⟨m + 1, hm₂⟩
        have hset :
            (Finset.univ.filter (fun i : Fin (k₁ + 1) ↦ i < ⟨m + 1, hm₁⟩)).image u₁ =
              (Finset.univ.filter (fun i : Fin (k₂ + 1) ↦ i < ⟨m + 1, hm₂⟩)).image u₂ := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨i, hi⟩, him, rfl⟩
            have him_nat : i < m + 1 := Fin.lt_def.mp him
            have hi₂ : i < k₂ + 1 := lt_trans him_nat hm₂
            exact ⟨⟨i, hi₂⟩, Fin.lt_def.mpr him_nat,
              (ih i him_nat (lt_trans him_nat hm₁) hi₂).symm⟩
          · rintro ⟨⟨i, hi⟩, him, rfl⟩
            have him_nat : i < m + 1 := Fin.lt_def.mp him
            have hi₁ : i < k₁ + 1 := lt_trans him_nat hm₁
            exact ⟨⟨i, hi₁⟩, Fin.lt_def.mpr him_nat,
              ih i him_nat hi₁ (lt_trans him_nat hm₂)⟩
        have hmem₁ : u₁ ⟨m + 1, hm₁⟩ ∈
            Finset.univ \ (Finset.univ.filter (fun i : Fin (k₁ + 1) ↦ i < ⟨m + 1, hm₁⟩)).image
              u₁ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
            true_and, not_exists, not_and]
          intro i him hiu
          have hij : i = ⟨m + 1, hm₁⟩ := u₁.injective hiu
          subst hij
          exact Nat.lt_irrefl (m + 1) (Fin.lt_def.mp him)
        have hmem₂ : u₂ ⟨m + 1, hm₂⟩ ∈
            Finset.univ \ (Finset.univ.filter (fun i : Fin (k₂ + 1) ↦ i < ⟨m + 1, hm₂⟩)).image
              u₂ := by
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
            true_and, not_exists, not_and]
          intro i him hiu
          have hij : i = ⟨m + 1, hm₂⟩ := u₂.injective hiu
          subst hij
          exact Nat.lt_irrefl (m + 1) (Fin.lt_def.mp him)
        rw [hset] at h1 hmem₁
        exact intraSlotStep_unique_winner hρ hγ hh hmem₁ hmem₂ h1 h2
  have hk_eq : k₁ = k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hprefix k₁ (Nat.lt_succ_self k₁) (Nat.lt_succ_of_lt hlt)
      rw [hk₁, ← hk₂] at h1
      have hval := congrArg Fin.val (u₂.injective h1)
      simp at hval
      omega
    · have h2 := hprefix k₂ (Nat.lt_succ_of_lt hlt) (Nat.lt_succ_self k₂)
      rw [hk₂, ← hk₁] at h2
      have hval := congrArg Fin.val (u₁.injective h2)
      simp at hval
      omega
  subst hk_eq
  refine ⟨rfl, heq_of_eq (DFunLike.ext _ _ fun ⟨i, hi⟩ ↦ hprefix i hi hi)⟩

private abbrev ChainChoice (r : ℕ) (hr : 0 < r) :=
  Σ k : Fin r, {u : Fin (k.val + 1) ↪ Fin r // u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩}

private lemma mem_decodedSet_iff_existsUnique_chain {r : ℕ} (hr : 0 < r) {ρ₀ γ_th : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) {h : Fin r → ℝ} (hh : ∀ i, 0 ≤ h i) :
    ⟨0, hr⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h ↔
      ∃! p : ChainChoice r hr, IsDecodingChain ρ₀ γ_th h p.2.1 := by
  constructor
  · intro hm
    obtain ⟨k, hk, u, huk, hu⟩ := exists_chain_of_mem_decodedSet hρ hγ hh hm
    refine ⟨⟨⟨k, hk⟩, ⟨u, huk⟩⟩, hu, ?_⟩
    rintro ⟨⟨k', hk'⟩, ⟨u', huk'⟩⟩ hu'
    obtain ⟨hk_eq, hu_heq⟩ := isDecodingChain_unique hρ hγ hh huk' huk hu' hu
    subst hk_eq
    have hu_eq : u' = u := eq_of_heq hu_heq
    subst hu_eq
    rfl
  · rintro ⟨⟨⟨k, hk⟩, ⟨u, huk⟩⟩, hu, _⟩
    rw [← huk]
    exact mem_decodedSet_of_isDecodingChain hρ hγ hh hk u hu

private lemma extend_embedding_to_perm {m r : ℕ} (hm : m ≤ r) (u : Fin m ↪ Fin r) :
    ∃ σ : Equiv.Perm (Fin r), ∀ j : Fin m, σ (Fin.castLE hm j) = u j := by
  classical
  let rest : Finset (Fin r) := Finset.univ \ Finset.univ.image u
  have hcard : rest.card = r - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ u.injective, Finset.card_univ, Fintype.card_fin]
  let eRest : Fin (r - m) ≃ rest := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let castSum : Fin r ≃ Fin m ⊕ Fin (r - m) :=
    (Fin.castOrderIso (Nat.add_sub_of_le hm).symm).toEquiv.trans finSumFinEquiv.symm
  let f : Fin r → Fin r := fun i ↦
    match castSum i with
    | Sum.inl j => u j
    | Sum.inr j => (eRest j).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply castSum.injective
    cases ha : castSum a with
    | inl ja =>
      cases hb : castSum b with
      | inl jb =>
        have h1 : f a = u ja := by simp [f, ha]
        have h2 : f b = u jb := by simp [f, hb]
        rw [h1, h2] at hab
        exact congrArg Sum.inl (u.injective hab)
      | inr jb =>
        have h1 : f a = u ja := by simp [f, ha]
        have h2 : f b = (eRest jb).1 := by simp [f, hb]
        have hmem := (eRest jb).2
        rw [← h2, ← hab, h1] at hmem
        exact False.elim
          ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem u (Finset.mem_univ ja)))
    | inr ja =>
      cases hb : castSum b with
      | inl jb =>
        have h1 : f a = (eRest ja).1 := by simp [f, ha]
        have h2 : f b = u jb := by simp [f, hb]
        have hmem := (eRest ja).2
        rw [← h1, hab, h2] at hmem
        exact False.elim
          ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem u (Finset.mem_univ jb)))
      | inr jb =>
        have h1 : f a = (eRest ja).1 := by simp [f, ha]
        have h2 : f b = (eRest jb).1 := by simp [f, hb]
        rw [h1, h2] at hab
        exact congrArg Sum.inr (eRest.injective (Subtype.ext hab))
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  refine ⟨Equiv.ofBijective f hf_bij, fun j ↦ ?_⟩
  have hcast : castSum (Fin.castLE hm j) = Sum.inl j := by
    simp only [castSum, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
      Fin.cast_castLE]
    exact finSumFinEquiv_symm_apply_castAdd j
  change f (Fin.castLE hm j) = u j
  simp [f, hcast]

private lemma measurableSet_isDecodingChain {r : ℕ} (ρ₀ γ_th : ℝ) {m : ℕ}
    (u : Fin (m + 1) ↪ Fin r) :
    MeasurableSet {h : Fin r → ℝ | IsDecodingChain ρ₀ γ_th h u} := by
  classical
  have heq : {h : Fin r → ℝ | IsDecodingChain ρ₀ γ_th h u} =
      ⋂ j : Fin (m + 1), {h : Fin r → ℝ |
        γ_th * (ρ₀⁻¹ + ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h i) ≤
          h (u j)} := by
    ext h
    simp [IsDecodingChain]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ measurableSet_le
    (measurable_const.add (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      |>.const_mul _)
    (measurable_pi_apply _)

private lemma measure_isDecodingChain_eq_canonical {r : ℕ} (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (ρ₀ γ_th : ℝ) {m : ℕ} (hm : m + 1 ≤ r)
    (u : Fin (m + 1) ↪ Fin r) :
    (Measure.pi fun _ : Fin r ↦ μ) {h | IsDecodingChain ρ₀ γ_th h u} =
      (Measure.pi fun _ : Fin r ↦ μ) {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} := by
  obtain ⟨σ, hσ⟩ := extend_embedding_to_perm hm u
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin r ↦ μ) (Measure.pi fun _ : Fin r ↦ μ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin r ↦ μ) σ.symm
  have he_eval : ∀ (h : Fin r → ℝ) (i : Fin r), e h i = h (σ i) := by
    intro h i
    rw [MeasurableEquiv.coe_piCongrLeft]
    conv_lhs => rw [← σ.symm_apply_apply i]
    exact Equiv.piCongrLeft_apply_apply (fun _ : Fin r ↦ ℝ) σ.symm h (σ i)
  have hpre : e ⁻¹' {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} =
      {h | IsDecodingChain ρ₀ γ_th h u} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsDecodingChain]
    simp_rw [he_eval, Fin.castLEEmb_apply, hσ]
    refine forall_congr' fun j ↦ ?_
    have hsum :
        (∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image (Fin.castLEEmb hm), h (σ i)) =
          ∑ i ∈ Finset.univ \ (Finset.univ.filter (· ≤ j)).image u, h i := by
      refine Finset.sum_bij (fun i _ ↦ σ i) ?_ (fun a _ b _ hab ↦ σ.injective hab) ?_
        (fun _ _ ↦ rfl)
      · intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          Fin.castLEEmb_apply, true_and, not_exists, not_and] at hi ⊢
        intro a haj hau
        have hia : σ (Fin.castLE hm a) = σ i := (hσ a).trans hau
        exact hi a haj (σ.injective hia)
      · intro b hb
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
          Fin.castLEEmb_apply, true_and, not_exists, not_and] at hb ⊢
        refine ⟨σ.symm b, fun a haj ha ↦ ?_, σ.apply_symm_apply b⟩
        have hba : u a = b := by
          rw [← hσ a]
          exact (congrArg σ ha).trans (σ.apply_symm_apply b)
        exact hb a haj hba
    rw [hsum]
  have hmap_eq : Measure.map e (Measure.pi fun _ : Fin r ↦ μ) = Measure.pi fun _ : Fin r ↦ μ :=
    hmp.map_eq
  calc
    (Measure.pi fun _ : Fin r ↦ μ) {h | IsDecodingChain ρ₀ γ_th h u}
      = (Measure.pi fun _ : Fin r ↦ μ)
          (e ⁻¹' {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)}) := by rw [hpre]
    _ = (Measure.map e (Measure.pi fun _ : Fin r ↦ μ))
          {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} :=
          (Measure.map_apply e.measurable
            (measurableSet_isDecodingChain ρ₀ γ_th (Fin.castLEEmb hm))).symm
    _ = (Measure.pi fun _ : Fin r ↦ μ)
          {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} := by rw [hmap_eq]

private lemma card_chainChoice_fiber {r : ℕ} (hr : 0 < r) (k : Fin r) :
    (Fintype.card {u : Fin (k.val + 1) ↪ Fin r //
      u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩} : ℝ) =
      (Nat.factorial (r - 1) : ℝ) / (Nat.factorial (r - (k.val + 1)) : ℝ) := by
  let restType := {x : Fin r // x ≠ ⟨0, hr⟩}
  let snocFn : (Fin k.val ↪ restType) → Fin (k.val + 1) → Fin r := fun v ↦
    Fin.snoc (α := fun _ : Fin (k.val + 1) ↦ Fin r) (fun j : Fin k.val ↦ (v j).1) ⟨0, hr⟩
  have hsnoc_inj : ∀ v : Fin k.val ↪ restType, Function.Injective (snocFn v) := by
    intro v a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b' =>
        dsimp only [snocFn] at hab
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim ((v b').2 hab.symm)
    | cast a' =>
      induction b using Fin.lastCases with
      | last =>
        dsimp only [snocFn] at hab
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim ((v a').2 hab)
      | cast b' =>
        dsimp only [snocFn] at hab
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (v.injective (Subtype.ext hab))
  let e : {u : Fin (k.val + 1) ↪ Fin r // u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩} ≃
      (Fin k.val ↪ restType) :=
    { toFun := fun ⟨u, hu⟩ ↦
        { toFun := fun j ↦ ⟨u j.castSucc, fun h0 ↦ by
            have hinj := u.injective (h0.trans hu.symm)
            have hval := congrArg Fin.val hinj
            exact j.isLt.ne hval⟩
          inj' := fun a b hab ↦
            Fin.castSucc_injective k.val (u.injective (Subtype.ext_iff.mp hab)) }
      invFun := fun v ↦
        ⟨⟨snocFn v, hsnoc_inj v⟩,
          Fin.snoc_last (α := fun _ : Fin (k.val + 1) ↦ Fin r)
            ⟨0, hr⟩ (fun j : Fin k.val ↦ (v j).1)⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        refine Subtype.ext (Function.Embedding.ext fun ⟨i, hi⟩ ↦ ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · change snocFn _ (Fin.castSucc ⟨i, hi'⟩) = u ⟨i, hi⟩
          dsimp only [snocFn]
          rw [Fin.snoc_castSucc]
          rfl
        · change snocFn _ (Fin.last k.val) = u ⟨k.val, hi⟩
          dsimp only [snocFn]
          rw [Fin.snoc_last, hu]
      right_inv := fun v ↦ by
        refine Function.Embedding.ext fun j ↦ Subtype.ext ?_
        change snocFn v j.castSucc = (v j).1
        dsimp only [snocFn]
        rw [Fin.snoc_castSucc] }
  rw [Fintype.card_congr e, Fintype.card_embedding_eq]
  have hcard_rest : Fintype.card restType = r - 1 := by
    simp [restType, Fintype.card_subtype_compl]
  have hle : k.val ≤ r - 1 := Nat.le_pred_of_lt k.isLt
  rw [hcard_rest, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.choose_eq_factorial_div_factorial hle]
  have hsub : r - 1 - k.val = r - (k.val + 1) := by omega
  rw [hsub]
  have h1 : (Nat.factorial (r - (k.val + 1)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (Nat.factorial k.val : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdvd : Nat.factorial k.val * Nat.factorial (r - (k.val + 1)) ∣ Nat.factorial (r - 1) := by
    rw [← hsub]
    exact Nat.factorial_mul_factorial_dvd_factorial hle
  have h12 : ((Nat.factorial k.val * Nat.factorial (r - (k.val + 1)) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
  rw [Nat.cast_mul, Nat.cast_div hdvd h12, Nat.cast_mul]
  field_simp [h1, h2]

/-! ### Canonical chain probability and proof of Theorem 1 -/

private lemma sum_thetaBar_geom (γ_th : ℝ) (m : ℕ) :
    ∑ j : Fin m, thetaBar γ_th j.val * γ_th = thetaBar γ_th m - 1 := by
  induction m with
  | zero => simp [thetaBar_def]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, thetaBar_def, pow_zero, one_mul, Fin.val_succ] at ih ⊢
    have hshift : (∑ x : Fin m, (1 + γ_th) ^ (x.val + 1) * γ_th) =
        (1 + γ_th) * ∑ x : Fin m, (1 + γ_th) ^ x.val * γ_th := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hshift, ih, pow_succ']
    ring

private lemma sum_thetaBar_nu_coeff (r : ℕ) (γ_th : ℝ) :
    ∀ m ≤ r,
      ∑ j : Fin m, (1 + γ_th) ^ j.val * (((r - 1 - j.val : ℕ) : ℝ) * γ_th - 1) =
        ((r - m : ℕ) : ℝ) * (1 + γ_th) ^ m - (r : ℝ)
  | 0, _ => by simp
  | m + 1, hm => by
    have hmr : m ≤ r := Nat.le_of_succ_le hm
    have ih := sum_thetaBar_nu_coeff r γ_th m hmr
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    have hrm1 : ((r - 1 - m : ℕ) : ℝ) = ((r - m : ℕ) : ℝ) - 1 := by
      have h1 : r - 1 - m + 1 = r - m := by omega
      have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
      push_cast at h2
      linarith
    have hrm2 : ((r - (m + 1) : ℕ) : ℝ) = ((r - m : ℕ) : ℝ) - 1 := by
      have h1 : r - (m + 1) + 1 = r - m := by omega
      have h2 := congrArg (Nat.cast : ℕ → ℝ) h1
      push_cast at h2
      linarith
    rw [hrm1, hrm2, pow_succ']
    ring

private lemma nat_mul_succ_div_two_le' (m n : ℕ) (h : m ≤ n) :
    m * (m + 1) / 2 ≤ n * m := by
  have h1 : m * (m + 1) / 2 ≤ m * m := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hk1 : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hk1, Nat.add_mul_div_left _ _ zero_lt_two]
      have hk2 : k * k + (k + 1) ≤ (k + 1) * (k + 1) := by nlinarith
      omega
  exact h1.trans (Nat.mul_le_mul_right m h)

private lemma canonical_chain_measure {r k : ℕ} (hm : k + 1 ≤ r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν0 : 0 ≤ ν) (hν1 : ν ≤ ρ₀⁻¹ * γ_th) :
    (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν).real
      {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} =
      Real.exp ((r : ℝ) * ν - ((r - (k + 1) : ℕ) : ℝ) * ν * thetaBar γ_th (k + 1) -
        ρ₀⁻¹ * (thetaBar γ_th (k + 1) - 1)) /
        (thetaBar γ_th (k + 1)) ^ ((r : ℝ) - (((k + 1 : ℕ) : ℝ) + 1) / 2) := by
  let m := k + 1
  have hprob : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hpi_map : (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν) =
      (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1).map
        (fun e (i : Fin r) ↦ ν + e i) := by
    simp_rw [truncExpMeasure_eq_map_add hν0]
    exact (Measure.pi_map_pi fun _ : Fin r ↦ by fun_prop).symm
  let c : Fin m → ℝ := fun j ↦
    γ_th * ρ₀⁻¹ + (((r - 1 - j.val : ℕ) : ℝ) * γ_th - 1) * ν
  have hc : ∀ j : Fin m, 0 ≤ c j := by
    intro j
    rcases lt_or_ge j.val (r - 1) with hj | hj
    · have h1 : (1 : ℝ) ≤ ((r - 1 - j.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ r - 1 - j.val)
      have h2 : 0 ≤ (((r - 1 - j.val : ℕ) : ℝ) * γ_th - 1) := by nlinarith
      exact add_nonneg (mul_nonneg (by linarith) (inv_nonneg.mpr hρ.le)) (mul_nonneg h2 hν0)
    · have h0 : r - 1 - j.val = 0 := by omega
      simp only [c, h0, Nat.cast_zero, zero_mul, zero_sub, neg_one_mul]
      linarith [mul_comm γ_th ρ₀⁻¹]
  have hmeas_set :
      MeasurableSet {h : Fin r → ℝ | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} :=
    measurableSet_isDecodingChain ρ₀ γ_th (Fin.castLEEmb hm)
  have hmap_meas : Measurable (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) :=
    measurable_pi_iff.mpr fun i ↦ by fun_prop
  rw [measureReal_def, hpi_map, Measure.map_apply hmap_meas hmeas_set]
  have hpre_eq : (fun (e : Fin r → ℝ) (i : Fin r) ↦ ν + e i) ⁻¹'
      {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb hm)} =
      {e : Fin r → ℝ | ∀ j : Fin m,
        c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
          e (Fin.castLE hm j)} := by
    ext e
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, IsDecodingChain]
    refine forall_congr' fun j ↦ ?_
    have hsdiff : Finset.univ \ (Finset.univ.filter (· ≤ j)).image (Fin.castLEEmb hm) =
        Finset.univ.filter (fun i : Fin r ↦ j.val < i.val) := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, Finset.mem_filter,
        Fin.castLEEmb_apply, true_and, not_exists, not_and]
      constructor
      · intro hnot
        by_contra hle
        exact hnot ⟨i.val, by omega⟩ (Fin.le_def.mpr (not_lt.mp hle)) (Fin.ext rfl)
      · rintro hlt a haj rfl
        simp only [Fin.le_def, Fin.val_castLE] at haj hlt
        omega
    have hcard_f : (Finset.univ.filter (fun i : Fin r ↦ j.val < i.val)).card = r - 1 - j.val := by
      have hcard_eq : (Finset.univ.filter (fun i : Fin r ↦ j.val < i.val)).card =
          (Finset.univ : Finset (Fin (r - 1 - j.val))).card := by
        refine Finset.card_bij
          (fun i hi ↦ ⟨i.val - (j.val + 1), by
            have hi' := (Finset.mem_filter.mp hi).2
            have hilt := i.isLt
            omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a ha b hb hab
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have hval := congrArg Fin.val hab
          simp only at hval
          ext
          omega
        · intro k _
          refine ⟨⟨k.val + (j.val + 1), by have := k.isLt; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, by ext; simp⟩
      simpa using hcard_eq
    rw [hsdiff, Finset.sum_add_distrib, Finset.sum_const, hcard_f, nsmul_eq_mul]
    simp only [Fin.castLEEmb_apply, c]
    constructor <;> intro h <;> linarith
  rw [hpre_eq]
  have hind_eq : (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1).real
      {e : Fin r → ℝ | ∀ j : Fin m,
        c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
          e (Fin.castLE hm j)} =
      expChainIntegral r m hm 0 γ_th c := by
    classical
    have hmeas_ind : MeasurableSet {e : Fin r → ℝ | ∀ j : Fin m,
        c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
          e (Fin.castLE hm j)} := by
      have heq_i : {e : Fin r → ℝ | ∀ j : Fin m,
          c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
            e (Fin.castLE hm j)} =
          ⋂ j : Fin m, {e : Fin r → ℝ |
            c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
              e (Fin.castLE hm j)} := by
        ext e; simp
      rw [heq_i]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le
        (measurable_const.add ((Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply i).const_mul _))
        (measurable_pi_apply _)
    rw [← integral_indicator_one hmeas_ind]
    change (∫ e : Fin r → ℝ,
        {e : Fin r → ℝ | ∀ j : Fin m,
          c j + γ_th * ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
            e (Fin.castLE hm j)}.indicator (1 : (Fin r → ℝ) → ℝ) e
        ∂(Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1)) =
      ∫ e : Fin r → ℝ,
        (∏ i : Fin r, Real.exp (-(0 : ℝ) * e i)) *
        (∏ j : Fin m,
          if c j + γ_th *
              ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ j.val < i.val), e i ≤
              e (Fin.castLE hm j)
          then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1)
    congr 1
    funext e
    simp only [zero_mul, neg_zero, Real.exp_zero, Finset.prod_const_one, one_mul,
      Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    split_ifs with he
    · rw [Finset.prod_eq_one fun j _ ↦ ite_eq_left (he j)]
    · push Not at he
      obtain ⟨j, hj⟩ := he
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right (not_le.mpr hj))).symm
  change (Measure.pi fun _ : Fin r ↦ ProbabilityTheory.expMeasure 1).real _ = _
  rw [hind_eq, expChainIntegral_eq_closed_form m r hm 0 γ_th le_rfl (by linarith) c hc]
  simp only [add_zero, one_pow, one_mul]
  have hexp_eq : - ∑ j : Fin m, (1 + γ_th) ^ j.val * c j =
      (r : ℝ) * ν - ((r - m : ℕ) : ℝ) * ν * thetaBar γ_th m -
        ρ₀⁻¹ * (thetaBar γ_th m - 1) := by
    have hsplit : ∑ j : Fin m, (1 + γ_th) ^ j.val * c j =
        ρ₀⁻¹ * (∑ j : Fin m, thetaBar γ_th j.val * γ_th) +
          ν * (∑ j : Fin m, (1 + γ_th) ^ j.val * (((r - 1 - j.val : ℕ) : ℝ) * γ_th - 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [c, thetaBar_def]
      ring
    rw [hsplit, sum_thetaBar_geom γ_th m, sum_thetaBar_nu_coeff r γ_th m hm]
    simp only [thetaBar_def]
    ring
  rw [hexp_eq, inv_mul_eq_div]
  congr 1
  have hexp_rpow : ((r * m - m * (m + 1) / 2 : ℕ) : ℝ) =
      ((r : ℝ) - ((m : ℝ) + 1) / 2) * (m : ℝ) := by
    have htri_even : 2 ∣ m * (m + 1) := Nat.even_mul_succ_self m |>.two_dvd
    have htri_le : m * (m + 1) / 2 ≤ r * m := nat_mul_succ_div_two_le' m r hm
    rw [Nat.cast_sub htri_le, Nat.cast_mul, Nat.cast_div htri_even (by norm_num)]
    push_cast
    ring
  rw [thetaBar_def, ← Real.rpow_natCast (1 + γ_th) (r * m - m * (m + 1) / 2), hexp_rpow]
  dsimp only [m]
  rw [← Real.rpow_natCast (1 + γ_th) (k + 1), ← Real.rpow_mul (by linarith), mul_comm]

private lemma measure_inter_of_ae_mem {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (A B : Set α) (hB : ∀ᵐ x ∂μ, x ∈ B) :
    μ (A ∩ B) = μ A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  have hsub : A ⊆ (A ∩ B) ∪ Bᶜ := by
    intro x hx
    by_cases hxB : x ∈ B
    · exact Or.inl ⟨hx, hxB⟩
    · exact Or.inr hxB
  have hnull : μ Bᶜ = 0 := ae_iff.mp hB
  calc
    μ A ≤ μ ((A ∩ B) ∪ Bᶜ) := measure_mono hsub
    _ ≤ μ (A ∩ B) + μ Bᶜ := measure_union_le _ _
    _ = μ (A ∩ B) := by rw [hnull, add_zero]

private lemma ae_nonneg_pi_truncExpMeasure (r : ℕ) {ν : ℝ} (hν : 0 ≤ ν) :
    ∀ᵐ h : Fin r → ℝ ∂(Measure.pi fun _ : Fin r ↦ truncExpMeasure ν),
      ∀ i : Fin r, 0 ≤ h i := by
  have hprob_t : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  rw [ae_all_iff]
  intro i
  have hcoord : ∀ᵐ x ∂(truncExpMeasure ν), 0 ≤ x := by
    have h1 := truncExpMeasure_Ici hν 0
    rw [ite_eq_left hν, measureReal_def] at h1
    have hmeas1 : truncExpMeasure ν (Set.Ici 0) = 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), h1, ENNReal.ofReal_one]
    have hnull_compl : truncExpMeasure ν {a : ℝ | ¬ (0 ≤ a)} = 0 := by
      have heq : {a : ℝ | ¬ (0 ≤ a)} = (Set.Ici 0)ᶜ := by ext; simp
      rw [heq, measure_compl measurableSet_Ici (measure_ne_top _ _), measure_univ, hmeas1,
        tsub_self]
    exact ae_iff.mpr hnull_compl
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Fin r ↦ truncExpMeasure ν) i).quasiMeasurePreserving.ae hcoord

/-- Exact closed-form intra-slot SIC decoding probability: for `1 ≤ r`, `0 < ρ₀`, `1 ≤ γ_th`,
and `0 ≤ ν ≤ ρ₀⁻¹ * γ_th`, `intraSlotDecodingProb r ρ₀ γ_th ν` equals
`repairedThetaFormula r ρ₀ γ_th ν`. -/
theorem intraSlotDecodingProb_eq_repairedThetaFormula {r : ℕ} (hr : 1 ≤ r) {ρ₀ γ_th ν : ℝ}
    (hρ : 0 < ρ₀) (hγ : 1 ≤ γ_th) (hν0 : 0 ≤ ν) (hν1 : ν ≤ ρ₀⁻¹ * γ_th) :
    intraSlotDecodingProb r ρ₀ γ_th ν = repairedThetaFormula r ρ₀ γ_th ν := by
  have hprob_t : IsProbabilityMeasure (truncExpMeasure ν) :=
    isProbabilityMeasure_truncExpMeasure ν
  let μπ := Measure.pi fun _ : Fin r ↦ truncExpMeasure ν
  have hnonneg_ae : ∀ᵐ h ∂μπ, ∀ i : Fin r, 0 ≤ h i :=
    ae_nonneg_pi_truncExpMeasure r hν0
  let E : ChainChoice r hr → Set (Fin r → ℝ) := fun p ↦
    {h | IsDecodingChain ρ₀ γ_th h p.2.1} ∩ {h | ∀ i : Fin r, 0 ≤ h i}
  have hE_meas : ∀ p, MeasurableSet (E p) := fun p ↦ by
    refine (measurableSet_isDecodingChain ρ₀ γ_th p.2.1).inter ?_
    have heq_nn : {h : Fin r → ℝ | ∀ i : Fin r, 0 ≤ h i} =
        ⋂ i : Fin r, {h : Fin r → ℝ | (0 : ℝ) ≤ h i} := by
      ext h; simp
    rw [heq_nn]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hE_disj : Set.PairwiseDisjoint (Finset.univ : Finset (ChainChoice r hr)) E := by
    intro p _ q _ hpq
    change Disjoint (E p) (E q)
    rw [Set.disjoint_left]
    intro h hp hq
    obtain ⟨hcp, hh⟩ := hp
    obtain ⟨hcq, _⟩ := hq
    obtain ⟨hk, hu⟩ := isDecodingChain_unique hρ hγ hh p.2.2 q.2.2 hcp hcq
    apply hpq
    rcases p with ⟨⟨kp, hkp⟩, ⟨up, hup⟩⟩
    rcases q with ⟨⟨kq, hkq⟩, ⟨uq, huq⟩⟩
    dsimp only at hk hu
    subst hk
    have hu' : up = uq := eq_of_heq hu
    subst hu'
    rfl
  have hunion : {h | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} ∩
      {h | ∀ i : Fin r, 0 ≤ h i} = ⋃ p ∈ (Finset.univ : Finset (ChainChoice r hr)), E p := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ,
      exists_true_left, E]
    constructor
    · rintro ⟨⟨_, hm⟩, hh⟩
      obtain ⟨p, hp, _⟩ := (mem_decodedSet_iff_existsUnique_chain hr hρ hγ hh).mp hm
      exact ⟨p, hp, hh⟩
    · rintro ⟨p, hp, hh⟩
      exact ⟨⟨hr, (mem_decodedSet_iff_existsUnique_chain hr hρ hγ hh).mpr
        ⟨p, hp, fun q hq ↦ by
          rcases p with ⟨⟨kp, hkp⟩, ⟨up, hup⟩⟩
          rcases q with ⟨⟨kq, hkq⟩, ⟨uq, huq⟩⟩
          obtain ⟨hk, hu⟩ := isDecodingChain_unique hρ hγ hh huq hup hq hp
          dsimp only at hk hu
          subst hk
          have hu' : uq = up := eq_of_heq hu
          subst hu'
          rfl⟩⟩, hh⟩
  have hmeas_inter :
      μπ.real {h | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} =
        μπ.real ({h | ∃ hr' : 0 < r, ⟨0, hr'⟩ ∈ intraSlotDecodedSet ρ₀ γ_th h} ∩
          {h | ∀ i : Fin r, 0 ≤ h i}) := by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact (measure_inter_of_ae_mem μπ _ _ hnonneg_ae).symm
  rw [intraSlotDecodingProb_def, hmeas_inter, hunion, measureReal_biUnion_finset hE_disj
    (fun p _ ↦ hE_meas p)]
  have hE_real : ∀ p : ChainChoice r hr,
      μπ.real (E p) =
        Real.exp ((r : ℝ) * ν - ((r - (p.1.val + 1) : ℕ) : ℝ) * ν *
          thetaBar γ_th (p.1.val + 1) - ρ₀⁻¹ * (thetaBar γ_th (p.1.val + 1) - 1)) /
          (thetaBar γ_th (p.1.val + 1)) ^ ((r : ℝ) - (((p.1.val + 1 : ℕ) : ℝ) + 1) / 2) := by
    intro ⟨k, ⟨u, hu⟩⟩
    have hE' : μπ.real (E ⟨k, ⟨u, hu⟩⟩) =
        μπ.real {h | IsDecodingChain ρ₀ γ_th h u} := by
      rw [measureReal_def, measureReal_def]
      congr 1
      exact measure_inter_of_ae_mem μπ _ _ hnonneg_ae
    have hcan : μπ.real {h | IsDecodingChain ρ₀ γ_th h u} =
        (Measure.pi fun _ : Fin r ↦ truncExpMeasure ν).real
          {h | IsDecodingChain ρ₀ γ_th h (Fin.castLEEmb k.isLt)} := by
      rw [measureReal_def, measureReal_def]
      congr 1
      exact measure_isDecodingChain_eq_canonical (truncExpMeasure ν) ρ₀ γ_th k.isLt u
    rw [hE', hcan, canonical_chain_measure k.isLt hρ hγ hν0 hν1]
  simp_rw [hE_real]
  rw [Fintype.sum_sigma, repairedThetaFormula_def]
  refine Finset.sum_bij (fun (k : Fin r) _ ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (Nat.succ_inj.mp hab))
    (fun m hm ↦ ?_)
    (fun k _ ↦ ?_)
  · rw [Finset.mem_Icc] at hm
    exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hm.1⟩
  · have hconst :
        (∑ _y : {u : Fin (k.val + 1) ↪ Fin r //
            u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩},
          Real.exp ((r : ℝ) * ν - ((r - (k.val + 1) : ℕ) : ℝ) * ν *
            thetaBar γ_th (k.val + 1) - ρ₀⁻¹ * (thetaBar γ_th (k.val + 1) - 1)) /
            (thetaBar γ_th (k.val + 1)) ^ ((r : ℝ) - (((k.val + 1 : ℕ) : ℝ) + 1) / 2)) =
        (Fintype.card {u : Fin (k.val + 1) ↪ Fin r //
          u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩} : ℝ) *
          (Real.exp ((r : ℝ) * ν - ((r - (k.val + 1) : ℕ) : ℝ) * ν *
            thetaBar γ_th (k.val + 1) - ρ₀⁻¹ * (thetaBar γ_th (k.val + 1) - 1)) /
            (thetaBar γ_th (k.val + 1)) ^ ((r : ℝ) - (((k.val + 1 : ℕ) : ℝ) + 1) / 2)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (∑ _y : {u : Fin (k.val + 1) ↪ Fin r //
        u ⟨k.val, Nat.lt_succ_self k.val⟩ = ⟨0, hr⟩},
      Real.exp ((r : ℝ) * ν - ((r - (k.val + 1) : ℕ) : ℝ) * ν *
        thetaBar γ_th (k.val + 1) - ρ₀⁻¹ * (thetaBar γ_th (k.val + 1) - 1)) /
        (thetaBar γ_th (k.val + 1)) ^ ((r : ℝ) - (((k.val + 1 : ℕ) : ℝ) + 1) / 2)) = _
    rw [hconst, card_chainChoice_fiber hr k]
    ring

end Papers.arxiv_2302_12489
