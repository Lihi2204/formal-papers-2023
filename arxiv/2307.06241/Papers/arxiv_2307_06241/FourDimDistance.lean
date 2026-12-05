module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cibele Cristina Trinca, Reginaldo Palazzo
   Jr., Ricardo Augusto Watanabe, Clarice Dias de Albuquerque, José Carmelo Interlando, Antônio
   Aparecido de Andrade, "New Three and Four-Dimensional Toric and Burst-Error-Correcting
   Quantum Codes", arXiv:2307.06241 (v1), https://arxiv.org/abs/2307.06241. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CSSCode.Basic
public import Papers.arxiv_2307_06241.FourDimCode

import Papers.arxiv_2307_06241.FourDimBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Homological CSS Distance of the 4D Quotient Toric Code (`d = 6`)

This module formalizes the exact homological CSS distance `d_X = d_Z = 6` (and hence `d ≥ 3`,
giving single-qubit error-correcting capability `t = 1` for the `[[54, 6, 3]]` code) of
`quotientToricCode4D` from Section 5 of Trinca, Palazzo, Watanabe,
de Albuquerque, Interlando, and de Andrade (`arXiv:2307.06241v1`), under standard Lean axioms.

## Main declarations

* `zDistENat_quotientToricCode4D`, `xDistENat_quotientToricCode4D`,
  `distENat_quotientToricCode4D`, `dist_quotientToricCode4D`,
  `three_le_dist_quotientToricCode4D`: exact distance `6` (`≥ 3`) for `quotientToricCode4D`.
* `zDistENat_quotientToricCode4DFin`, `xDistENat_quotientToricCode4DFin`,
  `distENat_quotientToricCode4DFin`, `dist_quotientToricCode4DFin`: corresponding distances for
  the `Fin 54`-reindexed code `quotientToricCode4DFin`.

## Source correspondence

* `Artigo_Quantum_Preprint.tex`, Section 5 (`\label{four}`,
  lines 298–301): exact CSS distance `6 ≥ 3` of the `[[54, 6, 3]]` 4D quotient toric code.
-/

public section

open Finset Matrix
open scoped BigOperators Papers.arxiv_2307_06241

namespace Papers.arxiv_2307_06241

/-! ### Exact CSS Distance `6` of `quotientToricCode4D` -/

section MainDistances

private lemma toric4ZMod9_zDistENat_le_six : toric4ZMod9.zDistENat ≤ 6 := by
  let S₆ : Finset (Plaquette4 × ZMod 9) :=
    {(p02, 0), (p02, 3), (p02, 6), (p12, 1), (p12, 4), (p12, 7)}
  let v₆ := QuantumCoding.CSSCode.ofSupport S₆
  have hv₆_norm : hammingNorm v₆ = 6 := by
    rw [← QuantumCoding.CSSCode.card_support_eq_hammingNorm,
      QuantumCoding.CSSCode.support_ofSupport]; simp only [S₆, p02_def, p12_def]; decide
  have hv₆_norm_mem : v₆ ∈ toric4ZMod9.zNormalizerCode := by
    rw [QuantumCoding.CSSCode.mem_zNormalizerCode_iff]; ext ⟨ρ, v⟩
    simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Pi.zero_apply, v₆,
      QuantumCoding.CSSCode.ofSupport_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter, S₆]
    repeat rw [Finset.sum_insert
      (by simp only [Finset.mem_insert, Finset.mem_singleton, p02_def, p12_def]; decide)]
    rw [Finset.sum_singleton]
    fin_cases ρ <;>
      (simp only [toric4ZMod9_hX_apply, p02_def, p12_def, otherDir4_apply, delta9_apply]
       revert v; decide)
  have hv₆_not_stab : v₆ ∉ toric4ZMod9.zStabilizerCode := fun hstab ↦ by
    rw [QuantumCoding.CSSCode.mem_zStabilizerCode_iff] at hstab
    obtain ⟨a, ha⟩ := hstab
    have hker : a ᵥ* toric4ZMod9.hZ ∈ LinearMap.ker sheetSum4 := by
      rw [show a ᵥ* toric4ZMod9.hZ = ∑ cz : Fin 4 × ZMod 9, a cz • toric4ZMod9.hZ.row cz by
          ext q; simp [Matrix.vecMul, dotProduct, Finset.sum_apply], LinearMap.mem_ker, map_sum]
      exact Finset.sum_eq_zero fun cz _ ↦ by
        rw [map_smul, LinearMap.mem_ker.mp (toric4ZMod9_hZ_row_in_ker_sheetSum4 cz), smul_zero]
    rw [ha, LinearMap.mem_ker] at hker
    have h1 : sheetSum4 v₆ p02 = 1 := by
      rw [sheetSum4_apply]; simp only [v₆, QuantumCoding.CSSCode.ofSupport_apply, S₆,
        Finset.mem_insert, Finset.mem_singleton, p02_def, p12_def]; decide
    exact absurd (h1.symm.trans (congrFun hker p02)) (by decide)
  exact (QuantumCoding.CSSCode.zDistENat_le_hammingNorm hv₆_norm_mem hv₆_not_stab).trans_eq
    (congrArg Nat.cast hv₆_norm)

private lemma delta9_eq_pm_two_mul_contra {a b c : Fin 4} (hac : a ≠ c)
    (h1 : 2 * delta9 b = delta9 c ∨ 2 * delta9 b = -delta9 c)
    (h2 : delta9 a = 2 * delta9 b ∨ delta9 a = -(2 * delta9 b)) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp only [delta9_apply] at h1 h2 <;> revert hac h1 h2 <;> decide

private lemma not_slice_eq_two_of_sum_le_five {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hwn : toric4ZMod9.hX *ᵥ w = 0) (hw5 : ∑ p : Plaquette4, (sliceSupp w p).card ≤ 5)
    (hle2 : ∀ q : Plaquette4, (sliceSupp w q).card ≤ 2)
    (hbound_p : ∀ p : Plaquette4,
      (bdry9 (sliceSupp w p) (delta9 p.1.2)).card +
        (bdry9 (sliceSupp w p) (delta9 p.1.1)).card ≤
        2 * (5 - (sliceSupp w p).card - (sliceSupp w (complPlaquette4 p)).card))
    (p : Plaquette4) (hp2 : (sliceSupp w p).card = 2) : False := by
  have := card_bdry9_add_ge_six_of_card_eq_two hp2 (ne_of_lt p.2).symm; have := hbound_p p
  have hcompl0 : (sliceSupp w (complPlaquette4 p)).card = 0 := by omega
  obtain ⟨k1, hk1⟩ := even_card_bdry9 (sliceSupp w p) (delta9 p.1.2)
  obtain ⟨k2, hk2⟩ := even_card_bdry9 (sliceSupp w p) (delta9 p.1.1)
  have := two_le_card_bdry9 (A := sliceSupp w p) (d := p.1.2)
    (by omega) (by omega) (fun _ ↦ by omega)
  have := two_le_card_bdry9 (A := sliceSupp w p) (d := p.1.1)
    (by omega) (by omega) (fun _ ↦ by omega)
  obtain ⟨μ₀, ν₀, hμν, hp_eq, hbd_2, _⟩ :
      ∃ μ₀ ν₀ : Fin 4, ∃ hμν : μ₀ ≠ ν₀, mkPlaquette4 μ₀ ν₀ hμν = p ∧
        (bdry9 (sliceSupp w p) (delta9 ν₀)).card = 2 ∧
        (bdry9 (sliceSupp w p) (delta9 μ₀)).card = 4 := by
    by_cases hc2 : (bdry9 (sliceSupp w p) (delta9 p.1.2)).card = 2
    · exact ⟨p.1.1, p.1.2, ne_of_lt p.2, mkPlaquette4_self_dirs p, hc2, by omega⟩
    · exact ⟨p.1.2, p.1.1, (ne_of_lt p.2).symm,
        (mkPlaquette4_comm _ _ (ne_of_lt p.2)).symm.trans (mkPlaquette4_self_dirs p),
        by omega, by omega⟩
  obtain ⟨α₀, β₀, hαβ, hμα, hμβ, hνα, hνβ⟩ := other_two_fin4 μ₀ ν₀ hμν
  have hsum_full := sum_plaquette4_six hμν hμα hμβ hνα hνβ hαβ (fun q ↦ (sliceSupp w q).card)
  have hbμ := bdry9_card_le_of_three hwn hμν hμα hμβ hνα hνβ hαβ
  have hbν := bdry9_card_le_of_three hwn hμν.symm hνα hνβ hμα hμβ hαβ
  rw [hp_eq] at hbμ; rw [← mkPlaquette4_comm _ _ hμν, hp_eq] at hbν
  rw [hp_eq, ← complPlaquette4_eq_mkPlaquette4 hμν hμα hμβ hνα hνβ hαβ, hp_eq, hcompl0]
    at hsum_full
  have hcase3 : ∀ α β : Fin 4, (hαβ' : α ≠ β) → (hμα' : μ₀ ≠ α) → (hμβ' : μ₀ ≠ β) →
      (hνα' : ν₀ ≠ α) → (hνβ' : ν₀ ≠ β) →
      (sliceSupp w (mkPlaquette4 μ₀ α hμα')).card = 1 →
      (sliceSupp w (mkPlaquette4 μ₀ β hμβ')).card = 0 →
      (sliceSupp w (mkPlaquette4 ν₀ α hνα')).card +
        (sliceSupp w (mkPlaquette4 ν₀ β hνβ')).card = 2 → False := by
    intro α β hαβ' hμα' hμβ' hνα' hνβ' hq1 hq0 hν2
    have hc_eq : mkPlaquette4 α β hαβ' = complPlaquette4 p := by
      rw [← hp_eq]; exact (complPlaquette4_eq_mkPlaquette4 hμν hμα' hμβ' hνα' hνβ' hαβ').symm
    have hrβ0 : (sliceSupp w (mkPlaquette4 ν₀ β hνβ')).card = 0 := by
      by_contra hne
      have _hrle := hle2 (mkPlaquette4 ν₀ β hνβ')
      have h2le := two_le_card_bdry9 (A := sliceSupp w (mkPlaquette4 ν₀ β hνβ'))
        (d := ν₀) (Nat.pos_of_ne_zero hne) (by omega) (fun _ ↦ by omega)
      have hemp := bdry9_eq_empty_of_two_empty hwn hνβ'.symm hμβ'.symm hαβ'.symm hμν.symm hνα'
        hμα' (by rwa [mkPlaquette4_comm β μ₀]) (by rwa [mkPlaquette4_comm β α, hc_eq])
      rw [mkPlaquette4_comm ν₀ β hνβ', hemp, Finset.card_empty] at h2le; omega
    have heq_μ : bdry9 (sliceSupp w p) (delta9 ν₀) =
        bdry9 (sliceSupp w (mkPlaquette4 μ₀ α hμα')) (delta9 α) := by
      rw [← hp_eq]; exact bdry9_eq_of_third_empty hwn hμν hμα' hμβ' hνα' hνβ' hαβ' hq0
    have heq_α : bdry9 (sliceSupp w (mkPlaquette4 α μ₀ hμα'.symm)) (delta9 μ₀) =
        bdry9 (sliceSupp w (mkPlaquette4 α ν₀ hνα'.symm)) (delta9 ν₀) :=
      bdry9_eq_of_third_empty hwn hμα'.symm hνα'.symm hαβ' hμν hμβ' hνβ' (by rwa [hc_eq])
    obtain ⟨_, _, hb_p⟩ := bdry9_card_two_of_card_eq_two hp2 hbd_2
    obtain ⟨_, _, hb_q1⟩ := card_bdry9_eq_two_of_card_eq_one (d := α) hq1
    obtain ⟨_, _, hb_q1'⟩ := card_bdry9_eq_two_of_card_eq_one
      (A := sliceSupp w (mkPlaquette4 α μ₀ hμα'.symm)) (d := μ₀) (by rwa [mkPlaquette4_comm α μ₀])
    have hbd_r1 : (bdry9 (sliceSupp w (mkPlaquette4 ν₀ α hνα')) (delta9 ν₀)).card = 2 := by
      rw [mkPlaquette4_comm ν₀ α hνα', ← heq_α, hb_q1', Finset.card_pair]
      exact fun h ↦ delta9_ne_zero μ₀ (add_eq_left.mp h.symm)
    obtain ⟨_, _, hb_r1⟩ := bdry9_card_two_of_card_eq_two (by omega) hbd_r1
    rw [hb_p, hb_q1] at heq_μ; rw [hb_q1', ← mkPlaquette4_comm ν₀ α hνα', hb_r1] at heq_α
    exact delta9_eq_pm_two_mul_contra hμα'
      (eq_or_eq_neg_of_pair_eq (two_mul_delta9_ne_zero ν₀) heq_μ)
      (eq_or_eq_neg_of_pair_eq (delta9_ne_zero μ₀) heq_α)
  by_cases ha0 : (sliceSupp w (mkPlaquette4 μ₀ α₀ hμα)).card = 0
  · exact hcase3 β₀ α₀ hαβ.symm hμβ hμα hνβ hνα (by omega) ha0 (by omega)
  · exact hcase3 α₀ β₀ hαβ hμα hμβ hνα hνβ (by omega) (by omega) (by omega)

private lemma not_all_slice_le_one_of_sum_le_five {w : Plaquette4 × ZMod 9 → ZMod 2}
    (hwn : toric4ZMod9.hX *ᵥ w = 0) (hw1 : 1 ≤ ∑ p : Plaquette4, (sliceSupp w p).card)
    (hw5 : ∑ p : Plaquette4, (sliceSupp w p).card ≤ 5)
    (hle1 : ∀ q : Plaquette4, (sliceSupp w q).card ≤ 1) : False := by
  have hall_touch : ∀ ρ a b c : Fin 4, (hρa : ρ ≠ a) → (hρb : ρ ≠ b) → (hρc : ρ ≠ c) →
      (hab : a ≠ b) → (hac : a ≠ c) → (hbc : b ≠ c) →
      (sliceSupp w (mkPlaquette4 ρ a hρa)).card = 1 →
      (sliceSupp w (mkPlaquette4 ρ b hρb)).card = 1 ∧
        (sliceSupp w (mkPlaquette4 ρ c hρc)).card = 1 := by
    have hstep : ∀ {ρ a b c : Fin 4} (hρa : ρ ≠ a) (hρb : ρ ≠ b),
        ρ ≠ c → a ≠ b → a ≠ c → b ≠ c →
        (sliceSupp w (mkPlaquette4 ρ a hρa)).card = 1 →
        (sliceSupp w (mkPlaquette4 ρ b hρb)).card ≠ 0 := by
      intro ρ a b c hρa hρb hρc hab hac hbc ha1 hb0
      have := hle1 (mkPlaquette4 ρ c hρc)
      by_cases hc0 : (sliceSupp w (mkPlaquette4 ρ c hρc)).card = 0
      · have h2le := two_le_card_bdry9 (A := sliceSupp w (mkPlaquette4 ρ a hρa))
          (d := a) (by omega) (by omega) (fun _ ↦ by omega)
        rw [bdry9_eq_empty_of_two_empty hwn hρa hρb hρc hab hac hbc hb0 hc0,
          Finset.card_empty] at h2le; omega
      · have heq := bdry9_eq_of_third_empty hwn hρa hρc hρb hac hab hbc.symm hb0
        obtain ⟨_, _, hb1⟩ := card_bdry9_eq_two_of_card_eq_one (d := a) ha1
        obtain ⟨_, _, hb2⟩ := card_bdry9_eq_two_of_card_eq_one
          (A := sliceSupp w (mkPlaquette4 ρ c hρc)) (d := c) (by omega)
        rw [hb1, hb2] at heq
        have hne := delta9_ne_pm_delta9 hac
        rcases eq_or_eq_neg_of_pair_eq (delta9_ne_zero a) heq with h | h <;>
          [exact hne.1 h; exact hne.2 h]
    intro ρ a b c hρa hρb hρc hab hac hbc ha1
    have := hle1 (mkPlaquette4 ρ b hρb); have := hle1 (mkPlaquette4 ρ c hρc)
    have := hstep hρa hρb hρc hab hac hbc ha1
    have := hstep hρa hρc hρb hac hab hbc.symm ha1; omega
  obtain ⟨p, hp1⟩ : ∃ p : Plaquette4, (sliceSupp w p).card = 1 := by
    by_contra hno; push Not at hno
    have h0 : ∀ q : Plaquette4, (sliceSupp w q).card = 0 := fun q ↦ by
      have := hle1 q; have := hno q; omega
    simp [h0] at hw1
  have hμν := ne_of_lt p.2
  obtain ⟨α, β, hαβ, hμα, hμβ, hνα, hνβ⟩ := other_two_fin4 p.1.1 p.1.2 hμν
  have hp_eq := mkPlaquette4_self_dirs p
  obtain ⟨hqα, hqβ⟩ := hall_touch p.1.1 p.1.2 α β hμν hμα hμβ hνα hνβ hαβ (hp_eq.symm ▸ hp1)
  obtain ⟨hrα, hrβ⟩ := hall_touch p.1.2 p.1.1 α β hμν.symm hνα hνβ hμα hμβ hαβ
    ((mkPlaquette4_comm _ _ hμν).symm.trans hp_eq |>.symm ▸ hp1)
  have hsum := sum_plaquette4_six hμν hμα hμβ hνα hνβ hαβ (fun q ↦ (sliceSupp w q).card)
  rw [hp_eq, hp1, hqα, hqβ, hrα, hrβ] at hsum
  obtain ⟨_, hc1⟩ := hall_touch α p.1.1 p.1.2 β hμα.symm hνα.symm hαβ hμν hμβ hνβ
    (by rwa [mkPlaquette4_comm α p.1.1])
  omega

private lemma six_le_toric4ZMod9_zDistENat : 6 ≤ toric4ZMod9.zDistENat := by
  rw [QuantumCoding.CSSCode.le_zDistENat_iff]; intro w hwn hws
  rw [QuantumCoding.CSSCode.mem_zNormalizerCode_iff] at hwn
  have hw1 : 1 ≤ ∑ p : Plaquette4, (sliceSupp w p).card := by
    rw [sum_sliceSupp_card_eq_hammingNorm]
    exact hammingNorm_pos_iff.mpr fun h0 ↦ hws (h0 ▸ toric4ZMod9.zStabilizerCode.zero_mem)
  by_contra hlt
  have hw5 : ∑ p : Plaquette4, (sliceSupp w p).card ≤ 5 := by
    rw [sum_sliceSupp_card_eq_hammingNorm]
    exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp (not_le.mp hlt))
  have hbound_p : ∀ p : Plaquette4,
      (bdry9 (sliceSupp w p) (delta9 p.1.2)).card +
        (bdry9 (sliceSupp w p) (delta9 p.1.1)).card ≤
        2 * (5 - (sliceSupp w p).card - (sliceSupp w (complPlaquette4 p)).card) := fun p ↦ by
    have hμν := ne_of_lt p.2
    obtain ⟨α, β, hαβ, h1α, h1β, h2α, h2β⟩ := other_two_fin4 p.1.1 p.1.2 hμν
    have hp_eq := mkPlaquette4_self_dirs p
    have hsum := sum_plaquette4_six hμν h1α h1β h2α h2β hαβ (fun q ↦ (sliceSupp w q).card)
    have hb1 := bdry9_card_le_of_three hwn hμν h1α h1β h2α h2β hαβ
    have hb2 := bdry9_card_le_of_three hwn hμν.symm h2α h2β h1α h1β hαβ
    rw [hp_eq] at hb1; rw [← mkPlaquette4_comm _ _ hμν, hp_eq] at hb2
    rw [hp_eq, ← complPlaquette4_eq_mkPlaquette4 hμν h1α h1β h2α h2β hαβ, hp_eq] at hsum; omega
  by_cases h4 : ∃ p : Plaquette4, 4 ≤ (sliceSupp w p).card
  · obtain ⟨p, hp4⟩ := h4
    have hple : (sliceSupp w p).card ≤ 5 := le_trans (Finset.single_le_sum
      (f := fun q ↦ (sliceSupp w q).card) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)) hw5
    have := two_le_card_bdry9 (A := sliceSupp w p) (d := p.1.2)
      (by omega) (by omega) (fun _ ↦ by omega)
    have := two_le_card_bdry9 (A := sliceSupp w p) (d := p.1.1)
      (by omega) (by omega) (fun _ ↦ by omega)
    have := hbound_p p; omega
  · push Not at h4
    by_cases h3 : ∃ p : Plaquette4, (sliceSupp w p).card = 3
    · obtain ⟨p, hp3⟩ := h3
      have := card_bdry9_add_ge_six_of_card_eq_three hp3 (ne_of_lt p.2).symm
      have := hbound_p p; omega
    · push Not at h3
      have hle2 : ∀ q : Plaquette4, (sliceSupp w q).card ≤ 2 := fun q ↦ by
        have := h4 q; have := h3 q; omega
      by_cases h2 : ∃ p : Plaquette4, (sliceSupp w p).card = 2
      · obtain ⟨p, hp2⟩ := h2
        exact not_slice_eq_two_of_sum_le_five hwn hw5 hle2 hbound_p p hp2
      · push Not at h2
        exact not_all_slice_le_one_of_sum_le_five hwn hw1 hw5 fun q ↦ by
          have := hle2 q; have := h2 q; omega

private lemma toric4ZMod9_zDistENat : toric4ZMod9.zDistENat = 6 :=
  le_antisymm toric4ZMod9_zDistENat_le_six six_le_toric4ZMod9_zDistENat

/-- Exact `Z`-distance of `quotientToricCode4D` in `ℕ∞` (`6`). -/
theorem zDistENat_quotientToricCode4D : quotientToricCode4D.zDistENat = 6 := by
  rw [zDistENat_eq_of_submatrix equivCheck9 equivCheck9 equivQubit9
    quotientToricCode4D_hX_submatrix quotientToricCode4D_hZ_submatrix, toric4ZMod9_zDistENat]

/-- Exact `X`-distance of `quotientToricCode4D` in `ℕ∞` (`6`). -/
theorem xDistENat_quotientToricCode4D : quotientToricCode4D.xDistENat = 6 := by
  let e1 : (Fin 4 × ZMod 9) ≃ (Fin 4 × ZMod 9) := Equiv.prodCongr (Equiv.refl _) (Equiv.neg _)
  let e2 : (Plaquette4 × ZMod 9) ≃ (Plaquette4 × ZMod 9) :=
    Equiv.prodCongr complPlaquette4Equiv (Equiv.neg _)
  have hZX : toric4ZMod9.hZ.submatrix e1 e2 = toric4ZMod9.hX := toric4ZMod9_hZ_submatrix_eq_hX
  have hXZ : toric4ZMod9.hX.submatrix e1 e2 = toric4ZMod9.hZ := by
    ext ⟨lam, x⟩ ⟨p, y⟩
    have h := congrFun (congrFun hZX (e1 (lam, x))) (e2 (p, y))
    simp only [Matrix.submatrix_apply, e1, e2, Equiv.prodCongr_apply, Equiv.refl_apply,
      Equiv.neg_apply, Prod.map_apply, neg_neg, complPlaquette4Equiv_apply,
      complPlaquette4_involutive p] at h ⊢
    exact h.symm
  rw [xDistENat_eq_of_submatrix equivCheck9 equivCheck9 equivQubit9
      quotientToricCode4D_hX_submatrix quotientToricCode4D_hZ_submatrix,
    xDistENat_eq_zDistENat_swap, zDistENat_eq_of_submatrix e1 e1 e2 hXZ hZX,
    toric4ZMod9_zDistENat]

/-- Exact CSS distance of `quotientToricCode4D` in `ℕ∞` (`6`). -/
theorem distENat_quotientToricCode4D : quotientToricCode4D.distENat = 6 := by
  rw [QuantumCoding.CSSCode.distENat_def, xDistENat_quotientToricCode4D,
    zDistENat_quotientToricCode4D, min_self]

/-- Exact CSS distance of `quotientToricCode4D` in `ℕ` (`6`). -/
theorem dist_quotientToricCode4D : quotientToricCode4D.dist = 6 := by
  have h := QuantumCoding.CSSCode.distENat_eq_coe_dist_of_logicalDim_pos
    (by rw [logicalDim_quotientToricCode4D]; decide)
  rw [distENat_quotientToricCode4D] at h; exact Nat.cast_inj.mp h.symm

/-- `quotientToricCode4D` has CSS distance at least `3` (single-qubit error correction). -/
theorem three_le_dist_quotientToricCode4D : 3 ≤ quotientToricCode4D.dist := by
  rw [dist_quotientToricCode4D]; decide

/-- Exact `Z`-distance of `quotientToricCode4DFin` in `ℕ∞` (`6`). -/
theorem zDistENat_quotientToricCode4DFin : quotientToricCode4DFin.zDistENat = 6 := by
  rw [zDistENat_eq_of_submatrix (Equiv.refl _) (Equiv.refl _) qubitEquiv54
    (by rw [quotientToricCode4DFin_def]; rfl) (by rw [quotientToricCode4DFin_def]; rfl),
    zDistENat_quotientToricCode4D]

/-- Exact `X`-distance of `quotientToricCode4DFin` in `ℕ∞` (`6`). -/
theorem xDistENat_quotientToricCode4DFin : quotientToricCode4DFin.xDistENat = 6 := by
  rw [xDistENat_eq_of_submatrix (Equiv.refl _) (Equiv.refl _) qubitEquiv54
    (by rw [quotientToricCode4DFin_def]; rfl) (by rw [quotientToricCode4DFin_def]; rfl),
    xDistENat_quotientToricCode4D]

/-- Exact CSS distance of `quotientToricCode4DFin` in `ℕ∞` (`6`). -/
theorem distENat_quotientToricCode4DFin : quotientToricCode4DFin.distENat = 6 := by
  rw [QuantumCoding.CSSCode.distENat_def, xDistENat_quotientToricCode4DFin,
    zDistENat_quotientToricCode4DFin, min_self]

/-- Exact CSS distance of `quotientToricCode4DFin` in `ℕ` (`6`). -/
theorem dist_quotientToricCode4DFin : quotientToricCode4DFin.dist = 6 := by
  have h := QuantumCoding.CSSCode.distENat_eq_coe_dist_of_logicalDim_pos
    (by rw [logicalDim_quotientToricCode4DFin]; decide)
  rw [distENat_quotientToricCode4DFin] at h; exact Nat.cast_inj.mp h.symm

end MainDistances

end Papers.arxiv_2307_06241

end
