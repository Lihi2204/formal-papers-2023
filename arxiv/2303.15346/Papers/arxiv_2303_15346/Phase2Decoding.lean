module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Davies, "Optimal Message-Passing with
   Noisy Beeps", arXiv:2303.15346, https://arxiv.org/abs/2303.15346. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15346.Phase1Decoding
public import CslibFrontier.Foundations.Data.Code.NearestDecoding
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase 2 Decoding Analysis (Lemma `lem:decode`)

This module formalizes Phase 2 message decoding (Lemma `lem:decode`, `main.tex:378`) of
Algorithm `alg:beepsim` from Peter Davies, *"Optimal Message-Passing with Noisy Beeps"*
(`arXiv:2303.15346`).

## Main definitions

* `phase2Noiseless`, `phase2Decode`, `phase2DecodeStrictNeighbors`: Phase 2 noiseless string $y_v$
  and nearest-codeword decoding of neighbor messages (`main.tex:385`).
* `fullRoundJointPMF`: joint distribution of `(r, η1, η2)` across both phases of a simulated round.

## Main results

* `phase2_noise_fail_prob_le`: Phase 2 conditional noise-failure bound
  $n^{\gamma + 2 - 2 c_\varepsilon \gamma}$.
* `lem_decode`: Lemma `lem:decode` (`main.tex:378`) — with probability at least
  $1 - n^{\gamma + 6 - c_\varepsilon \gamma}$, every node $v$ decodes the exact multiset of
  messages from all its neighbors.
-/

public section

namespace Papers.arxiv_2303_15346

open Cslib Cslib.BitString Finset
open scoped BigOperators unitInterval

/-- Noiseless string `y_v = ⋁_{w ∈ N[v]} CD(r_w, m_w)` heard by node `v` in Phase 2
(`main.tex:385`). -/
def phase2Noiseless {V : Type*} [Fintype V] [DecidableEq V] {aC aD bC L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (r : V → BitString aC) (m : V → BitString aD) (v : V) : BitString bC :=
  superimpose (fun u ↦ combinedCode C D (r u) (m u)) (closedNeighborFinset G v)

theorem phase2Noiseless_eq_noiselessHeard {V : Type*} [Fintype V] [DecidableEq V] {aC aD bC L : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : BitString aC → BitString bC) (D : BitString aD → BitString L)
    (r : V → BitString aC) (m : V → BitString aD) (v : V) (j : Fin bC) :
    phase2Noiseless G C D r m v j =
      noiselessHeard G (fun u ↦ combinedCode C D (r u) (m u) j) v := by
  apply Bool.eq_iff_iff.mpr
  rw [phase2Noiseless, superimpose_apply_eq_true, noiselessHeard_eq_true_iff]
  constructor
  · rintro ⟨u, hu, huj⟩
    rcases (mem_closedNeighborFinset G).mp hu with rfl | hadj
    · exact Or.inl huj
    · exact Or.inr ⟨u, hadj, huj⟩
  · rintro (hv | ⟨u, hadj, hu⟩)
    · exact ⟨v, (mem_closedNeighborFinset G).mpr (Or.inl rfl), hv⟩
    · exact ⟨u, (mem_closedNeighborFinset G).mpr (Or.inr hadj), hu⟩

/-- Multiset of messages decoded by `v` in Phase 2 for all codewords in `Rtilde`
(`main.tex:385`). -/
def phase2Decode {aC aD bC L : ℕ} (C : BitString aC → BitString bC)
    (dec : BitString L → BitString aD) (Rtilde : Finset (BitString aC))
    (yTilde : BitString bC) : Multiset (BitString aD) :=
  Rtilde.val.map fun s ↦ dec (extractAtOnes (C s) yTilde L)

/-- Multiset of messages decoded by `v` for strict neighbors `N(v)` by removing `v`'s own random
string `rSelf` from `Rtilde`. -/
def phase2DecodeStrictNeighbors {aC aD bC L : ℕ} (C : BitString aC → BitString bC)
    (dec : BitString L → BitString aD) (Rtilde : Finset (BitString aC))
    (rSelf : BitString aC) (yTilde : BitString bC) : Multiset (BitString aD) :=
  (Rtilde.erase rSelf).val.map fun s ↦ dec (extractAtOnes (C s) yTilde L)


/-! ### Lemma `lem:decode` (`main.tex:378`) -/

section Phase2Decode

/-- Joint distribution of `(r, η1, η2)` for one full simulated round (`alg:beepsim`). -/
noncomputable def fullRoundJointPMF (V : Type*) [Fintype V] (aC bC : ℕ) (ε : I) :
    PMF (((V → BitString aC) × (V → BitString bC)) × (V → BitString bC)) :=
  (phase1JointPMF V aC bC ε).bind fun p ↦
    (Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε).map (p, ·)

theorem fullRoundJointPMF_apply (V : Type*) [Fintype V] [DecidableEq V] (aC bC : ℕ) (ε : I)
    (r : V → BitString aC) (η1 η2 : V → BitString bC) :
    fullRoundJointPMF V aC bC ε ((r, η1), η2) =
      Cslib.Probability.PMF.uniformOfFintype (V → BitString aC) r *
        (Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε) η1 *
        (Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε) η2 := by
  simp only [fullRoundJointPMF, PMF.bind_apply, PMF.map_apply]
  rw [tsum_eq_single (r, η1)]
  · rw [phase1JointPMF_apply, tsum_eq_single η2]
    · simp
    · intro η' hη'
      simp [Ne.symm hη']
  · intro p' hp'
    simp [Ne.symm hp']

private theorem bsc_phase2_correct_msg_err_le {aC L cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε) (hL : L = cε * aC)
    (dm y : BitString L) (hd : hammingDist dm y ≤ 5 * aC) :
    ((bscNoise (ι := Fin L) ε).toOuterMeasure {η : BitString L |
      (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) ≤ (hammingDist dm (y + η) : ℝ)}).toReal ≤
        (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
  classical
  have h12 : 0 < 1 - 2 * (ε : ℝ) := by linarith
  have hc_div : 144 / (1 - 2 * (ε : ℝ)) ^ 2 ≤ (cε : ℝ) := le_cEpsThreshold_div hcε
  have hc_sq : 144 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos h12)] at hc_div
  let score : Fin L → Bool → ℝ := fun i b ↦ if dm i ≠ xor (y i) b then 1 else 0
  have hscore : ∀ i b, b ∈ (Cslib.Probability.PMF.coin ε).support →
    score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean : ∑ i : Fin L, ∑ b : Bool,
      ((Cslib.Probability.PMF.coin ε) b).toReal * score i b =
        (ε : ℝ) * (L : ℝ) + (1 - 2 * (ε : ℝ)) * (hammingDist dm y : ℝ) := by
    have hterm : ∀ i : Fin L, ∑ b : Bool,
        ((Cslib.Probability.PMF.coin ε) b).toReal * score i b =
          (ε : ℝ) + (1 - 2 * (ε : ℝ)) * (if dm i ≠ y i then (1 : ℝ) else 0) := by
      intro i
      rw [Fintype.sum_bool]
      cases hdm : dm i <;> cases hy : y i <;>
        simp [score, hdm, hy, Cslib.Probability.PMF.coin_apply_toReal] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
    rw [hammingDist, mul_comm (L : ℝ) (ε : ℝ)]
  have hmean_le : ∑ i : Fin L, ∑ b : Bool,
      ((Cslib.Probability.PMF.coin ε) b).toReal * score i b +
        (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12) ≤
      (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) := by
    have hLR : (L : ℝ) = (cε : ℝ) * (aC : ℝ) := by rw [hL, Nat.cast_mul]
    rw [hmean, Fintype.card_fin, hLR]
    have hdR : (hammingDist dm y : ℝ) ≤ 5 * (aC : ℝ) := by exact_mod_cast hd
    have h12_le1 : 1 - 2 * (ε : ℝ) ≤ 1 := by linarith [ε.2.1]
    have hc60 : 60 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) := by
      have hsq_le : (1 - 2 * (ε : ℝ)) ^ 2 ≤ 1 - 2 * (ε : ℝ) := by nlinarith
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) aC]
  have hsub : {η : BitString L | (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) ≤ (hammingDist dm (y + η) : ℝ)} ⊆
      {η : BitString L |
        (∑ i : Fin L, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal * score i b) +
          (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12) ≤
        ∑ i : Fin L, score i (η i)} := by
    intro η hη
    simp only [Set.mem_ofPred_eq] at hη ⊢
    have hsum_eq : ∑ i : Fin L, score i (η i) = (hammingDist dm (y + η) : ℝ) := by
      simp only [score, Finset.sum_boole, hammingDist]
      rfl
    rw [hsum_eq]
    exact hmean_le.trans hη
  have hhoeff := Cslib.Probability.PMF.pi_sum_ge_mean_add_card_mul
    (p := fun _ : Fin L ↦ Cslib.Probability.PMF.coin ε) score hscore
    (γ := (1 - 2 * (ε : ℝ)) / 12) (by linarith)
  calc ((bscNoise (ι := Fin L) ε).toOuterMeasure _).toReal
      ≤ ((bscNoise (ι := Fin L) ε).toOuterMeasure _).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((bscNoise ε).toOuterMeasure.mono hsub)
    _ ≤ Real.exp (-2 * (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12) ^ 2) := by
        rw [bscNoise_eq_pi]
        exact hhoeff
    _ ≤ Real.exp (-(2 * (aC : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Fintype.card_fin, hL, Nat.cast_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) aC]
    _ ≤ (2 : ℝ) ^ (-(2 * aC : ℤ)) := exp_neg_two_mul_le_two_zpow

private theorem bsc_phase2_wrong_msg_err_le {aC L cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε) (hL : L = cε * aC)
    (dm' y : BitString L) (hd' : (L : ℝ) / 3 - 5 * (aC : ℝ) ≤ (hammingDist dm' y : ℝ)) :
    ((bscNoise (ι := Fin L) ε).toOuterMeasure {η : BitString L |
      (hammingDist dm' (y + η) : ℝ) ≤ (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ)}).toReal ≤
        (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
  classical
  have h12 : 0 < 1 - 2 * (ε : ℝ) := by linarith
  have hc_div : 144 / (1 - 2 * (ε : ℝ)) ^ 2 ≤ (cε : ℝ) := le_cEpsThreshold_div hcε
  have hc_sq : 144 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos h12)] at hc_div
  let score : Fin L → Bool → ℝ := fun i b ↦ if dm' i ≠ xor (y i) b then 1 else 0
  have hscore : ∀ i b, b ∈ (Cslib.Probability.PMF.coin ε).support →
    score i b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i b _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean : ∑ i : Fin L, ∑ b : Bool,
      ((Cslib.Probability.PMF.coin ε) b).toReal * score i b =
        (ε : ℝ) * (L : ℝ) + (1 - 2 * (ε : ℝ)) * (hammingDist dm' y : ℝ) := by
    have hterm : ∀ i : Fin L, ∑ b : Bool,
        ((Cslib.Probability.PMF.coin ε) b).toReal * score i b =
          (ε : ℝ) + (1 - 2 * (ε : ℝ)) * (if dm' i ≠ y i then (1 : ℝ) else 0) := by
      intro i
      rw [Fintype.sum_bool]
      cases hdm : dm' i <;> cases hy : y i <;>
        simp [score, hdm, hy, Cslib.Probability.PMF.coin_apply_toReal] <;> ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole]
    rw [hammingDist, mul_comm (L : ℝ) (ε : ℝ)]
  have hmean_ge : (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) ≤
      (∑ i : Fin L, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal * score i b) -
        (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12) := by
    rw [hmean, Fintype.card_fin]
    have h1 : (ε : ℝ) * (L : ℝ) + (1 - 2 * (ε : ℝ)) * ((L : ℝ) / 3 - 5 * (aC : ℝ)) ≤
        (ε : ℝ) * (L : ℝ) + (1 - 2 * (ε : ℝ)) * (hammingDist dm' y : ℝ) := by
      gcongr
    have hLR : (L : ℝ) = (cε : ℝ) * (aC : ℝ) := by rw [hL, Nat.cast_mul]
    rw [hLR] at h1 ⊢
    have h12_le1 : 1 - 2 * (ε : ℝ) ≤ 1 := by linarith [ε.2.1]
    have hc60 : 60 ≤ (cε : ℝ) * (1 - 2 * (ε : ℝ)) := by
      have hsq_le : (1 - 2 * (ε : ℝ)) ^ 2 ≤ 1 - 2 * (ε : ℝ) := by nlinarith
      nlinarith
    nlinarith [Nat.cast_nonneg (α := ℝ) aC]
  have hsub : {η : BitString L | (hammingDist dm' (y + η) : ℝ) ≤ (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ)} ⊆
      {η : BitString L |
        ∑ i : Fin L, score i (η i) ≤
          (∑ i : Fin L, ∑ b : Bool, ((Cslib.Probability.PMF.coin ε) b).toReal * score i b) -
            (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12)} := by
    intro η hη
    simp only [Set.mem_ofPred_eq] at hη ⊢
    have hsum_eq : ∑ i : Fin L, score i (η i) = (hammingDist dm' (y + η) : ℝ) := by
      simp only [score, Finset.sum_boole, hammingDist]
      rfl
    rw [hsum_eq]
    exact hη.trans hmean_ge
  have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul
    (p := fun _ : Fin L ↦ Cslib.Probability.PMF.coin ε) score hscore
    (γ := (1 - 2 * (ε : ℝ)) / 12) (by linarith)
  calc ((bscNoise (ι := Fin L) ε).toOuterMeasure _).toReal
      ≤ ((bscNoise (ι := Fin L) ε).toOuterMeasure _).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          ((bscNoise ε).toOuterMeasure.mono hsub)
    _ ≤ Real.exp (-2 * (Fintype.card (Fin L) : ℝ) * ((1 - 2 * (ε : ℝ)) / 12) ^ 2) := by
        rw [bscNoise_eq_pi]
        exact hhoeff
    _ ≤ Real.exp (-(2 * (aC : ℝ))) := by
        apply Real.exp_le_exp.mpr
        rw [Fintype.card_fin, hL, Nat.cast_mul]
        nlinarith [Nat.cast_nonneg (α := ℝ) aC]
    _ ≤ (2 : ℝ) ^ (-(2 * aC : ℤ)) := exp_neg_two_mul_le_two_zpow

/-- Conditioned on `GoodNotIntersect G C r`, Phase 2 nearest-codeword decoding recovers every
`m_w` (`w ∈ N[v]`) simultaneously across all nodes `v` with noise-failure probability at most
`n ^ (γ + 2 - 2 c_ε γ)`. -/
theorem phase2_noise_fail_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ γ cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hn : 1 ≤ Fintype.card V) (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (C : BitString (cε * γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hC : IsBeepCode (cε * γ * Nat.clog 2 (Fintype.card V)) (Δ + 1) (1 / (cε : ℝ))
      (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) C)
    (D : BitString (γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hD : IsDistanceCode (γ * Nat.clog 2 (Fintype.card V)) (1 / 3 : ℝ)
      (cε * (cε * γ * Nat.clog 2 (Fintype.card V))) D)
    (dec : BitString (cε * (cε * γ * Nat.clog 2 (Fintype.card V))) →
      BitString (γ * Nat.clog 2 (Fintype.card V)))
    (hdec : IsNearestDecoder D dec)
    (r : V → BitString (cε * γ * Nat.clog 2 (Fintype.card V)))
    (hr : GoodNotIntersect G C r)
    (m : V → BitString (γ * Nat.clog 2 (Fintype.card V))) :
    ((Cslib.Probability.PMF.pi fun _ : V ↦
        bscNoise (ι := Fin (cε ^ 2 * (Δ +
          1) * (cε * γ * Nat.clog 2 (Fintype.card V)))) ε).toOuterMeasure
      {η2 | ¬ ∀ v : V, ∀ w ∈ closedNeighborFinset G v,
        dec (extractAtOnes (C (r w)) (phase2Noiseless G C D r m v + η2 v)
          (cε * (cε * γ * Nat.clog 2 (Fintype.card V)))) = m w}).toReal ≤
        (Fintype.card V : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let aD := γ * ℓ
  let aC := cε * γ * ℓ
  let L := cε * aC
  let bC := cε ^ 2 * (Δ + 1) * aC
  have hcε_pos : 0 < cε := lt_of_lt_of_le (cEpsThreshold_pos _) hcε
  have hwt : ∀ s : BitString aC, weight (C s) = L := by
    intro s
    have h1 := hC.weight_eq s
    have h2 : (1 / (cε : ℝ)) * (bC : ℝ) / ((Δ + 1 : ℕ) : ℝ) = (L : ℝ) := by
      have hc0 : (cε : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcε_pos.ne'
      have hk0 : ((Δ + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [bC, L, Nat.cast_mul, Nat.cast_pow]
      field_simp
    rw [h2] at h1
    exact_mod_cast h1
  let μN := Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε
  let pairs : Finset (V × V) := Finset.univ.filter fun p ↦ p.2 ∈ closedNeighborFinset G p.1
  let BadVW (v w : V) : Set (V → BitString bC) :=
    {η2 | dec (extractAtOnes (C (r w)) (phase2Noiseless G C D r m v + η2 v) L) ≠ m w}
  have hpair_le : ∀ p ∈ pairs,
      (μN.toOuterMeasure (BadVW p.1 p.2)).toReal ≤
        (2 : ℝ) ^ ((aD : ℤ) - 2 * (aC : ℤ)) := by
    intro ⟨v, w⟩ hp
    have hw : w ∈ closedNeighborFinset G v := (Finset.mem_filter.mp hp).2
    let y := extractAtOnes (C (r w)) (phase2Noiseless G C D r m v) L
    -- Bound noiseless interference `hammingDist (D (m w)) y ≤ 5 * aC`.
    have hd_le : hammingDist (D (m w)) y ≤ 5 * aC := by
      let other := superimpose (fun u ↦ combinedCode C D (r u) (m u))
        ((closedNeighborFinset G v).erase w)
      let otherBeep := superimpose C (((closedNeighborFinset G v).image r).erase (r w))
      have hsplit : phase2Noiseless G C D r m v = bitOr (combinedCode C D (r w) (m w)) other := by
        funext j
        apply Bool.eq_iff_iff.mpr
        simp only [phase2Noiseless, bitOr_apply, Bool.or_eq_true, other, superimpose_apply_eq_true,
          Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, hxj⟩
          by_cases hxw : x = w
          · subst hxw; exact Or.inl hxj
          · exact Or.inr ⟨x, ⟨hxw, hx⟩, hxj⟩
        · rintro (h | ⟨x, ⟨_, hx⟩, hxj⟩)
          · exact ⟨w, hw, h⟩
          · exact ⟨x, hx, hxj⟩
      have hle_beep : ∀ j, other j = true → otherBeep j = true := by
        intro j hj
        obtain ⟨u, hu, huj⟩ := (superimpose_apply_eq_true _ _ _).mp hj
        have hmem_erase : r u ∈ ((closedNeighborFinset G v).image r).erase (r w) := by
          rw [← Finset.image_erase hr.injective]
          exact Finset.mem_image_of_mem r hu
        exact (superimpose_apply_eq_true _ _ _).mpr
          ⟨r u, hmem_erase, beep_eq_true_of_combinedCode_eq_true C D (r u) (m u) huj⟩
      have hdist_le := hammingDist_extractAtOnes_le_weight_bitAnd C D (r w) (m w) (hwt (r w))
        other otherBeep hle_beep
      rw [← hsplit] at hdist_le
      have hni := hr.not_dIntersects v (r w)
      simp only [dIntersects_iff, not_le] at hni
      have hni_nat : weight (bitAnd (C (r w)) otherBeep) ≤ 5 * aC := by
        have hlt : weight (bitAnd (C (r w)) otherBeep) < 5 * aC := by exact_mod_cast hni
        exact hlt.le
      exact hdist_le.trans hni_nat
    -- Project noise `η2` to the `L` coordinates of `onesFinset (C (r w))`.
    let emb : Fin L ↪ Fin bC :=
      ((onesFinset (C (r w))).orderEmbOfFin ((card_onesFinset _).trans (hwt (r w)))).toEmbedding
    have hextract_add : ∀ η : BitString bC,
        extractAtOnes (C (r w)) (phase2Noiseless G C D r m v + η) L = y + (fun i ↦ η (emb i)) := by
      intro η
      funext i
      have hpos : nthOnePos (C (r w)) i = some (emb i) := by
        rw [nthOnePos_eq_some_iff]
        refine ⟨(card_onesFinset _).symm ▸ (hwt (r w)).symm ▸ i.isLt, rfl⟩
      rw [extractAtOnes_apply_of_nthOnePos hpos]
      change xor (phase2Noiseless G C D r m v (emb i)) (η (emb i)) =
        xor (extractAtOnes (C (r w)) (phase2Noiseless G C D r m v) L i) (η (emb i))
      rw [extractAtOnes_apply_of_nthOnePos hpos]
    have hmap : μN.map (fun η2 i ↦ η2 v (emb i)) = bscNoise (ι := Fin L) ε := by
      have hcomp : (fun η2 : V → BitString bC ↦ fun i : Fin L ↦ η2 v (emb i)) =
          (fun η : BitString bC ↦ fun i : Fin L ↦ η (emb i)) ∘ (fun η2 : V → BitString bC ↦ η2 v) :=
        rfl
      rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.pi_map_eval _ v,
        bscNoise_map_comp_embedding ε emb]
    -- If `dec (y + ζ) ≠ m w`, then either `d_H(D(m w), y + ζ) ≥ T` or some `m' ≠ m w` has `≤ T`.
    let BadMsg (m' : BitString aD) : Set (BitString L) :=
      if m' = m w then {ζ | (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) ≤ (hammingDist (D (m w)) (y + ζ) : ℝ)}
      else {ζ | (hammingDist (D m') (y + ζ) : ℝ) ≤ (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ)}
    have hsub_msg : BadVW v w ⊆
        (fun η2 i ↦ η2 v (emb i)) ⁻¹' (⋃ m' ∈ (Finset.univ : Finset (BitString aD)),
          BadMsg m') := by
      intro η2 hη2
      simp only [BadVW, Set.mem_ofPred_eq, hextract_add] at hη2
      refine Set.mem_preimage.mpr ?_
      set ζ : BitString L := fun i ↦ η2 v (emb i)
      by_cases hmw : (1 + 4 * (ε : ℝ)) / 6 * (L : ℝ) ≤ (hammingDist (D (m w)) (y + ζ) : ℝ)
      · exact Set.mem_biUnion (Finset.mem_univ (m w)) (by simp [BadMsg, hmw])
      · push Not at hmw
        refine Set.mem_biUnion (Finset.mem_univ (dec (y + ζ))) ?_
        simp only [BadMsg, ite_eq_right hη2, Set.mem_ofPred_eq]
        have hnear : (hammingDist (D (dec (y + ζ))) (y + ζ) : ℝ) ≤
            (hammingDist (D (m w)) (y + ζ) : ℝ) := by exact_mod_cast hdec (y + ζ) (m w)
        linarith
    calc (μN.toOuterMeasure (BadVW v w)).toReal
        ≤ (μN.toOuterMeasure ((fun η2 i ↦ η2 v (emb i)) ⁻¹'
            (⋃ m' ∈ (Finset.univ : Finset (BitString aD)), BadMsg m'))).toReal :=
          ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
            (μN.toOuterMeasure.mono hsub_msg)
      _ = ((bscNoise (ι := Fin L) ε).toOuterMeasure
            (⋃ m' ∈ (Finset.univ : Finset (BitString aD)), BadMsg m')).toReal := by
          rw [← PMF.toOuterMeasure_map_apply, hmap]
      _ ≤ ∑ m' : BitString aD, ((bscNoise (ι := Fin L) ε).toOuterMeasure (BadMsg m')).toReal :=
          Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ _ _
      _ ≤ ∑ _m' : BitString aD, (2 : ℝ) ^ (-(2 * aC : ℤ)) := by
          refine Finset.sum_le_sum fun m' _ ↦ ?_
          by_cases hm' : m' = m w
          · simp only [BadMsg, hm', ↓reduceIte]
            exact bsc_phase2_correct_msg_err_le hε hcε rfl (D (m w)) y hd_le
          · simp only [BadMsg, ite_eq_right hm']
            have htri : hammingDist (D m') (D (m w)) ≤
                hammingDist (D m') y + hammingDist y (D (m w)) :=
              hammingDist_triangle (D m') y (D (m w))
            rw [hammingDist_comm y (D (m w))] at htri
            have hdist_code := hD.le_hammingDist hm'
            have htriR : (hammingDist (D m') (D (m w)) : ℝ) ≤
                (hammingDist (D m') y : ℝ) + (hammingDist (D (m w)) y : ℝ) := by
              exact_mod_cast htri
            have hdR : (hammingDist (D (m w)) y : ℝ) ≤ 5 * (aC : ℝ) := by exact_mod_cast hd_le
            have hd' : (L : ℝ) / 3 - 5 * (aC : ℝ) ≤ (hammingDist (D m') y : ℝ) := by linarith
            exact bsc_phase2_wrong_msg_err_le hε hcε rfl (D m') y hd'
      _ = (2 : ℝ) ^ ((aD : ℤ) - 2 * (aC : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Cslib.BitString.card, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
            ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  have hsub : {η2 | ¬ ∀ v : V, ∀ w ∈ closedNeighborFinset G v,
        dec (extractAtOnes (C (r w)) (phase2Noiseless G C D r m v + η2 v) L) = m w} ⊆
      ⋃ p ∈ pairs, BadVW p.1 p.2 := by
    intro η2 hη2
    simp only [Set.mem_ofPred_eq, not_forall] at hη2
    obtain ⟨v, w, hw, hne⟩ := hη2
    exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ (v, w), hw⟩) hne
  calc (μN.toOuterMeasure _).toReal
      ≤ (μN.toOuterMeasure (⋃ p ∈ pairs, BadVW p.1 p.2)).toReal :=
        ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μN.toOuterMeasure.mono hsub)
    _ ≤ ∑ p ∈ pairs, (μN.toOuterMeasure (BadVW p.1 p.2)).toReal :=
        Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le μN _ _
    _ ≤ ∑ _p ∈ pairs, (2 : ℝ) ^ ((aD : ℤ) - 2 * (aC : ℤ)) :=
        Finset.sum_le_sum hpair_le
    _ = (pairs.card : ℝ) * (2 : ℝ) ^ ((aD : ℤ) - 2 * (aC : ℤ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ) ^ ((γ : ℤ) - 2 * (cε * γ : ℤ)) := by
        have hcard : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
          have h1 : pairs.card ≤ n ^ 2 :=
            (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (by rw [Finset.card_univ, Fintype.card_prod, sq])
          exact_mod_cast h1
        have h2le : (2 : ℝ) ^ ((aD : ℤ) - 2 * (aC : ℤ)) ≤
            (n : ℝ) ^ ((γ : ℤ) - 2 * (cε * γ : ℤ)) := by
          have h108 : 108 ≤ cε := (le_cEpsThreshold_108 _).trans hcε
          have hdiff : (aD : ℤ) - 2 * (aC : ℤ) = -(((2 * cε - 1) * γ : ℕ) * ℓ : ℤ) := by
            simp only [aD, aC]
            have hsub_nat : 2 * cε - 1 + 1 = 2 * cε := by omega
            have hcast : ((2 * cε - 1 : ℕ) : ℤ) = 2 * (cε : ℤ) - 1 := by omega
            push_cast [hcast]
            ring
          have hdiff2 : (γ : ℤ) - 2 * (cε * γ : ℤ) = -(((2 * cε - 1) * γ : ℕ) : ℤ) := by
            have hcast : ((2 * cε - 1 : ℕ) : ℤ) = 2 * (cε : ℤ) - 1 := by omega
            push_cast [hcast]
            ring
          rw [hdiff, hdiff2]
          exact two_zpow_neg_mul_le_nat_zpow hn (Nat.le_pow_clog (by omega) n)
        exact mul_le_mul hcard h2le (by positivity) (by positivity)
    _ = (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℤ) by norm_cast, ← zpow_add₀ hn0]
        congr 1
        omega

/-- **Lemma `lem:decode`** (`main.tex:378`): for `cε ≥ cEpsThreshold ε`, with probability at least
`1 - n^(γ + 6 - c_ε γ)`, every node `v` decodes the exact multiset of messages from its inclusive
neighborhood `N[v]` AND from its strict neighborhood `N(v)`. -/
theorem lem_decode {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {Δ γ cε : ℕ} {ε : I} (hε : (ε : ℝ) < 1 / 2)
    (hΔ : ∀ v, G.degree v ≤ Δ) (hn : 1 ≤ Fintype.card V) (hΔn : Δ + 1 ≤ Fintype.card V)
    (hcε : cEpsThreshold (ε : ℝ) ≤ cε)
    (C : BitString (cε * γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hC : IsBeepCode (cε * γ * Nat.clog 2 (Fintype.card V)) (Δ + 1) (1 / (cε : ℝ))
      (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) C)
    (D : BitString (γ * Nat.clog 2 (Fintype.card V)) →
      BitString (cε * (cε * γ * Nat.clog 2 (Fintype.card V))))
    (hD : IsDistanceCode (γ * Nat.clog 2 (Fintype.card V)) (1 / 3 : ℝ)
      (cε * (cε * γ * Nat.clog 2 (Fintype.card V))) D)
    (dec : BitString (cε * (cε * γ * Nat.clog 2 (Fintype.card V))) →
      BitString (γ * Nat.clog 2 (Fintype.card V)))
    (hdec : IsNearestDecoder D dec)
    (m : V → BitString (γ * Nat.clog 2 (Fintype.card V))) :
    1 - (Fintype.card V : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) ≤
      ((fullRoundJointPMF V (cε * γ * Nat.clog 2 (Fintype.card V))
          (cε ^ 2 * (Δ + 1) * (cε * γ * Nat.clog 2 (Fintype.card V))) ε).toOuterMeasure
        {q | ∀ v : V,
          let Rtilde := phase1Decode C (ε : ℝ) (cε * (cε * γ * Nat.clog 2 (Fintype.card V)))
            (phase1Noiseless G C q.1.1 v + q.1.2 v)
          let yTilde := phase2Noiseless G C D q.1.1 m v + q.2 v
          phase2Decode C dec Rtilde yTilde = (closedNeighborFinset G v).val.map m ∧
          phase2DecodeStrictNeighbors C dec Rtilde (q.1.1 v) yTilde =
            (G.neighborFinset v).val.map m}).toReal := by
  classical
  let n := Fintype.card V
  let ℓ := Nat.clog 2 n
  let aC := cε * γ * ℓ
  let bC := cε ^ 2 * (Δ + 1) * aC
  let L := cε * aC
  by_cases hn1 : n = 1
  · have h0 : 1 - (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) = 0 := by
      rw [hn1, Nat.cast_one, one_zpow, sub_self]
    rw [h0]
    exact ENNReal.toReal_nonneg
  have hn2 : 2 ≤ n := by omega
  let μ1 := phase1JointPMF V aC bC ε
  let μN2 := Cslib.Probability.PMF.pi fun _ : V ↦ bscNoise (ι := Fin bC) ε
  let E1 : Set ((V → BitString aC) × (V → BitString bC)) :=
    {p | GoodNotIntersect G C p.1 ∧ ∀ v : V,
      phase1Decode C (ε : ℝ) L (phase1Noiseless G C p.1 v + p.2 v) =
        (closedNeighborFinset G v).image p.1}
  let Efull : Set (((V → BitString aC) × (V → BitString bC)) × (V → BitString bC)) :=
    {q | ∀ v : V,
      let Rtilde := phase1Decode C (ε : ℝ) L (phase1Noiseless G C q.1.1 v + q.1.2 v)
      let yTilde := phase2Noiseless G C D q.1.1 m v + q.2 v
      phase2Decode C dec Rtilde yTilde = (closedNeighborFinset G v).val.map m ∧
      phase2DecodeStrictNeighbors C dec Rtilde (q.1.1 v) yTilde =
        (G.neighborFinset v).val.map m}
  have hgood_imp : ∀ p ∈ E1, ∀ η2 : V → BitString bC,
      (∀ v : V, ∀ w ∈ closedNeighborFinset G v,
        dec (extractAtOnes (C (p.1 w)) (phase2Noiseless G C D p.1 m v + η2 v) L) = m w) →
      (p, η2) ∈ Efull := by
    rintro ⟨r, η1⟩ ⟨hr, hR⟩ η2 hdec2 v
    dsimp only
    rw [hR v]
    have hmap_closed :
        ((closedNeighborFinset G v).image r).val.map
            (fun s ↦ dec (extractAtOnes (C s) (phase2Noiseless G C D r m v + η2 v) L)) =
          (closedNeighborFinset G v).val.map m := by
      rw [Finset.image_val_of_injOn hr.injective.injOn, Multiset.map_map]
      refine Multiset.map_congr rfl fun w hw ↦ hdec2 v w hw
    have hmap_strict :
        (((closedNeighborFinset G v).image r).erase (r v)).val.map
            (fun s ↦ dec (extractAtOnes (C s) (phase2Noiseless G C D r m v + η2 v) L)) =
          (G.neighborFinset v).val.map m := by
      rw [← Finset.image_erase hr.injective, erase_self_closedNeighborFinset,
        Finset.image_val_of_injOn hr.injective.injOn, Multiset.map_map]
      refine Multiset.map_congr rfl fun w hw ↦
        hdec2 v w ((mem_closedNeighborFinset G).mpr
          (Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))
    exact ⟨hmap_closed, hmap_strict⟩
  have hfail : ((fullRoundJointPMF V aC bC ε).toOuterMeasure Efullᶜ).toReal ≤
      (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
    have hbind : ((fullRoundJointPMF V aC bC ε).toOuterMeasure Efullᶜ).toReal =
        ∑ p, (μ1 p).toReal * (μN2.toOuterMeasure {η2 | (p, η2) ∈ Efullᶜ}).toReal := by
      rw [fullRoundJointPMF, PMF.toOuterMeasure_bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun p _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.toOuterMeasure_map_apply]
      congr 2
    rw [hbind]
    have hsplit : ∑ p, (μ1 p).toReal * (μN2.toOuterMeasure {η2 | (p, η2) ∈ Efullᶜ}).toReal ≤
        (μ1.toOuterMeasure E1ᶜ).toReal + (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) := by
      rw [Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite]
      have hsum1 : ∑ p, (μ1 p).toReal * (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) =
          (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) := by
        rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal μ1, one_mul]
      rw [← hsum1, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      by_cases hp : p ∈ E1
      · simp only [Set.mem_compl_iff, hp, not_true_eq_false, ↓reduceIte, mul_zero, zero_add]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hsub : {η2 | (p, η2) ∈ Efullᶜ} ⊆
            {η2 | ¬ ∀ v : V, ∀ w ∈ closedNeighborFinset G v,
              dec (extractAtOnes (C (p.1 w)) (phase2Noiseless G C D p.1 m v + η2 v) L) = m w} := by
          intro η2 hη2 hgood
          exact hη2 (hgood_imp p hp η2 hgood)
        exact (ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (μN2.toOuterMeasure.mono hsub)).trans
          (phase2_noise_fail_prob_le G hε hn hcε C hC D hD dec hdec p.1 hp.1 m)
      · have hnot : p ∈ E1ᶜ := hp
        simp only [hnot, ↓reduceIte, mul_one]
        have hle1 : (μN2.toOuterMeasure {η2 | (p, η2) ∈ Efullᶜ}).toReal ≤ 1 := by
          have := Cslib.Probability.PMF.toOuterMeasure_le_one μN2 {η2 | (p, η2) ∈ Efullᶜ}
          exact (ENNReal.toReal_mono ENNReal.one_ne_top this).trans_eq ENNReal.toReal_one
        have h1 : (μ1 p).toReal * (μN2.toOuterMeasure {η2 | (p, η2) ∈ Efullᶜ}).toReal ≤
            (μ1 p).toReal := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hle1 ENNReal.toReal_nonneg
        have h2 : 0 ≤ (μ1 p).toReal * (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) :=
          mul_nonneg ENNReal.toReal_nonneg (by positivity)
        linarith
    have hRdec := lem_Rdecode G hε hΔ hn hΔn hcε C hC
    have hcompl1 := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ1 E1
    have h1_fail : (μ1.toOuterMeasure E1ᶜ).toReal ≤ (n : ℝ) ^ (4 - (cε * γ : ℤ)) := by linarith
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have hpow_le : (n : ℝ) ^ (4 - (cε * γ : ℤ)) + (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) ≤
        (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hcg_nonneg : (0 : ℤ) ≤ (cε : ℤ) * (γ : ℤ) :=
        mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hterm1 : (n : ℝ) ^ (4 - (cε * γ : ℤ)) ≤ (n : ℝ) ^ ((γ : ℤ) + 4 - (cε * γ : ℤ)) :=
        zpow_le_zpow_right₀ hn1R (by omega)
      have hterm2 : (n : ℝ) ^ ((γ : ℤ) + 2 - 2 * (cε * γ : ℤ)) ≤
          (n : ℝ) ^ ((γ : ℤ) + 4 - (cε * γ : ℤ)) :=
        zpow_le_zpow_right₀ hn1R (by omega)
      have h2le : 2 * (n : ℝ) ^ ((γ : ℤ) + 4 - (cε * γ : ℤ)) ≤
          (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) := by
        have hsplit : (n : ℝ) ^ ((γ : ℤ) + 6 - (cε * γ : ℤ)) =
            (n : ℝ) ^ (2 : ℤ) * (n : ℝ) ^ ((γ : ℤ) + 4 - (cε * γ : ℤ)) := by
          rw [← zpow_add₀ hn0]
          congr 1
          omega
        rw [hsplit]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        have hsq : (2 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
        exact_mod_cast hsq
      linarith
    linarith
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (fullRoundJointPMF V aC bC ε) Efull
  linarith

end Phase2Decode

end Papers.arxiv_2303_15346
