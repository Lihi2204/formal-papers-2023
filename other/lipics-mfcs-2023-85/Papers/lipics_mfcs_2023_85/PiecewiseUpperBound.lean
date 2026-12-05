module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2023_85.Defs
import Papers.lipics_mfcs_2023_85.LowerBound
import Papers.lipics_mfcs_2023_85.CircuitBuilders
import CslibFrontier.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Data.BitString.Weight
import TauCeti.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1–4.2: Selective Neural Sets and Piecewise Upper-Bound Infrastructure

Formalizes Section 4.1 and Lemma 12 of Kei Uchizawa and Haruki Abe, "Exponential Lower Bounds for
Threshold Circuits of Sub-Linear Depth and Energy" (LIPIcs MFCS 2023,
`doi:10.4230/LIPIcs.MFCS.2023.85`):

* `thresholdCircuitOutput_const_of_hasIntWeightsLe_zero`: any depth-`≥ 1` zero-weight threshold
  circuit computes a constant function.
* **Theorem 11** (`theorem11_selectiveNeuralSet`): every `n`-variable Boolean function is
  selectively computable by a neural set of `2^n` pairwise distinct threshold gates of weight
  at most `1` (exact weight `1` for `1 ≤ n`).
* `buildLayeredPiecewiseCircuit`: core layered inhibition circuit builder turning `z` selective
  neural sets into a depth-`≤ d` (exact `d` when `d - 1 ≤ z` and every set is nonempty),
  energy-`≤ e` threshold circuit.
* **Lemma 12** (`lemma12_unconstrained_z_counterexample`, `lemma12_piecewise_circuit`,
  `lemma12_piecewise_circuit_of_dvd`): refutes the literal unconstrained-`z` statement on
  `CD_{1000}` (`z = 1000, e = 10, d = 2`) and proves the sharp repaired upper bound under
  `1 ≤ z ≤ (e - 1) * (d - 1)` with weight bound `2 * ((n + z - 1) / z) * w'`.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Zero-Weight Degeneracy -/

/-- Any integer-weight threshold circuit of depth at least `1` with all weights bounded by `0`
computes a constant function. -/
theorem thresholdCircuitOutput_const_of_hasIntWeightsLe_zero {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (hdepth : 1 ≤ c.depth) (hw : HasIntWeightsLe c.program 0) (a₁ b₁ a₂ b₂ : BitString n) :
    thresholdCircuitOutput c a₁ b₁ = thresholdCircuitOutput c a₂ b₂ := by
  have hout : ∃ g : Fin c.size, c.outputs 0 = .gate g := by
    cases h : c.outputs 0 with
    | input i =>
      have hd0 : c.depth = 0 := circuit_depth_eq_zero_of_output_eq_input c h
      omega
    | gate g => exact ⟨g, rfl⟩
  obtain ⟨g, hg⟩ := hout
  have hin0 : ∀ i : Fin (2 * n), WeightedThreshold.inputWeight c.program g i = 0 := fun i ↦ by
    obtain ⟨k, hk, heq⟩ := hw.inputWeight_int g i
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simpa [hk0] using heq
  have hgt0 : ∀ prior : Fin c.size, WeightedThreshold.gateWeight c.program g prior = 0 :=
    fun prior ↦ by
      obtain ⟨k, hk, heq⟩ := hw.gateWeight_int g prior
      have hk0 : k = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
      simpa [hk0] using heq
  have heval : ∀ a b : BitString n,
      thresholdCircuitOutput c a b = decide ((c.program.lines g).op.threshold ≤ 0) := by
    intro a b
    rw [thresholdCircuitOutput_eq_gate hg, WeightedThreshold.eval_gate_eq]
    simp [hin0, hgt0]
  rw [heval a₁ b₁, heval a₂ b₂]

/-! ### Section 4.1: Theorem 11 (Universal Selective Neural Set) -/

/-- Minterm threshold gate firing on the unique Boolean assignment `a`. -/
private def mintermGate {n : ℕ} (a : BitString n) : ThresholdGate n where
  weight i := if a i then 1 else -1
  threshold := (BitString.weight a : ℝ)

private theorem mintermGate_eval {n : ℕ} (a x : BitString n) :
    (mintermGate a).eval x = decide (x = a) := by
  rw [ThresholdGate.eval_eq, Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
  have hterm : ∀ i : Fin n,
      (((mintermGate a).weight i : ℝ) * (x i).toNat) ≤ ((a i).toNat : ℝ) := fun i ↦ by
    simp only [mintermGate]
    cases a i <;> cases x i <;> norm_num
  have hwt : (BitString.weight a : ℝ) = ∑ i : Fin n, ((a i).toNat : ℝ) := by
    rw [BitString.weight_eq_sum_toNat, Nat.cast_sum]
  constructor
  · intro hge
    funext i
    by_contra hne
    have hlt : (((mintermGate a).weight i : ℝ) * (x i).toNat) < ((a i).toNat : ℝ) := by
      simp only [mintermGate]
      cases ha : a i <;> cases hx : x i <;> simp_all
    have hsum_lt :
        ∑ j : Fin n, ((mintermGate a).weight j : ℝ) * (x j).toNat <
          ∑ j : Fin n, ((a j).toNat : ℝ) :=
      Finset.sum_lt_sum (fun j _ ↦ hterm j) ⟨i, Finset.mem_univ i, hlt⟩
    linarith [show (mintermGate a).threshold = (BitString.weight a : ℝ) from rfl]
  · intro hxa
    subst hxa
    have heq : ∀ i : Fin n,
        (((mintermGate x).weight i : ℝ) * (x i).toNat) = ((x i).toNat : ℝ) := fun i ↦ by
      simp only [mintermGate]
      cases x i <;> norm_num
    rw [show (mintermGate x).threshold = (BitString.weight x : ℝ) from rfl, hwt]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (heq i).symm)

private theorem mintermGate_maxWeight_le {n : ℕ} (a : BitString n) :
    (mintermGate a).maxWeight ≤ 1 := by
  rw [ThresholdGate.maxWeight_le_iff]
  intro i
  simp only [mintermGate]
  cases a i <;> decide

/-- **Theorem 11**: for every `n`-variable Boolean function `f`, there exists a selective neural
set `S` of `2 ^ n` pairwise distinct threshold gates with weight at most `1` (exact weight `1`
when `1 ≤ n`) that selectively computes `f`. -/
theorem theorem11_selectiveNeuralSet (n : ℕ) (f : BitString n → Bool) :
    ∃ S : NeuralSet n,
      S.size = 2 ^ n ∧
      S.maxWeight ≤ 1 ∧
      (1 ≤ n → S.maxWeight = 1) ∧
      Function.Injective S.gates ∧
      S.SelectivelyComputes f := by
  classical
  have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
  let e : BitString n ≃ Fin (2 ^ n) := Fintype.equivFinOfCardEq hcard
  let gates : Fin (2 ^ n) → ThresholdGate n := fun j ↦
    if f (e.symm j) = true then mintermGate (e.symm j)
    else { weight := fun _ ↦ 1, threshold := (n : ℝ) + 1 + (j.val : ℝ) }
  let S : NeuralSet n := ⟨2 ^ n, gates⟩
  have heval_gate : ∀ (j : Fin (2 ^ n)) (x : BitString n),
      (S.gates j).eval x = true ↔ f (e.symm j) = true ∧ x = e.symm j := by
    intro j x
    dsimp only [S, gates]
    split_ifs with hfj
    · rw [mintermGate_eval, decide_eq_true_iff]
      simp [hfj]
    · constructor
      · intro htrue
        rw [ThresholdGate.eval_eq, decide_eq_true_iff] at htrue
        have hle : ∑ i : Fin n, ((1 : ℤ) : ℝ) * ((x i).toNat : ℝ) ≤ (n : ℝ) := by
          calc ∑ i : Fin n, ((1 : ℤ) : ℝ) * ((x i).toNat : ℝ)
              ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by cases x i <;> norm_num
            _ = (n : ℝ) := by simp
        have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
        linarith
      · rintro ⟨h1, _⟩
        exact absurd h1 hfj
  have hcomp : S.SelectivelyComputes f := by
    rw [NeuralSet.selectivelyComputes_iff]
    intro x
    rw [NeuralSet.activeCount_eq]
    cases hfx : f x with
    | false =>
      have hemp : (Finset.univ.filter fun j : Fin (2 ^ n) ↦ (S.gates j).eval x = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ htrue
        obtain ⟨hfj, hxj⟩ := (heval_gate j x).mp htrue
        rw [← hxj, hfx] at hfj
        exact Bool.false_ne_true hfj
      change (Finset.univ.filter fun j : Fin (2 ^ n) ↦ (S.gates j).eval x = true).card = 0
      rw [hemp, Finset.card_empty]
    | true =>
      have hsing :
          (Finset.univ.filter fun j : Fin (2 ^ n) ↦ (S.gates j).eval x = true) = {e x} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, heval_gate]
        constructor
        · rintro ⟨_, hxj⟩
          exact (e.symm_apply_eq).mp hxj.symm
        · intro hj
          subst hj
          simp [hfx]
      change (Finset.univ.filter fun j : Fin (2 ^ n) ↦ (S.gates j).eval x = true).card = 1
      rw [hsing, Finset.card_singleton]
  have hw_le : S.maxWeight ≤ 1 := by
    rw [NeuralSet.maxWeight_le_iff]
    intro j
    dsimp only [S, gates]
    split_ifs
    · exact mintermGate_maxWeight_le (e.symm j)
    · rw [ThresholdGate.maxWeight_le_iff]; intro _; simp
  have hw_eq : 1 ≤ n → S.maxWeight = 1 := by
    intro hn
    apply le_antisymm hw_le
    by_contra hlt
    have h0 : S.maxWeight ≤ 0 := by omega
    let j0 : Fin (2 ^ n) := ⟨0, by positivity⟩
    let i0 : Fin n := ⟨0, hn⟩
    have hle0 := (ThresholdGate.maxWeight_le_iff.mp
      ((NeuralSet.maxWeight_le_iff.mp h0) j0)) i0
    dsimp only [S, gates] at hle0
    split_ifs at hle0
    · dsimp only [mintermGate] at hle0
      simp only [Nat.le_zero, Int.natAbs_eq_zero] at hle0
      by_cases hb : e.symm j0 i0 = true <;> simp [hb] at hle0
    · simp at hle0
  have hinj : Function.Injective S.gates := by
    intro j₁ j₂ hEq
    have hthr := congrArg ThresholdGate.threshold hEq
    dsimp only [S, gates] at hEq hthr
    split_ifs at hEq hthr with h1 h2 h2
    · have hwt_eq := congrArg ThresholdGate.weight hEq
      have ha : e.symm j₁ = e.symm j₂ := by
        funext i
        have hi := congrFun hwt_eq i
        simp only [mintermGate] at hi
        cases h1i : e.symm j₁ i <;> cases h2i : e.symm j₂ i <;> simp_all
      exact e.symm.injective ha
    · have hle : (BitString.weight (e.symm j₁) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using BitString.weight_le (e.symm j₁) :
          BitString.weight (e.symm j₁) ≤ n)
      have hj2 : (0 : ℝ) ≤ (j₂.val : ℝ) := Nat.cast_nonneg _
      simp only [mintermGate] at hthr
      linarith
    · have hle : (BitString.weight (e.symm j₂) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (by simpa using BitString.weight_le (e.symm j₂) :
          BitString.weight (e.symm j₂) ≤ n)
      have hj1 : (0 : ℝ) ≤ (j₁.val : ℝ) := Nat.cast_nonneg _
      simp only [mintermGate] at hthr
      linarith
    · have hval : (j₁.val : ℝ) = (j₂.val : ℝ) := by linarith
      exact Fin.ext (Nat.cast_injective hval)
  exact ⟨S, rfl, hw_le, hw_eq, hinj, hcomp⟩

/-! ### Section 4.2: Core Layered Inhibition Construction -/

/-- Monotone assignment of `z` pieces across `d - 1` internal levels `{0, ..., d - 2}`. -/
private def pieceLevel (d z : ℕ) (j : Fin z) : ℕ :=
  if j.val < (z % (d - 1)) * (z / (d - 1) + 1) then j.val / (z / (d - 1) + 1)
  else (z % (d - 1)) + (j.val - (z % (d - 1)) * (z / (d - 1) + 1)) / (z / (d - 1))

private theorem div_add_mod_sub_one {d : ℕ} (hd : 2 ≤ d) (z : ℕ) :
    (d - 1) * (z / (d - 1)) + z % (d - 1) = z ∧ z % (d - 1) < d - 1 :=
  ⟨Nat.div_add_mod z (d - 1), Nat.mod_lt z (by omega)⟩

private theorem pieceLevel_lt {d z : ℕ} (hd : 2 ≤ d) (j : Fin z) :
    pieceLevel d z j < d - 1 := by
  unfold pieceLevel
  obtain ⟨hqr, hr_lt⟩ := div_add_mod_sub_one hd z
  set D := d - 1; set q := z / D; set r := z % D
  have hj_lt : j.val < z := j.isLt
  split_ifs with h
  · have hlt : j.val / (q + 1) < r := Nat.div_lt_of_lt_mul (by linarith)
    omega
  · have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
      have h1 : r = z := by rw [hq0, mul_zero, zero_add] at hqr; exact hqr
      have h2 : r * (q + 1) = z := by rw [hq0, zero_add, mul_one, h1]
      exact h (h2.symm ▸ hj_lt)
    have hdiff : j.val - r * (q + 1) < (D - r) * q := by
      have : r * (q + 1) + (D - r) * q = D * q + r := by zify [hr_lt.le]; ring
      omega
    have hdiv : (j.val - r * (q + 1)) / q < D - r := Nat.div_lt_of_lt_mul (by linarith)
    omega

private theorem pieceLevel_mono {d z : ℕ} (_hd : 2 ≤ d) {j₁ j₂ : Fin z} (h : j₁ ≤ j₂) :
    pieceLevel d z j₁ ≤ pieceLevel d z j₂ := by
  unfold pieceLevel
  set D := d - 1; set q := z / D; set r := z % D
  have hjle : j₁.val ≤ j₂.val := h
  split_ifs with h1 h2 h2
  · exact Nat.div_le_div_right hjle
  · have hlt : j₁.val / (q + 1) < r := Nat.div_lt_of_lt_mul (by linarith)
    exact le_trans (le_of_lt hlt) (Nat.le_add_right r _)
  · omega
  · have hsub : j₁.val - r * (q + 1) ≤ j₂.val - r * (q + 1) := Nat.sub_le_sub_right hjle _
    have hdiv := Nat.div_le_div_right (c := q) hsub
    omega

private theorem card_pieceLevel_fiber_le {e d z : ℕ} (hd : 2 ≤ d)
    (hz : z ≤ (e - 1) * (d - 1)) (ℓ : ℕ) :
    (Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).card ≤ e - 1 := by
  obtain ⟨hqr, hr_lt⟩ := div_add_mod_sub_one hd z
  set D := d - 1; set q := z / D; set r := z % D
  have hD : 0 < D := by omega
  by_cases hℓr : ℓ < r
  · have hq1 : q + 1 ≤ e - 1 := by
      have : D * q < (e - 1) * D := by omega
      have : q < e - 1 := by nlinarith
      omega
    have hsub : (Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val ⊆
        Finset.Ico (ℓ * (q + 1)) ((ℓ + 1) * (q + 1)) := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hpl : pieceLevel d z j = ℓ := (Finset.mem_filter.mp hj).2
      unfold pieceLevel at hpl
      change (if j.val < r * (q + 1) then j.val / (q + 1)
        else r + (j.val - r * (q + 1)) / q) = ℓ at hpl
      split_ifs at hpl with hlt
      · rw [Finset.mem_Ico]
        have h1 : ℓ * (q + 1) ≤ j.val := by
          rw [← hpl]; exact Nat.div_mul_le_self j.val (q + 1)
        have h2 : j.val < (ℓ + 1) * (q + 1) := by
          have := Nat.lt_mul_div_succ j.val (Nat.succ_pos q)
          rw [hpl] at this; linarith
        exact ⟨h1, h2⟩
      · have hge : r ≤ ℓ := by rw [← hpl]; exact Nat.le_add_right r _
        exact (not_le_of_gt hℓr hge).elim
    have hcard_eq : (Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).card =
        ((Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    rw [hcard_eq]
    have hico : (Finset.Ico (ℓ * (q + 1)) ((ℓ + 1) * (q + 1))).card = q + 1 := by
      rw [Nat.card_Ico]
      have hmul : (ℓ + 1) * (q + 1) = ℓ * (q + 1) + (q + 1) := by ring
      rw [hmul, Nat.add_sub_cancel_left]
    calc ((Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val).card
        ≤ (Finset.Ico (ℓ * (q + 1)) ((ℓ + 1) * (q + 1))).card := Finset.card_le_card hsub
      _ = q + 1 := hico
      _ ≤ e - 1 := hq1
  · by_cases hq0 : q = 0
    · have hemp : Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓ) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j _ hpl
        unfold pieceLevel at hpl
        change (if j.val < r * (q + 1) then j.val / (q + 1)
          else r + (j.val - r * (q + 1)) / q) = ℓ at hpl
        have hr_eq : r = z := by rw [hq0, mul_zero, zero_add] at hqr; exact hqr
        have hj_lt : j.val < r := hr_eq.symm ▸ j.isLt
        rw [hq0, zero_add, mul_one, Nat.div_one] at hpl
        simp only [hj_lt, ↓reduceIte] at hpl
        omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
      have hq_le : q ≤ e - 1 := by nlinarith
      let base := r * (q + 1) + (ℓ - r) * q
      have hsub : (Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val ⊆
          Finset.Ico base (base + q) := by
        intro v hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
        have hpl : pieceLevel d z j = ℓ := (Finset.mem_filter.mp hj).2
        unfold pieceLevel at hpl
        change (if j.val < r * (q + 1) then j.val / (q + 1)
          else r + (j.val - r * (q + 1)) / q) = ℓ at hpl
        split_ifs at hpl with hlt
        · have : j.val / (q + 1) < r := Nat.div_lt_of_lt_mul (by linarith)
          omega
        · have hdiv : (j.val - r * (q + 1)) / q = ℓ - r := by omega
          rw [Finset.mem_Ico]
          have h1 : (ℓ - r) * q ≤ j.val - r * (q + 1) := by
            rw [← hdiv]; exact Nat.div_mul_le_self _ q
          have h2 : j.val - r * (q + 1) < (ℓ - r + 1) * q := by
            have := Nat.lt_mul_div_succ (j.val - r * (q + 1)) hq_pos
            rw [hdiv] at this; linarith
          have h3 : (ℓ - r + 1) * q = (ℓ - r) * q + q := by ring
          have h4 : r * (q + 1) ≤ j.val := Nat.le_of_not_lt hlt
          dsimp only [base]
          omega
      have hcard_eq : (Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).card =
          ((Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val).card :=
        (Finset.card_image_of_injective _ Fin.val_injective).symm
      rw [hcard_eq]
      calc ((Finset.univ.filter fun j : Fin z ↦ pieceLevel d z j = ℓ).image Fin.val).card
          ≤ (Finset.Ico base (base + q)).card := Finset.card_le_card hsub
        _ = q := by rw [Nat.card_Ico]; omega
        _ ≤ e - 1 := hq_le

private theorem exists_pieceLevel_eq {d z : ℕ} (hz : d - 1 ≤ z)
    (ℓ : ℕ) (hℓ : ℓ < d - 1) : ∃ j : Fin z, pieceLevel d z j = ℓ := by
  obtain ⟨hqr, hr_lt⟩ := div_add_mod_sub_one (by omega : 2 ≤ d) z
  set D := d - 1; set q := z / D; set r := z % D
  have hq_pos : 1 ≤ q := Nat.div_pos hz (by omega)
  by_cases hℓr : ℓ < r
  · have hv : ℓ * (q + 1) < z := by
      have : r * (q + 1) ≤ D * q + r := by nlinarith [hr_lt.le]
      have : ℓ * (q + 1) < r * (q + 1) := by nlinarith
      omega
    refine ⟨⟨ℓ * (q + 1), hv⟩, ?_⟩
    unfold pieceLevel
    change (if ℓ * (q + 1) < r * (q + 1) then (ℓ * (q + 1)) / (q + 1)
      else r + (ℓ * (q + 1) - r * (q + 1)) / q) = ℓ
    have hlt : ℓ * (q + 1) < r * (q + 1) := by nlinarith
    simp only [hlt, ↓reduceIte, Nat.mul_div_cancel ℓ (Nat.succ_pos q)]
  · have hv : r * (q + 1) + (ℓ - r) * q < z := by
      have h1 : r ≤ ℓ := by omega
      have h2 : r * (q + 1) + (ℓ - r) * q = ℓ * q + r := by zify [h1]; ring
      have h3 : ℓ * q + q ≤ D * q := by
        have : ℓ + 1 ≤ D := by omega
        nlinarith
      omega
    refine ⟨⟨r * (q + 1) + (ℓ - r) * q, hv⟩, ?_⟩
    unfold pieceLevel
    change (if r * (q + 1) + (ℓ - r) * q < r * (q + 1) then _
      else r + (r * (q + 1) + (ℓ - r) * q - r * (q + 1)) / q) = ℓ
    have hnot : ¬ (r * (q + 1) + (ℓ - r) * q < r * (q + 1)) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_div_cancel (ℓ - r) (by omega : 0 < q)]
    omega

/-- Master layered inhibition construction turning `z` selective neural sets for a `z`-piecewise
decomposition into a threshold circuit of size `(∑ j, (S j).size) + 1`, depth `≤ d` (exact `d`
when `d - 1 ≤ z` and every `S j` is nonempty), energy `≤ e`, and integer weights `≤ w_bound`. -/
theorem buildLayeredPiecewiseCircuit {n e d z W_inh w_bound : ℕ}
    {f : BitString n → BitString n → Bool}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hz : z ≤ (e - 1) * (d - 1))
    (hW_pos : 1 ≤ W_inh) (hW_le : W_inh ≤ w_bound)
    (D : PiecewiseDecomp n z f) (S : Fin z → NeuralSet (2 * n))
    (hS_wt : ∀ j, (S j).maxWeight ≤ w_bound)
    (hS_comp : ∀ j a b, (S j).activeCount (combineInputs a b) = (D.pieces j a b).toNat)
    (hS_margin : ∀ (j : Fin z) (t : Fin (S j).size) (x : BitString (2 * n)),
      (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
        ((S j).gates t).threshold < (W_inh : ℝ)) :
    ∃ c : Circuit WeightedThreshold.signature (2 * n) 1,
      c.size = (∑ j : Fin z, (S j).size) + 1 ∧
      c.depth ≤ d ∧
      (d - 1 ≤ z → (∀ j, 1 ≤ (S j).size) → c.depth = d) ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program w_bound ∧
      ComputesTwoPart c f := by
  classical
  let sz : Fin z → ℕ := fun j ↦ (S j).size
  let M : ℕ := ∑ j : Fin z, sz j
  let eIdx : (Σ j : Fin z, Fin (sz j)) ≃ Fin M := finSigmaFinEquiv
  let gateLvl : Fin M → ℕ := fun u ↦ pieceLevel d z (eIdx.symm u).1
  let wx : Fin (M + 1) → Fin (2 * n) → ℤ := fun k ↦
    Fin.lastCases (fun _ ↦ 0) (fun u ↦ ((S (eIdx.symm u).1).gates (eIdx.symm u).2).weight) k
  let wg : ∀ k : Fin (M + 1), Fin k.val → ℤ := fun k h ↦
    if hk : k.val < M then
      if gateLvl ⟨h.val, lt_trans h.isLt hk⟩ < gateLvl ⟨k.val, hk⟩ then -(W_inh : ℤ) else 0
    else
      if D.negated then -1 else 1
  let θ : Fin (M + 1) → ℝ := fun k ↦
    Fin.lastCases (if D.negated then (0 : ℝ) else 1)
      (fun u ↦ ((S (eIdx.symm u).1).gates (eIdx.symm u).2).threshold) k
  let prog : Program WeightedThreshold.signature (2 * n) (M + 1) :=
    buildSparseProgram (2 * n) (M + 1) wx wg θ
  let c : Circuit WeightedThreshold.signature (2 * n) 1 := ⟨prog, fun _ ↦ .gate (Fin.last M)⟩
  let lvl : Fin (M + 1) → ℕ := fun k ↦ Fin.lastCases d (fun u ↦ gateLvl u + 1) k
  have hlvl_last : lvl (Fin.last M) = d := by simp [lvl]
  have hlvl_cast : ∀ u : Fin M, lvl u.castSucc = gateLvl u + 1 := fun u ↦ by simp [lvl]
  -- Depth upper bound
  have hdep_le : ∀ k : Fin (M + 1), prog.depths k ≤ lvl k :=
    depths_buildSparseProgram_le wx wg θ lvl
      (fun k ↦ by
        induction k using Fin.lastCases with
        | last => rw [hlvl_last]; omega
        | cast u => rw [hlvl_cast]; omega)
      (fun k h hne ↦ by
        induction k using Fin.lastCases with
        | last =>
          have hh : (⟨h.val, lt_trans h.isLt (Fin.last M).isLt⟩ : Fin (M + 1)) = h.castSucc := rfl
          rw [hh, hlvl_cast, hlvl_last]
          have hlt := pieceLevel_lt hd (eIdx.symm h).1
          dsimp only [gateLvl]
          omega
        | cast u =>
          dsimp only [wg] at hne
          have hu_lt : u.castSucc.val < M := u.isLt
          simp only [hu_lt, ↓reduceDIte] at hne
          split_ifs at hne with hglt
          · have hh : (⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩ : Fin (M + 1)) =
                (⟨h.val, lt_trans h.isLt hu_lt⟩ : Fin M).castSucc := rfl
            rw [hh, hlvl_cast, hlvl_cast]
            have hu_eq : (⟨u.castSucc.val, hu_lt⟩ : Fin M) = u := Fin.ext rfl
            rw [hu_eq] at hglt
            omega
          · exact (hne rfl).elim)
  have hc_depth_le : c.depth ≤ d := by
    have hcd : c.depth = prog.depths (Fin.last M) :=
      circuit_depth_eq_of_output_eq_gate c (g := Fin.last M) rfl
    rw [hcd, ← hlvl_last]
    exact hdep_le (Fin.last M)
  -- Conditional exact depth
  have hc_depth_eq : d - 1 ≤ z → (∀ j, 1 ≤ (S j).size) → c.depth = d := by
    intro hdz hSpos
    have hdep_ge : ∀ k : Fin (M + 1), lvl k ≤ prog.depths k :=
      le_depths_buildSparseProgram wx wg θ lvl fun k ↦ by
        induction k using Fin.lastCases with
        | last =>
          obtain ⟨j', hj'⟩ := exists_pieceLevel_eq hdz (d - 2) (by omega)
          let u' : Fin M := eIdx ⟨j', ⟨0, hSpos j'⟩⟩
          refine Or.inr ⟨u', ?_, ?_⟩
          · dsimp only [wg]
            have hnot : ¬ ((Fin.last M).val < M) := by simp
            simp only [hnot, ↓reduceDIte]
            cases D.negated <;> decide
          · have hu' : (⟨u'.val, lt_trans u'.isLt (Fin.last M).isLt⟩ : Fin (M + 1)) =
                u'.castSucc := rfl
            rw [hu', hlvl_cast, hlvl_last]
            dsimp only [gateLvl, u']
            rw [Equiv.symm_apply_apply, hj']
            omega
        | cast u =>
          by_cases h0 : gateLvl u = 0
          · exact Or.inl (by rw [hlvl_cast, h0])
          · obtain ⟨j', hj'⟩ := exists_pieceLevel_eq hdz (gateLvl u - 1)
              (by have := pieceLevel_lt hd (eIdx.symm u).1; dsimp [gateLvl] at *; omega)
            have hj'_lt : j' < (eIdx.symm u).1 := by
              by_contra hge
              have hle : (eIdx.symm u).1 ≤ j' := le_of_not_gt hge
              have hm := pieceLevel_mono hd hle
              dsimp only [gateLvl] at hj' h0
              omega
            let u' : Fin M := eIdx ⟨j', ⟨0, hSpos j'⟩⟩
            have hu'_lt : u' < u := by
              have hlt := (TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff
                (x := ⟨j', ⟨0, hSpos j'⟩⟩) (y := eIdx.symm u)).mpr (Or.inl hj'_lt)
              simpa [eIdx, u'] using hlt
            refine Or.inr ⟨⟨u'.val, hu'_lt⟩, ?_, ?_⟩
            · dsimp only [wg]
              have hlt_u : u.castSucc.val < M := u.isLt
              have hlt_lvl : gateLvl ⟨u'.val, lt_trans hu'_lt u.isLt⟩ <
                  gateLvl ⟨u.castSucc.val, hlt_u⟩ := by
                have h1 : (⟨u'.val, lt_trans hu'_lt u.isLt⟩ : Fin M) = u' := Fin.ext rfl
                have h2 : (⟨u.castSucc.val, hlt_u⟩ : Fin M) = u := Fin.ext rfl
                rw [h1, h2]
                dsimp only [gateLvl, u']
                rw [Equiv.symm_apply_apply, hj']
                dsimp only [gateLvl] at h0 ⊢
                omega
              simp only [hlt_u, ↓reduceDIte, hlt_lvl, ↓reduceIte]
              omega
            · have hu' : (⟨u'.val, lt_trans hu'_lt u.castSucc.isLt⟩ : Fin (M + 1)) =
                  u'.castSucc := rfl
              rw [hu', hlvl_cast, hlvl_cast]
              dsimp only [gateLvl, u']
              rw [Equiv.symm_apply_apply, hj']
              dsimp only [gateLvl] at h0 ⊢
              omega
    have hcd : c.depth = prog.depths (Fin.last M) :=
      circuit_depth_eq_of_output_eq_gate c (g := Fin.last M) rfl
    exact le_antisymm hc_depth_le (by rw [hcd, ← hlvl_last]; exact hdep_ge (Fin.last M))
  -- Weight bound
  have hweights : HasIntWeightsLe prog w_bound :=
    hasIntWeightsLe_buildSparseProgram wx wg θ
      (fun k i ↦ by
        induction k using Fin.lastCases with
        | last => simp [wx]
        | cast u =>
          simp only [wx, Fin.lastCases_castSucc]
          exact (ThresholdGate.maxWeight_le_iff.mp
            ((NeuralSet.maxWeight_le_iff.mp (hS_wt (eIdx.symm u).1)) (eIdx.symm u).2)) i)
      (fun k h ↦ by
        dsimp only [wg]
        split_ifs
        · simpa using hW_le
        · exact Nat.zero_le _
        · have : 1 ≤ w_bound := le_trans hW_pos hW_le; simpa using this
        · have : 1 ≤ w_bound := le_trans hW_pos hW_le; simpa using this)
  -- Internal gate evaluation formula in terms of earlier-level active count
  have hint_eval : ∀ (x : BitString (2 * n)) (u : Fin M),
      let actBelow := (Finset.univ.filter fun u' : Fin M ↦
        gateLvl u' < gateLvl u ∧
          prog.eval WeightedThreshold.interpretation x u'.castSucc = true).card
      prog.eval WeightedThreshold.interpretation x u.castSucc =
        if actBelow = 0 then ((S (eIdx.symm u).1).gates (eIdx.symm u).2).eval x else false := by
    intro x u
    dsimp only
    have hsub : ∀ u' : Fin M, gateLvl u' < gateLvl u → u'.val < u.castSucc.val := by
      intro u' hlt
      have hj_lt : (eIdx.symm u').1 < (eIdx.symm u).1 := by
        by_contra hge
        have hle := pieceLevel_mono hd (le_of_not_gt hge)
        dsimp only [gateLvl] at hlt
        omega
      have hu'_lt : u' < u := by
        have := (TauCeti.finSigmaFinEquiv_lt_finSigmaFinEquiv_iff
          (x := eIdx.symm u') (y := eIdx.symm u)).mpr (Or.inl hj_lt)
        simpa [eIdx] using this
      exact hu'_lt
    have hterm_eq : ∀ h : Fin u.castSucc.val,
        (wg u.castSucc h : ℝ) *
          ((prog.eval WeightedThreshold.interpretation x
            ⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩).toNat : ℝ) =
        if gateLvl ⟨h.val, lt_trans h.isLt u.isLt⟩ < gateLvl u ∧
            prog.eval WeightedThreshold.interpretation x
              (⟨h.val, lt_trans h.isLt u.isLt⟩ : Fin M).castSucc = true then
          -(W_inh : ℝ)
        else 0 := fun h ↦ by
      dsimp only [wg]
      have hu_lt : u.castSucc.val < M := u.isLt
      simp only [hu_lt, ↓reduceDIte]
      have hu_eq : (⟨u.castSucc.val, hu_lt⟩ : Fin M) = u := Fin.ext rfl
      rw [hu_eq]
      have hcast : (⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩ : Fin (M + 1)) =
          (⟨h.val, lt_trans h.isLt u.isLt⟩ : Fin M).castSucc := rfl
      rw [hcast]
      by_cases hlt : gateLvl ⟨h.val, lt_trans h.isLt u.isLt⟩ < gateLvl u
      · simp only [hlt, ↓reduceIte, true_and]
        cases prog.eval WeightedThreshold.interpretation x
            (⟨h.val, lt_trans h.isLt u.isLt⟩ : Fin M).castSucc <;> simp
      · simp only [hlt, ↓reduceIte, false_and, Int.cast_zero, zero_mul]
    have hwg_sum :
        (∑ h : Fin u.castSucc.val, (wg u.castSucc h : ℝ) *
          ((prog.eval WeightedThreshold.interpretation x
            ⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩).toNat : ℝ)) =
        -(W_inh : ℝ) * ((Finset.univ.filter fun u' : Fin M ↦
          gateLvl u' < gateLvl u ∧
            prog.eval WeightedThreshold.interpretation x u'.castSucc = true).card : ℝ) := by
      calc ∑ h : Fin u.castSucc.val, (wg u.castSucc h : ℝ) *
              ((prog.eval WeightedThreshold.interpretation x
                ⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩).toNat : ℝ)
          = ∑ h : Fin u.castSucc.val,
              if gateLvl ⟨h.val, lt_trans h.isLt u.isLt⟩ < gateLvl u ∧
                  prog.eval WeightedThreshold.interpretation x
                    (⟨h.val, lt_trans h.isLt u.isLt⟩ : Fin M).castSucc = true then
                -(W_inh : ℝ)
              else 0 := Finset.sum_congr rfl fun h _ ↦ hterm_eq h
        _ = ∑ u' : Fin M,
              if gateLvl u' < gateLvl u ∧
                  prog.eval WeightedThreshold.interpretation x u'.castSucc = true then
                -(W_inh : ℝ)
              else 0 := by
            refine Finset.sum_of_injOn
              (fun h : Fin u.castSucc.val ↦ (⟨h.val, lt_trans h.isLt u.isLt⟩ : Fin M))
              (fun h₁ _ h₂ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
              (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
              (fun u' _ hnot ↦ ?_)
              (fun _ _ ↦ rfl)
            have hnot_lt : ¬ (gateLvl u' < gateLvl u) := fun hlt ↦
              hnot ⟨⟨u'.val, hsub u' hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
            simp [hnot_lt]
        _ = -(W_inh : ℝ) * ((Finset.univ.filter fun u' : Fin M ↦
              gateLvl u' < gateLvl u ∧
                prog.eval WeightedThreshold.interpretation x u'.castSucc = true).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
    have heval_u := eval_buildSparseProgram wx wg θ x u.castSucc
    change prog.eval WeightedThreshold.interpretation x u.castSucc =
      decide (θ u.castSucc ≤
        (∑ i : Fin (2 * n), (wx u.castSucc i : ℝ) * (x i).toNat) +
        (∑ h : Fin u.castSucc.val, (wg u.castSucc h : ℝ) *
          ((prog.eval WeightedThreshold.interpretation x
            ⟨h.val, lt_trans h.isLt u.castSucc.isLt⟩).toNat : ℝ))) at heval_u
    rw [heval_u, hwg_sum]
    simp only [wx, θ, Fin.lastCases_castSucc]
    set actBelow := (Finset.univ.filter fun u' : Fin M ↦
      gateLvl u' < gateLvl u ∧
        prog.eval WeightedThreshold.interpretation x u'.castSucc = true).card
    by_cases h0 : actBelow = 0
    · simp only [h0, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
      rw [ThresholdGate.eval_eq]
    · simp only [h0, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ (actBelow : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
      have hmarg := hS_margin (eIdx.symm u).1 (eIdx.symm u).2 x
      have hW0 : (0 : ℝ) ≤ (W_inh : ℝ) := Nat.cast_nonneg _
      have hlt :
          (∑ i : Fin (2 * n), (((S (eIdx.symm u).1).gates (eIdx.symm u).2).weight i : ℝ) *
            (x i).toNat) + -(W_inh : ℝ) * (actBelow : ℝ) <
            ((S (eIdx.symm u).1).gates (eIdx.symm u).2).threshold := by
        nlinarith
      rw [decide_eq_false_iff_not]
      exact not_le_of_gt hlt
  -- Top gate evaluation formula
  have htop_eval : ∀ x : BitString (2 * n),
      let actInt := (Finset.univ.filter fun u : Fin M ↦
        prog.eval WeightedThreshold.interpretation x u.castSucc = true).card
      prog.eval WeightedThreshold.interpretation x (Fin.last M) =
        if D.negated then decide (actInt = 0) else decide (1 ≤ actInt) := by
    intro x
    dsimp only
    have hwx0 : wx (Fin.last M) = fun _ ↦ 0 := by simp [wx]
    have hwg_top : ∀ h : Fin (Fin.last M).val,
        wg (Fin.last M) h = if D.negated then -1 else 1 := fun h ↦ by
      dsimp only [wg]
      have hnot : ¬ ((Fin.last M).val < M) := by simp
      simp only [hnot, ↓reduceDIte]
    have hsum_top :
        (∑ h : Fin (Fin.last M).val, (wg (Fin.last M) h : ℝ) *
          ((prog.eval WeightedThreshold.interpretation x
            ⟨h.val, lt_trans h.isLt (Fin.last M).isLt⟩).toNat : ℝ)) =
        (if D.negated then (-1 : ℝ) else 1) *
          ((Finset.univ.filter fun u : Fin M ↦
            prog.eval WeightedThreshold.interpretation x u.castSucc = true).card : ℝ) := by
      have hrew : ∀ h : Fin M,
          ((if D.negated then (-1 : ℤ) else 1 : ℤ) : ℝ) *
            ((prog.eval WeightedThreshold.interpretation x h.castSucc).toNat : ℝ) =
          if prog.eval WeightedThreshold.interpretation x h.castSucc = true then
            (if D.negated then (-1 : ℝ) else 1)
          else 0 := fun h ↦ by
        cases prog.eval WeightedThreshold.interpretation x h.castSucc <;>
          cases D.negated <;> simp
      calc ∑ h : Fin (Fin.last M).val, (wg (Fin.last M) h : ℝ) *
              ((prog.eval WeightedThreshold.interpretation x
                ⟨h.val, lt_trans h.isLt (Fin.last M).isLt⟩).toNat : ℝ)
          = ∑ h : Fin M, ((if D.negated then (-1 : ℤ) else 1 : ℤ) : ℝ) *
              ((prog.eval WeightedThreshold.interpretation x h.castSucc).toNat : ℝ) := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [hwg_top h]
            rfl
        _ = ∑ h : Fin M,
              if prog.eval WeightedThreshold.interpretation x h.castSucc = true then
                (if D.negated then (-1 : ℝ) else 1)
              else 0 := Finset.sum_congr rfl fun h _ ↦ hrew h
        _ = (if D.negated then (-1 : ℝ) else 1) *
              ((Finset.univ.filter fun u : Fin M ↦
                prog.eval WeightedThreshold.interpretation x u.castSucc = true).card : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
    have heval_top := eval_buildSparseProgram wx wg θ x (Fin.last M)
    change prog.eval WeightedThreshold.interpretation x (Fin.last M) =
      decide (θ (Fin.last M) ≤
        (∑ i : Fin (2 * n), (wx (Fin.last M) i : ℝ) * (x i).toNat) +
        (∑ h : Fin (Fin.last M).val, (wg (Fin.last M) h : ℝ) *
          ((prog.eval WeightedThreshold.interpretation x
            ⟨h.val, lt_trans h.isLt (Fin.last M).isLt⟩).toNat : ℝ))) at heval_top
    rw [heval_top, hwx0, hsum_top]
    simp only [Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, θ, Fin.lastCases_last]
    set actInt := (Finset.univ.filter fun u : Fin M ↦
      prog.eval WeightedThreshold.interpretation x u.castSucc = true).card
    cases D.negated
    · rw [Bool.eq_iff_iff]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, decide_eq_true_eq]
      exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
    · rw [Bool.eq_iff_iff]
      simp only [↓reduceIte, neg_mul, one_mul, Left.nonneg_neg_iff, decide_eq_true_eq]
      constructor
      · intro h
        have : actInt ≤ 0 := by exact_mod_cast h
        omega
      · intro h; simp [h]
  -- Core analysis on any input (a, b): both correctness AND energy ≤ e
  have hmain : ∀ a b : BitString n,
      prog.eval WeightedThreshold.interpretation (combineInputs a b) (Fin.last M) = f a b ∧
      BitString.weight (prog.eval WeightedThreshold.interpretation (combineInputs a b)) ≤ e := by
    intro a b
    let x := combineInputs a b
    have hwt_split :
        BitString.weight (prog.eval WeightedThreshold.interpretation x) =
        (Finset.univ.filter fun u : Fin M ↦
          prog.eval WeightedThreshold.interpretation x u.castSucc = true).card +
        (prog.eval WeightedThreshold.interpretation x (Fin.last M)).toNat := by
      rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_castSucc]
      congr 1
      calc ∑ u : Fin M, (prog.eval WeightedThreshold.interpretation x u.castSucc).toNat
          = ∑ u : Fin M,
              if prog.eval WeightedThreshold.interpretation x u.castSucc = true then 1 else 0 :=
            Finset.sum_congr rfl fun u _ ↦ by
              cases prog.eval WeightedThreshold.interpretation x u.castSucc <;> rfl
        _ = (Finset.univ.filter fun u : Fin M ↦
              prog.eval WeightedThreshold.interpretation x u.castSucc = true).card := by
            simp
    have hzero_below : ∀ ℓ : ℕ, (∀ j : Fin z, pieceLevel d z j < ℓ → D.pieces j a b = false) →
        ∀ u : Fin M, gateLvl u < ℓ →
          prog.eval WeightedThreshold.interpretation x u.castSucc = false := by
      intro ℓ hfalse
      have hind : ∀ L : ℕ, L < ℓ → ∀ u : Fin M, gateLvl u = L →
          prog.eval WeightedThreshold.interpretation x u.castSucc = false := by
        intro L
        induction L using Nat.strong_induction_on with
        | ind L ih =>
          intro hL u hu
          rw [hint_eval x u]
          split_ifs with h0
          · have hj_false : D.pieces (eIdx.symm u).1 a b = false :=
              hfalse (eIdx.symm u).1 (by dsimp [gateLvl] at hu; omega)
            have hcnt : (S (eIdx.symm u).1).activeCount x = 0 := by
              rw [hS_comp, hj_false]; rfl
            rw [NeuralSet.activeCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcnt
            exact Bool.eq_false_iff.mpr fun htr ↦ hcnt (Finset.mem_univ (eIdx.symm u).2) htr
          · rfl
      intro u hu
      exact hind (gateLvl u) hu u rfl
    have hcard_level : ∀ ℓ : ℕ,
        (∀ u : Fin M, gateLvl u < ℓ →
          prog.eval WeightedThreshold.interpretation x u.castSucc = false) →
        (Finset.univ.filter fun u : Fin M ↦
          gateLvl u = ℓ ∧ prog.eval WeightedThreshold.interpretation x u.castSucc = true).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓ),
          (D.pieces j a b).toNat := by
      intro ℓ hprev
      have heval_at : ∀ u : Fin M, gateLvl u = ℓ →
          prog.eval WeightedThreshold.interpretation x u.castSucc =
            ((S (eIdx.symm u).1).gates (eIdx.symm u).2).eval x := by
        intro u hu
        rw [hint_eval x u]
        have hemp : (Finset.univ.filter fun u' : Fin M ↦
            gateLvl u' < gateLvl u ∧
              prog.eval WeightedThreshold.interpretation x u'.castSucc = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro u' _ ⟨hlt, htrue⟩
          rw [hprev u' (hu ▸ hlt)] at htrue
          exact Bool.false_ne_true htrue
        simp [hemp]
      calc (Finset.univ.filter fun u : Fin M ↦
              gateLvl u = ℓ ∧ prog.eval WeightedThreshold.interpretation x u.castSucc = true).card
          = ∑ u : Fin M,
              if gateLvl u = ℓ ∧ prog.eval WeightedThreshold.interpretation x u.castSucc = true
              then 1 else 0 := by simp
        _ = ∑ jt : (Σ j : Fin z, Fin (sz j)),
              if pieceLevel d z jt.1 = ℓ ∧ ((S jt.1).gates jt.2).eval x = true then 1 else 0 := by
            rw [← eIdx.sum_comp]
            refine Finset.sum_congr rfl fun jt _ ↦ ?_
            have hgl : gateLvl (eIdx jt) = pieceLevel d z jt.1 := by
              dsimp only [gateLvl]; rw [Equiv.symm_apply_apply]
            by_cases hℓj : pieceLevel d z jt.1 = ℓ
            · have hev := heval_at (eIdx jt) (hgl.trans hℓj)
              rw [Equiv.symm_apply_apply] at hev
              simp [hgl, hℓj, hev]
            · simp [hgl, hℓj]
        _ = ∑ j : Fin z, ∑ t : Fin (sz j),
              if pieceLevel d z j = ℓ ∧ ((S j).gates t).eval x = true then 1 else 0 :=
            Fintype.sum_sigma _
        _ = ∑ j ∈ Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓ),
              (D.pieces j a b).toNat := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hℓj : pieceLevel d z j = ℓ
            · simp only [hℓj, ↓reduceIte, true_and]
              rw [← hS_comp j a b, NeuralSet.activeCount_eq]
              simp only [Finset.sum_boole, Nat.cast_id]
              rfl
            · simp [hℓj]
    by_cases hex : ∃ j : Fin z, D.pieces j a b = true
    · let activePieces := Finset.univ.filter fun j : Fin z ↦ D.pieces j a b = true
      have hne_act : activePieces.Nonempty := by
        obtain ⟨j₀, hj₀⟩ := hex
        exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
      let activeLvls := activePieces.image (pieceLevel d z)
      have hne_lvls : activeLvls.Nonempty := hne_act.image _
      let ℓstar := activeLvls.min' hne_lvls
      have hℓstar_mem : ℓstar ∈ activeLvls := Finset.min'_mem _ hne_lvls
      obtain ⟨jstar, hjstar_mem, hjstar_lvl⟩ := Finset.mem_image.mp hℓstar_mem
      have hjstar_true : D.pieces jstar a b = true := (Finset.mem_filter.mp hjstar_mem).2
      have hfalse_below : ∀ j : Fin z, pieceLevel d z j < ℓstar → D.pieces j a b = false := by
        intro j hjlt
        by_contra hne
        have htrue : D.pieces j a b = true := Bool.eq_true_of_not_eq_false hne
        have hmem : pieceLevel d z j ∈ activeLvls :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩)
        have hle := Finset.min'_le _ _ hmem
        omega
      have hprev : ∀ u : Fin M, gateLvl u < ℓstar →
          prog.eval WeightedThreshold.interpretation x u.castSucc = false :=
        hzero_below ℓstar hfalse_below
      have hstar_card := hcard_level ℓstar hprev
      have hstar_pos :
          1 ≤ (Finset.univ.filter fun u : Fin M ↦
            gateLvl u = ℓstar ∧
              prog.eval WeightedThreshold.interpretation x u.castSucc = true).card := by
        rw [hstar_card]
        have hjmem : jstar ∈ Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓstar) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstar_lvl⟩
        have hle := Finset.single_le_sum (f := fun j : Fin z ↦ (D.pieces j a b).toNat)
          (fun _ _ ↦ Nat.zero_le _) hjmem
        simpa [hjstar_true] using hle
      have hstar_le : (Finset.univ.filter fun u : Fin M ↦
          gateLvl u = ℓstar ∧ prog.eval WeightedThreshold.interpretation x u.castSucc = true).card ≤
          e - 1 := by
        rw [hstar_card]
        calc ∑ j ∈ Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓstar),
                (D.pieces j a b).toNat
            ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓstar), 1 :=
              Finset.sum_le_sum fun j _ ↦ by cases D.pieces j a b <;> decide
          _ = (Finset.univ.filter (fun j : Fin z ↦ pieceLevel d z j = ℓstar)).card := by simp
          _ ≤ e - 1 := card_pieceLevel_fiber_le hd hz ℓstar
      have habove : ∀ u : Fin M, ℓstar < gateLvl u →
          prog.eval WeightedThreshold.interpretation x u.castSucc = false := by
        intro u hgt
        rw [hint_eval x u]
        have hne_below : (Finset.univ.filter fun u' : Fin M ↦
            gateLvl u' < gateLvl u ∧
              prog.eval WeightedThreshold.interpretation x u'.castSucc = true).Nonempty := by
          have hne_star : (Finset.univ.filter fun u' : Fin M ↦
              gateLvl u' = ℓstar ∧
                prog.eval WeightedThreshold.interpretation x u'.castSucc = true).Nonempty :=
            Finset.card_pos.mp (by omega)
          obtain ⟨u', hu'⟩ := hne_star
          obtain ⟨_, hgl, htr⟩ := Finset.mem_filter.mp hu'
          exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgl ▸ hgt, htr⟩⟩
        have hpos_below : (Finset.univ.filter fun u' : Fin M ↦
            gateLvl u' < gateLvl u ∧
              prog.eval WeightedThreshold.interpretation x u'.castSucc = true).card ≠ 0 :=
          (Finset.card_pos.mpr hne_below).ne'
        simp [hpos_below]
      have hall_eq :
          (Finset.univ.filter fun u : Fin M ↦
            prog.eval WeightedThreshold.interpretation x u.castSucc = true) =
          Finset.univ.filter fun u : Fin M ↦
            gateLvl u = ℓstar ∧ prog.eval WeightedThreshold.interpretation x u.castSucc = true := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro htr
          refine ⟨?_, htr⟩
          rcases lt_trichotomy (gateLvl u) ℓstar with hlt | heq | hgt
          · rw [hprev u hlt] at htr; exact absurd htr Bool.false_ne_true
          · exact heq
          · rw [habove u hgt] at htr; exact absurd htr Bool.false_ne_true
        · exact And.right
      have hact_pos : 1 ≤ (Finset.univ.filter fun u : Fin M ↦
          prog.eval WeightedThreshold.interpretation x u.castSucc = true).card := by
        rw [hall_eq]; exact hstar_pos
      have hact_le : (Finset.univ.filter fun u : Fin M ↦
          prog.eval WeightedThreshold.interpretation x u.castSucc = true).card ≤ e - 1 := by
        rw [hall_eq]; exact hstar_le
      have htop := htop_eval x
      rw [D.eval_eq a b, htop, hwt_split]
      cases hneg : D.negated
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hd1 : decide (1 ≤ (Finset.univ.filter fun u : Fin M ↦
            prog.eval WeightedThreshold.interpretation x u.castSucc = true).card) = true :=
          decide_eq_true hact_pos
        have hd2 : decide (∃ j, D.pieces j a b = true) = true := decide_eq_true hex
        rw [hd1, hd2]
        refine ⟨rfl, ?_⟩
        rw [htop, hneg]
        simp only [Bool.false_eq_true, ↓reduceIte, hd1, Bool.toNat_true]
        omega
      · simp only [↓reduceIte]
        have hd0 : decide ((Finset.univ.filter fun u : Fin M ↦
            prog.eval WeightedThreshold.interpretation x u.castSucc = true).card = 0) = false :=
          decide_eq_false (by omega)
        have hd2 : decide (∃ j, D.pieces j a b = true) = true := decide_eq_true hex
        rw [hd0, hd2]
        refine ⟨rfl, ?_⟩
        rw [htop, hneg]
        simp only [↓reduceIte, hd0, Bool.toNat_false, add_zero]
        omega
    · have hfalse_all : ∀ j : Fin z, D.pieces j a b = false := fun j ↦
        Bool.eq_false_iff.mpr fun htr ↦ hex ⟨j, htr⟩
      have hall_false : ∀ u : Fin M,
          prog.eval WeightedThreshold.interpretation x u.castSucc = false := fun u ↦
        hzero_below (d - 1) (fun j _ ↦ hfalse_all j) u (pieceLevel_lt hd (eIdx.symm u).1)
      have hemp : (Finset.univ.filter fun u : Fin M ↦
          prog.eval WeightedThreshold.interpretation x u.castSucc = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro u _ htr
        rw [hall_false u] at htr
        exact Bool.false_ne_true htr
      have htop := htop_eval x
      rw [D.eval_eq a b, htop, hemp, Finset.card_empty, hwt_split, hemp, Finset.card_empty,
        htop, hemp, Finset.card_empty]
      have hd2 : decide (∃ j, D.pieces j a b = true) = false := decide_eq_false hex
      rw [hd2]
      cases D.negated
      · simp
      · simp; omega
  have hactivity : WeightedThreshold.gateActivity prog ≤ e := by
    rw [WeightedThreshold.gateActivity_le_iff]
    intro x
    let a : BitString n := fun i ↦ x ((inputSplit n).symm (.inl i))
    let b : BitString n := fun i ↦ x ((inputSplit n).symm (.inr i))
    have hx : combineInputs a b = x := by
      funext i
      obtain ⟨s, rfl⟩ := (inputSplit n).symm.surjective i
      cases s with
      | inl j => exact combineInputs_inl a b j
      | inr j => exact combineInputs_inr a b j
    rw [← hx]
    exact (hmain a b).2
  have hcomp : ComputesTwoPart c f := by
    rw [computesTwoPart_iff]
    intro a b
    rw [thresholdCircuitOutput_eq_gate (g := Fin.last M) rfl]
    exact (hmain a b).1
  exact ⟨c, rfl, hc_depth_le, hc_depth_eq, hactivity, hweights, hcomp⟩

/-! ### Lemma 12: Counterexample (Unconstrained `z`) and Repaired Upper Bound -/

/-- **Counterexample to literal Lemma 12 (unconstrained `z`)**: for `n = 1000`, `e = 10`, `d = 2`,
and `z = 1000`, `CD_{1000}` admits a `1000`-piecewise decomposition whose pieces each have a
selective neural set of size `1` and weight `1`, yet no threshold circuit of size `≤ 1001`,
depth `≤ 2`, energy `≤ 10`, and integer weight `≤ 2` computes `CD_{1000}`. -/
theorem lemma12_unconstrained_z_counterexample :
    ∃ (D : PiecewiseDecomp 1000 1000 (coincidenceDetection 1000))
      (S : Fin 1000 → NeuralSet (2 * 1000)),
      (∀ j, (S j).size ≤ 1 ∧ (S j).maxWeight ≤ 1 ∧
        (S j).SupportedOnBlock (D.blocks j) ∧
        ∀ a b, (S j).activeCount (combineInputs a b) = (D.pieces j a b).toNat) ∧
      ¬ ∃ (c : Circuit WeightedThreshold.signature (2 * 1000) 1) (w : ℕ),
        c.size ≤ 1000 * 1 + 1 ∧
        c.depth ≤ 2 ∧
        WeightedThreshold.gateActivity c.program ≤ 10 ∧
        HasIntWeightsLe c.program w ∧
        w ≤ (2 * 1000 / 1000) * 1 ∧
        ComputesTwoPart c (coincidenceDetection 1000) := by
  let D : PiecewiseDecomp 1000 1000 (coincidenceDetection 1000) :=
    { blocks := fun j ↦ {j}
      pieces := fun j x y ↦ x j && y j
      disjoint := fun j k hne ↦ Finset.disjoint_singleton.mpr hne
      cover := by ext i; simp
      card_le := fun j ↦ by simp only [Finset.card_singleton]; decide
      dependsOn := fun j x₁ y₁ x₂ y₂ h ↦ by
        obtain ⟨hx, hy⟩ := h j (Finset.mem_singleton_self j)
        rw [hx, hy]
      negated := false
      eval_eq := fun x y ↦ by
        rw [Bool.eq_iff_iff, coincidenceDetection_eq_true_iff]
        simp }
  let S : Fin 1000 → NeuralSet (2 * 1000) := fun j ↦
    ⟨1, fun _ ↦
      { weight := combineWeights (fun i ↦ if i = j then 1 else 0) (fun i ↦ if i = j then 1 else 0)
        threshold := 2 }⟩
  refine ⟨D, S, fun j ↦ ⟨le_rfl, ?_, ?_, ?_⟩, ?_⟩
  · rw [NeuralSet.maxWeight_le_iff]
    intro _
    rw [ThresholdGate.maxWeight_le_iff]
    intro i
    exact natAbs_combineWeights_le (fun _ ↦ by split_ifs <;> decide)
      (fun _ ↦ by split_ifs <;> decide) i
  · rw [NeuralSet.supportedOnBlock_iff]
    intro _ i hi
    have hne : i ≠ j := by simpa [D] using hi
    dsimp only [S]
    rw [combineWeights_inl, combineWeights_inr]
    simp [hne]
  · intro a b
    rw [NeuralSet.activeCount_eq]
    have hev : ((S j).gates 0).eval (combineInputs a b) = (a j && b j) := by
      rw [ThresholdGate.eval_eq]
      dsimp only [S]
      rw [sum_combineWeights_combineInputs]
      have hx : ∑ i : Fin 1000, ((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) * (a i).toNat =
          ((a j).toNat : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hy : ∑ i : Fin 1000, ((if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) * (b i).toNat =
          ((b j).toNat : ℝ) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact (h (Finset.mem_univ j)).elim
      rw [hx, hy]
      cases a j <;> cases b j <;> norm_num
    change (Finset.univ.filter fun k : Fin 1 ↦ ((S j).gates k).eval (combineInputs a b) = true).card
      = (a j && b j).toNat
    have h1 : (Finset.univ : Finset (Fin 1)) = {0} := by decide
    rw [h1, Finset.filter_singleton, hev]
    cases a j && b j <;> simp
  · rintro ⟨c, w, hsize, hdepth, henergy, hweight, hwle, hcomp⟩
    have hw2 : HasIntWeightsLe c.program 2 := hweight.mono (by omega)
    have hbound := two_mul_rank_circuitCommMatrix_le (ZMod 2) c (n := 1000) (s := 1001)
      (d := 2) (e := 10) (w := 2) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsize hdepth henergy hw2
    rw [circuitCommMatrix_eq_of_computes hcomp,
      cor5_rank_coincidenceDetectionMatrix_zmod2] at hbound
    have hpow_pred : ∀ k : ℕ, 1 ≤ k → 2 ^ k ≤ 2 * (2 ^ k - 1) := fun k hk ↦ by
      have hge : 2 ≤ 2 ^ k := by
        simpa [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hk
      omega
    have hpow : 2 ^ 1000 ≤ (1001 * 1000 * 2) ^ (10 * 2) :=
      (hpow_pred 1000 (by decide)).trans hbound
    have hlt_pow : ∀ a b : ℕ, a < b → 2 ^ a < 2 ^ b := fun a b hab ↦
      Nat.pow_lt_pow_right (by decide) hab
    have hlt : (1001 * 1000 * 2) ^ (10 * 2) < 2 ^ 1000 :=
      (Nat.pow_le_pow_left (by decide : 1001 * 1000 * 2 ≤ 2 ^ 21) 20).trans_lt
        (by rw [← pow_mul]; exact hlt_pow (21 * 20) 1000 (by decide))
    exact not_le_of_gt hlt hpow

/-- Helper: trivial 1-gate constant threshold circuit computing `fun _ _ ↦ b`. -/
private theorem exists_const_thresholdCircuit {n d e w : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (b : Bool) :
    ∃ c : Circuit WeightedThreshold.signature (2 * n) 1,
      c.size = 1 ∧
      c.depth ≤ d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program w ∧
      ComputesTwoPart c (fun _ _ ↦ b) := by
  let wx : Fin 1 → Fin (2 * n) → ℤ := fun _ _ ↦ 0
  let wg : ∀ k : Fin 1, Fin k.val → ℤ := fun k h ↦ by
    have hk := k.isLt; have hh := h.isLt; omega
  let θ : Fin 1 → ℝ := fun _ ↦ if b then 0 else 1
  let prog := buildSparseProgram (2 * n) 1 wx wg θ
  let c : Circuit WeightedThreshold.signature (2 * n) 1 := ⟨prog, fun _ ↦ .gate 0⟩
  have hdep_le : prog.depths 0 ≤ 1 :=
    depths_buildSparseProgram_le wx wg θ (fun _ ↦ 1) (fun _ ↦ le_rfl)
      (fun k h _ ↦ by have hk := k.isLt; have hh := h.isLt; omega) 0
  have hc_dep : c.depth ≤ d := by
    have hcd : c.depth = prog.depths 0 := circuit_depth_eq_of_output_eq_gate c (g := 0) rfl
    omega
  have hact : WeightedThreshold.gateActivity prog ≤ e :=
    (WeightedThreshold.gateActivity_le prog).trans he
  have hwt : HasIntWeightsLe prog w :=
    hasIntWeightsLe_buildSparseProgram wx wg θ (fun _ _ ↦ Nat.zero_le _)
      (fun k h ↦ by have hk := k.isLt; have hh := h.isLt; omega)
  have hcomp : ComputesTwoPart c (fun _ _ ↦ b) := by
    rw [computesTwoPart_iff]
    intro a₁ b₁
    rw [thresholdCircuitOutput_eq_gate (g := 0) rfl]
    change prog.eval WeightedThreshold.interpretation (combineInputs a₁ b₁) 0 = b
    dsimp only [prog]
    rw [eval_buildSparseProgram]
    simp only [wx, θ, Int.cast_zero, zero_mul, Finset.sum_const_zero, Fin.val_zero,
      Fin.sum_univ_zero, add_zero]
    cases b <;> norm_num
  exact ⟨c, rfl, hc_dep, hact, hwt, hcomp⟩

/-- **Repaired Lemma 12**: for `2 ≤ e`, `2 ≤ d`, `1 ≤ z ≤ (e - 1) * (d - 1)`, if `f` has a
`z`-piecewise decomposition whose `j`-th piece is selectively computable by a neural set of size
at most `s'` and weight at most `w'` supported on block `B_j`, then `f` is computable by a
threshold circuit of size `≤ z * s' + 1`, depth `≤ d`, energy `≤ e`, and integer weight
`≤ 2 * ((n + z - 1) / z) * w'`. -/
theorem lemma12_piecewise_circuit {n e d z s' w' : ℕ} {f : BitString n → BitString n → Bool}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hz1 : 1 ≤ z) (hz : z ≤ (e - 1) * (d - 1))
    (D : PiecewiseDecomp n z f) (S : Fin z → NeuralSet (2 * n))
    (hsize : ∀ j, (S j).size ≤ s')
    (hwt : ∀ j, (S j).maxWeight ≤ w')
    (hsupp : ∀ j, (S j).SupportedOnBlock (D.blocks j))
    (hcomp : ∀ j a b, (S j).activeCount (combineInputs a b) = (D.pieces j a b).toNat) :
    ∃ c : Circuit WeightedThreshold.signature (2 * n) 1,
      c.size ≤ z * s' + 1 ∧
      c.depth ≤ d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program (2 * ((n + z - 1) / z) * w') ∧
      ComputesTwoPart c f := by
  by_cases hconst : (∃ j : Fin z, ∀ a b, D.pieces j a b = true) ∨ w' = 0 ∨ n = 0
  · have hf_const : ∃ b₀ : Bool, ∀ a b, f a b = b₀ := by
      rcases hconst with ⟨j₀, hj₀⟩ | hw0 | hn0
      · refine ⟨!D.negated, fun a b ↦ ?_⟩
        rw [D.eval_eq a b]
        have hex : ∃ j, D.pieces j a b = true := ⟨j₀, hj₀ a b⟩
        simp [hex]
      · have hpiece_const : ∀ j a₁ b₁ a₂ b₂, D.pieces j a₁ b₁ = D.pieces j a₂ b₂ := by
          intro j a₁ b₁ a₂ b₂
          have hwt0 : ∀ (k : Fin (S j).size) (i : Fin (2 * n)), ((S j).gates k).weight i = 0 := by
            intro k i
            have hle := (ThresholdGate.maxWeight_le_iff.mp
              ((NeuralSet.maxWeight_le_iff.mp (hwt j)) k)) i
            exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hw0 ▸ hle))
          have hac : (S j).activeCount (combineInputs a₁ b₁) =
              (S j).activeCount (combineInputs a₂ b₂) := by
            simp only [NeuralSet.activeCount_eq]
            congr 1; ext k
            simp [ThresholdGate.eval_eq, hwt0]
          rw [hcomp j a₁ b₁, hcomp j a₂ b₂] at hac
          cases h1 : D.pieces j a₁ b₁ <;> cases h2 : D.pieces j a₂ b₂ <;> simp_all
        let a0 : BitString n := fun _ ↦ false
        refine ⟨f a0 a0, fun a b ↦ ?_⟩
        rw [D.eval_eq a b, D.eval_eq a0 a0]
        have hiff : (∃ j, D.pieces j a b = true) ↔ (∃ j, D.pieces j a0 a0 = true) :=
          ⟨fun ⟨j, hj⟩ ↦ ⟨j, hpiece_const j a b a0 a0 ▸ hj⟩,
           fun ⟨j, hj⟩ ↦ ⟨j, hpiece_const j a0 a0 a b ▸ hj⟩⟩
        simp only [hiff]
      · subst hn0
        let a0 : BitString 0 := Fin.elim0
        refine ⟨f a0 a0, fun a b ↦ ?_⟩
        have ha : a = a0 := funext fun i ↦ i.elim0
        have hb : b = a0 := funext fun i ↦ i.elim0
        rw [ha, hb]
    obtain ⟨b₀, hb₀⟩ := hf_const
    obtain ⟨c, hcs, hcd, hca, hcw, hcc⟩ :=
      exists_const_thresholdCircuit (n := n) (w := 2 * ((n + z - 1) / z) * w')
        (by omega : 1 ≤ d) (by omega : 1 ≤ e) b₀
    refine ⟨c, by omega, hcd, hca, hcw, ?_⟩
    rw [computesTwoPart_iff] at hcc ⊢
    intro a b
    rw [hcc a b, hb₀ a b]
  · push Not at hconst
    obtain ⟨hno_const, hw_pos, hn_pos⟩ := hconst
    have hw1 : 1 ≤ w' := Nat.pos_of_ne_zero hw_pos
    have hq_pos : 1 ≤ (n + z - 1) / z := Nat.div_pos (by omega) (by omega)
    let W := 2 * ((n + z - 1) / z) * w'
    have hW_pos : 1 ≤ W := by dsimp [W]; nlinarith
    have hw'_le_W : w' ≤ W := by dsimp [W]; nlinarith
    have hmargin : ∀ (j : Fin z) (t : Fin (S j).size) (x : BitString (2 * n)),
        (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
          ((S j).gates t).threshold < (W : ℝ) := by
      intro j t x
      obtain ⟨a₀, b₀, hne⟩ := hno_const j
      have hfalse : D.pieces j a₀ b₀ = false := Bool.eq_false_iff.mpr hne
      let x₀ := combineInputs a₀ b₀
      have ht_false : ((S j).gates t).eval x₀ = false := by
        have hac : (S j).activeCount x₀ = 0 := by rw [hcomp j a₀ b₀, hfalse]; rfl
        rw [NeuralSet.activeCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hac
        exact Bool.eq_false_iff.mpr fun htr ↦ hac (Finset.mem_univ t) htr
      rw [ThresholdGate.eval_eq, decide_eq_false_iff_not, not_le] at ht_false
      have hdiff :
          (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x i).toNat) -
            (∑ i : Fin (2 * n), (((S j).gates t).weight i : ℝ) * (x₀ i).toNat) ≤
          (W : ℝ) := by
        rw [← Finset.sum_sub_distrib, sum_fin_two_mul]
        have hterm : ∀ (w : ℤ) (b₁ b₂ : Bool), w.natAbs ≤ w' →
            (w : ℝ) * (b₁.toNat : ℝ) - (w : ℝ) * (b₂.toNat : ℝ) ≤ (w' : ℝ) := by
          intro w b₁ b₂ hw'
          have h1 : -(w' : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : -(w' : ℤ) ≤ w)
          have h2 : (w : ℝ) ≤ (w' : ℝ) := by exact_mod_cast (by omega : w ≤ (w' : ℤ))
          cases b₁ <;> cases b₂ <;> simp <;> linarith
        have hsum_left :
            ∑ i : Fin n,
              ((((S j).gates t).weight ((inputSplit n).symm (.inl i)) : ℝ) *
                  ((x ((inputSplit n).symm (.inl i))).toNat : ℝ) -
                (((S j).gates t).weight ((inputSplit n).symm (.inl i)) : ℝ) *
                  ((x₀ ((inputSplit n).symm (.inl i))).toNat : ℝ)) ≤
            ((D.blocks j).card : ℝ) * (w' : ℝ) := by
          calc ∑ i : Fin n, _
              = ∑ i ∈ D.blocks j, _ := by
                symm
                refine Finset.sum_subset (Finset.subset_univ (D.blocks j)) fun i _ hi ↦ ?_
                have h0 := (NeuralSet.supportedOnBlock_iff.mp (hsupp j) t i hi).1
                simp [h0]
            _ ≤ ∑ _i ∈ D.blocks j, (w' : ℝ) := Finset.sum_le_sum fun i _ ↦
                hterm _ _ _ ((ThresholdGate.maxWeight_le_iff.mp
                  ((NeuralSet.maxWeight_le_iff.mp (hwt j)) t)) _)
            _ = ((D.blocks j).card : ℝ) * (w' : ℝ) := by simp
        have hsum_right :
            ∑ i : Fin n,
              ((((S j).gates t).weight ((inputSplit n).symm (.inr i)) : ℝ) *
                  ((x ((inputSplit n).symm (.inr i))).toNat : ℝ) -
                (((S j).gates t).weight ((inputSplit n).symm (.inr i)) : ℝ) *
                  ((x₀ ((inputSplit n).symm (.inr i))).toNat : ℝ)) ≤
            ((D.blocks j).card : ℝ) * (w' : ℝ) := by
          calc ∑ i : Fin n, _
              = ∑ i ∈ D.blocks j, _ := by
                symm
                refine Finset.sum_subset (Finset.subset_univ (D.blocks j)) fun i _ hi ↦ ?_
                have h0 := (NeuralSet.supportedOnBlock_iff.mp (hsupp j) t i hi).2
                simp [h0]
            _ ≤ ∑ _i ∈ D.blocks j, (w' : ℝ) := Finset.sum_le_sum fun i _ ↦
                hterm _ _ _ ((ThresholdGate.maxWeight_le_iff.mp
                  ((NeuralSet.maxWeight_le_iff.mp (hwt j)) t)) _)
            _ = ((D.blocks j).card : ℝ) * (w' : ℝ) := by simp
        have hcard_le : ((D.blocks j).card : ℝ) ≤ (((n + z - 1) / z : ℕ) : ℝ) := by
          exact_mod_cast D.card_le j
        have hw'_nn : (0 : ℝ) ≤ (w' : ℝ) := Nat.cast_nonneg _
        have hW_cast : (W : ℝ) = 2 * (((n + z - 1) / z : ℕ) : ℝ) * (w' : ℝ) := by
          dsimp [W]; push_cast; ring
        nlinarith
      linarith
    obtain ⟨c, hcs, hcd, _, hca, hcw, hcc⟩ :=
      buildLayeredPiecewiseCircuit he hd hz hW_pos le_rfl D S
        (fun j ↦ (hwt j).trans hw'_le_W) hcomp hmargin
    refine ⟨c, ?_, hcd, hca, hcw, hcc⟩
    rw [hcs]
    have hsum_le : ∑ j : Fin z, (S j).size ≤ z * s' := by
      calc ∑ j : Fin z, (S j).size ≤ ∑ _j : Fin z, s' := Finset.sum_le_sum fun j _ ↦ hsize j
        _ = z * s' := by simp
    omega

/-- **Lemma 12 (divisible specialization)**: when `z ∣ n`, the weight bound simplifies directly
to `(2 * n / z) * w'`. -/
theorem lemma12_piecewise_circuit_of_dvd {n e d z s' w' : ℕ}
    {f : BitString n → BitString n → Bool}
    (he : 2 ≤ e) (hd : 2 ≤ d) (hz1 : 1 ≤ z) (hz : z ≤ (e - 1) * (d - 1)) (hdvd : z ∣ n)
    (D : PiecewiseDecomp n z f) (S : Fin z → NeuralSet (2 * n))
    (hsize : ∀ j, (S j).size ≤ s')
    (hwt : ∀ j, (S j).maxWeight ≤ w')
    (hsupp : ∀ j, (S j).SupportedOnBlock (D.blocks j))
    (hcomp : ∀ j a b, (S j).activeCount (combineInputs a b) = (D.pieces j a b).toNat) :
    ∃ c : Circuit WeightedThreshold.signature (2 * n) 1,
      c.size ≤ z * s' + 1 ∧
      c.depth ≤ d ∧
      WeightedThreshold.gateActivity c.program ≤ e ∧
      HasIntWeightsLe c.program ((2 * n / z) * w') ∧
      ComputesTwoPart c f := by
  obtain ⟨c, hcs, hcd, hca, hcw, hcc⟩ :=
    lemma12_piecewise_circuit he hd hz1 hz D S hsize hwt hsupp hcomp
  have hdiv : 2 * ((n + z - 1) / z) = 2 * n / z := by
    obtain ⟨k, rfl⟩ := hdvd
    have h1 : (z * k + z - 1) / z = k := by
      cases k with
      | zero =>
        simp only [mul_zero, zero_add]
        exact Nat.div_eq_of_lt (by omega)
      | succ k =>
        have : z * (k + 1) + z - 1 = z * (k + 1) + (z - 1) := by omega
        rw [this, Nat.mul_add_div (by omega : 0 < z), Nat.div_eq_of_lt (by omega), add_zero]
    rw [h1]
    have h2 : 2 * (z * k) = z * (2 * k) := by ring
    rw [h2, Nat.mul_div_right _ (by omega : 0 < z)]
  rw [hdiv] at hcw
  exact ⟨c, hcs, hcd, hca, hcw, hcc⟩

end Papers.lipics_mfcs_2023_85
