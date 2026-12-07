module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.Wigner
public import Papers.arxiv_2307_02059.ErgodicDecoupling

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Displacement Noise Decoupling, Phase-Space Filter Functions, and Ergodic Suppression

Displacement noise modification, Wigner phase-space filtering, and ergodic parity decoupling for
`arXiv:2307.02059v4`:

* Path-length cocycle `dispPathIncrement`, channel divisibility across partitions
  (`seqCompose_displaceChannel_partition`), and stochastic path-sum representation
  (Sec. 3.2, Eqs. `(24)–(29)`, `main.tex:225–259`).
* Alternating parity intervention protocol `dispProtocolA` factored via `seqInterleaved_split`,
  recovering `displaceChannel (∑ k, altSign k * α k)` (Sec. 3.3, Eqs. `(30)–(35)`,
  `main.tex:265–287`; Sec. 3.4, Eqs. `(53)–(56)`, `main.tex:393–428`), exact path-independent
  decoupling for even `n`, and parity-remainder behavior when all `n + 1` gates equal
  `parityChannel` on even `n`.
* 2D phase-space Fourier transform `phaseFourier`, inverse `phaseFourierInv`, inversion
  `phaseFourierInv_phaseFourier`, convolution theorem `phaseFourier_phaseConv`, and Wigner
  filter-function representation of random-displacement channels (Sec. 3.3, Eqs. `(36)–(40)`,
  `main.tex:291–319`, repaired Eqs. `(36)` and `(38)`).
* Ergodic parity decoupling: almost-sure Cesàro cancellation `ae_tendsto_altCesaro_zero`,
  pathwise trace-norm convergence `ae_tendsto_dispProtocolA_ergodic`, and ensemble-averaged
  convergence `tendsto_avg_dispProtocolA_ergodic` (Sec. 3.4, Eqs. `(57)–(58)`, `main.tex:425–433`).

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_02059.dispPathIncrement`, `seqCompose_displaceChannel_partition`
* `Papers.arxiv_2307_02059.altSign`, `dispProtocolA`, `seqInterleaved_dispProtocolA_eq`
* `Papers.arxiv_2307_02059.phaseFourier`, `phaseFourierInv`, `phaseConv`
* `Papers.arxiv_2307_02059.phaseFourierInv_phaseFourier`, `phaseFourier_phaseConv`
* `Papers.arxiv_2307_02059.wignerOp_randomUnitaryChannel_displaceOp`
* `Papers.arxiv_2307_02059.ae_tendsto_altCesaro_zero`, `ae_tendsto_dispProtocolA_ergodic`
* `Papers.arxiv_2307_02059.tendsto_avg_dispProtocolA_ergodic`

## Source correspondence

* `sec:intervention` (Eqs. `(24)–(29)`, `main.tex:225–259`): `dispPathIncrement`,
  `dispPathIncrement_add`, `displaceChannel_dispPathIncrement_comp`,
  `seqCompose_displaceChannel_partition`,
  `randomUnitaryChannel_seqCompose_displaceChannel_partition`.
* `sec:displacement-noise` (Eqs. `(30)–(35)`, `main.tex:265–287`): `altSign`, `dispProtocolA`,
  `seqInterleaved_dispProtocolA_eq`, `expectation_seqInterleaved_dispProtocolA`.
* `sec:displacement-noise` (Eqs. `(36)–(40)`, `main.tex:291–319`): `phaseFourier`,
  `phaseFourierInv`, `phaseConv`, `phaseFourierInv_phaseFourier`, `phaseFourier_phaseConv`,
  `wignerOp_randomUnitaryChannel_displaceOp`, `phaseConv_filter_eq_integral`.
* `sec:DD-picture-for-D` (Eqs. `(53)–(58)`, `main.tex:393–433`): `seqInterleaved_allParity_odd_eq`,
  `seqInterleaved_allParity_even_eq`, `seqInterleaved_dispProtocolA_const_even`,
  `ae_tendsto_altCesaro_zero`, `ae_tendsto_dispProtocolA_ergodic`,
  `tendsto_avg_dispProtocolA_ergodic`.

## Formalization Notes

* Eqs. `(36)` and `(38)` (`\label{eq:W_AD}`, `main.tex:293, 308`) inherit
  the sign `+∑ s_k α_k` from Eq. `(14)` (`main.tex:145`); the faithful Wigner shift proved in
  `wignerOp_randomUnitaryChannel_displaceOp` and `phaseConv_filter_eq_integral` has `-` signs
  `W_ρ(x₀ - √2 Re η, p₀ - √2 Im η)` and `2π κ` normalization.
* Eqs. `(54)–(55)` (`\label{eq:A-n-revisit}`, `main.tex:404–412`) swap
  the `even`/`odd` cases in `𝒜_n` and propose setting all `n + 1` interventions `𝒜_k = Π · Π`; as
  proved in `seqInterleaved_allParity_even_eq`, for even `n` this leaves a residual outer parity
  channel `Π ∘ 𝒟(∑ s_k α_k)` unless `𝒜_n = id` (`dispProtocolA`).
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

/-! ### Path cocycle and truncation of displacement channels (`main.tex:225–259`, Eqs. `(24)–(29)`)
-/

section PathCocycle

/-- Path-increment displacement parameter `∫_{a}^{b} α(t) dt` along a trajectory `α : ℝ → ℂ`
(Sec. 3.2, `main.tex:232`, Eq. `(25)`). -/
def dispPathIncrement (α : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ∫ t in a..b, α t

theorem dispPathIncrement_def (α : ℝ → ℂ) (a b : ℝ) :
    dispPathIncrement α a b = ∫ t in a..b, α t :=
  dispPathIncrement.eq_1 α a b

@[simp]
theorem dispPathIncrement_self (α : ℝ → ℂ) (a : ℝ) :
    dispPathIncrement α a a = 0 := by
  rw [dispPathIncrement_def, intervalIntegral.integral_same]

/-- Additivity of displacement path increments across adjacent intervals
(`main.tex:228–232`, Eqs. `(24)–(25)`). -/
theorem dispPathIncrement_add (α : ℝ → ℂ) {a b c : ℝ}
    (hab : IntervalIntegrable α volume a b) (hbc : IntervalIntegrable α volume b c) :
    dispPathIncrement α a b + dispPathIncrement α b c = dispPathIncrement α a c := by
  rw [dispPathIncrement_def, dispPathIncrement_def, dispPathIncrement_def]
  exact intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Divisibility of displacement channels across adjacent path segments. -/
theorem displaceChannel_dispPathIncrement_comp (α : ℝ → ℂ) {a b c : ℝ}
    (hab : IntervalIntegrable α volume a b) (hbc : IntervalIntegrable α volume b c) :
    (displaceChannel (dispPathIncrement α b c)).comp
        (displaceChannel (dispPathIncrement α a b)) =
      displaceChannel (dispPathIncrement α a c) := by
  rw [displaceChannel_add, add_comm, dispPathIncrement_add α hab hbc]

private lemma intervalIntegrable_dispPath (α : ℝ → ℂ) {n : ℕ} (ℓ : Fin (n + 1) → ℝ)
    (hint : ∀ k : Fin n, IntervalIntegrable α volume (ℓ k.castSucc) (ℓ k.succ)) :
    IntervalIntegrable α volume (ℓ 0) (ℓ (Fin.last n)) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ m ih =>
    have h0 : (Fin.castSucc (0 : Fin (m + 1)) : Fin (m + 2)) = 0 := rfl
    have hprev : IntervalIntegrable α volume (ℓ 0) (ℓ (Fin.last m).castSucc) := by
      rw [← h0]
      exact ih (fun k ↦ ℓ k.castSucc) fun k ↦ by
        rw [← Fin.succ_castSucc]
        exact hint k.castSucc
    exact hprev.trans (hint (Fin.last m))

/-- `n`-step path truncation identity for displacement channels (`main.tex:241`, Eq. `(26)`):
`∏_{k=0}^{n-1} 𝒟(∫_{ℓ_k}^{ℓ_{k+1}} α) = 𝒟(∫_{ℓ_0}^{ℓ_n} α)`. -/
theorem seqCompose_displaceChannel_partition {n : ℕ} (α : ℝ → ℂ) (ℓ : Fin (n + 1) → ℝ)
    (hint : ∀ k : Fin n, IntervalIntegrable α volume (ℓ k.castSucc) (ℓ k.succ)) :
    seqCompose (fun k : Fin n ↦
        displaceChannel (dispPathIncrement α (ℓ k.castSucc) (ℓ k.succ))) =
      displaceChannel (dispPathIncrement α (ℓ 0) (ℓ (Fin.last n))) := by
  induction n with
  | zero =>
    rw [seqCompose_zero]
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, dispPathIncrement_self, displaceChannel_zero]
  | succ m ih =>
    rw [seqCompose_succ]
    have h0 : (Fin.castSucc (0 : Fin (m + 1)) : Fin (m + 2)) = 0 := rfl
    have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have ih' := ih (fun k : Fin (m + 1) ↦ ℓ k.castSucc) fun k ↦ by
      rw [← Fin.succ_castSucc]
      exact hint k.castSucc
    have hsub : (fun k : Fin m ↦
        displaceChannel (dispPathIncrement α (ℓ k.castSucc.castSucc) (ℓ k.castSucc.succ))) =
        fun k : Fin m ↦
          displaceChannel (dispPathIncrement α (ℓ k.castSucc.castSucc) (ℓ k.succ.castSucc)) := by
      funext k
      rw [Fin.succ_castSucc]
    rw [hsub, ih', h0]
    have hint_prev : IntervalIntegrable α volume (ℓ 0) (ℓ (Fin.last m).castSucc) := by
      rw [← h0]
      exact intervalIntegrable_dispPath α (fun k : Fin (m + 1) ↦ ℓ k.castSucc) fun k ↦ by
        rw [← Fin.succ_castSucc]
        exact hint k.castSucc
    rw [← hlast_eq]
    exact displaceChannel_dispPathIncrement_comp α hint_prev (hint (Fin.last m))

/-- Stochastic path-sum representation of the partitioned displacement channel
(`main.tex:249`, Eq. `(28)`). -/
theorem randomUnitaryChannel_seqCompose_displaceChannel_partition
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (α : Ω → ℝ → ℂ) (ℓ : Fin (n + 1) → ℝ)
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (ρ : TraceClassEnd CVHilbert) :
    ∫ ω, seqCompose (fun k : Fin n ↦
        displaceChannel (dispPathIncrement (α ω) (ℓ k.castSucc) (ℓ k.succ))) ρ ∂μ =
      randomUnitaryChannel μ
        (fun ω ↦ displaceOp (dispPathIncrement (α ω) (ℓ 0) (ℓ (Fin.last n)))) ρ := by
  simp_rw [seqCompose_displaceChannel_partition _ ℓ (hint _), displaceChannel_def,
    randomUnitaryChannel_def]

end PathCocycle

/-! ### Alternating parity decoupling protocol (Eqs. `(30)–(35)`, `(53)–(56)`) -/

section ParityProtocol

/-- Alternating sign `s_k = (-1)^{k+1}` in 0-based indexing (`altSign 0 = -1`, `altSign 1 = 1`),
matching `(-1)^k` for `1 ≤ k ≤ n` in Eq. `(34)` (`main.tex:279`). -/
def altSign (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k + 1)

theorem altSign_def (k : ℕ) : altSign k = (-1 : ℝ) ^ (k + 1) :=
  altSign.eq_1 k

theorem altSign_even {k : ℕ} (hk : Even k) : altSign k = -1 := by
  rw [altSign_def]
  exact hk.add_one.neg_one_pow

theorem altSign_odd {k : ℕ} (hk : Odd k) : altSign k = 1 := by
  rw [altSign_def]
  exact hk.add_one.neg_one_pow

@[simp]
theorem altSign_add_two (k : ℕ) : altSign (k + 2) = altSign k := by
  rw [altSign_def, altSign_def, add_right_comm, pow_add]
  norm_num

/-- Sum of `altSign` over `Fin n`: `0` for even `n`, `-1` for odd `n`. -/
theorem sum_altSign_fin (n : ℕ) :
    (∑ k : Fin n, altSign k.val) = if Even n then 0 else -1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp
    · simp [altSign_def]
    · have hm : m < m + 2 := Nat.lt_add_of_pos_right two_pos
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih m hm, add_assoc]
      have hpair : altSign m + altSign (m + 1) = 0 := by
        rcases Nat.even_or_odd m with hm_even | hm_odd
        · rw [altSign_even hm_even, altSign_odd hm_even.add_one]; norm_num
        · rw [altSign_odd hm_odd, altSign_even hm_odd.add_one]; norm_num
      rw [hpair, add_zero]
      by_cases hm_ev : Even m <;> simp [hm_ev, Nat.even_add]

/-- Right-hand factor `ℳ_k` in the alternating parity decomposition `𝒜_k = ℳ_k ∘ 𝒩_k`
(Eq. `(53)`, `main.tex:397–400`). -/
def dispM (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val < n then
    if Even k.val then parityChannel else ContinuousLinearMap.id ℂ _
  else ContinuousLinearMap.id ℂ _

theorem dispM_def (n : ℕ) (k : Fin (n + 1)) :
    dispM n k = if k.val < n then
      if Even k.val then parityChannel else ContinuousLinearMap.id ℂ _
    else ContinuousLinearMap.id ℂ _ :=
  dispM.eq_1 n k

/-- Left-hand factor `𝒩_k` in the alternating parity decomposition `𝒜_k = ℳ_k ∘ 𝒩_k`
(Eq. `(53)`, `main.tex:393–396`). -/
def dispN (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val = 0 then ContinuousLinearMap.id ℂ _
  else if Odd k.val then parityChannel else ContinuousLinearMap.id ℂ _

theorem dispN_def (n : ℕ) (k : Fin (n + 1)) :
    dispN n k = if k.val = 0 then ContinuousLinearMap.id ℂ _
    else if Odd k.val then parityChannel else ContinuousLinearMap.id ℂ _ :=
  dispN.eq_1 n k

/-- Parity alternating intervention sequence `𝒜_k` on `TraceClassEnd CVHilbert`
(Eqs. `(53)–(54)`, `main.tex:392–408`): `𝒜₀ = Π` (for `n > 0`), `𝒜_k = Π` (`0 < k < n`), and
`𝒜_n = Π` (`Odd n`) or `id` (`Even n`). -/
def dispProtocolA (n : ℕ) (k : Fin (n + 1)) :
    TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  if k.val = 0 then
    if n = 0 then ContinuousLinearMap.id ℂ _ else parityChannel
  else if k.val < n then parityChannel
  else if Odd n then parityChannel else ContinuousLinearMap.id ℂ _

theorem dispProtocolA_def (n : ℕ) (k : Fin (n + 1)) :
    dispProtocolA n k =
      if k.val = 0 then
        if n = 0 then ContinuousLinearMap.id ℂ _ else parityChannel
      else if k.val < n then parityChannel
      else if Odd n then parityChannel else ContinuousLinearMap.id ℂ _ :=
  dispProtocolA.eq_1 n k

theorem isTraceClassCPTP_dispProtocolA (n : ℕ) (k : Fin (n + 1)) :
    IsTraceClassCPTP (dispProtocolA n k) := by
  rw [dispProtocolA_def]
  split_ifs <;> first | exact TauCeti.isTraceClassCPTP_id | exact isTraceClassCPTP_parityChannel

private lemma dispM_comp_dispN_eq (n : ℕ) (k : Fin (n + 1)) :
    dispProtocolA n k = (dispM n k).comp (dispN n k) := by
  rw [dispProtocolA_def, dispM_def, dispN_def]
  by_cases hk0 : k.val = 0
  · by_cases hn0 : n = 0
    · simp [hk0, hn0]
    · have hlt : 0 < n := Nat.pos_of_ne_zero hn0
      simp [hk0, hn0, hlt]
  · by_cases hkn : k.val < n
    · rcases Nat.even_or_odd k.val with hk_even | hk_odd
      · have hk_not_odd : ¬Odd k.val := Nat.not_odd_iff_even.mpr hk_even
        simp [hk0, hkn, hk_even, hk_not_odd]
      · have hk_not_even : ¬Even k.val := Nat.not_even_iff_odd.mpr hk_odd
        simp [hk0, hkn, hk_odd, hk_not_even]
    · have hkn_eq : k.val = n := by omega
      have hn0 : n ≠ 0 := hkn_eq ▸ hk0
      simp [hkn_eq, hn0]

private lemma dispN_zero (n : ℕ) :
    dispN n 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  simp [dispN_def]

private lemma dispM_last (n : ℕ) :
    dispM n (Fin.last n) = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  simp [dispM_def]

private lemma dispStep_eq (n : ℕ) (α : Fin n → ℂ) (k : Fin n) :
    ((dispN n k.succ).comp (displaceChannel (α k))).comp (dispM n k.castSucc) =
      displaceChannel ((altSign k.val : ℂ) * α k) := by
  have h1 : dispN n k.succ =
      if Odd (k.val + 1) then parityChannel else ContinuousLinearMap.id ℂ _ := by
    rw [dispN_def]
    simp [Fin.val_succ]
  have h2 : dispM n k.castSucc =
      if Even k.val then parityChannel else ContinuousLinearMap.id ℂ _ := by
    rw [dispM_def]
    simp [Fin.val_castSucc, k.isLt]
  rw [h1, h2]
  rcases Nat.even_or_odd k.val with hk_even | hk_odd
  · simp [hk_even, hk_even.add_one, parityChannel_comp_displaceChannel_comp_parityChannel,
      altSign_even hk_even]
  · have hno : ¬Odd (k.val + 1) := Nat.not_odd_iff_even.mpr hk_odd.add_one
    have hne : ¬Even k.val := Nat.not_even_iff_odd.mpr hk_odd
    simp [hne, hno, altSign_odd hk_odd]

/-- Sequential composition of displacement channels equals displacement by the sum. -/
theorem seqCompose_displaceChannel (n : ℕ) (β : Fin n → ℂ) :
    seqCompose (fun k : Fin n ↦ displaceChannel (β k)) = displaceChannel (∑ k : Fin n, β k) := by
  induction n with
  | zero => simp [seqCompose_zero]
  | succ m ih =>
    rw [seqCompose_succ, ih (fun k : Fin m ↦ β k.castSucc), displaceChannel_add, add_comm,
      Fin.sum_univ_castSucc]

/-- Interleaved alternating-parity protocol reduces to a single signed-sum displacement channel
(`main.tex:282`, Eq. `(34)`): `seqInterleaved (dispProtocolA n) (𝒟 ∘ α) = 𝒟 (∑ k, altSign k * α k)`.
-/
theorem seqInterleaved_dispProtocolA_eq (n : ℕ) (α : Fin n → ℂ) :
    seqInterleaved (dispProtocolA n) (fun k ↦ displaceChannel (α k)) =
      displaceChannel (∑ k : Fin n, (altSign k.val : ℂ) * α k) := by
  rw [seqInterleaved_split (dispProtocolA n) (dispM n) (dispN n) _
    (dispM_comp_dispN_eq n) (dispN_zero n) (dispM_last n)]
  simp_rw [dispStep_eq]
  exact seqCompose_displaceChannel n _

/-- When `n` is odd, all `n + 1` interventions in `dispProtocolA n` equal `parityChannel`, so
applying `parityChannel` at every step yields `𝒟 (∑ k, altSign k * α k)`
(`main.tex:411`, Eq. `(55)`). -/
theorem seqInterleaved_allParity_odd_eq {n : ℕ} (hn : Odd n) (α : Fin n → ℂ) :
    seqInterleaved (fun _ : Fin (n + 1) ↦ parityChannel) (fun k ↦ displaceChannel (α k)) =
      displaceChannel (∑ k : Fin n, (altSign k.val : ℂ) * α k) := by
  have hn0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hn
  have hA : dispProtocolA n = fun _ : Fin (n + 1) ↦ parityChannel := by
    funext k
    simp [dispProtocolA_def, hn0, hn]
  rw [← hA]
  exact seqInterleaved_dispProtocolA_eq n α

/-- When `n` is even, applying `parityChannel` at all `n + 1` intervention sites leaves one outer
parity channel `Π ∘ 𝒟(∑ k, altSign k * α k)`. -/
theorem seqInterleaved_allParity_even_eq {n : ℕ} (hn : Even n) (α : Fin n → ℂ) :
    seqInterleaved (fun _ : Fin (n + 1) ↦ parityChannel) (fun k ↦ displaceChannel (α k)) =
      parityChannel.comp (displaceChannel (∑ k : Fin n, (altSign k.val : ℂ) * α k)) := by
  rcases n with _ | m
  · simp [seqInterleaved_zero]
  · rw [seqInterleaved_succ]
    have hm1_odd : ¬Odd (m + 1) := Nat.not_odd_iff_even.mpr hn
    have hA_last : dispProtocolA (m + 1) (Fin.last (m + 1)) =
        ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
      simp [dispProtocolA_def, hm1_odd]
    have hA_cast : ∀ k : Fin (m + 1), dispProtocolA (m + 1) k.castSucc = parityChannel := by
      intro k
      rw [dispProtocolA_def]
      simp [Fin.val_castSucc, k.isLt]
    have hprot : seqInterleaved (dispProtocolA (m + 1)) (fun k ↦ displaceChannel (α k)) =
        (displaceChannel (α (Fin.last m))).comp
          (seqInterleaved (fun _ : Fin (m + 1) ↦ parityChannel)
            (fun k : Fin m ↦ displaceChannel (α k.castSucc))) := by
      rw [seqInterleaved_succ, hA_last, ContinuousLinearMap.id_comp]
      congr 1
      simp_rw [hA_cast]
    rw [← seqInterleaved_dispProtocolA_eq (m + 1) α, hprot, ContinuousLinearMap.comp_assoc]

/-- Complete decoupling for path-independent displacement noise (`α_k = α₀`) and even `n`
(Sec. 3.4, `main.tex:420–427`, Eq. `(56)`): `n = 2` (a single midpoint parity pulse plus initial
parity) already gives `id`. -/
theorem seqInterleaved_dispProtocolA_const_even {n : ℕ} (hn : Even n) (α₀ : ℂ) :
    seqInterleaved (dispProtocolA n) (fun _ : Fin n ↦ displaceChannel α₀) =
      ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [seqInterleaved_dispProtocolA_eq, ← Finset.sum_mul]
  have hsum : (∑ k : Fin n, (altSign k.val : ℂ)) = 0 := by
    have hr : ∑ k : Fin n, altSign k.val = 0 := by
      rw [sum_altSign_fin n, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    exact_mod_cast hr
  rw [hsum, zero_mul, displaceChannel_zero]

/-- Expectation of the alternating-parity displacement channel as a single random-unitary
displacement channel (`main.tex:286`, Eq. `(35)`). -/
theorem expectation_seqInterleaved_dispProtocolA {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} (α : Fin n → Ω → ℂ) (ρ : TraceClassEnd CVHilbert) :
    ∫ ω, seqInterleaved (dispProtocolA n) (fun k ↦ displaceChannel (α k ω)) ρ ∂μ =
      randomUnitaryChannel μ
        (fun ω ↦ displaceOp (∑ k : Fin n, (altSign k.val : ℂ) * α k ω)) ρ := by
  simp_rw [seqInterleaved_dispProtocolA_eq, displaceChannel_def, randomUnitaryChannel_def]

end ParityProtocol

/-! ### 2D phase-space Fourier transform, convolution, and filter functions
(`main.tex:291–319`, Eqs. `(36)–(40)`) -/

section PhaseSpaceFourier

/-- 2D phase-space Fourier transform
`𝔉[f](ξ, ζ) = (2π)⁻¹ ∫ exp(i (x ξ + p ζ)) f(x, p) dx dp` (Sec. 3.3, `main.tex:299`, Eq. `(37)`).
-/
def phaseFourier (f : ℝ × ℝ → ℂ) (ξ ζ : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) *
    ∫ q : ℝ × ℝ, Complex.exp (Complex.I * ((q.1 * ξ + q.2 * ζ : ℝ) : ℂ)) * f q

theorem phaseFourier_def (f : ℝ × ℝ → ℂ) (ξ ζ : ℝ) :
    phaseFourier f ξ ζ = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ q : ℝ × ℝ, Complex.exp (Complex.I * ((q.1 * ξ + q.2 * ζ : ℝ) : ℂ)) * f q :=
  phaseFourier.eq_1 f ξ ζ

/-- 2D phase-space inverse Fourier transform
`𝔉⁻¹[g](x, p) = (2π)⁻¹ ∫ exp(-i (x ξ + p ζ)) g(ξ, ζ) dξ dζ`
(Sec. 3.3, `main.tex:304`, inverse of Eq. `(37)`). -/
def phaseFourierInv (g : ℝ × ℝ → ℂ) (x p : ℝ) : ℂ :=
  ((2 * Real.pi : ℂ)⁻¹) *
    ∫ q : ℝ × ℝ, Complex.exp (-Complex.I * ((x * q.1 + p * q.2 : ℝ) : ℂ)) * g q

theorem phaseFourierInv_def (g : ℝ × ℝ → ℂ) (x p : ℝ) :
    phaseFourierInv g x p = ((2 * Real.pi : ℂ)⁻¹) *
      ∫ q : ℝ × ℝ, Complex.exp (-Complex.I * ((x * q.1 + p * q.2 : ℝ) : ℂ)) * g q :=
  phaseFourierInv.eq_1 g x p

/-- 2D phase-space convolution `(f ∗ g)(x, p) = ∫ f(q) g(x - q₁, p - q₂) dq`
(`main.tex:302`, used in Eq. `(38)`). -/
def phaseConv (f g : ℝ × ℝ → ℂ) (x p : ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, f q * g (x - q.1, p - q.2)

theorem phaseConv_def (f g : ℝ × ℝ → ℂ) (x p : ℝ) :
    phaseConv f g x p = ∫ q : ℝ × ℝ, f q * g (x - q.1, p - q.2) :=
  phaseConv.eq_1 f g x p

theorem phaseFourierInv_eq_phaseFourier_neg (g : ℝ × ℝ → ℂ) (x p : ℝ) :
    phaseFourierInv g x p = phaseFourier g (-x) (-p) := by
  rw [phaseFourierInv_def, phaseFourier_def]
  congr 2
  ext q
  congr 2
  push_cast
  ring

private def e2Equiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ)

private lemma measurePreserving_e2Equiv :
    MeasurePreserving e2Equiv (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ)

private lemma e2Equiv_apply (v : EuclideanSpace ℝ (Fin 2)) : e2Equiv v = (v 0, v 1) := rfl

private lemma e2Equiv_symm_apply (x p : ℝ) :
    e2Equiv.symm (x, p) = WithLp.toLp 2 ![x, p] := by
  ext i
  fin_cases i <;> rfl

private lemma inner_e2Equiv_symm (v : EuclideanSpace ℝ (Fin 2)) (x p : ℝ) :
    ⟪v, e2Equiv.symm (x, p)⟫_ℝ = v 0 * x + v 1 * p := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, e2Equiv_symm_apply]
  simp [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma e2Equiv_sub (u v : EuclideanSpace ℝ (Fin 2)) :
    e2Equiv (u - v) = ((e2Equiv u).1 - (e2Equiv v).1, (e2Equiv u).2 - (e2Equiv v).2) :=
  rfl

private lemma e2Equiv_continuous : Continuous e2Equiv := by
  refine Continuous.prodMk ?_ ?_ <;> exact (EuclideanSpace.proj (𝕜 := ℝ) _).continuous

private lemma fourierInv_e2Equiv (f : ℝ × ℝ → ℂ) (ξ ζ : ℝ) :
    𝓕⁻ (fun v : EuclideanSpace ℝ (Fin 2) ↦ f (e2Equiv v))
        ((2 * Real.pi)⁻¹ • e2Equiv.symm (ξ, ζ)) =
      (2 * Real.pi : ℂ) * phaseFourier f ξ ζ := by
  rw [Real.fourierInv_eq', phaseFourier_def]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul, ← measurePreserving_e2Equiv.integral_comp']
  refine integral_congr_ae (ae_of_all volume fun v ↦ ?_)
  have hin : 2 * Real.pi * ⟪v, (2 * Real.pi)⁻¹ • e2Equiv.symm (ξ, ζ)⟫_ℝ =
      (e2Equiv v).1 * ξ + (e2Equiv v).2 * ζ := by
    rw [inner_smul_right, inner_e2Equiv_symm, e2Equiv_apply]
    field_simp [Real.pi_ne_zero]
  dsimp only
  rw [hin, smul_eq_mul, mul_comm Complex.I]

private lemma fourier_e2Equiv_eq (f : ℝ × ℝ → ℂ) (ξ ζ : ℝ) :
    𝓕 (fun v : EuclideanSpace ℝ (Fin 2) ↦ f (e2Equiv v))
        ((2 * Real.pi)⁻¹ • e2Equiv.symm (ξ, ζ)) =
      (2 * Real.pi : ℂ) * phaseFourier f (-ξ) (-ζ) := by
  have h := Real.fourierInv_eq_fourier_neg (fun v : EuclideanSpace ℝ (Fin 2) ↦ f (e2Equiv v))
    (-((2 * Real.pi)⁻¹ • e2Equiv.symm (ξ, ζ)))
  rw [neg_neg] at h
  rw [← h]
  have hneg : -((2 * Real.pi)⁻¹ • e2Equiv.symm (ξ, ζ)) =
      (2 * Real.pi)⁻¹ • e2Equiv.symm (-ξ, -ζ) := by
    ext i
    fin_cases i <;> simp [e2Equiv_symm_apply]
  rw [hneg]
  exact fourierInv_e2Equiv f (-ξ) (-ζ)

private def negProdEquiv : (ℝ × ℝ) ≃ᵐ ℝ × ℝ where
  toEquiv := Equiv.neg (ℝ × ℝ)
  measurable_toFun := measurable_neg
  measurable_invFun := measurable_neg

private lemma negProdEquiv_apply (q : ℝ × ℝ) : negProdEquiv q = (-q.1, -q.2) := rfl

private lemma measurePreserving_negProdEquiv :
    MeasurePreserving negProdEquiv (volume : Measure (ℝ × ℝ)) volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))

/-- 2D Fourier inversion formula `𝔉⁻¹[𝔉[f]] = f` for continuous `f ∈ L¹(ℝ²)` with
`𝔉[f] ∈ L¹(ℝ²)` (`main.tex:299–304`, Eqs. `(37), (39)`). -/
theorem phaseFourierInv_phaseFourier {f : ℝ × ℝ → ℂ} (hcont : Continuous f)
    (hf : Integrable f volume)
    (hFf : Integrable (fun q : ℝ × ℝ ↦ phaseFourier f q.1 q.2) volume)
    (x p : ℝ) :
    phaseFourierInv (fun q : ℝ × ℝ ↦ phaseFourier f q.1 q.2) x p = f (x, p) := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ f (e2Equiv v)
  have hF_cont : Continuous F := hcont.comp e2Equiv_continuous
  have hF_int : Integrable F volume :=
    (measurePreserving_e2Equiv.integrable_comp_emb e2Equiv.measurableEmbedding).2 hf
  have hFf_neg : Integrable (fun q : ℝ × ℝ ↦ phaseFourier f (-q.1) (-q.2)) volume :=
    (measurePreserving_negProdEquiv.integrable_comp_emb negProdEquiv.measurableEmbedding).2 hFf
  have h2pi_real : (2 * Real.pi)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hFF_int : Integrable (𝓕 F) volume := by
    have h1 : Integrable (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (2 * Real.pi : ℂ) * phaseFourier f (-(e2Equiv q).1) (-(e2Equiv q).2)) volume :=
      ((measurePreserving_e2Equiv.integrable_comp_emb
        e2Equiv.measurableEmbedding).2 hFf_neg).const_mul _
    have h2 : Integrable (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (𝓕 F) ((2 * Real.pi)⁻¹ • q)) volume := by
      refine h1.congr (ae_of_all volume fun q ↦ ?_)
      dsimp only
      calc (2 * Real.pi : ℂ) * phaseFourier f (-(e2Equiv q).1) (-(e2Equiv q).2)
          = 𝓕 F ((2 * Real.pi)⁻¹ • e2Equiv.symm ((e2Equiv q).1, (e2Equiv q).2)) :=
            (fourier_e2Equiv_eq f (e2Equiv q).1 (e2Equiv q).2).symm
        _ = 𝓕 F ((2 * Real.pi)⁻¹ • q) := by simp
    exact (MeasureTheory.integrable_comp_smul_iff
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (𝓕 F) h2pi_real).1 h2
  have hinv := congrFun (hF_cont.fourier_fourierInv_eq hF_int hFF_int) (e2Equiv.symm (x, p))
  have hF_eval : F (e2Equiv.symm (x, p)) = f (x, p) := by simp [F]
  rw [hF_eval] at hinv
  rw [← hinv, Real.fourier_eq', phaseFourierInv_def]
  have hcomp := MeasureTheory.Measure.integral_comp_smul
    (fun w : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪w, e2Equiv.symm (x, p)⟫_ℝ) * Complex.I) * (𝓕⁻ F w))
    (2 * Real.pi)⁻¹ (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv,
    abs_of_pos (pow_pos (mul_pos two_pos Real.pi_pos) 2), Complex.real_smul] at hcomp
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hI_eq : ∫ w : EuclideanSpace ℝ (Fin 2),
      Complex.exp (↑(-2 * Real.pi * ⟪w, e2Equiv.symm (x, p)⟫_ℝ) * Complex.I) • 𝓕⁻ F w =
      ((2 * Real.pi : ℂ) ^ 2)⁻¹ * ∫ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (↑(-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • v, e2Equiv.symm (x, p)⟫_ℝ) *
          Complex.I) * 𝓕⁻ F ((2 * Real.pi)⁻¹ • v) := by
    have hcomp' : (∫ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (↑(-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • v, e2Equiv.symm (x, p)⟫_ℝ) *
          Complex.I) * 𝓕⁻ F ((2 * Real.pi)⁻¹ • v)) =
        ((2 * Real.pi : ℂ) ^ 2) * ∫ w : EuclideanSpace ℝ (Fin 2),
          Complex.exp (↑(-2 * Real.pi * ⟪w, e2Equiv.symm (x, p)⟫_ℝ) * Complex.I) • 𝓕⁻ F w := by
      simpa [smul_eq_mul] using hcomp
    rw [hcomp', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 h2pi_ne), one_mul]
  have hmatch : ∫ v : EuclideanSpace ℝ (Fin 2),
      Complex.exp (↑(-2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • v, e2Equiv.symm (x, p)⟫_ℝ) *
        Complex.I) * 𝓕⁻ F ((2 * Real.pi)⁻¹ • v) =
      (2 * Real.pi : ℂ) * ∫ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (-Complex.I * ((x * (e2Equiv v).1 + p * (e2Equiv v).2 : ℝ) : ℂ)) *
          phaseFourier f (e2Equiv v).1 (e2Equiv v).2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun v ↦ ?_)
    have hv : v = e2Equiv.symm ((e2Equiv v).1, (e2Equiv v).2) := by simp
    have hfourier : 𝓕⁻ F ((2 * Real.pi)⁻¹ • v) =
        (2 * Real.pi : ℂ) * phaseFourier f (e2Equiv v).1 (e2Equiv v).2 := by
      conv_lhs => rw [hv]
      exact fourierInv_e2Equiv f (e2Equiv v).1 (e2Equiv v).2
    have hin : -2 * Real.pi * ⟪(2 * Real.pi)⁻¹ • v, e2Equiv.symm (x, p)⟫_ℝ =
        -(x * (e2Equiv v).1 + p * (e2Equiv v).2) := by
      simp only [inner_smul_left, starRingEnd_apply, star_trivial, inner_e2Equiv_symm,
        e2Equiv_apply]
      field_simp [Real.pi_ne_zero]
    dsimp only
    rw [hfourier, hin]
    have hexp_eq : Complex.exp (((-(x * (e2Equiv v).1 + p * (e2Equiv v).2) : ℝ) : ℂ) *
        Complex.I) = Complex.exp (-Complex.I * ((x * (e2Equiv v).1 +
          p * (e2Equiv v).2 : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    ring
  rw [hI_eq, hmatch, ← measurePreserving_e2Equiv.integral_comp']
  field_simp [h2pi_ne]

/-- Forward Fourier inversion `𝔉[𝔉⁻¹[g]] = g` for continuous `g ∈ L¹(ℝ²)` with
`𝔉⁻¹[g] ∈ L¹(ℝ²)`. -/
theorem phaseFourier_phaseFourierInv {g : ℝ × ℝ → ℂ} (hcont : Continuous g)
    (hg : Integrable g volume)
    (hFg : Integrable (fun q : ℝ × ℝ ↦ phaseFourierInv g q.1 q.2) volume)
    (ξ ζ : ℝ) :
    phaseFourier (fun q : ℝ × ℝ ↦ phaseFourierInv g q.1 q.2) ξ ζ = g (ξ, ζ) := by
  have hFg_comp : (fun q : ℝ × ℝ ↦ phaseFourier g q.1 q.2) =
      (fun q : ℝ × ℝ ↦ phaseFourierInv g q.1 q.2) ∘ negProdEquiv :=
    funext fun q ↦ by
      rw [Function.comp_apply, negProdEquiv_apply, phaseFourierInv_eq_phaseFourier_neg, neg_neg,
        neg_neg]
  have hFg' : Integrable (fun q : ℝ × ℝ ↦ phaseFourier g q.1 q.2) volume := by
    rw [hFg_comp]
    exact (measurePreserving_negProdEquiv.integrable_comp_emb
      negProdEquiv.measurableEmbedding).2 hFg
  rw [phaseFourier_def]
  have heq : ∫ q : ℝ × ℝ,
      Complex.exp (Complex.I * ((q.1 * ξ + q.2 * ζ : ℝ) : ℂ)) * phaseFourierInv g q.1 q.2 =
      ∫ q : ℝ × ℝ,
        Complex.exp (-Complex.I * ((ξ * q.1 + ζ * q.2 : ℝ) : ℂ)) * phaseFourier g q.1 q.2 := by
    rw [← measurePreserving_negProdEquiv.integral_comp'
      (g := fun q : ℝ × ℝ ↦
        Complex.exp (Complex.I * ((q.1 * ξ + q.2 * ζ : ℝ) : ℂ)) * phaseFourierInv g q.1 q.2)]
    refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [negProdEquiv_apply, phaseFourierInv_eq_phaseFourier_neg, neg_neg, neg_neg]
    congr 2
    push_cast
    ring
  rw [heq, ← phaseFourierInv_def]
  exact phaseFourierInv_phaseFourier hcont hg hFg' ξ ζ

/-- 2D Fourier convolution theorem `𝔉[f ∗ g] = 2π 𝔉[f] 𝔉[g]` (`main.tex:302–308`, Eq. `(38)`). -/
theorem phaseFourier_phaseConv {f g : ℝ × ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ ζ : ℝ) :
    phaseFourier (fun q : ℝ × ℝ ↦ phaseConv f g q.1 q.2) ξ ζ =
      (2 * Real.pi : ℂ) * phaseFourier f ξ ζ * phaseFourier g ξ ζ := by
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ f (e2Equiv v)
  let G : EuclideanSpace ℝ (Fin 2) → ℂ := fun v ↦ g (e2Equiv v)
  have hF : Integrable F volume :=
    (measurePreserving_e2Equiv.integrable_comp_emb e2Equiv.measurableEmbedding).2 hf
  have hG : Integrable G volume :=
    (measurePreserving_e2Equiv.integrable_comp_emb e2Equiv.measurableEmbedding).2 hg
  have hconv : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      F p.2 * G (p.1 - p.2)) (volume.prod volume) :=
    hF.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hG
  have hkern : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (((e2Equiv p.1).1 * ξ + (e2Equiv p.1).2 * ζ : ℝ) : ℂ)) *
        (F p.2 * G (p.1 - p.2))) (volume.prod volume) := by
    refine hconv.bdd_mul (c := 1) ?_ (ae_of_all _ fun p ↦ ?_)
    · have hc : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I *
            (((e2Equiv p.1).1 * ξ + (e2Equiv p.1).2 * ζ : ℝ) : ℂ))) := by
        have hlin : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ((e2Equiv p.1).1 * ξ + (e2Equiv p.1).2 * ζ : ℝ)) :=
          ((continuous_fst.comp (e2Equiv_continuous.comp continuous_fst)).mul
            continuous_const).add
            ((continuous_snd.comp (e2Equiv_continuous.comp continuous_fst)).mul continuous_const)
        exact Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp hlin))
      exact hc.aestronglyMeasurable
    · rw [show Complex.I * (((e2Equiv p.1).1 * ξ + (e2Equiv p.1).2 * ζ : ℝ) : ℂ) =
        (((e2Equiv p.1).1 * ξ + (e2Equiv p.1).2 * ζ : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I]
  have hconv_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      phaseConv f g (e2Equiv u).1 (e2Equiv u).2 =
        ∫ v : EuclideanSpace ℝ (Fin 2), F v * G (u - v) := fun u ↦ by
    rw [phaseConv_def, ← measurePreserving_e2Equiv.integral_comp']
    rfl
  rw [phaseFourier_def, phaseFourier_def, phaseFourier_def,
    ← measurePreserving_e2Equiv.integral_comp',
    ← measurePreserving_e2Equiv.integral_comp' (g := fun q ↦ _ * f q),
    ← measurePreserving_e2Equiv.integral_comp' (g := fun q ↦ _ * g q)]
  have h1 : ∫ u : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (((e2Equiv u).1 * ξ + (e2Equiv u).2 * ζ : ℝ) : ℂ)) *
        phaseConv f g (e2Equiv u).1 (e2Equiv u).2 =
      ∫ u : EuclideanSpace ℝ (Fin 2), ∫ v : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (((e2Equiv u).1 * ξ + (e2Equiv u).2 * ζ : ℝ) : ℂ)) *
          (F v * G (u - v)) := by
    refine integral_congr_ae (ae_of_all volume fun u ↦ ?_)
    dsimp only
    rw [hconv_eq u, ← integral_const_mul]
  have h2 : ∫ v : EuclideanSpace ℝ (Fin 2), ∫ u : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (((e2Equiv u).1 * ξ + (e2Equiv u).2 * ζ : ℝ) : ℂ)) *
        (F v * G (u - v)) =
      ∫ v : EuclideanSpace ℝ (Fin 2),
        (Complex.exp (Complex.I * (((e2Equiv v).1 * ξ + (e2Equiv v).2 * ζ : ℝ) : ℂ)) * F v) *
          ∫ w : EuclideanSpace ℝ (Fin 2),
            Complex.exp (Complex.I * (((e2Equiv w).1 * ξ + (e2Equiv w).2 * ζ : ℝ) : ℂ)) *
              G w := by
    refine integral_congr_ae (ae_of_all volume fun v ↦ ?_)
    have hshift := integral_sub_right_eq_self
      (fun w : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * ((((e2Equiv w).1 + (e2Equiv v).1) * ξ +
          ((e2Equiv w).2 + (e2Equiv v).2) * ζ : ℝ) : ℂ)) * (F v * G w)) v (μ := volume)
    have hshift_eq : ∫ u : EuclideanSpace ℝ (Fin 2),
        Complex.exp (Complex.I * (((e2Equiv u).1 * ξ + (e2Equiv u).2 * ζ : ℝ) : ℂ)) *
          (F v * G (u - v)) =
        ∫ w : EuclideanSpace ℝ (Fin 2),
          Complex.exp (Complex.I * ((((e2Equiv w).1 + (e2Equiv v).1) * ξ +
            ((e2Equiv w).2 + (e2Equiv v).2) * ζ : ℝ) : ℂ)) * (F v * G w) := by
      rw [← hshift]
      refine integral_congr_ae (ae_of_all volume fun u ↦ ?_)
      simp [e2Equiv_apply]
    dsimp only
    rw [hshift_eq, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all volume fun w ↦ ?_)
    have hexp : Complex.exp (Complex.I * ((((e2Equiv w).1 + (e2Equiv v).1) * ξ +
          ((e2Equiv w).2 + (e2Equiv v).2) * ζ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((e2Equiv v).1 * ξ + (e2Equiv v).2 * ζ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (((e2Equiv w).1 * ξ + (e2Equiv w).2 * ζ : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    dsimp only
    rw [hexp]
    ring
  rw [h1, integral_integral_swap hkern, h2, integral_mul_const]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  field_simp [h2pi]
  dsimp only [Function.comp_def, F, G]
  congr 1
  refine integral_congr_ae (ae_of_all volume fun w ↦ ?_)
  dsimp only
  congr 2
  push_cast
  ring

private def wignerEvalCLM (x₀ p₀ : ℝ) : TraceClassEnd CVHilbert →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun σ ↦ wignerOp σ x₀ p₀
      map_add' := fun σ₁ σ₂ ↦ wignerOp_add σ₁ σ₂ x₀ p₀
      map_smul' := fun c σ ↦ wignerOp_smul c σ x₀ p₀ }
    Real.pi⁻¹ (fun σ ↦ norm_wignerOp_le σ x₀ p₀)

/-- Wigner representation of a random-displacement channel
(repaired `main.tex:293, 306`, Eq. `(36)`):
`W_{ℰ[ρ]}(x₀, p₀) = ∫ W_ρ(x₀ - √2 Re η(ω), p₀ - √2 Im η(ω)) dμ(ω)`. -/
theorem wignerOp_randomUnitaryChannel_displaceOp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {η : Ω → ℂ} (hη : AEMeasurable η μ)
    (ρ : TraceClassEnd CVHilbert) (x₀ p₀ : ℝ) :
    wignerOp (randomUnitaryChannel μ (fun ω ↦ displaceOp (η ω)) ρ) x₀ p₀ =
      ∫ ω, wignerOp ρ (x₀ - Real.sqrt 2 * (η ω).re) (p₀ - Real.sqrt 2 * (η ω).im) ∂μ := by
  have hmeas := aestronglyMeasurable_unitaryConjOfEquiv_of_continuous μ displaceOp
    continuous_displaceOp hη ρ
  have hint := integrable_unitaryConjOfEquiv μ (fun ω ↦ displaceOp (η ω)) ρ hmeas
  rw [randomUnitaryChannel_def]
  change wignerEvalCLM x₀ p₀ (∫ ω, unitaryConjOfEquiv (displaceOp (η ω)) ρ ∂μ) = _
  rw [← (wignerEvalCLM x₀ p₀).integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
  dsimp only [wignerEvalCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← displaceChannel_def]
  have hcoord : phaseCoord (Real.sqrt 2 * (η ω).re) (Real.sqrt 2 * (η ω).im) = η ω := by
    apply Complex.ext <;> [rw [phaseCoord_re]; rw [phaseCoord_im]] <;>
      exact mul_div_cancel_left₀ _ (Real.sqrt_pos.2 zero_lt_two).ne'
  conv_lhs => rw [← hcoord]
  exact wignerOp_displaceChannel _ _ ρ x₀ p₀

/-- Filter convolution identity (repaired `main.tex:308`, Eq. `(38)`): when `f_n = 2π κ`,
`(2π)⁻¹ (f_n ∗ W_ρ)(x₀, p₀) = ∫ κ(q) W_ρ(x₀ - q₁, p₀ - q₂) dq`. -/
theorem phaseConv_filter_eq_integral (f_n κ : ℝ × ℝ → ℂ)
    (hf : ∀ q, f_n q = (2 * Real.pi : ℂ) * κ q)
    (ρ : TraceClassEnd CVHilbert) (x₀ p₀ : ℝ) :
    ((2 * Real.pi : ℂ)⁻¹) * phaseConv f_n (fun q ↦ wignerOp ρ q.1 q.2) x₀ p₀ =
      ∫ q : ℝ × ℝ, κ q * wignerOp ρ (x₀ - q.1) (p₀ - q.2) := by
  rw [phaseConv_def]
  have heq : (fun q : ℝ × ℝ ↦ f_n q * wignerOp ρ (x₀ - q.1) (p₀ - q.2)) =
      fun q : ℝ × ℝ ↦ (2 * Real.pi : ℂ) * (κ q * wignerOp ρ (x₀ - q.1) (p₀ - q.2)) := by
    funext q; rw [hf q, mul_assoc]
  rw [heq, integral_const_mul, ← mul_assoc]
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  rw [inv_mul_cancel₀ h2pi, one_mul]

/-- Wigner convolution identity for a displacement-noise law with density `κ` on `ℝ²`
(repaired `main.tex:308`, Eq. `(38)`): `W_{ℰ[ρ]}(x₀, p₀) = (2π)⁻¹ ((2π κ) ∗ W_ρ)(x₀, p₀)`. -/
theorem wignerOp_randomUnitaryChannel_withDensity {κ : ℝ × ℝ → ℝ}
    (hκ_nonneg : ∀ q, 0 ≤ κ q) (hκ_int : Integrable κ volume)
    (ρ : TraceClassEnd CVHilbert) (x₀ p₀ : ℝ) :
    wignerOp (randomUnitaryChannel (volume.withDensity fun q ↦ ENNReal.ofReal (κ q))
        (fun q ↦ displaceOp (phaseCoord q.1 q.2)) ρ) x₀ p₀ =
      ((2 * Real.pi : ℂ)⁻¹) *
        phaseConv (fun q ↦ (2 * Real.pi : ℂ) * (κ q : ℂ)) (fun q ↦ wignerOp ρ q.1 q.2)
          x₀ p₀ := by
  let κnn : ℝ × ℝ → ℝ≥0 := fun q ↦ (κ q).toNNReal
  have hμ_eq : (volume.withDensity fun q ↦ ENNReal.ofReal (κ q)) =
      volume.withDensity (fun q : ℝ × ℝ ↦ (κnn q : ℝ≥0∞)) := rfl
  let μ : Measure (ℝ × ℝ) := volume.withDensity (fun q ↦ ENNReal.ofReal (κ q))
  have _instFin : IsFiniteMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        exact hκ_int.lintegral_lt_top⟩
  have hη : AEMeasurable (fun q : ℝ × ℝ ↦ phaseCoord q.1 q.2) μ := by
    have hc : Continuous (fun q : ℝ × ℝ ↦ phaseCoord q.1 q.2) := by
      have heq : (fun q : ℝ × ℝ ↦ phaseCoord q.1 q.2) =
          fun q : ℝ × ℝ ↦ (((q.1 / Real.sqrt 2 : ℝ) : ℂ) +
            ((q.2 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) := by
        funext q; rw [← Complex.re_add_im (phaseCoord q.1 q.2), phaseCoord_re, phaseCoord_im]
      rw [heq]; fun_prop
    exact hc.measurable.aemeasurable
  rw [wignerOp_randomUnitaryChannel_displaceOp μ hη ρ x₀ p₀]
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 zero_lt_two).ne'
  have heq_w : (fun q : ℝ × ℝ ↦ wignerOp ρ (x₀ - Real.sqrt 2 * (phaseCoord q.1 q.2).re)
        (p₀ - Real.sqrt 2 * (phaseCoord q.1 q.2).im)) =
      fun q : ℝ × ℝ ↦ wignerOp ρ (x₀ - q.1) (p₀ - q.2) := by
    funext q; simp [phaseCoord_re, phaseCoord_im, mul_div_cancel₀ _ hs]
  rw [heq_w, phaseConv_filter_eq_integral _ (fun q ↦ (κ q : ℂ)) (fun _ ↦ rfl) ρ x₀ p₀]
  have hdens := integral_withDensity_eq_integral_smul₀
    (hκ_int.aestronglyMeasurable.aemeasurable.real_toNNReal)
    (fun q : ℝ × ℝ ↦ wignerOp ρ (x₀ - q.1) (p₀ - q.2))
  change ∫ q : ℝ × ℝ, wignerOp ρ (x₀ - q.1) (p₀ - q.2) ∂(volume.withDensity fun q ↦
      ENNReal.ofReal (κ q)) = _
  rw [hμ_eq, hdens]
  refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal (κ q) (hκ_nonneg q)]

end PhaseSpaceFourier

/-! ### Ergodic displacement decoupling (Sec. 3.4, `main.tex:425–433`, Eqs. `(57)–(58)`) -/

section ErgodicDisplacement

private lemma ae_tendsto_complex_birkhoffAverage_of_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {S : Ω → Ω} (hS : Ergodic S μ)
    {c : Ω → ℂ} (hc_int : Integrable c μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun Q : ℕ ↦ ((Q : ℂ)⁻¹) * ∑ q ∈ Finset.range Q, c ((S^[q]) ω))
      atTop (𝓝 (∫ y, c y ∂μ)) := by
  have hre_int : Integrable (fun ω ↦ (c ω).re) μ := Complex.reCLM.integrable_comp hc_int
  have him_int : Integrable (fun ω ↦ (c ω).im) μ := Complex.imCLM.integrable_comp hc_int
  have hre_ae := hS.ae_tendsto_birkhoffAverage_integral hre_int
  have him_ae := hS.ae_tendsto_birkhoffAverage_integral him_int
  filter_upwards [hre_ae, him_ae] with ω hre him
  have hint_re : ∫ y, (c y).re ∂μ = (∫ y, c y ∂μ).re :=
    Complex.reCLM.integral_comp_comm hc_int
  have hint_im : ∫ y, (c y).im ∂μ = (∫ y, c y ∂μ).im :=
    Complex.imCLM.integral_comp_comm hc_int
  rw [hint_re] at hre
  rw [hint_im] at him
  have hre_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hre
  have him_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp him).const_mul Complex.I
  have hcomb := hre_c.add him_c
  have hlim : ((((∫ y, c y ∂μ).re : ℝ) : ℂ) + Complex.I * (((∫ y, c y ∂μ).im : ℝ) : ℂ)) =
      ∫ y, c y ∂μ := by
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [hlim] at hcomb
  refine hcomb.congr fun Q ↦ ?_
  simp only [Function.comp_apply, birkhoffAverage, birkhoffSum, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  rw [mul_left_comm Complex.I ((Q : ℂ)⁻¹), ← mul_add]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [mul_comm Complex.I, Complex.re_add_im]

private lemma sum_range_two_mul_altSign (N : ℕ) (a : ℕ → ℂ) :
    ∑ k ∈ Finset.range (2 * N), (altSign k : ℂ) * a k =
      (∑ q ∈ Finset.range N, a (2 * q + 1)) - ∑ q ∈ Finset.range N, a (2 * q) := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    rw [altSign_even (even_two_mul m), altSign_odd ⟨m, rfl⟩]
    push_cast
    ring

/-- Almost-sure Cesàro cancellation of alternating displacement increments under an ergodic
two-step shift `T^[2]` (Sec. 3.4, `main.tex:425, 429–431`, Eqs. `(57)–(58)`):
`((2N)⁻¹) ∑_{k=0}^{2N-1} altSign(k) α(T^k ω) → 0` as `N → ∞`. -/
theorem ae_tendsto_altCesaro_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT_mp : MeasurePreserving T μ μ)
    (hT_erg : Ergodic (T^[2]) μ) {α : Ω → ℂ} (hα_int : Integrable α μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
        ((2 * N : ℂ)⁻¹) * ∑ k ∈ Finset.range (2 * N), (altSign k : ℂ) * α ((T^[k]) ω))
      atTop (𝓝 0) := by
  have hae_even := ae_tendsto_complex_birkhoffAverage_of_integrable μ hT_erg hα_int
  have hae_odd := hT_mp.quasiMeasurePreserving.ae hae_even
  filter_upwards [hae_even, hae_odd] with ω hω_even hω_odd
  have heven' : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ q ∈ Finset.range N, α ((T^[2 * q]) ω))
      atTop (𝓝 (∫ y, α y ∂μ)) := by
    refine hω_even.congr fun N ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Function.iterate_mul, mul_comm 2 q]
  have hodd' : Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) * ∑ q ∈ Finset.range N, α ((T^[2 * q + 1]) ω))
      atTop (𝓝 (∫ y, α y ∂μ)) := by
    refine hω_odd.congr fun N ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Function.iterate_mul, mul_comm 2 q, ← Function.iterate_succ_apply, Nat.succ_eq_add_one]
  have hdiff : Tendsto (fun N : ℕ ↦
      (2 : ℂ)⁻¹ * (((N : ℂ)⁻¹) * ∑ q ∈ Finset.range N, α ((T^[2 * q + 1]) ω) -
        ((N : ℂ)⁻¹) * ∑ q ∈ Finset.range N, α ((T^[2 * q]) ω))) atTop (𝓝 0) := by
    simpa [sub_self, mul_zero] using (hodd'.sub heven').const_mul (2 : ℂ)⁻¹
  refine hdiff.congr fun N ↦ ?_
  rw [sum_range_two_mul_altSign]
  ring

/-- Pathwise almost-sure convergence of the `2N`-step alternating parity protocol under ergodic
displacement noise (`main.tex:431`, Eq. `(58)`):
`seqInterleaved (dispProtocolA (2N)) (𝒟((τ / (2N)) • α(T^k ω))) ρ → ρ` in trace norm. -/
theorem ae_tendsto_dispProtocolA_ergodic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT_mp : MeasurePreserving T μ μ)
    (hT_erg : Ergodic (T^[2]) μ) {α : Ω → ℂ} (hα_int : Integrable α μ)
    (τ : ℝ) (ρ : TraceClassEnd CVHilbert) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
        seqInterleaved (dispProtocolA (2 * N))
          (fun k ↦ displaceChannel ((τ / (2 * N : ℝ)) • α ((T^[k.val]) ω))) ρ)
      atTop (𝓝 ρ) := by
  filter_upwards [ae_tendsto_altCesaro_zero μ hT_mp hT_erg hα_int] with ω hω
  have harg : Tendsto (fun N : ℕ ↦
      ∑ k : Fin (2 * N), (altSign k.val : ℂ) * ((τ / (2 * N : ℝ)) • α ((T^[k.val]) ω)))
      atTop (𝓝 0) := by
    have hmul := hω.const_mul (τ : ℂ)
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (altSign k : ℂ) * ((τ / (2 * N : ℝ)) • α ((T^[k]) ω))),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]
    ring
  have hch := ((continuous_displaceChannel_apply ρ).continuousAt.tendsto (x := (0 : ℂ))).comp harg
  rw [displaceChannel_zero, ContinuousLinearMap.id_apply] at hch
  refine hch.congr fun N ↦ ?_
  dsimp only [Function.comp_def]
  rw [seqInterleaved_dispProtocolA_eq]

/-- Ensemble-averaged trace-norm convergence of the `2N`-step alternating parity protocol under
ergodic displacement noise (`main.tex:431`, Eq. `(58)`). -/
theorem tendsto_avg_dispProtocolA_ergodic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT_mp : MeasurePreserving T μ μ)
    (hT_erg : Ergodic (T^[2]) μ) {α : Ω → ℂ} (hα_int : Integrable α μ)
    (τ : ℝ) (ρ : TraceClassEnd CVHilbert) :
    Tendsto (fun N : ℕ ↦ ∫ ω,
        seqInterleaved (dispProtocolA (2 * N))
          (fun k ↦ displaceChannel ((τ / (2 * N : ℝ)) • α ((T^[k.val]) ω))) ρ ∂μ)
      atTop (𝓝 ρ) := by
  have hα_meas : AEMeasurable α μ := hα_int.aestronglyMeasurable.aemeasurable
  let F : ℕ → Ω → TraceClassEnd CVHilbert := fun N ω ↦
    seqInterleaved (dispProtocolA (2 * N))
      (fun k ↦ displaceChannel ((τ / (2 * N : ℝ)) • α ((T^[k.val]) ω))) ρ
  have hF_meas : ∀ N, AEStronglyMeasurable (F N) μ := fun N ↦ by
    have heq : F N = fun ω ↦ unitaryConjOfEquiv
        (displaceOp (∑ k : Fin (2 * N),
          (altSign k.val : ℂ) * ((τ / (2 * N : ℝ)) • α ((T^[k.val]) ω)))) ρ := by
      funext ω
      dsimp only [F]
      rw [seqInterleaved_dispProtocolA_eq, displaceChannel_def]
    rw [heq]
    refine aestronglyMeasurable_unitaryConjOfEquiv_of_continuous μ displaceOp
      continuous_displaceOp ?_ ρ
    refine Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ ?_
    have hk_meas : AEMeasurable (fun ω ↦ α ((T^[k.val]) ω)) μ :=
      hα_meas.comp_quasiMeasurePreserving (hT_mp.iterate k.val).quasiMeasurePreserving
    simp_rw [Complex.real_smul, ← mul_assoc]
    exact hk_meas.const_mul _
  have hF_bound : ∀ N, ∀ᵐ ω ∂μ, ‖F N ω‖ ≤ ‖ρ‖ := fun N ↦ ae_of_all μ fun ω ↦ by
    dsimp only [F]
    rw [seqInterleaved_dispProtocolA_eq, displaceChannel_def]
    exact (norm_unitaryConjOfEquiv _ ρ).le
  have ht := tendsto_integral_of_dominated_convergence (fun _ ↦ ‖ρ‖) hF_meas
    (integrable_const ‖ρ‖) hF_bound (ae_tendsto_dispProtocolA_ergodic μ hT_mp hT_erg hα_int τ ρ)
  rw [integral_const, probReal_univ, one_smul] at ht
  exact ht

end ErgodicDisplacement

end Papers.arxiv_2307_02059
