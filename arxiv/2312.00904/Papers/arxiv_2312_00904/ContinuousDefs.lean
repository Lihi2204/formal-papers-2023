module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v2),
   https://arxiv.org/abs/2312.00904v2, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Papers.arxiv_2312_00904.DiscreteDefs

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Continuous-State Single-Period Kyle Game: Strategies, Equilibria, and Dyadic Discretisation

This file formalizes the Section 4 model definitions, dyadic discretisation, embedding spaces
`Ξ^n` and `𝒮^n`, and narrow convergence from Kühn and Lorenz, *Insider trading in discrete time
Kyle games* (`arXiv:2312.00904v2`):

- `ContinuousKyleModel`: `E_V = [0, 1]`, `ν ∈ 𝒫(E_V)`, `E_Z = [-1, 1]`, `ζ ∈ 𝒫(E_Z)` with
  `ζ ≪ λ`, and integer action bounds `xLo < 0 < xHi` defining `E_X = [xLo, xHi]` and
  `E_Y = [xLo - 1, xHi + 1]`.
- `IsContinuousStrategy` (Young measures `ξ : ℝ → Measure ℝ` supported on `E_X`),
  `IsContinuousPrice` (`S : ℝ → ℝ` Borel measurable taking values in `E_V = [0, 1]`),
  `contExpectedUtility` `u(ξ, S)`, `IsContinuousRationalPricing`, `IsContinuousKyleEquilibrium`,
  and `NarrowTendsto`.
- Dyadic grid `dyadicFloor`, embedded spaces `XiDisc M n` (`Ξ^n`) and `PriceDisc M n` (`𝒮^n`),
  discretised finite Kyle game `discGame M n` (dropping zero-mass grid cells), and discrete
  embedded utility `discExpectedUtility`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Papers.arxiv_2312_00904

/-- Fundamental value domain `E_V := [0, 1]`. -/
def contEV : Set ℝ := Set.Icc (0 : ℝ) 1

/-- Noise-trader demand domain `E_Z := [-1, 1]`. -/
def contEZ : Set ℝ := Set.Icc (-1 : ℝ) 1

/-- **Continuous market-maker price function** (Definition 4.2): Borel measurable `S : ℝ → ℝ`
with values in `E_V = [0, 1]`. -/
def IsContinuousPrice (S : ℝ → ℝ) : Prop :=
  Measurable S ∧ ∀ y : ℝ, S y ∈ contEV

lemma isContinuousPrice_iff {S : ℝ → ℝ} :
    IsContinuousPrice S ↔ Measurable S ∧ ∀ y : ℝ, S y ∈ contEV := by rfl

/-- **Continuous-state single-period Kyle model** (Section 4):
`ν ∈ 𝒫([0, 1])`, `ζ ∈ 𝒫([-1, 1])` with `ζ ≪ λ`, and integer trade bounds `xLo < 0 < xHi`. -/
structure ContinuousKyleModel where
  /-- Lower bound `x_̲ ∈ ℤ` with `x_̲ < 0`. -/
  xLo : ℤ
  /-- Upper bound `x̄ ∈ ℤ` with `0 < x̄`. -/
  xHi : ℤ
  /-- Strict negativity of `xLo`. -/
  xLo_neg : xLo < 0
  /-- Strict positivity of `xHi`. -/
  xHi_pos : 0 < xHi
  /-- True-value probability measure `ν` supported on `E_V = [0, 1]`. -/
  nu : Measure ℝ
  /-- `ν` is a probability measure. -/
  nu_prob : IsProbabilityMeasure nu
  /-- Support condition `ν(E_Vᶜ) = 0`. -/
  nu_support : nu contEVᶜ = 0
  /-- Noise-trader demand law `ζ` supported on `E_Z = [-1, 1]`. -/
  zeta : Measure ℝ
  /-- `ζ` is a probability measure. -/
  zeta_prob : IsProbabilityMeasure zeta
  /-- Support condition `ζ(E_Zᶜ) = 0`. -/
  zeta_support : zeta contEZᶜ = 0
  /-- Absolute continuity `ζ ≪ λ` with respect to Lebesgue measure. -/
  zeta_ac : zeta ≪ volume

namespace ContinuousKyleModel

variable (M : ContinuousKyleModel)

instance instIsProbabilityMeasureNu : IsProbabilityMeasure M.nu := M.nu_prob
instance instIsProbabilityMeasureZeta : IsProbabilityMeasure M.zeta := M.zeta_prob

/-- Insider action space `E_X := [xLo, xHi]`. -/
def EX : Set ℝ := Set.Icc (M.xLo : ℝ) (M.xHi : ℝ)

/-- Total order-flow space `E_Y := [xLo - 1, xHi + 1]`. -/
def EY : Set ℝ := Set.Icc ((M.xLo : ℝ) - 1) ((M.xHi : ℝ) + 1)

lemma EX_nonempty : M.EX.Nonempty :=
  ⟨0, by exact_mod_cast (le_of_lt M.xLo_neg), by exact_mod_cast (le_of_lt M.xHi_pos)⟩

lemma zero_mem_EX : (0 : ℝ) ∈ M.EX :=
  ⟨by exact_mod_cast (le_of_lt M.xLo_neg), by exact_mod_cast (le_of_lt M.xHi_pos)⟩

lemma isCompact_EX : IsCompact M.EX := isCompact_Icc
lemma isCompact_EY : IsCompact M.EY := isCompact_Icc
lemma isCompact_contEV : IsCompact contEV := isCompact_Icc
lemma isCompact_contEZ : IsCompact contEZ := isCompact_Icc

lemma measurableSet_EX : MeasurableSet M.EX := measurableSet_Icc
lemma measurableSet_EY : MeasurableSet M.EY := measurableSet_Icc

lemma add_mem_EY {x z : ℝ} (hx : x ∈ M.EX) (hz : z ∈ contEZ) : x + z ∈ M.EY := by
  exact ⟨by linarith [hx.1, hz.1], by linarith [hx.2, hz.2]⟩

/-- Uniform bound `max(|xLo|, |xHi|)` on `|x|` for `x ∈ E_X`. -/
def exAbsBound : ℝ := max |(M.xLo : ℝ)| |(M.xHi : ℝ)|

lemma exAbsBound_nonneg : 0 ≤ M.exAbsBound := le_max_of_le_left (abs_nonneg _)

lemma abs_le_exAbsBound {x : ℝ} (hx : x ∈ M.EX) : |x| ≤ M.exAbsBound := by
  rw [abs_le]
  have h1 : -M.exAbsBound ≤ (M.xLo : ℝ) := by
    have hna := neg_abs_le (M.xLo : ℝ)
    have hml : |(M.xLo : ℝ)| ≤ M.exAbsBound := le_max_left _ _
    linarith
  have h2 : (M.xHi : ℝ) ≤ M.exAbsBound :=
    (le_abs_self (M.xHi : ℝ)).trans (le_max_right _ _)
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

/-! ### Insider strategies, price functions, expected utility, and equilibria -/

/-- **Continuous insider strategy** (Definition 4.1): a Young measure `ξ : ℝ → Measure ℝ` whose
fibers are supported on `E_X = [xLo, xHi]`. -/
def IsContinuousStrategy (ξ : ℝ → Measure ℝ) : Prop :=
  IsYoungMeasure ξ ∧ ∀ v : ℝ, ξ v M.EXᶜ = 0

lemma isContinuousStrategy_iff {ξ : ℝ → Measure ℝ} :
    M.IsContinuousStrategy ξ ↔ IsYoungMeasure ξ ∧ ∀ v : ℝ, ξ v M.EXᶜ = 0 := by rfl

/-- **Expected utility** `u(ξ, S) := ∭ (v - S(x + z)) x ζ(dz) ξ(v, dx) ν(dv)`
(Equation (4.1)). -/
def contExpectedUtility (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, (v - S (x + z)) * x ∂M.zeta) ∂(ξ v)) ∂M.nu

lemma contExpectedUtility_def (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) :
    M.contExpectedUtility ξ S =
      ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, (v - S (x + z)) * x ∂M.zeta) ∂(ξ v)) ∂M.nu := by rfl

/-- **Rational pricing condition** in the continuous-state game (Equation (4.2)): for every
Borel `A ⊆ E_Y`, `∭ S(x + z) 1_A(x + z) = ∭ v 1_A(x + z)`. -/
def IsContinuousRationalPricing (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ A : Set ℝ, MeasurableSet A → A ⊆ M.EY →
    (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator S (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) =
      (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu)

/-- **Continuous Kyle equilibrium** (Definition 4.3): `(ξ⋆, S⋆) ∈ Ξ × 𝒮` such that `ξ⋆`
maximizes `u(·, S⋆)` and `S⋆` is rational assuming `ξ⋆`. -/
def IsContinuousKyleEquilibrium (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) : Prop :=
  M.IsContinuousStrategy ξ ∧ IsContinuousPrice S ∧
    (∀ ξ' : ℝ → Measure ℝ, M.IsContinuousStrategy ξ' →
      M.contExpectedUtility ξ' S ≤ M.contExpectedUtility ξ S) ∧
    M.IsContinuousRationalPricing ξ S

/-- **Narrow convergence** of Young measures `ξₙ → ξ` (Definition 4.5):
`∀ A ∈ ℬ(E_V), f ∈ C_b(E_X)`, `∬ 1_A(v) f(x) ξₙ(v, dx) ν(dv) → ∬ 1_A(v) f(x) ξ(v, dx) ν(dv)`. -/
def NarrowTendsto (ξs : ℕ → ℝ → Measure ℝ) (ξ : ℝ → Measure ℝ) : Prop :=
  ∀ (A : Set ℝ), MeasurableSet A → A ⊆ contEV → ∀ f : ℝ →ᵇ ℝ,
    Tendsto
      (fun n ↦ ∫ v : ℝ, A.indicator (fun _ ↦ ∫ x : ℝ, f x ∂(ξs n v)) v ∂M.nu)
      atTop
      (𝓝 (∫ v : ℝ, A.indicator (fun _ ↦ ∫ x : ℝ, f x ∂(ξ v)) v ∂M.nu))

/-! ### Dyadic discretisation and embedding (Section 4.1) -/

/-- Dyadic grid rounding `⌊2^n y⌋ / 2^n`. -/
noncomputable def dyadicFloor (n : ℕ) (y : ℝ) : ℝ :=
  (⌊(2 : ℝ) ^ n * y⌋ : ℝ) / (2 : ℝ) ^ n

lemma dyadicFloor_le (n : ℕ) (y : ℝ) : dyadicFloor n y ≤ y := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicFloor, div_le_iff₀ h2, mul_comm]
  exact Int.floor_le _

lemma lt_dyadicFloor_add (n : ℕ) (y : ℝ) : y < dyadicFloor n y + 1 / (2 : ℝ) ^ n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicFloor, ← add_div, lt_div_iff₀ h2, mul_comm]
  have hlt := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
  linarith

lemma abs_dyadicFloor_sub_le (n : ℕ) (y : ℝ) : |dyadicFloor n y - y| ≤ 1 / (2 : ℝ) ^ n := by
  rw [abs_le]
  have h1 := dyadicFloor_le n y
  have h2 := lt_dyadicFloor_add n y
  exact ⟨by linarith, by linarith⟩

lemma dyadicFloor_mem_contEV {n : ℕ} {v : ℝ} (hv : v ∈ contEV) : dyadicFloor n v ∈ contEV := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨?_, (dyadicFloor_le n v).trans hv.2⟩
  apply div_nonneg _ h2.le
  exact_mod_cast Int.floor_nonneg.2 (mul_nonneg h2.le hv.1)

lemma dyadicFloor_mem_EX {n : ℕ} {x : ℝ} (hx : x ∈ M.EX) : dyadicFloor n x ∈ M.EX := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨?_, (dyadicFloor_le n x).trans hx.2⟩
  rw [dyadicFloor, le_div_iff₀ h2]
  have hmul : (M.xLo : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n * x := by
    rw [mul_comm (M.xLo : ℝ)]
    exact mul_le_mul_of_nonneg_left hx.1 h2.le
  have hint : (M.xLo * 2 ^ n : ℤ) ≤ ⌊(2 : ℝ) ^ n * x⌋ := by
    refine Int.le_floor.2 ?_
    push_cast
    linarith
  exact_mod_cast hint

lemma dyadicFloor_int_div (n : ℕ) (k : ℤ) :
    dyadicFloor n ((k : ℝ) / (2 : ℝ) ^ n) = (k : ℝ) / (2 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [dyadicFloor, mul_div_cancel₀ _ h2]
  norm_cast
  rw [Int.floor_intCast]

lemma dyadicFloor_int_div_add (n : ℕ) (k : ℤ) (z : ℝ) :
    dyadicFloor n ((k : ℝ) / (2 : ℝ) ^ n + z) = (k : ℝ) / (2 : ℝ) ^ n + dyadicFloor n z := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [dyadicFloor, mul_add, mul_div_cancel₀ _ h2]
  have hfl : ⌊(k : ℝ) + (2 : ℝ) ^ n * z⌋ = k + ⌊(2 : ℝ) ^ n * z⌋ := Int.floor_intCast_add _ _
  rw [hfl]
  push_cast
  rw [add_div, dyadicFloor]

lemma measurable_dyadicFloor (n : ℕ) : Measurable (dyadicFloor n) :=
  ((measurable_of_countable (Int.cast : ℤ → ℝ)).comp
    (Int.measurable_floor.comp (measurable_const.mul measurable_id))).div_const _

/-- Finite dyadic grid for `E_V^n := { k / 2^n : 0 ≤ k ≤ 2^n }`. -/
noncomputable def gridEV (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ n

/-- Finite dyadic grid for `E_Z^n := { k / 2^n : -2^n ≤ k ≤ 2^n }`. -/
noncomputable def gridEZ (n : ℕ) : Finset ℝ :=
  (Finset.Icc (-(2 ^ n : ℤ)) (2 ^ n : ℤ)).image fun k : ℤ ↦ (k : ℝ) / (2 : ℝ) ^ n

/-- Finite dyadic grid for `E_X^n := { k / 2^n : 2^n xLo ≤ k ≤ 2^n xHi }`. -/
noncomputable def gridEX (n : ℕ) : Finset ℝ :=
  (Finset.Icc (M.xLo * (2 ^ n : ℤ)) (M.xHi * (2 ^ n : ℤ))).image
    fun k : ℤ ↦ (k : ℝ) / (2 : ℝ) ^ n

lemma zero_mem_gridEX (n : ℕ) : (0 : ℝ) ∈ M.gridEX n := by
  refine Finset.mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨?_, ?_⟩, by simp⟩
  · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt M.xLo_neg) (by positivity)
  · exact mul_nonneg (le_of_lt M.xHi_pos) (by positivity)

lemma gridEX_nonempty (n : ℕ) : (M.gridEX n).Nonempty := ⟨0, M.zero_mem_gridEX n⟩

lemma gridEV_subset_contEV (n : ℕ) : ↑(gridEV n) ⊆ contEV := by
  intro _ h
  rw [Finset.mem_coe, gridEV, Finset.mem_image] at h
  obtain ⟨k, hk, rfl⟩ := h
  have hk' : k ≤ 2 ^ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity), ?_⟩
  rw [div_le_one (by positivity)]
  exact_mod_cast hk'

lemma dyadicFloor_mem_gridEV {n : ℕ} {v : ℝ} (hv : v ∈ contEV) :
    dyadicFloor n v ∈ gridEV n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hnn : 0 ≤ ⌊(2 : ℝ) ^ n * v⌋ := Int.floor_nonneg.2 (mul_nonneg h2.le hv.1)
  have hle : ⌊(2 : ℝ) ^ n * v⌋ ≤ (2 ^ n : ℤ) := by
    refine Int.floor_le_iff.2 ?_
    have hmul : (2 : ℝ) ^ n * v ≤ (2 : ℝ) ^ n := by nlinarith [hv.2]
    push_cast
    linarith [h2]
  lift ⌊(2 : ℝ) ^ n * v⌋ to ℕ using hnn with k hk
  refine Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_iff.2 (by exact_mod_cast hle)), ?_⟩
  simp [dyadicFloor, ← hk]

lemma dyadicFloor_mem_gridEZ {n : ℕ} {z : ℝ} (hz : z ∈ contEZ) :
    dyadicFloor n z ∈ gridEZ n := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlo : -(2 ^ n : ℤ) ≤ ⌊(2 : ℝ) ^ n * z⌋ := by
    refine Int.le_floor.2 ?_
    have := mul_le_mul_of_nonneg_left hz.1 h2.le
    push_cast at this ⊢
    linarith
  have hhi : ⌊(2 : ℝ) ^ n * z⌋ ≤ (2 ^ n : ℤ) := by
    refine Int.floor_le_iff.2 ?_
    have := mul_le_mul_of_nonneg_left hz.2 h2.le
    push_cast at this ⊢
    linarith
  exact Finset.mem_image.2 ⟨_, Finset.mem_Icc.2 ⟨hlo, hhi⟩, rfl⟩

lemma mem_gridEX_iff {n : ℕ} {x : ℝ} :
    x ∈ M.gridEX n ↔ ∃ k : ℤ, M.xLo * (2 ^ n : ℤ) ≤ k ∧ k ≤ M.xHi * (2 ^ n : ℤ) ∧
      (k : ℝ) / (2 : ℝ) ^ n = x := by
  simp [gridEX, Finset.mem_Icc, and_assoc]

lemma gridEX_subset_EX (n : ℕ) : ↑(M.gridEX n) ⊆ M.EX := by
  rintro x hx
  rw [Finset.mem_coe, M.mem_gridEX_iff] at hx
  obtain ⟨k, hlo, hhi, rfl⟩ := hx
  have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨(le_div_iff₀ h2).mpr ?_, (div_le_iff₀ h2).mpr ?_⟩
  · simpa [mul_comm] using (by exact_mod_cast hlo : (M.xLo : ℝ) * (2 : ℝ) ^ n ≤ k)
  · simpa [mul_comm] using (by exact_mod_cast hhi : (k : ℝ) ≤ (M.xHi : ℝ) * (2 : ℝ) ^ n)

/-- Embedded discrete strategy space `Ξ^n` (Equation (4.3)). -/
def XiDisc (n : ℕ) : Set (ℝ → Measure ℝ) :=
  { ξ | M.IsContinuousStrategy ξ ∧
    (∀ v ∈ contEV, ξ v = ξ (dyadicFloor n v)) ∧
    (∀ v ∈ contEV, ξ v (M.EX \ ↑(M.gridEX n)) = 0) }

/-- Embedded discrete price-function space `𝒮^n` (Equation (4.3)). -/
def PriceDisc (n : ℕ) : Set (ℝ → ℝ) :=
  { S | IsContinuousPrice S ∧ ∀ y ∈ M.EY, S y = S (dyadicFloor n y) }

/-- Embedded expected utility `u^n(ξ, S)` in the `n`-th discrete game (Equation (4.4)). -/
noncomputable def discExpectedUtility (n : ℕ) (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) : ℝ :=
  ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, x * (dyadicFloor n v - S (x + z)) ∂M.zeta) ∂(ξ v)) ∂M.nu

lemma discExpectedUtility_def (n : ℕ) (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) :
    M.discExpectedUtility n ξ S =
      ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, x * (dyadicFloor n v - S (x + z)) ∂M.zeta) ∂(ξ v)) ∂M.nu := by
  rfl

/-- Embedded rational-pricing condition for `(ξ, S) ∈ Ξ^n × 𝒮^n` on dyadic intervals
`[k / 2^n, (k + 1) / 2^n)` (Equation (4.5)). -/
def IsDiscRationalPricing (n : ℕ) (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) : Prop :=
  ∀ k : ℤ, (M.xLo - 1) * (2 ^ n : ℤ) ≤ k → k ≤ (M.xHi + 1) * (2 ^ n : ℤ) - 1 →
    let A : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)
    (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator S (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) =
      (∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta)
        ∂(ξ v)) ∂M.nu)

/-- Discretised positive-mass true-value grid points `E_V^n,+`. -/
noncomputable def discValuesGrid (n : ℕ) : Finset ℝ :=
  (gridEV n).filter fun v ↦ 0 < M.nu (contEV ∩ dyadicFloor n ⁻¹' {v})

/-- Discretised positive-mass noise-demand grid `E_Z^n,+`. -/
noncomputable def discNoiseGrid (n : ℕ) : Finset ℝ :=
  (gridEZ n).filter fun z ↦ 0 < M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z})

lemma discValuesGrid_nonempty (n : ℕ) : (M.discValuesGrid n).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ v ∈ gridEV n, M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) = 0 := by
    intro v hv
    by_contra hpos
    have hmem : v ∈ M.discValuesGrid n := Finset.mem_filter.2 ⟨hv, pos_iff_ne_zero.2 hpos⟩
    simp [hne] at hmem
  have hcov : contEV ⊆ ⋃ v ∈ gridEV n, contEV ∩ dyadicFloor n ⁻¹' {v} := fun v hv ↦
    Set.mem_biUnion (dyadicFloor_mem_gridEV hv) ⟨hv, rfl⟩
  have hmeas : M.nu contEV = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      M.nu contEV ≤ M.nu (⋃ v ∈ gridEV n, contEV ∩ dyadicFloor n ⁻¹' {v}) := measure_mono hcov
      _ ≤ ∑ v ∈ gridEV n, M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun v hv ↦ hzero v hv
  have huniv : M.nu Set.univ = 0 := by
    rw [← Set.union_compl_self contEV, measure_union_null hmeas M.nu_support]
  simp at huniv

lemma discNoiseGrid_nonempty (n : ℕ) : (M.discNoiseGrid n).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have hzero : ∀ z ∈ gridEZ n, M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) = 0 := by
    intro z hz
    by_contra hpos
    have hmem : z ∈ M.discNoiseGrid n := Finset.mem_filter.2 ⟨hz, pos_iff_ne_zero.2 hpos⟩
    simp [hne] at hmem
  have hcov : contEZ ⊆ ⋃ z ∈ gridEZ n, contEZ ∩ dyadicFloor n ⁻¹' {z} := fun z hz ↦
    Set.mem_biUnion (dyadicFloor_mem_gridEZ hz) ⟨hz, rfl⟩
  have hmeas : M.zeta contEZ = 0 := by
    refine le_antisymm ?_ bot_le
    calc
      M.zeta contEZ ≤ M.zeta (⋃ z ∈ gridEZ n, contEZ ∩ dyadicFloor n ⁻¹' {z}) := measure_mono hcov
      _ ≤ ∑ z ∈ gridEZ n, M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) := measure_biUnion_finset_le _ _
      _ = 0 := Finset.sum_eq_zero fun z hz ↦ hzero z hz
  have huniv : M.zeta Set.univ = 0 := by
    rw [← Set.union_compl_self contEZ, measure_union_null hmeas M.zeta_support]
  simp at huniv

private lemma pairwise_disjoint_dyadicFloor_fibers (n : ℕ) (S₀ : Set ℝ) :
    (Set.univ : Set ℝ).PairwiseDisjoint (fun x ↦ S₀ ∩ dyadicFloor n ⁻¹' {x}) :=
  fun _ _ _ _ hab ↦ Set.disjoint_left.2 fun _ hya hyb ↦ hab (hya.2.symm.trans hyb.2)

private lemma measurableSet_dyadicFloor_preimage (n : ℕ) (x : ℝ) :
    MeasurableSet (dyadicFloor n ⁻¹' {x}) :=
  (measurable_dyadicFloor n) (measurableSet_singleton x)

private lemma sum_measureReal_dyadicFloor_gridEV (n : ℕ) :
    ∑ v ∈ M.discValuesGrid n, M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {v}) = 1 := by
  have hdisj : (M.discValuesGrid n : Set ℝ).PairwiseDisjoint
      (fun v ↦ contEV ∩ dyadicFloor n ⁻¹' {v}) :=
    (pairwise_disjoint_dyadicFloor_fibers n contEV).subset (Set.subset_univ _)
  have hmeas : ∀ v ∈ M.discValuesGrid n, MeasurableSet (contEV ∩ dyadicFloor n ⁻¹' {v}) :=
    fun v _ ↦ measurableSet_Icc.inter (measurableSet_dyadicFloor_preimage n v)
  have hsum_eq : ∑ v ∈ M.discValuesGrid n, M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) =
      M.nu (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) :=
    (measure_biUnion_finset hdisj hmeas).symm
  have hnu_bi : M.nu (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hmeas_ev : MeasurableSet contEV := measurableSet_Icc
    have huniv : M.nu contEV = 1 := by
      rw [← add_zero (M.nu contEV), ← M.nu_support,
        ← measure_union disjoint_compl_right hmeas_ev.compl, Set.union_compl_self, measure_univ]
    have hsub : (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) ⊆ contEV :=
      Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
    have hmeas_U : MeasurableSet (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) :=
      Finset.measurableSet_biUnion _ hmeas
    have hdiff_null :
        M.nu (contEV \ ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) = 0 := by
      refine le_antisymm ?_ bot_le
      have hcov : contEV \ (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) ⊆
          ⋃ v ∈ (gridEV n).filter (fun v ↦ M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) = 0),
            contEV ∩ dyadicFloor n ⁻¹' {v} := by
        intro x ⟨hx, hxnot⟩
        have hgx := dyadicFloor_mem_gridEV (n := n) hx
        refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hgx, ?_⟩) ⟨hx, rfl⟩
        by_contra hne
        exact hxnot (Set.mem_biUnion
          (Finset.mem_filter.2 ⟨hgx, pos_iff_ne_zero.2 hne⟩) ⟨hx, rfl⟩)
      calc
        M.nu (contEV \ ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v})
            ≤ M.nu (⋃ v ∈ (gridEV n).filter
                (fun v ↦ M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) = 0),
                contEV ∩ dyadicFloor n ⁻¹' {v}) := measure_mono hcov
        _ ≤ ∑ v ∈ (gridEV n).filter (fun v ↦ M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) = 0),
              M.nu (contEV ∩ dyadicFloor n ⁻¹' {v}) := measure_biUnion_finset_le _ _
        _ = 0 := Finset.sum_eq_zero fun v hv ↦ (Finset.mem_filter.1 hv).2
    have hpart : contEV =
        (contEV \ ⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) ∪
          (⋃ v ∈ M.discValuesGrid n, contEV ∩ dyadicFloor n ⁻¹' {v}) :=
      (Set.sdiff_union_of_subset hsub).symm
    have hEq := congrArg M.nu hpart
    rw [measure_union disjoint_sdiff_self_left hmeas_U, hdiff_null, zero_add, huniv] at hEq
    exact hEq.le
  simp only [Measure.real, ← ENNReal.toReal_sum (fun v _ ↦ measure_ne_top M.nu _)]
  rw [hsum_eq, hnu_bi]
  simp

private lemma sum_measureReal_dyadicFloor_gridEZ (n : ℕ) :
    ∑ z ∈ M.discNoiseGrid n, M.zeta.real (contEZ ∩ dyadicFloor n ⁻¹' {z}) = 1 := by
  have hdisj : (M.discNoiseGrid n : Set ℝ).PairwiseDisjoint
      (fun z ↦ contEZ ∩ dyadicFloor n ⁻¹' {z}) :=
    (pairwise_disjoint_dyadicFloor_fibers n contEZ).subset (Set.subset_univ _)
  have hmeas : ∀ z ∈ M.discNoiseGrid n, MeasurableSet (contEZ ∩ dyadicFloor n ⁻¹' {z}) := fun z _ ↦
    measurableSet_Icc.inter (measurableSet_dyadicFloor_preimage n z)
  have hsum_eq : ∑ z ∈ M.discNoiseGrid n, M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) =
      M.zeta (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) :=
    (measure_biUnion_finset hdisj hmeas).symm
  have hzeta_bi : M.zeta (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) = 1 := by
    refine le_antisymm prob_le_one ?_
    have hmeas_ez : MeasurableSet contEZ := measurableSet_Icc
    have huniv : M.zeta contEZ = 1 := by
      rw [← add_zero (M.zeta contEZ), ← M.zeta_support,
        ← measure_union disjoint_compl_right hmeas_ez.compl, Set.union_compl_self, measure_univ]
    have hsub : (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) ⊆ contEZ :=
      Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left
    have hmeas_U : MeasurableSet (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) :=
      Finset.measurableSet_biUnion _ hmeas
    have hdiff_null :
        M.zeta (contEZ \ ⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) = 0 := by
      refine le_antisymm ?_ bot_le
      have hcov : contEZ \ (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) ⊆
          ⋃ z ∈ (gridEZ n).filter (fun z ↦ M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) = 0),
            contEZ ∩ dyadicFloor n ⁻¹' {z} := by
        intro x ⟨hx, hxnot⟩
        have hgz := dyadicFloor_mem_gridEZ (n := n) hx
        refine Set.mem_biUnion (Finset.mem_filter.2 ⟨hgz, ?_⟩) ⟨hx, rfl⟩
        by_contra hne
        exact hxnot (Set.mem_biUnion
          (Finset.mem_filter.2 ⟨hgz, pos_iff_ne_zero.2 hne⟩) ⟨hx, rfl⟩)
      calc
        M.zeta (contEZ \ ⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z})
            ≤ M.zeta (⋃ z ∈ (gridEZ n).filter
                (fun z ↦ M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) = 0),
                contEZ ∩ dyadicFloor n ⁻¹' {z}) := measure_mono hcov
        _ ≤ ∑ z ∈ (gridEZ n).filter (fun z ↦ M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) = 0),
              M.zeta (contEZ ∩ dyadicFloor n ⁻¹' {z}) := measure_biUnion_finset_le _ _
        _ = 0 := Finset.sum_eq_zero fun z hz ↦ (Finset.mem_filter.1 hz).2
    have hpart : contEZ =
        (contEZ \ ⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) ∪
          (⋃ z ∈ M.discNoiseGrid n, contEZ ∩ dyadicFloor n ⁻¹' {z}) :=
      (Set.sdiff_union_of_subset hsub).symm
    have hEq := congrArg M.zeta hpart
    rw [measure_union disjoint_sdiff_self_left hmeas_U, hdiff_null, zero_add, huniv] at hEq
    exact hEq.le
  simp only [Measure.real, ← ENNReal.toReal_sum (fun z _ ↦ measure_ne_top M.zeta _)]
  rw [hsum_eq, hzeta_bi]
  simp

/-- Increasing enumeration of positive-mass dyadic true-value cells `E_V^n,+`. -/
noncomputable def discValuesOrderIso (n : ℕ) :
    Fin (M.discValuesGrid n).card ≃o ↥(M.discValuesGrid n) :=
  (M.discValuesGrid n).orderIsoOfFin rfl

/-- **Discretised single-period `DiscreteKyleGame`** at resolution `2⁻ⁿ`, retaining strictly
positive probability cells of `ν` on `E_V^n` and `ζ` on `E_Z^n`. -/
noncomputable def discGame (n : ℕ) : DiscreteKyleGame where
  T := 1
  T_pos := zero_lt_one
  N := (M.discValuesGrid n).card
  N_pos := Finset.card_pos.2 (M.discValuesGrid_nonempty n)
  v i := (M.discValuesOrderIso n i.rev : ℝ)
  v_antitone _ _ hij := (M.discValuesOrderIso n).monotone (Fin.rev_le_rev.2 hij)
  EX := M.gridEX n
  EX_nonempty := M.gridEX_nonempty n
  EZ := M.discNoiseGrid n
  EZ_nonempty := M.discNoiseGrid_nonempty n
  infoPart _ := ⊥
  infoPart_antitone _ _ _ := le_rfl
  nu i := M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {((M.discValuesOrderIso n i.rev : ℝ))})
  nu_pos i := ENNReal.toReal_pos
    (Finset.mem_filter.1 (M.discValuesOrderIso n i.rev).2).2.ne' (measure_ne_top _ _)
  nu_sum := by
    let e : Fin (M.discValuesGrid n).card ≃ ↥(M.discValuesGrid n) :=
      Fin.revPerm.trans (M.discValuesOrderIso n).toEquiv
    have h1 : ∑ i : Fin (M.discValuesGrid n).card,
        M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {(M.discValuesOrderIso n i.rev : ℝ)}) =
        ∑ v : ↥(M.discValuesGrid n), M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {v.1}) :=
      Equiv.sum_comp e fun v : ↥(M.discValuesGrid n) ↦
        M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {v.1})
    rw [h1, Finset.sum_coe_sort (M.discValuesGrid n)
      fun v ↦ M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {v})]
    exact M.sum_measureReal_dyadicFloor_gridEV n
  zeta z := M.zeta.real (contEZ ∩ dyadicFloor n ⁻¹' {z.1})
  zeta_pos z := ENNReal.toReal_pos (Finset.mem_filter.1 z.2).2.ne' (measure_ne_top _ _)
  zeta_sum := by
    rw [Finset.univ_eq_attach, Finset.sum_attach (M.discNoiseGrid n)
      (fun z ↦ M.zeta.real (contEZ ∩ dyadicFloor n ⁻¹' {z}))]
    exact M.sum_measureReal_dyadicFloor_gridEZ n

@[simp] lemma discGame_T (n : ℕ) : (M.discGame n).T = 1 := by rfl
@[simp] lemma discGame_N (n : ℕ) : (M.discGame n).N = (M.discValuesGrid n).card := by rfl
@[simp] lemma discGame_EX (n : ℕ) : (M.discGame n).EX = M.gridEX n := by rfl
@[simp] lemma discGame_EZ (n : ℕ) : (M.discGame n).EZ = M.discNoiseGrid n := by rfl
@[simp] lemma discGame_infoPart (n : ℕ) (t : Fin (M.discGame n).T) :
    (M.discGame n).infoPart t = ⊥ := by rfl

lemma discGame_v_apply (n : ℕ) (i : Fin (M.discGame n).N) :
    (M.discGame n).v i = (M.discValuesOrderIso n (i.cast (M.discGame_N n)).rev : ℝ) := by rfl

lemma discGame_nu_apply (n : ℕ) (i : Fin (M.discGame n).N) :
    (M.discGame n).nu i = M.nu.real (contEV ∩ dyadicFloor n ⁻¹' {(M.discGame n).v i}) := by rfl

lemma discGame_zeta_apply (n : ℕ) (z : ↥(M.discGame n).EZ) :
    (M.discGame n).zeta z = M.zeta.real (contEZ ∩ dyadicFloor n ⁻¹' {z.1}) := by rfl

end ContinuousKyleModel

end Papers.arxiv_2312_00904
