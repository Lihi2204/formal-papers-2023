module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria del Pilar Romero de la Rosa, "On
   set-convergence statistically modulated", arXiv:2307.02221, https://arxiv.org/abs/2307.02221.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.StatisticalConvergence.ModulusDensity
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.LiminfLimsup

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Lacunary Sequences, Theta-Compatible Moduli, and Lacunary Summability

This module formalizes the scalar lacunary summability foundations underlying the final section of
María del Pilar Romero de la Rosa, *On set-convergence statistically modulated*
(`arXiv:2307.02221`), under standard Lean axioms:
1. Lacunary sequences `IsLacunarySeq`, step lengths `lacunaryStep`, half-open integer blocks
   `lacunaryBlock`, pairwise disjointness, prefix partitions, and canonical examples
   (`powTwoLacunary`, `powTwoSqLacunary`, `sqLacunary`).
2. The lacunary upper-ratio functional `lacunaryModulusPhi` (with explicit upper-boundedness and
   coboundedness guards for `Filter.limsup` on `ℝ`) and $\theta$-compatible modulus functions
   `IsLacunaryCompatibleModulus`, proving automatic unboundedness under `IsLacunarySeq θ`,
   non-compatibility witness extraction, compatibility of `id` and `Filter.rpowModulus p`
   ($0 < p \le 1$), and non-compatibility of `Filter.logOneAddModulus` for every lacunary `θ`.
3. Scalar $(\theta, f)$-density `HasLacunaryModulusDensity`, lacunary $f$-statistical and classical
   lacunary statistical convergence (`IsLacunaryModulusStatConv`, `IsLacunaryStatConv`), lacunary
   $f$-strong and classical lacunary strong Cesàro convergence (`IsLacunaryModulusCesaroConv`,
   `IsLacunaryCesaroConv`), and unnormalized (`IsLacunaryUniformlyIntegrable`) and block-normalized
   (`IsNormLacunaryUniformlyIntegrable`) lacunary uniform integrability, together with comparison
   equivalences, Tauberian theorems, and separation witnesses when $\theta$-compatibility fails.

## Main declarations

* `Papers.arxiv_2307_02221.lacunaryStep`, `Papers.arxiv_2307_02221.lacunaryBlock`,
  `Papers.arxiv_2307_02221.IsLacunarySeq`, `Papers.arxiv_2307_02221.card_lacunaryBlock`,
  `Papers.arxiv_2307_02221.disjoint_lacunaryBlock`,
  `Papers.arxiv_2307_02221.biUnion_range_lacunaryBlock`,
  `Papers.arxiv_2307_02221.powTwoLacunary`, `Papers.arxiv_2307_02221.powTwoSqLacunary`,
  `Papers.arxiv_2307_02221.sqLacunary`.
* `Papers.arxiv_2307_02221.lacunaryModulusPhi`,
  `Papers.arxiv_2307_02221.isBoundedUnder_lacunaryModulusRatio`,
  `Papers.arxiv_2307_02221.isCoboundedUnder_lacunaryModulusRatio`,
  `Papers.arxiv_2307_02221.IsLacunaryCompatibleModulus`,
  `Papers.arxiv_2307_02221.IsLacunaryCompatibleModulus.isUnboundedModulus`,
  `Papers.arxiv_2307_02221.exists_pos_forall_pos_lt_lacunaryModulusPhi_of_not`,
  `Papers.arxiv_2307_02221.isLacunaryCompatibleModulus_id`,
  `Papers.arxiv_2307_02221.not_isLacunaryCompatibleModulus_logOneAddModulus`.
* `Papers.arxiv_2307_02221.HasLacunaryModulusDensity`,
  `Papers.arxiv_2307_02221.IsLacunaryModulusStatConv`,
  `Papers.arxiv_2307_02221.IsLacunaryStatConv`,
  `Papers.arxiv_2307_02221.IsLacunaryModulusCesaroConv`,
  `Papers.arxiv_2307_02221.IsLacunaryCesaroConv`,
  `Papers.arxiv_2307_02221.IsLacunaryUniformlyIntegrable`,
  `Papers.arxiv_2307_02221.IsNormLacunaryUniformlyIntegrable`,
  `Papers.arxiv_2307_02221.isLacunaryCesaroConv_of_isLacunaryStatConv_of_isNormLacunaryUI`.

## Source correspondence

Corresponds to Section 3 of `main.tex`:
* Lines 377–389: lacunary sequences, blocks $I_r = (k_{r-1}, k_r]$, step lengths
  $h_r = k_r - k_{r-1}$, $(\theta, f)$-density, and lacunary $f$-statistical / $f$-Cesàro
  convergences.
* Lines 398–401: `lacunaryModulusPhi` and
  `IsLacunaryCompatibleModulus`.
* Lines 404–491: scalar equivalences and indicator-set separation.
* Lines 495–553: scalar lacunary uniform integrability, Cesàro-statistical equivalence, and
  block-constant separation when $f$ is not $\theta$-compatible.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped NNReal Topology

namespace Papers.arxiv_2307_02221

/-! ### 1. Lacunary sequences, intervals, and canonical examples -/

/-- The `t`-th step length `θ (t + 1) - θ t` of a sequence `θ : ℕ → ℕ`, corresponding in zero-based
block indexing to $h_{t+1} = k_{t+1} - k_t$. -/
def lacunaryStep (θ : ℕ → ℕ) (t : ℕ) : ℕ := θ (t + 1) - θ t

/-- Definitional unfolding of `lacunaryStep`. -/
lemma lacunaryStep_def (θ : ℕ → ℕ) (t : ℕ) : lacunaryStep θ t = θ (t + 1) - θ t := rfl

/-- Evaluation of `lacunaryStep`. -/
@[simp, grind =]
lemma lacunaryStep_apply (θ : ℕ → ℕ) (t : ℕ) : lacunaryStep θ t = θ (t + 1) - θ t := rfl

/-- The `t`-th half-open integer block `Finset.Ioc (θ t) (θ (t + 1))` associated to `θ : ℕ → ℕ`,
corresponding in zero-based block indexing to $I_{t+1} = (k_t, k_{t+1}] \cap \mathbb{N}$. -/
def lacunaryBlock (θ : ℕ → ℕ) (t : ℕ) : Finset ℕ := Finset.Ioc (θ t) (θ (t + 1))

/-- Definitional unfolding of `lacunaryBlock`. -/
lemma lacunaryBlock_def (θ : ℕ → ℕ) (t : ℕ) :
    lacunaryBlock θ t = Finset.Ioc (θ t) (θ (t + 1)) := rfl

/-- Membership characterization for `lacunaryBlock`. -/
@[simp, grind =]
lemma mem_lacunaryBlock {θ : ℕ → ℕ} {t k : ℕ} :
    k ∈ lacunaryBlock θ t ↔ θ t < k ∧ k ≤ θ (t + 1) := Finset.mem_Ioc

/-- Set coercion of `lacunaryBlock θ t` as `Set.Ioc (θ t) (θ (t + 1))`. -/
lemma coe_lacunaryBlock (θ : ℕ → ℕ) (t : ℕ) :
    (lacunaryBlock θ t : Set ℕ) = Set.Ioc (θ t) (θ (t + 1)) := Finset.coe_Ioc (θ t) (θ (t + 1))

/-- A sequence `θ : ℕ → ℕ` is a *lacunary sequence* (Freedman–Sember–Raphael 1978; Fridy–Orhan
1993) if `θ 0 = 0`, `θ` is strictly increasing, and `lacunaryStep θ t → ∞` as `t → ∞`. -/
def IsLacunarySeq (θ : ℕ → ℕ) : Prop :=
  θ 0 = 0 ∧ StrictMono θ ∧ Filter.Tendsto (fun t : ℕ ↦ lacunaryStep θ t) Filter.atTop Filter.atTop

/-- Definitional unfolding of `IsLacunarySeq`. -/
lemma isLacunarySeq_def (θ : ℕ → ℕ) : IsLacunarySeq θ =
    (θ 0 = 0 ∧ StrictMono θ ∧
      Filter.Tendsto (fun t : ℕ ↦ lacunaryStep θ t) Filter.atTop Filter.atTop) := rfl

/-- Characterization of `IsLacunarySeq`. -/
@[simp, grind =]
lemma isLacunarySeq_iff {θ : ℕ → ℕ} : IsLacunarySeq θ ↔
    θ 0 = 0 ∧ StrictMono θ ∧
      Filter.Tendsto (fun t : ℕ ↦ lacunaryStep θ t) Filter.atTop Filter.atTop := Iff.rfl

/-- Initial value `θ 0 = 0` of a lacunary sequence `θ`. -/
theorem IsLacunarySeq.zero {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) : θ 0 = 0 := hθ.1

/-- Strict monotonicity of a lacunary sequence `θ`. -/
theorem IsLacunarySeq.strictMono {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) : StrictMono θ := hθ.2.1

/-- Monotonicity of a lacunary sequence `θ`. -/
theorem IsLacunarySeq.mono {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) : Monotone θ :=
  hθ.strictMono.monotone

/-- Divergence of the step lengths `lacunaryStep θ t` of a lacunary sequence to `atTop`. -/
theorem IsLacunarySeq.tendsto_step {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) :
    Filter.Tendsto (fun t : ℕ ↦ lacunaryStep θ t) Filter.atTop Filter.atTop := hθ.2.2

/-- Real-coerced divergence of `lacunaryStep θ t` to `+∞` as `t → ∞`. -/
theorem IsLacunarySeq.tendsto_step_coe {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) :
    Filter.Tendsto (fun t : ℕ ↦ (lacunaryStep θ t : ℝ)) Filter.atTop Filter.atTop :=
  tendsto_natCast_atTop_atTop.comp hθ.tendsto_step

/-- Every step length `lacunaryStep θ t` of a lacunary sequence is strictly positive. -/
theorem IsLacunarySeq.step_pos {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) (t : ℕ) :
    0 < lacunaryStep θ t := Nat.sub_pos_of_lt (hθ.strictMono (Nat.lt_succ_self t))

/-- Every step length `lacunaryStep θ t` of a lacunary sequence is nonzero. -/
theorem IsLacunarySeq.step_ne_zero {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) (t : ℕ) :
    lacunaryStep θ t ≠ 0 := (hθ.step_pos t).ne'

/-- The cardinality of `lacunaryBlock θ t` equals `lacunaryStep θ t` for every `θ : ℕ → ℕ`. -/
@[simp]
theorem card_lacunaryBlock (θ : ℕ → ℕ) (t : ℕ) :
    (lacunaryBlock θ t).card = lacunaryStep θ t :=
  Nat.card_Ioc (θ t) (θ (t + 1))

/-- Every block `lacunaryBlock θ t` of a lacunary sequence is nonempty. -/
theorem IsLacunarySeq.nonempty_lacunaryBlock {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) (t : ℕ) :
    (lacunaryBlock θ t).Nonempty :=
  ⟨θ (t + 1), mem_lacunaryBlock.mpr ⟨hθ.strictMono (Nat.lt_succ_self t), le_rfl⟩⟩

/-- Distinct blocks `lacunaryBlock θ t₁` and `lacunaryBlock θ t₂` of a monotone sequence `θ` are
disjoint. -/
theorem disjoint_lacunaryBlock {θ : ℕ → ℕ} (hθ : Monotone θ) {t₁ t₂ : ℕ} (hne : t₁ ≠ t₂) :
    Disjoint (lacunaryBlock θ t₁) (lacunaryBlock θ t₂) := by
  wlog hlt : t₁ < t₂ generalizing t₁ t₂
  · exact (this hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)).symm
  rw [Finset.disjoint_left]; intro k hk₁ hk₂; rw [mem_lacunaryBlock] at hk₁ hk₂
  have hle : θ (t₁ + 1) ≤ θ t₂ := hθ (Nat.succ_le_of_lt hlt)
  omega

/-- Prefix partition identity: for any monotone `θ : ℕ → ℕ` with `θ 0 = 0`, the union of the first
`R` lacunary blocks `(Finset.range R).biUnion (lacunaryBlock θ)` equals `Finset.Icc 1 (θ R)`. -/
theorem biUnion_range_lacunaryBlock {θ : ℕ → ℕ} (h0 : θ 0 = 0) (hθ : Monotone θ) (R : ℕ) :
    (Finset.range R).biUnion (lacunaryBlock θ) = Finset.Icc 1 (θ R) := by
  induction R with
  | zero => ext k; simp [h0]
  | succ R ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ih]
    have hle : θ R ≤ θ (R + 1) := hθ (Nat.le_succ R)
    ext k; simp only [Finset.mem_union, mem_lacunaryBlock, Finset.mem_Icc]; omega

/-- Prefix partition identity specialized to a lacunary sequence `θ`. -/
theorem IsLacunarySeq.biUnion_range_lacunaryBlock {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) (R : ℕ) :
    (Finset.range R).biUnion (lacunaryBlock θ) = Finset.Icc 1 (θ R) :=
  Papers.arxiv_2307_02221.biUnion_range_lacunaryBlock hθ.zero hθ.mono R

/-- The canonical dyadic lacunary sequence `0, 2, 4, 8, 16, …` (`0` at `0` and `2 ^ (r + 1)` at
`r + 1`). -/
def powTwoLacunary : ℕ → ℕ | 0 => 0 | r + 1 => 2 ^ (r + 1)

/-- Evaluation of `powTwoLacunary` at `0`. -/
@[simp, grind =] lemma powTwoLacunary_zero : powTwoLacunary 0 = 0 := rfl

/-- Evaluation of `powTwoLacunary` at `r + 1`. -/
@[simp, grind =] lemma powTwoLacunary_succ (r : ℕ) : powTwoLacunary (r + 1) = 2 ^ (r + 1) := rfl

/-- `powTwoLacunary` is a lacunary sequence. -/
theorem isLacunarySeq_powTwoLacunary : IsLacunarySeq powTwoLacunary := by
  refine ⟨rfl, strictMono_nat_of_lt_succ fun r ↦ ?_,
    Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id⟩
  · cases r with
    | zero => decide
    | succ k =>
      simpa only [powTwoLacunary_succ] using
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (k + 1))
  · change t ≤ lacunaryStep powTwoLacunary t
    cases t with
    | zero => decide
    | succ k =>
      simp only [lacunaryStep_apply, powTwoLacunary_succ]
      have hpow : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have htwo : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega

/-- The super-exponential lacunary sequence `0` at `0` and `2 ^ ((r + 1) ^ 2)` at `r + 1`. -/
def powTwoSqLacunary : ℕ → ℕ | 0 => 0 | r + 1 => 2 ^ ((r + 1) ^ 2)

/-- Evaluation of `powTwoSqLacunary` at `0`. -/
@[simp, grind =] lemma powTwoSqLacunary_zero : powTwoSqLacunary 0 = 0 := rfl

/-- Evaluation of `powTwoSqLacunary` at `r + 1`. -/
@[simp, grind =]
lemma powTwoSqLacunary_succ (r : ℕ) : powTwoSqLacunary (r + 1) = 2 ^ ((r + 1) ^ 2) := rfl

/-- `powTwoSqLacunary` is a lacunary sequence. -/
theorem isLacunarySeq_powTwoSqLacunary : IsLacunarySeq powTwoSqLacunary := by
  refine ⟨rfl, strictMono_nat_of_lt_succ fun r ↦ ?_,
    Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id⟩
  · cases r with
    | zero => decide
    | succ k =>
      simp only [powTwoSqLacunary_succ]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2)
        (Nat.pow_lt_pow_left (Nat.lt_succ_self (k + 1)) (by decide : 2 ≠ 0))
  · change t ≤ lacunaryStep powTwoSqLacunary t
    cases t with
    | zero => decide
    | succ k =>
      simp only [lacunaryStep_apply, powTwoSqLacunary_succ]
      have hsq_step : (k + 1) ^ 2 + 1 ≤ (k + 1 + 1) ^ 2 := by
        have hid : (k + 1 + 1) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
        omega
      have hpow_le : 2 ^ ((k + 1) ^ 2) + 2 ^ ((k + 1) ^ 2) ≤ 2 ^ ((k + 1 + 1) ^ 2) := by
        calc 2 ^ ((k + 1) ^ 2) + 2 ^ ((k + 1) ^ 2) = 2 ^ ((k + 1) ^ 2 + 1) := by ring
          _ ≤ 2 ^ ((k + 1 + 1) ^ 2) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hsq_step
      have hself : k + 1 ≤ 2 ^ ((k + 1) ^ 2) :=
        (Nat.le_self_pow (by decide : 2 ≠ 0) (k + 1)).trans Nat.lt_two_pow_self.le
      omega

/-- The quadratic lacunary sequence `r ↦ r ^ 2` (with step lengths `2 * t + 1`). -/
def sqLacunary (r : ℕ) : ℕ := r ^ 2

/-- Definitional unfolding of `sqLacunary`. -/
lemma sqLacunary_def (r : ℕ) : sqLacunary r = r ^ 2 := rfl

/-- Evaluation of `sqLacunary`. -/
@[simp, grind =] lemma sqLacunary_apply (r : ℕ) : sqLacunary r = r ^ 2 := rfl

/-- `sqLacunary` (`r ↦ r ^ 2`) is a lacunary sequence. -/
theorem isLacunarySeq_sqLacunary : IsLacunarySeq sqLacunary := by
  refine ⟨by simp, fun a b hab ↦ Nat.pow_lt_pow_left hab (by decide : 2 ≠ 0),
    Filter.tendsto_atTop_mono (fun t ↦ ?_) Filter.tendsto_id⟩
  change t ≤ lacunaryStep sqLacunary t; simp only [lacunaryStep_apply, sqLacunary_apply]
  have hsq : (t + 1) ^ 2 = t ^ 2 + (2 * t + 1) := by ring
  omega

/-! ### 2. $\theta$-compatible modulus functions -/

/-- The lacunary upper-ratio functional
$\varphi_\theta(\varepsilon) = \limsup_{t \to \infty} \frac{f(h_t \varepsilon)}{f(h_t)}$ associated
to `θ : ℕ → ℕ` and `f : ℝ≥0 → ℝ≥0`. -/
noncomputable def lacunaryModulusPhi (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) : ℝ :=
  Filter.limsup (fun t : ℕ ↦ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ))
    Filter.atTop

/-- Definitional unfolding of `lacunaryModulusPhi`. -/
lemma lacunaryModulusPhi_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) :
    lacunaryModulusPhi θ f ε = Filter.limsup
      (fun t : ℕ ↦ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ))
      Filter.atTop := rfl

/-- Upper-boundedness guard for the ratio inside `lacunaryModulusPhi`: for any modulus function `f`,
`t ↦ f (h_t * ε) / f h_t` is bounded above along `Filter.atTop` (avoiding the `sInf ∅ = 0` junk
default of `Filter.limsup` on `ℝ`). -/
theorem isBoundedUnder_lacunaryModulusRatio (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (ε : ℝ≥0) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun t : ℕ ↦ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ)) := by
  let m : ℕ := ⌊(ε : ℝ)⌋₊ + 1
  refine ⟨(m : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t : ℕ ↦ ?_)⟩
  rcases eq_or_ne (lacunaryStep θ t) 0 with h0 | hne
  · rw [h0]; simp [hf.map_zero]
  · have hpos : 0 < (f (lacunaryStep θ t) : ℝ) :=
      hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne))
    have hε_le : ε ≤ (m : ℝ≥0) := by
      rw [← NNReal.coe_le_coe]; dsimp only [m]; exact_mod_cast (Nat.lt_floor_add_one (ε : ℝ)).le
    have hnum_le : f ((lacunaryStep θ t : ℝ≥0) * ε) ≤ (m : ℝ≥0) * f (lacunaryStep θ t) := by
      calc f ((lacunaryStep θ t : ℝ≥0) * ε)
          ≤ f ((lacunaryStep θ t : ℝ≥0) * (m : ℝ≥0)) :=
            hf.mono (mul_le_mul_of_nonneg_left hε_le zero_le)
        _ = f ((m : ℝ≥0) * (lacunaryStep θ t : ℝ≥0)) := by rw [mul_comm]
        _ ≤ (m : ℝ≥0) * f (lacunaryStep θ t) := hf.natCast_mul_le m (lacunaryStep θ t)
    rw [div_le_iff₀ hpos]; exact_mod_cast hnum_le

/-- Coboundedness guard for the ratio inside `lacunaryModulusPhi`: the nonnegative sequence
`t ↦ f (h_t * ε) / f h_t` is cobounded under `(· ≤ ·)` along `Filter.atTop`. -/
theorem isCoboundedUnder_lacunaryModulusRatio (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (ε : ℝ≥0) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun t : ℕ ↦ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ)) := by
  refine ⟨0, fun a ha ↦ ?_⟩
  obtain ⟨t, ht⟩ := (Filter.eventually_map.mp ha).exists
  exact (div_nonneg (f ((lacunaryStep θ t : ℝ≥0) * ε)).coe_nonneg
    (f (lacunaryStep θ t)).coe_nonneg).trans ht

/-- At `ε = 0`, `lacunaryModulusPhi θ f 0 = 0` for every modulus function `f`. -/
@[simp]
theorem lacunaryModulusPhi_zero (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    lacunaryModulusPhi θ f 0 = 0 := by
  simp [lacunaryModulusPhi_def, hf.map_zero, Filter.limsup_const]

/-- For every modulus function `f`, `lacunaryModulusPhi θ f ε` is nonnegative. -/
theorem lacunaryModulusPhi_nonneg (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (ε : ℝ≥0) : 0 ≤ lacunaryModulusPhi θ f ε := by
  rw [lacunaryModulusPhi_def]
  exact Filter.le_limsup_of_frequently_le
    ((Filter.Eventually.of_forall fun _ : ℕ ↦ by positivity).frequently)
    (isBoundedUnder_lacunaryModulusRatio θ hf ε)

/-- For every modulus function `f`, `lacunaryModulusPhi θ f` is monotone on `ℝ≥0`. -/
theorem lacunaryModulusPhi_mono (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) :
    Monotone (lacunaryModulusPhi θ f) := fun ε₁ ε₂ hε ↦ by
  rw [lacunaryModulusPhi_def, lacunaryModulusPhi_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun t ↦ ?_)
    (isCoboundedUnder_lacunaryModulusRatio θ f ε₁)
    (isBoundedUnder_lacunaryModulusRatio θ hf ε₂)
  exact div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (hf.mono (mul_le_mul_of_nonneg_left hε zero_le)))
    (f (lacunaryStep θ t)).coe_nonneg

/-- Eventual upper bound criterion for `lacunaryModulusPhi θ f ε`, enabling downstream modules to
bound `lacunaryModulusPhi` without unfolding `Filter.limsup`. -/
theorem lacunaryModulusPhi_le_of_eventually (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0} {ε : ℝ≥0} {B : ℝ}
    (hB : ∀ᶠ t : ℕ in Filter.atTop,
      (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ) ≤ B) :
    lacunaryModulusPhi θ f ε ≤ B :=
  Filter.limsup_le_of_le (isCoboundedUnder_lacunaryModulusRatio θ f ε) hB

/-- Eventual lower bound criterion for `lacunaryModulusPhi θ f ε`. -/
theorem le_lacunaryModulusPhi_of_eventually (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {ε : ℝ≥0} {c : ℝ}
    (hc : ∀ᶠ t : ℕ in Filter.atTop,
      c ≤ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ)) :
    c ≤ lacunaryModulusPhi θ f ε :=
  Filter.le_limsup_of_frequently_le hc.frequently (isBoundedUnder_lacunaryModulusRatio θ hf ε)

/-- A map `f : ℝ≥0 → ℝ≥0` is a *$\theta$-compatible modulus function* (Romero de la Rosa) if `f` is
a modulus function and `lacunaryModulusPhi θ f ε → 0` as `ε → 0`. -/
def IsLacunaryCompatibleModulus (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) : Prop :=
  Filter.IsModulusFunction f ∧ Filter.Tendsto (lacunaryModulusPhi θ f) (𝓝 0) (𝓝 0)

/-- Definitional unfolding of `IsLacunaryCompatibleModulus`. -/
lemma isLacunaryCompatibleModulus_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) :
    IsLacunaryCompatibleModulus θ f =
      (Filter.IsModulusFunction f ∧ Filter.Tendsto (lacunaryModulusPhi θ f) (𝓝 0) (𝓝 0)) := rfl

/-- Characterization of `IsLacunaryCompatibleModulus`. -/
@[simp, grind =]
lemma isLacunaryCompatibleModulus_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} :
    IsLacunaryCompatibleModulus θ f ↔
      Filter.IsModulusFunction f ∧ Filter.Tendsto (lacunaryModulusPhi θ f) (𝓝 0) (𝓝 0) := Iff.rfl

/-- Right-hand punctured-limit (`𝓝[>] 0`) characterization of `IsLacunaryCompatibleModulus`. -/
theorem isLacunaryCompatibleModulus_iff_nhdsGT {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} :
    IsLacunaryCompatibleModulus θ f ↔
      Filter.IsModulusFunction f ∧ Filter.Tendsto (lacunaryModulusPhi θ f) (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun ⟨hf, ht⟩ ↦ ⟨hf, ht.mono_left nhdsWithin_le_nhds⟩, fun ⟨hf, ht⟩ ↦ ⟨hf, ?_⟩⟩
  rw [Metric.tendsto_nhds]; intro r hr
  obtain ⟨δ, hδ, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht r hr
  refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun {ε} hε ↦ ?_⟩
  rcases eq_zero_or_pos ε with rfl | hε_pos
  · simpa [lacunaryModulusPhi_zero θ hf] using hr
  · exact hmem hε_pos hε

/-- Every $\theta$-compatible modulus function is a modulus function. -/
theorem IsLacunaryCompatibleModulus.isModulusFunction {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : IsLacunaryCompatibleModulus θ f) : Filter.IsModulusFunction f := hf.1

/-- For any lacunary sequence `θ`, every $\theta$-compatible modulus function `f` is automatically
unbounded (`Filter.IsUnboundedModulus f`). -/
theorem IsLacunaryCompatibleModulus.isUnboundedModulus {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) :
    Filter.IsUnboundedModulus f := by
  refine ⟨hf.isModulusFunction, ?_⟩
  by_contra hnot_top
  rw [Filter.tendsto_atTop_atTop] at hnot_top
  push Not at hnot_top
  obtain ⟨M, hM_freq⟩ := hnot_top
  have hlt_M : ∀ n : ℕ, (f n : ℝ) < M := fun n ↦ by
    obtain ⟨m, hmn, hmM⟩ := hM_freq n
    exact (NNReal.coe_le_coe.mpr (hf.1.mono (Nat.cast_le.mpr hmn))).trans_lt hmM
  have hf1_pos : 0 < (f 1 : ℝ) := hf.1.coe_pos_iff.mpr one_pos
  have hf1_lt_M : (f 1 : ℝ) < M := by simpa using hlt_M 1
  have hM_pos : 0 < M := hf1_pos.trans hf1_lt_M
  obtain ⟨δ, hδ, hφ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hf.2 ((f 1 : ℝ) / M) (div_pos hf1_pos hM_pos))
  let ε : ℝ≥0 := Real.toNNReal (δ / 2)
  have hε_coe : (ε : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hε_pos : 0 < ε := NNReal.coe_pos.mp (by rw [hε_coe]; linarith)
  have hφ_lt : lacunaryModulusPhi θ f ε < (f 1 : ℝ) / M := by
    have hdist : dist ε 0 < δ := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg ε.coe_nonneg, hε_coe]; linarith
    have hd := hφ hdist
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lacunaryModulusPhi_nonneg θ hf.1 ε)] at hd
  let K : ℕ := ⌊1 / (ε : ℝ)⌋₊ + 1
  have hK_mul : (1 : ℝ≥0) ≤ (K : ℝ≥0) * ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_natCast]
    have hlt_fl : 1 / (ε : ℝ) < (K : ℝ) := by
      dsimp only [K]; exact_mod_cast Nat.lt_floor_add_one (1 / (ε : ℝ))
    exact ((div_lt_iff₀ (NNReal.coe_pos.mpr hε_pos)).mp hlt_fl).le
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      (f 1 : ℝ) / M ≤
        (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ) := by
    filter_upwards [hθ.tendsto_step (Filter.eventually_ge_atTop K)] with t ht
    have h1_le : (1 : ℝ≥0) ≤ (lacunaryStep θ t : ℝ≥0) * ε :=
      hK_mul.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) zero_le)
    have hf1_le : (f 1 : ℝ) ≤ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) :=
      NNReal.coe_le_coe.mpr (hf.1.mono h1_le)
    have hft_pos : 0 < (f (lacunaryStep θ t) : ℝ) :=
      hf.1.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos t))
    calc (f 1 : ℝ) / M
        ≤ (f 1 : ℝ) / (f (lacunaryStep θ t) : ℝ) :=
          div_le_div_of_nonneg_left hf1_pos.le hft_pos (hlt_M _).le
      _ ≤ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) / (f (lacunaryStep θ t) : ℝ) :=
          div_le_div_of_nonneg_right hf1_le hft_pos.le
  exact not_lt_of_ge (le_lacunaryModulusPhi_of_eventually θ hf.1 hev) hφ_lt

/-- If a modulus function `f` is not $\theta$-compatible, then there exists `c > 0` such that
`c < lacunaryModulusPhi θ f ε` for every `ε > 0`. -/
theorem exists_pos_forall_pos_lt_lacunaryModulusPhi_of_not {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnot : ¬ IsLacunaryCompatibleModulus θ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → c < lacunaryModulusPhi θ f ε := by
  rw [isLacunaryCompatibleModulus_iff_nhdsGT] at hnot
  have hnt : ¬ Filter.Tendsto (lacunaryModulusPhi θ f) (𝓝[>] 0) (𝓝 0) :=
    fun ht ↦ hnot ⟨hf, ht⟩
  rw [Metric.tendsto_nhdsWithin_nhds] at hnt
  push Not at hnt
  obtain ⟨r, hr_pos, hall⟩ := hnt
  refine ⟨r / 2, half_pos hr_pos, fun ε hε ↦ ?_⟩
  obtain ⟨ε₀, _, hε₀_lt, hr_le⟩ := hall (ε : ℝ) (NNReal.coe_pos.mpr hε)
  rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg ε₀.coe_nonneg] at hε₀_lt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (lacunaryModulusPhi_nonneg θ hf ε₀)] at hr_le
  linarith [lacunaryModulusPhi_mono θ hf (NNReal.coe_le_coe.mp hε₀_lt.le)]

/-- From `0 < c` and `c < lacunaryModulusPhi θ f ε`, extract arbitrarily large block indices
`t ≥ N` satisfying `c * f (lacunaryStep θ t) ≤ f (lacunaryStep θ t * ε)`. -/
theorem exists_ge_mul_le_of_lt_lacunaryModulusPhi {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} {ε : ℝ≥0} {c : ℝ}
    (hc_pos : 0 < c) (hlt : c < lacunaryModulusPhi θ f ε) (N : ℕ) :
    ∃ t ≥ N, c * (f (lacunaryStep θ t) : ℝ) ≤ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) := by
  have hfreq := Filter.frequently_lt_of_lt_limsup
    (isCoboundedUnder_lacunaryModulusRatio θ f ε) hlt
  obtain ⟨t, htN, hct⟩ := Filter.frequently_atTop.mp hfreq N
  have hft_ne : (f (lacunaryStep θ t) : ℝ) ≠ 0 := fun hzero ↦ by
    rw [hzero, div_zero] at hct; linarith
  have hft_pos : 0 < (f (lacunaryStep θ t) : ℝ) :=
    lt_of_le_of_ne (f (lacunaryStep θ t)).coe_nonneg hft_ne.symm
  exact ⟨t, htN, ((lt_div_iff₀ hft_pos).mp hct).le⟩

/-- Subsequence witness extraction for a non-$\theta$-compatible modulus function `f`: there exists
`c > 0` such that for every `ε > 0` and `N : ℕ`, some `t ≥ N` satisfies
`c * f (lacunaryStep θ t) ≤ f (lacunaryStep θ t * ε)`. -/
theorem exists_pos_forall_pos_exists_ge_mul_le_of_not {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnot : ¬ IsLacunaryCompatibleModulus θ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ≥0, 0 < ε → ∀ N : ℕ, ∃ t ≥ N,
      c * (f (lacunaryStep θ t) : ℝ) ≤ (f ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) := by
  obtain ⟨c, hc_pos, hall⟩ := exists_pos_forall_pos_lt_lacunaryModulusPhi_of_not hf hnot
  exact ⟨c, hc_pos, fun ε hε N ↦ exists_ge_mul_le_of_lt_lacunaryModulusPhi hc_pos (hall ε hε) N⟩

/-- Strictly increasing block-index extraction along any positive sequence `ε : ℕ → ℝ≥0` when a
modulus function `f` is not $\theta$-compatible. -/
theorem exists_strictMono_mul_le_of_not_isLacunaryCompatibleModulus {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) (hnot : ¬ IsLacunaryCompatibleModulus θ f)
    {ε : ℕ → ℝ≥0} (hε : ∀ k : ℕ, 0 < ε k) :
    ∃ c : ℝ, 0 < c ∧ ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ k : ℕ,
      c * (f (lacunaryStep θ (r k)) : ℝ) ≤ (f ((lacunaryStep θ (r k) : ℝ≥0) * ε k) : ℝ) := by
  classical
  obtain ⟨c, hc_pos, hex⟩ := exists_pos_forall_pos_exists_ge_mul_le_of_not hf hnot
  let step : ℕ → ℕ → ℕ := fun k prev ↦ (hex (ε k) (hε k) (prev + 1)).choose
  let r : ℕ → ℕ := fun k ↦ Nat.rec (hex (ε 0) (hε 0) 0).choose (fun m prev ↦ step (m + 1) prev) k
  refine ⟨c, hc_pos, r, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
  · exact (hex (ε (k + 1)) (hε (k + 1)) (r k + 1)).choose_spec.1
  · cases k with
    | zero => exact (hex (ε 0) (hε 0) 0).choose_spec.2
    | succ m => exact (hex (ε (m + 1)) (hε (m + 1)) (r m + 1)).choose_spec.2

/-- Exact value `lacunaryModulusPhi θ id ε = ε` for the identity modulus along any lacunary
sequence `θ`. -/
theorem lacunaryModulusPhi_id {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) (ε : ℝ≥0) :
    lacunaryModulusPhi θ id ε = (ε : ℝ) := by
  rw [lacunaryModulusPhi_def]
  have hcongr : ∀ᶠ t : ℕ in Filter.atTop,
      ((id ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ≥0) : ℝ) /
        ((id (lacunaryStep θ t : ℝ≥0) : ℝ≥0) : ℝ) = (ε : ℝ) :=
    Filter.Eventually.of_forall fun t ↦ by
      have hne : (lacunaryStep θ t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hθ.step_ne_zero t)
      simp only [id_eq, NNReal.coe_mul, NNReal.coe_natCast]
      exact mul_div_cancel_left₀ (ε : ℝ) hne
  rw [Filter.limsup_congr hcongr, Filter.limsup_const]

/-- The identity modulus `id : ℝ≥0 → ℝ≥0` is $\theta$-compatible for every lacunary sequence
`θ`. -/
theorem isLacunaryCompatibleModulus_id {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) :
    IsLacunaryCompatibleModulus θ id := by
  refine ⟨Filter.isModulusFunction_id, ?_⟩
  rw [funext (lacunaryModulusPhi_id hθ)]
  exact NNReal.continuous_coe.continuousAt.tendsto

/-- For every `p ∈ (0, 1]` and every lacunary sequence `θ`, the power modulus
`Filter.rpowModulus p` (`x ↦ x ^ p`) is $\theta$-compatible. -/
theorem isLacunaryCompatibleModulus_rpowModulus {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {p : ℝ}
    (hp : p ∈ Set.Ioc 0 1) :
    IsLacunaryCompatibleModulus θ (Filter.rpowModulus p) := by
  have hf : Filter.IsModulusFunction (Filter.rpowModulus p) :=
    Filter.isModulusFunction_rpowModulus hp
  refine ⟨hf, ?_⟩
  have hfun : lacunaryModulusPhi θ (Filter.rpowModulus p) =
      fun ε : ℝ≥0 ↦ (Filter.rpowModulus p ε : ℝ) := by
    ext ε
    rw [lacunaryModulusPhi_def]
    have hseq : (fun t : ℕ ↦
        ((Filter.rpowModulus p ((lacunaryStep θ t : ℝ≥0) * ε) : ℝ) /
          (Filter.rpowModulus p (lacunaryStep θ t) : ℝ))) =
        fun _ : ℕ ↦ (Filter.rpowModulus p ε : ℝ) := by
      ext t
      have hpos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := Nat.cast_pos.mpr (hθ.step_pos t)
      simp only [Filter.rpowModulus_apply, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_natCast]
      rw [Real.mul_rpow hpos.le ε.coe_nonneg,
        mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hpos p).ne']
    rw [hseq, Filter.limsup_const]
  rw [hfun]
  exact NNReal.tendsto_coe.mpr (hf.map_zero ▸ hf.continuousAt_zero.tendsto)

/-- For EVERY lacunary sequence `θ`, the logarithmic modulus `Filter.logOneAddModulus`
(`x ↦ log (1 + x)`) is NOT $\theta$-compatible. -/
theorem not_isLacunaryCompatibleModulus_logOneAddModulus {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) :
    ¬ IsLacunaryCompatibleModulus θ Filter.logOneAddModulus := by
  intro hcomp
  have hhalf : ∀ ε : ℝ≥0, 0 < ε →
      (1 / 2 : ℝ) ≤ lacunaryModulusPhi θ Filter.logOneAddModulus ε := by
    intro ε hε
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    let K : ℕ := max 1 (⌊1 / (ε : ℝ) ^ 2⌋₊ + 1)
    refine le_lacunaryModulusPhi_of_eventually θ Filter.isModulusFunction_logOneAddModulus ?_
    filter_upwards [hθ.tendsto_step (Filter.eventually_ge_atTop K)] with t ht
    have ht1 : 1 ≤ lacunaryStep θ t := (le_max_left 1 _).trans ht
    have htK : ⌊1 / (ε : ℝ) ^ 2⌋₊ + 1 ≤ lacunaryStep θ t := (le_max_right 1 _).trans ht
    have hsq_ge : 1 ≤ (lacunaryStep θ t : ℝ) * (ε : ℝ) ^ 2 :=
      ((div_lt_iff₀ (sq_pos_of_pos hε_pos)).mp
        ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast htK))).le
    have hpoly : 1 + (lacunaryStep θ t : ℝ) ≤ (1 + (lacunaryStep θ t : ℝ) * (ε : ℝ)) ^ 2 := by
      have hht_le := le_mul_of_one_le_right (Nat.cast_nonneg (lacunaryStep θ t)) hsq_ge
      nlinarith
    have hlog_le : Real.log (1 + (lacunaryStep θ t : ℝ)) ≤
        2 * Real.log (1 + (lacunaryStep θ t : ℝ) * (ε : ℝ)) := by
      have h := Real.log_le_log (by positivity) hpoly
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have h1_le_step : (1 : ℝ) ≤ (lacunaryStep θ t : ℝ) := by exact_mod_cast ht1
    have hlog_pos : 0 < Real.log (1 + (lacunaryStep θ t : ℝ)) := Real.log_pos (by linarith)
    simp only [Filter.coe_logOneAddModulus, NNReal.coe_mul, NNReal.coe_natCast]
    rw [div_le_div_iff₀ two_pos hlog_pos]
    linarith
  obtain ⟨δ, hδ, hlt⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcomp.2 (1 / 2) (by norm_num))
  let ε₀ : ℝ≥0 := Real.toNNReal (δ / 2)
  have hε₀_coe : (ε₀ : ℝ) = δ / 2 := Real.coe_toNNReal _ (by positivity)
  have hε₀_pos : 0 < ε₀ := NNReal.coe_pos.mp (by rw [hε₀_coe]; linarith)
  have hdist : dist ε₀ 0 < δ := by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg ε₀.coe_nonneg, hε₀_coe]; linarith
  have hd := hlt hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (lacunaryModulusPhi_nonneg θ Filter.isModulusFunction_logOneAddModulus ε₀)] at hd
  linarith [hhalf ε₀ hε₀_pos]

/-! ### 3. Scalar $(\theta, f)$-density, lacunary statistical and Cesàro convergences, and UI -/

private lemma tendsto_div_of_tendsto_modulus_div {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {a b : ℕ → ℝ≥0}
    (h : Filter.Tendsto (fun t : ℕ ↦ (f (a t) : ℝ) / (f (b t) : ℝ)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t : ℕ ↦ (a t : ℝ) / (b t : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let m : ℕ := k + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp h (1 / (m : ℝ)) (by positivity))
  refine Filter.eventually_atTop.mpr ⟨N, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases eq_or_ne (b t) 0 with hb0 | hb_ne
  · simp [hb0, hε]
  · have hbt_pos : 0 < (b t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb_ne)
    have hfbt_pos : 0 < (f (b t) : ℝ) := hf.coe_pos_iff.mpr (pos_iff_ne_zero.mpr hb_ne)
    refine lt_trans ?_ (by simpa [m] using hk : 1 / (m : ℝ) < ε)
    by_contra! hge
    have hmul : b t ≤ (m : ℝ≥0) * a t := by
      have hreal := (div_le_div_iff₀ hm_pos hbt_pos).mp hge
      exact NNReal.coe_le_coe.mp (by push_cast; linarith)
    have hf_le : (f (b t) : ℝ) ≤ (m : ℝ) * (f (a t) : ℝ) := by
      exact_mod_cast (hf.mono hmul).trans (hf.natCast_mul_le m (a t))
    have hlt_m := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_m
    linarith [(div_lt_div_iff₀ hfbt_pos hm_pos).mp hlt_m]

private lemma tendsto_modulus_div_of_tendsto_div {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) {a : ℕ → ℝ≥0}
    (h : Filter.Tendsto (fun t : ℕ ↦ (a t : ℝ) / (lacunaryStep θ t : ℝ)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t : ℕ ↦ (f (a t) : ℝ) / (f (lacunaryStep θ t) : ℝ))
      Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ_r, hδ_r, hφ_nhds⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hf.2 (η / 2) (half_pos hη))
  let δ : ℝ≥0 := Real.toNNReal (δ_r / 2)
  have hδ_coe : (δ : ℝ) = δ_r / 2 := Real.coe_toNNReal _ (by positivity)
  have hδ_pos : (0 : ℝ) < (δ : ℝ) := by rw [hδ_coe]; linarith
  have hφ_lt : lacunaryModulusPhi θ f δ < η := by
    have hdist : dist δ 0 < δ_r := by
      rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg δ.coe_nonneg, hδ_coe]; linarith
    have hd := hφ_nhds hdist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (lacunaryModulusPhi_nonneg θ hf.1 δ)] at hd
    linarith
  have hev_φ : ∀ᶠ t : ℕ in Filter.atTop,
      (f ((lacunaryStep θ t : ℝ≥0) * δ) : ℝ) / (f (lacunaryStep θ t) : ℝ) < η :=
    Filter.eventually_lt_of_limsup_lt hφ_lt (isBoundedUnder_lacunaryModulusRatio θ hf.1 δ)
  have hev_a : ∀ᶠ t : ℕ in Filter.atTop, (a t : ℝ) / (lacunaryStep θ t : ℝ) < (δ : ℝ) := by
    filter_upwards [Metric.tendsto_nhds.mp h (δ : ℝ) hδ_pos] with t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht
  filter_upwards [hev_φ, hev_a] with t ht_φ ht_a
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hstep_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := Nat.cast_pos.mpr (hθ.step_pos t)
  have ha_le : a t ≤ (lacunaryStep θ t : ℝ≥0) * δ := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast]
    linarith [(div_lt_iff₀ hstep_pos).mp ht_a]
  exact (div_le_div_of_nonneg_right (NNReal.coe_le_coe.mpr (hf.1.mono ha_le))
    (f (lacunaryStep θ t)).coe_nonneg).trans_lt ht_φ

private lemma ncard_setOf_inter_coe_finset {P : ℕ → Prop} [DecidablePred P] (s : Finset ℕ) :
    ({k : ℕ | P k} ∩ (s : Set ℕ)).ncard = (s.filter P).card := by
  have heq : {k : ℕ | P k} ∩ (s : Set ℕ) = ((s.filter P : Finset ℕ) : Set ℕ) := by
    rw [Finset.coe_filter]; ext k; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

section LacunaryModulusDensity

/-- A subset `A ⊆ ℕ` has *$(\theta, f)$-density* equal to `d : ℝ` (Bhardwaj–Dhawan 2017; Romero de
la Rosa 2022) if `f ((A ∩ lacunaryBlock θ t).ncard) / f (lacunaryStep θ t) → d` as `t → ∞`. -/
def HasLacunaryModulusDensity (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (A : Set ℕ) (d : ℝ) : Prop :=
  Filter.Tendsto
    (fun t : ℕ ↦ (f ((A ∩ ↑(lacunaryBlock θ t)).ncard) : ℝ) / (f (lacunaryStep θ t) : ℝ))
    Filter.atTop (𝓝 d)

/-- Definitional unfolding of `HasLacunaryModulusDensity`. -/
lemma hasLacunaryModulusDensity_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (A : Set ℕ) (d : ℝ) :
    HasLacunaryModulusDensity θ f A d =
      Filter.Tendsto
        (fun t : ℕ ↦ (f ((A ∩ ↑(lacunaryBlock θ t)).ncard) : ℝ) / (f (lacunaryStep θ t) : ℝ))
        Filter.atTop (𝓝 d) := rfl

/-- Characterization of `HasLacunaryModulusDensity`. -/
@[simp, grind =]
lemma hasLacunaryModulusDensity_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} {A : Set ℕ} {d : ℝ} :
    HasLacunaryModulusDensity θ f A d ↔
      Filter.Tendsto
        (fun t : ℕ ↦ (f ((A ∩ ↑(lacunaryBlock θ t)).ncard) : ℝ) / (f (lacunaryStep θ t) : ℝ))
        Filter.atTop (𝓝 d) := Iff.rfl

/-- For every modulus function `f`, the empty set has $(\theta, f)$-density `0`. -/
theorem hasLacunaryModulusDensity_empty (θ : ℕ → ℕ) {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) : HasLacunaryModulusDensity θ f ∅ 0 := by
  rw [hasLacunaryModulusDensity_iff]; simp [hf.map_zero]

/-- For ANY modulus function `f` (even bounded!) and any lacunary sequence `θ`, every finite subset
`A ⊆ ℕ` has $(\theta, f)$-density `0` because `A ∩ lacunaryBlock θ t = ∅` for sufficiently large
`t`. -/
theorem Set.Finite.hasLacunaryModulusDensity_zero {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f) {A : Set ℕ} (hA : A.Finite) :
    HasLacunaryModulusDensity θ f A 0 := by
  rw [hasLacunaryModulusDensity_iff]
  obtain ⟨M, hM⟩ := hA.bddAbove
  refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
  filter_upwards [Filter.eventually_ge_atTop M] with t ht
  have hempty : A ∩ ↑(lacunaryBlock θ t) = ∅ := by
    ext k
    simp only [Set.mem_inter_iff, Finset.mem_coe, mem_lacunaryBlock, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hkA hlt _
    have hk_le : k ≤ M := hM hkA
    have ht_le : t ≤ θ t := hθ.strictMono.id_le t
    omega
  simp [hempty, hf.map_zero]

/-- Downward heredity of $(\theta, f)$-density `0`: if `A ⊆ B` and `B` has $(\theta, f)$-density
`0`, then `A` has $(\theta, f)$-density `0`. -/
theorem HasLacunaryModulusDensity.mono_zero {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A B : Set ℕ} (hsub : A ⊆ B)
    (hB : HasLacunaryModulusDensity θ f B 0) : HasLacunaryModulusDensity θ f A 0 := by
  rw [hasLacunaryModulusDensity_iff] at hB ⊢
  refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) hB
  have hfin : (B ∩ ↑(lacunaryBlock θ t)).Finite :=
    (lacunaryBlock θ t).finite_toSet.subset Set.inter_subset_right
  have hcard : (A ∩ ↑(lacunaryBlock θ t)).ncard ≤ (B ∩ ↑(lacunaryBlock θ t)).ncard :=
    Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) hfin
  exact div_le_div_of_nonneg_right
    (NNReal.coe_le_coe.mpr (hf.mono (Nat.cast_le.mpr hcard)))
    (f (lacunaryStep θ t)).coe_nonneg

/-- Binary-union closure of $(\theta, f)$-density `0` for any modulus function `f`. -/
theorem HasLacunaryModulusDensity.union_zero {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A B : Set ℕ}
    (hA : HasLacunaryModulusDensity θ f A 0) (hB : HasLacunaryModulusDensity θ f B 0) :
    HasLacunaryModulusDensity θ f (A ∪ B) 0 := by
  rw [hasLacunaryModulusDensity_iff] at hA hB ⊢
  have hsum : Filter.Tendsto (fun t : ℕ ↦
      (f ((A ∩ ↑(lacunaryBlock θ t)).ncard) : ℝ) / (f (lacunaryStep θ t) : ℝ) +
        (f ((B ∩ ↑(lacunaryBlock θ t)).ncard) : ℝ) / (f (lacunaryStep θ t) : ℝ))
      Filter.atTop (𝓝 0) := by simpa only [add_zero] using hA.add hB
  refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) hsum
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (f (lacunaryStep θ t)).coe_nonneg
  have hcard : ((A ∪ B) ∩ ↑(lacunaryBlock θ t)).ncard ≤
      (A ∩ ↑(lacunaryBlock θ t)).ncard + (B ∩ ↑(lacunaryBlock θ t)).ncard := by
    rw [Set.union_inter_distrib_right]; exact Set.ncard_union_le _ _
  have hle : f (((A ∪ B) ∩ ↑(lacunaryBlock θ t)).ncard) ≤
      f ((A ∩ ↑(lacunaryBlock θ t)).ncard) + f ((B ∩ ↑(lacunaryBlock θ t)).ncard) :=
    (hf.mono (by exact_mod_cast hcard)).trans (hf.add_le _ _)
  exact_mod_cast hle

/-- For any modulus function `f`, $(\theta, f)$-density `0` implies classical lacunary density `0`
(`HasLacunaryModulusDensity θ id A 0`). -/
theorem HasLacunaryModulusDensity.id_zero {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {A : Set ℕ} (hA : HasLacunaryModulusDensity θ f A 0) :
    HasLacunaryModulusDensity θ id A 0 := by
  rw [hasLacunaryModulusDensity_iff] at hA ⊢
  simpa only [id_eq, NNReal.coe_natCast] using tendsto_div_of_tendsto_modulus_div hf
    (a := fun t ↦ ((A ∩ ↑(lacunaryBlock θ t)).ncard : ℝ≥0))
    (b := fun t ↦ (lacunaryStep θ t : ℝ≥0)) hA

/-- For any lacunary sequence `θ` and $\theta$-compatible modulus `f`, classical lacunary density
`0` implies $(\theta, f)$-density `0`. -/
theorem IsLacunaryCompatibleModulus.hasLacunaryModulusDensity_zero_of_id {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) {A : Set ℕ}
    (hA : HasLacunaryModulusDensity θ id A 0) : HasLacunaryModulusDensity θ f A 0 := by
  rw [hasLacunaryModulusDensity_iff] at hA ⊢
  exact tendsto_modulus_div_of_tendsto_div hθ hf
    (a := fun t ↦ ((A ∩ ↑(lacunaryBlock θ t)).ncard : ℝ≥0))
    (by simpa only [id_eq, NNReal.coe_natCast] using hA)

/-- Subset separation witness when `f` is not $\theta$-compatible: for any lacunary sequence `θ`
and non-$\theta$-compatible modulus `f`, there exists `A ⊆ ℕ` of $(\theta, \mathrm{id})$-density
`0` that does NOT have $(\theta, f)$-density `0`. -/
theorem exists_hasLacunaryModulusDensity_id_zero_not_modulus_of_not {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hnot : ¬ IsLacunaryCompatibleModulus θ f) :
    ∃ A : Set ℕ, HasLacunaryModulusDensity θ id A 0 ∧ ¬ HasLacunaryModulusDensity θ f A 0 := by
  classical
  obtain ⟨T₄, hT₄⟩ := Filter.eventually_atTop.mp (hθ.tendsto_step (Filter.eventually_ge_atTop 4))
  let ε₀ : ℕ → ℝ≥0 := fun k ↦ 1 / ((k + 2 : ℕ) : ℝ≥0)
  obtain ⟨c, hc_pos, r₀, hr₀_strict, hr₀_bound⟩ :=
    exists_strictMono_mul_le_of_not_isLacunaryCompatibleModulus hf hnot
      (ε := ε₀) fun k ↦ by dsimp only [ε₀]; positivity
  let r : ℕ → ℕ := fun k ↦ r₀ (k + T₄)
  let ε : ℕ → ℝ≥0 := fun k ↦ ε₀ (k + T₄)
  have hr_strict : StrictMono r := fun a b hab ↦ hr₀_strict (Nat.add_lt_add_right hab T₄)
  have hr_ge_T₄ : ∀ k : ℕ, T₄ ≤ r k := fun k ↦
    (Nat.le_add_left T₄ k).trans (hr₀_strict.id_le (k + T₄))
  have hr_bound : ∀ k : ℕ, c * (f (lacunaryStep θ (r k)) : ℝ) ≤
      (f ((lacunaryStep θ (r k) : ℝ≥0) * ε k) : ℝ) := fun k ↦ hr₀_bound (k + T₄)
  let nk : ℕ → ℕ := fun k ↦ ⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ + 1
  have hnk_le_step : ∀ k : ℕ, nk k ≤ lacunaryStep θ (r k) := fun k ↦ by
    have hstep4 : (4 : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) := by
      exact_mod_cast hT₄ (r k) (hr_ge_T₄ k)
    have hε_half : (ε k : ℝ) ≤ 1 / 2 := by
      dsimp only [ε, ε₀]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
      exact one_div_le_one_div_of_le two_pos (by exact_mod_cast Nat.le_add_left 2 (k + T₄))
    have hfl_le : (⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ : ℝ) ≤
        (lacunaryStep θ (r k) : ℝ) / 2 :=
      (Nat.floor_le (by positivity)).trans
        (by linarith [mul_le_mul_of_nonneg_left hε_half (Nat.cast_nonneg (lacunaryStep θ (r k)))])
    exact_mod_cast (show (⌊(lacunaryStep θ (r k) : ℝ) * (ε k : ℝ)⌋₊ : ℝ) + 1 ≤
      (lacunaryStep θ (r k) : ℝ) by linarith)
  let Ak : ℕ → Finset ℕ := fun k ↦ Finset.Ioc (θ (r k + 1) - nk k) (θ (r k + 1))
  have hAk_sub : ∀ k : ℕ, Ak k ⊆ lacunaryBlock θ (r k) := fun k m hm ↦ by
    rw [Finset.mem_Ioc] at hm; rw [mem_lacunaryBlock]
    have hle := hnk_le_step k; have hmono := hθ.mono (Nat.le_succ (r k))
    simp only [lacunaryStep_apply] at hle; omega
  have hAk_card : ∀ k : ℕ, (Ak k).card = nk k := fun k ↦ by
    have hle := hnk_le_step k; have hmono := hθ.mono (Nat.le_succ (r k))
    simp only [lacunaryStep_apply] at hle; dsimp only [Ak]; rw [Nat.card_Ioc]; omega
  let A : Set ℕ := ⋃ k : ℕ, (Ak k : Set ℕ)
  have hinter_out : ∀ t : ℕ, (∀ k : ℕ, r k ≠ t) → A ∩ ↑(lacunaryBlock θ t) = ∅ := fun t hne ↦ by
    ext m
    simp only [A, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe, Set.mem_empty_iff_false,
      iff_false, not_and, forall_exists_index]
    exact fun k hmk hmt ↦
      Finset.disjoint_left.mp (disjoint_lacunaryBlock hθ.mono (hne k)) (hAk_sub k hmk) hmt
  have hinter_in : ∀ k : ℕ, A ∩ ↑(lacunaryBlock θ (r k)) = (Ak k : Set ℕ) := fun k ↦ by
    ext m; simp only [A, Set.mem_inter_iff, Set.mem_iUnion, Finset.mem_coe]
    refine ⟨?_, fun hm ↦ ⟨⟨k, hm⟩, hAk_sub k hm⟩⟩
    rintro ⟨⟨j, hmj⟩, hmk⟩
    rcases eq_or_ne j k with rfl | hne
    · exact hmj
    · exact (Finset.disjoint_left.mp
        (disjoint_lacunaryBlock hθ.mono (hr_strict.injective.ne hne)) (hAk_sub j hmj) hmk).elim
  refine ⟨A, ?_, ?_⟩
  · rw [hasLacunaryModulusDensity_iff, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hη)
    obtain ⟨T_big, hT_big⟩ := Filter.eventually_atTop.mp
      (hθ.tendsto_step_coe (Filter.eventually_ge_atTop (2 / η + 1)))
    refine Filter.eventually_atTop.mpr ⟨max T_big (r (K₁ + 1)), fun t ht ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hmem : ∃ k : ℕ, r k = t
    · obtain ⟨k, rfl⟩ := hmem
      have hk_gt : K₁ < k := by
        by_contra! hle
        have hr_le : r k ≤ r K₁ := hr_strict.monotone hle
        have hr_lt : r K₁ < r (K₁ + 1) := hr_strict (Nat.lt_succ_self K₁)
        have hmax : r (K₁ + 1) ≤ r k := (le_max_right _ _).trans ht
        omega
      rw [hinter_in k, Set.ncard_coe_finset, hAk_card k]
      simp only [id_eq, NNReal.coe_natCast]
      have hstep_pos : (0 : ℝ) < (lacunaryStep θ (r k) : ℝ) :=
        Nat.cast_pos.mpr (hθ.step_pos (r k))
      have hstep_big : 2 / η + 1 ≤ (lacunaryStep θ (r k) : ℝ) :=
        hT_big (r k) ((le_max_left _ _).trans ht)
      have hnk_upper : (nk k : ℝ) ≤ (lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) + 1 := by
        dsimp only [nk]; push_cast
        linarith [Nat.floor_le (show 0 ≤ (lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) by positivity)]
      have hdiv_le : (nk k : ℝ) / (lacunaryStep θ (r k) : ℝ) ≤
          (ε k : ℝ) + 1 / (lacunaryStep θ (r k) : ℝ) := by
        calc (nk k : ℝ) / (lacunaryStep θ (r k) : ℝ)
            ≤ ((lacunaryStep θ (r k) : ℝ) * (ε k : ℝ) + 1) / (lacunaryStep θ (r k) : ℝ) :=
              div_le_div_of_nonneg_right hnk_upper hstep_pos.le
          _ = (ε k : ℝ) + 1 / (lacunaryStep θ (r k) : ℝ) := by
              rw [add_div, mul_div_cancel_left₀ _ hstep_pos.ne']
      have hε_lt : (ε k : ℝ) < η / 2 := by
        dsimp only [ε, ε₀]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
        have hk_le : ((K₁ : ℝ) + 1) ≤ ((k + T₄ + 2 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : K₁ + 1 ≤ k + T₄ + 2)
        exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hK₁
      have hinv_lt : 1 / (lacunaryStep θ (r k) : ℝ) < η / 2 := by
        rw [div_lt_div_iff₀ hstep_pos two_pos]
        linarith [(div_lt_iff₀ hη).mp (show 2 / η < (lacunaryStep θ (r k) : ℝ) by linarith)]
      linarith
    · push Not at hmem; rw [hinter_out t hmem]; simp [hη]
  · intro hAf
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (hasLacunaryModulusDensity_iff.mp hAf) c hc_pos)
    have hlt_c := hN (r N) (hr_strict.id_le N)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), hinter_in N,
      Set.ncard_coe_finset, hAk_card N] at hlt_c
    have hnk_ge : (lacunaryStep θ (r N) : ℝ≥0) * ε N ≤ (nk N : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_natCast]
      dsimp only [nk]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hfn_ge : c * (f (lacunaryStep θ (r N)) : ℝ) ≤ (f (nk N) : ℝ) :=
      (hr_bound N).trans (NNReal.coe_le_coe.mpr (hf.mono hnk_ge))
    have hft_pos : 0 < (f (lacunaryStep θ (r N)) : ℝ) :=
      hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos (r N)))
    linarith [(le_div_iff₀ hft_pos).mpr hfn_ge]

end LacunaryModulusDensity

/-! ### Lacunary statistical and Cesàro convergences on pseudo-metric spaces -/

section PseudoMetric

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *lacunary $f$-statistically convergent* to
`L : Y` along `θ : ℕ → ℕ` if `{k : ℕ | ε < dist (x k) L}` has $(\theta, f)$-density `0` for every
`ε > 0`. -/
def IsLacunaryModulusStatConv (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) : Prop :=
  ∀ ε > 0, HasLacunaryModulusDensity θ f {k : ℕ | ε < dist (x k) L} 0

/-- Definitional unfolding of `IsLacunaryModulusStatConv`. -/
lemma isLacunaryModulusStatConv_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) :
    IsLacunaryModulusStatConv θ f x L =
      ∀ ε > 0, HasLacunaryModulusDensity θ f {k : ℕ | ε < dist (x k) L} 0 := rfl

/-- Characterization of `IsLacunaryModulusStatConv`. -/
@[grind =]
lemma isLacunaryModulusStatConv_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusStatConv θ f x L ↔
      ∀ ε > 0, HasLacunaryModulusDensity θ f {k : ℕ | ε < dist (x k) L} 0 := Iff.rfl

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *lacunary statistically convergent*
(Fridy–Orhan 1993) to `L : Y` along `θ` if it is lacunary $\mathrm{id}$-statistically convergent to
`L`. -/
def IsLacunaryStatConv (θ : ℕ → ℕ) (x : ℕ → Y) (L : Y) : Prop :=
  IsLacunaryModulusStatConv θ id x L

/-- Definitional unfolding of `IsLacunaryStatConv`. -/
lemma isLacunaryStatConv_def (θ : ℕ → ℕ) (x : ℕ → Y) (L : Y) :
    IsLacunaryStatConv θ x L = IsLacunaryModulusStatConv θ id x L := rfl

/-- Characterization of `IsLacunaryStatConv` in terms of `HasLacunaryModulusDensity θ id`. -/
@[grind =]
lemma isLacunaryStatConv_iff {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y} :
    IsLacunaryStatConv θ x L ↔
      ∀ ε > 0, HasLacunaryModulusDensity θ id {k : ℕ | ε < dist (x k) L} 0 := Iff.rfl

/-- Equivalence between strict (`ε < dist (x k) L`) and non-strict (`ε ≤ dist (x k) L`) threshold
formulations of `IsLacunaryModulusStatConv` for any modulus function `f`. -/
theorem isLacunaryModulusStatConv_iff_le {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusStatConv θ f x L ↔
      ∀ ε > 0, HasLacunaryModulusDensity θ f {k : ℕ | ε ≤ dist (x k) L} 0 := by
  refine ⟨fun hx ε hε ↦ (hx (ε / 2) (half_pos hε)).mono_zero hf fun k hk ↦ ?_,
    fun hx ε hε ↦ (hx ε hε).mono_zero hf fun k hk ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hk ⊢; linarith
  · rw [Set.mem_ofPred_eq] at hk ⊢; exact hk.le

/-- Equivalence between strict (`>`) and non-strict (`≥`) threshold formulations of
`IsLacunaryStatConv`. -/
theorem isLacunaryStatConv_iff_le {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y} :
    IsLacunaryStatConv θ x L ↔
      ∀ ε > 0, HasLacunaryModulusDensity θ id {k : ℕ | ε ≤ dist (x k) L} 0 :=
  isLacunaryModulusStatConv_iff_le Filter.isModulusFunction_id

/-- Explicit `Finset.filter` block-ratio characterization of `IsLacunaryModulusStatConv`. -/
theorem isLacunaryModulusStatConv_iff_tendsto {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusStatConv θ f x L ↔
      ∀ ε > 0, Filter.Tendsto
        (fun t : ℕ ↦
          (f (((lacunaryBlock θ t).filter (fun k ↦ ε < dist (x k) L)).card) : ℝ) /
            (f (lacunaryStep θ t) : ℝ))
        Filter.atTop (𝓝 0) := by
  rw [isLacunaryModulusStatConv_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  rw [hasLacunaryModulusDensity_iff]; simp only [ncard_setOf_inter_coe_finset]

/-- Explicit `Finset.filter` block-ratio characterization of classical `IsLacunaryStatConv`. -/
theorem isLacunaryStatConv_iff_tendsto {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y} :
    IsLacunaryStatConv θ x L ↔
      ∀ ε > 0, Filter.Tendsto
        (fun t : ℕ ↦
          (((lacunaryBlock θ t).filter (fun k ↦ ε < dist (x k) L)).card : ℝ) /
            (lacunaryStep θ t : ℝ))
        Filter.atTop (𝓝 0) := by
  rw [isLacunaryStatConv_def, isLacunaryModulusStatConv_iff_tendsto]
  simp only [id_eq, NNReal.coe_natCast]

/-- Ordinary convergence implies lacunary $f$-statistical convergence for ANY modulus function `f`
and any lacunary sequence `θ`. -/
theorem Tendsto.isLacunaryModulusStatConv {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 L)) : IsLacunaryModulusStatConv θ f x L := by
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hx ε hε)
  refine Set.Finite.hasLacunaryModulusDensity_zero hθ hf ((Set.finite_Iio N).subset fun k hk ↦ ?_)
  rw [Set.mem_ofPred_eq] at hk; rw [Set.mem_Iio]
  by_contra! hge; exact not_lt_of_ge hk.le (hN k hge)

/-- Ordinary convergence implies classical lacunary statistical convergence along any lacunary
sequence `θ`. -/
theorem Tendsto.isLacunaryStatConv {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {x : ℕ → Y} {L : Y}
    (hx : Filter.Tendsto x Filter.atTop (𝓝 L)) : IsLacunaryStatConv θ x L :=
  Tendsto.isLacunaryModulusStatConv hθ Filter.isModulusFunction_id hx

/-- Uniqueness up to zero pseudo-distance of lacunary statistical limits along any lacunary
sequence `θ`. -/
theorem IsLacunaryStatConv.dist_eq_zero {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {x : ℕ → Y}
    {L₁ L₂ : Y} (h₁ : IsLacunaryStatConv θ x L₁) (h₂ : IsLacunaryStatConv θ x L₂) :
    dist L₁ L₂ = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
  let A₁ : Set ℕ := {k : ℕ | ε / 2 ≤ dist (x k) L₁}
  let A₂ : Set ℕ := {k : ℕ | ε / 2 ≤ dist (x k) L₂}
  have hunion : HasLacunaryModulusDensity θ id (A₁ ∪ A₂) 0 :=
    (isLacunaryStatConv_iff_le.mp h₁ (ε / 2) (half_pos hε)).union_zero Filter.isModulusFunction_id
      (isLacunaryStatConv_iff_le.mp h₂ (ε / 2) (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (hasLacunaryModulusDensity_iff.mp hunion) 1 one_pos)
  have hlt1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
  simp only [id_eq, NNReal.coe_natCast] at hlt1
  have hnot_sub : ¬ ((lacunaryBlock θ N : Set ℕ) ⊆ A₁ ∪ A₂) := fun hsub ↦ by
    rw [Set.inter_eq_self_of_subset_right hsub, Set.ncard_coe_finset,
      card_lacunaryBlock θ,
      div_self (Nat.cast_ne_zero.mpr (hθ.step_ne_zero N))] at hlt1
    exact lt_irrefl 1 hlt1
  obtain ⟨k, _, hk_not⟩ := Set.not_subset.mp hnot_sub
  simp only [A₁, A₂, Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hk_not
  have hlt_ε : dist L₁ L₂ < ε := by
    calc dist L₁ L₂
        ≤ dist L₁ (x k) + dist (x k) L₂ := dist_triangle _ _ _
      _ = dist (x k) L₁ + dist (x k) L₂ := by rw [dist_comm L₁ (x k)]
      _ < ε / 2 + ε / 2 := add_lt_add hk_not.1 hk_not.2
      _ = ε := add_halves ε
  linarith

/-- For any modulus function `f`, lacunary $f$-statistical convergence implies classical lacunary
statistical convergence. -/
theorem IsLacunaryModulusStatConv.isLacunaryStatConv {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y}
    (hx : IsLacunaryModulusStatConv θ f x L) : IsLacunaryStatConv θ x L :=
  fun ε hε ↦ (hx ε hε).id_zero hf

/-- Equivalence of lacunary $f$-statistical convergence and classical lacunary statistical
convergence when `f` is $\theta$-compatible. -/
theorem IsLacunaryCompatibleModulus.isLacunaryModulusStatConv_iff_isLacunaryStatConv {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f) {x : ℕ → Y}
    {L : Y} : IsLacunaryModulusStatConv θ f x L ↔ IsLacunaryStatConv θ x L :=
  ⟨fun h ↦ h.isLacunaryStatConv hf.isModulusFunction,
   fun h ε hε ↦ hf.hasLacunaryModulusDensity_zero_of_id hθ (h ε hε)⟩

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *lacunary $f$-strong Cesàro convergent* to
`L : Y` along `θ : ℕ → ℕ` if
`f (∑ k ∈ lacunaryBlock θ t, toNNReal (dist (x k) L)) / f (lacunaryStep θ t) → 0` as `t → ∞`. -/
def IsLacunaryModulusCesaroConv (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) : Prop :=
  Filter.Tendsto (fun t : ℕ ↦ (f (∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L)) : ℝ) /
    (f (lacunaryStep θ t) : ℝ)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsLacunaryModulusCesaroConv`. -/
lemma isLacunaryModulusCesaroConv_def (θ : ℕ → ℕ) (f : ℝ≥0 → ℝ≥0) (x : ℕ → Y) (L : Y) :
    IsLacunaryModulusCesaroConv θ f x L =
      Filter.Tendsto (fun t : ℕ ↦ (f (∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L)) : ℝ) /
        (f (lacunaryStep θ t) : ℝ)) Filter.atTop (𝓝 0) := rfl

/-- Characterization of `IsLacunaryModulusCesaroConv`. -/
@[simp, grind =]
lemma isLacunaryModulusCesaroConv_iff {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0} {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusCesaroConv θ f x L ↔
      Filter.Tendsto (fun t : ℕ ↦ (f (∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L)) : ℝ) /
        (f (lacunaryStep θ t) : ℝ)) Filter.atTop (𝓝 0) := Iff.rfl

/-- A sequence `x : ℕ → Y` in a pseudo-metric space is *lacunary strong Cesàro convergent*
(Freedman–Sember–Raphael 1978, space $N_\theta$) to `L : Y` along `θ` if
`(∑ k ∈ lacunaryBlock θ t, dist (x k) L) / lacunaryStep θ t → 0` as `t → ∞`. -/
def IsLacunaryCesaroConv (θ : ℕ → ℕ) (x : ℕ → Y) (L : Y) : Prop :=
  Filter.Tendsto (fun t : ℕ ↦ (∑ k ∈ lacunaryBlock θ t, dist (x k) L) / (lacunaryStep θ t : ℝ))
    Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsLacunaryCesaroConv`. -/
lemma isLacunaryCesaroConv_def (θ : ℕ → ℕ) (x : ℕ → Y) (L : Y) :
    IsLacunaryCesaroConv θ x L = Filter.Tendsto
      (fun t : ℕ ↦ (∑ k ∈ lacunaryBlock θ t, dist (x k) L) / (lacunaryStep θ t : ℝ))
      Filter.atTop (𝓝 0) := rfl

/-- Characterization of `IsLacunaryCesaroConv`. -/
@[simp, grind =]
lemma isLacunaryCesaroConv_iff {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y} :
    IsLacunaryCesaroConv θ x L ↔ Filter.Tendsto
      (fun t : ℕ ↦ (∑ k ∈ lacunaryBlock θ t, dist (x k) L) / (lacunaryStep θ t : ℝ))
      Filter.atTop (𝓝 0) := Iff.rfl

private lemma coe_sum_toNNReal_dist (s : Finset ℕ) (x : ℕ → Y) (L : Y) :
    ((∑ k ∈ s, Real.toNNReal (dist (x k) L) : ℝ≥0) : ℝ) = ∑ k ∈ s, dist (x k) L := by
  rw [NNReal.coe_sum]; exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal _ dist_nonneg

/-- At the identity modulus `id`, `IsLacunaryModulusCesaroConv θ id x L` coincides with classical
`IsLacunaryCesaroConv θ x L`. -/
theorem isLacunaryModulusCesaroConv_id_iff {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusCesaroConv θ id x L ↔ IsLacunaryCesaroConv θ x L := by
  simp only [isLacunaryModulusCesaroConv_iff, isLacunaryCesaroConv_iff, id_eq,
    coe_sum_toNNReal_dist, NNReal.coe_natCast]

/-- For any modulus function `f`, lacunary $f$-strong Cesàro convergence implies classical lacunary
strong Cesàro convergence. -/
theorem IsLacunaryModulusCesaroConv.isLacunaryCesaroConv {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y}
    (hx : IsLacunaryModulusCesaroConv θ f x L) : IsLacunaryCesaroConv θ x L := by
  rw [isLacunaryModulusCesaroConv_iff] at hx; rw [isLacunaryCesaroConv_iff]
  simpa only [coe_sum_toNNReal_dist, NNReal.coe_natCast] using tendsto_div_of_tendsto_modulus_div hf
    (a := fun t ↦ ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L))
    (b := fun t ↦ (lacunaryStep θ t : ℝ≥0)) hx

/-- Markov inequality for modulus Cesàro sums: for any modulus function `f`, lacunary $f$-strong
Cesàro convergence implies lacunary $f$-statistical convergence. -/
theorem IsLacunaryModulusCesaroConv.isLacunaryModulusStatConv {θ : ℕ → ℕ} {f : ℝ≥0 → ℝ≥0}
    (hf : Filter.IsModulusFunction f) {x : ℕ → Y} {L : Y}
    (hx : IsLacunaryModulusCesaroConv θ f x L) : IsLacunaryModulusStatConv θ f x L := by
  rw [isLacunaryModulusStatConv_iff_tendsto]; rw [isLacunaryModulusCesaroConv_iff] at hx
  intro ε hε
  let m : ℕ := ⌊1 / ε⌋₊ + 1
  have hm_mul : (1 : ℝ≥0) ≤ (m : ℝ≥0) * Real.toNNReal ε := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, NNReal.coe_one, NNReal.coe_natCast,
      Real.coe_toNNReal _ hε.le]
    exact ((div_lt_iff₀ hε).mp (by dsimp only [m]; exact_mod_cast Nat.lt_floor_add_one (1 / ε))).le
  have hupper : Filter.Tendsto (fun t : ℕ ↦ (m : ℝ) *
      ((f (∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L)) : ℝ) /
        (f (lacunaryStep θ t) : ℝ))) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using hx.const_mul (m : ℝ)
  refine squeeze_zero (fun _ ↦ by positivity) (fun t ↦ ?_) hupper
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (f (lacunaryStep θ t)).coe_nonneg
  let E : Finset ℕ := (lacunaryBlock θ t).filter (fun k ↦ ε < dist (x k) L)
  have hmarkov : (E.card : ℝ≥0) * Real.toNNReal ε ≤
      ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L) := by
    calc (E.card : ℝ≥0) * Real.toNNReal ε
        = ∑ _k ∈ E, Real.toNNReal ε := by simp
      _ ≤ ∑ k ∈ E, Real.toNNReal (dist (x k) L) :=
          Finset.sum_le_sum fun k hk ↦ Real.toNNReal_le_toNNReal (Finset.mem_filter.mp hk).2.le
      _ ≤ ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hcard_le : (E.card : ℝ≥0) ≤
      (m : ℝ≥0) * ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L) := by
    calc (E.card : ℝ≥0) = (E.card : ℝ≥0) * 1 := (mul_one _).symm
      _ ≤ (E.card : ℝ≥0) * ((m : ℝ≥0) * Real.toNNReal ε) :=
          mul_le_mul_of_nonneg_left hm_mul zero_le
      _ = (m : ℝ≥0) * ((E.card : ℝ≥0) * Real.toNNReal ε) := by ring
      _ ≤ (m : ℝ≥0) * ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L) :=
          mul_le_mul_of_nonneg_left hmarkov zero_le
  exact_mod_cast (hf.mono hcard_le).trans (hf.natCast_mul_le m _)

/-- Classical lacunary strong Cesàro convergence implies classical lacunary statistical
convergence. -/
theorem IsLacunaryCesaroConv.isLacunaryStatConv {θ : ℕ → ℕ} {x : ℕ → Y} {L : Y}
    (hx : IsLacunaryCesaroConv θ x L) : IsLacunaryStatConv θ x L :=
  (isLacunaryModulusCesaroConv_id_iff.mpr hx).isLacunaryModulusStatConv Filter.isModulusFunction_id

/-- Equivalence of lacunary $f$-strong Cesàro convergence and classical lacunary strong Cesàro
convergence when `f` is $\theta$-compatible. -/
theorem IsLacunaryCompatibleModulus.isLacunaryModulusCesaroConv_iff_isLacunaryCesaroConv
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {x : ℕ → Y} {L : Y} :
    IsLacunaryModulusCesaroConv θ f x L ↔ IsLacunaryCesaroConv θ x L := by
  refine ⟨fun h ↦ h.isLacunaryCesaroConv hf.isModulusFunction, fun h ↦ ?_⟩
  rw [isLacunaryCesaroConv_iff] at h; rw [isLacunaryModulusCesaroConv_iff]
  exact tendsto_modulus_div_of_tendsto_div hθ hf
    (a := fun t ↦ ∑ k ∈ lacunaryBlock θ t, Real.toNNReal (dist (x k) L))
    (by simpa only [coe_sum_toNNReal_dist, NNReal.coe_natCast] using h)

end PseudoMetric

/-! ### Lacunary uniform integrability on seminormed additive commutative groups -/

section UniformIntegrability

private lemma tendsto_iSup_ofReal_zero_iff {g : ℝ → ℕ → ℝ} :
    Filter.Tendsto (fun M : ℝ ↦ ⨆ t : ℕ, ENNReal.ofReal (g M t)) Filter.atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ, g M t ≤ ε := by
  constructor
  · intro h ε hε
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp h).2 _ (ENNReal.ofReal_pos.mpr hε))
    exact ⟨M₀, fun M hM t ↦ (ENNReal.ofReal_le_ofReal_iff hε.le).mp
      ((le_iSup (fun s : ℕ ↦ ENNReal.ofReal (g M s)) t).trans (hM₀ M hM).le)⟩
  · intro h
    refine tendsto_order.mpr ⟨fun a ha ↦ (not_lt_zero ha).elim, fun b hb ↦ ?_⟩
    let b' : ENNReal := min b 1
    have hb'_ne_top : b' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right b 1)
    have hreal_pos : 0 < b'.toReal := ENNReal.toReal_pos (lt_min hb zero_lt_one).ne' hb'_ne_top
    obtain ⟨M₀, hM₀⟩ := h (b'.toReal / 2) (half_pos hreal_pos)
    refine Filter.eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
    have hiSup_le : (⨆ t : ℕ, ENNReal.ofReal (g M t)) ≤ ENNReal.ofReal (b'.toReal / 2) :=
      iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (hM₀ M hM t)
    have hlt_b' : ENNReal.ofReal (b'.toReal / 2) < b' := by
      have hlt_ofReal := (ENNReal.ofReal_lt_ofReal_iff hreal_pos).mpr (half_lt_self hreal_pos)
      rwa [ENNReal.ofReal_toReal hb'_ne_top] at hlt_ofReal
    exact hiSup_le.trans_lt (hlt_b'.trans_le (min_le_left b 1))

variable {Y : Type*} [SeminormedAddCommGroup Y]

private lemma sum_filter_norm_sub_le (θ : ℕ → ℕ) (x : ℕ → Y) (L : Y) {M : ℝ}
    (hML : 2 * ‖L‖ ≤ M) (t : ℕ) :
    ∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖ ≤
      2 * ∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M / 2 ≤ ‖x k‖), ‖x k‖ := by
  have hsub : (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k - L‖) ⊆
      (lacunaryBlock θ t).filter (fun k ↦ M / 2 ≤ ‖x k‖) := fun k hk ↦ by
    rw [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, by linarith [norm_sub_le (x k) L, hk.2]⟩
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
  linarith [norm_sub_le (x k) L, (Finset.mem_filter.mp hk).2]

/-- Unnormalized $\theta$-lacunary uniform integrability of `x : ℕ → Y`, guarded in `ENNReal` so
that unbounded suprema over `t : ℕ` evaluate to `⊤` rather than the `sSup ∅ = 0` default of `ℝ`. -/
def IsLacunaryUniformlyIntegrable (θ : ℕ → ℕ) (x : ℕ → Y) : Prop :=
  Filter.Tendsto (fun M : ℝ ↦ ⨆ t : ℕ,
    ENNReal.ofReal (∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖))
    Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsLacunaryUniformlyIntegrable`. -/
lemma isLacunaryUniformlyIntegrable_def (θ : ℕ → ℕ) (x : ℕ → Y) :
    IsLacunaryUniformlyIntegrable θ x = Filter.Tendsto (fun M : ℝ ↦ ⨆ t : ℕ,
      ENNReal.ofReal (∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖))
      Filter.atTop (𝓝 0) := rfl

/-- Real $\varepsilon$-$M_0$ characterization of `IsLacunaryUniformlyIntegrable`. -/
theorem isLacunaryUniformlyIntegrable_iff_forall_pos {θ : ℕ → ℕ} {x : ℕ → Y} :
    IsLacunaryUniformlyIntegrable θ x ↔ ∀ ε > 0, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ,
      ∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖ ≤ ε :=
  tendsto_iSup_ofReal_zero_iff

/-- Block-length-normalized ($1 / h_t$) $\theta$-lacunary uniform integrability of `x : ℕ → Y`,
guarded in `ENNReal`. -/
def IsNormLacunaryUniformlyIntegrable (θ : ℕ → ℕ) (x : ℕ → Y) : Prop :=
  Filter.Tendsto (fun M : ℝ ↦ ⨆ t : ℕ, ENNReal.ofReal
    ((∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) / (lacunaryStep θ t : ℝ)))
    Filter.atTop (𝓝 0)

/-- Definitional unfolding of `IsNormLacunaryUniformlyIntegrable`. -/
lemma isNormLacunaryUniformlyIntegrable_def (θ : ℕ → ℕ) (x : ℕ → Y) :
    IsNormLacunaryUniformlyIntegrable θ x = Filter.Tendsto (fun M : ℝ ↦ ⨆ t : ℕ, ENNReal.ofReal
      ((∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) / (lacunaryStep θ t : ℝ)))
      Filter.atTop (𝓝 0) := rfl

/-- Real $\varepsilon$-$M_0$ characterization of `IsNormLacunaryUniformlyIntegrable`. -/
theorem isNormLacunaryUniformlyIntegrable_iff_forall_pos {θ : ℕ → ℕ} {x : ℕ → Y} :
    IsNormLacunaryUniformlyIntegrable θ x ↔ ∀ ε > 0, ∃ M₀ : ℝ, ∀ M ≥ M₀, ∀ t : ℕ,
      (∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖), ‖x k‖) /
        (lacunaryStep θ t : ℝ) ≤ ε :=
  tendsto_iSup_ofReal_zero_iff

/-- For any lacunary sequence `θ`, unnormalized lacunary uniform integrability implies
block-length-normalized lacunary uniform integrability (since `1 ≤ lacunaryStep θ t`). -/
theorem IsLacunaryUniformlyIntegrable.isNormLacunaryUniformlyIntegrable {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {x : ℕ → Y} (hx : IsLacunaryUniformlyIntegrable θ x) :
    IsNormLacunaryUniformlyIntegrable θ x := by
  rw [isLacunaryUniformlyIntegrable_iff_forall_pos] at hx
  rw [isNormLacunaryUniformlyIntegrable_iff_forall_pos]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := hx ε hε
  refine ⟨M₀, fun M hM t ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (lacunaryStep θ t : ℝ) := Nat.one_le_cast.mpr (hθ.step_pos t)
  exact (div_le_self (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) h1).trans (hM₀ M hM t)

/-- Every norm-bounded sequence `x : ℕ → Y` (`∀ k, ‖x k‖ ≤ C`) is unnormalized $\theta$-lacunary
uniformly integrable. -/
theorem IsLacunaryUniformlyIntegrable.of_bounded {θ : ℕ → ℕ} {x : ℕ → Y} {C : ℝ}
    (hC : ∀ k : ℕ, ‖x k‖ ≤ C) : IsLacunaryUniformlyIntegrable θ x := by
  rw [isLacunaryUniformlyIntegrable_iff_forall_pos]
  intro ε hε
  refine ⟨C + 1, fun M hM t ↦ ?_⟩
  have hempty : (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k‖) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun k _ ↦ by linarith [hC k]
  rw [hempty, Finset.sum_empty]; exact hε.le

/-- Translation invariance of unnormalized lacunary uniform integrability. -/
theorem IsLacunaryUniformlyIntegrable.sub_const {θ : ℕ → ℕ} {x : ℕ → Y}
    (hx : IsLacunaryUniformlyIntegrable θ x) (L : Y) :
    IsLacunaryUniformlyIntegrable θ (fun k ↦ x k - L) := by
  rw [isLacunaryUniformlyIntegrable_iff_forall_pos] at hx ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hx (ε / 2) (half_pos hε)
  refine ⟨max (2 * M₁) (2 * ‖L‖), fun M hM t ↦ ?_⟩
  have hM_ge1 : M₁ ≤ M / 2 := by linarith [le_max_left (2 * M₁) (2 * ‖L‖)]
  have hM_geL : 2 * ‖L‖ ≤ M := (le_max_right (2 * M₁) (2 * ‖L‖)).trans hM
  linarith [sum_filter_norm_sub_le θ x L hM_geL t, hM₁ (M / 2) hM_ge1 t]

/-- Translation invariance of block-length-normalized lacunary uniform integrability along a
lacunary sequence `θ`. -/
theorem IsNormLacunaryUniformlyIntegrable.sub_const {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {x : ℕ → Y} (hx : IsNormLacunaryUniformlyIntegrable θ x) (L : Y) :
    IsNormLacunaryUniformlyIntegrable θ (fun k ↦ x k - L) := by
  rw [isNormLacunaryUniformlyIntegrable_iff_forall_pos] at hx ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hx (ε / 2) (half_pos hε)
  refine ⟨max (2 * M₁) (2 * ‖L‖), fun M hM t ↦ ?_⟩
  have hstep_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := Nat.cast_pos.mpr (hθ.step_pos t)
  have hM_ge1 : M₁ ≤ M / 2 := by linarith [le_max_left (2 * M₁) (2 * ‖L‖)]
  have hM_geL : 2 * ‖L‖ ≤ M := (le_max_right (2 * M₁) (2 * ‖L‖)).trans hM
  have hbase := (div_le_iff₀ hstep_pos).mp (hM₁ (M / 2) hM_ge1 t)
  rw [div_le_iff₀ hstep_pos]
  linarith [sum_filter_norm_sub_le θ x L hM_geL t]

/-- Every lacunary strong Cesàro convergent sequence along a lacunary sequence `θ` is
block-length-normalized $\theta$-lacunary uniformly integrable. -/
theorem IsLacunaryCesaroConv.isNormLacunaryUniformlyIntegrable {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ)
    {x : ℕ → Y} {L : Y} (hx : IsLacunaryCesaroConv θ x L) :
    IsNormLacunaryUniformlyIntegrable θ x := by
  have hy : IsNormLacunaryUniformlyIntegrable θ (fun k ↦ x k - L) := by
    rw [isNormLacunaryUniformlyIntegrable_iff_forall_pos]
    intro ε hε
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
      (Metric.tendsto_nhds.mp (isLacunaryCesaroConv_iff.mp hx) ε hε)
    refine ⟨(∑ j ∈ Finset.Icc 1 (θ T), ‖x j - L‖) + 1, fun M hM t ↦ ?_⟩
    rcases lt_or_ge t T with htT | htT
    · have hempty : (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k - L‖) = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr fun k hk ↦ ?_
        have hk_mem : k ∈ Finset.Icc 1 (θ T) := by
          rw [← hθ.biUnion_range_lacunaryBlock T]
          exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr htT, hk⟩
        have hk_le := Finset.single_le_sum (f := fun j ↦ ‖x j - L‖) (fun _ _ ↦ norm_nonneg _) hk_mem
        linarith
      rw [hempty, Finset.sum_empty, zero_div]; exact hε.le
    · have ht_lt := hT t htT
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _))] at ht_lt
      have hsum_le : ∑ k ∈ (lacunaryBlock θ t).filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖ ≤
          ∑ k ∈ lacunaryBlock θ t, dist (x k) L := by
        simp_rw [← dist_eq_norm]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ dist_nonneg
      exact (div_le_div_of_nonneg_right hsum_le (Nat.cast_nonneg _)).trans ht_lt.le
  simpa only [sub_neg_eq_add, sub_add_cancel] using hy.sub_const hθ (-L)

/-- Tauberian converse: classical lacunary statistical convergence plus block-length-normalized
lacunary uniform integrability implies classical lacunary strong Cesàro convergence. -/
theorem isLacunaryCesaroConv_of_isLacunaryStatConv_of_isNormLacunaryUI {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {x : ℕ → Y} {L : Y} (hstat : IsLacunaryStatConv θ x L)
    (hui : IsNormLacunaryUniformlyIntegrable θ x) :
    IsLacunaryCesaroConv θ x L := by
  have hy_ui : IsNormLacunaryUniformlyIntegrable θ (fun k ↦ x k - L) := hui.sub_const hθ L
  rw [isLacunaryCesaroConv_iff, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := isNormLacunaryUniformlyIntegrable_iff_forall_pos.mp hy_ui
    (ε / 3) (by positivity)
  let M : ℝ := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have htail := hM₀ M (le_max_left M₀ 1)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp
    (isLacunaryStatConv_iff_tendsto.mp hstat (ε / 3) (by positivity))
    ((ε / 3) / M) (div_pos (by positivity) hM_pos))
  refine Filter.eventually_atTop.mpr ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (Nat.cast_nonneg _))]
  have hstep_pos : (0 : ℝ) < (lacunaryStep θ t : ℝ) := Nat.cast_pos.mpr (hθ.step_pos t)
  let B : Finset ℕ := lacunaryBlock θ t
  let B_sub : Finset ℕ := B.filter (fun k ↦ ¬ M ≤ ‖x k - L‖)
  let B_med : Finset ℕ := B_sub.filter (fun k ↦ ε / 3 < dist (x k) L)
  let B_sm : Finset ℕ := B_sub.filter (fun k ↦ ¬ ε / 3 < dist (x k) L)
  let B_exc : Finset ℕ := B.filter (fun k ↦ ε / 3 < dist (x k) L)
  have hsplit1 : ∑ k ∈ B, dist (x k) L =
      (∑ k ∈ B.filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖) + ∑ k ∈ B_sub, dist (x k) L := by
    simpa only [B_sub, dist_eq_norm] using
      (Finset.sum_filter_add_sum_filter_not B (fun k ↦ M ≤ ‖x k - L‖) (fun k ↦ dist (x k) L)).symm
  have hmed_le : ∑ k ∈ B_med, dist (x k) L ≤ M * (B_exc.card : ℝ) := by
    have hcard : B_med.card ≤ B_exc.card := Finset.card_le_card fun k hk ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1,
        (Finset.mem_filter.mp hk).2⟩
    calc ∑ k ∈ B_med, dist (x k) L
        ≤ ∑ _k ∈ B_med, M := Finset.sum_le_sum fun k hk ↦ by
          have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          rw [← dist_eq_norm] at hnot; exact le_of_not_ge hnot
      _ = (B_med.card : ℝ) * M := by simp
      _ ≤ (B_exc.card : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hM_pos.le
      _ = M * (B_exc.card : ℝ) := mul_comm _ _
  have hsmall_le : ∑ k ∈ B_sm, dist (x k) L ≤ (ε / 3) * (lacunaryStep θ t : ℝ) := by
    have hcard : B_sm.card ≤ B.card := Finset.card_le_card
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
    calc ∑ k ∈ B_sm, dist (x k) L
        ≤ ∑ _k ∈ B_sm, (ε / 3) :=
          Finset.sum_le_sum fun k hk ↦ le_of_not_gt (Finset.mem_filter.mp hk).2
      _ = (B_sm.card : ℝ) * (ε / 3) := by simp
      _ ≤ (B.card : ℝ) * (ε / 3) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
      _ = (ε / 3) * (lacunaryStep θ t : ℝ) := by rw [card_lacunaryBlock θ, mul_comm]
  have hsplit2 : ∑ k ∈ B_sub, dist (x k) L ≤
      M * (B_exc.card : ℝ) + (ε / 3) * (lacunaryStep θ t : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not B_sub (fun k ↦ ε / 3 < dist (x k) L)]
    exact add_le_add hmed_le hsmall_le
  have hmed_lt : M * ((B_exc.card : ℝ) / (lacunaryStep θ t : ℝ)) < ε / 3 := by
    have ht_d := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht_d
    calc M * ((B_exc.card : ℝ) / (lacunaryStep θ t : ℝ))
        < M * ((ε / 3) / M) := mul_lt_mul_of_pos_left ht_d hM_pos
      _ = ε / 3 := mul_div_cancel₀ _ hM_pos.ne'
  have htot : (∑ k ∈ B, dist (x k) L) / (lacunaryStep θ t : ℝ) ≤
      (∑ k ∈ B.filter (fun k ↦ M ≤ ‖x k - L‖), ‖x k - L‖) / (lacunaryStep θ t : ℝ) +
        M * ((B_exc.card : ℝ) / (lacunaryStep θ t : ℝ)) + ε / 3 := by
    rw [hsplit1, add_div, add_assoc]
    refine add_le_add le_rfl ?_
    calc (∑ k ∈ B_sub, dist (x k) L) / (lacunaryStep θ t : ℝ)
        ≤ (M * (B_exc.card : ℝ) + (ε / 3) * (lacunaryStep θ t : ℝ)) / (lacunaryStep θ t : ℝ) :=
          div_le_div_of_nonneg_right hsplit2 hstep_pos.le
      _ = M * ((B_exc.card : ℝ) / (lacunaryStep θ t : ℝ)) + ε / 3 := by
          rw [add_div, mul_div_assoc, mul_div_cancel_right₀ _ hstep_pos.ne']
  linarith [htail t]

/-- When `f` is $\theta$-compatible, lacunary $f$-statistical convergence together with
block-length-normalized lacunary uniform integrability implies lacunary $f$-strong Cesàro
convergence. -/
theorem IsLacunaryCompatibleModulus.isLacunaryModulusCesaroConv_of_statConv_of_normUI
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {x : ℕ → Y} {L : Y} (hstat : IsLacunaryModulusStatConv θ f x L)
    (hui : IsNormLacunaryUniformlyIntegrable θ x) :
    IsLacunaryModulusCesaroConv θ f x L :=
  (hf.isLacunaryModulusCesaroConv_iff_isLacunaryCesaroConv hθ).mpr
    (isLacunaryCesaroConv_of_isLacunaryStatConv_of_isNormLacunaryUI hθ
      (hstat.isLacunaryStatConv hf.isModulusFunction) hui)

/-- Corollary for unnormalized `IsLacunaryUniformlyIntegrable`: when `f` is $\theta$-compatible,
lacunary $f$-statistical convergence together with unnormalized lacunary uniform integrability
implies lacunary $f$-strong Cesàro convergence. -/
theorem IsLacunaryCompatibleModulus.isLacunaryModulusCesaroConv_of_statConv_of_ui
    {θ : ℕ → ℕ} (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : IsLacunaryCompatibleModulus θ f)
    {x : ℕ → Y} {L : Y} (hstat : IsLacunaryModulusStatConv θ f x L)
    (hui : IsLacunaryUniformlyIntegrable θ x) :
    IsLacunaryModulusCesaroConv θ f x L :=
  hf.isLacunaryModulusCesaroConv_of_statConv_of_normUI hθ hstat
    (hui.isNormLacunaryUniformlyIntegrable hθ)

/-- Block-constant separation witness when `f` is not $\theta$-compatible: there exists a real
sequence `x : ℕ → ℝ` with `0 ≤ x n ≤ 1` and `x n → 0` (hence bounded, unnormalized $\theta$-lacunary
uniformly integrable, and lacunary $f$-statistically convergent to `0`) that fails to be lacunary
$f$-strong Cesàro convergent to `0`. -/
theorem exists_tendsto_zero_not_isLacunaryModulusCesaroConv_of_not {θ : ℕ → ℕ}
    (hθ : IsLacunarySeq θ) {f : ℝ≥0 → ℝ≥0} (hf : Filter.IsModulusFunction f)
    (hnot : ¬ IsLacunaryCompatibleModulus θ f) :
    ∃ x : ℕ → ℝ, (∀ n : ℕ, 0 ≤ x n ∧ x n ≤ 1) ∧
      Filter.Tendsto x Filter.atTop (𝓝 0) ∧
      IsLacunaryModulusStatConv θ f x 0 ∧
      IsLacunaryUniformlyIntegrable θ x ∧
      ¬ IsLacunaryModulusCesaroConv θ f x 0 := by
  classical
  let ε : ℕ → ℝ≥0 := fun k ↦ 1 / ((k + 1 : ℕ) : ℝ≥0)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  obtain ⟨c, hc_pos, r, hr_strict, hr_bound⟩ :=
    exists_strictMono_mul_le_of_not_isLacunaryCompatibleModulus hf hnot hε_pos
  let x : ℕ → ℝ := fun n ↦
    if h : ∃ k : ℕ, n ∈ lacunaryBlock θ (r k) then (ε (Nat.find h) : ℝ) else 0
  have hx_on_block : ∀ k n : ℕ, n ∈ lacunaryBlock θ (r k) → x n = (ε k : ℝ) := fun k n hn ↦ by
    have hex : ∃ j : ℕ, n ∈ lacunaryBlock θ (r j) := ⟨k, hn⟩
    have hfind : Nat.find hex = k := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_lacunaryBlock hθ.mono (hr_strict.injective.ne hne)) (Nat.find_spec hex) hn
    dsimp only [x]; split_ifs; exact congrArg (fun j ↦ (ε j : ℝ)) hfind
  have hε_le_one : ∀ k : ℕ, (ε k : ℝ) ≤ 1 := fun k ↦ by
    dsimp only [ε]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.le_add_left 1 k) (by positivity)
  have hx_bounds : ∀ n : ℕ, 0 ≤ x n ∧ x n ≤ 1 := fun n ↦ by
    dsimp only [x]; split_ifs
    · exact ⟨(ε _).coe_nonneg, hε_le_one _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hx_tendsto : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
    refine Filter.eventually_atTop.mpr ⟨θ (r K + 1) + 1, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hx_bounds n).1]
    by_cases hex : ∃ k : ℕ, n ∈ lacunaryBlock θ (r k)
    · obtain ⟨k, hnk⟩ := hex
      rw [hx_on_block k n hnk]
      have hK_lt_k : K < k := by
        by_contra! hle
        have hθ_le : θ (r k + 1) ≤ θ (r K + 1) :=
          hθ.mono (Nat.add_le_add_right (hr_strict.monotone hle) 1)
        have hn_le : n ≤ θ (r k + 1) := (mem_lacunaryBlock.mp hnk).2
        omega
      dsimp only [ε]; rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast]
      have hk_le : ((K : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K + 1 ≤ k + 1)
      exact (one_div_le_one_div_of_le (by positivity) hk_le).trans_lt hK
    · dsimp only [x]; split_ifs; exact hη
  have hx_ui : IsLacunaryUniformlyIntegrable θ x :=
    IsLacunaryUniformlyIntegrable.of_bounded (C := 1) fun n ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx_bounds n).1]; exact (hx_bounds n).2
  refine ⟨x, hx_bounds, hx_tendsto,
    Tendsto.isLacunaryModulusStatConv hθ hf hx_tendsto, hx_ui, ?_⟩
  intro hces
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (Metric.tendsto_nhds.mp (isLacunaryModulusCesaroConv_iff.mp hces) c hc_pos)
  have hlt_c := hN (r N) (hr_strict.id_le N)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt_c
  have hsum_eq : ∑ n ∈ lacunaryBlock θ (r N), Real.toNNReal (dist (x n) 0) =
      (lacunaryStep θ (r N) : ℝ≥0) * ε N := by
    have hcongr : ∀ n ∈ lacunaryBlock θ (r N), Real.toNNReal (dist (x n) 0) = ε N := fun n hn ↦ by
      rw [Real.dist_eq, sub_zero, hx_on_block N n hn, abs_of_nonneg (ε N).coe_nonneg,
        Real.toNNReal_coe]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, card_lacunaryBlock θ,
      nsmul_eq_mul]
  rw [hsum_eq] at hlt_c
  have hft_pos : 0 < (f (lacunaryStep θ (r N)) : ℝ) :=
    hf.coe_pos_iff.mpr (Nat.cast_pos.mpr (hθ.step_pos (r N)))
  linarith [(le_div_iff₀ hft_pos).mpr (hr_bound N)]

end UniformIntegrability

end Papers.arxiv_2307_02221
