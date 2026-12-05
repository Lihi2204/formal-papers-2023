module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Basic.Real.ConjExponents

/-! # Fenchel Conjugate Lemma, Power Penalties, and Unit-Delay Lower Bound

Formalizes the convex conjugate lemma (`Lemma \ref{lemma-1}`, `Appendix.tex:348-357`), the
specialization to monotone power penalties `f_n(x) = α_n x^p` (`Appendix.tex:359-393`), sharp
pointwise AoI difference bounds for integer ages (`Appendix.tex:325`), strict positivity of the
unit-delay **P4** lower bound `J*`, and the Hölder inequality step used in Proposition 1
(`\label{prop-2}`, `3-Policy.tex:183-193`).

All results are proved under standard Lean axioms (`0 sorry`, `0 axiom`, `0 megatheorem`).

## Main declarations

* `Papers.«arxiv-2310.18895».powerExtPenalty`, `monotone_powerExtPenalty`,
  `extCumPenalty_powerExtPenalty`, `priorityUnit_powerExtPenalty`
* `Papers.«arxiv-2310.18895».lemma_1_convexOn_conjugate_univ`, `lemma_1_convexOn_conjugate`
* `Papers.«arxiv-2310.18895».powerConjugate`, `priorityUnit_power_eq_powerConjugate`,
  `convexOn_powerConjugate`, `continuous_powerConjugate`
* `Papers.«arxiv-2310.18895».nat_mul_rpow_sub_le_of_one_le`, `nat_mul_rpow_sub_le_of_le_one`,
  `nat_mul_rpow_sub_le_max`
* `Papers.«arxiv-2310.18895».p4UnitPowerInf`, `p4Obj_unit_power_eq`, `p4_unit_delay_inf_pos`,
  `holder_prop2_step`
-/

namespace Papers.arxiv_2310_18895

open MeasureTheory Filter Set
open scoped BigOperators Topology

public section
noncomputable section

/-! ### 1. Power Penalty Extension and Unit-Delay P4 Infimum -/

/-- Monotone continuous extension `α * (max x 0) ^ p` of the power penalty `α * h ^ p`. -/
def powerExtPenalty (α p x : ℝ) : ℝ :=
  α * (max x 0) ^ p

/-- Definition of `powerExtPenalty`. -/
theorem powerExtPenalty_def (α p x : ℝ) :
    powerExtPenalty α p x = α * (max x 0) ^ p := by rfl

/-- Evaluation of `powerExtPenalty` on nonnegative reals. -/
theorem powerExtPenalty_of_nonneg (α p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    powerExtPenalty α p x = α * x ^ p := by
  simp [powerExtPenalty_def, hx]

/-- Unit-delay P4 infimum value `J*` for power penalties `f_tilde n x = α n * (max x 0) ^ p`. -/
def p4UnitPowerInf {ι : Type*} [Fintype ι] (M : ℕ) (E_l E_t E_bar α : ι → ℝ) (p : ℝ) : ℝ :=
  sInf ((fun ρ : (ι → ℝ) × (ι → ℝ) ↦
    p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun n ↦ powerExtPenalty (α n) p) ρ.1 ρ.2) '' p4ActiveFeasible M E_t E_bar)

/-- Definition of `p4UnitPowerInf`. -/
theorem p4UnitPowerInf_def {ι : Type*} [Fintype ι] (M : ℕ) (E_l E_t E_bar α : ι → ℝ)
    (p : ℝ) :
    p4UnitPowerInf M E_l E_t E_bar α p =
      sInf ((fun ρ : (ι → ℝ) × (ι → ℝ) ↦
        p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun n ↦ powerExtPenalty (α n) p) ρ.1 ρ.2) '' p4ActiveFeasible M E_t E_bar) := by
  rfl

/-! ### 2. Convex Conjugate Lemma (`Lemma \ref{lemma-1}`) and Power Specialization -/

private lemma conjugate_pointwise_le {f_tilde : ℝ → ℝ} {D : Set ℝ} (hD : Convex ℝ D)
    (h0 : (0 : ℝ) ∈ D) (hmono : MonotoneOn f_tilde D) {u x : ℝ} (hu : u ∈ D) (hx : x ∈ D) :
    u * f_tilde x - extCumPenalty f_tilde u ≤ x * f_tilde x - extCumPenalty f_tilde x := by
  have hint0u : IntervalIntegrable f_tilde MeasureTheory.volume 0 u :=
    (hmono.mono (hD.ordConnected.uIcc_subset h0 hu)).intervalIntegrable
  have hint0x : IntervalIntegrable f_tilde MeasureTheory.volume 0 x :=
    (hmono.mono (hD.ordConnected.uIcc_subset h0 hx)).intervalIntegrable
  rcases le_total u x with hux | hxu
  · have hsub : extCumPenalty f_tilde x - extCumPenalty f_tilde u =
        ∫ t in u..x, f_tilde t := by
      rw [extCumPenalty_def, extCumPenalty_def]
      exact intervalIntegral.integral_interval_sub_left hint0x hint0u
    have hint_ux : IntervalIntegrable f_tilde MeasureTheory.volume u x :=
      (hmono.mono (hD.ordConnected.uIcc_subset hu hx)).intervalIntegrable
    have hconst : ∫ _t in u..x, f_tilde x = (x - u) * f_tilde x := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hle : extCumPenalty f_tilde x - extCumPenalty f_tilde u ≤ (x - u) * f_tilde x := by
      rw [hsub, ← hconst]
      refine intervalIntegral.integral_mono_on hux hint_ux intervalIntegrable_const fun t ht ↦ ?_
      exact hmono (hD.ordConnected.uIcc_subset hu hx (Set.uIcc_of_le hux ▸ ht)) hx ht.2
    linarith
  · have hsub : extCumPenalty f_tilde u - extCumPenalty f_tilde x =
        ∫ t in x..u, f_tilde t := by
      rw [extCumPenalty_def, extCumPenalty_def]
      exact intervalIntegral.integral_interval_sub_left hint0u hint0x
    have hint_xu : IntervalIntegrable f_tilde MeasureTheory.volume x u :=
      (hmono.mono (hD.ordConnected.uIcc_subset hx hu)).intervalIntegrable
    have hconst : ∫ _t in x..u, f_tilde x = (u - x) * f_tilde x := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hle : (u - x) * f_tilde x ≤ extCumPenalty f_tilde u - extCumPenalty f_tilde x := by
      rw [hsub, ← hconst]
      refine intervalIntegral.integral_mono_on hxu intervalIntegrable_const hint_xu fun t ht ↦ ?_
      exact hmono hx (hD.ordConnected.uIcc_subset hx hu (Set.uIcc_of_le hxu ▸ ht)) ht.1
    linarith

private lemma convexOn_conjugate_of_monotoneOn {f_tilde g : ℝ → ℝ} {D S : Set ℝ}
    (hD : Convex ℝ D) (h0 : (0 : ℝ) ∈ D) (hmono : MonotoneOn f_tilde D) (hS : Convex ℝ S)
    (hgD : ∀ y ∈ S, g y ∈ D) (hinv : ∀ y ∈ S, f_tilde (g y) = y) :
    ConvexOn ℝ S (fun y ↦ y * g y - extCumPenalty f_tilde (g y)) := by
  refine ⟨hS, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  set y := a • y₁ + b • y₂
  have hyS : y ∈ S := hS hy₁ hy₂ ha hb hab
  have huD : g y ∈ D := hgD y hyS
  have h1 : g y * y₁ - extCumPenalty f_tilde (g y) ≤
      g y₁ * y₁ - extCumPenalty f_tilde (g y₁) := by
    simpa only [hinv y₁ hy₁] using conjugate_pointwise_le hD h0 hmono huD (hgD y₁ hy₁)
  have h2 : g y * y₂ - extCumPenalty f_tilde (g y) ≤
      g y₂ * y₂ - extCumPenalty f_tilde (g y₂) := by
    simpa only [hinv y₂ hy₂] using conjugate_pointwise_le hD h0 hmono huD (hgD y₂ hy₂)
  have ha1 := mul_le_mul_of_nonneg_left h1 ha
  have hb2 := mul_le_mul_of_nonneg_left h2 hb
  have hy_eq : y * g y - extCumPenalty f_tilde (g y) =
      a * (g y * y₁ - extCumPenalty f_tilde (g y)) +
        b * (g y * y₂ - extCumPenalty f_tilde (g y)) := by
    simp only [y, smul_eq_mul]
    have hbal : (a + b) * extCumPenalty f_tilde (g (a * y₁ + b * y₂)) =
        extCumPenalty f_tilde (g (a * y₁ + b * y₂)) := by
      rw [hab, one_mul]
    linarith
  simp only [smul_eq_mul]
  linarith [hy_eq, ha1, hb2]

/-- **Lemma (`\label{lemma-1}`, `Appendix.tex:348-357`, global form):** if `f_tilde : ℝ → ℝ` is
monotone nondecreasing and `g` is a right inverse on a convex set `S`, then the Fenchel conjugate
`y ↦ y * g y - extCumPenalty f_tilde (g y)` is convex on `S`. -/
theorem lemma_1_convexOn_conjugate_univ {f_tilde g : ℝ → ℝ} {S : Set ℝ}
    (hf : Monotone f_tilde) (hS : Convex ℝ S) (hinv : ∀ y ∈ S, f_tilde (g y) = y) :
    ConvexOn ℝ S (fun y ↦ y * g y - extCumPenalty f_tilde (g y)) :=
  convexOn_conjugate_of_monotoneOn convex_univ (Set.mem_univ 0) (hf.monotoneOn _) hS
    (fun _ _ ↦ Set.mem_univ _) hinv

/-- **Lemma (`\label{lemma-1}`, `Appendix.tex:348-357`, nonnegative domain form):** if
`f_tilde` is monotone on `[0, ∞)` and `g` maps convex `S` into `[0, ∞)` as a right inverse of
`f_tilde`, then `y ↦ y * g y - extCumPenalty f_tilde (g y)` is convex on `S`. -/
theorem lemma_1_convexOn_conjugate {f_tilde g : ℝ → ℝ} {S : Set ℝ}
    (hf : MonotoneOn f_tilde (Set.Ici 0)) (hS : Convex ℝ S)
    (hg0 : ∀ y ∈ S, 0 ≤ g y) (hinv : ∀ y ∈ S, f_tilde (g y) = y) :
    ConvexOn ℝ S (fun y ↦ y * g y - extCumPenalty f_tilde (g y)) :=
  convexOn_conjugate_of_monotoneOn (convex_Ici 0) (Set.mem_Ici.2 le_rfl) hf hS hg0 hinv

/-- Monotonicity of `powerExtPenalty α p` on `ℝ` when `0 ≤ α` and `0 ≤ p`. -/
theorem monotone_powerExtPenalty {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p) :
    Monotone (powerExtPenalty α p) := by
  intro a b hab
  simp only [powerExtPenalty_def]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right _ _) (max_le_max hab le_rfl) hp) hα

/-- Explicit integral formula for `extCumPenalty (powerExtPenalty α p) x` when `0 < p` and
`0 ≤ x`. -/
theorem extCumPenalty_powerExtPenalty {α p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    extCumPenalty (powerExtPenalty α p) x = α * x ^ (p + 1) / (p + 1) := by
  rw [extCumPenalty_def]
  have hcongr : ∫ t in (0 : ℝ)..x, powerExtPenalty α p t = α * ∫ t in (0 : ℝ)..x, t ^ p := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    simp [powerExtPenalty_def, ht.1]
  rw [hcongr, integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  ring

/-- Explicit formula for `priorityUnit (powerExtPenalty α p) x` when `0 < p` and `0 ≤ x`. -/
theorem priorityUnit_powerExtPenalty {α p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) :
    priorityUnit (powerExtPenalty α p) x = (α * p / (p + 1)) * x ^ (p + 1) := by
  rw [priorityUnit_def, powerExtPenalty_of_nonneg α p hx, extCumPenalty_powerExtPenalty hp hx]
  have hpow : x ^ (p + 1) = x ^ p * x := Real.rpow_add_one' hx (by linarith)
  rw [hpow]
  have hp1 : p + 1 ≠ 0 := by linarith
  field_simp [hp1]
  ring

/-- Closed-form Legendre conjugate `S_n(y) = (p / (p + 1)) * α ^ (-1 / p) * y ^ (1 + 1 / p)`
for the power penalty `α * x ^ p`. -/
def powerConjugate (α p y : ℝ) : ℝ :=
  (p / (p + 1)) * α ^ (-1 / p) * y ^ (1 + 1 / p)

/-- Definition of `powerConjugate`. -/
theorem powerConjugate_def (α p y : ℝ) :
    powerConjugate α p y = (p / (p + 1)) * α ^ (-1 / p) * y ^ (1 + 1 / p) := by rfl

/-- Nonnegativity of `powerConjugate α p y` for `0 ≤ α`, `0 < p`, `0 ≤ y`. -/
theorem powerConjugate_nonneg {α p y : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hy : 0 ≤ y) :
    0 ≤ powerConjugate α p y := by
  rw [powerConjugate_def]
  have h1 : 0 ≤ α ^ (-1 / p) := Real.rpow_nonneg hα _
  have h2 : 0 ≤ y ^ (1 + 1 / p) := Real.rpow_nonneg hy _
  positivity

/-- Identification `W_n(x) = S_n(α_n x^p)` (`Appendix.tex:359,372`). -/
theorem priorityUnit_power_eq_powerConjugate {α p x : ℝ} (hα : 0 < α) (hp : 0 < p) (hx : 0 ≤ x) :
    priorityUnit (powerExtPenalty α p) x = powerConjugate α p (α * x ^ p) := by
  rw [priorityUnit_powerExtPenalty hp hx, powerConjugate_def]
  rw [Real.mul_rpow hα.le (Real.rpow_nonneg hx p), ← Real.rpow_mul hx]
  have hexp : p * (1 + 1 / p) = p + 1 := by field_simp [hp.ne']
  rw [hexp]
  have hα_exp : α ^ (-1 / p) * α ^ (1 + 1 / p) = α := by
    rw [← Real.rpow_add hα]
    have hadd : -1 / p + (1 + 1 / p) = (1 : ℝ) := by ring
    rw [hadd, Real.rpow_one]
  calc (α * p / (p + 1)) * x ^ (p + 1)
      = (p / (p + 1)) * α * x ^ (p + 1) := by ring
    _ = (p / (p + 1)) * (α ^ (-1 / p) * α ^ (1 + 1 / p)) * x ^ (p + 1) := by rw [hα_exp]
    _ = (p / (p + 1)) * α ^ (-1 / p) * (α ^ (1 + 1 / p) * x ^ (p + 1)) := by ring

/-- Convexity of `powerConjugate α p` on `[0, ∞)` deduced via `lemma_1_convexOn_conjugate`. -/
theorem convexOn_powerConjugate {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ConvexOn ℝ (Set.Ici 0) (powerConjugate α p) := by
  let g : ℝ → ℝ := fun y ↦ (y / α) ^ (1 / p)
  have hg0 : ∀ y ∈ Set.Ici (0 : ℝ), 0 ≤ g y := fun y hy ↦
    Real.rpow_nonneg (div_nonneg hy hα.le) _
  have hinv : ∀ y ∈ Set.Ici (0 : ℝ), powerExtPenalty α p (g y) = y := fun y hy ↦ by
    rw [powerExtPenalty_of_nonneg α p (hg0 y hy)]
    dsimp only [g]
    rw [← Real.rpow_mul (div_nonneg hy hα.le), one_div_mul_cancel hp.ne', Real.rpow_one,
      mul_div_cancel₀ _ hα.ne']
  have hconv := lemma_1_convexOn_conjugate ((monotone_powerExtPenalty hα.le hp.le).monotoneOn _)
    (convex_Ici 0) hg0 hinv
  refine hconv.congr fun y hy ↦ ?_
  dsimp only
  have hfg := hinv y hy
  rw [powerExtPenalty_of_nonneg α p (hg0 y hy)] at hfg
  have heq : y * g y - extCumPenalty (powerExtPenalty α p) (g y) =
      priorityUnit (powerExtPenalty α p) (g y) := by
    rw [priorityUnit_def, powerExtPenalty_of_nonneg α p (hg0 y hy), hfg, mul_comm]
  rw [heq, priorityUnit_power_eq_powerConjugate hα hp (hg0 y hy), hfg]

/-- Continuity of `powerConjugate α p`. -/
theorem continuous_powerConjugate {α p : ℝ} (hp : 0 < p) : Continuous (powerConjugate α p) := by
  have hexp : 0 ≤ 1 + 1 / p := by positivity
  exact continuous_const.mul (Real.continuous_rpow_const hexp)

/-! ### 3. Pointwise Power Difference Bounds (`Appendix.tex:325`) -/

/-- For `1 ≤ p` and `h ≥ 1`, `h * (α * h^p - α * (h - 1)^p) ≤ p * (α * h^p)` pointwise. -/
theorem nat_mul_rpow_sub_le_of_one_le {α p : ℝ} (hα : 0 ≤ α) (hp : 1 ≤ p) {h : ℕ}
    (hh : 1 ≤ h) :
    (h : ℝ) * (α * (h : ℝ) ^ p - α * ((h - 1 : ℕ) : ℝ) ^ p) ≤ p * (α * (h : ℝ) ^ p) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 hh
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hs : -1 ≤ -1 / (h : ℝ) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hh_ge1 hh_pos.le
  have hbern := one_add_mul_self_le_rpow_one_add hs hp
  have hbase : 1 + (-1 / (h : ℝ)) = ((h - 1 : ℕ) : ℝ) / (h : ℝ) := by
    rw [Nat.cast_sub hh, Nat.cast_one]
    field_simp [hh_pos.ne']
    ring
  rw [hbase, Real.div_rpow (Nat.cast_nonneg _) hh_pos.le] at hbern
  have hp_eq : p * (-1 / (h : ℝ)) = -(p / (h : ℝ)) := by ring
  rw [hp_eq] at hbern
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hpow_pos : (0 : ℝ) < (h : ℝ) ^ p := Real.rpow_pos_of_pos hh_pos p
  have h1 : 1 - ((h - 1 : ℕ) : ℝ) ^ p / (h : ℝ) ^ p ≤ p / (h : ℝ) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α * (h : ℝ) * (h : ℝ) ^ p)
  have hL : α * (h : ℝ) * (h : ℝ) ^ p * (1 - ((h - 1 : ℕ) : ℝ) ^ p / (h : ℝ) ^ p) =
      (h : ℝ) * (α * (h : ℝ) ^ p - α * ((h - 1 : ℕ) : ℝ) ^ p) := by
    field_simp [hpow_pos.ne']
  have hR : α * (h : ℝ) * (h : ℝ) ^ p * (p / (h : ℝ)) = p * (α * (h : ℝ) ^ p) := by
    field_simp [hh_pos.ne']
  linarith

/-- For `p ≤ 1` and `h ≥ 1`, `h * (α * h^p - α * (h - 1)^p) ≤ α * h^p` pointwise. -/
theorem nat_mul_rpow_sub_le_of_le_one {α p : ℝ} (hα : 0 ≤ α) (hp : p ≤ 1) {h : ℕ}
    (hh : 1 ≤ h) :
    (h : ℝ) * (α * (h : ℝ) ^ p - α * ((h - 1 : ℕ) : ℝ) ^ p) ≤ α * (h : ℝ) ^ p := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 hh
  have hx0 : (0 : ℝ) ≤ ((h - 1 : ℕ) : ℝ) / (h : ℝ) :=
    div_nonneg (Nat.cast_nonneg _) hh_pos.le
  have hx1 : ((h - 1 : ℕ) : ℝ) / (h : ℝ) ≤ 1 :=
    (div_le_one hh_pos).2 (Nat.cast_le.2 (Nat.sub_le h 1))
  have hself := Real.self_le_rpow_of_le_one hx0 hx1 hp
  rw [Real.div_rpow (Nat.cast_nonneg _) hh_pos.le] at hself
  have hsub_eq : ((h - 1 : ℕ) : ℝ) / (h : ℝ) = 1 - 1 / (h : ℝ) := by
    rw [Nat.cast_sub hh, Nat.cast_one]
    field_simp [hh_pos.ne']
  rw [hsub_eq] at hself
  have hpow_pos : (0 : ℝ) < (h : ℝ) ^ p := Real.rpow_pos_of_pos hh_pos p
  have h1 : 1 - ((h - 1 : ℕ) : ℝ) ^ p / (h : ℝ) ^ p ≤ 1 / (h : ℝ) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ α * (h : ℝ) * (h : ℝ) ^ p)
  have hL : α * (h : ℝ) * (h : ℝ) ^ p * (1 - ((h - 1 : ℕ) : ℝ) ^ p / (h : ℝ) ^ p) =
      (h : ℝ) * (α * (h : ℝ) ^ p - α * ((h - 1 : ℕ) : ℝ) ^ p) := by
    field_simp [hpow_pos.ne']
  have hR : α * (h : ℝ) * (h : ℝ) ^ p * (1 / (h : ℝ)) = α * (h : ℝ) ^ p := by
    field_simp [hh_pos.ne']
  linarith

/-- Unified pointwise difference bound `h * (α * h^p - α * (h - 1)^p) ≤ max p 1 * (α * h^p)`. -/
theorem nat_mul_rpow_sub_le_max {α p : ℝ} (hα : 0 ≤ α) {h : ℕ} (hh : 1 ≤ h) :
    (h : ℝ) * (α * (h : ℝ) ^ p - α * ((h - 1 : ℕ) : ℝ) ^ p) ≤
      max p 1 * (α * (h : ℝ) ^ p) := by
  rcases le_total 1 p with hge | hle
  · rw [max_eq_left hge]
    exact nat_mul_rpow_sub_le_of_one_le hα hge hh
  · rw [max_eq_right hle, one_mul]
    exact nat_mul_rpow_sub_le_of_le_one hα hle hh

/-! ### 4. Unit-Delay P4 Objective Evaluation, Positivity, and Hölder Step -/

/-- Exact evaluation of the unit-delay **P4** objective for power penalties at an active feasible
pair `(ρ_l, ρ_t)`. -/
theorem p4Obj_unit_power_eq {ι : Type*} [Fintype ι] {M : ℕ}
    {E_l E_t E_bar α : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n)
    {ρ_l ρ_t : ι → ℝ} (hfeas : (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar) :
    let p_l : ι → ℝ := fun n ↦ ρ_l n * E_bar n / E_l n
    let p_t : ι → ℝ := fun n ↦ ρ_t n * E_bar n / E_t n
    p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun n ↦ powerExtPenalty (α n) p) ρ_l ρ_t =
      ∑ n : ι, (α n / (p + 1)) * (1 / (p_l n + p_t n)) ^ p := by
  intro p_l p_t
  rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff] at hfeas
  rw [p4Obj_def]
  simp only [mul_one, mul_zero, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpos_sum : 0 < p_l n + p_t n := by
    rcases lt_or_eq_of_le (hfeas.1.2.2.1 n) with hl | hl
    · have ha : 0 < p_l n := div_pos (mul_pos hl (hEbar n)) (hEl n)
      have hb : 0 ≤ p_t n := div_nonneg (mul_nonneg (hfeas.1.2.2.2 n) (hEbar n).le) (hEt n).le
      linarith
    · have ht : 0 < ρ_t n := by linarith [hfeas.2 n]
      have ha : 0 ≤ p_l n := div_nonneg (mul_nonneg (hfeas.1.2.2.1 n) (hEbar n).le) (hEl n).le
      have hb : 0 < p_t n := div_pos (mul_pos ht (hEbar n)) (hEt n)
      linarith
  have hs_eq : (E_bar n / E_l n) * ρ_l n + (E_bar n / E_t n) * ρ_t n = p_l n + p_t n := by
    dsimp [p_l, p_t]; ring
  rw [singleOptAge_unit_delay, hs_eq]
  have hinv_nn : 0 ≤ 1 / (p_l n + p_t n) := by positivity
  rw [extCumPenalty_powerExtPenalty hp hinv_nn]
  have hpow : (1 / (p_l n + p_t n)) ^ (p + 1) =
      (1 / (p_l n + p_t n)) ^ p * (1 / (p_l n + p_t n)) :=
    Real.rpow_add_one' hinv_nn (by linarith)
  rw [hpow]
  field_simp [hpos_sum.ne']

/-- Nonemptiness of the unit-delay active feasible set `p4ActiveFeasible M E_t E_bar`. -/
theorem p4UnitPowerInf_nonempty {ι : Type*} [Fintype ι] (M : ℕ) (E_t E_bar : ι → ℝ) :
    (p4ActiveFeasible M E_t E_bar).Nonempty := by
  refine ⟨(fun _ ↦ 1, fun _ ↦ 0), ?_⟩
  rw [mem_p4ActiveFeasible_iff, mem_p4Feasible_iff]
  refine ⟨⟨?_, fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩,
    fun _ ↦ by norm_num⟩
  simp

/-- Nonnegativity of the unit-delay **P4** power-penalty objective on `p4ActiveFeasible`. -/
theorem p4Obj_unit_power_nonneg {ι : Type*} [Fintype ι] {M : ℕ}
    {E_l E_t E_bar α : ι → ℝ} {p : ℝ} (hp : 0 < p) (hEl : ∀ n, 0 < E_l n)
    (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n) (hα : ∀ n, 0 < α n)
    {ρ_l ρ_t : ι → ℝ} (hfeas : (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar) :
    0 ≤ p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun n ↦ powerExtPenalty (α n) p) ρ_l ρ_t := by
  rw [p4Obj_unit_power_eq hp hEl hEt hEbar hfeas]
  have hp1 : 0 < p + 1 := by linarith
  have hfe := mem_p4Feasible_iff.1 (mem_p4ActiveFeasible_iff.1 hfeas).1
  exact Finset.sum_nonneg fun n _ ↦ by
    have := (hα n).le
    have := (hEl n).le
    have := (hEt n).le
    have := (hEbar n).le
    have := hfe.2.2.1 n
    have := hfe.2.2.2 n
    positivity

/-- Lower boundedness of the unit-delay **P4** power-penalty objective image. -/
theorem p4UnitPowerInf_bddBelow {ι : Type*} [Fintype ι] (M : ℕ)
    {E_l E_t E_bar α : ι → ℝ} {p : ℝ} (hp : 0 < p) (hEl : ∀ n, 0 < E_l n)
    (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n) (hα : ∀ n, 0 < α n) :
    BddBelow ((fun ρ : (ι → ℝ) × (ι → ℝ) ↦
      p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun n ↦ powerExtPenalty (α n) p) ρ.1 ρ.2) '' p4ActiveFeasible M E_t E_bar) := by
  refine ⟨0, ?_⟩
  rintro y ⟨⟨ρ_l, ρ_t⟩, hfeas, rfl⟩
  exact p4Obj_unit_power_nonneg hp hEl hEt hEbar hα hfeas

/-- Strict positivity of `p4UnitPowerInf` when `[Nonempty ι]` and parameters are positive. -/
theorem p4_unit_delay_inf_pos {ι : Type*} [Fintype ι] [Nonempty ι] (M : ℕ)
    {E_l E_t E_bar α : ι → ℝ} {p : ℝ} (hp : 0 < p) (hEl : ∀ n, 0 < E_l n)
    (hEt : ∀ n, 0 < E_t n) (hEbar : ∀ n, 0 < E_bar n) (hα : ∀ n, 0 < α n) :
    0 < p4UnitPowerInf M E_l E_t E_bar α p := by
  obtain ⟨n₀⟩ := ‹Nonempty ι›
  let c₀ : ℝ := (α n₀ / (p + 1)) * (min (E_l n₀) (E_t n₀) / E_bar n₀) ^ p
  have hp1 : 0 < p + 1 := by linarith
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 < α n₀ / (p + 1) := div_pos (hα n₀) hp1
    have h2 : 0 < min (E_l n₀) (E_t n₀) / E_bar n₀ :=
      div_pos (lt_min (hEl n₀) (hEt n₀)) (hEbar n₀)
    exact mul_pos h1 (Real.rpow_pos_of_pos h2 p)
  have hne : ((fun ρ : (ι → ℝ) × (ι → ℝ) ↦
      p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun n ↦ powerExtPenalty (α n) p) ρ.1 ρ.2) '' p4ActiveFeasible M E_t E_bar).Nonempty :=
    (p4UnitPowerInf_nonempty M E_t E_bar).image _
  refine lt_of_lt_of_le hc₀_pos (le_csInf hne ?_)
  rintro y ⟨⟨ρ_l, ρ_t⟩, hfeas, rfl⟩
  dsimp only
  rw [p4Obj_unit_power_eq hp hEl hEt hEbar hfeas]
  have hmem := mem_p4ActiveFeasible_iff.1 hfeas
  have hfe := mem_p4Feasible_iff.1 hmem.1
  have hn₀_le : (α n₀ / (p + 1)) * (1 / (ρ_l n₀ * E_bar n₀ / E_l n₀ +
      ρ_t n₀ * E_bar n₀ / E_t n₀)) ^ p ≤
      ∑ n : ι, (α n / (p + 1)) * (1 / (ρ_l n * E_bar n / E_l n +
        ρ_t n * E_bar n / E_t n)) ^ p :=
    Finset.single_le_sum (f := fun n ↦ (α n / (p + 1)) *
      (1 / (ρ_l n * E_bar n / E_l n + ρ_t n * E_bar n / E_t n)) ^ p) (fun n _ ↦ by
      have := (hα n).le
      have := (hEl n).le
      have := (hEt n).le
      have := (hEbar n).le
      have := hfe.2.2.1 n
      have := hfe.2.2.2 n
      positivity) (Finset.mem_univ n₀)
  refine le_trans ?_ hn₀_le
  have hact := hmem.2 n₀
  have hmin_pos : 0 < min (E_l n₀) (E_t n₀) := lt_min (hEl n₀) (hEt n₀)
  have hrate_le : ρ_l n₀ * E_bar n₀ / E_l n₀ + ρ_t n₀ * E_bar n₀ / E_t n₀ ≤
      E_bar n₀ / min (E_l n₀) (E_t n₀) := by
    have h1 : ρ_l n₀ * E_bar n₀ / E_l n₀ ≤ ρ_l n₀ * (E_bar n₀ / min (E_l n₀) (E_t n₀)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (hEbar n₀).le hmin_pos (min_le_left _ _)) (hfe.2.2.1 n₀)
    have h2 : ρ_t n₀ * E_bar n₀ / E_t n₀ ≤ ρ_t n₀ * (E_bar n₀ / min (E_l n₀) (E_t n₀)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left (hEbar n₀).le hmin_pos (min_le_right _ _)) (hfe.2.2.2 n₀)
    calc ρ_l n₀ * E_bar n₀ / E_l n₀ + ρ_t n₀ * E_bar n₀ / E_t n₀
        ≤ (ρ_l n₀ + ρ_t n₀) * (E_bar n₀ / min (E_l n₀) (E_t n₀)) := by linarith
      _ ≤ 1 * (E_bar n₀ / min (E_l n₀) (E_t n₀)) :=
          mul_le_mul_of_nonneg_right (hfe.2.1 n₀) (div_pos (hEbar n₀) hmin_pos).le
      _ = E_bar n₀ / min (E_l n₀) (E_t n₀) := one_mul _
  have hrate_pos : 0 < ρ_l n₀ * E_bar n₀ / E_l n₀ + ρ_t n₀ * E_bar n₀ / E_t n₀ := by
    rcases lt_or_eq_of_le (hfe.2.2.1 n₀) with hl | hl
    · exact add_pos_of_pos_of_nonneg (div_pos (mul_pos hl (hEbar n₀)) (hEl n₀))
        (div_nonneg (mul_nonneg (hfe.2.2.2 n₀) (hEbar n₀).le) (hEt n₀).le)
    · have ht : 0 < ρ_t n₀ := by linarith
      exact add_pos_of_nonneg_of_pos
        (div_nonneg (mul_nonneg (hfe.2.2.1 n₀) (hEbar n₀).le) (hEl n₀).le)
        (div_pos (mul_pos ht (hEbar n₀)) (hEt n₀))
  have hinv_le : min (E_l n₀) (E_t n₀) / E_bar n₀ ≤
      1 / (ρ_l n₀ * E_bar n₀ / E_l n₀ + ρ_t n₀ * E_bar n₀ / E_t n₀) := by
    rw [show min (E_l n₀) (E_t n₀) / E_bar n₀ = 1 / (E_bar n₀ / min (E_l n₀) (E_t n₀)) by
      field_simp [hmin_pos.ne', (hEbar n₀).ne']]
    exact one_div_le_one_div_of_le hrate_pos hrate_le
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (div_pos hmin_pos (hEbar n₀)).le hinv_le hp.le)
    (div_nonneg (hα n₀).le (by linarith))

/-- Hölder inequality step (`Appendix.tex:378-394`) connecting total penalty `J = ∑ n, u n`,
unit-delay **P4** objective `J_feas`, and conjugate sum `S = ∑ n, s n * powerConjugate (α n) p
(u n)`. -/
theorem holder_prop2_step {ι : Type*} [Fintype ι] {p : ℝ} (hp : 0 < p)
    {α s u : ι → ℝ} (hα : ∀ n, 0 < α n) (hs : ∀ n, 0 < s n) (hu : ∀ n, 0 ≤ u n) :
    let J := ∑ n : ι, u n
    let J_feas := ∑ n : ι, (α n / (p + 1)) * (1 / s n) ^ p
    let S := ∑ n : ι, s n * powerConjugate (α n) p (u n)
    (J / (p + 1)) ^ (p + 1) ≤ J_feas * (S / p) ^ p := by
  intro J J_feas S
  let r_exp : ℝ := p + 1
  let q_exp : ℝ := (p + 1) / p
  have hp1_pos : 0 < p + 1 := by linarith
  have hr_gt : 1 < r_exp := by dsimp [r_exp]; linarith
  have hconj : Real.HolderConjugate r_exp q_exp := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr_gt, ?_⟩
    dsimp [r_exp, q_exp]
    field_simp [hp.ne']
    ring
  let A : ι → ℝ := fun n ↦ (α n / (p + 1)) ^ (1 / r_exp) * (s n) ^ (-p / r_exp)
  let B : ι → ℝ := fun n ↦ (s n) ^ (p / r_exp) * (α n) ^ (-1 / r_exp) * u n
  have hA_nn : ∀ n, 0 ≤ A n := fun n ↦
    mul_nonneg (Real.rpow_nonneg (div_nonneg (hα n).le hp1_pos.le) _)
      (Real.rpow_nonneg (hs n).le _)
  have hB_nn : ∀ n, 0 ≤ B n := fun n ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (hs n).le _) (Real.rpow_nonneg (hα n).le _)) (hu n)
  have hAB : ∑ n : ι, A n * B n = (p + 1) ^ (-1 / r_exp) * J := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [A, B]
    have hα_mul : (α n / (p + 1)) ^ (1 / r_exp) * (α n) ^ (-1 / r_exp) =
        (p + 1) ^ (-1 / r_exp) := by
      rw [Real.div_rpow (hα n).le hp1_pos.le]
      have h1 : (α n) ^ (1 / r_exp) * (α n) ^ (-1 / r_exp) = 1 := by
        rw [← Real.rpow_add (hα n), show 1 / r_exp + -1 / r_exp = 0 by ring, Real.rpow_zero]
      have h2 : ((p + 1) ^ (1 / r_exp))⁻¹ = (p + 1) ^ (-1 / r_exp) := by
        rw [← Real.rpow_neg hp1_pos.le, neg_div]
      calc (α n) ^ (1 / r_exp) / (p + 1) ^ (1 / r_exp) * (α n) ^ (-1 / r_exp)
          = ((α n) ^ (1 / r_exp) * (α n) ^ (-1 / r_exp)) * ((p + 1) ^ (1 / r_exp))⁻¹ := by
            ring
        _ = 1 * (p + 1) ^ (-1 / r_exp) := by rw [h1, h2]
        _ = (p + 1) ^ (-1 / r_exp) := one_mul _
    have hs_mul : (s n) ^ (-p / r_exp) * (s n) ^ (p / r_exp) = 1 := by
      rw [← Real.rpow_add (hs n)]
      have h0 : -p / r_exp + p / r_exp = 0 := by ring
      rw [h0, Real.rpow_zero]
    calc ((α n / (p + 1)) ^ (1 / r_exp) * (s n) ^ (-p / r_exp)) *
          ((s n) ^ (p / r_exp) * (α n) ^ (-1 / r_exp) * u n)
        = ((α n / (p + 1)) ^ (1 / r_exp) * (α n) ^ (-1 / r_exp)) *
            ((s n) ^ (-p / r_exp) * (s n) ^ (p / r_exp)) * u n := by ring
      _ = (p + 1) ^ (-1 / r_exp) * u n := by rw [hα_mul, hs_mul, mul_one]
  have hA_pow : ∑ n : ι, A n ^ r_exp = J_feas := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [A]
    have hbase_nn : 0 ≤ α n / (p + 1) := div_nonneg (hα n).le hp1_pos.le
    rw [Real.mul_rpow (Real.rpow_nonneg hbase_nn _) (Real.rpow_nonneg (hs n).le _),
      ← Real.rpow_mul hbase_nn, ← Real.rpow_mul (hs n).le]
    have h1 : (1 / r_exp) * r_exp = 1 := by dsimp [r_exp]; field_simp [hp1_pos.ne']
    have h2 : (-p / r_exp) * r_exp = -p := by dsimp [r_exp]; field_simp [hp1_pos.ne']
    rw [h1, h2, Real.rpow_one, Real.rpow_neg (hs n).le, ← Real.inv_rpow (hs n).le, one_div]
  have hB_pow : ∑ n : ι, B n ^ q_exp = ((p + 1) / p) * S := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    dsimp only [B]
    have hmul_nn : 0 ≤ (s n) ^ (p / r_exp) * (α n) ^ (-1 / r_exp) :=
      mul_nonneg (Real.rpow_nonneg (hs n).le _) (Real.rpow_nonneg (hα n).le _)
    rw [Real.mul_rpow hmul_nn (hu n),
      Real.mul_rpow (Real.rpow_nonneg (hs n).le _) (Real.rpow_nonneg (hα n).le _),
      ← Real.rpow_mul (hs n).le, ← Real.rpow_mul (hα n).le]
    have h1 : (p / r_exp) * q_exp = 1 := by
      dsimp [r_exp, q_exp]; field_simp [hp1_pos.ne', hp.ne']
    have h2 : (-1 / r_exp) * q_exp = -1 / p := by
      dsimp [r_exp, q_exp]; field_simp [hp1_pos.ne', hp.ne']
    have h3 : q_exp = 1 + 1 / p := by dsimp [q_exp]; field_simp [hp.ne']
    rw [h1, h2, h3, Real.rpow_one, powerConjugate_def]
    field_simp [hp.ne', hp1_pos.ne']
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hconj
    (fun n _ ↦ hA_nn n) (fun n _ ↦ hB_nn n)
  rw [hAB, hA_pow, hB_pow] at hholder
  have hq_inv : 1 / q_exp = p / (p + 1) := by dsimp [q_exp]; field_simp [hp.ne']
  have hJ_nn : 0 ≤ J := Finset.sum_nonneg fun n _ ↦ hu n
  have hJf_nn : 0 ≤ J_feas := Finset.sum_nonneg fun n _ ↦ by
    have := (hα n).le; have := (hs n).le; positivity
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun n _ ↦
    mul_nonneg (hs n).le (powerConjugate_nonneg (hα n).le hp (hu n))
  have hLHS_nn : 0 ≤ (p + 1) ^ (-1 / r_exp) * J := mul_nonneg (Real.rpow_nonneg hp1_pos.le _) hJ_nn
  have hpow_le := Real.rpow_le_rpow hLHS_nn hholder hp1_pos.le
  rw [Real.mul_rpow (Real.rpow_nonneg hp1_pos.le _) hJ_nn,
    ← Real.rpow_mul hp1_pos.le] at hpow_le
  have hexp_l : (-1 / r_exp) * (p + 1) = -1 := by dsimp [r_exp]; field_simp [hp1_pos.ne']
  rw [hexp_l, Real.rpow_neg_one] at hpow_le
  rw [Real.mul_rpow (Real.rpow_nonneg hJf_nn _) (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul hJf_nn, ← Real.rpow_mul (by positivity)] at hpow_le
  have hexp_r1 : (1 / r_exp) * (p + 1) = 1 := by dsimp [r_exp]; field_simp [hp1_pos.ne']
  have hexp_r2 : (1 / q_exp) * (p + 1) = p := by rw [hq_inv]; field_simp [hp1_pos.ne']
  rw [hexp_r1, hexp_r2, Real.rpow_one] at hpow_le
  have hrhs_split : (((p + 1) / p) * S) ^ p = (p + 1) ^ p * (S / p) ^ p := by
    rw [show ((p + 1) / p) * S = (p + 1) * (S / p) by ring]
    exact Real.mul_rpow hp1_pos.le (div_nonneg hS_nn hp.le)
  rw [hrhs_split] at hpow_le
  have hdiv := div_le_div_of_nonneg_right hpow_le (Real.rpow_pos_of_pos hp1_pos p).le
  have hJ_split : (J / (p + 1)) ^ (p + 1) = (p + 1)⁻¹ * J ^ (p + 1) / (p + 1) ^ p := by
    rw [Real.div_rpow hJ_nn hp1_pos.le, Real.rpow_add_one' hp1_pos.le hp1_pos.ne']
    field_simp [hp1_pos.ne', (Real.rpow_pos_of_pos hp1_pos p).ne']
  have hR_split : J_feas * ((p + 1) ^ p * (S / p) ^ p) / (p + 1) ^ p = J_feas * (S / p) ^ p := by
    field_simp [(Real.rpow_pos_of_pos hp1_pos p).ne']
  rw [← hJ_split, hR_split] at hdiv
  exact hdiv

end
end

end Papers.arxiv_2310_18895
