module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Xu, Guangyan Zhou, "SAT Requires
   Exhaustive Search", arXiv:2302.09512 (v9), https://arxiv.org/abs/2302.09512, DOI:
   https://doi.org/10.1007/s11704-025-50231-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_09512.Defs
public import Papers.arxiv_2302_09512.WilliamsCSP

import Papers.arxiv_2302_09512.PhaseTransition
import Papers.arxiv_2302_09512.Symmetry

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 Refutations: Williams' WordRAM Solver for Binary Model RB

This module bridges binary Model RB (`k = 2`) to `WilliamsCSP` and establishes the Case-2
refutations of the paper's Section 3 claims under all standing Section 2 hypotheses
(`ModelRBParams` + `P.k = 2` + critical-density sequence `(d, m, t)`), strictly under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Refutation of Theorem 3.2 (`th:main`, `Hard-examples-exist.tex:283-285, 287`)**:
  `refute_theorem_main` exhibits a single fixed `160`-register standard WordRAM program
  (`williamsProgram`) on raw honest binary CSP encodings (`(I.toBinaryCSP).encode`) that exactly
  decides every binary Model RB instance `I : RBInstance n (d n) 2 (m n)` in time
  `O((d n)^{0.95 n})` (in fact `≤ (d n)^{0.95 n}` eventually, with logarithmic word width
  `w = O(n log(d n))`), directly refuting the literal claim that Model RB cannot be solved in
  `O(d^{c n})` time for any constant `0 < c < 1`.
* **Refutation of Lemma 3.1 (`lm:subproblem`, `Hard-examples-exist.tex:271-279, 288-293`)**:
  `exists_indistinguishable_on_subproblems` proves that for every variable `x` and every subset
  `D̃` omitting at least two domain values (`D̃.card + 2 ≤ d`), there exist `h`-regular SAT and
  UNSAT binary Model RB instances whose `(n - 1)`-variable restricted subproblems are literally
  identical for all `u ∈ D̃`; `refute_lemma_subproblem_nonadaptive` combines this with the
  `O(d^{0.95 n})` WordRAM solver to refute the non-adaptive subproblem implication used at
  `Hard-examples-exist.tex:288-293`.
* **Joint Non-Vacuity**: `modelRB_binary_standing_nonvacuous` unconditionally constructs
  `P : ModelRBParams` (`k = 2, p = 1/2, α = 200`) and a critical-density sequence `(d, m, t)`.

## Main results

* `RBInstance.toBinaryCSP`: canonical satisfiability- and solution-count-preserving embedding of
  `RBInstance n d 2 m` into `BinaryCSP`.
* `williamsTime_modelRB_subexp`: eventual `≤ (d n)^{0.95 n}` runtime bound for binary Model RB.
* `williamsWidth_modelRB_log`: eventual `O(n log(d n))` logarithmic word-width bound.
* `refute_theorem_main`: formal refutation of `th:main` under all standing Section 2 hypotheses.
* `exists_indistinguishable_on_subproblems`, `refute_lemma_subproblem_nonadaptive`: formal
  refutation of `lm:subproblem` as applied in the proof of `th:main`.
* `modelRB_binary_standing_nonvacuous`: unconditional joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2302_09512

open scoped Topology
open Filter Cslib.WordRAM
open Cslib.Algorithms.WordRAM.ExactTriangle

/-! ### Canonical Embedding of Binary Model RB into `BinaryCSP` -/

/-- Convert an `RBConstraint n d 2` to a canonical `BinaryConstraint n d`. -/
def RBConstraint.toBinaryConstraint {n d : ℕ} (c : RBConstraint n d 2) :
    BinaryConstraint n d where
  fst := c.scope 0
  snd := c.scope 1
  permitted := c.permitted.image fun f => (f 0, f 1)

/-- Convert a binary Model RB instance `RBInstance n d 2 m` to a canonical `BinaryCSP`. -/
@[expose] def RBInstance.toBinaryCSP {n d m : ℕ} (I : RBInstance n d 2 m) : BinaryCSP where
  n := n
  d := d
  m := m
  constraints := fun i => (I.constraints i).toBinaryConstraint

/-- `toBinaryCSP` preserves constraint satisfaction for every assignment. -/
theorem RBConstraint.toBinaryConstraint_satisfies_iff {n d : ℕ} (c : RBConstraint n d 2)
    (σ : Fin n → Fin d) :
    c.toBinaryConstraint.Satisfies σ ↔ c.Satisfies σ := by
  simp only [BinaryConstraint.satisfies_iff, RBConstraint.satisfies_iff,
    RBConstraint.toBinaryConstraint, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hpair⟩
    have hfeq : f = σ ∘ c.scope := by
      funext j
      fin_cases j
      · exact (Prod.mk.inj hpair).1
      · exact (Prod.mk.inj hpair).2
    rwa [← hfeq]
  · intro h
    exact ⟨σ ∘ c.scope, h, rfl⟩

/-- `toBinaryCSP` preserves solutions. -/
theorem RBInstance.toBinaryCSP_isSolution_iff {n d m : ℕ} (I : RBInstance n d 2 m)
    (σ : Fin n → Fin d) :
    I.toBinaryCSP.IsSolution σ ↔ I.IsSolution σ :=
  forall_congr' fun i => (I.constraints i).toBinaryConstraint_satisfies_iff σ

/-- `toBinaryCSP` preserves satisfiability. -/
theorem RBInstance.toBinaryCSP_isSatisfiable_iff {n d m : ℕ} (I : RBInstance n d 2 m) :
    I.toBinaryCSP.IsSatisfiable ↔ I.IsSatisfiable :=
  exists_congr fun σ => I.toBinaryCSP_isSolution_iff σ

/-- `toBinaryCSP` preserves exact solution counts. -/
theorem RBInstance.toBinaryCSP_solCount {n d m : ℕ} (I : RBInstance n d 2 m) :
    I.toBinaryCSP.solCount = I.solCount := by
  simp only [BinaryCSP.solCount_eq_card, RBInstance.solCount_eq_card]
  refine Finset.card_bij (fun σ _ => σ)
    (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ σ,
      (I.toBinaryCSP_isSolution_iff σ).mp (Finset.mem_filter.mp hσ).2⟩)
    (fun _ _ _ _ h => h)
    (fun σ hσ => ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ,
      (I.toBinaryCSP_isSolution_iff σ).mpr (Finset.mem_filter.mp hσ).2⟩, rfl⟩)

/-- Exact WordRAM decision of binary Model RB by the fixed `160`-register Williams program. -/
theorem uniformDecidableInTime_modelRB_binary (n d m : ℕ) :
    UniformDecidableInTime .standard
      { I : RBInstance n d 2 m | I.IsSatisfiable }
      (fun _ I => I.toBinaryCSP.encode)
      (fun I _ => williamsTime I.toBinaryCSP)
      (fun I w => williamsWidth I.toBinaryCSP ≤ w) :=
  uniformDecidableInTime_binaryCSPSAT.recode
    RBInstance.toBinaryCSP
    (fun _ _ => rfl)
    (fun I => (I.toBinaryCSP_isSatisfiable_iff).symm)
    (fun _ _ => le_rfl)
    (fun _ _ h => h)
    (InputAdmissible.of_width (fun I => williamsWidth I.toBinaryCSP) (fun _ => le_rfl)
      (fun I => inputFits_williamsWidth I.toBinaryCSP))

/-! ### Subexponential Time and Logarithmic Word-Width Bounds for Binary Model RB -/

private theorem critical_m_div_lim (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    Tendsto (fun n : ℕ => (m n : ℝ) / ((n : ℝ) * Real.log (d n : ℝ))) atTop (𝓝 (rCr P.p)) := by
  let pn : ℕ → ℝ := fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let un : ℕ → ℝ := fun n => (t n : ℝ) / ((d n : ℝ) ^ P.k)
  let En : ℕ → ℝ := fun n => (d n : ℝ) ^ n * (un n) ^ (m n)
  have h1mp : 0 < 1 - P.p := by linarith [P.hp1]
  have hlogd_ge : ∀ᶠ n : ℕ in atTop, P.α * Real.log (n : ℝ) ≤ Real.log (d n : ℝ) := by
    filter_upwards [hd_ge, eventually_ge_atTop 2] with n hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hn_pos P.α) hdn
    rwa [Real.log_rpow hn_pos] at hlog
  have hlogd_atTop : Tendsto (fun n : ℕ => Real.log (d n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hlogd_ge
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop P.alpha_pos)
  have hlogE : Tendsto (fun n : ℕ => Real.log (En n)) atTop (𝓝 (Real.log (1 / 2))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp hE_lim
  have hlog1mp : Tendsto (fun n : ℕ => -Real.log (1 - pn n)) atTop (𝓝 (-Real.log (1 - P.p))) :=
    ((Real.continuousAt_log h1mp.ne').tendsto.comp (tendsto_const_nhds.sub hp_lim)).neg
  have hden_atTop : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (d n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlogd_atTop
  have hnum : Tendsto (fun n : ℕ => 1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ)))
      atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub (hlogE.div_atTop hden_atTop)
  have hratio : Tendsto (fun n : ℕ =>
      (1 - Real.log (En n) / ((n : ℝ) * Real.log (d n : ℝ))) / (-Real.log (1 - pn n)))
      atTop (𝓝 (rCr P.p)) := by
    rw [rCr_eq]
    exact hnum.div hlog1mp P.neg_log_one_sub_p_pos.ne'
  refine hratio.congr' ?_
  filter_upwards [ht_pos, ht_lt, hd_ge, eventually_ge_atTop 2] with n ht0 htl hdn hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_pos : (0 : ℝ) < (d n : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos P.α) hdn
  have hu_pos : 0 < un n := div_pos (by exact_mod_cast ht0) (pow_pos hd_pos P.k)
  have hu_lt : un n < 1 := by rw [div_lt_one (pow_pos hd_pos P.k)]; exact_mod_cast htl
  have h1mpn : 1 - pn n = un n := by simp only [pn, un]; ring
  have hlogEn : Real.log (En n) =
      (n : ℝ) * Real.log (d n : ℝ) + (m n : ℝ) * Real.log (1 - pn n) := by
    simp only [En, h1mpn]
    rw [Real.log_mul (pow_pos hd_pos n).ne' (pow_pos hu_pos (m n)).ne',
      Real.log_pow, Real.log_pow]
  have hlogd_pos : 0 < Real.log (d n : ℝ) := by
    have h1 : (1 : ℝ) < (d n : ℝ) := by
      have : (1 : ℝ) < (n : ℝ) ^ P.α :=
        Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) P.alpha_pos
      linarith
    exact Real.log_pos h1
  have hneg_pos : 0 < -Real.log (1 - pn n) := by
    rw [h1mpn]; exact neg_pos.mpr (Real.log_neg hu_pos hu_lt)
  have hden_ne : (n : ℝ) * Real.log (d n : ℝ) ≠ 0 := (mul_pos hn_pos hlogd_pos).ne'
  have hneg_ne : -Real.log (1 - pn n) ≠ 0 := hneg_pos.ne'
  have hlog_ne : Real.log (1 - pn n) ≠ 0 := neg_ne_zero.mp hneg_ne
  rw [hlogEn]
  field_simp
  ring

/-- **Eventual `O(d^{0.95 n})` Runtime Bound for Binary Model RB**:
Under all standing Section 2 hypotheses (`ModelRBParams` and a critical-density sequence
`(d, m, t)`), `williamsTime` is eventually bounded by `(d n)^{0.95 n}` uniformly over all binary
instances `I : RBInstance n (d n) 2 (m n)`. -/
theorem williamsTime_modelRB_subexp (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop, ∀ I : RBInstance n (d n) 2 (m n),
      ((williamsTime I.toBinaryCSP : ℕ) : ℝ) ≤ (d n : ℝ) ^ ((95 / 100 : ℝ) * (n : ℝ)) := by
  have hm_lim := critical_m_div_lim P hd_ge ht_pos ht_lt hp_lim hE_lim
  have hm_ub : ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) ≤ (rCr P.p + 1) * (n : ℝ) * Real.log (d n : ℝ) := by
    filter_upwards [hm_lim.eventually (eventually_le_nhds (by linarith : rCr P.p < rCr P.p + 1)),
      hd_ge, eventually_ge_atTop 2] with n hle hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_gt1 : (1 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) P.alpha_pos) hdn
    have hden_pos : 0 < (n : ℝ) * Real.log (d n : ℝ) := mul_pos hn_pos (Real.log_pos hd_gt1)
    have := (div_le_iff₀ hden_pos).mp hle
    linarith
  let C_tot : ℝ := 180 * (rCr P.p + 1) + 750000
  have hC_pos : 0 < C_tot := by dsimp [C_tot]; linarith [P.rCr_pos]
  have hexp_ge : ∀ᶠ n : ℕ in atTop, C_tot ≤ (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) := by
    have htend : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ))) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ => Real.exp (Real.log 2 * x)) atTop atTop :=
        Real.tendsto_exp_atTop.comp
          (tendsto_id.const_mul_atTop (Real.log_pos (by norm_num : (1 : ℝ) < 2)))
      have h2 : Tendsto (fun n : ℕ => (1 / 100 : ℝ) * (n : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
      refine (h1.comp h2).congr fun n => ?_
      simp only [Function.comp_apply, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact htend.eventually (eventually_ge_atTop C_tot)
  filter_upwards [hd_ge, hm_ub, hexp_ge, eventually_ge_atTop 600] with n hdn hmn hC hn600 I
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hd_ge_n : (n : ℝ) ≤ (d n : ℝ) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ P.α := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n))
        P.hα1.le
    linarith
  have hd_ge2 : (2 : ℝ) ≤ (d n : ℝ) := by
    linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast (by omega : 2 ≤ n)]
  have hd_pos : (0 : ℝ) < (d n : ℝ) := by linarith
  have hd_ge1 : (1 : ℝ) ≤ (d n : ℝ) := by linarith
  have hlog_le : Real.log (d n : ℝ) ≤ (d n : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hd_pos]
  have hm_le_d2 : (m n : ℝ) ≤ (rCr P.p + 1) * (d n : ℝ) ^ 2 := by
    calc (m n : ℝ) ≤ (rCr P.p + 1) * (n : ℝ) * Real.log (d n : ℝ) := hmn
      _ = (rCr P.p + 1) * ((n : ℝ) * Real.log (d n : ℝ)) := by ring
      _ ≤ (rCr P.p + 1) * ((d n : ℝ) * (d n : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hd_ge_n hlog_le (Real.log_nonneg hd_ge1) hd_pos.le)
            (by linarith [P.rCr_pos])
      _ = (rCr P.p + 1) * (d n : ℝ) ^ 2 := by ring
  let b := blockB n
  let M := blockM n (d n)
  have hb_le : (b : ℝ) ≤ ((n : ℝ) + 2) / 3 := by
    have h3 : 3 * b ≤ n + 2 := by dsimp [b]; rw [blockB_eq]; exact Nat.mul_div_le (n + 2) 3
    have h3r : (3 : ℝ) * (b : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast h3
    linarith
  have hM_pos : (1 : ℝ) ≤ (M : ℝ) := by
    dsimp [M]; rw [blockM_eq]
    exact_mod_cast Nat.one_le_pow b (d n) (by exact_mod_cast (by linarith : (0 : ℝ) < d n))
  have hM_le : (M : ℝ) ≤ (d n : ℝ) ^ (((n : ℝ) + 2) / 3) := by
    have h1 : (M : ℝ) = (d n : ℝ) ^ (b : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast (show M = (d n) ^ b by dsimp [M]; rw [blockM_eq])
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hb_le
  have hM2_le : (M : ℝ) ^ 2 ≤ (d n : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ) + 4 / 3) := by
    calc (M : ℝ) ^ 2 ≤ ((d n : ℝ) ^ (((n : ℝ) + 2) / 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hM_le 2
      _ = (d n : ℝ) ^ ((((n : ℝ) + 2) / 3) * 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le]; norm_num
      _ = (d n : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ) + 4 / 3) := by congr 1; ring
  have hM_cp : ((CountPrime.cost M 4 : ℕ) : ℝ) ≤
      740800 * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by
    have hsub := CountPrime.cost_le_subcubic M 4
    have h1 : ((CountPrime.cost M 4 : ℕ) : ℝ) ≤ ((CountPrime.cost M 4 + 10 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_add_right _ 10
    have h2 : ((M : ℝ) + 1) ^ (281 / 100 : ℝ) ≤
        (2 * (M : ℝ)) ^ (281 / 100 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (2 : ℝ) ^ (281 / 100 : ℝ) ≤ 8 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by norm_num : (281 / 100 : ℝ) ≤ 3)
      norm_num at this ⊢; linarith
    have h4 : (M : ℝ) ^ (281 / 100 : ℝ) ≤
        (d n : ℝ) ^ ((281 / 300 : ℝ) * (n : ℝ) + 562 / 300) := by
      calc (M : ℝ) ^ (281 / 100 : ℝ)
          ≤ ((d n : ℝ) ^ (((n : ℝ) + 2) / 3)) ^ (281 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hM_le (by norm_num)
        _ = (d n : ℝ) ^ ((((n : ℝ) + 2) / 3) * (281 / 100 : ℝ)) := by
            rw [← Real.rpow_mul hd_pos.le]
        _ = (d n : ℝ) ^ ((281 / 300 : ℝ) * (n : ℝ) + 562 / 300) := by congr 1; ring
    have h5 : (d n : ℝ) ^ ((281 / 300 : ℝ) * (n : ℝ) + 562 / 300) ≤
        (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hd_ge1
        (by linarith [show (600 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn600])
    calc ((CountPrime.cost M 4 : ℕ) : ℝ)
        ≤ 3704 * ((4 : ℝ) + 1) ^ 2 * ((M : ℝ) + 1) ^ (281 / 100 : ℝ) := by
          have := h1.trans hsub; simpa using this
      _ = 92600 * ((M : ℝ) + 1) ^ (281 / 100 : ℝ) := by ring
      _ ≤ 92600 * ((2 : ℝ) ^ (281 / 100 : ℝ) * (M : ℝ) ^ (281 / 100 : ℝ)) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity)]
          exact mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ ≤ 92600 * (8 * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ))) := by
          gcongr; exact h4.trans h5
      _ = 740800 * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by ring
  have hd_pow_ge : (1 : ℝ) ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
    Real.one_le_rpow hd_ge1 (by positivity)
  have hM2_bound : (M : ℝ) ^ 2 ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
    hM2_le.trans (Real.rpow_le_rpow_of_exponent_le hd_ge1
      (by linarith [show (600 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn600]))
  have hmM2_bound : (m n : ℝ) * (M : ℝ) ^ 2 ≤
      (rCr P.p + 1) * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by
    have hmul : (d n : ℝ) ^ 2 * (M : ℝ) ^ 2 ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by
      calc (d n : ℝ) ^ 2 * (M : ℝ) ^ 2
          ≤ (d n : ℝ) ^ (2 : ℝ) * (d n : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ) + 4 / 3) := by
            rw [Real.rpow_two]; exact mul_le_mul_of_nonneg_left hM2_le (by positivity)
        _ = (d n : ℝ) ^ ((2 / 3 : ℝ) * (n : ℝ) + 10 / 3) := by
            rw [← Real.rpow_add hd_pos]; congr 1; ring
        _ ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hd_ge1
              (by linarith [show (600 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn600])
    calc (m n : ℝ) * (M : ℝ) ^ 2
        ≤ ((rCr P.p + 1) * (d n : ℝ) ^ 2) * (M : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hm_le_d2 (by positivity)
      _ = (rCr P.p + 1) * ((d n : ℝ) ^ 2 * (M : ℝ) ^ 2) := by ring
      _ ≤ (rCr P.p + 1) * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul (by linarith [P.rCr_pos])
  have hn_bound : (n : ℝ) ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by
    calc (n : ℝ) ≤ (d n : ℝ) := hd_ge_n
      _ = (d n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hd_ge1
            (by linarith [show (600 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn600])
  have htime_cast : ((williamsTime I.toBinaryCSP : ℕ) : ℝ) =
      15 * ((n : ℝ) + 1) + 3 * ((60 * (m n : ℝ) + 22) * ((M : ℝ) ^ 2) + 30) +
        ((CountPrime.cost M 4 : ℕ) : ℝ) + 200 := by
    simp only [williamsTime_eq, RBInstance.toBinaryCSP, M]
    push_cast
    ring
  have htime_le : ((williamsTime I.toBinaryCSP : ℕ) : ℝ) ≤
      C_tot * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := by
    rw [htime_cast]
    dsimp [C_tot]
    linarith [hM_cp, hmM2_bound, hM2_bound, hn_bound, hd_pow_ge]
  have hC_d : C_tot ≤ (d n : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) :=
    hC.trans (Real.rpow_le_rpow (by norm_num) hd_ge2 (by positivity))
  calc ((williamsTime I.toBinaryCSP : ℕ) : ℝ)
      ≤ C_tot * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) := htime_le
    _ ≤ (d n : ℝ) ^ ((1 / 100 : ℝ) * (n : ℝ)) * (d n : ℝ) ^ ((94 / 100 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hC_d (by positivity)
    _ = (d n : ℝ) ^ ((95 / 100 : ℝ) * (n : ℝ)) := by
        rw [← Real.rpow_add hd_pos]; congr 1; ring

/-- **Logarithmic Word-Width Bound for Binary Model RB**:
The sufficient word width `williamsWidth I.toBinaryCSP` for `williamsProgram` on binary Model RB is
eventually bounded by `O(n log(d n))` (specifically `≤ 10 * n * (Nat.clog 2 (d n) + 1)`),
confirming standard transdichotomous logarithmic word size `w = O(log T)`. -/
theorem williamsWidth_modelRB_log (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ∀ᶠ n : ℕ in atTop, ∀ I : RBInstance n (d n) 2 (m n),
      williamsWidth I.toBinaryCSP ≤ 10 * n * (Nat.clog 2 (d n) + 1) := by
  have hm_lim := critical_m_div_lim P hd_ge ht_pos ht_lt hp_lim hE_lim
  have hm_ub : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ (rCr P.p + 1) * (n : ℝ) * (d n : ℝ) := by
    filter_upwards [hm_lim.eventually (eventually_le_nhds (by linarith : rCr P.p < rCr P.p + 1)),
      hd_ge, eventually_ge_atTop 2] with n hle hdn hn2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hd_gt1 : (1 : ℝ) < (d n : ℝ) :=
      lt_of_lt_of_le (Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) P.alpha_pos) hdn
    have hden_pos : 0 < (n : ℝ) * Real.log (d n : ℝ) := mul_pos hn_pos (Real.log_pos hd_gt1)
    have h1 := (div_le_iff₀ hden_pos).mp hle
    have h2 : Real.log (d n : ℝ) ≤ (d n : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < (d n : ℝ))]
    have hr : 0 ≤ rCr P.p + 1 := by linarith [P.rCr_pos]
    have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hr hn_pos.le)
    linarith
  have hd_large : ∀ᶠ n : ℕ in atTop,
      (⌈rCr P.p⌉₊ + 2) * 10000 ≤ d n ∧ n ≤ d n := by
    have hd_atTop : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop :=
      tendsto_atTop_mono' atTop hd_ge
        ((tendsto_rpow_atTop P.alpha_pos).comp tendsto_natCast_atTop_atTop)
    filter_upwards [hd_atTop.eventually (eventually_ge_atTop (((⌈rCr P.p⌉₊ + 2) * 10000 : ℕ) : ℝ)),
      hd_ge, eventually_ge_atTop 2] with n hdl hdn hn2
    refine ⟨by exact_mod_cast hdl, ?_⟩
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ P.α := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) P.hα1.le
    exact_mod_cast (h1.trans hdn)
  filter_upwards [hm_ub, hd_large, eventually_ge_atTop 10] with n hmn ⟨hdl, hnd⟩ hn10 I
  have hd2 : 2 ≤ d n := by omega
  have hd_pos : 0 < d n := by omega
  have hm_nat : m n ≤ (⌈rCr P.p⌉₊ + 2) * n * d n := by
    have h1 : rCr P.p + 1 ≤ (⌈rCr P.p⌉₊ : ℝ) + 2 := by
      have := Nat.le_ceil (rCr P.p); linarith
    have h2 : (m n : ℝ) ≤ (((⌈rCr P.p⌉₊ + 2) * n * d n : ℕ) : ℝ) := by
      have hnd_nn : 0 ≤ (n : ℝ) * (d n : ℝ) := by positivity
      have hstep := mul_le_mul_of_nonneg_right h1 hnd_nn
      push_cast; linarith
    exact_mod_cast h2
  have hm_d3 : m n ≤ (d n) ^ 3 := by
    have hcoeff : ⌈rCr P.p⌉₊ + 2 ≤ d n := by omega
    calc m n ≤ (⌈rCr P.p⌉₊ + 2) * n * d n := hm_nat
      _ ≤ d n * d n * d n :=
          Nat.mul_le_mul_right (d n) (Nat.mul_le_mul hcoeff hnd)
      _ = (d n) ^ 3 := by ring
  let b := blockB n
  let M := blockM n (d n)
  have hb_le : b ≤ n := by simp only [b, blockB_eq]; omega
  have hM_pos : 1 ≤ M := by dsimp [M]; rw [blockM_eq]; exact Nat.one_le_pow b (d n) hd_pos
  have hM_le_dn : M ≤ (d n) ^ n := by
    dsimp [M]; rw [blockM_eq]; exact Nat.pow_le_pow_right hd_pos hb_le
  have hk_le_M : Nat.clog 2 M ≤ M := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h2k_le : 2 ^ Nat.clog 2 M ≤ 2 * M := by
    rcases eq_or_lt_of_le hM_pos with hM1 | hM1
    · rw [← hM1]; decide
    · have hcp : 1 ≤ Nat.clog 2 M := Nat.clog_pos (by decide : 1 < 2) hM1
      have hlt : 2 ^ (Nat.clog 2 M - 1) < M := by
        by_contra hge
        push Not at hge
        have hle := Nat.clog_le_of_le_pow hge
        omega
      have hpow : 2 ^ Nat.clog 2 M = 2 * 2 ^ (Nat.clog 2 M - 1) := by
        conv_lhs => rw [show Nat.clog 2 M = (Nat.clog 2 M - 1) + 1 by omega, pow_succ, mul_comm]
      omega
  have h4k_le : 4 ^ Nat.clog 2 M ≤ 4 * (M * M) := by
    have hsq : 4 ^ Nat.clog 2 M = (2 ^ Nat.clog 2 M) * (2 ^ Nat.clog 2 M) := by
      rw [← mul_pow]; rfl
    rw [hsq]; exact (Nat.mul_le_mul h2k_le h2k_le).trans_eq (by ring)
  have h16k_le : 16 ^ Nat.clog 2 M ≤ 16 * (M * M) * (M * M) := by
    have h4 : 16 ^ Nat.clog 2 M = (4 ^ Nat.clog 2 M) * (4 ^ Nat.clog 2 M) := by
      rw [← mul_pow]; rfl
    rw [h4]; exact (Nat.mul_le_mul h4k_le h4k_le).trans_eq (by ring)
  have hd_le_M : d n ≤ M := by
    have hb1 : 1 ≤ b := by simp only [b, blockB_eq]; omega
    dsimp [M]; rw [blockM_eq]
    simpa using Nat.pow_le_pow_right hd_pos hb1
  have hM3_le : M * M * M ≤ (d n) ^ (3 * n) := by
    calc M * M * M = M ^ 3 := by ring
      _ ≤ ((d n) ^ n) ^ 3 := Nat.pow_le_pow_left hM_le_dn 3
      _ = (d n) ^ (3 * n) := by rw [← pow_mul]; ring_nf
  have hM4_le : M * M * (M * M) ≤ (d n) ^ (4 * n) := by
    calc M * M * (M * M) = M ^ 4 := by ring
      _ ≤ ((d n) ^ n) ^ 4 := Nat.pow_le_pow_left hM_le_dn 4
      _ = (d n) ^ (4 * n) := by rw [← pow_mul]; ring_nf
  have hd5_le_M4 : (d n) ^ 5 ≤ (d n) ^ (4 * n) :=
    Nat.pow_le_pow_right hd_pos (by omega)
  have hpow_le : (d n) ^ (b + 1) ≤ (d n) ^ (4 * n) :=
    Nat.pow_le_pow_right hd_pos (by omega)
  have hE_le : williamsEnvelope I.toBinaryCSP ≤ 2 ^ (9 * n * (Nat.clog 2 (d n) + 1)) := by
    have hE_dn : williamsEnvelope I.toBinaryCSP ≤ (d n) ^ (5 * n) := by
      have h1 : williamsEnvelope I.toBinaryCSP ≤ 5000 * (d n) ^ (4 * n) := by
        simp only [williamsEnvelope_eq, CountPrime.addressBudget, CountPrime.magnitudeBudget,
          RBInstance.toBinaryCSP]
        have hM_le4 : M ≤ (d n) ^ (4 * n) :=
          hM_le_dn.trans (Nat.pow_le_pow_right hd_pos (by omega))
        have hM2_le4 : M * M ≤ (d n) ^ (4 * n) :=
          (Nat.mul_le_mul hM_le_dn hM_le_dn).trans
            (by rw [← pow_add]; exact Nat.pow_le_pow_right hd_pos (by omega))
        have hM3_le4 : M * M * M ≤ (d n) ^ (4 * n) :=
          hM3_le.trans (Nat.pow_le_pow_right hd_pos (by omega))
        have hd_le4 : d n ≤ (d n) ^ (4 * n) := hd_le_M.trans hM_le4
        have hm_le4 : m n ≤ (d n) ^ (4 * n) :=
          hm_d3.trans (Nat.pow_le_pow_right hd_pos (by omega))
        have hms_le4 : m n * (2 + d n * d n) ≤ 3 * (d n) ^ (4 * n) := by
          have h2le : 2 + d n * d n ≤ 3 * (d n) ^ 2 := by
            have : 1 ≤ (d n) ^ 2 := Nat.one_le_pow 2 (d n) hd_pos
            have : d n * d n = (d n) ^ 2 := by ring
            omega
          calc m n * (2 + d n * d n) ≤ (d n) ^ 3 * (3 * (d n) ^ 2) := Nat.mul_le_mul hm_d3 h2le
            _ = 3 * (d n) ^ 5 := by ring
            _ ≤ 3 * (d n) ^ (4 * n) := Nat.mul_le_mul_left 3 hd5_le_M4
        have hb_le4 : b ≤ (d n) ^ (4 * n) := hb_le.trans (hnd.trans hd_le4)
        have hn_le4 : n ≤ (d n) ^ (4 * n) := hnd.trans hd_le4
        have hMd_le4 : M * d n ≤ (d n) ^ (4 * n) :=
          (Nat.mul_le_mul hM_le_dn (le_refl (d n))).trans
            (by rw [← pow_succ]; exact Nat.pow_le_pow_right hd_pos (by omega))
        have h16k4 : 16 ^ Nat.clog 2 M ≤ 16 * (d n) ^ (4 * n) :=
          h16k_le.trans ((by ring : 16 * (M * M) * (M * M) = 16 * (M * M * (M * M))) ▸
            Nat.mul_le_mul_left 16 hM4_le)
        have h4k4 : 4 ^ Nat.clog 2 M ≤ 4 * (d n) ^ (4 * n) :=
          h4k_le.trans (Nat.mul_le_mul_left 4 hM2_le4)
        have h2k4 : 2 ^ Nat.clog 2 M ≤ 2 * (d n) ^ (4 * n) :=
          h2k_le.trans (Nat.mul_le_mul_left 2 hM_le4)
        have hk4 : Nat.clog 2 M ≤ (d n) ^ (4 * n) := hk_le_M.trans hM_le4
        have h1_4 : 1 ≤ (d n) ^ (4 * n) := Nat.one_le_pow _ _ hd_pos
        change _ ≤ 5000 * (d n) ^ (4 * n)
        dsimp only [b, M] at hM_le4 hM2_le4 hM3_le4 hM4_le hpow_le hms_le4 hb_le4 hMd_le4
        dsimp only [b, M] at h16k4 h4k4 h2k4 hk4 ⊢
        omega
      have h5000 : 5000 ≤ (d n) ^ n := by
        have : 5000 ≤ d n := by omega
        exact this.trans (by simpa using Nat.pow_le_pow_right hd_pos (by omega : 1 ≤ n))
      calc williamsEnvelope I.toBinaryCSP
          ≤ 5000 * (d n) ^ (4 * n) := h1
        _ ≤ (d n) ^ n * (d n) ^ (4 * n) := Nat.mul_le_mul_right _ h5000
        _ = (d n) ^ (5 * n) := by rw [← pow_add]; congr 1; omega
    have hd_pow : (d n) ^ (5 * n) ≤ (2 ^ Nat.clog 2 (d n)) ^ (5 * n) :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (d n)) (5 * n)
    calc williamsEnvelope I.toBinaryCSP
        ≤ 2 ^ (Nat.clog 2 (d n) * (5 * n)) := by rw [← pow_mul] at hd_pow; exact hE_dn.trans hd_pow
      _ ≤ 2 ^ (9 * n * (Nat.clog 2 (d n) + 1)) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
  have hclog := Nat.clog_le_of_le_pow hE_le
  simp only [williamsWidth_eq]
  nlinarith

/-! ### Case-2 Refutation of Theorem 3.2 (`th:main`) -/

/-- **Refutation of Theorem 3.2 (`th:main`, `Hard-examples-exist.tex:283-285, 287`)**:
Under all standing Section 2 hypotheses (`ModelRBParams` with `P.k = 2` and any critical-density
sequence `(d, m, t)`), there exists a constant `c ∈ (0, 1)` (namely `c = 0.95`) and a single fixed
`160`-register standard WordRAM program (`williamsProgram`) on raw honest binary CSP encodings that:
1. Exactly decides satisfiability of every binary Model RB instance `I : RBInstance n (d n) 2 (m n)`
   at every word width `w ≥ williamsWidth I.toBinaryCSP`, with `InputAdmissible` satisfied;
2. Runs in `O((d n)^{c n})` time (in fact `≤ (d n)^{0.95 n}` instructions eventually);
3. Uses logarithmic word width `w = O(n log(d n)) = O(log((d n)^{c n}))`.

This directly refutes the literal claim of `th:main` that Model RB cannot be solved in `O(d^{c n})`
time for any constant `0 < c < 1`. -/
theorem refute_theorem_main (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    ¬ (∀ c : ℝ, 0 < c → c < 1 →
      ¬ (∀ n, UniformDecidableInTime .standard
            { I : RBInstance n (d n) 2 (m n) | I.IsSatisfiable }
            (fun _ I => I.toBinaryCSP.encode)
            (fun I _ => williamsTime I.toBinaryCSP)
            (fun I w => williamsWidth I.toBinaryCSP ≤ w)) ∨
        ¬ (∀ᶠ n : ℕ in atTop, ∀ I : RBInstance n (d n) 2 (m n),
            ((williamsTime I.toBinaryCSP : ℕ) : ℝ) ≤ (d n : ℝ) ^ (c * (n : ℝ)) ∧
            williamsWidth I.toBinaryCSP ≤ 10 * n * (Nat.clog 2 (d n) + 1))) := by
  intro hclaim
  rcases hclaim (95 / 100) (by norm_num) (by norm_num) with hno_dec | hno_time
  · exact hno_dec (fun n => uniformDecidableInTime_modelRB_binary n (d n) (m n))
  · refine hno_time ?_
    filter_upwards [williamsTime_modelRB_subexp P hd_ge ht_pos ht_lt hp_lim hE_lim,
      williamsWidth_modelRB_log P hd_ge ht_pos ht_lt hp_lim hE_lim] with n ht hw I
    exact ⟨ht I, hw I⟩

/-! ### Case-2 Refutation of Lemma 3.1 (`lm:subproblem`, Non-Adaptive Subproblem Claim) -/

/-- Domain relabeling of a binary constraint by a permutation `π : Equiv.Perm (Fin d)`. -/
def RBConstraint.relabelDomain {n d : ℕ} (π : Equiv.Perm (Fin d))
    (c : RBConstraint n d 2) : RBConstraint n d 2 where
  scope := c.scope
  permitted := c.permitted.image fun f => π ∘ f

/-- Variable relabeling of a binary constraint by a permutation `e : Equiv.Perm (Fin n)`. -/
def RBConstraint.relabelVar {n d : ℕ} (e : Equiv.Perm (Fin n))
    (c : RBConstraint n d 2) : RBConstraint n d 2 where
  scope := c.scope.trans e.toEmbedding
  permitted := c.permitted

/-- Domain relabeling of a binary Model RB instance. -/
def RBInstance.relabelDomain {n d m : ℕ} (π : Equiv.Perm (Fin d))
    (I : RBInstance n d 2 m) : RBInstance n d 2 m where
  constraints := fun i => (I.constraints i).relabelDomain π

/-- Variable relabeling of a binary Model RB instance. -/
def RBInstance.relabelVar {n d m : ℕ} (e : Equiv.Perm (Fin n))
    (I : RBInstance n d 2 m) : RBInstance n d 2 m where
  constraints := fun i => (I.constraints i).relabelVar e

/-- Subproblem satisfiability predicate: `I` has a solution assigning `σ x = u`. -/
def RBInstance.IsSatisfiableAt {n d m : ℕ} (I : RBInstance n d 2 m) (x : Fin n)
    (u : Fin d) : Prop :=
  ∃ σ : Fin n → Fin d, I.IsSolution σ ∧ σ x = u

private theorem RBConstraint.relabelDomain_satisfies_iff {n d : ℕ} (π : Equiv.Perm (Fin d))
    (c : RBConstraint n d 2) (σ : Fin n → Fin d) :
    (c.relabelDomain π).Satisfies σ ↔ c.Satisfies (π.symm ∘ σ) := by
  simp only [RBConstraint.satisfies_iff, RBConstraint.relabelDomain, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, hfeq⟩
    have hcomp : (π.symm ∘ σ) ∘ c.scope = f := by
      funext j
      have hj := congrFun hfeq j
      simp only [Function.comp_apply] at hj ⊢
      rw [← hj, Equiv.symm_apply_apply]
    rwa [hcomp]
  · intro h
    refine ⟨fun j => (π.symm ∘ σ) (c.scope j), h, ?_⟩
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]

private theorem RBConstraint.relabelDomain_isRegular {n d deg : ℕ} (π : Equiv.Perm (Fin d))
    (c : RBConstraint n d 2) (hc : c.IsRegular deg) :
    (c.relabelDomain π).IsRegular deg := by
  refine ⟨fun u => ?_, fun v => ?_⟩
  · have hbij : (Finset.univ.filter fun v : Fin d => ![u, v] ∈ (c.relabelDomain π).permitted).card =
        (Finset.univ.filter fun v : Fin d => ![π.symm u, v] ∈ c.permitted).card :=
      Finset.card_bij (fun v _ => π.symm v)
        (fun v hv => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBConstraint.relabelDomain,
            Finset.mem_image] at hv ⊢
          obtain ⟨f, hf, hfeq⟩ := hv
          have h0 : f 0 = π.symm u := by
            have := congrFun hfeq 0; simp only [Function.comp_apply, Matrix.cons_val_zero] at this
            rw [← this, Equiv.symm_apply_apply]
          have h1 : f 1 = π.symm v := by
            have := congrFun hfeq 1
            simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
            rw [← this, Equiv.symm_apply_apply]
          have hfe : f = ![π.symm u, π.symm v] := by
            funext j; fin_cases j <;> simp [h0, h1]
          rwa [← hfe])
        (fun _ _ _ _ heq => π.symm.injective heq)
        (fun v hv => ⟨π v, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBConstraint.relabelDomain,
            Finset.mem_image] at hv ⊢
          refine ⟨![π.symm u, v], hv, ?_⟩
          funext j; fin_cases j <;> simp, by simp⟩)
    rw [hbij]; exact hc.1 (π.symm u)
  · have hbij : (Finset.univ.filter fun u : Fin d => ![u, v] ∈ (c.relabelDomain π).permitted).card =
        (Finset.univ.filter fun u : Fin d => ![u, π.symm v] ∈ c.permitted).card :=
      Finset.card_bij (fun u _ => π.symm u)
        (fun u hu => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBConstraint.relabelDomain,
            Finset.mem_image] at hu ⊢
          obtain ⟨f, hf, hfeq⟩ := hu
          have h0 : f 0 = π.symm u := by
            have := congrFun hfeq 0; simp only [Function.comp_apply, Matrix.cons_val_zero] at this
            rw [← this, Equiv.symm_apply_apply]
          have h1 : f 1 = π.symm v := by
            have := congrFun hfeq 1
            simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero] at this
            rw [← this, Equiv.symm_apply_apply]
          have hfe : f = ![π.symm u, π.symm v] := by
            funext j; fin_cases j <;> simp [h0, h1]
          rwa [← hfe])
        (fun _ _ _ _ heq => π.symm.injective heq)
        (fun u hu => ⟨π u, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBConstraint.relabelDomain,
            Finset.mem_image] at hu ⊢
          refine ⟨![u, π.symm v], hu, ?_⟩
          funext j; fin_cases j <;> simp, by simp⟩)
    rw [hbij]; exact hc.2 (π.symm v)

private theorem RBConstraint.relabelDomain_card {n d : ℕ} (π : Equiv.Perm (Fin d))
    (c : RBConstraint n d 2) :
    (c.relabelDomain π).permitted.card = c.permitted.card :=
  Finset.card_image_of_injective _ fun _ _ h => by
    funext j; exact π.injective (congrFun h j)

private theorem RBInstance.relabelDomain_solCount {n d m : ℕ} (π : Equiv.Perm (Fin d))
    (I : RBInstance n d 2 m) :
    (I.relabelDomain π).solCount = I.solCount := by
  classical
  simp only [RBInstance.solCount_eq_card]
  refine Finset.card_bij (fun σ _ => π.symm ∘ σ)
    (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBInstance.isSolution_iff] at hσ ⊢
      intro i
      exact ((I.constraints i).relabelDomain_satisfies_iff π σ).mp (hσ i))
    (fun σ₁ _ σ₂ _ heq => by
      funext j
      have := congrFun heq j
      exact π.symm.injective this)
    (fun σ hσ => ⟨π ∘ σ, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBInstance.isSolution_iff] at hσ ⊢
      intro i
      change ((I.constraints i).relabelDomain π).Satisfies (π ∘ σ)
      rw [(I.constraints i).relabelDomain_satisfies_iff π (π ∘ σ)]
      have hcomp : π.symm ∘ (π ∘ σ) = σ := by funext j; simp
      rw [hcomp]; exact hσ i, by funext j; simp⟩)

private theorem RBInstance.relabelVar_solCount {n d m : ℕ} (e : Equiv.Perm (Fin n))
    (I : RBInstance n d 2 m) :
    (I.relabelVar e).solCount = I.solCount := by
  classical
  simp only [RBInstance.solCount_eq_card]
  refine Finset.card_bij (fun σ _ => σ ∘ e)
    (fun σ hσ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBInstance.isSolution_iff,
        RBConstraint.satisfies_iff, RBInstance.relabelVar, RBConstraint.relabelVar] at hσ ⊢
      exact hσ)
    (fun σ₁ _ σ₂ _ heq => by
      funext j
      have := congrFun heq (e.symm j)
      simpa using this)
    (fun σ hσ => ⟨σ ∘ e.symm, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RBInstance.isSolution_iff,
        RBConstraint.satisfies_iff, RBInstance.relabelVar, RBConstraint.relabelVar] at hσ ⊢
      intro i
      have heq : (σ ∘ e.symm) ∘ (e ∘ (I.constraints i).scope) = σ ∘ (I.constraints i).scope := by
        funext j; simp
      simpa only [Function.Embedding.coe_trans, Equiv.coe_toEmbedding, heq] using hσ i,
      by funext j; simp⟩)

private theorem RBConstraint.swapDomain1_relabelDomain {n d : ℕ} (π : Equiv.Perm (Fin d))
    (u₁ u₂ : Fin d) (c : RBConstraint n d 2) :
    (c.relabelDomain π).swapDomain1 (π u₁) (π u₂) =
      (c.swapDomain1 u₁ u₂).relabelDomain π := by
  apply RBConstraint.ext
  · simp [RBConstraint.swapDomain1_scope, RBConstraint.relabelDomain]
  · ext f
    simp only [RBConstraint.swapDomain1_permitted, RBConstraint.relabelDomain, Finset.mem_map,
      Finset.mem_image, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨swapFirstCoord u₁ u₂ g, ⟨g, hg, rfl⟩, ?_⟩
      funext j; fin_cases j
      · change π (swapFirstCoord u₁ u₂ g 0) = swapFirstCoord (π u₁) (π u₂) (π ∘ g) 0
        simp only [swapFirstCoord_apply_zero, Function.comp_apply]
        by_cases h1 : g 0 = u₁
        · simp [h1]
        · by_cases h2 : g 0 = u₂
          · simp [h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (π.injective.ne h1) (π.injective.ne h2)]
      · simp [Function.comp_apply, swapFirstCoord_apply_one]
    · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
      refine ⟨π ∘ h, ⟨h, hh, rfl⟩, ?_⟩
      funext j; fin_cases j
      · change swapFirstCoord (π u₁) (π u₂) (π ∘ h) 0 = π (swapFirstCoord u₁ u₂ h 0)
        simp only [swapFirstCoord_apply_zero, Function.comp_apply]
        by_cases h1 : h 0 = u₁
        · simp [h1]
        · by_cases h2 : h 0 = u₂
          · simp [h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
              Equiv.swap_apply_of_ne_of_ne (π.injective.ne h1) (π.injective.ne h2)]
      · simp [Function.comp_apply, swapFirstCoord_apply_one]

/-- **Non-Adaptive Subproblem Indistinguishability** (for any variable `x` and any query set `D̃`
omitting at least two domain values): for every `n ≥ 2`, `h ≥ 2` (`d = 2h ≥ 4`), `m ≥ 2n - 1`,
every variable `x : Fin n`, and every `D̃ : Finset (Fin (2 * h))` with `D̃.card + 2 ≤ 2 * h`,
there exist `h`-regular binary Model RB instances `I_sat` (with unique solution) and `I_unsat`
(unsatisfiable), linked by `applySymmetryMapping i₀ a b` (`a, b ∉ D̃`), whose restrictions to every
`u ∈ D̃` are constraint-by-constraint identical. -/
theorem exists_indistinguishable_on_subproblems {n h m : ℕ} (hn : 2 ≤ n) (hh : 2 ≤ h)
    (hm : 2 * n - 1 ≤ m) (x : Fin n) (Dtilde : Finset (Fin (2 * h)))
    (hD : Dtilde.card + 2 ≤ 2 * h) :
    ∃ (I_sat I_unsat : RBInstance n (2 * h) 2 m) (i₀ : Fin m) (a b : Fin (2 * h)),
      (∀ j : Fin m, (I_sat.constraints j).IsRegular h ∧
        (I_sat.constraints j).permitted.card = 2 * h ^ 2) ∧
      (∀ j : Fin m, (I_unsat.constraints j).IsRegular h ∧
        (I_unsat.constraints j).permitted.card = 2 * h ^ 2) ∧
      I_sat.solCount = 1 ∧
      ¬I_unsat.IsSatisfiable ∧
      a ∉ Dtilde ∧ b ∉ Dtilde ∧ a ≠ b ∧
      I_unsat = I_sat.applySymmetryMapping i₀ a b ∧
      (∀ u ∈ Dtilde, ∀ j : Fin m, ∀ σ : Fin n → Fin (2 * h), σ x = u →
        ((I_sat.constraints j).Satisfies σ ↔ (I_unsat.constraints j).Satisfies σ)) ∧
      (∀ u ∈ Dtilde, I_sat.IsSatisfiableAt x u ↔ I_unsat.IsSatisfiableAt x u) := by
  have hcompl : 2 ≤ (Finset.univ \ Dtilde).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ Dtilde).card)
  have ha_not : a ∉ Dtilde := (Finset.mem_sdiff.mp ha).2
  have hb_not : b ∉ Dtilde := (Finset.mem_sdiff.mp hb).2
  obtain ⟨ℐ, i₀, u₁, u₂, _, _, hreg, hfix, _, ⟨I₀, hI₀_mem, hI₀_sol, hI₀_pair, hI₀_unsat⟩, _⟩ :=
    theorem_indistinguishable hn hh hm
  have hu12 : u₁ ≠ u₂ := hI₀_pair.1
  let s1 : Equiv.Perm (Fin (2 * h)) := Equiv.swap u₁ a
  let π : Equiv.Perm (Fin (2 * h)) := s1.trans (Equiv.swap (s1 u₂) b)
  have hπ1 : π u₁ = a := by
    have hs1_u1 : s1 u₁ = a := Equiv.swap_apply_left u₁ a
    have hne : s1 u₂ ≠ a := by
      intro heq
      exact hu12 (s1.injective (hs1_u1.trans heq.symm))
    have hne2 : a ≠ b := hab
    simp only [π, Equiv.trans_apply, hs1_u1]
    exact Equiv.swap_apply_of_ne_of_ne hne.symm hne2
  have hπ2 : π u₂ = b := by
    simp only [π, Equiv.trans_apply, Equiv.swap_apply_left]
  -- Map `(I₀.constraints i₀).scope 0` to `x` by a variable permutation `e`
  let x₀ : Fin n := (I₀.constraints i₀).scope 0
  let e : Equiv.Perm (Fin n) := Equiv.swap x₀ x
  let I_sat : RBInstance n (2 * h) 2 m := (I₀.relabelDomain π).relabelVar e
  let I_unsat : RBInstance n (2 * h) 2 m := I_sat.applySymmetryMapping i₀ a b
  have hunsat_eq : I_unsat = ((I₀.applySymmetryMapping i₀ u₁ u₂).relabelDomain π).relabelVar e := by
    apply RBInstance.ext; funext j
    simp only [I_unsat, I_sat, RBInstance.applySymmetryMapping_constraints, RBInstance.relabelVar,
      RBInstance.relabelDomain]
    by_cases hj : j = i₀
    · subst hj
      simp only [↓reduceIte, ← hπ1, ← hπ2]
      apply RBConstraint.ext
      · simp [RBConstraint.relabelVar, RBConstraint.swapDomain1_scope, RBConstraint.relabelDomain]
      · simpa only [RBConstraint.swapDomain1_permitted, RBConstraint.relabelVar] using
          congrArg RBConstraint.permitted ((I₀.constraints j).swapDomain1_relabelDomain π u₁ u₂)
    · simp [hj]
  refine ⟨I_sat, I_unsat, i₀, a, b, ?_, ?_, ?_, ?_, ha_not, hb_not, hab, rfl, ?_, ?_⟩
  · intro j
    have ⟨hr, hc⟩ := hreg I₀ hI₀_mem j
    exact ⟨(I₀.constraints j).relabelDomain_isRegular π hr,
      by dsimp only [I_sat, RBInstance.relabelVar, RBInstance.relabelDomain,
        RBConstraint.relabelVar]; rw [RBConstraint.relabelDomain_card, hc]⟩
  · intro j
    rw [hunsat_eq]
    have ⟨hr, hc⟩ := hreg _ (hfix I₀ hI₀_mem) j
    exact ⟨((I₀.applySymmetryMapping i₀ u₁ u₂).constraints j).relabelDomain_isRegular π hr,
      by dsimp only [RBInstance.relabelVar, RBInstance.relabelDomain, RBConstraint.relabelVar]
         rw [RBConstraint.relabelDomain_card, hc]⟩
  · simp only [I_sat, RBInstance.relabelVar_solCount, RBInstance.relabelDomain_solCount, hI₀_sol]
  · rw [hunsat_eq, RBInstance.isSatisfiable_iff_solCount_pos,
      RBInstance.relabelVar_solCount, RBInstance.relabelDomain_solCount,
      ← RBInstance.isSatisfiable_iff_solCount_pos]
    exact hI₀_unsat
  · intro u hu j σ hσx
    by_cases hj : j = i₀
    · subst hj
      simp only [I_unsat, RBInstance.applySymmetryMapping_constraints, ↓reduceIte,
        RBConstraint.satisfies_iff, RBConstraint.swapDomain1_scope,
        RBConstraint.swapDomain1_permitted, Finset.mem_map, Equiv.coe_toEmbedding]
      have hscope0 : (I_sat.constraints j).scope 0 = x := by
        simp [I_sat, RBInstance.relabelVar, RBConstraint.relabelVar, RBInstance.relabelDomain,
          RBConstraint.relabelDomain, e, x₀]
      have hσ0 : σ ((I_sat.constraints j).scope 0) = u := by rw [hscope0]; exact hσx
      have hua : u ≠ a := fun h => ha_not (h ▸ hu)
      have hub : u ≠ b := fun h => hb_not (h ▸ hu)
      constructor
      · intro hsat
        refine ⟨_, hsat, ?_⟩
        funext r; fin_cases r
        · change swapFirstCoord a b (σ ∘ (I_sat.constraints j).scope) 0 =
            σ ((I_sat.constraints j).scope 0)
          simp only [swapFirstCoord_apply_zero, Function.comp_apply, hσ0]
          exact Equiv.swap_apply_of_ne_of_ne hua hub
        · simp [swapFirstCoord_apply_one]
      · rintro ⟨f, hf, hfeq⟩
        have hfe : f = σ ∘ (I_sat.constraints j).scope := by
          funext r; fin_cases r
          · change f 0 = σ ((I_sat.constraints j).scope 0)
            have h0 := congrFun hfeq 0
            simp only [swapFirstCoord_apply_zero, Function.comp_apply, hσ0] at h0 ⊢
            by_cases hfa : f 0 = a
            · exfalso; rw [hfa, Equiv.swap_apply_left] at h0; exact hub h0.symm
            · by_cases hfb : f 0 = b
              · exfalso; rw [hfb, Equiv.swap_apply_right] at h0; exact hua h0.symm
              · rw [Equiv.swap_apply_of_ne_of_ne hfa hfb] at h0; exact h0
          · have h1 := congrFun hfeq 1
            simpa [swapFirstCoord_apply_one] using h1
        rwa [← hfe]
    · simp [I_unsat, RBInstance.applySymmetryMapping_constraints, hj]
  · intro u hu
    constructor
    · rintro ⟨σ, hsol, hσx⟩
      exact ⟨σ, fun j => by
        by_cases hj : j = i₀
        · subst hj
          have hscope0 : (I_sat.constraints j).scope 0 = x := by
            simp [I_sat, RBInstance.relabelVar, RBConstraint.relabelVar, RBInstance.relabelDomain,
              RBConstraint.relabelDomain, e, x₀]
          have hσ0 : σ ((I_sat.constraints j).scope 0) = u := by rw [hscope0]; exact hσx
          have hua : u ≠ a := fun h => ha_not (h ▸ hu)
          have hub : u ≠ b := fun h => hb_not (h ▸ hu)
          simp only [I_unsat, RBInstance.applySymmetryMapping_constraints, ↓reduceIte,
            RBConstraint.satisfies_iff, RBConstraint.swapDomain1_scope,
            RBConstraint.swapDomain1_permitted, Finset.mem_map, Equiv.coe_toEmbedding]
          refine ⟨_, hsol j, ?_⟩
          funext r; fin_cases r
          · change swapFirstCoord a b (σ ∘ (I_sat.constraints j).scope) 0 =
              σ ((I_sat.constraints j).scope 0)
            simp only [swapFirstCoord_apply_zero, Function.comp_apply, hσ0]
            exact Equiv.swap_apply_of_ne_of_ne hua hub
          · simp [swapFirstCoord_apply_one]
        · simpa [I_unsat, RBInstance.applySymmetryMapping_constraints, hj] using hsol j, hσx⟩
    · rintro ⟨σ, hsol, _⟩
      have hunsat : ¬I_unsat.IsSatisfiable := by
        rw [hunsat_eq, RBInstance.isSatisfiable_iff_solCount_pos,
          RBInstance.relabelVar_solCount, RBInstance.relabelDomain_solCount,
          ← RBInstance.isSatisfiable_iff_solCount_pos]
        exact hI₀_unsat
      exact absurd ⟨σ, hsol⟩ hunsat

/-- **Refutation of Lemma 3.1 (`lm:subproblem`, `Hard-examples-exist.tex:271-279, 288-293`)**:
Under all standing Section 2 hypotheses (`ModelRBParams` and any critical-density sequence
`(d, m, t)`), `O(d^{0.95 n})`-time uniform WordRAM decidability of binary Model RB holds
simultaneously with non-adaptive subproblem indistinguishability for every variable `x` and every
domain subset `D̃` with `D̃.card + 2 ≤ d n` (in particular every `O((d n)^c)` subset for large `n`).
Thus subexponential `O(d^{c n})` solvability does NOT imply that `O(d^c)` non-adaptive
`(n - 1)`-variable subproblems suffice to decide satisfiability. -/
theorem refute_lemma_subproblem_nonadaptive (P : ModelRBParams) {d m t : ℕ → ℕ}
    (hd_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ))
    (ht_pos : ∀ᶠ n : ℕ in atTop, 0 < t n)
    (ht_lt : ∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k)
    (hp_lim : Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p))
    (hE_lim : Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
      atTop (𝓝 (1 / 2))) :
    (∀ n, UniformDecidableInTime .standard
      { I : RBInstance n (d n) 2 (m n) | I.IsSatisfiable }
      (fun _ I => I.toBinaryCSP.encode)
      (fun I _ => williamsTime I.toBinaryCSP)
      (fun I w => williamsWidth I.toBinaryCSP ≤ w)) ∧
    (∀ᶠ n : ℕ in atTop, ∀ I : RBInstance n (d n) 2 (m n),
      ((williamsTime I.toBinaryCSP : ℕ) : ℝ) ≤ (d n : ℝ) ^ ((95 / 100 : ℝ) * (n : ℝ)) ∧
      williamsWidth I.toBinaryCSP ≤ 10 * n * (Nat.clog 2 (d n) + 1)) ∧
    (∀ {n h : ℕ}, 2 ≤ n → 2 ≤ h → 2 * n - 1 ≤ m n → d n = 2 * h →
      ∀ (x : Fin n) (Dtilde : Finset (Fin (d n))), Dtilde.card + 2 ≤ d n →
        ∃ (I_sat I_unsat : RBInstance n (d n) 2 (m n)),
          I_sat.IsSatisfiable ∧ ¬I_unsat.IsSatisfiable ∧
          ∀ u ∈ Dtilde, ∀ j : Fin (m n), ∀ σ : Fin n → Fin (d n), σ x = u →
            ((I_sat.constraints j).Satisfies σ ↔ (I_unsat.constraints j).Satisfies σ)) := by
  refine ⟨fun n => uniformDecidableInTime_modelRB_binary n (d n) (m n), ?_, ?_⟩
  · filter_upwards [williamsTime_modelRB_subexp P hd_ge ht_pos ht_lt hp_lim hE_lim,
      williamsWidth_modelRB_log P hd_ge ht_pos ht_lt hp_lim hE_lim] with n ht hw I
    exact ⟨ht I, hw I⟩
  · intro n h hn hh hm hd
    rw [hd]
    intro x Dtilde hD
    obtain ⟨I_sat, I_unsat, _, _, _, _, _, hsol, hunsat, _, _, _, _, hsame, _⟩ :=
      exists_indistinguishable_on_subproblems hn hh hm x Dtilde hD
    exact ⟨I_sat, I_unsat, I_sat.isSatisfiable_iff_solCount_pos.mpr (by omega), hunsat, hsame⟩

/-! ### Unconditional Joint Non-Vacuity Witness for Binary Model RB Standing Hypotheses -/

/-- Unconditional joint non-vacuity witness showing that all standing hypotheses of
`refute_theorem_main` and `refute_lemma_subproblem_nonadaptive` (`P : ModelRBParams` with `P.k = 2`
together with a critical-density integer sequence `(d, m, t)`) are jointly inhabited. -/
theorem modelRB_binary_standing_nonvacuous :
    ∃ (P : ModelRBParams) (d m t : ℕ → ℕ),
      P.k = 2 ∧
      (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ P.α ≤ (d n : ℝ)) ∧
      (∀ᶠ n : ℕ in atTop, 0 < t n) ∧
      (∀ᶠ n : ℕ in atTop, t n < (d n) ^ P.k) ∧
      Tendsto (fun n => 1 - (t n : ℝ) / ((d n : ℝ) ^ P.k)) atTop (𝓝 P.p) ∧
      (∀ᶠ n : ℕ in atTop, (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n) ≤ 1 / 2) ∧
      Tendsto (fun n => (d n : ℝ) ^ n * ((t n : ℝ) / ((d n : ℝ) ^ P.k)) ^ (m n))
        atTop (𝓝 (1 / 2)) := by
  obtain ⟨P, hPk, _, _⟩ := modelRBParams_nonvacuous
  obtain ⟨d, m, t, hd, ht0, htl, hp, hEl, hElim⟩ := exists_critical_seq P
  exact ⟨P, d, m, t, hPk, hd, ht0, htl, hp, hEl, hElim⟩

end Papers.arxiv_2302_09512
