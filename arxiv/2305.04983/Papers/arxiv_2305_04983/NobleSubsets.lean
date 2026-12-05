module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Srikanth Srinivasan,
   Madhu Sudan, "Low-Degree Testing Over Grids", arXiv:2305.04983,
   https://arxiv.org/abs/2305.04983. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2305_04983.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical Small-Set Expansion and Noble Subsets (`arXiv:2305.04983`, Sections 6 & 3.1.2)

This module formalizes Section 6 (*Small-set expansion for spherical noise*), finite-dimensional
linear duality over arbitrary fields, and Section 3.1.2 (*Existence of $U$*, Claims 3.6 and 3.5) of
Prashanth Amireddy, Srikanth Srinivasan, and Madhu Sudan, *"Low-Degree Testing Over Grids"*
(`arXiv:2305.04983`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Section 6**: Lemma 6.3 (`lemma_6_3_fourier_bern`), Theorem 6.4 (`theorem_6_4_small_set_3`),
  the Boolean-cube $s = 2$ remark (`remark_6_5_small_set_2`), and the unified $s \ge 2$ bound
  (`spherical_small_set_expansion_unified`).
- **Claims 3.6 & 3.5 (`clm:noble-0`, `clm:noble`)**: formal $d = 0, w = 0$ boundary counterexamples
  (`claim_3_6_counterexample_d_zero`, `claim_3_5_counterexample_d_zero`,
  `claim_3_5_counterexample_nonvacuous`) together with sharp repaired theorems (`claim_3_6_noble_0`,
  `claim_3_5_noble`) using $d_+ = \max(d, 1)$ per footnote 4 of Section 3 (`main.tex` L384).
-/

public section

noncomputable section

open Finset Function PaperLib PaperLib.Coding PaperLib.FourierAnalysis
open PaperLib.ProbabilityTheory PaperLib.QueryComplexity
open scoped BigOperators

namespace Papers.arxiv_2305_04983

/-! ### 1. Section 6: Small-Set Expansion for Bernoulli and Spherical Noise -/

/-- **Lemma 6.3 (`lem:fourier-bern`, Small-set expansion for Bernoulli noise, Section 6 L1244)**:
for `s ≥ 2`, `A ⊆ (Fin n → ZMod s)` of density `δ = |A| / s^n`, `q ≥ 2`, and
`0 ≤ ρ ≤ (1 / (q - 1)) * (1 / s) ^ (1 - 2 / q)`, the Bernoulli-noise set correlation satisfies
`bernoulliNoiseCorr ρ (1_A) ≤ δ ^ (2 - 2 / q)`. -/
theorem lemma_6_3_fourier_bern {s n : ℕ} [NeZero s] (hs : 2 ≤ s)
    {q ρ : ℝ} (hq : 2 ≤ q) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (1 / (q - 1)) * (1 / (s : ℝ)) ^ (1 - 2 / q))
    (A : Finset (Fin n → ZMod s)) :
    bernoulliNoiseCorr ρ (fun x ↦ if x ∈ A then 1 else 0) ≤
      ((A.card : ℝ) / ((s : ℝ) ^ n)) ^ (2 - 2 / q) :=
  bernoulli_small_set_expansion hs hq hρ0 hρ A

/-- **Theorem 6.4 (`thm:small-set-3`, Small-set expansion for spherical noise, Section 6 L1256)**:
for `s ≥ 3`, `1 ≤ w ≤ n` with `1 / 32 ≤ (w : ℝ) / n`, and `A ⊆ (Fin n → ZMod s)` of density
`δ = |A| / s^n`, `sphericalSetCorr w A ≤ 2 * δ ^ (1 + 1 / (2 ^ 14 * log₂ s))`. -/
theorem theorem_6_4_small_set_3 {s n w : ℕ} [NeZero s] (hs : 3 ≤ s)
    (hw_pos : 1 ≤ w) (hw_le : w ≤ n) (hν : (1 / 32 : ℝ) ≤ (w : ℝ) / n)
    (A : Finset (Fin n → ZMod s)) :
    sphericalSetCorr w A ≤
      2 * ((A.card : ℝ) / ((s : ℝ) ^ n)) ^
        (1 + 1 / (16384 * Real.logb 2 (s : ℝ))) :=
  spherical_small_set_expansion_ge_three hs hw_pos hw_le hν A

/-- **Remark after Theorem 6.4 (Boolean-cube `s = 2` spherical small-set expansion, L1266)**:
for `1 / 32 ≤ (w : ℝ) / n ≤ 31 / 32` and `A ⊆ (Fin n → ZMod 2)` of density `δ = |A| / 2^n`,
`sphericalSetCorr w A ≤ 2 * δ ^ (1 + 1 / 2 ^ 21)`. -/
theorem remark_6_5_small_set_2 {n w : ℕ}
    (hw_lo : (1 / 32 : ℝ) ≤ (w : ℝ) / n) (hw_hi : (w : ℝ) / n ≤ 31 / 32)
    (A : Finset (Fin n → ZMod 2)) :
    sphericalSetCorr w A ≤
      2 * ((A.card : ℝ) / ((2 : ℝ) ^ n)) ^ (1 + (1 / (2097152 : ℝ))) :=
  spherical_small_set_expansion_two hw_lo hw_hi A

/-- Unified spherical small-set expansion exponent `λ(s) = 1 / (2^21 · log₂ s)` valid for all
`s ≥ 2`. -/
def sphericalLambda (s : ℕ) : ℝ :=
  1 / (2097152 * Real.logb 2 (s : ℝ))

/-- Explicit formula for `sphericalLambda s`. -/
theorem sphericalLambda_eq (s : ℕ) :
    sphericalLambda s = 1 / (2097152 * Real.logb 2 (s : ℝ)) := by
  unfold sphericalLambda; rfl

/-- `sphericalLambda s` is strictly positive for all `s ≥ 2`. -/
theorem sphericalLambda_pos {s : ℕ} (hs : 2 ≤ s) : 0 < sphericalLambda s := by
  unfold sphericalLambda
  have hs_gt1 : (1 : ℝ) < (s : ℝ) := by
    have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    linarith
  have hlog : 0 < Real.logb 2 (s : ℝ) := Real.logb_pos (by norm_num) hs_gt1
  positivity

/-- Unified spherical small-set expansion for all `s ≥ 2` and `w / n ∈ [1 / 32, 31 / 32]`. -/
theorem spherical_small_set_expansion_unified {s n w : ℕ} [NeZero s] (hs : 2 ≤ s)
    (hw_lo : (1 / 32 : ℝ) ≤ (w : ℝ) / n) (hw_hi : (w : ℝ) / n ≤ 31 / 32)
    (A : Finset (Fin n → ZMod s)) :
    sphericalSetCorr w A ≤
      2 * ((A.card : ℝ) / ((s : ℝ) ^ n)) ^ (1 + sphericalLambda s) := by
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hw_lo; linarith
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hw_le : w ≤ n := by
    have h := (div_le_iff₀ hn_r).mp (hw_hi.trans (by norm_num : (31 / 32 : ℝ) ≤ 1))
    exact_mod_cast (show (w : ℝ) ≤ (n : ℝ) by linarith)
  have hw_pos : 1 ≤ w := by
    have h := (le_div_iff₀ hn_r).mp hw_lo
    by_contra h0
    have hw0 : w = 0 := by omega
    subst hw0; simp at h; linarith
  rcases eq_or_lt_of_le hs with rfl | hs3
  · have h2 := spherical_small_set_expansion_two hw_lo hw_hi A
    have hlam2 : sphericalLambda 2 = 1 / 2097152 := by
      unfold sphericalLambda
      push_cast
      rw [Real.logb_self_eq_one (by norm_num), mul_one]
    rwa [hlam2]
  · have h3 := spherical_small_set_expansion_ge_three hs3 hw_pos hw_le hw_lo A
    let δ : ℝ := (A.card : ℝ) / ((s : ℝ) ^ n)
    by_cases hA : A = ∅
    · subst hA
      have hexp1 : (0 : ℝ) < 1 + 1 / (16384 * Real.logb 2 (s : ℝ)) := by
        have hlog : 0 < Real.logb 2 (s : ℝ) :=
          Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
        positivity
      have hexp2 : (0 : ℝ) < 1 + sphericalLambda s := by
        linarith [sphericalLambda_pos hs]
      rw [Finset.card_empty, Nat.cast_zero, zero_div] at h3
      dsimp only at h3
      rw [Real.zero_rpow hexp1.ne', mul_zero] at h3
      rw [Finset.card_empty, Nat.cast_zero, zero_div, Real.zero_rpow hexp2.ne', mul_zero]
      exact h3
    · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      have : NeZero s := ⟨by omega⟩
      have hδ_pos : 0 < δ := by
        dsimp [δ]
        have hpos : 0 < A.card := Finset.card_pos.mpr ⟨x₀, hx₀⟩
        positivity
      have hδ_le1 : δ ≤ 1 := by
        dsimp [δ]
        rw [div_le_one (by positivity)]
        have hle : A.card ≤ Fintype.card (Fin n → ZMod s) := Finset.card_le_univ A
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
        exact_mod_cast hle
      have hexp_le : 1 + sphericalLambda s ≤ 1 + 1 / (16384 * Real.logb 2 (s : ℝ)) := by
        unfold sphericalLambda
        have hlog : 0 < Real.logb 2 (s : ℝ) :=
          Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < s))
        gcongr
        norm_num
      exact h3.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1 hexp_le) (by norm_num))

/-! ### 2. Dual Separating Functional Over Arbitrary Fields -/

/-- Elementary finite-dimensional duality / Farkas lemma over any field `F`: if `η : Fin w → F`
does not lie in the `F`-linear span of `{v i : i : α}`, there exists a linear functional
`η' : Fin w → F` vanishing on every `v i` with `∑ col, η' col * η col = 1`. -/
theorem exists_dual_separating_of_not_in_span {F : Type*} [Field F] :
    ∀ (w : ℕ) {α : Type*} [Fintype α]
      (v : α → Fin w → F) (η : Fin w → F),
      (∀ c : α → F, η ≠ ∑ i : α, c i • v i) →
      ∃ η' : Fin w → F,
        (∀ i : α, ∑ col : Fin w, η' col * v i col = 0) ∧
        ∑ col : Fin w, η' col * η col = 1
  | 0, _, _, _, _, hnot => by
      exfalso
      refine hnot (fun _ ↦ 0) ?_
      ext col
      exact Fin.elim0 col
  | w + 1, α, _, v, η, hnot => by
      classical
      by_cases hall0 : ∀ i : α, v i 0 = 0
      · by_cases hη0 : η 0 = 0
        · let v' : α → Fin w → F := fun i r ↦ v i r.succ
          let η_tail : Fin w → F := fun r ↦ η r.succ
          have hnot' : ∀ c : α → F, η_tail ≠ ∑ i : α, c i • v' i := by
            intro c hc
            refine hnot c ?_
            ext col
            refine Fin.cases ?_ (fun r ↦ ?_) col
            · simp [hη0, Finset.sum_apply, hall0]
            · simpa [η_tail, v', Finset.sum_apply] using congrFun hc r
          obtain ⟨η'_tail, hv0, hη1⟩ := exists_dual_separating_of_not_in_span w v' η_tail hnot'
          refine ⟨Fin.cons 0 η'_tail, fun i ↦ ?_, ?_⟩
          · rw [Fin.sum_univ_succ]; simp [v', hv0 i]
          · rw [Fin.sum_univ_succ]; simp [η_tail, hη1]
        · refine ⟨Fin.cons (η 0)⁻¹ 0, fun i ↦ ?_, ?_⟩
          · rw [Fin.sum_univ_succ]; simp [hall0 i]
          · rw [Fin.sum_univ_succ]; simp [inv_mul_cancel₀ hη0]
      · push Not at hall0
        obtain ⟨i₀, hi₀⟩ := hall0
        let v' : α → Fin w → F := fun i r ↦ v i r.succ - (v i 0 / v i₀ 0) * v i₀ r.succ
        let η_red : Fin w → F := fun r ↦ η r.succ - (η 0 / v i₀ 0) * v i₀ r.succ
        have hnot' : ∀ c : α → F, η_red ≠ ∑ i : α, c i • v' i := by
          intro c hc
          let c_adj : α → F := fun i ↦
            c i + if i = i₀ then (η 0 - ∑ j : α, c j * v j 0) / v i₀ 0 else 0
          refine hnot c_adj ?_
          ext col
          refine Fin.cases ?_ (fun r ↦ ?_) col
          · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_adj, add_mul, ite_mul,
              zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [div_mul_cancel₀ _ hi₀]
            ring
          · have hr := congrFun hc r
            simp only [η_red, v', Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hr
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c_adj, add_mul, ite_mul,
              zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            have hsum_sub :
                ∑ i : α, c i * (v i r.succ - v i 0 / v i₀ 0 * v i₀ r.succ) =
                  (∑ i : α, c i * v i r.succ) -
                    ((∑ i : α, c i * v i 0) / v i₀ 0) * v i₀ r.succ := by
              simp_rw [mul_sub, div_eq_mul_inv, Finset.sum_sub_distrib]
              congr 1
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hsum_sub] at hr
            have hsplit : ((η 0 - ∑ j : α, c j * v j 0) / v i₀ 0) * v i₀ r.succ =
                (η 0 / v i₀ 0) * v i₀ r.succ -
                  ((∑ j : α, c j * v j 0) / v i₀ 0) * v i₀ r.succ := by ring
            rw [hsplit]
            linear_combination hr
        obtain ⟨η'_tail, hv0, hη1⟩ := exists_dual_separating_of_not_in_span w v' η_red hnot'
        let η'_0 : F := -(∑ r : Fin w, η'_tail r * v i₀ r.succ) / v i₀ 0
        refine ⟨Fin.cons η'_0 η'_tail, fun i ↦ ?_, ?_⟩
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hrew : η'_0 * v i 0 + ∑ r : Fin w, η'_tail r * v i r.succ =
              ∑ r : Fin w, η'_tail r * v' i r := by
            dsimp [η'_0, v']
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            have hmul : (∑ r : Fin w, η'_tail r * (v i 0 / v i₀ 0 * v i₀ r.succ)) =
                (v i 0 / v i₀ 0) * ∑ r : Fin w, η'_tail r * v i₀ r.succ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hmul]
            ring
          rw [hrew, hv0 i]
        · rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hrew : η'_0 * η 0 + ∑ r : Fin w, η'_tail r * η r.succ =
              ∑ r : Fin w, η'_tail r * η_red r := by
            dsimp [η'_0, η_red]
            simp_rw [mul_sub]
            rw [Finset.sum_sub_distrib]
            have hmul : (∑ r : Fin w, η'_tail r * (η 0 / v i₀ 0 * v i₀ r.succ)) =
                (η 0 / v i₀ 0) * ∑ r : Fin w, η'_tail r * v i₀ r.succ := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hmul]
            ring
          rw [hrew, hη1]

/-! ### 3. Claims 3.6 & 3.5 (`clm:noble-0`, `clm:noble`): `d = 0` Boundary Analysis & Repairs -/

/-- **Boundary counterexample to unadjusted `d = 0, w = 0` in Claim 3.6 (`clm:noble-0`,
`main.tex` L603)**: when `d = 0` and `w = ⌈log₂(8 ψ s²) · 0⌉ = 0`, `U = {M z : z ∈ F_2^0} = {0}`
has cardinality `1`, so for any `χ : U → {±1}` and `I = ∅` (`|I| = 0 ≤ d`), the sum
`∑_{y ∈ U : ∀ i ∈ I, y i = 1} χ(y)` equals `χ(0) = ±1 ≠ 0`. -/
theorem claim_3_6_counterexample_d_zero (k : ℕ) (M : Fin k → Fin 0 → ZMod 2) :
    let U : Finset (Fin k → ZMod 2) :=
      Finset.univ.image (fun z : Fin 0 → ZMod 2 ↦ fun i ↦ ∑ col : Fin 0, M i col * z col)
    ¬ ∃ χ : (Fin k → ZMod 2) → ℤ,
      (∀ y ∈ U, χ y = 1 ∨ χ y = -1) ∧
      ∀ I : Finset (Fin k), I.card ≤ 0 →
        ∑ y ∈ U.filter (fun y ↦ ∀ i ∈ I, y i = 1), χ y = 0 := by
  intro U
  rintro ⟨χ, hχ_pm, hχ_zero⟩
  have hU_eq : U = {0} := by
    ext y
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      ext i; simp
    · rintro rfl
      exact ⟨Fin.elim0, by ext i; simp⟩
  have h0_mem : (0 : Fin k → ZMod 2) ∈ U := by rw [hU_eq]; simp
  have hsum := hχ_zero ∅ (Nat.le_refl 0)
  have hfilt : U.filter (fun y ↦ ∀ i ∈ (∅ : Finset (Fin k)), y i = 1) = {0} := by
    rw [hU_eq]; ext y; simp
  rw [hfilt, Finset.sum_singleton] at hsum
  rcases hχ_pm 0 h0_mem with h1 | hm1 <;> omega

/-- **Boundary counterexample to unadjusted `d = 0, w = 0` in Claim 3.5 (`clm:noble`,
`main.tex` L512)**: when `d = 0` and `w = 0`, any subset `U ⊆ (Fin k → ZMod s)` of cardinality
`2 ^ 0 = 1` fails the hitting property over any nontrivial abelian group `G`, since the constant
junta-degree-`0` functions `P ≡ 0` and `Q ≡ g₀` (`g₀ ≠ 0`) differ at the unique point of `U`. -/
theorem claim_3_5_counterexample_d_zero {s k : ℕ} {G : Type*} [AddCommGroup G] [DecidableEq G]
    (hG : ∃ g₀ : G, g₀ ≠ 0) (U : Finset (Fin k → ZMod s)) (hU : U.card = 2 ^ 0) :
    ∃ P Q : (Fin k → ZMod s) → G,
      IsJuntaDegreeLE 0 P ∧ IsJuntaDegreeLE 0 Q ∧
      (U.filter fun y ↦ P y ≠ Q y).card = 1 := by
  obtain ⟨g₀, hg₀⟩ := hG
  refine ⟨fun _ ↦ 0, fun _ ↦ g₀, HasJuntaDegreeLE.const 0 0, HasJuntaDegreeLE.const 0 g₀, ?_⟩
  have hfilt : U.filter (fun _ ↦ (0 : G) ≠ g₀) = U :=
    Finset.filter_true_of_mem fun _ _ ↦ hg₀.symm
  rw [hfilt, hU, pow_zero]

/-- Non-vacuity witness for `claim_3_5_counterexample_d_zero` on `(Fin 1024 → ZMod 2) → ZMod 2`
with `U = {0}` (`|U| = 2^0 = 1`). -/
theorem claim_3_5_counterexample_nonvacuous :
    ∃ (U : Finset (Fin 1024 → ZMod 2)) (P Q : (Fin 1024 → ZMod 2) → ZMod 2),
      U.card = 2 ^ 0 ∧ IsJuntaDegreeLE 0 P ∧ IsJuntaDegreeLE 0 Q ∧
      (U.filter fun y ↦ P y ≠ Q y).card = 1 := by
  obtain ⟨P, Q, hP, hQ, h1⟩ := claim_3_5_counterexample_d_zero (s := 2) (k := 1024) (G := ZMod 2)
    ⟨1, by decide⟩ {0} (by simp)
  exact ⟨{0}, P, Q, by simp, hP, hQ, h1⟩

/-- Effective degree parameter `d_+ = max d 1` from footnote 4 of Section 3 (`main.tex` L384:
*"For $d = 0$, we can take $k = \psi s^2$ so that it is non-zero"*). -/
@[expose] def nobleEffDeg (d : ℕ) : ℕ :=
  max d 1

/-- Universal sufficiently large constant `ψ = 256` for Section 3 (`main.tex` L384). -/
@[expose] def noblePsi : ℕ :=
  256

/-- Block-size parameter `k = ψ · s² · max(d, 1)` (Section 3 L384 & footnote 4). -/
@[expose] def nobleK (ψ s d : ℕ) : ℕ :=
  ψ * s ^ 2 * nobleEffDeg d

/-- Dimension parameter `w = ⌈log₂(8 ψ s²) · max(d, 1)⌉₊` for `clm:noble` (Section 3.1 L513,
using `max(d, 1)` per footnote 4 so `1 ≤ w < k` for all `d ≥ 0`). -/
@[expose] def nobleW (ψ s d : ℕ) : ℕ :=
  ⌈Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (nobleEffDeg d : ℝ)⌉₊

private lemma four_pow_gt_mul_1024 : ∀ m : ℕ, 7 ≤ m → 1024 * m < 4 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      calc 1024 * (m + 1) ≤ 4 * (1024 * m) := by omega
        _ < 4 * 4 ^ m := Nat.mul_lt_mul_of_pos_left ih (by omega)
        _ = 4 ^ (m + 1) := by ring

/-- Basic parameter bounds for `nobleK` and `nobleW` when `ψ ≥ 256` and `s ≥ 2`:
`1024 ≤ k`, `1 ≤ w`, `(w + 1 : ℝ) < (k : ℝ) / 16`, `w < k`, and
`(8 * ψ * s^2) ^ max(d, 1) ≤ 2 ^ w`. -/
theorem nobleW_bounds {ψ s d : ℕ} (hψ : 256 ≤ ψ) (hs : 2 ≤ s) :
    1024 ≤ nobleK ψ s d ∧
    1 ≤ nobleW ψ s d ∧
    (nobleW ψ s d + 1 : ℝ) < (nobleK ψ s d : ℝ) / 16 ∧
    nobleW ψ s d < nobleK ψ s d ∧
    (8 * (ψ : ℝ) * (s : ℝ) ^ 2) ^ nobleEffDeg d ≤ (2 : ℝ) ^ nobleW ψ s d := by
  let N := ψ * s ^ 2
  let d1 := nobleEffDeg d
  have hd1 : 1 ≤ d1 := le_max_right d 1
  have hs2 : 4 ≤ s ^ 2 := by nlinarith
  have hN : 1024 ≤ N := by dsimp [N]; nlinarith
  have hk1024 : 1024 ≤ nobleK ψ s d := by
    unfold nobleK
    calc 1024 ≤ N * 1 := by omega
      _ ≤ N * d1 := Nat.mul_le_mul_left N hd1
  have h8N_gt1 : (1 : ℝ) < 8 * (ψ : ℝ) * (s : ℝ) ^ 2 := by
    have : (1024 : ℝ) ≤ (ψ : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hN
    linarith
  have hlog_pos : 0 < Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) :=
    Real.logb_pos (by norm_num) h8N_gt1
  have hd1_r : (1 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast hd1
  have hprod_pos : 0 < Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ) := by positivity
  have hw1 : 1 ≤ nobleW ψ s d := Nat.ceil_pos.mpr hprod_pos
  -- Show `log₂(8 N) ≤ N / 32` via `m = N / 64 ≥ 16`.
  let m := N / 64
  have hm16 : 16 ≤ m := by omega
  have hNm_lo : 64 * m ≤ N := Nat.mul_div_le N 64
  have hNm_hi : N ≤ 128 * m := by omega
  have h8N_lt_4m : 8 * N < 4 ^ m := by
    calc 8 * N ≤ 1024 * m := by omega
      _ < 4 ^ m := four_pow_gt_mul_1024 m (by omega)
  have h8N_le_2pow : 8 * (ψ : ℝ) * (s : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((N : ℝ) / 32) := by
    have h1 : 8 * (ψ : ℝ) * (s : ℝ) ^ 2 ≤ (4 : ℝ) ^ m := by
      have : 8 * N ≤ 4 ^ m := h8N_lt_4m.le
      have hcast : ((8 * N : ℕ) : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast this
      simpa [N, mul_assoc] using hcast
    have h2 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * (m : ℝ)) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [← Real.rpow_natCast, h4, ← Real.rpow_mul (by norm_num)]
    have h3 : (2 : ℝ) ^ (2 * (m : ℝ)) ≤ (2 : ℝ) ^ ((N : ℝ) / 32) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have : 64 * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNm_lo
      linarith
    exact h1.trans (h2 ▸ h3)
  have hlog_le : Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) ≤ (N : ℝ) / 32 := by
    calc Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2)
      _ ≤ Real.logb 2 ((2 : ℝ) ^ ((N : ℝ) / 32)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) h8N_le_2pow
      _ = (N : ℝ) / 32 := Real.logb_rpow (by norm_num) (by norm_num)
  have hmul_le : Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ) ≤
      (nobleK ψ s d : ℝ) / 32 := by
    have hk_eq : (nobleK ψ s d : ℝ) = (N : ℝ) * (d1 : ℝ) := by
      unfold nobleK; push_cast [N, d1]; ring
    rw [hk_eq]
    calc Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ)
      _ ≤ ((N : ℝ) / 32) * (d1 : ℝ) := mul_le_mul_of_nonneg_right hlog_le (by positivity)
      _ = ((N : ℝ) * (d1 : ℝ)) / 32 := by ring
  have hw_lt_ceil : (nobleW ψ s d : ℝ) < (nobleK ψ s d : ℝ) / 32 + 1 := by
    calc (nobleW ψ s d : ℝ)
      _ < Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ) + 1 :=
          Nat.ceil_lt_add_one hprod_pos.le
      _ ≤ (nobleK ψ s d : ℝ) / 32 + 1 := by linarith
  have hk_r : (1024 : ℝ) ≤ (nobleK ψ s d : ℝ) := by exact_mod_cast hk1024
  have hw_lt_k16 : (nobleW ψ s d + 1 : ℝ) < (nobleK ψ s d : ℝ) / 16 := by linarith
  have hw_lt_k : nobleW ψ s d < nobleK ψ s d := by
    have : (nobleW ψ s d : ℝ) < (nobleK ψ s d : ℝ) := by linarith
    exact_mod_cast this
  have hpow_le : (8 * (ψ : ℝ) * (s : ℝ) ^ 2) ^ d1 ≤ (2 : ℝ) ^ nobleW ψ s d := by
    have hbase : 8 * (ψ : ℝ) * (s : ℝ) ^ 2 =
        (2 : ℝ) ^ Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) :=
      (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
    calc (8 * (ψ : ℝ) * (s : ℝ) ^ 2) ^ d1
      _ = ((2 : ℝ) ^ Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2)) ^ (d1 : ℝ) := by
          rw [← Real.rpow_natCast, ← hbase]
      _ = (2 : ℝ) ^ (Real.logb 2 (8 * (ψ : ℝ) * (s : ℝ) ^ 2) * (d1 : ℝ)) := by
          rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (nobleW ψ s d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      _ = (2 : ℝ) ^ nobleW ψ s d := Real.rpow_natCast 2 (nobleW ψ s d)
  exact ⟨hk1024, hw1, hw_lt_k16, hw_lt_k, hpow_le⟩

/-- `exp 2 < 8`, proved via `exp (1 / 32) ≤ 32 / 31` and `(32 / 31) ^ 64 < 8`. -/
private lemma exp_two_lt_eight : Real.exp 2 < 8 := by
  have h1 : Real.exp (1 / 32 : ℝ) ≤ 32 / 31 := by
    have hneg := Real.add_one_le_exp (-(1 / 32 : ℝ))
    rw [Real.exp_neg] at hneg
    have hexp_pos : 0 < Real.exp (1 / 32 : ℝ) := Real.exp_pos _
    have hmul : (-(1 / 32 : ℝ) + 1) * Real.exp (1 / 32 : ℝ) ≤
        (Real.exp (1 / 32 : ℝ))⁻¹ * Real.exp (1 / 32 : ℝ) :=
      mul_le_mul_of_nonneg_right hneg hexp_pos.le
    rw [inv_mul_cancel₀ hexp_pos.ne'] at hmul
    linarith
  have hpow : Real.exp 2 = (Real.exp (1 / 32 : ℝ)) ^ (64 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (Real.exp (1 / 32 : ℝ)) ^ (64 : ℕ)
    _ ≤ (32 / 31 : ℝ) ^ (64 : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h1 64
    _ < 8 := by norm_num

/-- Two-sided Chernoff bound on `Fin k → ZMod 2`: the fraction of `y : Fin k → ZMod 2` with
Hamming weight outside `[k / 4, 3 k / 4]` is at most `2 * exp (-k / 16)`. -/
private lemma card_zmod2_weight_outside_le_exp (k : ℕ) :
    (((Finset.univ.filter fun y : Fin k → ZMod 2 ↦
      (zmodWeight y : ℝ) < (k : ℝ) / 4 ∨ 3 * (k : ℝ) / 4 < (zmodWeight y : ℝ)).card : ℝ) /
      ((2 : ℝ) ^ k)) ≤ 2 * Real.exp (-(k : ℝ) / 16) := by
  classical
  let Hi := Finset.univ.filter fun y : Fin k → ZMod 2 ↦ 3 * (k : ℝ) / 4 < (zmodWeight y : ℝ)
  let Lo := Finset.univ.filter fun y : Fin k → ZMod 2 ↦ (zmodWeight y : ℝ) < (k : ℝ) / 4
  -- Upper tail `Hi` via MGF at `t = 1 / 2`.
  have hHi : (Hi.card : ℝ) / ((2 : ℝ) ^ k) ≤ Real.exp (-(k : ℝ) / 16) := by
    have hmgf1 : (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) + (1 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) ≤
        Real.exp (1 / 32 : ℝ) := by
      have h := bernoulli_centered_mgf_le (p := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        (-(1 / 2 : ℝ))
      have heq1 : (1 - (1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (1 / 2 : ℝ)) +
          (1 / 2 : ℝ) * Real.exp (-(-(1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ))) =
          (1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) + (1 / 2 : ℝ) * Real.exp (1 / 4 : ℝ) := by norm_num
      have heq2 : Real.exp ((-(1 / 2 : ℝ)) ^ 2 / 8) = Real.exp (1 / 32 : ℝ) := by norm_num
      rwa [heq1, heq2] at h
    have hsum_exp :
        (1 / ((2 : ℝ) ^ k)) *
          ∑ y : Fin k → ZMod 2, Real.exp ((1 / 2 : ℝ) * ((zmodWeight y : ℝ) - (k : ℝ) / 2)) ≤
          Real.exp ((k : ℝ) / 32) := by
      have hterm : ∀ y : Fin k → ZMod 2,
          Real.exp ((1 / 2 : ℝ) * ((zmodWeight y : ℝ) - (k : ℝ) / 2)) =
            ∏ i : Fin k, Real.exp ((1 / 2 : ℝ) * ((if y i = 0 then (0 : ℝ) else 1) - 1 / 2)) := by
        intro y
        rw [← Real.exp_sum, ← Finset.mul_sum]
        congr 2
        have hwt : (zmodWeight y : ℝ) = ∑ i : Fin k, if y i = 0 then (0 : ℝ) else 1 := by
          rw [zmodWeight_eq_card_filter, Finset.card_filter]
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ by by_cases h : y i = 0 <;> simp [h]
        rw [hwt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        ring
      simp_rw [hterm]
      let f1 : Fin k → ZMod 2 → ℝ := fun _ b ↦
        Real.exp ((1 / 2 : ℝ) * ((if b = 0 then (0 : ℝ) else 1) - 1 / 2))
      change (1 / ((2 : ℝ) ^ k)) * ∑ y : Fin k → ZMod 2, ∏ i : Fin k, f1 i (y i) ≤ _
      rw [← Fintype.prod_sum]
      have h1d : ∀ i : Fin k,
          (∑ b : ZMod 2, f1 i b) =
            Real.exp (-(1 / 4 : ℝ)) + Real.exp (1 / 4 : ℝ) := by
        intro i
        dsimp [f1]
        have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
        rw [huniv, Finset.sum_pair (by decide)]
        have h1ne : (1 : ZMod 2) ≠ 0 := by decide
        simp only [↓reduceIte, h1ne]
        congr 1 <;> congr 1 <;> ring
      simp_rw [h1d]
      rw [Finset.prod_const, Finset.card_fin]
      calc (1 / ((2 : ℝ) ^ k)) * (Real.exp (-(1 / 4 : ℝ)) + Real.exp (1 / 4 : ℝ)) ^ k
        _ = ((1 / 2 : ℝ) * Real.exp (-(1 / 4 : ℝ)) + (1 / 2 : ℝ) * Real.exp (1 / 4 : ℝ)) ^ k := by
            rw [one_div, ← inv_pow, ← mul_pow]; congr 1; ring
        _ ≤ (Real.exp (1 / 32 : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) hmgf1 k
        _ = Real.exp ((k : ℝ) / 32) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hmarkov : ((Hi.card : ℝ) / ((2 : ℝ) ^ k)) * Real.exp ((k : ℝ) / 8) ≤
        (1 / ((2 : ℝ) ^ k)) *
          ∑ y : Fin k → ZMod 2, Real.exp ((1 / 2 : ℝ) * ((zmodWeight y : ℝ) - (k : ℝ) / 2)) := by
      have hsub : ∑ _y ∈ Hi, Real.exp ((k : ℝ) / 8) ≤
          ∑ y : Fin k → ZMod 2, Real.exp ((1 / 2 : ℝ) * ((zmodWeight y : ℝ) - (k : ℝ) / 2)) := by
        refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ ↦ (Real.exp_pos _).le))
        have hgt := (Finset.mem_filter.mp hy).2
        exact Real.exp_le_exp.mpr (by linarith)
      rw [Finset.sum_const, nsmul_eq_mul] at hsub
      calc ((Hi.card : ℝ) / ((2 : ℝ) ^ k)) * Real.exp ((k : ℝ) / 8)
        _ = (1 / ((2 : ℝ) ^ k)) * ((Hi.card : ℝ) * Real.exp ((k : ℝ) / 8)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsub (by positivity)
    have hcomb := hmarkov.trans hsum_exp
    have hexp_pos : 0 < Real.exp ((k : ℝ) / 8) := Real.exp_pos _
    rw [← mul_le_mul_iff_left₀ hexp_pos]
    refine hcomb.trans ?_
    rw [← Real.exp_add]
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    exact Real.exp_le_exp.mpr (by linarith)
  -- Symmetry `Lo.card = Hi.card` via bit-flip `y ↦ y + 1`.
  have hLo_eq_Hi : Lo.card = Hi.card := by
    let ones : Fin k → ZMod 2 := fun _ ↦ 1
    have hwt_flip : ∀ y : Fin k → ZMod 2, zmodWeight (y + ones) = k - zmodWeight y := by
      intro y
      rw [zmodWeight_eq_card_filter, zmodWeight_eq_card_filter]
      have hcomp : (Finset.univ.filter fun i : Fin k ↦ (y + ones) i ≠ 0) =
          (Finset.univ.filter fun i : Fin k ↦ y i ≠ 0)ᶜ := by
        ext i
        simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          Pi.add_apply, ones]
        exact (show ∀ b : ZMod 2, (b + 1 ≠ 0 ↔ ¬ b ≠ 0) by decide) (y i)
      rw [hcomp, Finset.card_compl, Fintype.card_fin]
    refine Finset.card_bij (fun y _ ↦ y + ones) (fun y hy ↦ ?_)
      (fun y₁ _ y₂ _ h ↦ add_right_cancel h) (fun y hy ↦ ⟨y + ones, ?_, ?_⟩)
    · have hlt := (Finset.mem_filter.mp hy).2
      have hle : zmodWeight y ≤ k := by
        rw [zmodWeight_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hwt_flip y, Nat.cast_sub hle]
      linarith
    · have hgt := (Finset.mem_filter.mp hy).2
      have hle : zmodWeight y ≤ k := by
        rw [zmodWeight_eq_card_filter]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin k)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hwt_flip y, Nat.cast_sub hle]
      linarith
    · ext i; dsimp [ones]; exact (show ∀ b : ZMod 2, b + 1 + 1 = b by decide) (y i)
  have hunion : (Finset.univ.filter fun y : Fin k → ZMod 2 ↦
      (zmodWeight y : ℝ) < (k : ℝ) / 4 ∨ 3 * (k : ℝ) / 4 < (zmodWeight y : ℝ)) = Lo ∪ Hi := by
    ext y; simp [Lo, Hi]
  rw [hunion]
  have hcard_le : ((Lo ∪ Hi).card : ℝ) ≤ (Lo.card : ℝ) + (Hi.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Lo Hi
  calc ((Lo ∪ Hi).card : ℝ) / ((2 : ℝ) ^ k)
    _ ≤ ((Lo.card : ℝ) + (Hi.card : ℝ)) / ((2 : ℝ) ^ k) :=
        div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = 2 * ((Hi.card : ℝ) / ((2 : ℝ) ^ k)) := by rw [hLo_eq_Hi]; ring
    _ ≤ 2 * Real.exp (-(k : ℝ) / 16) := mul_le_mul_of_nonneg_left hHi (by norm_num)

/-- **Claim 3.6 (`clm:noble-0`, Repaired noble linear code over `F_2`, Section 3.1.2 L603)**:
for `ψ ≥ 256`, `s ≥ 2`, and `d : ℕ`, with `k = nobleK ψ s d` and `w = nobleW ψ s d`, there exist a
matrix `M : Fin k → Fin w → ZMod 2` and a sign function `χ : (Fin k → ZMod 2) → ℤ` such that
`U = {M z : z ∈ F_2^w}` has cardinality `2 ^ w`, pairwise Hamming distances in `[k / 4, 3 k / 4]`,
`χ(y) ∈ {1, -1}` on `U`, and `∑_{y ∈ U : ∀ i ∈ I, y i = 1} χ(y) = 0` for all `I ⊆ Fin k` with
`I.card ≤ d`. -/
theorem claim_3_6_noble_0 {ψ s d : ℕ} (hψ : 256 ≤ ψ) (hs : 2 ≤ s) :
    let k := nobleK ψ s d
    let w := nobleW ψ s d
    ∃ (M : Fin k → Fin w → ZMod 2) (χ : (Fin k → ZMod 2) → ℤ),
      let U : Finset (Fin k → ZMod 2) :=
        Finset.univ.image (fun z : Fin w → ZMod 2 ↦ fun i ↦ ∑ col : Fin w, M i col * z col)
      U.card = 2 ^ w ∧
      (∀ y ∈ U, ∀ y' ∈ U, y ≠ y' →
        (k : ℝ) / 4 ≤ (hammingDist y y' : ℝ) ∧ (hammingDist y y' : ℝ) ≤ 3 * (k : ℝ) / 4) ∧
      (∀ y ∈ U, χ y = 1 ∨ χ y = -1) ∧
      (∀ I : Finset (Fin k), I.card ≤ d →
        ∑ y ∈ U.filter (fun y ↦ ∀ i ∈ I, y i = 1), χ y = 0) := by
  classical
  obtain ⟨hk1024, hw1, hw_lt_k16, _, hpow_le⟩ := nobleW_bounds (d := d) hψ hs
  let k := nobleK ψ s d
  let w := nobleW ψ s d
  let matVec (M : Fin k → Fin w → ZMod 2) (z : Fin w → ZMod 2) : Fin k → ZMod 2 :=
    fun i ↦ ∑ col : Fin w, M i col * z col
  let BadY : Finset (Fin k → ZMod 2) := Finset.univ.filter fun y : Fin k → ZMod 2 ↦
    (zmodWeight y : ℝ) < (k : ℝ) / 4 ∨ 3 * (k : ℝ) / 4 < (zmodWeight y : ℝ)
  -- Step 1: For any `z ≠ 0`, `M ↦ matVec M z` pushes uniform measure to uniform measure on `F_2^k`.
  have hbad_for_z : ∀ z : Fin w → ZMod 2, z ≠ 0 →
      (((Finset.univ.filter fun M : Fin k → Fin w → ZMod 2 ↦ matVec M z ∈ BadY).card : ℝ) /
        (Fintype.card (Fin k → Fin w → ZMod 2) : ℝ)) ≤ 2 * Real.exp (-(k : ℝ) / 16) := by
    intro z hz
    have hex_col : ∃ col₀ : Fin w, z col₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    obtain ⟨col₀, hcol₀⟩ := hex_col
    have hz_one : z col₀ = 1 :=
      (show ∀ b : ZMod 2, b ≠ 0 → b = 1 by decide) (z col₀) hcol₀
    -- Involution `Φ M` replacing column `col₀` by `matVec M z`.
    let Φ : (Fin k → Fin w → ZMod 2) ≃ (Fin k → Fin w → ZMod 2) :=
      { toFun := fun M i col ↦
          if col = col₀ then M i col₀ + ∑ c ∈ Finset.univ.erase col₀, M i c * z c else M i col
        invFun := fun M i col ↦
          if col = col₀ then M i col₀ + ∑ c ∈ Finset.univ.erase col₀, M i c * z c else M i col
        left_inv := fun M ↦ by
          ext i col
          by_cases h : col = col₀
          · rw [h]
            simp only [↓reduceIte]
            have hsum_eq : ∑ c ∈ Finset.univ.erase col₀,
                (if c = col₀ then M i col₀ + ∑ c' ∈ Finset.univ.erase col₀, M i c' * z c'
                  else M i c) * z c =
                ∑ c ∈ Finset.univ.erase col₀, M i c * z c :=
              Finset.sum_congr rfl fun c hc ↦ by
                simp only [(Finset.mem_erase.mp hc).1, ↓reduceIte]
            rw [hsum_eq, add_assoc]
            have h20 : ∀ u : ZMod 2, u + u = 0 := by decide
            rw [h20, add_zero]
          · simp [h]
        right_inv := fun M ↦ by
          ext i col
          by_cases h : col = col₀
          · rw [h]
            simp only [↓reduceIte]
            have hsum_eq : ∑ c ∈ Finset.univ.erase col₀,
                (if c = col₀ then M i col₀ + ∑ c' ∈ Finset.univ.erase col₀, M i c' * z c'
                  else M i c) * z c =
                ∑ c ∈ Finset.univ.erase col₀, M i c * z c :=
              Finset.sum_congr rfl fun c hc ↦ by
                simp only [(Finset.mem_erase.mp hc).1, ↓reduceIte]
            rw [hsum_eq, add_assoc]
            have h20 : ∀ u : ZMod 2, u + u = 0 := by decide
            rw [h20, add_zero]
          · simp [h] }
    have hΦ_col : ∀ M : Fin k → Fin w → ZMod 2, (fun i ↦ Φ M i col₀) = matVec M z := by
      intro M
      ext i
      dsimp [Φ, matVec]
      simp only [↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ (fun c ↦ M i c * z c) (Finset.mem_univ col₀),
        hz_one, mul_one]
    -- Split `Fin k → Fin w → ZMod 2` into column `col₀` and the remaining `w - 1` columns.
    let SplitEquiv : (Fin k → Fin w → ZMod 2) ≃
        (Fin k → ZMod 2) × (Fin k → {c : Fin w // c ≠ col₀} → ZMod 2) :=
      { toFun := fun M ↦ (fun i ↦ M i col₀, fun i c ↦ M i c.1)
        invFun := fun p i col ↦ if h : col = col₀ then p.1 i else p.2 i ⟨col, h⟩
        left_inv := fun M ↦ by
          ext i col; by_cases h : col = col₀ <;> simp [h]
        right_inv := fun ⟨y, R⟩ ↦ by
          ext1
          · ext i; simp
          · ext i ⟨col, h⟩; simp [h] }
    let e_full := Φ.trans SplitEquiv
    have hcard_bad : (Finset.univ.filter fun M : Fin k → Fin w → ZMod 2 ↦ matVec M z ∈ BadY).card =
        BadY.card * Fintype.card (Fin k → {c : Fin w // c ≠ col₀} → ZMod 2) := by
      have h1 : (Finset.univ.filter fun M : Fin k → Fin w → ZMod 2 ↦ matVec M z ∈ BadY).card =
          (Finset.univ.filter fun p : (Fin k → ZMod 2) × (Fin k → {c : Fin w // c ≠ col₀} →
            ZMod 2) ↦
            p.1 ∈ BadY).card := by
        refine Finset.card_bij (fun M _ ↦ e_full M) (fun M hM ↦ ?_)
          (fun _ _ _ _ h ↦ e_full.injective h) (fun p hp ↦ ⟨e_full.symm p, ?_,
            e_full.apply_symm_apply p⟩)
        · have hm := (Finset.mem_filter.mp hM).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa [e_full, SplitEquiv, hΦ_col] using hm
        · have hm := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have : (e_full (e_full.symm p)).1 = p.1 := by rw [e_full.apply_symm_apply]
          rw [← hΦ_col]
          change (e_full (e_full.symm p)).1 ∈ BadY
          rwa [this]
      rw [h1]
      have hprod : (Finset.univ.filter
          fun p : (Fin k → ZMod 2) × (Fin k → {c : Fin w // c ≠ col₀} → ZMod 2) ↦ p.1 ∈ BadY) =
          BadY ×ˢ Finset.univ := by
        ext ⟨y, R⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ]
    have hcard_tot : Fintype.card (Fin k → Fin w → ZMod 2) =
        2 ^ k * Fintype.card (Fin k → {c : Fin w // c ≠ col₀} → ZMod 2) := by
      have hc := Fintype.card_congr e_full
      rw [Fintype.card_prod] at hc
      have hk2 : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
        rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rwa [hk2] at hc
    have hR_pos : (0 : ℝ) < (Fintype.card (Fin k → {c : Fin w // c ≠ col₀} → ZMod 2) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [hcard_bad, hcard_tot]
    push_cast
    rw [mul_div_mul_right _ _ hR_pos.ne']
    exact card_zmod2_weight_outside_le_exp k
  -- Step 2: Union bound over all nonzero `z : Fin w → ZMod 2` gives a good matrix `M`.
  have hex_M : ∃ M : Fin k → Fin w → ZMod 2,
      ∀ z : Fin w → ZMod 2, z ≠ 0 →
        (k : ℝ) / 4 ≤ (zmodWeight (matVec M z) : ℝ) ∧
        (zmodWeight (matVec M z) : ℝ) ≤ 3 * (k : ℝ) / 4 := by
    by_contra hnone
    push Not at hnone
    let Z_nz := Finset.univ.filter fun z : Fin w → ZMod 2 ↦ z ≠ 0
    have hcover : (Finset.univ : Finset (Fin k → Fin w → ZMod 2)) ⊆
        Z_nz.biUnion (fun z ↦ Finset.univ.filter fun M ↦ matVec M z ∈ BadY) := by
      intro M _
      obtain ⟨z, hz, hbad⟩ := hnone M
      refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ M, ?_⟩⟩
      simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hlo : (k : ℝ) / 4 ≤ (zmodWeight (matVec M z) : ℝ)
      · exact Or.inr (hbad hlo)
      · exact Or.inl (lt_of_not_ge hlo)
    have hcard_le : (Fintype.card (Fin k → Fin w → ZMod 2) : ℝ) ≤
        ∑ z ∈ Z_nz, ((Finset.univ.filter fun M ↦ matVec M z ∈ BadY).card : ℝ) := by
      have h1 := Finset.card_le_card hcover
      have h2 := h1.trans (Finset.card_biUnion_le)
      exact_mod_cast h2
    have htot_pos : (0 : ℝ) < (Fintype.card (Fin k → Fin w → ZMod 2) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have h1_le : (1 : ℝ) ≤ (Z_nz.card : ℝ) * (2 * Real.exp (-(k : ℝ) / 16)) := by
      have hdiv := (div_le_div_iff_of_pos_right htot_pos).mpr hcard_le
      rw [div_self htot_pos.ne', Finset.sum_div] at hdiv
      refine hdiv.trans ?_
      calc ∑ z ∈ Z_nz,
            ((Finset.univ.filter fun M ↦ matVec M z ∈ BadY).card : ℝ) /
              (Fintype.card (Fin k → Fin w → ZMod 2) : ℝ)
        _ ≤ ∑ _z ∈ Z_nz, (2 * Real.exp (-(k : ℝ) / 16)) :=
            Finset.sum_le_sum fun z hz ↦ hbad_for_z z (Finset.mem_filter.mp hz).2
        _ = (Z_nz.card : ℝ) * (2 * Real.exp (-(k : ℝ) / 16)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hZnz_le : (Z_nz.card : ℝ) ≤ (2 : ℝ) ^ w := by
      have : Z_nz.card ≤ Fintype.card (Fin w → ZMod 2) := Finset.card_le_univ Z_nz
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at this
      exact_mod_cast this
    have hprod_lt1 : (2 : ℝ) ^ w * (2 * Real.exp (-(k : ℝ) / 16)) < 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h2pow : (2 : ℝ) ^ (w + 1) ≤ Real.exp (w + 1 : ℝ) := by
        calc (2 : ℝ) ^ (w + 1) ≤ (Real.exp 1) ^ (w + 1) :=
              pow_le_pow_left₀ (by norm_num) h2_le_e (w + 1)
          _ = Real.exp (w + 1 : ℝ) := by
              rw [← Real.exp_nat_mul, mul_one]; push_cast; rfl
      calc (2 : ℝ) ^ w * (2 * Real.exp (-(k : ℝ) / 16))
        _ = (2 : ℝ) ^ (w + 1) * Real.exp (-(k : ℝ) / 16) := by rw [pow_succ]; ring
        _ ≤ Real.exp (w + 1 : ℝ) * Real.exp (-(k : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right h2pow (Real.exp_pos _).le
        _ = Real.exp ((w + 1 : ℝ) + -(k : ℝ) / 16) := (Real.exp_add _ _).symm
        _ < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
    have : (Z_nz.card : ℝ) * (2 * Real.exp (-(k : ℝ) / 16)) < 1 :=
      (mul_le_mul_of_nonneg_right hZnz_le (by positivity)).trans_lt hprod_lt1
    linarith
  obtain ⟨M, hM⟩ := hex_M
  -- Step 3: `matVec M` is linear and injective (`k / 4 ≥ 256 > 0`).
  have hmat_sub : ∀ z₁ z₂ : Fin w → ZMod 2, matVec M (z₁ - z₂) = matVec M z₁ - matVec M z₂ := by
    intro z₁ z₂; ext i; dsimp [matVec]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hM_inj : Function.Injective (matVec M) := by
    intro z₁ z₂ hEq
    by_contra hne
    have hsub_ne : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
    have hlo := (hM (z₁ - z₂) hsub_ne).1
    rw [hmat_sub, hEq, sub_self] at hlo
    have hwt0 : zmodWeight (0 : Fin k → ZMod 2) = 0 := zmodWeight_zero
    rw [hwt0] at hlo
    have : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1024
    linarith
  -- Step 4: Count vectors in `⋃_{|I| ≤ d} span {M_i : i ∈ I}` (`< 2 ^ w`) to pick `η`.
  let rowSpanUnion : Finset (Fin w → ZMod 2) :=
    ((Finset.univ : Finset (Fin k)).powerset.filter (fun I ↦ I.card ≤ d)).biUnion
      (fun I ↦ Finset.univ.image (fun c : I → ZMod 2 ↦ ∑ i : I, c i • M i.1))
  have hspan_lt : rowSpanUnion.card < 2 ^ w := by
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hsub : rowSpanUnion ⊆ {0} := by
        intro u hu
        rcases Finset.mem_biUnion.mp hu with ⟨I, hI, huI⟩
        have hI0 : I = ∅ :=
          Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hI).2)
        subst hI0
        rcases Finset.mem_image.mp huI with ⟨c, _, rfl⟩
        simp
      calc rowSpanUnion.card ≤ ({0} : Finset (Fin w → ZMod 2)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton 0
        _ < 2 ^ w := Nat.one_lt_two_pow (by omega)
    · have hd_eff : nobleEffDeg d = d := max_eq_left hd_pos
      have hd_le_k : d ≤ k := by
        have : 1 * d ≤ ψ * s ^ 2 * nobleEffDeg d := by
          rw [hd_eff]
          exact Nat.mul_le_mul_right d (by nlinarith)
        simpa [k, nobleK] using this
      have hcard_union : rowSpanUnion.card ≤ ∑ j ∈ Finset.range (d + 1), k.choose j * 2 ^ j := by
        calc rowSpanUnion.card
          _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun I ↦ I.card ≤ d),
                (Finset.univ.image (fun c : I → ZMod 2 ↦ ∑ i : I, c i • M i.1)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ I ∈ (Finset.univ : Finset (Fin k)).powerset.filter (fun I ↦ I.card ≤ d),
                2 ^ I.card := by
              refine Finset.sum_le_sum fun I _ ↦ ?_
              refine Finset.card_image_le.trans ?_
              simp [ZMod.card]
          _ = ∑ j ∈ Finset.range (d + 1),
                ∑ I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, 2 ^ I.card := by
              have hpart : (Finset.univ : Finset (Fin k)).powerset.filter (fun I ↦ I.card ≤ d) =
                  (Finset.range (d + 1)).biUnion
                    (fun j ↦ (Finset.univ : Finset (Fin k)).powersetCard j) := by
                ext I
                simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
                  Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
                exact ⟨fun h ↦ ⟨I.card, by omega, rfl⟩, fun ⟨j, hj, hEq⟩ ↦ by omega⟩
              rw [hpart, Finset.sum_biUnion]
              intro j₁ _ j₂ _ hne
              dsimp only [Function.onFun]
              rw [Finset.disjoint_left]
              intro I h1 h2
              exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans
                (Finset.mem_powersetCard.mp h2).2)
          _ = ∑ j ∈ Finset.range (d + 1), k.choose j * 2 ^ j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              trans (∑ _I ∈ (Finset.univ : Finset (Fin k)).powersetCard j, 2 ^ j)
              · refine Finset.sum_congr rfl fun I hI ↦ by
                  rw [(Finset.mem_powersetCard.mp hI).2]
              · rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin]
      -- Bound `∑_{j=0}^d (k.choose j) 2^j < (8 k / d)^d ≤ 2^w`.
      have hd_r_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
      have hk_r_pos : (0 : ℝ) < (k : ℝ) := by
        have : (1024 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1024
        linarith
      have hdk_le1 : (d : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_r_pos).mpr (by exact_mod_cast hd_le_k)
      have hdk_pos : 0 < (d : ℝ) / (k : ℝ) := div_pos hd_r_pos hk_r_pos
      have hscaled : (((d : ℝ) / (k : ℝ)) ^ d) *
          (∑ j ∈ Finset.range (d + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j) < (8 : ℝ) ^ d := by
        calc (((d : ℝ) / (k : ℝ)) ^ d) *
              (∑ j ∈ Finset.range (d + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j)
          _ = ∑ j ∈ Finset.range (d + 1),
                (k.choose j : ℝ) * (((d : ℝ) / (k : ℝ)) ^ d * (2 : ℝ) ^ j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ ∑ j ∈ Finset.range (d + 1),
                (k.choose j : ℝ) * (((d : ℝ) / (k : ℝ)) ^ j * (2 : ℝ) ^ j) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hpow : ((d : ℝ) / (k : ℝ)) ^ d ≤ ((d : ℝ) / (k : ℝ)) ^ j :=
                pow_le_pow_of_le_one hdk_pos.le hdk_le1 hjd
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow (by positivity)) (by positivity)
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                (2 * (d : ℝ) / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
              calc ∑ j ∈ Finset.range (d + 1),
                    (k.choose j : ℝ) * (((d : ℝ) / (k : ℝ)) ^ j * (2 : ℝ) ^ j)
                _ = ∑ j ∈ Finset.range (d + 1),
                      (2 * (d : ℝ) / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) := by
                    refine Finset.sum_congr rfl fun j _ ↦ ?_
                    rw [one_pow, mul_one, ← mul_pow]
                    ring
                _ ≤ ∑ j ∈ Finset.range (k + 1),
                      (2 * (d : ℝ) / (k : ℝ)) ^ j * (1 : ℝ) ^ (k - j) * (k.choose j : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (Finset.range_mono (Nat.succ_le_succ hd_le_k))
                      (fun _ _ _ ↦ by positivity)
          _ = (2 * (d : ℝ) / (k : ℝ) + 1) ^ k := (add_pow _ _ k).symm
          _ ≤ (Real.exp (2 * (d : ℝ) / (k : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
          _ = (Real.exp 2) ^ d := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
              congr 1
              field_simp
          _ < (8 : ℝ) ^ d := pow_lt_pow_left₀ exp_two_lt_eight (Real.exp_pos 2).le hd_pos.ne'
      have hsum_lt_2w : (∑ j ∈ Finset.range (d + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j) <
          (2 : ℝ) ^ w := by
        have hkd_eq : (8 * (k : ℝ) / (d : ℝ)) ^ d =
            (8 * (ψ : ℝ) * (s : ℝ) ^ 2) ^ nobleEffDeg d := by
          rw [hd_eff]
          have hk_eq : (k : ℝ) = (ψ : ℝ) * (s : ℝ) ^ 2 * (d : ℝ) := by
            dsimp [k, nobleK]; rw [hd_eff]; push_cast; ring
          rw [hk_eq]
          congr 1
          field_simp
        have h1 : (∑ j ∈ Finset.range (d + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j) <
            (8 * (k : ℝ) / (d : ℝ)) ^ d := by
          have hpos_pow : 0 < ((d : ℝ) / (k : ℝ)) ^ d := pow_pos hdk_pos d
          rw [← mul_lt_mul_iff_right₀ hpos_pow]
          refine hscaled.trans_eq ?_
          rw [← mul_pow]
          congr 1
          field_simp
        exact h1.trans_le (hkd_eq ▸ hpow_le)
      have hcast : (rowSpanUnion.card : ℝ) < ((2 ^ w : ℕ) : ℝ) := by
        calc (rowSpanUnion.card : ℝ)
          _ ≤ ∑ j ∈ Finset.range (d + 1), (k.choose j : ℝ) * (2 : ℝ) ^ j := by
              exact_mod_cast hcard_union
          _ < (2 : ℝ) ^ w := hsum_lt_2w
          _ = ((2 ^ w : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast hcast
  have hex_η : ∃ η : Fin w → ZMod 2, η ∉ rowSpanUnion := by
    by_contra hall
    push Not at hall
    have hcard_all : Fintype.card (Fin w → ZMod 2) ≤ rowSpanUnion.card :=
      (Finset.card_univ (α := Fin w → ZMod 2)) ▸
        Finset.card_le_card (fun η _ ↦ hall η)
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard_all
    omega
  obtain ⟨η, hη_not⟩ := hex_η
  let U : Finset (Fin k → ZMod 2) := Finset.univ.image (matVec M)
  let χ_z (z : Fin w → ZMod 2) : ℤ := if (∑ col : Fin w, z col * η col) = 0 then 1 else -1
  let χ (y : Fin k → ZMod 2) : ℤ :=
    if hy : ∃ z : Fin w → ZMod 2, matVec M z = y then χ_z hy.choose else 1
  have hχ_matVec : ∀ z : Fin w → ZMod 2, χ (matVec M z) = χ_z z := by
    intro z
    have hex : ∃ z' : Fin w → ZMod 2, matVec M z' = matVec M z := ⟨z, rfl⟩
    simp only [χ, hex, ↓reduceDIte]
    rw [hM_inj hex.choose_spec]
  refine ⟨M, χ, ?_, ?_, ?_, ?_⟩
  · -- `U.card = 2 ^ w`.
    rw [Finset.card_image_of_injective _ hM_inj, Finset.card_univ, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  · -- Pairwise Hamming distances in `[k / 4, 3 k / 4]`.
    intro y hy y' hy' hne
    rcases Finset.mem_image.mp hy with ⟨z₁, _, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨z₂, _, rfl⟩
    have hz_ne : z₁ ≠ z₂ := fun h ↦ hne (h ▸ rfl)
    have hham : hammingDist (matVec M z₁) (matVec M z₂) = zmodWeight (matVec M (z₁ - z₂)) := by
      rw [hmat_sub, zmodWeight_eq_card_filter]
      unfold hammingDist
      congr 1; ext i; simp [sub_ne_zero]
    rw [hham]
    exact hM (z₁ - z₂) (sub_ne_zero.mpr hz_ne)
  · -- `χ y ∈ {1, -1}` on `U`.
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
    rw [hχ_matVec z]
    dsimp [χ_z]
    split_ifs <;> simp
  · -- Cancellation `∑_{y ∈ U : y^I = 1^I} χ y = 0` for `I.card ≤ d`.
    intro I hI
    have hnot_span : ∀ c : I → ZMod 2, η ≠ ∑ i : I, c i • M i.1 := by
      intro c hc
      apply hη_not
      refine Finset.mem_biUnion.mpr
        ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ I), hI⟩,
          Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc.symm⟩⟩
    obtain ⟨η', hη'_M, hη'_η⟩ := exists_dual_separating_of_not_in_span w (fun i : I ↦ M i.1) η
      hnot_span
    let S_I : Finset (Fin w → ZMod 2) :=
      Finset.univ.filter (fun z : Fin w → ZMod 2 ↦ ∀ i ∈ I, matVec M z i = 1)
    have hrew_sum : ∑ y ∈ U.filter (fun y ↦ ∀ i ∈ I, y i = 1), χ y =
        ∑ z ∈ S_I, χ_z z := by
      have himg : U.filter (fun y ↦ ∀ i ∈ I, y i = 1) = S_I.image (matVec M) := by
        ext y
        dsimp only [U, S_I]
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨z, rfl⟩, h⟩; exact ⟨z, h, rfl⟩
        · rintro ⟨z, h, rfl⟩; exact ⟨⟨z, rfl⟩, h⟩
      rw [himg, Finset.sum_image (fun z₁ _ z₂ _ h ↦ hM_inj h)]
      exact Finset.sum_congr rfl fun z _ ↦ hχ_matVec z
    rw [hrew_sum]
    -- Shift `z ↦ z + η'` preserves `S_I` and negates `χ_z`.
    have hshift_mem : ∀ z ∈ S_I, z + η' ∈ S_I := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
      have h1 := (Finset.mem_filter.mp hz).2 i hi
      have h0 := hη'_M ⟨i, hi⟩
      dsimp [matVec] at h1 ⊢
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, h1]
      have hcomm : ∑ col : Fin w, M i col * η' col = ∑ col : Fin w, η' col * M i col :=
        Finset.sum_congr rfl fun col _ ↦ mul_comm _ _
      rw [hcomm, h0, add_zero]
    have hχ_neg : ∀ z : Fin w → ZMod 2, χ_z (z + η') = -χ_z z := by
      intro z
      dsimp [χ_z]
      have hdot : ∑ col : Fin w, (z col + η' col) * η col =
          (∑ col : Fin w, z col * η col) + 1 := by
        simp_rw [add_mul]
        rw [Finset.sum_add_distrib, hη'_η]
      simp only [hdot]
      have hZ2 : ∀ b : ZMod 2, (if b + 1 = 0 then (1 : ℤ) else -1) = -(if b =
        0 then 1 else -1) := by
        decide
      exact hZ2 _
    have hsum_eq_neg : ∑ z ∈ S_I, χ_z z = -(∑ z ∈ S_I, χ_z z) := by
      calc ∑ z ∈ S_I, χ_z z
        _ = ∑ z ∈ S_I, χ_z (z + η') := by
            symm
            exact Finset.sum_bij (fun z _ ↦ z + η') hshift_mem
              (fun z₁ _ z₂ _ h ↦ add_right_cancel h)
              (fun z hz ↦ ⟨z + η', hshift_mem z hz, by
                ext col; simp only [Pi.add_apply, add_assoc]
                have h20 : ∀ b : ZMod 2, b + b = 0 := by decide
                rw [h20, add_zero]⟩)
              (fun _ _ ↦ rfl)
        _ = -(∑ z ∈ S_I, χ_z z) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun z _ ↦ hχ_neg z
    omega

/-- Explicit formula for `nobleK ψ s d`. -/
theorem nobleK_eq (ψ s d : ℕ) :
    nobleK ψ s d = ψ * s ^ 2 * nobleEffDeg d := by
  unfold nobleK; rfl

/-- **Claim 3.5 (`clm:noble`, Repaired noble hitting subset of `ZMod s^k`, Section 3.1 L512)**:
for `ψ ≥ 256`, `s ≥ 2`, and `d : ℕ`, with `k = nobleK ψ s d` and `w = nobleW ψ s d`, there exists
`U : Finset (Fin k → ZMod s)` of cardinality `2 ^ w` such that:
1. **(Code)** for all `y ≠ y'` in `U`, `k / 4 ≤ hammingDist y y' ≤ 3 k / 4`;
2. **(Hitting)** for any additive abelian group `G` and any two junta-degree-`d` functions
   `P Q : (Fin k → ZMod s) → G`, `P` and `Q` cannot differ at exactly one point of `U`. -/
theorem claim_3_5_noble {ψ s d : ℕ} (hψ : 256 ≤ ψ) (hs : 2 ≤ s) :
    let k := nobleK ψ s d
    let w := nobleW ψ s d
    ∃ U : Finset (Fin k → ZMod s),
      U.card = 2 ^ w ∧
      (∀ y ∈ U, ∀ y' ∈ U, y ≠ y' →
        (k : ℝ) / 4 ≤ (hammingDist y y' : ℝ) ∧ (hammingDist y y' : ℝ) ≤ 3 * (k : ℝ) / 4) ∧
      (∀ {G : Type*} [AddCommGroup G] [DecidableEq G] (P Q : (Fin k → ZMod s) → G),
        IsJuntaDegreeLE d P → IsJuntaDegreeLE d Q →
        (U.filter fun y ↦ P y ≠ Q y).card ≠ 1) := by
  have : NeZero s := ⟨by omega⟩
  classical
  obtain ⟨M, χ, hcard₂, hdist₂, hχ_pm, hχ_zero⟩ := claim_3_6_noble_0 (d := d) hψ hs
  let k := nobleK ψ s d
  let w := nobleW ψ s d
  let U₂ : Finset (Fin k → ZMod 2) :=
    Finset.univ.image (fun z : Fin w → ZMod 2 ↦ fun i ↦ ∑ col : Fin w, M i col * z col)
  let embedBit (b : ZMod 2) : ZMod s := if b = 0 then 0 else 1
  have h1_ne : (1 : ZMod s) ≠ 0 := by
    intro h0
    have := ZMod.val_one'' (by omega : s ≠ 1)
    rw [h0, ZMod.val_zero] at this
    omega
  have hembedBit_inj : Function.Injective embedBit := by
    have hZ2 : ∀ b₁ b₂ : ZMod 2, b₁ ≠ b₂ → (b₁ = 0 ∧ b₂ ≠ 0) ∨ (b₁ ≠ 0 ∧ b₂ = 0) := by
      decide
    intro b₁ b₂ hEq
    by_contra hne
    rcases hZ2 b₁ b₂ hne with ⟨hb₁, hb₂⟩ | ⟨hb₁, hb₂⟩
    · simp only [embedBit, hb₁, hb₂, ↓reduceIte] at hEq
      exact h1_ne hEq.symm
    · simp only [embedBit, hb₁, hb₂, ↓reduceIte] at hEq
      exact h1_ne hEq
  let embedVec (y₂ : Fin k → ZMod 2) : Fin k → ZMod s := fun i ↦ embedBit (y₂ i)
  have hembedVec_inj : Function.Injective embedVec := by
    intro y₁ y₂ hEq
    ext i
    exact hembedBit_inj (congrFun hEq i)
  let U : Finset (Fin k → ZMod s) := U₂.image embedVec
  refine ⟨U, ?_, ?_, ?_⟩
  · dsimp [U]
    rw [Finset.card_image_of_injective _ hembedVec_inj]
    exact hcard₂
  · intro y hy y' hy' hne
    rcases Finset.mem_image.mp hy with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y₂, hy₂, rfl⟩
    have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (h ▸ rfl)
    have hham : hammingDist (embedVec y₁) (embedVec y₂) = hammingDist y₁ y₂ := by
      unfold hammingDist
      congr 1; ext i
      simp [embedVec, hembedBit_inj.ne_iff]
    rw [hham]
    exact hdist₂ y₁ hy₁ y₂ hy₂ hy_ne
  · intro G _ _ P Q hP hQ hcard1
    let D : (Fin k → ZMod s) → G := P - Q
    have hD : IsJuntaDegreeLE d D := hP.sub hQ
    -- Prove `∑ y₂ ∈ U₂, χ y₂ • D (embedVec y₂) = 0`.
    have hdot0 : ∑ y₂ ∈ U₂, χ y₂ • D (embedVec y₂) = 0 := by
      have hD_eq := evalJuntaPoly_juntaPolyCoeff hD
      conv_lhs =>
        arg 2; ext y₂
        rw [← hD_eq, evalJuntaPoly_eq_sum]
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have had : zmodWeight a ≤ d := (Finset.mem_filter.mp ha).2
      have hpull : (∑ y₂ ∈ U₂, χ y₂ • (juntaMonomial a (embedVec y₂) • juntaPolyCoeff D a)) =
          (∑ y₂ ∈ U₂, χ y₂ * juntaMonomial a (embedVec y₂)) • juntaPolyCoeff D a := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun y₂ _ ↦ (mul_zsmul _ _ _).symm
      rw [hpull]
      suffices hinner : ∑ y₂ ∈ U₂, χ y₂ * juntaMonomial a (embedVec y₂) = 0 by
        rw [hinner, zero_smul]
      by_cases hall_bit : ∀ i ∈ zmodSupport a, a i = 1
      · have hmon : ∀ y₂ : Fin k → ZMod 2,
            juntaMonomial a (embedVec y₂) =
              if ∀ i ∈ zmodSupport a, y₂ i = 1 then 1 else 0 := by
          intro y₂
          rw [juntaMonomial_eq_ite]
          by_cases hy : ∀ i ∈ zmodSupport a, y₂ i = 1
          · have hall_eq : ∀ i, a i ≠ 0 → embedVec y₂ i = a i := by
              intro i hai
              have hi : i ∈ zmodSupport a := mem_zmodSupport.mpr hai
              have h10 : (1 : ZMod 2) ≠ 0 := by decide
              simp [embedVec, embedBit, hy i hi, hall_bit i hi, h10]
            simp only [eq_true hy, eq_true hall_eq, ↓reduceIte]
          · have hnot_all : ¬ ∀ i, a i ≠ 0 → embedVec y₂ i = a i := by
              push Not at hy
              obtain ⟨i₀, hi₀, hy₀⟩ := hy
              intro hall_eq
              have hy₀_0 : y₂ i₀ = 0 := by
                have hZ2 : ∀ b : ZMod 2, b ≠ 1 → b = 0 := by decide
                exact hZ2 (y₂ i₀) hy₀
              have hEq := hall_eq i₀ (mem_zmodSupport.mp hi₀)
              rw [hall_bit i₀ hi₀] at hEq
              dsimp [embedVec, embedBit] at hEq
              simp only [hy₀_0, ↓reduceIte] at hEq
              exact h1_ne hEq.symm
            simp only [eq_false hy, eq_false hnot_all, ↓reduceIte]
        simp_rw [hmon, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        exact hχ_zero (zmodSupport a) had
      · push Not at hall_bit
        obtain ⟨i₀, hi₀, hai₀_ne1⟩ := hall_bit
        have hai₀_ne0 : a i₀ ≠ 0 := mem_zmodSupport.mp hi₀
        refine Finset.sum_eq_zero fun y₂ _ ↦ ?_
        have h0 : juntaMonomial a (embedVec y₂) = 0 := by
          rw [juntaMonomial_eq_ite]
          have hnot_all : ¬ ∀ i, a i ≠ 0 → embedVec y₂ i = a i := by
            intro hall_eq
            have hEq := hall_eq i₀ hai₀_ne0
            dsimp [embedVec, embedBit] at hEq
            split_ifs at hEq
            · exact hai₀_ne0 hEq.symm
            · exact hai₀_ne1 hEq.symm
          simp only [eq_false hnot_all, ↓reduceIte]
        rw [h0, mul_zero]
    -- On the other hand, `(U.filter fun y ↦ P y ≠ Q y).card = 1` isolates a single nonzero term!
    have hfilt_img : U.filter (fun y ↦ P y ≠ Q y) =
        (U₂.filter fun y₂ ↦ D (embedVec y₂) ≠ 0).image embedVec := by
      ext y
      dsimp only [U, D]
      simp only [Finset.mem_filter, Finset.mem_image, Pi.sub_apply, sub_ne_zero]
      constructor
      · rintro ⟨⟨y₂, hy₂, rfl⟩, hne⟩; exact ⟨y₂, ⟨hy₂, hne⟩, rfl⟩
      · rintro ⟨y₂, ⟨hy₂, hne⟩, rfl⟩; exact ⟨⟨y₂, hy₂, rfl⟩, hne⟩
    rw [hfilt_img, Finset.card_image_of_injective _ hembedVec_inj] at hcard1
    obtain ⟨y_star, hy_star_eq⟩ := Finset.card_eq_one.mp hcard1
    have hy_star_mem : y_star ∈ U₂.filter (fun y₂ ↦ D (embedVec y₂) ≠ 0) := by
      rw [hy_star_eq]; simp
    rcases Finset.mem_filter.mp hy_star_mem with ⟨hy_star_U₂, hD_ne⟩
    have hsum_single : ∑ y₂ ∈ U₂, χ y₂ • D (embedVec y₂) = χ y_star • D (embedVec y_star) := by
      rw [← Finset.sum_filter_add_sum_filter_not U₂ (fun y₂ ↦ D (embedVec y₂) ≠ 0)]
      have h2 : ∑ y₂ ∈ U₂.filter (fun y₂ ↦ ¬ D (embedVec y₂) ≠ 0),
          χ y₂ • D (embedVec y₂) = 0 :=
        Finset.sum_eq_zero fun y₂ hy₂ ↦ by simp [not_not.mp (Finset.mem_filter.mp hy₂).2]
      rw [h2, add_zero, hy_star_eq, Finset.sum_singleton]
    rw [hsum_single] at hdot0
    rcases hχ_pm y_star hy_star_U₂ with h1 | hm1
    · rw [h1, one_zsmul] at hdot0; exact hD_ne hdot0
    · rw [hm1, neg_one_zsmul, neg_eq_zero] at hdot0; exact hD_ne hdot0

end Papers.arxiv_2305_04983
