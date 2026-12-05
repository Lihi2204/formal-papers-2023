module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.SingleBlock

/-!
# Case Analysis for Rational-Discontinuity Step–Sawtooth Model Sums

This module formalizes the two congruence-conditioned lower and upper block-sum estimates (Lemmas
3.4 and 3.5) for the step–sawtooth model observable
`stepSawtoothModelFun x A₀ w (t) = A₀ * ({t} - 1 / 2) + ∑ i, w i * (1_{[x_{i-1}, x_i)}({t}) -
(x_i - x_{i-1}))` and their direct specializations to `ratDiscModelFun x (breakJump f x)`:

- **Upper-density-`1` case (Lemma 3.4, `\label{lem_case_ud1}`)**: when `A₀ ≠ 0` or the weighted
  moment `∑ i, w i * (x_i - x_{i-1}) ≠ 0`, establishes both positive and negative linear-in-`b`
  bounds on `S_{b q_{K-1}}(g, α, 0)` for `0 ≤ b ≤ c * a_K` along explicit residue classes
  `(K mod β_j, q_{K-1} mod δ_j)` (`ratDisc_case_ud1`), together with its specialization
  `ratDiscModelFun_case_ud1` to `ratDiscModelFun x (breakJump f x)` under
  `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0`.
- **Positive-upper-density case (Lemma 3.5, `\label{lem_case_posud}`)**: when `A₀ = 0`, `w 0 = 0`,
  `∃ i, w i ≠ 0`, and `∑ i, w i * (x_i - x_{i-1}) = 0`, establishes both positive and negative
  linear-in-`a_K` bounds on `S_{b q_{K-1}}(g, α, 0)` across a positive-width window
  `c' * a_K ≤ b ≤ c * a_K` along explicit residue classes `(K mod β_j, q_{K-1} mod δ_j)`
  (`ratDisc_case_posud`), together with `tailBreakJump_case_posud_hyps` and the direct
  specialization `ratDiscModelFun_case_posud` on `ratDiscModelFun x (breakJump f x)` under
  `HasRatBreakDecomp f x h`, `totalBreakJump f x = 0`, and `tailJumpMoment f x = 0`.

## Main declarations

- `ratDisc_case_ud1`, `ratDiscModelFun_case_ud1`: Lemma 3.4 (`\label{lem_case_ud1}`), positive and
  negative linear-in-`b` block estimates with uniform `O(1)` error on `stepSawtoothModelFun` and
  `ratDiscModelFun x (breakJump f x)`.
- `ratDisc_case_posud`, `tailBreakJump_case_posud_hyps`, `ratDiscModelFun_case_posud`: Lemma 3.5
  (`\label{lem_case_posud}`), positive and negative window estimates `±d * a_K` for
  `c' * a_K ≤ b ≤ c * a_K` on `stepSawtoothModelFun` and `ratDiscModelFun x (breakJump f x)`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Subsection 3.2, lines 619–738):
  - `\label{lem_case_ud1}` (Lemma 3.4, lines 619–664): `ratDisc_case_ud1`,
    `ratDiscModelFun_case_ud1`.
  - `\label{lem_case_posud}` (Lemma 3.5, lines 668–738): `ratDisc_case_posud`,
    `tailBreakJump_case_posud_hyps`, `ratDiscModelFun_case_posud`.

## Formalization notes

- **Parity choice in the proof of Lemma 3.4 (`\label{lem_case_ud1}`, `arXiv:2303.15992`,
  lines 653–662)**: in the second branch (`∑ A_i = 0`, `∑ c_i (x_i - x_{i-1}) > 0`), the proof
  sets `α₁ = 0` (`K` even) with `q_{K-1} ≡ -1 (mod ∏ s_i)` and writes the `i = 1` term as
  `b c₁ (1 - {r₁ q_{K-1} / s₁})`. By the exact parity of Lemma 3.3
  (`periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen`), the `+1` divisibility term at
  `x₀ = 0` occurs for odd `K` (`α₁ = 1`), whereas even `K` pairs with `q_{K-1} ≡ 1 (mod ∏ s_i)`
  to yield the opposite sign. `ratDisc_case_ud1` proves the statement of Lemma 3.4 using the
  repaired congruences `(K odd, q_{K-1} ≡ -1)` and `(K even, q_{K-1} ≡ 1)`.
- **Sign-insensitive lower bound in the proof of Lemma 3.5 (`\label{lem_case_posud}`,
  `arXiv:2303.15992`, lines 710 and 729–732)**: the proof derives a lower bound on each count for
  `i ≠ 2` and multiplies by `c_i` without tracking the sign of `c_i`. Evaluating every block
  count *exactly* away from the narrow crossing strip around `x_{k₀ - 1} * a_K` and bounding the
  strip uniformly by `O(∑ |w_i|)` avoids any sign assumption on `w_i` and removes the extra
  assumptions `x₁ > 0` and `A₁ ≠ 0`.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2303_15992

/-! ### Local Arithmetic Helpers -/

section ArithmeticHelpers

private lemma rat_num_nonneg_of_cast_nonneg {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) : 0 ≤ q.num :=
  Rat.num_nonneg.mpr (by exact_mod_cast hq)

private lemma rat_cast_eq_nat_div {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) :
    (q : ℝ) = ((q.num.toNat : ℕ) : ℝ) / (q.den : ℝ) := by
  have hnum : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (rat_num_nonneg_of_cast_nonneg hq)
  rw [Rat.cast_def, ← hnum, Int.cast_natCast]

private lemma rat_coprime_toNat {q : ℚ} (hq : (0 : ℝ) ≤ (q : ℝ)) :
    Nat.Coprime q.num.toNat q.den := by
  have h := rat_num_nonneg_of_cast_nonneg hq
  have hnat : q.num.natAbs = q.num.toNat := by omega
  rw [← hnat]; exact q.reduced

private lemma dvd_add_one_of_mod_pred {m M : ℕ} (hM : 2 ≤ M) (hmod : m % M = M - 1) :
    M ∣ m + 1 := by
  have hdiv : M * (m / M) + m % M = m := Nat.div_add_mod m M
  refine ⟨m / M + 1, ?_⟩; rw [mul_add, mul_one]; omega

private lemma div_add_two_le_add_one_div {u aK : ℕ} (haK : (0 : ℝ) < (aK : ℝ)) :
    (u : ℝ) / ((aK : ℝ) + 2) ≤ ((u : ℝ) + 1) / (aK : ℝ) :=
  (div_le_div_of_nonneg_left (Nat.cast_nonneg u) haK (by linarith)).trans
    (div_le_div_of_nonneg_right (by linarith) haK.le)

end ArithmeticHelpers

/-! ### Lemma 3.4: Upper-Density-`1` Block Estimates (`\label{lem_case_ud1}`) -/

section CaseUD1

private lemma fract_rat_mul_of_mod_one {q : ℚ} (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {m M : ℕ} (hqM : q.den ∣ M) (hmod : m % M = 1 % M) :
    Int.fract ((q : ℝ) * (m : ℝ)) = (q : ℝ) := by
  have hm_mod : m % q.den = 1 % q.den := by
    have h1 := congrArg (· % q.den) hmod
    rwa [Nat.mod_mod_of_dvd _ hqM, Nat.mod_mod_of_dvd _ hqM] at h1
  let r : ℕ := q.num.toNat; let s : ℕ := q.den
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := rat_cast_eq_nat_div hq0
  have hrs : r < s := by
    have hlt : (r : ℝ) / (s : ℝ) < 1 := by rwa [← hq_eq]
    exact_mod_cast (div_lt_one hsR).mp hlt
  have hrem : (r * m) % s = r := by
    rw [Nat.mul_mod, hm_mod, ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hrs]
  have hdiv : s * ((r * m) / s) + r = r * m := by
    have := Nat.div_add_mod (r * m) s; rwa [hrem] at this
  have hrew : (q : ℝ) * (m : ℝ) = ((((r * m) / s : ℕ) : ℤ) : ℝ) + (q : ℝ) := by
    rw [hq_eq, Int.cast_natCast]
    have hcast : (s : ℝ) * (((r * m) / s : ℕ) : ℝ) + (r : ℝ) = (r : ℝ) * (m : ℝ) := by
      exact_mod_cast hdiv
    field_simp [hsR.ne']; linarith
  rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨hq0, hq1⟩]

private lemma fract_rat_mul_of_mod_neg_one {q : ℚ} (hq0 : (0 : ℝ) < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {m M : ℕ} (hM : 2 ≤ M) (hqM : q.den ∣ M) (hmod : m % M = M - 1) :
    Int.fract ((q : ℝ) * (m : ℝ)) = 1 - (q : ℝ) := by
  let r : ℕ := q.num.toNat; let s : ℕ := q.den
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_eq : (q : ℝ) = (r : ℝ) / (s : ℝ) := rat_cast_eq_nat_div hq0.le
  have hrs : r < s := by
    have hlt : (r : ℝ) / (s : ℝ) < 1 := by rwa [← hq_eq]
    exact_mod_cast (div_lt_one hsR).mp hlt
  have hr_pos : 1 ≤ r := by
    by_contra hr0; have hr0' : r = 0 := by omega
    rw [hq_eq, hr0'] at hq0; simp at hq0
  obtain ⟨k, hk⟩ := dvd_trans hqM (dvd_add_one_of_mod_pred hM hmod)
  have hrm_add : r * m + r = s * (r * k) := by
    calc r * m + r = r * (m + 1) := by ring
      _ = r * (s * k) := by rw [hk]
      _ = s * (r * k) := by ring
  have hpos_rk : 1 ≤ r * k := by
    by_contra h0
    have hrk0 : r * k = 0 := by omega
    rw [hrk0, mul_zero] at hrm_add
    omega
  have hrew : (q : ℝ) * (m : ℝ) = (((r * k - 1 : ℕ) : ℤ) : ℝ) + (1 - (q : ℝ)) := by
    rw [hq_eq, Int.cast_natCast]
    have h1 : ((r * k : ℕ) : ℝ) = ((r * k - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : r * k = (r * k - 1) + 1)
    have hcast : (r : ℝ) * (m : ℝ) + (r : ℝ) = (s : ℝ) * ((r * k : ℕ) : ℝ) := by
      exact_mod_cast hrm_add
    field_simp [hsR.ne']; nlinarith
  rw [hrew, Int.fract_intCast_add, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]

/-- If the step–sawtooth model observable `stepSawtoothModelFun x A₀ w` satisfies `A₀ ≠ 0` or
`∑ i, w i * (x_i - x_{i-1}) ≠ 0`, then there exist constants `0 < c < 1`, `0 < c'`, `0 ≤ C₀`, and
congruence parameters `(α_j, β_j, γ_j, δ_j)` (`2 ≤ β_j, δ_j`, `α_j < β_j`, `γ_j < δ_j`) giving
linear-in-`b` lower and upper bounds with uniform `O(1)` error for every irrational `α`, every
`1 ≤ K`, and every `b ≤ c * a_K`. -/
theorem ratDisc_case_ud1 {ν : ℕ} {x : Fin ν → ℚ} {A₀ : ℝ} {w : Fin ν → ℝ}
    (hx_mono : StrictMono x)
    (hx01 : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1)
    (hne : A₀ ≠ 0 ∨ ∑ i : Fin ν, w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) ≠ 0) :
    ∃ c c' C₀ : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧ 0 ≤ C₀ ∧
      ∃ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℕ,
        2 ≤ β₁ ∧ α₁ < β₁ ∧ 2 ≤ δ₁ ∧ γ₁ < δ₁ ∧
        2 ≤ β₂ ∧ α₂ < β₂ ∧ 2 ≤ δ₂ ∧ γ₂ < δ₂ ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₁ = α₁ → convDen α (K - 1) % δ₁ = γ₁ →
          (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          (b : ℝ) * c' - C₀ ≤
            periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α 0 (b * convDen α (K - 1))) ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₂ = α₂ → convDen α (K - 1) % δ₂ = γ₂ →
          (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α 0 (b * convDen α (K - 1)) ≤
            -(b : ℝ) * c' + C₀) := by
  let M : ℕ := max 2 (ratBreakDenProd x)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hden_le_M : ∀ i : Fin ν, (x i).den ≤ M := fun i ↦
    (Nat.le_of_dvd (ratBreakDenProd_pos x) (den_dvd_ratBreakDenProd x i)).trans (le_max_right _ _)
  have hprev_le_M : ∀ i : Fin ν, (ratBreakPrev x i).den ≤ M := fun i ↦
    (Nat.le_of_dvd (ratBreakDenProd_pos x)
      (ratBreakPrev_den_dvd_ratBreakDenProd x i)).trans (le_max_right _ _)
  let c : ℝ := 1 / (2 * (M : ℝ) ^ 2)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    have hM2R : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  have hb_for_i : ∀ {α : ℝ} {K b : ℕ} (i : Fin ν),
      (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
      (b : ℝ) ≤ (cfPartQuotNat α K : ℝ) /
        (2 * ((ratBreakPrev x i).den : ℝ) * ((x i).den : ℝ)) := fun {α K b} i hb ↦ by
    have hs1 : (1 : ℝ) ≤ ((ratBreakPrev x i).den : ℝ) := by exact_mod_cast (ratBreakPrev x i).pos
    have hs2 : (1 : ℝ) ≤ ((x i).den : ℝ) := by exact_mod_cast (x i).pos
    have hle1 : ((ratBreakPrev x i).den : ℝ) ≤ (M : ℝ) := by exact_mod_cast hprev_le_M i
    have hle2 : ((x i).den : ℝ) ≤ (M : ℝ) := by exact_mod_cast hden_le_M i
    have hdiv : c ≤ 1 / (2 * ((ratBreakPrev x i).den : ℝ) * ((x i).den : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    calc (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) := hb
      _ ≤ (1 / (2 * ((ratBreakPrev x i).den : ℝ) * ((x i).den : ℝ))) *
            (cfPartQuotNat α K : ℝ) :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
      _ = (cfPartQuotNat α K : ℝ) /
            (2 * ((ratBreakPrev x i).den : ℝ) * ((x i).den : ℝ)) := by ring
  have hstep_eval : ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K)
      (hb : (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ)) (i : Fin ν),
      periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
          α 0 (b * convDen α (K - 1)) =
        (b : ℝ) *
          (Int.fract ((ratBreakPrev x i : ℝ) * convDen α (K - 1)) +
            (if Odd K ∧ (ratBreakPrev x i).den ∣ convDen α (K - 1) then 1 else 0) -
            Int.fract ((x i : ℝ) * convDen α (K - 1)) -
            (if Odd K ∧ (x i).den ∣ convDen α (K - 1) then 1 else 0)) := by
    intro α hα K b hK hb i
    have h1 := rat_cast_eq_nat_div (ratBreakPrev_nonneg hx01 i)
    have h2 := rat_cast_eq_nat_div (hx01 i).1
    have hres := periodicBirkhoffSum_centered_indicator_rat_Ico_mul_convDen hα
      (ratBreakPrev x i).pos (x i).pos (rat_coprime_toNat (ratBreakPrev_nonneg hx01 i))
      (rat_coprime_toNat (hx01 i).1)
      (by rw [← h1, ← h2]; exact ratBreakPrev_le hx_mono hx01 i)
      (by rw [← h2]; exact (hx01 i).2.le) hK (hb_for_i i hb)
    simpa only [← h1, ← h2] using hres
  let D : ℕ := 2 * ratBreakDenProd x
  have hD2 : 2 ≤ D := by have := ratBreakDenProd_pos x; dsimp only [D]; omega
  by_cases hA : A₀ ≠ 0
  · let c' : ℝ := |A₀| * (1 - c) / 2
    have hc'_pos : 0 < c' := div_pos (mul_pos (abs_pos.mpr hA) (sub_pos.mpr hc_lt1)) two_pos
    have hvanish : ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K),
        convDen α (K - 1) % D = 0 → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
        periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α 0 (b * convDen α (K - 1)) =
          A₀ * periodicBirkhoffSum (fun t ↦ Int.fract t - 1 / 2) α 0 (b * convDen α (K - 1)) := by
      intro α hα K b hK hq0 hb; rw [periodicBirkhoffSum_stepSawtoothModelFun]
      suffices hzero : ∑ i : Fin ν, w i * periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ))) α 0 (b * convDen α (K - 1)) = 0 by
        rw [hzero, add_zero]
      have hdvdP : ratBreakDenProd x ∣ convDen α (K - 1) :=
        dvd_trans ⟨2, by ring⟩ (Nat.dvd_of_mod_eq_zero hq0)
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [hstep_eval hα hK hb i]
      have hdvd1 := dvd_trans (ratBreakPrev_den_dvd_ratBreakDenProd x i) hdvdP
      have hdvd2 := dvd_trans (den_dvd_ratBreakDenProd x i) hdvdP
      have hfr_zero : ∀ q : ℚ, q.den ∣ convDen α (K - 1) →
          Int.fract ((q : ℝ) * (convDen α (K - 1) : ℝ)) = 0 := fun q ⟨k, hk⟩ ↦ by
        have hrew : (q : ℝ) * (convDen α (K - 1) : ℝ) = ((q.num * (k : ℤ) : ℤ) : ℝ) := by
          rw [Rat.cast_def, hk]; push_cast; field_simp [Nat.cast_ne_zero.mpr q.pos.ne']
        rw [hrew, Int.fract_intCast]
      rw [hfr_zero _ hdvd1, hfr_zero _ hdvd2]; simp [hdvd1, hdvd2]
    have hsaw_eval : ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K)
        (hb : (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ)),
        (K % 2 = 0 → (b : ℝ) * ((1 - c) / 2) - 1 ≤
            periodicBirkhoffSum (fun t ↦ Int.fract t - 1 / 2) α 0 (b * convDen α (K - 1))) ∧
        (K % 2 = 1 → periodicBirkhoffSum (fun t ↦ Int.fract t - 1 / 2) α 0
            (b * convDen α (K - 1)) ≤ -(b : ℝ) * ((1 - c) / 2) + 1) := by
      intro α hα K b hK hb
      have hba : b ≤ cfPartQuotNat α K := by
        exact_mod_cast hb.trans
          ((mul_le_mul_of_nonneg_right hc_lt1.le (Nat.cast_nonneg _)).trans_eq (one_mul _))
      have hbound := abs_le.mp (abs_periodicBirkhoffSum_sawtooth_mul_convDen_sub_le hα hK hba)
      have haK_pos : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := by
        obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
        exact Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
      have hratio : (b : ℝ) / (cfPartQuotNat α K : ℝ) ≤ c := (div_le_iff₀ haK_pos).mpr hb
      have hmain_ge : (b : ℝ) * ((1 - c) / 2) ≤
          ((b : ℝ) / 2) * (1 - (b : ℝ) / (cfPartQuotNat α K : ℝ)) := by
        have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b; nlinarith
      exact ⟨fun hK0 ↦ by rw [Even.neg_one_pow (Nat.even_iff.mpr hK0), one_mul] at hbound; linarith,
        fun hK1 ↦ by rw [Odd.neg_one_pow (Nat.odd_iff.mpr hK1)] at hbound; linarith⟩
    rcases lt_or_gt_of_ne hA with hA_neg | hA_pos
    · refine ⟨c, c', |A₀|, hc_pos, hc_lt1, hc'_pos, abs_nonneg A₀, 1, 2, 0, D, 0, 2, 0, D,
        le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega, ?_, ?_⟩
      · intro α hα K b hK hK1 hq0 hb; rw [hvanish hα hK hq0 hb]
        have hmul := mul_le_mul_of_nonpos_left ((hsaw_eval hα hK hb).2 hK1) hA_neg.le
        dsimp only [c']; rw [abs_of_neg hA_neg] at *; linarith
      · intro α hα K b hK hK0 hq0 hb; rw [hvanish hα hK hq0 hb]
        have hmul := mul_le_mul_of_nonpos_left ((hsaw_eval hα hK hb).1 hK0) hA_neg.le
        dsimp only [c']; rw [abs_of_neg hA_neg] at *; linarith
    · refine ⟨c, c', |A₀|, hc_pos, hc_lt1, hc'_pos, abs_nonneg A₀, 0, 2, 0, D, 1, 2, 0, D,
        le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega, ?_, ?_⟩
      · intro α hα K b hK hK0 hq0 hb; rw [hvanish hα hK hq0 hb]
        have hmul := mul_le_mul_of_nonneg_left ((hsaw_eval hα hK hb).1 hK0) hA_pos.le
        dsimp only [c']; rw [abs_of_pos hA_pos] at *; linarith
      · intro α hα K b hK hK1 hq0 hb; rw [hvanish hα hK hq0 hb]
        have hmul := mul_le_mul_of_nonneg_left ((hsaw_eval hα hK hb).2 hK1) hA_pos.le
        dsimp only [c']; rw [abs_of_pos hA_pos] at *; linarith
  · push Not at hA
    set μ : ℝ := ∑ i : Fin ν, w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ))
    have hmom_ne : μ ≠ 0 := hne.resolve_left (not_not.mpr hA)
    have hdvd_x : ∀ i : Fin ν, (x i).den ∣ D := fun i ↦
      dvd_trans (den_dvd_ratBreakDenProd x i) ⟨2, by ring⟩
    have hdvd_prev : ∀ i : Fin ν, (ratBreakPrev x i).den ∣ D := fun i ↦
      dvd_trans (ratBreakPrev_den_dvd_ratBreakDenProd x i) ⟨2, by ring⟩
    have heval_odd_neg1 : ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K),
        K % 2 = 1 → convDen α (K - 1) % D = D - 1 → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
        periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α 0 (b * convDen α (K - 1)) =
          (b : ℝ) * μ := by
      intro α hα K b hK hK1 hqD hb
      have hK_odd : Odd K := Nat.odd_iff.mpr hK1
      rw [periodicBirkhoffSum_stepSawtoothModelFun, hA, zero_mul, zero_add]
      have hterm : ∀ i : Fin ν,
          w i * periodicBirkhoffSum
            (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
              ((x i : ℝ) - (ratBreakPrev x i : ℝ))) α 0 (b * convDen α (K - 1)) =
          (b : ℝ) * (w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := fun i ↦ by
        rw [hstep_eval hα hK hb i]
        have hpt : ∀ q : ℚ, (0 : ℝ) ≤ (q : ℝ) → (q : ℝ) < 1 → q.den ∣ D →
            Int.fract ((q : ℝ) * (convDen α (K - 1) : ℝ)) +
              (if Odd K ∧ q.den ∣ convDen α (K - 1) then (1 : ℝ) else 0) =
              1 - (q : ℝ) := fun q hq0 hq1 hqD' ↦ by
          rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
          · have hq0' : q = 0 := by exact_mod_cast hq_zero.symm
            rw [hq0']; simp [hK_odd]
          · have hndvd : ¬ q.den ∣ convDen α (K - 1) := by
              intro hd
              have hq_ge2 : 2 ≤ q.den := by
                by_contra h1; have hden1 : q.den = 1 := by have := q.pos; omega
                have hq_eq := rat_cast_eq_nat_div hq_pos.le; rw [hden1] at hq_eq
                have hnum0 : q.num.toNat = 0 := by
                  have hlt : (q.num.toNat : ℝ) < 1 := by simpa [hq_eq] using hq1
                  have : q.num.toNat < 1 := by exact_mod_cast hlt
                  omega
                rw [hnum0] at hq_eq; simp at hq_eq
                linarith [show (q : ℝ) = 0 from by exact_mod_cast hq_eq]
              have h1 := dvd_trans hqD' (dvd_add_one_of_mod_pred hD2 hqD)
              have := Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right hd).mp h1); omega
            rw [fract_rat_mul_of_mod_neg_one hq_pos hq1 hD2 hqD' hqD]; simp [hndvd]
        rw [show Int.fract ((ratBreakPrev x i : ℝ) * (convDen α (K - 1) : ℝ)) +
            (if Odd K ∧ (ratBreakPrev x i).den ∣ convDen α (K - 1) then (1 : ℝ) else 0) -
            Int.fract ((x i : ℝ) * (convDen α (K - 1) : ℝ)) -
            (if Odd K ∧ (x i).den ∣ convDen α (K - 1) then (1 : ℝ) else 0) =
            (Int.fract ((ratBreakPrev x i : ℝ) * (convDen α (K - 1) : ℝ)) +
              (if Odd K ∧ (ratBreakPrev x i).den ∣ convDen α (K - 1) then (1 : ℝ) else 0)) -
            (Int.fract ((x i : ℝ) * (convDen α (K - 1) : ℝ)) +
              (if Odd K ∧ (x i).den ∣ convDen α (K - 1) then (1 : ℝ) else 0)) by ring,
          hpt (ratBreakPrev x i) (ratBreakPrev_nonneg hx01 i)
            ((ratBreakPrev_le hx_mono hx01 i).trans_lt (hx01 i).2) (hdvd_prev i),
          hpt (x i) (hx01 i).1 (hx01 i).2 (hdvd_x i)]
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
    have heval_even_pos1 : ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K),
        K % 2 = 0 → convDen α (K - 1) % D = 1 → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
        periodicBirkhoffSum (stepSawtoothModelFun x A₀ w) α 0 (b * convDen α (K - 1)) =
          -(b : ℝ) * μ := by
      intro α hα K b hK hK0 hqD hb
      have hK_not_odd : ¬ Odd K := Nat.not_odd_iff_even.mpr (Nat.even_iff.mpr hK0)
      have hqD' : convDen α (K - 1) % D = 1 % D := by rwa [Nat.mod_eq_of_lt (by omega : 1 < D)]
      rw [periodicBirkhoffSum_stepSawtoothModelFun, hA, zero_mul, zero_add]
      have hterm : ∀ i : Fin ν,
          w i * periodicBirkhoffSum
            (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
              ((x i : ℝ) - (ratBreakPrev x i : ℝ))) α 0 (b * convDen α (K - 1)) =
          -(b : ℝ) * (w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := fun i ↦ by
        rw [hstep_eval hα hK hb i]
        simp only [hK_not_odd, false_and, ↓reduceIte, add_zero, sub_zero]
        rw [fract_rat_mul_of_mod_one (ratBreakPrev_nonneg hx01 i)
            ((ratBreakPrev_le hx_mono hx01 i).trans_lt (hx01 i).2) (hdvd_prev i) hqD',
          fract_rat_mul_of_mod_one (hx01 i).1 (hx01 i).2 (hdvd_x i) hqD']
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.mul_sum]
    rcases lt_or_gt_of_ne hmom_ne with hμ_neg | hμ_pos
    · refine ⟨c, |μ|, 0, hc_pos, hc_lt1, abs_pos.mpr hmom_ne, le_rfl, 0, 2, 1, D, 1, 2, D - 1, D,
        le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega,
        fun hα _ _ hK hK0 hq1 hb ↦ by
          rw [heval_even_pos1 hα hK hK0 hq1 hb, abs_of_neg hμ_neg]; linarith,
        fun hα _ _ hK hK1 hqneg hb ↦ by
          rw [heval_odd_neg1 hα hK hK1 hqneg hb, abs_of_neg hμ_neg]; linarith⟩
    · refine ⟨c, |μ|, 0, hc_pos, hc_lt1, abs_pos.mpr hmom_ne, le_rfl, 1, 2, D - 1, D, 0, 2, 1, D,
        le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega,
        fun hα _ _ hK hK1 hqneg hb ↦ by
          rw [heval_odd_neg1 hα hK hK1 hqneg hb, abs_of_pos hμ_pos]; linarith,
        fun hα _ _ hK hK0 hq1 hb ↦ by
          rw [heval_even_pos1 hα hK hK0 hq1 hb, abs_of_pos hμ_pos]; linarith⟩

/-- Direct specialization of `ratDisc_case_ud1` to `ratDiscModelFun x (breakJump f x)` under
`HasRatBreakDecomp f x h` and `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0`. -/
theorem ratDiscModelFun_case_ud1 {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h)
    (hne : totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0) :
    ∃ c c' C₀ : ℝ, 0 < c ∧ c < 1 ∧ 0 < c' ∧ 0 ≤ C₀ ∧
      ∃ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℕ,
        2 ≤ β₁ ∧ α₁ < β₁ ∧ 2 ≤ δ₁ ∧ γ₁ < δ₁ ∧ 2 ≤ β₂ ∧ α₂ < β₂ ∧ 2 ≤ δ₂ ∧ γ₂ < δ₂ ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₁ = α₁ → convDen α (K - 1) % δ₁ = γ₁ →
          (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          (b : ℝ) * c' - C₀ ≤
            periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α 0 (b * convDen α (K - 1))) ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K →
          K % β₂ = α₂ → convDen α (K - 1) % δ₂ = γ₂ →
          (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α 0 (b * convDen α (K - 1)) ≤
            -(b : ℝ) * c' + C₀) := by
  obtain ⟨_, _, hx_mono, hx01, _, _, _, _⟩ := hf
  have hne' : totalBreakJump f x ≠ 0 ∨
      ∑ i : Fin ν, tailBreakJump f x i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) ≠ 0 := by
    rwa [← tailJumpMoment_def]
  simpa only [ratDiscModelFun_breakJump_eq_stepSawtoothModelFun_fun] using
    ratDisc_case_ud1 hx_mono hx01 hne'

end CaseUD1

/-! ### Lemma 3.5: Positive-Upper-Density Window Estimates (`\label{lem_case_posud}`) -/

section CasePosUD

/-- Under `A₀ = 0`, `w 0 = 0`, `∃ i, w i ≠ 0`, and `∑ i, w i * (x_i - x_{i-1}) = 0`, there exist
constants `0 < c' < c < 1`, `0 < d`, threshold `A_min : ℕ`, and congruence parameters
`(α_j, β_j, γ_j, δ_j)` (`2 ≤ β_j, δ_j`, `α_j < β_j`, `γ_j < δ_j`) giving linear-in-`a_K` positive
and negative bounds across `c' * a_K ≤ b ≤ c * a_K` whenever `A_min ≤ cfPartQuotNat α K`. -/
theorem ratDisc_case_posud {ν : ℕ} {x : Fin ν → ℚ} {w : Fin ν → ℝ}
    (hν : 1 ≤ ν) (hx_mono : StrictMono x)
    (hx01 : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1)
    (hw0 : w ⟨0, by omega⟩ = 0)
    (hw_ne : ∃ i : Fin ν, w i ≠ 0)
    (hmom0 : ∑ i : Fin ν, w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) = 0) :
    ∃ c c' d : ℝ, 0 < c' ∧ c' < c ∧ c < 1 ∧ 0 < d ∧ ∃ A_min : ℕ,
      ∃ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℕ,
        2 ≤ β₁ ∧ α₁ < β₁ ∧ 2 ≤ δ₁ ∧ γ₁ < δ₁ ∧
        2 ≤ β₂ ∧ α₂ < β₂ ∧ 2 ≤ δ₂ ∧ γ₂ < δ₂ ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
          K % β₁ = α₁ → convDen α (K - 1) % δ₁ = γ₁ →
          c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          d * (cfPartQuotNat α K : ℝ) ≤
            periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α 0 (b * convDen α (K - 1))) ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
          K % β₂ = α₂ → convDen α (K - 1) % δ₂ = γ₂ →
          c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α 0 (b * convDen α (K - 1)) ≤
            -d * (cfPartQuotNat α K : ℝ)) := by
  classical
  let nzSet : Set ℕ := {k : ℕ | ∃ hk : k < ν, w ⟨k, hk⟩ ≠ 0}
  have hnz_ne : nzSet.Nonempty := by obtain ⟨i, hi⟩ := hw_ne; exact ⟨i.1, i.2, hi⟩
  let k₀ : ℕ := sInf nzSet
  obtain ⟨hk₀_lt, hwk₀_ne⟩ := Nat.sInf_mem hnz_ne
  have hk₀_min : ∀ i : Fin ν, i.1 < k₀ → w i = 0 := fun i hi ↦ by
    by_contra hne'; have := Nat.sInf_le (show i.1 ∈ nzSet from ⟨i.2, hne'⟩); omega
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0; have hk0 : k₀ = 0 := by omega
    apply hwk₀_ne; convert hw0 using 2; exact Fin.ext hk0
  let i₀ : Fin ν := ⟨k₀, hk₀_lt⟩
  let a : ℝ := (ratBreakPrev x i₀ : ℝ)
  let b_hi : ℝ := (x i₀ : ℝ)
  have ha_nonneg : 0 ≤ a := ratBreakPrev_nonneg hx01 i₀
  have ha_lt_b : a < b_hi := ratBreakPrev_lt_of_pos hx_mono hk₀_pos
  have hb_lt1 : b_hi < 1 := (hx01 i₀).2
  have hb_pos : 0 < b_hi := ha_nonneg.trans_lt ha_lt_b
  have hge_x : ∀ i : Fin ν, k₀ ≤ i.1 → b_hi ≤ (x i : ℝ) := fun i hi ↦
    Rat.cast_le.mpr (hx_mono.monotone (show i₀ ≤ i from hi))
  have hge_prev : ∀ i : Fin ν, k₀ < i.1 → b_hi ≤ (ratBreakPrev x i : ℝ) := fun i hi ↦ by
    have hi0 : i.1 ≠ 0 := by omega
    rw [coe_ratBreakPrev, dite_eq_right_iff.mpr fun h ↦ absurd h hi0]
    exact Rat.cast_le.mpr (hx_mono.monotone (by simp [Fin.le_def, i₀]; omega))
  let D : ℕ := 2 * ratBreakDenProd x
  have hD2 : 2 ≤ D := by have := ratBreakDenProd_pos x; dsimp only [D]; omega
  have hdvd_x : ∀ i : Fin ν, (x i).den ∣ D := fun i ↦
    dvd_trans (den_dvd_ratBreakDenProd x i) ⟨2, by ring⟩
  have hdvd_prev : ∀ i : Fin ν, (ratBreakPrev x i).den ∣ D := fun i ↦
    dvd_trans (ratBreakPrev_den_dvd_ratBreakDenProd x i) ⟨2, by ring⟩
  let W : ℝ := ∑ i : Fin ν, |w i|
  have hblock_bound : ∀ {α : ℝ} (hα : Irrational α) {K u : ℕ} (hK : 1 ≤ K),
      |periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
        (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1))| ≤ 4 * W := by
    intro α hα K u _
    rw [periodicBirkhoffSum_stepSawtoothModelFun, zero_mul, zero_add]
    calc |∑ i : Fin ν, w i * periodicBirkhoffSum
            (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
              ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
            α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1))|
        ≤ ∑ i : Fin ν, |w i * periodicBirkhoffSum
            (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
              ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
            α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin ν, |w i| * 4 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_single_block_indicator_Ico_le hα (K - 1) u) (abs_nonneg _)
      _ = 4 * W := by rw [← Finset.sum_mul, mul_comm]
  have hcombine_sign : ∀ {α : ℝ} {K u : ℕ} (sgn : ℝ),
      (∀ i : Fin ν, k₀ < i.1 →
        periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
          α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
          -sgn * ((x i : ℝ) - (ratBreakPrev x i : ℝ))) →
      ∀ val_i₀ : ℝ,
      periodicBirkhoffSum
        (fun t ↦ (Set.Ico (ratBreakPrev x i₀ : ℝ) (x i₀ : ℝ)).indicator 1 (Int.fract t) -
          ((x i₀ : ℝ) - (ratBreakPrev x i₀ : ℝ)))
        α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
        val_i₀ - sgn * ((x i₀ : ℝ) - (ratBreakPrev x i₀ : ℝ)) →
      periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
        (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = w i₀ * val_i₀ := by
    intro α K u sgn hgt_eval val_i₀ hi₀_eq
    rw [periodicBirkhoffSum_stepSawtoothModelFun, zero_mul, zero_add]
    have hterm : ∀ i : Fin ν,
        w i * periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
          α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
        (if i = i₀ then w i₀ * val_i₀ else 0) -
          sgn * (w i * ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := fun i ↦ by
      rcases lt_trichotomy i.1 k₀ with hlt | heq | hgt
      · have hne : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
        rw [hk₀_min i hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
      · have hEq : i = i₀ := Fin.ext heq
        subst hEq; rw [hi₀_eq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
      · have hne : i ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp only [i₀] at this; omega
        rw [hgt_eval i hgt, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_sub_distrib, ← Finset.mul_sum, hmom0,
      mul_zero, sub_zero, Finset.sum_ite_eq' Finset.univ i₀,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i₀) h]
  have hsum_single_odd : ∀ {α : ℝ} (hα : Irrational α) {K u : ℕ} (hK : 1 ≤ K),
      Odd K → convDen α (K - 1) % D = 1 → ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < b_hi →
      (a = 0 → periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = w i₀) ∧
      (0 < a → ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < a →
        periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = 0) ∧
      (0 < a → a < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) →
        periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = w i₀) := by
    intro α hα K u hK hK_odd hq1 hu_hi
    have hq1' : convDen α (K - 1) % D = 1 % D := by rwa [Nat.mod_eq_of_lt (by omega : 1 < D)]
    have haK_pos : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := by
      obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
      exact Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
    have hu_lt1 : (u : ℝ) + 1 < (cfPartQuotNat α K : ℝ) :=
      (div_lt_one haK_pos).mp (hu_hi.trans hb_lt1)
    have hgt_eval : ∀ i : Fin ν, k₀ < i.1 →
        periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
          α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
          -(1 : ℝ) * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) := fun i hi ↦ by
      have hprev_ge := hge_prev i hi; have hx_ge := hge_x i hi.le
      rw [periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one hα
        (ratBreakPrev_nonneg hx01 i) (ratBreakPrev_le hx_mono hx01 i) (hx01 i).2
        hK hK_odd (hdvd_prev i) (hdvd_x i) hq1' hu_lt1
        (Or.inr (Or.inl (hu_hi.trans_le hprev_ge))) (Or.inr (Or.inl (hu_hi.trans_le hx_ge))),
        ite_eq_left_iff.mpr (fun h ↦ absurd ⟨(hb_pos.trans_le hx_ge).ne', hu_hi.trans_le hx_ge⟩ h),
        ite_eq_left_iff.mpr (fun h ↦
          absurd ⟨(hb_pos.trans_le hprev_ge).ne', hu_hi.trans_le hprev_ge⟩ h)]
      ring
    have hi₀_eval := fun hsh ↦ periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_odd_one
      hα (ratBreakPrev_nonneg hx01 i₀) (ratBreakPrev_le hx_mono hx01 i₀) (hx01 i₀).2
      hK hK_odd (hdvd_prev i₀) (hdvd_x i₀) hq1' hu_lt1 hsh (Or.inr (Or.inl hu_hi))
    refine ⟨fun ha0 ↦ ?_, fun ha_pos hbelow ↦ ?_, fun ha_pos habove ↦ ?_⟩
    · simpa only [mul_one] using hcombine_sign 1 hgt_eval 1 (by
        rw [hi₀_eval (Or.inl ha0), ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb_pos.ne', hu_hi⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd ha0 h.1]; ring)
    · simpa only [mul_zero] using hcombine_sign 1 hgt_eval 0 (by
        rw [hi₀_eval (Or.inr (Or.inl hbelow)),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb_pos.ne', hu_hi⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨ha_pos.ne', hbelow⟩ h]; ring)
    · have hnot_below : ¬ ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < a := by
        linarith [div_add_two_le_add_one_div (u := u) haK_pos]
      simpa only [mul_one] using hcombine_sign 1 hgt_eval 1 (by
        rw [hi₀_eval (Or.inr (Or.inr habove)),
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hb_pos.ne', hu_hi⟩ h,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 hnot_below]; ring)
  have hsum_single_even : ∀ {α : ℝ} (hα : Irrational α) {K u : ℕ} (hK : 1 ≤ K),
      Even K → convDen α (K - 1) % D = D - 1 → ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < b_hi →
      (a = 0 → periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = -w i₀) ∧
      (0 < a → ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < a →
        periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = 0) ∧
      (0 < a → a < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) →
        periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
          (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = -w i₀) := by
    intro α hα K u hK hK_even hqneg hu_hi
    have haK_pos : (0 : ℝ) < (cfPartQuotNat α K : ℝ) := by
      obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
      exact Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
    have hu_lt1 : (u : ℝ) + 1 < (cfPartQuotNat α K : ℝ) :=
      (div_lt_one haK_pos).mp (hu_hi.trans hb_lt1)
    have hratio_le := div_add_two_le_add_one_div (u := u) haK_pos
    have hgt_eval : ∀ i : Fin ν, k₀ < i.1 →
        periodicBirkhoffSum
          (fun t ↦ (Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator 1 (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ)))
          α (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) =
          -(-1 : ℝ) * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) := fun i hi ↦ by
      have hprev_ge := hge_prev i hi; have hx_ge := hge_x i hi.le
      rw [periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one hα
        (ratBreakPrev_nonneg hx01 i) (ratBreakPrev_le hx_mono hx01 i) (hx01 i).2
        hK hK_even hD2 (hdvd_prev i) (hdvd_x i) hqneg hu_lt1
        (Or.inr (Or.inl (hu_hi.trans_le hprev_ge))) (Or.inr (Or.inl (hu_hi.trans_le hx_ge))),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2, hu_hi.trans_le hx_ge]),
        ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2, hu_hi.trans_le hprev_ge]),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hb_pos.trans_le hx_ge).ne' h),
        ite_eq_left_iff.mpr (fun h ↦ absurd (hb_pos.trans_le hprev_ge).ne' h)]
      ring
    have hi₀_eval := fun hsh ↦
      periodicBirkhoffSum_centered_indicator_rat_Ico_single_block_even_neg_one hα
        (ratBreakPrev_nonneg hx01 i₀) (ratBreakPrev_le hx_mono hx01 i₀) (hx01 i₀).2
        hK hK_even hD2 (hdvd_prev i₀) (hdvd_x i₀) hqneg hu_lt1 hsh (Or.inr (Or.inl hu_hi))
    have hnot_b : ¬ (x i₀ : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) := by
      change ¬ b_hi < _; linarith
    refine ⟨fun ha0 ↦ ?_, fun ha_pos hbelow ↦ ?_, fun ha_pos habove ↦ ?_⟩
    · simpa only [mul_neg_one] using hcombine_sign (-1) hgt_eval (-1) (by
        rw [hi₀_eval (Or.inl ha0), ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot_b),
          ite_eq_right_iff.mpr (fun h ↦ absurd ha0 h.1),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb_pos.ne' h),
          ite_eq_right_iff.mpr (fun h ↦ absurd ha0 h)]; ring)
    · have hnot_a : ¬ (ratBreakPrev x i₀ : ℝ) < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) := by
        change ¬ a < _; linarith
      simpa only [mul_zero] using hcombine_sign (-1) hgt_eval 0 (by
        rw [hi₀_eval (Or.inr (Or.inl hbelow)), ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot_b),
          ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot_a),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb_pos.ne' h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha_pos.ne' h)]; ring)
    · simpa only [mul_neg_one] using hcombine_sign (-1) hgt_eval (-1) (by
        rw [hi₀_eval (Or.inr (Or.inr habove)), ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hnot_b),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ha_pos.ne', habove⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hb_pos.ne' h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ha_pos.ne' h)]; ring)
  let c' : ℝ := (a + b_hi) / 2; let c : ℝ := (a + 3 * b_hi) / 4
  have hc'_pos : 0 < c' := by dsimp only [c']; linarith
  have hc'_lt_c : c' < c := by dsimp only [c', c]; linarith
  have hc_lt1 : c < 1 := by dsimp only [c]; linarith
  let d : ℝ := |w i₀| * (b_hi - a) / 8
  have hd_pos : 0 < d :=
    div_pos (mul_pos (abs_pos.mpr hwk₀_ne) (sub_pos.mpr ha_lt_b)) (by norm_num)
  let A_min : ℕ := max (Nat.ceil (8 / (b_hi - a)) + 1)
    (Nat.ceil ((64 * W + 32 * |w i₀|) / (|w i₀| * (b_hi - a))) + 10)
  have hsum_window : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      ∀ {α : ℝ} (hα : Irrational α) {K b : ℕ} (hK : 1 ≤ K) (hA : A_min ≤ cfPartQuotNat α K),
      (∀ u < b, ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < b_hi →
        (a = 0 → periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
            (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = sgn * w i₀) ∧
        (0 < a → ((u : ℝ) + 1) / (cfPartQuotNat α K : ℝ) < a →
          periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
            (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = 0) ∧
        (0 < a → a < (u : ℝ) / ((cfPartQuotNat α K : ℝ) + 2) →
          periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
            (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1)) = sgn * w i₀)) →
      c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
      (0 < sgn * w i₀ → d * (cfPartQuotNat α K : ℝ) ≤
          periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α 0 (b * convDen α (K - 1))) ∧
      (sgn * w i₀ < 0 → periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α 0
          (b * convDen α (K - 1)) ≤ -d * (cfPartQuotNat α K : ℝ)) := by
    intro sgn hsgn α hα K b hK hA hblk hblo hbhi
    set aK : ℕ := cfPartQuotNat α K
    have haK_pos : (0 : ℝ) < (aK : ℝ) := by
      obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_add_of_le' hK
      exact Nat.cast_pos.mpr (one_le_cfPartQuotNat_succ hα ℓ)
    have hA1 : 8 / (b_hi - a) < (aK : ℝ) := by
      have hcast : ((Nat.ceil (8 / (b_hi - a)) : ℕ) : ℝ) + 1 ≤ (aK : ℝ) := by
        exact_mod_cast (le_max_left _ _).trans hA
      linarith [Nat.le_ceil (8 / (b_hi - a))]
    have hA2 : (64 * W + 32 * |w i₀|) / (|w i₀| * (b_hi - a)) + 10 ≤ (aK : ℝ) := by
      have hcast : ((Nat.ceil ((64 * W + 32 * |w i₀|) / (|w i₀| * (b_hi - a))) : ℕ) : ℝ) + 10 ≤
          (aK : ℝ) := by exact_mod_cast (le_max_right _ _).trans hA
      linarith [Nat.le_ceil ((64 * W + 32 * |w i₀|) / (|w i₀| * (b_hi - a)))]
    have hu_hi_all : ∀ u < b, ((u : ℝ) + 1) / (aK : ℝ) < b_hi := fun u hu ↦ by
      rw [div_lt_iff₀ haK_pos]
      have hu1 : (u : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hu
      have hmul := (div_lt_iff₀ (sub_pos.mpr ha_lt_b)).mp hA1
      have hc_eq : c * (aK : ℝ) = b_hi * (aK : ℝ) - (b_hi - a) / 4 * (aK : ℝ) := by
        dsimp only [c]; ring
      linarith
    rw [periodicBirkhoffSum_mul_eq_sum_blocks]
    let B_val : ℕ → ℝ := fun u ↦ periodicBirkhoffSum (stepSawtoothModelFun x 0 w) α
      (((u * convDen α (K - 1) : ℕ) : ℝ) * α) (convDen α (K - 1))
    have habs_sw : |sgn * w i₀| = |w i₀| := by
      rw [abs_mul]; rcases hsgn with rfl | rfl <;> simp
    have hdiff_bound : ∀ u ∈ Finset.range b,
        |B_val u - (if a * ((aK : ℝ) + 2) < (u : ℝ) then sgn * w i₀ else 0)| ≤
          if (u : ℝ) + 1 < a * (aK : ℝ) ∨ a * ((aK : ℝ) + 2) < (u : ℝ) then 0
          else 4 * W + |w i₀| := by
      intro u hu
      have hu_lt : u < b := Finset.mem_range.mp hu; have hu_hi := hu_hi_all u hu_lt
      rcases eq_or_lt_of_le ha_nonneg with ha0 | ha_pos
      · have ha0' : a = 0 := ha0.symm; have hval := (hblk u hu_lt hu_hi).1 ha0'
        by_cases hu0 : u = 0
        · subst hu0
          simp only [ha0', zero_mul, Nat.cast_zero, lt_self_iff_false, ↓reduceIte, sub_zero,
            zero_add, not_lt.mpr zero_le_one, or_self]
          exact (hblock_bound hα hK).trans (by linarith [abs_nonneg (w i₀)])
        · have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
          rw [ha0', zero_mul, ite_eq_left_iff.mpr (fun h ↦ absurd hu_pos h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr hu_pos) h)]
          change |B_val u - sgn * w i₀| ≤ 0
          rw [show B_val u = sgn * w i₀ from hval, sub_self, abs_zero]
      · by_cases hbelow : (u : ℝ) + 1 < a * (aK : ℝ)
        · rw [ite_eq_right_iff.mpr (fun h ↦ by linarith),
            ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl hbelow) h), sub_zero]
          have hval := (hblk u hu_lt hu_hi).2.1 ha_pos ((div_lt_iff₀ haK_pos).mpr hbelow)
          change |B_val u| ≤ 0; rw [show B_val u = 0 from hval, abs_zero]
        · by_cases habove : a * ((aK : ℝ) + 2) < (u : ℝ)
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd habove h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr habove) h)]
            have hval := (hblk u hu_lt hu_hi).2.2 ha_pos ((lt_div_iff₀ (by positivity)).mpr habove)
            change |B_val u - sgn * w i₀| ≤ 0
            rw [show B_val u = sgn * w i₀ from hval, sub_self, abs_zero]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h habove),
              ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨hbelow, habove⟩)), sub_zero]
            exact (hblock_bound hα hK).trans (by linarith [abs_nonneg (w i₀)])
    let strip : Finset ℕ := (Finset.range b).filter
      (fun u ↦ ¬ ((u : ℝ) + 1 < a * (aK : ℝ) ∨ a * ((aK : ℝ) + 2) < (u : ℝ)))
    let main : Finset ℕ := (Finset.range b).filter (fun u ↦ a * ((aK : ℝ) + 2) < (u : ℝ))
    have hstrip_card : (strip.card : ℝ) ≤ 4 := by
      let lo : ℕ := Nat.floor (a * (aK : ℝ)) - 1
      have hsub : strip ⊆ Finset.Icc lo (lo + 3) := fun u hu ↦ by
        simp only [strip, Finset.mem_filter, not_or, not_lt] at hu; obtain ⟨_, h1, h2⟩ := hu
        have hfl_le : (Nat.floor (a * (aK : ℝ)) : ℝ) ≤ a * (aK : ℝ) :=
          Nat.floor_le (by positivity)
        have hlt_fl : a * (aK : ℝ) < (Nat.floor (a * (aK : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
        have ha_lt1 : a < 1 := ha_lt_b.trans hb_lt1
        have hu_ge : lo ≤ u := by
          have : Nat.floor (a * (aK : ℝ)) ≤ u + 1 := by exact_mod_cast hfl_le.trans h1
          dsimp only [lo]; omega
        have hu_le : u ≤ lo + 3 := by
          have : u < Nat.floor (a * (aK : ℝ)) + 3 := by
            exact_mod_cast (by linarith : (u : ℝ) < (Nat.floor (a * (aK : ℝ)) : ℝ) + 3)
          dsimp only [lo]; omega
        exact Finset.mem_Icc.mpr ⟨hu_ge, hu_le⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hmain_card : ((b_hi - a) / 2 * (aK : ℝ) - 4) ≤ (main.card : ℝ) := by
      let u0 : ℕ := Nat.floor (a * ((aK : ℝ) + 2)) + 1
      have hsub : Finset.Ico u0 b ⊆ main := fun u hu ↦ by
        obtain ⟨hu1, hu2⟩ := Finset.mem_Ico.mp hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu2, ?_⟩
        have hlt := Nat.lt_floor_add_one (a * ((aK : ℝ) + 2))
        have hu1R : (u0 : ℝ) ≤ (u : ℝ) := Nat.cast_le.mpr hu1
        dsimp only [u0] at hu1R; push_cast at hu1R; linarith
      have hu0_le : (u0 : ℝ) ≤ a * (aK : ℝ) + 4 := by
        have hfl := Nat.floor_le (by positivity : 0 ≤ a * ((aK : ℝ) + 2))
        have ha_lt1 : a < 1 := ha_lt_b.trans hb_lt1
        dsimp only [u0]; push_cast; linarith
      have hc'_eq : c' * (aK : ℝ) = a * (aK : ℝ) + (b_hi - a) / 2 * (aK : ℝ) := by
        dsimp only [c']; ring
      have hu0_le_b : u0 ≤ b := by
        have hmul := (div_lt_iff₀ (sub_pos.mpr ha_lt_b)).mp hA1
        exact_mod_cast (by linarith : (u0 : ℝ) ≤ (b : ℝ))
      have hcard_R : (b : ℝ) - (u0 : ℝ) ≤ (main.card : ℝ) := by
        have hcard_ge : b - u0 ≤ main.card := by
          rw [← Nat.card_Ico u0 b]; exact Finset.card_le_card hsub
        have := Nat.cast_le (α := ℝ).mpr hcard_ge; rwa [Nat.cast_sub hu0_le_b] at this
      linarith
    have htotal_err :
        |(∑ u ∈ Finset.range b, B_val u) - (main.card : ℝ) * (sgn * w i₀)| ≤
          16 * W + 4 * |w i₀| := by
      have hmain_sum : (∑ u ∈ Finset.range b,
          (if a * ((aK : ℝ) + 2) < (u : ℝ) then sgn * w i₀ else 0)) =
          (main.card : ℝ) * (sgn * w i₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [← hmain_sum, ← Finset.sum_sub_distrib]
      calc |∑ u ∈ Finset.range b,
              (B_val u - if a * ((aK : ℝ) + 2) < (u : ℝ) then sgn * w i₀ else 0)|
          ≤ ∑ u ∈ Finset.range b,
              |B_val u - if a * ((aK : ℝ) + 2) < (u : ℝ) then sgn * w i₀ else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ u ∈ Finset.range b,
              (if (u : ℝ) + 1 < a * (aK : ℝ) ∨ a * ((aK : ℝ) + 2) < (u : ℝ) then (0 : ℝ)
                else 4 * W + |w i₀|) := Finset.sum_le_sum hdiff_bound
        _ = ∑ u ∈ strip, (4 * W + |w i₀|) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases h : (u : ℝ) + 1 < a * (aK : ℝ) ∨ a * ((aK : ℝ) + 2) < (u : ℝ) <;> simp [h]
        _ = (strip.card : ℝ) * (4 * W + |w i₀|) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (4 * W + |w i₀|) := mul_le_mul_of_nonneg_right hstrip_card (by positivity)
        _ = 16 * W + 4 * |w i₀| := by ring
    have herr_le : 16 * W + 8 * |w i₀| ≤ 3 * d * (aK : ℝ) := by
      have hdenom_pos : 0 < |w i₀| * (b_hi - a) :=
        mul_pos (abs_pos.mpr hwk₀_ne) (sub_pos.mpr ha_lt_b)
      have hmul : 64 * W + 32 * |w i₀| ≤ (aK : ℝ) * (|w i₀| * (b_hi - a)) :=
        (div_le_iff₀ hdenom_pos).mp (by linarith)
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hw0' : 0 ≤ |w i₀| := abs_nonneg _
      dsimp only [d]; linarith
    have hbound' := abs_le.mp htotal_err
    constructor
    · intro hpos
      have hsw_eq : sgn * w i₀ = |w i₀| := by rw [← habs_sw, abs_of_pos hpos]
      have hprod : ((b_hi - a) / 2 * (aK : ℝ) - 4) * |w i₀| ≤
          (main.card : ℝ) * (sgn * w i₀) := by
        rw [hsw_eq]; exact mul_le_mul_of_nonneg_right hmain_card (abs_nonneg _)
      dsimp only [d] at herr_le ⊢; linarith
    · intro hneg
      have hsw_eq : sgn * w i₀ = -|w i₀| := by linarith [abs_of_neg hneg, habs_sw]
      have hprod : (main.card : ℝ) * (sgn * w i₀) ≤
          -((b_hi - a) / 2 * (aK : ℝ) - 4) * |w i₀| := by
        rw [hsw_eq]; linarith [mul_le_mul_of_nonneg_right hmain_card (abs_nonneg (w i₀))]
      dsimp only [d] at herr_le ⊢; linarith
  rcases lt_or_gt_of_ne hwk₀_ne with hwk_neg | hwk_pos
  · refine ⟨c, c', d, hc'_pos, hc'_lt_c, hc_lt1, hd_pos, A_min,
      0, 2, D - 1, D, 1, 2, 1, D,
      le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega, ?_, ?_⟩
    · intro α hα K b hK hA hK0 hqneg hblo hbhi
      exact (hsum_window (-1) (Or.inr rfl) hα hK hA (fun u _ hu_hi ↦ by
        simpa only [neg_one_mul] using
          hsum_single_even hα hK (Nat.even_iff.mpr hK0) hqneg hu_hi) hblo hbhi).1 (by linarith)
    · intro α hα K b hK hA hK1 hq1 hblo hbhi
      exact (hsum_window 1 (Or.inl rfl) hα hK hA (fun u _ hu_hi ↦ by
        simpa only [one_mul] using
          hsum_single_odd hα hK (Nat.odd_iff.mpr hK1) hq1 hu_hi) hblo hbhi).2 (by linarith)
  · refine ⟨c, c', d, hc'_pos, hc'_lt_c, hc_lt1, hd_pos, A_min,
      1, 2, 1, D, 0, 2, D - 1, D,
      le_rfl, by omega, hD2, by omega, le_rfl, by omega, hD2, by omega, ?_, ?_⟩
    · intro α hα K b hK hA hK1 hq1 hblo hbhi
      exact (hsum_window 1 (Or.inl rfl) hα hK hA (fun u _ hu_hi ↦ by
        simpa only [one_mul] using
          hsum_single_odd hα hK (Nat.odd_iff.mpr hK1) hq1 hu_hi) hblo hbhi).1 (by linarith)
    · intro α hα K b hK hA hK0 hqneg hblo hbhi
      exact (hsum_window (-1) (Or.inr rfl) hα hK hA (fun u _ hu_hi ↦ by
        simpa only [neg_one_mul] using
          hsum_single_even hα hK (Nat.even_iff.mpr hK0) hqneg hu_hi) hblo hbhi).2 (by linarith)

/-- Bridge lemma: whenever `HasRatBreakDecomp f x h` holds with vanishing total jump
`totalBreakJump f x = 0` and vanishing tail-jump moment `tailJumpMoment f x = 0`, the tail-jump
weights `w = tailBreakJump f x` satisfy every precondition of `ratDisc_case_posud`. -/
theorem tailBreakJump_case_posud_hyps {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0) :
    1 ≤ ν ∧ StrictMono x ∧ (∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
      tailBreakJump f x ⟨0, by have := hf.2.1; omega⟩ = 0 ∧
      (∃ i : Fin ν, tailBreakJump f x i ≠ 0) ∧
      ∑ i : Fin ν, tailBreakJump f x i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) = 0 := by
  obtain ⟨i_nz, hi_nz⟩ := hf.exists_breakJump_ne_zero
  obtain ⟨_, hν, hx_mono, hx01, _, _, _, _⟩ := hf
  have hw0 : tailBreakJump f x ⟨0, hν⟩ = 0 := by
    rw [tailBreakJump_zero f x hν, htot]
  have hne : ∃ i : Fin ν, tailBreakJump f x i ≠ 0 := by
    by_contra hall0; push Not at hall0
    have hAi_zero : ∀ j : Fin ν, breakJump f x j = 0 := fun j ↦ by
      by_cases hlast : j.1 + 1 < ν
      · let j1 : Fin ν := ⟨j.1 + 1, hlast⟩
        have hsplit : Finset.univ.filter (j ≤ ·) = insert j (Finset.univ.filter (j1 ≤ ·)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.ext_iff, j1]; omega
        have hnotmem : j ∉ Finset.univ.filter (j1 ≤ ·) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, j1]; omega
        have hj0 := hall0 j; have hj1 := hall0 j1
        rw [tailBreakJump_def] at hj0 hj1
        rw [hsplit, Finset.sum_insert hnotmem, hj1, add_zero] at hj0; exact hj0
      · have hsing : Finset.univ.filter (j ≤ ·) = {j} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.le_def, Fin.ext_iff]; omega
        have hj0 := hall0 j; rw [tailBreakJump_def] at hj0
        rw [hsing, Finset.sum_singleton] at hj0; exact hj0
    exact hi_nz (hAi_zero i_nz)
  have hmom0 : ∑ i : Fin ν, tailBreakJump f x i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) = 0 := by
    rwa [← tailJumpMoment_def]
  exact ⟨hν, hx_mono, hx01, hw0, hne, hmom0⟩

/-- Direct specialization of `ratDisc_case_posud` to `ratDiscModelFun x (breakJump f x)` under
`HasRatBreakDecomp f x h`, `totalBreakJump f x = 0`, and `tailJumpMoment f x = 0`. -/
theorem ratDiscModelFun_case_posud {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h)
    (htot : totalBreakJump f x = 0) (hmom : tailJumpMoment f x = 0) :
    ∃ c c' d : ℝ, 0 < c' ∧ c' < c ∧ c < 1 ∧ 0 < d ∧ ∃ A_min : ℕ,
      ∃ α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℕ,
        2 ≤ β₁ ∧ α₁ < β₁ ∧ 2 ≤ δ₁ ∧ γ₁ < δ₁ ∧
        2 ≤ β₂ ∧ α₂ < β₂ ∧ 2 ≤ δ₂ ∧ γ₂ < δ₂ ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
          K % β₁ = α₁ → convDen α (K - 1) % δ₁ = γ₁ →
          c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          d * (cfPartQuotNat α K : ℝ) ≤
            periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α 0
              (b * convDen α (K - 1))) ∧
        (∀ {α : ℝ}, Irrational α → ∀ {K b : ℕ}, 1 ≤ K → A_min ≤ cfPartQuotNat α K →
          K % β₂ = α₂ → convDen α (K - 1) % δ₂ = γ₂ →
          c' * (cfPartQuotNat α K : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ c * (cfPartQuotNat α K : ℝ) →
          periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α 0
            (b * convDen α (K - 1)) ≤
            -d * (cfPartQuotNat α K : ℝ)) := by
  obtain ⟨hν, hx_mono, hx01, hw0, hw_ne, hmom0⟩ := tailBreakJump_case_posud_hyps hf htot hmom
  have heq : ratDiscModelFun x (breakJump f x) =
      stepSawtoothModelFun x 0 (tailBreakJump f x) := by
    rw [ratDiscModelFun_breakJump_eq_stepSawtoothModelFun_fun, htot]
  simpa only [heq] using ratDisc_case_posud hν hx_mono hx01 hw0 hw_ne hmom0

end CasePosUD

end Papers.arxiv_2303_15992
