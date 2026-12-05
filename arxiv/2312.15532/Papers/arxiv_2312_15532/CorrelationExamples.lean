module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.SteadyStateCorrelations

/-!
# Explicit One-, Two-, and Three-Point Steady-State Correlations and Cumulants

Formalizes Section 4.3.1 (*Examples*, `main.tex:1184–1240`) of Francesco Casini, Rouven Frassek,
and Cristian Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.siteCoord`: 1-based chain coordinate $x \in \{1, \dots, L\}$
  associated with `0`-indexed `Fin L`.
- `Papers.arxiv_2312_15532.closedFormAbsorbProb_one_zero`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_one_one`,
  `Papers.arxiv_2312_15532.onePointDensity`, `Papers.arxiv_2312_15532.onePointDensity_eq`:
  one-point absorption probabilities and stationary density profile `\eqref{one-pts-corr}`.
- `Papers.arxiv_2312_15532.closedFormAbsorbProb_two_00`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_two_01`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_two_10`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_two_11`,
  `Papers.arxiv_2312_15532.sum_closedFormAbsorbProb_two_eq_one`,
  `Papers.arxiv_2312_15532.not_closedFormAbsorbProb_two_10_paper`,
  `Papers.arxiv_2312_15532.twoPointConnectedCorr`,
  `Papers.arxiv_2312_15532.twoPointConnectedCorr_eq`: two-point absorption probabilities,
  repaired formula and counterexample for $\mathcal{P}_{x_1, x_2}(1, 0)$, probability
  normalization, and the second cumulant `\eqref{two-pts-corr}`.
- `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_000`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_011`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_010`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_001`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_110`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_101`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_100`,
  `Papers.arxiv_2312_15532.closedFormAbsorbProb_three_111`,
  `Papers.arxiv_2312_15532.sum_closedFormAbsorbProb_three_eq_one`,
  `Papers.arxiv_2312_15532.not_closedFormAbsorbProb_three_010_paper`,
  `Papers.arxiv_2312_15532.not_closedFormAbsorbProb_three_110_paper`,
  `Papers.arxiv_2312_15532.threePointConnectedCorr`,
  `Papers.arxiv_2312_15532.threePointConnectedCorr_eq`: all eight three-point absorption
  probabilities, repaired formulas and counterexamples for $\mathcal{P}_{x_1, x_2, x_3}(0, 1, 0)$
  and $\mathcal{P}_{x_1, x_2, x_3}(1, 1, 0)$, probability normalization, and the third cumulant.

## Source correspondence

- Section 4.3.1 (`main.tex:1184–1240`): `\eqref{one-pts-corr}`–`\eqref{two-pts-corr}` and the
  one-, two-, and three-point absorption probability and cumulant formulas.

## Formalization Notes

Three typographical slips in the displayed absorption-probability tables of Section 4.3.1
(`arXiv:2312.15532v1`, `main.tex:1205, 1221, 1224–1225`) are recorded and repaired here (see
`README.md#formalization-notes` Item 2):
1. `main.tex:1205` prints $\mathcal{P}_{x_1, x_2}(1, 0) = \frac{x_2(L + 1 - x_1)}{L(L + 1)}$,
   whereas `\eqref{abs-probabilities}` yields $\frac{x_2(L - x_1) + x_1}{L(L + 1)}$
   (`closedFormAbsorbProb_two_10`, counterexample `not_closedFormAbsorbProb_two_10_paper`).
2. `main.tex:1221` prints $\mathcal{P}_{x_1, x_2, x_3}(0, 1, 0) =
   \frac{x_1(L(1 - x_3) + x_2(x_3 - 2) + 1)}{L(L^2 - 1)}$, whereas `\eqref{abs-probabilities}`
   yields $\frac{x_1(L(x_3 - 1) - x_2(x_3 - 2) - 1)}{L(L^2 - 1)}$
   (`closedFormAbsorbProb_three_010`, counterexample `not_closedFormAbsorbProb_three_010_paper`).
3. `main.tex:1224–1225` prints $\mathcal{P}_{x_1, x_2, x_3}(1, 1, 0) =
   \frac{(L - 1)x_2(x_3 - 1) - x_1(x_2 - 1)(x_3 - 2)}{L(L^2 - 1)}$, whereas
   `\eqref{abs-probabilities}` yields
   $\frac{(L - 1)(L - x_1)(L - x_2 + 1) - (L - x_1 - 1)(L - x_2)(L - x_3 + 1)}{L(L^2 - 1)}$
   (`closedFormAbsorbProb_three_110`, counterexample `not_closedFormAbsorbProb_three_110_paper`).
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators

/-- 1-based site coordinate $x \in \{1, \dots, L\}$ associated with `z : Fin L`. -/
def siteCoord {L : ℕ} (z : Fin L) : ℝ := (z.1 + 1 : ℝ)

theorem siteCoord_def {L : ℕ} (z : Fin L) : siteCoord z = (z.1 + 1 : ℝ) := by rfl

@[simp, grind =]
theorem siteCoord_apply {L : ℕ} (z : Fin L) : siteCoord z = (z.1 + 1 : ℝ) := by rfl

private lemma factorial_div_succ_zero (L : ℕ) :
    ((L + 1 - 0).factorial : ℝ) / ((L + 1).factorial : ℝ) = 1 :=
  div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

private lemma factorial_div_succ_one (L : ℕ) :
    ((L + 1 - 1).factorial : ℝ) / ((L + 1).factorial : ℝ) = 1 / ((L : ℝ) + 1) := by
  rw [Nat.add_sub_cancel, Nat.factorial_succ L]
  have hne1 : (L.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : ((L : ℝ) + 1) ≠ 0 := by positivity
  push_cast; field_simp [hne1, hne2]

private lemma factorial_div_succ_two {L : ℕ} (hL : 1 ≤ L) :
    ((L + 1 - 2).factorial : ℝ) / ((L + 1).factorial : ℝ) = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [show 1 + m + 1 - 2 = m by omega, show 1 + m + 1 = (m + 1) + 1 by omega,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  rw [show (1 : ℝ) + m + 1 = m + 2 by ring, show (1 : ℝ) + m = m + 1 by ring,
    show (m : ℝ) + 1 + 1 = m + 2 by ring]
  field_simp [hne1, hm1, hm2]

private lemma factorial_div_succ_three {L : ℕ} (hL : 2 ≤ L) :
    ((L + 1 - 3).factorial : ℝ) / ((L + 1).factorial : ℝ) =
      1 / ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [show 2 + m + 1 - 3 = m by omega, show 2 + m + 1 = ((m + 1) + 1) + 1 by omega,
    Nat.factorial_succ ((m + 1) + 1), Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have hne1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  push_cast
  rw [show (2 : ℝ) + m - 1 = m + 1 by ring, show (2 : ℝ) + m + 1 = m + 3 by ring,
    show (2 : ℝ) + m = m + 2 by ring, show (m : ℝ) + 1 + 1 + 1 = m + 3 by ring,
    show (m : ℝ) + 1 + 1 = m + 2 by ring]
  field_simp [hne1, hm1, hm2, hm3]

/-! ### 1. One-point absorption probabilities and stationary density (`m = 1`) -/

private lemma sum_fin2_single (f : (Fin 1 → Fin 2) → ℝ) :
    (∑ c : Fin 1 → Fin 2, f c) = f ![0] + f ![1] := by
  let e : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun b ↦ ![b], invFun := fun c ↦ c 0,
      left_inv := fun _ ↦ rfl, right_inv := fun c ↦ by ext i; fin_cases i; rfl }
  rw [← e.sum_comp, Fin.sum_univ_two]; rfl

private lemma corrFactorG_one_one {L : ℕ} (x₁ : Fin L) :
    corrFactorG L ![x₁] ![1] 0 = (L : ℝ) + 1 - siteCoord x₁ := by
  rw [corrFactorG_apply]
  have hsum : (∑ k ∈ univ.filter ((0 : Fin 1) ≤ ·), ((![1] : Fin 1 → Fin 2) k).1) = 1 := by
    rw [Finset.filter_true_of_mem fun j _ ↦ Fin.zero_le j, Fin.sum_univ_one]; rfl
  have hc0 : ((![1] : Fin 1 → Fin 2) 0).1 = 1 := rfl
  have hx0 : (![x₁] : Fin 1 → Fin L) 0 = x₁ := rfl
  rw [hsum, hc0, hx0, pow_one, show L + 2 - (x₁.1 + 1) - 1 = L - x₁.1 by have := x₁.2; omega,
    Nat.cast_sub x₁.2.le, siteCoord_apply]
  ring

/-- One-point absorption probability $\mathcal{P}_{x_1}(0) = 1 - \frac{L + 1 - x_1}{L + 1}$. -/
theorem closedFormAbsorbProb_one_zero {L : ℕ} (x₁ : Fin L) :
    closedFormAbsorbProb L ![x₁] ![0] = 1 - ((L : ℝ) + 1 - siteCoord x₁) / ((L : ℝ) + 1) := by
  rw [closedFormAbsorbProb_apply, sum_filter, sum_fin2_single]
  have h0 : corrFactorF L ![0] = 1 := by
    simpa [corrFactorF_apply] using factorial_div_succ_zero L
  have h1 : corrFactorF L ![1] = 1 / ((L : ℝ) + 1) := by
    simpa [corrFactorF_apply] using factorial_div_succ_one L
  have hg0 : corrFactorG L ![x₁] ![0] 0 = 1 := by simp [corrFactorG_apply]
  rw [h0, h1]
  simp only [Fin.forall_fin_one, Fin.prod_univ_one, Matrix.cons_val_zero, Fin.val_zero, zero_le,
    ↓reduceIte, Fin.val_one', tsub_zero, pow_zero, one_mul, hg0, corrFactorG_one_one]
  ring

/-- One-point absorption probability $\mathcal{P}_{x_1}(1) = \frac{L + 1 - x_1}{L + 1}$. -/
theorem closedFormAbsorbProb_one_one {L : ℕ} (x₁ : Fin L) :
    closedFormAbsorbProb L ![x₁] ![1] = ((L : ℝ) + 1 - siteCoord x₁) / ((L : ℝ) + 1) := by
  rw [closedFormAbsorbProb_apply, sum_filter, sum_fin2_single]
  have h1 : corrFactorF L ![1] = 1 / ((L : ℝ) + 1) := by
    simpa [corrFactorF_apply] using factorial_div_succ_one L
  have h10 : ¬ ((1 : ℕ) ≤ 0) := by decide
  rw [h1]
  simp only [Fin.forall_fin_one, Fin.prod_univ_one, Matrix.cons_val_zero, Fin.val_one',
    Fin.val_zero, h10, ↓reduceIte, zero_add, le_refl, tsub_self, pow_zero, one_mul,
    corrFactorG_one_one]
  ring

/-- Stationary average occupation $\langle \rho_{a_1}^{x_1} \rangle =
\mathbb{E}[\mathbbm{1}_{\{Y_{x_1} = a_1\}}]$ of species $a_1$ at site $x_1$. -/
noncomputable def onePointDensity {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ : Fin L) (a₁ : Fin (N - 1)) : ℝ :=
  chainSteadyCorrelation α β ![x₁] ![a₁]

theorem onePointDensity_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    onePointDensity (L := L) α β = fun x₁ a₁ ↦ chainSteadyCorrelation α β ![x₁] ![a₁] := by rfl

@[simp, grind =]
theorem onePointDensity_apply {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ : Fin L) (a₁ : Fin (N - 1)) :
    onePointDensity α β x₁ a₁ = chainSteadyCorrelation α β ![x₁] ![a₁] := by rfl

/-- Linear stationary density profile (`\eqref{one-pts-corr}`):
$\langle \rho_{a_1}^{x_1} \rangle = \frac{L + 1 - x_1}{L + 1} \alpha_{a_1} +
\frac{x_1}{L + 1} \beta_{a_1}$. -/
theorem onePointDensity_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ : Fin L) (a₁ : Fin (N - 1)) :
    onePointDensity α β x₁ a₁ =
      (((L : ℝ) + 1 - siteCoord x₁) / ((L : ℝ) + 1)) * α (speciesIdx a₁) +
        (siteCoord x₁ / ((L : ℝ) + 1)) * β (speciesIdx a₁) := by
  have hmono : StrictMono (![x₁] : Fin 1 → Fin L) := fun i j hij ↦ by
    fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim
  rw [onePointDensity_apply, thm_steady_state_correlations α β hmono ![a₁], sum_fin2_single]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, Fin.val_zero, pow_zero, tsub_zero, pow_one,
    one_mul, mul_one, Fin.val_one', tsub_self, closedFormAbsorbProb_one_zero,
    closedFormAbsorbProb_one_one]
  have hne : ((L : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]; ring

/-! ### 2. Two-point absorption probabilities, Errata #2a, and second cumulant (`m = 2`) -/

private lemma sum_fin2_pair (f : (Fin 2 → Fin 2) → ℝ) :
    (∑ c : Fin 2 → Fin 2, f c) = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  let e : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2], invFun := fun c ↦ (c 0, c 1),
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun c ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]; simp [Fin.sum_univ_two, e, add_assoc]

private lemma two_denoms_ne_zero {L : ℕ} (x₁ : Fin L) :
    (L : ℝ) ≠ 0 ∧ ((L : ℝ) + 1) ≠ 0 := by
  have : (1 : ℝ) ≤ L := by exact_mod_cast (by have := x₁.2; omega : 1 ≤ L)
  exact ⟨by positivity, by positivity⟩

private lemma corrFactorG_two {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂)
    (c : Fin 2 → Fin 2) (j : Fin 2) :
    corrFactorG L ![x₁, x₂] c j =
      if j = 0 then ((L : ℝ) - siteCoord x₁ + 2 - ((c 0).1 : ℝ) - ((c 1).1 : ℝ)) ^ (c 0).1
      else ((L : ℝ) - siteCoord x₂ + 2 - ((c 1).1 : ℝ)) ^ (c 1).1 := by
  have hx1L : x₁.1 < L := x₁.2; have hx2L : x₂.1 < L := x₂.2; have hx12 : x₁.1 < x₂.1 := hx
  have hc0 : (c 0).1 ≤ 1 := Nat.lt_succ_iff.mp (c 0).2
  have hc1 : (c 1).1 ≤ 1 := Nat.lt_succ_iff.mp (c 1).2
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · have hfilter : univ.filter ((0 : Fin 2) ≤ ·) = univ := by ext k; simp
    have hsub : L + 2 - (x₁.1 + 1) - ((c 0).1 + (c 1).1) = L + 1 - x₁.1 - (c 0).1 - (c 1).1 := by
      omega
    have hx0 : (![x₁, x₂] : Fin 2 → Fin L) 0 = x₁ := rfl
    rw [corrFactorG_apply, hx0, hfilter, Fin.sum_univ_two, hsub,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Nat.cast_sub (by omega : (c 1).1 ≤ L + 1 - x₁.1 - (c 0).1),
      Nat.cast_sub (by omega : (c 0).1 ≤ L + 1 - x₁.1),
      Nat.cast_sub (by omega : x₁.1 ≤ L + 1), Nat.cast_add, Nat.cast_one]
    congr 1; simp only [siteCoord_apply]; ring
  · have hfilter : univ.filter ((1 : Fin 2) ≤ ·) = {1} := by ext k; fin_cases k <;> simp
    have hsub : L + 2 - (x₂.1 + 1) - (c 1).1 = L + 1 - x₂.1 - (c 1).1 := by omega
    have hx1 : (![x₁, x₂] : Fin 2 → Fin L) 1 = x₂ := rfl
    rw [corrFactorG_apply, hx1, hfilter, sum_singleton, hsub,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero]
    rw [Nat.cast_sub (by omega : (c 1).1 ≤ L + 1 - x₂.1),
      Nat.cast_sub (by omega : x₂.1 ≤ L + 1), Nat.cast_add, Nat.cast_one]
    congr 1; simp only [siteCoord_apply]; ring

private lemma closedFormAbsorbProb_two_expand {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂)
    (t : Fin 2 → Fin 2) :
    closedFormAbsorbProb L ![x₁, x₂] t =
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 0 then (-1 : ℝ) ^ (0 - (t 0).1) * (-1 : ℝ) ^ (0 - (t 1).1)
        else 0) +
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 1 then
        (1 / ((L : ℝ) + 1)) * ((-1 : ℝ) ^ (0 - (t 0).1) *
          ((-1 : ℝ) ^ (1 - (t 1).1) * ((L : ℝ) - siteCoord x₂ + 1))) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 0 then
        (1 / ((L : ℝ) + 1)) * (((-1 : ℝ) ^ (1 - (t 0).1) * ((L : ℝ) - siteCoord x₁ + 1)) *
          (-1 : ℝ) ^ (0 - (t 1).1)) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 1 then
        (1 / ((L : ℝ) * ((L : ℝ) + 1))) *
          (((-1 : ℝ) ^ (1 - (t 0).1) * ((L : ℝ) - siteCoord x₁)) *
            ((-1 : ℝ) ^ (1 - (t 1).1) * ((L : ℝ) - siteCoord x₂ + 1))) else 0) := by
  have hx1L : x₁.1 < L := x₁.2
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  have hf00 : corrFactorF L ![0, 0] = 1 := by
    simpa [corrFactorF_apply, Fin.sum_univ_two] using factorial_div_succ_zero L
  have hf01 : corrFactorF L ![0, 1] = 1 / ((L : ℝ) + 1) := by
    simpa [corrFactorF_apply, Fin.sum_univ_two] using factorial_div_succ_one L
  have hf10 : corrFactorF L ![1, 0] = 1 / ((L : ℝ) + 1) := by
    rw [corrFactorF_apply, Fin.sum_univ_two]; exact factorial_div_succ_one L
  have hf11 : corrFactorF L ![1, 1] = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
    rw [corrFactorF_apply, Fin.sum_univ_two]; exact factorial_div_succ_two (by omega)
  rw [closedFormAbsorbProb_apply, sum_filter, sum_fin2_pair, hf00, hf01, hf10, hf11]
  simp_rw [Fin.forall_fin_two, Fin.prod_univ_two, corrFactorG_two hx]
  rcases Fin.exists_fin_two.mp ⟨t 0, rfl⟩ with ht0 | ht0 <;>
    rcases Fin.exists_fin_two.mp ⟨t 1, rfl⟩ with ht1 | ht1 <;>
    simp [ht0, ht1, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
      field_simp [h0, hp1] <;> ring

/-- Two-point absorption probability
$\mathcal{P}_{x_1, x_2}(0, 0) = \frac{x_1 (x_2 - 1)}{L (L + 1)}$ for $x_1 < x_2$. -/
theorem closedFormAbsorbProb_two_00 {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂) :
    closedFormAbsorbProb L ![x₁, x₂] ![0, 0] =
      siteCoord x₁ * (siteCoord x₂ - 1) / ((L : ℝ) * ((L : ℝ) + 1)) := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  rw [closedFormAbsorbProb_two_expand hx]; simp; field_simp [h0, hp1]; ring

/-- Two-point absorption probability
$\mathcal{P}_{x_1, x_2}(0, 1) = \frac{x_1 (L + 1 - x_2)}{L (L + 1)}$ for $x_1 < x_2$. -/
theorem closedFormAbsorbProb_two_01 {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂) :
    closedFormAbsorbProb L ![x₁, x₂] ![0, 1] =
      siteCoord x₁ * ((L : ℝ) + 1 - siteCoord x₂) / ((L : ℝ) * ((L : ℝ) + 1)) := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  rw [closedFormAbsorbProb_two_expand hx]; simp; field_simp [h0, hp1]; ring

/-- Two-point absorption probability
$\mathcal{P}_{x_1, x_2}(1, 1) = \frac{(L - x_1)(L + 1 - x_2)}{L (L + 1)}$ for $x_1 < x_2$. -/
theorem closedFormAbsorbProb_two_11 {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂) :
    closedFormAbsorbProb L ![x₁, x₂] ![1, 1] =
      ((L : ℝ) - siteCoord x₁) * ((L : ℝ) + 1 - siteCoord x₂) / ((L : ℝ) * ((L : ℝ) + 1)) := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  rw [closedFormAbsorbProb_two_expand hx]; simp; field_simp [h0, hp1]; ring

/-- Sharp repaired two-point absorption probability (Errata #2a, repairing `main.tex:1205`):
$\mathcal{P}_{x_1, x_2}(1, 0) = \frac{x_2 (L - x_1) + x_1}{L (L + 1)}$ for $x_1 < x_2$. -/
theorem closedFormAbsorbProb_two_10 {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂) :
    closedFormAbsorbProb L ![x₁, x₂] ![1, 0] =
      (siteCoord x₂ * ((L : ℝ) - siteCoord x₁) + siteCoord x₁) / ((L : ℝ) * ((L : ℝ) + 1)) := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  rw [closedFormAbsorbProb_two_expand hx]; simp; field_simp [h0, hp1]; ring

/-- Counterexample to the printed expression $\frac{x_2(L + 1 - x_1)}{L(L + 1)}$ in
`arXiv:2312.15532v1` (`main.tex:1205`) at $L = 2$, $(x_1, x_2) = (1, 2)$ (`(0, 1) : Fin 2`),
where the true value is $1/2 \neq 2/3$. -/
theorem not_closedFormAbsorbProb_two_10_paper :
    closedFormAbsorbProb 2 ![(0 : Fin 2), (1 : Fin 2)] ![1, 0] ≠
      siteCoord (1 : Fin 2) * ((2 : ℝ) + 1 - siteCoord (0 : Fin 2)) /
        ((2 : ℝ) * ((2 : ℝ) + 1)) := by
  rw [closedFormAbsorbProb_two_10 (by decide : (0 : Fin 2) < 1)]
  simp [siteCoord_apply]; norm_num

/-- Normalization of the four two-point absorption probabilities for $x_1 < x_2$. -/
theorem sum_closedFormAbsorbProb_two_eq_one {L : ℕ} {x₁ x₂ : Fin L} (hx : x₁ < x₂) :
    closedFormAbsorbProb L ![x₁, x₂] ![0, 0] + closedFormAbsorbProb L ![x₁, x₂] ![0, 1] +
      closedFormAbsorbProb L ![x₁, x₂] ![1, 0] +
      closedFormAbsorbProb L ![x₁, x₂] ![1, 1] = 1 := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  rw [closedFormAbsorbProb_two_00 hx, closedFormAbsorbProb_two_01 hx,
    closedFormAbsorbProb_two_10 hx, closedFormAbsorbProb_two_11 hx]
  field_simp [h0, hp1]; ring

/-- Two-point connected correlation (second cumulant)
$\mathbb{E}[(\mathbbm{1}_{\{Y_{x_1} = a_1\}} - \langle \rho_{a_1}^{x_1} \rangle)
(\mathbbm{1}_{\{Y_{x_2} = a_2\}} - \langle \rho_{a_2}^{x_2} \rangle)]$. -/
noncomputable def twoPointConnectedCorr {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ x₂ : Fin L) (a₁ a₂ : Fin (N - 1)) : ℝ :=
  ∑ τ : ChainConfig L N,
    ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
      ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
      chainPsi α β τ

theorem twoPointConnectedCorr_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    twoPointConnectedCorr (L := L) α β = fun x₁ x₂ a₁ a₂ ↦
      ∑ τ : ChainConfig L N,
        ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
          ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
          chainPsi α β τ := by rfl

@[simp, grind =]
theorem twoPointConnectedCorr_apply {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ x₂ : Fin L) (a₁ a₂ : Fin (N - 1)) :
    twoPointConnectedCorr α β x₁ x₂ a₁ a₂ =
      ∑ τ : ChainConfig L N,
        ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
          ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
          chainPsi α β τ := by rfl

private lemma prod_two_sub_sum {ι : Type*} [Fintype ι] (a b : ι → ℝ) (ma mb : ℝ)
    (w : ι → ℝ) (ha : ∑ i, a i * w i = ma) (hb : ∑ i, b i * w i = mb)
    (hw : ∑ i, w i = 1) :
    ∑ i, (a i - ma) * (b i - mb) * w i =
      (∑ i, a i * b i * w i) - ma * mb := by
  have h1 : ∀ i, (a i - ma) * (b i - mb) * w i =
      a i * b i * w i - mb * (a i * w i) - ma * (b i * w i) + (ma * mb) * w i := fun i ↦ by ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hb, hw]
  ring

private lemma chainSteadyCorrelation_two_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ x₂ : Fin L) (a₁ a₂ : Fin (N - 1)) :
    chainSteadyCorrelation α β ![x₁, x₂] ![a₁, a₂] =
      twoPointConnectedCorr α β x₁ x₂ a₁ a₂ +
        onePointDensity α β x₁ a₁ * onePointDensity α β x₂ a₂ := by
  have ha : ∑ τ : ChainConfig L N,
      (if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) * chainPsi α β τ =
      onePointDensity α β x₁ a₁ := by
    simp [onePointDensity_apply, chainSteadyCorrelation_apply]
  have hb : ∑ τ : ChainConfig L N,
      (if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) * chainPsi α β τ =
      onePointDensity α β x₂ a₂ := by
    simp [onePointDensity_apply, chainSteadyCorrelation_apply]
  have h1 := prod_two_sub_sum
    (fun τ : ChainConfig L N ↦ if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0)
    (fun τ : ChainConfig L N ↦ if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0)
    (onePointDensity α β x₁ a₁) (onePointDensity α β x₂ a₂)
    (chainPsi α β) ha hb (sum_chainPsi_eq_one α β)
  rw [twoPointConnectedCorr_apply, h1]
  simp only [chainSteadyCorrelation_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_add_cancel]
  rfl

/-- Exact two-point connected correlation formula (`\eqref{two-pts-corr}`):
$-\frac{x_1 (L - x_2 + 1)}{L (L + 1)^2} (\alpha_{a_1} - \beta_{a_1})(\alpha_{a_2} - \beta_{a_2})$
for $x_1 < x_2$. -/
theorem twoPointConnectedCorr_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x₁ x₂ : Fin L} (hx : x₁ < x₂) (a₁ a₂ : Fin (N - 1)) :
    twoPointConnectedCorr α β x₁ x₂ a₁ a₂ =
      - (siteCoord x₁ * ((L : ℝ) - siteCoord x₂ + 1) / ((L : ℝ) * ((L : ℝ) + 1) ^ 2)) *
        (α (speciesIdx a₁) - β (speciesIdx a₁)) * (α (speciesIdx a₂) - β (speciesIdx a₂)) := by
  rcases two_denoms_ne_zero x₁ with ⟨h0, hp1⟩
  have hmono : StrictMono (![x₁, x₂] : Fin 2 → Fin L) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hdec : twoPointConnectedCorr α β x₁ x₂ a₁ a₂ =
      chainSteadyCorrelation α β ![x₁, x₂] ![a₁, a₂] -
        onePointDensity α β x₁ a₁ * onePointDensity α β x₂ a₂ := by
    rw [chainSteadyCorrelation_two_eq]; ring
  rw [hdec, thm_steady_state_correlations α β hmono ![a₁, a₂], sum_fin2_pair,
    onePointDensity_eq, onePointDensity_eq]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero,
    Fin.val_one', pow_zero, pow_one, tsub_zero, tsub_self, one_mul, mul_one,
    closedFormAbsorbProb_two_00 hx, closedFormAbsorbProb_two_01 hx,
    closedFormAbsorbProb_two_10 hx, closedFormAbsorbProb_two_11 hx]
  field_simp [h0, hp1]; ring

/-! ### 3. Three-point absorption probabilities, Errata #2b–c, and third cumulant (`m = 3`) -/

private lemma sum_fin2_triple (f : (Fin 3 → Fin 2) → ℝ) :
    (∑ c : Fin 3 → Fin 2, f c) =
      f ![0, 0, 0] + f ![0, 0, 1] + f ![0, 1, 0] + f ![0, 1, 1] +
      f ![1, 0, 0] + f ![1, 0, 1] + f ![1, 1, 0] + f ![1, 1, 1] := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 3 → Fin 2) :=
    { toFun := fun p ↦ ![p.1, p.2.1, p.2.2], invFun := fun c ↦ (c 0, c 1, c 2),
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun c ↦ by ext i; fin_cases i <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, e, add_assoc]

private lemma corrFactorG_three {L : ℕ} {x₁ x₂ x₃ : Fin L} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃)
    (c : Fin 3 → Fin 2) (j : Fin 3) :
    corrFactorG L ![x₁, x₂, x₃] c j =
      if j = 0 then
        ((L : ℝ) - siteCoord x₁ + 2 - ((c 0).1 : ℝ) - ((c 1).1 : ℝ) - ((c 2).1 : ℝ)) ^ (c 0).1
      else if j = 1 then
        ((L : ℝ) - siteCoord x₂ + 2 - ((c 1).1 : ℝ) - ((c 2).1 : ℝ)) ^ (c 1).1
      else ((L : ℝ) - siteCoord x₃ + 2 - ((c 2).1 : ℝ)) ^ (c 2).1 := by
  have hx1L : x₁.1 < L := x₁.2; have hx2L : x₂.1 < L := x₂.2; have hx3L : x₃.1 < L := x₃.2
  have h12 : x₁.1 < x₂.1 := hx₁₂; have h23 : x₂.1 < x₃.1 := hx₂₃
  have hc0 : (c 0).1 ≤ 1 := Nat.lt_succ_iff.mp (c 0).2
  have hc1 : (c 1).1 ≤ 1 := Nat.lt_succ_iff.mp (c 1).2
  have hc2 : (c 2).1 ≤ 1 := Nat.lt_succ_iff.mp (c 2).2
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · have hfilter : univ.filter ((0 : Fin 3) ≤ ·) = univ := by ext k; simp
    have hsub : L + 2 - (x₁.1 + 1) - ((c 0).1 + (c 1).1 + (c 2).1) =
        L + 1 - x₁.1 - (c 0).1 - (c 1).1 - (c 2).1 := by omega
    have hx0 : (![x₁, x₂, x₃] : Fin 3 → Fin L) 0 = x₁ := rfl
    rw [corrFactorG_apply, hx0, hfilter, Fin.sum_univ_three, hsub,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Nat.cast_sub (by omega : (c 2).1 ≤ L + 1 - x₁.1 - (c 0).1 - (c 1).1),
      Nat.cast_sub (by omega : (c 1).1 ≤ L + 1 - x₁.1 - (c 0).1),
      Nat.cast_sub (by omega : (c 0).1 ≤ L + 1 - x₁.1),
      Nat.cast_sub (by omega : x₁.1 ≤ L + 1), Nat.cast_add, Nat.cast_one]
    congr 1; simp only [siteCoord_apply]; ring
  · have hfilter : univ.filter ((1 : Fin 3) ≤ ·) = {1, 2} := by ext k; fin_cases k <;> simp
    have hsub : L + 2 - (x₂.1 + 1) - ((c 1).1 + (c 2).1) =
        L + 1 - x₂.1 - (c 1).1 - (c 2).1 := by omega
    have hx1 : (![x₁, x₂, x₃] : Fin 3 → Fin L) 1 = x₂ := rfl
    rw [corrFactorG_apply, hx1, hfilter, sum_pair (by decide : (1 : Fin 3) ≠ 2), hsub,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [Nat.cast_sub (by omega : (c 2).1 ≤ L + 1 - x₂.1 - (c 1).1),
      Nat.cast_sub (by omega : (c 1).1 ≤ L + 1 - x₂.1),
      Nat.cast_sub (by omega : x₂.1 ≤ L + 1), Nat.cast_add, Nat.cast_one]
    congr 1; simp only [siteCoord_apply]; ring
  · have hfilter : univ.filter ((2 : Fin 3) ≤ ·) = {2} := by ext k; fin_cases k <;> simp
    have hsub : L + 2 - (x₃.1 + 1) - (c 2).1 = L + 1 - x₃.1 - (c 2).1 := by omega
    have hx2 : (![x₁, x₂, x₃] : Fin 3 → Fin L) 2 = x₃ := rfl
    rw [corrFactorG_apply, hx2, hfilter, sum_singleton, hsub,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ ((2 : Fin 3) = 0)),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by decide : ¬ ((2 : Fin 3) = 1))]
    rw [Nat.cast_sub (by omega : (c 2).1 ≤ L + 1 - x₃.1),
      Nat.cast_sub (by omega : x₃.1 ≤ L + 1), Nat.cast_add, Nat.cast_one]
    congr 1; simp only [siteCoord_apply]; ring

private lemma three_denoms_ne_zero {L : ℕ} {x₁ x₂ x₃ : Fin L} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    (L : ℝ) ≠ 0 ∧ ((L : ℝ) - 1) ≠ 0 ∧ ((L : ℝ) + 1) ≠ 0 := by
  have h12 : x₁.1 < x₂.1 := hx₁₂; have h23 : x₂.1 < x₃.1 := hx₂₃; have h3L : x₃.1 < L := x₃.2
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast (by omega : 3 ≤ L)
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma closedFormAbsorbProb_three_expand {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (t : Fin 3 → Fin 2) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] t =
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 0 ∧ (t 2).1 ≤ 0 then
        (-1 : ℝ) ^ (0 - (t 0).1) * ((-1 : ℝ) ^ (0 - (t 1).1) * (-1 : ℝ) ^ (0 - (t 2).1)) else 0) +
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 0 ∧ (t 2).1 ≤ 1 then
        (1 / ((L : ℝ) + 1)) * ((-1 : ℝ) ^ (0 - (t 0).1) * ((-1 : ℝ) ^ (0 - (t 1).1) *
          ((-1 : ℝ) ^ (1 - (t 2).1) * ((L : ℝ) - siteCoord x₃ + 1)))) else 0) +
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 1 ∧ (t 2).1 ≤ 0 then
        (1 / ((L : ℝ) + 1)) * ((-1 : ℝ) ^ (0 - (t 0).1) * (((-1 : ℝ) ^ (1 - (t 1).1) *
          ((L : ℝ) - siteCoord x₂ + 1)) * (-1 : ℝ) ^ (0 - (t 2).1))) else 0) +
      (if (t 0).1 ≤ 0 ∧ (t 1).1 ≤ 1 ∧ (t 2).1 ≤ 1 then
        (1 / ((L : ℝ) * ((L : ℝ) + 1))) * ((-1 : ℝ) ^ (0 - (t 0).1) *
          (((-1 : ℝ) ^ (1 - (t 1).1) * ((L : ℝ) - siteCoord x₂)) *
            ((-1 : ℝ) ^ (1 - (t 2).1) * ((L : ℝ) - siteCoord x₃ + 1)))) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 0 ∧ (t 2).1 ≤ 0 then
        (1 / ((L : ℝ) + 1)) * (((-1 : ℝ) ^ (1 - (t 0).1) * ((L : ℝ) - siteCoord x₁ + 1)) *
          ((-1 : ℝ) ^ (0 - (t 1).1) * (-1 : ℝ) ^ (0 - (t 2).1))) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 0 ∧ (t 2).1 ≤ 1 then
        (1 / ((L : ℝ) * ((L : ℝ) + 1))) * (((-1 : ℝ) ^ (1 - (t 0).1) *
          ((L : ℝ) - siteCoord x₁)) * ((-1 : ℝ) ^ (0 - (t 1).1) *
          ((-1 : ℝ) ^ (1 - (t 2).1) * ((L : ℝ) - siteCoord x₃ + 1)))) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 1 ∧ (t 2).1 ≤ 0 then
        (1 / ((L : ℝ) * ((L : ℝ) + 1))) * (((-1 : ℝ) ^ (1 - (t 0).1) *
          ((L : ℝ) - siteCoord x₁)) * (((-1 : ℝ) ^ (1 - (t 1).1) *
          ((L : ℝ) - siteCoord x₂ + 1)) * (-1 : ℝ) ^ (0 - (t 2).1))) else 0) +
      (if (t 0).1 ≤ 1 ∧ (t 1).1 ≤ 1 ∧ (t 2).1 ≤ 1 then
        (1 / ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1))) *
          (((-1 : ℝ) ^ (1 - (t 0).1) * ((L : ℝ) - siteCoord x₁ - 1)) *
            (((-1 : ℝ) ^ (1 - (t 1).1) * ((L : ℝ) - siteCoord x₂)) *
              ((-1 : ℝ) ^ (1 - (t 2).1) * ((L : ℝ) - siteCoord x₃ + 1)))) else 0) := by
  have h12 : x₁.1 < x₂.1 := hx₁₂; have h23 : x₂.1 < x₃.1 := hx₂₃; have h3L : x₃.1 < L := x₃.2
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  have hf000 : corrFactorF L ![0, 0, 0] = 1 := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_zero L
  have hf001 : corrFactorF L ![0, 0, 1] = 1 / ((L : ℝ) + 1) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_one L
  have hf010 : corrFactorF L ![0, 1, 0] = 1 / ((L : ℝ) + 1) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_one L
  have hf011 : corrFactorF L ![0, 1, 1] = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_two (by omega)
  have hf100 : corrFactorF L ![1, 0, 0] = 1 / ((L : ℝ) + 1) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_one L
  have hf101 : corrFactorF L ![1, 0, 1] = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_two (by omega)
  have hf110 : corrFactorF L ![1, 1, 0] = 1 / ((L : ℝ) * ((L : ℝ) + 1)) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_two (by omega)
  have hf111 : corrFactorF L ![1, 1, 1] = 1 / ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1)) := by
    rw [corrFactorF_apply, Fin.sum_univ_three]; exact factorial_div_succ_three (by omega)
  rw [closedFormAbsorbProb_apply, sum_filter, sum_fin2_triple,
    hf000, hf001, hf010, hf011, hf100, hf101, hf110, hf111]
  simp_rw [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.prod_univ_three, corrFactorG_three hx₁₂ hx₂₃]
  rcases Fin.exists_fin_two.mp ⟨t 0, rfl⟩ with ht0 | ht0 <;>
    rcases Fin.exists_fin_two.mp ⟨t 1, rfl⟩ with ht1 | ht1 <;>
    rcases Fin.exists_fin_two.mp ⟨t 2, rfl⟩ with ht2 | ht2 <;>
    simp [ht0, ht1, ht2, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
      field_simp [h0, hm1, hp1] <;> ring

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(0, 0, 0)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_000 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 0, 0] =
      siteCoord x₁ * (siteCoord x₂ - 1) * (siteCoord x₃ - 2) / ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(0, 1, 1)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_011 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 1, 1] =
      siteCoord x₁ * ((L : ℝ) - siteCoord x₂) * ((L : ℝ) - siteCoord x₃ + 1) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Sharp repaired three-point absorption probability (Errata #2b, repairing `main.tex:1221`):
$\mathcal{P}_{x_1, x_2, x_3}(0, 1, 0) =
\frac{x_1 (L(x_3 - 1) - x_2(x_3 - 2) - 1)}{L (L^2 - 1)}$ for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_010 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 1, 0] =
      siteCoord x₁ * ((L : ℝ) * (siteCoord x₃ - 1) - siteCoord x₂ * (siteCoord x₃ - 2) - 1) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Counterexample to the printed expression
$\frac{x_1(L(1 - x_3) + x_2(x_3 - 2) + 1)}{L(L^2 - 1)}$ in `arXiv:2312.15532v1` (`main.tex:1221`)
at $L = 3$, $(x_1, x_2, x_3) = (1, 2, 3)$ (`(0, 1, 2) : Fin 3`), where the true value is
$1/8 \neq -1/8$. -/
theorem not_closedFormAbsorbProb_three_010_paper :
    closedFormAbsorbProb 3 ![(0 : Fin 3), (1 : Fin 3), (2 : Fin 3)] ![0, 1, 0] ≠
      siteCoord (0 : Fin 3) *
        ((3 : ℝ) * (1 - siteCoord (2 : Fin 3)) +
          siteCoord (1 : Fin 3) * (siteCoord (2 : Fin 3) - 2) + 1) /
        ((3 : ℝ) * ((3 : ℝ) ^ 2 - 1)) := by
  rw [closedFormAbsorbProb_three_010 (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < 2)]
  simp [siteCoord_apply]; norm_num

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(0, 0, 1)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_001 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 0, 1] =
      siteCoord x₁ * (siteCoord x₂ - 1) * ((L : ℝ) - siteCoord x₃ + 1) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Sharp repaired three-point absorption probability (Errata #2c, repairing
`main.tex:1224–1225`): $\mathcal{P}_{x_1, x_2, x_3}(1, 1, 0) =
\frac{(L - 1)(L - x_1)(L - x_2 + 1) - (L - x_1 - 1)(L - x_2)(L - x_3 + 1)}{L (L^2 - 1)}$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_110 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 1, 0] =
      ((((L : ℝ) - 1) * ((L : ℝ) - siteCoord x₁) * ((L : ℝ) - siteCoord x₂ + 1)) -
        (((L : ℝ) - siteCoord x₁ - 1) * ((L : ℝ) - siteCoord x₂) *
          ((L : ℝ) - siteCoord x₃ + 1))) / ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Counterexample to the printed expression
$\frac{(L - 1)x_2(x_3 - 1) - x_1(x_2 - 1)(x_3 - 2)}{L(L^2 - 1)}$ in `arXiv:2312.15532v1`
(`main.tex:1224–1225`, which duplicated $\mathcal{P}_{x_1, x_2, x_3}(1, 0, 0)$) at $L = 4$,
$(x_1, x_2, x_3) = (1, 2, 3)$ (`(0, 1, 2) : Fin 4`), where the true value is
$19/60 \neq 11/60$. -/
theorem not_closedFormAbsorbProb_three_110_paper :
    closedFormAbsorbProb 4 ![(0 : Fin 4), (1 : Fin 4), (2 : Fin 4)] ![1, 1, 0] ≠
      (((4 : ℝ) - 1) * siteCoord (1 : Fin 4) * (siteCoord (2 : Fin 4) - 1) -
        siteCoord (0 : Fin 4) * (siteCoord (1 : Fin 4) - 1) * (siteCoord (2 : Fin 4) - 2)) /
        ((4 : ℝ) * ((4 : ℝ) ^ 2 - 1)) := by
  rw [closedFormAbsorbProb_three_110 (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)]
  simp [siteCoord_apply]; norm_num

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(1, 0, 1)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_101 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 0, 1] =
      (((L : ℝ) - siteCoord x₃ + 1) *
        (siteCoord x₂ * ((L : ℝ) - siteCoord x₁ - 1) + siteCoord x₁)) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(1, 0, 0)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_100 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 0, 0] =
      (siteCoord x₂ * (siteCoord x₃ - 1) * ((L : ℝ) - 1) -
        siteCoord x₁ * (siteCoord x₂ - 1) * (siteCoord x₃ - 2)) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]; ring

/-- Three-point absorption probability $\mathcal{P}_{x_1, x_2, x_3}(1, 1, 1)$
for $x_1 < x_2 < x_3$. -/
theorem closedFormAbsorbProb_three_111 {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 1, 1] =
      (((L : ℝ) - siteCoord x₁ - 1) * ((L : ℝ) - siteCoord x₂) * ((L : ℝ) - siteCoord x₃ + 1)) /
        ((L : ℝ) * ((L : ℝ) ^ 2 - 1)) := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_expand hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp; field_simp [h0, hm1, hp1]

/-- Normalization of all eight three-point absorption probabilities for $x_1 < x_2 < x_3$. -/
theorem sum_closedFormAbsorbProb_three_eq_one {L : ℕ} {x₁ x₂ x₃ : Fin L}
    (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) :
    closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 0, 0] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 0, 1] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 1, 0] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![0, 1, 1] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 0, 0] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 0, 1] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 1, 0] +
      closedFormAbsorbProb L ![x₁, x₂, x₃] ![1, 1, 1] = 1 := by
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  rw [closedFormAbsorbProb_three_000 hx₁₂ hx₂₃, closedFormAbsorbProb_three_001 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_010 hx₁₂ hx₂₃, closedFormAbsorbProb_three_011 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_100 hx₁₂ hx₂₃, closedFormAbsorbProb_three_101 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_110 hx₁₂ hx₂₃, closedFormAbsorbProb_three_111 hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  field_simp [h0, hm1, hp1]; ring

/-- Three-point connected correlation (third cumulant)
$\mathbb{E}[\prod_{k=1}^3 (\mathbbm{1}_{\{Y_{x_k} = a_k\}} - \langle \rho_{a_k}^{x_k} \rangle)]$.
-/
noncomputable def threePointConnectedCorr {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ x₂ x₃ : Fin L) (a₁ a₂ a₃ : Fin (N - 1)) : ℝ :=
  ∑ τ : ChainConfig L N,
    ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
      ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
      ((if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0) - onePointDensity α β x₃ a₃) *
      chainPsi α β τ

theorem threePointConnectedCorr_def {L N : ℕ} [NeZero N] (α β : Fin N → ℝ) :
    threePointConnectedCorr (L := L) α β = fun x₁ x₂ x₃ a₁ a₂ a₃ ↦
      ∑ τ : ChainConfig L N,
        ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
          ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
          ((if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0) - onePointDensity α β x₃ a₃) *
          chainPsi α β τ := by rfl

@[simp, grind =]
theorem threePointConnectedCorr_apply {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    (x₁ x₂ x₃ : Fin L) (a₁ a₂ a₃ : Fin (N - 1)) :
    threePointConnectedCorr α β x₁ x₂ x₃ a₁ a₂ a₃ =
      ∑ τ : ChainConfig L N,
        ((if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) - onePointDensity α β x₁ a₁) *
          ((if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) - onePointDensity α β x₂ a₂) *
          ((if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0) - onePointDensity α β x₃ a₃) *
          chainPsi α β τ := by rfl

private lemma prod_three_sub_sum {ι : Type*} [Fintype ι] (a b c : ι → ℝ) (ma mb mc : ℝ)
    (w : ι → ℝ) (ha : ∑ i, a i * w i = ma) (hb : ∑ i, b i * w i = mb)
    (hc : ∑ i, c i * w i = mc) (hw : ∑ i, w i = 1) :
    ∑ i, (a i - ma) * (b i - mb) * (c i - mc) * w i =
      (∑ i, a i * b i * c i * w i) -
      (∑ i, a i * b i * w i) * mc -
      (∑ i, a i * c i * w i) * mb -
      (∑ i, b i * c i * w i) * ma +
      2 * ma * mb * mc := by
  have h1 : ∀ i, (a i - ma) * (b i - mb) * (c i - mc) * w i =
      a i * b i * c i * w i - mc * (a i * b i * w i) - mb * (a i * c i * w i) -
        ma * (b i * c i * w i) + (mb * mc) * (a i * w i) + (ma * mc) * (b i * w i) +
        (ma * mb) * (c i * w i) - (ma * mb * mc) * w i := fun i ↦ by ring
  simp only [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ha, hb, hc, hw]
  ring

private lemma chainSteadyCorrelation_three_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x₁ x₂ x₃ : Fin L} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (a₁ a₂ a₃ : Fin (N - 1)) :
    chainSteadyCorrelation α β ![x₁, x₂, x₃] ![a₁, a₂, a₃] =
      ((siteCoord x₁ * (siteCoord x₂ - 1) * (siteCoord x₃ - 2)) *
          (β (speciesIdx a₁) * β (speciesIdx a₂) * β (speciesIdx a₃)) +
        (siteCoord x₁ * (siteCoord x₂ - 1) * ((L : ℝ) - siteCoord x₃ + 1)) *
          (β (speciesIdx a₁) * β (speciesIdx a₂) * α (speciesIdx a₃)) +
        (siteCoord x₁ * ((L : ℝ) * (siteCoord x₃ - 1) - siteCoord x₂ * (siteCoord x₃ - 2) - 1)) *
          (β (speciesIdx a₁) * α (speciesIdx a₂) * β (speciesIdx a₃)) +
        (siteCoord x₁ * ((L : ℝ) - siteCoord x₂) * ((L : ℝ) - siteCoord x₃ + 1)) *
          (β (speciesIdx a₁) * α (speciesIdx a₂) * α (speciesIdx a₃)) +
        (siteCoord x₂ * (siteCoord x₃ - 1) * ((L : ℝ) - 1) -
          siteCoord x₁ * (siteCoord x₂ - 1) * (siteCoord x₃ - 2)) *
          (α (speciesIdx a₁) * β (speciesIdx a₂) * β (speciesIdx a₃)) +
        (((L : ℝ) - siteCoord x₃ + 1) *
          (siteCoord x₂ * ((L : ℝ) - siteCoord x₁ - 1) + siteCoord x₁)) *
          (α (speciesIdx a₁) * β (speciesIdx a₂) * α (speciesIdx a₃)) +
        ((((L : ℝ) - 1) * ((L : ℝ) - siteCoord x₁) * ((L : ℝ) - siteCoord x₂ + 1)) -
          (((L : ℝ) - siteCoord x₁ - 1) * ((L : ℝ) - siteCoord x₂) *
            ((L : ℝ) - siteCoord x₃ + 1))) *
          (α (speciesIdx a₁) * α (speciesIdx a₂) * β (speciesIdx a₃)) +
        (((L : ℝ) - siteCoord x₁ - 1) * ((L : ℝ) - siteCoord x₂) * ((L : ℝ) - siteCoord x₃ + 1)) *
          (α (speciesIdx a₁) * α (speciesIdx a₂) * α (speciesIdx a₃))) /
        ((L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1)) := by
  have hx₁₃ : x₁ < x₃ := lt_trans hx₁₂ hx₂₃
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  have hmono : StrictMono (![x₁, x₂, x₃] : Fin 3 → Fin L) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  rw [thm_steady_state_correlations α β hmono ![a₁, a₂, a₃], sum_fin2_triple,
    closedFormAbsorbProb_three_000 hx₁₂ hx₂₃, closedFormAbsorbProb_three_001 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_010 hx₁₂ hx₂₃, closedFormAbsorbProb_three_011 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_100 hx₁₂ hx₂₃, closedFormAbsorbProb_three_101 hx₁₂ hx₂₃,
    closedFormAbsorbProb_three_110 hx₁₂ hx₂₃, closedFormAbsorbProb_three_111 hx₁₂ hx₂₃,
    show (L : ℝ) * ((L : ℝ) ^ 2 - 1) = (L : ℝ) * ((L : ℝ) - 1) * ((L : ℝ) + 1) by ring]
  simp [Fin.prod_univ_three]
  field_simp [h0, hm1, hp1]

/-- Exact three-point connected correlation formula (`main.tex:1236–1237`):
$-\frac{2 x_1 (L + 1 - 2 x_2)(L + 1 - x_3)}{(L + 1)^3 (L - 1) L}
\prod_{k=1}^3 (\alpha_{a_k} - \beta_{a_k})$ for $x_1 < x_2 < x_3$. -/
theorem threePointConnectedCorr_eq {L N : ℕ} [NeZero N] (α β : Fin N → ℝ)
    {x₁ x₂ x₃ : Fin L} (hx₁₂ : x₁ < x₂) (hx₂₃ : x₂ < x₃) (a₁ a₂ a₃ : Fin (N - 1)) :
    threePointConnectedCorr α β x₁ x₂ x₃ a₁ a₂ a₃ =
      - (2 * siteCoord x₁ * ((L : ℝ) + 1 - 2 * siteCoord x₂) * ((L : ℝ) + 1 - siteCoord x₃) /
          (((L : ℝ) + 1) ^ 3 * ((L : ℝ) - 1) * (L : ℝ))) *
        (α (speciesIdx a₁) - β (speciesIdx a₁)) *
        (α (speciesIdx a₂) - β (speciesIdx a₂)) *
        (α (speciesIdx a₃) - β (speciesIdx a₃)) := by
  have hx₁₃ : x₁ < x₃ := lt_trans hx₁₂ hx₂₃
  rcases three_denoms_ne_zero hx₁₂ hx₂₃ with ⟨h0, hm1, hp1⟩
  have hdec : threePointConnectedCorr α β x₁ x₂ x₃ a₁ a₂ a₃ =
      chainSteadyCorrelation α β ![x₁, x₂, x₃] ![a₁, a₂, a₃] -
        chainSteadyCorrelation α β ![x₁, x₂] ![a₁, a₂] * onePointDensity α β x₃ a₃ -
        chainSteadyCorrelation α β ![x₁, x₃] ![a₁, a₃] * onePointDensity α β x₂ a₂ -
        chainSteadyCorrelation α β ![x₂, x₃] ![a₂, a₃] * onePointDensity α β x₁ a₁ +
        2 * onePointDensity α β x₁ a₁ * onePointDensity α β x₂ a₂ *
          onePointDensity α β x₃ a₃ := by
    have ha : ∑ τ : ChainConfig L N,
        (if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) * chainPsi α β τ =
        onePointDensity α β x₁ a₁ := by
      simp [onePointDensity_apply, chainSteadyCorrelation_apply]
    have hb : ∑ τ : ChainConfig L N,
        (if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) * chainPsi α β τ =
        onePointDensity α β x₂ a₂ := by
      simp [onePointDensity_apply, chainSteadyCorrelation_apply]
    have hc : ∑ τ : ChainConfig L N,
        (if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0) * chainPsi α β τ =
        onePointDensity α β x₃ a₃ := by
      simp [onePointDensity_apply, chainSteadyCorrelation_apply]
    have hprod3 : ∀ τ : ChainConfig L N,
        (∏ k : Fin 3,
          if τ (![x₁, x₂, x₃] k) = speciesIdx (![a₁, a₂, a₃] k) then (1 : ℝ) else 0) =
          (if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0) *
          (if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0) *
          (if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0) := fun τ ↦ by
      rw [Fin.prod_univ_three]; rfl
    have hprod2 : ∀ (y₁ y₂ : Fin L) (b₁ b₂ : Fin (N - 1)) (τ : ChainConfig L N),
        (∏ k : Fin 2, if τ (![y₁, y₂] k) = speciesIdx (![b₁, b₂] k) then (1 : ℝ) else 0) =
          (if τ y₁ = speciesIdx b₁ then (1 : ℝ) else 0) *
          (if τ y₂ = speciesIdx b₂ then (1 : ℝ) else 0) := fun _ _ _ _ _ ↦ by
      rw [Fin.prod_univ_two]; rfl
    have h1 := prod_three_sub_sum
      (fun τ : ChainConfig L N ↦ if τ x₁ = speciesIdx a₁ then (1 : ℝ) else 0)
      (fun τ : ChainConfig L N ↦ if τ x₂ = speciesIdx a₂ then (1 : ℝ) else 0)
      (fun τ : ChainConfig L N ↦ if τ x₃ = speciesIdx a₃ then (1 : ℝ) else 0)
      (onePointDensity α β x₁ a₁) (onePointDensity α β x₂ a₂) (onePointDensity α β x₃ a₃)
      (chainPsi α β) ha hb hc (sum_chainPsi_eq_one α β)
    simp only [threePointConnectedCorr_apply, chainSteadyCorrelation_apply, hprod3, hprod2]
    exact h1
  rw [hdec, chainSteadyCorrelation_three_eq α β hx₁₂ hx₂₃,
    chainSteadyCorrelation_two_eq α β x₁ x₂, chainSteadyCorrelation_two_eq α β x₁ x₃,
    chainSteadyCorrelation_two_eq α β x₂ x₃,
    twoPointConnectedCorr_eq α β hx₁₂, twoPointConnectedCorr_eq α β hx₁₃,
    twoPointConnectedCorr_eq α β hx₂₃,
    onePointDensity_eq, onePointDensity_eq, onePointDensity_eq]
  field_simp [h0, hm1, hp1]; ring

end Papers.arxiv_2312_15532
