module
/- Source paper attribution (adapted work):
George Spahn and Doron Zeilberger, "Experimenting with Discrete Dynamical Systems",
arXiv:2306.11929 (2023-06-20; manuscript dated 2023-06-21, staged without version-pinned
metadata), https://arxiv.org/abs/2306.11929.
Copyright © 2023 George Spahn and Doron Zeilberger.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2306_11929.AmlehLadas1
public import Papers.arxiv_2306_11929.Defs

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Formalization Notes Counterexamples, Sharp Repairs, and Non-Vacuity (`arXiv:2306.11929`)

This module formalizes all four errata identified in George Spahn and Doron Zeilberger,
*Experimenting with Discrete Dynamical Systems* (`arXiv:2306.11929`), together with their sharp
repaired statements and non-vacuity witnesses, strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Amleh–Ladas period-six misprint and repair**: `amlehLadas4_misprinted_not_cycle`,
  `amlehLadas4_period6_isDelaySolution`, `delayOrbit_amlehLadas4Step_period6`,
  `not_amlehLadas4_misprinted_conjecture`, `not_amlehLadas4_misprinted_conjecture_shift`,
  `not_amlehLadas4_misprinted_universal`, `not_amlehLadas4_misprinted_universal_shift`.
- **Rational-invariant boundedness obstruction and repair**:
  `not_bounded_of_nonneg_mvPolynomial_div_prod_invariant`,
  `not_forall_bounded_of_nonneg_mvPolynomial_div_prod_invariant`,
  `genLyness2Step_orbit_bounded`, `bounded_of_mvPolynomial_div_prod_invariant_nonvacuous`.
- **Lyapunov quadratic form versus squared Euclidean line distance**:
  `conj1LyapunovV_at_ones_ne_lineDistSq`, `conj1LyapunovV_eq_three_halves_sq_dist_line`,
  `not_forall_conj1LyapunovV_eq_sq_dist_line`.
- **Positive linear-fractional numerator non-degeneracy and non-vacuity**:
  `zero_num_posLinearFractional_orbit_zero`,
  `not_forall_posLinearFractional_orbit_pos_without_num_pos`,
  `posLinearFractional_orbit_pos_witness`.

## Source correspondence

Corresponds to `main.tex` at lines 69 (Preface degree-1
positivity), 273–281 (Amleh–Ladas Conjecture 4 period-six template), 528 (Euclidean distance
interpretation of the quadratic Lyapunov function for Conjecture 1), and 642–648 (general
rational-invariant boundedness).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2306_11929

/-! ### 1. Misprinted period-six template in Amleh–Ladas Conjecture 4 -/

section AmlehLadas4Erratum

private lemma periodicSeqOfFin_eq_mod {p : ℕ} (hp : 0 < p) (c : Fin p → ℝ) (n k : ℕ) :
    periodicSeqOfFin hp c (n + k) = periodicSeqOfFin hp c (n % p + k) := by
  simp only [periodicSeqOfFin_apply, Nat.add_mod, Nat.mod_mod]

private lemma eq_of_tendsto_periodicSeqOfFin_sub {c₁ c₂ : Fin 6 → ℝ} {k : ℕ}
    (htend : Tendsto (fun n : ℕ ↦
      periodicSeqOfFin (by decide : 0 < 6) c₁ n -
        periodicSeqOfFin (by decide : 0 < 6) c₂ (n + k)) atTop (𝓝 0))
    (r : Fin 6) :
    c₁ r = c₂ ⟨(r.1 + k) % 6, Nat.mod_lt _ (by decide)⟩ := by
  by_contra hne
  have hpos : 0 < |c₁ r - c₂ ⟨(r.1 + k) % 6, Nat.mod_lt _ (by decide)⟩| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend _ (half_pos hpos)
  have hge : N ≤ 6 * N + r.1 := by omega
  have hlt := hN (6 * N + r.1) hge
  have h1 : periodicSeqOfFin (by decide : 0 < 6) c₁ (6 * N + r.1) = c₁ r := by
    simp [periodicSeqOfFin_apply, Nat.mod_eq_of_lt r.isLt]
  have h2 : periodicSeqOfFin (by decide : 0 < 6) c₂ (6 * N + r.1 + k) =
      c₂ ⟨(r.1 + k) % 6, Nat.mod_lt _ (by decide)⟩ := by
    simp only [periodicSeqOfFin_apply]
    congr 1
    exact Fin.ext (by dsimp; omega)
  rw [h1, h2, Real.dist_eq, sub_zero] at hlt
  linarith

/-- Whenever `0 < φ`, `0 < ψ`, and `φ ≠ ψ`, the literal misprinted period-six template
`(φ, ψ, φ / ψ, 1 / φ, 1 / ψ, φ / ψ)` is not a delay solution of `amlehLadas4Step`. -/
theorem amlehLadas4_misprinted_not_cycle {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) (hne : φ ≠ ψ) :
    ¬ Dynamics.IsDelaySolution amlehLadas4Step
      (periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ)) := by
  intro hsol
  have h0 := hsol.apply 0
  change conj4MisprintedTemplate φ ψ 3 =
      amlehLadas4Step (fun i : Fin 3 ↦
        periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) i.1) at h0
  have hlhs : conj4MisprintedTemplate φ ψ 3 = 1 / φ := rfl
  have hrhs :
      amlehLadas4Step (fun i : Fin 3 ↦
        periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) i.1) =
        (1 + φ / ψ) / (ψ + φ) := by
    rw [amlehLadas4Step_apply]
    rfl
  rw [hlhs, hrhs] at h0
  have hsum_pos : 0 < ψ + φ := add_pos hψ hφ
  field_simp [hφ.ne', hψ.ne', hsum_pos.ne'] at h0
  exact hne h0.symm

private lemma amlehLadas4_period6_step {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) (r : Fin 6) :
    periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) (r.1 + 3) =
      amlehLadas4Step (fun i : Fin 3 ↦
        periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) (r.1 + i.1)) := by
  rw [amlehLadas4Step_apply]
  fin_cases r <;>
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, periodicSeqOfFin_apply,
      conj4Period6Template_apply]
  · change 1 / φ = (1 + ψ / φ) / (ψ + φ)
    have hden : ψ + φ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring
  · change 1 / ψ = (1 + 1 / φ) / (ψ / φ + ψ)
    have hden : ψ / φ + ψ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring
  · change φ / ψ = (1 + 1 / ψ) / (1 / φ + ψ / φ)
    have hden : 1 / φ + ψ / φ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring
  · change φ = (1 + φ / ψ) / (1 / ψ + 1 / φ)
    have hden : 1 / ψ + 1 / φ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring
  · change ψ = (1 + φ) / (φ / ψ + 1 / ψ)
    have hden : φ / ψ + 1 / ψ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring
  · change ψ / φ = (1 + ψ) / (φ + φ / ψ)
    have hden : φ + φ / ψ ≠ 0 := by positivity
    field_simp [hφ.ne', hψ.ne', hden]
    ring

/-- For every `0 < φ` and `0 < ψ`, the repaired period-six template
`(φ, ψ, ψ / φ, 1 / φ, 1 / ψ, φ / ψ)` is a genuine delay solution of `amlehLadas4Step`. -/
theorem amlehLadas4_period6_isDelaySolution {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    Dynamics.IsDelaySolution amlehLadas4Step
      (periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ)) := by
  intro n
  rw [periodicSeqOfFin_eq_mod (by decide) _ n 3]
  have hfn : (fun i : Fin 3 ↦
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) (n + i.1)) =
      (fun i : Fin 3 ↦
        periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) (n % 6 + i.1)) := by
    ext i
    exact periodicSeqOfFin_eq_mod (by decide) _ n i.1
  rw [hfn]
  exact amlehLadas4_period6_step hφ hψ ⟨n % 6, Nat.mod_lt n (by decide)⟩

/-- Every positive orbit of `amlehLadas4Step` starting at `![φ, ψ, ψ / φ]` coincides with the
period-six sequence `conj4Period6Template φ ψ`. -/
theorem delayOrbit_amlehLadas4Step_period6 {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) :
    Dynamics.delayOrbit amlehLadas4Step ![φ, ψ, ψ / φ] =
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) := by
  have hsol := amlehLadas4_period6_isDelaySolution hφ hψ
  have huniq := Dynamics.eq_delayOrbit_of_isDelaySolution hsol
  have hinit : (fun i : Fin 3 ↦
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template φ ψ) i.1) = ![φ, ψ, ψ / φ] := by
    ext i
    fin_cases i <;> simp [periodicSeqOfFin_apply, conj4Period6Template_apply]
  rw [hinit] at huniq
  exact huniq.symm

/-- For the positive initial condition `init = ![2, 1, 1 / 2]`, `delayOrbit amlehLadas4Step init`
is strictly periodic of period `6` matching `conj4Period6Template 2 1`, so it cannot converge to
any unshifted misprinted template `conj4MisprintedTemplate φ ψ` with `0 < φ, 0 < ψ`. -/
theorem not_amlehLadas4_misprinted_conjecture :
    let init : Fin 3 → ℝ := ![2, 1, 1 / 2]
    (∀ i : Fin 3, 0 < init i) ∧
      Dynamics.delayOrbit amlehLadas4Step init =
        periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template 2 1) ∧
      ¬ ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧
        Tendsto (fun n : ℕ ↦ Dynamics.delayOrbit amlehLadas4Step init n -
          periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) n)
          atTop (𝓝 0) := by
  intro init
  have hpos : ∀ i : Fin 3, 0 < init i := fun i ↦ by fin_cases i <;> norm_num [init]
  have horb : Dynamics.delayOrbit amlehLadas4Step init =
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template 2 1) :=
    delayOrbit_amlehLadas4Step_period6 (by norm_num) (by norm_num)
  refine ⟨hpos, horb, ?_⟩
  rintro ⟨φ, ψ, _, _, htend⟩
  rw [horb] at htend
  have htend' : Tendsto (fun n : ℕ ↦
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template 2 1) n -
        periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) (n + 0))
      atTop (𝓝 0) := by simpa only [Nat.add_zero] using htend
  have h2 := eq_of_tendsto_periodicSeqOfFin_sub htend' 2
  have h5 := eq_of_tendsto_periodicSeqOfFin_sub htend' 5
  have hidx2 : (⟨((2 : Fin 6).1 + 0) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 2 := by decide
  have hidx5 : (⟨((5 : Fin 6).1 + 0) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 5 := by decide
  rw [hidx2] at h2
  rw [hidx5] at h5
  have hl2 : conj4Period6Template (2 : ℝ) 1 2 = 1 / 2 := by
    rw [conj4Period6Template_apply]
    norm_num
  have hl5 : conj4Period6Template (2 : ℝ) 1 5 = 2 := by
    rw [conj4Period6Template_apply]
    norm_num
  have hmis : conj4MisprintedTemplate φ ψ 2 = conj4MisprintedTemplate φ ψ 5 := rfl
  have hcontra : (1 : ℝ) / 2 = 2 := hl2.symm.trans (h2.trans (hmis.trans (h5.symm.trans hl5)))
  norm_num at hcontra

/-- For the positive initial condition `init = ![2, 3, 3 / 2]`, `delayOrbit amlehLadas4Step init`
matches the injective period-six cycle `conj4Period6Template 2 3 = ![2, 3, 3/2, 1/2, 1/3, 2/3]`
(with pairwise distinct entries and opposite pairs `y i ≠ y (i + 3)`), so no `φ > 0, ψ > 0`
and no cyclic phase shift `k : Fin 6` can make
`y n - periodicSeqOfFin _ (conj4MisprintedTemplate φ ψ) (n + k.1)` tend to `0`. -/
theorem not_amlehLadas4_misprinted_conjecture_shift :
    let init : Fin 3 → ℝ := ![2, 3, 3 / 2]
    (∀ i : Fin 3, 0 < init i) ∧
      Dynamics.delayOrbit amlehLadas4Step init =
        periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template 2 3) ∧
      Function.Injective (conj4Period6Template (2 : ℝ) 3) ∧
      (∀ i : Fin 6, conj4Period6Template (2 : ℝ) 3 i ≠ conj4Period6Template (2 : ℝ) 3 (i + 3)) ∧
      ¬ ∃ (φ ψ : ℝ) (k : Fin 6), 0 < φ ∧ 0 < ψ ∧
        Tendsto (fun n : ℕ ↦ Dynamics.delayOrbit amlehLadas4Step init n -
          periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) (n + k.1))
          atTop (𝓝 0) := by
  intro init
  have hpos : ∀ i : Fin 3, 0 < init i := fun i ↦ by fin_cases i <;> norm_num [init]
  have horb : Dynamics.delayOrbit amlehLadas4Step init =
      periodicSeqOfFin (by decide : 0 < 6) (conj4Period6Template 2 3) :=
    delayOrbit_amlehLadas4Step_period6 (by norm_num) (by norm_num)
  have hinj : Function.Injective (conj4Period6Template (2 : ℝ) 3) := by
    have hf : ∀ i : Fin 6,
        6 * conj4Period6Template (2 : ℝ) 3 i = ((![12, 18, 9, 3, 2, 4] : Fin 6 → ℕ) i : ℝ) := by
      intro i
      fin_cases i <;> norm_num [conj4Period6Template_apply]
    intro i j hij
    have hnat : (![12, 18, 9, 3, 2, 4] : Fin 6 → ℕ) i =
        (![12, 18, 9, 3, 2, 4] : Fin 6 → ℕ) j :=
      Nat.cast_injective (R := ℝ) (by linarith [hf i, hf j, hij])
    have hnat_inj : Function.Injective (![12, 18, 9, 3, 2, 4] : Fin 6 → ℕ) := by decide
    exact hnat_inj hnat
  have hopp : ∀ i : Fin 6,
      conj4Period6Template (2 : ℝ) 3 i ≠ conj4Period6Template (2 : ℝ) 3 (i + 3) := by
    intro i heq
    have hi := hinj heq
    fin_cases i <;> cases hi
  refine ⟨hpos, horb, hinj, hopp, ?_⟩
  rintro ⟨φ, ψ, k, _, _, htend⟩
  rw [horb] at htend
  let r₁ : Fin 6 := ⟨(8 - k.1) % 6, Nat.mod_lt _ (by decide)⟩
  let r₂ : Fin 6 := ⟨(11 - k.1) % 6, Nat.mod_lt _ (by decide)⟩
  have hr₁ : (r₁.1 + k.1) % 6 = 2 := by
    have hk : k.1 < 6 := k.isLt
    dsimp [r₁]
    omega
  have hr₂ : (r₂.1 + k.1) % 6 = 5 := by
    have hk : k.1 < 6 := k.isLt
    dsimp [r₂]
    omega
  have h1 := eq_of_tendsto_periodicSeqOfFin_sub htend r₁
  have h2 := eq_of_tendsto_periodicSeqOfFin_sub htend r₂
  have hidx1 : (⟨(r₁.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 2 := Fin.ext hr₁
  have hidx2 : (⟨(r₂.1 + k.1) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) = 5 := Fin.ext hr₂
  rw [hidx1] at h1
  rw [hidx2] at h2
  have hmis : conj4MisprintedTemplate φ ψ 2 = conj4MisprintedTemplate φ ψ 5 := rfl
  have heq_r : r₁ = r₂ := hinj (h1.trans (hmis.trans h2.symm))
  have hval := congrArg Fin.val heq_r
  have hk : k.1 < 6 := k.isLt
  dsimp [r₁, r₂] at hval
  omega

/-- Universal refutation of the unshifted misprinted Amleh–Ladas Conjecture 4 template. -/
theorem not_amlehLadas4_misprinted_universal :
    ¬ ∀ init : Fin 3 → ℝ, (∀ i : Fin 3, 0 < init i) →
      ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧
        Tendsto (fun n : ℕ ↦ Dynamics.delayOrbit amlehLadas4Step init n -
          periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) n)
          atTop (𝓝 0) := by
  intro hall
  obtain ⟨hpos, _, hnot⟩ := not_amlehLadas4_misprinted_conjecture
  exact hnot (hall ![2, 1, 1 / 2] hpos)

/-- Universal refutation of the misprinted Amleh–Ladas Conjecture 4 template even modulo arbitrary
cyclic phase shifts `k : Fin 6`. -/
theorem not_amlehLadas4_misprinted_universal_shift :
    ¬ ∀ init : Fin 3 → ℝ, (∀ i : Fin 3, 0 < init i) →
      ∃ (φ ψ : ℝ) (k : Fin 6), 0 < φ ∧ 0 < ψ ∧
        Tendsto (fun n : ℕ ↦ Dynamics.delayOrbit amlehLadas4Step init n -
          periodicSeqOfFin (by decide : 0 < 6) (conj4MisprintedTemplate φ ψ) (n + k.1))
          atTop (𝓝 0) := by
  intro hall
  obtain ⟨hpos, _, _, _, hnot⟩ := not_amlehLadas4_misprinted_conjecture_shift
  exact hnot (hall ![2, 3, 3 / 2] hpos)

end AmlehLadas4Erratum

/-! ### 2. Rational-invariant boundedness obstruction and generalized Lyness repair -/

section InvariantBoundednessErratum

/-- A strictly positive sequence admitting an invariant `P(y_n, ..., y_{n+k-1}) / ∏ y_{n+i} = C`
with nonnegative coefficients (strictly positive on its support and at `0`) can still be unbounded
when dominating monomials `X_i^{d_i} ∏_{j ≠ i} X_j` (`d_i ≥ 2`) are absent, exposing
`Dynamics.unbounded_invSq_witness`. -/
theorem not_bounded_of_nonneg_mvPolynomial_div_prod_invariant :
    ∃ (P : MvPolynomial (Fin 2) ℝ) (y : ℕ → ℝ) (C : ℝ),
      (∀ n : ℕ, 0 < y n) ∧
      (∀ n : ℕ, P.eval (fun i : Fin 2 ↦ y (n + i.1)) / (∏ i : Fin 2, y (n + i.1)) = C) ∧
      (∀ d : Fin 2 →₀ ℕ, 0 ≤ P.coeff d) ∧
      (∀ d ∈ P.support, 0 < P.coeff d) ∧
      0 < P.coeff 0 ∧
      ∀ B : ℝ, ∃ n : ℕ, B < y n := by
  obtain ⟨P, y, C, hy_pos, hinv, hnn, hconst, hunb⟩ := Dynamics.unbounded_invSq_witness
  refine ⟨P, y, C, hy_pos, fun n ↦ ?_, hnn, fun d hd ↦ ?_, hconst, hunb⟩
  · simpa only [Fin.prod_univ_two, Fin.val_zero, Nat.add_zero, Fin.val_one] using hinv n
  · exact lt_of_le_of_ne (hnn d) (MvPolynomial.mem_support_iff.mp hd).symm

/-- Refutation of the universal claim that a rational invariant
`P(y_n, ..., y_{n+k-1}) / ∏ y_{n+i} = C` with positive coefficients on its support automatically
forces boundedness without dominating monomials. -/
theorem not_forall_bounded_of_nonneg_mvPolynomial_div_prod_invariant :
    ¬ ∀ (k : ℕ) (_hk : 0 < k) (P : MvPolynomial (Fin k) ℝ) (y : ℕ → ℝ) (C : ℝ),
      (∀ n : ℕ, 0 < y n) →
      (∀ n : ℕ, P.eval (fun i : Fin k ↦ y (n + i.1)) / (∏ i : Fin k, y (n + i.1)) = C) →
      (∀ d : Fin k →₀ ℕ, 0 ≤ P.coeff d) →
      (∀ d ∈ P.support, 0 < P.coeff d) →
      0 < P.coeff 0 →
      ∃ M : ℝ, ∀ n : ℕ, y n ≤ M := by
  intro hall
  obtain ⟨P, y, C, hy_pos, hinv, hnn, hsupp, hconst, hunb⟩ :=
    not_bounded_of_nonneg_mvPolynomial_div_prod_invariant
  obtain ⟨M, hM⟩ := hall 2 (by decide) P y C hy_pos hinv hnn hsupp hconst
  obtain ⟨n, hn⟩ := hunb M
  exact absurd (hM n) (not_le_of_gt hn)

private noncomputable def lynessInvPoly (p : ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.monomial 0 p +
    MvPolynomial.monomial (Finsupp.single 0 1) (p + 1) +
    MvPolynomial.monomial (Finsupp.single 1 1) (p + 1) +
    MvPolynomial.monomial (Finsupp.single 0 2) 1 +
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (p + 2) +
    MvPolynomial.monomial (Finsupp.single 1 2) 1 +
    MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 +
    MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1

private lemma lynessInvPoly_eval (p : ℝ) (u : Fin 2 → ℝ) :
    (lynessInvPoly p).eval u = (p + u 0 + u 1) * (1 + u 0) * (1 + u 1) := by
  simp only [lynessInvPoly, map_add, MvPolynomial.eval_monomial]
  have h0 : (0 : Fin 2 →₀ ℕ).prod (fun i k ↦ u i ^ k) = 1 := by simp
  have h1 : (Finsupp.single (0 : Fin 2) 1).prod (fun i k ↦ u i ^ k) = u 0 := by
    simp [Finsupp.prod_single_index]
  have h2 : (Finsupp.single (1 : Fin 2) 1).prod (fun i k ↦ u i ^ k) = u 1 := by
    simp [Finsupp.prod_single_index]
  have h3 : (Finsupp.single (0 : Fin 2) 2).prod (fun i k ↦ u i ^ k) = u 0 ^ 2 := by
    simp [Finsupp.prod_single_index]
  have h4 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1).prod
      (fun i k ↦ u i ^ k) = u 0 * u 1 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  have h5 : (Finsupp.single (1 : Fin 2) 2).prod (fun i k ↦ u i ^ k) = u 1 ^ 2 := by
    simp [Finsupp.prod_single_index]
  have h6 : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1).prod
      (fun i k ↦ u i ^ k) = u 0 ^ 2 * u 1 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  have h7 : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2).prod
      (fun i k ↦ u i ^ k) = u 0 * u 1 ^ 2 := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  ring

private lemma coeff_add_mv (p q : MvPolynomial (Fin 2) ℝ) (d : Fin 2 →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d :=
  by simp

private lemma coeff_monomial_nonneg {e d : Fin 2 →₀ ℕ} {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ (MvPolynomial.monomial e c).coeff d := by
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact hc
  · exact le_rfl

private lemma lynessInvPoly_coeff_nonneg {p : ℝ} (hp : 0 < p) (d : Fin 2 →₀ ℕ) :
    0 ≤ (lynessInvPoly p).coeff d := by
  simp only [lynessInvPoly, coeff_add_mv]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (coeff_monomial_nonneg hp.le)
    (coeff_monomial_nonneg (by positivity)))
    (coeff_monomial_nonneg (by positivity)))
    (coeff_monomial_nonneg zero_le_one))
    (coeff_monomial_nonneg (by positivity)))
    (coeff_monomial_nonneg zero_le_one))
    (coeff_monomial_nonneg zero_le_one))
    (coeff_monomial_nonneg zero_le_one)

private lemma lynessInvPoly_coeff_zero_pos {p : ℝ} (hp : 0 < p) :
    0 < (lynessInvPoly p).coeff 0 := by
  simp only [lynessInvPoly, coeff_add_mv]
  have h0 : (MvPolynomial.monomial (0 : Fin 2 →₀ ℕ) p).coeff 0 = p := by simp
  have h1 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (p + 1)).coeff 0 :=
    coeff_monomial_nonneg (by positivity)
  have h2 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (p + 1)).coeff 0 :=
    coeff_monomial_nonneg (by positivity)
  have h3 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℝ)).coeff 0 :=
    coeff_monomial_nonneg zero_le_one
  have h4 : 0 ≤ (MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (p + 2)).coeff 0 :=
    coeff_monomial_nonneg (by positivity)
  have h5 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℝ)).coeff 0 :=
    coeff_monomial_nonneg zero_le_one
  have h6 : 0 ≤ (MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) (1 : ℝ)).coeff 0 :=
    coeff_monomial_nonneg zero_le_one
  have h7 : 0 ≤ (MvPolynomial.monomial
      (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) (1 : ℝ)).coeff 0 :=
    coeff_monomial_nonneg zero_le_one
  linarith

private lemma lynessInvPoly_coeff_dom_pos {p : ℝ} (hp : 0 < p) (i : Fin 2) :
    0 < (lynessInvPoly p).coeff
      (Finsupp.single i 2 + ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1) := by
  have hd_pos : ∀ d : Fin 2 →₀ ℕ,
      d = Finsupp.single 0 2 + Finsupp.single 1 1 ∨
        d = Finsupp.single 0 1 + Finsupp.single 1 2 →
      0 < (lynessInvPoly p).coeff d := by
    intro d hd
    have h0 : 0 ≤ (MvPolynomial.monomial 0 p).coeff d := coeff_monomial_nonneg hp.le
    have h1 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 1) (p + 1)).coeff d :=
      coeff_monomial_nonneg (by positivity)
    have h2 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 1) (p + 1)).coeff d :=
      coeff_monomial_nonneg (by positivity)
    have h3 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) 2) (1 : ℝ)).coeff d :=
      coeff_monomial_nonneg zero_le_one
    have h4 : 0 ≤ (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1) (p + 2)).coeff d :=
      coeff_monomial_nonneg (by positivity)
    have h5 : 0 ≤ (MvPolynomial.monomial (Finsupp.single (1 : Fin 2) 2) (1 : ℝ)).coeff d :=
      coeff_monomial_nonneg zero_le_one
    have h6 : 0 ≤ (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) (1 : ℝ)).coeff d :=
      coeff_monomial_nonneg zero_le_one
    have h7 : 0 ≤ (MvPolynomial.monomial
        (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) (1 : ℝ)).coeff d :=
      coeff_monomial_nonneg zero_le_one
    simp only [lynessInvPoly, coeff_add_mv]
    rcases hd with rfl | rfl
    · have h6' : (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) 2 + Finsupp.single (1 : Fin 2) 1) (1 : ℝ)).coeff
          (Finsupp.single 0 2 + Finsupp.single 1 1) = 1 := by simp
      linarith
    · have h7' : (MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 2) (1 : ℝ)).coeff
          (Finsupp.single 0 1 + Finsupp.single 1 2) = 1 := by simp
      linarith
  fin_cases i
  · dsimp
    have herase : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    exact hd_pos _ (Or.inl rfl)
  · dsimp
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [herase, Finset.sum_singleton, add_comm]
    exact hd_pos _ (Or.inr rfl)

private lemma genLyness2Step_invariant {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit (genLyness2Step p) init
    (lynessInvPoly p).eval (fun i : Fin 2 ↦ y (n + i.1)) / (∏ i : Fin 2, y (n + i.1)) =
      (p + init 0 + init 1) * (1 + init 0) * (1 + init 1) / (init 0 * init 1) := by
  intro y
  have hy_pos : ∀ m : ℕ, 0 < y m := delayOrbit_genLyness2Step_pos hp hinit
  have hstep : ∀ m : ℕ,
      (lynessInvPoly p).eval (fun i : Fin 2 ↦ y (m + 1 + i.1)) /
          (∏ i : Fin 2, y (m + 1 + i.1)) =
        (lynessInvPoly p).eval (fun i : Fin 2 ↦ y (m + i.1)) / (∏ i : Fin 2, y (m + i.1)) := by
    intro m
    rw [lynessInvPoly_eval, lynessInvPoly_eval]
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one, Nat.add_zero]
    have hrec : y (m + 1 + 1) = (p + y (m + 1)) / y m := by
      have hd := Dynamics.delayOrbit_add (genLyness2Step p) init m
      simpa only [y, genLyness2Step_apply, Fin.val_zero, Fin.val_one, Nat.add_zero,
        Nat.add_assoc] using hd
    have h0ne : y m ≠ 0 := (hy_pos m).ne'
    have h1ne : y (m + 1) ≠ 0 := (hy_pos (m + 1)).ne'
    have hp1ne : p + y (m + 1) ≠ 0 := (add_pos hp (hy_pos (m + 1))).ne'
    rw [hrec]
    field_simp
    ring
  induction n with
  | zero =>
    rw [lynessInvPoly_eval]
    simp only [Nat.zero_add, Fin.prod_univ_two, Fin.val_zero, Fin.val_one]
    have h0 : y 0 = init 0 := Dynamics.delayOrbit_coe (genLyness2Step p) init 0
    have h1 : y 1 = init 1 := Dynamics.delayOrbit_coe (genLyness2Step p) init 1
    rw [h0, h1]
  | succ n ih =>
    exact (hstep n).trans ih

/-- Sharp repair for the generalized second-order Lyness equation: for every `0 < p` and every
positive initial vector `init : Fin 2 → ℝ`, the Lyness rational invariant satisfies the
dominating-monomial hypotheses of `Dynamics.bounded_of_mvPolynomial_div_prod_invariant`, so the
orbit is uniformly bounded above and away from `0`. -/
theorem genLyness2Step_orbit_bounded {p : ℝ} (hp : 0 < p) {init : Fin 2 → ℝ}
    (hinit : ∀ i : Fin 2, 0 < init i) :
    ∃ m M : ℝ, 0 < m ∧
      ∀ n : ℕ, m ≤ Dynamics.delayOrbit (genLyness2Step p) init n ∧
        Dynamics.delayOrbit (genLyness2Step p) init n ≤ M :=
  Dynamics.bounded_of_mvPolynomial_div_prod_invariant (by decide : 0 < 2)
    (lynessInvPoly p) (Dynamics.delayOrbit (genLyness2Step p) init)
    ((p + init 0 + init 1) * (1 + init 0) * (1 + init 1) / (init 0 * init 1))
    (delayOrbit_genLyness2Step_pos hp hinit)
    (genLyness2Step_invariant hp hinit)
    (lynessInvPoly_coeff_nonneg hp)
    (lynessInvPoly_coeff_zero_pos hp)
    (fun i ↦ ⟨2, le_rfl, lynessInvPoly_coeff_dom_pos hp i⟩)

/-- Non-vacuity witness showing that the repaired theorem
`Dynamics.bounded_of_mvPolynomial_div_prod_invariant` is jointly inhabited on the positive
orbit of `genLyness2Step 1` starting from `![1, 1]`. -/
theorem bounded_of_mvPolynomial_div_prod_invariant_nonvacuous :
    let y : ℕ → ℝ := Dynamics.delayOrbit (genLyness2Step 1) ![1, 1]
    ∃ (P : MvPolynomial (Fin 2) ℝ) (C : ℝ),
      (∀ n : ℕ, 0 < y n) ∧
      (∀ n : ℕ, P.eval (fun i : Fin 2 ↦ y (n + i.1)) / (∏ i : Fin 2, y (n + i.1)) = C) ∧
      (∀ d : Fin 2 →₀ ℕ, 0 ≤ P.coeff d) ∧
      0 < P.coeff 0 ∧
      (∀ i : Fin 2, ∃ d ≥ 2,
        0 < P.coeff (Finsupp.single i d + ∑ j ∈ Finset.univ.erase i, Finsupp.single j 1)) ∧
      (∃ m M : ℝ, 0 < m ∧ ∀ n : ℕ, m ≤ y n ∧ y n ≤ M) := by
  intro y
  have hinit : ∀ i : Fin 2, 0 < (![1, 1] : Fin 2 → ℝ) i := fun i ↦ by
    fin_cases i <;> norm_num
  refine ⟨lynessInvPoly 1, (1 + 1 + 1) * (1 + 1) * (1 + 1) / (1 * 1),
    delayOrbit_genLyness2Step_pos one_pos hinit,
    genLyness2Step_invariant one_pos hinit,
    lynessInvPoly_coeff_nonneg one_pos,
    lynessInvPoly_coeff_zero_pos one_pos,
    fun i ↦ ⟨2, le_rfl, lynessInvPoly_coeff_dom_pos one_pos i⟩,
    genLyness2Step_orbit_bounded one_pos hinit⟩

end InvariantBoundednessErratum

/-! ### 3. Factor-of-`3 / 2` discrepancy in the Conjecture 1 Lyapunov function -/

section LyapunovDistErratum

/-- At `(1, 1, 1)`, the quadratic function `conj1LyapunovV` evaluates to `1`, whereas the
squared Euclidean distance from `(1, 1, 1)` to the period-two line `{(t, 1 - t, t) | t : ℝ}`
equals `2 / 3 ≠ 1`. -/
theorem conj1LyapunovV_at_ones_ne_lineDistSq :
    conj1LyapunovV 1 1 1 = 1 ∧
      sInf {‖WithLp.toLp 2 ![1, 1, 1] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} = 2 / 3 ∧
      conj1LyapunovV 1 1 1 ≠
        sInf {‖WithLp.toLp 2 ![1, 1, 1] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} := by
  have hv : conj1LyapunovV 1 1 1 = 1 := by
    rw [conj1LyapunovV_apply]
    norm_num
  have hdist :
      sInf {‖WithLp.toLp 2 ![1, 1, 1] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} = 2 / 3 := by
    rw [sInf_sq_dist_line_eq_two_thirds_conj1LyapunovV, hv]
    norm_num
  refine ⟨hv, hdist, ?_⟩
  rw [hv, hdist]
  norm_num

/-- Everywhere on `ℝ³`, `conj1LyapunovV x y z` equals `3 / 2` times the squared Euclidean
distance from `(x, y, z)` to the line `{(t, 1 - t, t) | t : ℝ}`. -/
theorem conj1LyapunovV_eq_three_halves_sq_dist_line (x y z : ℝ) :
    conj1LyapunovV x y z =
      (3 / 2 : ℝ) *
        sInf {‖WithLp.toLp 2 ![x, y, z] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} := by
  rw [sInf_sq_dist_line_eq_two_thirds_conj1LyapunovV]
  ring

/-- `conj1LyapunovV` is not identically equal to the squared Euclidean distance to the line
`{(t, 1 - t, t) | t : ℝ}`. -/
theorem not_forall_conj1LyapunovV_eq_sq_dist_line :
    ¬ ∀ x y z : ℝ,
      conj1LyapunovV x y z =
        sInf {‖WithLp.toLp 2 ![x, y, z] - WithLp.toLp 2 ![t, 1 - t, t]‖ ^ 2 | t : ℝ} := by
  intro h
  exact conj1LyapunovV_at_ones_ne_lineDistSq.2.2 (h 1 1 1)

end LyapunovDistErratum

/-! ### 4. Missing numerator non-degeneracy guard in the Preface rational equation -/

section LinearFractionalErratum

/-- With `a₀ = 0`, `a = ![0]`, `b₀ = 1`, `b = ![1]`, and `init = ![1]`, all coefficient and
initial-value assumptions stated in the Preface hold, yet the orbit hits `0` at step `1`. -/
theorem zero_num_posLinearFractional_orbit_zero :
    let a₀ : ℝ := 0
    let a : Fin 1 → ℝ := ![0]
    let b₀ : ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let init : Fin 1 → ℝ := ![1]
    0 ≤ a₀ ∧ (∀ i : Fin 1, 0 ≤ a i) ∧
      0 ≤ b₀ ∧ (∀ i : Fin 1, 0 ≤ b i) ∧
      (0 < b₀ ∨ ∃ i : Fin 1, 0 < b i) ∧
      (∀ i : Fin 1, 0 < init i) ∧
      Dynamics.delayOrbit (Dynamics.posLinearFractionalStep a₀ a b₀ b) init 1 = 0 := by
  intro a₀ a b₀ b init
  refine ⟨le_rfl, fun i ↦ ?_, by norm_num, fun i ↦ ?_, Or.inl one_pos, fun i ↦ ?_, ?_⟩
  · fin_cases i; norm_num [a]
  · fin_cases i; norm_num [b]
  · fin_cases i; norm_num [init]
  · have hstep := Dynamics.delayOrbit_add (Dynamics.posLinearFractionalStep a₀ a b₀ b) init 0
    rw [zero_add] at hstep
    rw [hstep, Dynamics.posLinearFractionalStep_apply]
    simp [a₀, a, b₀, b]

/-- Universal refutation of strict positivity for nonnegative linear-fractional recurrences
without the numerator non-degeneracy hypothesis `0 < a₀ ∨ ∃ i, 0 < a i`. -/
theorem not_forall_posLinearFractional_orbit_pos_without_num_pos :
    ¬ ∀ (k : ℕ) (_hk : 0 < k) (a₀ : ℝ) (a : Fin k → ℝ) (b₀ : ℝ) (b : Fin k → ℝ)
        (init : Fin k → ℝ),
      0 ≤ a₀ → (∀ i, 0 ≤ a i) → 0 ≤ b₀ → (∀ i, 0 ≤ b i) →
      (0 < b₀ ∨ ∃ i, 0 < b i) → (∀ i, 0 < init i) →
      ∀ n : ℕ, 0 < Dynamics.delayOrbit (Dynamics.posLinearFractionalStep a₀ a b₀ b) init n := by
  intro hall
  have h := zero_num_posLinearFractional_orbit_zero
  dsimp only at h
  obtain ⟨ha₀, ha, hb₀, hb, hb_pos, hinit, hzero⟩ := h
  have hpos := hall 1 (by decide) 0 ![0] 1 ![1] ![1] ha₀ ha hb₀ hb hb_pos hinit 1
  linarith

/-- Non-vacuity witness showing that the repaired theorem `posLinearFractional_orbit_pos`
applies to `a₀ = 1`, `a = ![1]`, `b₀ = 1`, `b = ![1]`, and `init = ![1]`. -/
theorem posLinearFractional_orbit_pos_witness :
    let a₀ : ℝ := 1
    let a : Fin 1 → ℝ := ![1]
    let b₀ : ℝ := 1
    let b : Fin 1 → ℝ := ![1]
    let init : Fin 1 → ℝ := ![1]
    0 ≤ a₀ ∧ (∀ i : Fin 1, 0 ≤ a i) ∧ (0 < a₀ ∨ ∃ i : Fin 1, 0 < a i) ∧
      0 ≤ b₀ ∧ (∀ i : Fin 1, 0 ≤ b i) ∧ (0 < b₀ ∨ ∃ i : Fin 1, 0 < b i) ∧
      (∀ i : Fin 1, 0 < init i) ∧
      ∀ n : ℕ, 0 < Dynamics.delayOrbit (Dynamics.posLinearFractionalStep a₀ a b₀ b) init n := by
  intro a₀ a b₀ b init
  have ha₀ : 0 ≤ a₀ := by norm_num [a₀]
  have ha : ∀ i : Fin 1, 0 ≤ a i := fun i ↦ by fin_cases i; norm_num [a]
  have ha_pos : 0 < a₀ ∨ ∃ i : Fin 1, 0 < a i := Or.inl (by norm_num [a₀])
  have hb₀ : 0 ≤ b₀ := by norm_num [b₀]
  have hb : ∀ i : Fin 1, 0 ≤ b i := fun i ↦ by fin_cases i; norm_num [b]
  have hb_pos : 0 < b₀ ∨ ∃ i : Fin 1, 0 < b i := Or.inl (by norm_num [b₀])
  have hinit : ∀ i : Fin 1, 0 < init i := fun i ↦ by fin_cases i; norm_num [init]
  exact ⟨ha₀, ha, ha_pos, hb₀, hb, hb_pos, hinit,
    posLinearFractional_orbit_pos ha₀ ha ha_pos hb₀ hb hb_pos hinit⟩

end LinearFractionalErratum

end Papers.arxiv_2306_11929
