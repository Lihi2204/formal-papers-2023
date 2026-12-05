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

public import Papers.arxiv_2306_11929.Defs

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Amleh–Ladas Conjectures 2 and 3 (`arXiv:2306.11929`)

Complete, standard-Lean-axioms proofs of Amleh–Ladas Conjectures 2 and 3 from
`main.tex`:

1. **Conjecture 2** (`amlehLadas2Step`, $x_{n+1} = (x_n + x_{n-2}) / x_{n-1}$): product bound
   $1 < y_n y_{n+1}$ ($n \ge 3$), invariant
   $D_2(n) = y_n y_{n+1} y_{n+2} - y_n - y_{n+1}^2 - y_{n+2}$,
   and residue convergence to `conj2Period4Template φ ψ` (`amlehLadas_conjecture2`).
2. **Conjecture 3** (`amlehLadas3Step`, $x_{n+1} = (1 + x_{n-2}) / x_n$): product bound
   $1 < y_n y_{n+1}$ ($n \ge 2$), invariant $D_3(n) = y_n y_{n+1} y_{n+2} - y_n - y_{n+2} - 1$,
   and residue convergence to `conj3Period5Template φ ψ` (`amlehLadas_conjecture3`).

## Main declarations

`conj2Invariant`, `conj2Period4Template_isDelaySolution`, `amlehLadas2_one_lt_mul_succ`,
`conj2Invariant_succ`, `conj2_sub_four`, `conj2_diff_eight_sub_four`, `conj2_residues_converge`,
`amlehLadas_conjecture2`, `amlehLadas_conjecture2_of_isDelaySolution`, `conj3Invariant`,
`conj3Period5Template_isDelaySolution`, `amlehLadas3_one_lt_mul_succ`, `conj3Invariant_succ`,
`conj3_sub_five`, `conj3_diff_ten_sub_five`, `conj3_residues_converge`, `amlehLadas_conjecture3`,
`amlehLadas_conjecture3_of_isDelaySolution`.

## Source correspondence & errata

Corresponds to Amleh–Ladas Conjectures 2 and 3 in `main.tex`.
Source discrepancies: None.
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2306_11929

/-! ### Shared residue-shift and geometric-contraction helpers -/

section SharedHelpers

private lemma tendsto_residue_add {p : ℕ} (hp : 0 < p) {y : ℕ → ℝ} {L : Fin p → ℝ}
    (hres : ∀ r : Fin p, Tendsto (fun m : ℕ ↦ y (p * m + r.1)) atTop (𝓝 (L r))) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ y (p * m + k)) atTop (𝓝 (L ⟨k % p, Nat.mod_lt k hp⟩)) := by
  have hshift := (tendsto_add_atTop_iff_nat (k / p)).mpr (hres ⟨k % p, Nat.mod_lt k hp⟩)
  refine hshift.congr fun m ↦ ?_
  have hidx : p * (m + k / p) + k % p = p * m + k := by
    calc p * (m + k / p) + k % p = p * m + (p * (k / p) + k % p) := by ring
    _ = p * m + k := by rw [Nat.div_add_mod k p]
  rw [hidx]

private lemma lim_add_div_eq {f g h d : ℕ → ℝ} {a b c e : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hh : Tendsto h atTop (𝓝 c))
    (hc : c ≠ 0) (hd : Tendsto d atTop (𝓝 e))
    (heq : ∀ m : ℕ, d m = (f m + g m) / h m) : e = (a + b) / c :=
  tendsto_nhds_unique hd
    (((hf.add hg).div hh hc : Tendsto (fun m ↦ (f m + g m) / h m) _ _).congr
      fun m ↦ (heq m).symm)

private lemma le_add_mul_of_step_le {y : ℕ → ℝ} {p : ℕ}
    (hstep : ∀ n : ℕ, y n ≤ y (n + p)) (k m : ℕ) : y k ≤ y (p * m + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p * (m + 1) + k = (p * m + k) + p by ring]
    exact ih.trans (hstep (p * m + k))

private lemma add_mul_le_of_step_le {y : ℕ → ℝ} {p : ℕ}
    (hstep : ∀ n : ℕ, y (n + p) ≤ y n) (k m : ℕ) : y (p * m + k) ≤ y k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p * (m + 1) + k = (p * m + k) + p by ring]
    exact (hstep (p * m + k)).trans ih

private lemma add_mul_eq_of_step_eq {y : ℕ → ℝ} {p : ℕ}
    (hstep : ∀ n : ℕ, y (n + p) = y n) (k m : ℕ) : y (p * m + k) = y k := by
  induction m with
  | zero => simp
  | succ m ih => rw [show p * (m + 1) + k = (p * m + k) + p by ring, hstep (p * m + k), ih]

private lemma mul4_le_mul4 {a b c d a' b' c' d' : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (haa : a ≤ a') (hbb : b ≤ b') (hcc : c ≤ c') (hdd : d ≤ d') :
    a * b * c * d ≤ a' * b' * c' * d' := by
  have ha' := ha.trans haa
  have hb' := hb.trans hbb
  exact mul_le_mul (mul_le_mul (mul_le_mul haa hbb hb ha') hcc hc (mul_nonneg ha' hb'))
    hdd hd (mul_nonneg (mul_nonneg ha' hb') (hc.trans hcc))

private lemma invariant_sign_preserve {D d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hrec : ∀ n, D (n + 1) = D n / d n) :
    (0 < D 0 → ∀ n, 0 < D n) ∧ (D 0 = 0 → ∀ n, D n = 0) ∧ (D 0 < 0 → ∀ n, D n < 0) := by
  refine ⟨fun h0 n ↦ ?_, fun h0 n ↦ ?_, fun h0 n ↦ ?_⟩
  · induction n with
    | zero => exact h0
    | succ n ih => rw [hrec n]; exact div_pos ih (hd n)
  · induction n with
    | zero => exact h0
    | succ n ih => rw [hrec n, ih, zero_div]
  · induction n with
    | zero => exact h0
    | succ n ih => rw [hrec n]; exact div_neg_of_neg_of_pos ih (hd n)

private lemma tendsto_pos_of_diff_contraction {z : ℕ → ℝ} {q : ℝ} (hzpos : ∀ m, 0 < z m)
    (hzmono : Monotone z) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontr : ∀ m : ℕ, z (m + 2) - z (m + 1) ≤ q * (z (m + 1) - z m)) :
    ∃ Lr : ℝ, 0 < Lr ∧ Tendsto z atTop (𝓝 Lr) := by
  have hdiff : ∀ m : ℕ, z (m + 1) - z m ≤ q ^ m * (z 1 - z 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc z (m + 1 + 1) - z (m + 1) ≤ q * (z (m + 1) - z m) := hcontr m
      _ ≤ q * (q ^ m * (z 1 - z 0)) := mul_le_mul_of_nonneg_left ih hq0
      _ = q ^ (m + 1) * (z 1 - z 0) := by rw [pow_succ']; ring
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hinv : ∀ m : ℕ,
      z m + q ^ m * (z 1 - z 0) / (1 - q) ≤ z 0 + (z 1 - z 0) / (1 - q) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hgeom : q ^ m * (z 1 - z 0) + q ^ (m + 1) * (z 1 - z 0) / (1 - q) =
          q ^ m * (z 1 - z 0) / (1 - q) := by field_simp [h1q.ne']; ring
      have hm_step := hdiff m
      linarith
  have hbdd : BddAbove (Set.range z) := by
    refine ⟨z 0 + (z 1 - z 0) / (1 - q), ?_⟩
    rintro _ ⟨m, rfl⟩
    have hrem : 0 ≤ q ^ m * (z 1 - z 0) / (1 - q) :=
      div_nonneg (mul_nonneg (pow_nonneg hq0 m) (sub_nonneg.mpr (hzmono zero_le_one))) h1q.le
    linarith [hinv m]
  exact ⟨⨆ m : ℕ, z m, (hzpos 0).trans_le (le_ciSup hbdd 0), tendsto_atTop_ciSup hzmono hbdd⟩

private lemma tendsto_pos_of_step_anti {y : ℕ → ℝ} {p N₀ : ℕ} (hNp : N₀ ≤ p)
    (hypos : ∀ n, 0 < y n) (hdec : ∀ n, y (n + p) ≤ y n)
    (hprod : ∀ n, N₀ ≤ n → 1 < y n * y (n + 1)) (r : Fin p) :
    ∃ Lr : ℝ, 0 < Lr ∧ Tendsto (fun m : ℕ ↦ y (p * m + r.1)) atTop (𝓝 Lr) := by
  let z : ℕ → ℝ := fun m ↦ y (p * m + r.1)
  have hz_anti : Antitone z := antitone_nat_of_succ_le fun m ↦ by
    change y (p * (m + 1) + r.1) ≤ y (p * m + r.1)
    rw [show p * (m + 1) + r.1 = (p * m + r.1) + p by ring]
    exact hdec (p * m + r.1)
  have hbdd : BddBelow (Set.range z) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (hypos _).le⟩
  have htend : Tendsto z atTop (𝓝 (⨅ m : ℕ, z m)) := tendsto_atTop_ciInf hz_anti hbdd
  have htend_shift : Tendsto (fun m : ℕ ↦ z (m + 1)) atTop (𝓝 (⨅ m : ℕ, z m)) :=
    (tendsto_add_atTop_iff_nat 1).mpr htend
  have hyr1 : 0 < y (r.1 + 1) := hypos (r.1 + 1)
  have hlow : ∀ m : ℕ, 1 / y (r.1 + 1) ≤ z (m + 1) := fun m ↦ by
    have hge : N₀ ≤ p * (m + 1) + r.1 :=
      calc N₀ ≤ p := hNp
      _ ≤ p * (m + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos m)
      _ ≤ p * (m + 1) + r.1 := Nat.le_add_right _ _
    have hprod1 : 1 < z (m + 1) * y (p * (m + 1) + r.1 + 1) := hprod _ hge
    have hle_next := add_mul_le_of_step_le hdec (r.1 + 1) (m + 1)
    rw [show p * (m + 1) + r.1 + 1 = p * (m + 1) + (r.1 + 1) by omega] at hprod1
    exact (div_le_iff₀ hyr1).mpr
      (hprod1.trans_le (mul_le_mul_of_nonneg_left hle_next (hypos _).le)).le
  refine ⟨⨅ m : ℕ, z m, ?_, htend⟩
  exact (div_pos zero_lt_one hyr1).trans_le
    (le_of_tendsto_of_tendsto tendsto_const_nhds htend_shift (Eventually.of_forall hlow))

end SharedHelpers

/-! ### 1. Amleh–Ladas Conjecture 2 (`amlehLadas2Step`) -/

section Conjecture2

private lemma conj2T0 (φ ψ : ℝ) (h : 0 < 4) : conj2Period4Template φ ψ ⟨0, h⟩ = φ := rfl
private lemma conj2T1 (φ ψ : ℝ) (h : 1 < 4) : conj2Period4Template φ ψ ⟨1, h⟩ = ψ := rfl
private lemma conj2T2 (φ ψ : ℝ) (h : 2 < 4) :
    conj2Period4Template φ ψ ⟨2, h⟩ = (φ + ψ ^ 2) / (φ * ψ - 1) := rfl
private lemma conj2T3 (φ ψ : ℝ) (h : 3 < 4) :
    conj2Period4Template φ ψ ⟨3, h⟩ = (φ ^ 2 + ψ) / (φ * ψ - 1) := rfl

/-- Every entry of `conj2Period4Template φ ψ` is strictly positive whenever `0 < φ`, `0 < ψ`,
and `1 < φ * ψ`. -/
theorem conj2Period4Template_pos {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) (hprod : 1 < φ * ψ)
    (i : Fin 4) : 0 < conj2Period4Template φ ψ i := by
  have hden : 0 < φ * ψ - 1 := sub_pos.mpr hprod
  fin_cases i
  · rw [conj2T0]; exact hφ
  · rw [conj2T1]; exact hψ
  · rw [conj2T2]; positivity
  · rw [conj2T3]; positivity

/-- The canonical periodic sequence generated by `conj2Period4Template φ ψ` (`0 < φ`, `0 < ψ`,
`1 < φ * ψ`) is strictly positive for all `n : ℕ`. -/
theorem periodicSeqOfFin_conj2Period4Template_pos {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ)
    (hprod : 1 < φ * ψ) (n : ℕ) :
    0 < periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ) n := by
  rw [periodicSeqOfFin_apply]; exact conj2Period4Template_pos hφ hψ hprod _

/-- Whenever `0 < φ`, `0 < ψ`, and `1 < φ * ψ`, the periodic sequence
`periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ)` is a solution of
`amlehLadas2Step`. -/
theorem conj2Period4Template_isDelaySolution {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ)
    (hprod : 1 < φ * ψ) :
    Dynamics.IsDelaySolution amlehLadas2Step
      (periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ)) := by
  rw [Dynamics.isDelaySolution_iff]
  intro n
  rw [amlehLadas2Step_apply]
  simp only [periodicSeqOfFin_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.add_zero]
  have hden : φ * ψ - 1 ≠ 0 := (sub_pos.mpr hprod).ne'
  have hden' : ψ * φ - 1 ≠ 0 := by linarith
  have h2ne : (φ + ψ ^ 2) / (φ * ψ - 1) ≠ 0 := div_ne_zero (by positivity) hden
  have h3ne : (φ ^ 2 + ψ) / (φ * ψ - 1) ≠ 0 := div_ne_zero (by positivity) hden
  rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with h | h | h | h
  · simp only [h, show (n + 1) % 4 = 1 by omega, show (n + 2) % 4 = 2 by omega,
      show (n + 3) % 4 = 3 by omega]
    rw [conj2T3, conj2T2, conj2T0, conj2T1, eq_div_iff hψ.ne']; field_simp [hden]; ring
  · simp only [h, show (n + 1) % 4 = 2 by omega, show (n + 2) % 4 = 3 by omega,
      show (n + 3) % 4 = 0 by omega]
    rw [conj2T0, conj2T3, conj2T1, conj2T2, eq_div_iff h2ne]; field_simp [hden]; ring
  · simp only [h, show (n + 1) % 4 = 3 by omega, show (n + 2) % 4 = 0 by omega,
      show (n + 3) % 4 = 1 by omega]
    rw [conj2T1, conj2T0, conj2T2, conj2T3, eq_div_iff h3ne]; field_simp [hden, hden']; ring
  · simp only [h, show (n + 1) % 4 = 0 by omega, show (n + 2) % 4 = 1 by omega,
      show (n + 3) % 4 = 2 by omega]
    rw [conj2T2, conj2T1, conj2T3, conj2T0, eq_div_iff hφ.ne']; field_simp [hden]; ring

/-- The periodic template `periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ)`
has period `4`. -/
theorem conj2Period4Template_periodic (φ ψ : ℝ) :
    Function.Periodic (periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ)) 4 :=
  periodic_periodicSeqOfFin (by decide : 0 < 4) _

private lemma amlehLadas2_step_eq (init : Fin 3 → ℝ) (k : ℕ) :
    Dynamics.delayOrbit amlehLadas2Step init (k + 3) =
      (Dynamics.delayOrbit amlehLadas2Step init (k + 2) +
          Dynamics.delayOrbit amlehLadas2Step init k) /
        Dynamics.delayOrbit amlehLadas2Step init (k + 1) := by
  rw [Dynamics.delayOrbit_add, amlehLadas2Step_apply]
  simp only [Fin.val_two, Fin.val_zero, Nat.add_zero, Fin.val_one]

private lemma amlehLadas2_ne_zero {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (k : ℕ) : Dynamics.delayOrbit amlehLadas2Step init k ≠ 0 :=
  (delayOrbit_amlehLadas2Step_pos hinit k).ne'

/-- Exact rational formula for `y (k + 3) * y (k + 4) - 1` along any positive trajectory of
`amlehLadas2Step`. -/
theorem amlehLadas2_prod_sub_one_eq {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (k : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    y (k + 3) * y (k + 4) - 1 =
      (y k ^ 2 + y k * y (k + 1) ^ 2 + 2 * y k * y (k + 2) + y (k + 2) ^ 2) /
        (y (k + 1) ^ 2 * y (k + 2)) := by
  intro y; dsimp only [y]
  rw [amlehLadas2_step_eq init (k + 1), amlehLadas2_step_eq init k]
  field_simp [amlehLadas2_ne_zero hinit (k + 1), amlehLadas2_ne_zero hinit (k + 2)]; ring

/-- Along any positive trajectory of `amlehLadas2Step`, every consecutive product from index `3`
onward satisfies `1 < y n * y (n + 1)`. -/
theorem amlehLadas2_one_lt_mul_succ {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    {n : ℕ} (hn : 3 ≤ n) :
    1 < Dynamics.delayOrbit amlehLadas2Step init n *
      Dynamics.delayOrbit amlehLadas2Step init (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  have hy0 := delayOrbit_amlehLadas2Step_pos hinit k
  have hy1 := delayOrbit_amlehLadas2Step_pos hinit (k + 1)
  have hy2 := delayOrbit_amlehLadas2Step_pos hinit (k + 2)
  rw [← sub_pos, amlehLadas2_prod_sub_one_eq hinit k]; positivity

/-- Monotonicity invariant $D_2(n) = y_n y_{n+1} y_{n+2} - y_n - y_{n+1}^2 - y_{n+2}$ for
Amleh–Ladas Conjecture 2. -/
@[expose] def conj2Invariant (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y n * y (n + 1) * y (n + 2) - y n - y (n + 1) ^ 2 - y (n + 2)

/-- Definitional unfolding of `conj2Invariant`. -/
theorem conj2Invariant_def (y : ℕ → ℝ) :
    conj2Invariant y = fun n ↦ y n * y (n + 1) * y (n + 2) - y n - y (n + 1) ^ 2 - y (n + 2) :=
  rfl

/-- Pointwise evaluation formula for `conj2Invariant`. -/
@[simp, grind =]
theorem conj2Invariant_apply (y : ℕ → ℝ) (n : ℕ) :
    conj2Invariant y n = y n * y (n + 1) * y (n + 2) - y n - y (n + 1) ^ 2 - y (n + 2) :=
  rfl

/-- One-step recurrence `D₂ (n + 1) = D₂ n / y (n + 1)` along positive orbits of
`amlehLadas2Step`. -/
theorem conj2Invariant_succ {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    conj2Invariant y (n + 1) = conj2Invariant y n / y (n + 1) := by
  intro y; dsimp only [y]; simp only [conj2Invariant_apply]
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    amlehLadas2_step_eq init n]
  field_simp [amlehLadas2_ne_zero hinit (n + 1)]; ring

/-- Four-step difference identity `y (n + 4) - y n = -D₂ n / (y (n + 1) * y (n + 2))`. -/
theorem conj2_sub_four {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    y (n + 4) - y n = -conj2Invariant y n / (y (n + 1) * y (n + 2)) := by
  intro y; dsimp only [y]
  rw [conj2Invariant_apply, amlehLadas2_step_eq init (n + 1), amlehLadas2_step_eq init n]
  field_simp [amlehLadas2_ne_zero hinit (n + 1), amlehLadas2_ne_zero hinit (n + 2)]; ring

/-- Four-step recurrence for `conj2Invariant` along positive orbits of `amlehLadas2Step`. -/
theorem conj2Invariant_add_four {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    conj2Invariant y (n + 4) =
      conj2Invariant y n / (y (n + 1) * y (n + 2) * y (n + 3) * y (n + 4)) := by
  intro y; dsimp only [y]
  have h1 := conj2Invariant_succ hinit n
  have h2 := conj2Invariant_succ hinit (n + 1)
  have h3 := conj2Invariant_succ hinit (n + 2)
  have h4 := conj2Invariant_succ hinit (n + 3)
  dsimp only at h1 h2 h3 h4
  rw [show n + 4 = n + 3 + 1 by omega, h4, show n + 3 = n + 2 + 1 by omega, h3,
    show n + 2 = n + 1 + 1 by omega, h2, h1]
  field_simp [amlehLadas2_ne_zero hinit (n + 1), amlehLadas2_ne_zero hinit (n + 2),
    amlehLadas2_ne_zero hinit (n + 3), amlehLadas2_ne_zero hinit (n + 4)]

/-- Exact four-step difference contraction identity:
`y (n + 8) - y (n + 4) = (y (n + 4) - y n) / (y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6))`. -/
theorem conj2_diff_eight_sub_four {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    y (n + 8) - y (n + 4) =
      (y (n + 4) - y n) / (y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6)) := by
  intro y; dsimp only [y]
  have h84 := conj2_sub_four hinit (n + 4)
  have h40 := conj2_sub_four hinit n
  have hinv := conj2Invariant_add_four hinit n
  dsimp only at h84 h40 hinv
  rw [show n + 4 + 4 = n + 8 by omega, show n + 4 + 1 = n + 5 by omega,
    show n + 4 + 2 = n + 6 by omega] at h84
  rw [h84, hinv, h40]
  field_simp [amlehLadas2_ne_zero hinit (n + 1), amlehLadas2_ne_zero hinit (n + 2),
    amlehLadas2_ne_zero hinit (n + 3), amlehLadas2_ne_zero hinit (n + 4),
    amlehLadas2_ne_zero hinit (n + 5), amlehLadas2_ne_zero hinit (n + 6)]

private lemma conj2_sign_and_step {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    let y := Dynamics.delayOrbit amlehLadas2Step init
    (0 < conj2Invariant y 0 → ∀ n, y (n + 4) < y n) ∧
      (conj2Invariant y 0 = 0 → ∀ n, y (n + 4) = y n) ∧
      (conj2Invariant y 0 < 0 → ∀ n, y n < y (n + 4)) := by
  intro y
  have hypos : ∀ k, 0 < y k := delayOrbit_amlehLadas2Step_pos hinit
  obtain ⟨hp, hz, hn⟩ := invariant_sign_preserve
    (fun k ↦ hypos (k + 1)) (fun k ↦ conj2Invariant_succ hinit k)
  refine ⟨fun h0 n ↦ sub_neg.mp ?_, fun h0 n ↦ sub_eq_zero.mp ?_, fun h0 n ↦ sub_pos.mp ?_⟩
  · rw [conj2_sub_four hinit n]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hp h0 n))
      (mul_pos (hypos (n + 1)) (hypos (n + 2)))
  · rw [conj2_sub_four hinit n, hz h0 n, neg_zero, zero_div]
  · rw [conj2_sub_four hinit n]
    exact div_pos (neg_pos.mpr (hn h0 n)) (mul_pos (hypos (n + 1)) (hypos (n + 2)))

private lemma conj2_exists_pos_limits {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ L : Fin 4 → ℝ, (∀ r : Fin 4, 0 < L r) ∧
      ∀ r : Fin 4,
        Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas2Step init (4 * m + r.1))
          atTop (𝓝 (L r)) := by
  let y := Dynamics.delayOrbit amlehLadas2Step init
  have hypos : ∀ n, 0 < y n := delayOrbit_amlehLadas2Step_pos hinit
  obtain ⟨hdec_of, heq_of, hinc_of⟩ := conj2_sign_and_step hinit
  rcases lt_trichotomy (conj2Invariant y 0) 0 with hneg | hzero | hpos
  · have hinc : ∀ n, y n ≤ y (n + 4) := fun n ↦ (hinc_of hneg n).le
    let B : ℝ := y 3 * y 4 * y 5 * y 6
    have hB1 : 1 < B := by
      have h34 := amlehLadas2_one_lt_mul_succ hinit (n := 3) (by decide)
      have h56 := amlehLadas2_one_lt_mul_succ hinit (n := 5) (by decide)
      have hmul := mul_lt_mul h34 h56.le zero_lt_one (by positivity)
      linarith [show B = (y 3 * y 4) * (y 5 * y 6) by dsimp [B]; ring]
    have hB_pos : 0 < B := zero_lt_one.trans hB1
    have hB_le : ∀ n : ℕ, B ≤ y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6) := fun n ↦ by
      let q := n / 4
      have hsplit : 4 * q + n % 4 = n := Nat.div_add_mod n 4
      have h0 : ∀ k, y k ≤ y (4 * q + k) := fun k ↦ le_add_mul_of_step_le hinc k q
      have h1 : ∀ k, y k ≤ y (4 * (q + 1) + k) := fun k ↦ le_add_mul_of_step_le hinc k (q + 1)
      have hnn : ∀ k, 0 ≤ y k := fun k ↦ (hypos k).le
      rcases (by omega : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with
          hr | hr | hr | hr
      · rw [show n + 3 = 4 * q + 3 by omega, show n + 4 = 4 * q + 4 by omega,
          show n + 5 = 4 * q + 5 by omega, show n + 6 = 4 * q + 6 by omega]
        exact mul4_le_mul4 (hnn _) (hnn _) (hnn _) (hnn _) (h0 3) (h0 4) (h0 5) (h0 6)
      · rw [show n + 3 = 4 * q + 4 by omega, show n + 4 = 4 * q + 5 by omega,
          show n + 5 = 4 * q + 6 by omega, show n + 6 = 4 * (q + 1) + 3 by omega]
        calc B = y 4 * y 5 * y 6 * y 3 := by dsimp [B]; ring
        _ ≤ _ := mul4_le_mul4 (hnn _) (hnn _) (hnn _) (hnn _) (h0 4) (h0 5) (h0 6) (h1 3)
      · rw [show n + 3 = 4 * q + 5 by omega, show n + 4 = 4 * q + 6 by omega,
          show n + 5 = 4 * (q + 1) + 3 by omega, show n + 6 = 4 * (q + 1) + 4 by omega]
        calc B = y 5 * y 6 * y 3 * y 4 := by dsimp [B]; ring
        _ ≤ _ := mul4_le_mul4 (hnn _) (hnn _) (hnn _) (hnn _) (h0 5) (h0 6) (h1 3) (h1 4)
      · rw [show n + 3 = 4 * q + 6 by omega, show n + 4 = 4 * (q + 1) + 3 by omega,
          show n + 5 = 4 * (q + 1) + 4 by omega, show n + 6 = 4 * (q + 1) + 5 by omega]
        calc B = y 6 * y 3 * y 4 * y 5 := by dsimp [B]; ring
        _ ≤ _ := mul4_le_mul4 (hnn _) (hnn _) (hnn _) (hnn _) (h0 6) (h1 3) (h1 4) (h1 5)
    have hconv : ∀ r : Fin 4, ∃ Lr : ℝ, 0 < Lr ∧
        Tendsto (fun m : ℕ ↦ y (4 * m + r.1)) atTop (𝓝 Lr) := fun r ↦ by
      let z : ℕ → ℝ := fun m ↦ y (4 * m + r.1)
      have hz_mono : Monotone z := monotone_nat_of_le_succ fun m ↦ by
        change y (4 * m + r.1) ≤ y (4 * (m + 1) + r.1)
        rw [show 4 * (m + 1) + r.1 = (4 * m + r.1) + 4 by omega]
        exact hinc (4 * m + r.1)
      refine tendsto_pos_of_diff_contraction (fun m ↦ hypos _) hz_mono (by positivity)
        ((div_lt_one hB_pos).mpr hB1) fun m ↦ ?_
      let n := 4 * m + r.1
      have heq : z (m + 2) - z (m + 1) =
          (z (m + 1) - z m) / (y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6)) := by
        dsimp only [z]
        rw [show 4 * (m + 2) + r.1 = n + 8 by omega, show 4 * (m + 1) + r.1 = n + 4 by omega,
          show 4 * m + r.1 = n by omega]
        exact conj2_diff_eight_sub_four hinit n
      rw [heq, div_eq_mul_one_div, mul_comm (1 / B)]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hB_pos (hB_le n))
        (sub_nonneg.mpr (hz_mono (Nat.le_succ m)))
    choose L hL using hconv
    exact ⟨L, fun r ↦ (hL r).1, fun r ↦ (hL r).2⟩
  · exact ⟨fun r ↦ y r.1, fun r ↦ hypos r.1, fun r ↦ tendsto_const_nhds.congr fun m ↦
      (add_mul_eq_of_step_eq (heq_of hzero) r.1 m).symm⟩
  · have hconv : ∀ r : Fin 4, ∃ Lr : ℝ, 0 < Lr ∧
        Tendsto (fun m : ℕ ↦ y (4 * m + r.1)) atTop (𝓝 Lr) := fun r ↦
      tendsto_pos_of_step_anti (by decide : 3 ≤ 4) hypos
        (fun n ↦ (hdec_of hpos n).le) (fun _ hn ↦ amlehLadas2_one_lt_mul_succ hinit hn) r
    choose L hL using hconv
    exact ⟨L, fun r ↦ (hL r).1, fun r ↦ (hL r).2⟩

private lemma conj2_limit_cycle {init : Fin 3 → ℝ} {L : Fin 4 → ℝ}
    (hLpos : ∀ r : Fin 4, 0 < L r)
    (hres : ∀ r : Fin 4,
      Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas2Step init (4 * m + r.1))
        atTop (𝓝 (L r))) :
    1 < L 0 * L 1 ∧ L = conj2Period4Template (L 0) (L 1) := by
  have hlim_add := fun k ↦ tendsto_residue_add (by decide : 0 < 4) hres k
  have hlim3 : L 3 = (L 2 + L 0) / L 1 :=
    lim_add_div_eq (hlim_add 2) (hlim_add 0) (hlim_add 1) (hLpos 1).ne' (hlim_add 3) fun m ↦ by
      simpa only [Nat.add_assoc, Nat.add_zero] using amlehLadas2_step_eq init (4 * m)
  have hlim0 : L 0 = (L 3 + L 1) / L 2 :=
    lim_add_div_eq (hlim_add 3) (hlim_add 1) (hlim_add 2) (hLpos 2).ne' (hlim_add 4) fun m ↦ by
      simpa only [Nat.add_assoc] using amlehLadas2_step_eq init (4 * m + 1)
  have hL0 := hLpos 0
  have hL1 := hLpos 1
  have hL2 := hLpos 2
  have hmul31 : L 3 * L 1 = L 2 + L 0 := (eq_div_iff hL1.ne').mp hlim3
  have hmul02 : L 0 * L 2 = L 3 + L 1 := (eq_div_iff hL2.ne').mp hlim0
  have hid : (L 0 * L 1 - 1) * L 2 = L 0 + L 1 ^ 2 := by linear_combination L 1 * hmul02 + hmul31
  have hden_pos : 0 < L 0 * L 1 - 1 := pos_of_mul_pos_left (by rw [hid]; positivity) hL2.le
  have hL2_eq : L 2 = (L 0 + L 1 ^ 2) / (L 0 * L 1 - 1) :=
    (eq_div_iff hden_pos.ne').mpr (by linarith [hid])
  have hL3_eq : L 3 = (L 0 ^ 2 + L 1) / (L 0 * L 1 - 1) := by
    rw [hlim3, hL2_eq]; field_simp [hL1.ne', hden_pos.ne']; ring
  refine ⟨sub_pos.mp hden_pos, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl
  · rw [conj2T2]; exact hL2_eq
  · rw [conj2T3]; exact hL3_eq

/-- Residue-subsequence form of **Amleh–Ladas Conjecture 2**: for any positive initial history
`init : Fin 3 → ℝ`, there exist `0 < φ, ψ` with `1 < φ * ψ` such that each modulo-`4` residue
subsequence `m ↦ delayOrbit amlehLadas2Step init (4 * m + r)` converges to the corresponding
coordinate of `conj2Period4Template φ ψ`. -/
theorem conj2_residues_converge {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      ∀ r : Fin 4,
        Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas2Step init (4 * m + r.1))
          atTop (𝓝 (conj2Period4Template φ ψ r)) := by
  obtain ⟨L, hLpos, hres⟩ := conj2_exists_pos_limits hinit
  obtain ⟨hprod, hL_eq⟩ := conj2_limit_cycle hLpos hres
  exact ⟨L 0, L 1, hLpos 0, hLpos 1, hprod, fun r ↦ by rw [← hL_eq]; exact hres r⟩

/-- **Amleh–Ladas Conjecture 2**: for any positive initial conditions `init : Fin 3 → ℝ`, the
orbit `y := Dynamics.delayOrbit amlehLadas2Step init` of $x_{n+1} = (x_n + x_{n-2}) / x_{n-1}$
converges to a positive period-four cycle `conj2Period4Template φ ψ` with `1 < φ * ψ`. -/
theorem amlehLadas_conjecture2 {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      Tendsto (fun n : ℕ ↦
        Dynamics.delayOrbit amlehLadas2Step init n -
          periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ) n)
        atTop (𝓝 0) := by
  obtain ⟨φ, ψ, hφ, hψ, hprod, hres⟩ := conj2_residues_converge hinit
  exact ⟨φ, ψ, hφ, hψ, hprod,
    tendsto_sub_periodicSeqOfFin_of_residues (by decide : 0 < 4)
      (conj2Period4Template φ ψ) hres⟩

/-- Arbitrary-solution formulation of **Amleh–Ladas Conjecture 2** for any positive
`Dynamics.IsDelaySolution amlehLadas2Step y`. -/
theorem amlehLadas_conjecture2_of_isDelaySolution {y : ℕ → ℝ}
    (hy : Dynamics.IsDelaySolution amlehLadas2Step y) (hinit : ∀ i : Fin 3, 0 < y i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      Tendsto (fun n : ℕ ↦
        y n - periodicSeqOfFin (by decide : 0 < 4) (conj2Period4Template φ ψ) n)
        atTop (𝓝 0) := by
  rw [Dynamics.eq_delayOrbit_of_isDelaySolution hy]; exact amlehLadas_conjecture2 hinit

end Conjecture2

/-! ### 2. Amleh–Ladas Conjecture 3 (`amlehLadas3Step`) -/

section Conjecture3

private lemma conj3T0 (φ ψ : ℝ) (h : 0 < 5) : conj3Period5Template φ ψ ⟨0, h⟩ = φ := rfl
private lemma conj3T1 (φ ψ : ℝ) (h : 1 < 5) : conj3Period5Template φ ψ ⟨1, h⟩ = ψ := rfl
private lemma conj3T2 (φ ψ : ℝ) (h : 2 < 5) :
    conj3Period5Template φ ψ ⟨2, h⟩ = (1 + φ) / (φ * ψ - 1) := rfl
private lemma conj3T3 (φ ψ : ℝ) (h : 3 < 5) :
    conj3Period5Template φ ψ ⟨3, h⟩ = φ * ψ - 1 := rfl
private lemma conj3T4 (φ ψ : ℝ) (h : 4 < 5) :
    conj3Period5Template φ ψ ⟨4, h⟩ = (1 + ψ) / (φ * ψ - 1) := rfl

/-- Every entry of `conj3Period5Template φ ψ` is strictly positive whenever `0 < φ`, `0 < ψ`,
and `1 < φ * ψ`. -/
theorem conj3Period5Template_pos {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ) (hprod : 1 < φ * ψ)
    (i : Fin 5) : 0 < conj3Period5Template φ ψ i := by
  have hden : 0 < φ * ψ - 1 := sub_pos.mpr hprod
  fin_cases i
  · rw [conj3T0]; exact hφ
  · rw [conj3T1]; exact hψ
  · rw [conj3T2]; positivity
  · rw [conj3T3]; exact hden
  · rw [conj3T4]; positivity

/-- The canonical periodic sequence generated by `conj3Period5Template φ ψ` (`0 < φ`, `0 < ψ`,
`1 < φ * ψ`) is strictly positive for all `n : ℕ`. -/
theorem periodicSeqOfFin_conj3Period5Template_pos {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ)
    (hprod : 1 < φ * ψ) (n : ℕ) :
    0 < periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ) n := by
  rw [periodicSeqOfFin_apply]; exact conj3Period5Template_pos hφ hψ hprod _

/-- Whenever `0 < φ`, `0 < ψ`, and `1 < φ * ψ`, the periodic sequence
`periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ)` is a solution of
`amlehLadas3Step`. -/
theorem conj3Period5Template_isDelaySolution {φ ψ : ℝ} (hφ : 0 < φ) (hψ : 0 < ψ)
    (hprod : 1 < φ * ψ) :
    Dynamics.IsDelaySolution amlehLadas3Step
      (periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ)) := by
  rw [Dynamics.isDelaySolution_iff]
  intro n
  rw [amlehLadas3Step_apply]
  simp only [periodicSeqOfFin_apply, Fin.val_zero, Fin.val_two, Nat.add_zero]
  have hden : φ * ψ - 1 ≠ 0 := (sub_pos.mpr hprod).ne'
  have hsum1 : 1 + φ ≠ 0 := by positivity
  have hsum2 : 1 + ψ ≠ 0 := by positivity
  rcases (by omega :
      n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with h | h | h | h | h
  · simp only [h, show (n + 2) % 5 = 2 by omega, show (n + 3) % 5 = 3 by omega]
    rw [conj3T3, conj3T0, conj3T2]; field_simp [hden, hsum1]
  · simp only [h, show (n + 2) % 5 = 3 by omega, show (n + 3) % 5 = 4 by omega]
    rw [conj3T4, conj3T1, conj3T3]
  · simp only [h, show (n + 2) % 5 = 4 by omega, show (n + 3) % 5 = 0 by omega]
    rw [conj3T0, conj3T2, conj3T4]; field_simp [hden, hsum2]; ring
  · simp only [h, show (n + 2) % 5 = 0 by omega, show (n + 3) % 5 = 1 by omega]
    rw [conj3T1, conj3T3, conj3T0]; field_simp [hφ.ne']; ring
  · simp only [h, show (n + 2) % 5 = 1 by omega, show (n + 3) % 5 = 2 by omega]
    rw [conj3T2, conj3T4, conj3T1]; field_simp [hψ.ne', hden]; ring

/-- The periodic template `periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ)`
has period `5`. -/
theorem conj3Period5Template_periodic (φ ψ : ℝ) :
    Function.Periodic (periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ)) 5 :=
  periodic_periodicSeqOfFin (by decide : 0 < 5) _

private lemma amlehLadas3_step_eq (init : Fin 3 → ℝ) (k : ℕ) :
    Dynamics.delayOrbit amlehLadas3Step init (k + 3) =
      (1 + Dynamics.delayOrbit amlehLadas3Step init k) /
        Dynamics.delayOrbit amlehLadas3Step init (k + 2) := by
  rw [Dynamics.delayOrbit_add, amlehLadas3Step_apply]
  simp only [Fin.val_zero, Nat.add_zero, Fin.val_two]

private lemma amlehLadas3_ne_zero {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (k : ℕ) : Dynamics.delayOrbit amlehLadas3Step init k ≠ 0 :=
  (delayOrbit_amlehLadas3Step_pos hinit k).ne'

/-- Exact product identity `y (k + 2) * y (k + 3) = 1 + y k` along any positive trajectory of
`amlehLadas3Step`. -/
theorem amlehLadas3_mul_succ_eq {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (k : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    y (k + 2) * y (k + 3) = 1 + y k := by
  intro y; dsimp only [y]
  rw [amlehLadas3_step_eq init k]; field_simp [amlehLadas3_ne_zero hinit (k + 2)]

/-- Along any positive trajectory of `amlehLadas3Step`, every consecutive product from index `2`
onward satisfies `1 < y n * y (n + 1)`. -/
theorem amlehLadas3_one_lt_mul_succ {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    {n : ℕ} (hn : 2 ≤ n) :
    1 < Dynamics.delayOrbit amlehLadas3Step init n *
      Dynamics.delayOrbit amlehLadas3Step init (n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 + 1 = k + 3 by omega, amlehLadas3_mul_succ_eq hinit k]
  linarith [delayOrbit_amlehLadas3Step_pos hinit k]

/-- Monotonicity invariant $D_3(n) = y_n y_{n+1} y_{n+2} - y_n - y_{n+2} - 1$ for
Amleh–Ladas Conjecture 3. -/
@[expose] def conj3Invariant (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y n * y (n + 1) * y (n + 2) - y n - y (n + 2) - 1

/-- Definitional unfolding of `conj3Invariant`. -/
theorem conj3Invariant_def (y : ℕ → ℝ) :
    conj3Invariant y = fun n ↦ y n * y (n + 1) * y (n + 2) - y n - y (n + 2) - 1 :=
  rfl

/-- Pointwise evaluation formula for `conj3Invariant`. -/
@[simp, grind =]
theorem conj3Invariant_apply (y : ℕ → ℝ) (n : ℕ) :
    conj3Invariant y n = y n * y (n + 1) * y (n + 2) - y n - y (n + 2) - 1 :=
  rfl

/-- One-step recurrence `D₃ (n + 1) = D₃ n / y (n + 2)` along positive orbits of
`amlehLadas3Step`. -/
theorem conj3Invariant_succ {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    conj3Invariant y (n + 1) = conj3Invariant y n / y (n + 2) := by
  intro y; dsimp only [y]; simp only [conj3Invariant_apply]
  rw [show n + 1 + 1 = n + 2 by omega, show n + 1 + 2 = n + 3 by omega,
    amlehLadas3_step_eq init n]
  field_simp [amlehLadas3_ne_zero hinit (n + 2)]; ring

/-- Five-step difference identity `y (n + 5) - y n = -D₃ n / (y (n + 2) * (y (n + 1) + 1))`. -/
theorem conj3_sub_five {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    y (n + 5) - y n = -conj3Invariant y n / (y (n + 2) * (y (n + 1) + 1)) := by
  intro y
  have hstep : ∀ k, y (k + 3) = (1 + y k) / y (k + 2) := amlehLadas3_step_eq init
  have hypos : ∀ k, 0 < y k := delayOrbit_amlehLadas3Step_pos hinit
  have hyne : ∀ k, y k ≠ 0 := fun k ↦ (hypos k).ne'
  have ha1 : y n + 1 ≠ 0 := by have := hypos n; positivity
  have hb1 : y (n + 1) + 1 ≠ 0 := by have := hypos (n + 1); positivity
  have hy3 : y (n + 3) = (y n + 1) / y (n + 2) := by rw [hstep n, add_comm]
  have hy4 : y (n + 4) = y (n + 2) * (y (n + 1) + 1) / (y n + 1) := by
    rw [show n + 4 = n + 1 + 3 by omega, hstep (n + 1), show n + 1 + 2 = n + 3 by omega, hy3]
    field_simp [hyne (n + 2), ha1]; ring
  have hy5 : y (n + 5) = (y n + 1) * (y (n + 2) + 1) / (y (n + 2) * (y (n + 1) + 1)) := by
    rw [show n + 5 = n + 2 + 3 by omega, hstep (n + 2), show n + 2 + 2 = n + 4 by omega, hy4]
    field_simp [hyne (n + 2), ha1, hb1]; ring
  rw [conj3Invariant_apply, hy5]
  field_simp [hyne (n + 2), hb1]; ring

/-- Five-step recurrence for `conj3Invariant` along positive orbits of `amlehLadas3Step`. -/
theorem conj3Invariant_add_five {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    conj3Invariant y (n + 5) =
      conj3Invariant y n / (y (n + 2) * y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6)) := by
  intro y; dsimp only [y]
  have h1 := conj3Invariant_succ hinit n
  have h2 := conj3Invariant_succ hinit (n + 1)
  have h3 := conj3Invariant_succ hinit (n + 2)
  have h4 := conj3Invariant_succ hinit (n + 3)
  have h5 := conj3Invariant_succ hinit (n + 4)
  dsimp only at h1 h2 h3 h4 h5
  rw [show n + 5 = n + 4 + 1 by omega, h5, show n + 4 + 2 = n + 6 by omega,
    show n + 4 = n + 3 + 1 by omega, h4, show n + 3 + 2 = n + 5 by omega,
    show n + 3 = n + 2 + 1 by omega, h3, show n + 2 + 2 = n + 4 by omega,
    show n + 2 = n + 1 + 1 by omega, h2, show n + 1 + 2 = n + 3 by omega, h1]
  field_simp [amlehLadas3_ne_zero hinit (n + 2), amlehLadas3_ne_zero hinit (n + 3),
    amlehLadas3_ne_zero hinit (n + 4), amlehLadas3_ne_zero hinit (n + 5),
    amlehLadas3_ne_zero hinit (n + 6)]

/-- Exact five-step difference contraction identity along positive trajectories of
`amlehLadas3Step`. -/
theorem conj3_diff_ten_sub_five {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i)
    (n : ℕ) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    y (n + 10) - y (n + 5) =
      (y (n + 5) - y n) * (y (n + 2) * (y n + 1) * (y (n + 1) + 1)) /
        ((y n + y (n + 1) * y (n + 2) + y (n + 2) + 1) *
          (y n * y (n + 1) + y n * y (n + 2) + 2 * y n + y (n + 1) * y (n + 2) +
            y (n + 1) + 2 * y (n + 2) + 2)) := by
  intro y
  have hstep : ∀ k, y (k + 3) = (1 + y k) / y (k + 2) := amlehLadas3_step_eq init
  have hypos : ∀ k, 0 < y k := delayOrbit_amlehLadas3Step_pos hinit
  have hyne : ∀ k, y k ≠ 0 := fun k ↦ (hypos k).ne'
  have ha := hypos n
  have hb := hypos (n + 1)
  have hc := hypos (n + 2)
  have ha1 : y n + 1 ≠ 0 := by positivity
  have hb1 : y (n + 1) + 1 ≠ 0 := by positivity
  have hc1 : y (n + 2) + 1 ≠ 0 := by positivity
  have hac1 : y n + y (n + 2) + 1 ≠ 0 := by positivity
  have hy61 : y (n + 6) + 1 ≠ 0 := by have := hypos (n + 6); positivity
  have hden1 : y n + y (n + 1) * y (n + 2) + y (n + 2) + 1 ≠ 0 := by positivity
  have hden2 : y n * y (n + 1) + y n * y (n + 2) + 2 * y n + y (n + 1) * y (n + 2) +
      y (n + 1) + 2 * y (n + 2) + 2 ≠ 0 := by positivity
  have heq3 : y (n + 3) = (y n + 1) / y (n + 2) := by rw [hstep n, add_comm]
  have heq4 : y (n + 4) = y (n + 2) * (y (n + 1) + 1) / (y n + 1) := by
    rw [show n + 4 = n + 1 + 3 by omega, hstep (n + 1), show n + 1 + 2 = n + 3 by omega, heq3]
    field_simp [hyne (n + 2), ha1]; ring
  have heq5 : y (n + 5) = (y n + 1) * (y (n + 2) + 1) / (y (n + 2) * (y (n + 1) + 1)) := by
    rw [show n + 5 = n + 2 + 3 by omega, hstep (n + 2), show n + 2 + 2 = n + 4 by omega, heq4]
    field_simp [hyne (n + 2), ha1, hb1]; ring
  have heq6 : y (n + 6) =
      (y (n + 1) + 1) * (y n + y (n + 2) + 1) / ((y n + 1) * (y (n + 2) + 1)) := by
    rw [show n + 6 = n + 3 + 3 by omega, hstep (n + 3), show n + 3 + 2 = n + 5 by omega,
      heq3, heq5]
    field_simp [hyne (n + 2), ha1, hb1, hc1]; ring
  have heq7 : y (n + 7) =
      (y (n + 2) + 1) * (y n + y (n + 1) * y (n + 2) + y (n + 2) + 1) /
        ((y (n + 1) + 1) * (y n + y (n + 2) + 1)) := by
    rw [show n + 7 = n + 4 + 3 by omega, hstep (n + 4), show n + 4 + 2 = n + 6 by omega,
      heq4, heq6]
    field_simp [hyne (n + 2), ha1, hb1, hc1, hac1]; ring
  have hprod36 : y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6) =
      (y (n + 1) + 1) * (y n + y (n + 2) + 1) / y (n + 2) := by
    rw [heq3, heq4, heq5, heq6]; field_simp [hyne (n + 2), ha1, hb1, hc1]
  have hprod76 : y (n + 7) * (y (n + 6) + 1) =
      (y n + y (n + 1) * y (n + 2) + y (n + 2) + 1) *
        (y n * y (n + 1) + y n * y (n + 2) + 2 * y n + y (n + 1) * y (n + 2) +
          y (n + 1) + 2 * y (n + 2) + 2) /
        ((y n + 1) * (y (n + 1) + 1) * (y n + y (n + 2) + 1)) := by
    rw [heq7, heq6]; field_simp [ha1, hb1, hc1, hac1]; ring
  have h10_5 :
      y (n + 10) - y (n + 5) = -conj3Invariant y (n + 5) / (y (n + 7) * (y (n + 6) + 1)) := by
    simpa only [show n + 5 + 5 = n + 10 by omega, show n + 5 + 2 = n + 7 by omega,
      show n + 5 + 1 = n + 6 by omega] using conj3_sub_five hinit (n + 5)
  have h5_0 : y (n + 5) - y n = -conj3Invariant y n / (y (n + 2) * (y (n + 1) + 1)) :=
    conj3_sub_five hinit n
  have hinv : conj3Invariant y (n + 5) =
      conj3Invariant y n / (y (n + 2) * y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6)) :=
    conj3Invariant_add_five hinit n
  have hratio : y (n + 10) - y (n + 5) = (y (n + 5) - y n) * (y (n + 1) + 1) /
      (y (n + 3) * y (n + 4) * y (n + 5) * y (n + 6) * (y (n + 7) * (y (n + 6) + 1))) := by
    rw [h10_5, hinv, h5_0]
    field_simp [hyne (n + 2), hyne (n + 3), hyne (n + 4), hyne (n + 5), hyne (n + 6),
      hyne (n + 7), hb1, hy61]
  rw [hratio, hprod36, hprod76]
  field_simp [hyne (n + 2), ha1, hb1, hac1, hden1, hden2]

private lemma conj3_sign_and_step {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    let y := Dynamics.delayOrbit amlehLadas3Step init
    (0 < conj3Invariant y 0 → ∀ n, y (n + 5) < y n) ∧
      (conj3Invariant y 0 = 0 → ∀ n, y (n + 5) = y n) ∧
      (conj3Invariant y 0 < 0 → ∀ n, y n < y (n + 5)) := by
  intro y
  have hypos : ∀ k, 0 < y k := delayOrbit_amlehLadas3Step_pos hinit
  obtain ⟨hp, hz, hn⟩ := invariant_sign_preserve
    (fun k ↦ hypos (k + 2)) (fun k ↦ conj3Invariant_succ hinit k)
  refine ⟨fun h0 n ↦ sub_neg.mp ?_, fun h0 n ↦ sub_eq_zero.mp ?_, fun h0 n ↦ sub_pos.mp ?_⟩
  · have := hypos (n + 1)
    rw [conj3_sub_five hinit n]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hp h0 n))
      (mul_pos (hypos (n + 2)) (by linarith))
  · rw [conj3_sub_five hinit n, hz h0 n, neg_zero, zero_div]
  · have := hypos (n + 1)
    rw [conj3_sub_five hinit n]
    exact div_pos (neg_pos.mpr (hn h0 n)) (mul_pos (hypos (n + 2)) (by linarith))

private lemma conj3_exists_pos_limits {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ L : Fin 5 → ℝ, (∀ r : Fin 5, 0 < L r) ∧
      ∀ r : Fin 5,
        Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas3Step init (5 * m + r.1))
          atTop (𝓝 (L r)) := by
  let y := Dynamics.delayOrbit amlehLadas3Step init
  have hypos : ∀ n, 0 < y n := delayOrbit_amlehLadas3Step_pos hinit
  obtain ⟨hdec_of, heq_of, hinc_of⟩ := conj3_sign_and_step hinit
  rcases lt_trichotomy (conj3Invariant y 0) 0 with hneg | hzero | hpos
  · have hinc : ∀ n, y n ≤ y (n + 5) := fun n ↦ (hinc_of hneg n).le
    have hconv : ∀ r : Fin 5, ∃ Lr : ℝ, 0 < Lr ∧
        Tendsto (fun m : ℕ ↦ y (5 * m + r.1)) atTop (𝓝 Lr) := fun r ↦ by
      let z : ℕ → ℝ := fun m ↦ y (5 * m + r.1)
      have hz_mono : Monotone z := monotone_nat_of_le_succ fun m ↦ by
        change y (5 * m + r.1) ≤ y (5 * (m + 1) + r.1)
        rw [show 5 * (m + 1) + r.1 = (5 * m + r.1) + 5 by omega]
        exact hinc (5 * m + r.1)
      let q : ℝ := 1 / (1 + y (r.1 + 1))
      have hq_pos : 0 < q := div_pos zero_lt_one (by linarith [hypos (r.1 + 1)])
      have hq_lt1 : q < 1 := (div_lt_one (by linarith [hypos (r.1 + 1)])).mpr
        (by linarith [hypos (r.1 + 1)])
      refine tendsto_pos_of_diff_contraction (fun m ↦ hypos _) hz_mono hq_pos.le hq_lt1
        fun m ↦ ?_
      let n := 5 * m + r.1
      have ha := hypos n
      have hb := hypos (n + 1)
      have hc := hypos (n + 2)
      let d1 := y n + y (n + 1) * y (n + 2) + y (n + 2) + 1
      let d2 := y n * y (n + 1) + y n * y (n + 2) + 2 * y n +
        y (n + 1) * y (n + 2) + y (n + 1) + 2 * y (n + 2) + 2
      have hd1 : 0 < d1 := by positivity
      have hd2 : 0 < d2 := by positivity
      have h_le_b : y (r.1 + 1) ≤ y (n + 1) := by
        rw [show n + 1 = 5 * m + (r.1 + 1) by omega]; exact le_add_mul_of_step_le hinc _ m
      have hf1 : y (n + 2) / d1 ≤ q := by
        have hf1a : y (n + 2) / d1 ≤ 1 / (1 + y (n + 1)) := by
          rw [div_le_div_iff₀ hd1 (by linarith)]; dsimp [d1]; nlinarith
        exact hf1a.trans (one_div_le_one_div_of_le (by linarith [hypos (r.1 + 1)]) (by linarith))
      have hf2 : (y n + 1) * (y (n + 1) + 1) / d2 ≤ 1 := by
        rw [div_le_one hd2]; dsimp [d2]; nlinarith
      have hfac : y (n + 2) * (y n + 1) * (y (n + 1) + 1) / (d1 * d2) ≤ q := by
        have hsplit_fac : y (n + 2) * (y n + 1) * (y (n + 1) + 1) / (d1 * d2) =
            (y (n + 2) / d1) * ((y n + 1) * (y (n + 1) + 1) / d2) := by
          field_simp [hd1.ne', hd2.ne']
        rw [hsplit_fac]
        simpa only [mul_one] using mul_le_mul hf1 hf2 (by positivity) hq_pos.le
      have heq : z (m + 2) - z (m + 1) =
          (z (m + 1) - z m) * (y (n + 2) * (y n + 1) * (y (n + 1) + 1) / (d1 * d2)) := by
        dsimp only [z, d1, d2]
        rw [show 5 * (m + 2) + r.1 = n + 10 by omega, show 5 * (m + 1) + r.1 = n + 5 by omega,
          show 5 * m + r.1 = n by omega, conj3_diff_ten_sub_five hinit n]
        ring
      rw [heq, mul_comm q]
      exact mul_le_mul_of_nonneg_left hfac (sub_nonneg.mpr (hz_mono (Nat.le_succ m)))
    choose L hL using hconv
    exact ⟨L, fun r ↦ (hL r).1, fun r ↦ (hL r).2⟩
  · exact ⟨fun r ↦ y r.1, fun r ↦ hypos r.1, fun r ↦ tendsto_const_nhds.congr fun m ↦
      (add_mul_eq_of_step_eq (heq_of hzero) r.1 m).symm⟩
  · have hconv : ∀ r : Fin 5, ∃ Lr : ℝ, 0 < Lr ∧
        Tendsto (fun m : ℕ ↦ y (5 * m + r.1)) atTop (𝓝 Lr) := fun r ↦
      tendsto_pos_of_step_anti (by decide : 2 ≤ 5) hypos
        (fun n ↦ (hdec_of hpos n).le) (fun _ hn ↦ amlehLadas3_one_lt_mul_succ hinit hn) r
    choose L hL using hconv
    exact ⟨L, fun r ↦ (hL r).1, fun r ↦ (hL r).2⟩

private lemma conj3_limit_cycle {init : Fin 3 → ℝ} {L : Fin 5 → ℝ}
    (hLpos : ∀ r : Fin 5, 0 < L r)
    (hres : ∀ r : Fin 5,
      Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas3Step init (5 * m + r.1))
        atTop (𝓝 (L r))) :
    1 < L 0 * L 1 ∧ L = conj3Period5Template (L 0) (L 1) := by
  have hlim_add := fun k ↦ tendsto_residue_add (by decide : 0 < 5) hres k
  have hlim3 : L 3 = (1 + L 0) / L 2 :=
    lim_add_div_eq tendsto_const_nhds (hlim_add 0) (hlim_add 2) (hLpos 2).ne' (hlim_add 3)
      fun m ↦ by
        simpa only [Nat.add_assoc, Nat.add_zero] using amlehLadas3_step_eq init (5 * m)
  have hlim4 : L 4 = (1 + L 1) / L 3 :=
    lim_add_div_eq tendsto_const_nhds (hlim_add 1) (hlim_add 3) (hLpos 3).ne' (hlim_add 4)
      fun m ↦ by simpa only [Nat.add_assoc] using amlehLadas3_step_eq init (5 * m + 1)
  have hlim1 : L 1 = (1 + L 3) / L 0 :=
    lim_add_div_eq tendsto_const_nhds (hlim_add 3) (hlim_add 5) (hLpos 0).ne' (hlim_add 6)
      fun m ↦ by simpa only [Nat.add_assoc] using amlehLadas3_step_eq init (5 * m + 3)
  have hL0 := hLpos 0
  have hL2 := hLpos 2
  have hL3 := hLpos 3
  have hL3_eq : L 3 = L 0 * L 1 - 1 := by
    have hmul : L 1 * L 0 = 1 + L 3 := (eq_div_iff hL0.ne').mp hlim1
    linarith
  have hden : L 0 * L 1 - 1 ≠ 0 := by linarith
  have hL2_eq : L 2 = (1 + L 0) / (L 0 * L 1 - 1) := by
    have hmul : L 3 * L 2 = 1 + L 0 := (eq_div_iff hL2.ne').mp hlim3
    rw [hL3_eq] at hmul; exact (eq_div_iff hden).mpr (by linarith)
  have hL4_eq : L 4 = (1 + L 1) / (L 0 * L 1 - 1) := by rw [hlim4, hL3_eq]
  refine ⟨by linarith, ?_⟩
  ext i
  fin_cases i
  · rfl
  · rfl
  · rw [conj3T2]; exact hL2_eq
  · rw [conj3T3]; exact hL3_eq
  · rw [conj3T4]; exact hL4_eq

/-- Residue-subsequence form of **Amleh–Ladas Conjecture 3**: for any positive initial history
`init : Fin 3 → ℝ`, there exist `0 < φ, ψ` with `1 < φ * ψ` such that each modulo-`5` residue
subsequence `m ↦ delayOrbit amlehLadas3Step init (5 * m + r)` converges to the corresponding
coordinate of `conj3Period5Template φ ψ`. -/
theorem conj3_residues_converge {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      ∀ r : Fin 5,
        Tendsto (fun m : ℕ ↦ Dynamics.delayOrbit amlehLadas3Step init (5 * m + r.1))
          atTop (𝓝 (conj3Period5Template φ ψ r)) := by
  obtain ⟨L, hLpos, hres⟩ := conj3_exists_pos_limits hinit
  obtain ⟨hprod, hL_eq⟩ := conj3_limit_cycle hLpos hres
  exact ⟨L 0, L 1, hLpos 0, hLpos 1, hprod, fun r ↦ by rw [← hL_eq]; exact hres r⟩

/-- **Amleh–Ladas Conjecture 3**: for any positive initial conditions `init : Fin 3 → ℝ`, the
orbit `y := Dynamics.delayOrbit amlehLadas3Step init` of $x_{n+1} = (1 + x_{n-2}) / x_n$
converges to a positive period-five cycle `conj3Period5Template φ ψ` with `1 < φ * ψ`. -/
theorem amlehLadas_conjecture3 {init : Fin 3 → ℝ} (hinit : ∀ i : Fin 3, 0 < init i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      Tendsto (fun n : ℕ ↦
        Dynamics.delayOrbit amlehLadas3Step init n -
          periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ) n)
        atTop (𝓝 0) := by
  obtain ⟨φ, ψ, hφ, hψ, hprod, hres⟩ := conj3_residues_converge hinit
  exact ⟨φ, ψ, hφ, hψ, hprod,
    tendsto_sub_periodicSeqOfFin_of_residues (by decide : 0 < 5)
      (conj3Period5Template φ ψ) hres⟩

/-- Arbitrary-solution formulation of **Amleh–Ladas Conjecture 3** for any positive
`Dynamics.IsDelaySolution amlehLadas3Step y`. -/
theorem amlehLadas_conjecture3_of_isDelaySolution {y : ℕ → ℝ}
    (hy : Dynamics.IsDelaySolution amlehLadas3Step y) (hinit : ∀ i : Fin 3, 0 < y i) :
    ∃ φ ψ : ℝ, 0 < φ ∧ 0 < ψ ∧ 1 < φ * ψ ∧
      Tendsto (fun n : ℕ ↦
        y n - periodicSeqOfFin (by decide : 0 < 5) (conj3Period5Template φ ψ) n)
        atTop (𝓝 0) := by
  rw [Dynamics.eq_delayOrbit_of_isDelaySolution hy]; exact amlehLadas_conjecture3 hinit

end Conjecture3

end Papers.arxiv_2306_11929
