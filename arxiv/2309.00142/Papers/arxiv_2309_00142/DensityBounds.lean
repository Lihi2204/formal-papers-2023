module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, Lukas Spiegelhofer,
   "Block occurrences in the binary expansion", arXiv:2309.00142,
   https://arxiv.org/abs/2309.00142. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00142.LevelSetRecurrence

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Asymptotic Density Recurrences, Initial Values, and Support Decay Bounds

This module defines the asymptotic densities $a_t(k) = \mathrm{dens}(A_t(k))$,
$b_t(k) = \mathrm{dens}(B_t(k))$, and $c_t(k) = \mathrm{dens}(C_t(k))$, proves
$c_t(k) = \frac{1}{2}(a_t(k) + b_t(k))$, derives all eight base-$4$ density recurrences and the
initial values at $t = 0, 1$, and establishes the upper support cutoff
($a_t(k) = b_t(k) = 0$ for $k > t + 1$) and geometric left-tail decay ($a_t(k), b_t(k) \le
C_t 2^k$) from Bartosz Sobolewski and Lukas Spiegelhofer, *Block occurrences in the binary
expansion* (`arXiv:2309.00142`, `Block_occurences.tex`, Section 2 and
Subsection 3.1).

## Main declarations

* `Papers.arxiv_2309_00142.evenDiffDensity`, `Papers.arxiv_2309_00142.oddDiffDensity`,
  `Papers.arxiv_2309_00142.diffDensity`: asymptotic densities $a_t(k), b_t(k), c_t(k)$ and
  `hasAsymptoticDensity_evenDiffSet`, `hasAsymptoticDensity_oddDiffSet`,
  `hasAsymptoticDensity_diffSet`.
* `Papers.arxiv_2309_00142.diffDensity_eq`: relation $c_t(k) = \frac{1}{2}(a_t(k) + b_t(k))$
  (`\eqref{eqn_density_relation}`).
* `Papers.arxiv_2309_00142.evenDiffDensity_four_mul_*`,
  `Papers.arxiv_2309_00142.oddDiffDensity_four_mul_*`: all eight density recurrences and initial
  values.
* `Papers.arxiv_2309_00142.evenDiffDensity_and_oddDiffDensity_eq_zero_of_gt`,
  `Papers.arxiv_2309_00142.exists_geometric_bound_diffDensity`: upper support cutoff and
  geometric left-tail decay.

## Source correspondence

From `Block_occurences.tex` (`arXiv:2309.00142`):
* Eq. `\eqref{eqn_density_relation}` (line 544): `diffDensity_eq`.
* Proposition `\ref{prop_dens_rec}` (lines 547–599): `hasAsymptoticDensity_evenDiffSet`,
  `hasAsymptoticDensity_oddDiffSet`, `hasAsymptoticDensity_diffSet`, initial conditions at
  $t = 0, 1$, and all eight density recurrences.

## Formalization Notes

None.
-/

@[expose] public section

open Set ProbabilityTheory

namespace Papers.arxiv_2309_00142

/-! ### Asymptotic densities $a_t(k), b_t(k), c_t(k)$ -/

/-- Asymptotic density $a_t(k) = \mathrm{dens}(A_t(k))$. -/
noncomputable def evenDiffDensity (t : ℕ) (k : ℤ) : ℝ :=
  setAsymptoticDensity (evenDiffSet t k)

/-- Asymptotic density $b_t(k) = \mathrm{dens}(B_t(k))$. -/
noncomputable def oddDiffDensity (t : ℕ) (k : ℤ) : ℝ :=
  setAsymptoticDensity (oddDiffSet t k)

/-- Asymptotic density $c_t(k) = \mathrm{dens}(C_t(k))$. -/
noncomputable def diffDensity (t : ℕ) (k : ℤ) : ℝ :=
  setAsymptoticDensity (diffSet t k)

/-- Every $A_t(k)$ has asymptotic natural density `evenDiffDensity t k`. -/
theorem hasAsymptoticDensity_evenDiffSet (t : ℕ) (k : ℤ) :
    HasAsymptoticDensity (evenDiffSet t k) (evenDiffDensity t k) := by
  obtain ⟨m, hm, _⟩ := isDyadicPeriodic_evenDiffSet_and_oddDiffSet t k
  obtain ⟨d, hd⟩ := hm.exists_hasAsymptoticDensity
  rwa [evenDiffDensity, hd.setAsymptoticDensity_eq]

/-- Every $B_t(k)$ has asymptotic natural density `oddDiffDensity t k`. -/
theorem hasAsymptoticDensity_oddDiffSet (t : ℕ) (k : ℤ) :
    HasAsymptoticDensity (oddDiffSet t k) (oddDiffDensity t k) := by
  obtain ⟨m, _, hm⟩ := isDyadicPeriodic_evenDiffSet_and_oddDiffSet t k
  obtain ⟨d, hd⟩ := hm.exists_hasAsymptoticDensity
  rwa [oddDiffDensity, hd.setAsymptoticDensity_eq]

/-- Every $C_t(k)$ has asymptotic natural density `diffDensity t k`. -/
theorem hasAsymptoticDensity_diffSet (t : ℕ) (k : ℤ) :
    HasAsymptoticDensity (diffSet t k) (diffDensity t k) := by
  have hd : HasAsymptoticDensity (diffSet t k)
      ((evenDiffDensity t k + oddDiffDensity t k) / 2) := by
    rw [diffSet_eq_combineEvenOddSet]
    exact hasAsymptoticDensity_combine _ _
      (hasAsymptoticDensity_evenDiffSet t k) (hasAsymptoticDensity_oddDiffSet t k)
  rwa [diffDensity, hd.setAsymptoticDensity_eq]

/-- Relation $c_t(k) = \frac{1}{2}(a_t(k) + b_t(k))$ (`\eqref{eqn_density_relation}`). -/
theorem diffDensity_eq (t : ℕ) (k : ℤ) :
    diffDensity t k = (evenDiffDensity t k + oddDiffDensity t k) / 2 := by
  have h1 := hasAsymptoticDensity_diffSet t k
  have h2 : HasAsymptoticDensity (diffSet t k)
      ((evenDiffDensity t k + oddDiffDensity t k) / 2) := by
    rw [diffSet_eq_combineEvenOddSet]
    exact hasAsymptoticDensity_combine _ _
      (hasAsymptoticDensity_evenDiffSet t k) (hasAsymptoticDensity_oddDiffSet t k)
  exact h1.unique h2

/-! ### Eight density recurrences and initial values -/

/-- Density recurrence $a_{4t}(k) = \frac{1}{2}(a_{2t}(k) + b_{2t}(k))$. -/
theorem evenDiffDensity_four_mul_zero (t : ℕ) (k : ℤ) :
    evenDiffDensity (4 * t) k = (evenDiffDensity (2 * t) k + oddDiffDensity (2 * t) k) / 2 := by
  have h1 := hasAsymptoticDensity_evenDiffSet (4 * t) k
  rw [evenDiffSet_four_mul_zero] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t) k) (hasAsymptoticDensity_oddDiffSet (2 * t) k))

/-- Density recurrence $b_{4t}(k) = \frac{1}{2}(a_{2t}(k) + b_{2t}(k))$. -/
theorem oddDiffDensity_four_mul_zero (t : ℕ) (k : ℤ) :
    oddDiffDensity (4 * t) k = (evenDiffDensity (2 * t) k + oddDiffDensity (2 * t) k) / 2 := by
  have h1 := hasAsymptoticDensity_oddDiffSet (4 * t) k
  rw [oddDiffSet_four_mul_zero] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t) k) (hasAsymptoticDensity_oddDiffSet (2 * t) k))

/-- Density recurrence $a_{4t+1}(k) = \frac{1}{2}(a_{2t}(k) + b_{2t}(k - 1))$. -/
theorem evenDiffDensity_four_mul_one (t : ℕ) (k : ℤ) :
    evenDiffDensity (4 * t + 1) k =
      (evenDiffDensity (2 * t) k + oddDiffDensity (2 * t) (k - 1)) / 2 := by
  have h1 := hasAsymptoticDensity_evenDiffSet (4 * t + 1) k
  rw [evenDiffSet_four_mul_one] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t) k) (hasAsymptoticDensity_oddDiffSet (2 * t) (k - 1)))

/-- Density recurrence $b_{4t+1}(k) = \frac{1}{2}(a_{2t+1}(k) + b_{2t+1}(k + 1))$. -/
theorem oddDiffDensity_four_mul_one (t : ℕ) (k : ℤ) :
    oddDiffDensity (4 * t + 1) k =
      (evenDiffDensity (2 * t + 1) k + oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
  have h1 := hasAsymptoticDensity_oddDiffSet (4 * t + 1) k
  rw [oddDiffSet_four_mul_one] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t + 1) k)
    (hasAsymptoticDensity_oddDiffSet (2 * t + 1) (k + 1)))

/-- Density recurrence $a_{4t+2}(k) = \frac{1}{2}(a_{2t+1}(k) + b_{2t+1}(k))$. -/
theorem evenDiffDensity_four_mul_two (t : ℕ) (k : ℤ) :
    evenDiffDensity (4 * t + 2) k =
      (evenDiffDensity (2 * t + 1) k + oddDiffDensity (2 * t + 1) k) / 2 := by
  have h1 := hasAsymptoticDensity_evenDiffSet (4 * t + 2) k
  rw [evenDiffSet_four_mul_two] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t + 1) k)
    (hasAsymptoticDensity_oddDiffSet (2 * t + 1) k))

/-- Density recurrence $b_{4t+2}(k) = \frac{1}{2}(a_{2t+1}(k - 1) + b_{2t+1}(k + 1))$. -/
theorem oddDiffDensity_four_mul_two (t : ℕ) (k : ℤ) :
    oddDiffDensity (4 * t + 2) k =
      (evenDiffDensity (2 * t + 1) (k - 1) + oddDiffDensity (2 * t + 1) (k + 1)) / 2 := by
  have h1 := hasAsymptoticDensity_oddDiffSet (4 * t + 2) k
  rw [oddDiffSet_four_mul_two] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t + 1) (k - 1))
    (hasAsymptoticDensity_oddDiffSet (2 * t + 1) (k + 1)))

/-- Density recurrence $a_{4t+3}(k) = \frac{1}{2}(a_{2t+1}(k - 1) + b_{2t+1}(k))$. -/
theorem evenDiffDensity_four_mul_three (t : ℕ) (k : ℤ) :
    evenDiffDensity (4 * t + 3) k =
      (evenDiffDensity (2 * t + 1) (k - 1) + oddDiffDensity (2 * t + 1) k) / 2 := by
  have h1 := hasAsymptoticDensity_evenDiffSet (4 * t + 3) k
  rw [evenDiffSet_four_mul_three] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t + 1) (k - 1))
    (hasAsymptoticDensity_oddDiffSet (2 * t + 1) k))

/-- Density recurrence $b_{4t+3}(k) = \frac{1}{2}(a_{2t+2}(k) + b_{2t+2}(k + 1))$. -/
theorem oddDiffDensity_four_mul_three (t : ℕ) (k : ℤ) :
    oddDiffDensity (4 * t + 3) k =
      (evenDiffDensity (2 * t + 2) k + oddDiffDensity (2 * t + 2) (k + 1)) / 2 := by
  have h1 := hasAsymptoticDensity_oddDiffSet (4 * t + 3) k
  rw [oddDiffSet_four_mul_three] at h1
  exact h1.unique (hasAsymptoticDensity_combine _ _
    (hasAsymptoticDensity_evenDiffSet (2 * t + 2) k)
    (hasAsymptoticDensity_oddDiffSet (2 * t + 2) (k + 1)))

/-- Initial values $a_0(k) = \mathbf{1}_{k = 0}$. -/
theorem evenDiffDensity_zero (k : ℤ) : evenDiffDensity 0 k = if k = 0 then 1 else 0 := by
  rw [evenDiffDensity, evenDiffSet_zero]
  split_ifs <;> simp

/-- Initial values $b_0(k) = \mathbf{1}_{k = 0}$. -/
theorem oddDiffDensity_zero (k : ℤ) : oddDiffDensity 0 k = if k = 0 then 1 else 0 := by
  rw [oddDiffDensity, oddDiffSet_zero]
  split_ifs <;> simp

/-- Initial value $a_1(0) = 1 / 2$. -/
theorem evenDiffDensity_one_zero : evenDiffDensity 1 0 = 1 / 2 := by
  rw [evenDiffDensity, evenDiffSet_one_zero]
  exact (hasAsymptoticDensity_mod (by decide : 2 ≠ 0) 0).setAsymptoticDensity_eq

/-- Initial value $a_1(1) = 1 / 2$. -/
theorem evenDiffDensity_one_one : evenDiffDensity 1 1 = 1 / 2 := by
  rw [evenDiffDensity, evenDiffSet_one_one]
  exact (hasAsymptoticDensity_mod (by decide : 2 ≠ 0) 1).setAsymptoticDensity_eq

/-- Initial values $a_1(k) = 0$ for $k \notin \{0, 1\}$. -/
theorem evenDiffDensity_one_of_ne {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) :
    evenDiffDensity 1 k = 0 := by
  rw [evenDiffDensity, evenDiffSet_one_of_ne hk0 hk1, setAsymptoticDensity_empty]

/-- Initial values $b_1(k) = 0$ for $k > 1$. -/
theorem oddDiffDensity_one_of_one_lt {k : ℤ} (hk : 1 < k) : oddDiffDensity 1 k = 0 := by
  rw [oddDiffDensity, oddDiffSet_one_of_one_lt hk, setAsymptoticDensity_empty]

/-- Initial value $b_1(1) = 1 / 4$. -/
theorem oddDiffDensity_one_one : oddDiffDensity 1 1 = 1 / 4 := by
  rw [oddDiffDensity, oddDiffSet_one_one]
  have hd := hasAsymptoticDensity_mod (by decide : 4 ≠ 0) 2
  rw [hd.setAsymptoticDensity_eq]
  norm_num

/-- Initial values $b_1(k) = 3 \cdot 2^{k - 3}$ for $k \le 0$. -/
theorem oddDiffDensity_one_of_le_zero {k : ℤ} (hk : k ≤ 0) :
    oddDiffDensity 1 k = 3 * (2 : ℝ) ^ (k - 3) := by
  have hk_eq : k = -((k.natAbs : ℕ) : ℤ) := by omega
  rw [hk_eq, oddDiffDensity, oddDiffSet_one_neg_ofNat]
  set j := k.natAbs
  have h1 := hasAsymptoticDensity_mod (Nat.ne_of_gt (Nat.two_pow_pos (j + 2))) (2 ^ j - 1)
  have h2 := hasAsymptoticDensity_mod (Nat.ne_of_gt (Nat.two_pow_pos (j + 3)))
    (3 * 2 ^ (j + 1) - 1)
  have hdisj : Disjoint {n : ℕ | n % 2 ^ (j + 2) = (2 ^ j - 1) % 2 ^ (j + 2)}
      {n : ℕ | n % 2 ^ (j + 3) = (3 * 2 ^ (j + 1) - 1) % 2 ^ (j + 3)} := by
    rw [Set.disjoint_left]
    intro n hn1 hn2
    simp only [Set.mem_ofPred_eq] at hn1 hn2
    have hpow : 2 ^ (j + 3) = 2 * 2 ^ (j + 2) := by ring
    have hpos_j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hpos_j1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    have hlt1 : 2 ^ j - 1 < 2 ^ (j + 2) := by
      have : 2 ^ j ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hlt2 : 3 * 2 ^ (j + 1) - 1 < 2 ^ (j + 3) := by
      have : 2 ^ (j + 3) = 4 * 2 ^ (j + 1) := by ring
      omega
    rw [Nat.mod_eq_of_lt hlt1] at hn1
    rw [Nat.mod_eq_of_lt hlt2, hpow] at hn2
    have hmod := congrArg (· % 2 ^ (j + 2)) hn2
    rw [Nat.mod_mul_left_mod] at hmod
    have hrem : (3 * 2 ^ (j + 1) - 1) % 2 ^ (j + 2) = 2 ^ (j + 1) - 1 := by
      have heq : 3 * 2 ^ (j + 1) - 1 = (2 ^ (j + 1) - 1) + 2 ^ (j + 2) * 1 := by
        have : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
        omega
      rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
        have : 2 ^ (j + 1) ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by decide) (by omega); omega)]
    rw [hrem] at hmod
    omega
  rw [(h1.union_disjoint hdisj h2).setAsymptoticDensity_eq]
  push_cast
  have hz : (-((j : ℕ) : ℤ) - 3) = -((j + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [hz, zpow_neg, zpow_natCast]
  have hpow_eq : (2 : ℝ) ^ (j + 3) = 2 * (2 : ℝ) ^ (j + 2) := by ring
  rw [hpow_eq]
  field_simp
  ring

/-! ### Nonnegativity, upper support cutoff, and geometric left-tail decay -/

lemma evenDiffDensity_nonneg (t : ℕ) (k : ℤ) : 0 ≤ evenDiffDensity t k :=
  setAsymptoticDensity_nonneg _

lemma oddDiffDensity_nonneg (t : ℕ) (k : ℤ) : 0 ≤ oddDiffDensity t k :=
  setAsymptoticDensity_nonneg _

lemma diffDensity_nonneg (t : ℕ) (k : ℤ) : 0 ≤ diffDensity t k :=
  setAsymptoticDensity_nonneg _

/-- Upper support cutoff: $a_t(k) = 0$ and $b_t(k) = 0$ for all $k > t + 1$. -/
theorem evenDiffDensity_and_oddDiffDensity_eq_zero_of_gt (t : ℕ) :
    ∀ k : ℤ, (t : ℤ) + 1 < k → evenDiffDensity t k = 0 ∧ oddDiffDensity t k = 0 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro k hk
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [evenDiffDensity_zero, oddDiffDensity_zero, show k ≠ 0 by omega]
    rcases eq_or_ne t 1 with rfl | ht1
    · exact ⟨evenDiffDensity_one_of_ne (by omega) (by omega),
        oddDiffDensity_one_of_one_lt (by omega)⟩
    have hmod4 : t % 4 < 4 := Nat.mod_lt t (by decide)
    have hdiv4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    rcases eq_or_ne (t % 4) 0 with hr0 | hr0
    · rw [hdiv4, hr0, add_zero, evenDiffDensity_four_mul_zero, oddDiffDensity_four_mul_zero]
      obtain ⟨ha, hb⟩ := ih (2 * (t / 4)) (by omega) k (by omega)
      simp [ha, hb]
    rcases eq_or_ne (t % 4) 1 with hr1 | hr1
    · rw [hdiv4, hr1, evenDiffDensity_four_mul_one, oddDiffDensity_four_mul_one]
      obtain ⟨ha1, _⟩ := ih (2 * (t / 4)) (by omega) k (by omega)
      obtain ⟨_, hb1⟩ := ih (2 * (t / 4)) (by omega) (k - 1) (by omega)
      obtain ⟨ha2, _⟩ := ih (2 * (t / 4) + 1) (by omega) k (by omega)
      obtain ⟨_, hb2⟩ := ih (2 * (t / 4) + 1) (by omega) (k + 1) (by omega)
      simp [ha1, hb1, ha2, hb2]
    rcases eq_or_ne (t % 4) 2 with hr2 | hr2
    · rw [hdiv4, hr2, evenDiffDensity_four_mul_two, oddDiffDensity_four_mul_two]
      obtain ⟨ha1, hb1⟩ := ih (2 * (t / 4) + 1) (by omega) k (by omega)
      obtain ⟨ha2, _⟩ := ih (2 * (t / 4) + 1) (by omega) (k - 1) (by omega)
      obtain ⟨_, hb2⟩ := ih (2 * (t / 4) + 1) (by omega) (k + 1) (by omega)
      simp [ha1, hb1, ha2, hb2]
    · have hr3 : t % 4 = 3 := by omega
      rw [hdiv4, hr3, evenDiffDensity_four_mul_three, oddDiffDensity_four_mul_three]
      obtain ⟨ha1, _⟩ := ih (2 * (t / 4) + 1) (by omega) (k - 1) (by omega)
      obtain ⟨_, hb1⟩ := ih (2 * (t / 4) + 1) (by omega) k (by omega)
      obtain ⟨ha2, _⟩ := ih (2 * (t / 4) + 2) (by omega) k (by omega)
      obtain ⟨_, hb2⟩ := ih (2 * (t / 4) + 2) (by omega) (k + 1) (by omega)
      simp [ha1, hb1, ha2, hb2]

/-- Geometric left-tail decay: for each $t \in \mathbb{N}$, there exists $C_t \ge 0$ such that
$a_t(k) \le C_t \cdot 2^k$ and $b_t(k) \le C_t \cdot 2^k$ for all $k \in \mathbb{Z}$. -/
theorem exists_geometric_bound_diffDensity (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ,
      evenDiffDensity t k ≤ C * (2 : ℝ) ^ k ∧ oddDiffDensity t k ≤ C * (2 : ℝ) ^ k := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rcases eq_or_ne t 0 with rfl | ht0
    · refine ⟨1, zero_le_one, fun k ↦ ?_⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      rw [evenDiffDensity_zero, oddDiffDensity_zero]
      split_ifs with hk
      · subst hk; norm_num
      · exact ⟨by nlinarith, by nlinarith⟩
    rcases eq_or_ne t 1 with rfl | ht1
    · refine ⟨2, by norm_num, fun k ↦ ?_⟩
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      constructor
      · by_cases hk0 : k = 0
        · subst hk0; rw [evenDiffDensity_one_zero]; norm_num
        · by_cases hk1 : k = 1
          · subst hk1; rw [evenDiffDensity_one_one]; norm_num
          · rw [evenDiffDensity_one_of_ne hk0 hk1]; nlinarith
      · by_cases hk1 : 1 < k
        · rw [oddDiffDensity_one_of_one_lt hk1]; nlinarith
        · by_cases hkeq : k = 1
          · subst hkeq; rw [oddDiffDensity_one_one]; norm_num
          · rw [oddDiffDensity_one_of_le_zero (by omega)]
            have hsplit : (2 : ℝ) ^ (k - 3) = (2 : ℝ) ^ k * (2 : ℝ) ^ (-3 : ℤ) := by
              rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
            rw [hsplit]
            have hneg3 : (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 := by norm_num
            rw [hneg3]
            nlinarith
    have hmod4 : t % 4 < 4 := Nat.mod_lt t (by decide)
    have hdiv4 : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
    have hz_shift : ∀ (k d : ℤ), -1 ≤ d → d ≤ 1 → (2 : ℝ) ^ (k - d) ≤ 2 * (2 : ℝ) ^ k := by
      intro k d hd0 hd1
      have hsplit : (2 : ℝ) ^ (k - d) = (2 : ℝ) ^ k * (2 : ℝ) ^ (-d) := by
        rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring_nf
      rw [hsplit]
      have hle : (2 : ℝ) ^ (-d) ≤ (2 : ℝ) ^ (1 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      nlinarith [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]
    rcases eq_or_ne (t % 4) 0 with hr0 | hr0
    · obtain ⟨C, hC0, hC⟩ := ih (2 * (t / 4)) (by omega)
      refine ⟨2 * C, by linarith, fun k ↦ ?_⟩
      rw [hdiv4, hr0, add_zero, evenDiffDensity_four_mul_zero, oddDiffDensity_four_mul_zero]
      obtain ⟨ha, hb⟩ := hC k
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      exact ⟨by nlinarith, by nlinarith⟩
    rcases eq_or_ne (t % 4) 1 with hr1 | hr1
    · obtain ⟨C₁, hC1, h1⟩ := ih (2 * (t / 4)) (by omega)
      obtain ⟨C₂, hC2, h2⟩ := ih (2 * (t / 4) + 1) (by omega)
      let C := 2 * max C₁ C₂
      refine ⟨C, by positivity, fun k ↦ ?_⟩
      rw [hdiv4, hr1, evenDiffDensity_four_mul_one, oddDiffDensity_four_mul_one]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) _
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := zpow_pos (by norm_num) _
      have ha1 : evenDiffDensity (2 * (t / 4)) k ≤ max C₁ C₂ * (2 : ℝ) ^ k :=
        (h1 k).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
      have hb1 : oddDiffDensity (2 * (t / 4)) (k - 1) ≤ max C₁ C₂ * (2 : ℝ) ^ (k - 1) :=
        (h1 (k - 1)).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos1.le)
      have ha2 : evenDiffDensity (2 * (t / 4) + 1) k ≤ max C₁ C₂ * (2 : ℝ) ^ k :=
        (h2 k).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
      have hb2 : oddDiffDensity (2 * (t / 4) + 1) (k + 1) ≤ max C₁ C₂ * (2 : ℝ) ^ (k + 1) :=
        (h2 (k + 1)).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos2.le)
      have hs1 := hz_shift k 1 (by omega) (by omega)
      have hs2 : (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ k := by
        simpa using hz_shift k (-1) (by omega) (by omega)
      have hmax0 : 0 ≤ max C₁ C₂ := le_max_of_le_left hC1
      refine ⟨?_, ?_⟩ <;> dsimp [C] <;> nlinarith
    rcases eq_or_ne (t % 4) 2 with hr2 | hr2
    · obtain ⟨C, hC0, hC⟩ := ih (2 * (t / 4) + 1) (by omega)
      refine ⟨2 * C, by linarith, fun k ↦ ?_⟩
      rw [hdiv4, hr2, evenDiffDensity_four_mul_two, oddDiffDensity_four_mul_two]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      have hs1 := hz_shift k 1 (by omega) (by omega)
      have hs2 : (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ k := by
        simpa using hz_shift k (-1) (by omega) (by omega)
      obtain ⟨ha0, hb0⟩ := hC k
      obtain ⟨ha1, _⟩ := hC (k - 1)
      obtain ⟨_, hb2⟩ := hC (k + 1)
      refine ⟨?_, ?_⟩ <;> nlinarith
    · have hr3 : t % 4 = 3 := by omega
      obtain ⟨C₁, hC1, h1⟩ := ih (2 * (t / 4) + 1) (by omega)
      obtain ⟨C₂, hC2, h2⟩ := ih (2 * (t / 4) + 2) (by omega)
      let C := 2 * max C₁ C₂
      refine ⟨C, by positivity, fun k ↦ ?_⟩
      rw [hdiv4, hr3, evenDiffDensity_four_mul_three, oddDiffDensity_four_mul_three]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) _
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := zpow_pos (by norm_num) _
      have ha1 : evenDiffDensity (2 * (t / 4) + 1) (k - 1) ≤ max C₁ C₂ * (2 : ℝ) ^ (k - 1) :=
        (h1 (k - 1)).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos1.le)
      have hb1 : oddDiffDensity (2 * (t / 4) + 1) k ≤ max C₁ C₂ * (2 : ℝ) ^ k :=
        (h1 k).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)
      have ha2 : evenDiffDensity (2 * (t / 4) + 2) k ≤ max C₁ C₂ * (2 : ℝ) ^ k :=
        (h2 k).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
      have hb2 : oddDiffDensity (2 * (t / 4) + 2) (k + 1) ≤ max C₁ C₂ * (2 : ℝ) ^ (k + 1) :=
        (h2 (k + 1)).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos2.le)
      have hs1 := hz_shift k 1 (by omega) (by omega)
      have hs2 : (2 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ k := by
        simpa using hz_shift k (-1) (by omega) (by omega)
      have hmax0 : 0 ≤ max C₁ C₂ := le_max_of_le_left hC1
      refine ⟨?_, ?_⟩ <;> dsimp [C] <;> nlinarith

end Papers.arxiv_2309_00142
