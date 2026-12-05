module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze, "Formulae for the number
   of non-negative integer solutions of linear Diophantine equation and inequality",
   arXiv:2310.17382 (v1), https://arxiv.org/abs/2310.17382v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Papers.arxiv_2310_17382.EquationFormula

/-!
# Residue-Slice Reduction and Parity Formulae for Linear Diophantine Equations

This module formalizes the second half of Eteri Samsonadze, *Formulae for the number of
non-negative integer solutions of linear Diophantine equation and inequality*, arXiv:2310.17382v1
(*Proc. Tbilisi State University* **239** (1983), 36–42), under standard Lean axioms.

Grouping the residue-box summation for the linear denumerant $P(b)$ according to the quotient of
$\sum_{j=1}^n a_j t_j$ modulo a positive common multiple $M$ (in particular
$M = \mathrm{lcm}(a_1, \dots, a_n)$) reduces the $\prod_{j=1}^n (M / a_j)$ residue-box summands to
at most $n$ terms
$$P(b) = \sum_{i=1}^{n} l_i \, C(b' + 2 - i; n - 1),$$
where $b' = \lfloor b / M \rfloor$, $r = b \bmod M$, and $l_i = P'(r + (i - 1) M)$ counts solutions
of the box-bounded Diophantine system $\sum_{j=1}^n a_j t_j = c$ with $0 \le t_j \le M / a_j - 1$.
For a fixed congruence class $b \equiv r \pmod{M}$, the coefficients $l_1, \dots, l_n$ depend only
on $a_1, \dots, a_n$ and $r$. Specializing to $x_1 + \dots + x_{n-1} + 2 x_n = b$ ($M = 2$) yields
$P'(c) = \binom{n - 1}{c}$ and explicit parity formulae for $P(b)$ when $b$ is even or odd.

## Main declarations

- `mem_boundedDenumerantSet_div_iff`, `boundedDenumerant_div_eq_card_residueBox_filter`,
  `boundedDenumerant_le_linearDenumerant`, `boundedDenumerant_div_eq_linearDenumerant_of_lt`,
  `boundedDenumerant_div_eq_zero_of_gt`, `boundedDenumerant_lcm_eq_zero_of_gt`,
  `boundedDenumerant_div_at_threshold_eq_one`, `boundedDenumerant_div_symm`,
  `sum_Iic_boundedDenumerant_div_eq_prod`, `boundedDenumerant_div_eq_alternating_sum_choose`.
- `residueSliceCount`, `residueSliceCount_succ`, `residueSliceCount_one_eq_linearDenumerant`,
  `residueSliceCount_mod_eq_of_modEq`, `sum_Icc_residueSliceCount_lcm_eq`,
  `linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd`,
  `linearDenumerant_eq_sum_Icc_residueSliceCount`,
  `linearDenumerant_eq_sum_Icc_of_dvd_of_modEq`, `linearDenumerant_eq_sum_Icc_of_modEq`.
- `unitThenTwoCoeffs`, `unitThenTwoCoeffs_succ`, `lcm_unitThenTwoCoeffs`,
  `mem_linearDenumerantSet_unitThenTwoCoeffs_succ_iff`,
  `boundedDenumerant_unitThenTwoCoeffs`, `boundedDenumerant_unitThenTwoCoeffs_of_gt`,
  `linearDenumerant_unitThenTwoCoeffs_of_even`, `linearDenumerant_unitThenTwoCoeffs_of_odd`,
  `linearDenumerant_unitThenTwoCoeffs_one_of_odd`.
- `samsonadze_witness_two_three_five`, `unitThenTwoCoeffs_four_witness`: concrete non-degenerate
  multi-variable benchmark evaluations.

## Source correspondence

- `main.tex`, lines 133–159: Formula (7),
  $b' = \lfloor b / M \rfloor$, $l_i = P'(r + (i - 1) M)$, and System (8)
  (`mem_boundedDenumerantSet_div_iff`, `residueSliceCount`, `residueSliceCount_succ`,
  `linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd`,
  `linearDenumerant_eq_sum_Icc_residueSliceCount`).
- `main.tex`, lines 161–163: invariance of $l_1, \dots, l_n$ on a
  fixed residue class $b \equiv r \pmod{M}$ (`residueSliceCount_mod_eq_of_modEq`,
  `linearDenumerant_eq_sum_Icc_of_dvd_of_modEq`, `linearDenumerant_eq_sum_Icc_of_modEq`).
- `main.tex`, line 165: comparison $P'(c) \le P(c)$, vanishing of
  $P'(c)$ for $c > n M - \sum_{j=1}^n a_j$, and determination of all $P'(c)$ from values of
  $\sum_{j=1}^n a_j t_j$ over $0 \le t_j \le M / a_j - 1$ (typo $c \le t_j$ for $0 \le t_j$ in TeX;
  `boundedDenumerant_le_linearDenumerant`, `boundedDenumerant_div_eq_zero_of_gt`,
  `boundedDenumerant_lcm_eq_zero_of_gt`, `boundedDenumerant_div_at_threshold_eq_one`,
  `boundedDenumerant_div_eq_card_residueBox_filter`, `sum_Iic_boundedDenumerant_div_eq_prod`).
- `main.tex`, lines 167–182: worked example
  $x_1 + \dots + x_{n-1} + 2 x_n = b$, binomial evaluation $P'(c) = \binom{n - 1}{c}$, and parity
  sums for even and odd $b$ (`unitThenTwoCoeffs`, `lcm_unitThenTwoCoeffs`,
  `boundedDenumerant_unitThenTwoCoeffs`, `boundedDenumerant_unitThenTwoCoeffs_of_gt`,
  `linearDenumerant_unitThenTwoCoeffs_of_even`, `linearDenumerant_unitThenTwoCoeffs_of_odd`,
  `linearDenumerant_unitThenTwoCoeffs_one_of_odd`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_17382

/-! ### Residue-box Diophantine system and properties of the bounded count -/

/-- Pure-`ℕ` characterization of the residue-box Diophantine system with upper bounds `M / a j`
when `0 < M`, all weights `a j` are positive, and `∀ j, a j ∣ M` (guarding `M / a j - 1` in `ℕ`). -/
theorem mem_boundedDenumerantSet_div_iff {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) (c : ℕ) (t : Fin n → ℕ) :
    t ∈ Nat.boundedDenumerantSet a (fun j ↦ M / a j) (c : ℤ) ↔
      (∑ j, a j * t j = c) ∧ ∀ j, t j ≤ M / a j - 1 := by
  have hd_pos (j : Fin n) : 0 < M / a j := Nat.div_pos (Nat.le_of_dvd hM (hdvd j)) (ha j)
  rw [Nat.mem_boundedDenumerantSet_iff, and_comm]
  refine and_congr ?_ ⟨fun h j ↦ ?_, fun h j ↦ ?_⟩
  · exact_mod_cast Iff.rfl
  · have hj := h j; have hdp := hd_pos j; omega
  · have hj := h j; have hdp := hd_pos j; omega

/-- Finite filter expression for `Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ)` directly in
terms of the `ℕ`-valued linear form `t ↦ ∑ j, a j * t j` on the residue box. -/
theorem boundedDenumerant_div_eq_card_residueBox_filter {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (c : ℕ) :
    Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ) =
      ((Fintype.piFinset fun j ↦ Finset.range (M / a j)).filter
        fun t ↦ ∑ j, a j * t j = c).card := by
  rw [Nat.boundedDenumerant_eq_card_filter]
  congr 1; ext t
  simp only [Finset.mem_filter]
  exact and_congr_right fun _ ↦ by exact_mod_cast Iff.rfl

/-- For positive weights `a j`, any upper-bound tuple `d : Fin n → ℕ`, and any integer target `c`,
the box-bounded denumerant does not exceed the unbounded linear denumerant. -/
theorem boundedDenumerant_le_linearDenumerant {n : ℕ} {a : Fin n → ℕ} (ha : ∀ j, 0 < a j)
    (d : Fin n → ℕ) (c : ℤ) :
    Nat.boundedDenumerant a d c ≤ Nat.linearDenumerant a c := by
  rw [Nat.boundedDenumerant_def, Nat.linearDenumerant_def]
  exact Set.ncard_le_ncard
    (fun x hx ↦ Nat.mem_linearDenumerantSet_iff.mpr (Nat.mem_boundedDenumerantSet_iff.mp hx).2)
    (Nat.finite_linearDenumerantSet ha c)

/-- When `c < M` and `∀ j, a j ∣ M` with positive weights `a j`, every non-negative solution to
`∑ j, a j * t j = c` automatically lies in the residue box `t j < M / a j`, so the bounded and
unbounded denumerants coincide. -/
theorem boundedDenumerant_div_eq_linearDenumerant_of_lt {n M : ℕ}
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) {c : ℕ} (hc : c < M) :
    Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ) = Nat.linearDenumerant a (c : ℤ) := by
  have hset : Nat.boundedDenumerantSet a (fun j ↦ M / a j) (c : ℤ) =
      Nat.linearDenumerantSet a (c : ℤ) := by
    ext t
    rw [Nat.mem_boundedDenumerantSet_iff, Nat.mem_linearDenumerantSet_iff]
    refine ⟨fun h ↦ h.2, fun hsum ↦ ⟨fun j ↦ ?_, hsum⟩⟩
    have hsum_nat : ∑ i, a i * t i = c := by exact_mod_cast hsum
    have hj_le : a j * t j ≤ c := hsum_nat ▸
      Finset.single_le_sum (f := fun i ↦ a i * t i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have hj_lt : a j * t j < a j * (M / a j) := by
      rw [Nat.mul_div_cancel' (hdvd j)]
      exact lt_of_le_of_lt hj_le hc
    exact (Nat.mul_lt_mul_left (ha j)).mp hj_lt
  rw [Nat.boundedDenumerant_def, Nat.linearDenumerant_def, hset]

/-- Vanishing of the residue-box bounded denumerant above the maximum box sum `n * M - ∑ j, a j`
for any positive common multiple `M` of positive weights `a j`. -/
theorem boundedDenumerant_div_eq_zero_of_gt {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) {c : ℕ} (hc : n * M - ∑ j, a j < c) :
    Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ) = 0 := by
  have hd_pos (j : Fin n) : 0 < M / a j := Nat.div_pos (Nat.le_of_dvd hM (hdvd j)) (ha j)
  refine Nat.boundedDenumerant_of_gt_sum a hd_pos ?_
  have hmax : (∑ j : Fin n, (a j : ℤ) * (((M / a j : ℕ) : ℤ) - 1)) =
      ((n * M - ∑ j, a j : ℕ) : ℤ) := by
    have hterm (j : Fin n) : (a j : ℤ) * (((M / a j : ℕ) : ℤ) - 1) = (M : ℤ) - (a j : ℤ) := by
      have hmul : (a j : ℤ) * ((M / a j : ℕ) : ℤ) = (M : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (hdvd j)
      linarith
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (sum_le_mul_of_dvd hM hdvd), Nat.cast_mul, Nat.cast_sum]
  rw [hmax]
  exact_mod_cast hc

/-- Specialization of `boundedDenumerant_div_eq_zero_of_gt` to `M = Finset.univ.lcm a`. -/
theorem boundedDenumerant_lcm_eq_zero_of_gt {n : ℕ} {a : Fin n → ℕ} (ha : ∀ j, 0 < a j)
    {c : ℕ} (hc : n * Finset.univ.lcm a - ∑ j, a j < c) :
    Nat.boundedDenumerant a (fun j ↦ Finset.univ.lcm a / a j) (c : ℤ) = 0 :=
  boundedDenumerant_div_eq_zero_of_gt
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (ha j).ne'))
    ha (fun j ↦ Finset.dvd_lcm (Finset.mem_univ j)) hc

private lemma sum_top_corner_eq {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) :
    ∑ j, a j * (M / a j - 1) = n * M - ∑ j, a j := by
  have hd_pos (j : Fin n) : 0 < M / a j := Nat.div_pos (Nat.le_of_dvd hM (hdvd j)) (ha j)
  have hadd : (∑ j, a j * (M / a j - 1)) + ∑ j, a j = n * M := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ j : Fin n, (a j * (M / a j - 1) + a j) = ∑ _j : Fin n, M :=
      Finset.sum_congr rfl fun j _ ↦ by
        calc a j * (M / a j - 1) + a j = a j * (M / a j - 1 + 1) := by ring
          _ = M := by rw [Nat.sub_add_cancel (hd_pos j), Nat.mul_div_cancel' (hdvd j)]
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hcongr
  omega

/-- Sharpness of the upper cutoff `n * M - ∑ j, a j`: at `c = n * M - ∑ j, a j`, the top corner
`fun j ↦ M / a j - 1` is the unique residue-box solution, so the bounded denumerant equals `1`. -/
theorem boundedDenumerant_div_at_threshold_eq_one {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) :
    Nat.boundedDenumerant a (fun j ↦ M / a j) ((n * M - ∑ j, a j : ℕ) : ℤ) = 1 := by
  have htop := sum_top_corner_eq hM ha hdvd
  have hset : Nat.boundedDenumerantSet a (fun j ↦ M / a j) ((n * M - ∑ j, a j : ℕ) : ℤ) =
      {fun j ↦ M / a j - 1} := by
    ext t
    rw [mem_boundedDenumerantSet_div_iff hM ha hdvd, Set.mem_singleton_iff]
    refine ⟨fun ⟨hsum, hle⟩ ↦ funext fun j ↦ ?_, fun ht ↦ ?_⟩
    · by_contra hne
      have hlt_j : a j * t j < a j * (M / a j - 1) :=
        (Nat.mul_lt_mul_left (ha j)).mpr (lt_of_le_of_ne (hle j) hne)
      have hsum_lt : ∑ i, a i * t i < ∑ i, a i * (M / a i - 1) :=
        Finset.sum_lt_sum (fun i _ ↦ Nat.mul_le_mul_left (a i) (hle i))
          ⟨j, Finset.mem_univ j, hlt_j⟩
      omega
    · subst ht
      exact ⟨htop, fun _ ↦ le_rfl⟩
  rw [Nat.boundedDenumerant_def, hset, Set.ncard_singleton]

private lemma sum_sub_top_corner_add {n M : ℕ} {a t : Fin n → ℕ} (hle : ∀ j, t j ≤ M / a j - 1) :
    (∑ j, a j * (M / a j - 1 - t j)) + ∑ j, a j * t j = ∑ j, a j * (M / a j - 1) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.mul_add, Nat.sub_add_cancel (hle j)]

/-- Box-complement symmetry of the residue-box bounded denumerant under `c ↦ n * M - ∑ j, a j - c`
(`c ≤ n * M - ∑ j, a j`), induced by `t j ↦ M / a j - 1 - t j`. -/
theorem boundedDenumerant_div_symm {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) {c : ℕ} (hc : c ≤ n * M - ∑ j, a j) :
    Nat.boundedDenumerant a (fun j ↦ M / a j) ((n * M - ∑ j, a j - c : ℕ) : ℤ) =
      Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ) := by
  have htop := sum_top_corner_eq hM ha hdvd
  rw [Nat.boundedDenumerant_def, Nat.boundedDenumerant_def]; symm
  refine Set.ncard_congr (fun t _ j ↦ M / a j - 1 - t j) (fun t ht ↦ ?_)
    (fun t₁ t₂ ht₁ ht₂ h12 ↦ ?_) (fun s hs ↦ ?_)
  · obtain ⟨hsum, hle⟩ := (mem_boundedDenumerantSet_div_iff hM ha hdvd c t).mp ht
    rw [mem_boundedDenumerantSet_div_iff hM ha hdvd]
    exact ⟨by have := sum_sub_top_corner_add hle; omega, fun j ↦ Nat.sub_le _ _⟩
  · obtain ⟨_, hle₁⟩ := (mem_boundedDenumerantSet_div_iff hM ha hdvd c t₁).mp ht₁
    obtain ⟨_, hle₂⟩ := (mem_boundedDenumerantSet_div_iff hM ha hdvd c t₂).mp ht₂
    ext j; have hj := congrFun h12 j; have := hle₁ j; have := hle₂ j; omega
  · obtain ⟨hsum_s, hle_s⟩ :=
      (mem_boundedDenumerantSet_div_iff hM ha hdvd (n * M - ∑ j, a j - c) s).mp hs
    refine ⟨fun j ↦ M / a j - 1 - s j, ?_, funext fun j ↦ by dsimp only; have := hle_s j; omega⟩
    rw [mem_boundedDenumerantSet_div_iff hM ha hdvd]
    exact ⟨by have := sum_sub_top_corner_add hle_s; omega, fun j ↦ Nat.sub_le _ _⟩

/-- Summing `Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ)` over `0 ≤ c ≤ n * M - ∑ j, a j`
exhausts all `∏ j, (M / a j)` tuples of the residue box. -/
theorem sum_Iic_boundedDenumerant_div_eq_prod {n M : ℕ} (hM : 0 < M) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) :
    ∑ c ∈ Finset.Iic (n * M - ∑ j, a j),
      Nat.boundedDenumerant a (fun j ↦ M / a j) (c : ℤ) = ∏ j, (M / a j) := by
  have htop := sum_top_corner_eq hM ha hdvd
  have hd_pos (j : Fin n) : 0 < M / a j := Nat.div_pos (Nat.le_of_dvd hM (hdvd j)) (ha j)
  let Box := Fintype.piFinset fun j : Fin n ↦ Finset.range (M / a j)
  have hmaps : ∀ t ∈ Box, (∑ j, a j * t j) ∈ Finset.Iic (n * M - ∑ j, a j) := fun t ht ↦ by
    rw [Finset.mem_Iic, ← htop]
    refine Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_left (a j) ?_
    have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp ht) j)
    have hdp := hd_pos j
    omega
  simp_rw [boundedDenumerant_div_eq_card_residueBox_filter]
  rw [← Finset.card_eq_sum_card_fiberwise hmaps, card_residueBox_eq_prod]

/-- Alternating binomial formula expressing the residue-box bounded denumerant `P'(c)` in terms of
shifted unbounded linear denumerants `P(c - m * M)`. -/
theorem boundedDenumerant_div_eq_alternating_sum_choose {n M : ℕ}
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) (c : ℤ) :
    (Nat.boundedDenumerant a (fun j ↦ M / a j) c : ℤ) =
      ∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ m * (n.choose m : ℤ) *
          (Nat.linearDenumerant a (c - (m : ℤ) * (M : ℤ)) : ℤ) := by
  rw [Nat.boundedDenumerant_eq_sum_powersetCard ha (fun j ↦ M / a j) c]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hshift (S : Finset (Fin n)) (hS : S ∈ (Finset.univ : Finset (Fin n)).powersetCard m) :
      ∑ j ∈ S, (a j : ℤ) * ((M / a j : ℕ) : ℤ) = (m : ℤ) * (M : ℤ) := by
    have hterm (j : Fin n) : (a j : ℤ) * ((M / a j : ℕ) : ℤ) = (M : ℤ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdvd j)
    simp_rw [hterm, Finset.sum_const, (Finset.mem_powersetCard.mp hS).2, nsmul_eq_mul]
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [hshift S hS], Finset.sum_const,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-! ### Residue-slice counts and the residue-reduced denumerant formula -/

/-- Residue-slice count `l_i = P'(r + (i - 1) * M)` counting residue-box solutions with weighted
sum `r + (i - 1) * M` (`1 ≤ i ≤ n`). -/
noncomputable def residueSliceCount {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (r i : ℕ) : ℕ :=
  Nat.boundedDenumerant a (fun j ↦ M / a j) ((r + (i - 1) * M : ℕ) : ℤ)

/-- Definitional expansion of `residueSliceCount`. -/
theorem residueSliceCount_def {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (r i : ℕ) :
    residueSliceCount M a r i =
      Nat.boundedDenumerant a (fun j ↦ M / a j) ((r + (i - 1) * M : ℕ) : ℤ) := rfl

/-- Evaluation of `residueSliceCount` at index `k + 1` as the bounded denumerant at `r + k * M`. -/
@[simp]
theorem residueSliceCount_succ {n : ℕ} (M : ℕ) (a : Fin n → ℕ) (r k : ℕ) :
    residueSliceCount M a r (k + 1) =
      Nat.boundedDenumerant a (fun j ↦ M / a j) ((r + k * M : ℕ) : ℤ) := by
  rw [residueSliceCount_def, Nat.add_sub_cancel]

/-- For `r < M`, the initial residue-slice count `residueSliceCount M a r 1` equals the unbounded
linear denumerant `Nat.linearDenumerant a (r : ℤ)`. -/
theorem residueSliceCount_one_eq_linearDenumerant {n M : ℕ} {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hdvd : ∀ j, a j ∣ M) {r : ℕ} (hr : r < M) :
    residueSliceCount M a r 1 = Nat.linearDenumerant a (r : ℤ) := by
  rw [residueSliceCount_succ (k := 0), zero_mul, add_zero]
  exact boundedDenumerant_div_eq_linearDenumerant_of_lt ha hdvd hr

/-- Whenever `b₁ ≡ b₂ [MOD M]`, the residue-slice counts associated with `b₁ % M` and `b₂ % M`
coincide for every index `i` (showing dependence only on `a`, `M`, and the residue modulo `M`). -/
theorem residueSliceCount_mod_eq_of_modEq {n : ℕ} (M : ℕ) (a : Fin n → ℕ) {b₁ b₂ : ℕ}
    (h : b₁ ≡ b₂ [MOD M]) (i : ℕ) :
    residueSliceCount M a (b₁ % M) i = residueSliceCount M a (b₂ % M) i := by
  have hmod : b₁ % M = b₂ % M := h
  rw [hmod]

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 n, f i = ∑ k ∈ Finset.range n, f (k + 1) :=
  Finset.sum_bij (fun i _ ↦ i - 1)
    (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hi; omega))
    (fun i₁ hi₁ i₂ hi₂ h12 ↦ by
      have := Finset.mem_Icc.mp hi₁; have := Finset.mem_Icc.mp hi₂; omega)
    (fun k hk ↦ ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩,
      Nat.add_sub_cancel k 1⟩)
    (fun i hi ↦ congrArg f (Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1).symm)

/-- For `1 ≤ n`, positive coprime weights `a` (`Finset.univ.gcd a = 1`), and residue
`r < Finset.univ.lcm a`, the sum of `residueSliceCount (Finset.univ.lcm a) a r i` over
`1 ≤ i ≤ n` equals `Finset.univ.lcm a ^ (n - 1) / ∏ j, a j`. -/
theorem sum_Icc_residueSliceCount_lcm_eq {n : ℕ} (hn : 1 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ j, 0 < a j) (hcop : Finset.univ.gcd a = 1) {r : ℕ} (hr : r < Finset.univ.lcm a) :
    ∑ i ∈ Finset.Icc 1 n, residueSliceCount (Finset.univ.lcm a) a r i =
      Finset.univ.lcm a ^ (n - 1) / ∏ j, a j := by
  rw [sum_Icc_one_eq_sum_range, ← Nat.sum_boundedDenumerant_lcm_eq hn ha hcop hr]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [residueSliceCount_succ]; congr 1

/-- **Samsonadze's residue-slice linear denumerant formula** (arbitrary positive common multiple
`M`): for `1 ≤ n`, positive weights `a j`, and `∀ j, a j ∣ M`, `Nat.linearDenumerant a b` reduces
to an `n`-term sum weighted by `residueSliceCount M a (b % M) i`. -/
theorem linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) {M : ℕ} (hM : 0 < M) (hdvd : ∀ j, a j ∣ M) (b : ℕ) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (residueSliceCount M a (b % M) i : ℚ) *
          risingCoeff (((b / M : ℕ) : ℚ) + 2 - (i : ℚ)) (n - 1) := by
  classical
  let Box := Fintype.piFinset fun j : Fin n ↦ Finset.range (M / a j)
  let S (t : Fin n → ℕ) : ℕ := ∑ j, a j * t j
  have hM_ne : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hdiv_lt {t : Fin n → ℕ} (ht : t ∈ Box) : S t / M ∈ Finset.range n := by
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hM]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    have hlt : ∑ j : Fin n, a j * t j < ∑ _j : Fin n, M :=
      Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ by
        have htj := Finset.mem_range.mp ((Fintype.mem_piFinset.mp ht) j)
        calc a j * t j < a j * (M / a j) := (Nat.mul_lt_mul_left (ha j)).mpr htj
          _ = M := Nat.mul_div_cancel' (hdvd j)
    simpa [S, Finset.sum_const, Finset.card_univ, Fintype.card_fin] using hlt
  have hvanish {t : Fin n → ℕ} (hmod : S t % M ≠ b % M) :
      risingCoeff (blockQuotient M a b t + 1) (n - 1) = 0 := by
    refine risingCoeff_of_not_isPosNatRat (fun hpos ↦ hmod ?_) (n - 1)
    obtain ⟨⟨q, hq⟩, hle⟩ := (isPosNatRat_blockQuotient_add_one_iff hM a b t).mp hpos
    have hle' : S t ≤ b := hle
    have hS_int : ∑ j, (a j : ℤ) * (t j : ℤ) = (S t : ℤ) := by simp [S, Nat.cast_sum, Nat.cast_mul]
    rw [hS_int] at hq
    have hq_nn : 0 ≤ q := nonneg_of_mul_nonneg_right (by omega : 0 ≤ (M : ℤ) * q) (by positivity)
    have hb_eq : b = S t + q.toNat * M := by
      have hint : (b : ℤ) = (S t : ℤ) + (q.toNat : ℤ) * (M : ℤ) := by
        rw [Int.toNat_of_nonneg hq_nn]; linarith
      exact_mod_cast hint
    rw [hb_eq, Nat.add_mul_mod_self_right]
  have hbq_eq {t : Fin n → ℕ} {k : ℕ} (hSt : S t = b % M + k * M) :
      blockQuotient M a b t + 1 = ((b / M : ℕ) : ℚ) + 1 - (k : ℚ) := by
    have hb_decomp : (b : ℚ) = ((b % M : ℕ) : ℚ) + ((b / M : ℕ) : ℚ) * (M : ℚ) := by
      exact_mod_cast (by linarith [Nat.div_add_mod b M] : b = b % M + b / M * M)
    have hS_rat : ∑ j, (a j : ℚ) * (t j : ℚ) = ((b % M : ℕ) : ℚ) + (k : ℚ) * (M : ℚ) := by
      have h1 : ∑ j, (a j : ℚ) * (t j : ℚ) = (S t : ℚ) := by simp [S, Nat.cast_sum, Nat.cast_mul]
      rw [h1, hSt]; push_cast; ring
    rw [blockQuotient_def, hb_decomp, hS_rat]
    have hsub : ((b % M : ℕ) : ℚ) + ((b / M : ℕ) : ℚ) * (M : ℚ) -
        (((b % M : ℕ) : ℚ) + (k : ℚ) * (M : ℚ)) =
        (M : ℚ) * (((b / M : ℕ) : ℚ) - (k : ℚ)) := by ring
    rw [hsub, ← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]; ring
  rw [linearDenumerant_eq_sum_risingCoeff_of_dvd hn ha hM hdvd b,
    ← Finset.sum_filter_add_sum_filter_not Box (fun t ↦ S t % M = b % M),
    Finset.sum_eq_zero fun t ht ↦ hvanish (Finset.mem_filter.mp ht).2, add_zero,
    ← Finset.sum_fiberwise_of_maps_to (g := fun t ↦ S t / M) (t := Finset.range n)
      (fun t ht ↦ hdiv_lt (Finset.mem_filter.mp ht).1),
    sum_Icc_one_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfib : (Box.filter fun t ↦ S t % M = b % M).filter (fun t ↦ S t / M = k) =
      Box.filter (fun t ↦ S t = b % M + k * M) := by
    ext t; simp only [Finset.mem_filter, and_assoc]
    refine and_congr_right fun _ ↦ ⟨fun ⟨hm, hd⟩ ↦ ?_, fun hSt ↦ ?_⟩
    · have hdm := Nat.div_add_mod (S t) M; rw [hd, hm] at hdm; linarith
    · rw [hSt, Nat.add_mul_mod_self_right, Nat.mod_mod, Nat.add_mul_div_right _ _ hM,
        Nat.div_eq_of_lt (Nat.mod_lt b hM), zero_add]
      exact ⟨rfl, rfl⟩
  rw [hfib, Finset.sum_congr rfl fun t ht ↦ by rw [hbq_eq (Finset.mem_filter.mp ht).2],
    Finset.sum_const, nsmul_eq_mul, residueSliceCount_succ,
    boundedDenumerant_div_eq_card_residueBox_filter]
  congr 2; push_cast; ring

/-- **Samsonadze's residue-slice linear denumerant formula** at `M = Finset.univ.lcm a`
(`1 ≤ n`). -/
theorem linearDenumerant_eq_sum_Icc_residueSliceCount {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) (b : ℕ) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (residueSliceCount (Finset.univ.lcm a) a (b % Finset.univ.lcm a) i : ℚ) *
          risingCoeff (((b / Finset.univ.lcm a : ℕ) : ℚ) + 2 - (i : ℚ)) (n - 1) :=
  linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd hn ha
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (ha j).ne'))
    (fun j ↦ Finset.dvd_lcm (Finset.mem_univ j)) b

/-- Congruence-class formulation of the residue-slice denumerant formula for an arbitrary positive
common multiple `M` (`r < M`, `b ≡ r [MOD M]`). -/
theorem linearDenumerant_eq_sum_Icc_of_dvd_of_modEq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) {M : ℕ} (hM : 0 < M) (hdvd : ∀ j, a j ∣ M)
    {r b : ℕ} (hr : r < M) (hb : b ≡ r [MOD M]) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (residueSliceCount M a r i : ℚ) *
          risingCoeff (((b / M : ℕ) : ℚ) + 2 - (i : ℚ)) (n - 1) := by
  have hmod : b % M = r := Eq.trans hb (Nat.mod_eq_of_lt hr)
  rw [linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd hn ha hM hdvd b, hmod]

/-- Congruence-class formulation of the residue-slice denumerant formula at `M = Finset.univ.lcm a`
for `r < Finset.univ.lcm a` and `b ≡ r [MOD Finset.univ.lcm a]`. -/
theorem linearDenumerant_eq_sum_Icc_of_modEq {n : ℕ} (hn : 1 ≤ n)
    {a : Fin n → ℕ} (ha : ∀ j, 0 < a j) {r b : ℕ} (hr : r < Finset.univ.lcm a)
    (hb : b ≡ r [MOD Finset.univ.lcm a]) :
    (Nat.linearDenumerant a (b : ℤ) : ℚ) =
      ∑ i ∈ Finset.Icc 1 n,
        (residueSliceCount (Finset.univ.lcm a) a r i : ℚ) *
          risingCoeff (((b / Finset.univ.lcm a : ℕ) : ℚ) + 2 - (i : ℚ)) (n - 1) :=
  linearDenumerant_eq_sum_Icc_of_dvd_of_modEq hn ha
    (Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (ha j).ne'))
    (fun j ↦ Finset.dvd_lcm (Finset.mem_univ j)) hr hb

/-! ### Worked example: $x_1 + \dots + x_{n-1} + 2 x_n = b$ and parity formulae -/

/-- Weight tuple `(1, ..., 1, 2)` on `Fin n` assigning weight `1` to the first `n - 1` coordinates
and weight `2` to the final coordinate. -/
def unitThenTwoCoeffs (n : ℕ) : Fin n → ℕ :=
  fun i ↦ if i.val + 1 < n then 1 else 2

/-- Definitional expansion of `unitThenTwoCoeffs`. -/
theorem unitThenTwoCoeffs_def (n : ℕ) :
    unitThenTwoCoeffs n = fun i ↦ if i.val + 1 < n then 1 else 2 := rfl

/-- Decomposition of `unitThenTwoCoeffs (m + 1)` as `Fin.snoc (fun _ : Fin m ↦ 1) 2`. -/
theorem unitThenTwoCoeffs_succ (m : ℕ) :
    unitThenTwoCoeffs (m + 1) = Fin.snoc (fun _ : Fin m ↦ 1) 2 := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [unitThenTwoCoeffs_def]
  · simp only [unitThenTwoCoeffs_def, Fin.snoc_castSucc, Fin.val_castSucc]
    exact ite_eq_left (Nat.add_lt_add_right j.isLt 1)

/-- Strict positivity of every entry of `unitThenTwoCoeffs n`. -/
theorem unitThenTwoCoeffs_pos {n : ℕ} (i : Fin n) : 0 < unitThenTwoCoeffs n i := by
  rw [unitThenTwoCoeffs_def]
  dsimp only
  split_ifs <;> decide

/-- For `1 ≤ n`, the least common multiple of `unitThenTwoCoeffs n` equals `2`. -/
@[simp]
theorem lcm_unitThenTwoCoeffs {n : ℕ} (hn : 1 ≤ n) :
    Finset.univ.lcm (unitThenTwoCoeffs n) = 2 := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    rw [unitThenTwoCoeffs_def]; dsimp only; split_ifs <;> decide
  · let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    have hval : unitThenTwoCoeffs n iLast = 2 := by
      rw [unitThenTwoCoeffs_def]; exact ite_eq_right (by dsimp [iLast]; omega)
    exact hval ▸ Finset.dvd_lcm (Finset.mem_univ iLast)

/-- Characterization of non-negative solutions to `unitThenTwoCoeffs (m + 1)` as solutions to
`(∑ i : Fin m, x i.castSucc) + 2 * x (Fin.last m) = b`. -/
theorem mem_linearDenumerantSet_unitThenTwoCoeffs_succ_iff (m b : ℕ) (x : Fin (m + 1) → ℕ) :
    x ∈ Nat.linearDenumerantSet (unitThenTwoCoeffs (m + 1)) (b : ℤ) ↔
      (∑ i : Fin m, x i.castSucc) + 2 * x (Fin.last m) = b := by
  rw [Nat.mem_linearDenumerantSet_iff, unitThenTwoCoeffs_succ, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul, Nat.cast_ofNat]
  exact_mod_cast Iff.rfl

/-- Binomial evaluation `P'(c) = (n - 1).choose c` of the residue-box bounded denumerant for
`unitThenTwoCoeffs n` (`1 ≤ n`) at modulus `M = 2`. -/
theorem boundedDenumerant_unitThenTwoCoeffs {n : ℕ} (hn : 1 ≤ n) (c : ℕ) :
    Nat.boundedDenumerant (unitThenTwoCoeffs n) (fun j ↦ 2 / unitThenTwoCoeffs n j) (c : ℤ) =
      (n - 1).choose c := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
  rw [Nat.add_sub_cancel, Nat.boundedDenumerant_def]
  have hcard : ((Finset.univ : Finset (Fin m)).powersetCard c).card = m.choose c := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [← hcard, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun t _ ↦ Finset.univ.filter fun i : Fin m ↦ t i.castSucc = 1)
    (fun t ht ↦ ?_) (fun t₁ t₂ ht₁ ht₂ h12 ↦ ?_) (fun S hS ↦ ?_)
  · obtain ⟨hlt, hsum⟩ := Nat.mem_boundedDenumerantSet_iff.mp ht
    rw [unitThenTwoCoeffs_succ] at hlt hsum
    have hlast : t (Fin.last m) = 0 := by have h := hlt (Fin.last m); simp at h; omega
    have hi_lt (i : Fin m) : t i.castSucc < 2 := by simpa using hlt i.castSucc
    have hsum_nat : ∑ i : Fin m, t i.castSucc = c := by
      rw [Fin.sum_univ_castSucc, hlast] at hsum
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul, Nat.cast_zero,
        mul_zero, add_zero] at hsum
      exact_mod_cast hsum
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_filter, ← hsum_nat]
    exact Finset.sum_congr rfl fun i _ ↦ by have := hi_lt i; split_ifs <;> omega
  · obtain ⟨hlt₁, _⟩ := Nat.mem_boundedDenumerantSet_iff.mp ht₁
    obtain ⟨hlt₂, _⟩ := Nat.mem_boundedDenumerantSet_iff.mp ht₂
    rw [unitThenTwoCoeffs_succ] at hlt₁ hlt₂
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have h1 := hlt₁ (Fin.last m); have h2 := hlt₂ (Fin.last m); simp at h1 h2; omega
    · have hmem : (t₁ i.castSucc = 1) ↔ (t₂ i.castSucc = 1) := by
        simpa [Finset.ext_iff] using congrArg (i ∈ ·) h12
      have h1 : t₁ i.castSucc < 2 := by simpa using hlt₁ i.castSucc
      have h2 : t₂ i.castSucc < 2 := by simpa using hlt₂ i.castSucc
      omega
  · rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
    let t : Fin (m + 1) → ℕ := Fin.snoc (fun i : Fin m ↦ if i ∈ S then 1 else 0) 0
    refine ⟨t, ?_, by ext i; simp [t]⟩
    rw [Nat.mem_boundedDenumerantSet_iff, unitThenTwoCoeffs_succ]
    refine ⟨Fin.forall_fin_succ'.mpr ⟨fun i ↦ ?_, by simp [t]⟩, ?_⟩
    · simp only [t, Fin.snoc_castSucc]; split_ifs <;> decide
    · rw [Fin.sum_univ_castSucc]
      simp only [t, Fin.snoc_castSucc, Fin.snoc_last, Nat.cast_one, one_mul, Nat.cast_zero,
        mul_zero, add_zero]
      have hsum_S : ∑ i : Fin m, ((if i ∈ S then (1 : ℕ) else 0 : ℕ) : ℤ) = (S.card : ℤ) := by
        norm_cast; simp [Finset.sum_ite_mem]
      rw [hsum_S, hS.2]

/-- Vanishing of the residue-box bounded denumerant for `unitThenTwoCoeffs n` (`1 ≤ n`, `M = 2`)
whenever `n - 1 < c`. -/
theorem boundedDenumerant_unitThenTwoCoeffs_of_gt {n : ℕ} (hn : 1 ≤ n) {c : ℕ} (hc : n - 1 < c) :
    Nat.boundedDenumerant (unitThenTwoCoeffs n) (fun j ↦ 2 / unitThenTwoCoeffs n j) (c : ℤ) =
      0 := by
  rw [boundedDenumerant_unitThenTwoCoeffs hn c, Nat.choose_eq_zero_of_lt hc]

/-- **Samsonadze's parity formula (even `b`)** for the number of non-negative integer solutions to
`x_1 + ... + x_{n-1} + 2 x_n = b` (`1 ≤ n`, `Even b`). -/
theorem linearDenumerant_unitThenTwoCoeffs_of_even {n : ℕ} (hn : 1 ≤ n) {b : ℕ} (hb : Even b) :
    (Nat.linearDenumerant (unitThenTwoCoeffs n) (b : ℤ) : ℚ) =
      ∑ k ∈ Finset.Iic ((n - 1) / 2),
        ((n - 1).choose (2 * k) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) - (k : ℚ) + 1) (n - 1) := by
  rw [linearDenumerant_eq_sum_Icc_residueSliceCount hn (fun j ↦ unitThenTwoCoeffs_pos j) b,
    lcm_unitThenTwoCoeffs hn, Nat.even_iff.mp hb, sum_Icc_one_eq_sum_range]
  have hcongr :
      (∑ k ∈ Finset.range n,
        (residueSliceCount 2 (unitThenTwoCoeffs n) 0 (k + 1) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) + 2 - ((k + 1 : ℕ) : ℚ)) (n - 1)) =
      ∑ k ∈ Finset.range n,
        ((n - 1).choose (2 * k) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) - (k : ℚ) + 1) (n - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [residueSliceCount_succ, zero_add, mul_comm k 2, boundedDenumerant_unitThenTwoCoeffs hn]
      congr 2; push_cast; ring
  rw [hcongr]; symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Iic.mp hk; omega))
    (fun k _ hk_not ↦ ?_)
  rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_Iic] at hk_not; omega), Nat.cast_zero, zero_mul]

/-- **Samsonadze's parity formula (odd `b`)** for the number of non-negative integer solutions to
`x_1 + ... + x_{n-1} + 2 x_n = b` (`2 ≤ n`, guarding `n - 2` in `ℕ`, `Odd b`). -/
theorem linearDenumerant_unitThenTwoCoeffs_of_odd {n : ℕ} (hn : 2 ≤ n) {b : ℕ} (hb : Odd b) :
    (Nat.linearDenumerant (unitThenTwoCoeffs n) (b : ℤ) : ℚ) =
      ∑ k ∈ Finset.Iic ((n - 2) / 2),
        ((n - 1).choose (2 * k + 1) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) - (k : ℚ) + 1) (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [linearDenumerant_eq_sum_Icc_residueSliceCount hn1 (fun j ↦ unitThenTwoCoeffs_pos j) b,
    lcm_unitThenTwoCoeffs hn1, Nat.odd_iff.mp hb, sum_Icc_one_eq_sum_range]
  have hcongr :
      (∑ k ∈ Finset.range n,
        (residueSliceCount 2 (unitThenTwoCoeffs n) 1 (k + 1) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) + 2 - ((k + 1 : ℕ) : ℚ)) (n - 1)) =
      ∑ k ∈ Finset.range n,
        ((n - 1).choose (2 * k + 1) : ℚ) *
          risingCoeff (((b / 2 : ℕ) : ℚ) - (k : ℚ) + 1) (n - 1) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [residueSliceCount_succ, show 1 + k * 2 = 2 * k + 1 by omega,
        boundedDenumerant_unitThenTwoCoeffs hn1]
      congr 2; push_cast; ring
  rw [hcongr]; symm
  refine Finset.sum_subset
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Iic.mp hk; omega))
    (fun k _ hk_not ↦ ?_)
  rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_Iic] at hk_not; omega), Nat.cast_zero, zero_mul]

/-- Single-variable odd boundary case: `2 x_1 = b` has `0` non-negative integer solutions whenever
`b` is odd. -/
theorem linearDenumerant_unitThenTwoCoeffs_one_of_odd {b : ℕ} (hb : Odd b) :
    Nat.linearDenumerant (unitThenTwoCoeffs 1) (b : ℤ) = 0 := by
  have hb_mod : b % 2 = 1 := Nat.odd_iff.mp hb
  have hset : Nat.linearDenumerantSet (unitThenTwoCoeffs 1) (b : ℤ) = ∅ := by
    ext x; rw [mem_linearDenumerantSet_unitThenTwoCoeffs_succ_iff 0 b x]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Set.mem_empty_iff_false, iff_false]
    omega
  rw [Nat.linearDenumerant_def, hset, Set.ncard_empty]

/-! ### Non-degenerate intended-domain benchmarks -/

private lemma sum_Icc_one_three {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ i ∈ Finset.Icc 1 3, f i = f 1 + (f 2 + f 3) := by
  rw [show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]

/-- Non-degenerate three-variable benchmark on `a = ![2, 3, 5]` (`M = 30`), verifying joint
positivity and period hypotheses together with explicit evaluations of all three residue-slice
counts at residue `r = 7`, the equation denumerants `P(37) = 29` and `P(67) = 86`, and the
inequality denumerant `Q(7) = 10`. -/
theorem samsonadze_witness_two_three_five :
    1 ≤ 3 ∧
      (∀ j : Fin 3, 0 < (![2, 3, 5] : Fin 3 → ℕ) j) ∧
      Finset.univ.lcm (![2, 3, 5] : Fin 3 → ℕ) = 30 ∧
      residueSliceCount 30 (![2, 3, 5] : Fin 3 → ℕ) 7 1 = 2 ∧
      residueSliceCount 30 (![2, 3, 5] : Fin 3 → ℕ) 7 2 = 23 ∧
      residueSliceCount 30 (![2, 3, 5] : Fin 3 → ℕ) 7 3 = 5 ∧
      Nat.linearDenumerant (![2, 3, 5] : Fin 3 → ℕ) 37 = 29 ∧
      Nat.linearDenumerant (![2, 3, 5] : Fin 3 → ℕ) 67 = 86 ∧
      ineqDenumerant (![2, 3, 5] : Fin 3 → ℕ) 7 = 10 := by
  let a : Fin 3 → ℕ := ![2, 3, 5]
  have ha : ∀ j : Fin 3, 0 < a j := Fin.forall_fin_succ.mpr
    ⟨by decide, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩⟩
  have hlcm : Finset.univ.lcm a = 30 := by decide
  have hgcd : Finset.univ.gcd a = 1 := by decide
  have hdvd : ∀ j : Fin 3, a j ∣ 30 := fun j ↦ hlcm ▸ Finset.dvd_lcm (Finset.mem_univ j)
  have hsum_a : ∑ j : Fin 3, a j = 10 := by decide
  have hP7 : Nat.linearDenumerant a 7 = 2 := by
    rw [Nat.linearDenumerant_eq_card_filter ha (by decide)]; decide
  have hP13 : Nat.linearDenumerant a 13 = 5 := by
    rw [Nat.linearDenumerant_eq_card_filter ha (by decide)]; decide
  have hl1 : residueSliceCount 30 a 7 1 = 2 := by
    rw [residueSliceCount_one_eq_linearDenumerant ha hdvd (by decide)]; exact hP7
  have hl3 : residueSliceCount 30 a 7 3 = 5 := by
    rw [residueSliceCount_succ (k := 2)]
    change Nat.boundedDenumerant a (fun j ↦ 30 / a j) ((67 : ℕ) : ℤ) = 5
    have hsym := boundedDenumerant_div_symm (M := 30) (by decide) ha hdvd
      (c := 13) (by rw [hsum_a]; decide)
    rw [hsum_a] at hsym
    change Nat.boundedDenumerant a (fun j ↦ 30 / a j) ((67 : ℕ) : ℤ) =
      Nat.boundedDenumerant a (fun j ↦ 30 / a j) ((13 : ℕ) : ℤ) at hsym
    rw [hsym, boundedDenumerant_div_eq_linearDenumerant_of_lt ha hdvd (by decide)]; exact hP13
  have hl2 : residueSliceCount 30 a 7 2 = 23 := by
    have hsum_slices := sum_Icc_residueSliceCount_lcm_eq (by decide) ha hgcd
      (r := 7) (by rw [hlcm]; decide)
    have hprod_a : ∏ j : Fin 3, a j = 30 := by decide
    rw [hlcm, hprod_a, sum_Icc_one_three, hl1, hl3] at hsum_slices; omega
  have hrc1 : risingCoeff 1 2 = 1 := by
    have h := risingCoeff_natCast_add_one_eq_choose 0 2; norm_num at h ⊢; exact h
  have hrc2 : risingCoeff 2 2 = 3 := by
    have h := risingCoeff_natCast_add_one_eq_choose 1 2; norm_num at h ⊢; exact h
  have hrc3 : risingCoeff 3 2 = 6 := by
    have h := risingCoeff_natCast_add_one_eq_choose 2 2; norm_num at h ⊢; exact h
  have hrc0 : risingCoeff 0 2 = 0 := risingCoeff_of_le_zero le_rfl 2
  have hP37 : Nat.linearDenumerant a 37 = 29 := by
    have hf := linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd (by decide) ha
      (M := 30) (by decide) hdvd 37
    rw [show 37 % 30 = 7 by decide, show 37 / 30 = 1 by decide, sum_Icc_one_three, hl1, hl2, hl3]
      at hf
    norm_num [hrc0, hrc1, hrc2] at hf; exact_mod_cast hf
  have hP67 : Nat.linearDenumerant a 67 = 86 := by
    have hf := linearDenumerant_eq_sum_Icc_residueSliceCount_of_dvd (by decide) ha
      (M := 30) (by decide) hdvd 67
    rw [show 67 % 30 = 7 by decide, show 67 / 30 = 2 by decide, sum_Icc_one_three, hl1, hl2, hl3]
      at hf
    norm_num [hrc1, hrc2, hrc3] at hf; exact_mod_cast hf
  have hQ7 : ineqDenumerant a 7 = 10 := by
    rw [ineqDenumerant_eq_card_filter ha 7]; decide
  exact ⟨by decide, ha, hlcm, hl1, hl2, hl3, hP37, hP67, hQ7⟩

/-- Non-degenerate four-variable benchmark on `unitThenTwoCoeffs 4 = ![1, 1, 1, 2]`, verifying
`Finset.univ.lcm (unitThenTwoCoeffs 4) = 2`, `P(4) = 22` (even `b = 4`), and `P(3) = 13`
(odd `b = 3`) via the parity formulae. -/
theorem unitThenTwoCoeffs_four_witness :
    unitThenTwoCoeffs 4 = ![1, 1, 1, 2] ∧
      Finset.univ.lcm (unitThenTwoCoeffs 4) = 2 ∧
      Nat.linearDenumerant (unitThenTwoCoeffs 4) 4 = 22 ∧
      Nat.linearDenumerant (unitThenTwoCoeffs 4) 3 = 13 := by
  have hvec : unitThenTwoCoeffs 4 = ![1, 1, 1, 2] := by ext i; fin_cases i <;> decide
  have hlcm : Finset.univ.lcm (unitThenTwoCoeffs 4) = 2 := lcm_unitThenTwoCoeffs (by decide)
  have hsum2 (f : ℕ → ℚ) : ∑ k ∈ Finset.Iic 1, f k = f 0 + f 1 := by
    rw [show (Finset.Iic 1 : Finset ℕ) = {0, 1} by decide]
    simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton]
  have hrc1 : risingCoeff 1 3 = 1 := by
    have h := risingCoeff_natCast_add_one_eq_choose 0 3; norm_num at h ⊢; exact h
  have hrc2 : risingCoeff 2 3 = 4 := by
    have h := risingCoeff_natCast_add_one_eq_choose 1 3; norm_num at h ⊢; exact h
  have hrc3 : risingCoeff 3 3 = 10 := by
    have h := risingCoeff_natCast_add_one_eq_choose 2 3; norm_num at h ⊢; exact h
  have hP4 : Nat.linearDenumerant (unitThenTwoCoeffs 4) 4 = 22 := by
    have hev := linearDenumerant_unitThenTwoCoeffs_of_even (n := 4) (by decide) (b := 4) (by decide)
    change (Nat.linearDenumerant (unitThenTwoCoeffs 4) 4 : ℚ) =
      ∑ k ∈ Finset.Iic 1, ((3 : ℕ).choose (2 * k) : ℚ) * risingCoeff (2 - (k : ℚ) + 1) 3 at hev
    rw [hsum2] at hev; norm_num [hrc2, hrc3] at hev; exact_mod_cast hev
  have hP3 : Nat.linearDenumerant (unitThenTwoCoeffs 4) 3 = 13 := by
    have hodd := linearDenumerant_unitThenTwoCoeffs_of_odd (n := 4) (by decide) (b := 3) (by decide)
    change (Nat.linearDenumerant (unitThenTwoCoeffs 4) 3 : ℚ) =
      ∑ k ∈ Finset.Iic 1, ((3 : ℕ).choose (2 * k + 1) : ℚ) * risingCoeff (1 - (k : ℚ) + 1) 3 at hodd
    rw [hsum2] at hodd; norm_num [hrc1, hrc2] at hodd; exact_mod_cast hodd
  exact ⟨hvec, hlcm, hP4, hP3⟩

end Papers.arxiv_2310_17382
