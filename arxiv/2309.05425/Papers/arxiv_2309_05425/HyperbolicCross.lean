module

public import Papers.arxiv_2309_05425.DiscreteEstimates

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.MeanInequalities

/-!
# Hyperbolic Cross Domains, Cardinality Bounds, and Sequence Inequalities

This module establishes the discrete hyperbolic cross domains, fiber decompositions, upper and
lower cardinality estimates, and finite/infinite Hölder and `\ell^p` sequence inequalities
underlying the Fourier–Legendre truncation analysis of Y. V. Semenova and S. G. Solodky
(`arXiv:2309.05425v1`, Sections 2–5).

## Main declarations

- **Hyperbolic cross domains**:
  `hyperbolicCross`, `hyperbolicCross_def`, `mem_hyperbolicCross_iff`,
  `mul_rpow_le_iff_mul_underlineNat_rpow_le`, `mem_hyperbolicCross_iff_of_one_le`,
  `mem_hyperbolicCross_iff_div_underlineNat`, `fst_ge_of_mem_hyperbolicCross`,
  `fst_le_of_mem_hyperbolicCross`, `snd_le_rpow_of_mem_hyperbolicCross`,
  `hyperbolicCross_empty_of_lt`, `sum_hyperbolicCross_eq_sum_fst`,
  `sum_hyperbolicCross_eq_sum_snd`, `card_hyperbolicCross_eq_sum_snd`,
  `hyperbolicCrossY`, `hyperbolicCrossY_def`, `mem_hyperbolicCrossY_iff`,
  `hyperbolicCrossY_eq_map_swap`, `card_hyperbolicCrossY`, `mem_hyperbolicCrossY_iff_swap`,
  `hyperbolicCrossY_empty_of_lt`, `sum_hyperbolicCrossY_eq_sum_swap`.
- **Cardinality bounds (`\Gamma_{n,\gamma}` and `\Gamma_{n,\gamma}^{(0,r)}`)**:
  `card_hyperbolicCross_le_of_one_lt`, `le_card_hyperbolicCross`, `card_hyperbolicCross_one_le`,
  `quarter_mul_log_le_card_hyperbolicCross_one`, `le_card_hyperbolicCross_one`,
  `card_hyperbolicCrossY_le_of_one_lt`, `le_card_hyperbolicCrossY`,
  `card_hyperbolicCrossY_one_le`, `le_card_hyperbolicCrossY_one`.
- **Hölder and `\ell^p` sequence inequalities**:
  `sum_mul_le_sum_mul_of_le`, `sum_mul_le_rpow_mul_rpow`, `sum_mul_le_lp_mul_lq`,
  `sum_Icc_mul_rpow_le_of_lp`, `tsum_mul_le_tsum_mul_const`, `tsum_mul_le_tsum_rpow_mul`,
  `tsum_rpow_le_rpow_tsum`.

## Source correspondence

- **Section 3 (`\Gamma_{n,\gamma}`, Corollaries 3.5 and 3.7)**:
  `hyperbolicCross`, `card_hyperbolicCross_le_of_one_lt`, `le_card_hyperbolicCross`,
  `card_hyperbolicCross_one_le`, `le_card_hyperbolicCross_one`.
- **Section 4 (Corollary 4.4)**: uniform-metric sample-complexity bounds via the
  same `card_hyperbolicCross_*` estimates.
- **Section 5 (`\Gamma_{n,\gamma}^{(0,r)}`, Theorems 5.2, 5.4–5.8)**:
  `hyperbolicCrossY`, `card_hyperbolicCrossY`, and the `card_hyperbolicCrossY_*` bounds.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### Hyperbolic cross domains -/

/-- Hyperbolic cross index domain `\Gamma_{n,\gamma}` for recovering `(r, 0)`-derivatives. -/
def hyperbolicCross (r n : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc r n ×ˢ Finset.Icc 0 n).filter fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ (n : ℝ)

/-- Definitional equation for `hyperbolicCross`. -/
theorem hyperbolicCross_def (r n : ℕ) (γ : ℝ) :
    hyperbolicCross r n γ =
      (Finset.Icc r n ×ˢ Finset.Icc 0 n).filter fun p ↦ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ (n : ℝ) :=
  rfl

@[simp]
theorem mem_hyperbolicCross_iff (r n : ℕ) (γ : ℝ) (p : ℕ × ℕ) :
    p ∈ hyperbolicCross r n γ ↔
      r ≤ p.1 ∧ p.1 ≤ n ∧ p.2 ≤ n ∧ (p.1 : ℝ) * (p.2 : ℝ) ^ γ ≤ (n : ℝ) := by
  simp [hyperbolicCross, Finset.mem_Icc, Finset.mem_product, and_assoc]

/-- For `k ≤ n` and `0 < γ`, the hyperbolic cross inequality `(k : ℝ) * (j : ℝ) ^ γ ≤ n` is
equivalent to `(k : ℝ) * underlineNat j ^ γ ≤ n`. -/
theorem mul_rpow_le_iff_mul_underlineNat_rpow_le {k j n : ℕ} (hk : k ≤ n)
    {γ : ℝ} (hγ : 0 < γ) :
    (k : ℝ) * (j : ℝ) ^ γ ≤ (n : ℝ) ↔ (k : ℝ) * underlineNat j ^ γ ≤ (n : ℝ) := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, Real.zero_rpow hγ.ne', mul_zero, underlineNat_zero, Real.one_rpow,
      mul_one, Nat.cast_nonneg, true_iff]
    exact_mod_cast hk
  | succ j => rw [underlineNat_succ, Nat.cast_add, Nat.cast_one]

/-- Unbounded coordinate characterization of `(k, j) ∈ hyperbolicCross r n γ` for `1 ≤ r` and
`1 ≤ γ`. -/
theorem mem_hyperbolicCross_iff_of_one_le {r n : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ)
    (k j : ℕ) :
    (k, j) ∈ hyperbolicCross r n γ ↔
      r ≤ k ∧ k ≤ n ∧ (k : ℝ) * (j : ℝ) ^ γ ≤ (n : ℝ) := by
  rw [mem_hyperbolicCross_iff]
  refine ⟨fun ⟨hrk, hkn, _, hmul⟩ ↦ ⟨hrk, hkn, hmul⟩, fun ⟨hrk, hkn, hmul⟩ ↦ ⟨hrk, hkn, ?_, hmul⟩⟩
  cases j with
  | zero => exact Nat.zero_le n
  | succ j =>
    have hj1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hr.trans hrk
    have hjk : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) * ((j + 1 : ℕ) : ℝ) ^ γ := by
      calc ((j + 1 : ℕ) : ℝ) = 1 * ((j + 1 : ℕ) : ℝ) ^ (1 : ℝ) := by simp
        _ ≤ (k : ℝ) * ((j + 1 : ℕ) : ℝ) ^ γ := by gcongr
    exact_mod_cast hjk.trans hmul

/-- Division characterization `(k, j) ∈ hyperbolicCross r n γ ↔ r ≤ k ∧ k ≤ n / underlineNat j ^ γ`
for `1 ≤ r` and `1 ≤ γ`. -/
theorem mem_hyperbolicCross_iff_div_underlineNat {r n : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ)
    (k j : ℕ) :
    (k, j) ∈ hyperbolicCross r n γ ↔
      r ≤ k ∧ (k : ℝ) ≤ (n : ℝ) / underlineNat j ^ γ := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have hu : 1 ≤ underlineNat j ^ γ := one_le_underlineNat_rpow j hγpos.le
  have hupos : 0 < underlineNat j ^ γ := underlineNat_rpow_pos j γ
  rw [mem_hyperbolicCross_iff_of_one_le hr hγ]
  constructor
  · rintro ⟨hrk, hkn, hmul⟩
    exact ⟨hrk, (le_div_iff₀ hupos).2 ((mul_rpow_le_iff_mul_underlineNat_rpow_le hkn hγpos).1 hmul)⟩
  · rintro ⟨hrk, hdiv⟩
    have hmul' : (k : ℝ) * underlineNat j ^ γ ≤ (n : ℝ) := (le_div_iff₀ hupos).1 hdiv
    have hk_le : (k : ℝ) ≤ (n : ℝ) := by
      calc (k : ℝ) = (k : ℝ) * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) * underlineNat j ^ γ := by gcongr
        _ ≤ (n : ℝ) := hmul'
    have hkn : k ≤ n := by exact_mod_cast hk_le
    exact ⟨hrk, hkn, (mul_rpow_le_iff_mul_underlineNat_rpow_le hkn hγpos).2 hmul'⟩

/-- First-coordinate lower bound for members of `hyperbolicCross`. -/
theorem fst_ge_of_mem_hyperbolicCross {r n : ℕ} {γ : ℝ} {p : ℕ × ℕ}
    (h : p ∈ hyperbolicCross r n γ) : r ≤ p.1 :=
  (mem_hyperbolicCross_iff r n γ p).1 h |>.1

/-- First-coordinate upper bound for members of `hyperbolicCross`. -/
theorem fst_le_of_mem_hyperbolicCross {r n : ℕ} {γ : ℝ} {p : ℕ × ℕ}
    (h : p ∈ hyperbolicCross r n γ) : p.1 ≤ n :=
  (mem_hyperbolicCross_iff r n γ p).1 h |>.2.1

/-- Second-coordinate upper bound `(j : ℝ) ≤ ((n : ℝ) / r) ^ (1 / γ)` for `1 ≤ r` and `0 < γ`. -/
theorem snd_le_rpow_of_mem_hyperbolicCross {r n : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 0 < γ)
    {k j : ℕ} (h : (k, j) ∈ hyperbolicCross r n γ) :
    (j : ℝ) ≤ ((n : ℝ) / (r : ℝ)) ^ (1 / γ) := by
  rcases (mem_hyperbolicCross_iff r n γ (k, j)).1 h with ⟨hrk, _, _, hmul⟩
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hjrpow : (j : ℝ) ^ γ ≤ (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrpos]
    calc (j : ℝ) ^ γ * (r : ℝ) = (r : ℝ) * (j : ℝ) ^ γ := mul_comm _ _
      _ ≤ (k : ℝ) * (j : ℝ) ^ γ := by gcongr
      _ ≤ (n : ℝ) := hmul
  calc (j : ℝ) = ((j : ℝ) ^ γ) ^ (1 / γ) := by
        rw [← Real.rpow_mul (Nat.cast_nonneg j), mul_one_div_cancel hγ.ne', Real.rpow_one]
    _ ≤ ((n : ℝ) / (r : ℝ)) ^ (1 / γ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg j) γ) hjrpow (one_div_nonneg.mpr hγ.le)

@[simp]
theorem hyperbolicCross_empty_of_lt {r n : ℕ} (hrn : n < r) (γ : ℝ) :
    hyperbolicCross r n γ = ∅ := by
  ext p
  simp only [mem_hyperbolicCross_iff, Finset.notMem_empty, iff_false, not_and]
  omega

/-- Fiber decomposition of a sum over `hyperbolicCross r n γ` by its first coordinate `k`. -/
theorem sum_hyperbolicCross_eq_sum_fst {β : Type*} [AddCommMonoid β] {r n : ℕ} (hr : 1 ≤ r)
    {γ : ℝ} (hγ : 1 ≤ γ) (f : ℕ × ℕ → β) :
    ∑ p ∈ hyperbolicCross r n γ, f p =
      ∑ k ∈ Finset.Icc r n, ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊, f (k, j) := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  rw [hyperbolicCross, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hrk : r ≤ k := (Finset.mem_Icc.1 hk).1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hr.trans hrk
  have hmul_of_le : ∀ {j : ℕ},
      j ≤ ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊ → (k : ℝ) * (j : ℝ) ^ γ ≤ (n : ℝ) := by
    intro j hjfl
    have hjr : (j : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ (1 / γ) :=
      (Nat.le_floor_iff (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hkpos.le) _)).1 hjfl
    rw [← le_div_iff₀' hkpos]
    calc (j : ℝ) ^ γ ≤ (((n : ℝ) / (k : ℝ)) ^ (1 / γ)) ^ γ :=
          Real.rpow_le_rpow (Nat.cast_nonneg j) hjr hγpos.le
      _ = (n : ℝ) / (k : ℝ) := by
          rw [← Real.rpow_mul (div_nonneg (Nat.cast_nonneg n) hkpos.le),
            one_div_mul_cancel hγpos.ne', Real.rpow_one]
  have hsub : Finset.Icc 0 ⌊((n : ℝ) / (k : ℝ)) ^ (1 / γ)⌋₊ ⊆ Finset.Icc 0 n := by
    intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    have hmem : (k, j) ∈ hyperbolicCross r n γ :=
      (mem_hyperbolicCross_iff_of_one_le hr hγ k j).2
        ⟨hrk, (Finset.mem_Icc.1 hk).2, hmul_of_le hj.2⟩
    exact ⟨hj.1, (mem_hyperbolicCross_iff r n γ (k, j)).1 hmem |>.2.2.1⟩
  rw [← Finset.sum_filter]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hj0, _⟩, hmul⟩
    refine ⟨hj0, (Nat.le_floor_iff (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hkpos.le)
      _)).2 ?_⟩
    calc (j : ℝ) = ((j : ℝ) ^ γ) ^ (1 / γ) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg j), mul_one_div_cancel hγpos.ne', Real.rpow_one]
      _ ≤ ((n : ℝ) / (k : ℝ)) ^ (1 / γ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg j) γ)
            ((le_div_iff₀' hkpos).2 hmul) (one_div_nonneg.mpr hγpos.le)
  · intro hj
    exact ⟨Finset.mem_Icc.1 (hsub (Finset.mem_Icc.2 hj)), hmul_of_le hj.2⟩

/-- Fiber decomposition of a sum over `hyperbolicCross r n γ` by its second coordinate `j`. -/
theorem sum_hyperbolicCross_eq_sum_snd {β : Type*} [AddCommMonoid β] {r n : ℕ} (hr : 1 ≤ r)
    {γ : ℝ} (hγ : 1 ≤ γ) (f : ℕ × ℕ → β) :
    ∑ p ∈ hyperbolicCross r n γ, f p =
      ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊,
        ∑ k ∈ Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊, f (k, j) := by
  have hγpos : 0 < γ := zero_lt_one.trans_le hγ
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  let M := ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊
  let fib : ℕ → Finset ℕ := fun j ↦ Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊
  have hmem : ∀ p : ℕ × ℕ, p ∈ hyperbolicCross r n γ ↔ p.2 ∈ Finset.Icc 0 M ∧ p.1 ∈ fib p.2 := by
    rintro ⟨k, j⟩
    simp only [Finset.mem_Icc, Nat.zero_le, true_and, M, fib]
    rw [mem_hyperbolicCross_iff_div_underlineNat hr hγ k j]
    constructor
    · rintro ⟨hrk, hkdiv⟩
      have hmem0 : (k, j) ∈ hyperbolicCross r n γ :=
        (mem_hyperbolicCross_iff_div_underlineNat hr hγ k j).2 ⟨hrk, hkdiv⟩
      have hjr := snd_le_rpow_of_mem_hyperbolicCross hr hγpos hmem0
      refine ⟨(Nat.le_floor_iff (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg n) hrpos.le)
        _)).2 hjr, hrk, ?_⟩
      exact (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg n)
        (underlineNat_rpow_nonneg j γ))).2 hkdiv
    · rintro ⟨_, hrk, hkfl⟩
      exact ⟨hrk, (Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg n)
        (underlineNat_rpow_nonneg j γ))).1 hkfl⟩
  have heq : hyperbolicCross r n γ = ((Finset.Icc 0 M).sigma fib).map
      ⟨fun x ↦ (x.2, x.1), fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl⟩ := by
    ext ⟨k, j⟩
    rw [hmem (k, j), Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨j, k⟩, Finset.mem_sigma.2 h, rfl⟩,
      fun ⟨⟨_, _⟩, hjk', hEq⟩ ↦ by cases hEq; exact Finset.mem_sigma.1 hjk'⟩
  rw [heq, Finset.sum_map, Finset.sum_sigma]
  rfl

/-- Cardinality of `hyperbolicCross r n γ` expressed via `j`-fibers. -/
theorem card_hyperbolicCross_eq_sum_snd {r n : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 ≤ γ) :
    (hyperbolicCross r n γ).card =
      ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊,
        (Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊).card := by
  simpa using sum_hyperbolicCross_eq_sum_snd hr hγ (fun _ ↦ (1 : ℕ))

/-- Reflected hyperbolic cross `\Gamma_{n,\gamma}^{(0,r)}` for recovering `(0, r)`-derivatives. -/
def hyperbolicCrossY (r n : ℕ) (γ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 n ×ˢ Finset.Icc r n).filter fun p ↦ (p.1 : ℝ) ^ γ * (p.2 : ℝ) ≤ (n : ℝ)

/-- Definitional equation for `hyperbolicCrossY`. -/
theorem hyperbolicCrossY_def (r n : ℕ) (γ : ℝ) :
    hyperbolicCrossY r n γ =
      (Finset.Icc 0 n ×ˢ Finset.Icc r n).filter fun p ↦ (p.1 : ℝ) ^ γ * (p.2 : ℝ) ≤ (n : ℝ) :=
  rfl

@[simp]
theorem mem_hyperbolicCrossY_iff (r n : ℕ) (γ : ℝ) (p : ℕ × ℕ) :
    p ∈ hyperbolicCrossY r n γ ↔
      p.1 ≤ n ∧ r ≤ p.2 ∧ p.2 ≤ n ∧ (p.1 : ℝ) ^ γ * (p.2 : ℝ) ≤ (n : ℝ) := by
  simp [hyperbolicCrossY, Finset.mem_Icc, Finset.mem_product, and_assoc]

/-- Coordinate swap equivalence between `hyperbolicCross` and `hyperbolicCrossY`. -/
theorem hyperbolicCrossY_eq_map_swap (r n : ℕ) (γ : ℝ) :
    hyperbolicCrossY r n γ =
      (hyperbolicCross r n γ).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext ⟨k, j⟩
  rw [Finset.mem_map_equiv, mem_hyperbolicCrossY_iff]
  simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    mem_hyperbolicCross_iff, mul_comm]
  tauto

@[simp]
theorem card_hyperbolicCrossY (r n : ℕ) (γ : ℝ) :
    (hyperbolicCrossY r n γ).card = (hyperbolicCross r n γ).card := by
  rw [hyperbolicCrossY_eq_map_swap, Finset.card_map]

/-- Membership in `hyperbolicCrossY` via coordinate swap. -/
theorem mem_hyperbolicCrossY_iff_swap (r n : ℕ) (γ : ℝ) (p : ℕ × ℕ) :
    p ∈ hyperbolicCrossY r n γ ↔ p.swap ∈ hyperbolicCross r n γ := by
  rw [mem_hyperbolicCrossY_iff, mem_hyperbolicCross_iff]
  simp only [Prod.fst_swap, Prod.snd_swap, mul_comm]
  tauto

@[simp]
theorem hyperbolicCrossY_empty_of_lt {r n : ℕ} (hrn : n < r) (γ : ℝ) :
    hyperbolicCrossY r n γ = ∅ := by
  rw [hyperbolicCrossY_eq_map_swap, hyperbolicCross_empty_of_lt hrn, Finset.map_empty]

/-- Expressing a sum over `hyperbolicCrossY` as a swapped sum over `hyperbolicCross`. -/
theorem sum_hyperbolicCrossY_eq_sum_swap {β : Type*} [AddCommMonoid β] (r n : ℕ) (γ : ℝ)
    (f : ℕ × ℕ → β) :
    ∑ p ∈ hyperbolicCrossY r n γ, f p = ∑ p ∈ hyperbolicCross r n γ, f p.swap := by
  rw [hyperbolicCrossY_eq_map_swap, Finset.sum_map]; rfl

/-! ### Cardinality bounds for `hyperbolicCross` and `hyperbolicCrossY` -/

/-- Upper cardinality bound on `\Gamma_{n,\gamma}` for `1 < γ`:
`card(\Gamma_{n,\gamma}) ≤ (1 + γ / (γ - 1)) * n`. -/
theorem card_hyperbolicCross_le_of_one_lt {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 < γ) (n : ℕ) :
    ((hyperbolicCross r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) := by
  rw [card_hyperbolicCross_eq_sum_snd hr hγ.le, Nat.cast_sum]
  let M := ⌊((n : ℝ) / (r : ℝ)) ^ (1 / γ)⌋₊
  calc ∑ j ∈ Finset.Icc 0 M, ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊).card : ℝ)
      ≤ ∑ j ∈ Finset.Icc 0 M, (n : ℝ) * underlineNat j ^ (-γ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hcard : (Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊).card ≤
            ⌊(n : ℝ) / underlineNat j ^ γ⌋₊ := by rw [Nat.card_Icc]; omega
        calc ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ γ⌋₊).card : ℝ)
            ≤ (⌊(n : ℝ) / underlineNat j ^ γ⌋₊ : ℝ) := by exact_mod_cast hcard
          _ ≤ (n : ℝ) / underlineNat j ^ γ :=
              Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (underlineNat_rpow_nonneg j γ))
          _ = (n : ℝ) * underlineNat j ^ (-γ) := by
              rw [Real.rpow_neg (underlineNat_pos j).le, div_eq_mul_inv]
    _ = (n : ℝ) * ∑ j ∈ Finset.Icc 0 M, underlineNat j ^ (-γ) := by rw [← Finset.mul_sum]
    _ ≤ (n : ℝ) * (1 + γ / (γ - 1)) := by gcongr; exact sum_Icc_underlineNat_rpow_neg_le hγ M
    _ = (1 + γ / (γ - 1)) * (n : ℝ) := mul_comm _ _

/-- Lower cardinality bound on `\Gamma_{n,\gamma}` when `2 * r ≤ n`:
`n / 2 ≤ card(\Gamma_{n,\gamma})`. -/
theorem le_card_hyperbolicCross {r n : ℕ} (γ : ℝ) (hn : 2 * r ≤ n) :
    (n : ℝ) / 2 ≤ ((hyperbolicCross r n γ).card : ℝ) := by
  let emb : ℕ ↪ ℕ × ℕ := ⟨fun k ↦ (k, 0), fun a b h ↦ by cases h; rfl⟩
  have hsub : (Finset.Icc r n).map emb ⊆ hyperbolicCross r n γ := by
    intro p hp
    rcases Finset.mem_map.1 hp with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    change (k, 0) ∈ hyperbolicCross r n γ
    rw [mem_hyperbolicCross_iff]
    refine ⟨hk.1, hk.2, Nat.zero_le n, ?_⟩
    have h0 : (0 : ℝ) ^ γ ≤ 1 := by
      by_cases hγ : γ = 0 <;> [simp [hγ]; simp [Real.zero_rpow hγ]]
    dsimp only
    rw [Nat.cast_zero]
    calc (k : ℝ) * (0 : ℝ) ^ γ ≤ (k : ℝ) * 1 := by gcongr
      _ = (k : ℝ) := mul_one _
      _ ≤ (n : ℝ) := by exact_mod_cast hk.2
  have hcard : (Finset.Icc r n).card ≤ (hyperbolicCross r n γ).card := by
    simpa [Finset.card_map] using Finset.card_le_card hsub
  have hrn : r ≤ n := by omega
  have hIcc : (n : ℝ) / 2 ≤ ((Finset.Icc r n).card : ℝ) := by
    rw [Nat.card_Icc]
    have h2r : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n + 1 - r : ℕ) : ℝ) = (n : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega : r ≤ n + 1), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    linarith
  exact hIcc.trans (by exact_mod_cast hcard)

/-- Upper cardinality bound on `\Gamma_{n,1}` for `1 ≤ r` and `2 ≤ n`:
`card(\Gamma_{n,1}) ≤ 4 * n * log n`. -/
theorem card_hyperbolicCross_one_le {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    ((hyperbolicCross r n 1).card : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  rw [card_hyperbolicCross_eq_sum_snd hr le_rfl, Nat.cast_sum]
  let M := ⌊((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ))⌋₊
  have hM_le : M ≤ n := by
    have hfl : ((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ)) ≤ (n : ℝ) := by
      simp only [div_one, Real.rpow_one]
      exact div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hr)
    exact_mod_cast (Nat.floor_le (by positivity)).trans hfl
  have hcard_bound : ∀ j : ℕ,
      ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) ≤
        (n : ℝ) / underlineNat j := by
    intro j
    rw [Real.rpow_one]
    have hcard : (Finset.Icc r ⌊(n : ℝ) / underlineNat j⌋₊).card ≤
        ⌊(n : ℝ) / underlineNat j⌋₊ := by rw [Nat.card_Icc]; omega
    exact (Nat.cast_le.2 hcard).trans
      (Nat.floor_le (div_nonneg (Nat.cast_nonneg n) (underlineNat_pos j).le))
  have hsum_le :
      ∑ j ∈ Finset.Icc 0 M,
        ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) ≤
      (n : ℝ) * (1 + (harmonic n : ℝ)) := by
    calc ∑ j ∈ Finset.Icc 0 M,
          ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ)
        ≤ ∑ j ∈ Finset.Icc 0 M, (n : ℝ) / underlineNat j :=
          Finset.sum_le_sum fun j _ ↦ hcard_bound j
      _ ≤ ∑ j ∈ Finset.Icc 0 n, (n : ℝ) / underlineNat j :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hM_le)
            fun _ _ _ ↦ div_nonneg (Nat.cast_nonneg n) (underlineNat_pos _).le
      _ = (n : ℝ) * ∑ j ∈ Finset.Icc 0 n, (underlineNat j)⁻¹ := by
          simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
      _ = (n : ℝ) * (1 + (harmonic n : ℝ)) := by
          congr 1
          rw [← Finset.insert_Icc_succ_left_eq_Icc (Nat.zero_le n),
            Finset.sum_insert (by simp), underlineNat_zero, inv_one,
            Order.succ_eq_add_one, zero_add]
          congr 1
          rw [harmonic_eq_sum_Icc, Rat.cast_sum]
          exact Finset.sum_congr rfl fun j hj ↦ by
            rw [underlineNat_eq_of_one_le (Finset.mem_Icc.1 hj).1, Rat.cast_inv, Rat.cast_natCast]
  have hharm : (harmonic n : ℝ) ≤ 1 + Real.log (n : ℝ) := harmonic_le_one_add_log n
  have hlog2 : 2 ≤ 3 * Real.log (n : ℝ) := by
    have hlog_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    linarith [Real.log_two_gt_d9]
  calc ∑ j ∈ Finset.Icc 0 M,
        ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ)
      ≤ (n : ℝ) * (1 + (harmonic n : ℝ)) := hsum_le
    _ ≤ (n : ℝ) * (4 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
    _ = 4 * (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Explicit lower cardinality bound on `\Gamma_{n,1}` for `1 ≤ r` and `4 * r ^ 2 ≤ n`:
`(1 / 4) * n * log n ≤ card(\Gamma_{n,1})`. -/
theorem quarter_mul_log_le_card_hyperbolicCross_one {r n : ℕ} (hr : 1 ≤ r) (hn : 4 * r ^ 2 ≤ n) :
    (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n 1).card : ℝ) := by
  rw [card_hyperbolicCross_eq_sum_snd hr le_rfl, Nat.cast_sum]
  let M := n / (2 * r)
  have h4r2 : 4 * r ≤ 4 * r ^ 2 := by nlinarith
  have h2rn : 2 * r ≤ n := by omega
  have hMr : M ≤ ⌊((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ))⌋₊ := by
    simp only [div_one, Real.rpow_one]
    refine Nat.le_floor ?_
    have hMle : (M : ℝ) ≤ (n : ℝ) / (2 * (r : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (2 * r)
    exact hMle.trans (by gcongr; linarith)
  have hterm : ∀ j ∈ Finset.Icc 1 M,
      (n : ℝ) / (2 * (j : ℝ)) ≤
        ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj.1
    rw [Real.rpow_one, underlineNat_eq_of_one_le hj.1]
    have hjmul : 2 * r * j ≤ n := by
      have := (Nat.mul_le_mul_right (2 * r) hj.2).trans (Nat.div_mul_le_self n (2 * r))
      linarith
    have h2rj : 2 * r ≤ n / j := (Nat.le_div_iff_mul_le hj.1).2 hjmul
    have hdiv_lt : (n : ℝ) / (j : ℝ) < ((n / j : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hjpos]
      exact_mod_cast (Nat.add_one_mul (n / j) j ▸ Nat.lt_div_mul_add hj.1)
    have hfl_eq : ⌊(n : ℝ) / (j : ℝ)⌋₊ = n / j := by
      refine (Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg n) hjpos.le)).2 ⟨?_, hdiv_lt⟩
      rw [le_div_iff₀ hjpos]
      exact_mod_cast Nat.div_mul_le_self n j
    rw [hfl_eq, Nat.card_Icc]
    have hcast : ((n / j + 1 - r : ℕ) : ℝ) = ((n / j : ℕ) : ℝ) + 1 - (r : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hr_le : (r : ℝ) ≤ (n : ℝ) / (2 * (j : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast show r * (2 * j) ≤ n by nlinarith
    have hhalf : (n : ℝ) / (2 * (j : ℝ)) = (n : ℝ) / (j : ℝ) - (n : ℝ) / (2 * (j : ℝ)) := by ring
    linarith
  have hsum_sub :
      (n : ℝ) / 2 * (harmonic M : ℝ) ≤
        ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ))⌋₊,
          ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) := by
    calc (n : ℝ) / 2 * (harmonic M : ℝ)
        = ∑ j ∈ Finset.Icc 1 M, (n : ℝ) / (2 * (j : ℝ)) := by
          rw [harmonic_eq_sum_Icc, Rat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [Rat.cast_inv, Rat.cast_natCast]; ring
      _ ≤ ∑ j ∈ Finset.Icc 1 M,
            ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ))⌋₊,
            ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (Nat.zero_le 1) hMr)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hlog_M : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast show 0 < n by omega
    have hlt : (n : ℝ) / (2 * (r : ℝ)) < ((M + 1 : ℕ) : ℝ) := by
      rw [div_lt_iff₀ (by positivity)]
      exact_mod_cast (Nat.add_one_mul (n / (2 * r)) (2 * r) ▸
        Nat.lt_div_mul_add (by omega : 0 < 2 * r))
    have hsq : (n : ℝ) ≤ ((M + 1 : ℕ) : ℝ) ^ 2 := by
      have hnr : (4 : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hdiv2 : (n : ℝ) ≤ ((n : ℝ) / (2 * (r : ℝ))) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
      exact hdiv2.trans (pow_le_pow_left₀ (by positivity) hlt.le 2)
    have hlog_sq := Real.log_le_log hn_pos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_sq
    linarith
  have hharm_log : Real.log ((M + 1 : ℕ) : ℝ) ≤ (harmonic M : ℝ) := by
    simpa using log_add_one_le_harmonic M
  calc (1 / 4 : ℝ) * (n : ℝ) * Real.log (n : ℝ)
      = (n : ℝ) / 2 * ((1 / 2 : ℝ) * Real.log (n : ℝ)) := by ring
    _ ≤ (n : ℝ) / 2 * (harmonic M : ℝ) := by gcongr; exact hlog_M.trans hharm_log
    _ ≤ ∑ j ∈ Finset.Icc 0 ⌊((n : ℝ) / (r : ℝ)) ^ (1 / (1 : ℝ))⌋₊,
          ((Finset.Icc r ⌊(n : ℝ) / underlineNat j ^ (1 : ℝ)⌋₊).card : ℝ) := hsum_sub

/-- Lower cardinality bound on `\Gamma_{n,1}`: there exist `c > 0` and `n₀` such that
`c * n * log n ≤ card(\Gamma_{n,1})` for all `n ≥ n₀`. -/
theorem le_card_hyperbolicCross_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCross r n 1).card : ℝ) :=
  ⟨1 / 4, by norm_num, 4 * r ^ 2, fun _ hn ↦ quarter_mul_log_le_card_hyperbolicCross_one hr hn⟩

/-- Upper cardinality bound on `\Gamma_{n,\gamma}^{(0,r)}` for `1 < γ`. -/
theorem card_hyperbolicCrossY_le_of_one_lt {r : ℕ} (hr : 1 ≤ r) {γ : ℝ} (hγ : 1 < γ) (n : ℕ) :
    ((hyperbolicCrossY r n γ).card : ℝ) ≤ (1 + γ / (γ - 1)) * (n : ℝ) := by
  rw [card_hyperbolicCrossY]; exact card_hyperbolicCross_le_of_one_lt hr hγ n

/-- Lower cardinality bound on `\Gamma_{n,\gamma}^{(0,r)}` for `2 * r ≤ n`. -/
theorem le_card_hyperbolicCrossY {r n : ℕ} (γ : ℝ) (hn : 2 * r ≤ n) :
    (n : ℝ) / 2 ≤ ((hyperbolicCrossY r n γ).card : ℝ) := by
  rw [card_hyperbolicCrossY]; exact le_card_hyperbolicCross γ hn

/-- Upper cardinality bound on `\Gamma_{n,1}^{(0,r)}` for `1 ≤ r` and `2 ≤ n`. -/
theorem card_hyperbolicCrossY_one_le {r : ℕ} (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) :
    ((hyperbolicCrossY r n 1).card : ℝ) ≤ 4 * (n : ℝ) * Real.log (n : ℝ) := by
  rw [card_hyperbolicCrossY]; exact card_hyperbolicCross_one_le hr hn

/-- Lower cardinality bound on `\Gamma_{n,1}^{(0,r)}` for `1 ≤ r`. -/
theorem le_card_hyperbolicCrossY_one {r : ℕ} (hr : 1 ≤ r) :
    ∃ c > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      c * (n : ℝ) * Real.log (n : ℝ) ≤ ((hyperbolicCrossY r n 1).card : ℝ) := by
  simpa only [card_hyperbolicCrossY] using le_card_hyperbolicCross_one hr

/-! ### Hölder and `\ell^p` sequence inequalities -/

/-- `ℓ¹`–`ℓ^∞` pairing inequality over a `Finset`. -/
theorem sum_mul_le_sum_mul_of_le {ι : Type*} (S : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) {M : ℝ} (hb : ∀ i ∈ S, b i ≤ M) :
    ∑ i ∈ S, a i * b i ≤ (∑ i ∈ S, a i) * M := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hb i hi) (ha i hi)

/-- Finite Hölder inequality for `1 < s` with conjugate exponent `s / (s - 1)`. -/
theorem sum_mul_le_rpow_mul_rpow {ι : Type*} (S : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) {s : ℝ} (hs : 1 < s) :
    ∑ i ∈ S, a i * b i ≤
      (∑ i ∈ S, a i ^ s) ^ (1 / s) *
        (∑ i ∈ S, b i ^ (s / (s - 1))) ^ ((s - 1) / s) := by
  have hpq : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) hpq ha hb
  rwa [one_div_div] at h

/-- Unified finite Hölder inequality over `S : Finset ι` for any extended exponent
`p : ℝ≥0∞` with `1 ≤ p`. -/
theorem sum_mul_le_lp_mul_lq {ι : Type*} (S : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∑ i ∈ S, a i * b i ≤
      (if p = ⊤ then (if hS : S.Nonempty then S.sup' hS a else 0)
       else (∑ i ∈ S, a i ^ p.toReal) ^ invExponent p) *
      (if p = 1 then (if hS : S.Nonempty then S.sup' hS b else 0)
       else (∑ i ∈ S, b i ^ (ENNReal.conjExponent p).toReal) ^
         invExponent (ENNReal.conjExponent p)) := by
  by_cases hS : S.Nonempty
  · by_cases htop : p = ⊤
    · subst htop
      have hne : (⊤ : ℝ≥0∞) ≠ 1 := by simp
      have hconj : ENNReal.conjExponent ⊤ = 1 := by simp [ENNReal.conjExponent]
      simp only [↓reduceIte, hS, ↓reduceDIte, hne, hconj, ENNReal.toReal_one, Real.rpow_one,
        invExponent_one, Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (Finset.le_sup' a hi) (hb i hi)
    · by_cases hp1 : p = 1
      · subst hp1
        simp only [htop, ↓reduceIte, ENNReal.toReal_one, Real.rpow_one, invExponent_one,
          hS, ↓reduceDIte]
        exact sum_mul_le_sum_mul_of_le S ha fun i hi ↦ Finset.le_sup' b hi
      · have hp_gt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
        have hpq_enn : p.HolderConjugate (ENNReal.conjExponent p) :=
          ENNReal.HolderConjugate.conjExponent hp
        have hq_ne_top : ENNReal.conjExponent p ≠ ⊤ :=
          (@ENNReal.HolderConjugate.ne_top_iff_ne_one (ENNReal.conjExponent p) p hpq_enn.symm).2 hp1
        have hp_real : 1 < p.toReal := by
          simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hp_gt
        have hpq_real : p.toReal.HolderConjugate (ENNReal.conjExponent p).toReal :=
          ENNReal.HolderConjugate.toReal hp_real
        simp only [htop, ↓reduceIte, hp1, invExponent_of_ne_top htop,
          invExponent_of_ne_top hq_ne_top, ← one_div]
        exact Real.inner_le_Lp_mul_Lq_of_nonneg (s := S) hpq_real ha hb
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.sum_empty]
    simp only [Finset.not_nonempty_empty, ↓reduceDIte]
    split_ifs <;> positivity

/-- Weighted `Icc` pairing bound against `k ^ α` for any `1 ≤ p ≤ ∞` with `0 ≤ α` and `1 ≤ c`. -/
theorem sum_Icc_mul_rpow_le_of_lp {a : ℕ → ℝ} {A : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {c d : ℕ} (hc : 1 ≤ c) (ha : ∀ k ∈ Finset.Icc c d, 0 ≤ a k) (hA : 0 ≤ A)
    (hbound : (p = ⊤ → ∀ k ∈ Finset.Icc c d, a k ≤ A) ∧
      (p ≠ ⊤ → (∑ k ∈ Finset.Icc c d, a k ^ p.toReal) ^ invExponent p ≤ A))
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ k ∈ Finset.Icc c d, a k * (k : ℝ) ^ α ≤
      2 ^ (α + 1) * A * (d : ℝ) ^ (α + 1 - invExponent p) := by
  by_cases hcd : d < c
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  have hcd' : c ≤ d := not_lt.1 hcd
  have hS : (Finset.Icc c d).Nonempty := ⟨c, Finset.mem_Icc.2 ⟨le_rfl, hcd'⟩⟩
  have hholder := sum_mul_le_lp_mul_lq (Finset.Icc c d) ha
    (fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) α) hp
  by_cases htop : p = ⊤
  · subst htop
    have hsup : (Finset.Icc c d).sup' hS a ≤ A :=
      Finset.sup'_le hS _ fun k hk ↦ hbound.1 rfl k hk
    have hsum_k : ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ α ≤ 2 ^ (α + 1) * (d : ℝ) ^ (α + 1) := by
      have h1 : 1 ≤ α + 1 := by linarith
      calc ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ α
          ≤ (2 ^ (α + 1) / (α + 1)) * (d : ℝ) ^ (α + 1) := sum_Icc_nat_rpow_le_of_one_le hα hc d
        _ ≤ 2 ^ (α + 1) * (d : ℝ) ^ (α + 1) := by gcongr; exact div_le_self (by positivity) h1
    have hconj : ENNReal.conjExponent ⊤ = 1 := by simp [ENNReal.conjExponent]
    simp only [↓reduceIte, hS, ↓reduceDIte, show (⊤ : ℝ≥0∞) ≠ 1 by simp, hconj,
      invExponent_top, sub_zero, ENNReal.toReal_one, Real.rpow_one, invExponent_one] at hholder ⊢
    calc ∑ k ∈ Finset.Icc c d, a k * (k : ℝ) ^ α
        ≤ (Finset.Icc c d).sup' hS a * ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ α := hholder
      _ ≤ A * (2 ^ (α + 1) * (d : ℝ) ^ (α + 1)) :=
          mul_le_mul hsup hsum_k
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) α) hA
      _ = 2 ^ (α + 1) * A * (d : ℝ) ^ (α + 1) := by ring
  · by_cases hp1 : p = 1
    · subst hp1
      have ha1 : ∑ k ∈ Finset.Icc c d, a k ≤ A := by simpa [invExponent_one] using hbound.2 htop
      have hsup_k : (Finset.Icc c d).sup' hS (fun k ↦ (k : ℝ) ^ α) ≤ (d : ℝ) ^ α :=
        Finset.sup'_le hS _ fun k hk ↦ Real.rpow_le_rpow (Nat.cast_nonneg k)
          (by exact_mod_cast (Finset.mem_Icc.1 hk).2) hα
      have hsup_nonneg : 0 ≤ (Finset.Icc c d).sup' hS (fun k ↦ (k : ℝ) ^ α) :=
        le_trans (Real.rpow_nonneg (Nat.cast_nonneg c) α)
          (Finset.le_sup' (fun k : ℕ ↦ (k : ℝ) ^ α) (Finset.mem_Icc.mpr ⟨le_rfl, hcd'⟩))
      have h2 : (1 : ℝ) ≤ 2 ^ (α + 1) := Real.one_le_rpow (by norm_num) (by linarith)
      simp only [htop, ↓reduceIte, ENNReal.toReal_one, Real.rpow_one, invExponent_one,
        hS, ↓reduceDIte, add_sub_cancel_right] at hholder ⊢
      calc ∑ k ∈ Finset.Icc c d, a k * (k : ℝ) ^ α
          ≤ (∑ k ∈ Finset.Icc c d, a k) * (Finset.Icc c d).sup' hS (fun k ↦ (k : ℝ) ^ α) :=
            hholder
        _ ≤ A * (d : ℝ) ^ α := mul_le_mul ha1 hsup_k hsup_nonneg hA
        _ = 1 * A * (d : ℝ) ^ α := by ring
        _ ≤ 2 ^ (α + 1) * A * (d : ℝ) ^ α := by gcongr
    · have hpq_enn : p.HolderConjugate (ENNReal.conjExponent p) :=
        ENNReal.HolderConjugate.conjExponent hp
      have hq_ne_top : ENNReal.conjExponent p ≠ ⊤ :=
        (@ENNReal.HolderConjugate.ne_top_iff_ne_one (ENNReal.conjExponent p) p hpq_enn.symm).2 hp1
      have hq_ge : 1 ≤ ENNReal.conjExponent p := one_le_conjExponent hp
      have hq_pos : 0 < (ENNReal.conjExponent p).toReal :=
        ENNReal.toReal_pos (zero_lt_one.trans_le hq_ge).ne' hq_ne_top
      have hinvq_le : invExponent (ENNReal.conjExponent p) ≤ 1 := invExponent_le_one hq_ge
      have hinvq_eq : invExponent (ENNReal.conjExponent p) = 1 - invExponent p :=
        (one_sub_invExponent_eq hp).symm
      have hsum_k :
          (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ (ENNReal.conjExponent p).toReal) ^
            invExponent (ENNReal.conjExponent p) ≤
          2 ^ (α + 1) * (d : ℝ) ^ (α + 1 - invExponent p) := by
        let qR := (ENNReal.conjExponent p).toReal
        have hαq : 0 ≤ α * qR := mul_nonneg hα hq_pos.le
        have hαq1 : 1 ≤ α * qR + 1 := by linarith
        have hrpow_eq : ∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ qR =
            ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ (α * qR) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [← Real.rpow_mul (Nat.cast_nonneg k)]
        have hbase : ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ (α * qR) ≤
            2 ^ (α * qR + 1) * (d : ℝ) ^ (α * qR + 1) := by
          calc ∑ k ∈ Finset.Icc c d, (k : ℝ) ^ (α * qR)
              ≤ (2 ^ (α * qR + 1) / (α * qR + 1)) * (d : ℝ) ^ (α * qR + 1) :=
                sum_Icc_nat_rpow_le_of_one_le hαq hc d
            _ ≤ 2 ^ (α * qR + 1) * (d : ℝ) ^ (α * qR + 1) := by
                gcongr; exact div_le_self (by positivity) hαq1
        have hpow_le : (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ qR) ^ qR⁻¹ ≤
            (2 ^ (α * qR + 1) * (d : ℝ) ^ (α * qR + 1)) ^ qR⁻¹ := by
          rw [hrpow_eq]
          exact Real.rpow_le_rpow
            (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _)
            hbase (inv_nonneg.mpr hq_pos.le)
        have hexp_mul : (α * qR + 1) * qR⁻¹ = α + qR⁻¹ := by
          rw [add_mul, mul_assoc, mul_inv_cancel₀ hq_pos.ne', mul_one, one_mul]
        have h2pow : (2 : ℝ) ^ (α + qR⁻¹) ≤ 2 ^ (α + 1) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          rw [← invExponent_of_ne_top hq_ne_top]; linarith
        have hqR_eq : qR⁻¹ = 1 - invExponent p := by
          rw [← invExponent_of_ne_top hq_ne_top, hinvq_eq]
        calc (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ qR) ^ invExponent (ENNReal.conjExponent p)
            = (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ qR) ^ qR⁻¹ := by
              rw [invExponent_of_ne_top hq_ne_top]
          _ ≤ (2 ^ (α * qR + 1) * (d : ℝ) ^ (α * qR + 1)) ^ qR⁻¹ := hpow_le
          _ = (2 : ℝ) ^ (α + qR⁻¹) * (d : ℝ) ^ (α + qR⁻¹) := by
              rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg d) _),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (Nat.cast_nonneg d), hexp_mul]
          _ ≤ 2 ^ (α + 1) * (d : ℝ) ^ (α + qR⁻¹) :=
              mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (Nat.cast_nonneg d) _)
          _ = 2 ^ (α + 1) * (d : ℝ) ^ (α + 1 - invExponent p) := by rw [hqR_eq, add_sub_assoc]
      simp only [htop, ↓reduceIte, hp1] at hholder
      have hnonneg_k : 0 ≤
          (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ (ENNReal.conjExponent p).toReal) ^
            invExponent (ENNReal.conjExponent p) :=
        Real.rpow_nonneg
          (Finset.sum_nonneg fun (k : ℕ) _ ↦
            Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) α) _) _
      calc ∑ k ∈ Finset.Icc c d, a k * (k : ℝ) ^ α
          ≤ (∑ k ∈ Finset.Icc c d, a k ^ p.toReal) ^ invExponent p *
              (∑ k ∈ Finset.Icc c d, ((k : ℝ) ^ α) ^ (ENNReal.conjExponent p).toReal) ^
                invExponent (ENNReal.conjExponent p) := hholder
        _ ≤ A * (2 ^ (α + 1) * (d : ℝ) ^ (α + 1 - invExponent p)) :=
            mul_le_mul (hbound.2 htop) hsum_k hnonneg_k hA
        _ = 2 ^ (α + 1) * A * (d : ℝ) ^ (α + 1 - invExponent p) := by ring

/-- Infinite `ℓ¹`–`ℓ^∞` pairing inequality for nonnegative sequences. -/
theorem tsum_mul_le_tsum_mul_const {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {M : ℝ}
    (hb0 : ∀ i, 0 ≤ b i) (hbM : ∀ i, b i ≤ M) (hsum : Summable a) :
    Summable (fun i ↦ a i * b i) ∧ ∑' i, a i * b i ≤ (∑' i, a i) * M := by
  have hle : ∀ i, a i * b i ≤ a i * M := fun i ↦ mul_le_mul_of_nonneg_left (hbM i) (ha i)
  have hsum_ab : Summable (fun i ↦ a i * b i) :=
    hsum.mul_right M |>.of_nonneg_of_le (fun i ↦ mul_nonneg (ha i) (hb0 i)) hle
  refine ⟨hsum_ab, ?_⟩
  calc ∑' i, a i * b i ≤ ∑' i, a i * M := hsum_ab.tsum_le_tsum hle (hsum.mul_right M)
    _ = (∑' i, a i) * M := tsum_mul_right

/-- Infinite Hölder inequality for `1 < s` with conjugate exponent `s / (s - 1)`. -/
theorem tsum_mul_le_tsum_rpow_mul {ι : Type*} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) {s : ℝ} (hs : 1 < s) (hsa : Summable (fun i ↦ a i ^ s))
    (hsb : Summable (fun i ↦ b i ^ (s / (s - 1)))) :
    Summable (fun i ↦ a i * b i) ∧
      ∑' i, a i * b i ≤
        (∑' i, a i ^ s) ^ (1 / s) * (∑' i, b i ^ (s / (s - 1))) ^ ((s - 1) / s) := by
  have hpq : s.HolderConjugate (s / (s - 1)) := Real.HolderConjugate.conjExponent hs
  have h := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg hpq ha hb hsa hsb
  rwa [one_div_div] at h

/-- Continuous embedding `\ell^p \hookrightarrow \ell^q` for `0 < p ≤ q`. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {p q : ℝ}
    (hp : 0 < p) (hpq : p ≤ q) (hsum : Summable (fun i ↦ a i ^ p)) :
    Summable (fun i ↦ a i ^ q) ∧
      (∑' i, a i ^ q) ^ (1 / q) ≤ (∑' i, a i ^ p) ^ (1 / p) := by
  have hq : 0 < q := hp.trans_le hpq
  let f : ι → ℝ≥0∞ := fun i ↦ ENNReal.ofReal (a i)
  have hLqLp := ENNReal.Lq_le_Lp_tsum f hp hpq
  have hp_eq : ∑' i, f i ^ p = ENNReal.ofReal (∑' i, a i ^ p) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (ha i) p) hsum]
    exact tsum_congr fun i ↦ ENNReal.ofReal_rpow_of_nonneg (ha i) hp.le
  have hq_term : ∀ i, f i ^ q = ENNReal.ofReal (a i ^ q) := fun i ↦
    ENNReal.ofReal_rpow_of_nonneg (ha i) hq.le
  have hLp_lt : (∑' i, f i ^ p) ^ (1 / p) < ⊤ := by
    rw [hp_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) ENNReal.ofReal_ne_top
  have hLq_lt : (∑' i, f i ^ q) ^ (1 / q) < ⊤ := hLqLp.trans_lt hLp_lt
  have hq_ne_top : ∑' i, f i ^ q ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq)] at hLq_lt
    exact lt_irrefl ⊤ hLq_lt
  have hq_nn_sum : Summable (fun i ↦ (a i ^ q).toNNReal) := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    have hq_eq_coe : (fun i ↦ ((a i ^ q).toNNReal : ℝ≥0∞)) = fun i ↦ f i ^ q := by
      ext i; rw [hq_term, ENNReal.ofReal]
    rwa [hq_eq_coe]
  have hq_sum : Summable (fun i ↦ a i ^ q) :=
    (NNReal.summable_coe.2 hq_nn_sum).congr fun i ↦ Real.coe_toNNReal _ (Real.rpow_nonneg (ha i) q)
  refine ⟨hq_sum, ?_⟩
  have hq_eq : ∑' i, f i ^ q = ENNReal.ofReal (∑' i, a i ^ q) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun i ↦ Real.rpow_nonneg (ha i) q) hq_sum]
    exact tsum_congr hq_term
  have hL : ENNReal.ofReal (∑' i, a i ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∑' i, a i ^ q) ^ (1 / q)) :=
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i) q)
      (one_div_nonneg.mpr hq.le)
  have hR : ENNReal.ofReal (∑' i, a i ^ p) ^ (1 / p) =
      ENNReal.ofReal ((∑' i, a i ^ p) ^ (1 / p)) :=
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i) p)
      (one_div_nonneg.mpr hp.le)
  rw [hq_eq, hp_eq, hL, hR] at hLqLp
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
    (tsum_nonneg fun i ↦ Real.rpow_nonneg (ha i) p) _)).1 hLqLp

end Papers.arxiv_2309_05425
