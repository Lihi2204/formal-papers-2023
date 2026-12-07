module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v2),
   https://arxiv.org/abs/2311.13072v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2311_13072.CountingStrategy

import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Counting Tilings of the $n \times m$ Cylinder (Section 3)

This module formalizes Section 3 of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v2`), under
standard Lean axioms:

1. **Modular reflection solutions**: parity-dependent characterization and cardinality of solutions
   to $x \equiv -1 - x - a \pmod{n}$ in `ZMod n` (`flip_solution_odd_n`,
   `flip_solution_even_n_odd_a`, `flip_solution_even_n_even_a`), together with half-splitting
   parity counts (`card_even_zmod`, `card_odd_zmod`).
2. **Additive order and Euler's totient on `ZMod n`**: divisibility and $\gcd$-formula for
   `addOrderOf` (`addOrderOf_zmod_eq_div_gcd`, `addOrderOf_zmod_dvd`), Euler totient fiber counts
   (`card_zmod_addOrderOf_eq_totient`), and divisor-sum reindexing
   (`sum_zmod_addOrderOf_eq_sum_divisors`).
3. **Cylinder fixed-point sums and Burnside formula**: `fxptCyl` and the parity-split closed-form
   evaluators (`fxptCyl_one`, `fxptCyl_rectRot180_even_m`, `fxptCyl_rectRot180_odd_m_even_n`,
   `fxptCyl_rectRot180_odd_m_even_n_rat`, `fxptCyl_rectRot180_odd_m_odd_n`,
   `fxptCyl_rectFlipH_even_n`, `fxptCyl_rectFlipH_even_n_rat`, `fxptCyl_rectFlipH_odd_n`,
   `fxptCyl_rectFlipV_even_m`, `fxptCyl_rectFlipV_odd_m`, `cyl_orbit_count_mul`, and
   `cyl_orbit_count_eq_rat`).

## Main declarations

- `Papers.arxiv_2311_13072.flip_solution_odd_n`,
  `Papers.arxiv_2311_13072.flip_solution_even_n_odd_a`,
  `Papers.arxiv_2311_13072.flip_solution_even_n_even_a`: solutions to $x = -1 - x - a$ in
  `ZMod n`.
- `Papers.arxiv_2311_13072.addOrderOf_zmod_eq_div_gcd`,
  `Papers.arxiv_2311_13072.addOrderOf_zmod_dvd`,
  `Papers.arxiv_2311_13072.card_zmod_addOrderOf_eq_totient`,
  `Papers.arxiv_2311_13072.sum_zmod_addOrderOf_eq_sum_divisors`: additive order and totient sums
  on `ZMod n`.
- `Papers.arxiv_2311_13072.card_tiling_fixedBy_of_two_orbit_strata`: two-stratum invariant
  cell-partition reduction for fixed tilings.
- `Papers.arxiv_2311_13072.fxptCyl`: fixed-point sum $\mathrm{fxpt}^{\mathrm{C}}_g(n, m)$ over
  cyclic column shifts $a \in \mathbb{Z}/n\mathbb{Z}$.
- `Papers.arxiv_2311_13072.fxptCyl_one`,
  `Papers.arxiv_2311_13072.fxptCyl_rectRot180_even_m`,
  `Papers.arxiv_2311_13072.fxptCyl_rectRot180_odd_m_even_n`,
  `Papers.arxiv_2311_13072.fxptCyl_rectRot180_odd_m_odd_n`,
  `Papers.arxiv_2311_13072.fxptCyl_rectFlipH_even_n`,
  `Papers.arxiv_2311_13072.fxptCyl_rectFlipH_odd_n`,
  `Papers.arxiv_2311_13072.fxptCyl_rectFlipV_even_m`,
  `Papers.arxiv_2311_13072.fxptCyl_rectFlipV_odd_m`: closed-form cylinder fixed-point sums for
  $g \in \{1, r^2, f, r^2 f\}$.
- `Papers.arxiv_2311_13072.cyl_orbit_count_mul`,
  `Papers.arxiv_2311_13072.cyl_orbit_count_eq_rat`: Burnside orbit-count formulas for tilings of
  the $n \times m$ cylinder up to $\mathbb{Z}/n\mathbb{Z} \rtimes R$.

## Source correspondence

- `main.tex` (`arXiv:2311.13072v2`):
  - Section 3, Lemma 3.0.1, `\label{lem:flip_solution}` (`main.tex:978-1015`):
    `flip_solution_odd_n`, `flip_solution_even_n_odd_a_rep_eq`, `flip_solution_even_n_odd_a`,
    `flip_solution_even_n_even_a`, `card_even_zmod`, `card_odd_zmod`.
  - Section 3, Lemma 3.0.2, `\label{lem:eulerPhi}` (`main.tex:1018-1034`):
    `addOrderOf_zmod_eq_div_gcd`, `addOrderOf_zmod_dvd`, `card_zmod_addOrderOf_eq_totient`,
    `sum_zmod_addOrderOf_eq_sum_divisors`.
  - Section 3.1, Definition 3.1.1 (`main.tex:1037-1046`): `fxptCyl`, `card_fixedBy_cylGroup_eq`.
  - Section 3.1, Theorem 3.1.2, `\label{eq:fxpt_C_id}` (`main.tex:1048-1066`): `fxptCyl_one`.
  - Section 3.1, Theorem 3.1.3,
    `\label{eq:fxpt_C_rr_3}` (`main.tex:1075-1086`): `fxptCyl_rectRot180_even_m`,
    `fxptCyl_rectRot180_odd_m_even_n`, `fxptCyl_rectRot180_odd_m_even_n_rat`,
    `fxptCyl_rectRot180_odd_m_odd_n`.
  - Section 3.1, Theorem 3.1.4, `\label{eq:fxpt_C_f_2}`
    (`main.tex:1139-1147`): `fxptCyl_rectFlipH_even_n`, `fxptCyl_rectFlipH_even_n_rat`,
    `fxptCyl_rectFlipH_odd_n`.
  - Section 3.1, Theorem 3.1.5, `\label{eq:fxpt_C_rrf_2}`
    (`main.tex:1180-1184`): `fxptCyl_rectFlipV_even_m`, `fxptCyl_rectFlipV_odd_m`.
  - Section 3.1, Theorem 3.1.6, `\label{eq:distinctTilingsC}` (`main.tex:1226-1251`):
    `cyl_orbit_count_mul`, `cyl_orbit_count_eq_rat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Modular Reflection Equation $x \equiv -1 - x - a \pmod{n}$ -/

private lemma flip_eq_iff_val {n : ℕ} [NeZero n] (a x : ZMod n) :
    x = -1 - x - a ↔ 2 * x.val + a.val + 1 = n ∨ 2 * x.val + a.val + 1 = 2 * n := by
  have hx : x.val < n := ZMod.val_lt x
  have ha : a.val < n := ZMod.val_lt a
  have hcast : (((2 * x.val + a.val + 1 : ℕ) : ZMod n) = 0) ↔ x = -1 - x - a := by
    push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    exact ⟨fun h ↦ by calc x = (2 * x + a + 1) - 1 - x - a := by ring
        _ = 0 - 1 - x - a := by rw [h]
        _ = -1 - x - a := by ring,
      fun h ↦ by calc (2 * x + a + 1 : ZMod n) = x - (-1 - x - a) := by ring
        _ = 0 := by rw [← h, sub_self]⟩
  rw [← hcast, ZMod.natCast_eq_zero_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨1, by omega⟩) (fun h ↦ ⟨2, by omega⟩)⟩
  rcases k with _ | _ | _ | k
  · omega
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)
  · exfalso; have := Nat.mul_le_mul_left n (by omega : 3 ≤ k + 1 + 1 + 1); omega

/-- When $n$ is odd, the equation $x = -1 - x - a$ in `ZMod n` has the unique solution
$x = \frac{n + 1}{2}(-1 - a)$. -/
theorem flip_solution_odd_n {n : ℕ} (hn : Odd n) (a : ZMod n) :
    (∀ x : ZMod n, x = -1 - x - a ↔ x = (((n + 1) / 2 : ℕ) : ZMod n) * (-1 - a)) ∧
      Nat.card {x : ZMod n // x = -1 - x - a} = 1 := by
  let inv2 : ZMod n := ((n + 1) / 2 : ℕ)
  have h2inv : (2 : ZMod n) * inv2 = 1 := by
    rcases hn with ⟨k, hnk⟩
    have hcast : (((2 * ((n + 1) / 2) : ℕ) : ZMod n)) = ((n + 1 : ℕ) : ZMod n) :=
      congrArg Nat.cast (by omega : 2 * ((n + 1) / 2) = n + 1)
    push_cast at hcast; rwa [ZMod.natCast_self, zero_add] at hcast
  have hiff : ∀ x : ZMod n, x = -1 - x - a ↔ x = inv2 * (-1 - a) := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · have h2x : (2 : ZMod n) * x = -1 - a := by
        calc (2 : ZMod n) * x = (-1 - x - a) + x := by rw [two_mul, ← hx]
          _ = -1 - a := by ring
      calc x = inv2 * ((2 : ZMod n) * x) := by rw [← mul_assoc, mul_comm inv2 2, h2inv, one_mul]
        _ = inv2 * (-1 - a) := by rw [h2x]
    · rintro rfl
      have h2x : (2 : ZMod n) * (inv2 * (-1 - a)) = -1 - a := by rw [← mul_assoc, h2inv, one_mul]
      calc inv2 * (-1 - a) = (2 : ZMod n) * (inv2 * (-1 - a)) - inv2 * (-1 - a) := by ring
        _ = -1 - inv2 * (-1 - a) - a := by rw [h2x]; ring
  let _ : Unique {x : ZMod n // x = -1 - x - a} :=
    { default := ⟨inv2 * (-1 - a), (hiff _).mpr rfl⟩
      uniq := fun ⟨x, hx⟩ ↦ Subtype.ext ((hiff x).mp hx) }
  exact ⟨hiff, Nat.card_unique⟩

/-- Equivalence in `ZMod n` between `(-1 - (a.val : ℤ)) / 2` and `(2 * n - 1 - a.val) / 2` when
$n > 0$ is even and `a.val` is odd. -/
theorem flip_solution_even_n_odd_a_rep_eq {n : ℕ} [NeZero n] (hn : Even n) {a : ZMod n}
    (ha : Odd a.val) :
    (((-1 - (a.val : ℤ)) / 2 : ℤ) : ZMod n) = (((2 * n - 1 - a.val) / 2 : ℕ) : ZMod n) := by
  have hav : a.val < n := ZMod.val_lt a
  rcases hn with ⟨k, hnk⟩; rcases ha with ⟨j, haj⟩
  have hint : (((2 * n - 1 - a.val) / 2 : ℕ) : ℤ) = (n : ℤ) + (-1 - (a.val : ℤ)) / 2 := by omega
  have hcast := congrArg (Int.cast (R := ZMod n)) hint
  rw [Int.cast_natCast, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add] at hcast
  exact hcast.symm

/-- When $n > 0$ is even and `a.val` is odd, the equation $x = -1 - x - a$ in `ZMod n` has
exactly two distinct solutions $\frac{-1 - a}{2}$ and $\frac{n - 1 - a}{2} \pmod{n}$. -/
theorem flip_solution_even_n_odd_a {n : ℕ} [NeZero n] (hn : Even n) {a : ZMod n}
    (ha : Odd a.val) :
    (∀ x : ZMod n,
      x = -1 - x - a ↔
        x = (((-1 - (a.val : ℤ)) / 2 : ℤ) : ZMod n) ∨
          x = (((n - 1 - a.val) / 2 : ℕ) : ZMod n)) ∧
      (((-1 - (a.val : ℤ)) / 2 : ℤ) : ZMod n) ≠ (((n - 1 - a.val) / 2 : ℕ) : ZMod n) ∧
      Nat.card {x : ZMod n // x = -1 - x - a} = 2 := by
  have hav : a.val < n := ZMod.val_lt a
  rcases hn with ⟨k, hnk⟩; rcases ha with ⟨j, haj⟩
  let x₁ : ZMod n := (((n - 1 - a.val) / 2 : ℕ) : ZMod n)
  let x₂ : ZMod n := (((2 * n - 1 - a.val) / 2 : ℕ) : ZMod n)
  have hx₁val : x₁.val = (n - 1 - a.val) / 2 := ZMod.val_natCast_of_lt (by omega)
  have hx₂val : x₂.val = (2 * n - 1 - a.val) / 2 := ZMod.val_natCast_of_lt (by omega)
  have hrep : (((-1 - (a.val : ℤ)) / 2 : ℤ) : ZMod n) = x₂ :=
    flip_solution_even_n_odd_a_rep_eq ⟨k, hnk⟩ ⟨j, haj⟩
  have hiff : ∀ x : ZMod n, x = -1 - x - a ↔ x = x₂ ∨ x = x₁ := fun x ↦ by
    rw [flip_eq_iff_val]; have hxv : x.val < n := ZMod.val_lt x
    exact ⟨fun | Or.inl _ => Or.inr (ZMod.val_injective n (by omega))
               | Or.inr _ => Or.inl (ZMod.val_injective n (by omega)),
           fun | Or.inl rfl => Or.inr (by omega) | Or.inr rfl => Or.inl (by omega)⟩
  have hne : x₂ ≠ x₁ := fun h ↦ by have := congrArg ZMod.val h; omega
  refine ⟨fun x ↦ by rw [hrep]; exact hiff x, by rw [hrep]; exact hne, ?_⟩
  let e : Bool ≃ {x : ZMod n // x = -1 - x - a} :=
    { toFun := fun b ↦ if b then ⟨x₂, (hiff x₂).mpr (Or.inl rfl)⟩
        else ⟨x₁, (hiff x₁).mpr (Or.inr rfl)⟩
      invFun := fun ⟨x, _⟩ ↦ decide (x = x₂)
      left_inv := fun b ↦ by cases b <;> simp [hne.symm]
      right_inv := fun ⟨x, hx⟩ ↦ by rcases (hiff x).mp hx with rfl | rfl <;> simp [hne.symm] }
  rw [← Nat.card_congr e]; simp

/-- When $n > 0$ and `a.val` are both even, the equation $x = -1 - x - a$ has no solutions in
`ZMod n`. -/
theorem flip_solution_even_n_even_a {n : ℕ} [NeZero n] (hn : Even n) {a : ZMod n}
    (ha : Even a.val) :
    IsEmpty {x : ZMod n // x = -1 - x - a} ∧
      Nat.card {x : ZMod n // x = -1 - x - a} = 0 := by
  have hempty : IsEmpty {x : ZMod n // x = -1 - x - a} := ⟨fun ⟨x, hx⟩ ↦ by
    rcases hn with ⟨k, hnk⟩; rcases ha with ⟨j, haj⟩
    rcases (flip_eq_iff_val a x).mp hx with h1 | h2 <;> omega⟩
  exact ⟨hempty, Nat.card_eq_zero.mpr (Or.inl hempty)⟩

/-- For even $n > 0$, exactly $n / 2$ elements $a \in \mathbb{Z}/n\mathbb{Z}$ have `Even a.val`. -/
theorem card_even_zmod {n : ℕ} [NeZero n] (hn : Even n) :
    (Finset.univ.filter fun a : ZMod n ↦ Even a.val).card = n / 2 := by
  rcases hn with ⟨k, hnk⟩
  let e : Fin (n / 2) ≃ {a : ZMod n // a ∈ Finset.univ.filter fun a : ZMod n ↦ Even a.val} :=
    { toFun := fun i ↦
        have hilt : 2 * i.1 < n := by omega
        ⟨((2 * i.1 : ℕ) : ZMod n), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ZMod.val_natCast_of_lt hilt]; exact ⟨i.1, by ring⟩⟩⟩
      invFun := fun ⟨a, _⟩ ↦ ⟨a.val / 2, by have := ZMod.val_lt a; omega⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only; rw [ZMod.val_natCast_of_lt (by omega : 2 * i.1 < n)]; omega
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext <| ZMod.val_injective n <| by
        have hav : a.val < n := ZMod.val_lt a
        rcases (Finset.mem_filter.mp ha).2 with ⟨j, hj⟩
        dsimp only; rw [ZMod.val_natCast_of_lt (by omega : 2 * (a.val / 2) < n)]; omega }
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_fin]

/-- For even $n > 0$, exactly $n / 2$ elements $a \in \mathbb{Z}/n\mathbb{Z}$ have `Odd a.val`. -/
theorem card_odd_zmod {n : ℕ} [NeZero n] (hn : Even n) :
    (Finset.univ.filter fun a : ZMod n ↦ Odd a.val).card = n / 2 := by
  have hfilt : (Finset.univ.filter fun a : ZMod n ↦ Odd a.val) =
      (Finset.univ.filter fun a : ZMod n ↦ ¬ Even a.val) := by ext a; simp [Nat.not_even_iff_odd]
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod n))) (fun a : ZMod n ↦ Even a.val)
  rw [hfilt]; rw [card_even_zmod hn, Finset.card_univ, ZMod.card] at hsum
  rcases hn with ⟨k, rfl⟩; omega

private lemma sum_zmod_const {n : ℕ} [NeZero n] (f : ZMod n → ℕ) (C : ℕ)
    (hf : ∀ a : ZMod n, f a = C) : ∑ a : ZMod n, f a = n * C := by
  rw [Finset.sum_congr rfl fun a _ ↦ hf a, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]

private lemma sum_zmod_by_val_parity {n : ℕ} [NeZero n] (hn : Even n) (f : ZMod n → ℕ)
    (A B : ℕ) (he : ∀ a : ZMod n, Even a.val → f a = A)
    (ho : ∀ a : ZMod n, Odd a.val → f a = B) :
    ∑ a : ZMod n, f a = (n / 2) * A + (n / 2) * B := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : ZMod n ↦ Even a.val)]
  have hfilt : (Finset.univ.filter fun a : ZMod n ↦ ¬ Even a.val) =
      (Finset.univ.filter fun a : ZMod n ↦ Odd a.val) := by ext a; simp [Nat.not_even_iff_odd]
  rw [hfilt, Finset.sum_congr rfl fun a ha ↦ he a (Finset.mem_filter.mp ha).2,
    Finset.sum_congr rfl fun a ha ↦ ho a (Finset.mem_filter.mp ha).2,
    Finset.sum_const, Finset.sum_const, card_even_zmod hn, card_odd_zmod hn, smul_eq_mul,
    smul_eq_mul]

/-! ### Additive Order and Euler's Totient Function on `ZMod n` -/

/-- For every $a \in \mathbb{Z}/n\mathbb{Z}$ with $n > 0$, `addOrderOf a = n / Nat.gcd a.val n`. -/
theorem addOrderOf_zmod_eq_div_gcd {n : ℕ} [NeZero n] (a : ZMod n) :
    addOrderOf a = n / Nat.gcd a.val n := by
  conv_lhs => rw [← ZMod.natCast_zmod_val a]
  rw [ZMod.addOrderOf_coe a.val (NeZero.ne n), Nat.gcd_comm]

/-- For every $a \in \mathbb{Z}/n\mathbb{Z}$ with $n > 0$, `addOrderOf a ∣ n`. -/
theorem addOrderOf_zmod_dvd {n : ℕ} [NeZero n] (a : ZMod n) :
    addOrderOf a ∣ n := by
  rw [addOrderOf_zmod_eq_div_gcd]; exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a.val n)

private lemma addOrderOf_zmod_pos {n : ℕ} [NeZero n] (a : ZMod n) : 0 < addOrderOf a :=
  Nat.pos_of_dvd_of_pos (addOrderOf_zmod_dvd a) (Nat.pos_of_ne_zero (NeZero.ne n))

/-- For every divisor $d \mid n$ with $n > 0$, the number of elements $a \in \mathbb{Z}/n\mathbb{Z}$
with additive order $d$ equals $\varphi(d)$. -/
theorem card_zmod_addOrderOf_eq_totient {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Finset.univ.filter fun a : ZMod n ↦ addOrderOf a = d).card = Nat.totient d :=
  IsAddCyclic.card_addOrderOf_eq_totient (by rwa [ZMod.card])

/-- Reindexing a sum over $a \in \mathbb{Z}/n\mathbb{Z}$ ($n > 0$) by additive order: for any
$f : \mathbb{N} \to \mathbb{N}$,
$\sum_{a \in \mathbb{Z}/n\mathbb{Z}} f(\mathrm{addOrderOf}(a)) = \sum_{d \mid n} \varphi(d) f(d)$.
-/
theorem sum_zmod_addOrderOf_eq_sum_divisors {n : ℕ} [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f (addOrderOf a) = ∑ d ∈ n.divisors, Nat.totient d * f d := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := n.divisors)
    (fun a _ ↦ Nat.mem_divisors.mpr ⟨addOrderOf_zmod_dvd a, NeZero.ne n⟩)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2], Finset.sum_const,
    smul_eq_mul, card_zmod_addOrderOf_eq_totient (Nat.dvd_of_mem_divisors hd)]

/-! ### Two-Stratum Invariant Cell-Partition Reduction -/

private lemma orbit_card_eq_of_zpow_iff {n m : ℕ} [NeZero n] [NeZero m] {G : Type*} [Group G]
    [MulAction Gᵐᵒᵖ (Cell n m)] (s : G) (c : Cell n m) (d : ℕ)
    (hiff : ∀ k : ℕ, MulOpposite.op (s ^ (k : ℤ)) • c = c ↔ d ∣ k) :
    Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d := by
  refine Nat.dvd_antisymm (Int.ofNat_dvd.mp
    ((zpow_smul_eq_self_iff_orbit_card_dvd s c d).mp ((hiff d).mpr dvd_rfl))) ?_
  exact (hiff _).mp ((zpow_smul_eq_self_iff_orbit_card_dvd s c _).mpr dvd_rfl)

/-- **Two-stratum orbit reduction**: if $P$ is an $s$-invariant predicate on `Cell n m` such that
every cell satisfying $P$ has $\langle s \rangle$-orbit size $d_1 > 0$ and every cell satisfying
$\neg P$ has $\langle s \rangle$-orbit size $d_2 > 0$, then with $k_1 = |\{c \mid P(c)\}|$,
$|X^s| = t_{\pi(s)^{d_2}}^{(nm - k_1)/d_2} \cdot t_{\pi(s)^{d_1}}^{k_1 / d_1}$. -/
theorem card_tiling_fixedBy_of_two_orbit_strata
    {n m : ℕ} [NeZero n] [NeZero m] {G R T : Type*} [Group G] [Group R] [Finite T]
    [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (s : G)
    (P : Cell n m → Prop) (hinv : ∀ c : Cell n m, P (MulOpposite.op s • c) ↔ P c)
    (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (horb₁ : ∀ c : Cell n m, P c → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d₁)
    (horb₂ : ∀ c : Cell n m, ¬ P c → Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = d₂) :
    let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
    let k₁ := Nat.card {c : Cell n m // P c}
    Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) =
      tileFixedCard T ((π s) ^ d₂) ^ ((n * m - k₁) / d₂) *
        tileFixedCard T ((π s) ^ d₁) ^ (k₁ / d₁) := by
  classical
  let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
  let H : Subgroup G := Subgroup.zpowers s
  let Θ := MulAction.orbitRel.Quotient Hᵐᵒᵖ (Cell n m)
  let _ : Fintype Θ := Fintype.ofFinite Θ
  have hinv_inv : ∀ c : Cell n m, P (MulOpposite.op s⁻¹ • c) ↔ P c := fun c ↦ by
    have h := hinv (MulOpposite.op s⁻¹ • c)
    rwa [← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel, MulOpposite.op_one, one_smul,
      iff_comm] at h
  have hinv_zpow : ∀ (k : ℤ) (c : Cell n m), P (MulOpposite.op (s ^ k) • c) ↔ P c := fun k ↦
    Int.induction_on k (fun c ↦ by simp)
      (fun k ih c ↦ by rw [zpow_add_one, MulOpposite.op_mul, mul_smul, hinv, ih])
      (fun k ih c ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, MulOpposite.op_mul, mul_smul,
        hinv_inv, ih])
  have hP_out : ∀ (ϑ : Θ) (c : Cell n m), Quotient.mk'' c = ϑ → (P c ↔ P ϑ.out) := fun ϑ c hq ↦ by
    rcases Quotient.exact (hq.trans (Quotient.out_eq' ϑ).symm) with ⟨h, hh⟩
    rcases h.unop.2 with ⟨k, hk⟩
    change MulOpposite.op h.unop.1 • ϑ.out = c at hh
    rw [← hk] at hh; rw [← hh]; exact hinv_zpow k ϑ.out
  let θ₁ : Finset Θ := Finset.univ.filter fun ϑ : Θ ↦ P ϑ.out
  let θ₂ : Finset Θ := Finset.univ.filter fun ϑ : Θ ↦ ¬ P ϑ.out
  dsimp only
  rw [card_tiling_fixedBy_eq_prod_orbits π s, finprod_eq_prod_of_fintype,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun ϑ : Θ ↦ P ϑ.out), mul_comm]
  have hp₁ : (∏ ϑ ∈ θ₁, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T ((π s) ^ d₁) ^ θ₁.card := by
    rw [Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [horb₁ ϑ.out (Finset.mem_filter.mp hϑ).2]]; simp
  have hp₂ : (∏ ϑ ∈ θ₂, tileFixedCard T ((π s) ^ Nat.card (MulAction.orbit Hᵐᵒᵖ ϑ.out))) =
      tileFixedCard T ((π s) ^ d₂) ^ θ₂.card := by
    rw [Finset.prod_congr rfl fun ϑ hϑ ↦ by rw [horb₂ ϑ.out (Finset.mem_filter.mp hϑ).2]]; simp
  rw [hp₂, hp₁]
  have hmemOut : ∀ c : Cell n m, c ∈ MulAction.orbit Hᵐᵒᵖ (Quotient.mk'' c : Θ).out := fun c ↦
    (MulAction.orbitRel_apply (G := Hᵐᵒᵖ) (α := Cell n m)).mp
      (Quotient.exact (Quotient.out_eq' (Quotient.mk'' c)).symm)
  have hstratum : ∀ (Q : Cell n m → Prop) [DecidablePred Q],
      (∀ (ϑ : Θ) (c : Cell n m), Quotient.mk'' c = ϑ → (Q c ↔ Q ϑ.out)) →
      ∀ d : ℕ, (∀ c : Cell n m, Q c → Nat.card (MulAction.orbit Hᵐᵒᵖ c) = d) →
      Nat.card {c : Cell n m // Q c} = (Finset.univ.filter fun ϑ : Θ ↦ Q ϑ.out).card * d := by
    intro Q _ hQ d hdQ
    let eQ : {c : Cell n m // Q c} ≃ (ϑ : {ϑ : Θ // Q ϑ.out}) × MulAction.orbit Hᵐᵒᵖ ϑ.1.out :=
      { toFun := fun ⟨c, hc⟩ ↦ ⟨⟨Quotient.mk'' c, (hQ _ c rfl).mp hc⟩, ⟨c, hmemOut c⟩⟩
        invFun := fun ⟨⟨ϑ, hϑ⟩, ⟨c, hc⟩⟩ ↦
          ⟨c, (hQ ϑ c (by rw [← Quotient.out_eq' ϑ]; exact Quotient.sound hc)).mpr hϑ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨ϑ, _⟩, ⟨c, hc⟩⟩ ↦ by
          have hq : (Quotient.mk'' c : Θ) = ϑ :=
            (Quotient.sound hc).trans (Quotient.out_eq' ϑ)
          subst hq; rfl }
    rw [Nat.card_eq_fintype_card, Fintype.card_congr eQ, Fintype.card_sigma]
    calc ∑ ϑ : {ϑ : Θ // Q ϑ.out}, Fintype.card (MulAction.orbit Hᵐᵒᵖ ϑ.1.out)
        = ∑ _ϑ : {ϑ : Θ // Q ϑ.out}, d := Finset.sum_congr rfl fun ϑ _ ↦ by
            rw [← Nat.card_eq_fintype_card]; exact hdQ ϑ.1.out ϑ.2
      _ = (Finset.univ.filter fun ϑ : Θ ↦ Q ϑ.out).card * d := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_subtype, smul_eq_mul]
  have hk₁_eq : Nat.card {c : Cell n m // P c} = θ₁.card * d₁ := hstratum P hP_out d₁ horb₁
  have hk₂_eq : Nat.card {c : Cell n m // ¬ P c} = θ₂.card * d₂ :=
    hstratum (fun c ↦ ¬ P c) (fun ϑ c hq ↦ not_congr (hP_out ϑ c hq)) d₂ horb₂
  have htot : Nat.card {c : Cell n m // P c} + Nat.card {c : Cell n m // ¬ P c} = n * m := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Nat.add_sub_cancel' (Fintype.card_subtype_le P), card_cell]
  have hc₁ : θ₁.card = Nat.card {c : Cell n m // P c} / d₁ :=
    Nat.eq_div_of_mul_eq_left hd₁.ne' hk₁_eq.symm
  have hc₂ : θ₂.card = (n * m - Nat.card {c : Cell n m // P c}) / d₂ :=
    Nat.eq_div_of_mul_eq_left hd₂.ne' (by omega)
  rw [hc₁, hc₂]

/-! ### Fixed-Point Sums and Burnside Formula for the $n \times m$ Cylinder -/

/-- For a right `rectDihedral` ($D_4$)-set `T` of tile designs and `g : rectDihedral`,
`fxptCyl n m T g` is the sum $\mathrm{fxpt}^{\mathrm{C}}_g(n, m) =
\sum_{a \in \mathbb{Z}/n\mathbb{Z}} |X^{(a, g)}|$ of fixed tilings over all cyclic column shifts
$a \in \mathbb{Z}/n\mathbb{Z}$. -/
noncomputable def fxptCyl (n m : ℕ) [NeZero n] (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) : ℕ :=
  ∑ a : ZMod n,
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a g)))

theorem fxptCyl_def (n m : ℕ) [NeZero n] (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] (g : rectDihedral) :
    fxptCyl n m T g =
      ∑ a : ZMod n,
        Nat.card (MulAction.fixedBy (Tiling n m T)
          (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a g))) := rfl

/-- Subgroup restriction compatibility on the cylinder: for any $R \le D_4$,
$a \in \mathbb{Z}/n\mathbb{Z}$, and $g \in R$, the number of tilings fixed by `(a, g)` in
`CylGroup n R hR` agrees with that of `(a, ⟨g.1, hR g.2⟩)` in `CylGroup n rectDihedral le_rfl`. -/
theorem card_fixedBy_cylGroup_eq (n m : ℕ) (T : Type*)
    [MulAction rectDihedralᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral)
    (a : ZMod n) (g : R) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op (cylElem (hR := hR) a g))) =
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a ⟨g.1, hR g.2⟩))) := by
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  rfl

private lemma cylElem_comm_pow {n : ℕ} (a : ZMod n) (g : rectDihedral)
    (hg : ∀ j : ℕ, cylAddAut n (g ^ j) a = a) (k : ℕ) :
    (cylElem (R := rectDihedral) (hR := le_rfl) a g) ^ k =
      cylElem (R := rectDihedral) (hR := le_rfl) (k • a) (g ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_nsmul, pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]; refine SemidirectProduct.ext ?_ rfl
    change Multiplicative.ofAdd (k • a + cylAddAut n (g ^ k) a) =
      Multiplicative.ofAdd ((k + 1) • a)
    rw [hg k, succ_nsmul]

/-- For $n, m > 0$ and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{\mathrm{id}}(n, m) =
\sum_{d \mid n} \varphi(d) t_{\mathrm{id}}^{nm/d}$. -/
theorem fxptCyl_one (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptCyl n m T 1 =
      ∑ d ∈ n.divisors, Nat.totient d * tileFixedCard T (1 : rectDihedral) ^ (n * m / d) := by
  unfold fxptCyl
  have hterm : ∀ a : ZMod n,
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a 1))) =
        tileFixedCard T (1 : rectDihedral) ^ (n * m / addOrderOf a) := fun a ↦ by
    let s := cylElem (R := rectDihedral) (hR := le_rfl) a 1
    have horb : ∀ c : Cell n m,
        Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = addOrderOf a := fun ⟨x, y⟩ ↦
      orbit_card_eq_of_zpow_iff s (x, y) (addOrderOf a) fun k ↦ by
        rw [zpow_natCast, cylElem_comm_pow a 1 (fun _ ↦ by rw [one_pow, cylAddAut_one]), one_pow]
        change rectCellAct 1 (cylShift (k • a) (x, y)) = (x, y) ↔ _
        rw [rectCellAct_one, cylShift_apply, Prod.mk.injEq, and_iff_left rfl, add_eq_left,
          addOrderOf_dvd_iff_nsmul_eq_zero]
    have h := card_tiling_fixedBy_of_const_orbit_card (T := T)
      SemidirectProduct.rightHom s (addOrderOf a) (addOrderOf_zmod_pos a) horb
    change _ = tileFixedCard T ((1 : rectDihedral) ^ addOrderOf a) ^ _ at h
    rwa [one_pow] at h
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
  exact sum_zmod_addOrderOf_eq_sum_divisors
    (fun d ↦ tileFixedCard T (1 : rectDihedral) ^ (n * m / d))

private lemma card_fixedBy_cylInvolution_term (n m : ℕ) [NeZero n] [NeZero m] (T : Type*)
    [Finite T] [MulAction rectDihedralᵐᵒᵖ T] (a : ZMod n) (g : rectDihedral)
    (hg : g * g = 1) (haut : cylAddAut n g a = -a) :
    let s := cylElem (R := rectDihedral) (hR := le_rfl) a g
    let fcells := Nat.card {c : Cell n m // MulOpposite.op s • c = c}
    Nat.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s)) =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fcells) / 2) *
        tileFixedCard T g ^ fcells := by
  let s := cylElem (R := rectDihedral) (hR := le_rfl) a g
  have hs2 : ∀ c : Cell n m, MulOpposite.op (s ^ 2) • c = c := fun c ↦ by
    have hsq : s ^ 2 = 1 := by
      rw [sq]; refine SemidirectProduct.ext ?_ hg
      change Multiplicative.ofAdd (a + cylAddAut n g a) = 1
      rw [haut, add_neg_cancel, ofAdd_zero]
    rw [hsq, MulOpposite.op_one, one_smul]
  have hg2 : (SemidirectProduct.rightHom s) ^ 2 = 1 := by change g ^ 2 = 1; rw [sq, hg]
  exact card_tiling_fixedBy_of_involution (T := T) SemidirectProduct.rightHom s hs2 hg2

private lemma card_fixedBy_cylRot180_term (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (a : ZMod n) :
    let fcells := Nat.card {x : ZMod n // x = -1 - x - a} *
      Nat.card {y : ZMod m // y = -1 - y - 0}
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectRot180))) =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fcells) / 2) *
        tileFixedCard T rectRot180 ^ fcells := by
  have h := card_fixedBy_cylInvolution_term n m T a rectRot180
    rectRot180_mul_self (cylAddAut_rot180 a)
  dsimp only at h
  let e : {c : Cell n m //
      MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectRot180) • c = c} ≃
      {x : ZMod n // x = -1 - x - a} × {y : ZMod m // y = -1 - y - 0} :=
    { toFun := fun ⟨⟨x, y⟩, hc⟩ ↦
        ⟨⟨x, (show -1 - (x + a) = x from (Prod.mk.inj hc).1).symm.trans (by ring)⟩,
         ⟨y, (show -1 - y = y from (Prod.mk.inj hc).2).symm.trans (by ring)⟩⟩
      invFun := fun ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ ↦
        ⟨(x, y), Prod.ext ((by ring : -1 - (x + a) = -1 - x - a).trans hx.symm)
          ((by ring : -1 - y = -1 - y - 0).trans hy.symm)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rwa [Nat.card_congr e, Nat.card_prod] at h

/-- For $n, m > 0$ with $m$ even and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{r^2}(n, m) = n \, t_{\mathrm{id}}^{nm/2}$. -/
theorem fxptCyl_rectRot180_even_m (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Even m) :
    fxptCyl n m T rectRot180 = n * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) := by
  have hy0 : Nat.card {y : ZMod m // y = -1 - y - 0} = 0 :=
    (flip_solution_even_n_even_a hm (by rw [ZMod.val_zero]; exact Even.zero)).2
  exact sum_zmod_const _ _ fun a ↦ by
    have h := card_fixedBy_cylRot180_term n m T a; dsimp only at h
    rw [hy0, mul_zero, Nat.sub_zero, pow_zero, mul_one] at h; exact h

/-- For $n, m > 0$ with $m$ odd and $n$ even and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{r^2}(n, m) = \frac{n}{2} t_{\mathrm{id}}^{nm/2} +
\frac{n}{2} t_{\mathrm{id}}^{(nm - 2)/2} t_{r^2}^2$. -/
theorem fxptCyl_rectRot180_odd_m_even_n (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Odd m) (hn : Even n) :
    fxptCyl n m T rectRot180 =
      (n / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
        (n / 2) * tileFixedCard T (1 : rectDihedral) ^ ((n * m - 2) / 2) *
          tileFixedCard T rectRot180 ^ 2 := by
  unfold fxptCyl
  have hy1 : Nat.card {y : ZMod m // y = -1 - y - 0} = 1 := (flip_solution_odd_n hm 0).2
  rw [sum_zmod_by_val_parity hn
    (fun a ↦ Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectRot180))))
    (tileFixedCard T (1 : rectDihedral) ^ (n * m / 2))
    (tileFixedCard T (1 : rectDihedral) ^ ((n * m - 2) / 2) * tileFixedCard T rectRot180 ^ 2)
    (fun a ha ↦ by
      have h := card_fixedBy_cylRot180_term n m T a; dsimp only at h
      rw [hy1, (flip_solution_even_n_even_a hn ha).2, mul_one, Nat.sub_zero, pow_zero,
        mul_one] at h; exact h)
    (fun a ha ↦ by
      have h := card_fixedBy_cylRot180_term n m T a; dsimp only at h
      rw [hy1, (flip_solution_even_n_odd_a hn ha).2.2, mul_one] at h; exact h), ← mul_assoc]

/-- Rational form of `fxptCyl_rectRot180_odd_m_even_n` for $n, m > 0$ with $m$ odd and $n$ even:
$\mathrm{fxpt}^{\mathrm{C}}_{r^2}(n, m) = n \left(\frac{1}{2} t_{\mathrm{id}}^{nm/2} +
\frac{1}{2} t_{\mathrm{id}}^{(nm - 2)/2} t_{r^2}^2\right)$ in $\mathbb{Q}$. -/
theorem fxptCyl_rectRot180_odd_m_even_n_rat (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Odd m) (hn : Even n) :
    (fxptCyl n m T rectRot180 : ℚ) = (n : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ ((n * m - 2) / 2) *
          (tileFixedCard T rectRot180 : ℚ) ^ 2) := by
  rw [fxptCyl_rectRot180_odd_m_even_n n m T hm hn]
  rcases hn with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring

/-- For $n, m > 0$ with $m$ and $n$ both odd and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{r^2}(n, m) = n \, t_{\mathrm{id}}^{(nm - 1)/2} t_{r^2}$. -/
theorem fxptCyl_rectRot180_odd_m_odd_n (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Odd m) (hn : Odd n) :
    fxptCyl n m T rectRot180 =
      n * tileFixedCard T (1 : rectDihedral) ^ ((n * m - 1) / 2) * tileFixedCard T rectRot180 := by
  unfold fxptCyl
  rw [sum_zmod_const _ _ fun a ↦ by
    have h := card_fixedBy_cylRot180_term n m T a; dsimp only at h
    rw [(flip_solution_odd_n hm 0).2, (flip_solution_odd_n hn a).2, mul_one, pow_one] at h
    exact h, ← mul_assoc]

private lemma card_fixedBy_cylFlipH_term (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (a : ZMod n) :
    let fcells := Nat.card {x : ZMod n // x = -1 - x - a} * m
    Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipH))) =
      tileFixedCard T (1 : rectDihedral) ^ ((n * m - fcells) / 2) *
        tileFixedCard T rectFlipH ^ fcells := by
  have h := card_fixedBy_cylInvolution_term n m T a rectFlipH rectFlipH_mul_self (cylAddAut_flipH a)
  dsimp only at h
  let e : {c : Cell n m //
      MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipH) • c = c} ≃
      {x : ZMod n // x = -1 - x - a} × ZMod m :=
    { toFun := fun ⟨⟨x, y⟩, hc⟩ ↦
        ⟨⟨x, (show -1 - (x + a) = x from (Prod.mk.inj hc).1).symm.trans (by ring)⟩, y⟩
      invFun := fun ⟨⟨x, hx⟩, y⟩ ↦
        ⟨(x, y), Prod.ext ((by ring : -1 - (x + a) = -1 - x - a).trans hx.symm) rfl⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rwa [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod m), ZMod.card] at h

/-- For $n, m > 0$ with $n$ even and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_f(n, m) = \frac{n}{2} t_{\mathrm{id}}^{nm/2} +
\frac{n}{2} t_{\mathrm{id}}^{(nm - 2m)/2} t_f^{2m}$. -/
theorem fxptCyl_rectFlipH_even_n (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hn : Even n) :
    fxptCyl n m T rectFlipH =
      (n / 2) * tileFixedCard T (1 : rectDihedral) ^ (n * m / 2) +
        (n / 2) * tileFixedCard T (1 : rectDihedral) ^ ((n * m - 2 * m) / 2) *
          tileFixedCard T rectFlipH ^ (2 * m) := by
  unfold fxptCyl
  rw [sum_zmod_by_val_parity hn
    (fun a ↦ Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipH))))
    (tileFixedCard T (1 : rectDihedral) ^ (n * m / 2))
    (tileFixedCard T (1 : rectDihedral) ^ ((n * m - 2 * m) / 2) *
      tileFixedCard T rectFlipH ^ (2 * m))
    (fun a ha ↦ by
      have h := card_fixedBy_cylFlipH_term n m T a; dsimp only at h
      rw [(flip_solution_even_n_even_a hn ha).2, zero_mul, Nat.sub_zero, pow_zero, mul_one] at h
      exact h)
    (fun a ha ↦ by
      have h := card_fixedBy_cylFlipH_term n m T a; dsimp only at h
      rw [(flip_solution_even_n_odd_a hn ha).2.2] at h; exact h), ← mul_assoc]

/-- Rational form of `fxptCyl_rectFlipH_even_n` for $n, m > 0$ with $n$ even:
$\mathrm{fxpt}^{\mathrm{C}}_f(n, m) = n \left(\frac{1}{2} t_{\mathrm{id}}^{nm/2} +
\frac{1}{2} t_{\mathrm{id}}^{(nm - 2m)/2} t_f^{2m}\right)$ in $\mathbb{Q}$. -/
theorem fxptCyl_rectFlipH_even_n_rat (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hn : Even n) :
    (fxptCyl n m T rectFlipH : ℚ) = (n : ℚ) *
      ((1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ (n * m / 2) +
        (1 / 2 : ℚ) * (tileFixedCard T (1 : rectDihedral) : ℚ) ^ ((n * m - 2 * m) / 2) *
          (tileFixedCard T rectFlipH : ℚ) ^ (2 * m)) := by
  rw [fxptCyl_rectFlipH_even_n n m T hn]
  rcases hn with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring

/-- For $n, m > 0$ with $n$ odd and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_f(n, m) = n \, t_{\mathrm{id}}^{(nm - m)/2} t_f^m$. -/
theorem fxptCyl_rectFlipH_odd_n (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hn : Odd n) :
    fxptCyl n m T rectFlipH =
      n * tileFixedCard T (1 : rectDihedral) ^ ((n * m - m) / 2) *
        tileFixedCard T rectFlipH ^ m := by
  unfold fxptCyl
  rw [sum_zmod_const _ _ fun a ↦ by
    have h := card_fixedBy_cylFlipH_term n m T a; dsimp only at h
    rw [(flip_solution_odd_n hn a).2, one_mul] at h; exact h, ← mul_assoc]

private lemma rectFlipV_pow_eq (k : ℕ) :
    rectFlipV ^ k = if Even k then 1 else rectFlipV := by
  split_ifs with hk
  · rcases hk with ⟨q, rfl⟩; rw [← two_mul, pow_mul, sq, rectFlipV_mul_self, one_pow]
  · rcases Nat.not_even_iff_odd.mp hk with ⟨q, rfl⟩
    rw [pow_add, pow_mul, sq, rectFlipV_mul_self, one_pow, one_mul, pow_one]

private lemma cylFlipV_zpow_fix_iff {n m : ℕ} (a : ZMod n)
    (x : ZMod n) (y : ZMod m) (k : ℕ) :
    MulOpposite.op ((cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV) ^ (k : ℤ)) •
      ((x, y) : Cell n m) = (x, y) ↔ addOrderOf a ∣ k ∧ (Even k ∨ y = -1 - y) := by
  have haut : ∀ j : ℕ, cylAddAut n (rectFlipV ^ j) a = a := fun j ↦ by
    rw [rectFlipV_pow_eq]; split_ifs <;> simp
  rw [zpow_natCast, cylElem_comm_pow a rectFlipV haut]
  change rectCellAct (rectFlipV ^ k) (x + k • a, y) = (x, y) ↔ _
  have hxiff : x + k • a = x ↔ addOrderOf a ∣ k := by
    rw [add_eq_left, addOrderOf_dvd_iff_nsmul_eq_zero]
  rw [rectFlipV_pow_eq]
  split_ifs with hk
  · rw [rectCellAct_one, Prod.mk.injEq, hxiff]
    exact ⟨fun h ↦ ⟨h.1, Or.inl hk⟩, fun h ↦ ⟨h.1, rfl⟩⟩
  · rw [rectCellAct_flipV, Prod.mk.injEq, hxiff]
    exact ⟨fun h ↦ ⟨h.1, Or.inr h.2.symm⟩, fun ⟨hd, h2⟩ ↦ ⟨hd, (h2.resolve_left hk).symm⟩⟩

private lemma orbit_card_cylFlipV_nonmid {n m : ℕ} [NeZero n] [NeZero m] (a : ZMod n)
    (c : Cell n m) (hy : c.2 ≠ -1 - c.2) :
    let s := cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV
    Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = Nat.lcm (addOrderOf a) 2 := by
  rcases c with ⟨x, y⟩; dsimp only at hy
  exact orbit_card_eq_of_zpow_iff _ (x, y) (Nat.lcm (addOrderOf a) 2) fun k ↦ by
    rw [cylFlipV_zpow_fix_iff, Nat.lcm_dvd_iff, ← even_iff_two_dvd]
    exact ⟨fun ⟨hd, hev⟩ ↦ ⟨hd, hev.resolve_right hy⟩, fun ⟨hd, hev⟩ ↦ ⟨hd, Or.inl hev⟩⟩

private lemma rectFlipV_pow_lcm_two (d : ℕ) : rectFlipV ^ Nat.lcm d 2 = 1 := by
  rw [rectFlipV_pow_eq]; simp [even_iff_two_dvd, Nat.dvd_lcm_right]

/-- For $n, m > 0$ with $m$ even and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{r^2 f}(n, m) =
\sum_{d \mid n} \varphi(d) t_{\mathrm{id}}^{nm / \mathrm{lcm}(d, 2)}$. -/
theorem fxptCyl_rectFlipV_even_m (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Even m) :
    fxptCyl n m T rectFlipV =
      ∑ d ∈ n.divisors,
        Nat.totient d * tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm d 2) := by
  unfold fxptCyl
  have hno_mid : ∀ y : ZMod m, y ≠ -1 - y := fun y hy ↦
    (flip_solution_even_n_even_a hm (a := (0 : ZMod m))
      (by rw [ZMod.val_zero]; exact Even.zero)).1.false ⟨y, by rwa [sub_zero]⟩
  have hterm : ∀ a : ZMod n,
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV))) =
        tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm (addOrderOf a) 2) := fun a ↦ by
    have h := card_tiling_fixedBy_of_const_orbit_card (T := T) SemidirectProduct.rightHom
      (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV) (Nat.lcm (addOrderOf a) 2)
      (Nat.lcm_pos (addOrderOf_zmod_pos a) (by decide))
      (fun c ↦ orbit_card_cylFlipV_nonmid a c (hno_mid c.2))
    change _ = tileFixedCard T (rectFlipV ^ Nat.lcm (addOrderOf a) 2) ^ _ at h
    rwa [rectFlipV_pow_lcm_two] at h
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a]
  exact sum_zmod_addOrderOf_eq_sum_divisors
    (fun d ↦ tileFixedCard T (1 : rectDihedral) ^ (n * m / Nat.lcm d 2))

/-- For $n, m > 0$ with $m$ odd and a finite right $D_4$-set `T` of tile designs,
$\mathrm{fxpt}^{\mathrm{C}}_{r^2 f}(n, m) =
\sum_{d \mid n} \varphi(d) t_{\mathrm{id}}^{(nm - n)/\mathrm{lcm}(d, 2)} t_{(r^2 f)^d}^{n/d}$. -/
theorem fxptCyl_rectFlipV_odd_m (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (hm : Odd m) :
    fxptCyl n m T rectFlipV =
      ∑ d ∈ n.divisors,
        Nat.totient d * tileFixedCard T (1 : rectDihedral) ^ ((n * m - n) / Nat.lcm d 2) *
          tileFixedCard T (rectFlipV ^ d) ^ (n / d) := by
  unfold fxptCyl
  have hmid_card : Nat.card {c : Cell n m // c.2 = -1 - c.2} = n := by
    let e : {c : Cell n m // c.2 = -1 - c.2} ≃ ZMod n × {y : ZMod m // y = -1 - y - 0} :=
      { toFun := fun ⟨⟨x, y⟩, hy⟩ ↦ ⟨x, ⟨y, by rwa [sub_zero]⟩⟩
        invFun := fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨(x, y), by rwa [sub_zero] at hy⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := ZMod n), ZMod.card,
      (flip_solution_odd_n hm 0).2, mul_one]
  have hterm : ∀ a : ZMod n,
      Nat.card (MulAction.fixedBy (Tiling n m T)
        (MulOpposite.op (cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV))) =
        tileFixedCard T (1 : rectDihedral) ^ ((n * m - n) / Nat.lcm (addOrderOf a) 2) *
          tileFixedCard T (rectFlipV ^ addOrderOf a) ^ (n / addOrderOf a) := fun a ↦ by
    let s := cylElem (R := rectDihedral) (hR := le_rfl) a rectFlipV
    have hinv : ∀ c : Cell n m, (MulOpposite.op s • c).2 = -1 - (MulOpposite.op s • c).2 ↔
        c.2 = -1 - c.2 := fun ⟨_, y⟩ ↦ by
      change -1 - y = -1 - (-1 - y) ↔ y = -1 - y
      exact ⟨fun h ↦ (by ring : y = -1 - (-1 - y)).trans h.symm, fun h ↦ h.symm.trans (by ring)⟩
    have horb_mid : ∀ c : Cell n m, c.2 = -1 - c.2 →
        Nat.card (MulAction.orbit (Subgroup.zpowers s)ᵐᵒᵖ c) = addOrderOf a := fun ⟨x, y⟩ hy ↦
      orbit_card_eq_of_zpow_iff s (x, y) (addOrderOf a) fun k ↦ by
        rw [cylFlipV_zpow_fix_iff]; exact and_iff_left (Or.inr hy)
    have h := card_tiling_fixedBy_of_two_orbit_strata (T := T) SemidirectProduct.rightHom s
      (fun c : Cell n m ↦ c.2 = -1 - c.2) hinv (addOrderOf a) (Nat.lcm (addOrderOf a) 2)
      (addOrderOf_zmod_pos a) (Nat.lcm_pos (addOrderOf_zmod_pos a) (by decide)) horb_mid
      (fun c hc ↦ orbit_card_cylFlipV_nonmid a c hc)
    dsimp only at h; rw [hmid_card] at h
    change _ = tileFixedCard T (rectFlipV ^ Nat.lcm (addOrderOf a) 2) ^ _ * _ at h
    rwa [rectFlipV_pow_lcm_two] at h
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, sum_zmod_addOrderOf_eq_sum_divisors (fun d ↦
    tileFixedCard T (1 : rectDihedral) ^ ((n * m - n) / Nat.lcm d 2) *
      tileFixedCard T (rectFlipV ^ d) ^ (n / d))]
  exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- For $n, m > 0$, a finite right $D_4$-set `T` of tile designs, and any subgroup $R \le D_4$, the
number of $(\mathbb{Z}/n\mathbb{Z} \rtimes R)$-inequivalent tilings of the $n \times m$ cylinder
multiplied by $n |R|$ equals $\sum_{g \in R} \mathrm{fxpt}^{\mathrm{C}}_g(n, m)$. -/
theorem cyl_orbit_count_mul (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (hR : R ≤ rectDihedral) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T)) *
      (n * Nat.card R) = ∑ g : R, fxptCyl n m T ⟨g.1, hR g.2⟩ := by
  classical
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Multiplicative (ZMod n)) := Fintype.ofEquiv (ZMod n) Multiplicative.ofAdd
  have hb := burnside_nat (CylGroup n R hR) (Tiling n m T)
  rw [card_semidirect, Fintype.card_congr Multiplicative.toAdd, ZMod.card,
    ← Nat.card_eq_fintype_card (α := R)] at hb
  rw [hb]
  let e : ZMod n × R ≃ CylGroup n R hR :=
    { toFun := fun p ↦ cylElem p.1 p.2
      invFun := fun s ↦ (Multiplicative.toAdd s.left, s.right)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun s ↦ by cases s; rfl }
  rw [← Fintype.sum_equiv e _
    (fun s ↦ Fintype.card (MulAction.fixedBy (Tiling n m T) (MulOpposite.op s))) (fun _ ↦ rfl),
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]; exact card_fixedBy_cylGroup_eq n m T R hR a g

/-- For $n, m > 0$, a finite right $D_4$-set `T` of tile designs, and any subgroup $R \le D_4$, the
number of distinct tilings of the $n \times m$ cylinder up to $\mathbb{Z}/n\mathbb{Z} \rtimes R$ is
$\frac{1}{n |R|} \sum_{g \in R} \mathrm{fxpt}^{\mathrm{C}}_g(n, m)$ in $\mathbb{Q}$. -/
theorem cyl_orbit_count_eq_rat (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (R : Subgroup (DihedralGroup 4)) [Fintype R]
    (hR : R ≤ rectDihedral) :
    let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
    (Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) =
      (1 / ((n : ℚ) * (Nat.card R : ℚ))) * ∑ g : R, (fxptCyl n m T ⟨g.1, hR g.2⟩ : ℚ) := by
  dsimp only
  let _ : MulAction Rᵐᵒᵖ T := MulAction.compHom T (Subgroup.inclusion hR).op
  have hR0 : (Nat.card R : ℚ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd0 : (n : ℚ) * (Nat.card R : ℚ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n)) hR0
  have hmul :
      (Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T)) : ℚ) *
        ((n : ℚ) * (Nat.card R : ℚ)) = ∑ g : R, (fxptCyl n m T ⟨g.1, hR g.2⟩ : ℚ) := by
    exact_mod_cast cyl_orbit_count_mul n m T R hR
  rw [eq_div_of_mul_eq hd0 hmul, one_div_mul_eq_div]

end Papers.arxiv_2311_13072
