module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Takao Komatsu, "On a
   conjecture of Ram\'{\i}rez Alfons\'{\i}n and Ska{\l}ba III", arXiv:2311.03997v1,
   https://arxiv.org/abs/2311.03997v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.FrobeniusNumber

/-!
# Two-Generator $\ell$-Numerical Semigroups, $\ell$-Frobenius Numbers, and Weighted Prime Sums

This module develops the combinatorial and arithmetic foundations under standard Lean axioms for
Yuchen Ding and Takao Komatsu, *On a conjecture of Ramírez Alfonsín and Skałba III*
(`arXiv:2311.03997v1`, Sections 1 and 2). For coprime integers $1 < c < d$ and $\ell \ge 0$, we
formalize two-variable nonnegative representation counts, the $\ell$-numerical semigroup
$S_\ell(c, d)$, the explicit $\ell$-Frobenius formula $g_\ell(c, d) = (\ell + 1) c d - c - d$,
uniqueness and parameterization of bounded representations, Sylvester duality on
$(0, g_0(c, d)]$, and the restricted prime-counting and Chebyshev sums $\pi_{\ell,c,d}$,
$\psi_{\ell,c,d}$, and $\vartheta_{\ell,c,d}(t)$.

## Main declarations

- `twoVarRepCount`, `twoVarRepCount_eq_ncard`, `pos_twoVarRepCount_iff`: number of nonnegative
  solutions $(x, y)$ to $c x + d y = n$ and comparison with `Set.ncard`.
- `ellSemigroup`, `ellSemigroup_zero_eq`, `add_mem_ellSemigroup`: the $\ell$-numerical semigroup
  $S_\ell(c, d)$ and its $S_0(c, d)$-module property.
- `ellFrobenius`, `ellFrobenius_eq_add`, `ellFrobenius_cast_int`, `isGreatest_ellFrobenius`:
  the closed formula $g_\ell(c, d) = (\ell + 1) c d - c - d$ and proof that it is the greatest
  integer outside $S_\ell(c, d)$.
- `dvd_sub_of_mul_add_eq`, `unique_repr_lt`, `twoVarRepCount_mul_add_eq`,
  `exists_repr_of_twoVarRepCount_eq`, `exists_repr_of_twoVarRepCount_eq_succ`: divisibility,
  uniqueness on $[0, d) \times [0, c)$, and canonical decomposition
  $n = (\ell - 1) c d + c x_0 + d y_0$.
- `ellRestrictedSet`, `ellPrimeCount`, `ellPsi`, `ellTheta`: restricted semigroup slice
  $\mathcal{N}_\ell(c, d)$, prime count $\pi_{\ell,c,d}$, von Mangoldt sum $\psi_{\ell,c,d}$,
  and prime-logarithm sum $\vartheta_{\ell,c,d}(t)$.
- `ellPrimeCount_eq_sum_repr`, `vonMangoldt_ell_mul_c_mul_d`, `ellPsi_eq_sum_zero_shift`,
  `ellPsi_eq_sum_pair_ite`, `two_mul_card_rep_Ioc_zero_ellFrobenius`: shifted representation
  formulas and exact gap/semigroup cardinality $(g_0(c, d) - 1) / 2$ on $(0, g_0(c, d)]$.

## Source correspondence

- Equation: `ellFrobenius`, `isGreatest_ellFrobenius`.
- Section 1 definitions of $S_\ell(c, d)$, $\mathcal{N}_\ell(c, d)$, and $\pi_{\ell,c,d}$:
  `ellSemigroup`, `ellRestrictedSet`, `ellPrimeCount`.
- Lemma 2.1: `dvd_sub_of_mul_add_eq`.
- Lemma 2.2: `exists_repr_of_twoVarRepCount_eq`,
  `exists_repr_of_twoVarRepCount_eq_succ`.
- Lemma 2.3: `ellPrimeCount_eq_sum_repr`.
- Proposition 2.1 (`\label{prp1}`, definition of $\psi_{\ell,c,d}$) and Section 4 definition of
  $\vartheta_{\ell,c,d}(t)$: `ellPsi`, `ellTheta`, `ellPsi_eq_sum_zero_shift`,
  `ellPsi_eq_sum_pair_ite`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_03997

/-! ### Two-variable representation counts and $\ell$-numerical semigroups -/

/-- Number of nonnegative integer pairs `(x, y)` satisfying `c * x + d * y = n` inside the bounding
box `{0, …, n} × {0, …, n}`. When `0 < c` and `0 < d`, every solution in `ℕ × ℕ` lies inside this
box. -/
def twoVarRepCount (c d n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ c * p.1 + d * p.2 = n).card

/-- Unfolding identity for `twoVarRepCount`. -/
theorem twoVarRepCount_def (c d n : ℕ) :
    twoVarRepCount c d n =
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun p ↦ c * p.1 + d * p.2 = n).card :=
  rfl

/-- Zero always has the unique bounded representation `(0, 0)`. -/
@[simp]
theorem twoVarRepCount_zero (c d : ℕ) : twoVarRepCount c d 0 = 1 := by
  have hsub :
      ((Finset.range 1 ×ˢ Finset.range 1).filter fun p ↦ c * p.1 + d * p.2 = 0) = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_one_iff,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl, rfl⟩, -⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp
  simpa [twoVarRepCount] using congrArg Finset.card hsub

/-- For positive `c` and `d`, `twoVarRepCount c d n` equals the `Set.ncard` of all nonnegative
integer solutions `(x, y) ∈ ℕ × ℕ` to `c * x + d * y = n`. -/
theorem twoVarRepCount_eq_ncard {c d n : ℕ} (hc : 0 < c) (hd : 0 < d) :
    twoVarRepCount c d n = Set.ncard {p : ℕ × ℕ | c * p.1 + d * p.2 = n} := by
  have hset :
      {p : ℕ × ℕ | c * p.1 + d * p.2 = n} =
        ↑((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
          fun p ↦ c * p.1 + d * p.2 = n) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_product, Finset.mem_range]
    constructor
    · intro hxy
      have hx : x ≤ c * x := Nat.le_mul_of_pos_left x hc
      have hy : y ≤ d * y := Nat.le_mul_of_pos_left y hd
      exact ⟨⟨by omega, by omega⟩, hxy⟩
    · exact And.right
  rw [hset, Set.ncard_coe_finset, twoVarRepCount]

/-- For positive `c` and `d`, `n` has at least one representation if and only if `c * x + d * y = n`
is solvable in `ℕ × ℕ`. -/
theorem pos_twoVarRepCount_iff {c d n : ℕ} (hc : 0 < c) (hd : 0 < d) :
    0 < twoVarRepCount c d n ↔ ∃ x y : ℕ, c * x + d * y = n := by
  rw [twoVarRepCount, Finset.card_pos]
  constructor
  · rintro ⟨⟨x, y⟩, hp⟩
    exact ⟨x, y, (Finset.mem_filter.mp hp).2⟩
  · rintro ⟨x, y, hxy⟩
    have hx : x ≤ c * x := Nat.le_mul_of_pos_left x hc
    have hy : y ≤ d * y := Nat.le_mul_of_pos_left y hd
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hxy⟩⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

/-- The `ℓ`-numerical semigroup `S_ℓ(c, d)` of natural numbers admitting strictly more than `ℓ`
representations `c * x + d * y = n` (`x, y ∈ ℕ`). -/
def ellSemigroup (ℓ c d : ℕ) : Set ℕ :=
  {n : ℕ | ℓ < twoVarRepCount c d n}

/-- Unfolding identity for `ellSemigroup`. -/
theorem ellSemigroup_def (ℓ c d : ℕ) :
    ellSemigroup ℓ c d = {n : ℕ | ℓ < twoVarRepCount c d n} :=
  rfl

@[simp, grind =]
theorem mem_ellSemigroup_iff {ℓ c d n : ℕ} :
    n ∈ ellSemigroup ℓ c d ↔ ℓ < twoVarRepCount c d n :=
  Iff.rfl

/-- Membership in `ellSemigroup ℓ c d` is decidable. -/
instance instDecidablePredMemEllSemigroup (ℓ c d : ℕ) :
    DecidablePred (· ∈ ellSemigroup ℓ c d) :=
  fun n ↦ inferInstanceAs (Decidable (ℓ < twoVarRepCount c d n))

/-- For positive `c` and `d`, `S_0(c, d)` equals the additive submonoid generated by `{c, d}`. -/
theorem ellSemigroup_zero_eq {c d : ℕ} (hc : 0 < c) (hd : 0 < d) :
    ellSemigroup 0 c d = (AddSubmonoid.closure {c, d} : Set ℕ) := by
  ext n
  rw [mem_ellSemigroup_iff, pos_twoVarRepCount_iff hc hd, SetLike.mem_coe,
    AddSubmonoid.mem_closure_pair]
  simp_rw [smul_eq_mul, mul_comm _ c, mul_comm _ d]

/-- Adding an element of `S_0(c, d)` shifts solutions injectively, keeping `S_ℓ(c, d)` invariant. -/
theorem add_mem_ellSemigroup {ℓ c d m n : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hm : m ∈ ellSemigroup ℓ c d) (hn : n ∈ ellSemigroup 0 c d) :
    m + n ∈ ellSemigroup ℓ c d := by
  rw [mem_ellSemigroup_iff] at hm ⊢
  obtain ⟨x₁, y₁, hxy₁⟩ := (pos_twoVarRepCount_iff hc hd).mp hn
  let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.1 + x₁, p.2 + y₁)
  have hf_inj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    ext <;> omega
  let Sm := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p ↦ c * p.1 + d * p.2 = m
  let Smn :=
    (Finset.range (m + n + 1) ×ˢ Finset.range (m + n + 1)).filter fun p ↦ c * p.1 + d * p.2 = m + n
  have hsub : Sm.image f ⊆ Smn := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨x, y⟩, hp, rfl⟩
    have hpm : c * x + d * y = m := (Finset.mem_filter.mp hp).2
    have hsum : c * (x + x₁) + d * (y + y₁) = m + n := by
      calc
        c * (x + x₁) + d * (y + y₁) = (c * x + d * y) + (c * x₁ + d * y₁) := by ring
        _ = m + n := by rw [hpm, hxy₁]
    have hx : x + x₁ ≤ c * (x + x₁) := Nat.le_mul_of_pos_left (x + x₁) hc
    have hy : y + y₁ ≤ d * (y + y₁) := Nat.le_mul_of_pos_left (y + y₁) hd
    dsimp only [f]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ?_, hsum⟩
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hcard : Sm.card ≤ Smn.card := by
    rw [← Finset.card_image_of_injective Sm hf_inj]
    exact Finset.card_le_card hsub
  exact lt_of_lt_of_le hm hcard

/-! ### The $\ell$-Frobenius number and elementary bounds -/

/-- Closed formula `g_ℓ(c, d) = (ℓ + 1) * c * d - c - d` for the two-generator `ℓ`-Frobenius
number. -/
def ellFrobenius (ℓ c d : ℕ) : ℕ :=
  (ℓ + 1) * c * d - c - d

/-- Unfolding identity for `ellFrobenius`. -/
theorem ellFrobenius_def (ℓ c d : ℕ) :
    ellFrobenius ℓ c d = (ℓ + 1) * c * d - c - d :=
  rfl

/-- At `ℓ = 0`, `ellFrobenius 0 c d` specializes to the classical Sylvester formula
`c * d - c - d`. -/
theorem ellFrobenius_zero_def (c d : ℕ) :
    ellFrobenius 0 c d = c * d - c - d := by
  simp [ellFrobenius]

/-- For `1 < c` and `1 < d`, `g_ℓ(c, d) = ℓ * c * d + g_0(c, d)`. -/
theorem ellFrobenius_eq_add {ℓ c d : ℕ} (hc : 1 < c) (hd : 1 < d) :
    ellFrobenius ℓ c d = ℓ * c * d + ellFrobenius 0 c d := by
  have hcd : c + d ≤ c * d := Nat.add_le_mul hc hd
  have hexp : (ℓ + 1) * c * d = ℓ * c * d + c * d := by ring
  rw [ellFrobenius_def, ellFrobenius_zero_def, hexp]
  omega

/-- Integer-cast formula `(g_ℓ(c, d) : ℤ) = (ℓ + 1) * c * d - c - d` for `1 < c` and `1 < d`. -/
theorem ellFrobenius_cast_int {ℓ c d : ℕ} (hc : 1 < c) (hd : 1 < d) :
    (ellFrobenius ℓ c d : ℤ) = ((ℓ : ℤ) + 1) * c * d - c - d := by
  have hcd : c + d ≤ c * d := Nat.add_le_mul hc hd
  have hle : c + d ≤ (ℓ + 1) * c * d := by
    calc
      c + d ≤ 1 * (c * d) := by simpa using hcd
      _ ≤ (ℓ + 1) * (c * d) := Nat.mul_le_mul_right (c * d) (by omega)
      _ = (ℓ + 1) * c * d := (mul_assoc (ℓ + 1) c d).symm
  rw [ellFrobenius_def, Nat.sub_sub]
  zify [hle]
  ring

/-- For `1 < c < d`, the classical Frobenius number satisfies `1 ≤ g_0(c, d)`. -/
theorem one_le_ellFrobenius_zero {c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    1 ≤ ellFrobenius 0 c d := by
  rw [ellFrobenius_zero_def]
  have hprod : 2 * d ≤ c * d := Nat.mul_le_mul_right d hc
  omega

/-- For `3 ≤ c < d`, the classical Frobenius number satisfies `5 ≤ g_0(c, d)`. -/
theorem five_le_ellFrobenius_zero {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    5 ≤ ellFrobenius 0 c d := by
  rw [ellFrobenius_zero_def]
  have hprod : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
  omega

/-- For `3 ≤ c < d`, the product `c * d` is bounded by `3 * g_0(c, d)`. -/
theorem mul_le_three_mul_ellFrobenius_zero {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    c * d ≤ 3 * ellFrobenius 0 c d := by
  rw [ellFrobenius_zero_def]
  have hcd_le : c + d ≤ c * d := Nat.add_le_mul (by omega) (by omega)
  have h1 : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
  have h2 : c * 4 ≤ c * d := Nat.mul_le_mul_left c (by omega)
  omega

/-- For `3 ≤ c < d`, the larger generator `d` is strictly smaller than `g_0(c, d)`. -/
theorem ellFrobenius_zero_ge_d {c d : ℕ} (hc : 3 ≤ c) (hcd : c < d) :
    d < ellFrobenius 0 c d := by
  rw [ellFrobenius_zero_def]
  have hprod : 3 * d ≤ c * d := Nat.mul_le_mul_right d hc
  omega

/-! ### Restricted semigroup slice and prime-counting sums -/

/-- The finite restricted set `\mathcal{N}_ℓ(c, d) = {n ≤ g_ℓ(c, d) | n ∈ S_ℓ(c, d)}`. -/
def ellRestrictedSet (ℓ c d : ℕ) : Finset ℕ :=
  (Finset.Iic (ellFrobenius ℓ c d)).filter (fun n ↦ ℓ < twoVarRepCount c d n)

/-- Unfolding identity for `ellRestrictedSet`. -/
theorem ellRestrictedSet_def (ℓ c d : ℕ) :
    ellRestrictedSet ℓ c d =
      (Finset.Iic (ellFrobenius ℓ c d)).filter (fun n ↦ ℓ < twoVarRepCount c d n) :=
  rfl

@[simp, grind =]
theorem mem_ellRestrictedSet_iff {ℓ c d n : ℕ} :
    n ∈ ellRestrictedSet ℓ c d ↔ n ≤ ellFrobenius ℓ c d ∧ ℓ < twoVarRepCount c d n := by
  simp [ellRestrictedSet]

/-- Number of primes `π_{ℓ,c,d}` belonging to `\mathcal{N}_ℓ(c, d)`. -/
def ellPrimeCount (ℓ c d : ℕ) : ℕ :=
  ((ellRestrictedSet ℓ c d).filter Nat.Prime).card

/-- Unfolding identity for `ellPrimeCount`. -/
theorem ellPrimeCount_def (ℓ c d : ℕ) :
    ellPrimeCount ℓ c d = ((ellRestrictedSet ℓ c d).filter Nat.Prime).card :=
  rfl

/-- Weighted Chebyshev sum `ψ_{ℓ,c,d}` of the von Mangoldt function over integers in
`(ℓ c d, g_ℓ(c, d)]` representable as `ℓ c d + c x₀ + d y₀` with `x₀ ≤ d` and `y₀ ≤ c`. -/
noncomputable def ellPsi (ℓ c d : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
      (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
    ArithmeticFunction.vonMangoldt n

/-- Unfolding identity for `ellPsi`. -/
theorem ellPsi_def (ℓ c d : ℕ) :
    ellPsi ℓ c d =
      ∑ n ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt n :=
  rfl

/-- The weighted Chebyshev sum `ellPsi ℓ c d` is nonnegative. -/
theorem ellPsi_nonneg (ℓ c d : ℕ) : 0 ≤ ellPsi ℓ c d :=
  Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg

/-- Truncated prime-logarithm sum `ϑ_{ℓ,c,d}(t)` over primes `p` in `(ℓ c d, ⌊t⌋₊]` with
`p ≤ g_ℓ(c, d)` representable as `ℓ c d + c x₀ + d y₀` (`x₀ ≤ d`, `y₀ ≤ c`). -/
noncomputable def ellTheta (ℓ c d : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (ℓ * c * d) ⌊t⌋₊).filter
      (fun p ↦ p.Prime ∧ p ≤ ellFrobenius ℓ c d ∧
        ∃ x₀ ≤ d, ∃ y₀ ≤ c, p = ℓ * c * d + c * x₀ + d * y₀),
    Real.log p

/-- Unfolding identity for `ellTheta`. -/
theorem ellTheta_def (ℓ c d : ℕ) (t : ℝ) :
    ellTheta ℓ c d t =
      ∑ p ∈ (Finset.Ioc (ℓ * c * d) ⌊t⌋₊).filter
          (fun p ↦ p.Prime ∧ p ≤ ellFrobenius ℓ c d ∧
            ∃ x₀ ≤ d, ∃ y₀ ≤ c, p = ℓ * c * d + c * x₀ + d * y₀),
        Real.log p :=
  rfl

/-- The prime-logarithm sum `ellTheta ℓ c d t` is nonnegative. -/
theorem ellTheta_nonneg (ℓ c d : ℕ) (t : ℝ) : 0 ≤ ellTheta ℓ c d t := by
  refine Finset.sum_nonneg fun p hp ↦ ?_
  have hprime : p.Prime := (Finset.mem_filter.mp hp).2.1
  exact Real.log_nonneg (Nat.one_le_cast.mpr hprime.pos)

/-- Below `ℓ * c * d`, the truncated prime-logarithm sum `ellTheta ℓ c d t` vanishes. -/
theorem ellTheta_of_le {ℓ c d : ℕ} {t : ℝ} (ht : t ≤ (ℓ * c * d : ℕ)) :
    ellTheta ℓ c d t = 0 := by
  have hfl : ⌊t⌋₊ ≤ ℓ * c * d := Nat.floor_le_of_le ht
  simp [ellTheta, Finset.Ioc_eq_empty_of_le hfl]

/-- For `t ≤ g_ℓ(c, d)`, the upper bound `p ≤ g_ℓ(c, d)` inside `ellTheta` is automatic. -/
theorem ellTheta_eq_of_le_ellFrobenius {ℓ c d : ℕ} {t : ℝ} (ht : t ≤ ellFrobenius ℓ c d) :
    ellTheta ℓ c d t =
      ∑ p ∈ (Finset.Ioc (ℓ * c * d) ⌊t⌋₊).filter
          (fun p ↦ p.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, p = ℓ * c * d + c * x₀ + d * y₀),
        Real.log p := by
  have hfl : ⌊t⌋₊ ≤ ellFrobenius ℓ c d := Nat.floor_le_of_le ht
  rw [ellTheta_def]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun ⟨hp, hpr, _, hex⟩ ↦ ⟨hp, hpr, hex⟩,
    fun ⟨hp, hpr, hex⟩ ↦ ⟨hp, hpr, hp.2.trans hfl, hex⟩⟩

/-- Evaluation of `ellTheta` at `t = g_ℓ(c, d)`. -/
theorem ellTheta_at_ellFrobenius (ℓ c d : ℕ) :
    ellTheta ℓ c d (ellFrobenius ℓ c d) =
      ∑ p ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun p ↦ p.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, p = ℓ * c * d + c * x₀ + d * y₀),
        Real.log p := by
  rw [ellTheta_eq_of_le_ellFrobenius le_rfl, Nat.floor_natCast]

/-- Exact difference between `ellPsi ℓ c d` and `ellTheta ℓ c d (ellFrobenius ℓ c d)` as a sum over
composite prime powers. -/
theorem ellPsi_sub_ellTheta_at_ellFrobenius (ℓ c d : ℕ) :
    ellPsi ℓ c d - ellTheta ℓ c d (ellFrobenius ℓ c d) =
      ∑ n ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ ¬ n.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt n := by
  let S := (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
    fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀
  have hpsi : ellPsi ℓ c d = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := rfl
  have htheta :
      ellTheta ℓ c d (ellFrobenius ℓ c d) =
        ∑ p ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt p := by
    rw [ellTheta_at_ellFrobenius]
    have hflt :
        (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
            (fun p ↦ p.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, p = ℓ * c * d + c * x₀ + d * y₀) =
          S.filter Nat.Prime := by
      ext p
      simp only [S, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
    rw [hflt]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2).symm
  have hnot :
      (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ ¬ n.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀) =
        S.filter (fun n ↦ ¬ n.Prime) := by
    ext n
    simp only [S, Finset.mem_filter]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2, h3⟩⟩
  rw [hpsi, htheta, hnot]
  have hsplit := Finset.sum_filter_add_sum_filter_not S Nat.Prime ArithmeticFunction.vonMangoldt
  linarith

/-- `ellTheta` at `g_ℓ(c, d)` is bounded above by `ellPsi`. -/
theorem ellTheta_at_ellFrobenius_le_ellPsi (ℓ c d : ℕ) :
    ellTheta ℓ c d (ellFrobenius ℓ c d) ≤ ellPsi ℓ c d := by
  have hdiff := ellPsi_sub_ellTheta_at_ellFrobenius ℓ c d
  have hnonneg :
      0 ≤ ∑ n ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ ¬ n.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  linarith

/-! ### Divisibility, uniqueness, and canonical parameterization of representations -/

/-- If `c * x + d * y = c * x' + d * y'` with `c` and `d` coprime, then `c` divides `y - y'` and
`d` divides `x - x'` in `ℤ`. -/
theorem dvd_sub_of_mul_add_eq {c d x y x' y' : ℕ} (hcop : Nat.Coprime c d)
    (h : c * x + d * y = c * x' + d * y') :
    (c : ℤ) ∣ (y : ℤ) - y' ∧ (d : ℤ) ∣ (x : ℤ) - x' := by
  have hz : (c : ℤ) * x + d * y = c * x' + d * y' := by exact_mod_cast h
  have hcop_int : IsCoprime (c : ℤ) (d : ℤ) := hcop.isCoprime
  constructor
  · refine hcop_int.dvd_of_dvd_mul_left ?_
    exact ⟨(x' : ℤ) - x, by linarith⟩
  · refine hcop_int.symm.dvd_of_dvd_mul_left ?_
    exact ⟨(y' : ℤ) - y, by linarith⟩

/-- Representations `c * x + d * y` with `x < d` and `y < c` are unique when `c` and `d` are
coprime. -/
theorem unique_repr_lt {c d x y x' y' : ℕ} (hcop : Nat.Coprime c d)
    (hx : x < d) (hy : y < c) (hx' : x' < d) (hy' : y' < c)
    (h : c * x + d * y = c * x' + d * y') :
    x = x' ∧ y = y' := by
  obtain ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ := dvd_sub_of_mul_add_eq hcop h
  have hkx : m = 0 := by
    rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · exfalso
      nlinarith
    · rfl
    · exfalso
      nlinarith
  have hky : k = 0 := by
    rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
    · exfalso
      nlinarith
    · rfl
    · exfalso
      nlinarith
  subst hkx hky
  omega

/-- Every integer of the form `k * c * d + c * x₀ + d * y₀` with coprime `c, d` and `x₀ < d`,
`y₀ < c` has exactly `k + 1` nonnegative representations. -/
theorem twoVarRepCount_mul_add_eq {c d k x₀ y₀ : ℕ} (hcop : Nat.Coprime c d)
    (hx₀ : x₀ < d) (hy₀ : y₀ < c) :
    twoVarRepCount c d (k * c * d + c * x₀ + d * y₀) = k + 1 := by
  have hc0 : 0 < c := Nat.zero_lt_of_lt hy₀
  have hd0 : 0 < d := Nat.zero_lt_of_lt hx₀
  set n := k * c * d + c * x₀ + d * y₀
  let f : ℕ → ℕ × ℕ := fun j ↦ (x₀ + j * d, y₀ + (k - j) * c)
  have hf_inj : Set.InjOn f (Finset.range (k + 1)) := by
    intro j₁ _ j₂ _ h
    simp only [f, Prod.mk.injEq] at h
    exact Nat.mul_right_cancel hd0 (by omega)
  have hset :
      ((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun p ↦ c * p.1 + d * p.2 = n) = (Finset.range (k + 1)).image f := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨-, hxy⟩
      have hxy' : c * x + d * y = c * x₀ + d * (k * c + y₀) := by
        calc
          c * x + d * y = k * c * d + c * x₀ + d * y₀ := hxy
          _ = c * x₀ + d * (k * c + y₀) := by ring
      obtain ⟨-, ⟨j_int, hj_int⟩⟩ := dvd_sub_of_mul_add_eq hcop hxy'
      have hj_nonneg : 0 ≤ j_int := by nlinarith
      lift j_int to ℕ using hj_nonneg
      rw [mul_comm] at hj_int
      have hx_eq : x = x₀ + j_int * d := by
        have hxz : (x : ℤ) = (x₀ + j_int * d : ℕ) := by push_cast; linarith
        exact_mod_cast hxz
      have hy_int : (d : ℤ) * ((y : ℤ) - y₀ - ((k : ℤ) - j_int) * c) = 0 := by
        have hz : (c : ℤ) * x + d * y = (k : ℤ) * c * d + c * x₀ + d * y₀ := by exact_mod_cast hxy
        have hxz : (x : ℤ) = x₀ + (j_int : ℤ) * d := by exact_mod_cast hx_eq
        rw [hxz] at hz
        linarith
      have hy_rel : (y : ℤ) - y₀ = ((k : ℤ) - j_int) * c := by
        rcases mul_eq_zero.mp hy_int with hd_zero | hsub_zero
        · exfalso
          omega
        · linarith
      have hj_le : j_int ≤ k := by nlinarith
      have hy_eq : y = y₀ + (k - j_int) * c := by
        have hcast : ((y : ℤ)) = (y₀ + (k - j_int) * c : ℕ) := by
          push_cast [hj_le]
          linarith
        exact_mod_cast hcast
      exact ⟨j_int, by omega, Prod.ext hx_eq.symm hy_eq.symm⟩
    · rintro ⟨j, hj, hfj⟩
      rcases Prod.mk.inj hfj.symm with ⟨rfl, rfl⟩
      have hsum : c * (x₀ + j * d) + d * (y₀ + (k - j) * c) = n := by
        have hjk : j + (k - j) = k := by omega
        calc
          c * (x₀ + j * d) + d * (y₀ + (k - j) * c)
              = (j + (k - j)) * c * d + c * x₀ + d * y₀ := by ring
          _ = n := by rw [hjk]
      have hxb : x₀ + j * d ≤ c * (x₀ + j * d) := Nat.le_mul_of_pos_left _ hc0
      have hyb : y₀ + (k - j) * c ≤ d * (y₀ + (k - j) * c) := Nat.le_mul_of_pos_left _ hd0
      exact ⟨⟨by omega, by omega⟩, hsum⟩
  rw [twoVarRepCount, hset, Finset.card_image_of_injOn hf_inj, Finset.card_range]

/-- If `n` has `ℓ + 1` nonnegative representations (`ℓ ≥ 0`) with coprime positive `c, d`, then
`n = ℓ * c * d + c * x₀ + d * y₀` for some `x₀ ≤ d - 1` and `y₀ ≤ c - 1`. -/
theorem exists_repr_of_twoVarRepCount_eq_succ {c d n ℓ : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hcop : Nat.Coprime c d) (hrep : twoVarRepCount c d n = ℓ + 1) :
    ∃ x₀ ≤ d - 1, ∃ y₀ ≤ c - 1, n = ℓ * c * d + c * x₀ + d * y₀ := by
  have hpos : 0 < twoVarRepCount c d n := by omega
  obtain ⟨x, y, hxy⟩ := (pos_twoVarRepCount_iff hc hd).mp hpos
  let x₀ := x % d
  let q := x / d * c + y
  let m := q / c
  let y₀ := q % c
  have hx₀ : x₀ < d := Nat.mod_lt x hd
  have hy₀ : y₀ < c := Nat.mod_lt q hc
  have hx_div : d * (x / d) + x₀ = x := Nat.div_add_mod x d
  have hq_div : c * m + y₀ = q := Nat.div_add_mod q c
  have hn_eq : n = m * c * d + c * x₀ + d * y₀ := by
    calc
      n = c * (d * (x / d) + x₀) + d * y := by rw [hx_div, hxy]
      _ = c * x₀ + d * q := by simp only [q]; ring
      _ = c * x₀ + d * (c * m + y₀) := by rw [hq_div]
      _ = m * c * d + c * x₀ + d * y₀ := by ring
  have hm_eq : m = ℓ := by
    have hcount := twoVarRepCount_mul_add_eq (k := m) hcop hx₀ hy₀
    rw [← hn_eq, hrep] at hcount
    omega
  subst hm_eq
  exact ⟨x₀, by omega, y₀, by omega, hn_eq⟩

/-- Canonical integer parameterization for any exact representation count `ℓ ≥ 0`: if `n` has
exactly `ℓ` nonnegative representations with coprime `1 < c < d`, then
`(n : ℤ) = (ℓ - 1) * c * d + c * x₀ + d * y₀` for some `x₀ ≤ d - 1` and `y₀ ≤ c - 1`. -/
theorem exists_repr_of_twoVarRepCount_eq {c d n ℓ : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hrep : twoVarRepCount c d n = ℓ) :
    ∃ x₀ ≤ d - 1, ∃ y₀ ≤ c - 1,
      (n : ℤ) = ((ℓ : ℤ) - 1) * c * d + c * x₀ + d * y₀ := by
  have hd : 1 < d := hc.trans hcd
  rcases ℓ with _ | k
  · have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hrep
    have hgt : c * d - c - d < n + c * d := by omega
    have hmem : n + c * d ∈ AddSubmonoid.closure {c, d} :=
      (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hc hd)).2 (n + c * d) hgt
    rw [ ← SetLike.mem_coe, ← ellSemigroup_zero_eq (by omega) (by omega),
      mem_ellSemigroup_iff, pos_twoVarRepCount_iff (by omega) (by omega)] at hmem
    obtain ⟨x₀, y₀, hxy₀⟩ := hmem
    have hx₀ : x₀ < d := by
      by_contra hge
      push Not at hge
      have hpos : 0 < twoVarRepCount c d n := by
        rw [pos_twoVarRepCount_iff (by omega) (by omega)]
        refine ⟨x₀ - d, y₀, ?_⟩
        have hmul : c * d ≤ c * x₀ := Nat.mul_le_mul_left c hge
        zify [hmul, hge] at hxy₀ ⊢
        linarith
      omega
    have hy₀ : y₀ < c := by
      by_contra hge
      push Not at hge
      have hpos : 0 < twoVarRepCount c d n := by
        rw [pos_twoVarRepCount_iff (by omega) (by omega)]
        refine ⟨x₀, y₀ - c, ?_⟩
        have hmul : d * c ≤ d * y₀ := Nat.mul_le_mul_left d hge
        zify [hmul, hge] at hxy₀ ⊢
        linarith
      omega
    refine ⟨x₀, by omega, y₀, by omega, ?_⟩
    have hz : (c : ℤ) * x₀ + d * y₀ = n + c * d := by exact_mod_cast hxy₀
    have hgoal : ((0 : ℤ) - 1) * c * d + c * x₀ + d * y₀ = -(c * d : ℤ) + (c * x₀ + d * y₀) := by
      ring
    push_cast
    linarith
  · obtain ⟨x₀, hx₀, y₀, hy₀, hn_eq⟩ :=
      exists_repr_of_twoVarRepCount_eq_succ (by omega) (by omega) hcop hrep
    refine ⟨x₀, hx₀, y₀, hy₀, ?_⟩
    have hz : (n : ℤ) = (k : ℤ) * c * d + c * x₀ + d * y₀ := by exact_mod_cast hn_eq
    push_cast
    linarith

/-- For coprime `1 < c` and `1 < d`, the `ℓ`-Frobenius number `g_ℓ(c, d)` has exactly `ℓ`
representations. -/
theorem twoVarRepCount_ellFrobenius {ℓ c d : ℕ} (hc : 1 < c) (hd : 1 < d)
    (hcop : Nat.Coprime c d) :
    twoVarRepCount c d (ellFrobenius ℓ c d) = ℓ := by
  rcases ℓ with _ | k
  · rw [ellFrobenius_zero_def]
    by_contra hne
    have hpos : 0 < twoVarRepCount c d (c * d - c - d) := Nat.pos_of_ne_zero hne
    have hmem : c * d - c - d ∈ AddSubmonoid.closure {c, d} := by
      rw [← SetLike.mem_coe, ← ellSemigroup_zero_eq (by omega) (by omega), mem_ellSemigroup_iff]
      exact hpos
    exact (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop hc hd)).1 hmem
  · have hform : ellFrobenius (k + 1) c d = k * c * d + c * (d - 1) + d * (c - 1) := by
      have hz : (ellFrobenius (k + 1) c d : ℤ) =
          (k * c * d + c * (d - 1) + d * (c - 1) : ℕ) := by
        rw [ellFrobenius_cast_int hc hd]
        push_cast [show 1 ≤ d by omega, show 1 ≤ c by omega]
        ring
      exact_mod_cast hz
    rw [hform]
    exact twoVarRepCount_mul_add_eq hcop (by omega) (by omega)

/-- For coprime `1 < c < d`, `g_ℓ(c, d) = (ℓ + 1) * c * d - c - d` is the greatest natural number
outside the `ℓ`-numerical semigroup `S_ℓ(c, d)`. -/
theorem isGreatest_ellFrobenius {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) :
    IsGreatest {n : ℕ | n ∉ ellSemigroup ℓ c d} (ellFrobenius ℓ c d) := by
  have hd : 1 < d := hc.trans hcd
  refine ⟨?_, ?_⟩
  · simp [twoVarRepCount_ellFrobenius hc hd hcop]
  · intro n hn
    simp only [Set.mem_ofPred_eq, mem_ellSemigroup_iff, not_lt] at hn
    obtain ⟨x₀, hx₀, y₀, hy₀, hrepr⟩ := exists_repr_of_twoVarRepCount_eq hc hcd hcop rfl (n := n)
    have hle_int : (n : ℤ) ≤ ellFrobenius ℓ c d := by
      rw [ellFrobenius_cast_int hc hd, hrepr]
      have hk : (twoVarRepCount c d n : ℤ) ≤ ℓ := by exact_mod_cast hn
      have hx : (x₀ : ℤ) ≤ (d : ℤ) - 1 := by omega
      have hy : (y₀ : ℤ) ≤ (c : ℤ) - 1 := by omega
      have hcd_nonneg : (0 : ℤ) ≤ (c : ℤ) * d := by positivity
      nlinarith
    exact_mod_cast hle_int

/-! ### Shifted prime count, Chebyshev identities, and Sylvester duality -/

/-- Any solution `c * x + d * y ≤ g_0(c, d)` with `1 < c` and `1 < d` strictly satisfies `x < d`
and `y < c`. -/
theorem lt_of_add_mul_le_ellFrobenius_zero {c d x y : ℕ} (hc : 1 < c) (hd : 1 < d)
    (h : c * x + d * y ≤ ellFrobenius 0 c d) :
    x < d ∧ y < c := by
  have hcd_le : c + d ≤ c * d := Nat.add_le_mul hc hd
  have hlt : c * x + d * y < c * d := by
    rw [ellFrobenius_zero_def] at h
    omega
  constructor
  · by_contra hx
    push Not at hx
    have hmul : c * d ≤ c * x := Nat.mul_le_mul_left c hx
    omega
  · by_contra hy
    push Not at hy
    have hmul : c * d ≤ d * y := by
      simpa only [mul_comm d c] using Nat.mul_le_mul_left d hy
    omega

/-- Representation formula for `π_{ℓ,c,d}` as a sum over primes `n ∈ (ℓ c d, g_ℓ(c, d)]` of the
form `ℓ c d + c x₀ + d y₀` (`x₀ ≤ d`, `y₀ ≤ c`). -/
theorem ellPrimeCount_eq_sum_repr {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ellPrimeCount ℓ c d =
      ∑ _ ∈ (Finset.Ioc (ℓ * c * d) (ellFrobenius ℓ c d)).filter
          (fun n ↦ n.Prime ∧ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = ℓ * c * d + c * x₀ + d * y₀),
        1 := by
  have hd : 1 < d := hc.trans hcd
  rw [ellPrimeCount_def, Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  ext n
  simp only [Finset.mem_filter, mem_ellRestrictedSet_iff, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hn_le, hn_rep⟩, hn_prime⟩
    set m := twoVarRepCount c d n with hm_def
    have hm_pos : ℓ + 1 ≤ m := hn_rep
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨x₀, hx₀, y₀, hy₀, hn_eq⟩ :=
      exists_repr_of_twoVarRepCount_eq_succ (by omega) (by omega) hcop (hm_def.symm.trans hk)
    have hcd_le : c + d ≤ c * d := Nat.add_le_mul hc hd
    have hk_eq : k = ℓ := by
      by_contra hne
      have hk_gt : ℓ + 1 ≤ k := by omega
      have hbig : (ℓ + 1) * c * d ≤ n := by
        calc
          (ℓ + 1) * c * d ≤ k * c * d := Nat.mul_le_mul_right d (Nat.mul_le_mul_right c hk_gt)
          _ ≤ k * c * d + c * x₀ + d * y₀ := by omega
          _ = n := hn_eq.symm
      rw [ellFrobenius_def] at hn_le
      have hpos_cd : c + d ≤ (ℓ + 1) * c * d := by
        calc
          c + d ≤ 1 * (c * d) := by simpa using hcd_le
          _ ≤ (ℓ + 1) * (c * d) := Nat.mul_le_mul_right (c * d) (by omega)
          _ = (ℓ + 1) * c * d := (mul_assoc (ℓ + 1) c d).symm
      omega
    subst k
    have hn_gt : ℓ * c * d < n := by
      have hge : ℓ * c * d ≤ n := by omega
      rcases hge.eq_or_lt with heq | hlt
      · exfalso
        rw [← heq] at hn_prime
        rcases ℓ with _ | j
        · simp only [zero_mul] at hn_prime
          exact Nat.not_prime_zero hn_prime
        · have h1 : 1 < (j + 1) * c := by nlinarith
          exact Nat.not_prime_mul h1.ne' hd.ne' hn_prime
      · exact hlt
    exact ⟨⟨hn_gt, hn_le⟩, hn_prime, x₀, by omega, y₀, by omega, hn_eq⟩
  · rintro ⟨⟨-, hn_le⟩, hn_prime, x₀, -, y₀, -, rfl⟩
    have hsub : c * x₀ + d * y₀ ≤ ellFrobenius 0 c d := by
      have hadd := ellFrobenius_eq_add (ℓ := ℓ) hc hd
      omega
    obtain ⟨hx₀_lt, hy₀_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd hsub
    have hcount := twoVarRepCount_mul_add_eq (k := ℓ) hcop hx₀_lt hy₀_lt
    exact ⟨⟨hn_le, by omega⟩, hn_prime⟩

/-- For coprime `1 < c < d`, `ℓ * c * d` is never a prime power, so `Λ(ℓ * c * d) = 0`. -/
theorem vonMangoldt_ell_mul_c_mul_d {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ArithmeticFunction.vonMangoldt (ℓ * c * d) = 0 := by
  have hd : 1 < d := hc.trans hcd
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpp
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, _, hpk⟩ := hpp
  obtain ⟨q₁, hq₁_prime, hq₁_dvd⟩ := Nat.exists_prime_and_dvd hc.ne'
  obtain ⟨q₂, hq₂_prime, hq₂_dvd⟩ := Nat.exists_prime_and_dvd hd.ne'
  have hq₁_p : q₁ = p := by
    have hdvd_pow : q₁ ∣ p ^ k := by
      rw [hpk]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hq₁_dvd ℓ) d
    exact (Nat.prime_dvd_prime_iff_eq hq₁_prime hp).mp (hq₁_prime.dvd_of_dvd_pow hdvd_pow)
  have hq₂_p : q₂ = p := by
    have hdvd_pow : q₂ ∣ p ^ k := by
      rw [hpk]
      exact dvd_mul_of_dvd_right hq₂_dvd (ℓ * c)
    exact (Nat.prime_dvd_prime_iff_eq hq₂_prime hp).mp (hq₂_prime.dvd_of_dvd_pow hdvd_pow)
  subst hq₁_p
  rw [hq₂_p] at hq₂_dvd
  exact hq₁_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hq₁_dvd hq₂_dvd)

/-- Every representable `n ≤ g_0(c, d)` admits a unique pair `(x, y)` in `[0, d] × [0, c]`, which
moreover satisfies `x < d` and `y < c`. -/
theorem exists_unique_pair_of_le_ellFrobenius_zero {c d n : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hn : n ≤ ellFrobenius 0 c d)
    (hrep : ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀) :
    ∃! p : ℕ × ℕ, p.1 ≤ d ∧ p.2 ≤ c ∧ n = c * p.1 + d * p.2 := by
  have hd : 1 < d := hc.trans hcd
  obtain ⟨x₀, hx₀, y₀, hy₀, rfl⟩ := hrep
  refine ⟨(x₀, y₀), ⟨hx₀, hy₀, rfl⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨-, -, hxy⟩
  obtain ⟨hx₀_lt, hy₀_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd hn
  obtain ⟨hx_lt, hy_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd (hxy ▸ hn)
  obtain ⟨rfl, rfl⟩ := unique_repr_lt hcop hx_lt hy_lt hx₀_lt hy₀_lt hxy.symm
  rfl

/-- Every representable `n ∈ (0, g_0(c, d)]` admits a unique nonzero pair `(x, y)` in
`[0, d] × [0, c]`, and this pair satisfies `x < d` and `y < c`. -/
theorem exists_unique_pair_of_mem_Ioc_ellFrobenius_zero {c d n : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) (hn : n ∈ Finset.Ioc 0 (ellFrobenius 0 c d))
    (hrep : ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀) :
    ∃! p : ℕ × ℕ, p.1 ≤ d ∧ p.2 ≤ c ∧ p ≠ (0, 0) ∧ n = c * p.1 + d * p.2 := by
  obtain ⟨hn_pos, hn_le⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨p₀, ⟨hp₁, hp₂, hp_eq⟩, huniq⟩ :=
    exists_unique_pair_of_le_ellFrobenius_zero hc hcd hcop hn_le hrep
  have hp_ne : p₀ ≠ (0, 0) := by
    rintro rfl
    simp at hp_eq
    omega
  refine ⟨p₀, ⟨hp₁, hp₂, hp_ne, hp_eq⟩, ?_⟩
  rintro p ⟨hq₁, hq₂, -, hq_eq⟩
  exact huniq p ⟨hq₁, hq₂, hq_eq⟩

/-- Shifting by `ℓ * c * d` rewrites `ellPsi ℓ c d` as a sum over `n ∈ (0, g_0(c, d)]`. -/
theorem ellPsi_eq_sum_zero_shift {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    ellPsi ℓ c d =
      ∑ n ∈ (Finset.Ioc 0 (ellFrobenius 0 c d)).filter
          (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt (ℓ * c * d + n) := by
  have hd : 1 < d := hc.trans hcd
  have hg : ellFrobenius ℓ c d = ℓ * c * d + ellFrobenius 0 c d := ellFrobenius_eq_add hc hd
  rw [ellPsi_def]
  refine (Finset.sum_nbij (fun n ↦ ℓ * c * d + n) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    rcases hn with ⟨⟨hn_pos, hn_le⟩, x₀, hx₀, y₀, hy₀, rfl⟩
    exact ⟨⟨by omega, by omega⟩, x₀, hx₀, y₀, hy₀, by ring⟩
  · intro n₁ _ n₂ _ h
    dsimp only at h
    omega
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, Set.mem_image] at hm ⊢
    rcases hm with ⟨⟨hm_gt, hm_le⟩, x₀, hx₀, y₀, hy₀, rfl⟩
    exact ⟨c * x₀ + d * y₀, ⟨⟨by omega, by omega⟩, x₀, hx₀, y₀, hy₀, rfl⟩, by ring⟩

/-- Extending the shifted sum to `0 ≤ n ≤ g_0(c, d)` leaves `ellPsi ℓ c d` unchanged since
`Λ(ℓ * c * d) = 0`. -/
theorem ellPsi_eq_sum_Iic_zero_shift {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    ellPsi ℓ c d =
      ∑ n ∈ (Finset.Iic (ellFrobenius 0 c d)).filter
          (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀),
        ArithmeticFunction.vonMangoldt (ℓ * c * d + n) := by
  rw [ellPsi_eq_sum_zero_shift hc hcd]
  let P : ℕ → Prop := fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀
  have h0_mem : 0 ∈ (Finset.Iic (ellFrobenius 0 c d)).filter P := by
    simp only [Finset.mem_filter, Finset.mem_Iic, zero_le, true_and, P]
    exact ⟨0, Nat.zero_le d, 0, Nat.zero_le c, by simp⟩
  have herase :
      ((Finset.Iic (ellFrobenius 0 c d)).filter P).erase 0 =
        (Finset.Ioc 0 (ellFrobenius 0 c d)).filter P := by
    ext n
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Iic, Finset.mem_Ioc]
    constructor
    · rintro ⟨hne, hn_le, hp⟩
      exact ⟨⟨Nat.pos_of_ne_zero hne, hn_le⟩, hp⟩
    · rintro ⟨⟨hn_pos, hn_le⟩, hp⟩
      exact ⟨hn_pos.ne', hn_le, hp⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, herase, add_zero, vonMangoldt_ell_mul_c_mul_d hc hcd hcop,
    zero_add]

/-- Exact double-sum representation of `ellPsi ℓ c d` over `(x, y) ∈ [0, d] × [0, c]` cut off by
`c * x + d * y ≤ g_0(c, d)`, matching the orthogonality integral `∫_0^1 f(α) h(-α) dα` with zero
discretization error. -/
theorem ellPsi_eq_sum_pair_ite {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) :
    ellPsi ℓ c d =
      ∑ x ∈ Finset.Icc 0 d, ∑ y ∈ Finset.Icc 0 c,
        if c * x + d * y ≤ ellFrobenius 0 c d then
          ArithmeticFunction.vonMangoldt (ℓ * c * d + (c * x + d * y))
        else 0 := by
  rw [ellPsi_eq_sum_Iic_zero_shift hc hcd hcop, ← Finset.sum_product']
  simp_rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun p : ℕ × ℕ ↦ c * p.1 + d * p.2) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le, true_and,
      Finset.mem_Iic] at hp ⊢
    exact ⟨hp.2, x, hp.1.1, y, hp.1.2, rfl⟩
  · intro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ hsum
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, zero_le,
      true_and] at hp₁ hp₂
    have hd : 1 < d := hc.trans hcd
    obtain ⟨hx₁_lt, hy₁_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd hp₁.2
    obtain ⟨hx₂_lt, hy₂_lt⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd hp₂.2
    obtain ⟨rfl, rfl⟩ := unique_repr_lt hcop hx₁_lt hy₁_lt hx₂_lt hy₂_lt hsum
    rfl
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Iic, Set.mem_image, Finset.mem_coe,
      Finset.mem_product, Finset.mem_Icc, zero_le, true_and] at hn ⊢
    rcases hn with ⟨hn_le, x₀, hx₀, y₀, hy₀, rfl⟩
    exact ⟨(x₀, y₀), ⟨⟨hx₀, hy₀⟩, hn_le⟩, rfl⟩

/-- Below `g_0(c, d)`, bounded solvability `∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀` is equivalent
to membership in `S_0(c, d)`. -/
theorem exists_le_repr_iff_mem_ellSemigroup_zero {c d n : ℕ} (hc : 1 < c) (hd : 1 < d)
    (hn : n ≤ ellFrobenius 0 c d) :
    (∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀) ↔ n ∈ ellSemigroup 0 c d := by
  rw [mem_ellSemigroup_iff, pos_twoVarRepCount_iff (by omega) (by omega)]
  constructor
  · rintro ⟨x₀, -, y₀, -, rfl⟩
    exact ⟨x₀, y₀, rfl⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hx, hy⟩ := lt_of_add_mul_le_ellFrobenius_zero hc hd hn
    exact ⟨x, hx.le, y, hy.le, rfl⟩

/-- Rewriting `ellPsi ℓ c d` directly as a sum over `(0, g_0(c, d)] ∩ S_0(c, d)`. -/
theorem ellPsi_eq_sum_mem_ellSemigroup_zero {ℓ c d : ℕ} (hc : 1 < c) (hcd : c < d) :
    ellPsi ℓ c d =
      ∑ m ∈ (Finset.Ioc 0 (ellFrobenius 0 c d)).filter (fun m ↦ m ∈ ellSemigroup 0 c d),
        ArithmeticFunction.vonMangoldt (ℓ * c * d + m) := by
  rw [ellPsi_eq_sum_zero_shift hc hcd]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  exact and_congr_right fun hm ↦ exists_le_repr_iff_mem_ellSemigroup_zero hc (hc.trans hcd) hm.2

/-- Sylvester duality on `[0, g_0(c, d)]`: for coprime `1 < c < d` and `n ≤ g_0(c, d)`,
`g_0(c, d) - n` belongs to `S_0(c, d)` if and only if `n` does not. -/
theorem ellFrobenius_zero_sub_mem_ellSemigroup_zero_iff {c d n : ℕ}
    (hc : 1 < c) (hcd : c < d) (hcop : Nat.Coprime c d) (hn : n ≤ ellFrobenius 0 c d) :
    ellFrobenius 0 c d - n ∈ ellSemigroup 0 c d ↔ n ∉ ellSemigroup 0 c d := by
  have hd : 1 < d := hc.trans hcd
  constructor
  · intro hsub hn_mem
    have hsum : n + (ellFrobenius 0 c d - n) ∈ ellSemigroup 0 c d :=
      add_mem_ellSemigroup (by omega) (by omega) hn_mem hsub
    rw [Nat.add_sub_of_le hn, mem_ellSemigroup_iff, twoVarRepCount_ellFrobenius hc hd hcop] at hsum
    exact lt_irrefl 0 hsum
  · intro hn_not
    rw [mem_ellSemigroup_iff, not_lt, Nat.le_zero] at hn_not
    obtain ⟨x₀, hx₀, y₀, hy₀, hrepr⟩ := exists_repr_of_twoVarRepCount_eq hc hcd hcop hn_not
    rw [mem_ellSemigroup_iff, pos_twoVarRepCount_iff (by omega) (by omega)]
    refine ⟨d - 1 - x₀, c - 1 - y₀, ?_⟩
    have hz :
        ((c * (d - 1 - x₀) + d * (c - 1 - y₀) : ℕ) : ℤ) =
          (ellFrobenius 0 c d - n : ℕ) := by
      have hg_int := ellFrobenius_cast_int (ℓ := 0) hc hd
      push_cast [hn, hx₀, hy₀, show 1 ≤ d by omega, show 1 ≤ c by omega] at hg_int hrepr ⊢
      have hlin :
          (c : ℤ) * ((d : ℤ) - 1 - x₀) + d * ((c : ℤ) - 1 - y₀) =
            ((0 + 1) * (c : ℤ) * d - c - d) - ((0 - 1) * (c : ℤ) * d + c * x₀ + d * y₀) := by
        ring
      linarith
    exact_mod_cast hz

/-- Twice the number of representable integers in `(0, g_0(c, d)]` equals `g_0(c, d) - 1`. -/
theorem two_mul_card_rep_Ioc_zero_ellFrobenius {c d : ℕ} (hc : 1 < c) (hcd : c < d)
    (hcop : Nat.Coprime c d) :
    2 * ((Finset.Ioc 0 (ellFrobenius 0 c d)).filter
        (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀)).card =
      ellFrobenius 0 c d - 1 := by
  have hd : 1 < d := hc.trans hcd
  set g := ellFrobenius 0 c d with hg_def
  have hg_pos : 1 ≤ g := one_le_ellFrobenius_zero hc hcd
  have hg_not_mem : g ∉ ellSemigroup 0 c d := by
    rw [mem_ellSemigroup_iff, twoVarRepCount_ellFrobenius hc hd hcop]
    exact lt_irrefl 0
  have hflt :
      (Finset.Ioc 0 g).filter (fun n ↦ ∃ x₀ ≤ d, ∃ y₀ ≤ c, n = c * x₀ + d * y₀) =
        (Finset.Ico 1 g).filter (fun n ↦ n ∈ ellSemigroup 0 c d) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hn_pos, hn_le⟩, hex⟩
      have hmem : n ∈ ellSemigroup 0 c d :=
        (exists_le_repr_iff_mem_ellSemigroup_zero hc hd hn_le).mp hex
      have hne : n ≠ g := fun h ↦ hg_not_mem (h ▸ hmem)
      exact ⟨⟨hn_pos, lt_of_le_of_ne hn_le hne⟩, hmem⟩
    · rintro ⟨⟨hn_pos, hn_lt⟩, hmem⟩
      exact ⟨⟨hn_pos, hn_lt.le⟩,
        (exists_le_repr_iff_mem_ellSemigroup_zero hc hd hn_lt.le).mpr hmem⟩
  rw [hflt]
  have hbij :
      ((Finset.Ico 1 g).filter (fun n ↦ n ∈ ellSemigroup 0 c d)).card =
        ((Finset.Ico 1 g).filter (fun n ↦ n ∉ ellSemigroup 0 c d)).card := by
    refine Finset.card_bij (fun n _ ↦ g - n) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      refine ⟨⟨by omega, by omega⟩, fun hsub_mem ↦ ?_⟩
      have hnot :=
        (ellFrobenius_zero_sub_mem_ellSemigroup_zero_iff hc hcd hcop hn.1.2.le).mp hsub_mem
      exact hnot hn.2
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      have hsub_mem : g - m ∈ ellSemigroup 0 c d :=
        (ellFrobenius_zero_sub_mem_ellSemigroup_zero_iff hc hcd hcop hm.1.2.le).mpr hm.2
      exact ⟨g - m, ⟨⟨by omega, by omega⟩, hsub_mem⟩, by omega⟩
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 g) (fun n ↦ n ∈ ellSemigroup 0 c d)
  have hcard_Ico : (Finset.Ico 1 g).card = g - 1 := Nat.card_Ico 1 g
  omega

/-! ### Concrete non-vacuity checks -/

/-- For `(ℓ, c, d) = (1, 3, 5)`, the `1`-Frobenius number is `22`. -/
theorem ellFrobenius_one_three_five : ellFrobenius 1 3 5 = 22 := by
  decide

/-- Non-vacuity witness for `isGreatest_ellFrobenius` at `(ℓ, c, d) = (1, 3, 5)`: `22` is the
largest integer with at most one nonnegative representation `3 x + 5 y`. -/
theorem isGreatest_ellFrobenius_one_three_five :
    IsGreatest {n : ℕ | n ∉ ellSemigroup 1 3 5} 22 :=
  ellFrobenius_one_three_five ▸
    isGreatest_ellFrobenius (ℓ := 1) (c := 3) (d := 5) (by decide) (by decide) (by decide)

/-- At `(ℓ, c, d) = (1, 3, 5)`, the restricted set `{15, 18, 20, 21}` contains no primes, so
`ellPrimeCount 1 3 5 = 0`. -/
theorem ellPrimeCount_one_three_five : ellPrimeCount 1 3 5 = 0 := by
  rw [ellPrimeCount_eq_sum_repr (c := 3) (d := 5) (by decide) (by decide) (by decide),
    ellFrobenius_one_three_five]
  decide

/-- At `(ℓ, c, d) = (0, 3, 5)`, the restricted primes up to `g_0(3, 5) = 7` are `3` and `5`, so
`ellPrimeCount 0 3 5 = 2`. -/
theorem ellPrimeCount_zero_three_five : ellPrimeCount 0 3 5 = 2 := by
  rw [ellPrimeCount_eq_sum_repr (c := 3) (d := 5) (by decide) (by decide) (by decide)]
  decide

/-- At `(ℓ, c, d) = (1, 3, 7)`, `31 = 3 * 8 + 7 * 1 = 3 * 1 + 7 * 4 ≤ g_1(3, 7) = 32` is a prime in
`\mathcal{N}_1(3, 7)`, giving `ellPrimeCount 1 3 7 = 1`. -/
theorem ellPrimeCount_one_three_seven : ellPrimeCount 1 3 7 = 1 := by
  rw [ellPrimeCount_eq_sum_repr (c := 3) (d := 7) (by decide) (by decide) (by decide)]
  decide

end Papers.arxiv_2311_03997
