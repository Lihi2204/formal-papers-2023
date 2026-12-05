module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.EllipticDivisibilitySequence

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.NumberTheory.EllipticDivisibilitySequence.Six

/-!
# Somos-4 Recurrence, First Integral, Companion Elliptic Sequence, and Ward's Theorem

Foundational definitions and identities for Andrei K. Svinin, *Somos-4 equation and related
equations* (`arXiv:2307.05866`, `main.tex`), covering:

1. The autonomous Somos-4 recurrence (`IsSomosFour`), three-term Gale--Robinson recurrence
   (`IsGaleRobinson`), three-term Somos-$N$ recurrence (`IsSomosN`), and non-autonomous
   Somos-$N$ recurrence (`IsNonAutonSomosN`), together with shift invariance, time reversal, and
   uniqueness of nonvanishing Somos-4 sequences from four consecutive values.
2. The first integral $H$ (`somosFourInvariant`), its step-by-step and global translation
   invariance, the Weierstrass curve invariants $g_2$ (`somosFourCurveG₂`) and $g_3$
   (`somosFourCurveG₃`), the auxiliary invariants $\mathcal{I}$ (`somosFourI`) and $\mathcal{J}$
   (`somosFourJ`), the companion elliptic sequence $W_n$ (`companionEDS`) built on Mathlib's
   `normEDS` together with closed forms for $W_0, \dots, W_9$, the Somos-4 recurrence satisfied by
   `companionEDS`, and the Somos-5 companion identity.
3. Morgan Ward's integrality and divisibility theorem for normalised elliptic sequences with
   $W_2 \mid W_4$, its converse for integer elliptic divisibility sequences, and concrete
   non-vacuity and sharpness witnesses on the classical Somos-4 sequence $(1, 1, 1, 1)$ over
   $\mathbb{Q}$ and $\mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2307_05866.IsSomosFour`, `Papers.arxiv_2307_05866.isSomosFour_def`,
  `Papers.arxiv_2307_05866.isSomosFour_iff`, `Papers.arxiv_2307_05866.IsGaleRobinson`,
  `Papers.arxiv_2307_05866.isGaleRobinson_def`, `Papers.arxiv_2307_05866.isGaleRobinson_iff`,
  `Papers.arxiv_2307_05866.IsSomosN`, `Papers.arxiv_2307_05866.isSomosN_def`,
  `Papers.arxiv_2307_05866.isSomosN_iff`, `Papers.arxiv_2307_05866.IsNonAutonSomosN`,
  `Papers.arxiv_2307_05866.isNonAutonSomosN_def`, `Papers.arxiv_2307_05866.isNonAutonSomosN_iff`,
  `Papers.arxiv_2307_05866.isNonAutonSomosN_const`,
  `Papers.arxiv_2307_05866.isSomosFour_iff_isSomosN_four`,
  `Papers.arxiv_2307_05866.isSomosFour_add_const`, `Papers.arxiv_2307_05866.isSomosFour_neg`,
  `Papers.arxiv_2307_05866.isSomosFour_eq_of_four`:
  recurrence predicates, equivalences, symmetries, and uniqueness.
* `Papers.arxiv_2307_05866.somosFourInvariant`, `Papers.arxiv_2307_05866.somosFourInvariant_def`,
  `Papers.arxiv_2307_05866.somosFourInvariant_zero`,
  `Papers.arxiv_2307_05866.somosFourInvariant_add_one_of_ne_zero`,
  `Papers.arxiv_2307_05866.somosFourInvariant_add_one`,
  `Papers.arxiv_2307_05866.somosFourInvariant_eq`, `Papers.arxiv_2307_05866.somosFourCurveG₂`,
  `Papers.arxiv_2307_05866.somosFourCurveG₂_def`, `Papers.arxiv_2307_05866.somosFourCurveG₃`,
  `Papers.arxiv_2307_05866.somosFourCurveG₃_def`, `Papers.arxiv_2307_05866.somosFourI`,
  `Papers.arxiv_2307_05866.somosFourI_def`, `Papers.arxiv_2307_05866.somosFourJ`,
  `Papers.arxiv_2307_05866.somosFourJ_def`: first integral $H$ and associated
  Weierstrass/elliptic invariants.
* `Papers.arxiv_2307_05866.companionEDS`, `Papers.arxiv_2307_05866.companionEDS_def`,
  `Papers.arxiv_2307_05866.companionEDS_zero`, `Papers.arxiv_2307_05866.companionEDS_one`,
  `Papers.arxiv_2307_05866.companionEDS_two`, `Papers.arxiv_2307_05866.companionEDS_three`,
  `Papers.arxiv_2307_05866.companionEDS_four`, `Papers.arxiv_2307_05866.companionEDS_five`,
  `Papers.arxiv_2307_05866.companionEDS_six`, `Papers.arxiv_2307_05866.companionEDS_seven`,
  `Papers.arxiv_2307_05866.companionEDS_eight`, `Papers.arxiv_2307_05866.companionEDS_nine`,
  `Papers.arxiv_2307_05866.isEllipticNet_companionEDS`,
  `Papers.arxiv_2307_05866.isEllipticSequence_companionEDS`,
  `Papers.arxiv_2307_05866.isEllipticDvdSequence_companionEDS`,
  `Papers.arxiv_2307_05866.companionEDS_neg`,
  `Papers.arxiv_2307_05866.companionEDS_isSomosFour`,
  `Papers.arxiv_2307_05866.somosFive_of_isSomosFour`,
  `Papers.arxiv_2307_05866.isSomosN_five_of_isSomosFour`: companion elliptic sequence, explicit
  values $W_0,\dots,W_9$, elliptic/Somos-4 properties, and the Somos-5 companion identity.
* `Papers.arxiv_2307_05866.somosFour_of_isEllipticSequence_mul_sq`,
  `Papers.arxiv_2307_05866.isSomosFour_of_isEllipticSequence`,
  `Papers.arxiv_2307_05866.ward_eds_normEDS_int`, `Papers.arxiv_2307_05866.ward_eds_normEDS_dvd`,
  `Papers.arxiv_2307_05866.ward_eds_of_isEllipticSequence`,
  `Papers.arxiv_2307_05866.ward_eds_converse`: Ward's integrality and divisibility theorem and
  its converse.
* `Papers.arxiv_2307_05866.classicalSomosFour`, `Papers.arxiv_2307_05866.classicalSomosFour_def`,
  `Papers.arxiv_2307_05866.classicalSomosFour_pos`,
  `Papers.arxiv_2307_05866.isSomosFour_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourInvariant_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourCurveG₂_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourCurveG₃_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourCurve_disc_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourI_classicalSomosFour`,
  `Papers.arxiv_2307_05866.somosFourJ_classicalSomosFour`,
  `Papers.arxiv_2307_05866.companionEDS_classicalSomosFour`,
  `Papers.arxiv_2307_05866.not_mem_range_intCast_normEDS_two_one_half_six`: classical Somos-4
  $(1,1,1,1)$ witness and sharpness counterexample for $W_2 \mid W_4$.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 1: `\label{5907784}` (`IsSomosFour`), `\label{776655}` (`IsGaleRobinson`),
    first integral $H$ (`somosFourInvariant`), `\label{763098987}` (`somosFourCurveG₂`),
    `\label{7630900988}` (`somosFourCurveG₃`), `\label{99092}`
    (`somosFour_of_isEllipticSequence_mul_sq`, `isSomosFour_of_isEllipticSequence`),
    Theorem `\label{786320}` (`ward_eds_normEDS_int`, `ward_eds_normEDS_dvd`,
    `ward_eds_of_isEllipticSequence`, `ward_eds_converse`), `\label{70000004}` and
    `\label{7764094}` (`somosFourI`, `somosFourJ`, `companionEDS`, `companionEDS_zero`--
    `companionEDS_nine`).
  * Section 6: `\label{5084}` (`IsSomosN`) and `\label{0004}` (`IsNonAutonSomosN`).
-/

public section

namespace Papers.arxiv_2307_05866

/-! ### Recurrence predicates and basic symmetries -/

section Recurrences

variable {R : Type*} [CommRing R]

/-- A bi-infinite sequence `t : ℤ → R` satisfies the autonomous Somos-4 recurrence with
parameters `(α, β)` if `t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2` for all
`n : ℤ`. -/
def IsSomosFour (α β : R) (t : ℤ → R) : Prop :=
  ∀ n : ℤ, t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2

/-- Definitional equation for `Somos.IsSomosFour`. -/
theorem isSomosFour_def (α β : R) (t : ℤ → R) :
    IsSomosFour α β t =
      ∀ n : ℤ, t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2 := by
  rfl

/-- Characterization of `Somos.IsSomosFour`. -/
@[simp, grind =]
theorem isSomosFour_iff (α β : R) (t : ℤ → R) :
    IsSomosFour α β t ↔
      ∀ n : ℤ, t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2 := by
  exact Iff.rfl

/-- A bi-infinite sequence `t : ℤ → R` satisfies the three-term Gale--Robinson recurrence with
parameters `(α, β, N, p, q)` if
`t n * t (n + N) = α * t (n + p) * t (n + N - p) + β * t (n + q) * t (n + N - q)` for all
`n : ℤ`. -/
def IsGaleRobinson (α β : R) (N p q : ℤ) (t : ℤ → R) : Prop :=
  ∀ n : ℤ, t n * t (n + N) = α * t (n + p) * t (n + N - p) + β * t (n + q) * t (n + N - q)

/-- Definitional equation for `Somos.IsGaleRobinson`. -/
theorem isGaleRobinson_def (α β : R) (N p q : ℤ) (t : ℤ → R) :
    IsGaleRobinson α β N p q t =
      ∀ n : ℤ, t n * t (n + N) = α * t (n + p) * t (n + N - p) + β * t (n + q) * t (n + N - q) := by
  rfl

/-- Characterization of `Somos.IsGaleRobinson`. -/
@[simp, grind =]
theorem isGaleRobinson_iff (α β : R) (N p q : ℤ) (t : ℤ → R) :
    IsGaleRobinson α β N p q t ↔
      ∀ n : ℤ, t n * t (n + N) = α * t (n + p) * t (n + N - p) + β * t (n + q) * t (n + N - q) := by
  exact Iff.rfl

/-- A bi-infinite sequence `t : ℤ → R` satisfies the three-term Somos-`N` recurrence with
parameters `(α, β)` if it satisfies `IsGaleRobinson α β N 1 2 t`. -/
def IsSomosN (α β : R) (N : ℤ) (t : ℤ → R) : Prop :=
  IsGaleRobinson α β N 1 2 t

/-- Definitional equation for `Somos.IsSomosN`. -/
theorem isSomosN_def (α β : R) (N : ℤ) (t : ℤ → R) :
    IsSomosN α β N t = IsGaleRobinson α β N 1 2 t := by
  rfl

/-- Characterization of `Somos.IsSomosN`. -/
@[simp, grind =]
theorem isSomosN_iff (α β : R) (N : ℤ) (t : ℤ → R) :
    IsSomosN α β N t ↔
      ∀ n : ℤ, t n * t (n + N) = α * t (n + 1) * t (n + N - 1) + β * t (n + 2) * t (n + N - 2) := by
  exact Iff.rfl

/-- A bi-infinite sequence `t : ℤ → R` satisfies the non-autonomous three-term Somos-`N`
recurrence with index-dependent coefficient `α : ℤ → R` and constant `β : R` if
`t n * t (n + N) = α n * t (n + 1) * t (n + N - 1) + β * t (n + 2) * t (n + N - 2)` for all
`n : ℤ`. -/
def IsNonAutonSomosN (α : ℤ → R) (β : R) (N : ℤ) (t : ℤ → R) : Prop :=
  ∀ n : ℤ, t n * t (n + N) = α n * t (n + 1) * t (n + N - 1) + β * t (n + 2) * t (n + N - 2)

/-- Definitional equation for `Somos.IsNonAutonSomosN`. -/
theorem isNonAutonSomosN_def (α : ℤ → R) (β : R) (N : ℤ) (t : ℤ → R) :
    IsNonAutonSomosN α β N t =
      ∀ n : ℤ,
        t n * t (n + N) = α n * t (n + 1) * t (n + N - 1) + β * t (n + 2) * t (n + N - 2) := by
  rfl

/-- Characterization of `Somos.IsNonAutonSomosN`. -/
@[simp, grind =]
theorem isNonAutonSomosN_iff (α : ℤ → R) (β : R) (N : ℤ) (t : ℤ → R) :
    IsNonAutonSomosN α β N t ↔
      ∀ n : ℤ,
        t n * t (n + N) = α n * t (n + 1) * t (n + N - 1) + β * t (n + 2) * t (n + N - 2) := by
  exact Iff.rfl

/-- With a constant coefficient function `fun _ ↦ α`, the non-autonomous Somos-`N` predicate
reduces to `Somos.IsSomosN`. -/
theorem isNonAutonSomosN_const (α β : R) (N : ℤ) (t : ℤ → R) :
    IsNonAutonSomosN (fun _ ↦ α) β N t ↔ IsSomosN α β N t := by
  simp

/-- The Somos-4 recurrence agrees with the three-term Somos-`N` recurrence at `N = 4`. -/
theorem isSomosFour_iff_isSomosN_four (α β : R) (t : ℤ → R) :
    IsSomosFour α β t ↔ IsSomosN α β 4 t := by
  simp only [isSomosFour_iff, isSomosN_iff]
  refine forall_congr' fun n ↦ ?_
  have h1 : n + 4 - 1 = n + 3 := by ring
  have h2 : n + 4 - 2 = n + 2 := by ring
  rw [h1, h2, sq, mul_assoc β]

/-- Shift invariance of the autonomous Somos-4 recurrence under index translation `n ↦ n + k`. -/
theorem isSomosFour_add_const (α β : R) (t : ℤ → R) (k : ℤ) :
    IsSomosFour α β (fun n ↦ t (n + k)) ↔ IsSomosFour α β t := by
  simp only [isSomosFour_iff]
  constructor
  · intro h n
    have hn := h (n - k)
    have h0 : n - k + k = n := by ring
    have h1 : n - k + 1 + k = n + 1 := by ring
    have h2 : n - k + 2 + k = n + 2 := by ring
    have h3 : n - k + 3 + k = n + 3 := by ring
    have h4 : n - k + 4 + k = n + 4 := by ring
    simpa only [h0, h1, h2, h3, h4] using hn
  · intro h n
    have hn := h (n + k)
    have h1 : n + k + 1 = n + 1 + k := by ring
    have h2 : n + k + 2 = n + 2 + k := by ring
    have h3 : n + k + 3 = n + 3 + k := by ring
    have h4 : n + k + 4 = n + 4 + k := by ring
    simpa only [h1, h2, h3, h4] using hn

/-- Time-reversal invariance of the autonomous Somos-4 recurrence under `n ↦ -n`. -/
theorem isSomosFour_neg (α β : R) (t : ℤ → R) :
    IsSomosFour α β (fun n ↦ t (-n)) ↔ IsSomosFour α β t := by
  simp only [isSomosFour_iff]
  constructor
  · intro h n
    have hn := h (-n - 4)
    have h0 : -(-n - 4) = n + 4 := by ring
    have h1 : -(-n - 4 + 1) = n + 3 := by ring
    have h2 : -(-n - 4 + 2) = n + 2 := by ring
    have h3 : -(-n - 4 + 3) = n + 1 := by ring
    have h4 : -(-n - 4 + 4) = n := by ring
    rw [h0, h1, h2, h3, h4] at hn
    linear_combination hn
  · intro h n
    have hn := h (-n - 4)
    have h0 : -n - 4 = -(n + 4) := by ring
    have h1 : -(n + 4) + 1 = -(n + 3) := by ring
    have h2 : -(n + 4) + 2 = -(n + 2) := by ring
    have h3 : -(n + 4) + 3 = -(n + 1) := by ring
    have h4 : -(n + 4) + 4 = -n := by ring
    rw [h0, h1, h2, h3, h4] at hn
    linear_combination hn

end Recurrences

private lemma somosFour_eq_on_nat {R : Type*} [CommRing R] [IsDomain R] {α β : R}
    {u v : ℤ → R} (hu : IsSomosFour α β u) (hv : IsSomosFour α β v)
    (hu_ne : ∀ n : ℤ, u n ≠ 0) (h0 : u 0 = v 0) (h1 : u 1 = v 1)
    (h2 : u 2 = v 2) (h3 : u 3 = v 3) : ∀ n : ℕ, u n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> simp [h0, h1, h2, h3]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hm0 : u m = v m := ih m (by omega)
      have hm1 : u (m + 1) = v (m + 1) := by
        simpa [Nat.cast_add] using ih (m + 1) (by omega)
      have hm2 : u (m + 2) = v (m + 2) := by
        simpa [Nat.cast_add] using ih (m + 2) (by omega)
      have hm3 : u (m + 3) = v (m + 3) := by
        simpa [Nat.cast_add] using ih (m + 3) (by omega)
      have hu_m := (isSomosFour_iff α β u).mp hu m
      have hv_m := (isSomosFour_iff α β v).mp hv m
      have hcast : ((m + 4 : ℕ) : ℤ) = (m : ℤ) + 4 := by push_cast; ring
      rw [hcast]
      apply mul_left_cancel₀ (hu_ne m)
      calc
        u m * u (m + 4)
            = α * u (m + 1) * u (m + 3) + β * u (m + 2) ^ 2 := hu_m
        _ = α * v (m + 1) * v (m + 3) + β * v (m + 2) ^ 2 := by
            rw [hm1, hm2, hm3]
        _ = v m * v (m + 4) := hv_m.symm
        _ = u m * v (m + 4) := by rw [hm0]

/-- Over an integral domain, two Somos-4 sequences with the same parameters `(α, β)` that agree
at `0, 1, 2, 3` coincide everywhere whenever the first sequence is everywhere nonzero. -/
theorem isSomosFour_eq_of_four {R : Type*} [CommRing R] [IsDomain R] {α β : R}
    {t s : ℤ → R} (ht : IsSomosFour α β t) (hs : IsSomosFour α β s)
    (ht_ne : ∀ n : ℤ, t n ≠ 0) (h0 : t 0 = s 0) (h1 : t 1 = s 1)
    (h2 : t 2 = s 2) (h3 : t 3 = s 3) : t = s := by
  ext n
  rcases le_or_gt 0 n with hn | hn
  · have hnat : ((n.natAbs : ℕ) : ℤ) = n := Int.natAbs_of_nonneg hn
    rw [← hnat]
    exact somosFour_eq_on_nat ht hs ht_ne h0 h1 h2 h3 n.natAbs
  · let u : ℤ → R := fun m ↦ t (3 - m)
    let v : ℤ → R := fun m ↦ s (3 - m)
    have hu : IsSomosFour α β u := by
      have h' : IsSomosFour α β (fun m ↦ t (-m + 3)) :=
        (isSomosFour_neg α β (fun m ↦ t (m + 3))).mpr ((isSomosFour_add_const α β t 3).mpr ht)
      have hueq : u = fun m ↦ t (-m + 3) := funext fun m ↦ congr_arg t (by ring)
      rwa [hueq]
    have hv : IsSomosFour α β v := by
      have h' : IsSomosFour α β (fun m ↦ s (-m + 3)) :=
        (isSomosFour_neg α β (fun m ↦ s (m + 3))).mpr ((isSomosFour_add_const α β s 3).mpr hs)
      have hveq : v = fun m ↦ s (-m + 3) := funext fun m ↦ congr_arg s (by ring)
      rwa [hveq]
    have huv : ∀ m : ℕ, u m = v m :=
      somosFour_eq_on_nat hu hv (fun m ↦ ht_ne (3 - m)) h3 h2 h1 h0
    have hpos : 0 ≤ 3 - n := by omega
    have hnat : (((3 - n).natAbs : ℕ) : ℤ) = 3 - n := Int.natAbs_of_nonneg hpos
    have h3n := huv (3 - n).natAbs
    simp only [u, v, hnat, sub_sub_cancel] at h3n
    exact h3n

/-! ### First integral, Weierstrass invariants, and companion EDS -/

section Invariant

variable {K : Type*} [Field K]

/-- The first integral `H` of the autonomous Somos-4 recurrence evaluated at index `n`. -/
def somosFourInvariant (α β : K) (t : ℤ → K) (n : ℤ) : K :=
  t n * t (n + 3) / (t (n + 1) * t (n + 2)) +
    α * t (n + 1) ^ 2 / (t n * t (n + 2)) +
    α * t (n + 2) ^ 2 / (t (n + 1) * t (n + 3)) +
    β * t (n + 1) * t (n + 2) / (t n * t (n + 3))

/-- Definitional formula for `Somos.somosFourInvariant`. -/
theorem somosFourInvariant_def (α β : K) (t : ℤ → K) (n : ℤ) :
    somosFourInvariant α β t n =
      t n * t (n + 3) / (t (n + 1) * t (n + 2)) +
        α * t (n + 1) ^ 2 / (t n * t (n + 2)) +
        α * t (n + 2) ^ 2 / (t (n + 1) * t (n + 3)) +
        β * t (n + 1) * t (n + 2) / (t n * t (n + 3)) := by
  rfl

/-- Evaluation of `Somos.somosFourInvariant` at `n = 0`. -/
theorem somosFourInvariant_zero (α β : K) (t : ℤ → K) :
    somosFourInvariant α β t 0 =
      t 0 * t 3 / (t 1 * t 2) + α * t 1 ^ 2 / (t 0 * t 2) +
        α * t 2 ^ 2 / (t 1 * t 3) + β * t 1 * t 2 / (t 0 * t 3) := by
  simp only [somosFourInvariant_def, zero_add]

/-- Local three-term reduction of `Somos.somosFourInvariant` using one Somos-4 step at `n` and
nonvanishing of `t n, t (n + 1), t (n + 2), t (n + 3)`. -/
theorem somosFourInvariant_eq_three_term {α β : K} {t : ℤ → K} {n : ℤ}
    (hrec : t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2)
    (h0 : t n ≠ 0) (h1 : t (n + 1) ≠ 0) (h2 : t (n + 2) ≠ 0) (h3 : t (n + 3) ≠ 0) :
    somosFourInvariant α β t n =
      t n * t (n + 3) / (t (n + 1) * t (n + 2)) +
        α * t (n + 2) ^ 2 / (t (n + 1) * t (n + 3)) +
        t (n + 1) * t (n + 4) / (t (n + 2) * t (n + 3)) := by
  have ht4 : t (n + 4) = (α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2) / t n :=
    eq_div_of_mul_eq h0 (by rw [mul_comm]; exact hrec)
  rw [somosFourInvariant_def, ht4]
  field_simp
  ring

/-- Local translation invariance of `Somos.somosFourInvariant` from `n` to `n + 1`, assuming the
Somos-4 equation at `n` and nonvanishing of `t n, t (n + 1), t (n + 2), t (n + 3), t (n + 4)`. -/
theorem somosFourInvariant_add_one_of_ne_zero {α β : K} {t : ℤ → K} {n : ℤ}
    (hrec : t n * t (n + 4) = α * t (n + 1) * t (n + 3) + β * t (n + 2) ^ 2)
    (h0 : t n ≠ 0) (h1 : t (n + 1) ≠ 0) (h2 : t (n + 2) ≠ 0)
    (h3 : t (n + 3) ≠ 0) (h4 : t (n + 4) ≠ 0) :
    somosFourInvariant α β t (n + 1) = somosFourInvariant α β t n := by
  rw [somosFourInvariant_eq_three_term hrec h0 h1 h2 h3, somosFourInvariant_def]
  have s1 : n + 1 + 1 = n + 2 := by ring
  have s2 : n + 1 + 2 = n + 3 := by ring
  have s3 : n + 1 + 3 = n + 4 := by ring
  rw [s1, s2, s3]
  have hmain :
      α * t (n + 3) ^ 2 / (t (n + 2) * t (n + 4)) +
          β * t (n + 2) * t (n + 3) / (t (n + 1) * t (n + 4)) =
        t n * t (n + 3) / (t (n + 1) * t (n + 2)) := by
    field_simp
    linear_combination -hrec
  linear_combination hmain

/-- Step-by-step translation invariance of `Somos.somosFourInvariant` for a globally
nonvanishing Somos-4 sequence. -/
theorem somosFourInvariant_add_one {α β : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (n : ℤ) :
    somosFourInvariant α β t (n + 1) = somosFourInvariant α β t n :=
  somosFourInvariant_add_one_of_ne_zero (ht n)
    (ht_ne n) (ht_ne (n + 1)) (ht_ne (n + 2)) (ht_ne (n + 3)) (ht_ne (n + 4))

/-- Global independence of `Somos.somosFourInvariant` from the base index `n` for an everywhere
nonzero Somos-4 sequence. -/
theorem somosFourInvariant_eq {α β : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0) (m n : ℤ) :
    somosFourInvariant α β t m = somosFourInvariant α β t n := by
  have hshift : ∀ a : ℤ, ∀ k : ℕ,
      somosFourInvariant α β t (a + k) = somosFourInvariant α β t a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc, somosFourInvariant_add_one ht ht_ne (a + k), ih]
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm)
    have hm : m = n + k := by omega
    rw [hm, hshift n k]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hnm.le)
    have hn : n = m + k := by omega
    rw [hn, hshift m k]

/-- The Weierstrass elliptic curve invariant `g₂` attached to Somos-4 parameters `(α, β)` and
first integral `H`. -/
def somosFourCurveG₂ (α β H : K) : K :=
  (H ^ 4 - 8 * β * H ^ 2 - 24 * α ^ 2 * H + 16 * β ^ 2) / (12 * α ^ 2)

/-- Definitional formula for `Somos.somosFourCurveG₂`. -/
theorem somosFourCurveG₂_def (α β H : K) :
    somosFourCurveG₂ α β H =
      (H ^ 4 - 8 * β * H ^ 2 - 24 * α ^ 2 * H + 16 * β ^ 2) / (12 * α ^ 2) := by
  rfl

/-- The Weierstrass elliptic curve invariant `g₃` attached to Somos-4 parameters `(α, β)` and
first integral `H`. -/
def somosFourCurveG₃ (α β H : K) : K :=
  -(H ^ 6 - 12 * β * H ^ 4 - 36 * α ^ 2 * H ^ 3 + 48 * β ^ 2 * H ^ 2 +
    144 * α ^ 2 * β * H + 216 * α ^ 4 - 64 * β ^ 3) / (216 * α ^ 3)

/-- Definitional formula for `Somos.somosFourCurveG₃`. -/
theorem somosFourCurveG₃_def (α β H : K) :
    somosFourCurveG₃ α β H =
      -(H ^ 6 - 12 * β * H ^ 4 - 36 * α ^ 2 * H ^ 3 + 48 * β ^ 2 * H ^ 2 +
        144 * α ^ 2 * β * H + 216 * α ^ 4 - 64 * β ^ 3) / (216 * α ^ 3) := by
  rfl

end Invariant

section CompanionEDS

variable {R : Type*} [CommRing R]

/-- The auxiliary invariant `I = α ^ 2 + β * H` associated to Somos-4 parameters `(α, β)` and
first integral `H`. -/
def somosFourI (α β H : R) : R :=
  α ^ 2 + β * H

/-- Definitional formula for `Somos.somosFourI`. -/
theorem somosFourI_def (α β H : R) : somosFourI α β H = α ^ 2 + β * H := by
  rfl

/-- The auxiliary invariant `J = α ^ 2 * I - β ^ 3` associated to Somos-4 parameters `(α, β)`
and first integral `H`. -/
def somosFourJ (α β H : R) : R :=
  α ^ 2 * somosFourI α β H - β ^ 3

/-- Definitional formula for `Somos.somosFourJ`. -/
theorem somosFourJ_def (α β H : R) :
    somosFourJ α β H = α ^ 2 * somosFourI α β H - β ^ 3 := by
  rfl

/-- The companion normalised elliptic divisibility sequence associated to `b` (with `α = b ^ 2`),
`β`, and first integral `H`, defined directly via `normEDS b (-β) (-somosFourI (b ^ 2) β H)`. -/
def companionEDS (b β H : R) : ℤ → R :=
  normEDS b (-β) (-somosFourI (b ^ 2) β H)

/-- Definitional formula for `Somos.companionEDS`. -/
theorem companionEDS_def (b β H : R) :
    companionEDS b β H = normEDS b (-β) (-somosFourI (b ^ 2) β H) := by
  rfl

/-- Initial value `W 0 = 0` of `Somos.companionEDS`. -/
@[simp]
theorem companionEDS_zero (b β H : R) : companionEDS b β H 0 = 0 := by
  rw [companionEDS_def, normEDS_zero]

/-- Initial value `W 1 = 1` of `Somos.companionEDS`. -/
@[simp]
theorem companionEDS_one (b β H : R) : companionEDS b β H 1 = 1 := by
  rw [companionEDS_def, normEDS_one]

/-- Initial value `W 2 = b` of `Somos.companionEDS`. -/
@[simp]
theorem companionEDS_two (b β H : R) : companionEDS b β H 2 = b := by
  rw [companionEDS_def, normEDS_two]

/-- Initial value `W 3 = -β` of `Somos.companionEDS`. -/
@[simp]
theorem companionEDS_three (b β H : R) : companionEDS b β H 3 = -β := by
  rw [companionEDS_def, normEDS_three]

/-- Initial value `W 4 = -I * b` of `Somos.companionEDS`, where `I = somosFourI (b ^ 2) β H`. -/
@[simp]
theorem companionEDS_four (b β H : R) :
    companionEDS b β H 4 = -somosFourI (b ^ 2) β H * b := by
  rw [companionEDS_def, normEDS_four]

/-- Closed form `W 5 = -J` of `Somos.companionEDS`, where `J = somosFourJ (b ^ 2) β H`. -/
theorem companionEDS_five (b β H : R) :
    companionEDS b β H 5 = -somosFourJ (b ^ 2) β H := by
  have h := normEDS_odd b (-β) (-somosFourI (b ^ 2) β H) 2
  rw [show (2 * (2 : ℤ) + 1 : ℤ) = 5 by norm_num, show (2 : ℤ) + 2 = 4 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num, show (2 : ℤ) + 1 = 3 by norm_num] at h
  rw [companionEDS_def, h, normEDS_four, normEDS_two, normEDS_one, normEDS_three,
    somosFourJ_def]
  ring

/-- Closed form `W 6 = β * (I ^ 2 + J) * b` of `Somos.companionEDS`. -/
theorem companionEDS_six (b β H : R) :
    companionEDS b β H 6 =
      β * (somosFourI (b ^ 2) β H ^ 2 + somosFourJ (b ^ 2) β H) * b := by
  rw [companionEDS_def, TauCeti.normEDS_six, ← companionEDS_def, companionEDS_five]
  ring

/-- Closed form `W 7 = α ^ 2 * I ^ 3 + β ^ 3 * J` (with `α = b ^ 2`) of
`Somos.companionEDS`. -/
theorem companionEDS_seven (b β H : R) :
    companionEDS b β H 7 =
      (b ^ 2) ^ 2 * somosFourI (b ^ 2) β H ^ 3 + β ^ 3 * somosFourJ (b ^ 2) β H := by
  have h := normEDS_odd b (-β) (-somosFourI (b ^ 2) β H) 3
  rw [show (2 * (3 : ℤ) + 1 : ℤ) = 7 by norm_num, show (3 : ℤ) + 2 = 5 by norm_num,
    show (3 : ℤ) - 1 = 2 by norm_num, show (3 : ℤ) + 1 = 4 by norm_num] at h
  rw [companionEDS_def, h, ← companionEDS_def, companionEDS_five, companionEDS_three,
    companionEDS_two, companionEDS_four]
  ring

private lemma map_somosFourI {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (α β H : R) : f (somosFourI α β H) = somosFourI (f α) (f β) (f H) := by
  simp only [somosFourI_def, map_add, map_pow, map_mul]

private lemma map_somosFourJ {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S]
    (f : F) (α β H : R) : f (somosFourJ α β H) = somosFourJ (f α) (f β) (f H) := by
  simp only [somosFourJ_def, map_sub, map_mul, map_pow, map_somosFourI]

open Polynomial in
private lemma normEDS_eight (b c d : R) :
    normEDS b c d 8 =
      (c ^ 3 * d * (normEDS b c d 5 - d ^ 2) - d * normEDS b c d 5 ^ 2) * b := by
  let bX : R[X] := X
  let cC : R[X] := C c
  let dC : R[X] := C d
  have h8 : normEDS bX cC dC 8 * bX =
      (cC ^ 3 * dC * (normEDS bX cC dC 5 - dC ^ 2) - dC * normEDS bX cC dC 5 ^ 2) * bX ^ 2 := by
    have hev := normEDS_even bX cC dC 4
    rw [show (2 * (4 : ℤ) : ℤ) = 8 by norm_num, show (4 : ℤ) - 1 = 3 by norm_num,
      show (4 : ℤ) + 2 = 6 by norm_num, show (4 : ℤ) - 2 = 2 by norm_num,
      show (4 : ℤ) + 1 = 5 by norm_num] at hev
    rw [hev, normEDS_three, normEDS_four, normEDS_two, TauCeti.normEDS_six]
    ring
  have huniv : normEDS bX cC dC 8 =
      (cC ^ 3 * dC * (normEDS bX cC dC 5 - dC ^ 2) - dC * normEDS bX cC dC 5 ^ 2) * bX := by
    have h8' : normEDS bX cC dC 8 * bX =
        ((cC ^ 3 * dC * (normEDS bX cC dC 5 - dC ^ 2) - dC * normEDS bX cC dC 5 ^ 2) * bX) *
          bX := by
      linear_combination h8
    ext k
    have hk := congr_arg (fun f : R[X] ↦ f.coeff (k + 1)) h8'
    simpa [bX, coeff_mul_X] using hk
  have hev := congr_arg (evalRingHom b) huniv
  simpa only [bX, cC, dC, map_normEDS, map_mul, map_sub, map_pow, coe_evalRingHom, eval_X,
    eval_C] using hev

/-- Closed form `W 8 = (J ^ 2 - β ^ 3 * (I ^ 2 + J)) * I * b` of `Somos.companionEDS`. -/
theorem companionEDS_eight (b β H : R) :
    companionEDS b β H 8 =
      (somosFourJ (b ^ 2) β H ^ 2 -
        β ^ 3 * (somosFourI (b ^ 2) β H ^ 2 + somosFourJ (b ^ 2) β H)) *
        somosFourI (b ^ 2) β H * b := by
  rw [companionEDS_def, normEDS_eight, ← companionEDS_def, companionEDS_five]
  ring

/-- Closed form `W 9 = -β * (α ^ 2 * I ^ 3 * (I ^ 2 + J) + J ^ 3)` (with `α = b ^ 2`) of
`Somos.companionEDS`. -/
theorem companionEDS_nine (b β H : R) :
    companionEDS b β H 9 =
      -β * ((b ^ 2) ^ 2 * somosFourI (b ^ 2) β H ^ 3 *
        (somosFourI (b ^ 2) β H ^ 2 + somosFourJ (b ^ 2) β H) +
        somosFourJ (b ^ 2) β H ^ 3) := by
  have h := normEDS_odd b (-β) (-somosFourI (b ^ 2) β H) 4
  rw [show (2 * (4 : ℤ) + 1 : ℤ) = 9 by norm_num, show (4 : ℤ) + 2 = 6 by norm_num,
    show (4 : ℤ) - 1 = 3 by norm_num, show (4 : ℤ) + 1 = 5 by norm_num] at h
  rw [companionEDS_def, h, ← companionEDS_def, companionEDS_six, companionEDS_four,
    companionEDS_three, companionEDS_five]
  ring

/-- `Somos.companionEDS b β H` is an elliptic net over any commutative ring `R`. -/
theorem isEllipticNet_companionEDS (b β H : R) : IsEllipticNet (companionEDS b β H) := by
  rw [companionEDS_def]
  exact IsEllipticNet.normEDS b (-β) (-somosFourI (b ^ 2) β H)

/-- `Somos.companionEDS b β H` is an elliptic sequence over any commutative ring `R`. -/
theorem isEllipticSequence_companionEDS (b β H : R) :
    IsEllipticSequence (companionEDS b β H) :=
  (isEllipticNet_companionEDS b β H).isEllipticSequence

/-- `Somos.companionEDS b β H` is an elliptic divisibility sequence over any commutative ring
`R`. -/
theorem isEllipticDvdSequence_companionEDS (b β H : R) :
    IsEllipticDvdSequence (companionEDS b β H) := by
  rw [companionEDS_def]
  exact IsEllipticDvdSequence.normEDS b (-β) (-somosFourI (b ^ 2) β H)

/-- Anti-symmetry `W (-n) = -W n` of `Somos.companionEDS`. -/
@[simp]
theorem companionEDS_neg (b β H : R) (n : ℤ) :
    companionEDS b β H (-n) = -companionEDS b β H n := by
  rw [companionEDS_def, normEDS_neg]

end CompanionEDS

section EllipticSomosFour

variable {R : Type*} [CommRing R]

/-- The four-term elliptic-sequence recurrence with `W 1 ^ 2` factor: every elliptic sequence
`W : ℤ → R` satisfies
`W n * W (n + 4) * W 1 ^ 2 = W 2 ^ 2 * W (n + 1) * W (n + 3) - W 1 * W 3 * W (n + 2) ^ 2`. -/
theorem somosFour_of_isEllipticSequence_mul_sq {W : ℤ → R} (hW : IsEllipticSequence W) (n : ℤ) :
    W n * W (n + 4) * W 1 ^ 2 =
      W 2 ^ 2 * W (n + 1) * W (n + 3) - W 1 * W 3 * W (n + 2) ^ 2 := by
  have hrel := hW (n + 2) 2 1
  simp only [IsEllipticNet.rel, add_zero] at hrel
  have ha : n + 2 + 2 = n + 4 := by ring
  have hb : n + 2 - 2 = n := by ring
  have hc : n + 2 + 1 = n + 3 := by ring
  have hd : n + 2 - 1 = n + 1 := by ring
  have he : (2 : ℤ) + 1 = 3 := by ring
  have hf : (2 : ℤ) - 1 = 1 := by ring
  rw [ha, hb, hc, hd, he, hf] at hrel
  linear_combination hrel

/-- Any elliptic sequence `W : ℤ → R` normalised with `W 1 = 1` satisfies the Somos-4 recurrence
`IsSomosFour (W 2 ^ 2) (-W 3) W`. -/
theorem isSomosFour_of_isEllipticSequence {W : ℤ → R} (hW : IsEllipticSequence W) (h1 : W 1 = 1) :
    IsSomosFour (W 2 ^ 2) (-W 3) W := by
  rw [isSomosFour_iff]
  intro n
  have h := somosFour_of_isEllipticSequence_mul_sq hW n
  rw [h1] at h
  linear_combination h

/-- `Somos.companionEDS b β H` satisfies the autonomous Somos-4 recurrence with parameters
`(b ^ 2, β)`. -/
theorem companionEDS_isSomosFour (b β H : R) :
    IsSomosFour (b ^ 2) β (companionEDS b β H) := by
  have h := isSomosFour_of_isEllipticSequence
    (isEllipticSequence_companionEDS b β H) (companionEDS_one b β H)
  simpa only [companionEDS_two, companionEDS_three, neg_neg] using h

end EllipticSomosFour

section SomosFive

variable {K : Type*} [Field K]

/-- The Somos-5 companion identity: for any field `K` and everywhere nonzero Somos-4 sequence
`t : ℤ → K` with first integral `H = somosFourInvariant α β t 0`, we have
`t n * t (n + 5) + β * t (n + 1) * t (n + 4) = somosFourI α β H * t (n + 2) * t (n + 3)` for all
`n : ℤ`. -/
theorem somosFive_of_isSomosFour {α β H : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (hH : H = somosFourInvariant α β t 0) (n : ℤ) :
    t n * t (n + 5) + β * t (n + 1) * t (n + 4) =
      somosFourI α β H * t (n + 2) * t (n + 3) := by
  have hHn : H = somosFourInvariant α β t n :=
    hH.trans (somosFourInvariant_eq ht ht_ne 0 n)
  have h3 := somosFourInvariant_eq_three_term (ht n)
    (ht_ne n) (ht_ne (n + 1)) (ht_ne (n + 2)) (ht_ne (n + 3))
  rw [← hHn] at h3
  have hn0 := (isSomosFour_iff α β t).mp ht n
  have hn1 := (isSomosFour_iff α β t).mp ht (n + 1)
  have s1 : n + 1 + 1 = n + 2 := by ring
  have s2 : n + 1 + 2 = n + 3 := by ring
  have s3 : n + 1 + 3 = n + 4 := by ring
  have s4 : n + 1 + 4 = n + 5 := by ring
  rw [s1, s2, s3, s4] at hn1
  have hclear :
      H * (t (n + 1) * t (n + 2) * t (n + 3)) =
        t n * t (n + 3) ^ 2 + α * t (n + 2) ^ 3 + t (n + 1) ^ 2 * t (n + 4) := by
    have hmul := congr_arg (· * (t (n + 1) * t (n + 2) * t (n + 3))) h3.symm
    have hne1 : t (n + 1) ≠ 0 := ht_ne (n + 1)
    have hne2 : t (n + 2) ≠ 0 := ht_ne (n + 2)
    have hne3 : t (n + 3) ≠ 0 := ht_ne (n + 3)
    field_simp [hne1, hne2, hne3] at hmul
    linear_combination -hmul
  rw [somosFourI_def]
  apply mul_left_cancel₀ (ht_ne (n + 1))
  linear_combination t n * hn1 + α * t (n + 2) * hn0 - β * hclear

/-- Equivalently, an everywhere nonzero Somos-4 sequence `t : ℤ → K` satisfies the three-term
Somos-5 recurrence `IsSomosN (-β) (somosFourI α β H) 5 t`. -/
theorem isSomosN_five_of_isSomosFour {α β H : K} {t : ℤ → K}
    (ht : IsSomosFour α β t) (ht_ne : ∀ k : ℤ, t k ≠ 0)
    (hH : H = somosFourInvariant α β t 0) :
    IsSomosN (-β) (somosFourI α β H) 5 t := by
  rw [isSomosN_iff]
  intro n
  have h5 : n + 5 - 1 = n + 4 := by ring
  have h3 : n + 5 - 2 = n + 3 := by ring
  rw [h5, h3]
  linear_combination somosFive_of_isSomosFour ht ht_ne hH n

end SomosFive

/-! ### Ward's integrality and divisibility theorem -/

section WardTheorem

/-- Integrality and Somos-4 recurrence in Ward's theorem: for integers `W₂, W₃, W₄` with
`W₂ ∣ W₄`, the integer-valued sequence `W := normEDS W₂ W₃ (W₄ / W₂)` satisfies `W 0 = 0`,
`W 1 = 1`, `W 2 = W₂`, `W 3 = W₃`, `W 4 = W₄`, and the normalised elliptic-sequence Somos-4
recurrence. -/
theorem ward_eds_normEDS_int (W₂ W₃ W₄ : ℤ) (h24 : W₂ ∣ W₄) :
    let W : ℤ → ℤ := normEDS W₂ W₃ (W₄ / W₂)
    W 0 = 0 ∧ W 1 = 1 ∧ W 2 = W₂ ∧ W 3 = W₃ ∧ W 4 = W₄ ∧
      ∀ n : ℤ, W n * W (n + 4) =
        W 2 ^ 2 * W (n + 1) * W (n + 3) - W 1 * W 3 * W (n + 2) ^ 2 := by
  refine ⟨normEDS_zero .., normEDS_one .., normEDS_two .., normEDS_three .., ?_, ?_⟩
  · rw [normEDS_four, Int.ediv_mul_cancel h24]
  · intro n
    have hrec := somosFour_of_isEllipticSequence_mul_sq
      (IsEllipticSequence.normEDS W₂ W₃ (W₄ / W₂)) n
    rw [normEDS_one] at hrec ⊢
    linear_combination hrec

/-- Divisibility property in Ward's theorem: for integers `W₂, W₃, W₄` with `W₂ ∣ W₄`,
`W := normEDS W₂ W₃ (W₄ / W₂)` satisfies `W 4 = W₄` and is an integer elliptic divisibility
sequence (`W n ∣ W m` whenever `n ∣ m`). -/
theorem ward_eds_normEDS_dvd (W₂ W₃ W₄ : ℤ) (h24 : W₂ ∣ W₄) :
    let W : ℤ → ℤ := normEDS W₂ W₃ (W₄ / W₂)
    W 4 = W₄ ∧ IsEllipticDvdSequence W ∧ ∀ n m : ℤ, n ∣ m → W n ∣ W m := by
  refine ⟨?_, IsEllipticDvdSequence.normEDS W₂ W₃ (W₄ / W₂),
    IsDvdSequence.normEDS W₂ W₃ (W₄ / W₂)⟩
  rw [normEDS_four, Int.ediv_mul_cancel h24]

/-- Uniqueness, integrality, and divisibility for elliptic sequences over an integral domain of
characteristic zero: any `W : ℤ → R` satisfying `IsEllipticSequence W` with `W 1 = 1`,
`W 2 = W₂ ≠ 0`, `W 3 = W₃`, `W 4 = W₄` (`W₂, W₃, W₄ : ℤ`, `W₂ ∣ W₄`) agrees with the cast of
`normEDS W₂ W₃ (W₄ / W₂) : ℤ → ℤ`, hence vanishes at `0`, is integer-valued, and inherits integer
divisibility at divisible indices. -/
theorem ward_eds_of_isEllipticSequence {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {W : ℤ → R} (hW : IsEllipticSequence W) (h1 : W 1 = 1)
    {W₂ W₃ W₄ : ℤ} (h2 : W 2 = (W₂ : R)) (hW₂ : W₂ ≠ 0)
    (h3 : W 3 = (W₃ : R)) (h4 : W 4 = (W₄ : R)) (h24 : W₂ ∣ W₄) :
    (∀ n : ℤ, W n = ((normEDS W₂ W₃ (W₄ / W₂) n : ℤ) : R)) ∧
      W 0 = 0 ∧
      (∀ n : ℤ, W n ∈ Set.range (Int.cast : ℤ → R)) ∧
      (∀ n m : ℤ, n ∣ m → ∃ q : ℤ, W m = W n * (q : R)) := by
  let w : ℤ → ℤ := normEDS W₂ W₃ (W₄ / W₂)
  let V : ℤ → R := fun n ↦ (w n : R)
  have hV : IsEllipticSequence V := (IsEllipticSequence.normEDS W₂ W₃ (W₄ / W₂)).comp
    (Int.castRingHom R)
  have h1_mem : W 1 ∈ nonZeroDivisors R := by
    rw [h1]
    exact one_mem (nonZeroDivisors R)
  have h2_mem : W 2 ∈ nonZeroDivisors R := by
    rw [h2]
    exact mem_nonZeroDivisors_of_ne_zero (Int.cast_ne_zero.mpr hW₂)
  have hV1 : W 1 = V 1 := by simp [V, w, h1]
  have hV2 : W 2 = V 2 := by simp [V, w, h2]
  have hV3 : W 3 = V 3 := by simp [V, w, h3]
  have hV4 : W 4 = V 4 := by
    simp [V, w, h4, normEDS_four, Int.ediv_mul_cancel h24]
  have hWV : W = V := hW.ext hV h1_mem h2_mem hV1 hV2 hV3 hV4
  refine ⟨fun n ↦ congr_fun hWV n, ?_, ?_, ?_⟩
  · simpa [V, w] using congr_fun hWV 0
  · intro n
    exact ⟨w n, (congr_fun hWV n).symm⟩
  · intro n m hnm
    obtain ⟨q, hq⟩ := IsDvdSequence.normEDS W₂ W₃ (W₄ / W₂) n m hnm
    refine ⟨q, ?_⟩
    rw [congr_fun hWV m, congr_fun hWV n]
    simpa [V, w] using congr_arg (Int.cast : ℤ → R) hq

/-- Converse of Ward's theorem: any integer elliptic divisibility sequence `W : ℤ → ℤ` with
`W 1 = 1` satisfies `W 0 = 0`, `W 2 ∣ W 4`, and the normalised Somos-4 recurrence. -/
theorem ward_eds_converse {W : ℤ → ℤ} (hW : IsEllipticDvdSequence W) (h1 : W 1 = 1) :
    W 0 = 0 ∧ W 2 ∣ W 4 ∧
      ∀ n : ℤ, W n * W (n + 4) =
        W 2 ^ 2 * W (n + 1) * W (n + 3) - W 1 * W 3 * W (n + 2) ^ 2 := by
  have h0_pow : W 0 ^ 4 = 0 := by
    have hrel := hW.left 0 0 0
    simp only [IsEllipticNet.rel, add_zero, sub_self] at hrel
    linear_combination hrel
  have h0 : W 0 = 0 := eq_zero_of_pow_eq_zero h0_pow
  refine ⟨h0, hW.right 2 4 ⟨2, by norm_num⟩, fun n ↦ ?_⟩
  have hrec := somosFour_of_isEllipticSequence_mul_sq hW.left n
  rw [h1] at hrec ⊢
  linear_combination hrec

end WardTheorem

/-! ### Non-vacuity witness on classical Somos-4 and sharpness example -/

section Witness

/-- Auxiliary `ℕ`-indexed classical Somos-4 sequence starting at `(1, 1, 1, 1)` over `ℚ`. -/
def classicalSomosFourNat : ℕ → ℚ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | 3 => 1
  | n + 4 =>
    (classicalSomosFourNat (n + 1) * classicalSomosFourNat (n + 3) +
      classicalSomosFourNat (n + 2) ^ 2) / classicalSomosFourNat n

/-- Value `classicalSomosFourNat 0 = 1`. -/
@[simp]
theorem classicalSomosFourNat_zero : classicalSomosFourNat 0 = 1 := by rfl

/-- Value `classicalSomosFourNat 1 = 1`. -/
@[simp]
theorem classicalSomosFourNat_one : classicalSomosFourNat 1 = 1 := by rfl

/-- Value `classicalSomosFourNat 2 = 1`. -/
@[simp]
theorem classicalSomosFourNat_two : classicalSomosFourNat 2 = 1 := by rfl

/-- Value `classicalSomosFourNat 3 = 1`. -/
@[simp]
theorem classicalSomosFourNat_three : classicalSomosFourNat 3 = 1 := by rfl

/-- Recurrence equation for `Somos.classicalSomosFourNat` at `n + 4`. -/
theorem classicalSomosFourNat_add_four (n : ℕ) :
    classicalSomosFourNat (n + 4) =
      (classicalSomosFourNat (n + 1) * classicalSomosFourNat (n + 3) +
        classicalSomosFourNat (n + 2) ^ 2) / classicalSomosFourNat n := by
  rfl

/-- Every term of `Somos.classicalSomosFourNat` is strictly positive. -/
theorem classicalSomosFourNat_pos (n : ℕ) : 0 < classicalSomosFourNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> norm_num
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [classicalSomosFourNat_add_four]
      have hm0 : 0 < classicalSomosFourNat m := ih m (by omega)
      have hm1 : 0 < classicalSomosFourNat (m + 1) := ih (m + 1) (by omega)
      have hm2 : 0 < classicalSomosFourNat (m + 2) := ih (m + 2) (by omega)
      have hm3 : 0 < classicalSomosFourNat (m + 3) := ih (m + 3) (by omega)
      positivity

/-- The bi-infinite classical Somos-4 sequence `(1, 1, 1, 1)` over `ℚ`, extended symmetrically via
`t (3 - n) = t n`. -/
def classicalSomosFour (n : ℤ) : ℚ :=
  if 0 ≤ n then classicalSomosFourNat n.toNat else classicalSomosFourNat (3 - n).toNat

/-- Definitional formula for `Somos.classicalSomosFour`. -/
theorem classicalSomosFour_def (n : ℤ) :
    classicalSomosFour n =
      if 0 ≤ n then classicalSomosFourNat n.toNat else classicalSomosFourNat (3 - n).toNat := by
  rfl

/-- Compatibility of `Somos.classicalSomosFour` with `Somos.classicalSomosFourNat` on `ℕ`. -/
@[simp]
theorem classicalSomosFour_ofNat (n : ℕ) :
    classicalSomosFour n = classicalSomosFourNat n := by
  simp [classicalSomosFour_def]

/-- Every term of `Somos.classicalSomosFour` is strictly positive. -/
theorem classicalSomosFour_pos (n : ℤ) : 0 < classicalSomosFour n := by
  rw [classicalSomosFour_def]
  split_ifs <;> exact classicalSomosFourNat_pos _

/-- Every term of `Somos.classicalSomosFour` is nonzero. -/
theorem classicalSomosFour_ne_zero (n : ℤ) : classicalSomosFour n ≠ 0 :=
  (classicalSomosFour_pos n).ne'

private lemma classicalSomosFour_symm (k : ℤ) :
    classicalSomosFour (3 - k) = classicalSomosFour k := by
  rw [classicalSomosFour_def, classicalSomosFour_def]
  split_ifs with h1 h2 h2
  · have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num
  · rfl
  · have hk : (3 - (3 - k)).toNat = k.toNat := by omega
    rw [hk]
  · omega

private lemma classicalSomosFour_rec_nonneg (n : ℤ) (hn : 0 ≤ n) :
    classicalSomosFour n * classicalSomosFour (n + 4) =
      classicalSomosFour (n + 1) * classicalSomosFour (n + 3) +
        classicalSomosFour (n + 2) ^ 2 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have h1 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : ((m : ℤ) + 2) = ((m + 2 : ℕ) : ℤ) := by push_cast; ring
  have h3 : ((m : ℤ) + 3) = ((m + 3 : ℕ) : ℤ) := by push_cast; ring
  have h4 : ((m : ℤ) + 4) = ((m + 4 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, h3, h4]
  simp only [classicalSomosFour_ofNat, classicalSomosFourNat_add_four]
  have hm_ne : classicalSomosFourNat m ≠ 0 := (classicalSomosFourNat_pos m).ne'
  field_simp [hm_ne]

/-- The classical Somos-4 sequence `Somos.classicalSomosFour` satisfies `IsSomosFour (1 : ℚ) 1`. -/
theorem isSomosFour_classicalSomosFour : IsSomosFour (1 : ℚ) 1 classicalSomosFour := by
  rw [isSomosFour_iff]
  intro n
  simp only [one_mul]
  rcases le_or_gt 0 n with hn | hn
  · exact classicalSomosFour_rec_nonneg n hn
  · have hm : 0 ≤ -1 - n := by omega
    have hrec := classicalSomosFour_rec_nonneg (-1 - n) hm
    have s0 : classicalSomosFour (-1 - n) = classicalSomosFour (n + 4) := by
      simpa [show 3 - (-1 - n) = n + 4 by ring] using
        (classicalSomosFour_symm (-1 - n)).symm
    have s1 : classicalSomosFour (-1 - n + 1) = classicalSomosFour (n + 3) := by
      simpa [show 3 - (-1 - n + 1) = n + 3 by ring] using
        (classicalSomosFour_symm (-1 - n + 1)).symm
    have s2 : classicalSomosFour (-1 - n + 2) = classicalSomosFour (n + 2) := by
      simpa [show 3 - (-1 - n + 2) = n + 2 by ring] using
        (classicalSomosFour_symm (-1 - n + 2)).symm
    have s3 : classicalSomosFour (-1 - n + 3) = classicalSomosFour (n + 1) := by
      simpa [show 3 - (-1 - n + 3) = n + 1 by ring] using
        (classicalSomosFour_symm (-1 - n + 3)).symm
    have s4 : classicalSomosFour (-1 - n + 4) = classicalSomosFour n := by
      simpa [show 3 - (-1 - n + 4) = n by ring] using
        (classicalSomosFour_symm (-1 - n + 4)).symm
    rw [s0, s1, s2, s3, s4] at hrec
    linear_combination hrec

/-- First seven nonnegative values `t 0 .. t 6` of `Somos.classicalSomosFour`:
`1, 1, 1, 1, 2, 3, 7`. -/
theorem classicalSomosFour_values :
    classicalSomosFour 0 = 1 ∧ classicalSomosFour 1 = 1 ∧
      classicalSomosFour 2 = 1 ∧ classicalSomosFour 3 = 1 ∧
      classicalSomosFour 4 = 2 ∧ classicalSomosFour 5 = 3 ∧
      classicalSomosFour 6 = 7 := by
  have hn4 : classicalSomosFourNat 4 = 2 := by
    rw [classicalSomosFourNat_add_four]
    norm_num
  have hn5 : classicalSomosFourNat 5 = 3 := by
    rw [classicalSomosFourNat_add_four]
    norm_num [hn4]
  have hn6 : classicalSomosFourNat 6 = 7 := by
    rw [classicalSomosFourNat_add_four]
    norm_num [hn4, hn5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (classicalSomosFour_ofNat 0).trans classicalSomosFourNat_zero
  · exact (classicalSomosFour_ofNat 1).trans classicalSomosFourNat_one
  · exact (classicalSomosFour_ofNat 2).trans classicalSomosFourNat_two
  · exact (classicalSomosFour_ofNat 3).trans classicalSomosFourNat_three
  · exact (classicalSomosFour_ofNat 4).trans hn4
  · exact (classicalSomosFour_ofNat 5).trans hn5
  · exact (classicalSomosFour_ofNat 6).trans hn6

/-- First integral `H = 4` on the classical Somos-4 sequence `(1, 1, 1, 1)`. -/
theorem somosFourInvariant_classicalSomosFour :
    somosFourInvariant (1 : ℚ) 1 classicalSomosFour 0 = 4 := by
  obtain ⟨h0, h1, h2, h3, -, -, -⟩ := classicalSomosFour_values
  rw [somosFourInvariant_zero, h0, h1, h2, h3]
  norm_num

/-- Weierstrass invariant `g₂ = 4` for `(α, β, H) = (1, 1, 4)`. -/
theorem somosFourCurveG₂_classicalSomosFour : somosFourCurveG₂ (1 : ℚ) 1 4 = 4 := by
  rw [somosFourCurveG₂_def]
  norm_num

/-- Weierstrass invariant `g₃ = -1` for `(α, β, H) = (1, 1, 4)`. -/
theorem somosFourCurveG₃_classicalSomosFour : somosFourCurveG₃ (1 : ℚ) 1 4 = -1 := by
  rw [somosFourCurveG₃_def]
  norm_num

/-- Nonvanishing curve discriminant `g₂ ^ 3 - 27 * g₃ ^ 2 = 37 ≠ 0` for the classical
Somos-4 sequence `(1, 1, 1, 1)`. -/
theorem somosFourCurve_disc_classicalSomosFour :
    somosFourCurveG₂ (1 : ℚ) 1 4 ^ 3 - 27 * somosFourCurveG₃ (1 : ℚ) 1 4 ^ 2 = 37 ∧
      somosFourCurveG₂ (1 : ℚ) 1 4 ^ 3 - 27 * somosFourCurveG₃ (1 : ℚ) 1 4 ^ 2 ≠ 0 := by
  rw [somosFourCurveG₂_classicalSomosFour, somosFourCurveG₃_classicalSomosFour]
  norm_num

/-- Auxiliary invariant `I = 5` for `(α, β, H) = (1, 1, 4)` over `ℤ`. -/
theorem somosFourI_classicalSomosFour : somosFourI (1 : ℤ) 1 4 = 5 := by
  rw [somosFourI_def]
  norm_num

/-- Auxiliary invariant `J = 4` for `(α, β, H) = (1, 1, 4)` over `ℤ`. -/
theorem somosFourJ_classicalSomosFour : somosFourJ (1 : ℤ) 1 4 = 4 := by
  rw [somosFourJ_def, somosFourI_classicalSomosFour]
  norm_num

/-- Initial companion elliptic sequence values `W 0 .. W 6` for `(b, β, H) = (1, 1, 4)` over `ℤ`:
`0, 1, 1, -1, -5, -4, 29`. -/
theorem companionEDS_classicalSomosFour :
    companionEDS (1 : ℤ) 1 4 0 = 0 ∧ companionEDS (1 : ℤ) 1 4 1 = 1 ∧
      companionEDS (1 : ℤ) 1 4 2 = 1 ∧ companionEDS (1 : ℤ) 1 4 3 = -1 ∧
      companionEDS (1 : ℤ) 1 4 4 = -5 ∧ companionEDS (1 : ℤ) 1 4 5 = -4 ∧
      companionEDS (1 : ℤ) 1 4 6 = 29 := by
  refine ⟨companionEDS_zero .., companionEDS_one .., companionEDS_two ..,
    companionEDS_three .., ?_, ?_, ?_⟩
  · rw [companionEDS_four, one_pow, somosFourI_classicalSomosFour]; norm_num
  · rw [companionEDS_five, one_pow, somosFourJ_classicalSomosFour]
  · rw [companionEDS_six, one_pow, somosFourI_classicalSomosFour, somosFourJ_classicalSomosFour]
    norm_num

/-- Sharpness witness for Ward's theorem: `normEDS (2 : ℚ) 1 (1 / 2)` is an elliptic sequence
with integer initial values `(0, 1, 2, 1, 1)` violating `2 ∣ 1`, and its sixth term `27 / 2` is
not an integer. -/
theorem not_mem_range_intCast_normEDS_two_one_half_six :
    normEDS (2 : ℚ) 1 (1 / 2) 6 = 27 / 2 ∧
      normEDS (2 : ℚ) 1 (1 / 2) 6 ∉ Set.range (Int.cast : ℤ → ℚ) := by
  have h5 : normEDS (2 : ℚ) 1 (1 / 2) 5 = 7 := by
    have h := normEDS_odd (2 : ℚ) 1 (1 / 2) 2
    norm_num at h
    linear_combination h
  have h6 : normEDS (2 : ℚ) 1 (1 / 2) 6 = 27 / 2 := by
    rw [TauCeti.normEDS_six, h5]
    norm_num
  refine ⟨h6, ?_⟩
  rintro ⟨k, hk⟩
  rw [h6] at hk
  have h2k : ((2 * k : ℤ) : ℚ) = (27 : ℚ) := by
    push_cast
    rw [hk]
    norm_num
  have h2k' : 2 * k = 27 := Int.cast_injective h2k
  omega

end Witness

end Papers.arxiv_2307_05866
