module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Grand Motzkin paths and
   $\{0,1,2\}$-trees -- a simple bijection", arXiv:2308.07884, https://arxiv.org/abs/2308.07884.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import PaperLib.Combinatorics.Enumerative.CentralTrinomial
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Mathlib.RingTheory.PowerSeries.PiTopology

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Generating Series and Radical Expansions for Trees, Motzkin Paths, and Grand Motzkin Paths

This module formalizes the formal generating-series equations and closed-form radical expansions
from Sections 1 and 2 of Helmut Prodinger, *"Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple
bijection"* (`arXiv:2308.07884v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.07884».unaryBinaryTreeSeries`,
  `Papers.«arxiv-2308.07884».unaryBinaryTreeSeries_eq`,
  `Papers.«arxiv-2308.07884».eq_unaryBinaryTreeSeries_iff`,
  `Papers.«arxiv-2308.07884».two_mul_X_mul_unaryBinaryTreeSeries_eq_sub_posSqrt`:
  generating series $Q(z) = z M(z)$ of $\{0, 1, 2\}$-trees, unique functional equation
  $Q = z + z Q + z Q^2$, and radical identity $2 z Q(z) = 1 - z - \sqrt{1 - 2z - 3z^2}$.
- `Papers.«arxiv-2308.07884».orderedTreeSeries`,
  `Papers.«arxiv-2308.07884».one_sub_mul_orderedTreeSeries_eq_X`,
  `Papers.«arxiv-2308.07884».orderedTreeSeries_eq_X_mul_subst_geometric`,
  `Papers.«arxiv-2308.07884».eq_orderedTreeSeries_iff`,
  `Papers.«arxiv-2308.07884».two_mul_orderedTreeSeries_eq_one_sub_posSqrt`:
  ordered-tree generating series $P(z) = \sum_{n \ge 0} C_n z^{n+1}$, geometric substitution
  identity $P = z \sum_{k \ge 0} P^k$, uniqueness, and radical identity $2 P(z) = 1 - \sqrt{1-4z}$.
- `Papers.«arxiv-2308.07884».levelMotzkinSeries`,
  `Papers.«arxiv-2308.07884».grandMotzkinSeries`,
  `Papers.«arxiv-2308.07884».hasSum_grandMotzkinSeries`,
  `Papers.«arxiv-2308.07884».grandMotzkinSeries_eq_invOfUnit_posSqrt`,
  `Papers.«arxiv-2308.07884».superTreeSeries`,
  `Papers.«arxiv-2308.07884».superTreeSeries_eq_X_sq_mul_invOfUnit_posSqrt`:
  level-$k$ Motzkin series $z^k M^{k+1}$, Grand Motzkin series $\sum_{k \ge 0} z^{2k} M^{2k+1} =
  (1 - 2z - 3z^2)^{-1/2}$, and super-rooted $\{0, 1, 2\}$-tree series
  $z \sum_{k \ge 0} Q^{2k+1} = z^2 (1 - 2z - 3z^2)^{-1/2}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.07884v1`):

- Section 1, lines 156--173: Motzkin generating series $M = 1 + z M + z^2 M^2$, ordered-tree series
  $P = z / (1 - P) = (1 - \sqrt{1 - 4z}) / 2$, and $\{0, 1, 2\}$-tree series
  $Q = z + z Q + z Q^2 = (1 - z - \sqrt{1 - 2z - 3z^2}) / (2z) = z M(z)$.
- Section 2, lines 229, 257--268: level-$k$ Motzkin series $z^k M^{k+1}$, Grand Motzkin series
  $M + \sum_{k \ge 1} z^{2k} M^{2k+1} = \sum_{k \ge 0} z^{2k} M^{2k+1} = (1 - 2z - 3z^2)^{-1/2}$,
  and super-rooted $\{0, 1, 2\}$-tree series $z \sum_{k \ge 0} Q^{2k+1} =
  z^2 (1 - 2z - 3z^2)^{-1/2}$.
-/

@[expose] public section

open Filter Finset
open scoped PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2308_07884

/-! ### Formal generating series for trees and Grand Motzkin paths -/

section GeneratingSeries

section Semiring

variable (R : Type*) [Semiring R]

/-- Generating series $Q(X) = X M_R(X) \in R\llbracket X \rrbracket$ of $\{0, 1, 2\}$-trees counted
by number of nodes. -/
noncomputable def unaryBinaryTreeSeries : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.motzkinSeries R

/-- Definitional expansion of `unaryBinaryTreeSeries`. -/
theorem unaryBinaryTreeSeries_def :
    unaryBinaryTreeSeries R = PowerSeries.X * PowerSeries.motzkinSeries R :=
  rfl

/-- Generating series $P(X) = X C_R(X) = \sum_{n \ge 0} C_n X^{n+1} \in R\llbracket X \rrbracket$
of ordered trees counted by number of nodes. -/
noncomputable def orderedTreeSeries : R⟦X⟧ :=
  PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R)

/-- Definitional expansion of `orderedTreeSeries`. -/
theorem orderedTreeSeries_def :
    orderedTreeSeries R = PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom R) :=
  rfl

/-- Generating series $X^k M_R(X)^{k+1} \in R\llbracket X \rrbracket$ of Motzkin paths ending at
level $k \in \mathbb{N}$. -/
noncomputable def levelMotzkinSeries (k : ℕ) : R⟦X⟧ :=
  PowerSeries.X ^ k * PowerSeries.motzkinSeries R ^ (k + 1)

/-- Definitional expansion of `levelMotzkinSeries`. -/
theorem levelMotzkinSeries_def (k : ℕ) :
    levelMotzkinSeries R k = PowerSeries.X ^ k * PowerSeries.motzkinSeries R ^ (k + 1) :=
  rfl

variable {R}

/-- The constant coefficient of `unaryBinaryTreeSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_unaryBinaryTreeSeries :
    PowerSeries.constantCoeff (unaryBinaryTreeSeries R) = 0 := by
  simp [unaryBinaryTreeSeries_def]

/-- The degree-`0` coefficient of `unaryBinaryTreeSeries R` is `0`. -/
@[simp, grind =]
theorem coeff_zero_unaryBinaryTreeSeries :
    PowerSeries.coeff 0 (unaryBinaryTreeSeries R) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_unaryBinaryTreeSeries]

/-- For every $n \in \mathbb{N}$, $[X^{n+1}] Q_R(X) = M_n$, enumerating $\{0, 1, 2\}$-trees on
$n + 1$ nodes by Motzkin paths of length $n$. -/
@[simp, grind =]
theorem coeff_succ_unaryBinaryTreeSeries (n : ℕ) :
    PowerSeries.coeff (n + 1) (unaryBinaryTreeSeries R) = (Nat.motzkin n : R) := by
  simp [unaryBinaryTreeSeries_def]

/-- Semiring homomorphisms preserve `unaryBinaryTreeSeries`. -/
@[simp]
theorem map_unaryBinaryTreeSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (unaryBinaryTreeSeries R).map f = unaryBinaryTreeSeries S := by
  simp [unaryBinaryTreeSeries_def]

/-- The constant coefficient of `orderedTreeSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_orderedTreeSeries :
    PowerSeries.constantCoeff (orderedTreeSeries R) = 0 := by
  simp [orderedTreeSeries_def]

/-- The degree-`0` coefficient of `orderedTreeSeries R` is `0`. -/
@[simp, grind =]
theorem coeff_zero_orderedTreeSeries :
    PowerSeries.coeff 0 (orderedTreeSeries R) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_orderedTreeSeries]

/-- For every $n \in \mathbb{N}$, $[X^{n+1}] P_R(X) = C_n$. -/
@[simp, grind =]
theorem coeff_succ_orderedTreeSeries (n : ℕ) :
    PowerSeries.coeff (n + 1) (orderedTreeSeries R) = (catalan n : R) := by
  simp [orderedTreeSeries_def]

/-- Semiring homomorphisms preserve `orderedTreeSeries`. -/
@[simp]
theorem map_orderedTreeSeries {S : Type*} [Semiring S] (f : R →+* S) :
    (orderedTreeSeries R).map f = orderedTreeSeries S := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp

/-- At level $0$, `levelMotzkinSeries R 0` coincides with `motzkinSeries R`. -/
@[simp, grind =]
theorem levelMotzkinSeries_zero :
    levelMotzkinSeries R 0 = PowerSeries.motzkinSeries R := by
  simp [levelMotzkinSeries_def]

private theorem X_mul_comm_semiring (G : R⟦X⟧) : PowerSeries.X * G = G * PowerSeries.X := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_mul_X]

private theorem X_mul_sq_semiring (G : R⟦X⟧) :
    (PowerSeries.X * G) ^ 2 = PowerSeries.X ^ 2 * G ^ 2 := by
  calc
    (PowerSeries.X * G) ^ 2 = PowerSeries.X * (G * PowerSeries.X) * G := by
      simp [pow_two, mul_assoc]
    _ = PowerSeries.X * (PowerSeries.X * G) * G := by rw [← X_mul_comm_semiring]
    _ = PowerSeries.X ^ 2 * G ^ 2 := by simp [pow_two, mul_assoc]

private theorem exists_X_mul_of_coeff_zero {F : R⟦X⟧} (h0 : PowerSeries.coeff 0 F = 0) :
    ∃ G : R⟦X⟧, F = PowerSeries.X * G := by
  refine ⟨PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) F, ?_⟩
  ext n
  cases n with
  | zero => simpa using h0
  | succ n => simp [PowerSeries.coeff_succ_X_mul]

private theorem X_mul_right_cancel_semiring {G₁ G₂ : R⟦X⟧}
    (h : PowerSeries.X * G₁ = PowerSeries.X * G₂) : G₁ = G₂ := by
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hn

variable (R)

/-- Over any semiring $R$, the Motzkin generating series satisfies
$M_R(X) = 1 + Q_R(X) + Q_R(X)^2$. -/
theorem one_add_unaryBinaryTreeSeries_add_sq :
    1 + unaryBinaryTreeSeries R + unaryBinaryTreeSeries R ^ 2 = PowerSeries.motzkinSeries R := by
  rw [unaryBinaryTreeSeries_def, X_mul_sq_semiring]
  calc
    1 + PowerSeries.X * PowerSeries.motzkinSeries R +
        PowerSeries.X ^ 2 * PowerSeries.motzkinSeries R ^ 2
      = PowerSeries.X ^ 2 * PowerSeries.motzkinSeries R ^ 2 +
          PowerSeries.X * PowerSeries.motzkinSeries R + 1 := by
        abel
    _ = PowerSeries.motzkinSeries R := PowerSeries.motzkinSeries_eq R

/-- Functional equation $Q_R = X + X Q_R + X Q_R^2$ for the $\{0, 1, 2\}$-tree generating series
over any semiring $R$. -/
theorem unaryBinaryTreeSeries_eq :
    PowerSeries.X + PowerSeries.X * unaryBinaryTreeSeries R +
      PowerSeries.X * unaryBinaryTreeSeries R ^ 2 = unaryBinaryTreeSeries R := by
  calc
    PowerSeries.X + PowerSeries.X * unaryBinaryTreeSeries R +
        PowerSeries.X * unaryBinaryTreeSeries R ^ 2
      = PowerSeries.X * (1 + unaryBinaryTreeSeries R + unaryBinaryTreeSeries R ^ 2) := by
        simp [mul_add]
    _ = PowerSeries.X * PowerSeries.motzkinSeries R := by
        rw [one_add_unaryBinaryTreeSeries_add_sq]
    _ = unaryBinaryTreeSeries R := rfl

/-- Three-factor decomposition identity for Grand Motzkin paths reaching minimum level $-k$ for
$k \ge 1$: $(X \cdot \text{levelMotzkinSeries } R (k - 1)) \cdot M_R \cdot
(X \cdot \text{levelMotzkinSeries } R (k - 1)) = X^{2k} M_R^{2k+1}$. -/
theorem grandMotzkin_three_part_term {k : ℕ} (hk : 1 ≤ k) :
    (PowerSeries.X * levelMotzkinSeries R (k - 1)) * PowerSeries.motzkinSeries R *
        (PowerSeries.X * levelMotzkinSeries R (k - 1)) =
      PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1) := by
  have hcomm : ∀ m : ℕ, PowerSeries.motzkinSeries R ^ m * PowerSeries.X =
      PowerSeries.X * PowerSeries.motzkinSeries R ^ m := fun m ↦ (X_mul_comm_semiring _).symm
  have hpowX : ∀ a m : ℕ, PowerSeries.motzkinSeries R ^ a * PowerSeries.X ^ m =
      PowerSeries.X ^ m * PowerSeries.motzkinSeries R ^ a := by
    intro a m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, ← pow_succ]
  have hk1 : k - 1 + 1 = k := by omega
  have h2k : k + k = 2 * k := by omega
  rw [levelMotzkinSeries_def, hk1, ← mul_assoc PowerSeries.X, ← pow_succ', hk1]
  calc
    PowerSeries.X ^ k * PowerSeries.motzkinSeries R ^ k * PowerSeries.motzkinSeries R *
        (PowerSeries.X ^ k * PowerSeries.motzkinSeries R ^ k)
      = PowerSeries.X ^ k * (PowerSeries.motzkinSeries R ^ k *
          (PowerSeries.motzkinSeries R * PowerSeries.X ^ k)) *
          PowerSeries.motzkinSeries R ^ k := by
        simp [mul_assoc]
    _ = PowerSeries.X ^ k * (PowerSeries.motzkinSeries R ^ k *
          (PowerSeries.X ^ k * PowerSeries.motzkinSeries R)) *
          PowerSeries.motzkinSeries R ^ k := by
        rw [← pow_one (PowerSeries.motzkinSeries R), hpowX 1 k, pow_one]
    _ = PowerSeries.X ^ k * ((PowerSeries.motzkinSeries R ^ k * PowerSeries.X ^ k) *
          PowerSeries.motzkinSeries R) * PowerSeries.motzkinSeries R ^ k := by
        simp [mul_assoc]
    _ = (PowerSeries.X ^ k * PowerSeries.X ^ k) *
          (PowerSeries.motzkinSeries R ^ k * PowerSeries.motzkinSeries R *
            PowerSeries.motzkinSeries R ^ k) := by
        rw [hpowX k k]
        simp [mul_assoc]
    _ = PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1) := by
        rw [← pow_add, h2k, ← pow_succ, ← pow_add, show k + 1 + k = 2 * k + 1 by omega]

variable {R}

/-- Unconditional uniqueness of the $\{0, 1, 2\}$-tree functional equation over any semiring $R$:
a formal power series $F \in R\llbracket X \rrbracket$ satisfies $X + X F + X F^2 = F$ if and only
if $F = Q_R(X)$. -/
theorem eq_unaryBinaryTreeSeries_iff {F : R⟦X⟧} :
    F = unaryBinaryTreeSeries R ↔
      PowerSeries.X + PowerSeries.X * F + PowerSeries.X * F ^ 2 = F := by
  constructor
  · rintro rfl
    exact unaryBinaryTreeSeries_eq R
  · intro hF
    have h0 : PowerSeries.coeff 0 F = 0 := by
      have hc := congrArg (PowerSeries.coeff 0) hF
      simpa using hc.symm
    obtain ⟨G, rfl⟩ := exists_X_mul_of_coeff_zero h0
    have hXG : PowerSeries.X * (PowerSeries.X ^ 2 * G ^ 2 + PowerSeries.X * G + 1) =
        PowerSeries.X * G := by
      have h1 : PowerSeries.X + PowerSeries.X * (PowerSeries.X * G) +
          PowerSeries.X * (PowerSeries.X * G) ^ 2 =
          PowerSeries.X * (PowerSeries.X ^ 2 * G ^ 2 + PowerSeries.X * G + 1) := by
        rw [X_mul_sq_semiring]
        simp only [mul_add, mul_one]
        abel
      exact h1.symm.trans hF
    have hG : G = PowerSeries.motzkinSeries R :=
      PowerSeries.eq_motzkinSeries_iff.mpr (X_mul_right_cancel_semiring hXG)
    rw [hG, unaryBinaryTreeSeries_def]

end Semiring

section SemiringExplicit

/-- Over any semiring $R$, there exists a unique formal power series solving
$X + X F + X F^2 = F$. -/
theorem existsUnique_unaryBinaryTreeSeries (R : Type*) [Semiring R] :
    ∃! F : R⟦X⟧, PowerSeries.X + PowerSeries.X * F + PowerSeries.X * F ^ 2 = F :=
  ⟨unaryBinaryTreeSeries R, unaryBinaryTreeSeries_eq R,
    fun _ hF ↦ eq_unaryBinaryTreeSeries_iff.mpr hF⟩

/-- Quadratic functional equation $P_R^2 + X = P_R$ for the ordered-tree generating series over any
semiring $R$. -/
theorem orderedTreeSeries_sq_add_X (R : Type*) [Semiring R] :
    orderedTreeSeries R ^ 2 + PowerSeries.X = orderedTreeSeries R := by
  have hnat : orderedTreeSeries ℕ ^ 2 + PowerSeries.X = orderedTreeSeries ℕ := by
    rw [orderedTreeSeries_def]
    have hid : PowerSeries.catalanSeries.map (Nat.castRingHom ℕ) = PowerSeries.catalanSeries := by
      ext n
      simp
    rw [hid]
    calc
      (PowerSeries.X * PowerSeries.catalanSeries) ^ 2 + PowerSeries.X
        = PowerSeries.X * (PowerSeries.catalanSeries ^ 2 * PowerSeries.X + 1) := by ring
      _ = PowerSeries.X * PowerSeries.catalanSeries := by
        rw [PowerSeries.catalanSeries_sq_mul_X_add_one]
  have hmap := congrArg (PowerSeries.map (Nat.castRingHom R)) hnat
  simpa using hmap

end SemiringExplicit

section OrderedTreeRing

/-- Over any ring $R$, the ordered-tree generating series satisfies $(1 - P_R) P_R = X$. -/
theorem one_sub_mul_orderedTreeSeries_eq_X (R : Type*) [Ring R] :
    (1 - orderedTreeSeries R) * orderedTreeSeries R = PowerSeries.X := by
  have h := orderedTreeSeries_sq_add_X R
  calc
    (1 - orderedTreeSeries R) * orderedTreeSeries R
      = orderedTreeSeries R - orderedTreeSeries R ^ 2 := by rw [sub_mul, one_mul, sq]
    _ = (orderedTreeSeries R ^ 2 + PowerSeries.X) - orderedTreeSeries R ^ 2 := by rw [h]
    _ = PowerSeries.X := add_sub_cancel_left _ _

/-- Geometric-series substitution equation $P_R = X \sum_{k \ge 0} P_R^k$ for the ordered-tree
generating series over any commutative ring $R$. -/
theorem orderedTreeSeries_eq_X_mul_subst_geometric (R : Type*) [CommRing R] :
    orderedTreeSeries R =
      PowerSeries.X * (PowerSeries.mk (1 : ℕ → R)).subst (orderedTreeSeries R) := by
  have hP : PowerSeries.HasSubst (orderedTreeSeries R) :=
    .of_constantCoeff_zero' constantCoeff_orderedTreeSeries
  have hgeom :
      (1 - orderedTreeSeries R) * (PowerSeries.mk (1 : ℕ → R)).subst (orderedTreeSeries R) =
        1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hP) (PowerSeries.mk_one_mul_one_sub_eq_one R)
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hP] at h1
    rwa [mul_comm] at h1
  calc
    orderedTreeSeries R
      = orderedTreeSeries R *
          ((1 - orderedTreeSeries R) *
            (PowerSeries.mk (1 : ℕ → R)).subst (orderedTreeSeries R)) := by
        rw [hgeom, mul_one]
    _ = ((1 - orderedTreeSeries R) * orderedTreeSeries R) *
          (PowerSeries.mk (1 : ℕ → R)).subst (orderedTreeSeries R) := by ring
    _ = PowerSeries.X * (PowerSeries.mk (1 : ℕ → R)).subst (orderedTreeSeries R) := by
        rw [one_sub_mul_orderedTreeSeries_eq_X]

/-- Uniqueness of the ordered-tree generating series over any commutative ring $R$: a series
$F \in R\llbracket X \rrbracket$ equals `orderedTreeSeries R` if and only if $F(0) = 0$ and
$(1 - F) F = X$. -/
theorem eq_orderedTreeSeries_iff {R : Type*} [CommRing R] {F : R⟦X⟧} :
    F = orderedTreeSeries R ↔
      PowerSeries.constantCoeff F = 0 ∧ (1 - F) * F = PowerSeries.X := by
  have hunit : IsUnit (PowerSeries.constantCoeff (PowerSeries.mk (1 : ℕ → R))) := by simp
  have hLP : orderedTreeSeries R = PowerSeries.lagrangeSeries (PowerSeries.mk 1) hunit :=
    (PowerSeries.eq_lagrangeSeries_iff (PowerSeries.mk 1) hunit).mpr
      ⟨constantCoeff_orderedTreeSeries, orderedTreeSeries_eq_X_mul_subst_geometric R⟩
  constructor
  · rintro rfl
    exact ⟨constantCoeff_orderedTreeSeries, one_sub_mul_orderedTreeSeries_eq_X R⟩
  · rintro ⟨hF0, hFeq⟩
    have hFs : PowerSeries.HasSubst F := .of_constantCoeff_zero' hF0
    have hgeom : (1 - F) * (PowerSeries.mk (1 : ℕ → R)).subst F = 1 := by
      have h1 := congrArg (PowerSeries.substAlgHom hFs)
        (PowerSeries.mk_one_mul_one_sub_eq_one R)
      simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
        PowerSeries.subst_X hFs] at h1
      rwa [mul_comm] at h1
    have hF_subst : F = PowerSeries.X * (PowerSeries.mk (1 : ℕ → R)).subst F := by
      calc
        F = F * ((1 - F) * (PowerSeries.mk (1 : ℕ → R)).subst F) := by rw [hgeom, mul_one]
        _ = ((1 - F) * F) * (PowerSeries.mk (1 : ℕ → R)).subst F := by ring
        _ = PowerSeries.X * (PowerSeries.mk (1 : ℕ → R)).subst F := by rw [hFeq]
    rw [hLP]
    exact (PowerSeries.eq_lagrangeSeries_iff (PowerSeries.mk 1) hunit).mpr ⟨hF0, hF_subst⟩

/-- Infinite-series expansion $P_R = \sum_{k \ge 0} X P_R^k = X + X P_R + X P_R^2 + \cdots$ in the
product topology on $R\llbracket X \rrbracket$. -/
theorem hasSum_orderedTreeSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ PowerSeries.X * orderedTreeSeries R ^ k) (orderedTreeSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hvanish : ∀ k : ℕ, d ≤ k →
      PowerSeries.coeff d (PowerSeries.X * orderedTreeSeries R ^ k) = 0 := by
    intro k hk
    obtain ⟨G, hG⟩ : ∃ G : R⟦X⟧, orderedTreeSeries R = PowerSeries.X * G :=
      ⟨_, orderedTreeSeries_def R⟩
    rw [hG, mul_pow, ← mul_assoc, ← pow_succ', PowerSeries.coeff_X_pow_mul',
      ite_eq_right (by omega)]
  have heq : PowerSeries.coeff d (orderedTreeSeries R) =
      ∑ k ∈ Finset.range d, PowerSeries.coeff d (PowerSeries.X * orderedTreeSeries R ^ k) := by
    cases d with
    | zero => simp
    | succ m =>
      have hP : PowerSeries.HasSubst (orderedTreeSeries R) :=
        .of_constantCoeff_zero' constantCoeff_orderedTreeSeries
      conv_lhs =>
        rw [orderedTreeSeries_eq_X_mul_subst_geometric R, PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_subst' hP]
      rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [PowerSeries.coeff_succ_X_mul]
      · intro k hk
        rw [Function.mem_support, ne_eq] at hk
        rw [Finset.coe_range, Set.mem_Iio]
        by_contra hge
        have hv := hvanish k (by omega)
        rw [PowerSeries.coeff_succ_X_mul] at hv
        exact hk (by simp [hv])
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range d) fun s hs ↦ ?_
  change ∑ i ∈ s, PowerSeries.coeff d (PowerSeries.X * orderedTreeSeries R ^ i) =
    PowerSeries.coeff d (orderedTreeSeries R)
  rw [heq]
  refine (Finset.sum_subset hs fun k _ hks ↦ hvanish k ?_).symm
  rw [Finset.mem_range, not_lt] at hks
  exact hks

end OrderedTreeRing

section GrandMotzkinAndRadicals

variable (R : Type*) [CommRing R]

/-- Formal generating series $\sum_{k \ge 0} X^{2k} M_R(X)^{2k+1} = M_R(X) / (1 - Q_R(X)^2)$ of
Grand Motzkin paths over a commutative ring $R$. -/
noncomputable def grandMotzkinSeries : R⟦X⟧ :=
  PowerSeries.motzkinSeries R * PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1

/-- Definitional expansion of `grandMotzkinSeries`. -/
theorem grandMotzkinSeries_def :
    grandMotzkinSeries R =
      PowerSeries.motzkinSeries R * PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1 :=
  rfl

/-- Formal generating series $X Q_R(X) / (1 - Q_R(X)^2) = X \sum_{k \ge 0} Q_R(X)^{2k+1}$ of
super-rooted $\{0, 1, 2\}$-trees with an odd number of subtrees. -/
noncomputable def superTreeSeries : R⟦X⟧ :=
  PowerSeries.X *
    (unaryBinaryTreeSeries R * PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1)

/-- Definitional expansion of `superTreeSeries`. -/
theorem superTreeSeries_def :
    superTreeSeries R = PowerSeries.X *
      (unaryBinaryTreeSeries R * PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1) :=
  rfl

/-- The constant coefficient of `grandMotzkinSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_grandMotzkinSeries :
    PowerSeries.constantCoeff (grandMotzkinSeries R) = 1 := by
  simp [grandMotzkinSeries_def]

/-- The constant coefficient of `superTreeSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_superTreeSeries :
    PowerSeries.constantCoeff (superTreeSeries R) = 0 := by
  simp [superTreeSeries_def]

/-- Clearing the denominator $(1 - Q_R^2)$ from `grandMotzkinSeries R` recovers `motzkinSeries R`.
-/
theorem one_sub_sq_mul_grandMotzkinSeries :
    (1 - unaryBinaryTreeSeries R ^ 2) * grandMotzkinSeries R = PowerSeries.motzkinSeries R := by
  have hc : PowerSeries.constantCoeff (1 - unaryBinaryTreeSeries R ^ 2) = 1 := by simp
  calc
    (1 - unaryBinaryTreeSeries R ^ 2) * grandMotzkinSeries R
      = PowerSeries.motzkinSeries R *
          ((1 - unaryBinaryTreeSeries R ^ 2) *
            PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1) := by
        rw [grandMotzkinSeries_def]
        ring
    _ = PowerSeries.motzkinSeries R := by
        rw [PowerSeries.mul_invOfUnit _ 1 hc, mul_one]

/-- Geometric substitution representation of `grandMotzkinSeries R` as $M_R(X)$ times $(1 - u)^{-1}$
evaluated at $u = Q_R(X)^2$. -/
theorem grandMotzkinSeries_eq_motzkinSeries_mul_subst :
    grandMotzkinSeries R =
      PowerSeries.motzkinSeries R *
        (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2) := by
  have hQ2 : PowerSeries.HasSubst (unaryBinaryTreeSeries R ^ 2) :=
    .of_constantCoeff_zero' (by simp)
  have hc : PowerSeries.constantCoeff (1 - unaryBinaryTreeSeries R ^ 2) = 1 := by simp
  have hsub : (1 - unaryBinaryTreeSeries R ^ 2) *
      (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2) = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hQ2)
      (PowerSeries.mk_one_mul_one_sub_eq_one R)
    simp only [map_mul, map_sub, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hQ2] at h1
    rwa [mul_comm] at h1
  have hinv : PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1 =
      (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2) := by
    calc
      PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1
        = PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1 *
            ((1 - unaryBinaryTreeSeries R ^ 2) *
              (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2)) := by
          rw [hsub, mul_one]
      _ = (PowerSeries.invOfUnit (1 - unaryBinaryTreeSeries R ^ 2) 1 *
            (1 - unaryBinaryTreeSeries R ^ 2)) *
            (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2) := by ring
      _ = (PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2) := by
          rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
  rw [grandMotzkinSeries_def, hinv]

/-- Coefficientwise finite-sum expansion of `grandMotzkinSeries R`:
$[X^n] G_R(X) = \sum_{k=0}^{\lfloor n/2 \rfloor} [X^n]\bigl(X^{2k} M_R(X)^{2k+1}\bigr)$. -/
theorem coeff_grandMotzkinSeries_eq_sum (n : ℕ) :
    PowerSeries.coeff n (grandMotzkinSeries R) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        PowerSeries.coeff n
          (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)) := by
  have hQ2 : PowerSeries.HasSubst (unaryBinaryTreeSeries R ^ 2) :=
    .of_constantCoeff_zero' (by simp)
  have hpow : ∀ k : ℕ, (unaryBinaryTreeSeries R ^ 2) ^ k =
      PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k) := by
    intro k
    rw [unaryBinaryTreeSeries_def]
    ring
  have hsubst_coeff : ∀ j ≤ n,
      PowerSeries.coeff j ((PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2)) =
        ∑ k ∈ Finset.range (n / 2 + 1),
          PowerSeries.coeff j ((unaryBinaryTreeSeries R ^ 2) ^ k) := by
    intro j hj
    rw [PowerSeries.coeff_subst' hQ2]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (n / 2 + 1))]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp
    · intro k hk
      rw [Function.mem_support, ne_eq] at hk
      rw [Finset.coe_range, Set.mem_Iio]
      by_contra hge
      have hv : PowerSeries.coeff j ((unaryBinaryTreeSeries R ^ 2) ^ k) = 0 := by
        rw [hpow k, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
      exact hk (by simp [hv])
  rw [grandMotzkinSeries_eq_motzkinSeries_mul_subst, PowerSeries.coeff_mul]
  calc
    ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (PowerSeries.motzkinSeries R) *
          PowerSeries.coeff p.2
            ((PowerSeries.mk (1 : ℕ → R)).subst (unaryBinaryTreeSeries R ^ 2))
      = ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (PowerSeries.motzkinSeries R) *
            ∑ k ∈ Finset.range (n / 2 + 1),
              PowerSeries.coeff p.2 ((unaryBinaryTreeSeries R ^ 2) ^ k) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [hsubst_coeff p.2 (Finset.mem_antidiagonal.mp hp ▸ Nat.le_add_left _ _)]
    _ = ∑ k ∈ Finset.range (n / 2 + 1),
          ∑ p ∈ Finset.antidiagonal n,
            PowerSeries.coeff p.1 (PowerSeries.motzkinSeries R) *
              PowerSeries.coeff p.2 ((unaryBinaryTreeSeries R ^ 2) ^ k) := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range (n / 2 + 1),
          PowerSeries.coeff n
            (PowerSeries.motzkinSeries R * (unaryBinaryTreeSeries R ^ 2) ^ k) := by
        refine Finset.sum_congr rfl fun k _ ↦ (PowerSeries.coeff_mul n _ _).symm
    _ = ∑ k ∈ Finset.range (n / 2 + 1),
          PowerSeries.coeff n
            (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [hpow k]
        ring

/-- Infinite-series decomposition $\sum_{k \ge 0} X^{2k} M_R(X)^{2k+1} = G_R(X)$ in the product
topology on $R\llbracket X \rrbracket$. -/
theorem hasSum_grandMotzkinSeries [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1))
      (grandMotzkinSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (d / 2 + 1)) fun s hs ↦ ?_
  change ∑ i ∈ s, PowerSeries.coeff d
      (PowerSeries.X ^ (2 * i) * PowerSeries.motzkinSeries R ^ (2 * i + 1)) =
    PowerSeries.coeff d (grandMotzkinSeries R)
  rw [coeff_grandMotzkinSeries_eq_sum]
  refine (Finset.sum_subset hs fun k _ hks ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hks
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Separating the $k = 0$ ordinary-Motzkin summand gives
$M_R + \sum_{k \ge 1} X^{2k} M_R^{2k+1} = G_R$. -/
theorem grandMotzkinSeries_eq_motzkinSeries_add_tsum [TopologicalSpace R] [T2Space R]
    [IsTopologicalAddGroup R] :
    PowerSeries.motzkinSeries R +
        (∑' k : ℕ, PowerSeries.X ^ (2 * (k + 1)) *
          PowerSeries.motzkinSeries R ^ (2 * (k + 1) + 1)) =
      grandMotzkinSeries R := by
  have h0 : HasSum (fun k : ℕ ↦ PowerSeries.X ^ (2 * k) *
      PowerSeries.motzkinSeries R ^ (2 * k + 1)) (grandMotzkinSeries R) :=
    hasSum_grandMotzkinSeries R
  have h1 : HasSum (fun k : ℕ ↦ PowerSeries.X ^ (2 * (k + 1)) *
      PowerSeries.motzkinSeries R ^ (2 * (k + 1) + 1))
      (grandMotzkinSeries R - PowerSeries.motzkinSeries R) := by
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
    intro d
    rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff] at h0
    have hd := h0 d
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one] at hd
    simpa [add_comm 1, map_sub] using hd
  rw [h1.tsum_eq, add_sub_cancel]

/-- Ring homomorphisms preserve `grandMotzkinSeries`. -/
@[simp]
theorem map_grandMotzkinSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (grandMotzkinSeries R).map f = grandMotzkinSeries S := by
  ext n
  rw [PowerSeries.coeff_map, coeff_grandMotzkinSeries_eq_sum, coeff_grandMotzkinSeries_eq_sum,
    map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← PowerSeries.coeff_map]
  simp

/-- Ring homomorphisms preserve `superTreeSeries`. -/
@[simp]
theorem map_superTreeSeries {S : Type*} [CommRing S] (f : R →+* S) :
    (superTreeSeries R).map f = superTreeSeries S := by
  have hR : superTreeSeries R = PowerSeries.X ^ 2 * grandMotzkinSeries R := by
    rw [superTreeSeries_def, grandMotzkinSeries_def, unaryBinaryTreeSeries_def]
    ring
  have hS : superTreeSeries S = PowerSeries.X ^ 2 * grandMotzkinSeries S := by
    rw [superTreeSeries_def, grandMotzkinSeries_def, unaryBinaryTreeSeries_def]
    ring
  rw [hR, hS, map_mul, map_pow, PowerSeries.map_X, map_grandMotzkinSeries]

/-- Exact relation $X \sum_{k \ge 0} Q_R^{2k+1} = X^2 \sum_{k \ge 0} X^{2k} M_R^{2k+1}$ between the
super-rooted $\{0, 1, 2\}$-tree series and the Grand Motzkin series. -/
theorem superTreeSeries_eq_X_sq_mul_grandMotzkinSeries :
    superTreeSeries R = PowerSeries.X ^ 2 * grandMotzkinSeries R := by
  rw [superTreeSeries_def, grandMotzkinSeries_def, unaryBinaryTreeSeries_def]
  ring

/-- Infinite-series expansion $\sum_{k \ge 0} X Q_R(X)^{2k+1} = \text{superTreeSeries } R$ in the
product topology on $R\llbracket X \rrbracket$. -/
theorem hasSum_superTreeSeries [TopologicalSpace R] :
    HasSum (fun k : ℕ ↦ PowerSeries.X * unaryBinaryTreeSeries R ^ (2 * k + 1))
      (superTreeSeries R) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hterm : ∀ k : ℕ, PowerSeries.X * unaryBinaryTreeSeries R ^ (2 * k + 1) =
      PowerSeries.X ^ 2 *
        (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)) := by
    intro k
    rw [unaryBinaryTreeSeries_def]
    ring
  simp_rw [hterm]
  cases d with
  | zero =>
    refine tendsto_atTop_of_eventually_const (i₀ := ∅) fun s _ ↦ ?_
    change ∑ i ∈ s, PowerSeries.coeff 0 (PowerSeries.X ^ 2 *
        (PowerSeries.X ^ (2 * i) * PowerSeries.motzkinSeries R ^ (2 * i + 1))) =
      PowerSeries.coeff 0 (superTreeSeries R)
    rw [superTreeSeries_eq_X_sq_mul_grandMotzkinSeries]
    simp
  | succ d =>
    cases d with
    | zero =>
      refine tendsto_atTop_of_eventually_const (i₀ := ∅) fun s _ ↦ ?_
      change ∑ i ∈ s, PowerSeries.coeff 1 (PowerSeries.X ^ 2 *
          (PowerSeries.X ^ (2 * i) * PowerSeries.motzkinSeries R ^ (2 * i + 1))) =
        PowerSeries.coeff 1 (superTreeSeries R)
      rw [superTreeSeries_eq_X_sq_mul_grandMotzkinSeries]
      have h0_left : ∀ F : R⟦X⟧, PowerSeries.coeff 1 (PowerSeries.X ^ 2 * F) = 0 := fun F ↦ by
        rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
      simp [h0_left]
    | succ m =>
      refine tendsto_atTop_of_eventually_const (i₀ := Finset.range (m / 2 + 1)) fun s hs ↦ ?_
      change ∑ i ∈ s, PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 *
          (PowerSeries.X ^ (2 * i) * PowerSeries.motzkinSeries R ^ (2 * i + 1))) =
        PowerSeries.coeff (m + 2) (superTreeSeries R)
      rw [superTreeSeries_eq_X_sq_mul_grandMotzkinSeries,
        show m + 1 + 1 = m + 2 from rfl, PowerSeries.coeff_X_pow_mul,
        coeff_grandMotzkinSeries_eq_sum]
      calc
        ∑ k ∈ s, PowerSeries.coeff (m + 2)
            (PowerSeries.X ^ 2 *
              (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)))
          = ∑ k ∈ s, PowerSeries.coeff m
              (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)) := by
            refine Finset.sum_congr rfl fun k _ ↦ PowerSeries.coeff_X_pow_mul _ 2 m
        _ = ∑ k ∈ Finset.range (m / 2 + 1), PowerSeries.coeff m
              (PowerSeries.X ^ (2 * k) * PowerSeries.motzkinSeries R ^ (2 * k + 1)) := by
            refine (Finset.sum_subset hs fun k _ hks ↦ ?_).symm
            rw [Finset.mem_range, not_lt] at hks
            rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- Key polynomial discriminant identity $(1 - 2X - 3X^2) M_R(X)^2 = (1 - Q_R(X)^2)^2$ valid over
every commutative ring $R$. -/
theorem motzkinDiscriminant_mul_motzkinSeries_sq :
    PowerSeries.motzkinDiscriminant R * PowerSeries.motzkinSeries R ^ 2 =
      (1 - unaryBinaryTreeSeries R ^ 2) ^ 2 := by
  let Q : R⟦X⟧ := unaryBinaryTreeSeries R
  have hQM : PowerSeries.X * PowerSeries.motzkinSeries R = Q := rfl
  have hM : PowerSeries.motzkinSeries R = 1 + Q + Q ^ 2 :=
    (one_add_unaryBinaryTreeSeries_add_sq R).symm
  rw [PowerSeries.motzkinDiscriminant_def]
  calc
    (1 - 2 * PowerSeries.X - 3 * PowerSeries.X ^ 2) * PowerSeries.motzkinSeries R ^ 2
      = PowerSeries.motzkinSeries R ^ 2 -
          2 * (PowerSeries.X * PowerSeries.motzkinSeries R) * PowerSeries.motzkinSeries R -
          3 * (PowerSeries.X * PowerSeries.motzkinSeries R) ^ 2 := by ring
    _ = (1 + Q + Q ^ 2) ^ 2 - 2 * Q * (1 + Q + Q ^ 2) - 3 * Q ^ 2 := by rw [hQM, hM]
    _ = (1 - Q ^ 2) ^ 2 := by ring

/-- Over every commutative ring $R$, $(1 - 2X - 3X^2) G_R(X)^2 = 1$. -/
theorem motzkinDiscriminant_mul_grandMotzkinSeries_sq :
    PowerSeries.motzkinDiscriminant R * grandMotzkinSeries R ^ 2 = 1 := by
  let U : R⟦X⟧ := 1 - unaryBinaryTreeSeries R ^ 2
  have hc : PowerSeries.constantCoeff U = 1 := by simp [U]
  calc
    PowerSeries.motzkinDiscriminant R * grandMotzkinSeries R ^ 2
      = (PowerSeries.motzkinDiscriminant R * PowerSeries.motzkinSeries R ^ 2) *
          PowerSeries.invOfUnit U 1 ^ 2 := by
        rw [grandMotzkinSeries_def]
        ring
    _ = U ^ 2 * PowerSeries.invOfUnit U 1 ^ 2 := by
        rw [motzkinDiscriminant_mul_motzkinSeries_sq]
    _ = (U * PowerSeries.invOfUnit U 1) ^ 2 := by ring
    _ = 1 := by rw [PowerSeries.mul_invOfUnit U 1 hc, one_pow]

section InvertibleTwo

variable [Invertible (2 : R)]

/-- Radical formula $2 X Q_R(X) = 1 - X - \sqrt{1 - 2X - 3X^2}$ for the $\{0, 1, 2\}$-tree
generating series over any commutative ring in which $2$ is invertible. -/
theorem two_mul_X_mul_unaryBinaryTreeSeries_eq_sub_posSqrt :
    2 * PowerSeries.X * unaryBinaryTreeSeries R =
      1 - PowerSeries.X - PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R) := by
  rw [unaryBinaryTreeSeries_def,
    show 2 * PowerSeries.X * (PowerSeries.X * PowerSeries.motzkinSeries R) =
      2 * PowerSeries.X ^ 2 * PowerSeries.motzkinSeries R by ring]
  exact PowerSeries.two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R

/-- Radical formula $2 P_R(X) = 1 - \sqrt{1 - 4X}$ for the ordered-tree generating series over any
commutative ring in which $2$ is invertible. -/
theorem two_mul_orderedTreeSeries_eq_one_sub_posSqrt :
    2 * orderedTreeSeries R = 1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X : R⟦X⟧) := by
  rw [PowerSeries.posSqrt_one_sub_four_mul_X, orderedTreeSeries_def]
  ring

/-- Divided radical formula $P_R(X) = \frac{1}{2}(1 - \sqrt{1 - 4X})$ for `orderedTreeSeries R`.
-/
theorem orderedTreeSeries_eq_invOf_two_mul_one_sub_posSqrt :
    orderedTreeSeries R =
      PowerSeries.C (⅟(2 : R)) * (1 - PowerSeries.posSqrt (1 - 4 * PowerSeries.X : R⟦X⟧)) := by
  rw [← two_mul_orderedTreeSeries_eq_one_sub_posSqrt,
    show (2 : R⟦X⟧) = PowerSeries.C (2 : R) from rfl,
    ← mul_assoc, ← map_mul, invOf_mul_self, map_one, one_mul]

/-- Closed formal radical identity
$\sum_{k \ge 0} X^{2k} M_R(X)^{2k+1} = (1 - 2X - 3X^2)^{-1/2}$ for the Grand Motzkin generating
series over any commutative ring in which $2$ is invertible. -/
theorem grandMotzkinSeries_eq_invOfUnit_posSqrt :
    grandMotzkinSeries R =
      PowerSeries.invOfUnit (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)) 1 := by
  have hsq : grandMotzkinSeries R ^ 2 =
      PowerSeries.invOfUnit (PowerSeries.motzkinDiscriminant R) 1 := by
    calc
      grandMotzkinSeries R ^ 2
        = PowerSeries.invOfUnit (PowerSeries.motzkinDiscriminant R) 1 *
            (PowerSeries.motzkinDiscriminant R * grandMotzkinSeries R ^ 2) := by
          rw [← mul_assoc, PowerSeries.invOfUnit_mul _ 1
            PowerSeries.constantCoeff_motzkinDiscriminant, one_mul]
      _ = PowerSeries.invOfUnit (PowerSeries.motzkinDiscriminant R) 1 := by
          rw [motzkinDiscriminant_mul_grandMotzkinSeries_sq, mul_one]
  rw [← PowerSeries.posSqrt_invOfUnit PowerSeries.constantCoeff_motzkinDiscriminant]
  exact PowerSeries.eq_posSqrt_of_sq_eq (constantCoeff_grandMotzkinSeries R) hsq

/-- Closed formal radical identity
$X \sum_{k \ge 0} Q_R(X)^{2k+1} = X^2 (1 - 2X - 3X^2)^{-1/2}$ for the super-rooted
$\{0, 1, 2\}$-tree generating series over any commutative ring in which $2$ is invertible. -/
theorem superTreeSeries_eq_X_sq_mul_invOfUnit_posSqrt :
    superTreeSeries R =
      PowerSeries.X ^ 2 *
        PowerSeries.invOfUnit (PowerSeries.posSqrt (PowerSeries.motzkinDiscriminant R)) 1 := by
  rw [superTreeSeries_eq_X_sq_mul_grandMotzkinSeries, grandMotzkinSeries_eq_invOfUnit_posSqrt]

end InvertibleTwo

end GrandMotzkinAndRadicals

end GeneratingSeries

end Papers.arxiv_2308_07884
