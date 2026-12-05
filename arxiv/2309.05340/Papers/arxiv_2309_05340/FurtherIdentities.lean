module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Commutator nilpotency for
   somewhere-to-below shuffles", arXiv:2309.05340v2, https://arxiv.org/abs/2309.05340v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_05340/README.md.
-/

public import Papers.arxiv_2309_05340.Basic

import Papers.arxiv_2309_05340.LeftBound
import Papers.arxiv_2309_05340.QuadraticIdentities
import Papers.arxiv_2309_05340.RightBound

/-!
# Further identities, optimal exponents, and one-sided cycle shuffles

This module formalizes Section 10 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We prove the three additional identities of Section 10.1 (left to the reader in the preprint),
combine the left and right nilpotency bounds into the minimum-exponent upper bound, state the
optimal-exponent conjecture in `ℤ[S_n]` from Section 10.2, and define one-sided cycle shuffles
with their commutator invariance under shifting the `t_n` coefficient from Section 10.4.

## Main declarations

* `somewhereToBelow_eq_sum_prod_add_prod_mul`: expansion
  `t_i = ∑_{w = i}^{j-1} s_i ⋯ s_{w-1} + s_i ⋯ s_{j-1} t_j` for `1 ≤ i < j ≤ n`.
* `lie_somewhereToBelow_eq_lie_prod_simple_mul_succ_mul`: commutator factorization
  `[t_i, t_j] = [s_i ⋯ s_{j-1}, s_j] * t_{j+1} * t_j` for `1 ≤ i ≤ j < n`.
* `bPoly`, `bPoly_eq_somewhereToBelow_mul`: the polynomial product
  `B_i = ∏_{r=0}^{i-1} (t_1 - r)` and its recurrence `B_i = t_i * B_{i-1}`.
* `lie_pow_min_eq_zero`: combined nilpotency bound
  `[t_i, t_j] ^ min (j - i + 1) ((n - j + 1) / 2 + 1) = 0` for `1 ≤ i ≤ j ≤ n`.
* `optimalNilpotencyConjecture`: the conjectured exact nilpotency exponent in `ℤ[S_n]`.
* `oneSidedCycleShuffle`, `lie_oneSidedCycleShuffle_update_last`: `k`-linear combinations of
  somewhere-to-below shuffles and centrality of the `t_n` coefficient.

## Source correspondence

* Section 10.1 (the three propositions): `somewhereToBelow_eq_sum_prod_add_prod_mul`,
  `lie_somewhereToBelow_eq_lie_prod_simple_mul_succ_mul`, `bPoly`,
  `bPoly_eq_somewhereToBelow_mul`.
* Section 10.2 (optimal exponents conjecture): `lie_pow_min_eq_zero`,
  `optimalNilpotencyConjecture`.
* Section 10.4 (one-sided cycle shuffles): `oneSidedCycleShuffle`,
  `lie_oneSidedCycleShuffle_update_last`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05340

section FurtherIdentities

private theorem single_prod_map (k : Type*) [CommRing k] {G : Type*} [Monoid G] (l : List G) :
    MonoidAlgebra.single l.prod (1 : k) =
      (l.map (fun g ↦ MonoidAlgebra.single g (1 : k))).prod := by
  induction l with
  | nil => simp [MonoidAlgebra.one_def]
  | cons g gs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, MonoidAlgebra.single_mul_single,
      one_mul]

private theorem lie_mul_right {R : Type*} [Ring R] (a b c : R) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * c + b * ⁅a, c⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]
  abel

/-- Expansion `t_i = ∑_{w = i}^{j-1} s_i ⋯ s_{w-1} + s_i ⋯ s_{j-1} t_j` for `1 ≤ i < j ≤ n`. -/
theorem somewhereToBelow_eq_sum_prod_add_prod_mul (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    somewhereToBelow k n i =
      (∑ w ∈ Finset.Ico i j,
        ((List.Ico i w).map
          (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod) +
      ((List.Ico i j).map
        (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod *
        somewhereToBelow k n j := by
  have hsplit : somewhereToBelow k n i =
      (∑ w ∈ Finset.Ico i j, MonoidAlgebra.single (cycIcc n i w) (1 : k)) +
        MonoidAlgebra.single (cycIcc n i j) (1 : k) * somewhereToBelow k n j := by
    rw [somewhereToBelow_eq_sum k hi (by omega), somewhereToBelow_eq_sum k (by omega) hj]
    have hIcc : Finset.Icc i n = Finset.Ico i j ∪ Finset.Icc j n := by
      ext w
      simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico i j) (Finset.Icc j n) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_Ico, Finset.mem_Icc] at hw1 hw2
      omega
    rw [hIcc, Finset.sum_union hdisj, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_Icc] at hw
    rw [MonoidAlgebra.single_mul_single, one_mul, cycIcc_mul_cycIcc hi hij.le hw.1 hw.2]
  rw [hsplit]
  congr 1
  · refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [Finset.mem_Ico] at hw
    rw [cycIcc_eq_prod_simpleTransposition hi hw.1 (by omega), single_prod_map, List.map_map]
    rfl
  · rw [cycIcc_eq_prod_simpleTransposition hi hij.le hj, single_prod_map, List.map_map]
    rfl

/-- Commutator factorization `[t_i, t_j] = [s_i ⋯ s_{j-1}, s_j] * t_{j+1} * t_j` for
`1 ≤ i ≤ j` and `j + 1 ≤ n`. -/
theorem lie_somewhereToBelow_eq_lie_prod_simple_mul_succ_mul (k : Type*) [CommRing k]
    {n i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j + 1 ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      ⁅((List.Ico i j).map
        (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod,
        MonoidAlgebra.single (simpleTransposition n j) (1 : k)⁆ *
        somewhereToBelow k n (j + 1) * somewhereToBelow k n j := by
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · simp [Ring.lie_def]
  · have hprod :
        ((List.Ico i j).map
          (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod =
          MonoidAlgebra.single (cycIcc n i j) (1 : k) := by
      rw [cycIcc_eq_prod_simpleTransposition hi hij (by omega), single_prod_map, List.map_map]
      rfl
    have ht : somewhereToBelow k n j =
        1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k) *
          somewhereToBelow k n (j + 1) :=
      somewhereToBelow_eq_one_add_mul k (by omega) hjn
    have hcomm : ⁅MonoidAlgebra.single (cycIcc n i j) (1 : k),
        somewhereToBelow k n (j + 1)⁆ = 0 :=
      lie_cycIcc_somewhereToBelow k hi hij (by omega) hjn
    have hadd :
        ⁅MonoidAlgebra.single (cycIcc n i j) (1 : k),
          1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k) *
            somewhereToBelow k n (j + 1)⁆ =
        ⁅MonoidAlgebra.single (cycIcc n i j) (1 : k),
          MonoidAlgebra.single (simpleTransposition n j) (1 : k) *
            somewhereToBelow k n (j + 1)⁆ := by
      simp only [Ring.lie_def, mul_add, add_mul, mul_one, one_mul]
      abel
    rw [lie_somewhereToBelow_eq_lie_cycIcc_mul k hi hij_lt (by omega), hprod]
    conv_lhs =>
      arg 1
      arg 2
      rw [ht]
    rw [hadd, lie_mul_right, hcomm, mul_zero, add_zero]

/-- The polynomial product `B_i = ∏_{r=0}^{i-1} (t_1 - r)` in `k[S_n]`. -/
noncomputable def bPoly (k : Type*) [CommRing k] (n i : ℕ) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ((List.range i).map
    (fun r : ℕ ↦ somewhereToBelow k n 1 - (r : MonoidAlgebra k (Equiv.Perm (Fin n))))).prod

/-- Definitional unfolding of `bPoly`. -/
theorem bPoly_def (k : Type*) [CommRing k] (n i : ℕ) :
    bPoly k n i =
      ((List.range i).map (fun r : ℕ ↦
        somewhereToBelow k n 1 - (r : MonoidAlgebra k (Equiv.Perm (Fin n))))).prod := by
  rfl

/-- Base value `B_0 = 1`. -/
@[simp]
theorem bPoly_zero (k : Type*) [CommRing k] (n : ℕ) : bPoly k n 0 = 1 := by
  simp [bPoly_def]

/-- Right recurrence `B_{i+1} = B_i * (t_1 - i)`. -/
theorem bPoly_succ (k : Type*) [CommRing k] (n i : ℕ) :
    bPoly k n (i + 1) =
      bPoly k n i * (somewhereToBelow k n 1 - (i : MonoidAlgebra k (Equiv.Perm (Fin n)))) := by
  simp [bPoly_def, List.range_succ]

private theorem commute_sub_natCast (k : Type*) [CommRing k] (n r s : ℕ) :
    Commute (somewhereToBelow k n 1 - (r : MonoidAlgebra k (Equiv.Perm (Fin n))))
      (somewhereToBelow k n 1 - (s : MonoidAlgebra k (Equiv.Perm (Fin n)))) :=
  Commute.sub_left
    (Commute.sub_right (Commute.refl _) (Nat.commute_cast (somewhereToBelow k n 1) s))
    (Nat.commute_cast _ r).symm

/-- Left recurrence `B_{i+1} = (t_1 - i) * B_i`. -/
theorem bPoly_succ_left (k : Type*) [CommRing k] (n i : ℕ) :
    bPoly k n (i + 1) =
      (somewhereToBelow k n 1 - (i : MonoidAlgebra k (Equiv.Perm (Fin n)))) * bPoly k n i := by
  rw [bPoly_succ]
  refine (Commute.list_prod_left _ _ fun x hx ↦ ?_).eq
  rw [List.mem_map] at hx
  rcases hx with ⟨r, _, rfl⟩
  exact commute_sub_natCast k n r i

/-- Recurrence `B_i = t_i * B_{i-1}` for `1 ≤ i ≤ n`. -/
theorem bPoly_eq_somewhereToBelow_mul (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    bPoly k n i = somewhereToBelow k n i * bPoly k n (i - 1) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases eq_or_lt_of_le hi with rfl | hi_gt
    · rw [Nat.sub_self, bPoly_zero, mul_one, show (1 : ℕ) = 0 + 1 by rfl, bPoly_succ k n 0,
        bPoly_zero, one_mul, Nat.cast_zero, sub_zero]
    · by_cases hi2 : i = 2
      · subst hi2
        rw [show (2 : ℕ) = 1 + 1 by rfl, bPoly_succ k n 1, show bPoly k n 1 =
          somewhereToBelow k n 1 by
          rw [show (1 : ℕ) = 0 + 1 by rfl, bPoly_succ k n 0, bPoly_zero, one_mul,
            Nat.cast_zero, sub_zero],
          Nat.cast_one, ← somewhereToBelow_succ_mul' k le_rfl hin]
      · have hi3 : 3 ≤ i := by omega
        have hBi1 : bPoly k n (i - 1) = somewhereToBelow k n (i - 1) * bPoly k n (i - 2) := by
          have h := ih (i - 1) (by omega) (by omega) (by omega)
          rwa [show i - 1 - 1 = i - 2 by omega] at h
        have hBi2 : bPoly k n (i - 2) = somewhereToBelow k n (i - 2) * bPoly k n (i - 3) := by
          have h := ih (i - 2) (by omega) (by omega) (by omega)
          rwa [show i - 2 - 1 = i - 3 by omega] at h
        have hlie0 :
            ⁅somewhereToBelow k n 1, somewhereToBelow k n (i - 1)⁆ *
                somewhereToBelow k n (i - 2) = 0 := by
          have h := lie_somewhereToBelow_mul_pred k (n := n) (i := 1) (j := i - 1)
            le_rfl (by omega) (by omega) (by omega)
          rwa [show i - 1 - 1 = i - 2 by omega] at h
        have hswap :
            somewhereToBelow k n (i - 1) * somewhereToBelow k n 1 *
                somewhereToBelow k n (i - 2) =
              somewhereToBelow k n 1 * somewhereToBelow k n (i - 1) *
                somewhereToBelow k n (i - 2) := by
          rw [Ring.lie_def, sub_mul, sub_eq_zero] at hlie0
          exact hlie0.symm
        have hswap_B :
            somewhereToBelow k n (i - 1) * somewhereToBelow k n 1 * bPoly k n (i - 2) =
              somewhereToBelow k n 1 * bPoly k n (i - 1) := by
          calc
            somewhereToBelow k n (i - 1) * somewhereToBelow k n 1 * bPoly k n (i - 2)
                = (somewhereToBelow k n (i - 1) * somewhereToBelow k n 1 *
                    somewhereToBelow k n (i - 2)) * bPoly k n (i - 3) := by
                  rw [hBi2, ← mul_assoc]
            _ = (somewhereToBelow k n 1 * somewhereToBelow k n (i - 1) *
                  somewhereToBelow k n (i - 2)) * bPoly k n (i - 3) := by rw [hswap]
            _ = somewhereToBelow k n 1 * (somewhereToBelow k n (i - 1) *
                  (somewhereToBelow k n (i - 2) * bPoly k n (i - 3))) := by
                  simp only [mul_assoc]
            _ = somewhereToBelow k n 1 * bPoly k n (i - 1) := by rw [← hBi2, ← hBi1]
        have hB_pred :
            bPoly k n (i - 1) =
              (somewhereToBelow k n 1 -
                  ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n)))) *
                bPoly k n (i - 2) := by
          have h := bPoly_succ_left k n (i - 2)
          rwa [show i - 2 + 1 = i - 1 by omega] at h
        have hti1_B :
            somewhereToBelow k n (i - 1) * bPoly k n (i - 1) =
              somewhereToBelow k n 1 * bPoly k n (i - 1) -
                ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) * bPoly k n (i - 1) := by
          calc
            somewhereToBelow k n (i - 1) * bPoly k n (i - 1)
                = somewhereToBelow k n (i - 1) *
                    ((somewhereToBelow k n 1 -
                      ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n)))) *
                      bPoly k n (i - 2)) := by
                  rw [hB_pred]
            _ = somewhereToBelow k n (i - 1) * somewhereToBelow k n 1 * bPoly k n (i - 2) -
                  somewhereToBelow k n (i - 1) *
                    ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) * bPoly k n (i - 2) := by
                  rw [sub_mul, mul_sub, ← mul_assoc, ← mul_assoc]
            _ = somewhereToBelow k n 1 * bPoly k n (i - 1) -
                  ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) * bPoly k n (i - 1) := by
                  rw [hswap_B, (Nat.commute_cast (somewhereToBelow k n (i - 1)) (i - 2)).eq,
                    mul_assoc, ← hBi1]
        have hquad :
            somewhereToBelow k n i * somewhereToBelow k n (i - 1) =
              (somewhereToBelow k n (i - 1) - 1) * somewhereToBelow k n (i - 1) := by
          have h := somewhereToBelow_succ_mul k (n := n) (i := i - 1) (by omega) (by omega)
          rwa [show i - 1 + 1 = i by omega] at h
        have hB_i :
            bPoly k n i =
              (somewhereToBelow k n 1 -
                  ((i - 1 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n)))) *
                bPoly k n (i - 1) := by
          have h := bPoly_succ_left k n (i - 1)
          rwa [show i - 1 + 1 = i by omega] at h
        have hcast :
            ((i - 1 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) =
              ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) + 1 := by
          rw [show i - 1 = i - 2 + 1 by omega, Nat.cast_add, Nat.cast_one]
        calc
          bPoly k n i
              = (somewhereToBelow k n 1 -
                  ((i - 1 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n)))) *
                  bPoly k n (i - 1) := hB_i
          _ = somewhereToBelow k n 1 * bPoly k n (i - 1) -
                ((i - 2 : ℕ) : MonoidAlgebra k (Equiv.Perm (Fin n))) * bPoly k n (i - 1) -
                bPoly k n (i - 1) := by
              rw [hcast, sub_mul, add_mul, one_mul, sub_add_eq_sub_sub]
          _ = somewhereToBelow k n (i - 1) * bPoly k n (i - 1) - bPoly k n (i - 1) := by
              rw [← hti1_B]
          _ = (somewhereToBelow k n (i - 1) - 1) *
                (somewhereToBelow k n (i - 1) * bPoly k n (i - 2)) := by
              rw [sub_mul, one_mul, ← hBi1]
          _ = (somewhereToBelow k n i * somewhereToBelow k n (i - 1)) * bPoly k n (i - 2) := by
              rw [← mul_assoc, ← hquad]
          _ = somewhereToBelow k n i * bPoly k n (i - 1) := by
              rw [mul_assoc, ← hBi1]

/-- Combined nilpotency upper bound: for `1 ≤ i ≤ j ≤ n`,
`[t_i, t_j] ^ min (j - i + 1) ((n - j + 1) / 2 + 1) = 0`. -/
theorem lie_pow_min_eq_zero (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ ^
      min (j - i + 1) ((n - j + 1) / 2 + 1) = 0 := by
  rcases min_cases (j - i + 1) ((n - j + 1) / 2 + 1) with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · rw [hmin]
    exact lie_pow_sub_add_one_eq_zero k hi hij hjn
  · rw [hmin]
    exact lie_pow_eq_zero_of_two_mul_ge k hi (hij.trans hjn) (hi.trans hij) hjn (by omega)

/-- Conjecture on optimal nilpotency exponents in `ℤ[S_n]`: for `1 ≤ i < j ≤ n`, the least
`m : ℕ` with `[t_i, t_j] ^ m = 0` in `ℤ[S_n]` is `min (j - i + 1) ((n - j + 1) / 2 + 1)`. -/
def optimalNilpotencyConjecture : Prop :=
  ∀ ⦃n i j : ℕ⦄, 1 ≤ i → i < j → j ≤ n →
    let m₀ := min (j - i + 1) ((n - j + 1) / 2 + 1)
    ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m₀ = 0 ∧
      ∀ m < m₀, ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m ≠ 0

/-- Definitional unfolding of `optimalNilpotencyConjecture`. -/
theorem optimalNilpotencyConjecture_def :
    optimalNilpotencyConjecture =
      (∀ ⦃n i j : ℕ⦄, 1 ≤ i → i < j → j ≤ n →
        let m₀ := min (j - i + 1) ((n - j + 1) / 2 + 1)
        ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m₀ = 0 ∧
          ∀ m < m₀, ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m ≠ 0) := by
  rfl

/-- Equivalence characterization of `optimalNilpotencyConjecture`. -/
theorem optimalNilpotencyConjecture_iff :
    optimalNilpotencyConjecture ↔
      (∀ ⦃n i j : ℕ⦄, 1 ≤ i → i < j → j ≤ n →
        let m₀ := min (j - i + 1) ((n - j + 1) / 2 + 1)
        ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m₀ = 0 ∧
          ∀ m < m₀, ⁅somewhereToBelow ℤ n i, somewhereToBelow ℤ n j⁆ ^ m ≠ 0) := by
  rfl

/-- A one-sided cycle shuffle `∑_{r=0}^{n-1} c_r * t_{r+1}` in `k[S_n]`. -/
noncomputable def oneSidedCycleShuffle (k : Type*) [CommRing k] (n : ℕ) (c : Fin n → k) :
    MonoidAlgebra k (Equiv.Perm (Fin n)) :=
  ∑ r : Fin n, c r • somewhereToBelow k n (r.val + 1)

/-- Definitional unfolding of `oneSidedCycleShuffle`. -/
theorem oneSidedCycleShuffle_def (k : Type*) [CommRing k] (n : ℕ) (c : Fin n → k) :
    oneSidedCycleShuffle k n c = ∑ r : Fin n, c r • somewhereToBelow k n (r.val + 1) := by
  rfl

/-- Additivity of `oneSidedCycleShuffle` in the coefficient vector. -/
theorem oneSidedCycleShuffle_add (k : Type*) [CommRing k] (n : ℕ) (c d : Fin n → k) :
    oneSidedCycleShuffle k n (c + d) =
      oneSidedCycleShuffle k n c + oneSidedCycleShuffle k n d := by
  simp [oneSidedCycleShuffle_def, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `oneSidedCycleShuffle`. -/
theorem oneSidedCycleShuffle_smul (k : Type*) [CommRing k] (n : ℕ) (a : k) (c : Fin n → k) :
    oneSidedCycleShuffle k n (a • c) = a • oneSidedCycleShuffle k n c := by
  simp [oneSidedCycleShuffle_def, smul_smul, Finset.smul_sum]

/-- Every individual shuffle `t_i` (`1 ≤ i ≤ n`) is a one-sided cycle shuffle. -/
theorem oneSidedCycleShuffle_single (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    oneSidedCycleShuffle k n (Pi.single ⟨i - 1, by omega⟩ (1 : k)) =
      somewhereToBelow k n i := by
  classical
  rw [oneSidedCycleShuffle_def]
  have hsingle :
      ∀ r : Fin n,
        (Pi.single ⟨i - 1, by omega⟩ (1 : k) : Fin n → k) r • somewhereToBelow k n (r.val + 1) =
          if r = ⟨i - 1, by omega⟩ then somewhereToBelow k n i else 0 := by
    intro r
    split_ifs with hr
    · subst hr
      simp [show i - 1 + 1 = i by omega]
    · simp [Pi.single_eq_of_ne hr]
  simp [hsingle]

/-- Updating the `t_n` coefficient does not affect commutators of a one-sided cycle shuffle,
because `t_n = 1` is central. -/
theorem lie_oneSidedCycleShuffle_update_last (k : Type*) [CommRing k] {n : ℕ}
    (hn : 1 ≤ n) (c : Fin n → k) (d : k) (u : MonoidAlgebra k (Equiv.Perm (Fin n))) :
    ⁅oneSidedCycleShuffle k n (Function.update c ⟨n - 1, by omega⟩ d), u⁆ =
      ⁅oneSidedCycleShuffle k n c, u⁆ := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_t : somewhereToBelow k n (last.val + 1) = 1 := by
    change somewhereToBelow k n (n - 1 + 1) = 1
    rw [show n - 1 + 1 = n by omega, somewhereToBelow_last k hn]
  have hsplit (f : Fin n → k) :
      oneSidedCycleShuffle k n f =
        (∑ r ∈ Finset.univ.erase last, f r • somewhereToBelow k n (r.val + 1)) +
          f last • (1 : MonoidAlgebra k (Equiv.Perm (Fin n))) := by
    rw [oneSidedCycleShuffle_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ last), add_comm,
      hlast_t]
  have hrest :
      ∑ r ∈ Finset.univ.erase last,
          Function.update c last d r • somewhereToBelow k n (r.val + 1) =
        ∑ r ∈ Finset.univ.erase last, c r • somewhereToBelow k n (r.val + 1) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]
  have hlie_smul (a : k) :
      ⁅a • (1 : MonoidAlgebra k (Equiv.Perm (Fin n))), u⁆ = 0 := by
    rw [Ring.lie_def, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]
  have hlie_add (x y : MonoidAlgebra k (Equiv.Perm (Fin n))) :
      ⁅x + y, u⁆ = ⁅x, u⁆ + ⁅y, u⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  rw [hsplit (Function.update c last d), hsplit c, hlie_add, hlie_add, hrest, hlie_smul,
    hlie_smul, add_zero]

end FurtherIdentities

end Papers.arxiv_2309_05340
