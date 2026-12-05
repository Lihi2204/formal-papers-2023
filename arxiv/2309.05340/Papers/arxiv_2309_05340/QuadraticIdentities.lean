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

/-!
# Quadratic identities and commutator relations for somewhere-to-below shuffles

This module formalizes Sections 5–7 of Darij Grinberg's *Commutator nilpotency for
somewhere-to-below shuffles* (`arXiv:2309.05340v2`) under standard Lean axioms.

We establish the quadratic relations between adjacent and distance-two somewhere-to-below
shuffles `t_i`, the nilpotency `[t_i, t_{i+1}] ^ 2 = 0`, the commutator reduction formulas
expressing `[t_i, t_j]` via `[t_{j-1}, t_j]`, and the annihilator identity
`(1 + s_j) * [t_i, t_j] = 0` for `i ≤ j`.

## Main declarations

* `somewhereToBelow_succ_mul`, `somewhereToBelow_succ_mul'`: the quadratic identity
  `t_{i+1} * t_i = (t_i - 1) * t_i = t_i * (t_i - 1)`.
* `lie_somewhereToBelow_succ`, `lie_somewhereToBelow_succ_mul`, `lie_somewhereToBelow_succ_sq`:
  the factorization `[t_i, t_{i+1}] = t_i * (t_{i+1} - (t_i - 1))`, right annihilation by `t_i`,
  and `[t_i, t_{i+1}] ^ 2 = 0`.
* `somewhereToBelow_add_two_mul_sub_one`, `lie_somewhereToBelow_add_two_mul_sub_one`: the
  distance-two identities `t_{i+2} * (t_i - 1) = (t_i - 1) * (t_{i+1} - 1)` and
  `[t_i, t_{i+2}] * (t_i - 1) = t_{i+1} * [t_i, t_{i+1}]`.
* `lie_somewhereToBelow_eq_lie_cycIcc_mul`, `lie_somewhereToBelow_eq_lie_prod_mul`,
  `lie_somewhereToBelow_eq_cycIcc_mul_lie`, `lie_somewhereToBelow_eq_prod_mul_lie`: reductions of
  `[t_i, t_j]` to `[t_{j-1}, t_j]` via cycles and products of simple transpositions.
* `lie_somewhereToBelow_mul_pred`, `one_add_simpleTransposition_mul_lie`,
  `somewhereToBelow_sub_one_mul_lie_sub_one`: the annihilation identities
  `[t_i, t_j] * t_{j-1} = 0`, `(1 + s_j) * [t_i, t_j] = 0`, and `t_{n-1} * [t_i, t_{n-1}] = 0`.

## Source correspondence

* Section 5 (`thm.ti+1ti`, `cor.titi+12=0`): `somewhereToBelow_succ_mul`,
  `somewhereToBelow_succ_mul'`, `lie_somewhereToBelow_succ`, `lie_somewhereToBelow_succ_mul`,
  `lie_somewhereToBelow_succ_sq`.
* Section 6 (`thm.ti+2ti`, `cor.titi+2ti-1`): `somewhereToBelow_add_two_mul_sub_one`,
  `lie_somewhereToBelow_add_two_mul_sub_one`.
* Section 7 (`lem.1+si+1titi+1`, `lem.1+sjtj-1tj`, `lem.ti-to-tj-1`, `cor.titjtj-1`,
  `thm.1+sjtitj`, `cor.tn-1titn-1=0`): `one_add_simpleTransposition_mul_lie_succ`,
  `one_add_simpleTransposition_mul_lie_pred`, `lie_somewhereToBelow_eq_lie_cycIcc_mul`,
  `lie_somewhereToBelow_eq_lie_prod_mul`, `lie_somewhereToBelow_eq_cycIcc_mul_lie`,
  `lie_somewhereToBelow_eq_prod_mul_lie`, `lie_somewhereToBelow_mul_pred`,
  `one_add_simpleTransposition_mul_lie`, `somewhereToBelow_sub_one_mul_lie_sub_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_05340

section Section5

private theorem somewhereToBelow_sub_one_eq_sum (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i ≤ n) :
    somewhereToBelow k n i - 1 =
      ∑ w ∈ Finset.Icc (i + 1) n, MonoidAlgebra.single (cycIcc n i w) (1 : k) := by
  have hIcc : Finset.Icc i n = insert i (Finset.Icc (i + 1) n) := by
    ext w
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : i ∉ Finset.Icc (i + 1) n := by simp
  rw [somewhereToBelow_eq_sum k hi hin, hIcc, Finset.sum_insert hnot, cycIcc_self,
    ← MonoidAlgebra.one_def, add_sub_cancel_left]

/-- The quadratic identity `t_{i+1} * t_i = (t_i - 1) * t_i` for `1 ≤ i` and `i + 1 ≤ n`. -/
theorem somewhereToBelow_succ_mul (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    somewhereToBelow k n (i + 1) * somewhereToBelow k n i =
      (somewhereToBelow k n i - 1) * somewhereToBelow k n i := by
  rw [somewhereToBelow_eq_sum k (by omega) hin,
    somewhereToBelow_sub_one_eq_sum k hi (by omega),
    somewhereToBelow_eq_sum k hi (by omega)]
  rw [Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ if x.2 < x.1 then (x.2 + 1, x.1) else (x.2, x.1 - 1))
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx ⊢
    split_ifs <;> omega
  · intro x₁ hx₁ x₂ hx₂ heq
    simp only [Finset.mem_product, Finset.mem_Icc] at hx₁ hx₂
    split_ifs at heq with h₁ h₂
    · have : x₁.2 + 1 = x₂.2 + 1 := congrArg Prod.fst heq
      have : x₁.1 = x₂.1 := congrArg Prod.snd heq
      ext <;> omega
    · have hf : x₁.2 + 1 = x₂.2 := congrArg Prod.fst heq
      have hs : x₁.1 = x₂.1 - 1 := congrArg Prod.snd heq
      omega
    · have hf : x₁.2 = x₂.2 + 1 := congrArg Prod.fst heq
      have hs : x₁.1 - 1 = x₂.1 := congrArg Prod.snd heq
      omega
    · have : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have : x₁.1 - 1 = x₂.1 - 1 := congrArg Prod.snd heq
      ext <;> omega
  · intro y hy
    simp only [Finset.mem_product, Finset.mem_Icc] at hy
    by_cases hyb : y.1 ≤ y.2
    · refine ⟨(y.2, y.1 - 1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]
        omega
      · simp only [show y.1 - 1 < y.2 by omega, ↓reduceIte]
        ext <;> omega
    · refine ⟨(y.2 + 1, y.1), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_Icc]
        omega
      · simp only [show ¬(y.1 < y.2 + 1) by omega, ↓reduceIte]
        ext <;> omega
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_Icc] at hx
    split_ifs with hlt
    · dsimp only
      rw [cycIcc_comm_lem2 hi hx.2.1 hlt hx.1.2]
    · dsimp only
      rw [cycIcc_comm_lem1 hi le_rfl (by omega) (by omega) hx.2.2]

/-- The quadratic identity `t_{i+1} * t_i = t_i * (t_i - 1)` for `1 ≤ i` and `i + 1 ≤ n`. -/
theorem somewhereToBelow_succ_mul' (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    somewhereToBelow k n (i + 1) * somewhereToBelow k n i =
      somewhereToBelow k n i * (somewhereToBelow k n i - 1) := by
  rw [somewhereToBelow_succ_mul k hi hin]
  simp only [sub_mul, mul_sub, one_mul, mul_one]

/-- Factorization `[t_i, t_{i+1}] = t_i * (t_{i+1} - (t_i - 1))` for `1 ≤ i` and `i + 1 ≤ n`. -/
theorem lie_somewhereToBelow_succ (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 1)⁆ =
      somewhereToBelow k n i * (somewhereToBelow k n (i + 1) - (somewhereToBelow k n i - 1)) := by
  rw [Ring.lie_def, somewhereToBelow_succ_mul' k hi hin, ← mul_sub]

/-- Right annihilation `[t_i, t_{i+1}] * t_i = 0` for `1 ≤ i` and `i + 1 ≤ n`. -/
theorem lie_somewhereToBelow_succ_mul (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 1)⁆ * somewhereToBelow k n i = 0 := by
  rw [lie_somewhereToBelow_succ k hi hin, mul_assoc, sub_mul,
    somewhereToBelow_succ_mul k hi hin, sub_self, mul_zero]

/-- Nilpotency `[t_i, t_{i+1}] ^ 2 = 0` for `1 ≤ i` and `i + 1 ≤ n`. -/
theorem lie_somewhereToBelow_succ_sq (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 1 ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 1)⁆ ^ 2 = 0 := by
  rw [sq]
  nth_rw 2 [lie_somewhereToBelow_succ k hi hin]
  rw [← mul_assoc, lie_somewhereToBelow_succ_mul k hi hin, zero_mul]

end Section5

section Section6

/-- The distance-two quadratic identity `t_{i+2} * (t_i - 1) = (t_i - 1) * (t_{i+1} - 1)` for
`1 ≤ i` and `i + 2 ≤ n`. -/
theorem somewhereToBelow_add_two_mul_sub_one (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 2 ≤ n) :
    somewhereToBelow k n (i + 2) * (somewhereToBelow k n i - 1) =
      (somewhereToBelow k n i - 1) * (somewhereToBelow k n (i + 1) - 1) := by
  have h1 : somewhereToBelow k n (i + 2) * somewhereToBelow k n (i + 1) =
      somewhereToBelow k n (i + 1) * (somewhereToBelow k n (i + 1) - 1) :=
    somewhereToBelow_succ_mul' k (by omega) hin
  have h2 : somewhereToBelow k n i - 1 =
      MonoidAlgebra.single (simpleTransposition n i) 1 * somewhereToBelow k n (i + 1) := by
    rw [somewhereToBelow_eq_one_add_mul k hi (by omega), add_sub_cancel_left]
  have hcomm :
      somewhereToBelow k n (i + 2) * MonoidAlgebra.single (simpleTransposition n i) (1 : k) =
        MonoidAlgebra.single (simpleTransposition n i) (1 : k) * somewhereToBelow k n (i + 2) := by
    rw [simpleTransposition_eq_cycIcc hi (by omega)]
    exact (cycIcc_mul_somewhereToBelow k hi (m := i + 1) (j := i + 2)
      (by omega) (by omega) hin).symm
  calc
    somewhereToBelow k n (i + 2) * (somewhereToBelow k n i - 1)
        = somewhereToBelow k n (i + 2) *
            (MonoidAlgebra.single (simpleTransposition n i) 1 *
              somewhereToBelow k n (i + 1)) := by rw [h2]
    _ = (somewhereToBelow k n (i + 2) * MonoidAlgebra.single (simpleTransposition n i) 1) *
          somewhereToBelow k n (i + 1) := by rw [mul_assoc]
    _ = MonoidAlgebra.single (simpleTransposition n i) 1 *
          (somewhereToBelow k n (i + 2) * somewhereToBelow k n (i + 1)) := by
        rw [hcomm, mul_assoc]
    _ = MonoidAlgebra.single (simpleTransposition n i) 1 *
          (somewhereToBelow k n (i + 1) * (somewhereToBelow k n (i + 1) - 1)) := by rw [h1]
    _ = (somewhereToBelow k n i - 1) * (somewhereToBelow k n (i + 1) - 1) := by
        rw [← mul_assoc, ← h2]

/-- The commutator identity `[t_i, t_{i+2}] * (t_i - 1) = t_{i+1} * [t_i, t_{i+1}]` for
`1 ≤ i` and `i + 2 ≤ n`. -/
theorem lie_somewhereToBelow_add_two_mul_sub_one (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 2 ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 2)⁆ * (somewhereToBelow k n i - 1) =
      somewhereToBelow k n (i + 1) * ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 1)⁆ := by
  have h1 : somewhereToBelow k n i * (somewhereToBelow k n i - 1) =
      somewhereToBelow k n (i + 1) * somewhereToBelow k n i :=
    (somewhereToBelow_succ_mul' k hi (by omega)).symm
  have h2 : somewhereToBelow k n (i + 2) * somewhereToBelow k n (i + 1) =
      somewhereToBelow k n (i + 1) * (somewhereToBelow k n (i + 1) - 1) :=
    somewhereToBelow_succ_mul' k (by omega) hin
  have hleft : somewhereToBelow k n i *
      (somewhereToBelow k n (i + 2) * (somewhereToBelow k n i - 1)) =
      somewhereToBelow k n (i + 1) * somewhereToBelow k n i * somewhereToBelow k n (i + 1) -
        somewhereToBelow k n (i + 1) * somewhereToBelow k n i := by
    rw [somewhereToBelow_add_two_mul_sub_one k hi hin, ← mul_assoc, h1, mul_sub, mul_one]
  have hright : somewhereToBelow k n (i + 2) *
      (somewhereToBelow k n i * (somewhereToBelow k n i - 1)) =
      somewhereToBelow k n (i + 1) * somewhereToBelow k n (i + 1) * somewhereToBelow k n i -
        somewhereToBelow k n (i + 1) * somewhereToBelow k n i := by
    rw [h1, ← mul_assoc, h2, mul_sub, mul_one, sub_mul]
  rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_assoc, mul_assoc, hleft, hright, mul_sub]
  simp only [sub_sub_sub_cancel_right, mul_assoc]

end Section6

section Section7

private theorem single_simpleTransposition_sq (k : Type*) [CommRing k] (n i : ℕ) :
    MonoidAlgebra.single (simpleTransposition n i) (1 : k) *
      MonoidAlgebra.single (simpleTransposition n i) (1 : k) = 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul, simpleTransposition_mul_self,
    ← MonoidAlgebra.one_def]

private theorem lie_mul_eq {R : Type*} [Ring R] (a b c : R) :
    ⁅a * b, c⁆ = ⁅a, c⁆ * b + a * ⁅b, c⁆ := by
  simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
  abel

private theorem single_prod_map (k : Type*) [CommRing k] {G : Type*} [Monoid G] (l : List G) :
    MonoidAlgebra.single l.prod (1 : k) =
      (l.map (fun g ↦ MonoidAlgebra.single g (1 : k))).prod := by
  induction l with
  | nil => simp [MonoidAlgebra.one_def]
  | cons g gs ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, MonoidAlgebra.single_mul_single,
      one_mul]

/-- Left annihilation `(1 + s_{i+1}) * [t_i, t_{i+1}] = 0` for `1 ≤ i` and `i + 2 ≤ n`. -/
theorem one_add_simpleTransposition_mul_lie_succ (k : Type*) [CommRing k] {n i : ℕ}
    (hi : 1 ≤ i) (hin : i + 2 ≤ n) :
    (1 + MonoidAlgebra.single (simpleTransposition n (i + 1)) (1 : k)) *
      ⁅somewhereToBelow k n i, somewhereToBelow k n (i + 1)⁆ = 0 := by
  let a := somewhereToBelow k n i
  let b := somewhereToBelow k n (i + 1)
  let s := MonoidAlgebra.single (simpleTransposition n (i + 1)) (1 : k)
  have hss : s * s = 1 := single_simpleTransposition_sq k n (i + 1)
  have hlie : ⁅a, b⁆ = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by
    simp only [Ring.lie_def, sub_mul, mul_sub, one_mul, mul_one]
    abel
  have hb : b - 1 = s * somewhereToBelow k n (i + 2) := by
    change somewhereToBelow k n (i + 1) - 1 = s * somewhereToBelow k n (i + 2)
    rw [somewhereToBelow_eq_one_add_mul k (by omega) hin, add_sub_cancel_left]
  have hsab : s * (b - 1) = somewhereToBelow k n (i + 2) := by
    rw [hb, ← mul_assoc, hss, one_mul]
  have hswap : (a - 1) * (b - 1) = s * (b - 1) * (a - 1) := by
    rw [hsab]
    exact (somewhereToBelow_add_two_mul_sub_one k hi hin).symm
  have hfact : ⁅a, b⁆ = (s - 1) * (b - 1) * (a - 1) := by
    rw [hlie, hswap]
    simp only [sub_mul, one_mul]
  calc
    (1 + s) * ⁅a, b⁆ = (1 + s) * ((s - 1) * (b - 1) * (a - 1)) := by rw [hfact]
    _ = ((1 + s) * (s - 1)) * ((b - 1) * (a - 1)) := by simp only [mul_assoc]
    _ = (s * s - 1) * ((b - 1) * (a - 1)) := by
      congr 1
      simp only [add_mul, mul_sub, one_mul, mul_one]
      abel
    _ = 0 := by rw [hss, sub_self, zero_mul]

/-- Left annihilation `(1 + s_j) * [t_{j-1}, t_j] = 0` for `2 ≤ j` and `j + 1 ≤ n`. -/
theorem one_add_simpleTransposition_mul_lie_pred (k : Type*) [CommRing k] {n j : ℕ}
    (hj : 2 ≤ j) (hjn : j + 1 ≤ n) :
    (1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k)) *
      ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ = 0 := by
  have h := one_add_simpleTransposition_mul_lie_succ k (n := n) (i := j - 1)
    (by omega) (by omega)
  rwa [show j - 1 + 1 = j by omega] at h

/-- Reduction `[t_i, t_j] = [(i ⟹ j), t_j] * t_j` for `1 ≤ i < j ≤ n`. -/
theorem lie_somewhereToBelow_eq_lie_cycIcc_mul (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      ⁅MonoidAlgebra.single (cycIcc n i j) (1 : k), somewhereToBelow k n j⁆ *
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
  have hcomm_sum :
      ⁅∑ w ∈ Finset.Ico i j, MonoidAlgebra.single (cycIcc n i w) (1 : k),
        somewhereToBelow k n j⁆ = 0 := by
    rw [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Finset.mem_Ico] at hw
    rw [← Ring.lie_def]
    exact lie_cycIcc_somewhereToBelow k hi hw.1 hw.2 hj
  rw [hsplit]
  have hadd :
      ⁅(∑ w ∈ Finset.Ico i j, MonoidAlgebra.single (cycIcc n i w) (1 : k)) +
          MonoidAlgebra.single (cycIcc n i j) (1 : k) * somewhereToBelow k n j,
        somewhereToBelow k n j⁆ =
      ⁅∑ w ∈ Finset.Ico i j, MonoidAlgebra.single (cycIcc n i w) (1 : k),
        somewhereToBelow k n j⁆ +
      ⁅MonoidAlgebra.single (cycIcc n i j) (1 : k) * somewhereToBelow k n j,
        somewhereToBelow k n j⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add]
    abel
  rw [hadd, hcomm_sum, zero_add, lie_mul_eq]
  have hself : ⁅somewhereToBelow k n j, somewhereToBelow k n j⁆ = 0 := by
    rw [Ring.lie_def, sub_self]
  rw [hself, mul_zero, add_zero]

/-- Reduction `[t_i, t_j] = [s_i * ⋯ * s_{j-1}, t_j] * t_j` for `1 ≤ i < j ≤ n`. -/
theorem lie_somewhereToBelow_eq_lie_prod_mul (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      ⁅((List.Ico i j).map
        (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod,
        somewhereToBelow k n j⁆ * somewhereToBelow k n j := by
  rw [lie_somewhereToBelow_eq_lie_cycIcc_mul k hi hij hj,
    cycIcc_eq_prod_simpleTransposition hi hij.le hj, single_prod_map, List.map_map]
  rfl

/-- Reduction `[t_i, t_j] = (i ⟹ j - 1) * [t_{j-1}, t_j]` for `1 ≤ i < j ≤ n`. -/
theorem lie_somewhereToBelow_eq_cycIcc_mul_lie (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
        ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ := by
  have hcyc : MonoidAlgebra.single (cycIcc n i j) (1 : k) =
      MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
        MonoidAlgebra.single (simpleTransposition n (j - 1)) (1 : k) := by
    rw [MonoidAlgebra.single_mul_single, one_mul,
      ← cycIcc_eq_mul_simpleTransposition hi hij hj]
  have hcomm : ⁅MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k),
      somewhereToBelow k n j⁆ = 0 :=
    lie_cycIcc_somewhereToBelow k hi (by omega) (by omega) hj
  have hpred : ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ =
      ⁅MonoidAlgebra.single (simpleTransposition n (j - 1)) (1 : k),
        somewhereToBelow k n j⁆ * somewhereToBelow k n j := by
    rw [lie_somewhereToBelow_eq_lie_cycIcc_mul k (by omega) (by omega) hj,
      simpleTransposition_eq_cycIcc (by omega) (by omega),
      show j - 1 + 1 = j by omega]
  rw [lie_somewhereToBelow_eq_lie_cycIcc_mul k hi hij hj, hcyc, lie_mul_eq, hcomm, zero_mul,
    zero_add, mul_assoc, hpred]

/-- Reduction `[t_i, t_j] = (s_i * ⋯ * s_{j-2}) * [t_{j-1}, t_j]` for `1 ≤ i < j ≤ n`. -/
theorem lie_somewhereToBelow_eq_prod_mul_lie (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ =
      ((List.Ico i (j - 1)).map
        (fun r ↦ MonoidAlgebra.single (simpleTransposition n r) (1 : k))).prod *
        ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ := by
  rw [lie_somewhereToBelow_eq_cycIcc_mul_lie k hi hij hj,
    cycIcc_eq_prod_simpleTransposition hi (by omega) (by omega), single_prod_map, List.map_map]
  rfl

/-- Right annihilation `[t_i, t_j] * t_{j-1} = 0` for `1 ≤ i ≤ j ≤ n` with `2 ≤ j`. -/
theorem lie_somewhereToBelow_mul_pred (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj2 : 2 ≤ j) (hj : j ≤ n) :
    ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ * somewhereToBelow k n (j - 1) = 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [Ring.lie_def, sub_self, zero_mul]
  · rw [lie_somewhereToBelow_eq_cycIcc_mul_lie k hi hlt hj, mul_assoc]
    have hsucc : ⁅somewhereToBelow k n (j - 1), somewhereToBelow k n j⁆ *
        somewhereToBelow k n (j - 1) = 0 := by
      have h := lie_somewhereToBelow_succ_mul k (n := n) (i := j - 1) (by omega) (by omega)
      rwa [show j - 1 + 1 = j by omega] at h
    rw [hsucc, mul_zero]

/-- Left annihilation `(1 + s_j) * [t_i, t_j] = 0` for `1 ≤ i ≤ j` and `j + 1 ≤ n`. -/
theorem one_add_simpleTransposition_mul_lie (k : Type*) [CommRing k] {n i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hjn : j + 1 ≤ n) :
    (1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k)) *
      ⁅somewhereToBelow k n i, somewhereToBelow k n j⁆ = 0 := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · rw [Ring.lie_def, sub_self, mul_zero]
  · have hperm : Commute (simpleTransposition n j) (cycIcc n i (j - 1)) := by
      rw [cycIcc_eq_prod_simpleTransposition hi (by omega) (by omega)]
      refine Commute.list_prod_right _ _ fun s hs ↦ ?_
      rw [List.mem_map] at hs
      rcases hs with ⟨r, hr, rfl⟩
      rw [List.Ico.mem] at hr
      exact commute_simpleTransposition (Or.inr (by omega))
    have hcomm : (1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k)) *
        MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) =
        MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
          (1 + MonoidAlgebra.single (simpleTransposition n j) (1 : k)) := by
      have hs : MonoidAlgebra.single (simpleTransposition n j) (1 : k) *
          MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) =
          MonoidAlgebra.single (cycIcc n i (j - 1)) (1 : k) *
            MonoidAlgebra.single (simpleTransposition n j) (1 : k) := by
        simp only [MonoidAlgebra.single_mul_single, one_mul, hperm.eq]
      rw [add_mul, mul_add, one_mul, mul_one, hs]
    rw [lie_somewhereToBelow_eq_cycIcc_mul_lie k hi hlt (by omega), ← mul_assoc, hcomm, mul_assoc,
      one_add_simpleTransposition_mul_lie_pred k (by omega) hjn, mul_zero]

/-- Left annihilation `t_{n-1} * [t_i, t_{n-1}] = 0` for `2 ≤ n` and `1 ≤ i ≤ n`. -/
theorem somewhereToBelow_sub_one_mul_lie_sub_one (k : Type*) [CommRing k] {n i : ℕ}
    (hn : 2 ≤ n) (hi : 1 ≤ i) (hin : i ≤ n) :
    somewhereToBelow k n (n - 1) *
      ⁅somewhereToBelow k n i, somewhereToBelow k n (n - 1)⁆ = 0 := by
  rcases eq_or_lt_of_le hin with rfl | hlt
  · rw [somewhereToBelow_last k (by omega), Ring.lie_def, one_mul, mul_one, sub_self, mul_zero]
  · nth_rw 1 [somewhereToBelow_sub_one_last k hn]
    exact one_add_simpleTransposition_mul_lie k hi (by omega) (by omega)

end Section7

end Papers.arxiv_2309_05340
