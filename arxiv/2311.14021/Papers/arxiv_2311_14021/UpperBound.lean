module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson and Kevin O'Bryant,
"The fourth positive element in the greedy $B_h$-set", arXiv:2311.14021 (v1),
https://arxiv.org/abs/2311.14021 (published in Journal of Integer Sequences 27 (2024),
Article 24.7.3, pp. 1--10).
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_14021/README.md.
-/

public import PaperLib.Combinatorics.Additive.GreedyHigherSidon

/-!
# Upper Bound for the Fourth Positive Element of the Greedy $B_h$-Set

This module formalizes the upper bound on the fourth positive element $a_4(h)$
(`Nat.greedyBhSeq h 4`) of the greedy $B_h$-set for every positive integer $h \ge 1$. Introducing
the parity-dependent factor
$$
  H(h) = \begin{cases}
    (h^2 + 2h + 1) / 2 & \text{if } h \text{ is odd,} \\
    (h^2 + h + 2) / 2 & \text{if } h \text{ is even,}
  \end{cases}
$$
we verify exact divisibility by $2$, establish impossibility of any support-disjoint $h$-fold linear
collision involving $(h + 1) H(h)$ over $\{1, h + 1, h^2 + h + 1\}$ by modular reduction modulo
$h + 1$ and parity case analysis, deduce positive $B_h$-admissibility of $(h + 1) H(h)$ over
`Nat.greedyBhPrefix h 3`, and conclude the upper bound $a_4(h) \le (h + 1) H(h)$ in natural-number,
parity-split, and exact rational forms.

## Main declarations

* `Papers.arxiv_2311_14021.greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_def`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_of_even`,
  `Papers.arxiv_2311_14021.two_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.mul_greedyBhFourFactor_eq`,
  `Papers.arxiv_2311_14021.sq_add_one_lt_two_mul_greedyBhFourFactor`,
  `greedyBhSeq_three_lt_mul_greedyBhFourFactor`: the auxiliary factor $H(h)$,
  its exact doubling and cubic-product identities, and strict lower bounds above $h^2 + h + 1$.
* `Papers.arxiv_2311_14021.not_exists_reduced_eq_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.not_exists_mod_eq_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.not_exists_collision_greedyBhFourFactor`: impossibility of the reduced
  parity-split linear equation, the $(h + 1)$-factored intermediate equation, and the full
  four-element prefix collision equation for $(h + 1) H(h)$.
* `Papers.arxiv_2311_14021.isAddSidonOfOrder_insert_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.isBhExt_mul_greedyBhFourFactor`: additive $B_h[1]$ preservation and
  positive $B_h$-admissibility of $(h + 1) H(h)$ over `Nat.greedyBhPrefix h 3`.
* `Papers.arxiv_2311_14021.greedyBhSeq_four_le_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le_of_even`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_le_rat`: factorized, quasi-polynomial,
  parity-specialized, and rational upper bounds for $a_4(h)$.

## Source correspondence

Corresponds to Section 3 ("The upper bound for $a_4(h)$") of Melvyn B. Nathanson and
Kevin O'Bryant, *The fourth positive element in the greedy $B_h$-set* (`arXiv:2311.14021v1`):
* Auxiliary factor $H$, exact product expansion, and strict lower bounds:
  `Papers.arxiv_2311_14021.greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_def`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhFourFactor_of_even`,
  `Papers.arxiv_2311_14021.two_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.mul_greedyBhFourFactor_eq`,
  `Papers.arxiv_2311_14021.sq_add_one_lt_two_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.greedyBhSeq_three_lt_mul_greedyBhFourFactor`.
* Equations (14)–(18): `Papers.arxiv_2311_14021.not_exists_reduced_eq_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.not_exists_mod_eq_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.not_exists_collision_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.isAddSidonOfOrder_insert_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.isBhExt_mul_greedyBhFourFactor`.
* Lemma 2: `Papers.arxiv_2311_14021.greedyBhSeq_four_le_mul_greedyBhFourFactor`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le_of_odd`,
  `Papers.arxiv_2311_14021.greedyBhSeq_four_le_of_even`,
  `Papers.arxiv_2311_14021.cast_greedyBhSeq_four_le_rat`.
-/

@[expose] public section

namespace Papers.arxiv_2311_14021

/-! ### Auxiliary Factor $H(h)$ and Exact Arithmetic Identities -/

/-- Auxiliary factor $H(h)$ in the factorization $(h + 1) H(h)$ of the upper bound for the fourth
positive element of the greedy $B_h$-set, equal to $(h^2 + 2h + 1) / 2$ when $h$ is odd and
$(h^2 + h + 2) / 2$ when $h$ is even. -/
def greedyBhFourFactor (h : ℕ) : ℕ :=
  if Odd h then (h ^ 2 + 2 * h + 1) / 2 else (h ^ 2 + h + 2) / 2

/-- Definitional unfolding of `Papers.arxiv_2311_14021.greedyBhFourFactor`. -/
theorem greedyBhFourFactor_def (h : ℕ) :
    greedyBhFourFactor h =
      if Odd h then (h ^ 2 + 2 * h + 1) / 2 else (h ^ 2 + h + 2) / 2 :=
  rfl

/-- Evaluation of `Papers.arxiv_2311_14021.greedyBhFourFactor h` for odd `h`. -/
@[simp, grind =]
theorem greedyBhFourFactor_of_odd {h : ℕ} (hh : Odd h) :
    greedyBhFourFactor h = (h ^ 2 + 2 * h + 1) / 2 := by
  simp only [greedyBhFourFactor_def, hh, ↓reduceIte]

/-- Evaluation of `Papers.arxiv_2311_14021.greedyBhFourFactor h` for even `h`. -/
@[simp, grind =]
theorem greedyBhFourFactor_of_even {h : ℕ} (hh : Even h) :
    greedyBhFourFactor h = (h ^ 2 + h + 2) / 2 := by
  simp only [greedyBhFourFactor_def, Nat.not_odd_iff_even.mpr hh, ↓reduceIte]

/-- Exact doubling identity for `Papers.arxiv_2311_14021.greedyBhFourFactor`, witnessing that the
division by `2` in its definition is exact without remainder for both parities of `h`. -/
theorem two_mul_greedyBhFourFactor (h : ℕ) :
    2 * greedyBhFourFactor h =
      if Odd h then h ^ 2 + 2 * h + 1 else h ^ 2 + h + 2 := by
  by_cases hodd : Odd h
  · simp only [greedyBhFourFactor_of_odd hodd, hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := hodd
    have hnum : (2 * k + 1) ^ 2 + 2 * (2 * k + 1) + 1 = 2 * (2 * k ^ 2 + 4 * k + 2) := by ring
    rw [hnum, Nat.mul_div_right _ (by omega : 0 < 2)]
  · have heven : Even h := Nat.not_odd_iff_even.mp hodd
    simp only [greedyBhFourFactor_of_even heven, hodd, ↓reduceIte]
    obtain ⟨k, rfl⟩ := heven
    have hnum : (k + k) ^ 2 + (k + k) + 2 = 2 * (2 * k ^ 2 + k + 1) := by ring
    rw [hnum, Nat.mul_div_right _ (by omega : 0 < 2)]

/-- Product expansion identifying `(h + 1) * greedyBhFourFactor h` with the explicit cubic
quasi-polynomial in `h`. -/
theorem mul_greedyBhFourFactor_eq (h : ℕ) :
    (h + 1) * greedyBhFourFactor h =
      if Odd h then (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  have h2 := two_mul_greedyBhFourFactor h
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hmul : 2 * ((h + 1) * greedyBhFourFactor h) = h ^ 3 + 3 * h ^ 2 + 3 * h + 1 := by
      calc 2 * ((h + 1) * greedyBhFourFactor h)
          = (h + 1) * (2 * greedyBhFourFactor h) := by ring
        _ = (h + 1) * (h ^ 2 + 2 * h + 1) := by rw [h2]
        _ = h ^ 3 + 3 * h ^ 2 + 3 * h + 1 := by ring
    rw [← hmul, Nat.mul_div_right _ (by omega : 0 < 2)]
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hmul : 2 * ((h + 1) * greedyBhFourFactor h) = h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by
      calc 2 * ((h + 1) * greedyBhFourFactor h)
          = (h + 1) * (2 * greedyBhFourFactor h) := by ring
        _ = (h + 1) * (h ^ 2 + h + 2) := by rw [h2]
        _ = h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by ring
    rw [← hmul, Nat.mul_div_right _ (by omega : 0 < 2)]

/-- Strict quadratic lower bound `h ^ 2 + 1 < 2 * greedyBhFourFactor h` for every `1 ≤ h`. -/
theorem sq_add_one_lt_two_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    h ^ 2 + 1 < 2 * greedyBhFourFactor h := by
  rw [two_mul_greedyBhFourFactor]
  split_ifs <;> linarith

/-- For every positive integer `h`, `(h + 1) * greedyBhFourFactor h` strictly exceeds the third
positive term `h ^ 2 + h + 1` of the greedy $B_h$-set. -/
theorem greedyBhSeq_three_lt_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    h ^ 2 + h + 1 < (h + 1) * greedyBhFourFactor h := by
  have h2 := two_mul_greedyBhFourFactor h
  suffices hlt : 2 * (h ^ 2 + h + 1) < (h + 1) * (2 * greedyBhFourFactor h) by linarith
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte] at h2
    rw [h2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
    nlinarith
  · simp only [hodd, ↓reduceIte] at h2
    rw [h2]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
    nlinarith

private lemma mul_greedyBhFourFactor_notMem_greedyBhPrefix_three {h : ℕ} (hh : 1 ≤ h) :
    (h + 1) * greedyBhFourFactor h ∉ Nat.greedyBhPrefix h 3 := by
  have hlt := greedyBhSeq_three_lt_mul_greedyBhFourFactor hh
  rw [Nat.greedyBhPrefix_three hh]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Collision-Equation Reduction and Parity Case Analysis -/

/-- Impossibility of the reduced linear equation `greedyBhFourFactor h + x₂ = y₂ + y₃ * h` under
the multiplicity and support-disjointness constraints `x₂ + y₃ ≤ h - 1`, `y₂ + y₃ ≤ h`, and
`x₂ * y₂ = 0` for `1 ≤ h`. -/
theorem not_exists_reduced_eq_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    ¬ ∃ x₂ y₂ y₃ : ℕ,
      x₂ + y₃ ≤ h - 1 ∧
      y₂ + y₃ ≤ h ∧
      x₂ * y₂ = 0 ∧
      greedyBhFourFactor h + x₂ = y₂ + y₃ * h := by
  rintro ⟨x₂, y₂, y₃, hx, hy, hxy, heq⟩
  have h2 := two_mul_greedyBhFourFactor h
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte] at h2
    obtain ⟨k, rfl⟩ := hodd
    have hH : greedyBhFourFactor (2 * k + 1) = 2 * k ^ 2 + 4 * k + 2 := by nlinarith
    have hy₃_ge : k + 2 ≤ y₃ := by
      by_contra hy₃_lt
      have hy₃_le : y₃ ≤ k + 1 := by omega
      have hmul : y₃ * (2 * k) ≤ (k + 1) * (2 * k) := Nat.mul_le_mul_right (2 * k) hy₃_le
      nlinarith
    have hy₂_pos : 1 ≤ y₂ := by
      rcases Nat.eq_zero_or_pos y₂ with rfl | hpos
      · exfalso
        have hmul : (k + 2) * (2 * k + 1) ≤ y₃ * (2 * k + 1) :=
          Nat.mul_le_mul_right (2 * k + 1) hy₃_ge
        have hx₂_ge : k ≤ x₂ := by nlinarith
        omega
      · exact hpos
    have hx₂_eq : x₂ = 0 := by
      rcases mul_eq_zero.mp hxy with hx0 | hy0
      · exact hx0
      · omega
    have hmul : (k + 2) * (2 * k + 1) ≤ y₃ * (2 * k + 1) :=
      Nat.mul_le_mul_right (2 * k + 1) hy₃_ge
    nlinarith
  · simp only [hodd, ↓reduceIte] at h2
    have heven : Even h := Nat.not_odd_iff_even.mp hodd
    obtain ⟨k, rfl⟩ := heven
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ k)
    have hH : greedyBhFourFactor (1 + m + (1 + m)) = 2 * m ^ 2 + 5 * m + 4 := by nlinarith
    have hy₃_ge : m + 2 ≤ y₃ := by
      by_contra hy₃_lt
      have hy₃_le : y₃ ≤ m + 1 := by omega
      have hmul : y₃ * (2 * m + 1) ≤ (m + 1) * (2 * m + 1) :=
        Nat.mul_le_mul_right (2 * m + 1) hy₃_le
      nlinarith
    have hy₂_pos : 1 ≤ y₂ := by
      rcases Nat.eq_zero_or_pos y₂ with rfl | hpos
      · exfalso
        have hmul : (m + 2) * (2 * m + 2) ≤ y₃ * (2 * m + 2) :=
          Nat.mul_le_mul_right (2 * m + 2) hy₃_ge
        have hx₂_ge : m ≤ x₂ := by nlinarith
        omega
      · exact hpos
    have hx₂_eq : x₂ = 0 := by
      rcases mul_eq_zero.mp hxy with hx0 | hy0
      · exact hx0
      · omega
    have hmul : (m + 2) * (2 * m + 2) ≤ y₃ * (2 * m + 2) :=
      Nat.mul_le_mul_right (2 * m + 2) hy₃_ge
    nlinarith

/-- Impossibility of the intermediate `(h + 1)`-factored linear equation
`x₁ + (greedyBhFourFactor h + x₂) * (h + 1) = y₁ + y₃ + (y₂ + y₃ * h) * (h + 1)` under `1 ≤ y₃`,
`x₁ + x₂ ≤ h - 1`, `y₁ + y₂ + y₃ ≤ h`, `x₁ * y₁ = 0`, and `x₂ * y₂ = 0` for `1 ≤ h`. -/
theorem not_exists_mod_eq_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    ¬ ∃ x₁ x₂ y₁ y₂ y₃ : ℕ,
      1 ≤ y₃ ∧
      x₁ + x₂ ≤ h - 1 ∧
      y₁ + y₂ + y₃ ≤ h ∧
      x₁ * y₁ = 0 ∧
      x₂ * y₂ = 0 ∧
      x₁ + (greedyBhFourFactor h + x₂) * (h + 1) =
        y₁ + y₃ + (y₂ + y₃ * h) * (h + 1) := by
  rintro ⟨x₁, x₂, y₁, y₂, y₃, hy₃, hx, hy, hxy₁, hxy₂, heq⟩
  have hmod : x₁ % (h + 1) = (y₁ + y₃) % (h + 1) := by
    have hcongr := congrArg (· % (h + 1)) heq
    rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hcongr
  have hx₁_mod : x₁ % (h + 1) = x₁ := Nat.mod_eq_of_lt (by omega)
  have hy₁₃_mod : (y₁ + y₃) % (h + 1) = y₁ + y₃ := Nat.mod_eq_of_lt (by omega)
  have hx₁_eq_sum : x₁ = y₁ + y₃ := by omega
  have hx₁_pos : 1 ≤ x₁ := by omega
  have hy₁_eq : y₁ = 0 := by
    rcases mul_eq_zero.mp hxy₁ with hx0 | hy0
    · omega
    · exact hy0
  have hx₁_eq : x₁ = y₃ := by omega
  have hmul_eq : (greedyBhFourFactor h + x₂) * (h + 1) = (y₂ + y₃ * h) * (h + 1) := by
    rw [hy₁_eq, zero_add, hx₁_eq] at heq
    exact Nat.add_left_cancel heq
  have hred : greedyBhFourFactor h + x₂ = y₂ + y₃ * h :=
    Nat.eq_of_mul_eq_mul_right (Nat.succ_pos h) hmul_eq
  exact not_exists_reduced_eq_greedyBhFourFactor hh ⟨x₂, y₂, y₃, by omega, by omega, hxy₂, hred⟩

/-- Impossibility of any support-disjoint $h$-fold linear collision over `{1, h + 1, h ^ 2 + h + 1}`
involving a positive multiple of `(h + 1) * greedyBhFourFactor h` for `1 ≤ h`. -/
theorem not_exists_collision_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    ¬ ∃ x₀ x₁ x₂ x₃ y₁ y₂ y₃ : ℕ,
      1 ≤ x₀ ∧
      x₀ + x₁ + x₂ + x₃ ≤ h ∧
      y₁ + y₂ + y₃ ≤ h ∧
      x₁ * y₁ = 0 ∧
      x₂ * y₂ = 0 ∧
      x₃ * y₃ = 0 ∧
      x₀ * ((h + 1) * greedyBhFourFactor h) + x₁ + x₂ * (h + 1) + x₃ * (h ^ 2 + h + 1) =
        y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) := by
  rintro ⟨x₀, x₁, x₂, x₃, y₁, y₂, y₃, hx₀, hx_le, hy_le, hxy₁, hxy₂, hxy₃, heq⟩
  have h2H := sq_add_one_lt_two_mul_greedyBhFourFactor hh
  have hx₀_le_rhs :
      x₀ * ((h + 1) * greedyBhFourFactor h) ≤ y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) := by
    omega
  have hy_bound : y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1) ≤ h * (h ^ 2 + h + 1) := by
    calc y₁ + y₂ * (h + 1) + y₃ * (h ^ 2 + h + 1)
        ≤ y₁ * (h ^ 2 + h + 1) + y₂ * (h ^ 2 + h + 1) + y₃ * (h ^ 2 + h + 1) := by nlinarith
      _ = (y₁ + y₂ + y₃) * (h ^ 2 + h + 1) := by ring
      _ ≤ h * (h ^ 2 + h + 1) := Nat.mul_le_mul_right _ hy_le
  have hx₀_eq : x₀ = 1 := by
    by_contra hx₀_ne
    have hx₀_ge : 2 ≤ x₀ := by omega
    have hmul₀ : 2 * ((h + 1) * greedyBhFourFactor h) ≤ x₀ * ((h + 1) * greedyBhFourFactor h) :=
      Nat.mul_le_mul_right _ hx₀_ge
    have hlt_lhs : (h + 1) * (h ^ 2 + 1) < 2 * ((h + 1) * greedyBhFourFactor h) := by nlinarith
    have hlt_rhs : h * (h ^ 2 + h + 1) < (h + 1) * (h ^ 2 + 1) := by nlinarith
    omega
  have hy₃_pos : 1 ≤ y₃ := by
    rcases Nat.eq_zero_or_pos y₃ with rfl | hpos
    · exfalso
      have hy₁₂_bound : y₁ + y₂ * (h + 1) ≤ h * (h + 1) := by
        calc y₁ + y₂ * (h + 1)
            ≤ y₁ * (h + 1) + y₂ * (h + 1) := by nlinarith
          _ = (y₁ + y₂) * (h + 1) := by ring
          _ ≤ h * (h + 1) := Nat.mul_le_mul_right _ (by omega)
      have hH_le : (h + 1) * greedyBhFourFactor h ≤ h * (h + 1) := by
        rw [hx₀_eq, one_mul, zero_mul, add_zero] at hx₀_le_rhs
        omega
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hh
      nlinarith
    · exact hpos
  have hx₃_eq : x₃ = 0 := by
    rcases mul_eq_zero.mp hxy₃ with hx0 | hy0
    · exact hx0
    · omega
  have hmid : x₁ + (greedyBhFourFactor h + x₂) * (h + 1) =
      y₁ + y₃ + (y₂ + y₃ * h) * (h + 1) := by
    rw [hx₀_eq, hx₃_eq] at heq
    linarith
  exact not_exists_mod_eq_greedyBhFourFactor hh
    ⟨x₁, x₂, y₁, y₂, y₃, hy₃_pos, by omega, hy_le, hxy₁, hxy₂, hmid⟩

/-! ### Admissibility and Upper Bounds for $a_4(h)$ -/

/-- Adjoining `(h + 1) * greedyBhFourFactor h` to the four-element prefix `Nat.greedyBhPrefix h 3`
preserves the additive $B_h[1]$ property for every `1 ≤ h`. -/
theorem isAddSidonOfOrder_insert_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    Set.IsAddSidonOfOrder
      ((insert ((h + 1) * greedyBhFourFactor h) (Nat.greedyBhPrefix h 3) : Finset ℕ) : Set ℕ) h 1 :=
  (Nat.isAddSidonOfOrder_insert_greedyBhPrefix_three_iff hh
    (mul_greedyBhFourFactor_notMem_greedyBhPrefix_three hh)).mpr
    (not_exists_collision_greedyBhFourFactor hh)

/-- For every positive integer `h`, `(h + 1) * greedyBhFourFactor h` is positively $B_h$-admissible
over `Nat.greedyBhPrefix h 3`. -/
theorem isBhExt_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    Nat.IsBhExt h (Nat.greedyBhPrefix h 3) ((h + 1) * greedyBhFourFactor h) := by
  rw [Nat.isBhExt_iff]
  have hgt := greedyBhSeq_three_lt_mul_greedyBhFourFactor hh
  exact ⟨by omega, mul_greedyBhFourFactor_notMem_greedyBhPrefix_three hh,
    isAddSidonOfOrder_insert_mul_greedyBhFourFactor hh⟩

/-- Factorized upper bound on the fourth positive element of the greedy $B_h$-set: for every
`1 ≤ h`, `Nat.greedyBhSeq h 4 ≤ (h + 1) * greedyBhFourFactor h`. -/
theorem greedyBhSeq_four_le_mul_greedyBhFourFactor {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 ≤ (h + 1) * greedyBhFourFactor h :=
  Nat.greedyBhSeq_succ_le_of_isBhExt (isBhExt_mul_greedyBhFourFactor hh)

/-- Quasi-polynomial upper bound on the fourth positive element of the greedy $B_h$-set: for every
positive integer `h`, `Nat.greedyBhSeq h 4` is at most `(h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2` when
`h` is odd and at most `(h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2` when `h` is even. -/
theorem greedyBhSeq_four_le {h : ℕ} (hh : 1 ≤ h) :
    Nat.greedyBhSeq h 4 ≤
      if Odd h then (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  rw [← mul_greedyBhFourFactor_eq]
  exact greedyBhSeq_four_le_mul_greedyBhFourFactor hh

/-- Odd-order upper bound on the fourth positive element of the greedy $B_h$-set: for every odd
integer `h` with `1 ≤ h`, `Nat.greedyBhSeq h 4 ≤ (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2`. -/
theorem greedyBhSeq_four_le_of_odd {h : ℕ} (hh : 1 ≤ h) (hodd : Odd h) :
    Nat.greedyBhSeq h 4 ≤ (h ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2 := by
  simpa only [hodd, ↓reduceIte] using greedyBhSeq_four_le hh

/-- Even-order upper bound on the fourth positive element of the greedy $B_h$-set: for every even
integer `h` with `1 ≤ h`, `Nat.greedyBhSeq h 4 ≤ (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2`. -/
theorem greedyBhSeq_four_le_of_even {h : ℕ} (hh : 1 ≤ h) (heven : Even h) :
    Nat.greedyBhSeq h 4 ≤ (h ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  simpa only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte] using greedyBhSeq_four_le hh

/-- Exact rational-division upper bound on the fourth positive element of the greedy $B_h$-set: for
every `1 ≤ h`, `(Nat.greedyBhSeq h 4 : ℚ)` is at most
`((h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2` when `h` is odd and at most
`((h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2` when `h` is even. -/
theorem cast_greedyBhSeq_four_le_rat {h : ℕ} (hh : 1 ≤ h) :
    (Nat.greedyBhSeq h 4 : ℚ) ≤
      if Odd h then ((h : ℚ) ^ 3 + 3 * h ^ 2 + 3 * h + 1) / 2
      else ((h : ℚ) ^ 3 + 2 * h ^ 2 + 3 * h + 2) / 2 := by
  have hle := greedyBhSeq_four_le_mul_greedyBhFourFactor hh
  have h2 := two_mul_greedyBhFourFactor h
  by_cases hodd : Odd h
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hnat : 2 * Nat.greedyBhSeq h 4 ≤ h ^ 3 + 3 * h ^ 2 + 3 * h + 1 := by nlinarith
    have hrat : (2 * Nat.greedyBhSeq h 4 : ℕ) ≤
        ((h ^ 3 + 3 * h ^ 2 + 3 * h + 1 : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hrat
    linarith
  · simp only [hodd, ↓reduceIte] at h2 ⊢
    have hnat : 2 * Nat.greedyBhSeq h 4 ≤ h ^ 3 + 2 * h ^ 2 + 3 * h + 2 := by nlinarith
    have hrat : (2 * Nat.greedyBhSeq h 4 : ℕ) ≤
        ((h ^ 3 + 2 * h ^ 2 + 3 * h + 2 : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hrat
    linarith

end Papers.arxiv_2311_14021
