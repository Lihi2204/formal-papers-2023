module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younjin Kim, Jihye Kwon, Hyang-Sook Lee,
   "On Ideal Secret-Sharing Schemes for $k$-homogeneous access structures", arXiv:2309.07479,
   https://arxiv.org/abs/2309.07479. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_07479/README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2309_07479.AccessStructures
public import Papers.arxiv_2309_07479.ReducedAccessStructures
public import Papers.arxiv_2309_07479.SecretSharing
public import Papers.arxiv_2309_07479.Counterexamples

/-!
# Counterexamples at $k = 4$ in `arXiv:2309.07479v1`

Constructs the $6$-participant vector-space access structure `gammaTheorem11K4` on `Fin 6` over
`ZMod 7` in $\mathbb{F}_7^4$ ($\Omega(5, \Gamma) = \{3, 5\}$) satisfying every standing and local
hypothesis of the paper ($4$-homogeneity, connectedness via essentiality, reducedness, vector-space
realization, idealness $\rho^*(\Gamma) = 1 > 3/4$, $1, 4 \notin \Omega(5, \Gamma_\sim)$,
$5 \in \Omega(5, \Gamma_\sim)$, and all conditions `(i)–(iv)` of Lemma 4.5 for `(0, 2, 4, 1, 3)`
and `b = 5`), yet `5` is equivalent to neither `1` nor `3` and `{1, 2, 3, 5} ∉ Γ`:

* `counterexample_lemma_4_5_k4` & `not_lemma_4_5`: Refutes Lemma 4.5 (`\label{lemma4}`,
  `main.tex:606-627`) at `k = 4` under the full 3-way disjunction `(4.17) ∨ (4.18) ∨ (4.19)`.
* `counterexample_theorem_1_1_k4`, `not_theorem_1_1_three_imp_four`, &
  `not_theorem_1_1_of_omegaSet`: Refutes Theorem 1.1 (`\label{main:mainthm}`, `main.tex:166-176`)
  `(3) → (4)` for $k \ge 4$.
-/

public section

open Finset SecretSharing

namespace Papers.arxiv_2309_07479

section HelpersK4

/-- Explicit finite subset of `Fin 6` indexed by six booleans, giving fast kernel `decide`
quantification over all 64 subsets of `Fin 6`. -/
private def bits6 (b0 b1 b2 b3 b4 b5 : Bool) : Finset (Fin 6) :=
  (if b0 then {0} else ∅) ∪ (if b1 then {1} else ∅) ∪ (if b2 then {2} else ∅) ∪
    (if b3 then {3} else ∅) ∪ (if b4 then {4} else ∅) ∪ (if b5 then {5} else ∅)

private lemma eq_bits6 (A : Finset (Fin 6)) :
    A = bits6 (decide ((0 : Fin 6) ∈ A)) (decide ((1 : Fin 6) ∈ A)) (decide ((2 : Fin 6) ∈ A))
      (decide ((3 : Fin 6) ∈ A)) (decide ((4 : Fin 6) ∈ A)) (decide ((5 : Fin 6) ∈ A)) := by
  ext x
  fin_cases x <;> simp [bits6] <;> split_ifs <;> simp_all

end HelpersK4

section CounterexampleTheorem11

/-- Vector-space assignment over `ZMod 7` in $\mathbb{F}_7^4$ refuting Lemma 4.5
and Theorem 1.1 at `k = 4`: `0..4` lie on the moment curve
$(1, t, t^2, t^3)$ ($t = 1..5$) and `5` lies on the affine plane of `{1, 2, 3}` so `{1, 2, 3, 5}`,
`{0, 1, 3, 5}`, and `{1, 3, 4, 5}` are unauthorized while all other 12 four-subsets of `Fin 6`
are authorized. -/
@[expose] def fTheorem11K4 : Option (Fin 6) → (Fin 4 → ZMod 7)
  | none => ![1, 0, 0, 0]
  | some 0 => ![1, 1, 1, 1]
  | some 1 => ![1, 2, 4, 1]
  | some 2 => ![1, 3, 2, 6]
  | some 3 => ![1, 4, 2, 1]
  | some 4 => ![1, 5, 4, 6]
  | some 5 => ![1, 1, 5, 1]

/-- Every vector assigned by `fTheorem11K4` is nonzero. -/
lemma fTheorem11K4_ne_zero : ∀ x : Option (Fin 6), fTheorem11K4 x ≠ 0 := by
  intro x; rcases x with _ | p
  · decide
  · fin_cases p <;> decide

/-- The $4$-homogeneous vector-space access structure on `Fin 6` over `ZMod 7` refuting Lemma 4.5
and Theorem 1.1 at `k = 4`. -/
@[expose] noncomputable def gammaTheorem11K4 : AccessStructure (Fin 6) :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  vectorSpaceAccessStructure (ZMod 7) fTheorem11K4

/-- **Counterexample to Lemma 4.5 & Theorem 1.1 at
`k = 4`**: `gammaTheorem11K4` is $4$-homogeneous, connected, reduced, vector-space over `ZMod 7`,
ideal ($\rho^*(\Gamma) = 1 > 3/4$), and satisfies $\Omega(5, \Gamma) = \{3, 5\}$
($1, 4 \notin \Omega(5, \Gamma)$ and $5 \in \Omega(5, \Gamma)$ via
$w(\{0, 1, 2, 3, 4\}, \Gamma) = 5$), yet `{1, 2, 3, 5} ∉ Γ` (so neither $\Gamma$ nor
$\Gamma_\sim$ is $(4, 6)$-threshold). -/
theorem counterexample_theorem_1_1_k4 :
    IsKHomogeneous 4 gammaTheorem11K4 ∧
    (∀ p : Fin 6, gammaTheorem11K4.IsEssential p) ∧
    IsReducedAccessStructure gammaTheorem11K4 ∧
    IsVectorSpaceAccessStructure gammaTheorem11K4 ∧
    IsIdeal gammaTheorem11K4 ∧
    optimalInfoRate gammaTheorem11K4 = 1 ∧
    1 ∉ omegaSet 5 gammaTheorem11K4 ∧
    4 ∉ omegaSet 5 gammaTheorem11K4 ∧
    5 ∈ omegaSet 5 gammaTheorem11K4 ∧
    wCount ({0, 1, 2, 3, 4} : Finset (Fin 6)) gammaTheorem11K4 = 5 ∧
    ({1, 2, 3, 5} : Finset (Fin 6)) ∉ gammaTheorem11K4 ∧
    gammaTheorem11K4 ≠ AccessStructure.threshold (Fin 6) 4 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let gens : Finset (Finset (Fin 6)) :=
    {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 2, 3, 4},
     {0, 2, 3, 5}, {0, 2, 4, 5}, {0, 3, 4, 5}, {1, 2, 3, 4}, {1, 2, 4, 5}, {2, 3, 4, 5}}
  have hqual : ∀ M ∈ gens, M ∈ gammaTheorem11K4 := by
    intro M hM; simp only [gens, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![4, 1, 4, 6, 0, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![2, 2, 6, 0, 5, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![4, 5, 4, 0, 0, 2] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![1, 6, 0, 4, 4, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![1, 4, 0, 0, 4, 6] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![6, 0, 2, 5, 2, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![4, 0, 4, 4, 0, 3] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![3, 0, 5, 0, 6, 1] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![1, 0, 0, 6, 4, 4] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![0, 3, 1, 1, 3, 0] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![0, 6, 1, 0, 3, 5] (by decide)
    · exact mem_vectorSpaceAccessStructure_of_coeffs ![0, 0, 1, 2, 3, 2] (by decide)
  have hmin : gammaTheorem11K4.minimalAuthorized = gens := by
    refine minimalAuthorized_eq_of_generators gammaTheorem11K4 gens hqual ?_ ?_
    · intro A hA
      by_contra hnone; push Not at hnone
      have hcov : A ⊆ {1, 2, 3, 5} ∨ A ⊆ {0, 1, 3, 5} ∨ A ⊆ {1, 3, 4, 5} ∨
          A ⊆ {0, 1, 2} ∨ A ⊆ {0, 1, 4} ∨ A ⊆ {0, 2, 3} ∨ A ⊆ {0, 2, 4} ∨
          A ⊆ {0, 2, 5} ∨ A ⊆ {0, 3, 4} ∨ A ⊆ {0, 4, 5} ∨ A ⊆ {1, 2, 4} ∨
          A ⊆ {2, 3, 4} ∨ A ⊆ {2, 4, 5} := by
        have hall : ∀ b0 b1 b2 b3 b4 b5 : Bool,
            let B := bits6 b0 b1 b2 b3 b4 b5
            (∀ M ∈ gens, ¬ M ⊆ B) →
            B ⊆ {1, 2, 3, 5} ∨ B ⊆ {0, 1, 3, 5} ∨ B ⊆ {1, 3, 4, 5} ∨
            B ⊆ {0, 1, 2} ∨ B ⊆ {0, 1, 4} ∨ B ⊆ {0, 2, 3} ∨ B ⊆ {0, 2, 4} ∨
            B ⊆ {0, 2, 5} ∨ B ⊆ {0, 3, 4} ∨ B ⊆ {0, 4, 5} ∨ B ⊆ {1, 2, 4} ∨
            B ⊆ {2, 3, 4} ∨ B ⊆ {2, 4, 5} := by decide
        rw [eq_bits6 A] at hnone ⊢
        exact hall _ _ _ _ _ _ hnone
      rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 3, 3, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 0, 0, 6] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 5, 5, 4] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 4, 1, 1] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 6, 5, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 6, 3, 4] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 5, 2, 6] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 3, 0, 3] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 1, 4, 1] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 2, 0, 4] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 2, 5, 3] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 4, 3, 5] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
      · exact notMem_vectorSpaceAccessStructure_of_dual
          ![1, 3, 4, 4] (by decide) (by intro p hp; fin_cases hp <;> decide)
          (gammaTheorem11K4.mono h hA)
    · intro M₁ hM₁ M₂ hM₂ hsub
      simp only [gens, mem_insert, mem_singleton] at hM₁ hM₂
      rcases hM₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hM₂ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd hsub (by decide)
  have hConn : ∀ p : Fin 6, gammaTheorem11K4.IsEssential p := by
    intro p; rw [isEssential_iff_exists_minimalAuthorized, hmin]; fin_cases p <;> decide
  have hVS : IsVectorSpaceAccessStructure gammaTheorem11K4 :=
    vectorSpaceAccessStructure_isVectorSpace (ZMod 7) fTheorem11K4 fTheorem11K4_ne_zero
  have hIdeal := IsVectorSpaceAccessStructure.isIdeal hVS
  have hw5 : wCount ({0, 1, 2, 3, 4} : Finset (Fin 6)) gammaTheorem11K4 = 5 := by
    rw [wCount_def, hmin]; decide
  have h1235 : ({1, 2, 3, 5} : Finset (Fin 6)) ∉ gammaTheorem11K4 :=
    notMem_vectorSpaceAccessStructure_of_dual
      ![1, 3, 3, 2] (by decide) (by intro p hp; fin_cases hp <;> decide)
  refine ⟨?_, hConn,
    isReducedAccessStructure_of_minimalAuthorized gammaTheorem11K4 gens hmin (by decide),
    hVS, hIdeal, hIdeal.optimalInfoRate_eq_one hConn, ?_, ?_,
    mem_omegaSet_iff.mpr ⟨{0, 1, 2, 3, 4}, by decide, hw5⟩, hw5, h1235,
    fun hT ↦ h1235 (((eq_threshold_iff _ 4).mp hT {1, 2, 3, 5}).mpr (by decide))⟩
  · intro M hM; rw [hmin] at hM
    simp only [gens, mem_insert, mem_singleton] at hM
    rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · rw [mem_omegaSet_iff]; rintro ⟨Q, hQ5, hwQ⟩
    rw [wCount_def, hmin] at hwQ
    have hall : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let R := bits6 b0 b1 b2 b3 b4 b5
        R.card = 5 → (gens.filter (· ⊆ R)).card ≠ 1 := by decide
    rw [eq_bits6 Q] at hQ5 hwQ
    exact hall _ _ _ _ _ _ hQ5 hwQ
  · rw [mem_omegaSet_iff]; rintro ⟨Q, hQ5, hwQ⟩
    rw [wCount_def, hmin] at hwQ
    have hall : ∀ b0 b1 b2 b3 b4 b5 : Bool,
        let R := bits6 b0 b1 b2 b3 b4 b5
        R.card = 5 → (gens.filter (· ⊆ R)).card ≠ 4 := by decide
    rw [eq_bits6 Q] at hQ5 hwQ
    exact hall _ _ _ _ _ _ hQ5 hwQ

/-- **Counterexample to Lemma 4.5 at `k = 4`**:
With `a₁, a₂, a₃, a₄, a₅, b` set to `0, 2, 4, 1, 3, 5 : Fin 6` in `gammaTheorem11K4`, all hypotheses
of Lemma 4.5 (`1, 4 ∉ Ω(5, Γ)`, `ρ*(Γ) = 1 > 3/4`, `w({0, 2, 4, 1, 3}, Γ) = 5`, `{0, 2, 4, 5} ∈ Γ`,
`¬ 1 ~ 3`, and `{t, 1, 3, 5} ∉ Γ` for every `t ∈ {0, 2, 4}`, matching `(4.17)`) hold, yet `5` is
equivalent to neither `3` nor `1`. -/
theorem counterexample_lemma_4_5_k4 :
    IsKHomogeneous 4 gammaTheorem11K4 ∧
    (∀ p : Fin 6, gammaTheorem11K4.IsEssential p) ∧
    IsReducedAccessStructure gammaTheorem11K4 ∧
    1 ∉ omegaSet 5 gammaTheorem11K4 ∧
    4 ∉ omegaSet 5 gammaTheorem11K4 ∧
    ((4 : ℝ) - 1) / (4 : ℝ) < optimalInfoRate gammaTheorem11K4 ∧
    wCount ({0, 2, 4, 1, 3} : Finset (Fin 6)) gammaTheorem11K4 = 5 ∧
    ({0, 2, 4, 5} : Finset (Fin 6)) ∈ gammaTheorem11K4 ∧
    ¬ EquivParticipant gammaTheorem11K4 1 3 ∧
    (∀ t ∈ ({0, 2, 4} : Finset (Fin 6)),
      ({t, 1, 3, 5} : Finset (Fin 6)) ∉ gammaTheorem11K4) ∧
    ¬ EquivParticipant gammaTheorem11K4 5 3 ∧
    ¬ EquivParticipant gammaTheorem11K4 5 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h11 := counterexample_theorem_1_1_k4
  have hw5 : wCount ({0, 2, 4, 1, 3} : Finset (Fin 6)) gammaTheorem11K4 = 5 := by
    rw [show ({0, 2, 4, 1, 3} : Finset (Fin 6)) = {0, 1, 2, 3, 4} by decide]
    exact h11.2.2.2.2.2.2.2.2.2.1
  have h0245 : ({0, 2, 4, 5} : Finset (Fin 6)) ∈ gammaTheorem11K4 :=
    mem_vectorSpaceAccessStructure_of_coeffs ![3, 0, 5, 0, 6, 1] (by decide)
  have h417 : ∀ t ∈ ({0, 2, 4} : Finset (Fin 6)),
      ({t, 1, 3, 5} : Finset (Fin 6)) ∉ gammaTheorem11K4 := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 0, 0, 6] (by decide) (by intro p hp; fin_cases hp <;> decide)
    · rw [show ({2, 1, 3, 5} : Finset (Fin 6)) = {1, 2, 3, 5} by decide]
      exact h11.2.2.2.2.2.2.2.2.2.2.1
    · exact notMem_vectorSpaceAccessStructure_of_dual
        ![1, 5, 5, 4] (by decide) (by intro p hp; fin_cases hp <;> decide)
  refine ⟨h11.1, h11.2.1, h11.2.2.1, h11.2.2.2.2.2.2.1, h11.2.2.2.2.2.2.2.1,
    by rw [h11.2.2.2.2.2.1]; norm_num, hw5, h0245,
    fun h ↦ by have := h11.2.2.1 1 3 h; omega,
    h417,
    fun h ↦ by have := h11.2.2.1 5 3 h; omega,
    fun h ↦ by have := h11.2.2.1 5 1 h; omega⟩

/-- **Refutation of Theorem 1.1 `(3) → (4)` for `k ≥ 4`**
(`main.tex` lines 166–176): even for connected, reduced, ideal vector-space `k`-homogeneous
access structures satisfying `1, k ∉ Ω(k+1, Γ_~)` and `k+1 ∈ Ω(k+1, Γ_~)`, `Γ_~` need not be
`(k, n)`-threshold. -/
theorem not_theorem_1_1_three_imp_four :
    ¬ (∀ (k : ℕ), 4 ≤ k →
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        ∀ [Fintype (Quotient (participantSetoid Γ))]
          [DecidableEq (Quotient (participantSetoid Γ))],
          1 ∉ omegaSet (k + 1) (reducedAccessStructure Γ) →
          k ∉ omegaSet (k + 1) (reducedAccessStructure Γ) →
          k + 1 ∈ omegaSet (k + 1) (reducedAccessStructure Γ) →
          ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
          reducedAccessStructure Γ = AccessStructure.threshold _ k) := by
  classical
  intro h
  obtain ⟨hHom, hConn, hRed, _, _, hrate, h1, h4, h5, _, _, hnotT⟩ :=
    counterexample_theorem_1_1_k4
  have hOm := hRed.omegaSet_reducedAccessStructure 5
  have hTh := h 4 (by decide) (Fin 6) gammaTheorem11K4 hHom hConn
    (by rw [hOm]; exact h1) (by rw [hOm]; exact h4) (by rw [hOm]; exact h5)
    (by rw [hrate]; norm_num)
  rw [hRed.eq_threshold_reducedAccessStructure_iff 4] at hTh
  exact hnotT hTh

/-- **Refutation of literal Theorem 1.1 `(3) → (4)` for `k ≥ 4`**
(`main.tex` lines 166–176, stating `1, k ∉ Ω(k+1, Γ)` and `k+1 ∈ Ω(k+1, Γ)` on `Γ` itself):
even for connected, reduced, ideal vector-space `k`-homogeneous access structures, `(3)` does not
imply `(4)`. -/
theorem not_theorem_1_1_of_omegaSet :
    ¬ (∀ (k : ℕ), 4 ≤ k →
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        1 ∉ omegaSet (k + 1) Γ →
        k ∉ omegaSet (k + 1) Γ →
        k + 1 ∈ omegaSet (k + 1) Γ →
        ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
        ∀ [Fintype (Quotient (participantSetoid Γ))]
          [DecidableEq (Quotient (participantSetoid Γ))],
          reducedAccessStructure Γ = AccessStructure.threshold _ k) := by
  classical
  intro h
  obtain ⟨hHom, hConn, hRed, _, _, hrate, h1, h4, h5, _, _, hnotT⟩ :=
    counterexample_theorem_1_1_k4
  have hTh := h 4 (by decide) (Fin 6) gammaTheorem11K4 hHom hConn h1 h4 h5
    (by rw [hrate]; norm_num)
  rw [hRed.eq_threshold_reducedAccessStructure_iff 4] at hTh
  exact hnotT hTh

/-- **Refutation of Lemma 4.5** (`main.tex` lines 606–627) at `k = 4`:
even when `Γ` is connected, reduced, ideal, and vector-space, satisfying `1, k ∉ Ω(k+1, Γ)`,
`ρ*(Γ) > (k-1)/k`, and all conditions `(i)–(iv)` (with the full 3-way disjunction
`(4.17) ∨ (4.18) ∨ (4.19)`), `b` need not be equivalent to either `a_k` or `a_{k+1}`. -/
theorem not_lemma_4_5 :
    ¬ (∀ (k : ℕ) (_hk : 4 ≤ k),
      ∀ (P : Type) [Fintype P] [DecidableEq P] [Nonempty P] (Γ : AccessStructure P),
        IsKHomogeneous k Γ →
        (∀ p : P, Γ.IsEssential p) →
        1 ∉ omegaSet (k + 1) Γ →
        k ∉ omegaSet (k + 1) Γ →
        ((k : ℝ) - 1) / (k : ℝ) < optimalInfoRate Γ →
        ∀ (a : Fin (k + 1) → P) (b : P),
          Function.Injective a → (∀ i : Fin (k + 1), a i ≠ b) →
          wCount (univ.image a) Γ = k + 1 →
          insert b ((univ.filter fun j : Fin (k + 1) ↦ j.val < k - 1).image a) ∈ Γ →
          ¬ EquivParticipant Γ (a ⟨k - 1, by omega⟩) (a ⟨k, by omega⟩) →
          ((∀ (idx : Fin (k - 3) → {j : Fin (k + 1) // j.val < k - 1}),
              Function.Injective idx →
              ({a ⟨k - 1, by omega⟩, a ⟨k, by omega⟩, b} ∪
                univ.image (fun t ↦ a (idx t).1)) ∉ Γ) ∨
            (∀ (idx : Fin (k - 2) → {j : Fin (k + 1) // j.val < k - 1}),
              Function.Injective idx →
              ({a ⟨k, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∉ Γ) ∨
            (∀ (idx : Fin (k - 2) → {j : Fin (k + 1) // j.val < k - 1}),
              Function.Injective idx →
              ({a ⟨k - 1, by omega⟩, b} ∪ univ.image (fun t ↦ a (idx t).1)) ∉ Γ)) →
          EquivParticipant Γ b (a ⟨k, by omega⟩) ∨
            EquivParticipant Γ b (a ⟨k - 1, by omega⟩)) := by
  intro h
  obtain ⟨hHom, hConn, _, h1, h4, hrate, hw, h0245, h13, h417, h53, h51⟩ :=
    counterexample_lemma_4_5_k4
  let a : Fin 5 → Fin 6 := fun i ↦
    match i with | 0 => 0 | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3
  have ha : Function.Injective a := by decide
  have hb : ∀ i : Fin 5, a i ≠ (5 : Fin 6) := by decide
  have himg : univ.image a = ({0, 2, 4, 1, 3} : Finset (Fin 6)) := by decide
  have hpref : insert (5 : Fin 6)
      ((univ.filter fun j : Fin 5 ↦ j.val < 4 - 1).image a) =
      ({0, 2, 4, 5} : Finset (Fin 6)) := by decide
  have hres := h 4 (by decide) (Fin 6) gammaTheorem11K4 hHom hConn h1 h4 hrate a 5 ha hb
    (by rw [himg]; exact hw)
    (by rw [hpref]; exact h0245)
    h13
    (Or.inl fun idx _ ↦ by
      cases hidx0 : idx 0 with
      | mk j hj =>
        have himg1 : (univ.image (fun s : Fin (4 - 3) ↦ a (idx s).1) : Finset (Fin 6)) =
            {a j} := by
          ext x
          simp only [mem_image, mem_univ, true_and, mem_singleton]
          refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun hx ↦ ⟨0, by simp [hidx0, hx]⟩⟩
          rw [Fin.eq_zero s, hidx0] at hs
          exact hs.symm
        rw [himg1]
        have ha3 : a ⟨4 - 1, by omega⟩ = 1 := rfl
        have ha4 : a ⟨4, by omega⟩ = 3 := rfl
        rw [ha3, ha4]
        have hj_val : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
        rcases hj_val with hv | hv | hv
        · have hj0 : j = 0 := Fin.ext hv
          rw [hj0, show ({1, 3, (5 : Fin 6)} ∪ {a 0} : Finset (Fin 6)) = {0, 1, 3, 5} by decide]
          exact h417 0 (by decide)
        · have hj1 : j = 1 := Fin.ext hv
          rw [hj1, show ({1, 3, (5 : Fin 6)} ∪ {a 1} : Finset (Fin 6)) = {2, 1, 3, 5} by decide]
          exact h417 2 (by decide)
        · have hj2 : j = 2 := Fin.ext hv
          rw [hj2, show ({1, 3, (5 : Fin 6)} ∪ {a 2} : Finset (Fin 6)) = {4, 1, 3, 5} by decide]
          exact h417 4 (by decide))
  rcases hres with h53' | h51'
  · exact h53 h53'
  · exact h51 h51'

end CounterexampleTheorem11

end Papers.arxiv_2309_07479
