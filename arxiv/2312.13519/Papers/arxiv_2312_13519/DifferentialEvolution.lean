module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Nokhwal, Manoj Chandrasekharan, Ankit
   Chaudhary, "Secure Information Embedding in Images with Hybrid Firefly Algorithm",
   arXiv:2312.13519, https://arxiv.org/abs/2312.13519. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential Evolution Equations and Algorithm 2 (§3.2, Table 1, §5)

Formalizes the classic DE/rand/1/bin operators (Eqs. 5–7, `main.tex:348-374`), Algorithm 2
(`alg:DE_algo`, `main.tex:377-408`), and the default parameters (`F = 0.5, Cr = 0.9`,
`main.tex:500, 622`) of Sahil Nokhwal, Manoj Chandrasekharan, and Ankit Chaudhary,
*"Secure Information Embedding in Images with Hybrid Firefly Algorithm"* (`arXiv:2312.13519`),
strictly under standard Lean axioms.

## Main definitions

- `DEParams`, `defaultDEParams`: perturbation `F ∈ [0, 2]` and crossover `Cr ∈ [0, 1]`.
- `DETriple`: valid DE/rand/1 mutation index triple `(r₁, r₂, r₃)` satisfying pairwise
  distinctness `r₁ ≠ r₂ ≠ r₃ ≠ i` (`main.tex:352`).
- `deMutate`: Eq. (5) mutation operator `v = x_{r₁} + F (x_{r₂} - x_{r₃})` (`main.tex:349`).
- `deCrossoverBranch1`, `deCrossoverBranch2Lit`, `deCrossover`: literal branch predicates of
  Eq. (6) (`main.tex:357-360`) and the repaired disjoint binomial crossover operator.
- `deSelect`: Eq. (7) greedy selection operator (`main.tex:368-371`).
- `deGeneration`, `deIterate`, `dePopulationBest`: single-generation and multi-generation DE
  transitions with population minimum objective tracking.

## Main results

- `DETriple.four_le_of_nonempty`: any valid DE/rand/1 triple requires population size `n ≥ 4`.
- `dist_deMutate_base`, `dist_deMutate_le_two_mul`, `deMutate_translation_equivariant`: exact
  mutation displacement norm and affine translation equivariance.
- `deCrossover_literal_branches_overlap`: counterexample showing the two literal branch
  predicates of Eq. (6) (`main.tex:358-359`) overlap rather than partition the domain.
- `deCrossover_apply_jRand`: repaired binomial crossover always incorporates at least one
  coordinate from the mutant vector (`main.tex:363`).
- `deSelect_obj_le`, `deSelect_obj_eq_min`, `deGeneration_obj_le`, `deGeneration_sum_obj_le`,
  `deGeneration_best_le`, `deIterate_best_le`: greedy monotonicity of individual, aggregate, and
  best population objective across generations (`main.tex:374`).
-/

public section

namespace Papers.arxiv_2312_13519

/-- Differential Evolution control parameters (§3.2, `main.tex:352, 363`). -/
@[ext]
structure DEParams where
  /-- Perturbation / amplification factor `F ∈ [0, 2]` (`main.tex:352`). -/
  F : ℝ
  /-- Crossover constant `C_r ∈ [0, 1]` (`main.tex:363`). -/
  Cr : ℝ
  /-- Perturbation parameter range `0 ≤ F ≤ 2`. -/
  hF : 0 ≤ F ∧ F ≤ 2
  /-- Crossover constant range `0 ≤ C_r ≤ 1`. -/
  hCr : 0 ≤ Cr ∧ Cr ≤ 1

/-- Experimental DE parameter setting from Table 1 and Section 5 (`main.tex:500, 622`):
`F = 0.5`, `C_r = 0.9`. -/
noncomputable def defaultDEParams : DEParams where
  F := 1 / 2
  Cr := 9 / 10
  hF := ⟨by norm_num, by norm_num⟩
  hCr := ⟨by norm_num, by norm_num⟩

section Mutation

/-- DE/rand/1 mutation operator Eq. (5) (`main.tex:349`):
`v_{i, g+1} = x_{r₁, g} + F (x_{r₂, g} - x_{r₃, g})`. -/
noncomputable def deMutate {d : ℕ} (F : ℝ)
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x₁ + F • (x₂ - x₃)

/-- Exact Euclidean distance from base vector `x₁` to mutated vector `deMutate F x₁ x₂ x₃`. -/
theorem dist_deMutate_base {d : ℕ} (F : ℝ) (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    dist (deMutate F x₁ x₂ x₃) x₁ = |F| * dist x₂ x₃ := by
  unfold deMutate
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]

/-- Under `F ∈ [0, 2]` (`main.tex:352`), mutation displacement is at most `2 * dist x₂ x₃`. -/
theorem dist_deMutate_le_two_mul {d : ℕ} (p : DEParams) (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin d)) :
    dist (deMutate p.F x₁ x₂ x₃) x₁ ≤ 2 * dist x₂ x₃ := by
  rw [dist_deMutate_base, abs_of_nonneg p.hF.1]
  exact mul_le_mul_of_nonneg_right p.hF.2 dist_nonneg

/-- DE mutation is equivariant under simultaneous translations of the population. -/
theorem deMutate_translation_equivariant {d : ℕ} (F : ℝ)
    (x₁ x₂ x₃ c : EuclideanSpace ℝ (Fin d)) :
    deMutate F (x₁ + c) (x₂ + c) (x₃ + c) = deMutate F x₁ x₂ x₃ + c := by
  unfold deMutate
  have hsub : (x₂ + c) - (x₃ + c) = x₂ - x₃ := by abel
  rw [hsub]
  abel

/-- If `x₂ = x₃`, mutation returns the base vector `x₁`. -/
@[simp]
theorem deMutate_of_eq {d : ℕ} (F : ℝ) (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    deMutate F x₁ x₂ x₂ = x₁ := by
  unfold deMutate
  simp

end Mutation

section Crossover

/-- First branch condition of Eq. (6) (`main.tex:358`): `r(j) ≤ C_r ∨ j = random(i)`. -/
def deCrossoverBranch1 {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (j jRand : Fin d) : Prop :=
  r j ≤ Cr ∨ j = jRand

/-- Literal second branch condition printed in Eq. (6) (`main.tex:359`):
`r(j) > C_r ∨ j ≠ random(i)` (contains `∨` instead of `∧`). -/
def deCrossoverBranch2Lit {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (j jRand : Fin d) : Prop :=
  r j > Cr ∨ j ≠ jRand

/-- Counterexample showing the two literal branch conditions printed in Eq. (6)
(`main.tex:358-359`) overlap simultaneously on concrete parameters (`d = 2, Cr = 0.9,
r(j) = 0.5, j = 0, jRand = 1`). -/
theorem deCrossover_literal_branches_overlap :
    ∃ (Cr : ℝ) (r : Fin 2 → ℝ) (j jRand : Fin 2),
      0 ≤ Cr ∧ Cr ≤ 1 ∧ (∀ k, 0 ≤ r k ∧ r k ≤ 1) ∧
      deCrossoverBranch1 Cr r j jRand ∧ deCrossoverBranch2Lit Cr r j jRand := by
  refine ⟨9 / 10, fun _ ↦ 1 / 2, 0, 1, by norm_num, by norm_num,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · left
    norm_num
  · right
    decide

/-- Repaired disjoint binomial crossover operator Eq. (6) (`main.tex:357-363`):
selects `v j` when `r j ≤ C_r ∨ j = jRand`, and `x j` otherwise (`r j > C_r ∧ j ≠ jRand`). -/
noncomputable def deCrossover {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (jRand : Fin d)
    (v x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j ↦ if r j ≤ Cr ∨ j = jRand then v j else x j)

/-- Coordinate formula for `deCrossover`. -/
theorem deCrossover_apply {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (jRand : Fin d)
    (v x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    deCrossover Cr r jRand v x j = if r j ≤ Cr ∨ j = jRand then v j else x j := by
  unfold deCrossover
  rfl

/-- Forced-mutation guarantee (`main.tex:363`): at coordinate `jRand = random(i)`, the trial vector
always inherits the mutant coordinate `v jRand`. -/
@[simp]
theorem deCrossover_apply_jRand {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (jRand : Fin d)
    (v x : EuclideanSpace ℝ (Fin d)) :
    deCrossover Cr r jRand v x jRand = v jRand := by
  rw [deCrossover_apply]
  simp

/-- If `r j ≤ Cr` for all coordinates `j` (for instance `Cr = 1` with `r j ∈ [0, 1]`),
binomial crossover returns the full mutant vector `v`. -/
theorem deCrossover_eq_mutant_of_le {d : ℕ} {Cr : ℝ} {r : Fin d → ℝ}
    (hr : ∀ j, r j ≤ Cr) (jRand : Fin d) (v x : EuclideanSpace ℝ (Fin d)) :
    deCrossover Cr r jRand v x = v := by
  ext j
  rw [deCrossover_apply]
  simp [hr j]

/-- Every coordinate of the trial vector comes from either `v` or `x`. -/
theorem deCrossover_mem_pair {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (jRand : Fin d)
    (v x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    deCrossover Cr r jRand v x j = v j ∨ deCrossover Cr r jRand v x j = x j := by
  rw [deCrossover_apply]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Axis-aligned box invariance: if both target `x` and mutant `v` lie in `∏ j, [a j, b j]`,
so does the binomial-crossover trial vector. -/
theorem deCrossover_box_mem {d : ℕ} (Cr : ℝ) (r : Fin d → ℝ) (jRand : Fin d)
    {v x : EuclideanSpace ℝ (Fin d)} {a b : Fin d → ℝ}
    (hv : ∀ j, a j ≤ v j ∧ v j ≤ b j) (hx : ∀ j, a j ≤ x j ∧ x j ≤ b j) (j : Fin d) :
    a j ≤ deCrossover Cr r jRand v x j ∧ deCrossover Cr r jRand v x j ≤ b j := by
  rcases deCrossover_mem_pair Cr r jRand v x j with h | h <;> rw [h]
  · exact hv j
  · exact hx j

end Crossover

section SelectionAndAlgorithm2

/-- Greedy selection operator Eq. (7) (`main.tex:368-371`): accepts trial vector `u` iff
`f u ≤ f x`. -/
noncomputable def deSelect {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if f u ≤ f x then u else x

/-- Greedy selection never worsens the objective value (`main.tex:374`). -/
theorem deSelect_obj_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    f (deSelect f u x) ≤ f x := by
  unfold deSelect
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Greedy selection is at least as good as the trial vector `u`. -/
theorem deSelect_obj_le_trial {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    f (deSelect f u x) ≤ f u := by
  unfold deSelect
  split_ifs with h
  · exact le_rfl
  · exact le_of_not_ge h

/-- The objective after greedy selection equals `min (f u) (f x)`. -/
theorem deSelect_obj_eq_min {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    f (deSelect f u x) = min (f u) (f x) := by
  unfold deSelect
  split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

/-- Valid DE/rand/1 mutation index triple `(r₁, r₂, r₃)` for target individual `i`
(`main.tex:352`): all four indices `r₁, r₂, r₃, i` are pairwise distinct. -/
@[ext]
structure DETriple (n : ℕ) (i : Fin n) where
  /-- Base vector index `r₁`. -/
  r₁ : Fin n
  /-- First difference vector index `r₂`. -/
  r₂ : Fin n
  /-- Second difference vector index `r₃`. -/
  r₃ : Fin n
  /-- Pairwise distinctness `r₁ ≠ r₂ ≠ r₃ ≠ i` (`main.tex:352`). -/
  distinct : r₁ ≠ r₂ ∧ r₁ ≠ r₃ ∧ r₂ ≠ r₃ ∧ r₁ ≠ i ∧ r₂ ≠ i ∧ r₃ ≠ i

/-- The four indices `[t.r₁, t.r₂, t.r₃, i]` of a `DETriple` have no duplicates. -/
theorem DETriple.nodup {n : ℕ} {i : Fin n} (t : DETriple n i) :
    [t.r₁, t.r₂, t.r₃, i].Nodup := by
  rcases t.distinct with ⟨h12, h13, h23, h1i, h2i, h3i⟩
  simp [h12, h13, h23, h1i, h2i, h3i]

/-- Any valid DE/rand/1 triple requires population size `n ≥ 4`. -/
theorem DETriple.four_le_of_nonempty {n : ℕ} {i : Fin n} (t : DETriple n i) : 4 ≤ n := by
  have hcard : [t.r₁, t.r₂, t.r₃, i].toFinset.card ≤ Fintype.card (Fin n) :=
    Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup t.nodup, Fintype.card_fin] at hcard
  simpa using hcard

private theorem add_mod_ne {n x a b : ℕ} (hn : 4 ≤ n) (hx : x < n)
    (ha : a < 4) (hb : b < 4) (hab : a ≠ b) : (x + a) % n ≠ (x + b) % n := by
  have hmod : ∀ c : ℕ, c < 4 → (x + c) % n = if x + c < n then x + c else x + c - n := by
    intro c hc
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hmod a ha, hmod b hb]
  split_ifs <;> omega

/-- Canonical cyclic DE/rand/1 triple `(i + 1, i + 2, i + 3) mod n` when `4 ≤ n`. -/
def DETriple.cyclic {n : ℕ} (hn : 4 ≤ n) (i : Fin n) : DETriple n i where
  r₁ := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
  r₂ := ⟨(i.1 + 2) % n, Nat.mod_lt _ (by omega)⟩
  r₃ := ⟨(i.1 + 3) % n, Nat.mod_lt _ (by omega)⟩
  distinct := by
    have hi : i.1 < n := i.isLt
    have h0 : i.1 = (i.1 + 0) % n := (Nat.mod_eq_of_lt hi).symm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) (Fin.ext_iff.mp h)
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) (Fin.ext_iff.mp h)
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) (Fin.ext_iff.mp h)
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) ((Fin.ext_iff.mp h).trans h0)
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) ((Fin.ext_iff.mp h).trans h0)
    · exact fun h ↦ add_mod_ne hn hi (by omega) (by omega) (by omega) ((Fin.ext_iff.mp h).trans h0)

/-- One complete DE/rand/1/bin generation combining mutation (Eq. 5) with pairwise-distinct
indices `r₁ ≠ r₂ ≠ r₃ ≠ i` (`main.tex:352`), repaired crossover (Eq. 6), and greedy selection
(Eq. 7) (`alg:DE_algo`, `main.tex:348-408`). -/
noncomputable def deGeneration {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : (i : Fin n) → DETriple n i)
    (r : Fin n → Fin d → ℝ)
    (jRand : Fin n → Fin d)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) : Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦
    let t := triples i
    let v := deMutate p.F (pop t.r₁) (pop t.r₂) (pop t.r₃)
    let u := deCrossover p.Cr (r i) (jRand i) v (pop i)
    deSelect f u (pop i)

/-- Multi-generation DE iteration over `T` generations given per-generation schedules. -/
noncomputable def deIterate {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : ℕ → (i : Fin n) → DETriple n i)
    (r : ℕ → Fin n → Fin d → ℝ)
    (jRand : ℕ → Fin n → Fin d) :
    ℕ → (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d))
  | 0, pop => pop
  | T + 1, pop =>
      deGeneration f p (triples T) (r T) (jRand T) (deIterate f p triples r jRand T pop)

/-- Minimum objective value across a nonempty DE population. -/
noncomputable def dePopulationBest {n d : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f (pop i))

/-- Every individual's objective is non-increasing across one DE generation. -/
theorem deGeneration_obj_le {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : (i : Fin n) → DETriple n i)
    (r : Fin n → Fin d → ℝ) (jRand : Fin n → Fin d)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) (i : Fin n) :
    f (deGeneration f p triples r jRand pop i) ≤ f (pop i) := by
  unfold deGeneration
  let t := triples i
  exact deSelect_obj_le f
    (deCrossover p.Cr (r i) (jRand i) (deMutate p.F (pop t.r₁) (pop t.r₂) (pop t.r₃)) (pop i))
    (pop i)

/-- Total population objective is non-increasing across one DE generation. -/
theorem deGeneration_sum_obj_le {n d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : (i : Fin n) → DETriple n i)
    (r : Fin n → Fin d → ℝ) (jRand : Fin n → Fin d)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, f (deGeneration f p triples r jRand pop i) ≤ ∑ i : Fin n, f (pop i) :=
  Finset.sum_le_sum fun i _ ↦ deGeneration_obj_le f p triples r jRand pop i

/-- Best population objective is non-increasing across one DE generation. -/
theorem deGeneration_best_le {n d : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : (i : Fin n) → DETriple n i)
    (r : Fin n → Fin d → ℝ) (jRand : Fin n → Fin d)
    (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    dePopulationBest f (deGeneration f p triples r jRand pop) ≤ dePopulationBest f pop := by
  unfold dePopulationBest
  refine Finset.le_inf' Finset.univ_nonempty _ fun i hi ↦ ?_
  exact le_trans (Finset.inf'_le (f := fun j ↦ f (deGeneration f p triples r jRand pop j)) hi)
    (deGeneration_obj_le f p triples r jRand pop i)

/-- Best population objective is non-increasing across any `T` generations of DE. -/
theorem deIterate_best_le {n d : ℕ} [NeZero n] (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : DEParams)
    (triples : ℕ → (i : Fin n) → DETriple n i)
    (r : ℕ → Fin n → Fin d → ℝ) (jRand : ℕ → Fin n → Fin d)
    (T : ℕ) (pop : Fin n → EuclideanSpace ℝ (Fin d)) :
    dePopulationBest f (deIterate f p triples r jRand T pop) ≤ dePopulationBest f pop := by
  induction T with
  | zero => exact le_rfl
  | succ k ih =>
    exact le_trans (deGeneration_best_le f p (triples k) (r k) (jRand k) _) ih

end SelectionAndAlgorithm2

end Papers.arxiv_2312_13519

end
