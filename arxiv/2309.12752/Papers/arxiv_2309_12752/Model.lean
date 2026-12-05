module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Z. Kiss, Iacopo Iacopini, Péter L.
   Simon, Nicos Georgiou, "Insights from exact social contagion dynamics on networks with
   higher-order structures", arXiv:2309.12752 (v1), https://arxiv.org/abs/2309.12752v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset

/-!
# Exact Simplicial SIS Contagion Model and Kolmogorov Forward Equations

This module formalizes the combinatorial simplicial complex structure, active simplex counting,
birth-death transition rates, and exact forward Kolmogorov equations for Susceptible-Infected-
Susceptible (SIS) contagion dynamics on complete simplicial complexes of order `M` on `N` nodes.

## Main declarations

- `completeSimplicialComplex`: the complete simplicial `M`-complex on `Fin N`.
- `IsActiveSimplex`, `activeSimplexFinset`: contagious `i`-simplices incident to a susceptible
  vertex `v ∉ I`, with cardinality `Nat.choose I.card i`.
- `recoveryRate`, `pairwiseBirthRate`, `triangleBirthRate`, `tetrahedronBirthRate`,
  `simplexBirthRate`: exact state-dependent recovery and higher-order infection rates.
- `kolmogorovRhs`, `IsKolmogorovSolution`: the forward Kolmogorov ODE system for the infected
  population count `I^N_t ∈ {0, ..., N}`.
- `birthDeathGenerator`, `kolmogorov_matrixExp_isKolmogorovSolution`: continuous-time Markov
  chain generator matrix and matrix-exponential solution preserving total probability.

## Source correspondence

- `arXiv:2309.12752v1`, Section 2, Figure 1, Table I, Equations `(1)`–`(7)`, and Equations
  `(15)`–`(18)`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2309_12752

open Finset

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### Complete Simplicial `M`-Complex and Active Simplex Counting -/

/-- The complete simplicial `M`-complex on `N` vertices (`Fin N`), consisting of all nonempty
subsets of size at most `M + 1` (simplices of order `0 ≤ k ≤ M`). -/
def completeSimplicialComplex (N M : ℕ) : AbstractSimplicialComplex (Fin N) where
  faces := {s : Finset (Fin N) | s.Nonempty ∧ s.card ≤ M + 1}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hsM⟩
    exact ⟨hs, fun _ hts ht => ⟨ht, (Finset.card_le_card hts).trans hsM⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by simp⟩

@[simp]
theorem mem_completeSimplicialComplex_faces {N M : ℕ} {s : Finset (Fin N)} :
    s ∈ (completeSimplicialComplex N M).faces ↔ s.Nonempty ∧ s.card ≤ M + 1 :=
  Iff.rfl

/-- A simplex `s` is active (contagious) for a susceptible vertex `v ∉ I` when `v ∈ s` and every
other vertex in `s` belongs to the infected set `I`. -/
def IsActiveSimplex {N : ℕ} (I s : Finset (Fin N)) (v : Fin N) : Prop :=
  v ∉ I ∧ v ∈ s ∧ s.erase v ⊆ I

@[simp]
theorem isActiveSimplex_iff {N : ℕ} {I s : Finset (Fin N)} {v : Fin N} :
    IsActiveSimplex I s v ↔ v ∉ I ∧ v ∈ s ∧ s.erase v ⊆ I :=
  Iff.rfl

/-- The finite set of all `i`-simplices (subsets of cardinality `i + 1`) that are active for a
susceptible vertex `v ∉ I` given infected set `I`. -/
def activeSimplexFinset (N i : ℕ) (I : Finset (Fin N)) (v : Fin N) :
    Finset (Finset (Fin N)) :=
  (I.powersetCard i).image (insert v)

theorem mem_activeSimplexFinset_iff {N M i : ℕ} (hi : i ≤ M) {I s : Finset (Fin N)}
    {v : Fin N} (hv : v ∉ I) :
    s ∈ activeSimplexFinset N i I v ↔
      s ∈ (completeSimplicialComplex N M).faces ∧ s.card = i + 1 ∧ IsActiveSimplex I s v := by
  simp only [activeSimplexFinset, Finset.mem_image, Finset.mem_powersetCard,
    mem_completeSimplicialComplex_faces, isActiveSimplex_iff]
  constructor
  · rintro ⟨t, ⟨htI, hti⟩, rfl⟩
    have hvt : v ∉ t := fun h => hv (htI h)
    refine ⟨⟨Finset.insert_nonempty v t, ?_⟩, ?_, hv, Finset.mem_insert_self v t, ?_⟩
    · rw [Finset.card_insert_of_notMem hvt, hti]
      omega
    · rw [Finset.card_insert_of_notMem hvt, hti]
    · rw [Finset.erase_insert hvt]
      exact htI
  · rintro ⟨⟨_, _⟩, hscard, _, hvs, herase⟩
    refine ⟨s.erase v, ⟨herase, ?_⟩, Finset.insert_erase hvs⟩
    rw [Finset.card_erase_of_mem hvs, hscard]
    omega

@[simp]
theorem card_activeSimplexFinset {N i : ℕ} {I : Finset (Fin N)} {v : Fin N} (hv : v ∉ I) :
    (activeSimplexFinset N i I v).card = Nat.choose I.card i := by
  rw [activeSimplexFinset, Finset.card_image_of_injOn, Finset.card_powersetCard]
  intro t₁ ht₁ t₂ ht₂ h_eq
  rw [Finset.mem_coe, Finset.mem_powersetCard] at ht₁ ht₂
  have hv₁ : v ∉ t₁ := fun h => hv (ht₁.1 h)
  have hv₂ : v ∉ t₂ := fun h => hv (ht₂.1 h)
  have := congrArg (fun u => u.erase v) h_eq
  simpa only [Finset.erase_insert hv₁, Finset.erase_insert hv₂] using this

/-- Across all `N - k` susceptible vertices `v ∉ I` (where `I.card = k`), the total number of
active `i`-simplices in the complete simplicial `M`-complex is `(N - k) * Nat.choose k i`. -/
theorem sum_card_activeSimplexFinset {N i : ℕ} {I : Finset (Fin N)} :
    ∑ v ∈ Finset.univ \ I, (activeSimplexFinset N i I v).card =
      (N - I.card) * Nat.choose I.card i := by
  have hcard : (Finset.univ \ I).card = N - I.card := by
    rw [Finset.card_sdiff]
    simp
  calc
    ∑ v ∈ Finset.univ \ I, (activeSimplexFinset N i I v).card
        = ∑ _v ∈ Finset.univ \ I, Nat.choose I.card i := by
          refine Finset.sum_congr rfl fun v hv => ?_
          rw [Finset.mem_sdiff] at hv
          exact card_activeSimplexFinset hv.2
    _ = (Finset.univ \ I).card * Nat.choose I.card i := by
          rw [Finset.sum_const, smul_eq_mul]
    _ = (N - I.card) * Nat.choose I.card i := by
          rw [hcard]

/-- Explicit verification of the three infection-channel configurations on a 4-vertex complete
simplicial `3`-complex (`N = 4`, `M = 3`) for a susceptible node `v ∉ I`:
- 1 infected neighbor (`I.card = 1`): `1` active 1-simplex, `0` active 2-simplices, `0` active
  3-simplices.
- 2 infected neighbors (`I.card = 2`): `2` active 1-simplices, `1` active 2-simplex, `0` active
  3-simplices.
- 3 infected neighbors (`I.card = 3`): `3` active 1-simplices, `3` active 2-simplices, `1` active
  3-simplex. -/
theorem fig1_tetrahedron_active_counts {I : Finset (Fin 4)} {v : Fin 4} (hv : v ∉ I) :
    (I.card = 1 →
      (activeSimplexFinset 4 1 I v).card = 1 ∧
      (activeSimplexFinset 4 2 I v).card = 0 ∧
      (activeSimplexFinset 4 3 I v).card = 0) ∧
    (I.card = 2 →
      (activeSimplexFinset 4 1 I v).card = 2 ∧
      (activeSimplexFinset 4 2 I v).card = 1 ∧
      (activeSimplexFinset 4 3 I v).card = 0) ∧
    (I.card = 3 →
      (activeSimplexFinset 4 1 I v).card = 3 ∧
      (activeSimplexFinset 4 2 I v).card = 3 ∧
      (activeSimplexFinset 4 3 I v).card = 1) := by
  simp only [card_activeSimplexFinset hv]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [h] <;> decide

/-! ### State-Dependent Recovery and Higher-Order Contagion Rates -/

/-- Recovery rate `c_k = γ k` when `k` nodes are infected. -/
def recoveryRate (γ : ℝ) (k : ℕ) : ℝ :=
  γ * (k : ℝ)

/-- Pairwise (1-simplex) infection rate `a_k = τ k (N - k)` when `k` of `N` nodes are infected. -/
def pairwiseBirthRate (N : ℕ) (τ : ℝ) (k : ℕ) : ℝ :=
  τ * (k : ℝ) * ((N - k : ℕ) : ℝ)

/-- Three-body (2-simplex) infection rate `β^△_k = β \binom{k}{2} (N - k)` when `k` of `N` nodes
are infected. -/
def triangleBirthRate (N : ℕ) (β : ℝ) (k : ℕ) : ℝ :=
  β * (Nat.choose k 2 : ℝ) * ((N - k : ℕ) : ℝ)

/-- Four-body (3-simplex) infection rate `δ^□_k = δ \binom{k}{3} (N - k)` when `k` of `N` nodes
are infected. -/
def tetrahedronBirthRate (N : ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  δ * (Nat.choose k 3 : ℝ) * ((N - k : ℕ) : ℝ)

/-- General `(M + 1)`-body (complete simplicial `M`-complex) infection rate
`(N - k) ∑_{i=1}^M r_i \binom{k}{i}` when `k` of `N` nodes are infected. -/
def simplexBirthRate (N M : ℕ) (r : ℕ → ℝ) (k : ℕ) : ℝ :=
  ((N - k : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 M, r i * (Nat.choose k i : ℝ)

@[simp]
theorem recoveryRate_zero (γ : ℝ) : recoveryRate γ 0 = 0 := by
  simp [recoveryRate]

@[simp]
theorem pairwiseBirthRate_zero (N : ℕ) (τ : ℝ) : pairwiseBirthRate N τ 0 = 0 := by
  simp [pairwiseBirthRate]

@[simp]
theorem pairwiseBirthRate_self (N : ℕ) (τ : ℝ) : pairwiseBirthRate N τ N = 0 := by
  simp [pairwiseBirthRate]

@[simp]
theorem triangleBirthRate_zero (N : ℕ) (β : ℝ) : triangleBirthRate N β 0 = 0 := by
  simp [triangleBirthRate]

@[simp]
theorem triangleBirthRate_one (N : ℕ) (β : ℝ) : triangleBirthRate N β 1 = 0 := by
  simp [triangleBirthRate]

@[simp]
theorem triangleBirthRate_self (N : ℕ) (β : ℝ) : triangleBirthRate N β N = 0 := by
  simp [triangleBirthRate]

theorem tetrahedronBirthRate_of_lt_three {N k : ℕ} (hk : k < 3) (δ : ℝ) :
    tetrahedronBirthRate N δ k = 0 := by
  simp [tetrahedronBirthRate, Nat.choose_eq_zero_of_lt hk]

@[simp]
theorem tetrahedronBirthRate_self (N : ℕ) (δ : ℝ) : tetrahedronBirthRate N δ N = 0 := by
  simp [tetrahedronBirthRate]

@[simp]
theorem simplexBirthRate_self (N M : ℕ) (r : ℕ → ℝ) : simplexBirthRate N M r N = 0 := by
  simp [simplexBirthRate]

/-- Specialization of `simplexBirthRate` to complete simplicial `2`-complexes (`M = 2`). -/
theorem simplexBirthRate_two_eq (N : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    simplexBirthRate N 2 r k =
      pairwiseBirthRate N (r 1) k + triangleBirthRate N (r 2) k := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  simp only [simplexBirthRate, pairwiseBirthRate, triangleBirthRate, hIcc]
  rw [Finset.sum_pair (by decide)]
  simp only [Nat.choose_one_right]
  ring

/-- Specialization of `simplexBirthRate` to complete simplicial `3`-complexes (`M = 3`). -/
theorem simplexBirthRate_three_eq (N : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    simplexBirthRate N 3 r k =
      pairwiseBirthRate N (r 1) k + triangleBirthRate N (r 2) k +
        tetrahedronBirthRate N (r 3) k := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  simp only [simplexBirthRate, pairwiseBirthRate, triangleBirthRate, tetrahedronBirthRate, hIcc]
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [Nat.choose_one_right]
  ring

/-- Combinatorial identity equating `simplexBirthRate` at infection level `I.card` to the total
infection stimulus summed over all susceptible vertices `v ∉ I` and active `i`-simplices. -/
theorem simplexBirthRate_eq_sum_active {N : ℕ} (M : ℕ) (r : ℕ → ℝ) (I : Finset (Fin N)) :
    simplexBirthRate N M r I.card =
      ∑ v ∈ Finset.univ \ I, ∑ i ∈ Finset.Icc 1 M,
        r i * ((activeSimplexFinset N i I v).card : ℝ) := by
  have hcard : (Finset.univ \ I).card = N - I.card := by
    rw [Finset.card_sdiff]
    simp
  simp only [simplexBirthRate]
  trans ∑ _v ∈ Finset.univ \ I, ∑ i ∈ Finset.Icc 1 M, r i * (Nat.choose I.card i : ℝ)
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.mem_sdiff] at hv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [card_activeSimplexFinset hv.2]

/-! ### Forward Kolmogorov Equations and Birth-Death Generator -/

/-- Right-hand side of the forward Kolmogorov differential equation at state `k ∈ {0, ..., N}` for
birth rates `b` and recovery rates `d`, enforcing boundary conditions at `k = 0` and `k = N`. -/
def kolmogorovRhs (N : ℕ) (b d : ℕ → ℝ) (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (if k = 0 then 0 else b (k - 1) * q (k - 1)) - (b k + d k) * q k +
    (if k = N then 0 else d (k + 1) * q (k + 1))

/-- Predicate stating that `p k t` (`0 ≤ k ≤ N`, `t : ℝ`) solves the forward Kolmogorov equations
associated to birth rates `b` and death rates `d`. -/
def IsKolmogorovSolution (N : ℕ) (b d : ℕ → ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ k ≤ N, HasDerivAt (p k) (kolmogorovRhs N b d (fun j => p j t) k) t

/-- Equivalence between `IsKolmogorovSolution` for `M = 2` (`b k = a_k + β^△_k`, `d k = c_k`)
and the 5-branch piecewise system in the paper when `3 ≤ N`. -/
theorem isKolmogorovSolution_twoSimplex_piecewise_iff {N : ℕ} (hN : 3 ≤ N)
    (τ β γ : ℝ) (p : ℕ → ℝ → ℝ) :
    IsKolmogorovSolution N
      (fun k => pairwiseBirthRate N τ k + triangleBirthRate N β k)
      (recoveryRate γ) p ↔
      ∀ t : ℝ,
        HasDerivAt (p 0) (-(recoveryRate γ 0) * p 0 t + recoveryRate γ 1 * p 1 t) t ∧
        HasDerivAt (p 1)
          (-(pairwiseBirthRate N τ 1 + recoveryRate γ 1) * p 1 t + recoveryRate γ 2 * p 2 t) t ∧
        HasDerivAt (p 2)
          (pairwiseBirthRate N τ 1 * p 1 t -
            (pairwiseBirthRate N τ 2 + recoveryRate γ 2 + triangleBirthRate N β 2) * p 2 t +
            recoveryRate γ 3 * p 3 t) t ∧
        (∀ k, 3 ≤ k → k ≤ N - 1 →
          HasDerivAt (p k)
            ((pairwiseBirthRate N τ (k - 1) + triangleBirthRate N β (k - 1)) * p (k - 1) t -
              (pairwiseBirthRate N τ k + recoveryRate γ k + triangleBirthRate N β k) * p k t +
              recoveryRate γ (k + 1) * p (k + 1) t) t) ∧
        HasDerivAt (p N)
          ((pairwiseBirthRate N τ (N - 1) + triangleBirthRate N β (N - 1)) * p (N - 1) t -
            (pairwiseBirthRate N τ N + recoveryRate γ N) * p N t) t := by
  have h0N : (0 : ℕ) ≠ N := by omega
  have h1N : (1 : ℕ) ≠ N := by omega
  have h2N : (2 : ℕ) ≠ N := by omega
  have hN0 : N ≠ 0 := by omega
  constructor
  · intro hp t
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · convert hp t 0 (Nat.zero_le N) using 1
      simp [kolmogorovRhs, h0N]
    · convert hp t 1 (by omega) using 1
      simp only [kolmogorovRhs, one_ne_zero, h1N, ite_false]
      rw [pairwiseBirthRate_zero, triangleBirthRate_zero, triangleBirthRate_one]
      ring
    · convert hp t 2 (by omega) using 1
      simp only [kolmogorovRhs, (by decide : (2 : ℕ) ≠ 0), h2N, ite_false]
      rw [triangleBirthRate_one]
      ring
    · intro k hk3 hkN1
      have hk0 : k ≠ 0 := by omega
      have hkN : k ≠ N := by omega
      convert hp t k (by omega) using 1
      simp only [kolmogorovRhs, hk0, hkN, ite_false]
      ring
    · convert hp t N (le_refl N) using 1
      simp only [kolmogorovRhs, hN0, ite_false, ite_true]
      rw [triangleBirthRate_self]
      ring
  · intro h t k hk
    rcases eq_or_ne k 0 with rfl | hk0
    · convert (h t).1 using 1
      simp [kolmogorovRhs, h0N]
    · rcases eq_or_ne k 1 with rfl | hk1
      · convert (h t).2.1 using 1
        simp only [kolmogorovRhs, one_ne_zero, h1N, ite_false]
        rw [pairwiseBirthRate_zero, triangleBirthRate_zero, triangleBirthRate_one]
        ring
      · rcases eq_or_ne k 2 with rfl | hk2
        · convert (h t).2.2.1 using 1
          simp only [kolmogorovRhs, (by decide : (2 : ℕ) ≠ 0), h2N, ite_false]
          rw [triangleBirthRate_one]
          ring
        · rcases eq_or_ne k N with rfl | hkN
          · convert (h t).2.2.2.2 using 1
            simp only [kolmogorovRhs, hN0, ite_false, ite_true]
            rw [triangleBirthRate_self]
            ring
          · have hk3 : 3 ≤ k := by omega
            have hkN1 : k ≤ N - 1 := by omega
            convert (h t).2.2.2.1 k hk3 hkN1 using 1
            simp only [kolmogorovRhs, hk0, hkN, ite_false]
            ring

/-- The sum of the forward Kolmogorov derivatives across all states `0 ≤ k ≤ N` telescopes to
zero whenever `b N = 0` and `d 0 = 0`. -/
theorem sum_kolmogorovRhs_eq_zero {N : ℕ} {b d : ℕ → ℝ} (hbN : b N = 0) (hd0 : d 0 = 0)
    (q : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), kolmogorovRhs N b d q k = 0 := by
  simp only [kolmogorovRhs, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 :
      ∑ k ∈ Finset.range (N + 1), (if k = 0 then 0 else b (k - 1) * q (k - 1)) =
        ∑ k ∈ Finset.range (N + 1), b k * q k := by
    rw [Finset.sum_range_succ']
    simp only [ite_true, Nat.add_sub_cancel_right, add_zero]
    rw [Finset.sum_range_succ, hbN, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  have h2 :
      ∑ k ∈ Finset.range (N + 1), (if k = N then 0 else d (k + 1) * q (k + 1)) =
        ∑ k ∈ Finset.range (N + 1), d k * q k := by
    rw [Finset.sum_range_succ]
    simp only [ite_true, add_zero]
    rw [Finset.sum_range_succ', hd0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : k ≠ N := Nat.ne_of_lt (Finset.mem_range.mp hk)
    simp [hkN]
  rw [h1, h2]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

/-- Total probability `∑_{k=0}^N p_k(t)` is conserved in time for any solution of the forward
Kolmogorov equations with `b N = 0` and `d 0 = 0`. -/
theorem sum_prob_eq_of_isKolmogorovSolution {N : ℕ} {b d : ℕ → ℝ} (hbN : b N = 0) (hd0 : d 0 = 0)
    {p : ℕ → ℝ → ℝ} (hp : IsKolmogorovSolution N b d p) (t : ℝ) :
    ∑ k ∈ Finset.range (N + 1), p k t = ∑ k ∈ Finset.range (N + 1), p k 0 := by
  let S : ℝ → ℝ := fun s => ∑ k ∈ Finset.range (N + 1), p k s
  have hS : ∀ s : ℝ, HasDerivAt S 0 s := by
    intro s
    have hsum := HasDerivAt.fun_sum fun k (hk : k ∈ Finset.range (N + 1)) =>
      hp s k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rwa [sum_kolmogorovRhs_eq_zero hbN hd0] at hsum
  exact is_const_of_deriv_eq_zero (fun s => (hS s).differentiableAt)
    (fun s => (hS s).deriv) t 0

/-- Continuous-time Markov chain generator matrix `Q` on `{0, ..., N}` with birth rates `b` and
recovery rates `d`. -/
def birthDeathGenerator (N : ℕ) (b d : ℕ → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j =>
    if j.1 = i.1 + 1 then b i.1
    else if i.1 = j.1 + 1 then d i.1
    else if i = j then -(b i.1 + d i.1)
    else 0

private lemma row_mul_birthDeathGenerator {N : ℕ} (b d : ℕ → ℝ)
    (v : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    (∑ j : Fin (N + 1), v j * birthDeathGenerator N b d j k) =
      kolmogorovRhs N b d (fun m => if hm : m < N + 1 then v ⟨m, hm⟩ else 0) k.1 := by
  have h_entry : ∀ j : Fin (N + 1),
      v j * birthDeathGenerator N b d j k =
        (if k.1 = j.1 + 1 then v j * b j.1 else 0) +
        (if j.1 = k.1 + 1 then v j * d j.1 else 0) +
        (if j = k then v j * -(b j.1 + d j.1) else 0) := by
    intro j
    simp only [birthDeathGenerator, Matrix.of_apply]
    split_ifs with h1 h2 <;>
      first
      | (exfalso; (try cases ‹j = k›); omega)
      | ring
  simp_rw [h_entry, Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin (N + 1), if j = k then v j * -(b j.1 + d j.1) else 0) =
      -(b k.1 + d k.1) * v k := by
    rw [Finset.sum_ite_eq' Finset.univ k]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hsub : (∑ j : Fin (N + 1), if k.1 = j.1 + 1 then v j * b j.1 else 0) =
      if k.1 = 0 then 0 else b (k.1 - 1) *
        (if hm : k.1 - 1 < N + 1 then v ⟨k.1 - 1, hm⟩ else 0) := by
    by_cases hk0 : k.1 = 0
    · simp only [hk0, ite_true]
      exact Finset.sum_eq_zero fun j _ => by simp
    · have hm : k.1 - 1 < N + 1 := by omega
      let km1 : Fin (N + 1) := ⟨k.1 - 1, hm⟩
      have hconv : (∑ j : Fin (N + 1), if k.1 = j.1 + 1 then v j * b j.1 else 0) =
          ∑ j : Fin (N + 1), if j = km1 then v j * b j.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : k.1 = j.1 + 1 ↔ j = km1 := by
          constructor
          · intro h; ext; dsimp [km1]; omega
          · intro h; subst h; dsimp [km1]; omega
        by_cases hB : j = km1
        · have hA : k.1 = j.1 + 1 := hiff.mpr hB
          simp only [hA, ite_true]
          rw [hB]
          simp only [ite_true]
        · have hA : k.1 ≠ j.1 + 1 := fun hA' => hB (hiff.mp hA')
          simp only [hA, hB, ite_false]
      rw [hconv, Finset.sum_ite_eq' Finset.univ km1]
      simp only [Finset.mem_univ, ite_true, hk0, ite_false, hm, dite_true]
      dsimp [km1]
      ring
  have hsup : (∑ j : Fin (N + 1), if j.1 = k.1 + 1 then v j * d j.1 else 0) =
      if k.1 = N then 0 else d (k.1 + 1) *
        (if hm : k.1 + 1 < N + 1 then v ⟨k.1 + 1, hm⟩ else 0) := by
    by_cases hkN : k.1 = N
    · simp only [hkN, ite_true]
      exact Finset.sum_eq_zero fun j _ => by
        have hne : j.1 ≠ N + 1 := by omega
        simp [hne]
    · have hm : k.1 + 1 < N + 1 := by omega
      let kp1 : Fin (N + 1) := ⟨k.1 + 1, hm⟩
      have hconv : (∑ j : Fin (N + 1), if j.1 = k.1 + 1 then v j * d j.1 else 0) =
          ∑ j : Fin (N + 1), if j = kp1 then v j * d j.1 else 0 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hiff : j.1 = k.1 + 1 ↔ j = kp1 := by
          constructor
          · intro h; ext; exact h
          · intro h; subst h; rfl
        by_cases hB : j = kp1
        · have hA : j.1 = k.1 + 1 := hiff.mpr hB
          simp only [hA, ite_true]
          rw [hB]
          simp only [ite_true]
        · have hA : j.1 ≠ k.1 + 1 := fun hA' => hB (hiff.mp hA')
          simp only [hA, hB, ite_false]
      rw [hconv, Finset.sum_ite_eq' Finset.univ kp1]
      simp only [Finset.mem_univ, ite_true, hkN, ite_false, hm, dite_true]
      dsimp [kp1]
      ring
  rw [hsub, hsup, hdiag]
  simp only [kolmogorovRhs, k.2, dite_true]
  ring

/-- The matrix exponential semigroup `p_k(t) = ∑_j p_0(j) (exp(t Q))_{j,k}` provides a smooth
exact solution of the forward Kolmogorov equations for any birth-death rates `b`, `d`. -/
theorem kolmogorov_matrixExp_isKolmogorovSolution {N : ℕ} (b d : ℕ → ℝ)
    (p₀ : Fin (N + 1) → ℝ) :
    IsKolmogorovSolution N b d fun k t =>
      if hk : k < N + 1 then
        ∑ j : Fin (N + 1), p₀ j * (NormedSpace.exp (t • birthDeathGenerator N b d)) j ⟨k, hk⟩
      else 0 := by
  intro t k hk
  have hk_lt : k < N + 1 := Nat.lt_succ_of_le hk
  let kf : Fin (N + 1) := ⟨k, hk_lt⟩
  let Q := birthDeathGenerator N b d
  have hexp_deriv : ∀ j : Fin (N + 1),
      HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • Q)) j kf)
        ((NormedSpace.exp (t • Q) * Q) j kf) t := by
    intro j
    have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • Q))
        (NormedSpace.exp (t • Q) * Q) t :=
      hasDerivAt_exp_smul_const Q t
    let evalJK : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) kf).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin (N + 1) → ℝ) j)
    exact evalJK.hasFDerivAt.comp_hasDerivAt t h2
  have hsum_deriv :
      HasDerivAt (fun s : ℝ => ∑ j : Fin (N + 1), p₀ j * (NormedSpace.exp (s • Q)) j kf)
        (∑ j : Fin (N + 1), p₀ j * ((NormedSpace.exp (t • Q) * Q) j kf)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hexp_deriv j).const_mul (p₀ j)
  have hcongr :
      (fun s : ℝ => if hk' : k < N + 1 then
        ∑ j : Fin (N + 1), p₀ j * (NormedSpace.exp (s • Q)) j ⟨k, hk'⟩
      else 0) =
      fun s : ℝ => ∑ j : Fin (N + 1), p₀ j * (NormedSpace.exp (s • Q)) j kf := by
    ext s
    simp [hk_lt, kf]
  dsimp only
  rw [hcongr]
  convert hsum_deriv using 1
  have hmul :
      (∑ j : Fin (N + 1), p₀ j * ((NormedSpace.exp (t • Q) * Q) j kf)) =
        ∑ m : Fin (N + 1),
          (∑ j : Fin (N + 1), p₀ j * (NormedSpace.exp (t • Q)) j m) * Q m kf := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hmul, row_mul_birthDeathGenerator b d]

/-! ### Mean-Field ODE Right-Hand Sides -/

/-- Limiting mean-field ODE drift `F_{γ,λ,μ}(x) = (λ - γ)x + (μ/2 - λ)x^2 - (μ/2)x^3` for the
complete simplicial `2`-complex (`arXiv:2309.12752v1`, Eq. (13)). -/
noncomputable def twoSimplexMeanFieldRhs (γ lam μ x : ℝ) : ℝ :=
  (lam - γ) * x + (μ / 2 - lam) * x ^ 2 - (μ / 2) * x ^ 3

@[simp]
theorem twoSimplexMeanFieldRhs_zero (γ lam μ : ℝ) : twoSimplexMeanFieldRhs γ lam μ 0 = 0 := by
  simp [twoSimplexMeanFieldRhs]

theorem twoSimplexMeanFieldRhs_eq_mul (γ lam μ x : ℝ) :
    twoSimplexMeanFieldRhs γ lam μ x =
      x * ((lam - γ) + (μ / 2 - lam) * x - (μ / 2) * x ^ 2) := by
  simp only [twoSimplexMeanFieldRhs]
  ring

/-- Limiting mean-field ODE drift for the complete simplicial `3`-complex
(`arXiv:2309.12752v1`, Eq. (19)). -/
noncomputable def threeSimplexMeanFieldRhs (γ lam μ θ x : ℝ) : ℝ :=
  (lam - γ) * x + (μ / 2 - lam) * x ^ 2 + (θ / 6 - μ / 2) * x ^ 3 - (θ / 6) * x ^ 4

@[simp]
theorem threeSimplexMeanFieldRhs_zero (γ lam μ θ : ℝ) :
    threeSimplexMeanFieldRhs γ lam μ θ 0 = 0 := by
  simp [threeSimplexMeanFieldRhs]

theorem threeSimplexMeanFieldRhs_eq_mul (γ lam μ θ x : ℝ) :
    threeSimplexMeanFieldRhs γ lam μ θ x =
      x * (lam - γ + (μ / 2 - lam) * x + (θ / 6 - μ / 2) * x ^ 2 - (θ / 6) * x ^ 3) := by
  simp only [threeSimplexMeanFieldRhs]
  ring

/-- Limiting mean-field ODE drift for the complete simplicial `M`-complex with rescaled
infectivities `s_i` (`arXiv:2309.12752v1`, Eq. (21)). -/
noncomputable def mSimplexMeanFieldRhs (M : ℕ) (γ : ℝ) (s : ℕ → ℝ) (x : ℝ) : ℝ :=
  (s 1 - γ) * x +
    (∑ i ∈ Finset.Icc 1 (M - 1),
      (s (i + 1) / (Nat.factorial (i + 1) : ℝ) - s i / (Nat.factorial i : ℝ)) * x ^ (i + 1)) -
    (s M / (Nat.factorial M : ℝ)) * x ^ (M + 1)

@[simp]
theorem mSimplexMeanFieldRhs_zero (M : ℕ) (γ : ℝ) (s : ℕ → ℝ) :
    mSimplexMeanFieldRhs M γ s 0 = 0 := by
  simp [mSimplexMeanFieldRhs]

theorem recoveryRate_apply (γ : ℝ) (k : ℕ) :
    recoveryRate γ k = γ * (k : ℝ) :=
  rfl

theorem pairwiseBirthRate_apply (N : ℕ) (τ : ℝ) (k : ℕ) :
    pairwiseBirthRate N τ k = τ * (k : ℝ) * ((N - k : ℕ) : ℝ) :=
  rfl

theorem triangleBirthRate_apply (N : ℕ) (β : ℝ) (k : ℕ) :
    triangleBirthRate N β k = β * (Nat.choose k 2 : ℝ) * ((N - k : ℕ) : ℝ) :=
  rfl

theorem tetrahedronBirthRate_apply (N : ℕ) (δ : ℝ) (k : ℕ) :
    tetrahedronBirthRate N δ k = δ * (Nat.choose k 3 : ℝ) * ((N - k : ℕ) : ℝ) :=
  rfl

theorem simplexBirthRate_apply (N M : ℕ) (r : ℕ → ℝ) (k : ℕ) :
    simplexBirthRate N M r k =
      ((N - k : ℕ) : ℝ) * ∑ i ∈ Finset.Icc 1 M, r i * (Nat.choose k i : ℝ) :=
  rfl

theorem kolmogorovRhs_apply (N : ℕ) (b d : ℕ → ℝ) (q : ℕ → ℝ) (k : ℕ) :
    kolmogorovRhs N b d q k =
      (if k = 0 then 0 else b (k - 1) * q (k - 1)) - (b k + d k) * q k +
        (if k = N then 0 else d (k + 1) * q (k + 1)) :=
  rfl

theorem twoSimplexMeanFieldRhs_apply (γ lam μ x : ℝ) :
    twoSimplexMeanFieldRhs γ lam μ x =
      (lam - γ) * x + (μ / 2 - lam) * x ^ 2 - (μ / 2) * x ^ 3 :=
  rfl

theorem threeSimplexMeanFieldRhs_apply (γ lam μ θ x : ℝ) :
    threeSimplexMeanFieldRhs γ lam μ θ x =
      (lam - γ) * x + (μ / 2 - lam) * x ^ 2 + (θ / 6 - μ / 2) * x ^ 3 - (θ / 6) * x ^ 4 :=
  rfl

theorem mSimplexMeanFieldRhs_apply (M : ℕ) (γ : ℝ) (s : ℕ → ℝ) (x : ℝ) :
    mSimplexMeanFieldRhs M γ s x =
      (s 1 - γ) * x +
        (∑ i ∈ Finset.Icc 1 (M - 1),
          (s (i + 1) / (Nat.factorial (i + 1) : ℝ) - s i / (Nat.factorial i : ℝ)) *
            x ^ (i + 1)) -
        (s M / (Nat.factorial M : ℝ)) * x ^ (M + 1) :=
  rfl

end Papers.arxiv_2309_12752
