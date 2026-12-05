module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Osborne, Chao Yin, Andrew Lucas,
   "Locality bounds for quantum dynamics at low energy", arXiv:2310.02856,
   https://arxiv.org/abs/2310.02856, DOI: https://doi.org/10.1103/PhysRevB.109.094310. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02856.ManyBodyLattice

import Mathlib.GroupTheory.Perm.Sign

/-!
# Pairwise Potentials, Bosonic/Fermionic Subspaces, and Hubbard Models

This module formalizes the interaction potentials, identical-particle symmetry sectors, Hubbard
model velocity bounds, and Fermi-surface low-temperature limit of `arXiv:2310.02856v1`, Section 4
(`main.tex` lines 606–626) under standard Lean axioms. The attractive Bose-Hubbard doublon erratum
counterexample (`erratum_attractive_boseHubbard_counterexample`) and non-vacuity witnesses
(`exists_boseHubbard_witness`, `exists_fermiHubbard_witness`) live in `ManyBodyHubbardWitnesses`.

## Main declarations

* **Pairwise and Hubbard potentials**:
  `pairwisePotential`, `distinctPairPotential`, `hubbardPotential`, `hubbardPotentialWithDiag`,
  `hubbardPotentialWithDiag_eq_hubbardPotential_add`, `hubbardPotential_nonneg`,
  `hubbardPotential_perm_invariant`.
* **Permutation representation and bosonic/fermionic subspaces**:
  `manyBodyPerm`, `manyBodyPerm_apply`, `manyBodyPerm_one`, `manyBodyPerm_mul`,
  `bosonicSubspace`, `fermionicSubspace`, `isClosed_bosonicSubspace`, `isClosed_fermionicSubspace`,
  `manyBodyHamiltonian_unitaryConj_manyBodyPerm`, `lowEnergyProj_comm_manyBodyPerm`,
  `timeEvolution_comm_manyBodyPerm`, `lowEnergyProj_mem_bosonicSubspace`,
  `lowEnergyProj_mem_fermionicSubspace`, `timeEvolution_mem_bosonicSubspace`,
  `timeEvolution_mem_fermionicSubspace`.
* **Repulsive Bose-Hubbard, spinless Fermi-Hubbard (arbitrary `U`), and Fermi-surface limit**:
  `boseHubbard_typical_velocity_bound`, `fermionic_apply_eq_zero_of_eq`,
  `fermionic_hubbardPotential_eq_zero`, `fermiHubbard_lowEnergyProj_eq_free`,
  `fermiHubbard_timeEvolution_eq_free`, `fermiHubbard_typical_velocity_bound_any_U`,
  `fermiSurface_typical_velocity_bound_limit`.

## Source correspondence

Corresponds to `main.tex`, Section 4 (lines 606–626):
* Pairwise configuration potential `\label{eq:413}` (lines 607–609) and Hubbard specialization
  (lines 610–613).
* Permutation symmetry of identical particles and restriction to bosonic/fermionic subspaces
  (lines 615–616).
* Low-temperature Fermi-surface scaling `\epsilon = \epsilon_0 + c T + \cdots` (lines 618–621).

## Formalization Notes

* **Attractive Bose-Hubbard claim** (`main.tex` line 616): `main.tex` claims that
  `\label{eq:vtypbound}` applies to both the Bose-Hubbard and Fermi-Hubbard models with
  *either attractive or repulsive* interactions. For spinless fermions, Pauli exclusion
  (`fermionic_hubbardPotential_eq_zero`) annihilates the on-site Hubbard term for all `U : ℝ`,
  so the bound holds even for `U < 0` (`fermiHubbard_typical_velocity_bound_any_U`). For
  bosons, however, attractive on-site interactions (`U < 0`) create moving negative-energy
  doublon bound states below `ℰ` that violate both the sharp bound and `\label{eq:vtypbound}`
  (`erratum_attractive_boseHubbard_counterexample` in `ManyBodyHubbardWitnesses`).
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal LinearPMap

namespace Papers.arxiv_2310_02856

/-! ### 1. Pairwise and Hubbard Configuration Potentials -/

section PairwiseAndHubbardPotentials

/-- General pairwise configuration potential `\label{eq:413}` (`main.tex` line 608):
`V(n) = ∑_{i=0}^{N-1} ∑_{j=i}^{N-1} c i j (n i) (n j)`. -/
def pairwisePotential (N : ℕ) (c : Fin N → Fin N → ℤ → ℤ → ℝ) (n : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i ≤ ·), c i j (n i) (n j)

/-- Definitional unfolding of `pairwisePotential`. -/
theorem pairwisePotential_def (N : ℕ) (c : Fin N → Fin N → ℤ → ℤ → ℝ) (n : Fin N → ℤ) :
    pairwisePotential N c n =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i ≤ ·), c i j (n i) (n j) := (rfl)

/-- Evaluation of `pairwisePotential`. -/
@[simp]
theorem pairwisePotential_apply (N : ℕ) (c : Fin N → Fin N → ℤ → ℤ → ℝ) (n : Fin N → ℤ) :
    pairwisePotential N c n =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i ≤ ·), c i j (n i) (n j) := (rfl)

/-- Distinct-pair symmetric interaction potential `∑_{i < j} c (n i) (n j)` on `Fin N → ℤ`. -/
def distinctPairPotential (N : ℕ) (c : ℤ → ℤ → ℝ) (n : Fin N → ℤ) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), c (n i) (n j)

/-- Definitional unfolding of `distinctPairPotential`. -/
theorem distinctPairPotential_def (N : ℕ) (c : ℤ → ℤ → ℝ) (n : Fin N → ℤ) :
    distinctPairPotential N c n =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), c (n i) (n j) := (rfl)

/-- Evaluation of `distinctPairPotential`. -/
@[simp]
theorem distinctPairPotential_apply (N : ℕ) (c : ℤ → ℤ → ℝ) (n : Fin N → ℤ) :
    distinctPairPotential N c n =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), c (n i) (n j) := (rfl)

/-- On-site Hubbard interaction potential `V_U(n) = ∑_{i < j} U δ_{n_i, n_j}` for `N` particles on
`ℤ` (`main.tex` lines 610–613). -/
def hubbardPotential (N : ℕ) (U : ℝ) (n : Fin N → ℤ) : ℝ :=
  distinctPairPotential N (fun x y ↦ if x = y then U else 0) n

/-- Definitional unfolding of `hubbardPotential`. -/
theorem hubbardPotential_def (N : ℕ) (U : ℝ) (n : Fin N → ℤ) :
    hubbardPotential N U n = distinctPairPotential N (fun x y ↦ if x = y then U else 0) n := (rfl)

/-- Evaluation of `hubbardPotential`. -/
@[simp]
theorem hubbardPotential_apply (N : ℕ) (U : ℝ) (n : Fin N → ℤ) :
    hubbardPotential N U n =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), if n i = n j then U else 0 := (rfl)

/-- Diagonal-inclusive Hubbard potential `∑_{i ≤ j} U δ_{n_i, n_j}` directly matching
`pairwisePotential N (fun _ _ x y ↦ if x = y then U else 0) n`. -/
def hubbardPotentialWithDiag (N : ℕ) (U : ℝ) (n : Fin N → ℤ) : ℝ :=
  pairwisePotential N (fun _ _ x y ↦ if x = y then U else 0) n

/-- Including `i = j` in `\label{eq:413}` shifts `hubbardPotential N U n` by `N * U`. -/
theorem hubbardPotentialWithDiag_eq_hubbardPotential_add (N : ℕ) (U : ℝ) (n : Fin N → ℤ) :
    hubbardPotentialWithDiag N U n = hubbardPotential N U n + (N : ℝ) * U := by
  dsimp only [hubbardPotentialWithDiag, pairwisePotential, hubbardPotential, distinctPairPotential]
  have hsplit (i : Fin N) :
      (∑ j ∈ Finset.univ.filter (i ≤ ·), (if n i = n j then U else 0)) =
        (∑ j ∈ Finset.univ.filter (i < ·), (if n i = n j then U else 0)) + U := by
    have hins : Finset.univ.filter (i ≤ ·) = insert i (Finset.univ.filter (i < ·)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt,
        eq_comm]
    rw [hins, Finset.sum_insert]
    · simp [add_comm]
    · simp
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Explicit 2-particle formula `hubbardPotential 2 U n = if n 0 = n 1 then U else 0`. -/
theorem hubbardPotential_two (U : ℝ) (n : Fin 2 → ℤ) :
    hubbardPotential 2 U n = if n 0 = n 1 then U else 0 := by
  rw [hubbardPotential_apply, Fin.sum_univ_two]
  have h0 : Finset.univ.filter ((0 : Fin 2) < ·) = ({1} : Finset (Fin 2)) := by decide
  have h1 : Finset.univ.filter ((1 : Fin 2) < ·) = (∅ : Finset (Fin 2)) := by decide
  rw [h0, h1, Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- Nonnegativity of `hubbardPotential N U` for repulsive coupling `0 ≤ U`. -/
theorem hubbardPotential_nonneg {N : ℕ} {U : ℝ} (hU : 0 ≤ U) (n : Fin N → ℤ) :
    0 ≤ hubbardPotential N U n := by
  rw [hubbardPotential_apply]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hU
  · exact le_rfl

/-- Boundedness `|hubbardPotential N U n| ≤ (N : ℝ) ^ 2 * |U|` for every `N : ℕ` and `U : ℝ`. -/
theorem abs_hubbardPotential_le (N : ℕ) (U : ℝ) (n : Fin N → ℤ) :
    |hubbardPotential N U n| ≤ (N : ℝ) ^ 2 * |U| := by
  rw [hubbardPotential_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hrow (i : Fin N) :
      |∑ j ∈ Finset.univ.filter (i < ·), if n i = n j then U else 0| ≤ (N : ℝ) * |U| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.univ.filter (i < ·), |if n i = n j then U else 0|
        ≤ ∑ _ ∈ Finset.univ.filter (i < ·), |U| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          split_ifs
          · exact le_rfl
          · rw [abs_zero]; exact abs_nonneg U
      _ = ((Finset.univ.filter (i < ·)).card : ℝ) * |U| := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * |U| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg U)
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  calc ∑ i : Fin N, |∑ j ∈ Finset.univ.filter (i < ·), if n i = n j then U else 0|
      ≤ ∑ _ : Fin N, (N : ℝ) * |U| := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (N : ℝ) ^ 2 * |U| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Every symmetric distinct-pair potential `distinctPairPotential N c` (`∀ x y, c x y = c y x`) is
invariant under all particle permutations `σ : Equiv.Perm (Fin N)`. -/
theorem distinctPairPotential_perm_invariant {N : ℕ} {c : ℤ → ℤ → ℝ}
    (hc : ∀ x y, c x y = c y x) (σ : Equiv.Perm (Fin N)) (n : Fin N → ℤ) :
    distinctPairPotential N c (n ∘ σ) = distinctPairPotential N c n := by
  dsimp only [distinctPairPotential]
  have hpair (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) (hf0 : ∀ i, f i i = 0) :
      (2 : ℝ) * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), f i j =
        ∑ i : Fin N, ∑ j : Fin N, f i j := by
    have hsplit :
        ∑ i : Fin N, ∑ j : Fin N, f i j =
          (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), f i j) +
            (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f i j) +
            ∑ i : Fin N, f i i := by
      have hdecomp (i : Fin N) :
          (∑ j : Fin N, f i j) =
            (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
              (∑ j ∈ Finset.univ.filter (· < i), f i j) + f i i := by
        have hlt_le :
            (∑ j : Fin N, f i j) =
              (∑ j ∈ Finset.univ.filter (i < ·), f i j) +
                ∑ j ∈ Finset.univ.filter (· ≤ i), f i j := by
          have hunion :
              Finset.univ = Finset.univ.filter (i < ·) ∪ Finset.univ.filter (· ≤ i) := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            exact lt_or_ge i j
          have hdisj :
              Disjoint (Finset.univ.filter (i < ·)) (Finset.univ.filter (· ≤ i)) :=
            Finset.disjoint_filter.mpr fun j _ hij hji ↦ not_lt.mpr hji hij
          conv_lhs => rw [hunion]
          exact Finset.sum_union hdisj
        have hle_split :
            (∑ j ∈ Finset.univ.filter (· ≤ i), f i j) =
              (∑ j ∈ Finset.univ.filter (· < i), f i j) + f i i := by
          have hins : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              le_iff_lt_or_eq, or_comm]
          rw [hins, Finset.sum_insert, add_comm]
          simp
        rw [hlt_le, hle_split, add_assoc]
      simp_rw [hdecomp, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f i j) =
          ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (j < ·), f j i := by
      calc ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), f i j
          = ∑ i : Fin N, ∑ j : Fin N, if j < i then f i j else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_filter]
        _ = ∑ j : Fin N, ∑ i : Fin N, if j < i then f j i else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · exact hf i j
            · rfl
        _ = ∑ j : Fin N, ∑ i ∈ Finset.univ.filter (j < ·), f j i := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Finset.sum_filter]
    have hdiag : ∑ i : Fin N, f i i = 0 := Finset.sum_eq_zero fun i _ ↦ hf0 i
    rw [hsplit, hswap, hdiag, add_zero, two_mul]
  let g (i j : Fin N) : ℝ := if i = j then 0 else c (n i) (n j)
  have hg_symm (i j : Fin N) : g i j = g j i := by
    dsimp only [g]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte, Ne.symm h]
      exact hc (n i) (n j)
  have hg_diag (i : Fin N) : g i i = 0 := ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl)
  let gσ (i j : Fin N) : ℝ := if i = j then 0 else c (n (σ i)) (n (σ j))
  have hgσ_symm (i j : Fin N) : gσ i j = gσ j i := by
    dsimp only [gσ]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, ↓reduceIte, Ne.symm h]
      exact hc (n (σ i)) (n (σ j))
  have hgσ_diag (i : Fin N) : gσ i i = 0 := ite_eq_left_iff.mpr fun h' ↦ False.elim (h' rfl)
  have h1 := hpair gσ hgσ_symm hgσ_diag
  have h2 := hpair g hg_symm hg_diag
  have hlhs1 :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), c (n (σ i)) (n (σ j))) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), gσ i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    dsimp only [gσ]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj.2.ne h)]
  have hlhs2 :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), c (n i) (n j)) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), g i j := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    dsimp only [g]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hj.2.ne h)]
  have htot : (∑ i : Fin N, ∑ j : Fin N, gσ i j) = ∑ i : Fin N, ∑ j : Fin N, g i j := by
    have hrow (i : Fin N) : (∑ j : Fin N, gσ i j) = ∑ j : Fin N, g (σ i) j := by
      have hterm (j : Fin N) : gσ i j = g (σ i) (σ j) := by
        dsimp only [gσ, g]
        by_cases h : i = j
        · subst h; simp
        · rw [ite_eq_right_iff.mpr (fun h' ↦ False.elim (h h')),
            ite_eq_right_iff.mpr (fun h' ↦ False.elim (h (σ.injective h')))]
      simp_rw [hterm]
      exact Equiv.sum_comp σ fun j ↦ g (σ i) j
    have hcol := Equiv.sum_comp σ fun i ↦ ∑ j : Fin N, g i j
    calc ∑ i : Fin N, ∑ j : Fin N, gσ i j
        = ∑ i : Fin N, ∑ j : Fin N, g (σ i) j := Finset.sum_congr rfl fun i _ ↦ hrow i
      _ = ∑ i : Fin N, ∑ j : Fin N, g i j := hcol
  simp only [Function.comp_apply]
  linarith [hlhs1, hlhs2, h1, h2, htot]

/-- `hubbardPotential N U` is invariant under all particle permutations `σ : Equiv.Perm (Fin N)`. -/
theorem hubbardPotential_perm_invariant (N : ℕ) (U : ℝ) (σ : Equiv.Perm (Fin N)) (n : Fin N → ℤ) :
    hubbardPotential N U (n ∘ σ) = hubbardPotential N U n :=
  distinctPairPotential_perm_invariant (fun x y ↦ by by_cases h : x = y <;> simp [h, eq_comm]) σ n

end PairwiseAndHubbardPotentials

/-! ### 2. Permutation Representation and Bosonic / Fermionic Subspaces -/

section IdenticalParticles

private def permConfigEquiv (N : ℕ) (σ : Equiv.Perm (Fin N)) : (Fin N → ℤ) ≃ (Fin N → ℤ) where
  toFun n := n ∘ σ.symm
  invFun n := n ∘ σ
  left_inv n := by ext i; simp
  right_inv n := by ext i; simp

@[simp]
private lemma permConfigEquiv_apply (N : ℕ) (σ : Equiv.Perm (Fin N)) (n : Fin N → ℤ) :
    permConfigEquiv N σ n = n ∘ σ.symm := (rfl)

@[simp]
private lemma permConfigEquiv_symm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (permConfigEquiv N σ).symm = permConfigEquiv N σ⁻¹ := by
  ext n i; rfl

/-- Unitary coordinate-permutation representation `U_σ` on `ℓ²(Fin N → ℤ)` induced by
`σ : Equiv.Perm (Fin N)`: `(manyBodyPerm N σ ψ) n = ψ (n ∘ σ.symm)`. -/
def manyBodyPerm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 :=
  { toLinearEquiv :=
      { toFun := lpShiftEquiv (permConfigEquiv N σ)
        invFun := lpShiftEquiv (permConfigEquiv N σ).symm
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun ψ ↦
          congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦
            T ψ) (lpShiftEquiv_symm_comp (permConfigEquiv N σ))
        right_inv := fun ψ ↦
          congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦
            T ψ) (lpShiftEquiv_comp_symm (permConfigEquiv N σ)) }
    norm_map' := norm_lpShiftEquiv_apply (permConfigEquiv N σ) }

/-- Pointwise coordinate formula `(manyBodyPerm N σ ψ) n = ψ (n ∘ σ.symm)`. -/
@[simp]
theorem manyBodyPerm_apply (N : ℕ) (σ : Equiv.Perm (Fin N))
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (n : Fin N → ℤ) :
    manyBodyPerm N σ ψ n = ψ (n ∘ σ.symm) := by
  change lpShiftEquiv (permConfigEquiv N σ) ψ n = ψ (n ∘ σ.symm)
  rw [lpShiftEquiv_apply, permConfigEquiv_apply]

/-- The identity permutation acts trivially on `ℓ²(Fin N → ℤ)`. -/
@[simp]
theorem manyBodyPerm_one (N : ℕ) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N 1 ψ = ψ := by
  refine lp.ext <| funext fun n ↦ ?_
  rw [manyBodyPerm_apply]
  rfl

/-- Contravariant group multiplication law:
`manyBodyPerm N (σ * τ) ψ = manyBodyPerm N τ (manyBodyPerm N σ ψ)`. -/
@[simp]
theorem manyBodyPerm_mul (N : ℕ) (σ τ : Equiv.Perm (Fin N))
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N (σ * τ) ψ = manyBodyPerm N τ (manyBodyPerm N σ ψ) := by
  refine lp.ext <| funext fun n ↦ ?_
  rw [manyBodyPerm_apply, manyBodyPerm_apply, manyBodyPerm_apply]
  rfl

/-- Inverse law `(manyBodyPerm N σ).symm = manyBodyPerm N σ⁻¹`. -/
@[simp]
theorem manyBodyPerm_symm (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    (manyBodyPerm N σ).symm = manyBodyPerm N σ⁻¹ := by
  refine LinearIsometryEquiv.ext fun ψ ↦ lp.ext <| funext fun n ↦ ?_
  rfl

/-- Action of `manyBodyPerm N σ` on a configuration ket `|n⟩`. -/
theorem manyBodyPerm_lpKet (N : ℕ) (σ : Equiv.Perm (Fin N)) (n : Fin N → ℤ) :
    manyBodyPerm N σ (lpKet (Fin N → ℤ) n) = lpKet (Fin N → ℤ) (n ∘ σ) := by
  classical
  refine lp.ext <| funext fun m ↦ ?_
  simp only [manyBodyPerm_apply, lpKet_apply]
  have heq : (m ∘ σ.symm = n) ↔ (m = n ∘ σ) := by
    constructor <;> intro h
    · ext i; have := congrFun h (σ i); simpa [Function.comp_apply] using this
    · ext i; have := congrFun h (σ.symm i); simpa [Function.comp_apply] using this
  simp [heq]

/-- Closed bosonic (symmetric) subspace of `ℓ²(Fin N → ℤ)`: wavefunctions invariant under all
particle permutations `Equiv.Perm (Fin N)` (`main.tex` line 616). -/
def bosonicSubspace (N : ℕ) : Submodule ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) where
  carrier := {ψ | ∀ σ : Equiv.Perm (Fin N), manyBodyPerm N σ ψ = ψ}
  zero_mem' := fun σ ↦ map_zero (manyBodyPerm N σ)
  add_mem' := fun hu hv σ ↦ by rw [map_add, hu σ, hv σ]
  smul_mem' := fun c u hu σ ↦ by rw [map_smul, hu σ]

/-- Membership criterion for `bosonicSubspace N`. -/
@[simp]
theorem mem_bosonicSubspace_iff {N : ℕ} {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} :
    ψ ∈ bosonicSubspace N ↔ ∀ σ : Equiv.Perm (Fin N), manyBodyPerm N σ ψ = ψ := Iff.rfl

/-- `bosonicSubspace N` is topologically closed in `ℓ²(Fin N → ℤ)`. -/
theorem isClosed_bosonicSubspace (N : ℕ) :
    IsClosed (bosonicSubspace N : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) := by
  have heq :
      (bosonicSubspace N : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) =
        ⋂ σ : Equiv.Perm (Fin N), {ψ | manyBodyPerm N σ ψ = ψ} := by
    ext ψ; simp
  rw [heq]
  exact isClosed_iInter fun σ ↦ isClosed_eq (manyBodyPerm N σ).continuous continuous_id

/-- Closed fermionic (antisymmetric) subspace of `ℓ²(Fin N → ℤ)`: wavefunctions transforming with
character `Equiv.Perm.sign σ` under every permutation `σ : Equiv.Perm (Fin N)` (`main.tex` line
616). -/
def fermionicSubspace (N : ℕ) : Submodule ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) where
  carrier := {ψ | ∀ σ : Equiv.Perm (Fin N), manyBodyPerm N σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ}
  zero_mem' := fun σ ↦ by rw [map_zero, smul_zero]
  add_mem' := fun hu hv σ ↦ by rw [map_add, hu σ, hv σ, smul_add]
  smul_mem' := fun c u hu σ ↦ by rw [map_smul, hu σ, smul_comm]

/-- Membership criterion for `fermionicSubspace N`. -/
@[simp]
theorem mem_fermionicSubspace_iff {N : ℕ} {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} :
    ψ ∈ fermionicSubspace N ↔
      ∀ σ : Equiv.Perm (Fin N), manyBodyPerm N σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ := Iff.rfl

/-- `fermionicSubspace N` is topologically closed in `ℓ²(Fin N → ℤ)`. -/
theorem isClosed_fermionicSubspace (N : ℕ) :
    IsClosed (fermionicSubspace N : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) := by
  have heq :
      (fermionicSubspace N : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) =
        ⋂ σ : Equiv.Perm (Fin N),
          {ψ | manyBodyPerm N σ ψ = ((Equiv.Perm.sign σ : ℤ) : ℂ) • ψ} := by
    ext ψ; simp
  rw [heq]
  exact isClosed_iInter fun σ ↦
    isClosed_eq (manyBodyPerm N σ).continuous (continuous_const_smul _)

private lemma manyBodyPerm_comp_manyBodyDeriv (N : ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N σ (manyBodyDeriv N i ψ) =
      manyBodyDeriv N (σ.symm i) (manyBodyPerm N σ ψ) := by
  refine lp.ext <| funext fun n ↦ ?_
  simp only [manyBodyPerm_apply, manyBodyDeriv_apply]
  congr 2
  have hup : Function.update (n ∘ σ.symm) i ((n ∘ σ.symm) i + 1) =
      (Function.update n (σ.symm i) (n (σ.symm i) + 1)) ∘ σ.symm := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp only [Function.update_self, Function.comp_apply]
    · have hne : σ.symm j ≠ σ.symm i := fun h ↦ hij (σ.symm.injective h)
      simp [Function.update_of_ne hij, Function.update_of_ne hne, Function.comp_apply]
  rw [hup]

private lemma manyBodyPerm_comp_adjoint_manyBodyDeriv (N : ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N)
    (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N σ (ContinuousLinearMap.adjoint (manyBodyDeriv N i) ψ) =
      ContinuousLinearMap.adjoint (manyBodyDeriv N (σ.symm i)) (manyBodyPerm N σ ψ) := by
  refine lp.ext <| funext fun n ↦ ?_
  simp only [manyBodyPerm_apply, adjoint_manyBodyDeriv_apply]
  congr 2
  have hup : Function.update (n ∘ σ.symm) i ((n ∘ σ.symm) i - 1) =
      (Function.update n (σ.symm i) (n (σ.symm i) - 1)) ∘ σ.symm := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp only [Function.update_self, Function.comp_apply]
    · have hne : σ.symm j ≠ σ.symm i := fun h ↦ hij (σ.symm.injective h)
      simp [Function.update_of_ne hij, Function.update_of_ne hne, Function.comp_apply]
  rw [hup]

private lemma manyBodyPerm_comp_manyBodyDeriv_pow (N : ℕ) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    ∀ (m : ℕ) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
      manyBodyPerm N σ (((manyBodyDeriv N i) ^ m) ψ) =
        ((manyBodyDeriv N (σ.symm i)) ^ m) (manyBodyPerm N σ ψ)
  | 0, ψ => by simp
  | m + 1, ψ => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        manyBodyPerm_comp_manyBodyDeriv, manyBodyPerm_comp_manyBodyDeriv_pow N σ i m ψ,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']

private lemma manyBodyPerm_comp_adjoint_manyBodyDeriv_pow (N : ℕ) (σ : Equiv.Perm (Fin N))
    (i : Fin N) :
    ∀ (m : ℕ) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2),
      manyBodyPerm N σ (((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ m) ψ) =
        ((ContinuousLinearMap.adjoint (manyBodyDeriv N (σ.symm i))) ^ m) (manyBodyPerm N σ ψ)
  | 0, ψ => by simp
  | m + 1, ψ => by
      rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        manyBodyPerm_comp_adjoint_manyBodyDeriv,
        manyBodyPerm_comp_adjoint_manyBodyDeriv_pow N σ i m ψ,
        ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← pow_succ']

private lemma manyBodyPerm_comp_manyBodyHoppingWeight (N : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    (σ : Equiv.Perm (Fin N)) (i : Fin N) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N σ (manyBodyHoppingWeight N (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) i ψ) =
      manyBodyHoppingWeight N (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (σ.symm i)
        (manyBodyPerm N σ ψ) := by
  refine lp.ext <| funext fun n ↦ ?_
  simp only [manyBodyPerm_apply, manyBodyHoppingWeight_apply, Function.comp_apply]

/-- A particle-independent hopping profile `fun _ ↦ f_sym` makes `manyBodyKinetic` commute with
every permutation unitary `manyBodyPerm N σ`. -/
theorem manyBodyPerm_comp_manyBodyKinetic (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    (σ : Equiv.Perm (Fin N)) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    manyBodyPerm N σ
        (manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) ψ) =
      manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (manyBodyPerm N σ ψ) := by
  rw [manyBodyKinetic_def, sum_apply, map_sum, sum_apply]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (Equiv.sum_comp σ.symm fun i ↦
    ((ContinuousLinearMap.adjoint (manyBodyDeriv N i)) ^ α).comp
      ((manyBodyHoppingWeight N (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) i).comp
        ((manyBodyDeriv N i) ^ α)) (manyBodyPerm N σ ψ))
  simp only [ContinuousLinearMap.comp_apply]
  rw [manyBodyPerm_comp_adjoint_manyBodyDeriv_pow, manyBodyPerm_comp_manyBodyHoppingWeight,
    manyBodyPerm_comp_manyBodyDeriv_pow]

/-- Exact unitary conjugation invariance of the unbounded Hamiltonian `H` when `f` is particle-
independent and `V` is permutation-invariant (`∀ σ n, V (n ∘ σ) = V n`):
`LinearPMap.unitaryConj (manyBodyPerm N σ) H = H`. -/
theorem manyBodyHamiltonian_unitaryConj_manyBodyPerm (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (σ : Equiv.Perm (Fin N)) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    LinearPMap.unitaryConj (manyBodyPerm N σ) H = H := by
  intro H
  have hmem_iff (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
      ψ ∈ (LinearPMap.unitaryConj (manyBodyPerm N σ) H).domain ↔ ψ ∈ H.domain := by
    rw [LinearPMap.mem_unitaryConj_domain_iff]
    change (manyBodyPerm N σ).symm ψ ∈ (lpRealDiag V).domain ↔ ψ ∈ (lpRealDiag V).domain
    rw [mem_lpRealDiag_domain_iff, mem_lpRealDiag_domain_iff]
    have hfun : (fun n ↦ (V n : ℂ) * ((manyBodyPerm N σ).symm ψ) n) =
        fun n ↦ ((V (n ∘ σ) : ℂ) * ψ (n ∘ σ)) := by
      ext n
      rw [hV_perm σ n, manyBodyPerm_symm, manyBodyPerm_apply]
      rfl
    rw [hfun]
    have heqv : (fun n : Fin N → ℤ ↦ (V (n ∘ σ) : ℂ) * ψ (n ∘ σ)) =
        (fun m : Fin N → ℤ ↦ (V m : ℂ) * ψ m) ∘ (permConfigEquiv N σ).symm := rfl
    rw [heqv, memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal),
      memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact (permConfigEquiv N σ).symm.summable_iff (f := fun m : Fin N → ℤ ↦
      ‖(V m : ℂ) * ψ m‖ ^ (2 : ℝ≥0∞).toReal)
  have hdom : (LinearPMap.unitaryConj (manyBodyPerm N σ) H).domain = H.domain :=
    SetLike.ext hmem_iff
  refine LinearPMap.ext hdom fun x hx hx' ↦ ?_
  rw [LinearPMap.unitaryConj_apply]
  refine lp.ext <| funext fun n ↦ ?_
  change (manyBodyPerm N σ
    (manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
      ((manyBodyPerm N σ).symm x) +
      lpRealDiag V ⟨((manyBodyPerm N σ).symm x), _⟩)) n =
    (manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) x +
      lpRealDiag V ⟨x, hx'⟩) n
  rw [map_add, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply,
    manyBodyPerm_comp_manyBodyKinetic, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  simp only [manyBodyPerm_apply, lpRealDiag_apply, manyBodyPerm_symm, Function.comp_def]
  have hinv_n : (fun k : Fin N ↦ n (σ.symm (σ⁻¹.symm k))) = n := by
    ext k
    change n (σ.symm (σ k)) = n k
    rw [Equiv.symm_apply_apply]
  have hV_eq : V (fun k : Fin N ↦ n (σ.symm k)) = V n := by
    simpa [Function.comp_def] using (hV_perm σ (fun k ↦ n (σ.symm k))).symm
  rw [hinv_n, hV_eq]

private theorem pvm_proj_conj_manyBodyPerm (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (σ : Equiv.Perm (Fin N)) (B : Set ℝ) (hB : MeasurableSet B) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    (H.realSpectralPVM hH).proj B hB =
      (manyBodyPerm N σ).conjStarAlgEquiv ((H.realSpectralPVM hH).proj B hB) := by
  intro H hH
  have hconj := manyBodyHamiltonian_unitaryConj_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ
  have hpvm :
      (LinearPMap.unitaryConj (manyBodyPerm N σ) H).realSpectralPVM
          (LinearPMap.isSelfAdjoint_unitaryConj hH) =
        H.realSpectralPVM hH := by
    exact (show ∀ (P : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
        (hP : IsSelfAdjoint P), P = H →
        P.realSpectralPVM hP = H.realSpectralPVM hH by
      rintro _ _ rfl; rfl) _ _ hconj
  have hunit := LinearPMap.realSpectralPVM_unitaryConj (manyBodyPerm N σ) hH
  rw [hpvm] at hunit
  have hproj := congrArg (fun P : TauCeti.ProjValMeasure ℝ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) ↦
    P.proj B hB) hunit
  simpa only [TauCeti.ProjValMeasure.unitaryConj_proj] using hproj

/-- `lowEnergyProj` commutes with every particle permutation `manyBodyPerm N σ` when `f` is
particle-independent and `V` is permutation-invariant. -/
theorem lowEnergyProj_comm_manyBodyPerm (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (σ : Equiv.Perm (Fin N)) (ℰ : ℝ) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    manyBodyPerm N σ (lowEnergyProj H hH ℰ ψ) =
      lowEnergyProj H hH ℰ (manyBodyPerm N σ ψ) := by
  intro H hH
  have hproj := pvm_proj_conj_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ (Set.Iic ℰ)
    measurableSet_Iic
  have happ := congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ T (manyBodyPerm N σ ψ)) hproj
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply] at happ
  simpa only [lowEnergyProj_def] using happ.symm

/-- `timeEvolution` commutes with every particle permutation `manyBodyPerm N σ` when `f` is
particle-independent and `V` is permutation-invariant. -/
theorem timeEvolution_comm_manyBodyPerm (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) (ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    manyBodyPerm N σ (timeEvolution H hH t ψ) =
      timeEvolution H hH t (manyBodyPerm N σ ψ) := by
  intro H hH
  have hconj := manyBodyHamiltonian_unitaryConj_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ
  have hpvm :
      (LinearPMap.unitaryConj (manyBodyPerm N σ) H).realSpectralPVM
          (LinearPMap.isSelfAdjoint_unitaryConj hH) =
        H.realSpectralPVM hH := by
    exact (show ∀ (P : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
        (hP : IsSelfAdjoint P), P = H →
        P.realSpectralPVM hP = H.realSpectralPVM hH by
      rintro _ _ rfl; rfl) _ _ hconj
  have hunit := LinearPMap.realSpectralPVM_unitaryConj (manyBodyPerm N σ) hH
  rw [hpvm] at hunit
  have hint := congrArg (fun P : TauCeti.ProjValMeasure ℝ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) ↦
    P.integral (TauCeti.ProjValMeasure.expISymbol (-t))) hunit
  rw [TauCeti.ProjValMeasure.integral_unitaryConj] at hint
  have happ := congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ T (manyBodyPerm N σ ψ)) hint
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply] at happ
  rw [timeEvolution_def, timeEvolution_def, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  exact happ.symm

/-- `lowEnergyProj` preserves the bosonic subspace `bosonicSubspace N` for permutation-invariant
Hamiltonians (`main.tex` lines 615–616). -/
theorem lowEnergyProj_mem_bosonicSubspace (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (ℰ : ℝ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ bosonicSubspace N) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    lowEnergyProj H hH ℰ ψ ∈ bosonicSubspace N := by
  intro H hH σ
  rw [lowEnergyProj_comm_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ ℰ ψ,
    mem_bosonicSubspace_iff.mp hψ σ]

/-- `lowEnergyProj` preserves the fermionic subspace `fermionicSubspace N` for permutation-
invariant Hamiltonians (`main.tex` lines 615–616). -/
theorem lowEnergyProj_mem_fermionicSubspace (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (ℰ : ℝ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ fermionicSubspace N) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    lowEnergyProj H hH ℰ ψ ∈ fermionicSubspace N := by
  intro H hH σ
  rw [lowEnergyProj_comm_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ ℰ ψ,
    mem_fermionicSubspace_iff.mp hψ σ, map_smul]

/-- `timeEvolution` preserves `bosonicSubspace N` for permutation-invariant Hamiltonians. -/
theorem timeEvolution_mem_bosonicSubspace (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (t : ℝ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ bosonicSubspace N) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    timeEvolution H hH t ψ ∈ bosonicSubspace N := by
  intro H hH σ
  rw [timeEvolution_comm_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ t ψ,
    mem_bosonicSubspace_iff.mp hψ σ]

/-- `timeEvolution` preserves `fermionicSubspace N` for permutation-invariant Hamiltonians. -/
theorem timeEvolution_mem_fermionicSubspace (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {V : (Fin N → ℤ) → ℝ} (hV_perm : ∀ (σ : Equiv.Perm (Fin N)) n, V (n ∘ σ) = V n)
    (t : ℝ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ fermionicSubspace N) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) V
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) V
    timeEvolution H hH t ψ ∈ fermionicSubspace N := by
  intro H hH σ
  rw [timeEvolution_comm_manyBodyPerm N α f_sym ha hfa hfb hV_perm σ t ψ,
    mem_fermionicSubspace_iff.mp hψ σ, map_smul]

end IdenticalParticles

/-! ### 3. Bose-Hubbard, Spinless Fermi-Hubbard (All `U`), and Fermi-Surface Limit -/

section HubbardAndFermiSurface

/-- **Repulsive Bose-Hubbard typical velocity bound** (`main.tex` line 616 repaired for `U ≥ 0`):
for `0 < N`, `1 ≤ α`, `0 < a ≤ f_sym k ≤ b`, repulsive Hubbard coupling `0 ≤ U`, and any bosonic
state `ψ ∈ bosonicSubspace N`, both `ℙ_ℰ ψ` and `e^{-i H t} ℙ_ℰ ψ` remain in `bosonicSubspace N`,
and the sharp typical velocity bound holds. -/
theorem boseHubbard_typical_velocity_bound {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f_sym : ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {U : ℝ} (hU : 0 ≤ U) {ℰ : ℝ} (hℰ : 0 ≤ ℰ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ bosonicSubspace N) (t : ℝ) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa) (fun _ ↦ hfb)
      (hubbardPotential N U)
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa)
      (fun _ ↦ hfb) (hubbardPotential N U)
    lowEnergyProj H hH ℰ ψ ∈ bosonicSubspace N ∧
      timeEvolution H hH t (lowEnergyProj H hH ℰ ψ) ∈ bosonicSubspace N ∧
      manyBodyTypicalVelocity N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa) (fun _ ↦ hfb)
          (timeEvolution H hH t (lowEnergyProj H hH ℰ ψ)) ≤
        2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ ψ‖ ^ 2 := by
  have hlow := lowEnergyProj_mem_bosonicSubspace N α f_sym ha.le hfa hfb
    (hubbardPotential_perm_invariant N U) ℰ hψ
  have hev := timeEvolution_mem_bosonicSubspace N α f_sym ha.le hfa hfb
    (hubbardPotential_perm_invariant N U) t hlow
  exact ⟨hlow, hev, manyBody_typical_velocity_bound_sharp hN hα (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
    (fun _ ↦ hfb) (hubbardPotential_nonneg hU) hℰ ψ t⟩

/-- **Pauli exclusion on `fermionicSubspace N`**: any antisymmetric wavefunction vanishes at every
configuration `n : Fin N → ℤ` with two equal coordinates `n i = n j` (`i ≠ j`). -/
theorem fermionic_apply_eq_zero_of_eq {N : ℕ} {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ fermionicSubspace N) {n : Fin N → ℤ} {i j : Fin N} (hij : i ≠ j)
    (hni : n i = n j) : ψ n = 0 := by
  have hfix : n ∘ (Equiv.swap i j).symm = n := by
    ext k
    simp only [Equiv.symm_swap, Function.comp_apply]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, hni]
    · by_cases hkj : k = j
      · subst hkj; rw [Equiv.swap_apply_right, hni]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hswap := congrArg (fun u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ u n)
    (mem_fermionicSubspace_iff.mp hψ (Equiv.swap i j))
  rw [manyBodyPerm_apply, hfix, Equiv.Perm.sign_swap hij, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, neg_smul, one_smul, lp.coeFn_neg, Pi.neg_apply] at hswap
  have h2 : (2 : ℂ) * ψ n = 0 := by
    calc (2 : ℂ) * ψ n = ψ n - (-ψ n) := by ring
      _ = ψ n - ψ n := by rw [← hswap]
      _ = 0 := sub_self _
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Pauli exclusion annihilation of the spinless Hubbard potential**: for **every** coupling
`U : ℝ` (repulsive `U ≥ 0` or attractive `U < 0`) and every `ψ ∈ fermionicSubspace N`,
`hubbardPotential N U n * ψ n = 0` for all `n : Fin N → ℤ`, so `lpRealDiag (hubbardPotential N U)`
vanishes identically on `fermionicSubspace N`. -/
theorem fermionic_hubbardPotential_eq_zero {N : ℕ} (U : ℝ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ fermionicSubspace N) :
    ∃ hmem : ψ ∈ (lpRealDiag (hubbardPotential N U)).domain,
      lpRealDiag (hubbardPotential N U) ⟨ψ, hmem⟩ = 0 := by
  have hzero (n : Fin N → ℤ) : (hubbardPotential N U n : ℂ) * ψ n = 0 := by
    rw [hubbardPotential_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    split_ifs with hni
    · rw [fermionic_apply_eq_zero_of_eq hψ hj.2.ne hni, mul_zero]
    · simp
  have hmem : ψ ∈ (lpRealDiag (hubbardPotential N U)).domain := by
    rw [mem_lpRealDiag_domain_iff]
    refine (zero_memℓp (α := Fin N → ℤ) (E := fun _ ↦ ℂ) (p := 2)).mono' fun n ↦ ?_
    rw [hzero n, norm_zero, Pi.zero_apply, norm_zero]
  refine ⟨hmem, lp.ext <| funext fun n ↦ ?_⟩
  rw [lpRealDiag_apply, hzero n, lp.coeFn_zero, Pi.zero_apply]

private lemma fermionic_free_resolvent_mem (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    {z : ℂ} (hz : z.im ≠ 0) {v : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hv : v ∈ fermionicSubspace N) :
    (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0)).resolvent z v ∈ fermionicSubspace N := by
  let H₀ := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (fun _ ↦ 0)
  have hH₀ := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
    (fun _ ↦ hfb) (fun _ ↦ 0)
  intro σ
  rw [LinearPMap.resolvent_eq_integral_realSpectralPVM hH₀ hz]
  have hpvm :
      (LinearPMap.unitaryConj (manyBodyPerm N σ) H₀).realSpectralPVM
          (LinearPMap.isSelfAdjoint_unitaryConj hH₀) =
        H₀.realSpectralPVM hH₀ :=
    (show ∀ (P : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : Fin N → ℤ ↦ ℂ) 2)
        (hP : IsSelfAdjoint P), P = H₀ → P.realSpectralPVM hP = H₀.realSpectralPVM hH₀ by
      rintro _ _ rfl; rfl) _ _
      (manyBodyHamiltonian_unitaryConj_manyBodyPerm N α f_sym ha hfa hfb (fun _ _ ↦ rfl) σ)
  have hunit := LinearPMap.realSpectralPVM_unitaryConj (manyBodyPerm N σ) hH₀
  rw [hpvm] at hunit
  have hint := congrArg (fun P : TauCeti.ProjValMeasure ℝ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) ↦
    P.integral (TauCeti.ProjValMeasure.resolventSymbol z hz)) hunit
  rw [TauCeti.ProjValMeasure.integral_unitaryConj] at hint
  have happ := congrArg (fun T : lp (fun _ : Fin N → ℤ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin N → ℤ ↦ ℂ) 2 ↦ T (manyBodyPerm N σ v)) hint
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply] at happ
  rw [← happ, mem_fermionicSubspace_iff.mp hv σ, map_smul]

private lemma fermiHubbard_resolvent_eq_free (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b) (U : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ fermionicSubspace N) :
    (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (hubbardPotential N U)).resolvent z ψ =
      (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0)).resolvent z ψ := by
  let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
    (hubbardPotential N U)
  let H₀ := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (fun _ ↦ 0)
  have hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
    (fun _ ↦ hfb) (hubbardPotential N U)
  have hH₀ := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
    (fun _ ↦ hfb) (fun _ ↦ 0)
  have hzH : z ∈ H.resolventSet := hH.mem_resolventSet_of_im_ne_zero hz
  have hzH₀ : z ∈ H₀.resolventSet := hH₀.mem_resolventSet_of_im_ne_zero hz
  have hmem_res := fermionic_free_resolvent_mem N α f_sym ha hfa hfb hz hψ
  have hmem_H₀ := LinearPMap.resolvent_mem_domain hzH₀ ψ
  obtain ⟨hmem_U, hU_zero⟩ := fermionic_hubbardPotential_eq_zero U hmem_res
  have hmem_H : H₀.resolvent z ψ ∈ H.domain := hmem_U
  have hH_eq : H ⟨H₀.resolvent z ψ, hmem_H⟩ = H₀ ⟨H₀.resolvent z ψ, hmem_H₀⟩ := by
    refine lp.ext <| funext fun n ↦ ?_
    change (manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (H₀.resolvent z ψ) +
        lpRealDiag (hubbardPotential N U) ⟨H₀.resolvent z ψ, hmem_U⟩) n =
      (manyBodyKinetic N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb) (H₀.resolvent z ψ) +
        lpRealDiag (fun _ ↦ 0) ⟨H₀.resolvent z ψ, hmem_H₀⟩) n
    rw [hU_zero, lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, lp.coeFn_zero,
      Pi.zero_apply, lpRealDiag_apply, Complex.ofReal_zero, zero_mul]
  have hid := LinearPMap.resolvent_smul_sub_apply hzH ⟨H₀.resolvent z ψ, hmem_H⟩
  rw [hH_eq, LinearPMap.smul_sub_apply_resolvent hzH₀ ψ] at hid
  exact hid

private lemma fermiHubbard_integral_eq_free (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b) (U : ℝ)
    (g : TauCeti.BoundedBorelFunction ℝ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ fermionicSubspace N) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
      (hubbardPotential N U)
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) (hubbardPotential N U)
    let H₀ := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
      (fun _ ↦ 0)
    let hH₀ := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
      (fun _ ↦ hfb) (fun _ ↦ 0)
    (H.realSpectralPVM hH).integral g ψ = (H₀.realSpectralPVM hH₀).integral g ψ := by
  intro H hH H₀ hH₀
  let K := fermionicSubspace N
  have hK_closed : IsClosed (K : Set (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) :=
    isClosed_fermionicSubspace N
  let S1 := Metric.sphere (0 : ℂ) 1
  let cayleySph : ℝ → S1 := fun t ↦
    ⟨LinearPMap.cayleyMap t, mem_sphere_zero_iff_norm.2 (LinearPMap.norm_cayleyMap t)⟩
  have hcs : Continuous cayleySph := LinearPMap.continuous_cayleyMap.subtype_mk _
  let Pc : TauCeti.ProjValMeasure S1 (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :=
    (H.realSpectralPVM hH).map cayleySph hcs.measurable
  let P₀c : TauCeti.ProjValMeasure S1 (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :=
    (H₀.realSpectralPVM hH₀).map cayleySph hcs.measurable
  let negI_im : (-Complex.I).im ≠ 0 := by simp
  let I_im : (Complex.I).im ≠ 0 := by simp
  let rNegI := TauCeti.ProjValMeasure.resolventSymbol (-Complex.I) negI_im
  let rPosI := TauCeti.ProjValMeasure.resolventSymbol Complex.I I_im
  have hstar_rNegI : star rNegI = rPosI := by
    ext t
    simp only [TauCeti.BoundedBorelFunction.star_apply, rNegI, rPosI,
      TauCeti.ProjValMeasure.resolventSymbol_apply, RCLike.star_def, map_inv₀, map_sub,
      map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
  have hr_eq (z : ℂ) (hz : z.im ≠ 0) (v : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) (hv : v ∈ K) :
      (H.realSpectralPVM hH).integral (TauCeti.ProjValMeasure.resolventSymbol z hz) v =
        (H₀.realSpectralPVM hH₀).integral (TauCeti.ProjValMeasure.resolventSymbol z hz) v ∧
      (H₀.realSpectralPVM hH₀).integral (TauCeti.ProjValMeasure.resolventSymbol z hz) v ∈ K := by
    rw [← LinearPMap.resolvent_eq_integral_realSpectralPVM hH hz,
      ← LinearPMap.resolvent_eq_integral_realSpectralPVM hH₀ hz]
    exact ⟨fermiHubbard_resolvent_eq_free N α f_sym ha hfa hfb U hz hv,
      fermionic_free_resolvent_mem N α f_sym ha hfa hfb hz hv⟩
  let zId : C(S1, ℂ) := ⟨fun z : S1 ↦ (z : ℂ), continuous_subtype_val⟩
  have hcomp_zId :
      TauCeti.BoundedBorelFunction.compStarAlgHom' cayleySph hcs.measurable
          (TauCeti.BoundedBorelFunction.ofContinuousMap zId) =
        1 + (2 * Complex.I) • rNegI := by
    ext t
    simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply,
      TauCeti.BoundedBorelFunction.ofContinuousMap_apply,
      TauCeti.BoundedBorelFunction.add_apply, TauCeti.BoundedBorelFunction.one_apply,
      TauCeti.BoundedBorelFunction.smul_apply, rNegI, TauCeti.ProjValMeasure.resolventSymbol_apply,
      cayleySph]
    exact LinearPMap.cayleyMap_eq_one_add t
  have hcomp_star_zId :
      TauCeti.BoundedBorelFunction.compStarAlgHom' cayleySph hcs.measurable
          (TauCeti.BoundedBorelFunction.ofContinuousMap (star zId)) =
        1 - (2 * Complex.I) • rPosI := by
    rw [map_star, map_star, hcomp_zId, star_add, star_one, star_smul, hstar_rNegI]
    ext t
    simp only [TauCeti.BoundedBorelFunction.add_apply, TauCeti.BoundedBorelFunction.sub_apply,
      TauCeti.BoundedBorelFunction.one_apply, TauCeti.BoundedBorelFunction.smul_apply]
    simp [sub_eq_add_neg]
  let S : StarSubalgebra ℂ C(S1, ℂ) :=
    { carrier := {f : C(S1, ℂ) | ∀ v ∈ K,
        Pc.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v =
          P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v ∧
        Pc.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v =
          P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v ∧
        P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v ∈ K ∧
        P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v ∈ K}
      zero_mem' := fun v _ ↦ by simp [K.zero_mem]
      one_mem' := fun v hv ↦ by simp [hv]
      add_mem' := fun hf hg v hv ↦ by
        simp only [Set.mem_ofPred_eq, star_add, map_add, add_apply] at hf hg ⊢
        exact ⟨by rw [(hf v hv).1, (hg v hv).1],
          by rw [(hf v hv).2.1, (hg v hv).2.1],
          K.add_mem (hf v hv).2.2.1 (hg v hv).2.2.1,
          K.add_mem (hf v hv).2.2.2 (hg v hv).2.2.2⟩
      mul_mem' := fun hf hg v hv ↦ by
        simp only [Set.mem_ofPred_eq, star_mul, map_mul, mul_apply_eq_comp] at hf hg ⊢
        refine ⟨?_, ?_, (hf _ (hg v hv).2.2.1).2.2.1, (hg _ (hf v hv).2.2.2).2.2.2⟩
        · rw [(hg v hv).1, (hf _ (hg v hv).2.2.1).1]
        · rw [(hf v hv).2.1, (hg _ (hf v hv).2.2.2).2.1]
      algebraMap_mem' := fun c v hv ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, star_smul, star_one, map_smul, map_one,
          smul_apply, one_apply_eq_self]
        exact ⟨trivial, trivial, K.smul_mem c hv, K.smul_mem (star c) hv⟩
      star_mem' := fun hf v hv ↦ by
        simp only [Set.mem_ofPred_eq, star_star] at hf ⊢
        exact ⟨(hf v hv).2.1, (hf v hv).1, (hf v hv).2.2.2, (hf v hv).2.2.1⟩ }
  have hzId_mem : zId ∈ S := fun v hv ↦ by
    simp only [Pc, P₀c, TauCeti.ProjValMeasure.integral_map,
      hcomp_zId, hcomp_star_zId, map_add, map_sub, map_one, map_smul, add_apply, sub_apply,
      one_apply_eq_self, smul_apply]
    obtain ⟨h1, h1m⟩ := hr_eq (-Complex.I) negI_im v hv
    obtain ⟨h2, h2m⟩ := hr_eq Complex.I I_im v hv
    refine ⟨by rw [h1], by rw [h2], K.add_mem hv (K.smul_mem _ h1m),
      K.sub_mem hv (K.smul_mem _ h2m)⟩
  have hS_closed : _root_.IsClosed (S : Set C(S1, ℂ)) := by
    have heq :
        (S : Set C(S1, ℂ)) =
          ⋂ v ∈ K,
            ({f : C(S1, ℂ) |
              Pc.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v =
                P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v} ∩
            {f : C(S1, ℂ) |
              Pc.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v =
                P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v} ∩
            {f : C(S1, ℂ) |
              P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v ∈ K} ∩
            {f : C(S1, ℂ) |
              P₀c.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v ∈ K}) := by
      ext f
      simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred_eq, S]
      exact ⟨fun h v hv ↦ ⟨⟨⟨(h v hv).1, (h v hv).2.1⟩, (h v hv).2.2.1⟩, (h v hv).2.2.2⟩,
        fun h v hv ↦ ⟨(h v hv).1.1.1, (h v hv).1.1.2, (h v hv).1.2, (h v hv).2⟩⟩
    rw [heq]
    refine isClosed_biInter fun v _ ↦ ?_
    have hcont (Q : TauCeti.ProjValMeasure S1 (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) :
        Continuous fun f : C(S1, ℂ) ↦
          Q.integral (TauCeti.BoundedBorelFunction.ofContinuousMap f) v :=
      (ContinuousLinearMap.apply ℂ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2) v).continuous.comp
        (Q.continuous_integral.comp
          TauCeti.BoundedBorelFunction.isometry_ofContinuousMap.continuous)
    have hcont_star (Q : TauCeti.ProjValMeasure S1 (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) :
        Continuous fun f : C(S1, ℂ) ↦
          Q.integral (TauCeti.BoundedBorelFunction.ofContinuousMap (star f)) v :=
      (hcont Q).comp continuous_star
    refine (((isClosed_eq (hcont Pc) (hcont P₀c)).inter
      (isClosed_eq (hcont_star Pc) (hcont_star P₀c))).inter
      (hK_closed.preimage (hcont P₀c))).inter (hK_closed.preimage (hcont_star P₀c))
  have hS_top : S = ⊤ := SetLike.coe_injective <| by
    have hcl := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints S
      (fun z₁ z₂ hne ↦ ⟨zId, ⟨zId, hzId_mem, rfl⟩, fun heq ↦ hne (Subtype.ext heq)⟩)
    simpa [hS_closed.closure_eq] using congrArg SetLike.coe hcl
  have hpol_c (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
      Pc.polarizedComplexMeasure u ψ = P₀c.polarizedComplexMeasure u ψ := by
    refine MeasureTheory.VectorMeasure.ext_of_integral_eq_on_continuousMap fun f ↦ ?_
    simp_rw [← TauCeti.BoundedBorelFunction.ofContinuousMap_apply f]
    rw [Pc.integral_polarizedComplexMeasure_eq_inner_integral _ u ψ,
      P₀c.integral_polarizedComplexMeasure_eq_inner_integral _ u ψ]
    have hfS : f ∈ S := by rw [hS_top]; trivial
    exact congrArg (⟪u, ·⟫_ℂ) (hfS ψ hψ).1
  have hinv_meas : Measurable (fun z : S1 ↦ LinearPMap.cayleyInv (z : ℂ)) :=
    LinearPMap.measurable_cayleyInv.comp measurable_subtype_coe
  have hcomp_map (R : TauCeti.ProjValMeasure ℝ (lp (fun _ : Fin N → ℤ ↦ ℂ) 2)) :
      (R.map cayleySph hcs.measurable).map
          (fun z : S1 ↦ LinearPMap.cayleyInv (z : ℂ)) hinv_meas = R := by
    rw [TauCeti.ProjValMeasure.map_map]
    simpa only [show (fun z : S1 ↦ LinearPMap.cayleyInv (z : ℂ)) ∘ cayleySph = id from
      funext LinearPMap.cayleyInv_cayleyMap] using R.map_id
  have hproj (E : Set ℝ) (hE : MeasurableSet E) :
      (H.realSpectralPVM hH).proj E hE ψ = (H₀.realSpectralPVM hH₀).proj E hE ψ := by
    refine ext_inner_left ℂ fun u ↦ ?_
    have hE_pc :
        (H.realSpectralPVM hH).proj E hE ψ =
          Pc.proj ((fun z : S1 ↦ LinearPMap.cayleyInv (z : ℂ)) ⁻¹' E) (hinv_meas hE) ψ := by
      conv_lhs => rw [← hcomp_map (H.realSpectralPVM hH), TauCeti.ProjValMeasure.map_proj]
    have hE_p0c :
        (H₀.realSpectralPVM hH₀).proj E hE ψ =
          P₀c.proj ((fun z : S1 ↦ LinearPMap.cayleyInv (z : ℂ)) ⁻¹' E) (hinv_meas hE) ψ := by
      conv_lhs => rw [← hcomp_map (H₀.realSpectralPVM hH₀), TauCeti.ProjValMeasure.map_proj]
    rw [hE_pc, hE_p0c, ← Pc.polarizedComplexMeasure_apply _ _ _ (hinv_meas hE),
      ← P₀c.polarizedComplexMeasure_apply _ _ _ (hinv_meas hE), hpol_c u]
  have hpol (u : lp (fun _ : Fin N → ℤ ↦ ℂ) 2) :
      (H.realSpectralPVM hH).polarizedComplexMeasure u ψ =
        (H₀.realSpectralPVM hH₀).polarizedComplexMeasure u ψ := by
    ext E hE
    rw [TauCeti.ProjValMeasure.polarizedComplexMeasure_apply _ u ψ E hE,
      TauCeti.ProjValMeasure.polarizedComplexMeasure_apply _ u ψ E hE, hproj E hE]
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [← (H.realSpectralPVM hH).integral_polarizedComplexMeasure_eq_inner_integral g u ψ,
    ← (H₀.realSpectralPVM hH₀).integral_polarizedComplexMeasure_eq_inner_integral g u ψ, hpol u]

/-- For spinless fermions `ψ ∈ fermionicSubspace N`, `lowEnergyProj` of the Fermi-Hubbard
Hamiltonian agrees with the free (`U = 0`) low-energy projection for **arbitrary `U : ℝ`**. -/
theorem fermiHubbard_lowEnergyProj_eq_free (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b) (U : ℝ) (ℰ : ℝ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ fermionicSubspace N) :
    lowEnergyProj (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (hubbardPotential N U))
      (isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (hubbardPotential N U)) ℰ ψ =
    lowEnergyProj (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0))
      (isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0)) ℰ ψ := by
  rw [lowEnergyProj_def, lowEnergyProj_def, ← TauCeti.ProjValMeasure.integral_indicator,
    ← TauCeti.ProjValMeasure.integral_indicator]
  exact fermiHubbard_integral_eq_free N α f_sym ha hfa hfb U _ hψ

/-- For spinless fermions `ψ ∈ fermionicSubspace N`, `timeEvolution` under the Fermi-Hubbard
Hamiltonian agrees with free (`U = 0`) time evolution for **arbitrary `U : ℝ`**. -/
theorem fermiHubbard_timeEvolution_eq_free (N α : ℕ) (f_sym : ℤ → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b) (U : ℝ) (t : ℝ)
    {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2} (hψ : ψ ∈ fermionicSubspace N) :
    timeEvolution (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (hubbardPotential N U))
      (isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (hubbardPotential N U)) t ψ =
    timeEvolution (manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0))
      (isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha (fun _ ↦ hfa) (fun _ ↦ hfb)
        (fun _ ↦ 0)) t ψ := by
  rw [timeEvolution_def, timeEvolution_def, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply]
  exact fermiHubbard_integral_eq_free N α f_sym ha hfa hfb U _ hψ

/-- **Spinless Fermi-Hubbard typical velocity bound for ALL `U : ℝ`** (`main.tex` line 616):
because Pauli exclusion annihilates the on-site Hubbard term on `fermionicSubspace N`, `ℙ_ℰ ψ` and
`e^{-i H t} ℙ_ℰ ψ` stay in `fermionicSubspace N` and satisfy the sharp typical velocity bound for
**every** `U : ℝ` (both repulsive `U ≥ 0` and attractive `U < 0`!). -/
theorem fermiHubbard_typical_velocity_bound_any_U {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    (f_sym : ℤ → ℝ) {a b : ℝ} (ha : 0 < a) (hfa : ∀ k, a ≤ f_sym k) (hfb : ∀ k, f_sym k ≤ b)
    (U : ℝ) {ℰ : ℝ} (hℰ : 0 ≤ ℰ) {ψ : lp (fun _ : Fin N → ℤ ↦ ℂ) 2}
    (hψ : ψ ∈ fermionicSubspace N) (t : ℝ) :
    let H := manyBodyHamiltonian N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa) (fun _ ↦ hfb)
      (hubbardPotential N U)
    let hH := isSelfAdjoint_manyBodyHamiltonian N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa)
      (fun _ ↦ hfb) (hubbardPotential N U)
    lowEnergyProj H hH ℰ ψ ∈ fermionicSubspace N ∧
      timeEvolution H hH t (lowEnergyProj H hH ℰ ψ) ∈ fermionicSubspace N ∧
      manyBodyTypicalVelocity N α (fun _ ↦ f_sym) ha.le (fun _ ↦ hfa) (fun _ ↦ hfb)
          (timeEvolution H hH t (lowEnergyProj H hH ℰ ψ)) ≤
        2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
          (ℰ / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ))) * ‖lowEnergyProj H hH ℰ ψ‖ ^ 2 := by
  intro H hH
  have hlow_mem := lowEnergyProj_mem_fermionicSubspace N α f_sym ha.le hfa hfb
    (hubbardPotential_perm_invariant N U) ℰ hψ
  have hev_mem := timeEvolution_mem_fermionicSubspace N α f_sym ha.le hfa hfb
    (hubbardPotential_perm_invariant N U) t hlow_mem
  have hlow_eq := fermiHubbard_lowEnergyProj_eq_free N α f_sym ha.le hfa hfb U ℰ hψ
  have hev_eq := fermiHubbard_timeEvolution_eq_free N α f_sym ha.le hfa hfb U t hlow_mem
  have hbd := manyBody_typical_velocity_bound_sharp hN hα (fun _ ↦ f_sym) ha (fun _ ↦ hfa)
    (fun _ ↦ hfb) (fun _ ↦ le_rfl) hℰ ψ t
  refine ⟨hlow_mem, hev_mem, ?_⟩
  simpa only [← hlow_eq, ← hev_eq] using hbd

/-- **Fermi-surface zero-temperature velocity limit** (`main.tex` lines 618–621): when the
extensive energy satisfies `ℰ(T) = extensiveEnergy N (ε₀ + c * T)` with Fermi-surface ground-state
energy density `ε₀ > 0`, the typical velocity bound converges as `T → 0⁺` to the strictly positive
limit `2 α √b a^{(1-α)/(2α)} ε₀^{1 - 1/(2α)} > 0`. -/
theorem fermiSurface_typical_velocity_bound_limit {N α : ℕ} (hN : 0 < N) (hα : 1 ≤ α)
    {a b ε₀ c : ℝ} (ha : 0 < a) (hb : 0 < b) (hε₀ : 0 < ε₀) :
    let B : ℝ → ℝ := fun T ↦
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (extensiveEnergy N (ε₀ + c * T) / (N : ℝ)) ^ (1 - 1 / (2 * (α : ℝ)))
    let B₀ : ℝ :=
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        ε₀ ^ (1 - 1 / (2 * (α : ℝ)))
    0 < B₀ ∧ Tendsto B (𝓝[>] 0) (𝓝 B₀) := by
  intro B B₀
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  have hB₀_pos : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨hB₀_pos, ?_⟩
  have hsimp : B = fun T ↦
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))) *
        (ε₀ + c * T) ^ (1 - 1 / (2 * (α : ℝ))) := by
    ext T
    dsimp only [B]
    rw [extensiveEnergy_apply, mul_div_cancel_left₀ (ε₀ + c * T) hN_ne]
  rw [hsimp]
  have hlim_arg : Tendsto (fun T : ℝ ↦ ε₀ + c * T) (𝓝 0) (𝓝 ε₀) := by
    have ht := (tendsto_const_nhds (x := ε₀)).add
      ((tendsto_const_nhds (x := c)).mul (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)))
    simpa only [id_eq, mul_zero, add_zero] using ht
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 - 1 / (2 * (α : ℝ)))) ε₀ :=
    Real.continuousAt_rpow_const ε₀ (1 - 1 / (2 * (α : ℝ))) (Or.inl hε₀.ne')
  exact tendsto_nhdsWithin_of_tendsto_nhds
    ((tendsto_const_nhds (x :=
      2 * (α : ℝ) * Real.sqrt b * a ^ ((1 - (α : ℝ)) / (2 * (α : ℝ))))).mul
      (hcont.tendsto.comp hlim_arg))

end HubbardAndFermiSurface

end Papers.arxiv_2310_02856
end
