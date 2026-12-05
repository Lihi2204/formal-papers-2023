module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2312_15532.ReactionDiffusion
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Equilibrium Reversibility and Lie Bulk Intertwining for the Reaction-Diffusion Process

Formalizes Section 5.3.2 (`\eqref{reversibleMeasureRD}`, `\eqref{reversibilityConditionRD}`) and
the Lie algebraic Hamiltonian and bulk intertwining of Section 5.3.3 (`\eqref{cDualityRelation}`,
`\eqref{mDualityRelation}`) of Francesco Casini, Rouven Frassek, and Cristian Giardinà,
*Duality for the multispecies stirring process with open boundaries* (`arXiv:2312.15532v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.rdEquilibriumDensity`,
  `Papers.arxiv_2312_15532.isProbDist_reversibleMeasurePMF_rd`,
  `Papers.arxiv_2312_15532.isReversibleMeasure_sum_stirringMutationEdgeGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isReversibleMeasure_pureMutationSiteGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isReversibleMeasure_rdGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isReversibleMeasure_rdGeneratorMatrix_reservoirDensity`,
  `Papers.arxiv_2312_15532.not_isReversibleMeasure_single_stirringMutationEdgeGeneratorMatrix`:
  homogeneous equilibrium multinomial measure, detailed-balance reversibility under
  species-independent reservoir rates, and counterexample showing a single $c$-summand violates
  detailed balance.
- `Papers.arxiv_2312_15532.stirringMutationEdgeHamiltonian`,
  `Papers.arxiv_2312_15532.pureMutationSiteHamiltonian`,
  `Papers.arxiv_2312_15532.rdHamiltonian`, `Papers.arxiv_2312_15532.rdHamiltonian_eq_transpose`:
  $\mathfrak{gl}(N)$ symmetric-representation Hamiltonians $\mathcal{H}_{x,y}^c$,
  $\mathcal{H}_x^m$, and $H^{rd}$, proved equal to Markov generator matrix transposes.
- `Papers.arxiv_2312_15532.stirringMutationEdgeHamiltonian_comm_exp_coproduct`,
  `Papers.arxiv_2312_15532.stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix`,
  `sum_stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix`,
  `Papers.arxiv_2312_15532.pureMutationSiteHamiltonian_comm_exp`,
  `Papers.arxiv_2312_15532.pureMutationSiteHamiltonian_transpose_mul_graphBulkDualityMatrix`:
  coproduct exponential symmetries and bulk duality intertwining identities for the
  stirring-mutation and pure-mutation Hamiltonians.

## Source correspondence

- Section 5.3.2 (`main.tex:2071–2091`): `\eqref{reversibleMeasureRD}`,
  `\eqref{reversibilityConditionRD}`.
- Section 5.3.3 (`main.tex:2111–2137`): `\eqref{cDualityRelation}`, `\eqref{mDualityRelation}`, and
  the $\exp(E^x)$ commutation proofs.

## Formalization Notes

- Repaired pure-mutation Hamiltonian summing over `Fin (N - 1)` rather than `Fin N`
  (`main.tex:2120`), and shift-conjugate intertwining $(\mathcal{H}_{x,y}^c)^T D_{\mathrm{bulk}} =
  D_{\mathrm{bulk}} \mathcal{H}_{x,y}^{\mathrm{inv}(c)}$ summing to `\eqref{cDualityRelation}`
  (counterexamples live in `Papers.arxiv_2312_15532.ReactionDiffusionDuality`).
-/

public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

private lemma ite_true {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private lemma ite_false {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)

private def revC (N : ℕ) : Fin (N - 2) ≃ Fin (N - 2) where
  toFun c := ⟨N - 3 - c.1, by have := c.isLt; omega⟩
  invFun c := ⟨N - 3 - c.1, by have := c.isLt; omega⟩
  left_inv c := Fin.ext (by have := c.isLt; dsimp; omega)
  right_inv c := Fin.ext (by have := c.isLt; dsimp; omega)

/-! ### 1. Equilibrium reversible measure for the reaction-diffusion process (§5.3.2) -/
section RdReversible

/-- Homogeneous equilibrium marginal density $(p, \dots, p, p_N)$ of `\eqref{reversibleMeasureRD}`
with $p = \alpha_0 / (\alpha_N + (N - 1)\alpha_0)$ and
$p_N = \alpha_N / (\alpha_N + (N - 1)\alpha_0)$. -/
noncomputable def rdEquilibriumDensity (N : ℕ) (α₀ αN : ℝ) (A : Fin N) : ℝ :=
  if A.1 < N - 1 then α₀ / (αN + ((N : ℝ) - 1) * α₀)
  else αN / (αN + ((N : ℝ) - 1) * α₀)

theorem rdEquilibriumDensity_def (N : ℕ) (α₀ αN : ℝ) :
    rdEquilibriumDensity N α₀ αN = fun A ↦
      if A.1 < N - 1 then α₀ / (αN + ((N : ℝ) - 1) * α₀)
      else αN / (αN + ((N : ℝ) - 1) * α₀) := by rfl

@[simp, grind =] theorem rdEquilibriumDensity_speciesIdx {N : ℕ} (α₀ αN : ℝ) (a : Fin (N - 1)) :
    rdEquilibriumDensity N α₀ αN (speciesIdx a) = α₀ / (αN + ((N : ℝ) - 1) * α₀) := by
  rw [rdEquilibriumDensity, ite_true (by rw [val_speciesIdx]; exact a.isLt)]

@[simp, grind =] theorem rdEquilibriumDensity_holeIdx (N : ℕ) [NeZero N] (α₀ αN : ℝ) :
    rdEquilibriumDensity N α₀ αN (holeIdx N) = αN / (αN + ((N : ℝ) - 1) * α₀) := by
  rw [rdEquilibriumDensity, ite_false (by rw [val_holeIdx]; omega)]

private lemma totalReservoirRate_const_species {N : ℕ} [NeZero N] {α : Fin N → ℝ} {α₀ : ℝ}
    (hα : ∀ a : Fin (N - 1), α (speciesIdx a) = α₀) :
    totalReservoirRate α = α (holeIdx N) + ((N : ℝ) - 1) * α₀ := by
  rw [totalReservoirRate_apply, sum_fin_eq_sum_speciesIdx_add_holeIdx]
  simp_rw [hα, sum_const, card_fin, nsmul_eq_mul, Nat.cast_sub (NeZero.pos N), Nat.cast_one]
  ring

/-- Under `\eqref{reversibilityConditionRD}` (`α (speciesIdx a) = α₀`), `rdEquilibriumDensity`
agrees with `reservoirDensity α`. -/
theorem rdEquilibriumDensity_eq_reservoirDensity {N : ℕ} [NeZero N] {α : Fin N → ℝ} {α₀ : ℝ}
    (hα : ∀ a : Fin (N - 1), α (speciesIdx a) = α₀) :
    rdEquilibriumDensity N α₀ (α (holeIdx N)) = reservoirDensity α := by
  have htot := totalReservoirRate_const_species hα
  ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [rdEquilibriumDensity_speciesIdx, reservoirDensity_apply, hα a, htot]
  · rw [rdEquilibriumDensity_holeIdx, reservoirDensity_apply, htot]

/-- `reversibleMeasurePMF ν (rdEquilibriumDensity N α₀ αN)` is a valid probability distribution
for `1 ≤ N`, `0 ≤ α₀`, `0 ≤ αN`, and `0 < αN + (N - 1) * α₀`. -/
theorem isProbDist_reversibleMeasurePMF_rd {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ}
    (hN : 1 ≤ N) (ν : ℕ) {α₀ αN : ℝ} (h0 : 0 ≤ α₀) (hN0 : 0 ≤ αN)
    (hden : 0 < αN + ((N : ℝ) - 1) * α₀) :
    IsProbDist (reversibleMeasurePMF (V := V) ν (rdEquilibriumDensity N α₀ αN)) := by
  have : NeZero N := ⟨by omega⟩
  refine isProbDist_reversibleMeasurePMF ν (fun A ↦ ?_) ?_
  · rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
    · rw [rdEquilibriumDensity_speciesIdx]; exact div_nonneg h0 hden.le
    · rw [rdEquilibriumDensity_holeIdx]; exact div_nonneg hN0 hden.le
  · rw [sum_fin_eq_sum_speciesIdx_add_holeIdx]
    simp_rw [rdEquilibriumDensity_speciesIdx, rdEquilibriumDensity_holeIdx, sum_const, card_fin,
      nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one, ← mul_div_assoc, ← add_div]
    rw [add_comm (((N : ℝ) - 1) * α₀) αN]; exact div_self hden.ne'

private lemma mulVec_single_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (n m : α) : (M *ᵥ Pi.single m (1 : ℝ)) n = M n m := by
  simp [mulVec, dotProduct, Pi.single_apply]

private lemma stirringMutation_matrix_entry_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) (x y : V) {n m : StirringConfig V N ν}
    (hnm : n ≠ m) :
    stirringMutationEdgeGeneratorMatrix c x y n m = ∑ A : Fin N, ∑ B : Fin N,
      if m = stirringMutateSites n x y c A B ∧ 0 < n x A ∧ 0 < n y B then
        (n x A : ℝ) * (n y B : ℝ) else 0 := by
  have hmv := stirringMutationEdgeGeneratorMatrix_mulVec_apply c x y (Pi.single m (1 : ℝ)) n
  rw [mulVec_single_one_apply, stirringMutationEdgeGeneratorLinear_apply] at hmv
  rw [hmv]; refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  by_cases hpos : 0 < n x A ∧ 0 < n y B
  · simp [Pi.single_apply, Ne.symm hnm, eq_comm, hpos]
  · rcases not_and_or.mp hpos with h0 | h0 <;> simp [Nat.eq_zero_of_not_pos h0]

private lemma pureMutation_matrix_entry_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (x : V) {n m : StirringConfig V N ν} (hnm : n ≠ m) :
    pureMutationSiteGeneratorMatrix x n m = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      if m = replaceSite n x (speciesIdx b) (speciesIdx a) then
        (n x (speciesIdx a) : ℝ) else 0 := by
  have hmv := pureMutationSiteGeneratorMatrix_mulVec_apply x (Pi.single m (1 : ℝ)) n
  rw [mulVec_single_one_apply, pureMutationSiteGeneratorLinear_apply] at hmv
  rw [hmv]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    simp [Pi.single_apply, Ne.symm hnm, eq_comm]

private lemma rho_speciesShiftPerm_eq {N : ℕ} [NeZero N] {ρ : Fin N → ℝ} {p : ℝ}
    (hρ : ∀ a : Fin (N - 1), ρ (speciesIdx a) = p) (c : Fin (N - 2)) (A : Fin N) :
    ρ (speciesShiftPerm N c A) = ρ A := by
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [speciesShiftPerm_speciesIdx, hρ, hρ]
  · rw [speciesShiftPerm_holeIdx]

private lemma siteMultinomialPMF_eq_zero_of_pos {N ν : ℕ} {ρ : Fin N → ℝ}
    {s : SiteOccupation N ν} {A : Fin N} (hρA : ρ A = 0) (hsA : 0 < s A) :
    siteMultinomialPMF ν ρ s = 0 := by
  rw [siteMultinomialPMF_def]
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ A) (by rw [hρA, zero_pow hsA.ne']))

private lemma stirringMutateSites_fwd {V : Type*} [DecidableEq V] {N ν : ℕ} [NeZero N]
    {x y : V} (hxy : x ≠ y) (c c' : Fin (N - 2))
    (hc : ∀ X : Fin N, speciesShiftPerm N c' (speciesShiftPerm N c X) = X)
    {A B : Fin N} {n m : StirringConfig V N ν}
    (h : m = stirringMutateSites n x y c A B ∧ 0 < n x A ∧ 0 < n y B) :
    n = stirringMutateSites m x y c' (speciesShiftPerm N c B) (speciesShiftPerm N c A) ∧
      0 < m x (speciesShiftPerm N c B) ∧ 0 < m y (speciesShiftPerm N c A) := by
  rcases h with ⟨rfl, hxA, hyB⟩
  have hmL := stirringMutateSites_left n hxy c hxA hyB
  have hmR := stirringMutateSites_right n hxy c hxA hyB
  have hxA' : 0 < stirringMutateSites n x y c A B x (speciesShiftPerm N c B) :=
    hmL ▸ siteTransfer_pos hxA
  have hyB' : 0 < stirringMutateSites n x y c A B y (speciesShiftPerm N c A) :=
    hmR ▸ siteTransfer_pos hyB
  refine ⟨?_, hxA', hyB'⟩; symm; ext z C
  by_cases hzx : z = x
  · subst hzx
    rw [stirringMutateSites_left _ hxy c' hxA' hyB', hmL, hc, siteTransfer_involutive hxA]
  · by_cases hzy : z = y
    · subst hzy
      rw [stirringMutateSites_right _ hxy c' hxA' hyB', hmR, hc, siteTransfer_involutive hyB]
    · rw [stirringMutateSites_other _ hzx hzy, stirringMutateSites_other _ hzx hzy]

private lemma stirringMutation_pair_detailed_balance {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] (x y : V) (hxy : x ≠ y) {ρ : Fin N → ℝ} {p : ℝ}
    (hρ : ∀ a : Fin (N - 1), ρ (speciesIdx a) = p) (c : Fin (N - 2))
    {n m : StirringConfig V N ν} (hnm : n ≠ m) :
    reversibleMeasurePMF ν ρ n * stirringMutationEdgeGeneratorMatrix c x y n m =
      reversibleMeasurePMF ν ρ m * stirringMutationEdgeGeneratorMatrix (revC N c) x y m n := by
  let c' := revC N c
  have hcc' : ∀ X, speciesShiftPerm N c' (speciesShiftPerm N c X) = X := fun X ↦ by
    dsimp [c', revC]; rw [← speciesShiftPerm_symm]; exact (speciesShiftPerm N c).symm_apply_apply X
  have hc'c : ∀ X, speciesShiftPerm N c (speciesShiftPerm N c' X) = X := fun X ↦ by
    dsimp [c', revC]; rw [← speciesShiftPerm_symm]; exact (speciesShiftPerm N c).apply_symm_apply X
  rw [stirringMutation_matrix_entry_of_ne c x y hnm,
    stirringMutation_matrix_entry_of_ne c' x y (Ne.symm hnm)]
  simp only [mul_sum, mul_ite, mul_zero]
  rw [show (∑ A : Fin N, ∑ B : Fin N,
      if n = stirringMutateSites m x y c' A B ∧ 0 < m x A ∧ 0 < m y B then
        reversibleMeasurePMF ν ρ m * ((m x A : ℝ) * (m y B : ℝ)) else 0) =
      ∑ A : Fin N, ∑ B : Fin N,
        if n = stirringMutateSites m x y c' (speciesShiftPerm N c B) (speciesShiftPerm N c A) ∧
            0 < m x (speciesShiftPerm N c B) ∧ 0 < m y (speciesShiftPerm N c A) then
          reversibleMeasurePMF ν ρ m *
            ((m x (speciesShiftPerm N c B) : ℝ) * (m y (speciesShiftPerm N c A) : ℝ)) else 0 by
      rw [sum_comm]; exact (Equiv.sum_comp (speciesShiftPerm N c) _).symm.trans
        (sum_congr rfl fun _ _ ↦ (Equiv.sum_comp (speciesShiftPerm N c) _).symm)]
  refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ ?_
  let A' := speciesShiftPerm N c B; let B' := speciesShiftPerm N c A
  have hiff : (m = stirringMutateSites n x y c A B ∧ 0 < n x A ∧ 0 < n y B) ↔
      (n = stirringMutateSites m x y c' A' B' ∧ 0 < m x A' ∧ 0 < m y B') :=
    ⟨stirringMutateSites_fwd hxy c c' hcc', fun h ↦ by
      simpa only [A', B', hcc'] using stirringMutateSites_fwd hxy c' c hc'c h⟩
  by_cases hm : m = stirringMutateSites n x y c A B ∧ 0 < n x A ∧ 0 < n y B
  · rw [ite_true hm, ite_true (hiff.mp hm)]; rcases hm with ⟨rfl, hxA, hyB⟩
    set rest : Finset V := (univ.erase x).erase y
    have hfac : ∀ cfg : StirringConfig V N ν, reversibleMeasurePMF ν ρ cfg =
        siteMultinomialPMF ν ρ (cfg x) * siteMultinomialPMF ν ρ (cfg y) *
          ∏ z ∈ rest, siteMultinomialPMF ν ρ (cfg z) := fun cfg ↦ by
      rw [reversibleMeasurePMF_def, ← mul_prod_erase univ _ (mem_univ x),
        ← mul_prod_erase (univ.erase x) _ (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩), mul_assoc]
    have hrest : ∏ z ∈ rest, siteMultinomialPMF ν ρ (stirringMutateSites n x y c A B z) =
        ∏ z ∈ rest, siteMultinomialPMF ν ρ (n z) := prod_congr rfl fun z hz ↦ by
      rw [stirringMutateSites_other n (mem_erase.mp (mem_of_mem_erase hz)).1 (mem_erase.mp hz).1]
    rw [hfac n, hfac (stirringMutateSites n x y c A B), hrest,
      stirringMutateSites_left n hxy c hxA hyB, stirringMutateSites_right n hxy c hxA hyB]
    have hx_db := siteMultinomialPMF_mul_transfer ρ (n x) (A := A') hxA
    have hy_db := siteMultinomialPMF_mul_transfer ρ (n y) (A := B') hyB
    rw [rho_speciesShiftPerm_eq hρ c B] at hx_db; rw [rho_speciesShiftPerm_eq hρ c A] at hy_db
    by_cases hρA : ρ A = 0
    · rw [siteMultinomialPMF_eq_zero_of_pos hρA hxA, siteMultinomialPMF_eq_zero_of_pos
        ((rho_speciesShiftPerm_eq hρ c A).trans hρA) (siteTransfer_pos hyB)]; ring
    · by_cases hρB : ρ B = 0
      · rw [siteMultinomialPMF_eq_zero_of_pos hρB hyB, siteMultinomialPMF_eq_zero_of_pos
          ((rho_speciesShiftPerm_eq hρ c B).trans hρB) (siteTransfer_pos hxA)]; ring
      · apply mul_left_cancel₀ (mul_ne_zero hρA hρB)
        linear_combination congrArg₂ (· * ·) hx_db hy_db *
          (∏ z ∈ rest, siteMultinomialPMF ν ρ (n z))
  · rw [ite_false hm, ite_false (mt hiff.mpr hm)]

/-- Detailed balance for the summed stirring-mutation edge matrices
$\sum_{c=1}^{N-2} \mathcal{L}_{x,y}^c$ whenever all particle species share a common density $p$. -/
theorem isReversibleMeasure_sum_stirringMutationEdgeGeneratorMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} [NeZero N] (x y : V) {ρ : Fin N → ℝ} {p : ℝ}
    (hρ : ∀ a : Fin (N - 1), ρ (speciesIdx a) = p) :
    IsReversibleMeasure
      (∑ c : Fin (N - 2), stirringMutationEdgeGeneratorMatrix (V := V) (N := N) (ν := ν) c x y)
      (reversibleMeasurePMF (V := V) ν ρ) := by
  rw [isReversibleMeasure_iff]; intro n m
  by_cases hnm : n = m; · subst hnm; rfl
  simp only [Matrix.sum_apply, mul_sum]
  by_cases hxy : x = y
  · subst hxy
    have hz : ∀ (c : Fin (N - 2)) {a b : StirringConfig V N ν}, a ≠ b →
        stirringMutationEdgeGeneratorMatrix (V := V) (N := N) (ν := ν) c x x a b = 0 :=
      fun c a b hab ↦ by rw [stirringMutation_matrix_entry_of_ne c x x hab]; simp [Ne.symm hab]
    simp [hz _ hnm, hz _ (Ne.symm hnm)]
  · rw [← Equiv.sum_comp (revC N) (fun c ↦ reversibleMeasurePMF ν ρ m *
      stirringMutationEdgeGeneratorMatrix c x y m n)]
    exact sum_congr rfl fun c _ ↦ stirringMutation_pair_detailed_balance x y hxy hρ c hnm

private lemma replaceSite_fwd {V : Type*} [DecidableEq V] {N ν : ℕ} {x : V}
    {A B : Fin N} {n m : StirringConfig V N ν}
    (h : m = replaceSite n x B A ∧ 0 < n x A) : n = replaceSite m x A B ∧ 0 < m x B := by
  rcases h with ⟨rfl, hx⟩
  refine ⟨?_, by rw [replaceSite_same]; exact siteTransfer_pos hx⟩
  ext z C; by_cases hzx : z = x; · subst hzx; simp [siteTransfer_involutive hx]
  simp [hzx]

/-- Detailed balance for the single-site pure-mutation generator $\mathcal{L}_x^m$ whenever all
particle species share a common density $p$. -/
theorem isReversibleMeasure_pureMutationSiteGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (x : V) {ρ : Fin N → ℝ} {p : ℝ}
    (hρ : ∀ a : Fin (N - 1), ρ (speciesIdx a) = p) :
    IsReversibleMeasure (pureMutationSiteGeneratorMatrix (V := V) (N := N) (ν := ν) x)
      (reversibleMeasurePMF (V := V) ν ρ) := by
  rw [isReversibleMeasure_iff]; intro n m
  by_cases hnm : n = m; · subst hnm; rfl
  rw [pureMutation_matrix_entry_of_ne x hnm, pureMutation_matrix_entry_of_ne x (Ne.symm hnm)]
  simp only [mul_sum, mul_ite, mul_zero]; rw [sum_comm]
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ ?_
  by_cases hxa : 0 < n x (speciesIdx a)
  · by_cases hm : m = replaceSite n x (speciesIdx b) (speciesIdx a)
    · have hback := (replaceSite_fwd ⟨hm, hxa⟩).1
      subst hm; rw [ite_true rfl, ite_true hback]
      have hfac : ∀ cfg : StirringConfig V N ν, reversibleMeasurePMF ν ρ cfg =
          siteMultinomialPMF ν ρ (cfg x) * ∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (cfg z) :=
        fun cfg ↦ (mul_prod_erase univ (fun z ↦ siteMultinomialPMF ν ρ (cfg z)) (mem_univ x)).symm
      have hrest : ∏ z ∈ univ.erase x,
          siteMultinomialPMF ν ρ (replaceSite n x (speciesIdx b) (speciesIdx a) z) =
          ∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (n z) :=
        prod_congr rfl fun z hz ↦ by rw [replaceSite_of_ne n (ne_of_mem_erase hz)]
      rw [hfac n, hfac (replaceSite n x (speciesIdx b) (speciesIdx a)), hrest, replaceSite_same]
      have hdb := siteMultinomialPMF_mul_transfer ρ (n x) (A := speciesIdx b) hxa
      rw [hρ b, hρ a] at hdb
      by_cases hp : p = 0
      · rw [siteMultinomialPMF_eq_zero_of_pos (hρ a ▸ hp) hxa,
          siteMultinomialPMF_eq_zero_of_pos (hρ b ▸ hp) (siteTransfer_pos hxa)]; ring
      · apply mul_left_cancel₀ hp
        linear_combination hdb * (∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (n z))
    · rw [ite_false hm]; split_ifs with hback
      · by_cases hmb : 0 < m x (speciesIdx b)
        · exact absurd (replaceSite_fwd ⟨hback, hmb⟩).1 hm
        · simp [Nat.eq_zero_of_not_pos hmb]
      · rfl
  · simp only [Nat.eq_zero_of_not_pos hxa, Nat.cast_zero, mul_zero, ite_self]
    split_ifs with hback
    · by_cases hmb : 0 < m x (speciesIdx b)
      · exact absurd (replaceSite_fwd ⟨hback, hmb⟩).2 hxa
      · simp [Nat.eq_zero_of_not_pos hmb]
    · rfl

private lemma isReversibleMeasure_add {S : Type*} {Q₁ Q₂ : Matrix S S ℝ} {π : S → ℝ}
    (h₁ : IsReversibleMeasure Q₁ π) (h₂ : IsReversibleMeasure Q₂ π) :
    IsReversibleMeasure (Q₁ + Q₂) π := by
  rw [isReversibleMeasure_iff] at h₁ h₂ ⊢; intro x y
  simp only [Matrix.add_apply, mul_add]; rw [h₁ x y, h₂ x y]

private lemma isReversibleMeasure_smul {S : Type*} {Q : Matrix S S ℝ} {π : S → ℝ}
    (hQ : IsReversibleMeasure Q π) (c : ℝ) : IsReversibleMeasure (c • Q) π := by
  rw [isReversibleMeasure_iff] at hQ ⊢; intro x y
  simp only [Matrix.smul_apply, smul_eq_mul]; linear_combination c * hQ x y

/-- Full equilibrium reversibility (`\eqref{reversibleMeasureRD}`,
`\eqref{reversibilityConditionRD}`): under equal left/right reservoirs `α = β` and
species-independent rates `α (speciesIdx a) = α₀` with `α (holeIdx N) + (N - 1) * α₀ ≠ 0`,
`rdGeneratorMatrix` satisfies detailed balance with respect to
`reversibleMeasurePMF ν (rdEquilibriumDensity N α₀ (α (holeIdx N)))`. -/
theorem isReversibleMeasure_rdGeneratorMatrix {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) {α : Fin N → ℝ} {α₀ : ℝ}
    (hα : ∀ a : Fin (N - 1), α (speciesIdx a) = α₀)
    (hden : α (holeIdx N) + ((N : ℝ) - 1) * α₀ ≠ 0) :
    IsReversibleMeasure (rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α α)
      (reversibleMeasurePMF ν (rdEquilibriumDensity N α₀ (α (holeIdx N)))) := by
  set ρ := rdEquilibriumDensity N α₀ (α (holeIdx N))
  have hρ_sp : ∀ a : Fin (N - 1), ρ (speciesIdx a) = α₀ / (α (holeIdx N) + ((N : ℝ) - 1) * α₀) :=
    fun a ↦ rdEquilibriumDensity_speciesIdx α₀ (α (holeIdx N)) a
  have hsite : ∀ x : Fin L, IsReversibleMeasure (siteGeneratorMatrix (fun _ ↦ α) x)
      (reversibleMeasurePMF (V := Fin L) ν ρ) := fun x ↦
    isReversibleMeasure_siteGeneratorMatrix (c := α (holeIdx N) + ((N : ℝ) - 1) * α₀) fun A ↦ by
      rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
      · rw [hα a, hρ_sp a, mul_div_cancel₀ _ hden]
      · dsimp only [ρ]; rw [rdEquilibriumDensity_holeIdx, mul_div_cancel₀ _ hden]
  rw [rdGeneratorMatrix_def]
  refine isReversibleMeasure_add (isReversibleMeasure_add (isReversibleMeasure_add (hsite _) ?_) ?_)
    (hsite _)
  · refine Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ ↦ isReversibleMeasure_add) (by simp [isReversibleMeasure_iff]) fun i _ ↦
      isReversibleMeasure_add
        (isReversibleMeasure_smul (isReversibleMeasure_edgeGeneratorMatrix _ _ ρ) σ₁₁)
        (isReversibleMeasure_smul
          (isReversibleMeasure_sum_stirringMutationEdgeGeneratorMatrix _ _ hρ_sp) σ₁₂)
  · exact isReversibleMeasure_smul (Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ ↦ isReversibleMeasure_add) (by simp [isReversibleMeasure_iff]) fun x _ ↦
      isReversibleMeasure_pureMutationSiteGeneratorMatrix x hρ_sp) _

/-- Corollary expressing the equilibrium reversible measure directly via `reservoirDensity α`. -/
theorem isReversibleMeasure_rdGeneratorMatrix_reservoirDensity {L N ν : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) {α : Fin N → ℝ} {α₀ : ℝ}
    (hα : ∀ a : Fin (N - 1), α (speciesIdx a) = α₀) (htot : totalReservoirRate α ≠ 0) :
    IsReversibleMeasure (rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α α)
      (reversibleMeasurePMF ν (reservoirDensity α)) := by
  rw [← rdEquilibriumDensity_eq_reservoirDensity hα]
  exact isReversibleMeasure_rdGeneratorMatrix σ₁₁ σ₁₂ Υ hα
    (totalReservoirRate_const_species hα ▸ htot)

private lemma speciesShiftPerm_fin4_0 : speciesShiftPerm 4 (0 : Fin 2) 0 = 1 := by
  have h := speciesShiftPerm_speciesIdx (N := 4) (0 : Fin 2) (0 : Fin 3)
  rwa [show speciesIdx (0 : Fin 3) = (0 : Fin 4) from Fin.ext (val_speciesIdx _),
    show speciesIdx (speciesShiftSpecies (0 : Fin 2) (0 : Fin 3)) = (1 : Fin 4) from
      Fin.ext (by rw [val_speciesIdx, speciesShiftSpecies_val]; decide)] at h

private lemma speciesShiftPerm_fin4_1 : speciesShiftPerm 4 (0 : Fin 2) 1 = 2 := by
  have h := speciesShiftPerm_speciesIdx (N := 4) (0 : Fin 2) (1 : Fin 3)
  rwa [show speciesIdx (1 : Fin 3) = (1 : Fin 4) from Fin.ext (val_speciesIdx _),
    show speciesIdx (speciesShiftSpecies (0 : Fin 2) (1 : Fin 3)) = (2 : Fin 4) from
      Fin.ext (by rw [val_speciesIdx, speciesShiftSpecies_val]; decide)] at h

/-- Counterexample at $N = 4, \nu = 1, L = 2, c = 0$: an individual stirring-mutation matrix
`stirringMutationEdgeGeneratorMatrix c x y` violates detailed balance even for uniform species
densities, showing the sum over $c$ is essential for reversibility. -/
theorem not_isReversibleMeasure_single_stirringMutationEdgeGeneratorMatrix :
    let ρ : Fin 4 → ℝ := ![1 / 4, 1 / 4, 1 / 4, 1 / 4]
    ¬ IsReversibleMeasure
      (stirringMutationEdgeGeneratorMatrix (V := Fin 2) (N := 4) (ν := 1) 0 0 1)
      (reversibleMeasurePMF (V := Fin 2) 1 ρ) := by
  intro ρ hrev
  let n : StirringConfig (Fin 2) 4 1 := fun _ ↦ ⟨![1, 0, 0, 0], by decide⟩
  let m : StirringConfig (Fin 2) 4 1 := fun _ ↦ ⟨![0, 1, 0, 0], by decide⟩
  have hnm : n ≠ m := fun h ↦ by
    have h0 := congrArg (fun cfg : StirringConfig (Fin 2) 4 1 ↦ cfg 0 0) h
    dsimp [n, m] at h0; omega
  have hdb := (isReversibleMeasure_iff _ _).mp hrev n m
  rw [stirringMutation_matrix_entry_of_ne (0 : Fin 2) 0 1 hnm,
    stirringMutation_matrix_entry_of_ne (0 : Fin 2) 0 1 (Ne.symm hnm)] at hdb
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hx0 : 0 < n 0 0 := by decide
  have hy0 : 0 < n 1 0 := by decide
  have hm_eq : m = stirringMutateSites n 0 1 (0 : Fin 2) 0 0 := by
    ext z C; fin_cases z
    · rw [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl,
        stirringMutateSites_left n h01 0 hx0 hy0, speciesShiftPerm_fin4_0,
        siteTransfer_apply_of_pos hx0]; fin_cases C <;> rfl
    · rw [show (⟨1, by decide⟩ : Fin 2) = 1 from rfl,
        stirringMutateSites_right n h01 0 hx0 hy0, speciesShiftPerm_fin4_0,
        siteTransfer_apply_of_pos hy0]; fin_cases C <;> rfl
  have h0' : ∀ (z : Fin 2) {X : Fin 4}, 0 < n z X → X = 0 := fun z X hX ↦ by
    fin_cases z <;> fin_cases X <;> first | rfl | exact absurd hX (by decide)
  have hlhs : (∑ A : Fin 4, ∑ B : Fin 4,
      if m = stirringMutateSites n 0 1 (0 : Fin 2) A B ∧ 0 < n 0 A ∧ 0 < n 1 B then
        (n 0 A : ℝ) * (n 1 B : ℝ) else 0) = 1 := by
    rw [sum_eq_single (0 : Fin 4)
        (fun A _ hA ↦ sum_eq_zero fun B _ ↦ ite_false fun ⟨_, h, _⟩ ↦ hA (h0' 0 h))
        (fun h ↦ (h (mem_univ 0)).elim),
      sum_eq_single (0 : Fin 4) (fun B _ hB ↦ ite_false fun ⟨_, _, h⟩ ↦ hB (h0' 1 h))
        (fun h ↦ (h (mem_univ 0)).elim), ite_true ⟨hm_eq, hx0, hy0⟩]
    dsimp [n]; norm_num
  have hrhs : (∑ A : Fin 4, ∑ B : Fin 4,
      if n = stirringMutateSites m 0 1 (0 : Fin 2) A B ∧ 0 < m 0 A ∧ 0 < m 1 B then
        (m 0 A : ℝ) * (m 1 B : ℝ) else 0) = 0 := by
    refine sum_eq_zero fun A _ ↦ sum_eq_zero fun B _ ↦ ite_false fun ⟨hEq, hA, hB⟩ ↦ ?_
    have hA1 : A = 1 := by fin_cases A <;> first | rfl | exact absurd hA (by decide)
    have hB1 : B = 1 := by fin_cases B <;> first | rfl | exact absurd hB (by decide)
    subst hA1 hB1
    have h0 := congrArg (fun cfg : StirringConfig (Fin 2) 4 1 ↦ cfg 0 0) hEq
    rw [stirringMutateSites_left m h01 0 hA hB, speciesShiftPerm_fin4_1,
      siteTransfer_apply_of_pos hA] at h0
    dsimp [n, m] at h0; norm_num at h0
  have hpos_n : 0 < reversibleMeasurePMF (V := Fin 2) 1 ρ n := by
    rw [reversibleMeasurePMF_def]; refine prod_pos fun z _ ↦ ?_
    rw [siteMultinomialPMF_def]
    exact mul_pos (Nat.cast_pos.mpr (Nat.multinomial_pos _ _))
      (prod_pos fun C _ ↦ pow_pos (by fin_cases C <;> dsimp [ρ] <;> norm_num) _)
  rw [hlhs, hrhs, mul_one, mul_zero] at hdb; exact hpos_n.ne' hdb

end RdReversible

/-! ### 2. Lie algebraic formulation and bulk intertwining (§5.3.3) -/
section RdHamiltonians

private lemma dotProduct_graphBasisKet_right {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    dotProduct f (graphBasisKet n) = f n := by simp [dotProduct, graphBasisKet_apply]

private lemma eq_transpose_of_bra_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (H L : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ)
    (h : ∀ m n, (L *ᵥ graphBasisKet m) n = dotProduct (graphBasisKet m) (H *ᵥ graphBasisKet n)) :
    H = Lᵀ := by
  ext m n
  have hL : (L *ᵥ graphBasisKet m) n = L n m := by simp [mulVec, dotProduct, graphBasisKet_apply]
  have hR : dotProduct (graphBasisKet m) (H *ᵥ graphBasisKet n) = H m n := by
    simp [dotProduct, mulVec, graphBasisKet_apply]
  exact hR.symm.trans ((h m n).symm.trans hL)

/-- Stirring-mutation edge Hamiltonian
$\mathcal{H}_{x,y}^c = \sum_{A,B=1}^N (E_{h_c(A), B}^x E_{h_c(B), A}^y - E_{BB}^x E_{AA}^y)$
for $x \neq y$ (and $0$ for $x = y$). -/
noncomputable def stirringMutationEdgeHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) (x y : V) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  if x = y then 0
  else ∑ A : Fin N, ∑ B : Fin N,
    (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A -
      graphGlGen x B B * graphGlGen y A A)

theorem stirringMutationEdgeHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (c : Fin (N - 2)) (x y : V) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y =
      if x = y then 0
      else ∑ A : Fin N, ∑ B : Fin N,
        (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A -
          graphGlGen x B B * graphGlGen y A A) := by rfl

theorem stirringMutationEdgeHamiltonian_of_ne {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (c : Fin (N - 2)) {x y : V} (hxy : x ≠ y) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y =
      ∑ A : Fin N, ∑ B : Fin N,
        (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A -
          graphGlGen x B B * graphGlGen y A A) := ite_false hxy

@[simp]
theorem stirringMutationEdgeHamiltonian_self {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (c : Fin (N - 2)) (x : V) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x x = 0 := ite_true rfl

theorem stirringMutationEdgeHamiltonian_symm {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (c : Fin (N - 2)) (x y : V) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y =
      stirringMutationEdgeHamiltonian c y x := by
  by_cases hxy : x = y; · subst hxy; rfl
  rw [stirringMutationEdgeHamiltonian_of_ne c hxy,
    stirringMutationEdgeHamiltonian_of_ne c (Ne.symm hxy), sum_comm]
  exact sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ by
    rw [graphGlGen_comm_of_ne hxy, graphGlGen_comm_of_ne hxy]

/-- Bra-ket representation $\mathcal{L}_{x,y}^c f(\mathbf{n}) =
\langle f | \mathcal{H}_{x,y}^c | \mathbf{n} \rangle$. -/
theorem stirringMutationEdgeGeneratorLinear_eq_bra_mulVec_ket {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) (x y : V)
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    stirringMutationEdgeGeneratorLinear c x y f n =
      dotProduct f (stirringMutationEdgeHamiltonian c x y *ᵥ graphBasisKet n) := by
  by_cases hxy : x = y; · subst hxy; simp
  rw [stirringMutationEdgeHamiltonian_of_ne c hxy]
  have hstep : ∀ A B : Fin N, 0 < n x A → 0 < n y B →
      replaceSite (replaceSite n y (speciesShiftPerm N c A) B) x (speciesShiftPerm N c B) A =
        stirringMutateSites n x y c A B := fun A B hxA hyB ↦ by
    ext z C; by_cases hzx : z = x
    · subst hzx; rw [replaceSite_same, replaceSite_of_ne n hxy,
        stirringMutateSites_left n hxy c hxA hyB]
    · by_cases hzy : z = y
      · subst hzy; rw [replaceSite_of_ne _ (Ne.symm hxy), replaceSite_same,
          stirringMutateSites_right n hxy c hxA hyB]
      · rw [replaceSite_of_ne _ hzx, replaceSite_of_ne _ hzy, stirringMutateSites_other n hzx hzy]
  simp only [sum_mulVec, sub_mulVec, ← mulVec_mulVec, graphGlGen_mulVec_ket, mulVec_smul,
    replaceSite_of_ne n hxy, replaceSite_self_label, smul_smul, dotProduct_sum, dotProduct_sub,
    dotProduct_smul, dotProduct_graphBasisKet_right, smul_eq_mul]
  rw [stirringMutationEdgeGeneratorLinear_apply, sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  by_cases hpos : 0 < n x A ∧ 0 < n y B
  · rw [hstep A B hpos.1 hpos.2]; ring
  · rcases not_and_or.mp hpos with h0 | h0 <;> simp [Nat.eq_zero_of_not_pos h0]

/-- Transpose identity $\mathcal{H}_{x,y}^c = (\mathcal{L}_{x,y}^c)^T$. -/
theorem stirringMutationEdgeHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) (x y : V) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y =
      (stirringMutationEdgeGeneratorMatrix c x y)ᵀ :=
  eq_transpose_of_bra_mulVec_ket _ _ fun m n ↦
    (stirringMutationEdgeGeneratorMatrix_mulVec_apply c x y (graphBasisKet m) n).trans
      (stirringMutationEdgeGeneratorLinear_eq_bra_mulVec_ket c x y (graphBasisKet m) n)

/-- Repaired single-site pure-mutation Hamiltonian
$\mathcal{H}_x^m = \sum_{a,b=1}^{N-1} (E_{ba}^x - E_{aa}^x)$ summing over particle species
`Fin (N - 1)` only (contrast `main.tex:2120`). -/
noncomputable def pureMutationSiteHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    (graphGlGen x (speciesIdx b) (speciesIdx a) - graphGlGen x (speciesIdx a) (speciesIdx a))

theorem pureMutationSiteHamiltonian_def {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) :
    pureMutationSiteHamiltonian (V := V) (N := N) (ν := ν) x = ∑ a : Fin (N - 1),
      ∑ b : Fin (N - 1), (graphGlGen x (speciesIdx b) (speciesIdx a) -
        graphGlGen x (speciesIdx a) (speciesIdx a)) := by rfl

/-- Bra-ket representation $\mathcal{L}_x^m f(\mathbf{n}) =
\langle f | \mathcal{H}_x^m | \mathbf{n} \rangle$. -/
theorem pureMutationSiteGeneratorLinear_eq_bra_mulVec_ket {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (x : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    pureMutationSiteGeneratorLinear x f n =
      dotProduct f (pureMutationSiteHamiltonian x *ᵥ graphBasisKet n) := by
  rw [pureMutationSiteHamiltonian_def, pureMutationSiteGeneratorLinear_apply]
  simp only [sum_mulVec, sub_mulVec, graphGlGen_mulVec_ket, replaceSite_self_label, dotProduct_sum,
    dotProduct_sub, dotProduct_smul, dotProduct_graphBasisKet_right, smul_eq_mul, mul_sub]

/-- Transpose identity $\mathcal{H}_x^m = (\mathcal{L}_x^m)^T$. -/
theorem pureMutationSiteHamiltonian_eq_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x : V) :
    pureMutationSiteHamiltonian (V := V) (N := N) (ν := ν) x =
      (pureMutationSiteGeneratorMatrix x)ᵀ :=
  eq_transpose_of_bra_mulVec_ket _ _ fun m n ↦
    (pureMutationSiteGeneratorMatrix_mulVec_apply x (graphBasisKet m) n).trans
      (pureMutationSiteGeneratorLinear_eq_bra_mulVec_ket x (graphBasisKet m) n)

/-- Full open-chain reaction-diffusion Hamiltonian $H^{rd}$. -/
noncomputable def rdHamiltonian {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  siteHamiltonian (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
    (∑ i : Fin (L - 1), (σ₁₁ • edgeHamiltonian ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      σ₁₂ • ∑ c : Fin (N - 2),
        stirringMutationEdgeHamiltonian c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
    (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteHamiltonian x +
    siteHamiltonian (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩

theorem rdHamiltonian_def {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) :
    rdHamiltonian (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β =
      siteHamiltonian (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
        (∑ i : Fin (L - 1), (σ₁₁ • edgeHamiltonian ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          σ₁₂ • ∑ c : Fin (N - 2),
            stirringMutationEdgeHamiltonian c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteHamiltonian x +
        siteHamiltonian (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by rfl

/-- Transpose identity $H^{rd} = (\mathcal{L}^{rd})^T$. -/
theorem rdHamiltonian_eq_transpose {L N ν : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) :
    rdHamiltonian (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β =
      (rdGeneratorMatrix σ₁₁ σ₁₂ Υ α β)ᵀ := by
  rw [rdHamiltonian_def, rdGeneratorMatrix_def, transpose_add, transpose_add, transpose_add,
    siteHamiltonian_eq_transpose, siteHamiltonian_eq_transpose, transpose_sum, transpose_smul,
    transpose_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) rfl
  · refine sum_congr rfl fun i _ ↦ ?_
    rw [transpose_add, transpose_smul, transpose_smul, transpose_sum, edgeHamiltonian_eq_transpose]
    exact congrArg₂ (· + ·) rfl (congrArg (σ₁₂ • ·) (sum_congr rfl fun c _ ↦
      stirringMutationEdgeHamiltonian_eq_transpose _ _ _))
  · exact congrArg (_ • ·) (sum_congr rfl fun x _ ↦ pureMutationSiteHamiltonian_eq_transpose x)

end RdHamiltonians

section RdLieIntertwining

private lemma sum_stirringMutation_diag_term {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (x y : V) :
    (∑ A : Fin N, ∑ B : Fin N, graphGlGen (ν := ν) x B B * graphGlGen y A A) =
      ((ν : ℝ) * (ν : ℝ)) • 1 := by
  rw [show (∑ A : Fin N, ∑ B : Fin N, graphGlGen (ν := ν) x B B * graphGlGen y A A) =
      (∑ B : Fin N, graphGlGen (ν := ν) x B B) * (∑ A : Fin N, graphGlGen y A A) by
      rw [mul_sum]; exact sum_congr rfl fun A _ ↦ (sum_mul _ _ _).symm,
    sum_graphGlGen_diag, sum_graphGlGen_diag, Algebra.smul_mul_assoc, one_mul, smul_smul]

private lemma stirringMutationEdgeHamiltonian_comm_raisingSum {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) {x y : V} (hxy : x ≠ y) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y *
        (siteLiftMatrix x siteRaisingSum + siteLiftMatrix y siteRaisingSum) =
      (siteLiftMatrix x siteRaisingSum + siteLiftMatrix y siteRaisingSum) *
        stirringMutationEdgeHamiltonian c x y := by
  symm; refine sub_eq_zero.mp ?_
  have hE : siteLiftMatrix (V := V) x (siteRaisingSum (N := N) (ν := ν)) +
      siteLiftMatrix y siteRaisingSum = ∑ d : Fin (N - 1),
      (graphGlGen x (speciesIdx d) (holeIdx N) + graphGlGen y (speciesIdx d) (holeIdx N)) := by
    rw [siteRaisingSum_def, map_sum, map_sum, ← sum_add_distrib]
    exact sum_congr rfl fun d _ ↦ by simp [siteLiftMatrix_siteGlGen]
  set K : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
    ∑ A : Fin N, ∑ B : Fin N,
      graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A
  set D : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
    ∑ A : Fin N, ∑ B : Fin N, graphGlGen x B B * graphGlGen y A A
  set S := ∑ d : Fin (N - 1),
    (graphGlGen (ν := ν) x (speciesIdx d) (holeIdx N) + graphGlGen y (speciesIdx d) (holeIdx N))
  have hH : stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y = K - D := by
    rw [stirringMutationEdgeHamiltonian_of_ne c hxy]; simp_rw [sum_sub_distrib]; rfl
  rw [hE, hH, mul_sub, sub_mul, sub_sub_sub_comm]
  have hD : S * D - D * S = 0 := by
    rw [show D = ((ν : ℝ) * (ν : ℝ)) • 1 from sum_stirringMutation_diag_term x y,
      Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, one_mul, sub_self]
  have hterm : ∀ d : Fin (N - 1),
      (graphGlGen (ν := ν) x (speciesIdx d) (holeIdx N) +
        graphGlGen y (speciesIdx d) (holeIdx N)) * K -
      K * (graphGlGen x (speciesIdx d) (holeIdx N) + graphGlGen y (speciesIdx d) (holeIdx N)) =
      (∑ B : Fin N, graphGlGen x (speciesIdx d) B *
          graphGlGen y (speciesShiftPerm N c B) (holeIdx N) -
        ∑ B : Fin N, graphGlGen x (speciesShiftPerm N c (speciesIdx d)) B *
          graphGlGen y (speciesShiftPerm N c B) (holeIdx N)) +
      (∑ A : Fin N, graphGlGen x (speciesShiftPerm N c A) (holeIdx N) *
          graphGlGen y (speciesIdx d) A -
        ∑ A : Fin N, graphGlGen x (speciesShiftPerm N c A) (holeIdx N) *
          graphGlGen y (speciesShiftPerm N c (speciesIdx d)) A) := fun d ↦ by
    have hx_sum : (graphGlGen (ν := ν) x (speciesIdx d) (holeIdx N) * K -
        K * graphGlGen x (speciesIdx d) (holeIdx N)) =
        ∑ B : Fin N, graphGlGen x (speciesIdx d) B *
            graphGlGen y (speciesShiftPerm N c B) (holeIdx N) -
          ∑ A : Fin N, graphGlGen x (speciesShiftPerm N c A) (holeIdx N) *
            graphGlGen y (speciesShiftPerm N c (speciesIdx d)) A := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      simp_rw [mul_sum, sum_mul, ← sum_sub_distrib, show ∀ A B : Fin N,
          graphGlGen (ν := ν) x (speciesIdx d) (holeIdx N) *
              (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A) -
            (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A) *
              graphGlGen x (speciesIdx d) (holeIdx N) =
          ((if A = holeIdx N then (1 : ℝ) else 0) • graphGlGen x (speciesIdx d) B -
            (if speciesIdx d = B then (1 : ℝ) else 0) •
              graphGlGen x (speciesShiftPerm N c A) (holeIdx N)) *
            graphGlGen y (speciesShiftPerm N c B) A from fun A B ↦ by
        rw [← mul_assoc, mul_assoc (graphGlGen x (speciesShiftPerm N c A) B),
          graphGlGen_comm_of_ne hxy.symm, ← mul_assoc, ← sub_mul, graphGlGen_comm_same]
        simp only [speciesShiftPerm_eq_holeIdx_iff], sub_mul, sum_sub_distrib, ite_smul,
        one_smul, zero_smul, ite_mul, zero_mul]
      exact congrArg₂ (· - ·) (by simp) (by rw [sum_comm]; simp)
    have hy_sum : (graphGlGen (ν := ν) y (speciesIdx d) (holeIdx N) * K -
        K * graphGlGen y (speciesIdx d) (holeIdx N)) =
        ∑ A : Fin N, graphGlGen x (speciesShiftPerm N c A) (holeIdx N) *
            graphGlGen y (speciesIdx d) A -
          ∑ B : Fin N, graphGlGen x (speciesShiftPerm N c (speciesIdx d)) B *
            graphGlGen y (speciesShiftPerm N c B) (holeIdx N) := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      simp_rw [mul_sum, sum_mul, ← sum_sub_distrib, show ∀ A B : Fin N,
          graphGlGen (ν := ν) y (speciesIdx d) (holeIdx N) *
              (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A) -
            (graphGlGen x (speciesShiftPerm N c A) B * graphGlGen y (speciesShiftPerm N c B) A) *
              graphGlGen y (speciesIdx d) (holeIdx N) =
          graphGlGen x (speciesShiftPerm N c A) B *
            ((if B = holeIdx N then (1 : ℝ) else 0) • graphGlGen y (speciesIdx d) A -
              (if speciesIdx d = A then (1 : ℝ) else 0) •
                graphGlGen y (speciesShiftPerm N c B) (holeIdx N)) from fun A B ↦ by
        rw [← mul_assoc, graphGlGen_comm_of_ne hxy.symm, mul_assoc, mul_assoc, ← mul_sub,
          graphGlGen_comm_same]
        simp only [speciesShiftPerm_eq_holeIdx_iff], mul_sub, sum_sub_distrib, ite_smul,
        one_smul, zero_smul, mul_ite, mul_zero]
      exact congrArg₂ (· - ·) (by rw [sum_comm]; simp) (by simp)
    rw [show (graphGlGen (ν := ν) x (speciesIdx d) (holeIdx N) +
          graphGlGen y (speciesIdx d) (holeIdx N)) * K -
        K * (graphGlGen x (speciesIdx d) (holeIdx N) + graphGlGen y (speciesIdx d) (holeIdx N)) =
        (graphGlGen x (speciesIdx d) (holeIdx N) * K -
          K * graphGlGen x (speciesIdx d) (holeIdx N)) +
        (graphGlGen y (speciesIdx d) (holeIdx N) * K -
          K * graphGlGen y (speciesIdx d) (holeIdx N)) by simp only [add_mul, mul_add]; abel,
      hx_sum, hy_sum]; abel
  let sh : Fin (N - 1) ≃ Fin (N - 1) :=
    ⟨speciesShiftSpecies c, speciesShiftSpeciesInv c,
      speciesShiftSpecies_left_inv c, speciesShiftSpecies_right_inv c⟩
  have hc1 : (∑ d : Fin (N - 1), ∑ B : Fin N,
      graphGlGen (ν := ν) x (speciesShiftPerm N c (speciesIdx d)) B *
        graphGlGen y (speciesShiftPerm N c B) (holeIdx N)) =
      ∑ d : Fin (N - 1), ∑ B : Fin N,
        graphGlGen x (speciesIdx d) B * graphGlGen y (speciesShiftPerm N c B) (holeIdx N) := by
    simp_rw [speciesShiftPerm_speciesIdx]
    exact Equiv.sum_comp sh fun d ↦ ∑ B : Fin N,
      graphGlGen (ν := ν) x (speciesIdx d) B * graphGlGen y (speciesShiftPerm N c B) (holeIdx N)
  have hc2 : (∑ d : Fin (N - 1), ∑ A : Fin N,
      graphGlGen (ν := ν) x (speciesShiftPerm N c A) (holeIdx N) *
        graphGlGen y (speciesShiftPerm N c (speciesIdx d)) A) =
      ∑ d : Fin (N - 1), ∑ A : Fin N,
        graphGlGen x (speciesShiftPerm N c A) (holeIdx N) * graphGlGen y (speciesIdx d) A := by
    simp_rw [speciesShiftPerm_speciesIdx]
    exact Equiv.sum_comp sh fun d ↦ ∑ A : Fin N,
      graphGlGen (ν := ν) x (speciesShiftPerm N c A) (holeIdx N) * graphGlGen y (speciesIdx d) A
  have hK : S * K - K * S = 0 := by
    change (∑ d : Fin (N - 1), _) * K - K * ∑ d : Fin (N - 1), _ = 0
    rw [sum_mul, mul_sum, ← sum_sub_distrib]
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, hc1, hc2, sub_self, add_zero]
  rw [hK, hD, sub_zero]

/-- Coproduct exponential symmetry $[\mathcal{H}_{x,y}^c, \exp(E^x) \exp(E^y)] = 0$ for
$x \neq y$ (`main.tex:2128–2133`). -/
theorem stirringMutationEdgeHamiltonian_comm_exp_coproduct {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) {x y : V} (hxy : x ≠ y) :
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y *
        (siteLiftMatrix x (NormedSpace.exp siteRaisingSum) *
          siteLiftMatrix y (NormedSpace.exp siteRaisingSum)) =
      (siteLiftMatrix x (NormedSpace.exp siteRaisingSum) *
          siteLiftMatrix y (NormedSpace.exp siteRaisingSum)) *
        stirringMutationEdgeHamiltonian c x y := by
  rw [siteLiftMatrix_exp, siteLiftMatrix_exp,
    ← Matrix.exp_add_of_commute _ _ (siteLiftMatrix_comm_of_ne hxy _ _)]
  exact (Commute.exp_right (stirringMutationEdgeHamiltonian_comm_raisingSum c hxy)).eq

private lemma stirringMutation_transpose_mul_lift_aux {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} [NeZero N]
    (lift : V → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ →ₐ[ℝ]
      Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ)
    (hGl : ∀ z A B, lift z (siteGlGen (ν := ν) A B) = graphGlGen z A B)
    (hTrans : ∀ z A, (lift z A)ᵀ = lift z Aᵀ)
    (hComm : ∀ {u v}, u ≠ v → ∀ A B, lift u A * lift v B = lift v B * lift u A)
    (hExp : ∀ z, lift z (NormedSpace.exp (siteRaisingSum (N := N) (ν := ν))) =
      siteLiftMatrix z (NormedSpace.exp siteRaisingSum))
    (c : Fin (N - 2)) {x y : V} (hxy : x ≠ y) :
    (stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ *
        (lift x siteBulkDualityMatrix * lift y siteBulkDualityMatrix) =
      (lift x siteBulkDualityMatrix * lift y siteBulkDualityMatrix) *
        stirringMutationEdgeHamiltonian (revC N c) x y := by
  let c' := revC N c
  let Rxy := lift x (siteRevMatrix (N := N) (ν := ν)) * lift y siteRevMatrix
  let Lxy := lift x (siteRevMatrixInv (N := N) (ν := ν)) * lift y siteRevMatrixInv
  let Sxy := lift x (NormedSpace.exp (siteRaisingSum (N := N) (ν := ν))) *
    lift y (NormedSpace.exp siteRaisingSum)
  have hgen : ∀ {u v : V}, u ≠ v → ∀ A B : Fin N,
      (graphGlGen (ν := ν) u B A)ᵀ * (lift u siteRevMatrix * lift v siteRevMatrix) =
      (lift u siteRevMatrix * lift v siteRevMatrix) * graphGlGen u A B := fun huv A B ↦ by
    rw [← hGl _ B A, ← hGl _ A B, hTrans, ← mul_assoc, ← map_mul,
      siteGlGen_transpose_mul_siteRevMatrix, map_mul, mul_assoc,
      hComm huv (siteGlGen A B) siteRevMatrix, ← mul_assoc]
  have hpair : ∀ A₁ B₁ A₂ B₂ : Fin N, (graphGlGen x A₁ B₁ * graphGlGen y A₂ B₂)ᵀ * Rxy =
      Rxy * (graphGlGen x B₁ A₁ * graphGlGen y B₂ A₂) := fun A₁ B₁ A₂ B₂ ↦ by
    rw [transpose_mul, mul_assoc, hgen hxy, ← mul_assoc,
      show (graphGlGen y A₂ B₂)ᵀ * Rxy = Rxy * graphGlGen y B₂ A₂ by
        dsimp only [Rxy]; rw [hComm hxy, hgen (Ne.symm hxy) B₂ A₂],
      mul_assoc, graphGlGen_comm_of_ne (Ne.symm hxy) B₂ A₂ B₁ A₁]
  have hmul : (stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ * Rxy =
      Rxy * stirringMutationEdgeHamiltonian c' x y := by
    rw [stirringMutationEdgeHamiltonian_of_ne c hxy,
      stirringMutationEdgeHamiltonian_of_ne c' hxy, transpose_sum, sum_mul]
    simp_rw [transpose_sum, sum_mul, transpose_sub, sub_mul, hpair, ← mul_sub, ← mul_sum]
    refine congrArg (Rxy * ·) ?_; simp_rw [sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ rfl
    rw [show speciesShiftPerm N c' = (speciesShiftPerm N c).symm from
      (speciesShiftPerm_symm N c).symm, sum_comm]
    refine (Equiv.sum_comp (speciesShiftPerm N c).symm _).symm.trans (sum_congr rfl fun _ _ ↦
      (Equiv.sum_comp (speciesShiftPerm N c).symm _).symm.trans ?_)
    exact sum_congr rfl fun _ _ ↦ by simp only [Equiv.apply_symm_apply]
  have hinv : Lxy * Rxy = 1 := by
    dsimp only [Lxy, Rxy]; rw [mul_assoc, ← mul_assoc (lift y siteRevMatrixInv),
      hComm (Ne.symm hxy), mul_assoc, ← map_mul, siteRevMatrixInv_mul_siteRevMatrix,
      map_one, mul_one, ← map_mul, siteRevMatrixInv_mul_siteRevMatrix, map_one]
  have hinvR : Rxy * Lxy = 1 := by
    dsimp only [Lxy, Rxy]; rw [mul_assoc, ← mul_assoc (lift y siteRevMatrix),
      hComm (Ne.symm hxy), mul_assoc, ← map_mul, siteRevMatrix_mul_siteRevMatrixInv,
      map_one, mul_one, ← map_mul, siteRevMatrix_mul_siteRevMatrixInv, map_one]
  have hprod : lift x siteBulkDualityMatrix * lift y siteBulkDualityMatrix = Rxy * Sxy := by
    dsimp only [Rxy, Sxy]; rw [siteBulkDualityMatrix_def, map_mul, map_mul, mul_assoc,
      ← mul_assoc (lift x (NormedSpace.exp siteRaisingSum)), hComm hxy, mul_assoc, ← mul_assoc]
  rw [hprod, show (stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ =
      Rxy * stirringMutationEdgeHamiltonian c' x y * Lxy by rw [← hmul, mul_assoc, hinvR, mul_one]]
  calc (Rxy * stirringMutationEdgeHamiltonian c' x y * Lxy) * (Rxy * Sxy)
    _ = Rxy * (stirringMutationEdgeHamiltonian c' x y * (Lxy * Rxy) * Sxy) := by
        simp only [mul_assoc]
    _ = Rxy * (Sxy * stirringMutationEdgeHamiltonian c' x y) := by
        rw [hinv, mul_one, show Sxy = siteLiftMatrix x (NormedSpace.exp siteRaisingSum) *
            siteLiftMatrix y (NormedSpace.exp siteRaisingSum) by dsimp only [Sxy]; rw [hExp, hExp],
          stirringMutationEdgeHamiltonian_comm_exp_coproduct c' hxy]
    _ = Rxy * Sxy * stirringMutationEdgeHamiltonian c' x y := by simp only [mul_assoc]

/-- Two-site bulk intertwining
$(\mathcal{H}_{x,y}^c)^T (d_x \otimes d_y) = (d_x \otimes d_y) \mathcal{H}_{x,y}^{\mathrm{inv}(c)}$
for $x \neq y$. -/
theorem stirringMutationEdgeHamiltonian_transpose_mul_prod_siteBulkDualityMatrix {V : Type*}
    [Fintype V] [DecidableEq V] {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) {x y : V}
    (hxy : x ≠ y) :
    (stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ *
        (siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix) =
      (siteLiftMatrix x siteBulkDualityMatrix * siteLiftMatrix y siteBulkDualityMatrix) *
        stirringMutationEdgeHamiltonian ⟨N - 3 - c.1, by have := c.isLt; omega⟩ x y :=
  stirringMutation_transpose_mul_lift_aux siteLiftMatrix siteLiftMatrix_siteGlGen
    siteLiftMatrix_transpose (fun huv ↦ siteLiftMatrix_comm_of_ne huv) (fun _ ↦ rfl) c hxy

private noncomputable def rdGraphProdMatrix {V : Type*} [Fintype V] {N ν : ℕ}
    (M : V → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  Matrix.of fun n m ↦ ∏ z : V, M z (n z) (m z)

private lemma rdGraphProdMatrix_one {V : Type*} [Fintype V] {N ν : ℕ} :
    rdGraphProdMatrix
        (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) = 1 := by
  classical
  ext n m; simp only [rdGraphProdMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hnm : n = m; · subst hnm; simp
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hnm
  simp only [hnm, ↓reduceIte]; exact prod_eq_zero (mem_univ z) (by simp [hz])

private lemma rdGraphProdMatrix_mul {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    (M K : V → Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    rdGraphProdMatrix M * rdGraphProdMatrix K = rdGraphProdMatrix (fun z ↦ M z * K z) := by
  ext n m; simp only [Matrix.mul_apply, rdGraphProdMatrix, Matrix.of_apply, ← prod_mul_distrib]
  exact (Fintype.prod_sum fun z s ↦ M z (n z) s * K z s (m z)).symm

private lemma rdSiteLift_apply {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V)
    (A : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) (n m : StirringConfig V N ν) :
    rdGraphProdMatrix (Function.update (fun _ : V ↦
        (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) x A) n m =
      A (n x) (m x) * ∏ z ∈ univ.erase x, if n z = m z then (1 : ℝ) else 0 := by
  simp only [rdGraphProdMatrix, Matrix.of_apply]
  rw [← mul_prod_erase univ _ (mem_univ x), Function.update_self]
  exact congrArg _ (prod_congr rfl fun z hz ↦ by
    rw [Function.update_of_ne (ne_of_mem_erase hz), Matrix.one_apply])

private noncomputable def rdSiteLift {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V) :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ →ₐ[ℝ]
      Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ where
  toFun A := rdGraphProdMatrix (Function.update (fun _ : V ↦
    (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)) x A)
  map_one' := by rw [Function.update_eq_self, rdGraphProdMatrix_one]
  map_mul' A B := by
    rw [rdGraphProdMatrix_mul]; congr 1; ext z; by_cases hzx : z = x <;> simp [hzx]
  map_zero' := by ext n m; simp [rdSiteLift_apply]
  map_add' A B := by ext n m; simp [rdSiteLift_apply, add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← rdGraphProdMatrix_one]
    ext n m; rw [Matrix.smul_apply, smul_eq_mul, rdSiteLift_apply,
      show rdGraphProdMatrix (fun _ : V ↦ (1 : Matrix (SiteOccupation N ν) _ ℝ)) =
        rdGraphProdMatrix (Function.update (fun _ ↦ 1) x 1) by rw [Function.update_eq_self],
      rdSiteLift_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

private lemma rdSiteLift_transpose {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V)
    (A : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    (rdSiteLift x A)ᵀ = rdSiteLift x Aᵀ := by
  ext n m; change rdGraphProdMatrix _ m n = rdGraphProdMatrix _ n m
  rw [rdSiteLift_apply, rdSiteLift_apply, transpose_apply]
  exact congrArg _ (prod_congr rfl fun z _ ↦ by simp [eq_comm])

private lemma rdSiteLift_siteGlGen {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V)
    (A B : Fin N) : rdSiteLift x (siteGlGen (ν := ν) A B) = graphGlGen x A B := by
  ext m n; change rdGraphProdMatrix _ m n = graphGlGen x A B m n
  rw [rdSiteLift_apply, siteGlGen_apply, graphGlGen_apply]
  by_cases h : m = replaceSite n x A B
  · subst h; rw [replaceSite_same, ite_true rfl, ite_true rfl,
      prod_eq_one fun z hz ↦ by simp [replaceSite_of_ne n (ne_of_mem_erase hz)], mul_one]
  · rw [ite_false h]
    by_cases hx : m x = siteTransfer (n x) A B
    · have hex : ∃ z ∈ univ.erase x, m z ≠ n z := by
        by_contra hall; push Not at hall; refine h (funext fun w ↦ ?_)
        by_cases hwx : w = x; · subst hwx; simpa using hx
        simpa [hwx] using hall w (mem_erase.mpr ⟨hwx, mem_univ w⟩)
      rcases hex with ⟨z, hz, hne⟩; rw [prod_eq_zero hz (by simp [hne]), mul_zero]
    · simp [hx]

private lemma rdSiteLift_comm_of_ne {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    {x y : V} (hxy : x ≠ y) (A B : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ) :
    rdSiteLift x A * rdSiteLift y B = rdSiteLift y B * rdSiteLift x A := by
  change rdGraphProdMatrix _ * rdGraphProdMatrix _ = rdGraphProdMatrix _ * rdGraphProdMatrix _
  rw [rdGraphProdMatrix_mul, rdGraphProdMatrix_mul]; congr 1; ext z
  by_cases hzx : z = x; · subst hzx; simp [hxy]
  by_cases hzy : z = y <;> simp [hzx, hzy, Ne.symm hxy]

private lemma rdSiteLift_exp_siteRaisingSum {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (x : V) :
    rdSiteLift (V := V) x (NormedSpace.exp (siteRaisingSum (N := N) (ν := ν))) =
      siteLiftMatrix x (NormedSpace.exp siteRaisingSum) := by
  have hexp : rdSiteLift (V := V) x (NormedSpace.exp (siteRaisingSum (N := N) (ν := ν))) =
      NormedSpace.exp (rdSiteLift x siteRaisingSum) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.map_exp (rdSiteLift x)
      (rdSiteLift x).toLinearMap.continuous_of_finiteDimensional siteRaisingSum
  rw [hexp, siteLiftMatrix_exp, siteRaisingSum_def, map_sum, map_sum]
  congr 1; exact sum_congr rfl fun a _ ↦ by rw [rdSiteLift_siteGlGen, siteLiftMatrix_siteGlGen]

/-- Full-graph intertwining for a single $c$-summand:
$(\mathcal{H}_{x,y}^c)^T D_{\mathrm{bulk}} =
D_{\mathrm{bulk}} \mathcal{H}_{x,y}^{\mathrm{inv}(c)}$. -/
theorem stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix {V : Type*}
    [Fintype V] [DecidableEq V] {N ν : ℕ} [NeZero N] (c : Fin (N - 2)) (x y : V) :
    (stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ *
        graphBulkDualityMatrix =
      graphBulkDualityMatrix *
        stirringMutationEdgeHamiltonian ⟨N - 3 - c.1, by have := c.isLt; omega⟩ x y := by
  by_cases hxy : x = y; · subst hxy; simp
  let c' := revC N c
  have hd_prod := stirringMutation_transpose_mul_lift_aux
    (rdSiteLift (V := V) (N := N) (ν := ν)) rdSiteLift_siteGlGen rdSiteLift_transpose
    (fun huv ↦ rdSiteLift_comm_of_ne huv) rdSiteLift_exp_siteRaisingSum c hxy
  let rest := rdGraphProdMatrix fun z : V ↦
    if z = x ∨ z = y then (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)
    else siteBulkDualityMatrix
  have hfac : graphBulkDualityMatrix (V := V) (N := N) (ν := ν) =
      (rdSiteLift x siteBulkDualityMatrix * rdSiteLift y siteBulkDualityMatrix) * rest := by
    rw [graphBulkDualityMatrix_def]
    change rdGraphProdMatrix _ = (rdGraphProdMatrix _ * rdGraphProdMatrix _) * rdGraphProdMatrix _
    rw [rdGraphProdMatrix_mul, rdGraphProdMatrix_mul]; congr 1; ext z
    by_cases hzx : z = x; · subst hzx; simp [hxy]
    by_cases hzy : z = y <;> simp [hzx, hzy, Ne.symm hxy]
  have hcomm_z : ∀ {z : V}, (z = x ∨ z = y) → ∀ A B : Fin N,
      rest * graphGlGen z A B = graphGlGen z A B * rest := fun {z} hz A B ↦ by
    rw [← rdSiteLift_siteGlGen]
    change rdGraphProdMatrix _ * rdGraphProdMatrix _ = rdGraphProdMatrix _ * rdGraphProdMatrix _
    rw [rdGraphProdMatrix_mul, rdGraphProdMatrix_mul]; congr 1; ext w
    by_cases hzw : w = z; · subst hzw; simp [hz]
    simp [hzw]
  have hcomm_H : stirringMutationEdgeHamiltonian c' x y * rest =
      rest * stirringMutationEdgeHamiltonian c' x y := by
    rw [stirringMutationEdgeHamiltonian_of_ne c' hxy]
    simp only [mul_sum, sum_mul, mul_sub, sub_mul]
    refine sum_congr rfl fun A _ ↦ sum_congr rfl fun B _ ↦ congrArg₂ (· - ·) ?_ ?_ <;>
      rw [mul_assoc, ← hcomm_z (Or.inr rfl), ← mul_assoc, ← hcomm_z (Or.inl rfl), mul_assoc]
  rw [hfac, ← mul_assoc, hd_prod, mul_assoc, hcomm_H, ← mul_assoc]; rfl

/-- Summed bulk duality intertwining (`\eqref{cDualityRelation}` repaired):
$(\sum_{c=1}^{N-2} \mathcal{H}_{x,y}^c)^T D_{\mathrm{bulk}} =
D_{\mathrm{bulk}} \sum_{c=1}^{N-2} \mathcal{H}_{x,y}^c$. -/
theorem sum_stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix {V : Type*}
    [Fintype V] [DecidableEq V] {N ν : ℕ} [NeZero N] (x y : V) :
    (∑ c : Fin (N - 2), stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)ᵀ *
        graphBulkDualityMatrix =
      graphBulkDualityMatrix *
        ∑ c : Fin (N - 2), stirringMutationEdgeHamiltonian c x y := by
  rw [transpose_sum, sum_mul, mul_sum, ← Equiv.sum_comp (revC N) (fun c ↦ graphBulkDualityMatrix *
    stirringMutationEdgeHamiltonian (V := V) (N := N) (ν := ν) c x y)]
  exact sum_congr rfl fun c _ ↦
    stirringMutationEdgeHamiltonian_transpose_mul_graphBulkDualityMatrix c x y

private noncomputable def singlePureMutationHamiltonian {N ν : ℕ} :
    Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ :=
  ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    (siteGlGen (speciesIdx b) (speciesIdx a) - siteGlGen (speciesIdx a) (speciesIdx a))

private lemma singlePureMutationHamiltonian_comm_siteRaisingSum {N ν : ℕ} [NeZero N] :
    singlePureMutationHamiltonian (N := N) (ν := ν) * siteRaisingSum =
      siteRaisingSum * singlePureMutationHamiltonian := by
  symm; refine sub_eq_zero.mp ?_
  rw [singlePureMutationHamiltonian, siteRaisingSum_def, sum_mul, mul_sum, ← sum_sub_distrib]
  have hcomm : ∀ d a b : Fin (N - 1),
      siteGlGen (ν := ν) (speciesIdx d) (holeIdx N) *
          (siteGlGen (speciesIdx b) (speciesIdx a) - siteGlGen (speciesIdx a) (speciesIdx a)) -
        (siteGlGen (speciesIdx b) (speciesIdx a) - siteGlGen (speciesIdx a) (speciesIdx a)) *
          siteGlGen (speciesIdx d) (holeIdx N) =
      if a = d then siteGlGen (speciesIdx d) (holeIdx N) - siteGlGen (speciesIdx b) (holeIdx N)
      else 0 := fun d a b ↦ by
    rw [mul_sub, sub_mul, sub_sub_sub_comm, siteGlGen_comm, siteGlGen_comm]
    simp only [speciesIdx_ne_holeIdx, ↓reduceIte, zero_smul, zero_sub, speciesIdx_injective.eq_iff]
    by_cases had : a = d
    · subst had; simp [sub_eq_add_neg, add_comm]
    · simp [had, Ne.symm had]
  simp_rw [mul_sum, sum_mul, ← sum_sub_distrib, hcomm]; rw [sum_comm]
  have hinner : ∀ a : Fin (N - 1),
      (∑ d : Fin (N - 1), ∑ b : Fin (N - 1), if a = d then
        siteGlGen (ν := ν) (speciesIdx d) (holeIdx N) - siteGlGen (speciesIdx b) (holeIdx N)
        else 0) = (N - 1) • siteGlGen (speciesIdx a) (holeIdx N) -
          ∑ b : Fin (N - 1), siteGlGen (speciesIdx b) (holeIdx N) := fun a ↦ by
    rw [sum_eq_single a (fun d _ hda ↦ sum_eq_zero fun b _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd h.symm hda) (fun h ↦ (h (mem_univ a)).elim)]
    simp [sum_sub_distrib, sum_const]
  simp_rw [hinner, sum_sub_distrib, ← smul_sum, sum_const, card_fin, sub_self]

private lemma pureMutation_eq_lift {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ} (x : V)
    (lift : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ →ₐ[ℝ]
      Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ)
    (hGl : ∀ A B, lift (siteGlGen A B) = graphGlGen x A B) :
    pureMutationSiteHamiltonian (V := V) (N := N) (ν := ν) x =
      lift singlePureMutationHamiltonian := by
  rw [pureMutationSiteHamiltonian, singlePureMutationHamiltonian]
  simp_rw [map_sum, map_sub, hGl]

/-- Single-site pure-mutation commutation $[\mathcal{H}_x^m, \exp(E^x)] = 0$ (`main.tex:2134–2137`,
repaired to sum over `Fin (N - 1)`). -/
theorem pureMutationSiteHamiltonian_comm_exp {V : Type*} [Fintype V] [DecidableEq V] {N ν : ℕ}
    [NeZero N] (x : V) :
    pureMutationSiteHamiltonian (V := V) (N := N) (ν := ν) x *
        siteLiftMatrix x (NormedSpace.exp siteRaisingSum) =
      siteLiftMatrix x (NormedSpace.exp siteRaisingSum) * pureMutationSiteHamiltonian x := by
  rw [pureMutation_eq_lift x (siteLiftMatrix x) (siteLiftMatrix_siteGlGen x), ← map_mul, ← map_mul]
  exact congrArg (siteLiftMatrix x)
    (Commute.exp_right singlePureMutationHamiltonian_comm_siteRaisingSum).eq

private lemma singlePureMutationHamiltonian_transpose_mul_siteBulkDualityMatrix {N ν : ℕ}
    [NeZero N] :
    (singlePureMutationHamiltonian (N := N) (ν := ν))ᵀ * siteBulkDualityMatrix =
      siteBulkDualityMatrix * singlePureMutationHamiltonian := by
  have hR : (singlePureMutationHamiltonian (N := N) (ν := ν))ᵀ * siteRevMatrix =
      siteRevMatrix * singlePureMutationHamiltonian := by
    rw [singlePureMutationHamiltonian, transpose_sum, sum_mul, mul_sum]
    simp_rw [transpose_sum, sum_mul, mul_sum, transpose_sub, sub_mul, mul_sub,
      siteGlGen_transpose_mul_siteRevMatrix, sum_sub_distrib, ← mul_sum, ← mul_sub]
    exact congrArg (siteRevMatrix * ·) (congrArg₂ (· - ·) sum_comm rfl)
  have hexp : NormedSpace.exp (siteRaisingSum (N := N) (ν := ν)) *
      NormedSpace.exp (-siteRaisingSum) = 1 := by
    simpa using (Matrix.exp_add_smul (siteRaisingSum (N := N) (ν := ν)) 1 (-1)).symm
  have hconj : NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
      singlePureMutationHamiltonian * NormedSpace.exp siteRaisingSum =
      singlePureMutationHamiltonian := by
    rw [mul_assoc, (Commute.exp_right singlePureMutationHamiltonian_comm_siteRaisingSum).eq,
      ← mul_assoc, show NormedSpace.exp (-siteRaisingSum (N := N) (ν := ν)) *
        NormedSpace.exp siteRaisingSum = 1 by
        simpa using (Matrix.exp_add_smul (siteRaisingSum (N := N) (ν := ν)) (-1) 1).symm, one_mul]
  rw [siteBulkDualityMatrix_def, ← mul_assoc, hR]
  calc siteRevMatrix * singlePureMutationHamiltonian * NormedSpace.exp siteRaisingSum
    _ = siteRevMatrix * (NormedSpace.exp siteRaisingSum * NormedSpace.exp (-siteRaisingSum)) *
          singlePureMutationHamiltonian * NormedSpace.exp siteRaisingSum := by rw [hexp, mul_one]
    _ = siteRevMatrix * NormedSpace.exp siteRaisingSum * (NormedSpace.exp (-siteRaisingSum) *
          singlePureMutationHamiltonian * NormedSpace.exp siteRaisingSum) := by
        simp only [mul_assoc]
    _ = _ := by rw [hconj]

/-- Full-graph pure-mutation duality intertwining (`\eqref{mDualityRelation}`):
$(\mathcal{H}_x^m)^T D_{\mathrm{bulk}} = D_{\mathrm{bulk}} \mathcal{H}_x^m$. -/
theorem pureMutationSiteHamiltonian_transpose_mul_graphBulkDualityMatrix {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} [NeZero N] (x : V) :
    (pureMutationSiteHamiltonian (V := V) (N := N) (ν := ν) x)ᵀ * graphBulkDualityMatrix =
      graphBulkDualityMatrix * pureMutationSiteHamiltonian x := by
  rw [pureMutation_eq_lift x (rdSiteLift x) (rdSiteLift_siteGlGen x)]
  let rest := rdGraphProdMatrix fun z : V ↦
    if z = x then (1 : Matrix (SiteOccupation N ν) (SiteOccupation N ν) ℝ)
    else siteBulkDualityMatrix
  have hfac : graphBulkDualityMatrix (V := V) (N := N) (ν := ν) =
      rdSiteLift x siteBulkDualityMatrix * rest := by
    rw [graphBulkDualityMatrix_def]
    change rdGraphProdMatrix (fun _ : V ↦ siteBulkDualityMatrix) =
      rdGraphProdMatrix _ * rdGraphProdMatrix _
    rw [rdGraphProdMatrix_mul]; congr 1; ext z; by_cases hzx : z = x <;> simp [hzx]
  have hcomm : rdSiteLift x singlePureMutationHamiltonian * rest =
      rest * rdSiteLift x singlePureMutationHamiltonian := by
    change rdGraphProdMatrix _ * rdGraphProdMatrix _ = rdGraphProdMatrix _ * rdGraphProdMatrix _
    rw [rdGraphProdMatrix_mul, rdGraphProdMatrix_mul]; congr 1; ext z
    by_cases hzx : z = x <;> simp [hzx]
  rw [rdSiteLift_transpose, hfac, ← mul_assoc, ← map_mul,
    singlePureMutationHamiltonian_transpose_mul_siteBulkDualityMatrix, map_mul, mul_assoc, hcomm,
    ← mul_assoc]

end RdLieIntertwining

end Papers.arxiv_2312_15532
