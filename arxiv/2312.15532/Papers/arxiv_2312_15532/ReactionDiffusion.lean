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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2312_15532.AbsorbingDuality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-!
# Multispecies Reaction-Diffusion Process and Closed Linear Density ODEs

Formalizes Section 5.3.1 and Appendix D of
Francesco Casini, Rouven Frassek, and Cristian Giardinà, *Duality for the multispecies stirring
process with open boundaries* (`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.rdSiteOccupObs`,
  `Papers.arxiv_2312_15532.rdAverageDensity`,
  `Papers.arxiv_2312_15532.rdDiscreteLaplacian`,
  `Papers.arxiv_2312_15532.rdAverageDensity_hasDerivAt`: single-site species observable
  evolution (`\eqref{EE-density}`) and discrete chain Laplacian $\Delta_L$.
- `Papers.arxiv_2312_15532.speciesShiftSpecies`,
  `Papers.arxiv_2312_15532.speciesShiftPerm`,
  `Papers.arxiv_2312_15532.speciesShiftSpeciesEquivOther`: cyclic species shift permutation
  $h_c$ and its inverse bijection onto other species.
- `Papers.arxiv_2312_15532.stirringMutateSites`,
  `Papers.arxiv_2312_15532.stirringMutationEdgeGeneratorLinear`,
  `Papers.arxiv_2312_15532.pureMutationSiteGeneratorLinear`,
  `Papers.arxiv_2312_15532.rdGeneratorLinear`, `Papers.arxiv_2312_15532.rdGeneratorMatrix`,
  `Papers.arxiv_2312_15532.isMarkovGenerator_rdGeneratorMatrix`: stirring-mutation,
  pure-mutation, and full open-chain reaction-diffusion Markov generators.
- `Papers.arxiv_2312_15532.rdBoundaryRates`,
  `Papers.arxiv_2312_15532.rdBoundaryRates_nonneg`,
  `Papers.arxiv_2312_15532.rdBoundaryDensityFromRates`,
  `Papers.arxiv_2312_15532.rdBoundaryDensityFromRates_rdBoundaryRates`,
  `Papers.arxiv_2312_15532.rdBoundaryRates_rdBoundaryDensityFromRates`: boundary density-to-rate
  map `\eqref{boundaryParamRD}`, exact total reservoir rate, and repaired inverse for $N \ge 2$.
- `Papers.arxiv_2312_15532.rdAverageDensity_hasDerivAt_nSpecies`,
  `Papers.arxiv_2312_15532.rdAverageDensity_hasDerivAt_twoSpecies`,
  `Papers.arxiv_2312_15532.not_totalReservoirRate_rdBoundaryRates_paper`,
  `Papers.arxiv_2312_15532.not_rdBoundaryDensity_paper_formula`,
  `Papers.arxiv_2312_15532.not_rdPaperEdgeGen_differenceEquation`,
  `Papers.arxiv_2312_15532.not_rdPaperBondMutation_rightBoundary`: Appendix D observable
  actions, closed $(N - 1)$-species and 2-species linear RD ODEs, and Errata #5 counterexamples.

## Source correspondence

- Section 5.3.1 (`\label{Subsection-RD}`, `main.tex:1990–2070`): `\eqref{EE-density}`,
  `\eqref{2SpeciesRD}`, `\eqref{NSpeciesRD}`, `\eqref{RDGenerator}`, `\eqref{edgeGeneratorRD}`,
  cyclic shift $h_c$, `\eqref{boundaryParamRD}`, `\eqref{DifferenceEquation}`, and
  `\eqref{actionBDLine}`.
- Appendix D (`\label{appendix-RD}`, `main.tex:2295–2354`): `\eqref{actionGraphRD}` and
  `\eqref{actionBoudaryRD}`.

## Formalization Notes

- Repaired bulk bond rates (dropping the spurious extra $\nu$ factor in `\eqref{edgeGeneratorRD}`
  at `main.tex:2023`), full sitewise pure mutation including site $L$ (`main.tex:2023, 2048`),
  total reservoir rate $\nu(\sigma_{11} + (N - 2)\sigma_{12})$ (`main.tex:2059`), and $N \ge 4$
  inverse density formula (`main.tex:2057`), each paired with a counterexample theorem.
-/
public section
namespace Papers.arxiv_2312_15532
open Finset BigOperators Matrix ProbabilityTheory

private lemma ite_true {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := ite_eq_left_of_eq_true _ _ (eq_true h)
private lemma ite_false {α : Type*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := ite_eq_right_of_eq_false _ _ (eq_false h)
private lemma dite_true {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : c) :
    dite c t e = t h := dite_eq_left_of_eq_true (eq_true h)
private lemma dite_false {α : Type*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    dite c t e = e h := dite_eq_right_of_eq_false (eq_false h)

/-! ### 1. Observable expectation evolution and discrete Laplacian -/
section EvolutionEquation
variable {L N ν : ℕ}
/-- Single-site species occupation observable $n_a^x(\mathbf{n})$. -/
def rdSiteOccupObs (x : Fin L) (a : Fin (N - 1)) : StirringConfig (Fin L) N ν → ℝ :=
  fun n ↦ (n x (speciesIdx a) : ℝ)
theorem rdSiteOccupObs_def (x : Fin L) (a : Fin (N - 1)) :
    rdSiteOccupObs (ν := ν) x a = fun n ↦ (n x (speciesIdx a) : ℝ) := by rfl
@[simp, grind =] theorem rdSiteOccupObs_apply (x : Fin L) (a : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) : rdSiteOccupObs x a n = (n x (speciesIdx a) : ℝ) := by rfl
/-- Time derivative of observable expectations under a finite-state CTMC (`\eqref{EE-density}`). -/
theorem rdExpectedObservable_hasDerivAt {S : Type*} [Fintype S] [DecidableEq S]
    (Q : Matrix S S ℝ) (μ₀ f : S → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ dotProduct (μ₀ ᵥ* NormedSpace.exp (u • Q)) f)
      (dotProduct (μ₀ ᵥ* NormedSpace.exp (t • Q)) (Q *ᵥ f)) t := by
  open scoped Matrix.Norms.Operator in
  let Llin : Matrix S S ℝ →ₗ[ℝ] ℝ :=
    ⟨⟨fun M ↦ dotProduct (μ₀ ᵥ* M) f, fun _ _ ↦ by simp [Matrix.vecMul_add]⟩,
      fun _ _ ↦ by simp [Matrix.vecMul_smul]⟩
  let L : Matrix S S ℝ →L[ℝ] ℝ := ⟨Llin, Llin.continuous_of_finiteDimensional⟩
  refine (L.hasFDerivAt.comp_hasDerivAt t (Matrix.hasDerivAt_exp_smul Q t)).congr_deriv ?_
  change dotProduct (μ₀ ᵥ* (NormedSpace.exp (t • Q) * Q)) f = _
  rw [← Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec]
/-- Average species density $\rho_a(x, t) = \mathbb{E}_{\mu_0}[n_a^x(t)]$. -/
noncomputable def rdAverageDensity
    (Q : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ)
    (μ₀ : StirringConfig (Fin L) N ν → ℝ) (x : Fin L) (a : Fin (N - 1)) (t : ℝ) : ℝ :=
  dotProduct (μ₀ ᵥ* NormedSpace.exp (t • Q)) (rdSiteOccupObs x a)
theorem rdAverageDensity_def
    (Q : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ)
    (μ₀ : StirringConfig (Fin L) N ν → ℝ) (x : Fin L) (a : Fin (N - 1)) (t : ℝ) :
    rdAverageDensity Q μ₀ x a t =
      dotProduct (μ₀ ᵥ* NormedSpace.exp (t • Q)) (rdSiteOccupObs x a) := by rfl
/-- Evolution equation `\eqref{EE-density}` specialized to $\rho_a(x, t)$. -/
theorem rdAverageDensity_hasDerivAt
    (Q : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ)
    (μ₀ : StirringConfig (Fin L) N ν → ℝ) (x : Fin L) (a : Fin (N - 1)) (t : ℝ) :
    HasDerivAt (rdAverageDensity Q μ₀ x a)
      (dotProduct (μ₀ ᵥ* NormedSpace.exp (t • Q)) (Q *ᵥ rdSiteOccupObs x a)) t :=
  rdExpectedObservable_hasDerivAt Q μ₀ (rdSiteOccupObs x a) t
/-- Discrete chain Laplacian $\Delta_L u(x) = u(x+1) + u(x-1) - 2 u(x)$ with boundary values. -/
def rdDiscreteLaplacian (uLeft uRight : ℝ) (u : Fin L → ℝ) (x : Fin L) : ℝ :=
  (if _ : x.1 = 0 then uLeft else u ⟨x.1 - 1, by omega⟩) +
    (if _ : x.1 + 1 = L then uRight else u ⟨x.1 + 1, by omega⟩) - 2 * u x
theorem rdDiscreteLaplacian_def (uLeft uRight : ℝ) (u : Fin L → ℝ) (x : Fin L) :
    rdDiscreteLaplacian uLeft uRight u x = (if _ : x.1 = 0 then uLeft else u ⟨x.1 - 1, by omega⟩) +
      (if _ : x.1 + 1 = L then uRight else u ⟨x.1 + 1, by omega⟩) - 2 * u x := by rfl
theorem rdDiscreteLaplacian_interior (uLeft uRight : ℝ) (u : Fin L → ℝ) {x : Fin L}
    (hx0 : 0 < x.1) (hxL : x.1 + 1 < L) :
    rdDiscreteLaplacian uLeft uRight u x = u ⟨x.1 + 1, hxL⟩ + u ⟨x.1 - 1, by omega⟩ - 2 * u x := by
  rw [rdDiscreteLaplacian_def, dite_false (by omega), dite_false (by omega)]; ring
theorem rdDiscreteLaplacian_left (hL : 2 ≤ L) (uLeft uRight : ℝ) (u : Fin L → ℝ) :
    rdDiscreteLaplacian uLeft uRight u ⟨0, by omega⟩ =
      uLeft - 2 * u ⟨0, by omega⟩ + u ⟨1, by omega⟩ := by
  rw [rdDiscreteLaplacian_def, dite_true (rfl : (⟨0, by omega⟩ : Fin L).1 = 0),
    dite_false (by dsimp; omega : (⟨0, by omega⟩ : Fin L).1 + 1 ≠ L)]; ring
theorem rdDiscreteLaplacian_right (hL : 2 ≤ L) (uLeft uRight : ℝ) (u : Fin L → ℝ) :
    rdDiscreteLaplacian uLeft uRight u ⟨L - 1, by omega⟩ =
      uRight - 2 * u ⟨L - 1, by omega⟩ + u ⟨L - 2, by omega⟩ := by
  rw [rdDiscreteLaplacian_def, dite_false (by dsimp; omega : (⟨L - 1, by omega⟩ : Fin L).1 ≠ 0),
    dite_true (by dsimp; omega : (⟨L - 1, by omega⟩ : Fin L).1 + 1 = L),
    show (⟨(⟨L - 1, by omega⟩ : Fin L).1 - 1, by omega⟩ : Fin L) = ⟨L - 2, by omega⟩ from
      Fin.ext (by dsimp; omega)]; ring
end EvolutionEquation

/-! ### 2. Cyclic species shift permutation $h_c$ -/
section CyclicShift
/-- Cyclic shift on particle species `Fin (N - 1)` by $c' = c + 1 \in \{1, \dots, N - 2\}$. -/
def speciesShiftSpecies {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) : Fin (N - 1) :=
  ⟨(a.1 + (c.1 + 1)) % (N - 1), Nat.mod_lt _ (by have := c.isLt; omega)⟩
@[simp, grind =] theorem speciesShiftSpecies_val {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) :
    (speciesShiftSpecies c a).1 = (a.1 + (c.1 + 1)) % (N - 1) := by rfl
/-- Inverse cyclic shift on particle species `Fin (N - 1)`, with index `N - 3 - c.1`. -/
def speciesShiftSpeciesInv {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) : Fin (N - 1) :=
  speciesShiftSpecies ⟨N - 3 - c.1, by have := c.isLt; omega⟩ a
theorem speciesShiftSpeciesInv_eq {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) :
    speciesShiftSpeciesInv c a =
      speciesShiftSpecies ⟨N - 3 - c.1, by have := c.isLt; omega⟩ a := by rfl
private lemma add_mod_sub_eq {a c M : ℕ} (hge : M ≤ a + c) (hlt : a + c - M < M) :
    (a + c) % M = a + c - M := by
  conv_lhs => rw [show a + c = (a + c - M) + M by omega]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
theorem speciesShiftSpecies_left_inv {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) :
    speciesShiftSpeciesInv c (speciesShiftSpecies c a) = a := by
  ext; simp only [speciesShiftSpeciesInv_eq, speciesShiftSpecies_val, Nat.mod_add_mod]
  rw [show a.1 + (c.1 + 1) + (N - 3 - c.1 + 1) = a.1 + (N - 1) by have := c.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
theorem speciesShiftSpecies_right_inv {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) :
    speciesShiftSpecies c (speciesShiftSpeciesInv c a) = a := by
  ext; simp only [speciesShiftSpeciesInv_eq, speciesShiftSpecies_val, Nat.mod_add_mod]
  rw [show a.1 + (N - 3 - c.1 + 1) + (c.1 + 1) = a.1 + (N - 1) by have := c.isLt; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
theorem speciesShiftSpecies_ne_self {N : ℕ} (c : Fin (N - 2)) (a : Fin (N - 1)) :
    speciesShiftSpecies c a ≠ a := by
  intro h; have hv := congrArg Fin.val h; rw [speciesShiftSpecies_val] at hv
  have := c.isLt; have := a.isLt; by_cases hlt : a.1 + (c.1 + 1) < N - 1
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [add_mod_sub_eq (by omega) (by omega)] at hv; omega
private def speciesShiftFun (N : ℕ) [NeZero N] (c : Fin (N - 2)) (A : Fin N) : Fin N :=
  if h : A.1 < N - 1 then speciesIdx (speciesShiftSpecies c ⟨A.1, h⟩) else holeIdx N
private lemma speciesShiftFun_left_inv (N : ℕ) [NeZero N] (c : Fin (N - 2)) (A : Fin N) :
    speciesShiftFun N ⟨N - 3 - c.1, by have := c.isLt; omega⟩ (speciesShiftFun N c A) = A := by
  by_cases hA : A.1 < N - 1
  · rw [show speciesShiftFun N c A = speciesIdx (speciesShiftSpecies c ⟨A.1, hA⟩) from
      dite_true hA, speciesShiftFun,
      dite_true (show (speciesIdx (speciesShiftSpecies c ⟨A.1, hA⟩)).1 < N - 1 from
        (speciesShiftSpecies c ⟨A.1, hA⟩).isLt)]
    have hinv := speciesShiftSpecies_left_inv c ⟨A.1, hA⟩; rw [speciesShiftSpeciesInv_eq] at hinv
    exact Fin.ext (by simpa [val_speciesIdx] using congrArg Fin.val hinv)
  · rw [show speciesShiftFun N c A = holeIdx N from dite_false hA, speciesShiftFun,
      dite_false (by simp : ¬ (holeIdx N).1 < N - 1)]
    ext; simp only [val_holeIdx]; have := A.isLt; omega
/-- Cyclic species permutation $h_c : \mathrm{Fin}\, N \simeq \mathrm{Fin}\, N$ fixing holes. -/
def speciesShiftPerm (N : ℕ) [NeZero N] (c : Fin (N - 2)) : Equiv.Perm (Fin N) where
  toFun := speciesShiftFun N c
  invFun := speciesShiftFun N ⟨N - 3 - c.1, by have := c.isLt; omega⟩
  left_inv := speciesShiftFun_left_inv N c
  right_inv A := by
    have := c.isLt; have h := speciesShiftFun_left_inv N ⟨N - 3 - c.1, by omega⟩ A
    rwa [show (⟨N - 3 - (N - 3 - c.1), by omega⟩ : Fin (N - 2)) = c from
      Fin.ext (by dsimp; omega)] at h
@[simp, grind =] theorem speciesShiftPerm_speciesIdx {N : ℕ} [NeZero N] (c : Fin (N - 2))
    (a : Fin (N - 1)) :
    speciesShiftPerm N c (speciesIdx a) = speciesIdx (speciesShiftSpecies c a) := by
  change speciesShiftFun N c (speciesIdx a) = _
  rw [speciesShiftFun, dite_true (show (speciesIdx a).1 < N - 1 from a.isLt)]; rfl
@[simp, grind =] theorem speciesShiftPerm_holeIdx (N : ℕ) [NeZero N] (c : Fin (N - 2)) :
    speciesShiftPerm N c (holeIdx N) = holeIdx N := dite_false (by simp : ¬ (holeIdx N).1 < N - 1)
theorem speciesShiftPerm_symm (N : ℕ) [NeZero N] (c : Fin (N - 2)) :
    (speciesShiftPerm N c).symm = speciesShiftPerm N ⟨N - 3 - c.1, by have := c.isLt; omega⟩ := by
  ext A; rfl
@[simp] theorem speciesShiftPerm_symm_speciesIdx {N : ℕ} [NeZero N] (c : Fin (N - 2))
    (a : Fin (N - 1)) :
    (speciesShiftPerm N c).symm (speciesIdx a) = speciesIdx (speciesShiftSpeciesInv c a) := by
  rw [speciesShiftPerm_symm, speciesShiftPerm_speciesIdx, speciesShiftSpeciesInv_eq]
@[simp] theorem speciesShiftPerm_symm_holeIdx (N : ℕ) [NeZero N] (c : Fin (N - 2)) :
    (speciesShiftPerm N c).symm (holeIdx N) = holeIdx N := by
  rw [speciesShiftPerm_symm, speciesShiftPerm_holeIdx]
theorem speciesShiftPerm_eq_holeIdx_iff {N : ℕ} [NeZero N] (c : Fin (N - 2)) (A : Fin N) :
    speciesShiftPerm N c A = holeIdx N ↔ A = holeIdx N :=
  ⟨fun h ↦ (speciesShiftPerm N c).injective (h.trans (speciesShiftPerm_holeIdx N c).symm),
    fun h ↦ h ▸ speciesShiftPerm_holeIdx N c⟩
/-- Exact agreement of `speciesShiftPerm N c` with `main.tex:2038–2042` (1-based labels). -/
theorem speciesShiftPerm_eq_paper_piecewise {N : ℕ} [NeZero N] (c : Fin (N - 2)) (A : Fin N) :
    (speciesShiftPerm N c A).1 + 1 = if A.1 + 1 + (c.1 + 1) < N then A.1 + 1 + (c.1 + 1)
      else if A.1 + 1 ≠ N then A.1 + 1 + (c.1 + 1) - N + 1 else N := by
  have := c.isLt; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · have := a.isLt; rw [speciesShiftPerm_speciesIdx, val_speciesIdx, speciesShiftSpecies_val]
    split_ifs with hlt haN
    · simp only [val_speciesIdx] at hlt ⊢; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [val_speciesIdx] at hlt haN ⊢; rw [add_mod_sub_eq (by omega) (by omega)]; omega
    · simp only [val_speciesIdx] at haN; omega
  · rw [speciesShiftPerm_holeIdx]; split_ifs <;> simp only [val_holeIdx] at * <;> omega
/-- For fixed species $d$, $c \mapsto h_c(d)$ bijects `Fin (N - 2)` onto `{b // b ≠ d}`. -/
def speciesShiftSpeciesEquivOther {N : ℕ} (d : Fin (N - 1)) :
    Fin (N - 2) ≃ { b : Fin (N - 1) // b ≠ d } where
  toFun c := ⟨speciesShiftSpecies c d, speciesShiftSpecies_ne_self c d⟩
  invFun b := ⟨if d.1 < b.1.1 then b.1.1 - d.1 - 1 else b.1.1 + (N - 1) - d.1 - 1, by
    have : b.1.1 ≠ d.1 := fun h ↦ b.2 (Fin.ext h)
    have := b.1.isLt; have := d.isLt; split_ifs <;> omega⟩
  left_inv c := by
    have := c.isLt; have := d.isLt; ext
    change (if d.1 < (d.1 + (c.1 + 1)) % (N - 1) then (d.1 + (c.1 + 1)) % (N - 1) - d.1 - 1
      else (d.1 + (c.1 + 1)) % (N - 1) + (N - 1) - d.1 - 1) = c.1
    by_cases hlt : d.1 + (c.1 + 1) < N - 1
    · rw [Nat.mod_eq_of_lt hlt, ite_true (by omega)]; omega
    · rw [add_mod_sub_eq (by omega) (by omega), ite_false (by omega)]; omega
  right_inv b := by
    have : b.1.1 ≠ d.1 := fun h ↦ b.2 (Fin.ext h)
    have hb := b.1.isLt; have := d.isLt; ext
    change (d.1 + ((if d.1 < b.1.1 then b.1.1 - d.1 - 1 else b.1.1 + (N - 1) - d.1 - 1) + 1)) %
      (N - 1) = b.1.1
    split_ifs with hlt
    · rw [show d.1 + (b.1.1 - d.1 - 1 + 1) = b.1.1 by omega, Nat.mod_eq_of_lt hb]
    · rw [show d.1 + (b.1.1 + (N - 1) - d.1 - 1 + 1) = b.1.1 + (N - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hb]
/-- For fixed species $d$, $c \mapsto h_c^{-1}(d)$ bijects `Fin (N - 2)` onto `{b // b ≠ d}`. -/
def speciesShiftSpeciesInvEquivOther {N : ℕ} (d : Fin (N - 1)) :
    Fin (N - 2) ≃ { b : Fin (N - 1) // b ≠ d } :=
  (⟨fun c ↦ ⟨N - 3 - c.1, by have := c.isLt; omega⟩,
    fun c ↦ ⟨N - 3 - c.1, by have := c.isLt; omega⟩,
    fun c ↦ Fin.ext (by have := c.isLt; dsimp; omega),
    fun c ↦ Fin.ext (by have := c.isLt; dsimp; omega)⟩ : Fin (N - 2) ≃ Fin (N - 2)).trans
      (speciesShiftSpeciesEquivOther d)
@[simp] theorem speciesShiftSpeciesEquivOther_apply {N : ℕ} (d : Fin (N - 1)) (c : Fin (N - 2)) :
    (speciesShiftSpeciesEquivOther d c).1 = speciesShiftSpecies c d := by rfl
@[simp] theorem speciesShiftSpeciesInvEquivOther_apply {N : ℕ} (d : Fin (N - 1)) (c : Fin (N - 2)) :
    (speciesShiftSpeciesInvEquivOther d c).1 = speciesShiftSpeciesInv c d := by rfl
end CyclicShift

/-! ### 3. Reaction-diffusion transitions and generators -/
section RdGenerators
variable {V : Type*} [DecidableEq V] {N ν : ℕ}
/-- Stirring-mutation edge transition replacing `(A, B)` at `(x, y)` with `(h_c(B), h_c(A))`. -/
def stirringMutateSites [NeZero N] (n : StirringConfig V N ν) (x y : V) (c : Fin (N - 2))
    (A B : Fin N) : StirringConfig V N ν :=
  if x ≠ y ∧ 0 < n x A ∧ 0 < n y B then
    Function.update (Function.update n x (siteTransfer (n x) (speciesShiftPerm N c B) A))
      y (siteTransfer (n y) (speciesShiftPerm N c A) B)
  else n
@[simp] theorem stirringMutateSites_self_vertex [NeZero N] (n : StirringConfig V N ν) (x : V)
    (c : Fin (N - 2)) (A B : Fin N) : stirringMutateSites n x x c A B = n := by
  simp [stirringMutateSites]
theorem stirringMutateSites_left [NeZero N] (n : StirringConfig V N ν) {x y : V} (hxy : x ≠ y)
    (c : Fin (N - 2)) {A B : Fin N} (hxA : 0 < n x A) (hyB : 0 < n y B) :
    stirringMutateSites n x y c A B x = siteTransfer (n x) (speciesShiftPerm N c B) A := by
  simp [stirringMutateSites, hxy, hxA, hyB]
theorem stirringMutateSites_right [NeZero N] (n : StirringConfig V N ν) {x y : V} (hxy : x ≠ y)
    (c : Fin (N - 2)) {A B : Fin N} (hxA : 0 < n x A) (hyB : 0 < n y B) :
    stirringMutateSites n x y c A B y = siteTransfer (n y) (speciesShiftPerm N c A) B := by
  simp [stirringMutateSites, hxy, hxA, hyB]
theorem stirringMutateSites_other [NeZero N] (n : StirringConfig V N ν) {x y z : V}
    (hzx : z ≠ x) (hzy : z ≠ y) (c : Fin (N - 2)) (A B : Fin N) :
    stirringMutateSites n x y c A B z = n z := by
  unfold stirringMutateSites; split_ifs <;> simp [hzx, hzy]
theorem stirringMutateSites_comm [NeZero N] (n : StirringConfig V N ν) (x y : V)
    (c : Fin (N - 2)) (A B : Fin N) :
    stirringMutateSites n x y c A B = stirringMutateSites n y x c B A := by
  by_cases h : x ≠ y ∧ 0 < n x A ∧ 0 < n y B
  · rcases h with ⟨hxy, hxA, hyB⟩; ext z C
    by_cases hzx : z = x
    · subst hzx; rw [stirringMutateSites_left n hxy c hxA hyB,
        stirringMutateSites_right n hxy.symm c hyB hxA]
    · by_cases hzy : z = y
      · subst hzy; rw [stirringMutateSites_right n hxy c hxA hyB,
          stirringMutateSites_left n hxy.symm c hyB hxA]
      · rw [stirringMutateSites_other n hzx hzy, stirringMutateSites_other n hzy hzx]
  · have h' : ¬ (y ≠ x ∧ 0 < n y B ∧ 0 < n x A) := fun ⟨h1, h2, h3⟩ ↦ h ⟨h1.symm, h3, h2⟩
    simp [stirringMutateSites, h, h']
private noncomputable def doubleSumEnd {S I J : Type*} [Fintype I] [Fintype J]
    (r : S → I → J → ℝ) (step : S → I → J → S) : Module.End ℝ (S → ℝ) where
  toFun f n := ∑ i : I, ∑ j : J, r n i j * (f (step n i j) - f n)
  map_add' _ _ := by
    ext n; simp only [Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  map_smul' _ _ := by
    ext n; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
private lemma jumpRateMatrix_doubleSum_mulVec {S I J : Type*} [Fintype S] [DecidableEq S]
    [Fintype I] [Fintype J] (r : S → I → J → ℝ) (step : S → I → J → S) (f : S → ℝ) (n : S) :
    (jumpRateMatrix (fun u v ↦ ∑ i : I, ∑ j : J, if v = step u i j then r u i j else 0) *ᵥ f) n =
      ∑ i : I, ∑ j : J, r n i j * (f (step n i j) - f n) := by
  rw [jumpRateMatrix_mulVec_apply, jumpGenerator_apply]; simp only [sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun _ _ ↦ ?_; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ by simp [ite_mul, zero_mul]
/-- Stirring-mutation edge generator $\mathcal{L}_{x,y}^c$ acting on observables. -/
noncomputable def stirringMutationEdgeGeneratorLinear [NeZero N] (c : Fin (N - 2)) (x y : V) :
    Module.End ℝ (StirringConfig V N ν → ℝ) :=
  doubleSumEnd (fun n (A B : Fin N) ↦ (n x A : ℝ) * (n y B : ℝ))
    (fun n A B ↦ stirringMutateSites n x y c A B)
@[simp, grind =] theorem stirringMutationEdgeGeneratorLinear_apply [NeZero N] (c : Fin (N - 2))
    (x y : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    stirringMutationEdgeGeneratorLinear c x y f n = ∑ A : Fin N, ∑ B : Fin N,
      (n x A : ℝ) * (n y B : ℝ) * (f (stirringMutateSites n x y c A B) - f n) := by rfl
theorem stirringMutationEdgeGeneratorLinear_symm [NeZero N] (c : Fin (N - 2)) (x y : V) :
    stirringMutationEdgeGeneratorLinear (V := V) (N := N) (ν := ν) c x y =
      stirringMutationEdgeGeneratorLinear c y x := by
  ext f n; simp only [stirringMutationEdgeGeneratorLinear_apply]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by rw [stirringMutateSites_comm]; ring
@[simp] theorem stirringMutationEdgeGeneratorLinear_self [NeZero N] (c : Fin (N - 2)) (x : V) :
    stirringMutationEdgeGeneratorLinear (V := V) (N := N) (ν := ν) c x x = 0 := by ext f n; simp
/-- Off-diagonal transition rate kernel for $\mathcal{L}_{x,y}^c$. -/
noncomputable def stirringMutationEdgeRateKernel [Fintype V] [NeZero N] (c : Fin (N - 2))
    (x y : V) (n m : StirringConfig V N ν) : ℝ :=
  ∑ A : Fin N, ∑ B : Fin N,
    if m = stirringMutateSites n x y c A B then (n x A : ℝ) * (n y B : ℝ) else 0
/-- Matrix representation of $\mathcal{L}_{x,y}^c$ on $\mathbb{R}^\Omega$. -/
noncomputable def stirringMutationEdgeGeneratorMatrix [Fintype V] [NeZero N] (c : Fin (N - 2))
    (x y : V) : Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  jumpRateMatrix (stirringMutationEdgeRateKernel c x y)
theorem stirringMutationEdgeGeneratorMatrix_def [Fintype V] [NeZero N] (c : Fin (N - 2))
    (x y : V) : stirringMutationEdgeGeneratorMatrix (V := V) (N := N) (ν := ν) c x y =
      jumpRateMatrix (stirringMutationEdgeRateKernel c x y) := by rfl
theorem stirringMutationEdgeGeneratorMatrix_mulVec [Fintype V] [NeZero N] (c : Fin (N - 2))
    (x y : V) (f : StirringConfig V N ν → ℝ) :
    stirringMutationEdgeGeneratorMatrix c x y *ᵥ f =
      stirringMutationEdgeGeneratorLinear c x y f := funext (jumpRateMatrix_doubleSum_mulVec _ _ f)
@[simp, grind =] theorem stirringMutationEdgeGeneratorMatrix_mulVec_apply [Fintype V] [NeZero N]
    (c : Fin (N - 2)) (x y : V) (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    (stirringMutationEdgeGeneratorMatrix c x y *ᵥ f) n =
      stirringMutationEdgeGeneratorLinear c x y f n :=
  congrFun (stirringMutationEdgeGeneratorMatrix_mulVec c x y f) n
theorem isMarkovGenerator_stirringMutationEdgeGeneratorMatrix [Fintype V] [NeZero N]
    (c : Fin (N - 2)) (x y : V) :
    (stirringMutationEdgeGeneratorMatrix (V := V) (N := N) (ν := ν) c x y).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff _).mpr <|
    hasNonnegOffDiag_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity
/-- Pure-mutation single-site generator $\mathcal{L}_x^m$ mutating species $a$ to $b$. -/
noncomputable def pureMutationSiteGeneratorLinear (x : V) :
    Module.End ℝ (StirringConfig V N ν → ℝ) :=
  doubleSumEnd (fun n (a _ : Fin (N - 1)) ↦ (n x (speciesIdx a) : ℝ))
    (fun n a b ↦ replaceSite n x (speciesIdx b) (speciesIdx a))
@[simp, grind =] theorem pureMutationSiteGeneratorLinear_apply (x : V)
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    pureMutationSiteGeneratorLinear x f n = ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      (n x (speciesIdx a) : ℝ) *
        (f (replaceSite n x (speciesIdx b) (speciesIdx a)) - f n) := by rfl
/-- Off-diagonal transition rate kernel for the pure-mutation generator at site `x`. -/
noncomputable def pureMutationSiteRateKernel [Fintype V] (x : V) (n m : StirringConfig V N ν) : ℝ :=
  ∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
    if m = replaceSite n x (speciesIdx b) (speciesIdx a) then (n x (speciesIdx a) : ℝ) else 0
/-- Matrix representation of $\mathcal{L}_x^m$ on $\mathbb{R}^\Omega$. -/
noncomputable def pureMutationSiteGeneratorMatrix [Fintype V] (x : V) :
    Matrix (StirringConfig V N ν) (StirringConfig V N ν) ℝ :=
  jumpRateMatrix (pureMutationSiteRateKernel x)
theorem pureMutationSiteGeneratorMatrix_def [Fintype V] (x : V) :
    pureMutationSiteGeneratorMatrix (V := V) (N := N) (ν := ν) x =
      jumpRateMatrix (pureMutationSiteRateKernel x) := by rfl
theorem pureMutationSiteGeneratorMatrix_mulVec [Fintype V] (x : V) (f : StirringConfig V N ν → ℝ) :
    pureMutationSiteGeneratorMatrix x *ᵥ f = pureMutationSiteGeneratorLinear x f :=
  funext (jumpRateMatrix_doubleSum_mulVec _ _ f)
@[simp, grind =] theorem pureMutationSiteGeneratorMatrix_mulVec_apply [Fintype V] (x : V)
    (f : StirringConfig V N ν → ℝ) (n : StirringConfig V N ν) :
    (pureMutationSiteGeneratorMatrix x *ᵥ f) n = pureMutationSiteGeneratorLinear x f n :=
  congrFun (pureMutationSiteGeneratorMatrix_mulVec x f) n
theorem isMarkovGenerator_pureMutationSiteGeneratorMatrix [Fintype V] (x : V) :
    (pureMutationSiteGeneratorMatrix (V := V) (N := N) (ν := ν) x).IsMarkovGenerator :=
  (isMarkovGenerator_jumpRateMatrix_iff _).mpr <|
    hasNonnegOffDiag_of_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity
/-- Full open-chain reaction-diffusion Markov generator $\mathcal{L}^{rd}$ (`\eqref{RDGenerator}`,
with repaired bulk bond coefficients matching Appendix D and full sitewise pure mutation). -/
noncomputable def rdGeneratorLinear {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) : Module.End ℝ (StirringConfig (Fin L) N ν → ℝ) :=
  siteGeneratorLinear (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
    (∑ i : Fin (L - 1), (σ₁₁ • edgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      σ₁₂ • ∑ c : Fin (N - 2),
        stirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
    (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteGeneratorLinear x +
    siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
theorem rdGeneratorLinear_def {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) :
    rdGeneratorLinear (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β =
      siteGeneratorLinear (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
        (∑ i : Fin (L - 1), (σ₁₁ • edgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          σ₁₂ • ∑ c : Fin (N - 2),
            stirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteGeneratorLinear x +
        siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by rfl
@[simp, grind =] theorem rdGeneratorLinear_apply {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) (f : StirringConfig (Fin L) N ν → ℝ) (n : StirringConfig (Fin L) N ν) :
    rdGeneratorLinear σ₁₁ σ₁₂ Υ α β f n =
      siteGeneratorLinear (fun _ ↦ α) ⟨0, NeZero.pos L⟩ f n +
        (∑ i : Fin (L - 1), (σ₁₁ * edgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f n +
          σ₁₂ * ∑ c : Fin (N - 2),
            stirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ f n)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) * ∑ x : Fin L, pureMutationSiteGeneratorLinear x f n +
        siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ f n := by
  simp [rdGeneratorLinear_def, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
/-- Matrix representation of the full open-chain reaction-diffusion generator $\mathcal{L}^{rd}$. -/
noncomputable def rdGeneratorMatrix {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    (α β : Fin N → ℝ) : Matrix (StirringConfig (Fin L) N ν) (StirringConfig (Fin L) N ν) ℝ :=
  siteGeneratorMatrix (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
    (∑ i : Fin (L - 1), (σ₁₁ • edgeGeneratorMatrix ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
      σ₁₂ • ∑ c : Fin (N - 2),
        stirringMutationEdgeGeneratorMatrix c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
    (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteGeneratorMatrix x +
    siteGeneratorMatrix (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
theorem rdGeneratorMatrix_def {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) :
    rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β =
      siteGeneratorMatrix (fun _ ↦ α) ⟨0, NeZero.pos L⟩ +
        (∑ i : Fin (L - 1), (σ₁₁ • edgeGeneratorMatrix ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ +
          σ₁₂ • ∑ c : Fin (N - 2),
            stirringMutationEdgeGeneratorMatrix c ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) • ∑ x : Fin L, pureMutationSiteGeneratorMatrix x +
        siteGeneratorMatrix (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := by rfl
theorem rdGeneratorMatrix_mulVec {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ)
    (f : StirringConfig (Fin L) N ν → ℝ) :
    rdGeneratorMatrix σ₁₁ σ₁₂ Υ α β *ᵥ f = rdGeneratorLinear σ₁₁ σ₁₂ Υ α β f := by
  ext n; simp [rdGeneratorMatrix_def, rdGeneratorLinear_apply, add_mulVec, sum_mulVec, smul_mulVec]
@[simp, grind =] theorem rdGeneratorMatrix_mulVec_apply {L : ℕ} [NeZero L] [NeZero N]
    (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ) (f : StirringConfig (Fin L) N ν → ℝ)
    (n : StirringConfig (Fin L) N ν) :
    (rdGeneratorMatrix σ₁₁ σ₁₂ Υ α β *ᵥ f) n = rdGeneratorLinear σ₁₁ σ₁₂ Υ α β f n :=
  congrFun (rdGeneratorMatrix_mulVec σ₁₁ σ₁₂ Υ α β f) n
/-- Every row of `rdGeneratorMatrix` sums to zero for arbitrary real parameters. -/
theorem rdGeneratorMatrix_row_sum {L : ℕ} [NeZero L] [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ) (α β : Fin N → ℝ)
    (n : StirringConfig (Fin L) N ν) :
    ∑ m : StirringConfig (Fin L) N ν, rdGeneratorMatrix σ₁₁ σ₁₂ Υ α β n m = 0 := by
  simpa [Matrix.mulVec, dotProduct] using
    rdGeneratorMatrix_mulVec_apply σ₁₁ σ₁₂ Υ α β (fun _ ↦ (1 : ℝ)) n
private lemma isMarkovGenerator_univ_sum {S ι : Type*} [Fintype S] [Fintype ι]
    {g : ι → Matrix S S ℝ} (hg : ∀ i, (g i).IsMarkovGenerator) :
    (∑ i : ι, g i).IsMarkovGenerator := by
  classical
  exact Finset.sum_induction g Matrix.IsMarkovGenerator (fun _ _ h₁ h₂ ↦ h₁.add h₂)
    isMarkovGenerator_zero fun i _ ↦ hg i
/-- Under `0 ≤ σ₁₁`, `0 ≤ σ₁₂`, `2 ν σ₁₂ ≤ Υ`, and `0 ≤ α, β`, `rdGeneratorMatrix` is Markov. -/
theorem isMarkovGenerator_rdGeneratorMatrix {L : ℕ} [NeZero L] [NeZero N]
    {σ₁₁ σ₁₂ Υ : ℝ} {α β : Fin N → ℝ} (h11 : 0 ≤ σ₁₁) (h12 : 0 ≤ σ₁₂)
    (hUp : 2 * (ν : ℝ) * σ₁₂ ≤ Υ) (hα : ∀ A : Fin N, 0 ≤ α A) (hβ : ∀ A : Fin N, 0 ≤ β A) :
    (rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ α β).IsMarkovGenerator :=
  (((isMarkovGenerator_siteGeneratorMatrix hα).add (isMarkovGenerator_univ_sum fun _ ↦
    ((isMarkovGenerator_edgeGeneratorMatrix _ _).smul h11).add
      ((isMarkovGenerator_univ_sum fun c ↦
        isMarkovGenerator_stirringMutationEdgeGeneratorMatrix c _ _).smul h12))).add
    ((isMarkovGenerator_univ_sum isMarkovGenerator_pureMutationSiteGeneratorMatrix).smul
      (sub_nonneg.mpr hUp))).add (isMarkovGenerator_siteGeneratorMatrix hβ)
end RdGenerators

/-! ### 4. Boundary parameter map and repaired inverse -/
section BoundaryParams
/-- Reservoir injection/removal rates `\eqref{boundaryParamRD}` induced by boundary densities. -/
def rdBoundaryRates {N : ℕ} (ν : ℕ) (σ₁₁ σ₁₂ : ℝ) (ρBdry : Fin N → ℝ) (A : Fin N) : ℝ :=
  if hA : A.1 < N - 1 then σ₁₁ * ρBdry A + σ₁₂ * ∑ b ∈ univ.erase ⟨A.1, hA⟩, ρBdry (speciesIdx b)
  else (ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) - ∑ a : Fin (N - 1),
    (σ₁₁ * ρBdry (speciesIdx a) + σ₁₂ * ∑ b ∈ univ.erase a, ρBdry (speciesIdx b))
theorem rdBoundaryRates_speciesIdx {N : ℕ} (ν : ℕ) (σ₁₁ σ₁₂ : ℝ) (ρBdry : Fin N → ℝ)
    (a : Fin (N - 1)) : rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry (speciesIdx a) =
      σ₁₁ * ρBdry (speciesIdx a) + σ₁₂ * ∑ b ∈ univ.erase a, ρBdry (speciesIdx b) := by
  rw [rdBoundaryRates, dite_true (show (speciesIdx a).1 < N - 1 from a.isLt)]; rfl
theorem rdBoundaryRates_holeIdx {N : ℕ} [NeZero N] (ν : ℕ) (σ₁₁ σ₁₂ : ℝ) (ρBdry : Fin N → ℝ) :
    rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry (holeIdx N) =
      (ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) - ∑ a : Fin (N - 1),
        (σ₁₁ * ρBdry (speciesIdx a) + σ₁₂ * ∑ b ∈ univ.erase a, ρBdry (speciesIdx b)) :=
  dite_false (by simp : ¬ (holeIdx N).1 < N - 1)
private lemma sum_species_rdBoundaryRates {N : ℕ} (hN : 2 ≤ N) (ν : ℕ) (σ₁₁ σ₁₂ : ℝ)
    (ρBdry : Fin N → ℝ) : ∑ a : Fin (N - 1), rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry (speciesIdx a) =
      (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) * ∑ a : Fin (N - 1), ρBdry (speciesIdx a) := by
  simp_rw [rdBoundaryRates_speciesIdx]; set S : ℝ := ∑ a : Fin (N - 1), ρBdry (speciesIdx a)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  simp_rw [show ∀ a, ∑ b ∈ univ.erase a, ρBdry (speciesIdx b) = S - ρBdry (speciesIdx a) from
    fun a ↦ by
      dsimp only [S]; rw [← add_sum_erase univ (fun b ↦ ρBdry (speciesIdx b)) (mem_univ a)]; ring,
    sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; dsimp only [S]; ring
/-- Exact total reservoir rate $|\alpha| = \nu (\sigma_{11} + (N - 2) \sigma_{12})$ (`2 ≤ N`). -/
theorem totalReservoirRate_rdBoundaryRates {N : ℕ} (hN : 2 ≤ N) (ν : ℕ) (σ₁₁ σ₁₂ : ℝ)
    (ρBdry : Fin N → ℝ) : totalReservoirRate (rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry) =
      (ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) := by
  have : NeZero N := ⟨by omega⟩
  rw [totalReservoirRate_apply, sum_fin_eq_sum_speciesIdx_add_holeIdx, rdBoundaryRates_holeIdx]
  simp_rw [rdBoundaryRates_speciesIdx]; ring
/-- Counterexample to `main.tex:2059` (`(N - 1) σ₁₂` instead of `(N - 2) σ₁₂`) on strictly
positive admissible parameters. -/
theorem not_totalReservoirRate_rdBoundaryRates_paper :
    ¬ ∀ (N ν : ℕ) (_ : 3 ≤ N) (_ : 1 ≤ ν) (σ₁₁ σ₁₂ : ℝ) (_ : 0 < σ₁₁) (_ : 0 < σ₁₂)
        (_ : σ₁₁ ≠ σ₁₂) (ρBdry : Fin N → ℝ) (_ : ∀ A, 0 < ρBdry A) (_ : ∑ A : Fin N, ρBdry A = ν),
      totalReservoirRate (rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry) =
        (ν : ℝ) * (σ₁₁ + ((N : ℝ) - 1) * σ₁₂) := by
  intro h
  let ρ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have h3 := h 3 1 (by omega) le_rfl 2 1 (by norm_num) (by norm_num) (by norm_num) ρ
    (fun A ↦ by fin_cases A <;> norm_num [ρ]) (by norm_num [Fin.sum_univ_three, ρ])
  rw [totalReservoirRate_rdBoundaryRates (by omega)] at h3; norm_num at h3
theorem rdBoundaryRates_holeIdx_of_sum_eq {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ν : ℕ}
    (σ₁₁ σ₁₂ : ℝ) {ρBdry : Fin N → ℝ} (hsum : ∑ A : Fin N, ρBdry A = ν) :
    rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry (holeIdx N) =
      (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) * ρBdry (holeIdx N) := by
  have h1 := totalReservoirRate_rdBoundaryRates hN ν σ₁₁ σ₁₂ ρBdry
  rw [totalReservoirRate_apply, sum_fin_eq_sum_speciesIdx_add_holeIdx,
    sum_species_rdBoundaryRates hN] at h1
  rw [sum_fin_eq_sum_speciesIdx_add_holeIdx] at hsum
  linear_combination h1 - (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) * hsum
/-- Nonnegativity of `rdBoundaryRates` when `0 ≤ σ₁₁`, `0 ≤ σ₁₂`, `0 ≤ ρBdry`, and
`∑ A, ρBdry A = ν` (`2 ≤ N`). -/
theorem rdBoundaryRates_nonneg {N : ℕ} (hN : 2 ≤ N) {ν : ℕ} {σ₁₁ σ₁₂ : ℝ} (h11 : 0 ≤ σ₁₁)
    (h12 : 0 ≤ σ₁₂) {ρBdry : Fin N → ℝ} (hρ : ∀ A : Fin N, 0 ≤ ρBdry A)
    (hsum : ∑ A : Fin N, ρBdry A = ν) (A : Fin N) :
    0 ≤ rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry A := by
  have : NeZero N := ⟨by omega⟩
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [rdBoundaryRates_speciesIdx]
    exact add_nonneg (mul_nonneg h11 (hρ _)) (mul_nonneg h12 (sum_nonneg fun _ _ ↦ hρ _))
  · rw [rdBoundaryRates_holeIdx_of_sum_eq hN σ₁₁ σ₁₂ hsum]
    exact mul_nonneg (add_nonneg h11 (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hN)) h12))
      (hρ _)
/-- Strict positivity of `rdBoundaryRates` when `0 < σ₁₁`, `0 ≤ σ₁₂`, `0 < ρBdry`, and
`∑ A, ρBdry A = ν` (`2 ≤ N`). -/
theorem rdBoundaryRates_pos {N : ℕ} (hN : 2 ≤ N) {ν : ℕ} {σ₁₁ σ₁₂ : ℝ} (h11 : 0 < σ₁₁)
    (h12 : 0 ≤ σ₁₂) {ρBdry : Fin N → ℝ} (hρ : ∀ A : Fin N, 0 < ρBdry A)
    (hsum : ∑ A : Fin N, ρBdry A = ν) (A : Fin N) :
    0 < rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry A := by
  have : NeZero N := ⟨by omega⟩
  rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [rdBoundaryRates_speciesIdx]
    exact add_pos_of_pos_of_nonneg (mul_pos h11 (hρ _))
      (mul_nonneg h12 (sum_nonneg fun _ _ ↦ (hρ _).le))
  · rw [rdBoundaryRates_holeIdx_of_sum_eq hN σ₁₁ σ₁₂ hsum]
    have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hN)
    exact mul_pos (add_pos_of_pos_of_nonneg h11 (mul_nonneg hN2 h12)) (hρ _)
/-- Repaired inverse boundary density map (`main.tex:2057`, corrected for $N \ge 4$). -/
noncomputable def rdBoundaryDensityFromRates {N : ℕ} (σ₁₁ σ₁₂ : ℝ) (α : Fin N → ℝ)
    (A : Fin N) : ℝ :=
  if hA : A.1 < N - 1 then
    ((σ₁₁ + ((N : ℝ) - 3) * σ₁₂) * α A - σ₁₂ * ∑ b ∈ univ.erase ⟨A.1, hA⟩, α (speciesIdx b)) /
      ((σ₁₁ - σ₁₂) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂))
  else α A / (σ₁₁ + ((N : ℝ) - 2) * σ₁₂)
theorem rdBoundaryDensityFromRates_speciesIdx {N : ℕ} (σ₁₁ σ₁₂ : ℝ) (α : Fin N → ℝ)
    (a : Fin (N - 1)) : rdBoundaryDensityFromRates σ₁₁ σ₁₂ α (speciesIdx a) =
      ((σ₁₁ + ((N : ℝ) - 3) * σ₁₂) * α (speciesIdx a) -
          σ₁₂ * ∑ b ∈ univ.erase a, α (speciesIdx b)) /
        ((σ₁₁ - σ₁₂) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂)) := by
  rw [rdBoundaryDensityFromRates, dite_true (show (speciesIdx a).1 < N - 1 from a.isLt)]; rfl
theorem rdBoundaryDensityFromRates_holeIdx {N : ℕ} [NeZero N] (σ₁₁ σ₁₂ : ℝ) (α : Fin N → ℝ) :
    rdBoundaryDensityFromRates σ₁₁ σ₁₂ α (holeIdx N) =
      α (holeIdx N) / (σ₁₁ + ((N : ℝ) - 2) * σ₁₂) :=
  dite_false (by simp : ¬ (holeIdx N).1 < N - 1)
private lemma sum_species_erase_species {N : ℕ} (hN : 2 ≤ N) (f : Fin (N - 1) → ℝ)
    (a : Fin (N - 1)) : ∑ b ∈ univ.erase a, ∑ c ∈ univ.erase b, f c =
      ((N : ℝ) - 2) * f a + ((N : ℝ) - 3) * ∑ b ∈ univ.erase a, f b := by
  simp_rw [show ∀ b, ∑ c ∈ univ.erase b, f c = (∑ c : Fin (N - 1), f c) - f b from
    fun b ↦ by rw [← add_sum_erase univ f (mem_univ b)]; ring,
    sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ a), card_fin, nsmul_eq_mul]
  rw [← add_sum_erase univ f (mem_univ a),
    show ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 by rw [Nat.sub_sub, Nat.cast_sub hN, Nat.cast_ofNat]]
  ring
/-- Left inverse: `rdBoundaryDensityFromRates` recovers `ρBdry` from `rdBoundaryRates`. -/
theorem rdBoundaryDensityFromRates_rdBoundaryRates {N : ℕ} (hN : 2 ≤ N) {ν : ℕ}
    {σ₁₁ σ₁₂ : ℝ} (hdiff : σ₁₁ ≠ σ₁₂) (hsumσ : σ₁₁ + ((N : ℝ) - 2) * σ₁₂ ≠ 0)
    {ρBdry : Fin N → ℝ} (hsum : ∑ A : Fin N, ρBdry A = ν) :
    rdBoundaryDensityFromRates σ₁₁ σ₁₂ (rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry) = ρBdry := by
  have : NeZero N := ⟨by omega⟩
  have hden := mul_ne_zero (sub_ne_zero.mpr hdiff) hsumσ
  ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [rdBoundaryDensityFromRates_speciesIdx, rdBoundaryRates_speciesIdx]
    simp_rw [rdBoundaryRates_speciesIdx]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_species_erase_species hN, div_eq_iff hden]; ring
  · rw [rdBoundaryDensityFromRates_holeIdx, rdBoundaryRates_holeIdx_of_sum_eq hN σ₁₁ σ₁₂ hsum,
      mul_div_cancel_left₀ _ hsumσ]
/-- Right inverse: `rdBoundaryRates` recovers `α` from `rdBoundaryDensityFromRates`. -/
theorem rdBoundaryRates_rdBoundaryDensityFromRates {N : ℕ} (hN : 2 ≤ N) {ν : ℕ}
    {σ₁₁ σ₁₂ : ℝ} (hdiff : σ₁₁ ≠ σ₁₂) (hsumσ : σ₁₁ + ((N : ℝ) - 2) * σ₁₂ ≠ 0)
    {α : Fin N → ℝ} (htot : totalReservoirRate α = (ν : ℝ) * (σ₁₁ + ((N : ℝ) - 2) * σ₁₂)) :
    rdBoundaryRates ν σ₁₁ σ₁₂ (rdBoundaryDensityFromRates σ₁₁ σ₁₂ α) = α := by
  have : NeZero N := ⟨by omega⟩
  have hden := mul_ne_zero (sub_ne_zero.mpr hdiff) hsumσ
  have hrow : ∀ a : Fin (N - 1), σ₁₁ * rdBoundaryDensityFromRates σ₁₁ σ₁₂ α (speciesIdx a) +
      σ₁₂ * ∑ b ∈ univ.erase a, rdBoundaryDensityFromRates σ₁₁ σ₁₂ α (speciesIdx b) =
      α (speciesIdx a) := fun a ↦ by
    rw [rdBoundaryDensityFromRates_speciesIdx]; simp_rw [rdBoundaryDensityFromRates_speciesIdx]
    rw [← sum_div, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hden,
      sum_sub_distrib, ← mul_sum, ← mul_sum, sum_species_erase_species hN]; ring
  ext A; rcases eq_speciesIdx_or_eq_holeIdx A with ⟨a, rfl⟩ | rfl
  · rw [rdBoundaryRates_speciesIdx, hrow a]
  · rw [rdBoundaryRates_holeIdx, sum_congr rfl fun a _ ↦ hrow a]
    rw [totalReservoirRate_apply, sum_fin_eq_sum_speciesIdx_add_holeIdx] at htot; linarith
/-- At $N = 3$, the repaired inverse formula agrees verbatim with `main.tex:2057`. -/
theorem rdBoundaryDensityFromRates_three_eq_paper (σ₁₁ σ₁₂ : ℝ) (α : Fin 3 → ℝ) (a : Fin 2) :
    rdBoundaryDensityFromRates σ₁₁ σ₁₂ α (speciesIdx a) =
      (α (speciesIdx a) * σ₁₁ - σ₁₂ * ∑ b ∈ univ.erase a, α (speciesIdx b)) /
        ((σ₁₁ - σ₁₂) * (σ₁₁ + σ₁₂)) := by
  rw [rdBoundaryDensityFromRates_speciesIdx]; congr 1
  · rw [show ((3 : ℕ) : ℝ) - 3 = 0 by norm_num]; ring
  · rw [show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num]; ring
/-- Counterexample at $N = 4$ with strictly positive boundary density and rates to the un-repaired
inverse formula in `main.tex:2057`. -/
theorem not_rdBoundaryDensity_paper_formula :
    let ρ : Fin 4 → ℝ := ![1 / 2, 1 / 6, 1 / 6, 1 / 6]
    let α := rdBoundaryRates 1 3 1 ρ
    (∀ A, 0 < ρ A) ∧ (∑ A : Fin 4, ρ A = 1) ∧ (∀ A, 0 < α A) ∧
      (α (speciesIdx (0 : Fin 3)) * 3 - 1 * ∑ b ∈ univ.erase (0 : Fin 3), α (speciesIdx b)) /
        ((3 - ((4 : ℝ) - 2) * 1) * (3 + ((4 : ℝ) - 2) * 1)) ≠ ρ (speciesIdx (0 : Fin 3)) := by
  intro ρ α
  have h0 : (speciesIdx (0 : Fin 3) : Fin 4) = 0 := Fin.ext (val_speciesIdx _)
  have h1 : (speciesIdx (1 : Fin 3) : Fin 4) = 1 := Fin.ext (val_speciesIdx _)
  have h2 : (speciesIdx (2 : Fin 3) : Fin 4) = 2 := Fin.ext (val_speciesIdx _)
  have hρpos : ∀ A : Fin 4, 0 < ρ A := fun A ↦ by fin_cases A <;> norm_num [ρ]
  have hρsum : ∑ A : Fin 4, ρ A = (1 : ℕ) := by norm_num [Fin.sum_univ_four, ρ]
  refine ⟨hρpos, by simpa using hρsum,
    rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hρpos hρsum, ?_⟩
  dsimp only [α]
  simp [rdBoundaryRates_speciesIdx, Finset.sum_erase_eq_sub, Fin.sum_univ_three]
  simp [h0, h1, h2, ρ]
  norm_num
end BoundaryParams

/-! ### 5. Appendix D generator actions and closed linear density ODEs -/
section AppendixD
private lemma siteTransfer_species_eq_ite {N ν : ℕ} {m : SiteOccupation N ν}
    {A B : Fin N} (hm : 0 < m B) (d : Fin (N - 1)) :
    (siteTransfer m A B (speciesIdx d) : ℝ) - (m (speciesIdx d) : ℝ) =
      (if A = speciesIdx d then 1 else 0) - (if B = speciesIdx d then 1 else 0) := by
  rw [siteTransfer_apply_of_pos hm]
  by_cases hB : B = speciesIdx d <;> by_cases hA : A = speciesIdx d
  · subst hB; subst hA; simp [Nat.cast_sub (Nat.succ_le_of_lt hm)]
  · subst hB; simp [hA, Ne.symm hA, Nat.cast_sub (Nat.succ_le_of_lt hm)]
  · subst hA; simp [hB, Ne.symm hB]
  · simp [hB, Ne.symm hB, hA, Ne.symm hA]
private lemma sum_prod_ite_right {N ν : ℕ} (nx ny : SiteOccupation N ν) (C : Fin N) :
    (∑ A : Fin N, ∑ B : Fin N, (nx A : ℝ) * (ny B : ℝ) * if B = C then 1 else 0) =
      (ν : ℝ) * (ny C : ℝ) := by
  simp_rw [show ∀ A : Fin N, (∑ B : Fin N, (nx A : ℝ) * (ny B : ℝ) * if B = C then 1 else 0) =
    (nx A : ℝ) * (ny C : ℝ) from fun _ ↦ by rw [sum_eq_single C] <;> simp_all,
    ← sum_mul, ← Nat.cast_sum, siteOccupation_sum]
private lemma sum_prod_ite_left {N ν : ℕ} (nx ny : SiteOccupation N ν) (C : Fin N) :
    (∑ A : Fin N, ∑ B : Fin N, (nx A : ℝ) * (ny B : ℝ) * if A = C then 1 else 0) =
      (ν : ℝ) * (nx C : ℝ) := by
  rw [sum_comm]; simp_rw [show ∀ B A : Fin N, (nx A : ℝ) * (ny B : ℝ) * (if A = C then 1 else 0) =
    (ny B : ℝ) * (nx A : ℝ) * if A = C then 1 else 0 from fun _ _ ↦ by ring]
  exact sum_prod_ite_right ny nx C
/-- Stirring action on `rdSiteOccupObs x d` (`Appendix D`, `main.tex:2310–2315`). -/
theorem edgeGeneratorLinear_rdSiteOccupObs_left {L N ν : ℕ} {x y : Fin L}
    (hxy : x ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    edgeGeneratorLinear x y (rdSiteOccupObs x d) n =
      (ν : ℝ) * ((n y (speciesIdx d) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  rw [edgeGeneratorLinear_apply]
  have hterm : ∀ A B : Fin N, (n x A : ℝ) * (n y B : ℝ) *
      (rdSiteOccupObs x d (swapSites n x y A B) - rdSiteOccupObs x d n) =
      (n x A : ℝ) * (n y B : ℝ) *
        ((if B = speciesIdx d then 1 else 0) - (if A = speciesIdx d then 1 else 0)) := fun A B ↦ by
    by_cases hxA : 0 < n x A
    · simp only [rdSiteOccupObs_apply, swapSites_left n hxy, siteTransfer_species_eq_ite hxA d]
    · simp [Nat.eq_zero_of_not_pos hxA]
  simp_rw [hterm, mul_sub, sum_sub_distrib, sum_prod_ite_right, sum_prod_ite_left]
theorem edgeGeneratorLinear_rdSiteOccupObs_right {L N ν : ℕ} {x y : Fin L}
    (hxy : x ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    edgeGeneratorLinear x y (rdSiteOccupObs y d) n =
      (ν : ℝ) * ((n x (speciesIdx d) : ℝ) - (n y (speciesIdx d) : ℝ)) := by
  rw [edgeGeneratorLinear_symm]; exact edgeGeneratorLinear_rdSiteOccupObs_left hxy.symm d n
theorem edgeGeneratorLinear_rdSiteOccupObs_other {L N ν : ℕ} {x y z : Fin L}
    (hzx : z ≠ x) (hzy : z ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    edgeGeneratorLinear x y (rdSiteOccupObs z d) n = 0 := by
  rw [edgeGeneratorLinear_apply]
  exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [swapSites_other n hzx hzy]
/-- Single stirring-mutation action (`Appendix D`, `main.tex:2318–2329`). -/
theorem stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left {L N ν : ℕ} [NeZero N]
    (c : Fin (N - 2)) {x y : Fin L} (hxy : x ≠ y) (d : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs x d) n =
      (ν : ℝ) * ((n y (speciesIdx (speciesShiftSpeciesInv c d)) : ℝ) -
        (n x (speciesIdx d) : ℝ)) := by
  rw [stirringMutationEdgeGeneratorLinear_apply]
  have hterm : ∀ A B : Fin N, (n x A : ℝ) * (n y B : ℝ) *
      (rdSiteOccupObs x d (stirringMutateSites n x y c A B) - rdSiteOccupObs x d n) =
      (n x A : ℝ) * (n y B : ℝ) * ((if B = speciesIdx (speciesShiftSpeciesInv c d) then 1 else 0) -
        (if A = speciesIdx d then 1 else 0)) := fun A B ↦ by
    by_cases hxA : 0 < n x A
    · by_cases hyB : 0 < n y B
      · simp only [rdSiteOccupObs_apply, stirringMutateSites_left n hxy c hxA hyB,
          siteTransfer_species_eq_ite hxA d, ← speciesShiftPerm_symm_speciesIdx c d,
          (speciesShiftPerm N c).eq_symm_apply.symm]
      · simp [Nat.eq_zero_of_not_pos hyB]
    · simp [Nat.eq_zero_of_not_pos hxA]
  simp_rw [hterm, mul_sub, sum_sub_distrib, sum_prod_ite_right, sum_prod_ite_left]
theorem stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_right {L N ν : ℕ} [NeZero N]
    (c : Fin (N - 2)) {x y : Fin L} (hxy : x ≠ y) (d : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs y d) n =
      (ν : ℝ) * ((n x (speciesIdx (speciesShiftSpeciesInv c d)) : ℝ) -
        (n y (speciesIdx d) : ℝ)) := by
  rw [stirringMutationEdgeGeneratorLinear_symm]
  exact stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left c hxy.symm d n
theorem stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_other {L N ν : ℕ} [NeZero N]
    (c : Fin (N - 2)) {x y z : Fin L} (hzx : z ≠ x) (hzy : z ≠ y) (d : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs z d) n = 0 := by
  rw [stirringMutationEdgeGeneratorLinear_apply]
  exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [stirringMutateSites_other n hzx hzy]
/-- Summed stirring-mutation edge action (`Appendix D`, `main.tex:2336`). -/
theorem sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left {L N ν : ℕ} [NeZero N]
    {x y : Fin L} (hxy : x ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    ∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs x d) n =
      (ν : ℝ) * ∑ b ∈ univ.erase d, ((n y (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  simp_rw [stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left _ hxy d n, ← mul_sum]; congr 1
  exact Finset.sum_bij (fun (c : Fin (N - 2)) _ ↦ speciesShiftSpeciesInv c d)
    (fun c _ ↦ mem_erase.mpr ⟨(speciesShiftSpeciesInvEquivOther d c).2, mem_univ _⟩)
    (fun c₁ _ c₂ _ h ↦ (speciesShiftSpeciesInvEquivOther d).injective (Subtype.ext h))
    (fun b hb ↦ ⟨(speciesShiftSpeciesInvEquivOther d).symm ⟨b, (mem_erase.mp hb).1⟩, mem_univ _,
      congrArg Subtype.val ((speciesShiftSpeciesInvEquivOther d).apply_symm_apply _)⟩)
    (fun _ _ ↦ rfl)
theorem sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_right {L N ν : ℕ} [NeZero N]
    {x y : Fin L} (hxy : x ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    ∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs y d) n =
      (ν : ℝ) * ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n y (speciesIdx d) : ℝ)) := by
  simp_rw [stirringMutationEdgeGeneratorLinear_symm (x := x) (y := y)]
  exact sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left hxy.symm d n
/-- Pure-mutation action on `rdSiteOccupObs x d` (`Appendix D`, `main.tex:2333`). -/
theorem pureMutationSiteGeneratorLinear_rdSiteOccupObs_same {L N ν : ℕ}
    (x : Fin L) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    pureMutationSiteGeneratorLinear x (rdSiteOccupObs x d) n =
      ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  rw [pureMutationSiteGeneratorLinear_apply]
  have hterm : ∀ a b : Fin (N - 1), (n x (speciesIdx a) : ℝ) *
      (rdSiteOccupObs x d (replaceSite n x (speciesIdx b) (speciesIdx a)) - rdSiteOccupObs x d n) =
      (n x (speciesIdx a) : ℝ) * ((if b = d then 1 else 0) - (if a = d then 1 else 0)) := by
    intro a b; by_cases hxa : 0 < n x (speciesIdx a)
    · simp only [rdSiteOccupObs_apply, replaceSite_same, siteTransfer_species_eq_ite hxa d,
        speciesIdx_injective.eq_iff]
    · simp [Nat.eq_zero_of_not_pos hxa]
  simp_rw [hterm, mul_sub, sum_sub_distrib]
  have h1 : (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      (n x (speciesIdx a) : ℝ) * if b = d then 1 else 0) =
      ∑ a : Fin (N - 1), (n x (speciesIdx a) : ℝ) :=
    sum_congr rfl fun a _ ↦ by rw [sum_eq_single d] <;> simp_all
  have h2 : (∑ a : Fin (N - 1), ∑ b : Fin (N - 1),
      (n x (speciesIdx a) : ℝ) * if a = d then 1 else 0) =
      ((N - 1 : ℕ) : ℝ) * (n x (speciesIdx d) : ℝ) := by
    rw [sum_eq_single d]; · simp [sum_const, nsmul_eq_mul]
    · intro a _ had; exact sum_eq_zero fun _ _ ↦ by simp [had]
    · exact fun h ↦ (h (mem_univ d)).elim
  rw [h1, h2, ← add_sum_erase univ (fun b : Fin (N - 1) ↦ (n x (speciesIdx b) : ℝ)) (mem_univ d),
    sum_const, card_erase_of_mem (mem_univ d), card_fin, nsmul_eq_mul,
    show ((N - 1 : ℕ) : ℝ) = ((N - 1 - 1 : ℕ) : ℝ) + 1 by
      have := d.isLt; exact_mod_cast (Nat.sub_add_cancel (by omega : 1 ≤ N - 1)).symm]; ring
theorem pureMutationSiteGeneratorLinear_rdSiteOccupObs_ne {L N ν : ℕ}
    {x z : Fin L} (hzx : z ≠ x) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    pureMutationSiteGeneratorLinear x (rdSiteOccupObs z d) n = 0 := by
  rw [pureMutationSiteGeneratorLinear_apply]
  exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [replaceSite_of_ne n hzx]
/-- Single-bond RD action (`\eqref{actionGraphRD}`, `main.tex:2300`) for $x \neq y$. -/
theorem rdBondGeneratorLinear_rdSiteOccupObs_left {L N ν : ℕ} [NeZero N] (σ₁₁ σ₁₂ Υ : ℝ)
    {x y : Fin L} (hxy : x ≠ y) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    σ₁₁ * edgeGeneratorLinear x y (rdSiteOccupObs x d) n +
      σ₁₂ * ∑ c : Fin (N - 2),
        stirringMutationEdgeGeneratorLinear c x y (rdSiteOccupObs x d) n +
      (Υ - 2 * (ν : ℝ) * σ₁₂) * pureMutationSiteGeneratorLinear x (rdSiteOccupObs x d) n =
      (ν : ℝ) * σ₁₁ * ((n y (speciesIdx d) : ℝ) - (n x (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, ((n y (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) +
        (Υ - 2 * (ν : ℝ) * σ₁₂) *
          ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  rw [edgeGeneratorLinear_rdSiteOccupObs_left hxy,
    sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left hxy,
    pureMutationSiteGeneratorLinear_rdSiteOccupObs_same]; ring
/-- Boundary reservoir action on `rdSiteOccupObs z d` (`\eqref{actionBoudaryRD}`). -/
theorem siteGeneratorLinear_rdBoundaryRates_rdSiteOccupObs {L N ν : ℕ} (hN : 2 ≤ N)
    (σ₁₁ σ₁₂ : ℝ) (ρBdry : Fin N → ℝ) (z : Fin L) (d : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) :
    let α := rdBoundaryRates ν σ₁₁ σ₁₂ ρBdry
    siteGeneratorLinear (fun _ ↦ α) z (rdSiteOccupObs z d) n =
      (ν : ℝ) * σ₁₁ * (ρBdry (speciesIdx d) - (n z (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, (ρBdry (speciesIdx b) - (n z (speciesIdx d) : ℝ)) := by
  intro α; rw [siteGeneratorLinear_apply]
  have hterm : ∀ A B : Fin N, α A * (n z B : ℝ) *
      (rdSiteOccupObs z d (replaceSite n z A B) - rdSiteOccupObs z d n) =
      α A * (n z B : ℝ) *
        ((if A = speciesIdx d then 1 else 0) - (if B = speciesIdx d then 1 else 0)) := fun A B ↦ by
    by_cases hzB : 0 < n z B
    · simp only [rdSiteOccupObs_apply, replaceSite_same, siteTransfer_species_eq_ite hzB d]
    · simp [Nat.eq_zero_of_not_pos hzB]
  simp_rw [hterm, mul_sub, sum_sub_distrib]
  have h1 : (∑ A : Fin N, ∑ B : Fin N, α A * (n z B : ℝ) * if A = speciesIdx d then 1 else 0) =
      α (speciesIdx d) * (ν : ℝ) := by
    rw [sum_eq_single (speciesIdx d)]; · simp [← mul_sum, ← Nat.cast_sum, siteOccupation_sum]
    · intro A _ hAd; exact sum_eq_zero fun _ _ ↦ by simp [hAd]
    · exact fun h ↦ (h (mem_univ _)).elim
  have h2 : (∑ A : Fin N, ∑ B : Fin N, α A * (n z B : ℝ) * if B = speciesIdx d then 1 else 0) =
      totalReservoirRate α * (n z (speciesIdx d) : ℝ) := by
    simp_rw [show ∀ A : Fin N, (∑ B : Fin N, α A * (n z B : ℝ) *
      if B = speciesIdx d then 1 else 0) = α A * (n z (speciesIdx d) : ℝ) from
      fun _ ↦ by rw [sum_eq_single (speciesIdx d)] <;> simp_all,
      ← sum_mul, totalReservoirRate_apply]
  rw [h1, h2]; dsimp only [α]
  rw [totalReservoirRate_rdBoundaryRates hN, rdBoundaryRates_speciesIdx,
    sum_const, card_erase_of_mem (mem_univ d), card_fin, nsmul_eq_mul,
    show ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 by
      rw [Nat.sub_sub, Nat.cast_sub hN, Nat.cast_ofNat]]; ring
private lemma siteGeneratorLinear_rdSiteOccupObs_ne {L N ν : ℕ} (α : Fin N → ℝ)
    {z x : Fin L} (hxz : x ≠ z) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    siteGeneratorLinear (fun _ ↦ α) z (rdSiteOccupObs x d) n = 0 := by
  rw [siteGeneratorLinear_apply]
  exact sum_eq_zero fun _ _ ↦ sum_eq_zero fun _ _ ↦ by simp [replaceSite_of_ne n hxz]
private def rdBondDelta {L N ν : ℕ} (σ₁₁ σ₁₂ : ℝ) (d : Fin (N - 1))
    (n : StirringConfig (Fin L) N ν) (x y : Fin L) : ℝ :=
  (ν : ℝ) * σ₁₁ * ((n y (speciesIdx d) : ℝ) - (n x (speciesIdx d) : ℝ)) +
    (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, ((n y (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ))
private lemma rdEdgeBond_rdSiteOccupObs {L N ν : ℕ} [NeZero N] (σ₁₁ σ₁₂ : ℝ)
    {u v x : Fin L} (huv : u ≠ v) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    σ₁₁ * edgeGeneratorLinear u v (rdSiteOccupObs x d) n +
      σ₁₂ * ∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c u v (rdSiteOccupObs x d) n =
      (if u = x then rdBondDelta σ₁₁ σ₁₂ d n x v else 0) +
        (if v = x then rdBondDelta σ₁₁ σ₁₂ d n x u else 0) := by
  by_cases hux : u = x
  · subst hux; rw [ite_true rfl, ite_false huv.symm, add_zero,
      edgeGeneratorLinear_rdSiteOccupObs_left huv,
      sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_left huv, rdBondDelta]; ring
  · by_cases hvx : v = x
    · subst hvx; rw [ite_false hux, ite_true rfl, zero_add,
        edgeGeneratorLinear_rdSiteOccupObs_right huv,
        sum_stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_right huv, rdBondDelta]; ring
    · rw [ite_false hux, ite_false hvx, add_zero,
        edgeGeneratorLinear_rdSiteOccupObs_other (Ne.symm hux) (Ne.symm hvx), mul_zero, zero_add,
        sum_eq_zero fun c _ ↦ stirringMutationEdgeGeneratorLinear_rdSiteOccupObs_other c
          (Ne.symm hux) (Ne.symm hvx) d n, mul_zero]
/-- Unified action of `rdGeneratorLinear` on `rdSiteOccupObs x d` across all chain sites `x`. -/
theorem rdGeneratorLinear_rdSiteOccupObs_eq_laplacian {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin N → ℝ) (x : Fin L)
    (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    let α := rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft; let β := rdBoundaryRates ν σ₁₁ σ₁₂ ρRight
    rdGeneratorLinear σ₁₁ σ₁₂ Υ α β (rdSiteOccupObs x d) n =
      (ν : ℝ) * σ₁₁ * rdDiscreteLaplacian (ρLeft (speciesIdx d)) (ρRight (speciesIdx d))
          (fun z ↦ (n z (speciesIdx d) : ℝ)) x +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, rdDiscreteLaplacian
          (ρLeft (speciesIdx b)) (ρRight (speciesIdx b)) (fun z ↦ (n z (speciesIdx b) : ℝ)) x +
        Υ * ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  intro α β; rw [rdGeneratorLinear_apply]; have hx_lt := x.isLt
  have hpure : (∑ z : Fin L, pureMutationSiteGeneratorLinear z (rdSiteOccupObs x d) n) =
      ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) :=
    (sum_eq_single x (fun z _ hzx ↦ pureMutationSiteGeneratorLinear_rdSiteOccupObs_ne hzx.symm d n)
      fun hx ↦ (hx (mem_univ x)).elim).trans (pureMutationSiteGeneratorLinear_rdSiteOccupObs_same
      x d n)
  have hedge : ∀ i : Fin (L - 1),
      σ₁₁ * edgeGeneratorLinear ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (rdSiteOccupObs x d) n +
      σ₁₂ * ∑ c : Fin (N - 2), stirringMutationEdgeGeneratorLinear c ⟨i.1, by omega⟩
        ⟨i.1 + 1, by omega⟩ (rdSiteOccupObs x d) n =
      (if (⟨i.1, by omega⟩ : Fin L) = x then rdBondDelta σ₁₁ σ₁₂ d n x ⟨i.1 + 1, by omega⟩
        else 0) + (if (⟨i.1 + 1, by omega⟩ : Fin L) = x then
        rdBondDelta σ₁₁ σ₁₂ d n x ⟨i.1, by omega⟩ else 0) :=
    fun i ↦ rdEdgeBond_rdSiteOccupObs σ₁₁ σ₁₂
      (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega) d n
  simp_rw [hedge, sum_add_distrib, hpure]
  have hs1 : (∑ i : Fin (L - 1), if (⟨i.1, by omega⟩ : Fin L) = x then
      rdBondDelta σ₁₁ σ₁₂ d n x ⟨i.1 + 1, by omega⟩ else 0) =
      if _ : x.1 + 1 = L then 0 else rdBondDelta σ₁₁ σ₁₂ d n x ⟨x.1 + 1, by omega⟩ := by
    by_cases hL1 : x.1 + 1 = L
    · rw [dite_true hL1]; exact sum_eq_zero fun i _ ↦ ite_false
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; have := i.isLt; omega)
    · rw [dite_false hL1, sum_eq_single (⟨x.1, by omega⟩ : Fin (L - 1))]
      · exact ite_true (Fin.ext rfl)
      · intro i _ hi; exact ite_false fun h ↦ hi (Fin.ext (by simpa using congrArg Fin.val h))
      · exact fun h ↦ (h (mem_univ _)).elim
  have hs2 : (∑ i : Fin (L - 1), if (⟨i.1 + 1, by omega⟩ : Fin L) = x then
      rdBondDelta σ₁₁ σ₁₂ d n x ⟨i.1, by omega⟩ else 0) =
      if _ : x.1 = 0 then 0 else rdBondDelta σ₁₁ σ₁₂ d n x ⟨x.1 - 1, by omega⟩ := by
    by_cases h0 : x.1 = 0
    · rw [dite_true h0]; exact sum_eq_zero fun _ _ ↦ ite_false
        (fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
    · rw [dite_false h0, sum_eq_single (⟨x.1 - 1, by omega⟩ : Fin (L - 1))]
      · exact ite_true (Fin.ext (by dsimp; omega))
      · intro i _ hi
        exact ite_false fun h ↦ hi (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp at hv ⊢; omega))
      · exact fun h ↦ (h (mem_univ _)).elim
  rw [hs1, hs2]
  set uM : Fin (N - 1) → ℝ := fun b ↦
    if _ : x.1 = 0 then ρLeft (speciesIdx b) else (n ⟨x.1 - 1, by omega⟩ (speciesIdx b) : ℝ)
  set uP : Fin (N - 1) → ℝ := fun b ↦
    if _ : x.1 + 1 = L then ρRight (speciesIdx b) else (n ⟨x.1 + 1, by omega⟩ (speciesIdx b) : ℝ)
  have hleft : siteGeneratorLinear (fun _ ↦ α) ⟨0, NeZero.pos L⟩ (rdSiteOccupObs x d) n +
      (if _ : x.1 = 0 then 0 else rdBondDelta σ₁₁ σ₁₂ d n x ⟨x.1 - 1, by omega⟩) =
      (ν : ℝ) * σ₁₁ * (uM d - (n x (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, (uM b - (n x (speciesIdx d) : ℝ)) := by
    dsimp only [uM]; by_cases h0 : x.1 = 0
    · have hx : x = ⟨0, NeZero.pos L⟩ := Fin.ext h0
      rw [dite_true h0, add_zero, dite_true h0]; simp_rw [dite_true h0]; rw [hx]
      exact siteGeneratorLinear_rdBoundaryRates_rdSiteOccupObs hN σ₁₁ σ₁₂ ρLeft _ d n
    · rw [dite_false h0, dite_false h0]; simp_rw [dite_false h0]
      rw [siteGeneratorLinear_rdSiteOccupObs_ne α (fun h ↦ h0 (congrArg Fin.val h)), zero_add,
        rdBondDelta]
  have hright : (if _ : x.1 + 1 = L then 0 else rdBondDelta σ₁₁ σ₁₂ d n x ⟨x.1 + 1, by omega⟩) +
      siteGeneratorLinear (fun _ ↦ β) ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩
        (rdSiteOccupObs x d) n =
      (ν : ℝ) * σ₁₁ * (uP d - (n x (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, (uP b - (n x (speciesIdx d) : ℝ)) := by
    dsimp only [uP]; by_cases hL1 : x.1 + 1 = L
    · have hx : x = ⟨L - 1, Nat.sub_lt (NeZero.pos L) Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      rw [dite_true hL1, zero_add, dite_true hL1]; simp_rw [dite_true hL1]; rw [hx]
      exact siteGeneratorLinear_rdBoundaryRates_rdSiteOccupObs hN σ₁₁ σ₁₂ ρRight _ d n
    · rw [dite_false hL1, dite_false hL1]; simp_rw [dite_false hL1]
      rw [siteGeneratorLinear_rdSiteOccupObs_ne β
        (fun h ↦ hL1 (by have hv := congrArg Fin.val h; dsimp at hv; omega)), add_zero, rdBondDelta]
  have hlap : ∀ b : Fin (N - 1), rdDiscreteLaplacian (ρLeft (speciesIdx b))
      (ρRight (speciesIdx b)) (fun z ↦ (n z (speciesIdx b) : ℝ)) x =
      (uM b - (n x (speciesIdx d) : ℝ)) + (uP b - (n x (speciesIdx d) : ℝ)) -
        2 * ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := fun b ↦ by
    rw [rdDiscreteLaplacian_def]; dsimp only [uM, uP]; ring
  rw [hlap d]; simp_rw [hlap]
  have hsum_lap : ∑ b ∈ univ.erase d,
      ((uM b - (n x (speciesIdx d) : ℝ)) + (uP b - (n x (speciesIdx d) : ℝ)) -
        2 * ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ))) =
      (∑ b ∈ univ.erase d, (uM b - (n x (speciesIdx d) : ℝ))) +
        (∑ b ∈ univ.erase d, (uP b - (n x (speciesIdx d) : ℝ))) -
        2 * ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hsum_lap]; linear_combination hleft + hright
/-- Interior generator action `\eqref{DifferenceEquation}` (`main.tex:2064`). -/
theorem rdGeneratorLinear_rdSiteOccupObs_interior {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin N → ℝ) {x : Fin L}
    (hx0 : 0 < x.1) (hxL : x.1 + 1 < L) (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    rdGeneratorLinear σ₁₁ σ₁₂ Υ (rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft)
        (rdBoundaryRates ν σ₁₁ σ₁₂ ρRight) (rdSiteOccupObs x d) n =
      (ν : ℝ) * σ₁₁ * ((n ⟨x.1 + 1, hxL⟩ (speciesIdx d) : ℝ) +
          (n ⟨x.1 - 1, by omega⟩ (speciesIdx d) : ℝ) - 2 * (n x (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, ((n ⟨x.1 + 1, hxL⟩ (speciesIdx b) : ℝ) +
          (n ⟨x.1 - 1, by omega⟩ (speciesIdx b) : ℝ) - 2 * (n x (speciesIdx b) : ℝ)) +
        Υ * ∑ b ∈ univ.erase d, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx d) : ℝ)) := by
  rw [rdGeneratorLinear_rdSiteOccupObs_eq_laplacian hL hN]
  simp_rw [rdDiscreteLaplacian_interior _ _ _ hx0 hxL]
/-- Left boundary generator action `\eqref{actionBDLine}` (`main.tex:2068`). -/
theorem rdGeneratorLinear_rdSiteOccupObs_left {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin N → ℝ)
    (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    rdGeneratorLinear σ₁₁ σ₁₂ Υ (rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft)
        (rdBoundaryRates ν σ₁₁ σ₁₂ ρRight) (rdSiteOccupObs ⟨0, by omega⟩ d) n =
      (ν : ℝ) * σ₁₁ * (ρLeft (speciesIdx d) - 2 * (n ⟨0, by omega⟩ (speciesIdx d) : ℝ) +
          (n ⟨1, by omega⟩ (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, (ρLeft (speciesIdx b) -
          2 * (n ⟨0, by omega⟩ (speciesIdx b) : ℝ) + (n ⟨1, by omega⟩ (speciesIdx b) : ℝ)) +
        Υ * ∑ b ∈ univ.erase d,
          ((n ⟨0, by omega⟩ (speciesIdx b) : ℝ) - (n ⟨0, by omega⟩ (speciesIdx d) : ℝ)) := by
  rw [rdGeneratorLinear_rdSiteOccupObs_eq_laplacian hL hN]; simp_rw [rdDiscreteLaplacian_left hL]
/-- Right boundary generator action (`main.tex:2070`). -/
theorem rdGeneratorLinear_rdSiteOccupObs_right {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin N → ℝ)
    (d : Fin (N - 1)) (n : StirringConfig (Fin L) N ν) :
    rdGeneratorLinear σ₁₁ σ₁₂ Υ (rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft)
        (rdBoundaryRates ν σ₁₁ σ₁₂ ρRight) (rdSiteOccupObs ⟨L - 1, by omega⟩ d) n =
      (ν : ℝ) * σ₁₁ * (ρRight (speciesIdx d) - 2 * (n ⟨L - 1, by omega⟩ (speciesIdx d) : ℝ) +
          (n ⟨L - 2, by omega⟩ (speciesIdx d) : ℝ)) +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase d, (ρRight (speciesIdx b) -
          2 * (n ⟨L - 1, by omega⟩ (speciesIdx b) : ℝ) +
          (n ⟨L - 2, by omega⟩ (speciesIdx b) : ℝ)) +
        Υ * ∑ b ∈ univ.erase d, ((n ⟨L - 1, by omega⟩ (speciesIdx b) : ℝ) -
          (n ⟨L - 1, by omega⟩ (speciesIdx d) : ℝ)) := by
  rw [rdGeneratorLinear_rdSiteOccupObs_eq_laplacian hL hN]; simp_rw [rdDiscreteLaplacian_right hL]
private lemma dotProduct_rdDiscreteLaplacian {L N ν : ℕ}
    {μ : StirringConfig (Fin L) N ν → ℝ} (hμ : ∑ n, μ n = 1)
    (uLeft uRight : ℝ) (b : Fin (N - 1)) (x : Fin L) :
    dotProduct μ (fun n ↦ rdDiscreteLaplacian uLeft uRight (fun z ↦ (n z (speciesIdx b) : ℝ)) x) =
      rdDiscreteLaplacian uLeft uRight (fun z ↦ dotProduct μ (rdSiteOccupObs z b)) x := by
  have hm : dotProduct μ (fun n ↦
      if _ : x.1 = 0 then uLeft else (n ⟨x.1 - 1, by omega⟩ (speciesIdx b) : ℝ)) =
      if _ : x.1 = 0 then uLeft else dotProduct μ (rdSiteOccupObs ⟨x.1 - 1, by omega⟩ b) := by
    by_cases h0 : x.1 = 0
    · simp_rw [dite_true h0]; simp [dotProduct, ← sum_mul, hμ]
    · simp_rw [dite_false h0]; rfl
  have hp : dotProduct μ (fun n ↦
      if _ : x.1 + 1 = L then uRight else (n ⟨x.1 + 1, by omega⟩ (speciesIdx b) : ℝ)) =
      if _ : x.1 + 1 = L then uRight else dotProduct μ (rdSiteOccupObs ⟨x.1 + 1, by omega⟩ b) := by
    by_cases hL1 : x.1 + 1 = L
    · simp_rw [dite_true hL1]; simp [dotProduct, ← sum_mul, hμ]
    · simp_rw [dite_false hL1]; rfl
  simp only [rdDiscreteLaplacian_def]
  rw [show (fun n : StirringConfig (Fin L) N ν ↦
      (if _ : x.1 = 0 then uLeft else (n ⟨x.1 - 1, by omega⟩ (speciesIdx b) : ℝ)) +
      (if _ : x.1 + 1 = L then uRight else (n ⟨x.1 + 1, by omega⟩ (speciesIdx b) : ℝ)) -
      2 * (n x (speciesIdx b) : ℝ)) =
      (fun n ↦ if _ : x.1 = 0 then uLeft else (n ⟨x.1 - 1, by omega⟩ (speciesIdx b) : ℝ)) +
      (fun n ↦ if _ : x.1 + 1 = L then uRight else (n ⟨x.1 + 1, by omega⟩ (speciesIdx b) : ℝ)) -
      (2 : ℝ) • rdSiteOccupObs x b from rfl,
    dotProduct_sub, dotProduct_add, dotProduct_smul, hm, hp, smul_eq_mul]
/-- Closed $(N - 1)$-species linear reaction-diffusion ODE system `\eqref{NSpeciesRD}`. -/
theorem rdAverageDensity_hasDerivAt_nSpecies {L N ν : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin N → ℝ)
    {μ₀ : StirringConfig (Fin L) N ν → ℝ} (hμ₀ : ∑ n, μ₀ n = 1)
    (x : Fin L) (a : Fin (N - 1)) (t : ℝ) :
    let Q := rdGeneratorMatrix (L := L) (N := N) (ν := ν) σ₁₁ σ₁₂ Υ
      (rdBoundaryRates ν σ₁₁ σ₁₂ ρLeft) (rdBoundaryRates ν σ₁₁ σ₁₂ ρRight)
    HasDerivAt (rdAverageDensity Q μ₀ x a)
      ((ν : ℝ) * σ₁₁ * rdDiscreteLaplacian (ρLeft (speciesIdx a)) (ρRight (speciesIdx a))
          (fun z ↦ rdAverageDensity Q μ₀ z a t) x +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase a, rdDiscreteLaplacian (ρLeft (speciesIdx b))
          (ρRight (speciesIdx b)) (fun z ↦ rdAverageDensity Q μ₀ z b t) x +
        Υ * ∑ b ∈ univ.erase a, (rdAverageDensity Q μ₀ x b t - rdAverageDensity Q μ₀ x a t)) t := by
  intro Q; refine (rdAverageDensity_hasDerivAt Q μ₀ x a t).congr_deriv ?_
  set μt : StirringConfig (Fin L) N ν → ℝ := μ₀ ᵥ* NormedSpace.exp (t • Q)
  have hrow : ∀ n, ∑ m, Q n m = 0 := rdGeneratorMatrix_row_sum σ₁₁ σ₁₂ Υ _ _
  have hμt : ∑ n, μt n = 1 := by
    simp only [μt, Matrix.vecMul, dotProduct]
    rw [sum_comm]; simp_rw [← mul_sum, Matrix.sum_exp_smul_row_eq_one hrow t, mul_one]; exact hμ₀
  rw [show Q *ᵥ rdSiteOccupObs x a = fun n ↦
      (ν : ℝ) * σ₁₁ * rdDiscreteLaplacian (ρLeft (speciesIdx a)) (ρRight (speciesIdx a))
          (fun z ↦ (n z (speciesIdx a) : ℝ)) x +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase a, rdDiscreteLaplacian (ρLeft (speciesIdx b))
          (ρRight (speciesIdx b)) (fun z ↦ (n z (speciesIdx b) : ℝ)) x +
        Υ * ∑ b ∈ univ.erase a, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx a) : ℝ)) from by
    ext n; rw [rdGeneratorMatrix_mulVec_apply]
    exact rdGeneratorLinear_rdSiteOccupObs_eq_laplacian hL hN σ₁₁ σ₁₂ Υ ρLeft ρRight x a n]
  have hsum_dp : ∀ (s : Finset (Fin (N - 1))) (g : Fin (N - 1) → StirringConfig (Fin L) N ν → ℝ),
      dotProduct μt (fun n ↦ ∑ b ∈ s, g b n) = ∑ b ∈ s, dotProduct μt (g b) := fun s g ↦ by
    simp only [dotProduct, mul_sum]; exact Finset.sum_comm
  rw [show (fun n : StirringConfig (Fin L) N ν ↦
      (ν : ℝ) * σ₁₁ * rdDiscreteLaplacian (ρLeft (speciesIdx a)) (ρRight (speciesIdx a))
          (fun z ↦ (n z (speciesIdx a) : ℝ)) x +
        (ν : ℝ) * σ₁₂ * ∑ b ∈ univ.erase a, rdDiscreteLaplacian (ρLeft (speciesIdx b))
          (ρRight (speciesIdx b)) (fun z ↦ (n z (speciesIdx b) : ℝ)) x +
        Υ * ∑ b ∈ univ.erase a, ((n x (speciesIdx b) : ℝ) - (n x (speciesIdx a) : ℝ))) =
      ((ν : ℝ) * σ₁₁) • (fun n ↦ rdDiscreteLaplacian (ρLeft (speciesIdx a)) (ρRight (speciesIdx a))
          (fun z ↦ (n z (speciesIdx a) : ℝ)) x) +
        ((ν : ℝ) * σ₁₂) • (fun n ↦ ∑ b ∈ univ.erase a, rdDiscreteLaplacian (ρLeft (speciesIdx b))
          (ρRight (speciesIdx b)) (fun z ↦ (n z (speciesIdx b) : ℝ)) x) +
        Υ • (fun n ↦ ∑ b ∈ univ.erase a, (rdSiteOccupObs x b n - rdSiteOccupObs x a n)) from rfl,
    dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hsum_dp, hsum_dp]
  simp_rw [dotProduct_rdDiscreteLaplacian hμt,
    show ∀ b : Fin (N - 1), (fun n ↦ rdSiteOccupObs x b n - rdSiteOccupObs x a n) =
      rdSiteOccupObs (ν := ν) x b - rdSiteOccupObs x a from fun _ ↦ rfl, dotProduct_sub]
  rfl
/-- Two-species hard-core ($N = 3, \nu = 1$) reaction-diffusion ODE `\eqref{2SpeciesRD}`. -/
theorem rdAverageDensity_hasDerivAt_twoSpecies {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (σ₁₁ σ₁₂ Υ : ℝ) (ρLeft ρRight : Fin 3 → ℝ)
    {μ₀ : StirringConfig (Fin L) 3 1 → ℝ} (hμ₀ : ∑ n, μ₀ n = 1)
    (x : Fin L) (a : Fin 2) (t : ℝ) :
    let Q := rdGeneratorMatrix (L := L) (N := 3) (ν := 1) σ₁₁ σ₁₂ Υ
      (rdBoundaryRates 1 σ₁₁ σ₁₂ ρLeft) (rdBoundaryRates 1 σ₁₁ σ₁₂ ρRight)
    let aBar : Fin 2 := 1 - a
    HasDerivAt (rdAverageDensity Q μ₀ x a)
      (σ₁₁ * rdDiscreteLaplacian (ρLeft (speciesIdx a)) (ρRight (speciesIdx a))
          (fun z ↦ rdAverageDensity Q μ₀ z a t) x +
        σ₁₂ * rdDiscreteLaplacian (ρLeft (speciesIdx aBar)) (ρRight (speciesIdx aBar))
          (fun z ↦ rdAverageDensity Q μ₀ z aBar t) x +
        Υ * (rdAverageDensity Q μ₀ x aBar t - rdAverageDensity Q μ₀ x a t)) t := by
  intro Q aBar
  refine (rdAverageDensity_hasDerivAt_nSpecies hL (by omega) σ₁₁ σ₁₂ Υ ρLeft ρRight hμ₀ x a
    t).congr_deriv ?_
  have herase : (univ.erase a : Finset (Fin 2)) = {aBar} := by fin_cases a <;> decide
  rw [herase, sum_singleton, sum_singleton, Nat.cast_one, one_mul, one_mul]
/-- Counterexample to `main.tex:2023`: the extra $\nu$ factor yields $\nu^2 \sigma_{11}$ at
$\nu = 2$, violating `\eqref{actionGraphRD}` (`main.tex:2300`). -/
theorem not_rdPaperEdgeGen_differenceEquation :
    ∃ n : StirringConfig (Fin 3) 3 2,
      (2 : ℝ) * 1 * edgeGeneratorLinear (0 : Fin 3) 1 (rdSiteOccupObs 1 0) n ≠
        (2 : ℝ) * 1 * ((n 0 (speciesIdx 0) : ℝ) - (n 1 (speciesIdx 0) : ℝ)) := by
  let s0 : SiteOccupation 3 2 := ⟨![2, 0, 0], by decide⟩
  let s1 : SiteOccupation 3 2 := ⟨![0, 0, 2], by decide⟩
  refine ⟨fun x ↦ if x = 0 then s0 else s1, ?_⟩
  rw [edgeGeneratorLinear_rdSiteOccupObs_right (by decide : (0 : Fin 3) ≠ 1)]
  have h0 : (speciesIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (val_speciesIdx _)
  simp [s0, s1, h0]
/-- Counterexample to `main.tex:2019, 2023, 2048`: summing pure mutation only over bonds
`Fin (L - 1)` omits site `L - 1`, violating the right boundary action under strictly positive
Markovian parameters (`σ₁₁ = 2, σ₁₂ = 1, Υ = 3`, `ρ = ![1/3, 1/3, 1/3]`, `0 < α`). -/
theorem not_rdPaperBondMutation_rightBoundary :
    let ρ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let α := rdBoundaryRates 1 2 1 ρ
    (∀ A, 0 < ρ A) ∧ (∑ A : Fin 3, ρ A = 1) ∧ (∀ A, 0 < α A) ∧
      ∃ n : StirringConfig (Fin 2) 3 1,
        (siteGeneratorLinear (fun _ ↦ α) 0 (rdSiteOccupObs 1 0) n +
          (2 * edgeGeneratorLinear 0 1 (rdSiteOccupObs 1 0) n +
            1 * ∑ c : Fin 1, stirringMutationEdgeGeneratorLinear c 0 1 (rdSiteOccupObs 1 0) n +
            (3 - 2 * (1 : ℝ) * 1) * pureMutationSiteGeneratorLinear 0 (rdSiteOccupObs 1 0) n) +
          siteGeneratorLinear (fun _ ↦ α) 1 (rdSiteOccupObs 1 0) n) ≠
        rdGeneratorLinear 2 1 3 α α (rdSiteOccupObs 1 0) n := by
  intro ρ α
  have h0 : (speciesIdx (0 : Fin 2) : Fin 3) = 0 := Fin.ext (val_speciesIdx _)
  have h1 : (speciesIdx (1 : Fin 2) : Fin 3) = 1 := Fin.ext (val_speciesIdx _)
  have hρpos : ∀ A : Fin 3, 0 < ρ A := fun A ↦ by fin_cases A <;> norm_num [ρ]
  have hρsum : ∑ A : Fin 3, ρ A = (1 : ℕ) := by norm_num [Fin.sum_univ_three, ρ]
  refine ⟨hρpos, by simpa using hρsum,
    rdBoundaryRates_pos (by omega) (by norm_num) zero_le_one hρpos hρsum, ?_⟩
  let s1 : SiteOccupation 3 1 := ⟨![0, 1, 0], by decide⟩
  refine ⟨fun _ ↦ s1, fun h ↦ ?_⟩
  set f0 : StirringConfig (Fin 2) 3 1 → ℝ := rdSiteOccupObs (1 : Fin 2) (0 : Fin 2)
  have hdiff : rdGeneratorLinear 2 1 3 α α f0 (fun _ ↦ s1) -
      (siteGeneratorLinear (fun _ ↦ α) 0 f0 (fun _ ↦ s1) +
        (2 * edgeGeneratorLinear 0 1 f0 (fun _ ↦ s1) +
          1 * ∑ c : Fin 1, stirringMutationEdgeGeneratorLinear c 0 1 f0 (fun _ ↦ s1) +
          (3 - 2 * (1 : ℝ) * 1) * pureMutationSiteGeneratorLinear 0 f0 (fun _ ↦ s1)) +
        siteGeneratorLinear (fun _ ↦ α) 1 f0 (fun _ ↦ s1)) =
      pureMutationSiteGeneratorLinear 1 f0 (fun _ ↦ s1) := by
    rw [rdGeneratorLinear_apply, Fin.sum_univ_one, Fin.sum_univ_two]; dsimp; ring
  rw [h, sub_self] at hdiff; dsimp only [f0] at hdiff
  rw [pureMutationSiteGeneratorLinear_rdSiteOccupObs_same,
    show (univ.erase (0 : Fin 2)) = {1} by decide, sum_singleton] at hdiff
  simp [s1, h0, h1] at hdiff
end AppendixD
end Papers.arxiv_2312_15532
