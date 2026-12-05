module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04968.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Perron–Frobenius Theorem, Irreducibility, and Mixing Families

This module formalizes the matrix-theoretic and mixing results from Sections II–IV of
Binkowski, Koßmann, Ziegler, and Schwonnek, *Elementary Proof of QAOA Convergence*
(`arXiv:2302.04968`):

- **Theorem 4** (`perron_frobenius`): every component-wise
  non-negative irreducible matrix `A ∈ ℂ^{ι × ι}` (on nonempty finite `ι`) admits a non-degenerate
  largest eigenvalue `r ≥ 0` (algebraic and geometric multiplicity `1`, dominating `‖μ‖` for every
  eigenvalue `μ`), proved via `TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`.
- **Corollary 6** (`isCoordIrreducible_diag_add`): adding
  any diagonal matrix `A` to an irreducible matrix `B` preserves irreducibility.
- **Proposition 9** (`isMixerHamiltonian_sum_of_isMixingFamily`,
  `isMixingFamily_iff_isMixerHamiltonian_sum`,
  `not_isMixingFamily_of_isMixerHamiltonian_sum_counterexample`): a mixing family sums to a mixer
  Hamiltonian; conversely, assuming individual feasibility preservation and entrywise
  non-negativity, `{B_i}` is a mixing family iff `∑ i, B i` is a mixer (together with a concrete
  counterexample showing the converse fails without individual non-negativity).
- **Non-degeneracy of the top eigenvalue along `[0, 1)`**
  (`linearInterp_hasSimpleLargestEigenvalue`), the core spectral input to Theorem 7.
- Verification that the standard unconstrained QAOA mixer `B = ∑ σ_x^{(n)}` is a mixer Hamiltonian
  with `|+⟩` as its highest energy state (`standardQAOAMixer_isMixer`,
  `uniformSuperposition_isHighestEnergyState`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix
open Complex

namespace Papers.arxiv_2302_04968

/-! ### Corollary 6: Adding a diagonal matrix preserves irreducibility -/

/-- **Corollary 6**: if `A ∈ ℂ^{ι × ι}` is diagonal and
`B ∈ ℂ^{ι × ι}` is irreducible, then `A + B` is irreducible. -/
theorem isCoordIrreducible_diag_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : ∀ i j, i ≠ j → A i j = 0) (hB : IsCoordIrreducible B) :
    IsCoordIrreducible (A + B) := by
  rw [isCoordIrreducible_iff] at hB ⊢
  intro J hne hnu
  obtain ⟨j, hj, i, hi, hij⟩ := hB J hne hnu
  have hne_ij : i ≠ j := fun h ↦ hi (h ▸ hj)
  refine ⟨j, hj, i, hi, ?_⟩
  simp [hA i j hne_ij, hij]

/-- Scaling an irreducible complex matrix by a nonzero scalar preserves irreducibility. -/
theorem isCoordIrreducible_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) (hB : IsCoordIrreducible B) :
    IsCoordIrreducible (c • B) := by
  rw [isCoordIrreducible_iff] at hB ⊢
  intro J hne hnu
  obtain ⟨j, hj, i, hi, hij⟩ := hB J hne hnu
  exact ⟨j, hj, i, hi, by simp [hc, hij]⟩

/-! ### Bridge to Mathlib `Matrix.IsIrreducible` and Theorem 4 (Perron–Frobenius) -/

private theorem realPartMatrix_isIrreducible_of_nontrivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] {A : Matrix ι ι ℂ} (hnn : IsEntrywiseNonnegComplex A)
    (hirr : IsCoordIrreducible A) :
    (realPartMatrix A).IsIrreducible := by
  let M : Matrix ι ι ℝ := realPartMatrix A
  have hMnn : ∀ i j, 0 ≤ M i j := realPartMatrix_nonneg hnn
  have hreach : ∀ a b : ι, Nonempty (@Quiver.Path ι (Matrix.toQuiver M) a b) := by
    intro a b
    let _ : Quiver ι := Matrix.toQuiver M
    let J : Set ι := {i : ι | Nonempty (Quiver.Path i b)}
    have hbJ : b ∈ J := ⟨Quiver.Path.nil⟩
    have hJ_univ : J = Set.univ := by
      by_contra hnu
      obtain ⟨j, ⟨pj⟩, i, hi, hij⟩ := (isCoordIrreducible_iff A).mp hirr J ⟨b, hbJ⟩ hnu
      have hre_ne : M i j ≠ 0 := by
        intro h0
        apply hij
        exact Complex.ext (by simpa [M] using h0) (isEntrywiseNonnegComplex_iff.mp hnn i j).1
      have hpos : 0 < M i j := lt_of_le_of_ne (hMnn i j) hre_ne.symm
      have hedge : i ⟶ j := PLift.up hpos
      have hpath : Quiver.Path i b := (Quiver.Path.nil.cons hedge).comp pj
      exact hi ⟨hpath⟩
    have haJ : a ∈ J := by rw [hJ_univ]; trivial
    exact haJ
  refine ⟨hMnn, ?_⟩
  let _ : Quiver ι := Matrix.toQuiver M
  rw [Quiver.isSStronglyConnected_iff]
  intro a b
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hca⟩ := exists_ne a
    obtain ⟨p₁⟩ := hreach a c
    obtain ⟨p₂⟩ := hreach c a
    refine ⟨p₁.comp p₂, ?_⟩
    rw [Quiver.Path.length_comp]
    have hp1 : 0 < p₁.length := by
      cases p₁ with
      | nil => exact (hca rfl).elim
      | cons _ _ => simp
    omega
  · obtain ⟨p⟩ := hreach a b
    refine ⟨p, ?_⟩
    cases p with
    | nil => exact (hab rfl).elim
    | cons _ _ => simp

/-- **Theorem 4 (Perron–Frobenius)**: every component-wise
non-negative irreducible matrix `A ∈ ℂ^{ι × ι}` on a nonempty finite index type admits a real
non-degenerate largest eigenvalue `r ≥ 0` (simple root of the characteristic polynomial,
one-dimensional eigenspace, and `‖μ‖ ≤ r` for every eigenvalue `μ` of `A`). -/
theorem perron_frobenius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hnn : IsEntrywiseNonnegComplex A) (hirr : IsCoordIrreducible A) :
    ∃ r : ℝ, 0 ≤ r ∧
      A.charpoly.rootMultiplicity (r : ℂ) = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (r : ℂ)) = 1 ∧
      ∀ μ : ℂ, A.charpoly.IsRoot μ → ‖μ‖ ≤ r := by
  have hnn' := isEntrywiseNonnegComplex_iff.mp hnn
  rcases subsingleton_or_nontrivial ι with hsub | hnt
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have _ : Unique ι := uniqueOfSubsingleton i₀
    let r : ℝ := (A i₀ i₀).re
    have hA_eq : A = Matrix.diagonal (fun _ : ι ↦ (r : ℂ)) := by
      ext i j
      rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, Matrix.diagonal_apply_eq]
      exact Complex.ext rfl (hnn' i₀ i₀).1
    have hcp : A.charpoly = Polynomial.X - Polynomial.C (r : ℂ) := by
      rw [hA_eq, Matrix.charpoly_diagonal, Finset.univ_unique, Finset.prod_singleton]
    refine ⟨r, (hnn' i₀ i₀).2, ?_, ?_, ?_⟩
    · rw [hcp, Polynomial.rootMultiplicity_X_sub_C]
      simp
    · have heig_top : Module.End.eigenspace (Matrix.toLin' A) (r : ℂ) = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro v
        rw [Module.End.mem_eigenspace_iff]
        ext i
        rw [Matrix.toLin'_apply, hA_eq, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      rw [heig_top, finrank_top, Module.finrank_pi, Fintype.card_unique]
    · intro μ hμ
      rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_eq_zero] at hμ
      subst hμ
      simpa [Real.norm_eq_abs] using (abs_of_nonneg (hnn' i₀ i₀).2).le
  · have hM_irr : (realPartMatrix A).IsIrreducible :=
      realPartMatrix_isIrreducible_of_nontrivial hnn hirr
    obtain ⟨r, hr_pos, v, hv_pos, hMv⟩ := hM_irr.exists_mulVec_eq_smul
    have hmap : (realPartMatrix A).map Complex.ofReal = A := map_ofReal_realPartMatrix hnn
    have hmult_R : (realPartMatrix A).charpoly.rootMultiplicity r = 1 :=
      hM_irr.rootMultiplicity_charpoly_eq_one hv_pos hMv
    have hcp_map : A.charpoly = (realPartMatrix A).charpoly.map (algebraMap ℝ ℂ) := by
      have hmap' : (realPartMatrix A).map (algebraMap ℝ ℂ) = A := hmap
      conv_lhs => rw [← hmap']
      exact Matrix.charpoly_map (realPartMatrix A) (algebraMap ℝ ℂ)
    have hmult_C : A.charpoly.rootMultiplicity (r : ℂ) = 1 := by
      rw [hcp_map]
      have hring := Polynomial.eq_rootMultiplicity_map
        (f := algebraMap ℝ ℂ) (p := (realPartMatrix A).charpoly) Complex.ofReal_injective r
      simpa using hring.symm.trans hmult_R
    let vC : ι → ℂ := fun i ↦ (v i : ℂ)
    have hvC_ne : vC ≠ 0 := by
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      intro h0
      have := congrFun h0 i₀
      simp only [vC, Pi.zero_apply, Complex.ofReal_eq_zero] at this
      exact (hv_pos i₀).ne' this
    have hvC_eig : A *ᵥ vC = (r : ℂ) • vC := by
      ext i
      rw [← hmap]
      have hi := congrFun hMv i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        vC] at hi ⊢
      exact_mod_cast hi
    have hfinrank : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' A) (r : ℂ)) = 1 := by
      have hspan : Module.End.eigenspace (Matrix.toLin' A) (r : ℂ) = Submodule.span ℂ {vC} := by
        apply le_antisymm
        · intro w hw
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw
          have hre : realPartMatrix A *ᵥ (fun i ↦ (w i).re) = r • (fun i ↦ (w i).re) := by
            ext i
            have hi := congrArg Complex.re (congrFun hw i)
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.re_sum,
              Complex.mul_re] at hi ⊢
            convert hi using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [realPartMatrix_apply, (hnn' i j).1]
            · simp
          have him : realPartMatrix A *ᵥ (fun i ↦ (w i).im) = r • (fun i ↦ (w i).im) := by
            ext i
            have hi := congrArg Complex.im (congrFun hw i)
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Complex.im_sum,
              Complex.mul_im] at hi ⊢
            convert hi using 1
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [realPartMatrix_apply, (hnn' i j).1]
            · simp
          obtain ⟨c₁, hc₁⟩ := hM_irr.exists_eq_smul_of_mulVec_eq_smul hv_pos hMv hre
          obtain ⟨c₂, hc₂⟩ := hM_irr.exists_eq_smul_of_mulVec_eq_smul hv_pos hMv him
          rw [Submodule.mem_span_singleton]
          refine ⟨(c₁ : ℂ) + (c₂ : ℂ) * Complex.I, ?_⟩
          funext i
          apply Complex.ext
          · have h1 := congrFun hc₁ i
            simp only [Pi.smul_apply, smul_eq_mul] at h1
            simp [vC, h1]
          · have h2 := congrFun hc₂ i
            simp only [Pi.smul_apply, smul_eq_mul] at h2
            simp [vC, h2]
        · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff,
            Matrix.toLin'_apply]
          exact hvC_eig
      rw [hspan, finrank_span_singleton hvC_ne]
    refine ⟨r, hr_pos.le, hmult_C, hfinrank, ?_⟩
    intro μ hμ
    have hhas : Module.End.HasEigenvalue (Matrix.toLin' A) μ := by
      rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
      simpa [Matrix.charpoly_toLin'] using hμ
    obtain ⟨z, hz_mem, hz_ne⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hhas
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hz_mem
    have hz_map : (realPartMatrix A).map Complex.ofReal *ᵥ z = μ • z := by
      rwa [hmap]
    exact Matrix.norm_le_of_mulVec_le_smul hM_irr.nonneg hv_pos hMv.le hz_ne hz_map

/-! ### Proposition 9: Mixing family vs. sum mixer Hamiltonian -/

private theorem feasibleCoordSubspace_inv_iff {N : ℕ} (P : CombinatorialOptProblem N)
    {B : QubitSpace N →L[ℂ] QubitSpace N} (hB_inv : ∀ ψ ∈ solutionSpace P, B ψ ∈ solutionSpace P)
    (J : Set P.feasible) :
    (∀ ψ ∈ feasibleCoordSubspace P J, B ψ ∈ feasibleCoordSubspace P J) ↔
      ∀ w ∈ J, ∀ z ∉ J, feasibleMatrix P B z w = 0 := by
  constructor
  · intro h w hw z hz
    have hmem : ket w.1 ∈ feasibleCoordSubspace P J := by
      rw [mem_feasibleCoordSubspace_iff]
      refine ⟨fun u hu ↦ by
        have hne : u ≠ w.1 := fun hEq ↦ hu (hEq ▸ w.2)
        simp [hne], fun u hu ↦ ?_⟩
      have hne : u.1 ≠ w.1 := fun hEq ↦ hu (Subtype.ext hEq ▸ hw)
      simp [hne]
    have hBw := h (ket w.1) hmem
    have h0 := ((mem_feasibleCoordSubspace_iff P J (B (ket w.1))).mp hBw).2 z hz
    simpa [feasibleMatrix_apply] using h0
  · intro h ψ hψ
    rw [mem_feasibleCoordSubspace_iff] at hψ ⊢
    refine ⟨fun u hu ↦ (mem_solutionSpace_iff P _).mp
      (hB_inv _ ((mem_solutionSpace_iff P ψ).mpr hψ.1)) u hu, fun z hz ↦ ?_⟩
    rw [← inner_ket_left]
    conv_lhs => rw [← sum_inner_ket_smul ψ]
    rw [map_sum, inner_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [map_smul, inner_smul_right]
    by_cases hwf : w ∈ P.feasible
    · by_cases hwJ : (⟨w, hwf⟩ : P.feasible) ∈ J
      · have h0 := h ⟨w, hwf⟩ hwJ z hz
        rw [feasibleMatrix_apply] at h0
        simp [h0]
      · simp [hψ.2 ⟨w, hwf⟩ hwJ]
    · simp [hψ.1 w hwf]

/-- **Proposition 9 (forward direction)**:
if `{B_i}_{i : Fin k}` is a mixing family for a COP `P`, then `B_I := ∑ i, B i` is a mixer
Hamiltonian for `P`. -/
theorem isMixerHamiltonian_sum_of_isMixingFamily {N k : ℕ} {P : CombinatorialOptProblem N}
    {B : Fin k → QubitSpace N →L[ℂ] QubitSpace N} (hB : IsMixingFamily P B) :
    IsMixerHamiltonian P (∑ i : Fin k, B i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (hB.isSelfAdjoint i).star_eq
  · intro ψ hψ
    rw [sum_apply]
    exact Submodule.sum_mem _ fun i _ ↦ hB.preserves_solutionSpace i ψ hψ
  · rw [isEntrywiseNonnegComplex_iff]
    intro z w
    rw [feasibleMatrix_sum, Matrix.sum_apply, Complex.im_sum, Complex.re_sum]
    exact ⟨Finset.sum_eq_zero fun i _ ↦
        (isEntrywiseNonnegComplex_iff.mp (hB.entrywise_nonneg i) z w).1,
      Finset.sum_nonneg fun i _ ↦
        (isEntrywiseNonnegComplex_iff.mp (hB.entrywise_nonneg i) z w).2⟩
  · let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
    rw [isCoordIrreducible_iff]
    intro J hne hnu
    by_contra hno
    push Not at hno
    have hall : ∀ i : Fin k, ∀ ψ ∈ feasibleCoordSubspace P J,
        B i ψ ∈ feasibleCoordSubspace P J := by
      intro i
      rw [feasibleCoordSubspace_inv_iff P (hB.preserves_solutionSpace i)]
      intro w hw z hz
      have hsum0 : (∑ j : Fin k, feasibleMatrix P (B j) z w) = 0 := by
        simpa [feasibleMatrix_sum, Matrix.sum_apply] using hno w hw z hz
      have hre0 : (∑ j : Fin k, (feasibleMatrix P (B j) z w).re) = 0 := by
        simpa [Complex.re_sum] using congrArg Complex.re hsum0
      have hi_re : (feasibleMatrix P (B i) z w).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          (isEntrywiseNonnegComplex_iff.mp (hB.entrywise_nonneg j) z w).2).mp hre0 i
            (Finset.mem_univ i)
      exact Complex.ext hi_re (isEntrywiseNonnegComplex_iff.mp (hB.entrywise_nonneg i) z w).1
    rcases hB.trivial_invariant_coordSubspace J hall with hbot | htop
    · exact hne.ne_empty ((feasibleCoordSubspace_eq_bot_iff P J).mp hbot)
    · exact hnu ((feasibleCoordSubspace_eq_solutionSpace_iff P J).mp htop)

/-- **Proposition 9 (sharp biconditional)**:
assuming each `B_i` is self-adjoint, preserves `𝒮`, and is component-wise non-negative on `𝒮`,
`{B_i}` is a mixing family iff `B_I := ∑ i, B i` is a mixer Hamiltonian. -/
theorem isMixingFamily_iff_isMixerHamiltonian_sum {N k : ℕ} {P : CombinatorialOptProblem N}
    {B : Fin k → QubitSpace N →L[ℂ] QubitSpace N}
    (hsa : ∀ i, IsSelfAdjoint (B i))
    (hinv : ∀ i, ∀ ψ ∈ solutionSpace P, B i ψ ∈ solutionSpace P)
    (hnn : ∀ i, IsEntrywiseNonnegComplex (feasibleMatrix P (B i))) :
    IsMixingFamily P B ↔ IsMixerHamiltonian P (∑ i : Fin k, B i) := by
  constructor
  · exact isMixerHamiltonian_sum_of_isMixingFamily
  · intro hmix
    refine ⟨hsa, hinv, hnn, ?_⟩
    intro J hJ
    let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
    have hsum_inv : ∀ w ∈ J, ∀ z ∉ J, feasibleMatrix P (∑ i : Fin k, B i) z w = 0 := by
      intro w hw z hz
      rw [feasibleMatrix_sum, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      exact (feasibleCoordSubspace_inv_iff P (hinv i) J).mp (hJ i) w hw z hz
    by_cases hne : J.Nonempty
    · by_cases hnu : J = Set.univ
      · exact Or.inr ((feasibleCoordSubspace_eq_solutionSpace_iff P J).mpr hnu)
      · obtain ⟨w, hw, z, hz, hne0⟩ := (isCoordIrreducible_iff _).mp hmix.irreducible J hne hnu
        exact (hne0 (hsum_inv w hw z hz)).elim
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact Or.inl ((feasibleCoordSubspace_eq_bot_iff P J).mpr hne)

/-- **Counterexample to the unqualified converse of Proposition 9**: without assuming individual
component-wise non-negativity of each `B_i|_𝒮`, the sum `B_0 + B_1 = σ_x` can be a mixer
Hamiltonian while `{B_0, B_1}` is not a mixing family (take `B_0 = 2 σ_x`, `B_1 = -σ_x` on
`N = 1`, `S = Z(1)`). -/
theorem not_isMixingFamily_of_isMixerHamiltonian_sum_counterexample :
    ∃ (P : CombinatorialOptProblem 1) (B : Fin 2 → QubitSpace 1 →L[ℂ] QubitSpace 1),
      (∀ i, IsSelfAdjoint (B i)) ∧
      (∀ i, ∀ ψ ∈ solutionSpace P, B i ψ ∈ solutionSpace P) ∧
      IsMixerHamiltonian P (∑ i : Fin 2, B i) ∧
      ¬ IsMixingFamily P B := by
  let P : CombinatorialOptProblem 1 :=
    { objective := fun _ ↦ 0
      feasible := Set.univ
      nonempty_feasible := ⟨fun _ ↦ false, trivial⟩ }
  let X : QubitSpace 1 →L[ℂ] QubitSpace 1 := pauliXAt 1 0
  let B : Fin 2 → QubitSpace 1 →L[ℂ] QubitSpace 1 := ![((2 : ℝ) : ℂ) • X, ((-1 : ℝ) : ℂ) • X]
  have hXsa : IsSelfAdjoint X := isSelfAdjoint_pauliXAt 1 0
  have hsum : ∑ i : Fin 2, B i = X := by
    rw [Fin.sum_univ_two]
    simp only [B, Matrix.cons_val_zero, Matrix.cons_val_one]
    ext ψ z
    simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, Complex.ofReal_one]
    ring
  have hS_top : ∀ ψ : QubitSpace 1, ψ ∈ solutionSpace P := fun ψ ↦ by
    rw [mem_solutionSpace_iff]
    intro z hz
    exact (hz trivial).elim
  refine ⟨P, B, ?_, fun _ ψ _ ↦ hS_top _, ?_, ?_⟩
  · intro i
    fin_cases i
    · change IsSelfAdjoint (((2 : ℝ) : ℂ) • X)
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hXsa.star_eq]
    · change IsSelfAdjoint (((-1 : ℝ) : ℂ) • X)
      rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hXsa.star_eq]
  · rw [hsum]
    refine ⟨hXsa, fun ψ _ ↦ hS_top _, ?_, ?_⟩
    · rw [isEntrywiseNonnegComplex_iff]
      intro z w
      rw [feasibleMatrix_apply, pauliXAt_ket, inner_ket_ket]
      split_ifs <;> simp
    · let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
      rw [isCoordIrreducible_iff]
      intro J ⟨w, hw⟩ hnu
      let z₀ : BitString 1 := Function.update w.1 0 (!w.1 0)
      let z : P.feasible := ⟨z₀, trivial⟩
      have hpair : ∀ u : P.feasible, u = w ∨ u = z := fun u ↦ by
        by_cases hu : u.1 0 = w.1 0
        · left
          apply Subtype.ext
          ext k
          rw [Fin.eq_zero k, hu]
        · right
          apply Subtype.ext
          ext k
          rw [Fin.eq_zero k]
          simp only [z, z₀, Function.update_self]
          cases h1 : u.1 0 <;> cases h2 : w.1 0 <;> simp_all
      have hz_nmem : z ∉ J := by
        intro hzJ
        apply hnu
        ext u
        simp only [Set.mem_univ, iff_true]
        rcases hpair u with rfl | rfl <;> assumption
      refine ⟨w, hw, z, hz_nmem, ?_⟩
      rw [feasibleMatrix_apply, pauliXAt_ket, inner_ket_ket]
      simp [z, z₀]
  · intro hmf
    let z0 : P.feasible := ⟨fun _ ↦ false, trivial⟩
    let z1 : P.feasible := ⟨fun _ ↦ true, trivial⟩
    have hnn1 := (isEntrywiseNonnegComplex_iff.mp (hmf.entrywise_nonneg 1) z1 z0).2
    have hval : feasibleMatrix P (B 1) z1 z0 = -1 := by
      have hupd : Function.update z0.1 0 (!z0.1 0) = z1.1 := by
        ext k
        rw [Fin.eq_zero k]
        simp [z0, z1]
      rw [feasibleMatrix_apply]
      change ⟪ket z1.1, (((-1 : ℝ) : ℂ) • X) (ket z0.1)⟫_ℂ = -1
      rw [smul_apply, inner_smul_right, pauliXAt_ket, hupd, inner_ket_ket]
      simp
    rw [hval] at hnn1
    norm_num at hnn1

/-! ### Non-degeneracy of the top eigenvalue of `H_{lin(B, C)}(t)|_𝒮` for `t ∈ [0, 1)` -/

/-- Matrix-to-operator eigenvector correspondence on `solutionSpace P`. -/
theorem feasibleMatrix_mulVec_iff_apply {N : ℕ} (P : CombinatorialOptProblem N)
    [Fintype P.feasible] {H : QubitSpace N →L[ℂ] QubitSpace N}
    (hH_inv : ∀ ψ ∈ solutionSpace P, H ψ ∈ solutionSpace P)
    (ψ : QubitSpace N) (hψ : ψ ∈ solutionSpace P) (μ : ℂ) :
    H ψ = μ • ψ ↔
      feasibleMatrix P H *ᵥ (fun z : P.feasible ↦ ψ z.1) = μ • (fun z : P.feasible ↦ ψ z.1) := by
  classical
  have hact : ∀ z : P.feasible,
      (H ψ) z.1 = (feasibleMatrix P H *ᵥ (fun w : P.feasible ↦ ψ w.1)) z := fun z ↦ by
    rw [← inner_ket_left]
    conv_lhs => rw [← sum_inner_ket_smul ψ]
    rw [map_sum, inner_sum]
    simp only [map_smul, inner_smul_right, Matrix.mulVec, dotProduct, feasibleMatrix_apply]
    have hsub : ∑ w : P.feasible, ⟪ket z.1, H (ket w.1)⟫_ℂ * ψ w.1 =
        ∑ w ∈ Finset.univ.filter (· ∈ P.feasible), ⟪ket z.1, H (ket w)⟫_ℂ * ψ w :=
      (Finset.sum_subtype (Finset.univ.filter (· ∈ P.feasible)) (fun w ↦ by simp)
        (fun w ↦ ⟪ket z.1, H (ket w)⟫_ℂ * ψ w)).symm
    rw [hsub]
    have hfilt : ∑ w ∈ Finset.univ.filter (· ∈ P.feasible), ⟪ket z.1, H (ket w)⟫_ℂ * ψ w =
        ∑ w : BitString N, ⟪ket z.1, H (ket w)⟫_ℂ * ψ w :=
      Finset.sum_filter_of_ne fun w _ hne ↦ by
        by_contra hnot
        exact hne (by simp [(mem_solutionSpace_iff P ψ).mp hψ w hnot])
    rw [hfilt]
    refine Finset.sum_congr rfl fun w _ ↦ mul_comm _ _
  constructor
  · intro h
    ext z
    rw [← hact z, h]
    rfl
  · intro h
    ext u
    by_cases hu : u ∈ P.feasible
    · have hu' := congrFun h ⟨u, hu⟩
      rw [← hact ⟨u, hu⟩] at hu'
      simpa using hu'
    · rw [(mem_solutionSpace_iff P _).mp (hH_inv ψ hψ) u hu, PiLp.smul_apply,
        (mem_solutionSpace_iff P ψ).mp hψ u hu, smul_zero]

/-- Key spectral step of Theorem 7 (`main.tex:328-338`): if `B` is a mixer Hamiltonian and `C` is
a phase separator Hamiltonian for `P`, then for every `t ∈ [0, 1)`, the largest real eigenvalue of
`H_{lin(B, C)}(t)|_𝒮` is non-degenerate (its eigenspace in `𝒮` has dimension `1`). -/
theorem linearInterp_hasSimpleLargestEigenvalue {N : ℕ} {P : CombinatorialOptProblem N}
    {B C : QubitSpace N →L[ℂ] QubitSpace N}
    (hB : IsMixerHamiltonian P B) (hC : IsPhaseSeparatorHamiltonian P C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ μ : ℝ, IsLargestEigenvalueOn (linearInterpHamiltonian B C t) (solutionSpace P) μ ∧
      Module.finrank ℂ (eigenspaceOn (linearInterpHamiltonian B C t) (solutionSpace P) μ) = 1 := by
  classical
  let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
  have _ : Nonempty P.feasible := P.nonempty_feasible.to_subtype
  obtain ⟨d, hC_eq⟩ := (isDiagonalInCompBasis_iff_exists_diag hC.isSelfAdjoint).mp hC.isDiagonal
  have hne_fin : (Finset.univ : Finset P.feasible).Nonempty := Finset.univ_nonempty
  obtain ⟨zmin, _, hzmin⟩ :=
    Finset.exists_min_image Finset.univ (fun z : P.feasible ↦ d z.1) hne_fin
  let c : ℝ := max 0 (-d zmin.1)
  have hc_nn : 0 ≤ c := le_max_left _ _
  have hd_shift : ∀ z : P.feasible, 0 ≤ d z.1 + c := fun z ↦ by
    have h1 : d zmin.1 ≤ d z.1 := hzmin z (Finset.mem_univ z)
    have h2 : -d zmin.1 ≤ c := le_max_right _ _
    linarith
  let Ht : QubitSpace N →L[ℂ] QubitSpace N := linearInterpHamiltonian B C t
  let M : Matrix P.feasible P.feasible ℂ :=
    feasibleMatrix P Ht + (c : ℂ) • (1 : Matrix P.feasible P.feasible ℂ)
  have hC_mat : feasibleMatrix P C = Matrix.diagonal (fun z : P.feasible ↦ (d z.1 : ℂ)) := by
    ext z w
    rw [feasibleMatrix_apply, hC_eq, diagHamiltonian_ket, inner_smul_right, inner_ket_ket]
    by_cases hzw : z = w
    · subst hzw; simp
    · have hzw' : z.1 ≠ w.1 := fun h ↦ hzw (Subtype.ext h)
      simp [hzw, hzw']
  have hM_eq : M = ((1 - t : ℝ) : ℂ) • feasibleMatrix P B +
      Matrix.diagonal (fun z : P.feasible ↦ ((t * d z.1 + c : ℝ) : ℂ)) := by
    ext z w
    simp only [M, Ht, linearInterpHamiltonian_eq, feasibleMatrix_add, feasibleMatrix_smul, hC_mat,
      Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hzw : z = w
    · subst hzw; simp; ring
    · simp [hzw]
  have hM_nn : IsEntrywiseNonnegComplex M := by
    rw [isEntrywiseNonnegComplex_iff]
    intro z w
    rw [hM_eq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply]
    have h1t : 0 ≤ 1 - t := by linarith
    have hBw := isEntrywiseNonnegComplex_iff.mp hB.entrywise_nonneg z w
    by_cases hzw : z = w
    · subst hzw
      simp only [↓reduceIte, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hBw.1, mul_zero, zero_mul, add_zero, Complex.add_re, Complex.mul_re, sub_zero, true_and]
      have htdc : 0 ≤ t * d z.1 + c := by
        have h3 : 0 ≤ t * (d z.1 + c) := mul_nonneg ht0 (hd_shift z)
        have h4 : 0 ≤ (1 - t) * c := mul_nonneg h1t hc_nn
        linarith
      nlinarith [hBw.2]
    · simp only [hzw, ↓reduceIte, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        hBw.1, mul_zero, zero_mul, Complex.mul_re, sub_zero, true_and]
      exact mul_nonneg h1t hBw.2
  have hM_irr : IsCoordIrreducible M := by
    rw [hM_eq, add_comm]
    refine isCoordIrreducible_diag_add (fun i j hij ↦ by simp [hij]) ?_
    refine isCoordIrreducible_smul ?_ hB.irreducible
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨r, _, _, hM_finrank, hM_dom⟩ := perron_frobenius hM_nn hM_irr
  have hHt_inv : ∀ ψ ∈ solutionSpace P, Ht ψ ∈ solutionSpace P := fun ψ hψ ↦ by
    rw [show Ht = linearInterpHamiltonian B C t from rfl, linearInterpHamiltonian_eq]
    rw [add_apply, smul_apply, smul_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hB.preserves_solutionSpace ψ hψ))
      (Submodule.smul_mem _ _
        (preserves_solutionSpace_of_isDiagonal P hC.isSelfAdjoint hC.isDiagonal ψ hψ))
  let φ : solutionSpace P ≃ₗ[ℂ] (P.feasible → ℂ) :=
    { toFun := fun ψ z ↦ ψ.1 z.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun v ↦ ⟨∑ z : P.feasible, v z • ket z.1,
        Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (ket_mem_solutionSpace z.2)⟩
      left_inv := fun ψ ↦ by
        apply Subtype.ext
        change ∑ z : P.feasible, ψ.1 z.1 • ket z.1 = ψ.1
        conv_rhs => rw [← sum_inner_ket_smul ψ.1]
        have hsub : ∑ z : P.feasible, ψ.1 z.1 • ket z.1 =
            ∑ w ∈ Finset.univ.filter (· ∈ P.feasible), ψ.1 w • ket w :=
          (Finset.sum_subtype (Finset.univ.filter (· ∈ P.feasible)) (fun w ↦ by simp)
            (fun w ↦ ψ.1 w • ket w)).symm
        rw [hsub]
        exact Finset.sum_filter_of_ne fun w _ hne ↦ by
          by_contra hnot
          exact hne (by simp [(mem_solutionSpace_iff P ψ.1).mp ψ.2 w hnot])
      right_inv := fun v ↦ by
        ext z
        change (∑ x : P.feasible, v x • ket x.1) z.1 = v z
        rw [← inner_ket_left, inner_sum]
        have hsum : (∑ x : P.feasible, ⟪ket z.1, v x • ket x.1⟫_ℂ) =
            ∑ x : P.feasible, if x = z then v x else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [inner_smul_right, inner_ket_ket]
          by_cases hxz : x = z
          · subst hxz; simp
          · have hne : z.1 ≠ x.1 := fun h ↦ hxz (Subtype.ext h.symm)
            simp [hxz, hne]
        rw [hsum, Finset.sum_ite_eq']
        simp }
  have heig_iff : ∀ (μ : ℝ) (ψ : QubitSpace N) (hψ : ψ ∈ solutionSpace P),
      Ht ψ = (μ : ℂ) • ψ ↔ M *ᵥ (φ ⟨ψ, hψ⟩) = ((μ + c : ℝ) : ℂ) • (φ ⟨ψ, hψ⟩) := by
    intro μ ψ hψ
    rw [feasibleMatrix_mulVec_iff_apply P hHt_inv ψ hψ (μ : ℂ)]
    have hshift : M *ᵥ (φ ⟨ψ, hψ⟩) =
        feasibleMatrix P Ht *ᵥ (φ ⟨ψ, hψ⟩) + (c : ℂ) • (φ ⟨ψ, hψ⟩) := by
      simp [M, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hshift, Complex.ofReal_add, add_smul]
    change (feasibleMatrix P Ht *ᵥ (φ ⟨ψ, hψ⟩) = (μ : ℂ) • (φ ⟨ψ, hψ⟩)) ↔ _
    exact ⟨fun h ↦ by rw [h], fun h ↦ add_right_cancel h⟩
  refine ⟨r - c, ⟨?_, ?_⟩, ?_⟩
  · rw [hasRealEigenvalueOn_iff]
    have hpos_fr : 0 < Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' M) (r : ℂ)) := by
      rw [hM_finrank]; exact Nat.one_pos
    have hnt : Nontrivial (Module.End.eigenspace (Matrix.toLin' M) (r : ℂ)) :=
      Module.nontrivial_of_finrank_pos hpos_fr
    obtain ⟨⟨v, hv_eig⟩, hv_ne⟩ := exists_ne (0 : Module.End.eigenspace (Matrix.toLin' M) (r : ℂ))
    have hv_ne0 : v ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    let ψ := φ.symm v
    refine ⟨ψ.1, ψ.2, fun h0 ↦ hv_ne0 (by
      have hψ0 : ψ = 0 := Subtype.ext h0
      simpa [ψ] using congrArg φ hψ0), ?_⟩
    rw [heig_iff (r - c) ψ.1 ψ.2]
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv_eig
    simpa [ψ, sub_add_cancel] using hv_eig
  · intro ν hν
    obtain ⟨ψ, hψS, hψ0, hHtψ⟩ := hasRealEigenvalueOn_iff.mp hν
    have hv_ne : φ ⟨ψ, hψS⟩ ≠ 0 := by
      intro h
      have h0 : (⟨ψ, hψS⟩ : solutionSpace P) = 0 := φ.injective (by simpa using h)
      exact hψ0 (congrArg Subtype.val h0)
    have hv_eig : M *ᵥ (φ ⟨ψ, hψS⟩) = ((ν + c : ℝ) : ℂ) • (φ ⟨ψ, hψS⟩) :=
      (heig_iff ν ψ hψS).mp hHtψ
    have hhas : Module.End.HasEigenvalue (Matrix.toLin' M) ((ν + c : ℝ) : ℂ) := by
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro hbot
      have hmem : φ ⟨ψ, hψS⟩ ∈ Module.End.eigenspace (Matrix.toLin' M) ((ν + c : ℝ) : ℂ) := by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]; exact hv_eig
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv_ne hmem
    have hroot : M.charpoly.IsRoot ((ν + c : ℝ) : ℂ) := by
      have h1 := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hhas
      simpa [Matrix.charpoly_toLin'] using h1
    have hle := hM_dom ((ν + c : ℝ) : ℂ) hroot
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    linarith [le_abs_self (ν + c)]
  · let e : eigenspaceOn Ht (solutionSpace P) (r - c) ≃ₗ[ℂ]
        Module.End.eigenspace (Matrix.toLin' M) (r : ℂ) :=
      { toFun := fun x ↦ ⟨φ ⟨x.1, (mem_eigenspaceOn_iff.mp x.2).1⟩, by
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
          have h := (heig_iff (r - c) x.1 (mem_eigenspaceOn_iff.mp x.2).1).mp
            (mem_eigenspaceOn_iff.mp x.2).2
          simpa [sub_add_cancel] using h⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun y ↦ ⟨(φ.symm y.1).1, by
          rw [mem_eigenspaceOn_iff]
          refine ⟨(φ.symm y.1).2, ?_⟩
          rw [heig_iff (r - c) (φ.symm y.1).1 (φ.symm y.1).2]
          have hy := y.2
          rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hy
          simpa [sub_add_cancel] using hy⟩
        left_inv := fun x ↦ by
          apply Subtype.ext
          change (φ.symm (φ ⟨x.1, (mem_eigenspaceOn_iff.mp x.2).1⟩)).1 = x.1
          exact congrArg Subtype.val (φ.symm_apply_apply ⟨x.1, (mem_eigenspaceOn_iff.mp x.2).1⟩)
        right_inv := fun y ↦ by
          apply Subtype.ext
          exact φ.apply_symm_apply y.1 }
    rw [e.finrank_eq, hM_finrank]

/-! ### Standard unconstrained QAOA mixer and uniform superposition state (Section II.4) -/

/-- The uniform superposition state `|+⟩` has unit norm. -/
theorem norm_uniformSuperposition (N : ℕ) : ‖uniformSuperposition N‖ = 1 := by
  rw [uniformSuperposition_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_norm : ‖∑ z : BitString N, ket z‖ = Real.sqrt (2 ^ N : ℝ) := by
    have hsq : ‖∑ z : BitString N, ket z‖ ^ 2 = (2 ^ N : ℝ) := by
      rw [← Complex.ofReal_inj]
      have hinner : ⟪∑ z : BitString N, ket z, ∑ z : BitString N, ket z⟫_ℂ =
          ((‖∑ z : BitString N, ket z‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast
      rw [← hinner, sum_inner]
      simp only [inner_sum, inner_ket_ket, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (BitString N) = 2 ^ N := by
        change Fintype.card (Fin N → Bool) = 2 ^ N
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [hcard]
      norm_cast
    have hsqrt := congrArg Real.sqrt hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  rw [hsum_norm, inv_mul_cancel₀]
  exact Real.sqrt_ne_zero'.mpr (by positivity)

/-- The uniform superposition `|+⟩` is a highest energy state of the standard QAOA mixer
`B = ∑_{n=1}^N σ_x^{(n)}` (Section II.4, `main.tex:215`), with eigenvalue `N`. -/
theorem uniformSuperposition_isHighestEnergyState (N : ℕ) :
    IsHighestEnergyStateOn (standardQAOAMixer N) ⊤ (uniformSuperposition N) := by
  have heig_sum : standardQAOAMixer N (∑ z : BitString N, ket z) =
      ((N : ℝ) : ℂ) • ∑ z : BitString N, ket z := by
    rw [standardQAOAMixer_eq, sum_apply]
    have hstep : ∀ n : Fin N,
        pauliXAt N n (∑ z : BitString N, ket z) = ∑ z : BitString N, ket z := by
      intro n
      rw [map_sum]
      simp only [pauliXAt_ket]
      let f : BitString N → BitString N := fun z ↦ Function.update z n (!z n)
      have hf_inv : Function.Involutive f := fun z ↦ by
        ext m; by_cases hmn : m = n <;> simp [f, hmn]
      exact Fintype.sum_equiv hf_inv.toPerm _ _ fun z ↦ rfl
    simp [hstep, Nat.cast_smul_eq_nsmul]
  have heig_plus : standardQAOAMixer N (uniformSuperposition N) =
      ((N : ℝ) : ℂ) • uniformSuperposition N := by
    rw [uniformSuperposition_eq, map_smul, heig_sum, smul_comm]
  rw [isHighestEnergyStateOn_iff]
  refine ⟨(N : ℝ), ⟨?_, ?_⟩, mem_eigenspaceOn_iff.mpr ⟨Submodule.mem_top, heig_plus⟩⟩
  · rw [hasRealEigenvalueOn_iff]
    refine ⟨uniformSuperposition N, Submodule.mem_top, ?_, heig_plus⟩
    intro h0
    have := norm_uniformSuperposition N
    simp [h0] at this
  · intro ν hν
    obtain ⟨v, _, hv0, hBv⟩ := hasRealEigenvalueOn_iff.mp hν
    have hXnorm : ∀ n : Fin N, ‖pauliXAt N n v‖ = ‖v‖ := fun n ↦ by
      have hsq : ‖pauliXAt N n v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← Complex.ofReal_inj]
        have h1 : ⟪pauliXAt N n v, pauliXAt N n v⟫_ℂ = ((‖pauliXAt N n v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        rw [← h1, ← h2]
        have hsa := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
          (isSelfAdjoint_pauliXAt N n)
        have hcomp : pauliXAt N n (pauliXAt N n v) = v := by
          ext z; simp
        calc ⟪pauliXAt N n v, pauliXAt N n v⟫_ℂ
            = ⟪v, pauliXAt N n (pauliXAt N n v)⟫_ℂ := hsa v (pauliXAt N n v)
          _ = ⟪v, v⟫_ℂ := by rw [hcomp]
      nlinarith [norm_nonneg (pauliXAt N n v), norm_nonneg v]
    have hBnorm : ‖standardQAOAMixer N v‖ ≤ (N : ℝ) * ‖v‖ := by
      rw [standardQAOAMixer_eq, sum_apply]
      calc ‖∑ n : Fin N, pauliXAt N n v‖
          ≤ ∑ n : Fin N, ‖pauliXAt N n v‖ := norm_sum_le _ _
        _ = ∑ _n : Fin N, ‖v‖ := Finset.sum_congr rfl fun n _ ↦ hXnorm n
        _ = (N : ℝ) * ‖v‖ := by simp
    rw [hBv, norm_smul, Complex.norm_real, Real.norm_eq_abs] at hBnorm
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have habs : |ν| ≤ (N : ℝ) := le_of_mul_le_mul_right hBnorm hv_pos
    exact (le_abs_self ν).trans habs

/-- The original QAOA mixer `B = ∑_{n=1}^N σ_x^{(n)}` is a mixer Hamiltonian for any
unconstrained COP (`P.feasible = Set.univ`, Section III `main.tex:302`). -/
theorem standardQAOAMixer_isMixer {N : ℕ} (P : CombinatorialOptProblem N)
    (hunc : P.feasible = Set.univ) :
    IsMixerHamiltonian P (standardQAOAMixer N) := by
  have hS_top : ∀ ψ : QubitSpace N, ψ ∈ solutionSpace P := fun ψ ↦ by
    rw [mem_solutionSpace_iff, hunc]
    intro z hz
    exact (hz trivial).elim
  refine ⟨isSelfAdjoint_standardQAOAMixer N, fun ψ _ ↦ hS_top _, ?_, ?_⟩
  · rw [isEntrywiseNonnegComplex_iff]
    intro z w
    rw [feasibleMatrix_apply, standardQAOAMixer_eq, sum_apply, inner_sum]
    rw [Complex.im_sum, Complex.re_sum]
    refine ⟨Finset.sum_eq_zero fun n _ ↦ ?_, Finset.sum_nonneg fun n _ ↦ ?_⟩
    · rw [pauliXAt_ket, inner_ket_ket]; split_ifs <;> simp
    · rw [pauliXAt_ket, inner_ket_ket]; split_ifs <;> simp
  · let _ : Fintype P.feasible := Fintype.ofFinite P.feasible
    rw [isCoordIrreducible_iff]
    intro J ⟨w, hw⟩ hnu
    have hex_out : ∃ z : P.feasible, z ∉ J := by
      by_contra h
      push Not at h
      exact hnu (Set.eq_univ_iff_forall.mpr h)
    obtain ⟨z, hz⟩ := hex_out
    have hstep : ∀ k : ℕ, ∀ u : P.feasible, u ∈ J →
        (Finset.univ.filter fun m : Fin N ↦ u.1 m ≠ z.1 m).card = k →
        ∃ j ∈ J, ∃ i ∉ J, feasibleMatrix P (standardQAOAMixer N) i j ≠ 0 := by
      intro k
      induction k with
      | zero =>
        intro u hu hcard
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
        have huz : u = z := Subtype.ext (funext fun m ↦ by
          by_contra hne; exact hcard (Finset.mem_univ m) hne)
        exact (hz (huz ▸ hu)).elim
      | succ k ih =>
        intro u hu hcard
        have hne_f : (Finset.univ.filter fun m : Fin N ↦ u.1 m ≠ z.1 m).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨n, hn⟩ := hne_f
        rw [Finset.mem_filter] at hn
        let u'bit : BitString N := Function.update u.1 n (!u.1 n)
        let u' : P.feasible := ⟨u'bit, hunc ▸ trivial⟩
        by_cases hu' : u' ∈ J
        · refine ih u' hu' ?_
          have hsub : (Finset.univ.filter fun m : Fin N ↦ u'.1 m ≠ z.1 m) =
              (Finset.univ.filter fun m : Fin N ↦ u.1 m ≠ z.1 m).erase n := by
            ext m
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, u', u'bit]
            by_cases hmn : m = n
            · subst hmn
              simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_not,
                Function.update_self]
              cases hu1 : u.1 m <;> cases hz1 : z.1 m <;> simp_all
            · simp [hmn]
          rw [hsub, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ n, hn.2⟩)]
          omega
        · refine ⟨u, hu, u', hu', ?_⟩
          rw [feasibleMatrix_apply, standardQAOAMixer_eq, sum_apply, inner_sum]
          intro h0
          have hre0 : (∑ m : Fin N, (⟪ket u'.1, pauliXAt N m (ket u.1)⟫_ℂ).re) = 0 := by
            rw [← Complex.re_sum]
            exact congrArg Complex.re h0
          have hnn_term : ∀ m : Fin N, 0 ≤ (⟪ket u'.1, pauliXAt N m (ket u.1)⟫_ℂ).re := fun m ↦ by
            rw [pauliXAt_ket, inner_ket_ket]; split_ifs <;> simp
          have hn0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hnn_term m).mp hre0 n
            (Finset.mem_univ n)
          rw [pauliXAt_ket, inner_ket_ket] at hn0
          simp [u', u'bit] at hn0
    exact hstep _ w hw rfl

end Papers.arxiv_2302_04968
