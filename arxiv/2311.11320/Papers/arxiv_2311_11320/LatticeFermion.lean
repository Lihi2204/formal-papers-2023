module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Yumoto, Tatsuhiro Misumi, "Equivalence
   of lattice operators and graph matrices", arXiv:2311.11320 (v3),
   https://arxiv.org/abs/2311.11320v3, DOI: https://doi.org/10.1093/ptep/ptae009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11320.Defs
public import Papers.arxiv_2311_11320.GammaAndBoxDirac
public import Papers.arxiv_2311_11320.HigherDimDirac
public import Papers.arxiv_2311_11320.KunnethTopology
public import Papers.arxiv_2311_11320.LaplacianBetti
public import Papers.arxiv_2311_11320.OneDimAsymAdj

/-!
# Lattice Fermion Zero Modes, Wilson Doubler Removal, and Spacetime Torus Benchmarks

Topological Betti-number zero-mode theorems for massless free naive and Wilson lattice fermions,
position-space hopping action expansion and sign-convention counterexample, torus Wilson-Dirac
commutativity and 1-skeleton combinatorial Laplacian equivalence, general Wilson doubler removal,
the $D$-dimensional cylinder/sphere zero-mode corollary, and concrete 4D spacetime torus benchmarks
from Jun Yumoto and Tatsuhiro Misumi, *"Equivalence of lattice operators and graph matrices"*
(`arXiv:2311.11320v3`), under standard Lean axioms.

## Main declarations

- `periodicDimCount_eq_cycleFactorCount`,
  `finrank_ker_naiveDiracMatrix_le_gammaRank_mul_sum_bettiNumber` (`_eq_`),
  `div_gammaRank_finrank_ker_naiveDiracMatrix_le_sum_bettiNumber` (`_le_totalRationalBetti`,
  `_eq_sum_bettiNumber`, `_eq_totalRationalBetti`).
- `torusShiftPos`, `torusShiftNeg`, `naiveTorusHoppingSum`,
  `naiveFermionAction_torus_eq_forward_sub_backward`,
  `naiveTorusHoppingSum_eq_neg_naiveFermionAction`, `naiveFermionAction_hoppingCounterexample`,
  `naiveTorusHoppingSum_ne_naiveFermionAction_hoppingCounterexample`.
- `wilsonFermionAction_eq_add`, `latticeBosonAction_torus_eq_neg_half_sum`,
  `dotProduct_wilsonTermMatrix_torus_eq_sum`, `cycleArcEquiv`,
  `submatrix_edgeCombLapMatrix_directedCycle`,
  `antiSymmAdjMatrix_directedCycle_comm_half_lapMatrix`,
  `naiveDiracMatrix_torus_comm_wilsonTermMatrix`, `wilsonDiracMatrix_mulVec_eq_zero_iff`,
  `finrank_ker_wilsonTermMatrix`, `ker_wilsonDiracMatrix_torus`,
  `finrank_ker_wilsonDiracMatrix_torus`, `div_gammaRank_finrank_ker_wilsonDiracMatrix_torus`,
  `div_gammaRank_finrank_ker_wilsonDiracMatrix_torus_nonHermitian`.
- `div_gammaRank_finrank_ker_cylinder_le_sphere_betti` (`_eq_sphere_betti`),
  `div_gammaRank_finrank_ker_naiveDirac_torus4D`, `sum_bettiNumber_torus4D`,
  `div_gammaRank_finrank_ker_wilsonDirac_torus4D`, `torus4D_fermion_benchmark`.

## Source correspondence & errata

- `draft_lesson.tex`: Sec. 1 (line 130); Sec. 3.2.3
  Eq. (`\ref{eq:thm5-6}`); Sec. 4.1 Eq. (`\ref{eq:boson1}`); Sec. 4.2 Theorem 8, Eqs. (52)–(56) &
  Footnote 1; Sec. 5 Eq. (57).
- `README.md#formalization-notes`: hopping sign convention in Eq. (52) (lines 1291–1297).
-/

public section
namespace Papers.arxiv_2311_11320
open Finset Function Matrix PaperLib.AlgebraicTopology.RationalHomotopy
open scoped Matrix Kronecker

/-! ### 1. Naive Lattice Fermion Zero Modes and Manifold Betti Bounds -/

section NaiveFermionBettiBounds

/-- Equality between `periodicDimCount` and the circle-factor count `cycleFactorCount`. -/
theorem periodicDimCount_eq_cycleFactorCount {D : ℕ} (isCycle : Fin D → Bool) :
    periodicDimCount isCycle = cycleFactorCount isCycle := by
  rw [periodicDimCount_def, cycleFactorCount_def]
/-- Universal Betti-sum upper bound on the kernel dimension of `naiveDiracMatrix`. -/
theorem finrank_ker_naiveDiracMatrix_le_gammaRank_mul_sum_bettiNumber {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker ≤
      gammaRank γ * ∑ n ∈ range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) n := by
  rw [sum_bettiNumber_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact finrank_ker_naiveDiracMatrix_le_gammaRank_mul_two_pow hN hγ
/-- Universal Betti-sum upper bound $\dim(\ker \mathcal{D}) / \mathrm{rank}\,\gamma \le
\sum_{n=0}^D \beta_n(M)$. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_le_sum_bettiNumber {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ ≤ ∑ n ∈ range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) n := by
  rw [sum_bettiNumber_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_le_two_pow hN hγ
/-- Universal upper bound on naive Dirac zero modes via `TauCeti.totalRationalBetti`. -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_le_totalRationalBetti {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ ≤ totalRationalBetti (productManifold isCycle) := by
  rw [totalRationalBetti_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_le_two_pow hN hγ
/-- Maximal-parity Betti-sum identity for the kernel dimension of `naiveDiracMatrix`. -/
theorem finrank_ker_naiveDiracMatrix_eq_gammaRank_mul_sum_bettiNumber {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker =
      gammaRank γ * ∑ n ∈ range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) n := by
  rw [sum_bettiNumber_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact finrank_ker_naiveDiracMatrix_eq_gammaRank_mul_two_pow hN hParity hγ
/-- Maximal-parity Betti-sum identity $\dim(\ker \mathcal{D}) / \mathrm{rank}\,\gamma =
\sum_{n=0}^D \beta_n(M)$ (even cycles and odd paths). -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_eq_sum_bettiNumber {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ = ∑ n ∈ range (D + 1), TauCeti.bettiNumber ℚ (productManifold isCycle) n := by
  rw [sum_bettiNumber_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hParity hγ
/-- Maximal-parity identity via `TauCeti.totalRationalBetti` (even cycles and odd paths). -/
theorem div_gammaRank_finrank_ker_naiveDiracMatrix_eq_totalRationalBetti {D : ℕ}
    {isCycle : Fin D → Bool} {N : Fin D → ℕ} (hN : IsValidFactorSizes isCycle N)
    (hParity : IsMaximalZeroModeParity isCycle N)
    {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ
      (Matrix.toLin' (naiveDiracMatrix (fun μ ↦ factorDigraph (isCycle μ) (N μ)) γ)).ker /
      gammaRank γ = totalRationalBetti (productManifold isCycle) := by
  rw [totalRationalBetti_productManifold, ← periodicDimCount_eq_cycleFactorCount]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hParity hγ

end NaiveFermionBettiBounds

/-! ### 2. Torus Site Shifts, Hopping Action Expansion, and Sign Counterexample -/

section HoppingActionAndSignCounterexample

private def finCycleNext {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private def finCyclePrev {M : ℕ} (i : Fin M) : Fin M :=
  ⟨(i.val + M - 1) % M, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private lemma directedCycle_adj_iff_eq_next {M : ℕ} (i j : Fin M) :
    (Digraph.directedCycle M).Adj i j ↔ j = finCycleNext i := by
  rw [Digraph.directedCycle_adj, Fin.ext_iff, eq_comm]; rfl
private lemma directedCycle_adj_iff_eq_prev {M : ℕ} (j i : Fin M) :
    (Digraph.directedCycle M).Adj j i ↔ j = finCyclePrev i := by
  have hi := i.isLt; have hj := j.isLt; rw [Digraph.directedCycle_adj, Fin.ext_iff]
  change (j.val + 1) % M = i.val ↔ j.val = (i.val + M - 1) % M
  by_cases hi0 : i.val = 0
  · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : M - 1 < M)]
    by_cases hj1 : j.val + 1 < M
    · rw [Nat.mod_eq_of_lt hj1]; omega
    · rw [show j.val + 1 = M by omega, Nat.mod_self]; omega
  · rw [show i.val + M - 1 = M + (i.val - 1) by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < M)]
    by_cases hj1 : j.val + 1 < M
    · rw [Nat.mod_eq_of_lt hj1]; omega
    · rw [show j.val + 1 = M by omega, Nat.mod_self]; omega
private lemma antiSymmAdjMatrix_directedCycle_mulVec_apply {M : ℕ} {R : Type*} [Ring R]
    (f : Fin M → R) (i : Fin M) :
    (antiSymmAdjMatrix (Digraph.directedCycle M) R *ᵥ f) i =
      f (finCycleNext i) - f (finCyclePrev i) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hterm (j : Fin M) : antiSymmAdjMatrix (Digraph.directedCycle M) R i j * f j =
      (if j = finCycleNext i then f j else 0) - (if j = finCyclePrev i then f j else 0) := by
    rw [antiSymmAdjMatrix_apply, sub_mul, ite_mul, ite_mul, one_mul, zero_mul,
      if_congr (directedCycle_adj_iff_eq_next i j) rfl rfl,
      if_congr (directedCycle_adj_iff_eq_prev j i) rfl rfl]
  simp_rw [hterm, Finset.sum_sub_distrib]; simp [Finset.sum_ite_eq']

/-- Forward periodic unit shift $x + \hat{\mu}$ along direction `μ` on a $D$-dimensional torus. -/
def torusShiftPos {D : ℕ} {N : Fin D → ℕ} (x : ∀ μ : Fin D, Fin (N μ)) (μ : Fin D) :
    ∀ ν : Fin D, Fin (N ν) :=
  update x μ ⟨((x μ).val + 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩
theorem torusShiftPos_def {D : ℕ} {N : Fin D → ℕ} (x : ∀ μ : Fin D, Fin (N μ)) (μ : Fin D) :
    torusShiftPos x μ =
      update x μ ⟨((x μ).val + 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩ := by rfl
@[simp, grind =] theorem torusShiftPos_apply {D : ℕ} {N : Fin D → ℕ}
    (x : ∀ μ : Fin D, Fin (N μ)) (μ ν : Fin D) :
    torusShiftPos x μ ν =
      update x μ ⟨((x μ).val + 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩ ν := by rfl
/-- Backward periodic unit shift $x - \hat{\mu}$ along direction `μ` on a $D$-dimensional torus. -/
def torusShiftNeg {D : ℕ} {N : Fin D → ℕ} (x : ∀ μ : Fin D, Fin (N μ)) (μ : Fin D) :
    ∀ ν : Fin D, Fin (N ν) :=
  update x μ ⟨((x μ).val + N μ - 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩
theorem torusShiftNeg_def {D : ℕ} {N : Fin D → ℕ} (x : ∀ μ : Fin D, Fin (N μ)) (μ : Fin D) :
    torusShiftNeg x μ = update x μ
      ⟨((x μ).val + N μ - 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩ := by rfl
@[simp, grind =] theorem torusShiftNeg_apply {D : ℕ} {N : Fin D → ℕ}
    (x : ∀ μ : Fin D, Fin (N μ)) (μ ν : Fin D) :
    torusShiftNeg x μ ν = update x μ
      ⟨((x μ).val + N μ - 1) % N μ, Nat.mod_lt _ (Nat.zero_lt_of_lt (x μ).isLt)⟩ ν := by rfl
/-- Literal backward-minus-forward hopping sum $\sum_{x, \mu} \bar{\psi}_x \gamma_\mu
(\psi_{x - \hat{\mu}} - \psi_{x + \hat{\mu}})$ on a $D$-dimensional torus lattice. -/
def naiveTorusHoppingSum {D : ℕ} (N : Fin D → ℕ) {S : Type*} [Fintype S]
    (γ : Fin D → Matrix S S ℂ) (ψbar ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ) : ℂ :=
  ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D, ∑ s : S, ∑ t : S,
    ψbar (x, s) * γ μ s t * (ψ (torusShiftNeg x μ, t) - ψ (torusShiftPos x μ, t))
theorem naiveTorusHoppingSum_def {D : ℕ} (N : Fin D → ℕ) {S : Type*} [Fintype S]
    (γ : Fin D → Matrix S S ℂ) : naiveTorusHoppingSum N γ = fun ψbar ψ ↦
      ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D, ∑ s : S, ∑ t : S,
        ψbar (x, s) * γ μ s t * (ψ (torusShiftNeg x μ, t) - ψ (torusShiftPos x μ, t)) := by rfl
@[simp, grind =] theorem naiveTorusHoppingSum_apply {D : ℕ} (N : Fin D → ℕ) {S : Type*}
    [Fintype S] (γ : Fin D → Matrix S S ℂ) (ψbar ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ) :
    naiveTorusHoppingSum N γ ψbar ψ =
      ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D, ∑ s : S, ∑ t : S,
        ψbar (x, s) * γ μ s t * (ψ (torusShiftNeg x μ, t) - ψ (torusShiftPos x μ, t)) := by rfl

private lemma naiveDiracMatrix_torus_mulVec_apply {D : ℕ} (N : Fin D → ℕ) {S : Type*} [Fintype S]
    (γ : Fin D → Matrix S S ℂ) (ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ)
    (x : ∀ μ : Fin D, Fin (N μ)) (s : S) :
    (naiveDiracMatrix (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ *ᵥ ψ) (x, s) =
      ∑ μ : Fin D, ∑ t : S, γ μ s t * (ψ (torusShiftPos x μ, t) - ψ (torusShiftNeg x μ, t)) := by
  rw [naiveDiracMatrix_def, Matrix.sum_mulVec, Finset.sum_apply]; refine sum_congr rfl fun μ _ ↦ ?_
  have hkr : ((piDirectionalLift μ
      (antiSymmAdjMatrix (Digraph.directedCycle (N μ)) ℂ) ⊗ₖ γ μ) *ᵥ ψ) (x, s) =
      ∑ t : S, γ μ s t * (piDirectionalLift μ
        (antiSymmAdjMatrix (Digraph.directedCycle (N μ)) ℂ) *ᵥ fun y ↦ ψ (y, t)) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
    rw [Fintype.sum_prod_type, sum_comm]; exact sum_congr rfl fun t _ ↦ by
      rw [mul_sum]; exact sum_congr rfl fun y _ ↦ by ring
  rw [hkr]; exact sum_congr rfl fun t _ ↦ by
    rw [piDirectionalLift_mulVec, antiSymmAdjMatrix_directedCycle_mulVec_apply]; rfl
/-- Exact hopping expansion of `naiveFermionAction` on a $D$-dimensional torus lattice:
$A_{ij} = \mathbf{1}_{i \to j}$ and $A_{\mathrm{as}} = A - A^{\mathsf{T}}$ yield forward minus
backward shifts $\psi_{x + \hat{\mu}} - \psi_{x - \hat{\mu}}$. -/
theorem naiveFermionAction_torus_eq_forward_sub_backward {D : ℕ} (N : Fin D → ℕ)
    {S : Type*} [Fintype S] (γ : Fin D → Matrix S S ℂ)
    (ψbar ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ) :
    naiveFermionAction (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ ψbar ψ =
      ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D, ∑ s : S, ∑ t : S,
        ψbar (x, s) * γ μ s t * (ψ (torusShiftPos x μ, t) - ψ (torusShiftNeg x μ, t)) := by
  rw [naiveFermionAction_apply, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [naiveDiracMatrix_torus_mulVec_apply, mul_sum]; rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
/-- `naiveTorusHoppingSum` equals the negation of `naiveFermionAction` on the torus lattice. -/
theorem naiveTorusHoppingSum_eq_neg_naiveFermionAction {D : ℕ} (N : Fin D → ℕ)
    {S : Type*} [Fintype S] (γ : Fin D → Matrix S S ℂ)
    (ψbar ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ) :
    naiveTorusHoppingSum N γ ψbar ψ =
      -naiveFermionAction (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ ψbar ψ := by
  rw [naiveTorusHoppingSum_apply, naiveFermionAction_torus_eq_forward_sub_backward,
    ← sum_neg_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [← sum_neg_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [← sum_neg_distrib]; refine sum_congr rfl fun _ _ ↦ ?_
  rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Test spinor $\psi_0(x, s) = i^{x_0}$ on the 1D four-site periodic cycle `Fin 1 → Fin 4`. -/
def hoppingCounterexamplePsi (p : (Fin 1 → Fin 4) × Fin 1) : ℂ := Complex.I ^ (p.1 0).val
theorem hoppingCounterexamplePsi_def :
    hoppingCounterexamplePsi = fun p : (Fin 1 → Fin 4) × Fin 1 ↦ Complex.I ^ (p.1 0).val := by rfl
@[simp, grind =] theorem hoppingCounterexamplePsi_apply (p : (Fin 1 → Fin 4) × Fin 1) :
    hoppingCounterexamplePsi p = Complex.I ^ (p.1 0).val := by rfl
/-- Conjugate spinor $\bar{\psi}_0 = \psi_0^*$ for `hoppingCounterexamplePsi`. -/
def hoppingCounterexamplePsibar : (Fin 1 → Fin 4) × Fin 1 → ℂ := star hoppingCounterexamplePsi
theorem hoppingCounterexamplePsibar_def :
    hoppingCounterexamplePsibar = star hoppingCounterexamplePsi := by rfl
@[simp, grind =] theorem hoppingCounterexamplePsibar_apply (p : (Fin 1 → Fin 4) × Fin 1) :
    hoppingCounterexamplePsibar p = star (Complex.I ^ (p.1 0).val) := by rfl
/-- The 1D four-site periodic torus satisfies `IsValidFactorSizes` and `IsMaximalZeroModeParity`. -/
theorem valid_and_maximal_torus1D_four :
    IsValidFactorSizes (torusFactors 1) (fun _ : Fin 1 ↦ 4) ∧
      IsMaximalZeroModeParity (torusFactors 1) (fun _ : Fin 1 ↦ 4) := by
  rw [isValidFactorSizes_iff, isMaximalZeroModeParity_iff]
  exact ⟨fun μ ↦ by rw [torusFactors_apply]; decide, fun μ ↦ by rw [torusFactors_apply]; decide⟩
/-- On the 1D four-site cycle with `euclideanGamma1D`, `naiveFermionAction` evaluates to $8 i$. -/
theorem naiveFermionAction_hoppingCounterexample :
    naiveFermionAction (fun _ : Fin 1 ↦ Digraph.directedCycle 4) euclideanGamma1D
      hoppingCounterexamplePsibar hoppingCounterexamplePsi = 8 * Complex.I := by
  rw [naiveFermionAction_torus_eq_forward_sub_backward]
  let eqv : Fin 4 ≃ (Fin 1 → Fin 4) :=
    { toFun := fun k _ ↦ k, invFun := fun x ↦ x 0, left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ funext fun μ ↦ by rw [Subsingleton.elim μ 0] }
  rw [← eqv.sum_comp]
  have hterm (k : Fin 4) : (∑ μ : Fin 1, ∑ s : Fin 1, ∑ t : Fin 1,
      hoppingCounterexamplePsibar (eqv k, s) * euclideanGamma1D μ s t *
        (hoppingCounterexamplePsi (torusShiftPos (eqv k) μ, t) -
          hoppingCounterexamplePsi (torusShiftNeg (eqv k) μ, t))) =
      star (Complex.I ^ k.val) *
        (Complex.I ^ ((k.val + 1) % 4) - Complex.I ^ ((k.val + 4 - 1) % 4)) := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [hoppingCounterexamplePsibar_apply, hoppingCounterexamplePsi_apply,
      euclideanGamma1D_apply, Matrix.one_apply_eq, mul_one, torusShiftPos_apply,
      torusShiftNeg_apply, update_self, eqv, Equiv.coe_fn_mk]
  simp_rw [hterm]; rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]; norm_num [Complex.ext_iff, pow_three]
/-- On the 1D four-site cycle, `naiveTorusHoppingSum` evaluates to $-8 i$. -/
theorem naiveTorusHoppingSum_hoppingCounterexample :
    naiveTorusHoppingSum (fun _ : Fin 1 ↦ 4) euclideanGamma1D
      hoppingCounterexamplePsibar hoppingCounterexamplePsi = -(8 * Complex.I) := by
  rw [naiveTorusHoppingSum_eq_neg_naiveFermionAction, naiveFermionAction_hoppingCounterexample]
/-- Concrete counterexample showing `naiveTorusHoppingSum` and `naiveFermionAction` differ. -/
theorem naiveTorusHoppingSum_ne_naiveFermionAction_hoppingCounterexample :
    naiveTorusHoppingSum (fun _ : Fin 1 ↦ 4) euclideanGamma1D
      hoppingCounterexamplePsibar hoppingCounterexamplePsi ≠
      naiveFermionAction (fun _ : Fin 1 ↦ Digraph.directedCycle 4) euclideanGamma1D
        hoppingCounterexamplePsibar hoppingCounterexamplePsi := by
  rw [naiveTorusHoppingSum_hoppingCounterexample, naiveFermionAction_hoppingCounterexample]
  intro h; have him := congrArg Complex.im h; norm_num at him

end HoppingActionAndSignCounterexample

/-! ### 3. Wilson Fermion Action, Commutators, Cycle Combinatorial Laplacian, and Doubler Removal -/

section WilsonDiracAndDoublerRemoval

/-- Decomposition of `wilsonFermionAction` into `naiveFermionAction` plus the Wilson term. -/
theorem wilsonFermionAction_eq_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [Fintype S] [DecidableEq S] (γ : ι → Matrix S S ℂ)
    (ψbar ψ : (∀ i, V i) × S → ℂ) :
    wilsonFermionAction D G γ ψbar ψ = naiveFermionAction D γ ψbar ψ +
      ψbar ⬝ᵥ (wilsonTermMatrix (SimpleGraph.piBoxProd G) S *ᵥ ψ) := by
  rw [wilsonFermionAction_apply, wilsonDiracMatrix_def, Matrix.add_mulVec, dotProduct_add,
    naiveFermionAction_apply]
/-- Componentwise action of `wilsonTermMatrix H S` on a lattice spinor via $\frac{1}{2} L(H)$. -/
theorem wilsonTermMatrix_mulVec_apply {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S : Type*} [Fintype S] [DecidableEq S]
    (ψ : W × S → ℂ) (p : W × S) :
    (wilsonTermMatrix H S *ᵥ ψ) p =
      (1 / 2 : ℂ) * (H.lapMatrix ℂ *ᵥ fun y ↦ ψ (y, p.2)) p.1 := by
  rcases p with ⟨x, s⟩; simp only [Matrix.mulVec, dotProduct, wilsonTermMatrix_apply]
  rw [Fintype.sum_prod_type, mul_sum]; refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_eq_single s] <;> [simp [mul_assoc]; (intro t _ hts; simp [hts.symm]);
    exact fun hs ↦ (hs (mem_univ s)).elim]

private lemma adjMatrix_directedCycle_mul_transpose (N : ℕ) (R : Type*) [Ring R] :
    (Digraph.directedCycle N).adjMatrix R * ((Digraph.directedCycle N).adjMatrix R)ᵀ = 1 ∧
      ((Digraph.directedCycle N).adjMatrix R)ᵀ * (Digraph.directedCycle N).adjMatrix R = 1 := by
  classical
  have hnext_inj : Injective (@finCycleNext N) := LeftInverse.injective fun a ↦
    ((directedCycle_adj_iff_eq_prev a _).mp ((directedCycle_adj_iff_eq_next a _).mpr rfl)).symm
  have hprev_inj : Injective (@finCyclePrev N) := LeftInverse.injective fun a ↦
    ((directedCycle_adj_iff_eq_next _ a).mp ((directedCycle_adj_iff_eq_prev _ a).mpr rfl)).symm
  have hrow {f : Fin N → Fin N} (hinj : Injective f) (i k : Fin N) :
      (∑ j : Fin N, (if j = f i then (1 : R) else 0) * (if j = f k then 1 else 0)) =
        (1 : Matrix (Fin N) (Fin N) R) i k := by
    rw [Matrix.one_apply, sum_eq_single (f i)]
    · by_cases hik : i = k <;> [subst hik; (have hne : f i ≠ f k := fun h ↦ hik (hinj h))] <;>
        simp [*]
    · exact fun j _ hji ↦ by simp [hji]
    · exact fun hi ↦ (hi (mem_univ _)).elim
  refine ⟨Matrix.ext fun i k ↦ ?_, Matrix.ext fun i k ↦ ?_⟩
  · rw [Matrix.mul_apply, ← hrow hnext_inj i k]; exact sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_apply, Digraph.adjMatrix_apply, Digraph.adjMatrix_apply,
        if_congr (directedCycle_adj_iff_eq_next i j) rfl rfl,
        if_congr (directedCycle_adj_iff_eq_next k j) rfl rfl]
  · rw [Matrix.mul_apply, ← hrow hprev_inj i k]; exact sum_congr rfl fun j _ ↦ by
      rw [Matrix.transpose_apply, Digraph.adjMatrix_apply, Digraph.adjMatrix_apply,
        if_congr (directedCycle_adj_iff_eq_prev j i) rfl rfl,
        if_congr (directedCycle_adj_iff_eq_prev j k) rfl rfl]

/-- Canonical bijection between `Fin N` ($N \ge 1$) and the arcs of `Digraph.directedCycle N`. -/
def cycleArcEquiv {N : ℕ} (hN : 1 ≤ N) : Fin N ≃ (Digraph.directedCycle N).arcSet where
  toFun i := ⟨(i, ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩),
    (Digraph.directedCycle N).mem_arcSet_iff.mpr (Digraph.directedCycle_adj _ _ |>.mpr rfl)⟩
  invFun e := e.1.1
  left_inv _ := rfl
  right_inv := fun ⟨⟨i, j⟩, he⟩ ↦ by
    have hadj := (Digraph.directedCycle_adj i j).mp ((Digraph.directedCycle N).mem_arcSet_iff.mp he)
    ext <;> simp [hadj]
theorem cycleArcEquiv_def {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    cycleArcEquiv hN i = ⟨(i, ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩),
      (Digraph.directedCycle N).mem_arcSet_iff.mpr (Digraph.directedCycle_adj _ _ |>.mpr rfl)⟩ :=
  by rfl
@[simp, grind =] theorem cycleArcEquiv_apply {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    (cycleArcEquiv hN i).1 = (i, ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩) := by rfl
@[simp, grind =] theorem cycleArcEquiv_symm_apply {N : ℕ} (hN : 1 ≤ N)
    (e : (Digraph.directedCycle N).arcSet) : (cycleArcEquiv hN).symm e = e.1.1 := by rfl

private lemma submatrix_dirIncMatrix_directedCycle {N : ℕ} (hN : 1 ≤ N) (R : Type*) [Ring R] :
    (dirIncMatrix (Digraph.directedCycle N) R).submatrix id (cycleArcEquiv hN) =
      ((Digraph.directedCycle N).adjMatrix R)ᵀ - 1 := by
  classical
  ext v i; rw [Matrix.submatrix_apply, id_eq, dirIncMatrix_apply, cycleArcEquiv_apply,
    Matrix.sub_apply, Matrix.transpose_apply, Digraph.adjMatrix_apply,
    if_congr (directedCycle_adj_iff_eq_next i v) rfl rfl, Matrix.one_apply]; rfl
private lemma lapMatrix_cycleGraph_eq_two_sub_adj_add_transpose {N : ℕ} (hN : 3 ≤ N)
    (R : Type*) [CommRing R] :
    (SimpleGraph.cycleGraph N).lapMatrix R = ((1 : Matrix (Fin N) (Fin N) R) + 1) -
      ((Digraph.directedCycle N).adjMatrix R + ((Digraph.directedCycle N).adjMatrix R)ᵀ) := by
  classical
  let e := cycleArcEquiv (by omega : 1 ≤ N)
  let B' := (dirIncMatrix (Digraph.directedCycle N) R).submatrix id e
  have hBBt : B' * B'ᵀ = (SimpleGraph.cycleGraph N).lapMatrix R := by
    rw [← dirIncMatrix_mul_transpose_eq_lapMatrix (isOrientationOf_directedCycle hN) R]
    ext u v; rw [Matrix.mul_apply, Matrix.mul_apply, ← e.sum_comp]; rfl
  obtain ⟨_, hAtA⟩ := adjMatrix_directedCycle_mul_transpose N R; rw [← hBBt]; dsimp only [B']
  rw [submatrix_dirIncMatrix_directedCycle (by omega : 1 ≤ N) R, Matrix.transpose_sub,
    Matrix.transpose_transpose, Matrix.transpose_one]
  simp only [mul_sub, sub_mul, mul_one, one_mul, hAtA]; abel
/-- Over any commutative ring, reindexing `edgeCombLapMatrix (Digraph.directedCycle N) R`
($N \ge 3$) along `cycleArcEquiv` yields `(SimpleGraph.cycleGraph N).lapMatrix R`. -/
theorem submatrix_edgeCombLapMatrix_directedCycle_ring {N : ℕ} (hN : 3 ≤ N)
    (R : Type*) [CommRing R] :
    (edgeCombLapMatrix (Digraph.directedCycle N) R).submatrix
      (cycleArcEquiv (by omega)) (cycleArcEquiv (by omega)) =
      (SimpleGraph.cycleGraph N).lapMatrix R := by
  let e := cycleArcEquiv (by omega : 1 ≤ N)
  let B' := (dirIncMatrix (Digraph.directedCycle N) R).submatrix id e
  have hBtB : (edgeCombLapMatrix (Digraph.directedCycle N) R).submatrix e e = B'ᵀ * B' := by
    ext i j; rw [Matrix.submatrix_apply, edgeCombLapMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
    rfl
  obtain ⟨hAAt, _⟩ := adjMatrix_directedCycle_mul_transpose N R
  rw [hBtB, lapMatrix_cycleGraph_eq_two_sub_adj_add_transpose hN R]; dsimp only [B']
  rw [submatrix_dirIncMatrix_directedCycle (by omega : 1 ≤ N) R, Matrix.transpose_sub,
    Matrix.transpose_transpose, Matrix.transpose_one]
  simp only [mul_sub, sub_mul, mul_one, one_mul, hAAt]; abel
/-- On the 1D cycle digraph ($N \ge 3$), the 1-skeleton combinatorial Laplacian $L_1$ reindexed by
`cycleArcEquiv` coincides with the real graph Laplacian $L(C_N)$. -/
theorem submatrix_edgeCombLapMatrix_directedCycle {N : ℕ} (hN : 3 ≤ N) :
    (edgeCombLapMatrix (Digraph.directedCycle N) ℝ).submatrix
      (cycleArcEquiv (by omega)) (cycleArcEquiv (by omega)) =
      (SimpleGraph.cycleGraph N).lapMatrix ℝ :=
  submatrix_edgeCombLapMatrix_directedCycle_ring hN ℝ
private lemma cycleGraph_lapMatrix_mulVec_apply {M : ℕ} (hM : 3 ≤ M) {R : Type*} [CommRing R]
    (f : Fin M → R) (i : Fin M) :
    ((SimpleGraph.cycleGraph M).lapMatrix R *ᵥ f) i =
      2 * f i - f (finCyclePrev i) - f (finCycleNext i) := by
  classical
  rw [lapMatrix_cycleGraph_eq_two_sub_adj_add_transpose hM R, Matrix.sub_mulVec,
    Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Digraph.adjMatrix_apply, ite_mul, one_mul, zero_mul]
  have hs1 : (∑ j : Fin M, if (Digraph.directedCycle M).Adj i j then f j else 0) =
      f (finCycleNext i) := by
    simp_rw [if_congr (directedCycle_adj_iff_eq_next i _) rfl rfl]; simp [Finset.sum_ite_eq']
  have hs2 : (∑ j : Fin M, if (Digraph.directedCycle M).Adj j i then f j else 0) =
      f (finCyclePrev i) := by
    simp_rw [if_congr (directedCycle_adj_iff_eq_prev _ i) rfl rfl]; simp [Finset.sum_ite_eq']
  rw [hs1, hs2]; ring
/-- Torus hopping expansion of the massless free lattice scalar boson action
$S_{\mathrm{b}} = -\frac{1}{2} \sum_{x, \mu} \phi_x (2 \phi_x - \phi_{x-\hat{\mu}} -
\phi_{x+\hat{\mu}})$. -/
theorem latticeBosonAction_torus_eq_neg_half_sum {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) (φ : (∀ μ : Fin D, Fin (N μ)) → ℝ) :
    latticeBosonAction (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) φ =
      -(1 / 2 : ℝ) * ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D,
        φ x * (2 * φ x - φ (torusShiftNeg x μ) - φ (torusShiftPos x μ)) := by
  rw [latticeBosonAction_eq_neg_half_mul_lapMatrix, ← sum_piDirectionalLift_lapMatrix,
    Matrix.sum_mulVec, dotProduct]
  congr 1; refine sum_congr rfl fun x _ ↦ ?_
  simp_rw [Finset.sum_apply, piDirectionalLift_mulVec,
    cycleGraph_lapMatrix_mulVec_apply (hN _), Function.update_eq_self, mul_sum]
  rfl
/-- Hopping expansion of the Wilson term $\bar{\psi} \mathcal{W}(G) \psi$ on a torus. -/
theorem dotProduct_wilsonTermMatrix_torus_eq_sum {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S]
    (ψbar ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ) :
    ψbar ⬝ᵥ (wilsonTermMatrix
      (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S *ᵥ ψ) =
      (1 / 2 : ℂ) * ∑ x : (∀ μ : Fin D, Fin (N μ)), ∑ μ : Fin D, ∑ s : S,
        ψbar (x, s) * (2 * ψ (x, s) - ψ (torusShiftNeg x μ, s) - ψ (torusShiftPos x μ, s)) := by
  rw [dotProduct, Fintype.sum_prod_type]
  simp_rw [wilsonTermMatrix_mulVec_apply, ← sum_piDirectionalLift_lapMatrix, Matrix.sum_mulVec,
    Finset.sum_apply, piDirectionalLift_mulVec]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hterm (s : S) : ψbar (x, s) * ((1 / 2 : ℂ) * ∑ μ : Fin D,
      ((SimpleGraph.cycleGraph (N μ)).lapMatrix ℂ *ᵥ
        fun y_μ ↦ ψ (Function.update x μ y_μ, s)) (x μ)) =
      ∑ μ : Fin D, (1 / 2 : ℂ) * (ψbar (x, s) *
        (2 * ψ (x, s) - ψ (torusShiftNeg x μ, s) - ψ (torusShiftPos x μ, s))) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [cycleGraph_lapMatrix_mulVec_apply (hN μ), Function.update_eq_self]
    change ψbar (x, s) * ((1 / 2 : ℂ) *
      (2 * ψ (x, s) - ψ (torusShiftNeg x μ, s) - ψ (torusShiftPos x μ, s))) = _; ring
  simp_rw [hterm]; rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ (Finset.mul_sum _ _ (1 / 2 : ℂ)).symm
/-- Commutativity of `antiSymmAdjMatrix` and `lapMatrix` on the 1D cycle ($N \ge 3$). -/
theorem antiSymmAdjMatrix_directedCycle_mul_lapMatrix_comm {N : ℕ} (hN : 3 ≤ N)
    (R : Type*) [CommRing R] :
    antiSymmAdjMatrix (Digraph.directedCycle N) R * (SimpleGraph.cycleGraph N).lapMatrix R =
      (SimpleGraph.cycleGraph N).lapMatrix R * antiSymmAdjMatrix (Digraph.directedCycle N) R := by
  obtain ⟨h1, h2⟩ := adjMatrix_directedCycle_mul_transpose N R
  let A := (Digraph.directedCycle N).adjMatrix R
  have hcomm : (A - Aᵀ) * (A + Aᵀ) = (A + Aᵀ) * (A - Aᵀ) := by
    simp only [A, mul_add, sub_mul, add_mul, mul_sub, h1, h2]; abel
  have htwo : (A - Aᵀ) * (1 + 1) = (1 + 1) * (A - Aᵀ) := by simp [mul_add, add_mul]
  rw [antiSymmAdjMatrix_def, lapMatrix_cycleGraph_eq_two_sub_adj_add_transpose hN R]
  change (A - Aᵀ) * ((1 + 1) - (A + Aᵀ)) = ((1 + 1) - (A + Aᵀ)) * (A - Aᵀ)
  rw [mul_sub, htwo, hcomm, ← sub_mul]
/-- On the 1D periodic cycle ($N \ge 3$), $A_{\mathrm{as}}$ commutes with $\frac{1}{2} L(C_N)$. -/
theorem antiSymmAdjMatrix_directedCycle_comm_half_lapMatrix {N : ℕ} (hN : 3 ≤ N) :
    antiSymmAdjMatrix (Digraph.directedCycle N) ℂ *
        ((1 / 2 : ℂ) • (SimpleGraph.cycleGraph N).lapMatrix ℂ) =
      ((1 / 2 : ℂ) • (SimpleGraph.cycleGraph N).lapMatrix ℂ) *
        antiSymmAdjMatrix (Digraph.directedCycle N) ℂ := by
  rw [Matrix.mul_smul, Matrix.smul_mul, antiSymmAdjMatrix_directedCycle_mul_lapMatrix_comm hN ℂ]

private lemma wilsonTermMatrix_torus_eq_sum {D : ℕ} (N : Fin D → ℕ)
    (S : Type*) [DecidableEq S] :
    wilsonTermMatrix
      (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S =
      ∑ ν : Fin D, piDirectionalLift ν
        ((1 / 2 : ℂ) • (SimpleGraph.cycleGraph (N ν)).lapMatrix ℂ) ⊗ₖ (1 : Matrix S S ℂ) := by
  ext ⟨x, s⟩ ⟨y, t⟩; rw [wilsonTermMatrix_apply, ← sum_piDirectionalLift_lapMatrix]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, piDirectionalLift_smul,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Finset.mul_sum, Finset.sum_mul]

/-- On any $D$-dimensional torus lattice ($N_\mu \ge 3$), $[\mathcal{D}, \mathcal{W}] = 0$. -/
theorem naiveDiracMatrix_torus_comm_wilsonTermMatrix {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S]
    (γ : Fin D → Matrix S S ℂ) :
    naiveDiracMatrix (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ *
      wilsonTermMatrix (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S =
      wilsonTermMatrix (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S *
        naiveDiracMatrix (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ := by
  rw [naiveDiracMatrix_def, wilsonTermMatrix_torus_eq_sum N S, Matrix.sum_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  congr 1; by_cases hμν : μ = ν
  · subst hμν; rw [piDirectionalLift_mul_self, piDirectionalLift_mul_self,
      antiSymmAdjMatrix_directedCycle_comm_half_lapMatrix (hN μ)]
  · exact piDirectionalLift_mul_comm hμν _ _

private lemma re_star_dotProduct_mulVec_eq_zero_of_skewHermitian {α : Type*} [Fintype α]
    {M : Matrix α α ℂ} (hM : Mᴴ = -M) (v : α → ℂ) : (star v ⬝ᵥ (M *ᵥ v)).re = 0 := by
  have h : star (star v ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ (Mᴴ *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
      star_sum, star_mul', star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hM, Matrix.neg_mulVec, dotProduct_neg] at h
  have hre := congrArg Complex.re h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre; linarith
/-- Zero-mode characterization for `wilsonTermMatrix H S`: $\mathcal{W}(H)\psi = 0$ iff each
spinor component $\psi(\cdot, s)$ is locally constant across every edge of $H$. -/
theorem wilsonTermMatrix_mulVec_eq_zero_iff {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {S : Type*} [Fintype S] [DecidableEq S]
    (ψ : W × S → ℂ) :
    wilsonTermMatrix H S *ᵥ ψ = 0 ↔ ∀ (s : S) (x y : W), H.Adj x y → ψ (x, s) = ψ (y, s) := by
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hslice : wilsonTermMatrix H S *ᵥ ψ = 0 ↔
      ∀ s : S, H.lapMatrix ℂ *ᵥ (fun x ↦ ψ (x, s)) = 0 := by
    simp only [funext_iff, Prod.forall, Pi.zero_apply, wilsonTermMatrix_mulVec_apply,
      mul_eq_zero, hhalf, false_or]
    exact ⟨fun h s x ↦ h x s, fun h x s ↦ h s x⟩
  rw [hslice]; exact forall_congr' fun s ↦ lapMatrix_complex_mulVec_eq_zero_iff_forall_adj H _
/-- For an arbitrary graph/digraph pair `(D, G)` and Euclidean (Hermitian) gamma family `γ`,
$\mathcal{D}_{\mathrm{W}} \psi = 0 \iff \mathcal{D} \psi = 0 \land \mathcal{W} \psi = 0$. -/
theorem wilsonDiracMatrix_mulVec_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (D : ∀ i, Digraph (V i)) (G : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    {S : Type*} [Fintype S] [DecidableEq S] {γ : ι → Matrix S S ℂ}
    (hγ : IsEuclideanGammaFamily γ) (ψ : (∀ i, V i) × S → ℂ) :
    wilsonDiracMatrix D G γ *ᵥ ψ = 0 ↔
      naiveDiracMatrix D γ *ᵥ ψ = 0 ∧ wilsonTermMatrix (SimpleGraph.piBoxProd G) S *ᵥ ψ = 0 := by
  let H := SimpleGraph.piBoxProd G
  refine ⟨fun h0 ↦ ?_, fun ⟨hD, hW⟩ ↦ by
    rw [wilsonDiracMatrix_def, Matrix.add_mulVec, hD, hW, add_zero]⟩
  have hdot : star ψ ⬝ᵥ (wilsonDiracMatrix D G γ *ᵥ ψ) = 0 := by rw [h0, dotProduct_zero]
  rw [wilsonDiracMatrix_def, Matrix.add_mulVec, dotProduct_add] at hdot
  have hreD : (star ψ ⬝ᵥ (naiveDiracMatrix D γ *ᵥ ψ)).re = 0 :=
    re_star_dotProduct_mulVec_eq_zero_of_skewHermitian (hγ.conjTranspose_naiveDiracMatrix D) ψ
  have hW_quad : star ψ ⬝ᵥ (wilsonTermMatrix H S *ᵥ ψ) =
      (((1 / 4 : ℝ) * ∑ s : S, ∑ x : ∀ i, V i, ∑ y : ∀ i, V i,
        if H.Adj x y then Complex.normSq (ψ (x, s) - ψ (y, s)) else 0 : ℝ) : ℂ) := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    have hcomp (s : S) : (∑ x : ∀ i, V i, star ψ (x, s) * (wilsonTermMatrix H S *ᵥ ψ) (x, s)) =
        (1 / 2 : ℂ) * (star (fun x ↦ ψ (x, s)) ⬝ᵥ (H.lapMatrix ℂ *ᵥ fun x ↦ ψ (x, s))) := by
      simp only [wilsonTermMatrix_mulVec_apply, dotProduct, Pi.star_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hcomp, ← Finset.mul_sum, star_dotProduct_lapMatrix_mulVec_complex H]
    push_cast; rw [← Finset.sum_div, mul_div_assoc']
    have hcast : (∑ s : S, ∑ x : ∀ i, V i, ∑ y : ∀ i, V i,
        if H.Adj x y then ((Complex.normSq (ψ (x, s) - ψ (y, s)) : ℝ) : ℂ) else 0) =
        ∑ s : S, ∑ x : ∀ i, V i, ∑ y : ∀ i, V i,
          (((if H.Adj x y then Complex.normSq (ψ (x, s) - ψ (y, s)) else 0 : ℝ)) : ℂ) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [hcast]; ring
  have hre0 := congrArg Complex.re hdot
  rw [Complex.add_re, hreD, zero_add, hW_quad, Complex.ofReal_re, Complex.zero_re] at hre0
  have hsum0 : (∑ s : S, ∑ x : ∀ i, V i, ∑ y : ∀ i, V i,
      if H.Adj x y then Complex.normSq (ψ (x, s) - ψ (y, s)) else 0) = 0 := by linarith
  have hW : wilsonTermMatrix H S *ᵥ ψ = 0 := by
    rw [wilsonTermMatrix_mulVec_eq_zero_iff]; intro s x y hxy
    have hnn (t : S) (a b : ∀ i, V i) :
        0 ≤ (if H.Adj a b then Complex.normSq (ψ (a, t) - ψ (b, t)) else 0) := by
      split_ifs; exacts [Complex.normSq_nonneg _, le_rfl]
    have hs0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn t a b).mp hsum0 s (mem_univ s)
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ hnn s a b).mp hs0 x (mem_univ x)
    simpa [hxy, sub_eq_zero] using
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn s x b).mp hx0 y (mem_univ y)
  exact ⟨by rwa [wilsonDiracMatrix_def, Matrix.add_mulVec, hW, add_zero] at h0, hW⟩
/-- For any finite simple graph $H$, $\dim_{\mathbb{C}} \ker \mathcal{W}(H) = |S| \beta_0(H)$. -/
theorem finrank_ker_wilsonTermMatrix_eq_card_mul_bettiZero {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Type*) [Fintype S] [DecidableEq S] :
    Module.finrank ℂ (Matrix.toLin' (wilsonTermMatrix H S)).ker = Fintype.card S * bettiZero H := by
  have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hmem (ψ : W × S → ℂ) : ψ ∈ LinearMap.ker (Matrix.toLin' (wilsonTermMatrix H S)) ↔
      ∀ s : S, (fun x ↦ ψ (x, s)) ∈ LinearMap.ker (Matrix.toLin' (H.lapMatrix ℂ)) := by
    simp only [LinearMap.mem_ker, Matrix.toLin'_apply, funext_iff, Prod.forall, Pi.zero_apply,
      wilsonTermMatrix_mulVec_apply, mul_eq_zero, hhalf, false_or]
    exact ⟨fun h s x ↦ h x s, fun h x s ↦ h s x⟩
  let e : LinearMap.ker (Matrix.toLin' (wilsonTermMatrix H S)) ≃ₗ[ℂ]
      (S → LinearMap.ker (Matrix.toLin' (H.lapMatrix ℂ))) :=
    { toFun := fun u s ↦ ⟨fun x ↦ u.1 (x, s), (hmem u.1).mp u.2 s⟩
      invFun := fun f ↦ ⟨fun p ↦ (f p.2).1 p.1, (hmem _).mpr fun s ↦ (f s).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype, finrank_ker_toLin'_lapMatrix_complex H,
    Finset.sum_const, Finset.card_univ, smul_eq_mul]
/-- Kernel dimension of `wilsonTermMatrix H S` expressed via `gammaRank`. -/
theorem finrank_ker_wilsonTermMatrix {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Type*) [Fintype S] [DecidableEq S] :
    Module.finrank ℂ (Matrix.toLin' (wilsonTermMatrix H S)).ker =
      gammaRank (fun _ : PUnit ↦ (1 : Matrix S S ℂ)) * bettiZero H := by
  rw [gammaRank_eq_card, finrank_ker_wilsonTermMatrix_eq_card_mul_bettiZero]
/-- On any $D$-dimensional torus ($N_\mu \ge 3$), $\ker \mathcal{W} \subseteq \ker \mathcal{D}$. -/
theorem naiveDiracMatrix_torus_mulVec_eq_zero_of_wilsonTermMatrix {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S]
    (γ : Fin D → Matrix S S ℂ) {ψ : (∀ μ : Fin D, Fin (N μ)) × S → ℂ}
    (hW : wilsonTermMatrix
      (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S *ᵥ ψ = 0) :
    naiveDiracMatrix (fun μ : Fin D ↦ Digraph.directedCycle (N μ)) γ *ᵥ ψ = 0 := by
  have hconst := (wilsonTermMatrix_mulVec_eq_zero_iff _ _).mp hW
  ext ⟨x, s⟩; rw [Pi.zero_apply, naiveDiracMatrix_torus_mulVec_apply]
  refine Finset.sum_eq_zero fun μ _ ↦ Finset.sum_eq_zero fun t _ ↦ ?_
  have hadjPos : (SimpleGraph.piBoxProd (fun ν : Fin D ↦ SimpleGraph.cycleGraph (N ν))).Adj
      x (torusShiftPos x μ) :=
    SimpleGraph.piBoxProd_adj.mpr ⟨μ, (isOrientationOf_directedCycle (hN μ)).adj_of_adj
      (by rw [torusShiftPos_apply, Function.update_self, Digraph.directedCycle_adj]),
      fun ν hν ↦ by rw [torusShiftPos_apply, Function.update_of_ne hν]⟩
  have hadjNeg : (SimpleGraph.piBoxProd (fun ν : Fin D ↦ SimpleGraph.cycleGraph (N ν))).Adj
      x (torusShiftNeg x μ) :=
    SimpleGraph.piBoxProd_adj.mpr ⟨μ, ((isOrientationOf_directedCycle (hN μ)).adj_of_adj
      (by rw [torusShiftNeg_apply, Function.update_self]
          exact (directedCycle_adj_iff_eq_prev _ (x μ)).mpr rfl)).symm,
      fun ν hν ↦ by rw [torusShiftNeg_apply, Function.update_of_ne hν]⟩
  rw [← hconst t x (torusShiftPos x μ) hadjPos, ← hconst t x (torusShiftNeg x μ) hadjNeg,
    sub_self, mul_zero]

private noncomputable def cycleLapWeight (M : ℕ) (m : Fin M) : ℝ :=
  1 - Real.cos (2 * Real.pi * (m.val : ℝ) / (M : ℝ))
private lemma cycleLapWeight_nonneg (M : ℕ) (m : Fin M) : 0 ≤ cycleLapWeight M m :=
  sub_nonneg.mpr (Real.cos_le_one _)
private lemma cycleLapWeight_pos_of_ne_zero {M : ℕ} {m : Fin M} (hm : m.val ≠ 0) :
    0 < cycleLapWeight M m := by
  refine sub_pos.mpr (lt_of_le_of_ne (Real.cos_le_one _) fun hcos ↦ ?_)
  rw [Real.cos_eq_one_iff] at hcos; obtain ⟨k, hk⟩ := hcos
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have h1 : (m.val : ℝ) = (k : ℝ) * (M : ℝ) := mul_left_cancel₀ hpi <| by
    rw [mul_comm (k : ℝ)] at hk
    calc 2 * Real.pi * (m.val : ℝ) = (2 * Real.pi * (m.val : ℝ) / (M : ℝ)) * (M : ℝ) := by
            field_simp [hMpos.ne']
      _ = (2 * Real.pi * (k : ℝ)) * (M : ℝ) := by rw [← hk]
      _ = 2 * Real.pi * ((k : ℝ) * (M : ℝ)) := by ring
  have hkZ : (m.val : ℤ) = k * (M : ℤ) := by exact_mod_cast h1
  have hk0 : k = 0 := by nlinarith [Int.ofNat_lt.mpr m.isLt]
  rw [hk0, zero_mul] at hkZ; omega
private lemma cycleUnitaryMatrix_next_prev {M : ℕ} (hM : 1 ≤ M) (j m : Fin M) :
    cycleUnitaryMatrix M (finCycleNext j) m = cycleUnitaryMatrix M j m *
      Complex.exp ((2 * Real.pi * (m.val : ℝ) / (M : ℝ) : ℝ) * Complex.I) ∧
      cycleUnitaryMatrix M (finCyclePrev j) m = cycleUnitaryMatrix M j m *
        Complex.exp ((-(2 * Real.pi * (m.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := 2 * Real.pi * (m.val : ℝ) / (M : ℝ)
  have hshift (k : Fin M) (s q : ℤ) (hq : (k.val : ℤ) = (j.val : ℤ) + s + q * (M : ℤ)) :
      cycleUnitaryMatrix M k m =
        cycleUnitaryMatrix M j m * Complex.exp ((s : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [cycleUnitaryMatrix_apply, cycleUnitaryMatrix_apply,
      mul_assoc ((Real.sqrt M : ℂ)⁻¹), ← Complex.exp_add]; congr 1
    have hexp : 2 * Real.pi * Complex.I * (k.val : ℂ) * (m.val : ℂ) / (M : ℂ) =
        2 * Real.pi * Complex.I * ((j.val + s : ℤ) : ℂ) * (m.val : ℂ) / (M : ℂ) +
          ((q * (m.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [show (k.val : ℂ) = (((k.val : ℤ) : ℝ) : ℂ) by norm_cast, hq]
      push_cast; field_simp [hMne]
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1; simp only [θ]; push_cast; ring
  have hq₁ : ((finCycleNext j).val : ℤ) =
      (j.val : ℤ) + 1 + (-(((j.val + 1) / M : ℕ) : ℤ)) * (M : ℤ) := by
    change ((j.val + 1) % M : ℤ) = _; have hd := Nat.div_add_mod (j.val + 1) M
    push_cast; linarith
  have hq₂ : ((finCyclePrev j).val : ℤ) =
      (j.val : ℤ) + -1 + (1 - (((j.val + M - 1) / M : ℕ) : ℤ)) * (M : ℤ) := by
    change (((j.val + M - 1) % M : ℕ) : ℤ) = _
    have hdZ := congrArg (Nat.cast (R := ℤ)) (Nat.div_add_mod (j.val + M - 1) M)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hdZ
    linarith
  refine ⟨by simpa using hshift (finCycleNext j) 1 _ hq₁, ?_⟩
  simpa using hshift (finCyclePrev j) (-1) _ hq₂
private lemma conjTranspose_mul_half_lapMatrix_cycleGraph_mul {M : ℕ} (hM : 3 ≤ M) :
    (cycleUnitaryMatrix M)ᴴ * ((1 / 2 : ℂ) • (SimpleGraph.cycleGraph M).lapMatrix ℂ) *
      cycleUnitaryMatrix M =
      Matrix.diagonal (fun m : Fin M ↦ (cycleLapWeight M m : ℂ)) := by
  rw [Matrix.mul_assoc]; suffices h :
      ((1 / 2 : ℂ) • (SimpleGraph.cycleGraph M).lapMatrix ℂ) * cycleUnitaryMatrix M =
        cycleUnitaryMatrix M * Matrix.diagonal (fun m : Fin M ↦ (cycleLapWeight M m : ℂ)) by
    rw [h, ← Matrix.mul_assoc, conjTranspose_cycleUnitaryMatrix_mul_self M, Matrix.one_mul]
  ext j m; rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Matrix.mul_diagonal,
    smul_eq_mul]
  change (1 / 2 : ℂ) * ((SimpleGraph.cycleGraph M).lapMatrix ℂ *ᵥ
      fun k ↦ cycleUnitaryMatrix M k m) j = _
  rw [cycleGraph_lapMatrix_mulVec_apply hM]
  obtain ⟨hnext, hprev⟩ := cycleUnitaryMatrix_next_prev (by omega : 1 ≤ M) j m
  rw [hnext, hprev]; set θ : ℝ := 2 * Real.pi * (m.val : ℝ) / (M : ℝ)
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, cycleLapWeight, Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

/-- On any $D$-dimensional torus ($N_\mu \ge 3$) and for any Clifford gamma family `γ`,
$\ker \mathcal{D}_{\mathrm{W}} = \ker \mathcal{W}$. -/
theorem ker_wilsonDiracMatrix_torus {D : ℕ} {N : Fin D → ℕ} (hN : ∀ μ : Fin D, 3 ≤ N μ)
    {S : Type*} [Fintype S] [DecidableEq S] {γ : Fin D → Matrix S S ℂ}
    (hγ : IsCliffordGammaFamily γ) :
    LinearMap.ker (Matrix.toLin' (wilsonDiracMatrix (fun μ : Fin D ↦ Digraph.directedCycle (N μ))
      (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ)) γ)) =
      LinearMap.ker (Matrix.toLin' (wilsonTermMatrix
        (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) S)) := by
  let T := fun μ : Fin D ↦ Digraph.directedCycle (N μ)
  let TG := fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ)
  let D_W := wilsonDiracMatrix T TG γ
  let W := wilsonTermMatrix (SimpleGraph.piBoxProd TG) S
  have hle : LinearMap.ker (Matrix.toLin' W) ≤ LinearMap.ker (Matrix.toLin' D_W) := fun ψ hW ↦ by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hW ⊢
    dsimp [D_W, W]; rw [wilsonDiracMatrix_def, Matrix.add_mulVec,
      naiveDiracMatrix_torus_mulVec_eq_zero_of_wilsonTermMatrix hN γ hW, hW, add_zero]
  have hconn : (SimpleGraph.piBoxProd TG).Connected :=
    SimpleGraph.Connected.piBoxProd fun μ ↦ connected_cycleGraph (hN μ)
  have hfinW : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' W)) = Fintype.card S := by
    rw [finrank_ker_wilsonTermMatrix_eq_card_mul_bettiZero, bettiZero_eq_one_of_connected hconn,
      mul_one]
  let U := fun μ : Fin D ↦ cycleUnitaryMatrix (N μ)
  let U_spin := spinorTensorUnitary U S
  let B := U_spinᴴ * D_W * U_spin
  have hU_unit : ∀ μ : Fin D, (U μ)ᴴ * U μ = 1 :=
    fun μ ↦ conjTranspose_cycleUnitaryMatrix_mul_self (N μ)
  have hdet₁ : IsUnit (U_spinᴴ).det := IsUnit.of_mul_eq_one U_spin.det <| by
    rw [← Matrix.det_mul, conjTranspose_spinorTensorUnitary_mul_self hU_unit S, Matrix.det_one]
  have hdet₂ : IsUnit U_spin.det := IsUnit.of_mul_eq_one (U_spinᴴ).det <| by
    rw [← Matrix.det_mul, spinorTensorUnitary_mul_conjTranspose_self hU_unit S, Matrix.det_one]
  have hker_eq : Module.finrank ℂ (Matrix.toLin' D_W).ker =
      Module.finrank ℂ (Matrix.toLin' B).ker := by
    rw [← sub_rank_eq_finrank_ker_toLin', ← sub_rank_eq_finrank_ker_toLin']; dsimp [B]
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U_spin _ hdet₂,
      Matrix.rank_mul_eq_right_of_isUnit_det U_spinᴴ _ hdet₁]
  let k : (∀ μ, Fin (N μ)) → Fin D → ℝ := fun m μ ↦ cycleMomentum (N μ) (m μ)
  let w : (∀ μ, Fin (N μ)) → ℝ := fun m ↦ ∑ μ : Fin D, cycleLapWeight (N μ) (m μ)
  have hBW : U_spinᴴ * W * U_spin =
      ∑ ν : Fin D, piDirectionalLift ν
        (Matrix.diagonal (fun m_ν ↦ (cycleLapWeight (N ν) m_ν : ℂ))) ⊗ₖ
        (1 : Matrix S S ℂ) := by
    dsimp [W, U_spin]; rw [wilsonTermMatrix_torus_eq_sum N S, spinorTensorUnitary_def,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      conjTranspose_piTensorMatrix_mul_piDirectionalLift_mul hU_unit,
      conjTranspose_mul_half_lapMatrix_cycleGraph_mul (hN ν)]
  have hB_entry (m n : ∀ μ, Fin (N μ)) (s t : S) : B (m, s) (n, t) = if m = n then
      (fourierDiracSymbol γ (k m) + (w m : ℂ) • (1 : Matrix S S ℂ)) s t else 0 := by
    have hsplit : B = U_spinᴴ * naiveDiracMatrix T γ * U_spin + U_spinᴴ * W * U_spin := by
      dsimp [B, D_W]; rw [wilsonDiracMatrix_def, Matrix.mul_add, Matrix.add_mul]
    rw [hsplit, Matrix.add_apply,
      conjTranspose_spinorTensorUnitary_mul_naiveDiracMatrix_mul T hU_unit
        (fun μ ↦ conjTranspose_mul_antiSymmAdjMatrix_directedCycle_mul (hN μ)) γ m n s t,
      hBW, Matrix.sum_apply]
    simp_rw [Matrix.kroneckerMap_apply, piDirectionalLift_apply, Matrix.diagonal_apply]
    by_cases hmn : m = n
    · subst hmn; simp [w, k, Matrix.one_apply, Complex.ofReal_sum]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hmn h).elim, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim,
        zero_add]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      have hnot : ¬ ((∀ j, j ≠ ν → m j = n j) ∧ m ν = n ν) := fun ⟨h₁, h₂⟩ ↦
        hmn (funext fun j ↦ if hj : j = ν then hj ▸ h₂ else h₁ j hj)
      split_ifs with h₁ h₂ <;> [exact (hnot ⟨h₁, h₂⟩).elim; exact zero_mul _; exact zero_mul _]
  have hB_mulVec (φ : (∀ μ, Fin (N μ)) × S → ℂ) (m : ∀ μ, Fin (N μ)) (s : S) :
      (B *ᵥ φ) (m, s) = ((fourierDiracSymbol γ (k m) +
        (w m : ℂ) • (1 : Matrix S S ℂ)) *ᵥ fun t ↦ φ (m, t)) s := by
    simp only [Matrix.mulVec, dotProduct]; rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · exact Finset.sum_congr rfl fun t _ ↦ by simp [hB_entry m m s t]
    · exact fun n _ hnm ↦ Finset.sum_eq_zero fun t _ ↦ by
        rw [hB_entry m n s t, ite_eq_right_iff.mpr fun h ↦ (hnm h.symm).elim, zero_mul]
    · exact fun hm ↦ (hm (Finset.mem_univ m)).elim
  let m₀ : ∀ μ : Fin D, Fin (N μ) := fun μ ↦ ⟨0, by have := hN μ; omega⟩
  have hvanish {φ : (∀ μ, Fin (N μ)) × S → ℂ} (hφ : B *ᵥ φ = 0)
      {m : ∀ μ, Fin (N μ)} (hm : m ≠ m₀) (s : S) : φ (m, s) = 0 := by
    have hm_ex : ∃ μ₀ : Fin D, (m μ₀).val ≠ 0 := by
      by_contra hall; push Not at hall; exact hm (funext fun μ ↦ Fin.ext (hall μ))
    obtain ⟨μ₀, hμ₀⟩ := hm_ex
    have hw_pos : 0 < w m := Finset.sum_pos' (fun μ _ ↦ cycleLapWeight_nonneg _ _)
      ⟨μ₀, Finset.mem_univ μ₀, cycleLapWeight_pos_of_ne_zero hμ₀⟩
    have hblock : (fourierDiracSymbol γ (k m) + (w m : ℂ) • (1 : Matrix S S ℂ)) *ᵥ
        (fun t ↦ φ (m, t)) = 0 := funext fun t ↦ by
      rw [Pi.zero_apply, ← hB_mulVec φ m t, hφ, Pi.zero_apply]
    have hinv : (-fourierDiracSymbol γ (k m) + (w m : ℂ) • (1 : Matrix S S ℂ)) *
        (fourierDiracSymbol γ (k m) + (w m : ℂ) • (1 : Matrix S S ℂ)) =
        ((4 * ∑ μ : Fin D, (k m μ) ^ 2 + (w m) ^ 2 : ℝ) : ℂ) • (1 : Matrix S S ℂ) := by
      set F := fourierDiracSymbol γ (k m); set c : ℂ := (w m : ℂ)
      have hmul : (-F + c • (1 : Matrix S S ℂ)) * (F + c • (1 : Matrix S S ℂ)) =
          -(F * F) + (c * c) • (1 : Matrix S S ℂ) := by
        rw [add_mul, mul_add, mul_add, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul,
          smul_smul]; abel
      rw [hmul, hγ.fourierDiracSymbol_mul_self (k m), ← neg_smul, ← add_smul]
      congr 1; simp only [c]; push_cast; ring
    have hc_pos : 0 < 4 * ∑ μ : Fin D, (k m μ) ^ 2 + (w m) ^ 2 := by
      have hs : 0 ≤ ∑ μ : Fin D, (k m μ) ^ 2 := Finset.sum_nonneg fun μ _ ↦ sq_nonneg _
      nlinarith
    have hsmul : (((4 * ∑ μ : Fin D, (k m μ) ^ 2 + (w m) ^ 2 : ℝ) : ℂ) •
        (1 : Matrix S S ℂ)) *ᵥ (fun t ↦ φ (m, t)) = 0 := by
      rw [← hinv, ← Matrix.mulVec_mulVec, hblock, Matrix.mulVec_zero]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hsmul
    exact congrFun ((smul_eq_zero.mp hsmul).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')) s
  let f : (Matrix.toLin' B).ker →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun φ s ↦ φ.1 (m₀, s), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hf_inj : Function.Injective f := fun φ₁ φ₂ hfeq ↦ Subtype.ext <| funext fun ⟨m, s⟩ ↦ by
    by_cases hm : m = m₀
    · subst hm; exact congrFun hfeq s
    · have h₁ : B *ᵥ φ₁.1 = 0 := LinearMap.mem_ker.mp φ₁.2
      have h₂ : B *ᵥ φ₂.1 = 0 := LinearMap.mem_ker.mp φ₂.2
      have hsub : B *ᵥ (φ₁.1 - φ₂.1) = 0 := by rw [Matrix.mulVec_sub, h₁, h₂, sub_self]
      simpa [sub_eq_zero] using hvanish hsub hm s
  have hfin_le : Module.finrank ℂ (Matrix.toLin' D_W).ker ≤
      Module.finrank ℂ (Matrix.toLin' W).ker := by
    rw [hker_eq, hfinW,
      ← (Module.finrank_fintype_fun_eq_card ℂ : Module.finrank ℂ (S → ℂ) = Fintype.card S)]
    exact LinearMap.finrank_le_finrank_of_injective hf_inj
  exact (Submodule.eq_of_le_of_finrank_eq hle
    (le_antisymm (Submodule.finrank_mono hle) hfin_le)).symm

/-- On a $D$-dimensional torus ($N_\mu \ge 3$), $\dim_{\mathbb{C}} \ker \mathcal{D}_{\mathrm{W}} =
\mathrm{rank}\,\gamma \cdot \beta_0(G)$. -/
theorem finrank_ker_wilsonDiracMatrix_torus {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
      (fun μ : Fin D ↦ Digraph.directedCycle (N μ))
      (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ)) γ)).ker = gammaRank γ *
        bettiZero (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))) := by
  rw [ker_wilsonDiracMatrix_torus hN hγ, finrank_ker_wilsonTermMatrix_eq_card_mul_bettiZero,
    gammaRank_eq_card]
/-- On a $D$-dimensional torus ($N_\mu \ge 3$), $\dim_{\mathbb{C}} \ker \mathcal{D}_{\mathrm{W}} =
\mathrm{rank}\,\gamma$. -/
theorem finrank_ker_wilsonDiracMatrix_torus_eq_gammaRank {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
      (fun μ : Fin D ↦ Digraph.directedCycle (N μ))
      (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ)) γ)).ker = gammaRank γ := by
  have hconn : (SimpleGraph.piBoxProd (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ))).Connected :=
    SimpleGraph.Connected.piBoxProd fun μ ↦ connected_cycleGraph (hN μ)
  rw [finrank_ker_wilsonDiracMatrix_torus hN hγ, bettiZero_eq_one_of_connected hconn, mul_one]
/-- Wilson doubler-removal theorem on a $D$-dimensional torus ($N_\mu \ge 3$):
$\dim(\ker \mathcal{D}_{\mathrm{W}}) / \mathrm{rank}\,\gamma = \beta_0 = 1$. -/
theorem div_gammaRank_finrank_ker_wilsonDiracMatrix_torus {D : ℕ} {N : Fin D → ℕ}
    (hN : ∀ μ : Fin D, 3 ≤ N μ) {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
      (fun μ : Fin D ↦ Digraph.directedCycle (N μ))
      (fun μ : Fin D ↦ SimpleGraph.cycleGraph (N μ)) γ)).ker / gammaRank γ = 1 := by
  have hpos : 0 < gammaRank γ := by rw [gammaRank_eq_card]; exact Fintype.card_pos
  rw [finrank_ker_wilsonDiracMatrix_torus_eq_gammaRank hN hγ, Nat.div_self hpos]
/-- Non-Hermitian 2D Wilson torus witness: on `nonHermitianClifford2D`, the Wilson term still
removes all doublers on the $4 \times 4$ torus, leaving $1$ zero mode. -/
theorem div_gammaRank_finrank_ker_wilsonDiracMatrix_torus_nonHermitian :
    Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
      (fun _ : Fin 2 ↦ Digraph.directedCycle 4)
      (fun _ : Fin 2 ↦ SimpleGraph.cycleGraph 4) nonHermitianClifford2D)).ker /
      gammaRank nonHermitianClifford2D = 1 :=
  div_gammaRank_finrank_ker_wilsonDiracMatrix_torus (fun _ ↦ by decide)
    isCliffordGammaFamily_nonHermitianClifford2D

end WilsonDiracAndDoublerRemoval

/-! ### 4. Cylinder/Sphere Zero-Mode Corollary and 4D Spacetime Torus Benchmarks -/

section CylinderSphereAndTorus4DBenchmark

/-- On the $D$-dimensional cylinder lattice ($D \ge 1$), naive Dirac zero modes are $\le 2$. -/
theorem div_gammaRank_finrank_ker_cylinder_le_two {D : ℕ} (hD : 1 ≤ D) {N : Fin D → ℕ}
    (hN : IsValidFactorSizes (cylinderFactors D) N) {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ ↦ factorDigraph (cylinderFactors D μ) (N μ)) γ)).ker / gammaRank γ ≤ 2 := by
  rw [← sum_bettiNumber_cylinder hD]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_le_sum_bettiNumber hN hγ
/-- On the $D$-dimensional cylinder lattice ($D \ge 1$), naive Dirac zero modes are bounded above
by $\sum_{r=0}^D \beta_r(S^D) = 2$. -/
theorem div_gammaRank_finrank_ker_cylinder_le_sphere_betti {D : ℕ} (hD : 1 ≤ D) {N : Fin D → ℕ}
    (hN : IsValidFactorSizes (cylinderFactors D) N) {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ ↦ factorDigraph (cylinderFactors D μ) (N μ)) γ)).ker / gammaRank γ ≤
      ∑ r ∈ Finset.range (D + 1),
        TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) r := by
  rw [sum_bettiNumber_sphere hD]; exact div_gammaRank_finrank_ker_cylinder_le_two hD hN hγ
/-- Under maximal zero-mode vertex parity, the $D$-dimensional cylinder lattice ($D \ge 1$) has
exactly $2$ naive Dirac zero modes. -/
theorem div_gammaRank_finrank_ker_cylinder_eq_two {D : ℕ} (hD : 1 ≤ D) {N : Fin D → ℕ}
    (hN : IsValidFactorSizes (cylinderFactors D) N)
    (hParity : IsMaximalZeroModeParity (cylinderFactors D) N) {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ ↦ factorDigraph (cylinderFactors D μ) (N μ)) γ)).ker / gammaRank γ = 2 := by
  rw [← sum_bettiNumber_cylinder hD]
  exact div_gammaRank_finrank_ker_naiveDiracMatrix_eq_sum_bettiNumber hN hParity hγ
/-- Under maximal zero-mode vertex parity, the number of naive Dirac zero modes on the
$D$-dimensional cylinder lattice ($D \ge 1$) equals $\sum_{r=0}^D \beta_r(S^D)$. -/
theorem div_gammaRank_finrank_ker_cylinder_eq_sphere_betti {D : ℕ} (hD : 1 ≤ D) {N : Fin D → ℕ}
    (hN : IsValidFactorSizes (cylinderFactors D) N)
    (hParity : IsMaximalZeroModeParity (cylinderFactors D) N) {S : Type*} [Fintype S]
    [DecidableEq S] [Nonempty S] {γ : Fin D → Matrix S S ℂ} (hγ : IsCliffordGammaFamily γ) :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun μ ↦ factorDigraph (cylinderFactors D μ) (N μ)) γ)).ker / gammaRank γ =
      ∑ r ∈ Finset.range (D + 1),
        TauCeti.bettiNumber ℚ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) r := by
  rw [sum_bettiNumber_sphere hD]; exact div_gammaRank_finrank_ker_cylinder_eq_two hD hN hParity hγ
/-- Four-dimensional spacetime torus benchmark ($4^4$ sites, 4D Jordan–Wigner gamma matrices):
the massless naive lattice Dirac operator has $2^4 = 16$ fermion zero modes. -/
theorem div_gammaRank_finrank_ker_naiveDirac_torus4D :
    Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
      (fun _ : Fin 4 ↦ Digraph.directedCycle 4) (jordanWignerGamma 4))).ker /
      gammaRank (jordanWignerGamma 4) = 16 := by
  have hfac : (fun _ : Fin 4 ↦ Digraph.directedCycle 4) =
      fun μ : Fin 4 ↦ factorDigraph (torusFactors 4 μ) 4 := by
    ext μ : 1; rw [torusFactors_apply, factorDigraph_true]
  have hN : IsValidFactorSizes (torusFactors 4) (fun _ : Fin 4 ↦ 4) := by
    rw [isValidFactorSizes_iff]; intro μ; rw [torusFactors_apply]; decide
  have hP : IsMaximalZeroModeParity (torusFactors 4) (fun _ : Fin 4 ↦ 4) := by
    rw [isMaximalZeroModeParity_iff]; intro μ; rw [torusFactors_apply]; decide
  rw [hfac, div_gammaRank_finrank_ker_naiveDiracMatrix_eq_two_pow hN hP
    (isCliffordGammaFamily_jordanWignerGamma 4), periodicDimCount_eq_cycleFactorCount,
    cycleFactorCount_torusFactors]; norm_num
/-- Four-dimensional topological torus benchmark: $\sum_{r=0}^4 \beta_r(T^4) = 16$. -/
theorem sum_bettiNumber_torus4D :
    ∑ r ∈ Finset.range 5, TauCeti.bettiNumber ℚ (productManifold (torusFactors 4)) r = 16 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, sum_bettiNumber_torus 4]; norm_num
/-- Four-dimensional Wilson spacetime torus benchmark ($4^4$ sites, 4D Jordan–Wigner gamma
matrices): the Wilson term removes all $15$ doublers and leaves $1$ zero mode. -/
theorem div_gammaRank_finrank_ker_wilsonDirac_torus4D :
    Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
      (fun _ : Fin 4 ↦ Digraph.directedCycle 4) (fun _ : Fin 4 ↦ SimpleGraph.cycleGraph 4)
      (jordanWignerGamma 4))).ker / gammaRank (jordanWignerGamma 4) = 1 :=
  div_gammaRank_finrank_ker_wilsonDiracMatrix_torus (fun _ ↦ by decide)
    (isCliffordGammaFamily_jordanWignerGamma 4)
/-- Joint 4D spacetime torus summary verifying spinor rank $16$, naive zero-mode species count
$16 = \sum_{r=0}^4 \beta_r(T^4)$, and Wilson zero-mode species count $1 = \beta_0(T^4)$. -/
theorem torus4D_fermion_benchmark :
    gammaRank (jordanWignerGamma 4) = 16 ∧
      Module.finrank ℂ (Matrix.toLin' (naiveDiracMatrix
        (fun _ : Fin 4 ↦ Digraph.directedCycle 4) (jordanWignerGamma 4))).ker /
        gammaRank (jordanWignerGamma 4) =
        ∑ r ∈ Finset.range 5, TauCeti.bettiNumber ℚ (productManifold (torusFactors 4)) r ∧
      Module.finrank ℂ (Matrix.toLin' (wilsonDiracMatrix
        (fun _ : Fin 4 ↦ Digraph.directedCycle 4) (fun _ : Fin 4 ↦ SimpleGraph.cycleGraph 4)
        (jordanWignerGamma 4))).ker / gammaRank (jordanWignerGamma 4) = 1 := by
  refine ⟨by rw [gammaRank_jordanWignerGamma]; norm_num, ?_,
    div_gammaRank_finrank_ker_wilsonDirac_torus4D⟩
  rw [div_gammaRank_finrank_ker_naiveDirac_torus4D, sum_bettiNumber_torus4D]

end CylinderSphereAndTorus4DBenchmark

end Papers.arxiv_2311_11320
end
