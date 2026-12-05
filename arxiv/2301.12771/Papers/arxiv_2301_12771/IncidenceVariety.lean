module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2301_12771.EnrichedVandermonde

import TauCeti.Topology.KrullDimension.Basic

/-!
# Incidence Varieties, Jacobian Smoothness, and Stratum Krull Dimension

This module formalizes Lemma `\label{020820221452}`, its finite multiplicity-stratum
decomposition, its Jacobian smoothness Claim, and the exact Zariski Krull dimension formula for
the incidence variety $\mathcal{U}(\gamma) \subseteq D(f_m) \times k^{\gamma + 1}$ of Riccardo
Camerlo and Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 1349–1460), proved under standard Lean axioms.

## Main declarations

- **Ambient locus and incidence variety $\mathcal{U}(\gamma)$**: `IncidAmbientSet`,
  `incidAmbientSet_eq_basicOpen`, `isOpen_affineZariski_incidAmbientSet`, `IncidVariety`,
  `incidVariety_subset_incidAmbientSet`, `incidVariety_nonempty`.
- **Multiplicity strata $\mathcal{U}_{\vec{\ell}\vec{s}}$ and defining equations**:
  `stratumBlockEquiv`, `IsBlockMultiplicity`, `IsBlockMultiplicity.sum_add_one_eq`,
  `IsBlockMultiplicity.sum_eq`, `instFiniteBlockMultiplicity`, `derivTermPoly`,
  `eval_derivTermPoly`, `pderiv_inr_derivTermPoly`, `pderiv_inl_derivTermPoly`,
  `incidStratumPoly`, `eval_incidStratumPoly_eq_zero_iff`, `IncidStratum`,
  `incidStratum_subset_incidVariety`.
- **Permutation union, closedness, and constructibility**: `permIncidPoint`,
  `continuous_permIncidPoint`, `permIncidHomeomorph`, `incidVariety_eq_iUnion_strata`,
  `isClosed_incidVariety`, `isLocallyClosed_incidVariety`, `isConstructible_incidVariety`.
- **Jacobian smoothness and Krull dimension**: `jacobiMatrixAt_incidStratumPoly_inl`,
  `jacobiMatrixAt_incidStratumPoly_inr`, `rank_erasedJacobian_incidStratum`,
  `isJacobianSmoothAt_incidStratum`, `topologicalKrullDim_incidStratum`,
  `topologicalKrullDim_incidVariety`.
- **Unrestricted degree counterexample**: `IncidVarietyUnrestricted`,
  `erratum_incidVariety_unrestricted_dim`.

## Source correspondence

- `\label{020820221452}`, `\eqref{12102022}`, `\eqref{31072022949}` (lines 1349–1412):
  `IncidAmbientSet`, `IncidVariety`, `incidVariety_nonempty`, `stratumBlockEquiv`,
  `IsBlockMultiplicity`, `IncidStratum`, `incidStratum_subset_incidVariety`,
  `incidVariety_eq_iUnion_strata`, `isClosed_incidVariety`, `isLocallyClosed_incidVariety`,
  `isConstructible_incidVariety`, `topologicalKrullDim_incidStratum`,
  `topologicalKrullDim_incidVariety`, `IncidVarietyUnrestricted`,
  `erratum_incidVariety_unrestricted_dim`.
- `\eqref{07092022}`, `\eqref{04092022}`, `\eqref{04082022}`, `\eqref{040920221008}`, and Claim
  (lines 1418–1459): `derivTermPoly`, `eval_derivTermPoly`, `pderiv_inr_derivTermPoly`,
  `pderiv_inl_derivTermPoly`, `incidStratumPoly`, `jacobiMatrixAt_incidStratumPoly_inl`,
  `jacobiMatrixAt_incidStratumPoly_inr`, `rank_erasedJacobian_incidStratum`,
  `isJacobianSmoothAt_incidStratum`.

## Formalization Notes

- `main.tex` line 1351 (`\label{020820221452}`,
  `arXiv:2301.12771v1`): the statement defines $\mathcal{U}$ as the set of tuples
  $(a_1, \dots, a_m, c_0, \dots, c_\gamma) \in D(f_m) \times k^{\gamma + 1}$ with
  $\{a_1, \dots, a_m\} = P^{-1}(B)$ for $P(X) = \sum_{j = 0}^\gamma c_j X^j$, without explicitly
  requiring $c_\gamma \neq 0$ ($\deg P = \gamma$), whereas both line 1401 of the proof and the
  application in Theorem `\label{030820221312}` (lines 1478–1479) treat $\mathcal{U}(\gamma)$ as
  parametrizing polynomials of exact degree $\gamma$. When a lower degree $\gamma' < \gamma$ also
  satisfies `\eqref{conditiong}` — for instance $(n, m, \gamma) = (2, 4, 3)$ with $B = \{0, 1\}$,
  where $\gamma' = 2$ is also admissible — the unrestricted locus `IncidVarietyUnrestricted k 4 3
  {0, 1}` contains embedded degree-$2$ reductions ($c_3 = 0$) of dimension $3$, so its Krull
  dimension is $3$ rather than $\gamma + 1 - (n\gamma - m) = 2$
  (`erratum_incidVariety_unrestricted_dim`). Including the exact-degree condition
  `(Matrix.polyOfCoeff (z ∘ Sum.inr)).natDegree = γ` in `IncidVariety` (which holds automatically
  on every stratum `IncidStratum` by `incidStratum_subset_incidVariety`) yields the stated
  closedness in $D(f_m) \times k^{\gamma + 1}$ and dimension $\gamma + 1 - (n\gamma - m)$
  (`isClosed_incidVariety`, `topologicalKrullDim_incidVariety`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open AlgebraicGeometry Polynomial Set TopologicalSpace Topology

/-! ### 1. Ambient Open Set and Incidence Variety -/

section AmbientAndIncidence

/-- Ambient open set $D(f_m) \times k^{\gamma + 1}$ inside `(Fin m ⊕ Fin (γ + 1)) → k`, consisting
of pairs `(a, c)` whose first `m` coordinates are pairwise distinct. -/
def IncidAmbientSet (k : Type*) [Field k] (m γ : ℕ) : Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
  {z | z ∘ Sum.inl ∈ DistinctTupleSet k m}

theorem incidAmbientSet_def (k : Type*) [Field k] (m γ : ℕ) :
    IncidAmbientSet k m γ = {z | z ∘ Sum.inl ∈ DistinctTupleSet k m} := rfl

@[simp, grind =]
theorem mem_incidAmbientSet_iff {k : Type*} [Field k] {m γ : ℕ}
    {z : (Fin m ⊕ Fin (γ + 1)) → k} :
    z ∈ IncidAmbientSet k m γ ↔ z ∘ Sum.inl ∈ DistinctTupleSet k m := Iff.rfl

/-- `IncidAmbientSet k m γ` is the principal basic open set associated with
`MvPolynomial.rename Sum.inl (MvPolynomial.diffProdPoly m k)`. -/
theorem incidAmbientSet_eq_basicOpen (k : Type*) [Field k] (m γ : ℕ) :
    IncidAmbientSet k m γ =
      {z : (Fin m ⊕ Fin (γ + 1)) → k |
        MvPolynomial.aeval z
          (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin (γ + 1))
            (MvPolynomial.diffProdPoly m k)) ≠ 0} := by
  ext z
  rw [mem_incidAmbientSet_iff, DistinctTupleSet.mem_iff, Set.mem_ofPred_eq,
    MvPolynomial.aeval_rename]
  rfl

/-- `IncidAmbientSet k m γ` is open in the affine Zariski topology on
`(Fin m ⊕ Fin (γ + 1)) → k`. -/
theorem isOpen_affineZariski_incidAmbientSet (k : Type*) [Field k] (m γ : ℕ) :
    @IsOpen ((Fin m ⊕ Fin (γ + 1)) → k) (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))
      (IncidAmbientSet k m γ) := by
  rw [incidAmbientSet_eq_basicOpen]
  exact isOpen_affineZariski_basicOpen _

/-- The incidence variety $\mathcal{U}(\gamma) \subseteq D(f_m) \times k^{\gamma + 1}$ of pairs
`(a, c)` where `a` has `m` distinct coordinates, `P = Matrix.polyOfCoeff c` has degree `γ`, and
`Set.range a = P.eval ⁻¹' B`. -/
def IncidVariety (k : Type*) [Field k] (m γ : ℕ) (B : Set k) :
    Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
  {z | z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
    (Matrix.polyOfCoeff (z ∘ Sum.inr)).natDegree = γ ∧
    Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B}

theorem incidVariety_def (k : Type*) [Field k] (m γ : ℕ) (B : Set k) :
    IncidVariety k m γ B =
      {z | z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
        (Matrix.polyOfCoeff (z ∘ Sum.inr)).natDegree = γ ∧
        Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B} := rfl

@[simp, grind =]
theorem mem_incidVariety_iff {k : Type*} [Field k] {m γ : ℕ} {B : Set k}
    {z : (Fin m ⊕ Fin (γ + 1)) → k} :
    z ∈ IncidVariety k m γ B ↔
      z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
        (Matrix.polyOfCoeff (z ∘ Sum.inr)).natDegree = γ ∧
        Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B := Iff.rfl

/-- Every point of `IncidVariety k m γ B` lies in `IncidAmbientSet k m γ`. -/
theorem incidVariety_subset_incidAmbientSet {k : Type*} [Field k] {m γ : ℕ} {B : Set k} :
    IncidVariety k m γ B ⊆ IncidAmbientSet k m γ := fun _ hz ↦ hz.1

/-- Nonemptiness of `IncidVariety k m γ B` over an algebraically closed field of characteristic
zero whenever `2 ≤ n`, `n < m`, `γ * (n - 1) + 1 ≤ m`, `m ≤ γ * n`, and `B ∈ FinSubsetSet k n`. -/
theorem incidVariety_nonempty {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hlo : γ * (n - 1) + 1 ≤ m) (hhi : m ≤ γ * n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    (IncidVariety k m γ B).Nonempty := by
  obtain ⟨P, hPdeg, hPcard⟩ := exists_poly_natDegree_preimage_ncard hn hnm hlo hhi hB
  have hγ1 : 1 ≤ γ := by nlinarith
  have hPne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  have hAfin : (P.eval ⁻¹' B).Finite :=
    hB.1.preimage' fun b _ ↦ finite_preimage_singleton_eval (by omega) b
  obtain ⟨a, ha⟩ := thetaMap_surjective k m ⟨P.eval ⁻¹' B, ⟨hAfin, hPcard⟩⟩
  have hdegLT : P ∈ Polynomial.degreeLT k (γ + 1) := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hPne, hPdeg]
    exact_mod_cast Nat.lt_succ_self γ
  let c : Fin (γ + 1) → k := (Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).symm ⟨P, hdegLT⟩
  have hc : Matrix.polyOfCoeff c = P :=
    congrArg Subtype.val ((Matrix.polyOfCoeffLinearEquiv (R := k) (γ + 1)).apply_symm_apply
      ⟨P, hdegLT⟩)
  refine ⟨Sum.elim a.1 c, a.2, ?_, ?_⟩
  · simpa [hc] using hPdeg
  · simpa [hc] using congrArg Subtype.val ha

end AmbientAndIncidence

/-! ### 2. Multiplicity Strata and Derivative Polynomial System -/

section MultiplicityStrata

/-- Block-indexing equivalence `((i : Fin n) × Fin (ℓ i)) ≃ Fin m` for `∑ i, ℓ i = m`. -/
def stratumBlockEquiv {n m : ℕ} {ℓ : Fin n → ℕ} (hℓ : ∑ i : Fin n, ℓ i = m) :
    ((i : Fin n) × Fin (ℓ i)) ≃ Fin m :=
  finSigmaFinEquiv.trans (finCongr hℓ)

theorem stratumBlockEquiv_def {n m : ℕ} {ℓ : Fin n → ℕ} (hℓ : ∑ i : Fin n, ℓ i = m) :
    stratumBlockEquiv hℓ = finSigmaFinEquiv.trans (finCongr hℓ) := rfl

theorem stratumBlockEquiv_apply {n m : ℕ} {ℓ : Fin n → ℕ} (hℓ : ∑ i : Fin n, ℓ i = m)
    (p : (i : Fin n) × Fin (ℓ i)) :
    stratumBlockEquiv hℓ p = finCongr hℓ (finSigmaFinEquiv p) := rfl

/-- Admissible block-length and derivative-multiplicity pattern `(ℓ, s)` with positive block sizes
summing to `m` and per-block multiplicity sums equal to `γ`. -/
def IsBlockMultiplicity (n m γ : ℕ) (ℓ : Fin n → ℕ) (s : Fin m → ℕ) : Prop :=
  (∀ i : Fin n, 0 < ℓ i) ∧
    ∃ hℓ : ∑ i : Fin n, ℓ i = m,
      ∀ i : Fin n, ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) = γ

theorem isBlockMultiplicity_def (n m γ : ℕ) (ℓ : Fin n → ℕ) (s : Fin m → ℕ) :
    IsBlockMultiplicity n m γ ℓ s =
      ((∀ i : Fin n, 0 < ℓ i) ∧
        ∃ hℓ : ∑ i : Fin n, ℓ i = m,
          ∀ i : Fin n, ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) = γ) := rfl

theorem isBlockMultiplicity_iff {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ} :
    IsBlockMultiplicity n m γ ℓ s ↔
      (∀ i : Fin n, 0 < ℓ i) ∧
        ∃ hℓ : ∑ i : Fin n, ℓ i = m,
          ∀ i : Fin n, ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) = γ := Iff.rfl

/-- Positivity `0 < ℓ i` of each block length under `IsBlockMultiplicity n m γ ℓ s`. -/
theorem IsBlockMultiplicity.pos {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) (i : Fin n) : 0 < ℓ i := h.1 i

/-- Total block-length identity `∑ i : Fin n, ℓ i = m` under `IsBlockMultiplicity n m γ ℓ s`. -/
theorem IsBlockMultiplicity.sum_block_eq {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) : ∑ i : Fin n, ℓ i = m := h.2.choose

/-- Per-block multiplicity identity `∑ u : Fin (ℓ i), (s (stratumBlockEquiv _ ⟨i, u⟩) + 1) = γ`
under `IsBlockMultiplicity n m γ ℓ s`. -/
theorem IsBlockMultiplicity.sum_mult_eq {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) (i : Fin n) :
    ∑ u : Fin (ℓ i), (s (stratumBlockEquiv h.sum_block_eq ⟨i, u⟩) + 1) = γ :=
  h.2.choose_spec i

/-- Under `IsBlockMultiplicity n m γ ℓ s`, the total number of equations `∑ j, (s j + 1)` is
`n * γ`. -/
theorem IsBlockMultiplicity.sum_add_one_eq {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) :
    ∑ j : Fin m, (s j + 1) = n * γ := by
  rw [← (stratumBlockEquiv h.sum_block_eq).sum_comp (fun j ↦ s j + 1), Fintype.sum_sigma]
  simp [h.sum_mult_eq]

/-- Under `IsBlockMultiplicity n m γ ℓ s`, `m ≤ n * γ` and `∑ j, s j = n * γ - m`. -/
theorem IsBlockMultiplicity.sum_eq {n m γ : ℕ} {ℓ : Fin n → ℕ} {s : Fin m → ℕ}
    (h : IsBlockMultiplicity n m γ ℓ s) :
    m ≤ n * γ ∧ ∑ j : Fin m, s j = n * γ - m := by
  have h1 := h.sum_add_one_eq
  have h2 : ∑ j : Fin m, (s j + 1) = (∑ j : Fin m, s j) + m := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  omega

/-- For fixed `(n, m, γ)`, there are only finitely many admissible `(ℓ, s)` patterns satisfying
`IsBlockMultiplicity n m γ ℓ s`. -/
instance instFiniteBlockMultiplicity (n m γ : ℕ) :
    Finite {p : (Fin n → ℕ) × (Fin m → ℕ) // IsBlockMultiplicity n m γ p.1 p.2} := by
  refine Finite.of_injective
    (fun p : {p : (Fin n → ℕ) × (Fin m → ℕ) // IsBlockMultiplicity n m γ p.1 p.2} ↦
      (fun i : Fin n ↦ (⟨p.1.1 i, by
          have hℓ := p.2.sum_block_eq
          have hle : p.1.1 i ≤ ∑ i' : Fin n, p.1.1 i' :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega⟩ : Fin (m + 1)),
       fun j : Fin m ↦ (⟨p.1.2 j, by
          have hℓ := p.2.sum_block_eq
          rcases hsym : (stratumBlockEquiv hℓ).symm j with ⟨i, u⟩
          have hj : stratumBlockEquiv hℓ ⟨i, u⟩ = j := by
            rw [← hsym, Equiv.apply_symm_apply]
          have hle : p.1.2 (stratumBlockEquiv hℓ ⟨i, u⟩) + 1 ≤
              ∑ u' : Fin (p.1.1 i), (p.1.2 (stratumBlockEquiv hℓ ⟨i, u'⟩) + 1) :=
            Finset.single_le_sum
              (f := fun u' : Fin (p.1.1 i) ↦ p.1.2 (stratumBlockEquiv hℓ ⟨i, u'⟩) + 1)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
          rw [hj, p.2.sum_mult_eq i] at hle
          omega⟩ : Fin (γ + 1))))
    fun p₁ p₂ heq ↦ ?_
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  apply Subtype.ext
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · exact congrArg Fin.val (congrFun h1 i)
  · exact congrArg Fin.val (congrFun h2 j)

/-- Universal multivariate polynomial in `(a_0, …, a_{m - 1}, c_0, …, c_γ)` representing the
`u`-th iterated formal derivative $P^{(u)}(a_j)$ of $P(X) = \sum_{d = 0}^\gamma c_d X^d$ at
$a_j$. -/
noncomputable def derivTermPoly {k : Type*} [CommSemiring k] (m γ : ℕ)
    (j : Fin m) (u : ℕ) : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k :=
  ∑ d : Fin (γ + 1),
    MvPolynomial.C (Nat.descFactorial d.1 u : k) *
      MvPolynomial.X (Sum.inr d) * MvPolynomial.X (Sum.inl j) ^ (d.1 - u)

theorem derivTermPoly_def {k : Type*} [CommSemiring k] (m γ : ℕ) (j : Fin m) (u : ℕ) :
    (derivTermPoly m γ j u : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k) =
      ∑ d : Fin (γ + 1),
        MvPolynomial.C (Nat.descFactorial d.1 u : k) *
          MvPolynomial.X (Sum.inr d) * MvPolynomial.X (Sum.inl j) ^ (d.1 - u) := rfl

/-- Evaluating `derivTermPoly m γ j u` at `z = (a, c)` computes
`((Polynomial.derivative^[u]) (Matrix.polyOfCoeff c)).eval (a j)`. -/
@[simp, grind =]
theorem eval_derivTermPoly {k : Type*} [CommSemiring k] (m γ : ℕ)
    (j : Fin m) (u : ℕ) (z : (Fin m ⊕ Fin (γ + 1)) → k) :
    MvPolynomial.eval z (derivTermPoly m γ j u) =
      ((Polynomial.derivative^[u]) (Matrix.polyOfCoeff (z ∘ Sum.inr))).eval (z (Sum.inl j)) := by
  rw [derivTermPoly_def, map_sum, Matrix.polyOfCoeff_def, Polynomial.iterate_derivative_sum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Polynomial.iterate_derivative_C_mul, Polynomial.iterate_derivative_X_pow_eq_C_mul]
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Function.comp_apply]
  ring

private theorem pderiv_X_pow_eq {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (v w : σ) (d : ℕ) :
    MvPolynomial.pderiv v (MvPolynomial.X w ^ d : MvPolynomial σ R) =
      if v = w then MvPolynomial.C (d : R) * MvPolynomial.X w ^ (d - 1) else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X]
    by_cases hvw : v = w
    · subst hvw
      simp only [ite_true, Pi.single_eq_same, mul_one, Nat.add_sub_cancel]
      rcases d with _ | d
      · simp
      · rw [Nat.add_sub_cancel, pow_succ, map_natCast, map_natCast]
        push_cast
        ring
    · have hwv : w ≠ v := Ne.symm hvw
      simp [hvw, hwv]

/-- Partial derivative of `derivTermPoly m γ j u` with respect to a polynomial-coefficient
variable `Sum.inr d₀`. -/
@[simp]
theorem pderiv_inr_derivTermPoly {k : Type*} [CommSemiring k] (m γ : ℕ)
    (j : Fin m) (u : ℕ) (d₀ : Fin (γ + 1)) :
    MvPolynomial.pderiv (Sum.inr d₀) (derivTermPoly m γ j u : MvPolynomial _ k) =
      MvPolynomial.C (Nat.descFactorial d₀.1 u : k) *
        MvPolynomial.X (Sum.inl j) ^ (d₀.1 - u) := by
  classical
  rw [derivTermPoly_def, map_sum, Finset.sum_eq_single d₀]
  · rw [MvPolynomial.pderiv_mul, pderiv_X_pow_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X]
    simp
  · intro d _ hd
    rw [MvPolynomial.pderiv_mul, pderiv_X_pow_eq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X]
    simp [hd]
  · exact fun h ↦ (h (Finset.mem_univ d₀)).elim

/-- Partial derivative of `derivTermPoly m γ j u` with respect to a node coordinate variable
`Sum.inl j'`. -/
@[simp]
theorem pderiv_inl_derivTermPoly {k : Type*} [CommSemiring k] (m γ : ℕ)
    (j j' : Fin m) (u : ℕ) :
    MvPolynomial.pderiv (Sum.inl j') (derivTermPoly m γ j u : MvPolynomial _ k) =
      if j' = j then derivTermPoly m γ j (u + 1) else 0 := by
  classical
  by_cases hjj : j' = j
  · subst hjj
    simp only [ite_true]
    rw [derivTermPoly_def, derivTermPoly_def, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, Pi.single_eq_of_ne Sum.inr_ne_inl, pderiv_X_pow_eq]
    simp only [zero_mul, zero_add, mul_zero, ite_true, Nat.sub_sub]
    have hdesc : (Nat.descFactorial d.1 (u + 1) : k) =
        (Nat.descFactorial d.1 u : k) * ((d.1 - u : ℕ) : k) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
    rw [hdesc, map_mul]
    ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjj, derivTermPoly_def, map_sum, Finset.sum_eq_zero]
    intro d _
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
      MvPolynomial.pderiv_X, pderiv_X_pow_eq]
    simp [hjj]

/-- Defining polynomial system for the incidence stratum $\mathcal{U}_{\vec{\ell}\vec{s}}$
associated with target values `b : Fin n → k` and block-multiplicity pattern `h`. -/
noncomputable def incidStratumPoly {k : Type*} [CommRing k] {n m γ : ℕ} (b : Fin n → k)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    (p : (j : Fin m) × Fin (s j + 1)) : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k :=
  derivTermPoly m γ p.1 p.2.1 -
    if p.2.1 = 0 then MvPolynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1) else 0

theorem incidStratumPoly_def {k : Type*} [CommRing k] {n m γ : ℕ} (b : Fin n → k)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    incidStratumPoly b h = fun p ↦
      derivTermPoly m γ p.1 p.2.1 -
        if p.2.1 = 0 then MvPolynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1)
        else 0 := rfl

theorem incidStratumPoly_apply {k : Type*} [CommRing k] {n m γ : ℕ} (b : Fin n → k)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    (p : (j : Fin m) × Fin (s j + 1)) :
    incidStratumPoly b h p =
      derivTermPoly m γ p.1 p.2.1 -
        if p.2.1 = 0 then MvPolynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1)
        else 0 := rfl

/-- The incidence stratum $\mathcal{U}_{\vec{\ell}\vec{s}} \subseteq D(f_m) \times k^{\gamma + 1}$
cut out inside `IncidAmbientSet k m γ` by `incidStratumPoly b h`. -/
noncomputable def IncidStratum {k : Type*} [Field k] {n m γ : ℕ} (b : Fin n → k)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
  MvPolynomial.zeroLocus k (Ideal.span (Set.range (incidStratumPoly b h))) ∩ IncidAmbientSet k m γ

theorem incidStratum_def {k : Type*} [Field k] {n m γ : ℕ} (b : Fin n → k)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    IncidStratum b h =
      MvPolynomial.zeroLocus k (Ideal.span (Set.range (incidStratumPoly b h))) ∩
        IncidAmbientSet k m γ := rfl

@[simp, grind =]
theorem mem_incidStratum_iff {k : Type*} [Field k] {n m γ : ℕ} {b : Fin n → k}
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {h : IsBlockMultiplicity n m γ ℓ s}
    {z : (Fin m ⊕ Fin (γ + 1)) → k} :
    z ∈ IncidStratum b h ↔
      (∀ p : (j : Fin m) × Fin (s j + 1), MvPolynomial.eval z (incidStratumPoly b h p) = 0) ∧
        z ∈ IncidAmbientSet k m γ := by
  rw [incidStratum_def, Set.mem_inter_iff, ← Ideal.affineZeroLocus_eq_zeroLocus,
    Ideal.mem_affineZeroLocus_span_range_iff]

/-- Vanishing of `incidStratumPoly b h p` at `z = (a, c)` is equivalent to vanishing of the
`p.2.1`-th derivative of `Matrix.polyOfCoeff c - C (b i_j)` at `a p.1`. -/
theorem eval_incidStratumPoly_eq_zero_iff {k : Type*} [Field k] {n m γ : ℕ}
    {b : Fin n → k} {ℓ : Fin n → ℕ} {s : Fin m → ℕ} {h : IsBlockMultiplicity n m γ ℓ s}
    {z : (Fin m ⊕ Fin (γ + 1)) → k} (p : (j : Fin m) × Fin (s j + 1)) :
    MvPolynomial.eval z (incidStratumPoly b h p) = 0 ↔
      ((Polynomial.derivative^[p.2.1])
        (Matrix.polyOfCoeff (z ∘ Sum.inr) -
          Polynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1))).eval
          (z (Sum.inl p.1)) = 0 := by
  rw [incidStratumPoly_apply, map_sub, eval_derivTermPoly]
  rcases eq_or_ne p.2.1 0 with h0 | hpos
  · simp [h0, sub_eq_zero]
  · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hiter :
        (Polynomial.derivative^[u + 1])
          (Matrix.polyOfCoeff (z ∘ Sum.inr) -
            Polynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1)) =
          (Polynomial.derivative^[u + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr)) := by
      rw [Function.iterate_succ_apply, Polynomial.derivative_sub, Polynomial.derivative_C,
        sub_zero, ← Function.iterate_succ_apply]
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hpos, map_zero, sub_zero, hu, hiter]

private theorem block_prod_eq_of_mem_incidStratum {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    {z : (Fin m ⊕ Fin (γ + 1)) → k} (hz : z ∈ IncidStratum b h) :
    let hℓ := h.sum_block_eq
    let a := z ∘ Sum.inl
    let P := Matrix.polyOfCoeff (z ∘ Sum.inr)
    1 ≤ γ ∧ P.natDegree = γ ∧
      (∀ i : Fin n, ∃ μ : k, μ ≠ 0 ∧
        P - Polynomial.C (b i) =
          Polynomial.C μ *
            ∏ u : Fin (ℓ i),
              (Polynomial.X - Polynomial.C (a (stratumBlockEquiv hℓ ⟨i, u⟩))) ^
                (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1)) ∧
      (∀ j : Fin m, ((Polynomial.derivative^[s j + 1]) P).eval (a j) ≠ 0) := by
  obtain ⟨hz_eq, hz_amb⟩ := mem_incidStratum_iff.mp hz
  have ha_inj : Function.Injective (z ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hz_amb
  set hℓ := h.sum_block_eq
  have hsum_i : ∀ i : Fin n, ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) = γ :=
    h.sum_mult_eq
  set a := z ∘ Sum.inl
  set P := Matrix.polyOfCoeff (z ∘ Sum.inr)
  have hev_j : ∀ (i : Fin n) (u : Fin (ℓ i)),
      P.eval (a (stratumBlockEquiv hℓ ⟨i, u⟩)) = b i := by
    intro i u
    let j := stratumBlockEquiv hℓ ⟨i, u⟩
    have hj := (eval_incidStratumPoly_eq_zero_iff ⟨j, ⟨0, Nat.zero_lt_succ _⟩⟩).mp
      (hz_eq ⟨j, ⟨0, Nat.zero_lt_succ _⟩⟩)
    have hsym : (stratumBlockEquiv hℓ).symm j = ⟨i, u⟩ := Equiv.symm_apply_apply _ _
    rw [hsym] at hj
    exact sub_eq_zero.mp (by simpa [a, P, j] using hj)
  have hsub_ne : ∀ i : Fin n, P - Polynomial.C (b i) ≠ 0 := by
    intro i h0
    let i' : Fin n := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hii' : i' ≠ i := by
      intro heq
      have hval : (i' : ℕ) = i.1 := congrArg Fin.val heq
      by_cases hi0 : i.1 = 0
      · simp [i', hi0] at hval
      · simp [i', hi0] at hval; exact hi0 hval.symm
    have hu' : Fin (ℓ i') := ⟨0, h.pos i'⟩
    have hev := hev_j i' hu'
    have hPeval : P.eval (a (stratumBlockEquiv hℓ ⟨i', hu'⟩)) = b i := by
      have := congrArg (Polynomial.eval (a (stratumBlockEquiv hℓ ⟨i', hu'⟩))) h0
      simpa [sub_eq_zero] using this
    exact hii' (hb (hev.symm.trans hPeval))
  let Q : ∀ i : Fin n, Polynomial k := fun i ↦
    ∏ u : Fin (ℓ i),
      (Polynomial.X - Polynomial.C (a (stratumBlockEquiv hℓ ⟨i, u⟩))) ^
        (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1)
  have hQ_monic : ∀ i : Fin n, (Q i).Monic := fun i ↦
    Polynomial.monic_prod_of_monic _ _ fun u _ ↦ (Polynomial.monic_X_sub_C _).pow _
  have hQ_deg : ∀ i : Fin n, (Q i).natDegree = γ := fun i ↦ by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    calc ∑ u : Fin (ℓ i),
          ((Polynomial.X - Polynomial.C (a (stratumBlockEquiv hℓ ⟨i, u⟩))) ^
            (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1)).natDegree
        = ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      _ = γ := hsum_i i
  have hQ_dvd : ∀ i : Fin n, Q i ∣ (P - Polynomial.C (b i)) := by
    intro i
    refine Fintype.prod_dvd_of_coprime ?_ fun u ↦ ?_
    · intro u₁ u₂ hne
      change IsCoprime _ _
      have hinj_u : a (stratumBlockEquiv hℓ ⟨i, u₁⟩) ≠ a (stratumBlockEquiv hℓ ⟨i, u₂⟩) :=
        fun hv ↦ hne
          (eq_of_heq (Sigma.mk.inj_iff.mp ((stratumBlockEquiv hℓ).injective (ha_inj hv))).2)
      exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hinj_u).pow
    · let j := stratumBlockEquiv hℓ ⟨i, u⟩
      have hsym : ((stratumBlockEquiv hℓ).symm j).1 = i := by
        rw [Equiv.symm_apply_apply]
      rw [← Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
      intro v
      have hv := (eval_incidStratumPoly_eq_zero_iff ⟨j, v⟩).mp (hz_eq ⟨j, v⟩)
      rwa [hsym] at hv
  have hP_deg_le : P.natDegree ≤ γ := by
    by_cases hP0 : P = 0
    · simp [hP0]
    · have hlt := Polynomial.mem_degreeLT.mp (Matrix.polyOfCoeff_mem_degreeLT (z ∘ Sum.inr))
      rw [Polynomial.degree_eq_natDegree hP0] at hlt
      exact Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt)
  have hγ_le_deg : γ ≤ P.natDegree := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hd := Polynomial.natDegree_le_of_dvd (hQ_dvd i₀) (hsub_ne i₀)
    rwa [hQ_deg i₀, Polynomial.natDegree_sub_C] at hd
  have hP_deg : P.natDegree = γ := le_antisymm hP_deg_le hγ_le_deg
  have hγ1 : 1 ≤ γ := by
    by_contra! h0
    have hdeg0 : P.natDegree = 0 := by omega
    obtain ⟨c₀, hc₀⟩ := Polynomial.natDegree_eq_zero.mp hdeg0
    have he0 := hev_j ⟨0, by omega⟩ ⟨0, h.pos ⟨0, by omega⟩⟩
    have he1 := hev_j ⟨1, hn⟩ ⟨0, h.pos ⟨1, hn⟩⟩
    rw [← hc₀, Polynomial.eval_C] at he0 he1
    exact absurd (hb (he0.symm.trans he1)) (by simp [Fin.ext_iff])
  have hfac : ∀ i : Fin n, ∃ μ : k, μ ≠ 0 ∧ P - Polynomial.C (b i) = Polynomial.C μ * Q i := by
    intro i
    obtain ⟨R, hR⟩ := hQ_dvd i
    have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hsub_ne i)
    have hdeg_add : (P - Polynomial.C (b i)).natDegree = (Q i).natDegree + R.natDegree := by
      rw [hR, Polynomial.natDegree_mul (hQ_monic i).ne_zero hR_ne]
    rw [Polynomial.natDegree_sub_C, hP_deg, hQ_deg i] at hdeg_add
    have hR0 : R.natDegree = 0 := by omega
    obtain ⟨μ, rfl⟩ := Polynomial.natDegree_eq_zero.mp hR0
    have hμ0 : μ ≠ 0 := fun h0 ↦ hR_ne (by simp [h0])
    exact ⟨μ, hμ0, by rw [hR, mul_comm]⟩
  have htop_ne : ∀ j : Fin m, ((Polynomial.derivative^[s j + 1]) P).eval (a j) ≠ 0 := by
    intro j hzero
    rcases hsym : (stratumBlockEquiv hℓ).symm j with ⟨i, u₀⟩
    have hj_eq : stratumBlockEquiv hℓ ⟨i, u₀⟩ = j := by rw [← hsym, Equiv.apply_symm_apply]
    have hdvd_top : (Polynomial.X - Polynomial.C (a j)) ^ (s j + 2) ∣
        (P - Polynomial.C (b i)) := by
      rw [← Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
      intro v
      by_cases hv : v.1 < s j + 1
      · have heq := (eval_incidStratumPoly_eq_zero_iff ⟨j, ⟨v.1, hv⟩⟩).mp (hz_eq ⟨j, ⟨v.1, hv⟩⟩)
        rwa [hsym] at heq
      · have hv_eq : v.1 = s j + 1 := by omega
        rw [hv_eq, Function.iterate_succ_apply, Polynomial.derivative_sub,
          Polynomial.derivative_C, sub_zero, ← Function.iterate_succ_apply]
        exact hzero
    let e_u : Fin (ℓ i) → Polynomial k := fun u ↦
      if u = u₀ then (Polynomial.X - Polynomial.C (a j)) ^ (s j + 2)
      else (Polynomial.X - Polynomial.C (a (stratumBlockEquiv hℓ ⟨i, u⟩))) ^
        (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1)
    have he_monic : ∀ u : Fin (ℓ i), (e_u u).Monic := fun u ↦ by
      dsimp [e_u]; split_ifs <;> exact (Polynomial.monic_X_sub_C _).pow _
    have he_dvd : (∏ u : Fin (ℓ i), e_u u) ∣ (P - Polynomial.C (b i)) := by
      refine Fintype.prod_dvd_of_coprime ?_ fun u ↦ ?_
      · intro u₁ u₂ hne
        have hinj_u : a (stratumBlockEquiv hℓ ⟨i, u₁⟩) ≠ a (stratumBlockEquiv hℓ ⟨i, u₂⟩) :=
          fun hv ↦ hne
            (eq_of_heq (Sigma.mk.inj_iff.mp ((stratumBlockEquiv hℓ).injective (ha_inj hv))).2)
        dsimp [Function.onFun, e_u]
        split_ifs with h1 h2 h2
        · exact absurd (h1.trans h2.symm) hne
        · subst h1; rw [← hj_eq]
          exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hinj_u).pow
        · subst h2; rw [← hj_eq]
          exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hinj_u).pow
        · exact (Polynomial.pairwise_coprime_X_sub_C Function.injective_id hinj_u).pow
      · dsimp [e_u]
        split_ifs with hu
        · exact hdvd_top
        · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ u)).trans (hQ_dvd i)
    have hdeg_gt : (∏ u : Fin (ℓ i), e_u u).natDegree = γ + 1 := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun u _ ↦ he_monic u]
      have hterm : ∀ u : Fin (ℓ i), (e_u u).natDegree =
          (s (stratumBlockEquiv hℓ ⟨i, u⟩) + 1) + (if u = u₀ then 1 else 0) := by
        intro u; dsimp [e_u]; split_ifs with hu
        · subst hu; rw [hj_eq, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, add_zero]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_add_distrib, hsum_i i]
      simp
    have hd := Polynomial.natDegree_le_of_dvd he_dvd (hsub_ne i)
    rw [hdeg_gt, Polynomial.natDegree_sub_C, hP_deg] at hd
    omega
  exact ⟨hγ1, hP_deg, hfac, htop_ne⟩

/-- Every incidence stratum `IncidStratum b h` (for `2 ≤ n` and `b` injective) is contained in
`IncidVariety k m γ (Set.range b)`, automatically forcing exact polynomial degree `γ`. -/
theorem incidStratum_subset_incidVariety {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    IncidStratum b h ⊆ IncidVariety k m γ (Set.range b) := by
  intro z hz
  obtain ⟨_, hP_deg, hfac, _⟩ := block_prod_eq_of_mem_incidStratum hn hb h hz
  refine ⟨hz.2, hP_deg, ?_⟩
  ext x
  simp only [Set.mem_range, Set.mem_preimage]
  constructor
  · rintro ⟨j, rfl⟩
    rcases hsym : (stratumBlockEquiv h.sum_block_eq).symm j with ⟨i, u⟩
    have hj : stratumBlockEquiv h.sum_block_eq ⟨i, u⟩ = j := by
      rw [← hsym, Equiv.apply_symm_apply]
    refine ⟨i, ?_⟩
    obtain ⟨μ, _, hPi⟩ := hfac i
    have hev := congrArg (Polynomial.eval ((z ∘ Sum.inl) j)) hPi
    rw [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ u), mul_zero] at hev
    · exact (sub_eq_zero.mp hev).symm
    · rw [hj, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        sub_self, zero_pow (Nat.succ_ne_zero _)]
  · rintro ⟨i, hi⟩
    obtain ⟨μ, hμ0, hPi⟩ := hfac i
    have hev := congrArg (Polynomial.eval x) hPi
    rw [Polynomial.eval_sub, Polynomial.eval_C, ← hi, sub_self, Polynomial.eval_mul,
      Polynomial.eval_C, eq_comm, mul_eq_zero] at hev
    have hprod0 := hev.resolve_left hμ0
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hprod0
    obtain ⟨u, _, hu0⟩ := hprod0
    rw [Polynomial.eval_pow, pow_eq_zero_iff (Nat.succ_ne_zero _), Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu0
    exact ⟨stratumBlockEquiv h.sum_block_eq ⟨i, u⟩, hu0.symm⟩

end MultiplicityStrata

/-! ### 3. Stratum Decomposition, Closedness, and Constructibility -/

section StratumDecomposition

/-- Action of `σ : Equiv.Perm (Fin m)` on `(Fin m ⊕ Fin (γ + 1)) → k` permuting the first `m`
coordinates (`(a, c) ↦ (a ∘ σ.symm, c)`). -/
def permIncidPoint {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : (Fin m ⊕ Fin (γ + 1)) → k) : (Fin m ⊕ Fin (γ + 1)) → k :=
  z ∘ Equiv.sumCongr σ.symm (Equiv.refl (Fin (γ + 1)))

theorem permIncidPoint_def {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m)) :
    (permIncidPoint σ : ((Fin m ⊕ Fin (γ + 1)) → k) → ((Fin m ⊕ Fin (γ + 1)) → k)) =
      fun z ↦ z ∘ Equiv.sumCongr σ.symm (Equiv.refl (Fin (γ + 1))) := rfl

@[simp, grind =]
theorem permIncidPoint_apply_inl {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : (Fin m ⊕ Fin (γ + 1)) → k) (j : Fin m) :
    permIncidPoint σ z (Sum.inl j) = z (Sum.inl (σ.symm j)) := rfl

@[simp, grind =]
theorem permIncidPoint_apply_inr {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : (Fin m ⊕ Fin (γ + 1)) → k) (d : Fin (γ + 1)) :
    permIncidPoint σ z (Sum.inr d) = z (Sum.inr d) := rfl

@[simp, grind =]
theorem permIncidPoint_symm_apply {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : (Fin m ⊕ Fin (γ + 1)) → k) :
    permIncidPoint σ.symm (permIncidPoint σ z) = z := by
  ext u; cases u <;> simp

@[simp, grind =]
theorem permIncidPoint_apply_symm {k : Type*} {m γ : ℕ} (σ : Equiv.Perm (Fin m))
    (z : (Fin m ⊕ Fin (γ + 1)) → k) :
    permIncidPoint σ (permIncidPoint σ.symm z) = z := by
  ext u; cases u <;> simp

/-- `permIncidPoint σ` is continuous for the affine Zariski topology on
`(Fin m ⊕ Fin (γ + 1)) → k`. -/
theorem continuous_permIncidPoint {k : Type*} [Field k] {m γ : ℕ} (σ : Equiv.Perm (Fin m)) :
    @Continuous ((Fin m ⊕ Fin (γ + 1)) → k) ((Fin m ⊕ Fin (γ + 1)) → k)
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))) (permIncidPoint σ) :=
  continuous_precomp_affineZariski _

/-- Coordinate-permutation homeomorphism of `(Fin m ⊕ Fin (γ + 1)) → k` in the affine Zariski
topology induced by `σ : Equiv.Perm (Fin m)`. -/
def permIncidHomeomorph {k : Type*} [Field k] {m γ : ℕ} (σ : Equiv.Perm (Fin m)) :
    @Homeomorph ((Fin m ⊕ Fin (γ + 1)) → k) ((Fin m ⊕ Fin (γ + 1)) → k)
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))) :=
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  { toFun := permIncidPoint σ
    invFun := permIncidPoint σ.symm
    left_inv := permIncidPoint_symm_apply σ
    right_inv := permIncidPoint_apply_symm σ
    continuous_toFun := continuous_permIncidPoint σ
    continuous_invFun := continuous_permIncidPoint σ.symm }

@[simp]
theorem coe_permIncidHomeomorph {k : Type*} [Field k] {m γ : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((permIncidHomeomorph σ :
        @Homeomorph ((Fin m ⊕ Fin (γ + 1)) → k) ((Fin m ⊕ Fin (γ + 1)) → k)
          (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))
          (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))) :
      ((Fin m ⊕ Fin (γ + 1)) → k) → ((Fin m ⊕ Fin (γ + 1)) → k)) = permIncidPoint σ := rfl

/-- Finite stratum decomposition expressing `IncidVariety k m γ (Set.range b)` as the union of
coordinate permutations of all multiplicity strata `IncidStratum b p.2`. -/
theorem incidVariety_eq_iUnion_strata {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) {b : Fin n → k} (hb : Function.Injective b) :
    IncidVariety k m γ (Set.range b) =
      ⋃ (σ : Equiv.Perm (Fin m))
        (p : {p : (Fin n → ℕ) × (Fin m → ℕ) // IsBlockMultiplicity n m γ p.1 p.2}),
        permIncidPoint σ '' IncidStratum b p.2 := by
  classical
  refine Subset.antisymm (fun z hz ↦ ?_) (Set.iUnion₂_subset fun σ p ↦ ?_)
  · obtain ⟨hz_amb, hP_deg, hrange⟩ := mem_incidVariety_iff.mp hz
    set a := z ∘ Sum.inl
    set P := Matrix.polyOfCoeff (z ∘ Sum.inr)
    have ha_inj : Function.Injective a := DistinctTupleSet.mem_iff_injective.mp hz_amb
    have hA : Set.range a ∈ FinSubsetSet k m :=
      ⟨Set.finite_range a, by rw [Set.ncard_range_of_injective ha_inj, Nat.card_fin]⟩
    have hB : Set.range b ∈ FinSubsetSet k n :=
      ⟨Set.finite_range b, by rw [Set.ncard_range_of_injective hb, Nat.card_fin]⟩
    obtain ⟨_, hhi⟩ := natDegree_bounds_of_preimage_finSubsetSet hn hnm hA hB hrange
    have hP_deg_ne : P.natDegree ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hhi; omega
    let F : Fin n → Finset (Fin m) :=
      fun i ↦ Finset.univ.filter (fun j : Fin m ↦ P.eval (a j) = b i)
    have hF_pos : ∀ i : Fin n, 0 < (F i).card := by
      intro i
      obtain ⟨x, hx⟩ := surjective_eval_of_natDegree_ne_zero hP_deg_ne (b i)
      have hx_mem : x ∈ Set.range a := by rw [hrange]; exact ⟨i, hx.symm⟩
      obtain ⟨j, rfl⟩ := hx_mem
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩⟩
    let ℓ : Fin n → ℕ := fun i ↦ (F i).card
    have hF_disj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint F :=
      fun i₁ _ i₂ _ hne ↦ Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne <| hb <|
        (Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2
    have hF_biU : Finset.univ.biUnion F = Finset.univ := by
      ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, F, iff_true]
      have hj : a j ∈ P.eval ⁻¹' Set.range b := hrange ▸ Set.mem_range_self j
      obtain ⟨i, hi⟩ := hj
      exact ⟨i, hi.symm⟩
    have hℓ_sum : ∑ i : Fin n, ℓ i = m := by
      dsimp only [ℓ]
      rw [← Finset.card_biUnion hF_disj, hF_biU, Finset.card_fin]
    let φ : ((i : Fin n) × Fin (ℓ i)) → Fin m := fun q ↦ ((F q.1).equivFin.symm q.2).1
    have hφ_inj : Function.Injective φ := by
      intro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ heq
      have hm₁ : φ ⟨i₁, u₁⟩ ∈ F i₁ := ((F i₁).equivFin.symm u₁).2
      have hm₂ : φ ⟨i₁, u₁⟩ ∈ F i₂ := heq.symm ▸ ((F i₂).equivFin.symm u₂).2
      have hi : i₁ = i₂ := by
        by_contra hne
        exact Finset.disjoint_left.mp (hF_disj (Finset.mem_coe.mpr (Finset.mem_univ _))
          (Finset.mem_coe.mpr (Finset.mem_univ _)) hne) hm₁ hm₂
      subst hi
      exact Sigma.ext rfl (heq_of_eq ((F i₁).equivFin.symm.injective (Subtype.ext heq)))
    let eφ : ((i : Fin n) × Fin (ℓ i)) ≃ Fin m :=
      Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
        ⟨hφ_inj, by rw [Fintype.card_sigma, Fintype.card_fin]; simpa using hℓ_sum⟩)
    let σ : Equiv.Perm (Fin m) := (stratumBlockEquiv hℓ_sum).symm.trans eφ
    let w : (Fin m ⊕ Fin (γ + 1)) → k := permIncidPoint σ.symm z
    have hw_inl : w ∘ Sum.inl = a ∘ σ := by ext j; simp [w, a]
    have hw_inr : w ∘ Sum.inr = z ∘ Sum.inr := rfl
    have hev_block : ∀ (i : Fin n) (u : Fin (ℓ i)),
        P.eval ((w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩)) = b i := by
      intro i u
      have hσ_app : σ (stratumBlockEquiv hℓ_sum ⟨i, u⟩) = ((F i).equivFin.symm u).1 := by
        simp [σ, eφ, φ]
      have hmem : ((F i).equivFin.symm u).1 ∈ F i := ((F i).equivFin.symm u).2
      rw [hw_inl, Function.comp_apply, hσ_app]
      exact (Finset.mem_filter.mp hmem).2
    let s : Fin m → ℕ := fun j ↦
      (P - Polynomial.C (b ((stratumBlockEquiv hℓ_sum).symm j).1)).rootMultiplicity
        ((w ∘ Sum.inl) j) - 1
    have hmult_block : ∀ i : Fin n,
        ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ_sum ⟨i, u⟩) + 1) = γ := by
      intro i
      have hsub_ne : P - Polynomial.C (b i) ≠ 0 := fun h0 ↦
        hP_deg_ne (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
      have hroots_eq : (P - Polynomial.C (b i)).roots.toFinset =
          Finset.univ.image
            (fun u : Fin (ℓ i) ↦ (w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩)) := by
        ext x
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero, Finset.mem_image]
        constructor
        · intro hx
          have hx_mem : x ∈ Set.range a := by rw [hrange]; exact ⟨i, hx.symm⟩
          obtain ⟨j, rfl⟩ := hx_mem
          have hjF : j ∈ F i := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩
          refine ⟨(F i).equivFin ⟨j, hjF⟩, Finset.mem_univ _, ?_⟩
          rw [hw_inl, Function.comp_apply]
          simp [σ, eφ, φ]
        · rintro ⟨u, _, rfl⟩
          exact hev_block i u
      have hinj_img : Function.Injective
          (fun u : Fin (ℓ i) ↦ (w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩)) := by
        intro u₁ u₂ hu
        rw [hw_inl] at hu
        have h1 := (stratumBlockEquiv hℓ_sum).injective (σ.injective (ha_inj hu))
        exact eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have hterm : ∀ u : Fin (ℓ i),
          s (stratumBlockEquiv hℓ_sum ⟨i, u⟩) + 1 =
            Multiset.count ((w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩))
              (P - Polynomial.C (b i)).roots := by
        intro u
        have hsym :
            ((stratumBlockEquiv hℓ_sum).symm (stratumBlockEquiv hℓ_sum ⟨i, u⟩)).1 = i := by
          rw [Equiv.symm_apply_apply]
        have hroot : (P - Polynomial.C (b i)).IsRoot
            ((w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩)) := by
          rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hev_block i u,
            sub_self]
        have hpos : 1 ≤ (P - Polynomial.C (b i)).rootMultiplicity
            ((w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩)) :=
          Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hsub_ne).mpr hroot)
        dsimp only [s]
        rw [hsym, Nat.sub_add_cancel hpos, Polynomial.count_roots]
      calc ∑ u : Fin (ℓ i), (s (stratumBlockEquiv hℓ_sum ⟨i, u⟩) + 1)
          = ∑ u : Fin (ℓ i),
              Multiset.count ((w ∘ Sum.inl) (stratumBlockEquiv hℓ_sum ⟨i, u⟩))
                (P - Polynomial.C (b i)).roots := Finset.sum_congr rfl fun u _ ↦ hterm u
        _ = ∑ x ∈ (P - Polynomial.C (b i)).roots.toFinset,
              Multiset.count x (P - Polynomial.C (b i)).roots := by
            rw [hroots_eq, Finset.sum_image fun u₁ _ u₂ _ h ↦ hinj_img h]
        _ = (P - Polynomial.C (b i)).roots.card := Multiset.toFinset_sum_count_eq _
        _ = (P - Polynomial.C (b i)).natDegree := IsAlgClosed.card_roots_eq_natDegree
        _ = γ := by rw [Polynomial.natDegree_sub_C, hP_deg]
    have hbm : IsBlockMultiplicity n m γ ℓ s := ⟨hF_pos, hℓ_sum, hmult_block⟩
    refine Set.mem_iUnion₂.mpr ⟨σ, ⟨(ℓ, s), hbm⟩, w, ?_, permIncidPoint_apply_symm σ z⟩
    rw [mem_incidStratum_iff]
    refine ⟨fun q ↦ ?_, DistinctTupleSet.mem_iff_injective.mpr ?_⟩
    · rw [eval_incidStratumPoly_eq_zero_iff, hw_inr]
      have hℓ_eq : hbm.sum_block_eq = hℓ_sum := Subsingleton.elim _ _
      rw [hℓ_eq]
      rcases hsym : (stratumBlockEquiv hℓ_sum).symm q.1 with ⟨i, u⟩
      have hq1 : stratumBlockEquiv hℓ_sum ⟨i, u⟩ = q.1 := by
        rw [← hsym, Equiv.apply_symm_apply]
      have hsub_ne : P - Polynomial.C (b i) ≠ 0 := fun h0 ↦
        hP_deg_ne (by simpa [Polynomial.natDegree_sub_C] using congrArg Polynomial.natDegree h0)
      have hroot : (P - Polynomial.C (b i)).IsRoot ((w ∘ Sum.inl) q.1) := by
        rw [← hq1, Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C,
          hev_block i u, sub_self]
      have hpos : 1 ≤ (P - Polynomial.C (b i)).rootMultiplicity ((w ∘ Sum.inl) q.1) :=
        Nat.succ_le_of_lt ((Polynomial.rootMultiplicity_pos hsub_ne).mpr hroot)
      have hs_eq : s q.1 + 1 =
          (P - Polynomial.C (b i)).rootMultiplicity ((w ∘ Sum.inl) q.1) := by
        dsimp only [s]; rw [hsym, Nat.sub_add_cancel hpos]
      have hdvd : (Polynomial.X - Polynomial.C ((w ∘ Sum.inl) q.1)) ^ (s q.1 + 1) ∣
          (P - Polynomial.C (b i)) := by
        rw [hs_eq]; exact Polynomial.pow_rootMultiplicity_dvd _ _
      exact (Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd
        (P - Polynomial.C (b i)) ((w ∘ Sum.inl) q.1) (s q.1)).mpr hdvd q.2
    · rw [hw_inl]; exact ha_inj.comp σ.injective
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw_amb, hP_deg, hrange⟩ :=
      mem_incidVariety_iff.mp (incidStratum_subset_incidVariety hn hb p.2 hw)
    have ha_inj : Function.Injective (w ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hw_amb
    have hperm_inl : permIncidPoint σ w ∘ Sum.inl = (w ∘ Sum.inl) ∘ σ.symm := rfl
    have hperm_inr : permIncidPoint σ w ∘ Sum.inr = w ∘ Sum.inr := rfl
    refine ⟨DistinctTupleSet.mem_iff_injective.mpr (ha_inj.comp σ.symm.injective), ?_, ?_⟩
    · rwa [hperm_inr]
    · rw [hperm_inl, hperm_inr, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, hrange]

private theorem isClosed_preimage_permIncidPoint_incidStratum {k : Type*} [Field k]
    {n m γ : ℕ} (b : Fin n → k) (σ : Equiv.Perm (Fin m))
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s) :
    @IsClosed {z // z ∈ IncidAmbientSet k m γ}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))))
      ((Subtype.val : {z // z ∈ IncidAmbientSet k m γ} → _) ⁻¹'
        (permIncidPoint σ '' IncidStratum b h)) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  let W : Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
    permIncidPoint σ.symm ⁻¹'
      MvPolynomial.zeroLocus k (Ideal.span (Set.range (incidStratumPoly b h)))
  have hW_closed : IsClosed W :=
    (isClosed_affineZariski_zeroLocus _).preimage (continuous_permIncidPoint σ.symm)
  have hpre : (Subtype.val : {z // z ∈ IncidAmbientSet k m γ} → _) ⁻¹'
      (permIncidPoint σ '' IncidStratum b h) = Subtype.val ⁻¹' W := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage, W]
    refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hzW ↦ ?_⟩
    · rw [← heq, permIncidPoint_symm_apply]; exact hw.1
    · refine ⟨permIncidPoint σ.symm z, ⟨hzW, ?_⟩, permIncidPoint_apply_symm σ z⟩
      exact DistinctTupleSet.mem_iff_injective.mpr
        ((DistinctTupleSet.mem_iff_injective.mp hz).comp σ.injective)
  rw [hpre]
  exact hW_closed.preimage continuous_subtype_val

/-- `IncidVariety k m γ B` is closed in the subspace Zariski topology of
`IncidAmbientSet k m γ`. -/
theorem isClosed_incidVariety {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    @IsClosed {z // z ∈ IncidAmbientSet k m γ}
      (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))))
      ((Subtype.val : {z // z ∈ IncidAmbientSet k m γ} → _) ⁻¹' IncidVariety k m γ B) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  obtain ⟨b, hb_eq⟩ := thetaMap_surjective k n ⟨B, hB⟩
  have hB_range : B = Set.range b.1 := (congrArg Subtype.val hb_eq).symm
  rw [hB_range, incidVariety_eq_iUnion_strata hn hnm b.injective, Set.preimage_iUnion₂]
  exact isClosed_iUnion_of_finite fun σ ↦ isClosed_iUnion_of_finite fun p ↦
    isClosed_preimage_permIncidPoint_incidStratum b.1 σ p.2

/-- `IncidVariety k m γ B` is locally closed in the affine Zariski topology on
`(Fin m ⊕ Fin (γ + 1)) → k`. -/
theorem isLocallyClosed_incidVariety {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    @IsLocallyClosed ((Fin m ⊕ Fin (γ + 1)) → k)
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))) (IncidVariety k m γ B) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  have hcl := isClosed_incidVariety (γ := γ) hn hnm hB
  obtain ⟨Z, hZ_closed, hZ_eq⟩ := isClosed_induced_iff.mp hcl
  refine ⟨IncidAmbientSet k m γ, Z, isOpen_affineZariski_incidAmbientSet k m γ, hZ_closed, ?_⟩
  ext z
  constructor
  · intro hz
    have hz_amb : z ∈ IncidAmbientSet k m γ := incidVariety_subset_incidAmbientSet hz
    have hz_pre : (⟨z, hz_amb⟩ : {w // w ∈ IncidAmbientSet k m γ}) ∈ Subtype.val ⁻¹' Z :=
      hZ_eq ▸ hz
    exact ⟨hz_amb, hz_pre⟩
  · rintro ⟨hz_amb, hzZ⟩
    have hz_pre : (⟨z, hz_amb⟩ : {w // w ∈ IncidAmbientSet k m γ}) ∈ Subtype.val ⁻¹' Z := hzZ
    rwa [hZ_eq] at hz_pre

/-- `IncidVariety k m γ B` is Zariski-constructible in `(Fin m ⊕ Fin (γ + 1)) → k`. -/
theorem isConstructible_incidVariety {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    @Topology.IsConstructible ((Fin m ⊕ Fin (γ + 1)) → k)
      (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))) (IncidVariety k m γ B) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  obtain ⟨U, Z, hU, hZ, hEq⟩ := isLocallyClosed_incidVariety (γ := γ) hn hnm hB
  rw [hEq]
  exact (isConstructible_affineZariski_of_isOpen hU).inter
    (isConstructible_affineZariski_of_isClosed hZ)

end StratumDecomposition

/-! ### 4. Jacobian Smoothness and Zariski Krull Dimension -/

section JacobianAndDimension

/-- Entry of `TauCeti.jacobiMatrixAt (incidStratumPoly b h) z` in a node-coordinate column
`Sum.inl j'`. -/
theorem jacobiMatrixAt_incidStratumPoly_inl {k : Type*} [Field k] {n m γ : ℕ}
    (b : Fin n → k) {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    (z : (Fin m ⊕ Fin (γ + 1)) → k) (p : (j : Fin m) × Fin (s j + 1)) (j' : Fin m) :
    TauCeti.jacobiMatrixAt (incidStratumPoly b h) z p (Sum.inl j') =
      if j' = p.1 then
        ((Polynomial.derivative^[p.2.1 + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr))).eval
          (z (Sum.inl p.1))
      else 0 := by
  rw [TauCeti.jacobiMatrixAt_apply, incidStratumPoly_apply, map_sub, pderiv_inl_derivTermPoly]
  have hconst : MvPolynomial.pderiv (Sum.inl j')
      (if p.2.1 = 0 then MvPolynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1)
       else (0 : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k)) = 0 := by
    split_ifs <;> simp
  rw [hconst, sub_zero]
  split_ifs
  · exact eval_derivTermPoly m γ p.1 (p.2.1 + 1) z
  · simp

/-- Entry of `TauCeti.jacobiMatrixAt (incidStratumPoly b h) z` in a coefficient column
`Sum.inr d`. -/
theorem jacobiMatrixAt_incidStratumPoly_inr {k : Type*} [Field k] {n m γ : ℕ}
    (b : Fin n → k) {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    (z : (Fin m ⊕ Fin (γ + 1)) → k) (p : (j : Fin m) × Fin (s j + 1)) (d : Fin (γ + 1)) :
    TauCeti.jacobiMatrixAt (incidStratumPoly b h) z p (Sum.inr d) =
      Matrix.confluentVandermondeBlock (γ + 1) s (z ∘ Sum.inl) p d := by
  rw [TauCeti.jacobiMatrixAt_apply, incidStratumPoly_apply, map_sub, pderiv_inr_derivTermPoly]
  have hconst : MvPolynomial.pderiv (Sum.inr d)
      (if p.2.1 = 0 then MvPolynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm p.1).1)
       else (0 : MvPolynomial (Fin m ⊕ Fin (γ + 1)) k)) = 0 := by
    split_ifs <;> simp
  rw [hconst, sub_zero, Matrix.confluentVandermondeBlock_apply_eq_descFactorial]
  simp [Function.comp_apply]

private theorem sum_s_le_pred_of_mem_incidStratum {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    {z : (Fin m ⊕ Fin (γ + 1)) → k} (hz : z ∈ IncidStratum b h) :
    ∑ j : Fin m, s j ≤ γ - 1 := by
  obtain ⟨hγ1, hP_deg, _, _⟩ := block_prod_eq_of_mem_incidStratum hn hb h hz
  obtain ⟨hz_eq, hz_amb⟩ := mem_incidStratum_iff.mp hz
  have ha_inj : Function.Injective (z ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hz_amb
  set P := Matrix.polyOfCoeff (z ∘ Sum.inr)
  obtain ⟨hP'_ne, hP'_deg⟩ := natDegree_derivative_eq_sub_one (by rw [hP_deg]; exact hγ1)
  have hdvd : (∏ j : Fin m, (Polynomial.X - Polynomial.C (z (Sum.inl j))) ^ s j) ∣
      P.derivative := by
    refine Fintype.prod_dvd_of_coprime ?_ fun j ↦ ?_
    · intro j₁ j₂ hne
      change IsCoprime _ _
      exact (Polynomial.pairwise_coprime_X_sub_C ha_inj hne).pow
    · rcases eq_or_ne (s j) 0 with hs0 | hs_pos
      · rw [hs0, pow_zero]; exact one_dvd _
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos
        rw [ht, ← Matrix.forall_eval_iterate_derivative_eq_zero_iff_pow_dvd]
        intro u
        have hv := (eval_incidStratumPoly_eq_zero_iff ⟨j, ⟨u.1 + 1, by omega⟩⟩).mp
          (hz_eq ⟨j, ⟨u.1 + 1, by omega⟩⟩)
        have hiter : (Polynomial.derivative^[u.1 + 1])
            (P - Polynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm j).1)) =
            (Polynomial.derivative^[u.1]) P.derivative := by
          rw [Function.iterate_succ_apply, Polynomial.derivative_sub, Polynomial.derivative_C,
            sub_zero]
        rwa [hiter] at hv
  have hprod_deg :
      (∏ j : Fin m, (Polynomial.X - Polynomial.C (z (Sum.inl j))) ^ s j).natDegree =
        ∑ j : Fin m, s j := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C _).pow _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  have hd := Polynomial.natDegree_le_of_dvd hdvd hP'_ne
  rwa [hprod_deg, hP'_deg, hP_deg] at hd

private noncomputable def posNodeEquiv {m : ℕ} (s : Fin m → ℕ) :
    Fin (Fintype.card {j : Fin m // 0 < s j}) ≃ {j : Fin m // 0 < s j} :=
  (Fintype.equivFin {j : Fin m // 0 < s j}).symm

private noncomputable def lowerRowEquiv {m : ℕ} (s : Fin m → ℕ) :
    ((q : Fin (Fintype.card {j : Fin m // 0 < s j})) ×
      Fin ((s (posNodeEquiv s q).1 - 1) + 1)) ≃
      {p : (j : Fin m) × Fin (s j + 1) // p.2.1 < s p.1} where
  toFun := fun ⟨q, u⟩ ↦
    ⟨⟨(posNodeEquiv s q).1, ⟨u.1, by have := u.2; have := (posNodeEquiv s q).2; omega⟩⟩,
     by dsimp only; have := u.2; have := (posNodeEquiv s q).2; omega⟩
  invFun := fun ⟨⟨j, u⟩, hu⟩ ↦
    ⟨(posNodeEquiv s).symm ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩,
     ⟨u.1, by
        have hsym : posNodeEquiv s ((posNodeEquiv s).symm
            ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩) =
            ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩ :=
          (posNodeEquiv s).apply_symm_apply _
        have hj : (posNodeEquiv s ((posNodeEquiv s).symm
            ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩)).1 = j :=
          congrArg Subtype.val hsym
        rw [hj, Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hu)]
        exact hu⟩⟩
  left_inv := fun ⟨q, u⟩ ↦ by
    dsimp only
    refine Sigma.ext (by simp) ((Fin.heq_ext_iff ?_).mpr rfl)
    simp
  right_inv := fun ⟨⟨j, u⟩, hu⟩ ↦ by
    apply Subtype.ext
    dsimp only
    have hj : (posNodeEquiv s ((posNodeEquiv s).symm
        ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩)).1 = j :=
      congrArg Subtype.val
        ((posNodeEquiv s).apply_symm_apply ⟨j, Nat.lt_of_le_of_lt (Nat.zero_le _) hu⟩)
    exact Sigma.ext hj ((Fin.heq_ext_iff (by simp)).mpr rfl)

@[simp]
private theorem lowerRowEquiv_apply_val {m : ℕ} (s : Fin m → ℕ)
    (q : Fin (Fintype.card {j : Fin m // 0 < s j}))
    (u : Fin ((s (posNodeEquiv s q).1 - 1) + 1)) :
    (lowerRowEquiv s ⟨q, u⟩).1 =
      ⟨(posNodeEquiv s q).1, ⟨u.1, by have := u.2; have := (posNodeEquiv s q).2; omega⟩⟩ := rfl

private theorem sum_posNode_eq_sum {m : ℕ} (s : Fin m → ℕ) :
    ∑ q : Fin (Fintype.card {j : Fin m // 0 < s j}),
      ((s (posNodeEquiv s q).1 - 1) + 1) =
      ∑ j : Fin m, s j := by
  classical
  have h1 : ∀ q : Fin (Fintype.card {j : Fin m // 0 < s j}),
      (s (posNodeEquiv s q).1 - 1) + 1 = s (posNodeEquiv s q).1 :=
    fun q ↦ Nat.sub_add_cancel (posNodeEquiv s q).2
  rw [Finset.sum_congr rfl fun q _ ↦ h1 q,
    (posNodeEquiv s).sum_comp (fun j : {j : Fin m // 0 < s j} ↦ s j.1)]
  have hsub : ∑ i : {j : Fin m // 0 < s j}, s i.1 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ 0 < s j), s j := by
    refine Finset.sum_bij (fun i _ ↦ i.1) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩
    · intro i₁ _ i₂ _ h; exact Subtype.ext h
    · intro j hj; exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hsub, Finset.sum_filter_of_ne fun j _ hj ↦ Nat.pos_of_ne_zero hj]

/-- At every point `z ∈ IncidStratum b h` (with `2 ≤ n` and `b` injective), the submatrix of
`TauCeti.jacobiMatrixAt (incidStratumPoly b h) z` obtained by erasing the `m` top-order rows
`(j, s_j)` and the first `m` columns has full row rank `∑ j : Fin m, s j`. -/
theorem rank_erasedJacobian_incidStratum {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    {z : (Fin m ⊕ Fin (γ + 1)) → k} (hz : z ∈ IncidStratum b h) :
    ((TauCeti.jacobiMatrixAt (incidStratumPoly b h) z).submatrix
      (Subtype.val : {p : (j : Fin m) × Fin (s j + 1) // p.2.1 < s p.1} → _) Sum.inr).rank =
      ∑ j : Fin m, s j := by
  have ha_inj : Function.Injective (z ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hz.2
  let s' : Fin (Fintype.card {j : Fin m // 0 < s j}) → ℕ := fun q ↦ s (posNodeEquiv s q).1 - 1
  let a' : Fin (Fintype.card {j : Fin m // 0 < s j}) → k :=
    fun q ↦ z (Sum.inl (posNodeEquiv s q).1)
  have ha'_inj : Function.Injective a' :=
    ha_inj.comp (Subtype.val_injective.comp (posNodeEquiv s).injective)
  have hs'_sum : ∑ q, (s' q + 1) = ∑ j : Fin m, s j := sum_posNode_eq_sum s
  have hs'_le : ∑ q, (s' q + 1) ≤ γ + 1 := by
    have hle := sum_s_le_pred_of_mem_incidStratum hn hb h hz
    omega
  let M := (TauCeti.jacobiMatrixAt (incidStratumPoly b h) z).submatrix
    (Subtype.val : {p : (j : Fin m) × Fin (s j + 1) // p.2.1 < s p.1} → _) Sum.inr
  have hsub : M.submatrix (lowerRowEquiv s) (Equiv.refl (Fin (γ + 1))) =
      (enrichedVandermonde γ s' a').submatrix (Matrix.confluentRowEquiv s')
        (Equiv.refl (Fin (γ + 1))) := by
    ext ⟨q, u⟩ d
    simp only [M, Matrix.submatrix_apply, Equiv.refl_apply, lowerRowEquiv_apply_val,
      jacobiMatrixAt_incidStratumPoly_inr, enrichedVandermonde_def,
      Matrix.confluentVandermondeFin_apply,
      Matrix.confluentVandermondeBlock_apply_eq_descFactorial, a', Function.comp_apply]
  calc M.rank
      = (M.submatrix (lowerRowEquiv s) (Equiv.refl (Fin (γ + 1)))).rank :=
        (Matrix.rank_submatrix M (lowerRowEquiv s) (Equiv.refl _)).symm
    _ = ((enrichedVandermonde γ s' a').submatrix (Matrix.confluentRowEquiv s')
          (Equiv.refl (Fin (γ + 1)))).rank := by rw [hsub]
    _ = (enrichedVandermonde γ s' a').rank :=
        Matrix.rank_submatrix _ (Matrix.confluentRowEquiv s') (Equiv.refl _)
    _ = ∑ q, (s' q + 1) := rank_enrichedVandermonde ha'_inj hs'_le
    _ = ∑ j : Fin m, s j := hs'_sum

/-- At every point `z ∈ IncidStratum b h` (with `2 ≤ n` and `b` injective), `incidStratumPoly b h`
is Jacobian-smooth (`MvPolynomial.IsJacobianSmoothAt`). -/
theorem isJacobianSmoothAt_incidStratum {k : Type*} [Field k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    {z : (Fin m ⊕ Fin (γ + 1)) → k} (hz : z ∈ IncidStratum b h) :
    MvPolynomial.IsJacobianSmoothAt (incidStratumPoly b h) z := by
  obtain ⟨_, _, _, htop_ne⟩ := block_prod_eq_of_mem_incidStratum hn hb h hz
  obtain ⟨hz_eq, hz_amb⟩ := mem_incidStratum_iff.mp hz
  have ha_inj : Function.Injective (z ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hz_amb
  rw [MvPolynomial.isJacobianSmoothAt_iff_mulVec_surjective]
  refine ⟨TauCeti.mem_affineZeroLocus.mpr hz_eq, fun y ↦ ?_⟩
  let s' : Fin (Fintype.card {j : Fin m // 0 < s j}) → ℕ := fun q ↦ s (posNodeEquiv s q).1 - 1
  let a' : Fin (Fintype.card {j : Fin m // 0 < s j}) → k :=
    fun q ↦ z (Sum.inl (posNodeEquiv s q).1)
  have ha'_inj : Function.Injective a' :=
    ha_inj.comp (Subtype.val_injective.comp (posNodeEquiv s).injective)
  have hs'_sum : ∑ q, (s' q + 1) = ∑ j : Fin m, s j := sum_posNode_eq_sum s
  have hs'_le : ∑ q, (s' q + 1) ≤ γ + 1 := by
    have hle := sum_s_le_pred_of_mem_incidStratum hn hb h hz
    omega
  obtain ⟨wc, hwc⟩ := Matrix.mulVec_surjective_confluentVandermondeBlock ha'_inj hs'_le
    (fun r ↦ y (lowerRowEquiv s r).1)
  let J := TauCeti.jacobiMatrixAt (incidStratumPoly b h) z
  let α : Fin m → k := fun j ↦
    ((Polynomial.derivative^[s j + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr))).eval (z (Sum.inl j))
  let wa : Fin m → k := fun j ↦
    (y ⟨j, Fin.last (s j)⟩ - ∑ d : Fin (γ + 1), J ⟨j, Fin.last (s j)⟩ (Sum.inr d) * wc d) / α j
  refine ⟨Sum.elim wa wc, ?_⟩
  ext ⟨j, u⟩
  change ∑ x : Fin m ⊕ Fin (γ + 1), J ⟨j, u⟩ x * Sum.elim wa wc x = y ⟨j, u⟩
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp u.2) with hu_lt | hu_eq
  · have hinl0 : ∑ j' : Fin m, J ⟨j, u⟩ (Sum.inl j') * wa j' = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      dsimp only [J]
      rw [jacobiMatrixAt_incidStratumPoly_inl]
      split_ifs with hjj
      · have hv := (eval_incidStratumPoly_eq_zero_iff ⟨j, ⟨u.1 + 1, by omega⟩⟩).mp
          (hz_eq ⟨j, ⟨u.1 + 1, by omega⟩⟩)
        have hiter : (Polynomial.derivative^[u.1 + 1])
            (Matrix.polyOfCoeff (z ∘ Sum.inr) -
              Polynomial.C (b ((stratumBlockEquiv h.sum_block_eq).symm j).1)) =
            (Polynomial.derivative^[u.1 + 1]) (Matrix.polyOfCoeff (z ∘ Sum.inr)) := by
          rw [Function.iterate_succ_apply, Polynomial.derivative_sub, Polynomial.derivative_C,
            sub_zero, ← Function.iterate_succ_apply]
        rw [hiter] at hv
        dsimp only at hv ⊢
        rw [hv, zero_mul]
      · simp
    rw [hinl0, zero_add]
    let r := (lowerRowEquiv s).symm ⟨⟨j, u⟩, hu_lt⟩
    have hr : (lowerRowEquiv s r).1 = ⟨j, u⟩ :=
      congrArg Subtype.val ((lowerRowEquiv s).apply_symm_apply ⟨⟨j, u⟩, hu_lt⟩)
    have hwc_r := congrFun hwc r
    rw [hr] at hwc_r
    rw [← hwc_r]
    rcases r with ⟨q, v⟩
    have hqv : (lowerRowEquiv s ⟨q, v⟩).1 = ⟨j, u⟩ := hr
    have hj_eq : (posNodeEquiv s q).1 = j := congrArg Sigma.fst hqv
    have hv_eq : v.1 = u.1 := congrArg (fun p : (j : Fin m) × Fin (s j + 1) ↦ p.2.1) hqv
    change ∑ d : Fin (γ + 1), J ⟨j, u⟩ (Sum.inr d) * wc d =
      ∑ d : Fin (γ + 1), Matrix.confluentVandermondeBlock (γ + 1) s' a' ⟨q, v⟩ d * wc d
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    dsimp only [J]
    rw [jacobiMatrixAt_incidStratumPoly_inr,
      Matrix.confluentVandermondeBlock_apply_eq_descFactorial,
      Matrix.confluentVandermondeBlock_apply_eq_descFactorial]
    simp [a', hj_eq, hv_eq, Function.comp_apply]
  · have hu_last : u = Fin.last (s j) := Fin.ext hu_eq
    subst hu_last
    rw [Finset.sum_eq_single j]
    · have hJ_last : J ⟨j, Fin.last (s j)⟩ (Sum.inl j) = α j := by
        dsimp only [J, α]
        rw [jacobiMatrixAt_incidStratumPoly_inl]
        simp
      rw [hJ_last]
      have hα_ne : α j ≠ 0 := htop_ne j
      dsimp only [wa]
      rw [mul_div_cancel₀ _ hα_ne, sub_add_cancel]
    · intro j' _ hne
      have hJ_ne : J ⟨j, Fin.last (s j)⟩ (Sum.inl j') = 0 := by
        dsimp only [J]
        rw [jacobiMatrixAt_incidStratumPoly_inl]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
      rw [hJ_ne, zero_mul]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Over an algebraically closed field `k` of characteristic zero, every nonempty stratum
`IncidStratum b h` (with `2 ≤ n` and `b` injective) has Zariski Krull dimension
`γ + 1 - (n * γ - m)`. -/
theorem topologicalKrullDim_incidStratum {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) {b : Fin n → k} (hb : Function.Injective b)
    {ℓ : Fin n → ℕ} {s : Fin m → ℕ} (h : IsBlockMultiplicity n m γ ℓ s)
    (hne : (IncidStratum b h).Nonempty) :
    @topologicalKrullDim {z // z ∈ IncidStratum b h}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))) =
      ((γ + 1 - (n * γ - m) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  have hbasic : IncidStratum b h =
      MvPolynomial.zeroLocus k (Ideal.span (Set.range (incidStratumPoly b h))) ∩
        {z : (Fin m ⊕ Fin (γ + 1)) → k |
          MvPolynomial.aeval z
            (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin (γ + 1))
              (MvPolynomial.diffProdPoly m k)) ≠ 0} := by
    rw [incidStratum_def, incidAmbientSet_eq_basicOpen]
  have hdim := topologicalKrullDim_zeroLocus_inter_basicOpen_eq_of_jacobianSmooth
    (incidStratumPoly b h)
    (MvPolynomial.rename (Sum.inl : Fin m → Fin m ⊕ Fin (γ + 1)) (MvPolynomial.diffProdPoly m k))
    (hbasic ▸ hne) (fun z hz ↦ isJacobianSmoothAt_incidStratum hn hb h (hbasic.symm ▸ hz))
  rw [(Homeomorph.setCongr hbasic).isHomeomorph.topologicalKrullDim_eq, hdim]
  congr 1
  have hcard_dom : Fintype.card (Fin m ⊕ Fin (γ + 1)) = m + (γ + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hcard_cod : Fintype.card ((j : Fin m) × Fin (s j + 1)) = n * γ := by
    rw [Fintype.card_sigma]
    simpa [Fintype.card_fin] using h.sum_add_one_eq
  have hm_le : m ≤ n * γ := h.sum_eq.1
  rw [hcard_dom, hcard_cod]
  omega

/-- Over an algebraically closed field `k` of characteristic zero, whenever `2 ≤ n`, `n < m`,
`γ * (n - 1) + 1 ≤ m`, `m ≤ γ * n`, and `B ∈ FinSubsetSet k n`, the incidence variety
`IncidVariety k m γ B` has Zariski Krull dimension `γ + 1 - (n * γ - m)`. -/
theorem topologicalKrullDim_incidVariety {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {n m γ : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hlo : γ * (n - 1) + 1 ≤ m) (hhi : m ≤ γ * n)
    {B : Set k} (hB : B ∈ FinSubsetSet k n) :
    @topologicalKrullDim {z // z ∈ IncidVariety k m γ B}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin m ⊕ Fin (γ + 1)))) =
      ((γ + 1 - (n * γ - m) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((Fin m ⊕ Fin (γ + 1)) → k) :=
    affineZariskiTopology k (Fin m ⊕ Fin (γ + 1))
  obtain ⟨b, hb_eq⟩ := thetaMap_surjective k n ⟨B, hB⟩
  have hB_range : B = Set.range b.1 := (congrArg Subtype.val hb_eq).symm
  let Amb := {z : (Fin m ⊕ Fin (γ + 1)) → k // z ∈ IncidAmbientSet k m γ}
  let Idx := Equiv.Perm (Fin m) ×
    {p : (Fin n → ℕ) × (Fin m → ℕ) // IsBlockMultiplicity n m γ p.1 p.2}
  let S : Idx → Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
    fun idx ↦ permIncidPoint idx.1 '' IncidStratum b.1 idx.2.2
  let Z : Idx → Set Amb := fun idx ↦ (Subtype.val : Amb → _) ⁻¹' S idx
  have hS_sub : ∀ idx : Idx, S idx ⊆ IncidAmbientSet k m γ := by
    rintro idx _ ⟨w, hw, rfl⟩
    have hinj : Function.Injective (w ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hw.2
    exact DistinctTupleSet.mem_iff_injective.mpr (hinj.comp idx.1.symm.injective)
  have hZ_closed : ∀ idx : Idx, IsClosed (Z idx) := fun idx ↦
    isClosed_preimage_permIncidPoint_incidStratum b.1 idx.1 idx.2.2
  have hU_eq : IncidVariety k m γ B = ⋃ idx : Idx, S idx := by
    rw [hB_range, incidVariety_eq_iUnion_strata hn hnm b.injective]
    ext z; simp [Idx, S]
  have hhomeo_sub : ∀ {T : Set ((Fin m ⊕ Fin (γ + 1)) → k)} (hT : T ⊆ IncidAmbientSet k m γ),
      topologicalKrullDim {y : Amb // y ∈ (Subtype.val : Amb → _) ⁻¹' T} =
        topologicalKrullDim {z // z ∈ T} := by
    intro T hT
    rw [Topology.IsEmbedding.subtypeVal.topologicalKrullDim_preimage T, Subtype.range_val,
      (Homeomorph.setCongr (Set.inter_eq_left.mpr hT)).isHomeomorph.topologicalKrullDim_eq]
  have hiun : topologicalKrullDim {z // z ∈ IncidVariety k m γ B} =
      ⨆ idx : Idx, topologicalKrullDim {z // z ∈ S idx} := by
    rw [← hhomeo_sub incidVariety_subset_incidAmbientSet]
    have hpre_iun : (Subtype.val : Amb → _) ⁻¹' IncidVariety k m γ B = ⋃ idx : Idx, Z idx := by
      rw [hU_eq, Set.preimage_iUnion]
    rw [(Homeomorph.setCongr hpre_iun).isHomeomorph.topologicalKrullDim_eq,
      topologicalKrullDim_iUnion_of_isClosed hZ_closed]
    exact iSup_congr fun idx ↦ hhomeo_sub (hS_sub idx)
  have hdim_idx : ∀ idx : Idx, (S idx).Nonempty →
      topologicalKrullDim {z // z ∈ S idx} =
        ((γ + 1 - (n * γ - m) : ℕ) : WithBot ℕ∞) := by
    intro idx hSne
    have hStr_ne : (IncidStratum b.1 idx.2.2).Nonempty := by
      obtain ⟨_, w, hw, rfl⟩ := hSne; exact ⟨w, hw⟩
    have hhom := (permIncidHomeomorph idx.1).image (IncidStratum b.1 idx.2.2)
    have himg : (permIncidHomeomorph idx.1 : _ → _) '' IncidStratum b.1 idx.2.2 = S idx := by
      rw [coe_permIncidHomeomorph]
    rw [← himg, ← hhom.isHomeomorph.topologicalKrullDim_eq]
    exact topologicalKrullDim_incidStratum hn b.injective idx.2.2 hStr_ne
  rw [hiun]
  refine le_antisymm (iSup_le fun idx ↦ ?_) ?_
  · by_cases hSne : (S idx).Nonempty
    · exact (hdim_idx idx hSne).le
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      have _ : IsEmpty (IrreducibleCloseds {z // z ∈ S idx}) :=
        ⟨fun C ↦ by obtain ⟨⟨x, hx⟩, _⟩ := C.isIrreducible.nonempty; rw [hSne] at hx; exact hx⟩
      rw [topologicalKrullDim, Order.krullDim_eq_bot]
      exact bot_le
  · obtain ⟨z₀, hz₀⟩ := incidVariety_nonempty hn hnm hlo hhi hB
    rw [hU_eq, Set.mem_iUnion] at hz₀
    obtain ⟨idx₀, hidx₀⟩ := hz₀
    exact le_iSup_of_le idx₀ (hdim_idx idx₀ ⟨z₀, hidx₀⟩).ge

end JacobianAndDimension

/-! ### 5. Unrestricted Degree Locus and Dimension Discrepancy -/

section UnrestrictedDiscrepancy

/-- Unrestricted incidence locus of pairs `(a, c) ∈ D(f_m) × k^{γ + 1}` satisfying
`Set.range a = (Matrix.polyOfCoeff c).eval ⁻¹' B` without requiring `c_γ ≠ 0`
(`natDegree = γ`). -/
def IncidVarietyUnrestricted (k : Type*) [Field k] (m γ : ℕ) (B : Set k) :
    Set ((Fin m ⊕ Fin (γ + 1)) → k) :=
  {z | z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
    Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B}

theorem incidVarietyUnrestricted_def (k : Type*) [Field k] (m γ : ℕ) (B : Set k) :
    IncidVarietyUnrestricted k m γ B =
      {z | z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
        Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B} := rfl

@[simp, grind =]
theorem mem_incidVarietyUnrestricted_iff {k : Type*} [Field k] {m γ : ℕ} {B : Set k}
    {z : (Fin m ⊕ Fin (γ + 1)) → k} :
    z ∈ IncidVarietyUnrestricted k m γ B ↔
      z ∘ Sum.inl ∈ DistinctTupleSet k m ∧
        Set.range (z ∘ Sum.inl) = (Matrix.polyOfCoeff (z ∘ Sum.inr)).eval ⁻¹' B := Iff.rfl

/-- For `(n, m, γ) = (2, 4, 3)` and `B = {0, 1}`, omitting `c_3 ≠ 0` (`natDegree = 3`) includes
embedded degree-`2` reductions from `IncidVariety k 4 2 {0, 1}` of dimension `3`, so
`IncidVarietyUnrestricted k 4 3 {0, 1}` has Zariski Krull dimension `3` rather than
`3 + 1 - (2 * 3 - 4) = 2`. -/
theorem erratum_incidVariety_unrestricted_dim (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    @topologicalKrullDim {z // z ∈ IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin 4 ⊕ Fin (3 + 1)))) = 3 ∧
      @topologicalKrullDim {z // z ∈ IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k)}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology k (Fin 4 ⊕ Fin (3 + 1)))) ≠
        ((3 + 1 - (2 * 3 - 4) : ℕ) : WithBot ℕ∞) := by
  let _ : TopologicalSpace ((Fin 4 ⊕ Fin 3) → k) := affineZariskiTopology k (Fin 4 ⊕ Fin 3)
  let _ : TopologicalSpace ((Fin 4 ⊕ Fin 4) → k) := affineZariskiTopology k (Fin 4 ⊕ Fin 4)
  have hB : ({0, 1} : Set k) ∈ FinSubsetSet k 2 :=
    ⟨(Set.finite_singleton 1).insert 0, Set.ncard_pair zero_ne_one⟩
  let embPoly : (Fin 4 ⊕ Fin 4) → MvPolynomial (Fin 4 ⊕ Fin 3) k := fun u ↦
    match u with
    | Sum.inl j => MvPolynomial.X (Sum.inl j)
    | Sum.inr d => if hd : d.1 < 3 then MvPolynomial.X (Sum.inr ⟨d.1, hd⟩) else 0
  let emb : ((Fin 4 ⊕ Fin 3) → k) → ((Fin 4 ⊕ Fin 4) → k) :=
    fun w u ↦ MvPolynomial.aeval w (embPoly u)
  let proj : ((Fin 4 ⊕ Fin 4) → k) → ((Fin 4 ⊕ Fin 3) → k) :=
    fun z u ↦ z (Sum.map id Fin.castSucc u)
  have hleft : proj ∘ emb = id := by
    ext w u
    cases u with
    | inl j => simp [proj, emb, embPoly]
    | inr d => simp [proj, emb, embPoly, d.2]
  have hemb_cont : Continuous emb := continuous_polynomialMap_affineZariski embPoly
  have hproj_cont : Continuous proj := continuous_precomp_affineZariski _
  have hemb_ind : Topology.IsInducing emb :=
    Topology.IsInducing.of_comp hemb_cont hproj_cont (by rw [hleft]; exact Topology.IsInducing.id)
  have hemb_emb : Topology.IsEmbedding emb :=
    ⟨hemb_ind, Function.LeftInverse.injective (congrFun hleft)⟩
  have hpoly_emb : ∀ w : (Fin 4 ⊕ Fin 3) → k,
      Matrix.polyOfCoeff (emb w ∘ Sum.inr) = Matrix.polyOfCoeff (w ∘ Sum.inr) := by
    intro w
    rw [Matrix.polyOfCoeff_def, Matrix.polyOfCoeff_def, Fin.sum_univ_castSucc]
    have hlast : emb w (Sum.inr (Fin.last 3)) = 0 := by simp [emb, embPoly]
    rw [Function.comp_apply, hlast, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    simp [emb, embPoly, d.2]
  have himg_sub : emb '' IncidVariety k 4 2 ({0, 1} : Set k) ⊆
      IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k) := by
    rintro _ ⟨w, hw, rfl⟩
    have hinl : emb w ∘ Sum.inl = w ∘ Sum.inl := by ext j; simp [emb, embPoly]
    exact ⟨hinl ▸ hw.1, by rw [hinl, hpoly_emb]; exact hw.2.2⟩
  have hunion : IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k) =
      IncidVariety k 4 3 ({0, 1} : Set k) ∪ emb '' IncidVariety k 4 2 ({0, 1} : Set k) := by
    refine Subset.antisymm (fun z hz ↦ ?_)
      (Set.union_subset (fun z hz ↦ ⟨hz.1, hz.2.2⟩) himg_sub)
    have hinj : Function.Injective (z ∘ Sum.inl) := DistinctTupleSet.mem_iff_injective.mp hz.1
    have hA : Set.range (z ∘ Sum.inl) ∈ FinSubsetSet k 4 :=
      ⟨Set.finite_range _, by rw [Set.ncard_range_of_injective hinj, Nat.card_fin]⟩
    obtain ⟨hlo, hhi⟩ := natDegree_bounds_of_preimage_finSubsetSet (by decide : 2 ≤ 2)
      (by decide : 2 < 4) hA hB hz.2
    set γ₀ := (Matrix.polyOfCoeff (z ∘ Sum.inr)).natDegree
    have h23 : γ₀ = 3 ∨ γ₀ = 2 := by omega
    rcases h23 with h3 | h2
    · exact Or.inl ⟨hz.1, h3, hz.2⟩
    · right
      have hc3 : z (Sum.inr 3) = 0 := by
        have hcoeff := Matrix.coeff_polyOfCoeff (z ∘ Sum.inr) 3
        change (z ∘ Sum.inr) 3 = 0
        rw [← hcoeff]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (show γ₀ < 3 by omega)
      have hz_eq : emb (proj z) = z := by
        ext u
        cases u with
        | inl j => simp [emb, embPoly, proj]
        | inr d =>
          by_cases hd : d.1 < 3
          · simp [emb, embPoly, hd, proj]
          · have hd3 : d = 3 := Fin.ext (by have := d.2; change d.1 = 3; omega)
            subst hd3; simp [emb, embPoly, hc3]
      refine ⟨proj z, ?_, hz_eq⟩
      have hproj_inl : proj z ∘ Sum.inl = z ∘ Sum.inl := rfl
      have hpoly_proj :
          Matrix.polyOfCoeff (proj z ∘ Sum.inr) = Matrix.polyOfCoeff (z ∘ Sum.inr) := by
        rw [← hpoly_emb (proj z), hz_eq]
      exact ⟨hproj_inl ▸ hz.1, hpoly_proj.symm ▸ h2, by rw [hproj_inl, hpoly_proj]; exact hz.2⟩
  have hdim2 : topologicalKrullDim {w // w ∈ IncidVariety k 4 2 ({0, 1} : Set k)} = 3 := by
    simpa using topologicalKrullDim_incidVariety (by decide : 2 ≤ 2) (by decide : 2 < 4)
      (by decide : 2 * (2 - 1) + 1 ≤ 4) (by decide : 4 ≤ 2 * 2) hB
  have hdim3 : topologicalKrullDim {z // z ∈ IncidVariety k 4 3 ({0, 1} : Set k)} = 2 := by
    simpa using topologicalKrullDim_incidVariety (by decide : 2 ≤ 2) (by decide : 2 < 4)
      (by decide : 3 * (2 - 1) + 1 ≤ 4) (by decide : 4 ≤ 3 * 2) hB
  have hdim_img :
      topologicalKrullDim {z // z ∈ emb '' IncidVariety k 4 2 ({0, 1} : Set k)} = 3 := by
    rw [← (hemb_emb.homeomorphImage _).isHomeomorph.topologicalKrullDim_eq, hdim2]
  have hge : (3 : WithBot ℕ∞) ≤
      topologicalKrullDim {z // z ∈ IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k)} := by
    rw [← hdim_img]
    exact topologicalKrullDim_subspace_mono himg_sub
  have hcons3 : Topology.IsConstructible (IncidVariety k 4 3 ({0, 1} : Set k)) :=
    isConstructible_incidVariety (by decide : 2 ≤ 2) (by decide : 2 < 4) hB
  have hcons2 : Topology.IsConstructible (emb '' IncidVariety k 4 2 ({0, 1} : Set k)) :=
    isConstructible_affineZariski_image_polynomialMap embPoly
      (isConstructible_incidVariety (by decide : 2 ≤ 2) (by decide : 2 < 4) hB)
  let Z : Fin 2 → Set ((Fin 4 ⊕ Fin 4) → k) := fun i ↦
    if i = 0 then MvPolynomial.zariskiClosure k (IncidVariety k 4 3 ({0, 1} : Set k))
    else MvPolynomial.zariskiClosure k (emb '' IncidVariety k 4 2 ({0, 1} : Set k))
  have hZ0 : Z 0 = MvPolynomial.zariskiClosure k (IncidVariety k 4 3 ({0, 1} : Set k)) := rfl
  have hZ1 : Z 1 = MvPolynomial.zariskiClosure k (emb '' IncidVariety k 4 2 ({0, 1} : Set k)) :=
    rfl
  have hfin2_eq_one : ∀ i : Fin 2, i ≠ 0 → i = 1 := fun i hi ↦
    Fin.ext (by have := i.2; have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega)
  have hZ_closed : ∀ i : Fin 2, IsClosed (Z i) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [hZ0, ← closure_affineZariski_eq_zariskiClosure]; exact isClosed_closure
    · rw [hfin2_eq_one i hi, hZ1, ← closure_affineZariski_eq_zariskiClosure]
      exact isClosed_closure
  have hsub_Z : IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k) ⊆ ⋃ i : Fin 2, Z i := by
    rw [hunion]
    rintro z (hz | hz)
    · exact Set.mem_iUnion.mpr ⟨0, hZ0.symm ▸ (MvPolynomial.zariskiClosure k).le_closure _ hz⟩
    · exact Set.mem_iUnion.mpr ⟨1, hZ1.symm ▸ (MvPolynomial.zariskiClosure k).le_closure _ hz⟩
  have hle :
      topologicalKrullDim {z // z ∈ IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k)} ≤ 3 := by
    refine (topologicalKrullDim_iUnion_le hZ_closed hsub_Z).trans (iSup_le fun i ↦ ?_)
    by_cases hi : i = 0
    · subst hi
      rw [hZ0, ← topologicalKrullDim_zariskiClosure_of_isConstructible hcons3, hdim3]
      decide
    · rw [hfin2_eq_one i hi]
      change topologicalKrullDim {x // x ∈ Z 1} ≤ 3
      rw [hZ1, ← topologicalKrullDim_zariskiClosure_of_isConstructible hcons2, hdim_img]
  have heq : topologicalKrullDim {z // z ∈ IncidVarietyUnrestricted k 4 3 ({0, 1} : Set k)} = 3 :=
    le_antisymm hle hge
  exact ⟨heq, by rw [heq]; decide⟩

end UnrestrictedDiscrepancy

end Papers.arxiv_2301_12771
