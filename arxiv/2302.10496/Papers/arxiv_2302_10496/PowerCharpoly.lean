module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10496.CharpolyDefs

import Papers.arxiv_2302_10496.CoveringWalks
import Papers.arxiv_2302_10496.PowerEigenvalues

/-!
# Characteristic Polynomial of Power Hypergraphs (Section 5, Theorem 5.1)

This module proves Theorem 5.1 of `arXiv:2302.10496` (v1) for every nonempty
finite simple graph `G` and every uniformity `k ≥ 3`:

* `powerMultVec_eq_orbitMultiplicity`: each component `μ_i(k)` of the linear-system vector
  `powerMultVec G k` equals the exact algebraic multiplicity
  `(powerAdjTensorC G k).orbitMultiplicity`
  of any `k`-th root of `σ_i^2 = eigSqVal G i` in `φ_{G^{(k)}}(λ)` (in particular, `μ_i(k) ∈ ℕ`).
* `powerZeroMult_eq_algMultiplicity_zero`: `μ_0(k) = powerZeroMult G k` equals the exact algebraic
  multiplicity of `0` in `φ_{G^{(k)}}(λ)` (in particular, `μ_0(k) ∈ ℕ`).
* `powerCharpoly_eq_pow_mul_prod_orbitMultiplicity`, `exists_nat_eq_powerMultVec_and_powerCharpoly`,
  and `powerCharpoly_eq_prod_natFloor`: exact factorization
  `φ_{G^{(k)}}(λ) = λ^{μ_0(k)} ∏_{i=1}^{ς} (λ^k - σ_i^2)^{μ_i(k)}`.

All results in this module hold under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using `Hypermatrix.exists_hypermatrixDetPoly` and
`Hypermatrix.spectralMoment_eq_shaoQiHuTraceSum` (both proved in
`PaperLib.LinearAlgebra.NonnegativeTensor` under standard Lean axioms).
-/

public section

namespace Papers.arxiv_2302_10496

open scoped BigOperators Finset Matrix Polynomial

/-- Complex image `Σ_ℂ ⊆ ℂ` of `signedSubgraphSqEigenvalues G`. -/
private noncomputable def eigSqComplexFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : Finset ℂ :=
  (signedSubgraphSqEigenvalues G).map ⟨Complex.ofReal, Complex.ofReal_injective⟩

private lemma zero_notMem_eigSqComplexFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : (0 : ℂ) ∉ eigSqComplexFinset G := by
  simp only [eigSqComplexFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  rintro ⟨s, hs, hs0⟩
  have h0 : s = 0 := Complex.ofReal_injective (hs0.trans Complex.ofReal_zero.symm)
  exact zero_notMem_signedSubgraphSqEigenvalues G (h0 ▸ hs)

private lemma pow_mem_eigSqComplexFinset_of_isEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) {μ : ℂ} (hμ0 : μ ≠ 0)
    (hμ : (powerAdjTensorC G k).IsEigenvalue μ) :
    μ ^ k ∈ eigSqComplexFinset G := by
  obtain ⟨s, hs, hpow⟩ := pow_mem_signedSubgraphSqEigenvalues_of_isEigenvalue G hk hμ0 hμ
  exact Finset.mem_map.mpr ⟨s, hs, hpow.symm⟩

private lemma sum_eigSqComplexFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {M : Type*} [AddCommMonoid M] (f : ℂ → M) :
    ∑ z ∈ eigSqComplexFinset G, f z = ∑ i : EigSqIdx G, f (eigSqVal G i : ℂ) := by
  rw [eigSqComplexFinset, Finset.sum_map]
  symm
  refine Finset.sum_bij (fun i _ ↦ eigSqVal G i)
    (fun i _ ↦ eigSqVal_mem G i)
    (fun _ _ _ _ h ↦ eigSqVal_injective G h)
    (fun s hs ↦ ?_)
    (fun _ _ ↦ rfl)
  have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
    rw [eigSqVal_def]
    exact Finset.range_orderEmbOfFin _ rfl
  have hs' : s ∈ Set.range (eigSqVal G) := hrange.symm ▸ hs
  obtain ⟨i, hi⟩ := hs'
  exact ⟨i, Finset.mem_univ i, hi⟩

/-- Vanishing of `(powerAdjTensorC G k).spectralMoment d` when `3 ≤ k`, `1 ≤ d`, and `¬ (k ∣ d)`. -/
theorem powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} [DecidableEq (PowerVert G k)] (hk : 3 ≤ k)
    {d : ℕ} (hd : 1 ≤ d) (hndvd : ¬ k ∣ d) :
    (powerAdjTensorC G k).spectralMoment d = 0 := by
  rw [← powerSpectralMoment_eq_spectralMoment]
  exact powerSpectralMoment_eq_zero_of_not_dvd G hk hd hndvd

/-- Rotational invariance of algebraic multiplicity for `G^{(k)}` (`3 ≤ k`): any `μ₁, μ₂ : ℂ` with
`μ₁ ^ k = μ₂ ^ k` have equal algebraic multiplicity in `powerCharpoly G k`. -/
theorem algMultiplicity_powerAdjTensorC_eq_of_pow_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} [DecidableEq (PowerVert G k)] (hk : 3 ≤ k) {μ₁ μ₂ : ℂ}
    (hμ : μ₁ ^ k = μ₂ ^ k) :
    (powerAdjTensorC G k).algMultiplicity μ₁ = (powerAdjTensorC G k).algMultiplicity μ₂ :=
  Hypermatrix.algMultiplicity_eq_of_pow_eq (by omega : 2 ≤ k) (powerAdjTensorC G k)
    (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd) hμ

/-- Every `k`-th root `μ` of `s : ℂ` (`μ ^ k = s`) has algebraic multiplicity equal to
`(powerAdjTensorC G k).orbitMultiplicity s`. -/
theorem algMultiplicity_powerAdjTensorC_eq_orbitMultiplicity {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {k : ℕ} [DecidableEq (PowerVert G k)] (hk : 3 ≤ k) {μ s : ℂ}
    (hμ : μ ^ k = s) :
    (powerAdjTensorC G k).algMultiplicity μ = (powerAdjTensorC G k).orbitMultiplicity s :=
  Hypermatrix.algMultiplicity_eq_orbitMultiplicity (by omega : 2 ≤ k) (powerAdjTensorC G k)
    (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd) hμ

/-- Theorem 5.1 (nonzero-eigenvalue multiplicity identification): for `3 ≤ k` and every
`i : EigSqIdx G`, `powerMultVec G k i` equals the natural-number orbit multiplicity
`(powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ)`. -/
theorem powerMultVec_eq_orbitMultiplicity {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (i : EigSqIdx G) :
    powerMultVec G k i = by
      classical exact ((powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ) : ℝ) := by
  classical
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  let S := eigSqComplexFinset G
  have hS_card : #S = Fintype.card (EigSqIdx G) := by
    dsimp only [S, eigSqComplexFinset]
    rw [Fintype.card_fin, Finset.card_map]
  let w : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.univ.filter (fun j : EigSqIdx G ↦ (eigSqVal G j : ℂ) = z),
      (powerMultVec G k j : ℂ)
  have hw_eval : ∀ j : EigSqIdx G, w (eigSqVal G j : ℂ) = (powerMultVec G k j : ℂ) := fun j ↦ by
    dsimp only [w]
    rw [Finset.sum_eq_single j]
    · intro j' hj' hne
      exfalso
      have heq : (eigSqVal G j' : ℂ) = (eigSqVal G j : ℂ) := (Finset.mem_filter.mp hj').2
      exact hne (eigSqVal_injective G (Complex.ofReal_injective heq))
    · intro hj
      simp at hj
  have horb := Hypermatrix.orbitMultiplicity_eq_of_forall_spectralMoment_mul
    (by omega : 2 ≤ k) (powerAdjTensorC G k)
    (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd)
    (zero_notMem_eigSqComplexFinset G)
    (fun _ hμ0 hμ ↦ pow_mem_eigSqComplexFinset_of_isEigenvalue G hk hμ0 hμ)
    (w := w) (fun ℓ hℓ1 hℓ2 ↦ ?_)
  · have hi_mem : (eigSqVal G i : ℂ) ∈ S :=
      Finset.mem_map.mpr ⟨eigSqVal G i, eigSqVal_mem G i, rfl⟩
    have hC := horb (eigSqVal G i : ℂ) hi_mem
    rw [hw_eval i, ← Complex.ofReal_natCast] at hC
    exact (Complex.ofReal_injective hC).symm
  · rw [← powerSpectralMoment_eq_spectralMoment,
      powerSpectralMoment_eq_powerMomentFormula G hk (Nat.mul_pos hℓ1 (by omega : 0 < k)),
      sum_eigSqComplexFinset G]
    have hℓ_lt : ℓ - 1 < #(signedSubgraphSqEigenvalues G) := by
      rw [hS_card, Fintype.card_fin] at hℓ2
      omega
    let r : EigSqIdx G := ⟨ℓ - 1, hℓ_lt⟩
    have hr_succ : (r : ℕ) + 1 = ℓ := by dsimp [r]; omega
    have hlin := congrFun (eigSqMatrix_mulVec_powerMultVec G (by omega : 2 ≤ k)) r
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, eigSqMatrix_apply,
      hr_succ] at hlin
    rw [← hlin]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_eval j]
    ring

/-- Theorem 5.1 (zero-eigenvalue multiplicity identification): for `3 ≤ k`, `powerZeroMult G k`
equals the natural-number algebraic multiplicity `(powerAdjTensorC G k).algMultiplicity 0`. -/
theorem powerZeroMult_eq_algMultiplicity_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    powerZeroMult G k = by
      classical exact ((powerAdjTensorC G k).algMultiplicity 0 : ℝ) := by
  classical
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  have hdeg := Hypermatrix.algMultiplicity_zero_add_mul_sum_orbitMultiplicity
    (by omega : 2 ≤ k) (powerAdjTensorC G k)
    (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd)
    (zero_notMem_eigSqComplexFinset G)
    (fun _ hμ0 hμ ↦ pow_mem_eigSqComplexFinset_of_isEigenvalue G hk hμ0 hμ)
  rw [sum_eigSqComplexFinset G, card_powerVert G k] at hdeg
  have hdegR : (((powerAdjTensorC G k).algMultiplicity 0 : ℕ) : ℝ) +
      (k : ℝ) * ∑ i : EigSqIdx G,
        (((powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ) : ℕ) : ℝ) =
      ((Fintype.card V + #G.edgeFinset * (k - 2) : ℝ) *
        (k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) := by
    have hcast : (((powerAdjTensorC G k).algMultiplicity 0 +
        k * ∑ i : EigSqIdx G,
          (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ) : ℕ) : ℝ) =
        (((Fintype.card V + #G.edgeFinset * (k - 2)) *
          (k - 1) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1) : ℕ) : ℝ) :=
      congrArg Nat.cast hdeg
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    have hk2 : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    push_cast [hk1, hk2] at hcast
    exact hcast
  rw [powerZeroMult_def]
  have hsum : (∑ i : EigSqIdx G, powerMultVec G k i) =
      ∑ i : EigSqIdx G,
        (((powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ) : ℕ) : ℝ) :=
    Finset.sum_congr rfl fun i _ ↦ powerMultVec_eq_orbitMultiplicity G hk i
  rw [hsum]
  linarith

/-- Theorem 5.1 (`sp21feb.tex`:698–705, canonical `algMultiplicity`/`orbitMultiplicity` form):
for any nonempty finite graph `G` and `3 ≤ k`, `powerCharpoly G k` factors as
`X ^ algMultiplicity 0 * ∏ i : EigSqIdx G, (X ^ k - C (σ_i^2)) ^ orbitMultiplicity (σ_i^2)`. -/
theorem powerCharpoly_eq_pow_mul_prod_orbitMultiplicity {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) {k : ℕ} (hk : 3 ≤ k) :
    powerCharpoly G k = by
      classical
      exact Polynomial.X ^ ((powerAdjTensorC G k).algMultiplicity 0) *
        ∏ i : EigSqIdx G,
          (Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)) ^
            ((powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ)) := by
  classical
  have : Nonempty (PowerVert G k) := ⟨Sum.inl (Classical.arbitrary V)⟩
  rw [powerCharpoly_eq_charpoly,
    Hypermatrix.charpoly_eq_pow_mul_prod_X_pow_sub_C (by omega : 2 ≤ k) (powerAdjTensorC G k)
      (fun _ hd hndvd ↦ powerAdjTensorC_spectralMoment_eq_zero_of_not_dvd G hk hd hndvd)
      (zero_notMem_eigSqComplexFinset G)
      (fun _ hμ0 hμ ↦ pow_mem_eigSqComplexFinset_of_isEigenvalue G hk hμ0 hμ)]
  congr 1
  rw [eigSqComplexFinset, Finset.prod_map]
  refine Finset.prod_bij (fun s hs ↦ ?_) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
      rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
    exact Classical.choose (hrange.symm ▸ hs : s ∈ Set.range (eigSqVal G))
  · intro s₁ hs₁ s₂ hs₂ heq
    have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
      rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
    have h1 := Classical.choose_spec (hrange.symm ▸ hs₁ : s₁ ∈ Set.range (eigSqVal G))
    have h2 := Classical.choose_spec (hrange.symm ▸ hs₂ : s₂ ∈ Set.range (eigSqVal G))
    exact h1.symm.trans ((congrArg (eigSqVal G) heq).trans h2)
  · intro i _
    have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
      rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
    refine ⟨eigSqVal G i, eigSqVal_mem G i, eigSqVal_injective G ?_⟩
    exact Classical.choose_spec
      (hrange.symm ▸ eigSqVal_mem G i : eigSqVal G i ∈ Set.range (eigSqVal G))
  · intro s hs
    have hrange : Set.range (eigSqVal G) = (signedSubgraphSqEigenvalues G : Set ℝ) := by
      rw [eigSqVal_def]; exact Finset.range_orderEmbOfFin _ rfl
    have hspec := Classical.choose_spec (hrange.symm ▸ hs : s ∈ Set.range (eigSqVal G))
    simp [hspec]

/-- Theorem 5.1 (`sp21feb.tex`:698–705, exact integer-exponent form on `powerZeroMult` and
`powerMultVec`): for any nonempty finite graph `G` and `3 ≤ k`, `powerZeroMult G k` and every
`powerMultVec G k i` are natural numbers `(m₀ : ℝ)` and `(m i : ℝ)` such that
`powerCharpoly G k = X ^ m₀ * ∏ i : EigSqIdx G, (X ^ k - C (eigSqVal G i)) ^ (m i)`. -/
theorem exists_nat_eq_powerMultVec_and_powerCharpoly {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    ∃ (m₀ : ℕ) (m : EigSqIdx G → ℕ),
      (m₀ : ℝ) = powerZeroMult G k ∧
      (∀ i : EigSqIdx G, (m i : ℝ) = powerMultVec G k i) ∧
      powerCharpoly G k =
        Polynomial.X ^ m₀ *
          ∏ i : EigSqIdx G,
            (Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)) ^ (m i) := by
  classical
  refine ⟨(powerAdjTensorC G k).algMultiplicity 0,
    fun i ↦ (powerAdjTensorC G k).orbitMultiplicity (eigSqVal G i : ℂ),
    (powerZeroMult_eq_algMultiplicity_zero G hk).symm,
    fun i ↦ (powerMultVec_eq_orbitMultiplicity G hk i).symm, ?_⟩
  rw [powerCharpoly_eq_pow_mul_prod_orbitMultiplicity G hk]

/-- Theorem 5.1 (`sp21feb.tex`:698–705, closed `Nat.floor` form):
`powerCharpoly G k = X ^ ⌊μ_0(k)⌋₊ * ∏ i : EigSqIdx G, (X ^ k - C (σ_i^2)) ^ ⌊μ_i(k)⌋₊`, where
`⌊μ_0(k)⌋₊` and `⌊μ_i(k)⌋₊` cast back to `μ_0(k)` and `μ_i(k)` without rounding. -/
theorem powerCharpoly_eq_prod_natFloor {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) :
    ((Nat.floor (powerZeroMult G k) : ℕ) : ℝ) = powerZeroMult G k ∧
      (∀ i : EigSqIdx G, ((Nat.floor (powerMultVec G k i) : ℕ) : ℝ) = powerMultVec G k i) ∧
      powerCharpoly G k =
        Polynomial.X ^ (Nat.floor (powerZeroMult G k)) *
          ∏ i : EigSqIdx G,
            (Polynomial.X ^ k - Polynomial.C (eigSqVal G i : ℂ)) ^
              (Nat.floor (powerMultVec G k i)) := by
  obtain ⟨m₀, m, hm₀, hm, hcp⟩ := exists_nat_eq_powerMultVec_and_powerCharpoly G hk
  have hf₀ : Nat.floor (powerZeroMult G k) = m₀ := by rw [← hm₀, Nat.floor_natCast]
  have hfi : ∀ i : EigSqIdx G, Nat.floor (powerMultVec G k i) = m i := fun i ↦ by
    rw [← hm i, Nat.floor_natCast]
  refine ⟨by rw [hf₀, hm₀], fun i ↦ by rw [hfi i, hm i], ?_⟩
  rw [hf₀, hcp]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [hfi i]

end Papers.arxiv_2302_10496
