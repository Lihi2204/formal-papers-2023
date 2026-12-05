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

public import Papers.arxiv_2302_10496.Defs
public import Papers.arxiv_2302_10496.PowerDefs
public import Papers.arxiv_2302_10496.SignedWalks
public import Papers.arxiv_2302_10496.WalkDefs

/-!
# Section 5 Matrices and Multiplicity Formulas for Power Hypergraphs

This module defines the parity-closed walk matrix $\mathrm{P}$, the subgraph count vector $N$, the
diagonal motif-weight matrix $\mathrm{D}(k)$, and the eigenvalue multiplicity vectors $\mu(k)$,
$\mu_0(k)$, $\mu(2)$, and $\mu_0(2)$ from Section 5 of `arXiv:2302.10496`, together with the linear
systems relating them to the motif spectral moment formula $\mathcal{S}_{\ell k}(k)$ and
parity-closed walk counts $P_{2\ell}(G)$ under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset Matrix

/-! ### 1. Section 5 Matrices and Multiplicity Vectors -/

/-- The parity-closed walk matrix $\mathrm{P}$ whose `(r, m)` entry is the number of covering
parity-closed walks of length `2 * (r + 1)` in the graph motif `m`. -/
noncomputable def parityWalkMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Matrix (EigSqIdx G) (GraphMotif G (Fintype.card (EigSqIdx G))) ℝ :=
  Matrix.of fun r m ↦ (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ)

/-- Unapplied definition of `parityWalkMatrix`. -/
theorem parityWalkMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    parityWalkMatrix G =
      Matrix.of fun (r : EigSqIdx G) (m : GraphMotif G (Fintype.card (EigSqIdx G))) ↦
        (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ) := by
  rfl

/-- Entry evaluation of `parityWalkMatrix`. -/
@[simp]
theorem parityWalkMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (r : EigSqIdx G) (m : GraphMotif G (Fintype.card (EigSqIdx G))) :
    parityWalkMatrix G r m = (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ) := by
  rfl

/-- The subgraph multiplicity vector $N$ recording `subgraphIsoCount G m` for each motif `m` with
at most `ς` edges. -/
noncomputable def motifCountVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    GraphMotif G (Fintype.card (EigSqIdx G)) → ℝ :=
  fun m ↦ (subgraphIsoCount G m : ℝ)

/-- Unapplied definition of `motifCountVec`. -/
theorem motifCountVec_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    motifCountVec G = fun m ↦ (subgraphIsoCount G m : ℝ) := by
  rfl

/-- Entry evaluation of `motifCountVec`. -/
@[simp]
theorem motifCountVec_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : GraphMotif G (Fintype.card (EigSqIdx G))) :
    motifCountVec G m = (subgraphIsoCount G m : ℝ) := by
  rfl

/-- The diagonal motif-weight matrix $\mathrm{D}(k)$ with diagonal entry
`powerMomentWeight (motifVertCard m) (motifEdgeCard m) k`. -/
noncomputable def powerDiagMatrix {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) :
    Matrix (GraphMotif G (Fintype.card (EigSqIdx G)))
      (GraphMotif G (Fintype.card (EigSqIdx G))) ℝ :=
  Matrix.diagonal fun m ↦ powerMomentWeight (motifVertCard m) (motifEdgeCard m) k

/-- Unapplied definition of `powerDiagMatrix`. -/
theorem powerDiagMatrix_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    powerDiagMatrix G k =
      Matrix.diagonal fun m ↦ powerMomentWeight (motifVertCard m) (motifEdgeCard m) k := by
  rfl

/-- Entry evaluation of `powerDiagMatrix`. -/
@[simp]
theorem powerDiagMatrix_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (m₁ m₂ : GraphMotif G (Fintype.card (EigSqIdx G))) :
    powerDiagMatrix G k m₁ m₂ =
      if m₁ = m₂ then powerMomentWeight (motifVertCard m₁) (motifEdgeCard m₁) k else 0 := by
  rw [powerDiagMatrix_def, Matrix.diagonal_apply]

/-- At `k = 2`, the diagonal motif-weight matrix $\mathrm{D}(2)$ is the identity matrix. -/
@[simp]
theorem powerDiagMatrix_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    powerDiagMatrix G 2 = 1 := by
  rw [powerDiagMatrix_def]
  simp only [powerMomentWeight_two]
  exact Matrix.diagonal_one

/-- The nonzero-eigenvalue multiplicity vector $\mu(k)$ from Section 5:
`μ(k) = ((k - 1)^(|V| + |E|(k - 2) - 1) / k) • (M⁻¹ *ᵥ (P *ᵥ (D(k) *ᵥ N)))`. -/
noncomputable def powerMultVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : EigSqIdx G → ℝ :=
  (((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) / (k : ℝ)) •
    ((eigSqMatrix G)⁻¹ *ᵥ (parityWalkMatrix G *ᵥ (powerDiagMatrix G k *ᵥ motifCountVec G)))

/-- Unapplied definition of `powerMultVec`. -/
theorem powerMultVec_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    powerMultVec G k =
      (((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) / (k : ℝ)) •
        ((eigSqMatrix G)⁻¹ *ᵥ
          (parityWalkMatrix G *ᵥ (powerDiagMatrix G k *ᵥ motifCountVec G))) := by
  rfl

/-- The zero-eigenvalue multiplicity formula $\mu_0(k)$ from Section 5. -/
noncomputable def powerZeroMult {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : ℝ :=
  ((Fintype.card V + #G.edgeFinset * (k - 2) : ℝ) *
      (k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) -
    (k : ℝ) * ∑ i : EigSqIdx G, powerMultVec G k i

/-- Unapplied definition of `powerZeroMult`. -/
theorem powerZeroMult_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    powerZeroMult G k =
      ((Fintype.card V + #G.edgeFinset * (k - 2) : ℝ) *
          (k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) -
        (k : ℝ) * ∑ i : EigSqIdx G, powerMultVec G k i := by
  rfl

/-- The pseudo-characteristic multiplicity vector $\mu(2)$ obtained by evaluating `powerMultVec`
at `k = 2`. -/
noncomputable def pseudoMult {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : EigSqIdx G → ℝ :=
  powerMultVec G 2

/-- Unapplied definition of `pseudoMult`. -/
theorem pseudoMult_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pseudoMult G = powerMultVec G 2 := by
  rfl

/-- Simplified matrix formula `μ(2) = 2⁻¹ • (M⁻¹ *ᵥ (P *ᵥ N))`. -/
theorem pseudoMult_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pseudoMult G = (2 : ℝ)⁻¹ • ((eigSqMatrix G)⁻¹ *ᵥ (parityWalkMatrix G *ᵥ motifCountVec G)) := by
  rw [pseudoMult_def, powerMultVec_def, powerDiagMatrix_two, Matrix.one_mulVec]
  have hscalar : (((2 : ℕ) : ℝ) - 1) ^ (Fintype.card V + #G.edgeFinset * (2 - 2) - 1) /
      ((2 : ℕ) : ℝ) = (2 : ℝ)⁻¹ := by
    norm_num
  rw [hscalar]

/-- The zero-eigenvalue pseudo-multiplicity $\mu_0(2)$ obtained by evaluating `powerZeroMult`
at `k = 2`. -/
noncomputable def pseudoZeroMult {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  powerZeroMult G 2

/-- Unapplied definition of `pseudoZeroMult`. -/
theorem pseudoZeroMult_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : pseudoZeroMult G = powerZeroMult G 2 := by
  rfl

/-- Simplified formula `μ_0(2) = |V| - 2 * ∑ i, μ_i(2)`. -/
theorem pseudoZeroMult_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    pseudoZeroMult G = (Fintype.card V : ℝ) - 2 * ∑ i : EigSqIdx G, pseudoMult G i := by
  rw [pseudoZeroMult_def, powerZeroMult_def, pseudoMult_def]
  have h1 : (((2 : ℕ) : ℝ) - 1) ^ (Fintype.card V + #G.edgeFinset * (2 - 2) - 1) = 1 := by
    norm_num
  simp only [Nat.sub_self, mul_zero, add_zero, Nat.cast_ofNat]
  norm_num [h1]

/-! ### 2. Matrix–Moment Bridge Lemmas -/

/-- Multiplying `P *ᵥ (D(k) *ᵥ N)` by `(k - 1)^(|V| + |E|(k - 2) - 1)` evaluates
`powerMomentFormula G k ((r + 1) * k)` for every `k ≥ 2` and `r : EigSqIdx G`. -/
theorem parityWalkMatrix_mulVec_powerDiagMatrix_mulVec_motifCountVec {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (r : EigSqIdx G) :
    ((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) *
        (parityWalkMatrix G *ᵥ (powerDiagMatrix G k *ᵥ motifCountVec G)) r =
      powerMomentFormula G k (((r : ℕ) + 1) * k) := by
  have hk_pos : 0 < k := by omega
  have hdvd : k ∣ ((r : ℕ) + 1) * k := dvd_mul_left k _
  rw [powerMomentFormula_of_dvd G hdvd, Nat.mul_div_cancel _ hk_pos]
  congr 1
  have hr : (r : ℕ) + 1 ≤ Fintype.card (EigSqIdx G) := by
    rw [Fintype.card_fin]
    exact r.isLt
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ m : GraphMotif G (Fintype.card (EigSqIdx G)),
      parityWalkMatrix G r m * (powerDiagMatrix G k *ᵥ motifCountVec G) m =
        powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
          (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ) *
          (subgraphIsoCount G m : ℝ) := by
    intro m
    rw [parityWalkMatrix_apply, powerDiagMatrix_def, Matrix.mulVec_diagonal, motifCountVec_apply]
    ring
  simp_rw [hterm]
  let emb := graphMotif_mono_embed G hr
  have hsum :
      (∑ m : GraphMotif G ((r : ℕ) + 1),
          powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
            (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ) *
            (subgraphIsoCount G m : ℝ)) =
        ∑ m ∈ Finset.univ.map emb,
          powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
            (motifCoveringParityWalkCount m (2 * ((r : ℕ) + 1)) : ℝ) *
            (subgraphIsoCount G m : ℝ) := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [emb]
  rw [hsum]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
  have hlt : 2 * ((r : ℕ) + 1) < 2 * motifEdgeCard m := by
    by_contra hge
    have hle : motifEdgeCard m ≤ (r : ℕ) + 1 := by omega
    refine hm (Finset.mem_map.mpr ?_)
    refine Quotient.inductionOn m (fun H hH ↦ ?_) hle
    rw [motifEdgeCard_mk] at hH
    exact ⟨Quotient.mk (motifSetoid G ((r : ℕ) + 1)) ⟨H.1, hH⟩, Finset.mem_univ _,
      graphMotif_mono_embed_mk G hr ⟨H.1, hH⟩⟩
  rw [motifCoveringParityWalkCount_eq_zero_of_lt m hlt, Nat.cast_zero, mul_zero, zero_mul]

/-- The linear system `k • (M *ᵥ μ(k)) = fun r ↦ 𝒮_{(r+1)k}(k)` holds for every `k ≥ 2`. -/
theorem eigSqMatrix_mulVec_powerMultVec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) • (eigSqMatrix G *ᵥ powerMultVec G k) =
      fun r : EigSqIdx G ↦ powerMomentFormula G k (((r : ℕ) + 1) * k) := by
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    positivity
  rw [powerMultVec_def, Matrix.mulVec_smul, smul_smul, mul_div_cancel₀ _ hk_ne,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_eigSqMatrix G), Matrix.one_mulVec]
  ext r
  simpa [Pi.smul_apply, smul_eq_mul] using
    parityWalkMatrix_mulVec_powerDiagMatrix_mulVec_motifCountVec G hk r

/-- Entrywise evaluation of `P *ᵥ N`: the `r`-th entry is the parity-closed walk count
`P_{2(r+1)}(G)`. -/
theorem parityWalkMatrix_mulVec_motifCountVec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : EigSqIdx G) :
    (parityWalkMatrix G *ᵥ motifCountVec G) r =
      (parityClosedWalkCount G (2 * ((r : ℕ) + 1)) : ℝ) := by
  have hr : (2 * ((r : ℕ) + 1)) / 2 ≤ Fintype.card (EigSqIdx G) := by
    rw [Nat.mul_div_right _ (by omega), Fintype.card_fin]
    exact r.isLt
  rw [parityClosedWalkCount_eq_sum_graphMotif_of_le G (by omega) hr]
  push_cast
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [parityWalkMatrix_apply, motifCountVec_apply]

/-- At `k = 2`, the linear system `2 * (M *ᵥ μ(2))_r = P_{2(r+1)}(G)` holds for every
`r : EigSqIdx G`. -/
theorem two_smul_eigSqMatrix_mulVec_pseudoMult {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : EigSqIdx G) :
    2 * (eigSqMatrix G *ᵥ pseudoMult G) r =
      (parityClosedWalkCount G (2 * ((r : ℕ) + 1)) : ℝ) := by
  have h := congrFun (eigSqMatrix_mulVec_powerMultVec G (k := 2) (by omega)) r
  simp only [Nat.cast_ofNat, Pi.smul_apply, smul_eq_mul] at h
  rw [pseudoMult_def, h, mul_comm ((r : ℕ) + 1) 2, powerMomentFormula_two G (by omega)]

end Papers.arxiv_2302_10496
