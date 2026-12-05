module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gonzalo Contreras-Aso, Cristian Pérez-Corral, and Miguel Romance, "Uplifting edges in higher order
networks: spectral centralities for non-uniform hypergraphs", arXiv:2310.20335,
https://arxiv.org/abs/2310.20335 (published in AIMS Mathematics, DOI 10.3934/math.20241539).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_20335.ZECUplift

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Analytical Examples and Disconnected-Base Counterexamples for Multi-Uplift ZEC

Formalizes the worked analytical `P₃` multi-uplift example and compiles the counterexamples for the
statement discrepancies in Section 5 (`ZEC-uplift.tex`) of
Contreras-Aso, Pérez-Corral, and Romance (*Uplifting edges in higher order networks: spectral
centralities for non-uniform hypergraphs*, `arXiv:2310.20335`):

* **`5`-Uniform Multi-Uplift of `P₃` (`SimpleGraph.pathThreeGraph`,
  `SimpleGraph.pathThreeUpliftVec`, `SimpleGraph.pathThree_z1_unique`,
  `SimpleGraph.pathThree_z2_unique`, `SimpleGraph.not_pathThree_z2_one_fifth`)**: proves that
  `(1 / (4 + 2 √2)) • (1, √2, 1, √2, 2)` is the unique strictly positive `Z₁`-eigenvector, proves
  that `(1 / √10) • (1, √2, 1, √2, 2)` is the unique strictly positive `Z₂`-eigenvector, and
  verifies that the `1 / 5` prefactor in eq. `(V.15)` yields squared Euclidean norm `2 / 5 ≠ 1`.
* **Correspondence Counterexamples (`SimpleGraph.not_aux_quadForm_unweighted_pathThree`,
  `SimpleGraph.exists_zero_z2Eigenpair_not_adj_eigenvector`)**:
  - `not_aux_quadForm_unweighted_pathThree`: disproves the unweighted identity
    `λ c_★^2 = ∑ A_{ij} c_i c_j` (eq. `(V.9)`, missing the factor `p_k / 2`) on the `5`-uniform
    multi-uplift of `P₃`;
  - `exists_zero_z2Eigenpair_not_adj_eigenvector`: exhibits the `λ̃ = 0` `Z₂`- and `Z₁`-eigenvector
    `(1, 0, 0, 0)` of the strongly connected `3`-uniform uplift of `P₃`, whose `V`-restriction
    `(1, 0, 0)` is not an eigenvector of `A(P₃)`.
* **Disconnected-Base Counterexamples (`SimpleGraph.disjointK2K3`,
  `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K3`,
  `SimpleGraph.not_isIrreducible_uplift_disjointK2K3`,
  `SimpleGraph.not_exists_pos_zEigenpair_uplift_disjointK2K3`, `SimpleGraph.disjointK2K2`,
  `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K2`,
  `SimpleGraph.exists_two_pos_z2Eigenpair_uplift_disjointK2K2`,
  `SimpleGraph.exists_two_pos_z1Eigenpair_uplift_disjointK2K2`)**:
  - `K₂ ⊔ K₃`: its `3`-uniform single-auxiliary uplift is weakly irreducible (strongly connected)
    yet reducible in the Chang–Pearson–Zhang sense, and admits **no** strictly positive
    $\mathcal{Z}$-eigenvector (disproving existence when `G` is disconnected);
  - `K₂ ⊔ K₂`: its `3`-uniform single-auxiliary uplift is weakly irreducible (strongly connected)
    and admits **distinct** strictly positive `Z₂`- and `Z₁`-eigenvectors (disproving uniqueness
    when `G` is disconnected).

## Main declarations

* `SimpleGraph.pathThreeGraph`, `SimpleGraph.connected_pathThreeGraph`,
  `SimpleGraph.pathThreeUpliftVec`, `SimpleGraph.pathThree_z1_unique`,
  `SimpleGraph.pathThree_z2_unique`, `SimpleGraph.not_pathThree_z2_one_fifth`.
* `SimpleGraph.not_aux_quadForm_unweighted_pathThree`,
  `SimpleGraph.exists_zero_z2Eigenpair_not_adj_eigenvector`.
* `SimpleGraph.disjointK2K3`, `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K3`,
  `SimpleGraph.not_isIrreducible_uplift_disjointK2K3`,
  `SimpleGraph.not_exists_pos_zEigenpair_uplift_disjointK2K3`.
* `SimpleGraph.disjointK2K2`, `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K2`,
  `SimpleGraph.exists_two_pos_z2Eigenpair_uplift_disjointK2K2`,
  `SimpleGraph.exists_two_pos_z1Eigenpair_uplift_disjointK2K2`.

## Source correspondence

* `ZEC-uplift.tex`:
  - Example 5.4 (`P₃` uplifted to `5`-uniform, lines 114–161, eqs. `(V.10)`–`(V.15)`) ->
    `SimpleGraph.pathThreeGraph`, `SimpleGraph.pathThreeUpliftVec`,
    `SimpleGraph.pathThree_z1_unique`, `SimpleGraph.pathThree_z2_unique`,
    `SimpleGraph.not_pathThree_z2_one_fifth`;
  - Theorem 5.2 (`\label{thm:Zcorrespondence}`, lines 36–88, eq. `(V.9)`) sharpness &
    discrepancies -> `SimpleGraph.not_aux_quadForm_unweighted_pathThree`,
    `SimpleGraph.exists_zero_z2Eigenpair_not_adj_eigenvector`;
  - Corollaries 5.5 & 5.6 (lines 169–180) disconnected-base counterexamples ->
    `SimpleGraph.disjointK2K3`, `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K3`,
    `SimpleGraph.not_isIrreducible_uplift_disjointK2K3`,
    `SimpleGraph.not_exists_pos_zEigenpair_uplift_disjointK2K3`, `SimpleGraph.disjointK2K2`,
    `SimpleGraph.isWeaklyIrreducible_uplift_disjointK2K2`,
    `SimpleGraph.exists_two_pos_z2Eigenpair_uplift_disjointK2K2`,
    `SimpleGraph.exists_two_pos_z1Eigenpair_uplift_disjointK2K2`.
-/

@[expose] public section

namespace Papers.arxiv_2310_20335

open scoped BigOperators Finset Matrix

namespace SimpleGraph

open _root_.SimpleGraph

/-! ### Section 1: Worked `5`-Uniform Multi-Uplift on `P₃` and Correspondence Sharpness -/

section PathThreeExample

/-- The `3`-vertex path graph `P₃` on `Fin 3` with edges `{0, 1}` and `{1, 2}`. -/
def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Decidability of adjacency in `SimpleGraph.pathThreeGraph`. -/
instance : DecidableRel pathThreeGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)))

private lemma pathThreeGraph_adj_iff (i j : Fin 3) :
    pathThreeGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := Iff.rfl

/-- `SimpleGraph.pathThreeGraph` is connected. -/
theorem connected_pathThreeGraph : pathThreeGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have hr01 : pathThreeGraph.Reachable 0 1 := SimpleGraph.Adj.reachable (Or.inl ⟨rfl, rfl⟩)
  have hr12 : pathThreeGraph.Reachable 1 2 :=
    SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hr02 : pathThreeGraph.Reachable 0 2 := hr01.trans hr12
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl 0
  · exact hr01
  · exact hr02
  · exact hr01.symm
  · exact SimpleGraph.Reachable.refl 1
  · exact hr12
  · exact hr02.symm
  · exact hr12.symm
  · exact SimpleGraph.Reachable.refl 2

/-- Unnormalized positive Perron vector `(1, √2, 1, √2, 2)` on `Fin 3 ⊕ Fin 2` for the
`5`-uniform multi-uplift of `SimpleGraph.pathThreeGraph` with multiplicities `![1, 2]`. -/
noncomputable def pathThreeUpliftVec : Fin 3 ⊕ Fin 2 → ℝ
  | Sum.inl 0 => 1
  | Sum.inl 1 => Real.sqrt 2
  | Sum.inl 2 => 1
  | Sum.inr 0 => Real.sqrt 2
  | Sum.inr 1 => 2

private lemma pathThree_adj_eig :
    pathThreeGraph.adjMatrix ℝ *ᵥ (pathThreeUpliftVec ∘ Sum.inl) =
      Real.sqrt 2 • (pathThreeUpliftVec ∘ Sum.inl) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, SimpleGraph.adjMatrix_apply,
    pathThreeGraph_adj_iff, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i
  · simp [pathThreeUpliftVec]
  · simp only [Fin.mk_one, pathThreeUpliftVec]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    norm_num [h2]
  · simp [pathThreeUpliftVec]

private lemma pathThree_dotV :
    (pathThreeUpliftVec ∘ Sum.inl) ⬝ᵥ (pathThreeUpliftVec ∘ Sum.inl) = 4 := by
  simp only [dotProduct, Function.comp_apply, Fin.sum_univ_three, pathThreeUpliftVec]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  linarith

private lemma pathThree_dot : pathThreeUpliftVec ⬝ᵥ pathThreeUpliftVec = 10 := by
  rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [pathThreeUpliftVec]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  linarith

private lemma pathThree_pos : pathThreeUpliftVec ∈ Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) := by
  intro x
  cases x with
  | inl i => fin_cases i <;> simp [pathThreeUpliftVec]
  | inr k => fin_cases k <;> simp [pathThreeUpliftVec]

private lemma pathThree_zEigenpair :
    (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZEigenpair
      (96 : ℝ) pathThreeUpliftVec := by
  have hp : ∀ k : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  have hEdge : ∃ u v : Fin 3, pathThreeGraph.Adj u v := ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  rw [pos_zEigenpair_multiUpliftTensor_iff pathThreeGraph hEdge hp zero_lt_one pathThree_pos]
  refine ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two, ?_, pathThree_adj_eig, fun k ↦ ?_⟩
  · have hΩ : omegaFactor (![1, 2] : Fin 2 → ℕ) = 12 := by
      rw [omegaFactor_def]
      simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num
    have hprod : ∏ k : Fin 2, pathThreeUpliftVec (Sum.inr k) ^ (![1, 2] : Fin 2 → ℕ) k =
        Real.sqrt 2 * 4 := by
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, pathThreeUpliftVec]
      ring
    rw [hΩ, hprod]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    nlinarith
  · rw [pathThree_dotV]
    fin_cases k
    · simp only [Fin.zero_eta, pathThreeUpliftVec, Matrix.cons_val_zero, Nat.cast_one]
      norm_num
    · simp only [Fin.mk_one, pathThreeUpliftVec, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Nat.cast_ofNat]
      rw [show (2 : ℝ) / 2 * 4 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

/-- On the `5`-uniform multi-uplift of `SimpleGraph.pathThreeGraph` with auxiliary multiplicities
`![1, 2]` and unit edge weight, `(4 + 2 * √2)⁻¹ • pathThreeUpliftVec` is the unique strictly
positive `Z₁`-eigenvector. -/
theorem pathThree_z1_unique :
    let c1 : Fin 3 ⊕ Fin 2 → ℝ := (4 + 2 * Real.sqrt 2)⁻¹ • pathThreeUpliftVec
    (c1 ∈ Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) ∧
      ∃ lam : ℝ,
        (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ1Eigenpair lam c1) ∧
    ∀ c' : Fin 3 ⊕ Fin 2 → ℝ,
      c' ∈ Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) →
      (∃ lam : ℝ,
        (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ1Eigenpair lam c') →
      c' = c1 := by
  dsimp only
  have hden_pos : 0 < 4 + 2 * Real.sqrt 2 := by positivity
  have hpos1 : ((4 + 2 * Real.sqrt 2)⁻¹ • pathThreeUpliftVec) ∈
      Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) :=
    fun x ↦ mul_pos (inv_pos.mpr hden_pos) (pathThree_pos x)
  have hsum : ∑ x : Fin 3 ⊕ Fin 2, pathThreeUpliftVec x = 4 + 2 * Real.sqrt 2 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_two]
    simp only [pathThreeUpliftVec]; ring
  have hl1 : ∑ x : Fin 3 ⊕ Fin 2, |((4 + 2 * Real.sqrt 2)⁻¹ • pathThreeUpliftVec) x| = 1 := by
    rw [Finset.sum_congr rfl fun x _ ↦ abs_of_pos (hpos1 x)]
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum, inv_mul_cancel₀ hden_pos.ne']
  have hz1 : ∃ lam : ℝ,
      (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ1Eigenpair lam
        ((4 + 2 * Real.sqrt 2)⁻¹ • pathThreeUpliftVec) := by
    have hs := pathThree_zEigenpair.smul
      (by decide : 2 ≤ (∑ k : Fin 2, (![1, 2] : Fin 2 → ℕ) k) + 2)
      (inv_ne_zero hden_pos.ne')
    exact ⟨_, hl1, hs.2⟩
  refine ⟨⟨hpos1, hz1⟩, fun c' hc'_pos hc'_z1 ↦ ?_⟩
  have hp : ∀ k : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  obtain ⟨_, -, huniq⟩ := existsUnique_pos_z1Eigenpair_multiUpliftTensor
    connected_pathThreeGraph hp zero_lt_one
  exact (huniq c' ⟨hc'_pos, hc'_z1⟩).trans (huniq _ ⟨hpos1, hz1⟩).symm

/-- On the `5`-uniform multi-uplift of `SimpleGraph.pathThreeGraph` with auxiliary multiplicities
`![1, 2]` and unit edge weight, `(√10)⁻¹ • pathThreeUpliftVec` is the unique strictly positive
`Z₂`-eigenvector. -/
theorem pathThree_z2_unique :
    let c2 : Fin 3 ⊕ Fin 2 → ℝ := (Real.sqrt 10)⁻¹ • pathThreeUpliftVec
    (c2 ∈ Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) ∧
      ∃ lam : ℝ,
        (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ2Eigenpair lam c2) ∧
    ∀ c' : Fin 3 ⊕ Fin 2 → ℝ,
      c' ∈ Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) →
      (∃ lam : ℝ,
        (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ2Eigenpair lam c') →
      c' = c2 := by
  dsimp only
  have h10_pos : (0 : ℝ) < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hpos2 : ((Real.sqrt 10)⁻¹ • pathThreeUpliftVec) ∈
      Hypermatrix.posOrthant (Fin 3 ⊕ Fin 2) :=
    fun x ↦ mul_pos (inv_pos.mpr h10_pos) (pathThree_pos x)
  have hl2 : ((Real.sqrt 10)⁻¹ • pathThreeUpliftVec) ⬝ᵥ ((Real.sqrt 10)⁻¹ • pathThreeUpliftVec) =
      1 := by
    rw [smul_dotProduct, dotProduct_smul, pathThree_dot, smul_eq_mul, smul_eq_mul]
    have hsq : Real.sqrt 10 * Real.sqrt 10 = 10 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 10 ≠ 0 := h10_pos.ne'
    field_simp; linarith
  have hz2 : ∃ lam : ℝ,
      (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ2Eigenpair lam
        ((Real.sqrt 10)⁻¹ • pathThreeUpliftVec) := by
    have hs := pathThree_zEigenpair.smul
      (by decide : 2 ≤ (∑ k : Fin 2, (![1, 2] : Fin 2 → ℕ) k) + 2)
      (inv_ne_zero h10_pos.ne')
    exact ⟨_, hl2, hs.2⟩
  refine ⟨⟨hpos2, hz2⟩, fun c' hc'_pos hc'_z2 ↦ ?_⟩
  have hp : ∀ k : Fin 2, 1 ≤ (![1, 2] : Fin 2 → ℕ) k := fun k ↦ by fin_cases k <;> decide
  obtain ⟨_, -, huniq⟩ := existsUnique_pos_z2Eigenpair_multiUpliftTensor
    connected_pathThreeGraph hp zero_lt_one
  exact (huniq c' ⟨hc'_pos, hc'_z2⟩).trans (huniq _ ⟨hpos2, hz2⟩).symm

/-- The rescaled vector `(1 / 5) • pathThreeUpliftVec` has squared Euclidean norm `2 / 5` rather
than `1`, and therefore is not a `Z₂`-eigenvector of the `5`-uniform multi-uplift of
`SimpleGraph.pathThreeGraph` for any eigenvalue. -/
theorem not_pathThree_z2_one_fifth :
    let cBad : Fin 3 ⊕ Fin 2 → ℝ := (1 / 5 : ℝ) • pathThreeUpliftVec
    cBad ⬝ᵥ cBad = 2 / 5 ∧
      ∀ lam : ℝ,
        ¬ (multiUpliftTensor pathThreeGraph (![1, 2] : Fin 2 → ℕ) 1).IsZ2Eigenpair lam cBad := by
  dsimp only
  have hval : ((1 / 5 : ℝ) • pathThreeUpliftVec) ⬝ᵥ ((1 / 5 : ℝ) • pathThreeUpliftVec) = 2 / 5 := by
    rw [smul_dotProduct, dotProduct_smul, pathThree_dot, smul_eq_mul, smul_eq_mul]
    norm_num
  exact ⟨hval, fun _ hz ↦ by linarith [hz.1, hval]⟩

/-- On the `5`-uniform multi-uplift of `SimpleGraph.pathThreeGraph` with multiplicities `![1, 2]`
and positive eigenvector `pathThreeUpliftVec`, the unweighted auxiliary identity
`√2 * c_★ ^ 2 = c_V ⬝ᵥ (A *ᵥ c_V)` fails (`2 * √2 ≠ 4 * √2`) because the multiplicity-weighted
prefactor `p_★ / 2 = 1 / 2` is omitted. -/
theorem not_aux_quadForm_unweighted_pathThree :
    Real.sqrt 2 * pathThreeUpliftVec (Sum.inr 0) ^ 2 ≠
      (pathThreeUpliftVec ∘ Sum.inl) ⬝ᵥ
        (pathThreeGraph.adjMatrix ℝ *ᵥ (pathThreeUpliftVec ∘ Sum.inl)) := by
  rw [pathThree_adj_eig, dotProduct_smul, smul_eq_mul, pathThree_dotV]
  simp only [pathThreeUpliftVec, Real.sq_sqrt zero_le_two]
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  linarith

/-- On the `3`-uniform single-auxiliary uplift of `SimpleGraph.pathThreeGraph` (`p = ![1]`), the
indicator vector `1_{Sum.inl 0}` is both a `Z₂`-eigenvector and a `Z₁`-eigenvector with eigenvalue
`0`, whereas its `Fin 3`-restriction `(1, 0, 0)` is not an eigenvector of the adjacency matrix of
`SimpleGraph.pathThreeGraph` for any eigenvalue. -/
theorem exists_zero_z2Eigenpair_not_adj_eigenvector :
    let T := multiUpliftTensor pathThreeGraph (![1] : Fin 1 → ℕ) 1
    let c : Fin 3 ⊕ Fin 1 → ℝ := fun x ↦ if x = Sum.inl 0 then 1 else 0
    T.IsZ2Eigenpair 0 c ∧
      T.IsZ1Eigenpair 0 c ∧
      ∀ lam : ℝ, pathThreeGraph.adjMatrix ℝ *ᵥ (c ∘ Sum.inl) ≠ lam • (c ∘ Sum.inl) := by
  dsimp only
  let c : Fin 3 ⊕ Fin 1 → ℝ := fun x ↦ if x = Sum.inl 0 then 1 else 0
  have hcont : Hypermatrix.contract (multiUpliftTensor pathThreeGraph (![1] : Fin 1 → ℕ) 1) c =
      (0 : ℝ) • c := by
    funext x
    cases x with
    | inl i =>
      rw [contract_multiUpliftTensor_inl]
      simp [c]
    | inr k =>
      fin_cases k
      rw [contract_multiUpliftTensor_inr pathThreeGraph (![1] : Fin 1 → ℕ) 1 c (by decide)]
      have hquad : (c ∘ Sum.inl) ⬝ᵥ (pathThreeGraph.adjMatrix ℝ *ᵥ (c ∘ Sum.inl)) = 0 := by
        simp [dotProduct, Matrix.mulVec, SimpleGraph.adjMatrix_apply, pathThreeGraph_adj_iff, c]
      rw [hquad]; simp
  have hl2 : c ⬝ᵥ c = 1 := by
    rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]; simp [c]
  have hl1 : ∑ x : Fin 3 ⊕ Fin 1, |c x| = 1 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one]; simp [c]
  refine ⟨⟨hl2, hcont⟩, ⟨hl1, hcont⟩, fun lam heq ↦ ?_⟩
  have h1 := congrFun heq 1
  simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, pathThreeGraph_adj_iff] at h1

end PathThreeExample

/-! ### Section 2: Disconnected-Base Counterexamples for Single-Auxiliary Uplifts -/

section DisconnectedCounterexamples

private lemma tupleMultiset_fin3_a {V : Type*} (u v : V) :
    Hypergraph.tupleMultiset (![Sum.inl u, Sum.inl v, Sum.inr 0] : Fin 3 → V ⊕ Fin 1) =
      multiUpliftEdge (![1] : Fin 1 → ℕ) u v := by
  have h1 : (![Sum.inl u, Sum.inl v, Sum.inr 0] : Fin 3 → V ⊕ Fin 1) =
      Fin.cons (Sum.inl u) (Fin.cons (Sum.inl v) (Fin.cons (Sum.inr 0) Fin.elim0)) := by
    funext j; fin_cases j <;> rfl
  rw [h1]
  have heq : ∀ {n : ℕ} (a : V ⊕ Fin 1) (t : Fin n → V ⊕ Fin 1),
      Hypergraph.tupleMultiset (Fin.cons a t) = a ::ₘ Hypergraph.tupleMultiset t := by
    intro n a t
    classical
    ext x
    rw [Hypergraph.count_tupleMultiset, Multiset.count_cons, Hypergraph.count_tupleMultiset]
    have hsplit :
        (Finset.univ.filter fun j : Fin (n + 1) ↦
            (Fin.cons a t : Fin (n + 1) → V ⊕ Fin 1) j = x) =
          (if a = x then {0} else ∅) ∪
            ((Finset.univ.filter fun j : Fin n ↦ t j = x).map
              ⟨Fin.succ, Fin.succ_injective n⟩) := by
      ext j
      exact Fin.cases (by by_cases hax : a = x <;> simp [hax])
        (fun _ ↦ by by_cases hax : a = x <;> simp [hax]) j
    have hdisj : Disjoint (if a = x then ({0} : Finset (Fin (n + 1))) else ∅)
        ((Finset.univ.filter fun j : Fin n ↦ t j = x).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
      by_cases hax : a = x
      · simp only [hax, ↓reduceIte, Finset.disjoint_singleton_left, Finset.mem_map,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        rintro ⟨k, -, hk⟩; exact Fin.succ_ne_zero k hk
      · simp [hax]
    rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
    by_cases hax : a = x
    · subst hax; simp [add_comm]
    · simp [hax, Ne.symm hax]
  rw [heq, heq, heq]
  have h0 : Hypergraph.tupleMultiset (Fin.elim0 : Fin 0 → V ⊕ Fin 1) = 0 := rfl
  rw [h0, multiUpliftEdge_def, multiUpliftAuxMultiset_def, Fin.sum_univ_one]
  simp

private lemma tupleMultiset_fin3_b {V : Type*} (u v : V) :
    Hypergraph.tupleMultiset (![Sum.inr 0, Sum.inl u, Sum.inl v] : Fin 3 → V ⊕ Fin 1) =
      multiUpliftEdge (![1] : Fin 1 → ℕ) u v := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1
  have h0 : σ 0 = 2 := by decide
  have h1 : σ 1 = 0 := by decide
  have h2 : σ 2 = 1 := by decide
  have hperm : (![Sum.inr 0, Sum.inl u, Sum.inl v] : Fin 3 → V ⊕ Fin 1) =
      (![Sum.inl u, Sum.inl v, Sum.inr 0] : Fin 3 → V ⊕ Fin 1) ∘ σ := by
    funext j; fin_cases j <;> simp [h0, h1, h2]
  rw [hperm, Hypergraph.tupleMultiset_comp_perm, tupleMultiset_fin3_a]

private lemma isWeaklyIrreducible_singleAux_uplift_of_forall_adj {V : Type*} (G : SimpleGraph V)
    (hadj : ∀ v : V, ∃ w : V, G.Adj v w) :
    (multiUpliftTensor G (![1] : Fin 1 → ℕ) 1).IsWeaklyIrreducible := by
  have hval (u v : V) (huv : G.Adj u v) :
      0 < multiUpliftTensor G (![1] : Fin 1 → ℕ) 1 ![Sum.inl u, Sum.inl v, Sum.inr 0] ∧
      0 < multiUpliftTensor G (![1] : Fin 1 → ℕ) 1 ![Sum.inr 0, Sum.inl u, Sum.inl v] := by
    classical
    refine ⟨?_, ?_⟩
    · rw [multiUpliftTensor_def]; dsimp only
      rw [ite_eq_left ⟨u, v, huv, tupleMultiset_fin3_a u v⟩]; exact zero_lt_one
    · rw [multiUpliftTensor_def]; dsimp only
      rw [ite_eq_left ⟨u, v, huv, tupleMultiset_fin3_b u v⟩]; exact zero_lt_one
  rw [Hypermatrix.isWeaklyIrreducible_iff_of_pos
    (by decide : 0 < (∑ k : Fin 1, (![1] : Fin 1 → ℕ) k) + 2)]
  intro I ⟨a, haI⟩ hIuniv
  have hex : ∃ b : V ⊕ Fin 1, b ∉ I := by
    by_contra hall; push Not at hall; exact hIuniv (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨b, hbI⟩ := hex
  by_cases hstar : (Sum.inr 0 : V ⊕ Fin 1) ∈ I
  · cases b with
    | inr k => fin_cases k; exact absurd hstar hbI
    | inl v =>
      obtain ⟨w, hvw⟩ := hadj v
      exact ⟨![Sum.inr 0, Sum.inl v, Sum.inl w], (hval v w hvw).2, hstar, 1, hbI⟩
  · cases a with
    | inr k => fin_cases k; exact absurd haI hstar
    | inl u =>
      obtain ⟨w, huw⟩ := hadj u
      exact ⟨![Sum.inl u, Sum.inl w, Sum.inr 0], (hval u w huw).1, haI, 2, hstar⟩

/-- The disconnected `5`-vertex simple graph `K₂ ⊔ K₃` on `Fin 5` with cliques `{0, 1}` and
`{2, 3, 4}`. -/
def disjointK2K3 : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 2 ∧ j.val < 2 ∧ i ≠ j) ∨ (2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, hne⟩ | ⟨h1, h2, hne⟩
    exacts [Or.inl ⟨h2, h1, hne.symm⟩, Or.inr ⟨h2, h1, hne.symm⟩]⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _, hne⟩ | ⟨_, _, hne⟩ <;> exact hne rfl⟩

/-- Decidability of adjacency in `SimpleGraph.disjointK2K3`. -/
instance : DecidableRel disjointK2K3.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val < 2 ∧ j.val < 2 ∧ i ≠ j) ∨
    (2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j)))

private lemma disjointK2K3_adj_iff (i j : Fin 5) :
    disjointK2K3.Adj i j ↔
      (i.val < 2 ∧ j.val < 2 ∧ i ≠ j) ∨ (2 ≤ i.val ∧ 2 ≤ j.val ∧ i ≠ j) := Iff.rfl

/-- The `3`-uniform single-auxiliary uplift tensor of `SimpleGraph.disjointK2K3` (`p = ![1]`, unit
weight) is weakly irreducible. -/
theorem isWeaklyIrreducible_uplift_disjointK2K3 :
    (multiUpliftTensor disjointK2K3 (![1] : Fin 1 → ℕ) 1).IsWeaklyIrreducible := by
  refine isWeaklyIrreducible_singleAux_uplift_of_forall_adj disjointK2K3 fun v ↦ ?_
  fin_cases v
  · exact ⟨1, Or.inl ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨3, Or.inr ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨2, Or.inr ⟨by decide, by decide, by decide⟩⟩
  · exact ⟨2, Or.inr ⟨by decide, by decide, by decide⟩⟩

/-- Although weakly irreducible, the `3`-uniform single-auxiliary uplift tensor of
`SimpleGraph.disjointK2K3` (`p = ![1]`, unit weight) is reducible in the Chang–Pearson–Zhang
sense, witnessed by the `K₂`-component subset `{Sum.inl 0, Sum.inl 1}`. -/
theorem not_isIrreducible_uplift_disjointK2K3 :
    ¬ (multiUpliftTensor disjointK2K3 (![1] : Fin 1 → ℕ) 1).IsIrreducible := by
  rw [Hypermatrix.isIrreducible_iff, not_not, Hypermatrix.isReducible_iff]
  have hr : 0 < (∑ k : Fin 1, (![1] : Fin 1 → ℕ) k) + 2 := by decide
  let J : Set (Fin 5 ⊕ Fin 1) := {x | x = Sum.inl 0 ∨ x = Sum.inl 1}
  refine ⟨hr, J, ⟨Sum.inl 0, Or.inl rfl⟩, ?_, fun m hm0 hmk ↦ ?_⟩
  · intro huniv
    have hmem : (Sum.inr 0 : Fin 5 ⊕ Fin 1) ∈ J := huniv ▸ Set.mem_univ _
    rcases hmem with h | h <;> cases h
  · classical
    rw [multiUpliftTensor_def]
    dsimp only
    split_ifs with hex
    · exfalso
      rcases hex with ⟨u, v, huv, hms⟩
      obtain ⟨w₀, hw₀_lt, hw₀_eq⟩ : ∃ w₀ : Fin 5, w₀.val < 2 ∧ m ⟨0, hr⟩ = Sum.inl w₀ := by
        rcases hm0 with h | h
        · exact ⟨0, by decide, h⟩
        · exact ⟨1, by decide, h⟩
      have hw₀_mem : (Sum.inl w₀ : Fin 5 ⊕ Fin 1) ∈
          multiUpliftEdge (![1] : Fin 1 → ℕ) u v := by
        rw [← hms, Hypergraph.mem_tupleMultiset_iff]
        exact ⟨⟨0, hr⟩, hw₀_eq⟩
      rw [multiUpliftEdge_def] at hw₀_mem
      have hw₀_uv : w₀ = u ∨ w₀ = v := by
        rcases Multiset.mem_cons.mp hw₀_mem with h1 | h1
        · exact Or.inl (Sum.inl.inj h1)
        · rcases Multiset.mem_cons.mp h1 with h2 | h2
          · exact Or.inr (Sum.inl.inj h2)
          · exact absurd (Multiset.count_pos.mpr h2) (by simp)
      have huv_lt : u.val < 2 ∧ v.val < 2 ∧ u ≠ v := by
        rcases huv with h | ⟨hu2, hv2, _⟩
        · exact h
        · exfalso; rcases hw₀_uv with rfl | rfl <;> omega
      obtain ⟨w₁, hw₁_lt, hw₁_ne, hw₁_mem⟩ :
          ∃ w₁ : Fin 5, w₁.val < 2 ∧ w₁ ≠ w₀ ∧
            (Sum.inl w₁ : Fin 5 ⊕ Fin 1) ∈ multiUpliftEdge (![1] : Fin 1 → ℕ) u v := by
        rcases hw₀_uv with rfl | rfl
        · refine ⟨v, huv_lt.2.1, huv_lt.2.2.symm, ?_⟩
          rw [multiUpliftEdge_def]
          exact Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)
        · refine ⟨u, huv_lt.1, huv_lt.2.2, ?_⟩
          rw [multiUpliftEdge_def]
          exact Multiset.mem_cons_self _ _
      rw [← hms, Hypergraph.mem_tupleMultiset_iff] at hw₁_mem
      rcases hw₁_mem with ⟨k, hk⟩
      have hk_ne : k ≠ ⟨0, hr⟩ := by
        intro hkeq
        rw [hkeq, hw₀_eq] at hk
        exact hw₁_ne (Sum.inl.inj hk).symm
      have hw₁_J : (Sum.inl w₁ : Fin 5 ⊕ Fin 1) ∈ J := by
        have h01 : w₁.val = 0 ∨ w₁.val = 1 := by omega
        rcases h01 with h0 | h1
        · exact Or.inl (congrArg Sum.inl (Fin.ext h0))
        · exact Or.inr (congrArg Sum.inl (Fin.ext h1))
      exact hmk k hk_ne (hk.symm ▸ hw₁_J)
    · rfl

/-- Despite weak irreducibility, the `3`-uniform single-auxiliary uplift tensor of
`SimpleGraph.disjointK2K3` (`p = ![1]`, unit weight) admits no strictly positive unnormalized
$\mathcal{Z}$-eigenvector for any eigenvalue. -/
theorem not_exists_pos_zEigenpair_uplift_disjointK2K3 :
    ∀ (lamTil : ℝ) (cTil : Fin 5 ⊕ Fin 1 → ℝ),
      cTil ∈ Hypermatrix.posOrthant (Fin 5 ⊕ Fin 1) →
      ¬ (multiUpliftTensor disjointK2K3 (![1] : Fin 1 → ℕ) 1).IsZEigenpair lamTil cTil := by
  intro lamTil cTil hpos hz
  have hp : ∀ k : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) k := fun k ↦ by fin_cases k; decide
  have hEdge : ∃ u v : Fin 5, disjointK2K3.Adj u v :=
    ⟨0, 1, Or.inl ⟨by decide, by decide, by decide⟩⟩
  obtain ⟨lam, -, -, heigV, -⟩ :=
    (pos_zEigenpair_multiUpliftTensor_iff disjointK2K3 hEdge hp zero_lt_one hpos lamTil).mp hz
  have h0 := congrFun heigV 0
  have h1 := congrFun heigV 1
  have h2 := congrFun heigV 2
  have h3 := congrFun heigV 3
  have h4 := congrFun heigV 4
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, SimpleGraph.adjMatrix_apply,
    disjointK2K3_adj_iff, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at h0 h1 h2 h3 h4
  norm_num at h0 h1 h2 h3 h4
  have hc0 : 0 < cTil (Sum.inl 0) := hpos (Sum.inl 0)
  have hc1 : 0 < cTil (Sum.inl 1) := hpos (Sum.inl 1)
  have hc2 : 0 < cTil (Sum.inl 2) := hpos (Sum.inl 2)
  have hc3 : 0 < cTil (Sum.inl 3) := hpos (Sum.inl 3)
  have hc4 : 0 < cTil (Sum.inl 4) := hpos (Sum.inl 4)
  have hlam1 : lam = 1 := by
    have hsum01 : cTil (Sum.inl 0) + cTil (Sum.inl 1) =
        lam * (cTil (Sum.inl 0) + cTil (Sum.inl 1)) := by linarith
    nlinarith
  have hlam2 : lam = 2 := by
    have hsum234 : 2 * (cTil (Sum.inl 2) + cTil (Sum.inl 3) + cTil (Sum.inl 4)) =
        lam * (cTil (Sum.inl 2) + cTil (Sum.inl 3) + cTil (Sum.inl 4)) := by linarith
    nlinarith
  linarith

/-- The disconnected `4`-vertex simple graph `K₂ ⊔ K₂` on `Fin 4` with edges `{0, 1}` and
`{2, 3}`. -/
def disjointK2K2 : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> tauto⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩

/-- Decidability of adjacency in `SimpleGraph.disjointK2K2`. -/
instance : DecidableRel disjointK2K2.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
    (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private lemma disjointK2K2_adj_iff (i j : Fin 4) :
    disjointK2K2.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) := Iff.rfl

/-- The `3`-uniform single-auxiliary uplift tensor of `SimpleGraph.disjointK2K2` (`p = ![1]`, unit
weight) is weakly irreducible. -/
theorem isWeaklyIrreducible_uplift_disjointK2K2 :
    (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsWeaklyIrreducible := by
  refine isWeaklyIrreducible_singleAux_uplift_of_forall_adj disjointK2K2 fun v ↦ ?_
  fin_cases v
  · exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨0, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · exact ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  · exact ⟨2, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩

private lemma disjointK2K2_family_zEigenpair {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let c : Fin 4 ⊕ Fin 1 → ℝ := fun x ↦
      match x with
      | Sum.inl 0 => a
      | Sum.inl 1 => a
      | Sum.inl 2 => b
      | Sum.inl 3 => b
      | Sum.inr _ => Real.sqrt (a ^ 2 + b ^ 2)
    c ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) ∧
      (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZEigenpair
        (2 * Real.sqrt (a ^ 2 + b ^ 2)) c := by
  dsimp only
  let c : Fin 4 ⊕ Fin 1 → ℝ := fun x ↦
    match x with
    | Sum.inl 0 => a
    | Sum.inl 1 => a
    | Sum.inl 2 => b
    | Sum.inl 3 => b
    | Sum.inr _ => Real.sqrt (a ^ 2 + b ^ 2)
  have hc_pos : c ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) := fun x ↦ by
    cases x with
    | inl i =>
      fin_cases i
      · exact ha
      · exact ha
      · exact hb
      · exact hb
    | inr _ => exact Real.sqrt_pos.mpr (by positivity)
  have hp : ∀ k : Fin 1, 1 ≤ (![1] : Fin 1 → ℕ) k := fun k ↦ by fin_cases k; decide
  have hEdge : ∃ u v : Fin 4, disjointK2K2.Adj u v := ⟨0, 1, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨hc_pos, ?_⟩
  change (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZEigenpair
    (2 * Real.sqrt (a ^ 2 + b ^ 2)) c
  rw [pos_zEigenpair_multiUpliftTensor_iff disjointK2K2 hEdge hp zero_lt_one hc_pos]
  refine ⟨1, zero_lt_one, ?_, ?_, fun k ↦ ?_⟩
  · have hΩ : omegaFactor (![1] : Fin 1 → ℕ) = 2 := by rw [omegaFactor_def]; simp
    rw [hΩ, Fin.prod_univ_one]; simp [c]
  · funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, SimpleGraph.adjMatrix_apply,
      disjointK2K2_adj_iff, one_smul, Function.comp_apply]
    fin_cases i <;> simp [c]
  · have hdot : (c ∘ Sum.inl) ⬝ᵥ (c ∘ Sum.inl) = 2 * (a ^ 2 + b ^ 2) := by
      simp only [dotProduct, Function.comp_apply, Fin.sum_univ_four, c]; ring
    rw [hdot]
    fin_cases k
    simp only [Fin.zero_eta, c, Matrix.cons_val_fin_one, Nat.cast_one]
    congr 1; ring

/-- Despite weak irreducibility, the `3`-uniform single-auxiliary uplift tensor of
`SimpleGraph.disjointK2K2` (`p = ![1]`, unit weight) admits at least two distinct strictly
positive `Z₂`-eigenvectors. -/
theorem exists_two_pos_z2Eigenpair_uplift_disjointK2K2 :
    ∃ (c₁ c₂ : Fin 4 ⊕ Fin 1 → ℝ) (lam₁ lam₂ : ℝ),
      c₁ ≠ c₂ ∧
      c₁ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) ∧
      c₂ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) ∧
      (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZ2Eigenpair lam₁ c₁ ∧
      (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZ2Eigenpair lam₂ c₂ := by
  have ha1 : (0 : ℝ) < (Real.sqrt 6)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have ha2 : (0 : ℝ) < (Real.sqrt 15)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hb2 : (0 : ℝ) < 2 * (Real.sqrt 15)⁻¹ := by positivity
  obtain ⟨hp1, hz1⟩ := disjointK2K2_family_zEigenpair ha1 ha1
  obtain ⟨hp2, hz2⟩ := disjointK2K2_family_zEigenpair ha2 hb2
  refine ⟨_, _, _, _, ?_, hp1, hp2, ⟨?_, hz1.2⟩, ⟨?_, hz2.2⟩⟩
  · intro heq
    have h0 := congrFun heq (Sum.inl 0)
    dsimp only at h0
    have hsq : ((Real.sqrt 6)⁻¹) ^ 2 = ((Real.sqrt 15)⁻¹) ^ 2 := congrArg (· ^ 2) h0
    rw [inv_pow, inv_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_one]
    dsimp only
    have h6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = 1 / 6 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsum : (Real.sqrt 6)⁻¹ ^ 2 + (Real.sqrt 6)⁻¹ ^ 2 = 1 / 3 := by
      rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsum, Real.mul_self_sqrt (by norm_num), h6]
    norm_num
  · rw [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_four, Fin.sum_univ_one]
    dsimp only
    have h15 : (Real.sqrt 15)⁻¹ * (Real.sqrt 15)⁻¹ = 1 / 15 := by
      rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hsum : (Real.sqrt 15)⁻¹ ^ 2 + (2 * (Real.sqrt 15)⁻¹) ^ 2 = 1 / 3 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hsum, Real.mul_self_sqrt (by norm_num)]
    nlinarith [h15]

/-- Despite weak irreducibility, the `3`-uniform single-auxiliary uplift tensor of
`SimpleGraph.disjointK2K2` (`p = ![1]`, unit weight) admits at least two distinct strictly
positive `Z₁`-eigenvectors. -/
theorem exists_two_pos_z1Eigenpair_uplift_disjointK2K2 :
    ∃ (c₁ c₂ : Fin 4 ⊕ Fin 1 → ℝ) (lam₁ lam₂ : ℝ),
      c₁ ≠ c₂ ∧
      c₁ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) ∧
      c₂ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) ∧
      (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZ1Eigenpair lam₁ c₁ ∧
      (multiUpliftTensor disjointK2K2 (![1] : Fin 1 → ℕ) 1).IsZ1Eigenpair lam₂ c₂ := by
  obtain ⟨hp1, hz1⟩ := disjointK2K2_family_zEigenpair (a := 1) (b := 1) zero_lt_one zero_lt_one
  obtain ⟨hp2, hz2⟩ := disjointK2K2_family_zEigenpair (a := 1) (b := 2) zero_lt_one two_pos
  set v₁ : Fin 4 ⊕ Fin 1 → ℝ := fun x ↦
    match x with
    | Sum.inl 0 => 1 | Sum.inl 1 => 1 | Sum.inl 2 => 1 | Sum.inl 3 => 1
    | Sum.inr _ => Real.sqrt ((1 : ℝ) ^ 2 + 1 ^ 2)
  set v₂ : Fin 4 ⊕ Fin 1 → ℝ := fun x ↦
    match x with
    | Sum.inl 0 => 1 | Sum.inl 1 => 1 | Sum.inl 2 => 2 | Sum.inl 3 => 2
    | Sum.inr _ => Real.sqrt ((1 : ℝ) ^ 2 + 2 ^ 2)
  have hS1_pos : 0 < ∑ x : Fin 4 ⊕ Fin 1, v₁ x :=
    Finset.sum_pos (fun x _ ↦ hp1 x) Finset.univ_nonempty
  have hS2_pos : 0 < ∑ x : Fin 4 ⊕ Fin 1, v₂ x :=
    Finset.sum_pos (fun x _ ↦ hp2 x) Finset.univ_nonempty
  set c₁ := (∑ x, v₁ x)⁻¹ • v₁
  set c₂ := (∑ x, v₂ x)⁻¹ • v₂
  have hc1_pos : c₁ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) :=
    fun x ↦ mul_pos (inv_pos.mpr hS1_pos) (hp1 x)
  have hc2_pos : c₂ ∈ Hypermatrix.posOrthant (Fin 4 ⊕ Fin 1) :=
    fun x ↦ mul_pos (inv_pos.mpr hS2_pos) (hp2 x)
  have hl1_1 : ∑ x : Fin 4 ⊕ Fin 1, |c₁ x| = 1 := by
    rw [Finset.sum_congr rfl fun x _ ↦ abs_of_pos (hc1_pos x)]
    simp only [c₁, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS1_pos.ne']
  have hl1_2 : ∑ x : Fin 4 ⊕ Fin 1, |c₂ x| = 1 := by
    rw [Finset.sum_congr rfl fun x _ ↦ abs_of_pos (hc2_pos x)]
    simp only [c₂, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hS2_pos.ne']
  have hs1 := hz1.smul (by decide : 2 ≤ (∑ k : Fin 1, (![1] : Fin 1 → ℕ) k) + 2)
    (inv_ne_zero hS1_pos.ne')
  have hs2 := hz2.smul (by decide : 2 ≤ (∑ k : Fin 1, (![1] : Fin 1 → ℕ) k) + 2)
    (inv_ne_zero hS2_pos.ne')
  refine ⟨c₁, c₂, _, _, ?_, hc1_pos, hc2_pos, ⟨hl1_1, hs1.2⟩, ⟨hl1_2, hs2.2⟩⟩
  intro heq
  have h0' : (∑ x, v₁ x)⁻¹ = (∑ x, v₂ x)⁻¹ :=
    by simpa [c₁, c₂, v₁, v₂] using congrFun heq (Sum.inl 0)
  have h2' : (∑ x, v₁ x)⁻¹ = (∑ x, v₂ x)⁻¹ * 2 :=
    by simpa [c₁, c₂, v₁, v₂] using congrFun heq (Sum.inl 2)
  have hpos_inv : 0 < (∑ x, v₂ x)⁻¹ := inv_pos.mpr hS2_pos
  linarith

end DisconnectedCounterexamples

end SimpleGraph

end Papers.arxiv_2310_20335
