module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro H. G. Lugão, Renato Portugal,
   "Quantum search by continuous-time quantum walk on t-designs", arXiv:2310.14141 (v1),
   https://arxiv.org/abs/2310.14141v1, DOI: https://doi.org/10.1007/s11128-024-04355-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_14141.QuantumSearchCore
public import Papers.arxiv_2310_14141.SpectralDecomposition

/-!
# Cross-Part Resolvent Sums and Balanced `(m, d)`-Bipartite-Regular Marked Sets

Formalizes the cross-part resolvent sums (`S^{(1)}` and `S^{(2)}`), `2 × 2` cross-part secular
matrix determinant and all-ones eigenvector, balanced `(m, d)`-bipartite-regular marked subsets
`W = W_V ∪ W_B`, explicit secular row-sum reduction, spectral discrepancy bound, and secular
eigenvector correspondence for Section 3.2 Cases 1–2 (`sn-article.tex:337–397`) and
"More general cases" (`sn-article.tex:479–486`) of Lugão and Portugal (arXiv:2310.14141v1).

## Main declarations

- `secularSumOne_inl_inr_eq`, `secularSumTwo_inl_inr_eq`, `det_pair_symm_eq`,
  `overlap_eigenvector_pair_sub_eq_zero`, `secularMatrix_pair_crossPart_det_and_mulVec`.
- `IsBalancedBipartiteRegular`, `bipartiteMarkedSet`, `bipartiteRegular_le`, `bipartiteWeights`,
  `bipartiteWeights_nonneg`, `abs_bipartite_discrepancy_le`, `bipartite_gamma_numer_pos`,
  `isSpectrallyRowBalanced_bipartiteMarkedSet`, `secularMatrix_bipartiteMarkedSet_mulVec_ones`,
  `exists_bipartite_eigenvector_of_secular_root`.

## Source correspondence

Corresponds to Section 3.2 Cases 1–2 (`sn-article.tex:337–397`) and "More general cases"
(`sn-article.tex:479–486`) of `sn-article.tex`.
-/

public section

namespace Papers.arxiv_2310_14141

open scoped Finset Matrix ComplexConjugate

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by
  rcases i with ⟨_ | _ | _ | _ | n, hn⟩; exacts [h0, h1, h2, h3, by omega]

private lemma sym_design_facts {V : Type*} [Fintype V] {t v k l : ℕ} {B : Finset (Finset V)}
    (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l) (hsym : #B = v) :
    2 ≤ k ∧ 3 ≤ v ∧ 0 < (k : ℝ) ∧ 0 < (v : ℝ) ∧
      0 ≤ (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) ∧
      0 < Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) ∧
      0 < (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ) ∧
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) < (k : ℝ) := by
  obtain ⟨hk2, hv3⟩ := symmetric_two_le_blockSize ht htv hB hsym
  have hr := symmetric_replication_eq_blockSize ht htv hB hsym
  have hlt := (symmetric_pairCount_pos_and_lt ht htv hB hsym).2
  have hsq := symmetric_sq_sub_eq ht htv hB hsym
  have hdiff : 0 < (designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ) := by
    rw [hr]; exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  exact ⟨hk2, hv3, Nat.cast_pos.mpr (by omega), Nat.cast_pos.mpr (by omega), hdiff.le,
    Real.sqrt_pos.mpr hdiff, by linarith [hsq.2.1], hsq.2.2⟩

/-! ### 1. Cross-Part Resolvent Sums, Explicit Entries, and `2 × 2` Secular Determinant -/

section CrossPartResolvent

private lemma secularSumOne_symm {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (hE : ∀ i : Fin 4, (E i).IsSymm) (u w : V) : secularSumOne φ E u w = secularSumOne φ E w u := by
  rw [secularSumOne_def, secularSumOne_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.transpose_apply (E l.succ) w u, (hE _).eq]

private lemma secularSumTwo_symm {V : Type*} (φ : Fin 4 → ℝ) (E : Fin 4 → Matrix V V ℝ)
    (hE : ∀ i : Fin 4, (E i).IsSymm) (u w : V) : secularSumTwo φ E u w = secularSumTwo φ E w u := by
  rw [secularSumTwo_def, secularSumTwo_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← Matrix.transpose_apply (E l.succ) w u, (hE _).eq]

/-- Closed-form evaluation of `S^{(1)}_{(p, β)}` across opposite parts (`Sum.inl p`, `Sum.inr β`)
of the Levi graph of a symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem secularSumOne_inl_inr_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (p : V) (β : B) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      ((v : ℝ) * (if p ∈ β then 1 else 0) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 -
          (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ))) -
        1 / (4 * (v : ℝ) * (k : ℝ)) := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  rw [secularSumOne_def, Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, designSpectralProj_one, designSpectralProj_two,
    designSpectralProj_three, projMid_apply_inl_inr, projNegMid_apply_inl_inr,
    projNegTop_apply_inl_inr, designOffDiagBlock_apply, sub_neg_eq_add]
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  have hd : (k : ℝ) ^ 2 - s ^ 2 = (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
      (designPairCount t v k l : ℝ) := by rw [Real.sq_sqrt hdiff]; ring
  have h1 : (k : ℝ) - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : (k : ℝ) + s ≠ 0 := by linarith [hs_pos]
  rw [← hd] at hden ⊢
  split_ifs <;> (field_simp [hv_pos.ne', hk_pos.ne', hs_pos.ne', h1, h2, hden.ne']; ring)

/-- Symmetric evaluation of `S^{(1)}_{(β, p)}` across opposite parts. -/
theorem secularSumOne_inr_inl_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (β : B) (p : V) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inr β) (Sum.inl p) =
      ((v : ℝ) * (if p ∈ β then 1 else 0) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 -
          (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ))) -
        1 / (4 * (v : ℝ) * (k : ℝ)) :=
  (secularSumOne_symm _ _ (designSpectralProj_isSymm B t v k l) _ _).trans
    (secularSumOne_inl_inr_eq ht htv hB hsym p β)

/-- Case 1 specialization (`p ∈ β`, adjacent) of `secularSumOne_inl_inr_eq`. -/
theorem secularSumOne_inl_inr_of_mem {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {p : V} {β : B} (hp : p ∈ β) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      ((v : ℝ) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ)) := by
  rw [secularSumOne_inl_inr_eq ht htv hB hsym p β, ite_eq_left_iff.mpr (absurd hp), mul_one]

/-- Case 2 specialization (`p ∉ β`, non-adjacent) of `secularSumOne_inl_inr_eq`. -/
theorem secularSumOne_inl_inr_of_notMem {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {p : V} {β : B} (hp : p ∉ β) :
    secularSumOne (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      -(k : ℝ) / ((v : ℝ) * ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ))) - 1 / (4 * (v : ℝ) * (k : ℝ)) := by
  rw [secularSumOne_inl_inr_eq ht htv hB hsym p β, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
    mul_zero, zero_sub]

/-- Closed-form evaluation of `S^{(2)}_{(p, β)}` across opposite parts (`Sum.inl p`, `Sum.inr β`)
of the Levi graph of a symmetric `t`-design (`2 ≤ t ≤ v`, `#B = v`). -/
theorem secularSumTwo_inl_inr_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (p : V) (β : B) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      2 * (k : ℝ) * ((v : ℝ) * (if p ∈ β then 1 else 0) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 -
          (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)) ^ 2) -
        1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  obtain ⟨_, _, hk_pos, hv_pos, hdiff, hs_pos, hden, hlt⟩ := sym_design_facts ht htv hB hsym
  rw [secularSumTwo_def, Fin.sum_univ_three, show (Fin.succ 0 : Fin 4) = 1 from rfl,
    show (Fin.succ 1 : Fin 4) = 2 from rfl, show (Fin.succ 2 : Fin 4) = 3 from rfl]
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, designSpectralProj_one, designSpectralProj_two,
    designSpectralProj_three, projMid_apply_inl_inr, projNegMid_apply_inl_inr,
    projNegTop_apply_inl_inr, designOffDiagBlock_apply, sub_neg_eq_add]
  set s := Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ))
  have hd : (k : ℝ) ^ 2 - s ^ 2 = (k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
      (designPairCount t v k l : ℝ) := by rw [Real.sq_sqrt hdiff]; ring
  have h1 : (k : ℝ) - s ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have h2 : (k : ℝ) + s ≠ 0 := by linarith [hs_pos]
  rw [← hd] at hden ⊢
  split_ifs <;> (field_simp [hv_pos.ne', hk_pos.ne', hs_pos.ne', h1, h2, hden.ne']; ring)

/-- Symmetric evaluation of `S^{(2)}_{(β, p)}` across opposite parts. -/
theorem secularSumTwo_inr_inl_eq {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (β : B) (p : V) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inr β) (Sum.inl p) =
      2 * (k : ℝ) * ((v : ℝ) * (if p ∈ β then 1 else 0) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 -
          (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)) ^ 2) -
        1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) :=
  (secularSumTwo_symm _ _ (designSpectralProj_isSymm B t v k l) _ _).trans
    (secularSumTwo_inl_inr_eq ht htv hB hsym p β)

/-- Case 1 specialization (`p ∈ β`, adjacent) of `secularSumTwo_inl_inr_eq`. -/
theorem secularSumTwo_inl_inr_of_mem {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {p : V} {β : B} (hp : p ∈ β) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      2 * (k : ℝ) * ((v : ℝ) - (k : ℝ)) / ((v : ℝ) * ((k : ℝ) ^ 2 -
          (designReplication t v k l : ℝ) + (designPairCount t v k l : ℝ)) ^ 2) -
        1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  rw [secularSumTwo_inl_inr_eq ht htv hB hsym p β, ite_eq_left_iff.mpr (absurd hp), mul_one]

/-- Case 2 specialization (`p ∉ β`, non-adjacent) of `secularSumTwo_inl_inr_eq`. -/
theorem secularSumTwo_inl_inr_of_notMem {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {p : V} {β : B} (hp : p ∉ β) :
    secularSumTwo (designEigenvalue t v k l) (designSpectralProj V B t v k l)
        (Sum.inl p) (Sum.inr β) =
      -2 * (k : ℝ) ^ 2 / ((v : ℝ) * ((k : ℝ) ^ 2 - (designReplication t v k l : ℝ) +
          (designPairCount t v k l : ℝ)) ^ 2) - 1 / (8 * (v : ℝ) * (k : ℝ) ^ 2) := by
  rw [secularSumTwo_inl_inr_eq ht htv hB hsym p β, ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
    mul_zero, zero_sub]; ring

private noncomputable def pairEquiv {α : Type*} [DecidableEq α] {W : Finset α} {w₁ w₂ : α}
    (hne : w₁ ≠ w₂) (hW : W = {w₁, w₂}) : Fin 2 ≃ W where
  toFun i := if i = 0 then ⟨w₁, hW ▸ by simp⟩ else ⟨w₂, hW ▸ by simp⟩
  invFun w := if w.1 = w₁ then 0 else 1
  left_inv i := by fin_cases i <;> simp [hne.symm]
  right_inv w := by
    rcases Finset.mem_insert.mp (hW ▸ w.2 : w.1 ∈ ({w₁, w₂} : Finset α)) with h1 | h2
    · ext; simp [h1]
    · ext; simp [Finset.mem_singleton.mp h2, hne.symm]

/-- `2 × 2` symmetric determinant factorization `det A = (a + b) * (a - b)` for `W = {w₁, w₂}`. -/
theorem det_pair_symm_eq {α : Type*} [DecidableEq α] {W : Finset α} {w₁ w₂ : α}
    (hne : w₁ ≠ w₂) (hW : W = {w₁, w₂}) (A : Matrix W W ℝ) (a b : ℝ)
    (hdiag : ∀ w : W, A w w = a) (hoff : ∀ w w' : W, w ≠ w' → A w w' = b) :
    A.det = (a + b) * (a - b) := by
  let e := pairEquiv hne hW
  have he01 : e 0 ≠ e 1 := e.injective.ne (by decide)
  rw [(Matrix.det_reindex_self e.symm A).symm, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
  rw [hdiag (e 0), hdiag (e 1), hoff (e 0) (e 1) he01, hoff (e 1) (e 0) he01.symm]; ring

/-- The `(1, -1)` vector on `W = {w₁, w₂}` yields zero overlap with the uniform initial state. -/
theorem overlap_eigenvector_pair_sub_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {φ : Fin 4 → ℝ} {E : Fin 4 → Matrix V V ℝ}
    (hdecomp : IsSpectralDecomp4 G φ E)
    (hE0 : E 0 = (Fintype.card V : ℝ)⁻¹ • Matrix.of fun _ _ ↦ 1) (γ lam : ℝ)
    {w₁ w₂ : V} (hne : w₁ ≠ w₂) {W : Finset V} (hW : W = {w₁, w₂}) (u : W → ℝ)
    (hu₁ : u ⟨w₁, hW ▸ by simp⟩ = 1) (hu₂ : u ⟨w₂, hW ▸ by simp⟩ = -1) :
    uniformInitialState V ⬝ᵥ
        (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W u) = 0 := by
  rw [(overlap_eigenvector_uniform hdecomp hE0 γ lam W u).1]
  let e := pairEquiv hne hW
  have hsum : ∑ w : W, u w = 0 := by
    rw [← Fintype.sum_equiv e (fun i ↦ u (e i)) u (fun _ ↦ rfl), Fin.sum_univ_two,
      show e 0 = ⟨w₁, hW ▸ by simp⟩ from by simp [e, pairEquiv],
      show e 1 = ⟨w₂, hW ▸ by simp⟩ from by simp [e, pairEquiv], hu₁, hu₂]; ring
  rw [hsum, mul_zero]

/-- Explicit common diagonal entry `(Λ_λ)_{w, w}` of `secularMatrix` for `designSpectralProj`. -/
noncomputable def bipartiteSecularDiag (v k r lam2 : ℕ) (γ lam : ℝ) : ℝ :=
  1 + (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
    ((2 : ℝ)⁻¹ * (1 - (v : ℝ)⁻¹)) / (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    ((2 : ℝ)⁻¹ * (1 - (v : ℝ)⁻¹)) / (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    (2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ))

/-- Definitional unfolding of `bipartiteSecularDiag`. -/
theorem bipartiteSecularDiag_def (v k r lam2 : ℕ) (γ lam : ℝ) :
    bipartiteSecularDiag v k r lam2 γ lam = 1 + (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
      ((2 : ℝ)⁻¹ * (1 - (v : ℝ)⁻¹)) / (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      ((2 : ℝ)⁻¹ * (1 - (v : ℝ)⁻¹)) / (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      (2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ)) := by rfl

/-- Explicit adjacent cross-part entry `a = (Λ_λ)_{w, w'}` of `secularMatrix`
(`sn-article.tex:482`). -/
noncomputable def bipartiteSecularAdj (v k r lam2 : ℕ) (γ lam : ℝ) : ℝ :=
  (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
    ((2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * ((v : ℝ) - (k : ℝ)))) /
      (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    (-(2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * ((v : ℝ) - (k : ℝ)))) /
      (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) + -(2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ))

/-- Definitional unfolding of `bipartiteSecularAdj`. -/
theorem bipartiteSecularAdj_def (v k r lam2 : ℕ) (γ lam : ℝ) :
    bipartiteSecularAdj v k r lam2 γ lam = (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
      ((2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * ((v : ℝ) - (k : ℝ)))) /
        (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      (-(2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * ((v : ℝ) - (k : ℝ)))) /
        (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      -(2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ)) := by rfl

/-- Explicit non-adjacent cross-part entry `b = (Λ_λ)_{w, w'}` of `secularMatrix`
(`sn-article.tex:482`). -/
noncomputable def bipartiteSecularNonadj (v k r lam2 : ℕ) (γ lam : ℝ) : ℝ :=
  (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
    ((2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * -(k : ℝ))) /
      (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    (-(2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * -(k : ℝ))) /
      (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) + -(2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ))

/-- Definitional unfolding of `bipartiteSecularNonadj`. -/
theorem bipartiteSecularNonadj_def (v k r lam2 : ℕ) (γ lam : ℝ) :
    bipartiteSecularNonadj v k r lam2 γ lam = (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
      ((2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * -(k : ℝ))) /
        (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      (-(2 : ℝ)⁻¹ * (((v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)))⁻¹ * -(k : ℝ))) /
        (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      -(2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ)) := by rfl

/-- Explicit distinct same-part entry `c = (Λ_λ)_{w, w'}` of `secularMatrix`
(`sn-article.tex:482`). -/
noncomputable def bipartiteSecularSame (v k r lam2 : ℕ) (γ lam : ℝ) : ℝ :=
  (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
    ((2 : ℝ)⁻¹ * -(v : ℝ)⁻¹) / (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    ((2 : ℝ)⁻¹ * -(v : ℝ)⁻¹) / (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
    (2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ))

/-- Definitional unfolding of `bipartiteSecularSame`. -/
theorem bipartiteSecularSame_def (v k r lam2 : ℕ) (γ lam : ℝ) :
    bipartiteSecularSame v k r lam2 γ lam = (2 * (v : ℝ))⁻¹ / (lam + γ * (k : ℝ)) +
      ((2 : ℝ)⁻¹ * -(v : ℝ)⁻¹) / (lam + γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      ((2 : ℝ)⁻¹ * -(v : ℝ)⁻¹) / (lam - γ * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) +
      (2 * (v : ℝ))⁻¹ / (lam - γ * (k : ℝ)) := by rfl

private lemma secularMatrix_design_symm {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (γ lam : ℝ) (W : Finset (V ⊕ B)) (w w' : W) :
    secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W w w' =
      secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W w' w := by
  simp only [secularMatrix_apply, eq_comm (a := w) (b := w')]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Matrix.transpose_apply (designSpectralProj V B t v k l i) w'.1 w.1,
      (designSpectralProj_isSymm B t v k l i).eq]

private lemma secularMatrix_design_samePart_eq {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (γ lam : ℝ) (W : Finset (V ⊕ B)) {w w' : W}
    (hsame : w.1.isLeft = w'.1.isLeft) :
    secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W w w' =
      if w = w' then
        bipartiteSecularDiag v k (designReplication t v k l) (designPairCount t v k l) γ lam
      else
        bipartiteSecularSame v k (designReplication t v k l) (designPairCount t v k l) γ lam := by
  rw [secularMatrix_apply, Fin.sum_univ_four]
  rcases w with ⟨p₁ | β₁, hw₁⟩ <;> rcases w' with ⟨p₂ | β₂, hw₂⟩ <;>
    simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
      designEigenvalue_three, designSpectralProj_zero, designSpectralProj_one,
      designSpectralProj_two, designSpectralProj_three, projTop_apply_inl_inl,
      projTop_apply_inr_inr, projMid_apply_inl_inl, projMid_apply_inr_inr,
      projNegMid_apply_inl_inl, projNegMid_apply_inr_inr, projNegTop_apply_inl_inl,
      projNegTop_apply_inr_inr, projOrthAllOnes_apply, mul_neg, ← sub_eq_add_neg] at hsame ⊢
  · by_cases hp : p₁ = p₂
    · subst hp; simp only [ite_true, bipartiteSecularDiag_def]; ring
    · simp only [Subtype.ext_iff, Sum.inl.injEq, hp, ite_false, zero_sub, zero_add,
        bipartiteSecularSame_def]
  · simp at hsame
  · simp at hsame
  · by_cases hβ : β₁ = β₂
    · subst hβ; simp only [ite_true, bipartiteSecularDiag_def]; ring
    · simp only [Subtype.ext_iff, Sum.inr.injEq, hβ, ite_false, zero_sub, zero_add,
        bipartiteSecularSame_def]

private lemma secularMatrix_design_inl_inr_eq {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (t v k l : ℕ) (γ lam : ℝ) (W : Finset (V ⊕ B)) {w w' : W} {p : V} {β : B}
    (hw : w.1 = Sum.inl p) (hw' : w'.1 = Sum.inr β) :
    secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W w w' =
      if p ∈ β then
        bipartiteSecularAdj v k (designReplication t v k l) (designPairCount t v k l) γ lam
      else
        bipartiteSecularNonadj
          v k (designReplication t v k l) (designPairCount t v k l) γ lam := by
  have hne : w ≠ w' := fun h ↦ by cases h; rw [hw] at hw'; cases hw'
  rw [secularMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), zero_add,
    Fin.sum_univ_four, hw, hw']
  simp only [designEigenvalue_zero, designEigenvalue_one, designEigenvalue_two,
    designEigenvalue_three, designSpectralProj_zero, designSpectralProj_one,
    designSpectralProj_two, designSpectralProj_three, projTop_apply_inl_inr,
    projMid_apply_inl_inr, projNegMid_apply_inl_inr, projNegTop_apply_inl_inr,
    designOffDiagBlock_apply, mul_neg, ← sub_eq_add_neg]
  by_cases hp : p ∈ β
  · simp only [hp, ite_true, neg_add_eq_sub, bipartiteSecularAdj_def]
  · simp only [hp, ite_false, add_zero, bipartiteSecularNonadj_def]

/-- `2 × 2` cross-part secular determinant and uniform eigenvector identity
(`sn-article.tex:349–355`) for `W = {Sum.inl p, Sum.inr β}`: `det Λ = (a + b) * (a - b)` and
`Λ *ᵥ 1 = (a + b) • 1`, where `a` is the common diagonal entry `Λ_{w, w}` and `b` is the
cross-part entry `Λ_{p, β}`. -/
theorem secularMatrix_pair_crossPart_det_and_mulVec {V : Type*} [DecidableEq V] {t v k l : ℕ}
    (B : Finset (Finset V)) (p : V) (β : B) (γ lam : ℝ) :
    let W : Finset (V ⊕ B) := {Sum.inl p, Sum.inr β}
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let Λ := secularMatrix (designEigenvalue t v k l) (designSpectralProj V B t v k l) γ lam W
    let a := bipartiteSecularDiag v k r lam2 γ lam
    let b := if p ∈ β then bipartiteSecularAdj v k r lam2 γ lam
      else bipartiteSecularNonadj v k r lam2 γ lam
    W.card = 2 ∧ (∀ w : W, Λ w w = a) ∧
      Λ ⟨Sum.inl p, by simp [W]⟩ ⟨Sum.inr β, by simp [W]⟩ = b ∧
      Λ.det = (a + b) * (a - b) ∧
      Λ *ᵥ (fun _ : W ↦ (1 : ℝ)) = (a + b) • (fun _ : W ↦ (1 : ℝ)) := by
  intro W r lam2 Λ a b
  have hdiag : ∀ w : W, Λ w w = a := fun w ↦ by
    dsimp only [Λ, a, r, lam2]
    rw [secularMatrix_design_samePart_eq B t v k l γ lam W (w := w) (w' := w) rfl,
      ite_eq_left_iff.mpr (absurd rfl)]
  have hpβ : Λ ⟨Sum.inl p, by simp [W]⟩ ⟨Sum.inr β, by simp [W]⟩ = b := by
    dsimp only [Λ, b, r, lam2]; exact secularMatrix_design_inl_inr_eq B t v k l γ lam W rfl rfl
  have hoff : ∀ w w' : W, w ≠ w' → Λ w w' = b := fun w w' hne ↦ by
    dsimp only [Λ, b, r, lam2]
    rcases Finset.mem_insert.mp w.2 with hw | hw <;>
      rcases Finset.mem_insert.mp w'.2 with hw' | hw'
    · exact absurd (Subtype.ext (hw.trans hw'.symm)) hne
    · exact secularMatrix_design_inl_inr_eq B t v k l γ lam W hw (Finset.mem_singleton.mp hw')
    · rw [secularMatrix_design_symm B t v k l γ lam W]
      exact secularMatrix_design_inl_inr_eq B t v k l γ lam W hw' (Finset.mem_singleton.mp hw)
    · exact absurd (Subtype.ext ((Finset.mem_singleton.mp hw).trans
        (Finset.mem_singleton.mp hw').symm)) hne
  have hmul : Λ *ᵥ (fun _ : W ↦ (1 : ℝ)) = (a + b) • (fun _ : W ↦ (1 : ℝ)) := by
    let e := pairEquiv (α := V ⊕ B) (W := W) (Sum.inl_ne_inr (a := p) (b := β)) rfl
    have he01 : e 0 ≠ e 1 := e.injective.ne (by decide)
    ext w; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [← Fintype.sum_equiv e (fun i ↦ Λ w (e i)) (fun w' ↦ Λ w w') (fun _ ↦ rfl),
      Fin.sum_univ_two]
    rcases Finset.mem_insert.mp w.2 with hw | hw
    · have hw0 : w = e 0 := Subtype.ext (hw.trans (by simp [e, pairEquiv]))
      rw [hw0, hdiag (e 0), hoff (e 0) (e 1) he01]
    · have hw1 : w = e 1 :=
        Subtype.ext ((Finset.mem_singleton.mp hw).trans (by simp [e, pairEquiv]))
      rw [hw1, hoff (e 1) (e 0) he01.symm, hdiag (e 1), add_comm]
  exact ⟨Finset.card_pair Sum.inl_ne_inr, hdiag, hpβ,
    det_pair_symm_eq Sum.inl_ne_inr rfl Λ a b hdiag hoff, hmul⟩

end CrossPartResolvent

/-! ### 2. Balanced `(m, d)`-Bipartite-Regular Marked Sets & Spectral Row Balance -/

section BalancedBipartiteRegular

/-- A pair `(W_V, W_B)` is balanced `(m, d)`-bipartite-regular if `#W_V = #W_B = m`, every point
in `W_V` lies in `d` blocks of `W_B`, and every block in `W_B` contains `d` points of `W_V`. -/
def IsBalancedBipartiteRegular {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) (m d : ℕ) : Prop :=
  #W_V = m ∧ #W_B = m ∧
    (∀ p ∈ W_V, #(W_B.filter (p ∈ ·)) = d) ∧ (∀ β ∈ W_B, #(W_V.filter (· ∈ β)) = d)

/-- Definitional characterization of `IsBalancedBipartiteRegular`. -/
theorem isBalancedBipartiteRegular_def {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) (m d : ℕ) :
    IsBalancedBipartiteRegular B W_V W_B m d ↔ #W_V = m ∧ #W_B = m ∧
      (∀ p ∈ W_V, #(W_B.filter (p ∈ ·)) = d) ∧ (∀ β ∈ W_B, #(W_V.filter (· ∈ β)) = d) := by rfl

/-- Simplification characterization of `IsBalancedBipartiteRegular`. -/
@[simp, grind =]
theorem isBalancedBipartiteRegular_iff {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) (m d : ℕ) :
    IsBalancedBipartiteRegular B W_V W_B m d ↔ #W_V = m ∧ #W_B = m ∧
      (∀ p ∈ W_V, #(W_B.filter (fun β ↦ p ∈ β.1)) = d) ∧
      (∀ β ∈ W_B, #(W_V.filter (· ∈ β.1)) = d) := by rfl

/-- Marked vertex set `W = W_V.image Sum.inl ∪ W_B.image Sum.inr` on `V ⊕ B`. -/
def bipartiteMarkedSet {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) : Finset (V ⊕ B) :=
  W_V.image Sum.inl ∪ W_B.image Sum.inr

/-- Definitional unfolding of `bipartiteMarkedSet`. -/
theorem bipartiteMarkedSet_def {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) :
    bipartiteMarkedSet B W_V W_B = W_V.image Sum.inl ∪ W_B.image Sum.inr := by rfl

/-- Point membership characterization for `bipartiteMarkedSet`. -/
@[simp, grind =] theorem mem_bipartiteMarkedSet_inl {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {W_V : Finset V} {W_B : Finset B} {p : V} :
    Sum.inl p ∈ bipartiteMarkedSet B W_V W_B ↔ p ∈ W_V := by simp [bipartiteMarkedSet_def]

/-- Block membership characterization for `bipartiteMarkedSet`. -/
@[simp, grind =] theorem mem_bipartiteMarkedSet_inr {V : Type*} [DecidableEq V]
    {B : Finset (Finset V)} {W_V : Finset V} {W_B : Finset B} {β : B} :
    Sum.inr β ∈ bipartiteMarkedSet B W_V W_B ↔ β ∈ W_B := by simp [bipartiteMarkedSet_def]

private lemma disjoint_image_inl_inr {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (W_V : Finset V) (W_B : Finset B) : Disjoint (W_V.image Sum.inl) (W_B.image Sum.inr) := by
  rw [Finset.disjoint_left]; rintro u hu hv
  rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp hv with ⟨_, _, h⟩
  cases h

/-- Cardinality of `bipartiteMarkedSet B W_V W_B` equals `#W_V + #W_B`. -/
theorem card_bipartiteMarkedSet_eq_add {V : Type*} [DecidableEq V] (B : Finset (Finset V))
    (W_V : Finset V) (W_B : Finset B) : #(bipartiteMarkedSet B W_V W_B) = #W_V + #W_B := by
  rw [bipartiteMarkedSet_def, Finset.card_union_of_disjoint (disjoint_image_inl_inr W_V W_B),
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]

/-- Any `(m, d)`-bipartite-regular marked set has cardinality `2 * m`. -/
theorem card_bipartiteMarkedSet {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) :
    #(bipartiteMarkedSet B W_V W_B) = 2 * m := by
  rw [card_bipartiteMarkedSet_eq_add, hbp.1, hbp.2.1, two_mul]

/-- Any `(m, d)`-bipartite-regular marked set with `1 ≤ m` is nonempty. -/
theorem nonempty_bipartiteMarkedSet {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) :
    (bipartiteMarkedSet B W_V W_B).Nonempty := by
  rw [← Finset.card_pos, card_bipartiteMarkedSet hbp]; omega

/-- Equivalence between `IsBalancedBipartiteRegular` and `d`-regularity inside
`bipartiteMarkedSet` with respect to adjacency in `designLeviGraph V B`. -/
theorem isBalancedBipartiteRegular_iff_card_filter_adj {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (W_V : Finset V) (W_B : Finset B) (m d : ℕ) :
    IsBalancedBipartiteRegular B W_V W_B m d ↔ #W_V = m ∧ #W_B = m ∧
      ∀ u ∈ bipartiteMarkedSet B W_V W_B,
        #((bipartiteMarkedSet B W_V W_B).filter ((designLeviGraph V B).Adj u)) = d := by
  let W := bipartiteMarkedSet B W_V W_B; let G := designLeviGraph V B
  have hinl : ∀ p, #(W.filter (G.Adj (Sum.inl p))) = #(W_B.filter (p ∈ ·)) := fun p ↦
    (Finset.card_bij (fun β _ ↦ Sum.inr β)
      (fun β hβ ↦ Finset.mem_filter.mpr ⟨mem_bipartiteMarkedSet_inr.mpr
        (Finset.mem_filter.mp hβ).1, designLeviGraph_adj_inl_inr.mpr (Finset.mem_filter.mp hβ).2⟩)
      (fun _ _ _ _ h ↦ Sum.inr_injective h) fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huW, hadj⟩; rcases u with q | β
        · exact absurd hadj not_designLeviGraph_adj_inl_inl
        · exact ⟨β, Finset.mem_filter.mpr ⟨mem_bipartiteMarkedSet_inr.mp huW,
            designLeviGraph_adj_inl_inr.mp hadj⟩, rfl⟩).symm
  have hinr : ∀ β : B, #(W.filter (G.Adj (Sum.inr β))) = #(W_V.filter (· ∈ β)) := fun β ↦
    (Finset.card_bij (fun p _ ↦ Sum.inl p)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨mem_bipartiteMarkedSet_inl.mpr
        (Finset.mem_filter.mp hp).1, designLeviGraph_adj_inr_inl.mpr (Finset.mem_filter.mp hp).2⟩)
      (fun _ _ _ _ h ↦ Sum.inl_injective h) fun u hu ↦ by
        rcases Finset.mem_filter.mp hu with ⟨huW, hadj⟩; rcases u with p | β'
        · exact ⟨p, Finset.mem_filter.mpr ⟨mem_bipartiteMarkedSet_inl.mp huW,
            designLeviGraph_adj_inr_inl.mp hadj⟩, rfl⟩
        · exact absurd hadj not_designLeviGraph_adj_inr_inr).symm
  rw [isBalancedBipartiteRegular_def]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, fun u hu ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun p hp ↦ ?_, fun β hβ ↦ ?_⟩⟩
  · rcases u with p | β
    · exact (hinl p).trans (h3 p (mem_bipartiteMarkedSet_inl.mp hu))
    · exact (hinr β).trans (h4 β (mem_bipartiteMarkedSet_inr.mp hu))
  · exact (hinl p).symm.trans (h3 (Sum.inl p) (mem_bipartiteMarkedSet_inl.mpr hp))
  · exact (hinr β).symm.trans (h3 (Sum.inr β) (mem_bipartiteMarkedSet_inr.mpr hβ))

/-- Equivalence between `IsBalancedBipartiteRegular` and `SimpleGraph.IsRegularOfDegree d` of
the induced subgraph `(designLeviGraph V B).induce (bipartiteMarkedSet B W_V W_B)`. -/
theorem isBalancedBipartiteRegular_iff_isRegularOfDegree_induce {V : Type*} [DecidableEq V]
    (B : Finset (Finset V)) (W_V : Finset V) (W_B : Finset B) (m d : ℕ)
    [((designLeviGraph V B).induce
      (bipartiteMarkedSet B W_V W_B : Set (V ⊕ B))).LocallyFinite] :
    IsBalancedBipartiteRegular B W_V W_B m d ↔ #W_V = m ∧ #W_B = m ∧
      ((designLeviGraph V B).induce
        (bipartiteMarkedSet B W_V W_B : Set (V ⊕ B))).IsRegularOfDegree d := by
  let W := bipartiteMarkedSet B W_V W_B; let H := (designLeviGraph V B).induce (W : Set (V ⊕ B))
  have hdeg : ∀ u : W, H.degree u = #(W.filter ((designLeviGraph V B).Adj u.1)) := fun u ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun v _ ↦ v.1) (fun v hv ↦ Finset.mem_filter.mpr ⟨v.2,
      SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset H u v).mp hv)⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).1⟩,
        (SimpleGraph.mem_neighborFinset H u _).mpr
          (SimpleGraph.induce_adj.mpr (Finset.mem_filter.mp hv).2), rfl⟩)
  rw [isBalancedBipartiteRegular_iff_card_filter_adj]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u ↦ (hdeg u).trans (h3 u.1 u.2)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun u hu ↦ (hdeg ⟨u, hu⟩).symm.trans (h3 ⟨u, hu⟩)⟩⟩

/-- Combinatorial bounds `d ≤ m`, `d ≤ k`, and `m ≤ v` for any nonempty `(m, d)`-regular pair. -/
theorem bipartiteRegular_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (hB : B.IsTDesign t v k l)
    {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) : d ≤ m ∧ d ≤ k ∧ m ≤ v := by
  obtain ⟨β, hβ⟩ := Finset.card_pos.mp (hbp.2.1 ▸ hm)
  exact ⟨(hbp.2.2.2 β hβ).symm.trans_le ((Finset.card_filter_le _ _).trans_eq hbp.1),
    (hbp.2.2.2 β hβ).symm.trans_le ((Finset.card_le_card fun p hp ↦
      Finset.mem_blockSubtype_iff.mp (Finset.mem_filter.mp hp).2).trans_eq (hB.card_block β.2)),
    hbp.1.symm.trans_le ((Finset.card_le_univ W_V).trans_eq hB.card_ground)⟩

/-- Spectral row-balance weights `μ` on a balanced `(m, d)`-bipartite-regular marked set. -/
noncomputable def bipartiteWeights (v r lam2 k m d : ℕ) : Fin 4 → ℝ :=
  ![(m : ℝ) / (v : ℝ),
    (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) + ((d : ℝ) * (v : ℝ) -
      (m : ℝ) * (k : ℝ))) / (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))),
    (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) - ((d : ℝ) * (v : ℝ) -
      (m : ℝ) * (k : ℝ))) / (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))), 0]

/-- Definitional unfolding of `bipartiteWeights`. -/
theorem bipartiteWeights_def (v r lam2 k m d : ℕ) : bipartiteWeights v r lam2 k m d =
    ![(m : ℝ) / (v : ℝ),
      (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) + ((d : ℝ) * (v : ℝ) -
        (m : ℝ) * (k : ℝ))) / (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))),
      (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) - ((d : ℝ) * (v : ℝ) -
        (m : ℝ) * (k : ℝ))) / (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))), 0] := by rfl

@[simp, grind =] theorem bipartiteWeights_zero (v r lam2 k m d : ℕ) :
    bipartiteWeights v r lam2 k m d 0 = (m : ℝ) / (v : ℝ) := by rfl
@[simp, grind =] theorem bipartiteWeights_one (v r lam2 k m d : ℕ) :
    bipartiteWeights v r lam2 k m d 1 = (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) +
      ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
      (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) := by rfl
@[simp, grind =] theorem bipartiteWeights_two (v r lam2 k m d : ℕ) :
    bipartiteWeights v r lam2 k m d 2 = (((v : ℝ) - (m : ℝ)) * Real.sqrt ((r : ℝ) - (lam2 : ℝ)) -
      ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ))) /
      (2 * (v : ℝ) * Real.sqrt ((r : ℝ) - (lam2 : ℝ))) := by rfl
@[simp, grind =] theorem bipartiteWeights_three (v r lam2 k m d : ℕ) :
    bipartiteWeights v r lam2 k m d 3 = 0 := by rfl

/-- Total weight identity `∑ l : Fin 4, bipartiteWeights v r lam2 k m d l = 1`. -/
theorem sum_bipartiteWeights_eq_one {v r lam2 k m d : ℕ} (hv : 0 < v) (hlr : lam2 < r) :
    ∑ l : Fin 4, bipartiteWeights v r lam2 k m d l = 1 := by
  have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv.ne'
  have hs_ne : Real.sqrt ((r : ℝ) - (lam2 : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr (Nat.cast_lt.mpr hlr))).ne'
  rw [Fin.sum_univ_four]; simp only [bipartiteWeights_zero, bipartiteWeights_one,
    bipartiteWeights_two, bipartiteWeights_three]
  field_simp [hv_ne, hs_ne]; ring

private lemma sum_bipartiteWeights_design_eq_one {V : Type*} [Fintype V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) (m d : ℕ) :
    ∑ i : Fin 4, bipartiteWeights v (designReplication t v k l)
        (designPairCount t v k l) k m d i = 1 :=
  sum_bipartiteWeights_eq_one (by have := (symmetric_two_le_blockSize ht htv hB hsym).2; omega)
    ((symmetric_replication_eq_blockSize ht htv hB hsym).symm ▸
      (symmetric_pairCount_pos_and_lt ht htv hB hsym).2)

private lemma sum_projOrthAllOnes_mem {X : Type*} [DecidableEq X] (W : Finset X) {m v : ℕ}
    (hcard : #W = m) {x : X} (hx : x ∈ W) :
    ∑ y ∈ W, projOrthAllOnes X v x y = 1 - (m : ℝ) * (v : ℝ)⁻¹ := by
  simp only [projOrthAllOnes_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr (absurd hx), Finset.sum_const, hcard, nsmul_eq_mul]

private lemma sum_designOffDiagBlock_inl {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {W_B : Finset B} {t v k l m d : ℕ} (hcard : #W_B = m)
    {p : V} (hdeg : #(W_B.filter (p ∈ ·)) = d) :
    ∑ β' ∈ W_B, designOffDiagBlock V B t v k l p β' = ((v : ℝ) * Real.sqrt
      ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))⁻¹ *
        ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ)) := by
  simp only [designOffDiagBlock_apply, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    hcard, nsmul_eq_mul]
  rw [← Finset.sum_filter (p := (p ∈ ·)), Finset.sum_const, hdeg, nsmul_eq_mul]; ring

private lemma sum_designOffDiagBlock_inr {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {W_V : Finset V} {t v k l m d : ℕ} (hcard : #W_V = m)
    {β : B} (hdeg : #(W_V.filter (· ∈ β)) = d) :
    ∑ p' ∈ W_V, designOffDiagBlock V B t v k l p' β = ((v : ℝ) * Real.sqrt
      ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)))⁻¹ *
        ((d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ)) := by
  simp only [designOffDiagBlock_apply, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    hcard, nsmul_eq_mul]
  rw [← Finset.sum_filter (p := (· ∈ β)), Finset.sum_const, hdeg, nsmul_eq_mul]; ring

private lemma sum_bipartiteMarkedSet {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    (W_V : Finset V) (W_B : Finset B) (f : V ⊕ B → ℝ) :
    ∑ w' : bipartiteMarkedSet B W_V W_B, f w'.1 =
      (∑ p' ∈ W_V, f (Sum.inl p')) + ∑ β' ∈ W_B, f (Sum.inr β') := by
  rw [Finset.sum_coe_sort (bipartiteMarkedSet B W_V W_B) f, bipartiteMarkedSet_def,
    Finset.sum_union (disjoint_image_inl_inr W_V W_B),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h),
    Finset.sum_image (fun _ _ _ _ h ↦ Sum.inr_injective h)]

private lemma sum_designSpectralProj_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d)
    (i : Fin 4) (w : bipartiteMarkedSet B W_V W_B) :
    ∑ w' : bipartiteMarkedSet B W_V W_B, designSpectralProj V B t v k l i w.1 w'.1 =
      bipartiteWeights v (designReplication t v k l) (designPairCount t v k l) k m d i := by
  obtain ⟨_, _, _, hv_pos, _, hs_pos, _, _⟩ := sym_design_facts ht htv hB hsym
  rcases w with ⟨p | β, hw⟩
  · rw [mem_bipartiteMarkedSet_inl] at hw
    change ∑ w' : bipartiteMarkedSet B W_V W_B,
      designSpectralProj V B t v k l i (Sum.inl p) w'.1 = _
    rw [sum_bipartiteMarkedSet]
    have hpV := sum_projOrthAllOnes_mem W_V (v := v) hbp.1 hw
    have hM := sum_designOffDiagBlock_inl (t := t) (v := v) (k := k) (l := l)
      hbp.2.1 (hbp.2.2.1 p hw)
    induction i using fin4_cases <;>
      simp only [designSpectralProj_zero, designSpectralProj_one, designSpectralProj_two,
        designSpectralProj_three, projTop_apply_inl_inl, projTop_apply_inl_inr,
        projMid_apply_inl_inl, projMid_apply_inl_inr, projNegMid_apply_inl_inl,
        projNegMid_apply_inl_inr, projNegTop_apply_inl_inl, projNegTop_apply_inl_inr,
        Finset.sum_const, hbp.1, hbp.2.1, nsmul_eq_mul, ← Finset.mul_sum, hpV, hM,
        bipartiteWeights_zero, bipartiteWeights_one, bipartiteWeights_two,
        bipartiteWeights_three, inv_eq_one_div]
    · field_simp [hv_pos.ne']; ring
    · field_simp [hv_pos.ne', hs_pos.ne']
    · field_simp [hv_pos.ne', hs_pos.ne']; ring
    · ring
  · rw [mem_bipartiteMarkedSet_inr] at hw
    change ∑ w' : bipartiteMarkedSet B W_V W_B,
      designSpectralProj V B t v k l i (Sum.inr β) w'.1 = _
    rw [sum_bipartiteMarkedSet]
    have hβB := sum_projOrthAllOnes_mem W_B (v := v) hbp.2.1 hw
    have hM := sum_designOffDiagBlock_inr (t := t) (v := v) (k := k) (l := l)
      hbp.1 (hbp.2.2.2 β hw)
    induction i using fin4_cases <;>
      simp only [designSpectralProj_zero, designSpectralProj_one, designSpectralProj_two,
        designSpectralProj_three, projTop_apply_inr_inl, projTop_apply_inr_inr,
        projMid_apply_inr_inl, projMid_apply_inr_inr, projNegMid_apply_inr_inl,
        projNegMid_apply_inr_inr, projNegTop_apply_inr_inl, projNegTop_apply_inr_inr,
        Finset.sum_const, hbp.1, hbp.2.1, nsmul_eq_mul, ← Finset.mul_sum, hβB, hM,
        bipartiteWeights_zero, bipartiteWeights_one, bipartiteWeights_two,
        bipartiteWeights_three, inv_eq_one_div]
    · field_simp [hv_pos.ne']; ring
    · field_simp [hv_pos.ne', hs_pos.ne']; ring
    · field_simp [hv_pos.ne', hs_pos.ne']; ring
    · ring

private lemma extendByZero_ones_dot_proj {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (i : Fin 4) :
    extendByZero (bipartiteMarkedSet B W_V W_B) (fun _ ↦ 1) ⬝ᵥ
        (designSpectralProj V B t v k l i *ᵥ
          extendByZero (bipartiteMarkedSet B W_V W_B) (fun _ ↦ 1)) =
      (2 * (m : ℝ)) *
        bipartiteWeights v (designReplication t v k l) (designPairCount t v k l) k m d i := by
  let W := bipartiteMarkedSet B W_V W_B; let x : V ⊕ B → ℝ := extendByZero W (fun _ ↦ 1)
  have h1 : ∀ u, x u = if u ∈ W then 1 else 0 := fun u ↦ by by_cases hu : u ∈ W <;> simp [x, hu]
  change x ⬝ᵥ (designSpectralProj V B t v k l i *ᵥ x) = _
  simp only [dotProduct, Matrix.mulVec, h1, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.sum_coe_sort W, Finset.sum_congr rfl fun w _ ↦
      (Finset.sum_coe_sort W (fun y ↦ designSpectralProj V B t v k l i w.1 y)).symm ▸
        sum_designSpectralProj_bipartite ht htv hB hsym hbp i w,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_bipartiteMarkedSet hbp,
    nsmul_eq_mul]; push_cast; rfl

/-- **Automatic PSD positivity of `bipartiteWeights`** from `0 ≤ xᵀ E_l x = (2m) μ_l`. -/
theorem bipartiteWeights_nonneg {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (i : Fin 4) :
    0 ≤ bipartiteWeights v (designReplication t v k l) (designPairCount t v k l) k m d i := by
  let W := bipartiteMarkedSet B W_V W_B; let E := designSpectralProj V B t v k l
  let x : V ⊕ B → ℝ := extendByZero W (fun _ ↦ 1)
  have hdecomp := isSpectralDecomp4_design ht htv hB hsym
  have hid : (E i *ᵥ x) ⬝ᵥ (E i *ᵥ x) = x ⬝ᵥ (E i *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (hdecomp.symm i).eq,
      Matrix.mulVec_mulVec, hdecomp.idem i, dotProduct_comm]
  have hpsd : 0 ≤ x ⬝ᵥ (E i *ᵥ x) := by
    rw [← hid, dotProduct]; exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  rw [extendByZero_ones_dot_proj ht htv hB hsym hbp i] at hpsd
  exact nonneg_of_mul_nonneg_right hpsd (by positivity)

/-- **Spectral subgraph discrepancy bound**: `|d v - m k| ≤ (v - m) √(r - λ_2)`. -/
theorem abs_bipartite_discrepancy_le {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) :
    |(d : ℝ) * (v : ℝ) - (m : ℝ) * (k : ℝ)| ≤ ((v : ℝ) - (m : ℝ)) *
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by
  obtain ⟨_, _, _, hv_pos, _, hs_pos, _, _⟩ := sym_design_facts ht htv hB hsym
  have hμ₁ := bipartiteWeights_nonneg ht htv hB hsym hbp hm 1
  have hμ₂ := bipartiteWeights_nonneg ht htv hB hsym hbp hm 2
  rw [bipartiteWeights_one, div_nonneg_iff] at hμ₁; rw [bipartiteWeights_two, div_nonneg_iff] at hμ₂
  have hden : 0 < 2 * (v : ℝ) *
      Real.sqrt ((designReplication t v k l : ℝ) - (designPairCount t v k l : ℝ)) := by positivity
  exact abs_le.mpr ⟨by rcases hμ₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith,
    by rcases hμ₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith⟩

/-- Positivity of `(v - 2m) k + d v` whenever `1 ≤ m < v` via `abs_bipartite_discrepancy_le`. -/
theorem bipartite_gamma_numer_pos {V : Type*} [Fintype V] [DecidableEq V] {t v k l : ℕ}
    {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v) (hB : B.IsTDesign t v k l)
    (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) (hmv : m < v) :
    0 < ((v : ℝ) - 2 * (m : ℝ)) * (k : ℝ) + (d : ℝ) * (v : ℝ) := by
  have h1 := (abs_le.mp (abs_bipartite_discrepancy_le ht htv hB hsym hbp hm)).1
  have hlt := (symmetric_sq_sub_eq ht htv hB hsym).2.2
  have hgap := mul_lt_mul_of_pos_left hlt (sub_pos.mpr (Nat.cast_lt.mpr hmv) : (0 : ℝ) < v - m)
  linarith

/-- Spectral row-balance theorem for any nonempty `(m, d)`-bipartite-regular marked set. -/
theorem isSpectrallyRowBalanced_bipartiteMarkedSet {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (hm : 1 ≤ m) :
    IsSpectrallyRowBalanced (designSpectralProj V B t v k l) (bipartiteMarkedSet B W_V W_B)
      (bipartiteWeights v (designReplication t v k l) (designPairCount t v k l) k m d) :=
  (isSpectrallyRowBalanced_def _ _ _).mpr ⟨bipartiteWeights_nonneg ht htv hB hsym hbp hm,
    sum_designSpectralProj_bipartite ht htv hB hsym hbp⟩

private lemma sum_samePart_const {α : Type*} [DecidableEq α] (S : Finset α) {x : α} (hx : x ∈ S)
    {m : ℕ} (hm : #S = m) (diag c : ℝ) :
    ∑ y ∈ S, (if x = y then diag else c) = diag + ((m : ℝ) - 1) * c := by
  rw [← Finset.add_sum_erase S _ hx, ite_eq_left_iff.mpr (absurd rfl),
    Finset.sum_congr rfl fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hy),
    Finset.sum_const, Finset.card_erase_of_mem hx, hm, nsmul_eq_mul,
    Nat.cast_sub (Nat.succ_le_of_lt (hm ▸ Finset.card_pos.mpr ⟨x, hx⟩)), Nat.cast_one]

private lemma sum_crossPart_const {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P]
    {m d : ℕ} (hm : #S = m) (hd : #(S.filter P) = d) (a b : ℝ) :
    ∑ y ∈ S, (if P y then a else b) = (d : ℝ) * a + ((m : ℝ) - (d : ℝ)) * b := by
  have hd_le : d ≤ m := hd ▸ hm ▸ Finset.card_filter_le S P
  have hnot : #(S.filter (fun y ↦ ¬ P y)) = m - d := by
    have hs := Finset.card_filter_add_card_filter_not P (s := S); rw [hd, hm] at hs; omega
  rw [← Finset.sum_filter_add_sum_filter_not S P,
    Finset.sum_congr rfl fun y hy ↦ ite_eq_left_iff.mpr (absurd (Finset.mem_filter.mp hy).2),
    Finset.sum_congr rfl fun y hy ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hy).2,
    Finset.sum_const, Finset.sum_const, hd, hnot, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hd_le]

private lemma dite_mem_eq {α : Type*} {P : Prop} [Decidable P] {f : P → α} {e : α} (h : P) :
    (if hp : P then f hp else e) = f h := by split_ifs; rfl

/-- **Explicit row-sum identity for `(m, d)`-bipartite-regular secular matrices**
(`sn-article.tex:484`): every row sum of `secularMatrix ... (bipartiteMarkedSet B W_V W_B)` equals
both `diag + d * a + (m - d) * b + (m - 1) * c` and
`1 + ∑ i : Fin 4, bipartiteWeights v r lam2 k m d i / (lam + γ * φ i)`. -/
theorem secularMatrix_bipartiteMarkedSet_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) (γ lam : ℝ) :
    let W := bipartiteMarkedSet B W_V W_B
    let r := designReplication t v k l; let lam2 := designPairCount t v k l
    let φ := designEigenvalue t v k l; let E := designSpectralProj V B t v k l
    let Λ := secularMatrix φ E γ lam W
    Λ *ᵥ (fun _ : W ↦ (1 : ℝ)) =
        (bipartiteSecularDiag v k r lam2 γ lam + (d : ℝ) * bipartiteSecularAdj v k r lam2 γ lam +
          ((m : ℝ) - (d : ℝ)) * bipartiteSecularNonadj v k r lam2 γ lam +
          ((m : ℝ) - 1) * bipartiteSecularSame v k r lam2 γ lam) • (fun _ : W ↦ (1 : ℝ)) ∧
      Λ *ᵥ (fun _ : W ↦ (1 : ℝ)) =
        (1 + ∑ i : Fin 4, bipartiteWeights v r lam2 k m d i / (lam + γ * φ i)) •
          (fun _ : W ↦ (1 : ℝ)) := by
  intro W r lam2 φ E Λ; refine ⟨?_, ?_⟩
  · ext w; simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    let g : V ⊕ B → ℝ := fun u ↦ if hu : u ∈ W then Λ w ⟨u, hu⟩ else 0
    have hsplit : ∑ w' : W, Λ w w' = (∑ p' ∈ W_V, g (Sum.inl p')) + ∑ β' ∈ W_B, g (Sum.inr β') :=
      (Finset.sum_congr rfl fun w' _ ↦
        by dsimp only [g]; rw [dite_mem_eq w'.2]).trans (sum_bipartiteMarkedSet W_V W_B g)
    rw [hsplit]; rcases w with ⟨p | β, hw⟩
    · have hp : p ∈ W_V := mem_bipartiteMarkedSet_inl.mp hw
      have hV : ∑ p' ∈ W_V, g (Sum.inl p') = bipartiteSecularDiag v k r lam2 γ lam +
          ((m : ℝ) - 1) * bipartiteSecularSame v k r lam2 γ lam := by
        rw [← sum_samePart_const W_V hp hbp.1]; refine Finset.sum_congr rfl fun p' hp' ↦ ?_
        dsimp only [g, Λ, φ, E, r, lam2]
        rw [dite_mem_eq (mem_bipartiteMarkedSet_inl.mpr hp'),
          secularMatrix_design_samePart_eq B t v k l γ lam W (by rfl)]
        simp only [Subtype.ext_iff, Sum.inl.injEq]
      have hB' : ∑ β' ∈ W_B, g (Sum.inr β') = (d : ℝ) * bipartiteSecularAdj v k r lam2 γ lam +
          ((m : ℝ) - (d : ℝ)) * bipartiteSecularNonadj v k r lam2 γ lam := by
        rw [← sum_crossPart_const W_B (p ∈ ·) hbp.2.1 (hbp.2.2.1 p hp)]
        refine Finset.sum_congr rfl fun β' hβ' ↦ ?_
        dsimp only [g, Λ, φ, E, r, lam2]; rw [dite_mem_eq (mem_bipartiteMarkedSet_inr.mpr hβ')]
        exact secularMatrix_design_inl_inr_eq B t v k l γ lam W (p := p) (β := β') rfl rfl
      rw [hV, hB']; ring
    · have hβ : β ∈ W_B := mem_bipartiteMarkedSet_inr.mp hw
      have hV : ∑ p' ∈ W_V, g (Sum.inl p') = (d : ℝ) * bipartiteSecularAdj v k r lam2 γ lam +
          ((m : ℝ) - (d : ℝ)) * bipartiteSecularNonadj v k r lam2 γ lam := by
        rw [← sum_crossPart_const W_V (· ∈ β) hbp.1 (hbp.2.2.2 β hβ)]
        refine Finset.sum_congr rfl fun p' hp' ↦ ?_
        dsimp only [g, Λ, φ, E, r, lam2]
        rw [dite_mem_eq (mem_bipartiteMarkedSet_inl.mpr hp'), secularMatrix_design_symm]
        exact secularMatrix_design_inl_inr_eq B t v k l γ lam W (p := p') (β := β) rfl rfl
      have hB' : ∑ β' ∈ W_B, g (Sum.inr β') = bipartiteSecularDiag v k r lam2 γ lam +
          ((m : ℝ) - 1) * bipartiteSecularSame v k r lam2 γ lam := by
        rw [← sum_samePart_const W_B hβ hbp.2.1]; refine Finset.sum_congr rfl fun β' hβ' ↦ ?_
        dsimp only [g, Λ, φ, E, r, lam2]
        rw [dite_mem_eq (mem_bipartiteMarkedSet_inr.mpr hβ'),
          secularMatrix_design_samePart_eq B t v k l γ lam W (by rfl)]
        simp only [Subtype.ext_iff, Sum.inr.injEq]
      rw [hV, hB']; ring
  · ext w; dsimp only [Λ, φ, E, r, lam2]
    simp only [Matrix.mulVec, dotProduct, mul_one, secularMatrix_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_div, sum_designSpectralProj_bipartite ht htv hB hsym hbp i w]

/-- Secular root to uniform-weight eigenvector correspondence for `(m, d)`-bipartite-regular
marked sets: away from the unperturbed poles `lam + γ * φ i ≠ 0`, any secular root
`1 + ∑ i, μ_i / (lam + γ * φ_i) = 0` places `1 : W → ℝ` in `ker (secularMatrix ...)` and yields
a `lam`-eigenvector `ψ` of `searchHamiltonian (designLeviGraph V B) γ W` with explicit overlap and
squared norm. -/
theorem exists_bipartite_eigenvector_of_secular_root {V : Type*} [Fintype V] [DecidableEq V]
    {t v k l : ℕ} {B : Finset (Finset V)} (ht : 2 ≤ t) (htv : t ≤ v)
    (hB : B.IsTDesign t v k l) (hsym : #B = v) {W_V : Finset V} {W_B : Finset B} {m d : ℕ}
    (hbp : IsBalancedBipartiteRegular B W_V W_B m d) {γ lam : ℝ}
    (hreg : ∀ i : Fin 4, lam + γ * designEigenvalue t v k l i ≠ 0)
    (hroot : 1 + ∑ i : Fin 4, bipartiteWeights v (designReplication t v k l)
      (designPairCount t v k l) k m d i / (lam + γ * designEigenvalue t v k l i) = 0) :
    let W := bipartiteMarkedSet B W_V W_B
    let φ := designEigenvalue t v k l; let E := designSpectralProj V B t v k l
    ∃ u : LinearMap.ker (Matrix.toLin' (secularMatrix φ E γ lam W)), u.1 = (fun _ ↦ 1) ∧
      let ψ := (ker_secularMatrix_equiv_eigenspace
        (isSpectralDecomp4_design ht htv hB hsym) hreg W u).1
      searchHamiltonian (designLeviGraph V B) γ W *ᵥ ψ = lam • ψ ∧
      uniformInitialState (V ⊕ B) ⬝ᵥ ψ =
        -(2 * (m : ℝ)) / (Real.sqrt (2 * (v : ℝ)) * (lam + γ * (k : ℝ))) ∧
      ψ ⬝ᵥ ψ = (2 * (m : ℝ)) * ∑ i : Fin 4, bipartiteWeights v (designReplication t v k l)
        (designPairCount t v k l) k m d i / (lam + γ * φ i) ^ 2 ∧ (1 ≤ m → ψ ≠ 0) := by
  intro W φ E
  have hu_mem : (fun _ : W ↦ (1 : ℝ)) ∈
      LinearMap.ker (Matrix.toLin' (secularMatrix φ E γ lam W)) := by
    rw [LinearMap.mem_ker, Matrix.toLin'_apply,
      (secularMatrix_bipartiteMarkedSet_mulVec_ones ht htv hB hsym hbp γ lam).2, hroot, zero_smul]
  refine ⟨⟨fun _ ↦ 1, hu_mem⟩, rfl, ?_⟩; intro ψ
  have hdecomp := isSpectralDecomp4_design ht htv hB hsym
  have hov := overlap_eigenvector_uniform hdecomp (designSpectralProj_zero_eq hB hsym) γ lam W
    (fun _ ↦ 1)
  have hk_ne : lam + γ * (k : ℝ) ≠ 0 := by simpa [φ] using hreg 0
  have hsqrt_ne : Real.sqrt (2 * (v : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by have : 2 ≤ v := le_trans ht htv; positivity)).ne'
  have hdot : uniformInitialState (V ⊕ B) ⬝ᵥ ψ =
      -(2 * (m : ℝ)) / (Real.sqrt (2 * (v : ℝ)) * (lam + γ * (k : ℝ))) := by
    change uniformInitialState (V ⊕ B) ⬝ᵥ
      (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W (fun _ ↦ 1)) = _
    rw [hov.1, Fintype.card_sum, hB.card_ground, Fintype.card_coe, hsym, ← two_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, card_bipartiteMarkedSet hbp,
      nsmul_eq_mul, mul_one, designEigenvalue_zero]; push_cast; field_simp [hsqrt_ne, hk_ne]
  have hnorm : ψ ⬝ᵥ ψ = (2 * (m : ℝ)) * ∑ i : Fin 4, bipartiteWeights v
      (designReplication t v k l) (designPairCount t v k l) k m d i / (lam + γ * φ i) ^ 2 := by
    change (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W (fun _ ↦ 1)) ⬝ᵥ
      (-(∑ l : Fin 4, (lam + γ * φ l)⁻¹ • E l) *ᵥ extendByZero W (fun _ ↦ 1)) = _
    rw [hov.2, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [extendByZero_ones_dot_proj ht htv hB hsym hbp i, inv_pow, div_eq_mul_inv]; ring
  refine ⟨Module.End.mem_eigenspace_iff.mp
      (ker_secularMatrix_equiv_eigenspace hdecomp hreg W ⟨fun _ ↦ 1, hu_mem⟩).2,
    hdot, hnorm, fun hm hψ ↦ ?_⟩
  rw [hψ, dotProduct_zero] at hdot
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))))
    (mul_ne_zero hsqrt_ne hk_ne) hdot.symm

end BalancedBipartiteRegular

end Papers.arxiv_2310_14141

end
