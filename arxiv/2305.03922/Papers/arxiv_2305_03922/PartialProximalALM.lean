module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Liu, Xiaoqing Ou, Jiawei Chen, "A New
   Penalty Dual-Primal Augmented Lagrangian Method and Its Extensions", arXiv:2305.03922 (v1),
   https://arxiv.org/abs/2305.03922. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03922.VariationalPrelim

/-!
# Partial Proximal Penalty Dual-Primal Augmented Lagrangian Method: Algorithm & Metric

This module formalizes the algorithmic updates, blockwise primal subproblem well-posedness, and
block metric matrix `H` positivity characterizations of the partial proximal penalty dual-primal
augmented Lagrangian method for multi-block separable convex optimization with linear equality or
inequality constraints under standard Lean axioms for `arXiv:2305.03922v1`:

- **Partial block quadratic matrices, updates, and trajectories**: `partialBlockMatrix` attaching
  proximal matrices `Q i` to blocks `i.val < p₁` while omitting proximal terms on blocks
  `p₁ ≤ i.val`, positive (semi)definiteness characterizations `posSemidef_partialBlockMatrix` and
  `posDef_partialBlockMatrix_iff`, harmonic dual step size `partialDualStep`, projected and
  unprojected dual updates `partialDualUpdate` and `partialEqDualUpdate`, blockwise primal
  subproblem objective `partialPrimalObj`, unique blockwise solvability
  `existsUnique_partialPrimalBlock`, deterministic step and iterate maps `partialStep`,
  `partialIter`, `partialEqStep`, `partialEqIter`, and trajectory predicates
  `IsPartialPDPALMStep`, `IsPartialPDPALMTraj`, `IsEqPartialPDPALMStep`, and
  `IsEqPartialPDPALMTraj`.
- **Partial metric matrix and sharp positive-definiteness characterization**: horizontally stacked
  constraint matrix `partialStackedMatrix`, block metric matrix `partialMetricMatrix`, symmetry
  `isSymm_partialMetricMatrix`, bilinear dot-product identity `dotProduct_partialMetricMatrix`,
  sum-of-squares decomposition `quadForm_partialMetricMatrix`, unconditional positive
  semidefiniteness `posSemidef_partialMetricMatrix`, and sharp necessary and sufficient
  positive-definiteness characterization `posDef_partialMetricMatrix_iff`.

## Main declarations

- `Papers.arxiv_2305_03922.partialBlockMatrix`,
  `Papers.arxiv_2305_03922.isSymm_partialBlockMatrix`,
  `Papers.arxiv_2305_03922.posSemidef_partialBlockMatrix`,
  `Papers.arxiv_2305_03922.posDef_partialBlockMatrix_iff`.
- `Papers.arxiv_2305_03922.partialDualStep`,
  `Papers.arxiv_2305_03922.partialDualStep_pos`,
  `Papers.arxiv_2305_03922.partialEqDualUpdate`,
  `Papers.arxiv_2305_03922.partialDualUpdate`,
  `Papers.arxiv_2305_03922.partialPrimalObj`,
  `Papers.arxiv_2305_03922.existsUnique_partialPrimalBlock`,
  `Papers.arxiv_2305_03922.IsPartialPDPALMStep`,
  `Papers.arxiv_2305_03922.IsPartialPDPALMTraj`,
  `Papers.arxiv_2305_03922.IsEqPartialPDPALMStep`,
  `Papers.arxiv_2305_03922.IsEqPartialPDPALMTraj`,
  `Papers.arxiv_2305_03922.partialPrimalBlock`,
  `Papers.arxiv_2305_03922.partialStep`,
  `Papers.arxiv_2305_03922.partialIter`,
  `Papers.arxiv_2305_03922.partialEqStep`,
  `Papers.arxiv_2305_03922.partialEqIter`.
- `Papers.arxiv_2305_03922.partialStackedMatrix`,
  `Papers.arxiv_2305_03922.partialMetricMatrix`,
  `Papers.arxiv_2305_03922.isSymm_partialMetricMatrix`,
  `Papers.arxiv_2305_03922.dotProduct_partialMetricMatrix`,
  `Papers.arxiv_2305_03922.quadForm_partialMetricMatrix`,
  `Papers.arxiv_2305_03922.posSemidef_partialMetricMatrix`,
  `Papers.arxiv_2305_03922.posDef_partialMetricMatrix_iff`.

## Source correspondence

Anchored to `BALM-JANO.tex` (`arXiv:2305.03922v1`), Section 5:
- Algorithm 3 (`\label{5.1}`, lines 758–783): `partialBlockMatrix`, `partialDualStep`,
  `partialEqDualUpdate`, `partialDualUpdate`, `partialPrimalObj`,
  `existsUnique_partialPrimalBlock`, `IsPartialPDPALMStep`, `IsPartialPDPALMTraj`,
  `IsEqPartialPDPALMStep`, `IsEqPartialPDPALMTraj`, `partialPrimalBlock`, `partialStep`,
  `partialIter`, `partialEqStep`, `partialEqIter`.
- Partial metric matrix (`\label{5.3}`): `partialStackedMatrix`, `partialMetricMatrix`,
  `isSymm_partialMetricMatrix`, `dotProduct_partialMetricMatrix`.
- Positive definiteness characterization (`\label{pro5.1}`, lines 882–935):
  `quadForm_partialMetricMatrix`, `posSemidef_partialMetricMatrix`,
  `posDef_partialMetricMatrix_iff`.
-/

@[expose] public section

open Finset Matrix Set
open scoped InnerProductSpace

namespace Papers.arxiv_2305_03922

/-! ### 1. Partial Proximal Block Matrices and Subproblem Well-Posedness -/

section Algorithm

private lemma partial_quadForm_gram_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) v.ofLp = ‖Matrix.toEuclideanLin A v‖ ^ 2 := by
  have hmul : (Aᵀ * A).mulVec v.ofLp = Aᵀ.mulVec (Matrix.toEuclideanLin A v).ofLp := by
    change (Aᵀ * A) *ᵥ v.ofLp = Aᵀ *ᵥ (A *ᵥ v.ofLp)
    rw [Matrix.mulVec_mulVec]
  rw [quadForm_def, hmul, ← inner_toEuclideanLin_right, ← inner_toEuclideanLin_transpose,
    real_inner_self_eq_norm_sq]

private lemma partial_posSemidef_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Aᵀ * A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]))
    fun x ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  rw [hstar, hux, ← quadForm_def, partial_quadForm_gram_ofLp]
  exact sq_nonneg _

private lemma partial_posDef_gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : Function.Injective A.mulVec) :
    (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by rw [Matrix.IsSymm, transpose_mul, transpose_transpose]))
    fun x hx ↦ ?_
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have hstar : star x = u.ofLp := rfl
  have hux : x = u.ofLp := rfl
  have hu_ne : Matrix.toEuclideanLin A u ≠ 0 := by
    intro h0
    apply hx
    have hmul : A.mulVec x = A.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp) h0
    exact hA hmul
  rw [hstar, hux, ← quadForm_def, partial_quadForm_gram_ofLp]
  exact sq_pos_of_pos (norm_pos_iff.mpr hu_ne)

private lemma partial_posSemidef_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hM : M.PosSemidef) : (c • M).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, transpose_smul,
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq]))
    fun x ↦ ?_
  have hstar : star x = x := rfl
  rw [hstar, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonneg hc (quadForm_nonneg_of_posSemidef hM x)

private lemma partial_posDef_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 < c) (hM : M.PosDef) : (c • M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by
      rw [Matrix.IsSymm, transpose_smul,
        (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian).eq]))
    fun x hx ↦ ?_
  have hstar : star x = x := rfl
  rw [hstar, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (quadForm_pos_of_posDef hM hx)

/-- Block quadratic matrix attached to block `i : Fin p` in the partial proximal penalty
dual-primal ALM: `β i • (A iᵀ * A i) + Q i` for proximal blocks `i.val < p₁`, and
`β i • (A iᵀ * A i)` for unproximalized blocks `p₁ ≤ i.val`. -/
def partialBlockMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (i : Fin p) : Matrix (Fin (d i)) (Fin (d i)) ℝ :=
  if i.val < p₁ then β i • ((A i)ᵀ * A i) + Q i else β i • ((A i)ᵀ * A i)

/-- Definitional unfolding of `partialBlockMatrix`. -/
theorem partialBlockMatrix_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (i : Fin p) :
    partialBlockMatrix p₁ A Q β i =
      if i.val < p₁ then β i • ((A i)ᵀ * A i) + Q i else β i • ((A i)ᵀ * A i) :=
  rfl

@[simp, grind =]
theorem partialBlockMatrix_lt {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) {i : Fin p} (hi : i.val < p₁) :
    partialBlockMatrix p₁ A Q β i = β i • ((A i)ᵀ * A i) + Q i := by
  simp only [partialBlockMatrix_def, hi, ↓reduceIte]

@[simp, grind =]
theorem partialBlockMatrix_ge {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) {i : Fin p} (hi : p₁ ≤ i.val) :
    partialBlockMatrix p₁ A Q β i = β i • ((A i)ᵀ * A i) := by
  simp only [partialBlockMatrix_def, Nat.not_lt.mpr hi, ↓reduceIte]

/-- Symmetry of `partialBlockMatrix p₁ A Q β i` when proximal blocks `i.val < p₁` have symmetric
`Q i`. -/
theorem isSymm_partialBlockMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (β : Fin p → ℝ) (i : Fin p) (hQ : i.val < p₁ → (Q i).IsSymm) :
    (partialBlockMatrix p₁ A Q β i).IsSymm := by
  by_cases hi : i.val < p₁
  · rw [partialBlockMatrix_lt A Q β hi, Matrix.IsSymm, transpose_add, transpose_smul,
      transpose_mul, transpose_transpose, (hQ hi).eq]
  · rw [partialBlockMatrix_ge A Q β (Nat.le_of_not_lt hi), Matrix.IsSymm, transpose_smul,
      transpose_mul, transpose_transpose]

/-- Positive semidefiniteness of `partialBlockMatrix p₁ A Q β i` when `0 < β i` and `Q i` is
positive semidefinite for `i.val < p₁`. -/
theorem posSemidef_partialBlockMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {i : Fin p} (hβ : 0 < β i) (hQ : i.val < p₁ → (Q i).PosSemidef) :
    (partialBlockMatrix p₁ A Q β i).PosSemidef := by
  have hscaled := partial_posSemidef_smul hβ.le (partial_posSemidef_gram (A i))
  by_cases hi : i.val < p₁
  · rw [partialBlockMatrix_lt A Q β hi]
    exact hscaled.add (hQ hi)
  · rw [partialBlockMatrix_ge A Q β (Nat.le_of_not_lt hi)]
    exact hscaled

/-- Sharp characterization of positive definiteness of `partialBlockMatrix p₁ A Q β i`:
when `0 < β i` and `i.val < p₁ → (Q i).PosDef`, the block matrix is positive definite if and only
if `p₁ ≤ i.val → Function.Injective (A i).mulVec`. -/
theorem posDef_partialBlockMatrix_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {i : Fin p} (hβ : 0 < β i) (hQ : i.val < p₁ → (Q i).PosDef) :
    (partialBlockMatrix p₁ A Q β i).PosDef ↔
      (p₁ ≤ i.val → Function.Injective (A i).mulVec) := by
  have hscaled_psd := partial_posSemidef_smul hβ.le (partial_posSemidef_gram (A i))
  by_cases hi : i.val < p₁
  · have hpd : (partialBlockMatrix p₁ A Q β i).PosDef := by
      rw [partialBlockMatrix_lt A Q β hi]
      exact Matrix.PosDef.posSemidef_add hscaled_psd (hQ hi)
    exact ⟨fun _ hge ↦ absurd hi (Nat.not_lt.mpr hge), fun _ ↦ hpd⟩
  · have hge : p₁ ≤ i.val := Nat.le_of_not_lt hi
    rw [partialBlockMatrix_ge A Q β hge]
    constructor
    · intro hpd _ u v huv
      by_contra hne
      have hsub_ne : u - v ≠ 0 := sub_ne_zero.mpr hne
      have hpos : 0 < dotProduct (u - v) ((β i • ((A i)ᵀ * A i)).mulVec (u - v)) := by
        simpa [star_trivial] using hpd.dotProduct_mulVec_pos hsub_ne
      have hzero_vec : (A i).mulVec (u - v) = 0 := by
        rw [Matrix.mulVec_sub, huv, sub_self]
      have hzero_dot : dotProduct (u - v) ((β i • ((A i)ᵀ * A i)).mulVec (u - v)) = 0 := by
        rw [Matrix.smul_mulVec, dotProduct_smul, ← Matrix.mulVec_mulVec, hzero_vec,
          Matrix.mulVec_zero, dotProduct_zero, smul_zero]
      linarith
    · intro hinj
      exact partial_posDef_smul hβ (partial_posDef_gram (A i) (hinj hge))

/-- Harmonic dual step size `(∑ i : Fin p, (β i)⁻¹)⁻¹` used in the partial proximal penalty
dual-primal ALM. -/
noncomputable def partialDualStep {p : ℕ} (β : Fin p → ℝ) : ℝ :=
  (∑ i : Fin p, (β i)⁻¹)⁻¹

/-- Definitional unfolding of `partialDualStep`. -/
theorem partialDualStep_def {p : ℕ} (β : Fin p → ℝ) :
    partialDualStep β = (∑ i : Fin p, (β i)⁻¹)⁻¹ :=
  rfl

/-- Positivity of `partialDualStep β` whenever `[NeZero p]` and `∀ i, 0 < β i`. -/
theorem partialDualStep_pos {p : ℕ} [NeZero p] {β : Fin p → ℝ} (hβ : ∀ i : Fin p, 0 < β i) :
    0 < partialDualStep β := by
  rw [partialDualStep_def, inv_pos]
  exact Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hβ i)) Finset.univ_nonempty

/-- Unprojected equality-constraint dual update
`λ - partialDualStep β • (∑ i, A_i x_i - b)` for the partial proximal penalty dual-primal ALM. -/
noncomputable def partialEqDualUpdate {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    EuclideanSpace ℝ (Fin m) :=
  lam - partialDualStep β • multiResidual A b x

/-- Definitional unfolding of `partialEqDualUpdate`. -/
theorem partialEqDualUpdate_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    partialEqDualUpdate A b β lam x = lam - partialDualStep β • multiResidual A b x :=
  rfl

/-- `Λ`-projected dual update `P_Λ(λ - partialDualStep β • (∑ i, A_i x_i - b))` for the partial
proximal penalty dual-primal ALM. -/
noncomputable def partialDualUpdate {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    EuclideanSpace ℝ (Fin m) :=
  projDualCone Λ hΛne hΛcl hΛcv (lam - partialDualStep β • multiResidual A b x)

/-- Definitional unfolding of `partialDualUpdate`. -/
theorem partialDualUpdate_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    partialDualUpdate Λ hΛne hΛcl hΛcv A b β lam x =
      projDualCone Λ hΛne hΛcl hΛcv (lam - partialDualStep β • multiResidual A b x) :=
  rfl

/-- Membership `partialDualUpdate ... ∈ Λ`. -/
theorem partialDualUpdate_mem {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    partialDualUpdate Λ hΛne hΛcl hΛcv A b β lam x ∈ Λ :=
  projDualCone_mem Λ hΛne hΛcl hΛcv _

/-- On `eqDualCone m`, `partialDualUpdate` agrees with `partialEqDualUpdate`. -/
@[simp, grind =]
theorem partialDualUpdate_eqDualCone {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) :
    partialDualUpdate (eqDualCone m) hne hcl hcv A b β lam x =
      partialEqDualUpdate A b β lam x :=
  projDualCone_eqDualCone hne hcl hcv _

/-- Coordinatewise formula for `partialDualUpdate` on `ineqDualCone m`. -/
@[simp, grind =]
theorem partialDualUpdate_ineqDualCone_apply {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (hne : (ineqDualCone m).Nonempty) (hcl : IsClosed (ineqDualCone m))
    (hcv : Convex ℝ (ineqDualCone m))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (β : Fin p → ℝ) (lam : EuclideanSpace ℝ (Fin m)) (x : MultiPrimal p d) (j : Fin m) :
    (partialDualUpdate (ineqDualCone m) hne hcl hcv A b β lam x).ofLp j =
      max ((partialEqDualUpdate A b β lam x).ofLp j) 0 :=
  projDualCone_ineqDualCone_apply hne hcl hcv _ j

/-- Blockwise primal subproblem objective of the partial proximal penalty dual-primal ALM:
`θ_i(x_i) - ⟪2 • λ^{k+1} - λ^k, A_i x_i - b⟫_ℝ + (1/2) * ‖x_i - x_i^k‖_{H_i}^2`
where `H_i = partialBlockMatrix p₁ A Q β i`. -/
noncomputable def partialPrimalObj {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xi : EuclideanSpace ℝ (Fin (d i))) : ℝ :=
  θ i xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin (A i) xi - b⟫_ℝ +
    (1 / 2) * quadForm (partialBlockMatrix p₁ A Q β i) (xi - xik).ofLp

/-- Definitional unfolding of `partialPrimalObj`. -/
theorem partialPrimalObj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xi : EuclideanSpace ℝ (Fin (d i))) :
    partialPrimalObj p₁ θ A b Q β i xik lam lamNext xi =
      θ i xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin (A i) xi - b⟫_ℝ +
        (1 / 2) * quadForm (partialBlockMatrix p₁ A Q β i) (xi - xik).ofLp :=
  rfl

/-- Explicit expansion of `partialPrimalObj` on proximal blocks `i.val < p₁`. -/
theorem partialPrimalObj_lt {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) {i : Fin p} (hi : i.val < p₁) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xi : EuclideanSpace ℝ (Fin (d i))) :
    partialPrimalObj p₁ θ A b Q β i xik lam lamNext xi =
      θ i xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin (A i) xi - b⟫_ℝ +
        (β i / 2) * ‖Matrix.toEuclideanLin (A i) (xi - xik)‖ ^ 2 +
        (1 / 2) * quadForm (Q i) (xi - xik).ofLp := by
  rw [partialPrimalObj_def, partialBlockMatrix_lt A Q β hi, quadForm_add_matrix,
    quadForm_smul_matrix, partial_quadForm_gram_ofLp]
  ring

/-- Explicit expansion of `partialPrimalObj` on unproximalized blocks `p₁ ≤ i.val`. -/
theorem partialPrimalObj_ge {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) {i : Fin p} (hi : p₁ ≤ i.val) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xi : EuclideanSpace ℝ (Fin (d i))) :
    partialPrimalObj p₁ θ A b Q β i xik lam lamNext xi =
      θ i xi - ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin (A i) xi - b⟫_ℝ +
        (β i / 2) * ‖Matrix.toEuclideanLin (A i) (xi - xik)‖ ^ 2 := by
  rw [partialPrimalObj_def, partialBlockMatrix_ge A Q β hi, quadForm_smul_matrix,
    partial_quadForm_gram_ofLp]
  ring

/-- Representation of `partialPrimalObj` as `θ i + quadRegTerm`. -/
theorem partialPrimalObj_eq_add_quadRegTerm {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) (xi : EuclideanSpace ℝ (Fin (d i))) :
    partialPrimalObj p₁ θ A b Q β i xik lam lamNext xi =
      θ i xi + quadRegTerm (Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • lamNext - lam))
        ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (partialBlockMatrix p₁ A Q β i) xik xi := by
  rw [partialPrimalObj_def, quadRegTerm_def, inner_sub_right]
  have hadj : ⟪(2 : ℝ) • lamNext - lam, Matrix.toEuclideanLin (A i) xi⟫_ℝ =
      ⟪Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • lamNext - lam), xi⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]
  rw [hadj]
  ring

/-- Existence and uniqueness of the minimizer for each blockwise primal subproblem in the partial
proximal penalty dual-primal ALM whenever `0 < β i`, `i.val < p₁ → (Q i).PosDef`, and
`p₁ ≤ i.val → Function.Injective (A i).mulVec`. -/
theorem existsUnique_partialPrimalBlock {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {i : Fin p}
    (hXne : (X i).Nonempty) (hXcl : IsClosed (X i))
    (hθ : ConvexOn ℝ (X i) (θ i)) (hθ_lsc : LowerSemicontinuousOn (θ i) (X i))
    (hβ : 0 < β i) (hQ : i.val < p₁ → (Q i).PosDef)
    (hA : p₁ ≤ i.val → Function.Injective (A i).mulVec)
    (xik : EuclideanSpace ℝ (Fin (d i))) (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    ∃! xNext : EuclideanSpace ℝ (Fin (d i)),
      xNext ∈ X i ∧ IsMinOn (partialPrimalObj p₁ θ A b Q β i xik lam lamNext) (X i) xNext := by
  have heq : partialPrimalObj p₁ θ A b Q β i xik lam lamNext =
      fun xi ↦ θ i xi + quadRegTerm (Matrix.toEuclideanLin (A i)ᵀ ((2 : ℝ) • lamNext - lam))
        ⟪(2 : ℝ) • lamNext - lam, b⟫_ℝ (partialBlockMatrix p₁ A Q β i) xik xi := by
    ext xi
    exact partialPrimalObj_eq_add_quadRegTerm p₁ θ A b Q β i xik lam lamNext xi
  rw [heq]
  have hpd : (partialBlockMatrix p₁ A Q β i).PosDef :=
    (posDef_partialBlockMatrix_iff A hβ hQ).mpr hA
  exact existsUnique_quadRegMinOn hXne hXcl hθ hθ_lsc _ _ hpd xik

/-- Single-step relation of the `Λ`-projected partial proximal penalty dual-primal ALM. -/
def IsPartialPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω ωNext : MultiPrimalDual p d m) : Prop :=
  ωNext.snd = partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
    ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
      IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
        (X i) (ωNext.fst.ofLp i)

/-- Definitional unfolding of `IsPartialPDPALMStep`. -/
theorem isPartialPDPALMStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω ωNext : MultiPrimalDual p d m) :
    IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext =
      (ωNext.snd = partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i)) :=
  rfl

@[simp, grind =]
theorem isPartialPDPALMStep_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω ωNext : MultiPrimalDual p d m} :
    IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω ωNext ↔
      ωNext.snd = partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i) :=
  Iff.rfl

/-- Trajectory predicate for the `Λ`-projected partial proximal penalty dual-primal ALM. -/
def IsPartialPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω : ℕ → MultiPrimalDual p d m) : Prop :=
  ∀ k : ℕ, IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsPartialPDPALMTraj`. -/
theorem isPartialPDPALMTraj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (Λ : Set (EuclideanSpace ℝ (Fin m)))
    (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω : ℕ → MultiPrimalDual p d m) :
    IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω =
      ∀ k : ℕ, IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) :=
  rfl

@[simp, grind =]
theorem isPartialPDPALMTraj_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {Λ : Set (EuclideanSpace ℝ (Fin m))}
    {hΛne : Λ.Nonempty} {hΛcl : IsClosed Λ} {hΛcv : Convex ℝ Λ}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω : ℕ → MultiPrimalDual p d m} :
    IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω ↔
      ∀ k : ℕ, IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β (ω k) (ω (k + 1)) :=
  Iff.rfl

/-- Single-step relation of the unprojected equality-constraint partial proximal penalty dual-primal
ALM. -/
def IsEqPartialPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω ωNext : MultiPrimalDual p d m) : Prop :=
  ωNext.snd = partialEqDualUpdate A b β ω.snd ω.fst ∧
    ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
      IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
        (X i) (ωNext.fst.ofLp i)

/-- Definitional unfolding of `IsEqPartialPDPALMStep`. -/
theorem isEqPartialPDPALMStep_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω ωNext : MultiPrimalDual p d m) :
    IsEqPartialPDPALMStep p₁ θ X A b Q β ω ωNext =
      (ωNext.snd = partialEqDualUpdate A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i)) :=
  rfl

@[simp, grind =]
theorem isEqPartialPDPALMStep_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω ωNext : MultiPrimalDual p d m} :
    IsEqPartialPDPALMStep p₁ θ X A b Q β ω ωNext ↔
      ωNext.snd = partialEqDualUpdate A b β ω.snd ω.fst ∧
        ∀ i : Fin p, ωNext.fst.ofLp i ∈ X i ∧
          IsMinOn (partialPrimalObj p₁ θ A b Q β i (ω.fst.ofLp i) ω.snd ωNext.snd)
            (X i) (ωNext.fst.ofLp i) :=
  Iff.rfl

/-- Trajectory predicate for the unprojected equality-constraint partial proximal penalty
dual-primal ALM. -/
def IsEqPartialPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω : ℕ → MultiPrimalDual p d m) : Prop :=
  ∀ k : ℕ, IsEqPartialPDPALMStep p₁ θ X A b Q β (ω k) (ω (k + 1))

/-- Definitional unfolding of `IsEqPartialPDPALMTraj`. -/
theorem isEqPartialPDPALMTraj_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (ω : ℕ → MultiPrimalDual p d m) :
    IsEqPartialPDPALMTraj p₁ θ X A b Q β ω =
      ∀ k : ℕ, IsEqPartialPDPALMStep p₁ θ X A b Q β (ω k) (ω (k + 1)) :=
  rfl

@[simp, grind =]
theorem isEqPartialPDPALMTraj_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω : ℕ → MultiPrimalDual p d m} :
    IsEqPartialPDPALMTraj p₁ θ X A b Q β ω ↔
      ∀ k : ℕ, IsEqPartialPDPALMStep p₁ θ X A b Q β (ω k) (ω (k + 1)) :=
  Iff.rfl

/-- Equivalence between `IsPartialPDPALMStep` on `eqDualCone m` and `IsEqPartialPDPALMStep`. -/
theorem isPartialPDPALMStep_eqDualCone_iff_isEqPartialPDPALMStep {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {p₁ : ℕ} {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω ωNext : MultiPrimalDual p d m} :
    IsPartialPDPALMStep p₁ θ X (eqDualCone m) hne hcl hcv A b Q β ω ωNext ↔
      IsEqPartialPDPALMStep p₁ θ X A b Q β ω ωNext := by
  simp [isPartialPDPALMStep_iff, isEqPartialPDPALMStep_iff]

/-- Equivalence between `IsPartialPDPALMTraj` on `eqDualCone m` and `IsEqPartialPDPALMTraj`. -/
theorem isPartialPDPALMTraj_eqDualCone_iff_isEqPartialPDPALMTraj {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    {p₁ : ℕ} {θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    {X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i)))}
    (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m))
    {A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ} {b : EuclideanSpace ℝ (Fin m)}
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} {ω : ℕ → MultiPrimalDual p d m} :
    IsPartialPDPALMTraj p₁ θ X (eqDualCone m) hne hcl hcv A b Q β ω ↔
      IsEqPartialPDPALMTraj p₁ θ X A b Q β ω := by
  simp [isPartialPDPALMTraj_iff, isEqPartialPDPALMTraj_iff]

section DeterministicIterates

variable {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
variable (X : ∀ i : Fin p, Set (EuclideanSpace ℝ (Fin (d i))))
  (hXne : ∀ i, (X i).Nonempty) (hXcl : ∀ i, IsClosed (X i))
variable (Λ : Set (EuclideanSpace ℝ (Fin m)))
  (hΛne : Λ.Nonempty) (hΛcl : IsClosed Λ) (hΛcv : Convex ℝ Λ)
variable (θ : ∀ i : Fin p, EuclideanSpace ℝ (Fin (d i)) → ℝ)
  (hθ : ∀ i, ConvexOn ℝ (X i) (θ i)) (hθ_lsc : ∀ i, LowerSemicontinuousOn (θ i) (X i))
variable (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (b : EuclideanSpace ℝ (Fin m))
variable (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
variable (β : Fin p → ℝ) (hβ : ∀ i, 0 < β i) (hQ : ∀ i, i.val < p₁ → (Q i).PosDef)
variable (hA : ∀ i, p₁ ≤ i.val → Function.Injective (A i).mulVec)

/-- Unique blockwise primal minimizer selector for block `i : Fin p` of the partial proximal
penalty dual-primal ALM. -/
noncomputable def partialPrimalBlock (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (d i)) :=
  (existsUnique_partialPrimalBlock A b (hXne i) (hXcl i) (hθ i) (hθ_lsc i)
    (hβ i) (hQ i) (hA i) xik lam lamNext).choose

/-- Membership `partialPrimalBlock ... ∈ X i`. -/
theorem partialPrimalBlock_mem (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i xik lam lamNext ∈ X i :=
  (existsUnique_partialPrimalBlock A b (hXne i) (hXcl i) (hθ i) (hθ_lsc i)
    (hβ i) (hQ i) (hA i) xik lam lamNext).choose_spec.1.1

/-- Optimality `IsMinOn (partialPrimalObj ...) (X i) (partialPrimalBlock ...)`. -/
theorem partialPrimalBlock_isMinOn (i : Fin p) (xik : EuclideanSpace ℝ (Fin (d i)))
    (lam lamNext : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (partialPrimalObj p₁ θ A b Q β i xik lam lamNext) (X i)
      (partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i xik lam lamNext) :=
  (existsUnique_partialPrimalBlock A b (hXne i) (hXcl i) (hθ i) (hθ_lsc i)
    (hβ i) (hQ i) (hA i) xik lam lamNext).choose_spec.1.2

/-- Deterministic single-step operator of the `Λ`-projected partial proximal penalty dual-primal
ALM. -/
noncomputable def partialStep (ω : MultiPrimalDual p d m) : MultiPrimalDual p d m :=
  let lamNext := partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦
      partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i
        (ω.fst.ofLp i) ω.snd lamNext)
    lamNext

/-- Definitional unfolding of `partialStep`. -/
theorem partialStep_def (ω : MultiPrimalDual p d m) :
    partialStep p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω =
      mkMultiPrimalDual
        (WithLp.toLp 2 fun i ↦
          partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i
            (ω.fst.ofLp i) ω.snd (partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst))
        (partialDualUpdate Λ hΛne hΛcl hΛcv A b β ω.snd ω.fst) :=
  rfl

/-- `partialStep` satisfies `IsPartialPDPALMStep`. -/
theorem isPartialPDPALMStep_partialStep (ω : MultiPrimalDual p d m) :
    IsPartialPDPALMStep p₁ θ X Λ hΛne hΛcl hΛcv A b Q β ω
      (partialStep p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω) :=
  ⟨rfl, fun i ↦ ⟨partialPrimalBlock_mem p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i _ _ _,
    partialPrimalBlock_isMinOn p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i _ _ _⟩⟩

/-- Concrete iterate sequence generated by `partialStep` from initial iterate `ω₀`. -/
noncomputable def partialIter (ω₀ : MultiPrimalDual p d m) : ℕ → MultiPrimalDual p d m
  | 0 => ω₀
  | k + 1 =>
      partialStep p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA
        (partialIter ω₀ k)

@[simp, grind =]
theorem partialIter_zero (ω₀ : MultiPrimalDual p d m) :
    partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ 0 = ω₀ :=
  rfl

@[simp, grind =]
theorem partialIter_succ (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ (k + 1) =
      partialStep p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA
        (partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ k) :=
  rfl

/-- Every `partialIter` sequence is a valid `IsPartialPDPALMTraj` trajectory. -/
theorem isPartialPDPALMTraj_partialIter (ω₀ : MultiPrimalDual p d m) :
    IsPartialPDPALMTraj p₁ θ X Λ hΛne hΛcl hΛcv A b Q β
      (partialIter p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀) :=
  fun _ ↦ isPartialPDPALMStep_partialStep p₁ X hXne hXcl Λ hΛne hΛcl hΛcv θ hθ hθ_lsc A b Q β
    hβ hQ hA _

/-- Deterministic single-step operator of the unprojected equality-constraint partial proximal
penalty dual-primal ALM. -/
noncomputable def partialEqStep (ω : MultiPrimalDual p d m) : MultiPrimalDual p d m :=
  let lamNext := partialEqDualUpdate A b β ω.snd ω.fst
  mkMultiPrimalDual
    (WithLp.toLp 2 fun i ↦
      partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i
        (ω.fst.ofLp i) ω.snd lamNext)
    lamNext

/-- Definitional unfolding of `partialEqStep`. -/
theorem partialEqStep_def (ω : MultiPrimalDual p d m) :
    partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω =
      mkMultiPrimalDual
        (WithLp.toLp 2 fun i ↦
          partialPrimalBlock p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i
            (ω.fst.ofLp i) ω.snd (partialEqDualUpdate A b β ω.snd ω.fst))
        (partialEqDualUpdate A b β ω.snd ω.fst) :=
  rfl

/-- On `eqDualCone m`, `partialStep` coincides with `partialEqStep`. -/
@[simp, grind =]
theorem partialStep_eqDualCone (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m)) (ω : MultiPrimalDual p d m) :
    partialStep p₁ X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ hA ω =
      partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω := by
  simp [partialStep_def, partialEqStep_def]

/-- `partialEqStep` satisfies `IsEqPartialPDPALMStep`. -/
theorem isEqPartialPDPALMStep_partialEqStep (ω : MultiPrimalDual p d m) :
    IsEqPartialPDPALMStep p₁ θ X A b Q β ω
      (partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω) :=
  ⟨rfl, fun i ↦ ⟨partialPrimalBlock_mem p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i _ _ _,
    partialPrimalBlock_isMinOn p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA i _ _ _⟩⟩

/-- Concrete iterate sequence generated by `partialEqStep` from initial iterate `ω₀`. -/
noncomputable def partialEqIter (ω₀ : MultiPrimalDual p d m) : ℕ → MultiPrimalDual p d m
  | 0 => ω₀
  | k + 1 =>
      partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA (partialEqIter ω₀ k)

@[simp, grind =]
theorem partialEqIter_zero (ω₀ : MultiPrimalDual p d m) :
    partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ 0 = ω₀ :=
  rfl

@[simp, grind =]
theorem partialEqIter_succ (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ (k + 1) =
      partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA
        (partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ k) :=
  rfl

/-- On `eqDualCone m`, `partialIter` agrees with `partialEqIter` at every step. -/
@[simp, grind =]
theorem partialIter_eqDualCone (hne : (eqDualCone m).Nonempty) (hcl : IsClosed (eqDualCone m))
    (hcv : Convex ℝ (eqDualCone m)) (ω₀ : MultiPrimalDual p d m) (k : ℕ) :
    partialIter p₁ X hXne hXcl (eqDualCone m) hne hcl hcv θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ k =
      partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Every `partialEqIter` sequence is a valid `IsEqPartialPDPALMTraj` trajectory. -/
theorem isEqPartialPDPALMTraj_partialEqIter (ω₀ : MultiPrimalDual p d m) :
    IsEqPartialPDPALMTraj p₁ θ X A b Q β
      (partialEqIter p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA ω₀) :=
  fun _ ↦ isEqPartialPDPALMStep_partialEqStep p₁ X hXne hXcl θ hθ hθ_lsc A b Q β hβ hQ hA _

end DeterministicIterates

end Algorithm

/-! ### 2. Partial Metric Matrix and Positive-Definiteness Characterization -/

section MetricMatrix

/-- Horizontally stacked constraint matrix `[A_1 ... A_p]` indexed by `Fin m × Σ i, Fin (d i)`. -/
def partialStackedMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) :
    Matrix (Fin m) (Σ i : Fin p, Fin (d i)) ℝ :=
  Matrix.of fun j s ↦ A s.1 j s.2

/-- Partial block metric matrix `H` governing the variational analysis of the partial proximal
penalty dual-primal ALM: `(1, 1)` block `Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β)`,
`(1, 2)` block `-(partialStackedMatrix A)ᵀ`, `(2, 1)` block `-partialStackedMatrix A`, and
`(2, 2)` block `(∑ i : Fin p, (β i)⁻¹) • 1`. -/
noncomputable def partialMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) :
    Matrix ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β))
    (-(partialStackedMatrix A)ᵀ)
    (-(partialStackedMatrix A))
    ((∑ i : Fin p, (β i)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Definitional unfolding of `partialMetricMatrix`. -/
theorem partialMetricMatrix_def {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) :
    partialMetricMatrix p₁ A Q β =
      Matrix.fromBlocks
        (Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β))
        (-(partialStackedMatrix A)ᵀ)
        (-(partialStackedMatrix A))
        ((∑ i : Fin p, (β i)⁻¹) • (1 : Matrix (Fin m) (Fin m) ℝ)) :=
  rfl

/-- Symmetry of `partialMetricMatrix p₁ A Q β` when proximal blocks `i.val < p₁` have symmetric
`Q i`. -/
theorem isSymm_partialMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    (β : Fin p → ℝ) (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).IsSymm) :
    (partialMetricMatrix p₁ A Q β).IsSymm := by
  rw [Matrix.IsSymm, partialMetricMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.blockDiagonal'_transpose, transpose_neg, transpose_neg, transpose_transpose,
    transpose_smul, transpose_one]
  refine congrArg₂ (fun X Y ↦ Matrix.fromBlocks X (-(partialStackedMatrix A)ᵀ) Y _) ?_ rfl
  ext ⟨i, r⟩ ⟨i', r'⟩
  by_cases h : i = i'
  · subst h
    simp only [Matrix.blockDiagonal'_apply_eq]
    exact congrFun (congrFun (isSymm_partialBlockMatrix p₁ A β i (hQ i)).eq r) r'
  · simp [Matrix.blockDiagonal'_apply, h]

private lemma partialStacked_mulVec_ofLp {p : ℕ} {d : Fin p → ℕ} {m : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ) (x : MultiPrimal p d) (j : Fin m) :
    ((partialStackedMatrix A).mulVec fun s : Σ i : Fin p, Fin (d i) ↦ (x.ofLp s.1).ofLp s.2) j =
      (∑ i : Fin p, Matrix.toEuclideanLin (A i) (x.ofLp i)).ofLp j := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [partialStackedMatrix, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- Bilinear dot-product expansion of `partialMetricMatrix p₁ A Q β` on `MultiPrimalDual p d m`. -/
theorem dotProduct_partialMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    (β : Fin p → ℝ) (u v : MultiPrimalDual p d m) :
    dotProduct (multiPrimalDualEquiv p d m u).ofLp
        ((partialMetricMatrix p₁ A Q β).mulVec (multiPrimalDualEquiv p d m v).ofLp) =
      (∑ i : Fin p,
        ⟪u.fst.ofLp i, Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i) (v.fst.ofLp i) -
            Matrix.toEuclideanLin (A i)ᵀ v.snd⟫_ℝ) +
        ⟪u.snd, -(∑ i : Fin p, Matrix.toEuclideanLin (A i) (v.fst.ofLp i)) +
          (∑ i : Fin p, (β i)⁻¹) • v.snd⟫_ℝ := by
  rw [ofLp_multiPrimalDualEquiv, ofLp_multiPrimalDualEquiv, partialMetricMatrix_def,
    Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have hcomp_inl : ∀ w : MultiPrimalDual p d m,
      (Sum.elim (fun s : Σ i : Fin p, Fin (d i) ↦ (w.fst.ofLp s.1).ofLp s.2) w.snd.ofLp) ∘
        Sum.inl = fun s ↦ (w.fst.ofLp s.1).ofLp s.2 := fun _ ↦ rfl
  have hcomp_inr : ∀ w : MultiPrimalDual p d m,
      (Sum.elim (fun s : Σ i : Fin p, Fin (d i) ↦ (w.fst.ofLp s.1).ofLp s.2) w.snd.ofLp) ∘
        Sum.inr = w.snd.ofLp := fun _ ↦ rfl
  rw [hcomp_inl u, hcomp_inl v, hcomp_inr u, hcomp_inr v]
  have hleft_eq :
      Sum.elim (Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β) *ᵥ
          (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) + -(partialStackedMatrix A)ᵀ *ᵥ v.snd.ofLp)
        (-partialStackedMatrix A *ᵥ (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) +
          ((∑ i : Fin p, (β i)⁻¹) • 1) *ᵥ v.snd.ofLp) ∘ Sum.inl =
      Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β) *ᵥ
          (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) +
        -(partialStackedMatrix A)ᵀ *ᵥ v.snd.ofLp := rfl
  have hright_eq :
      Sum.elim (Matrix.blockDiagonal' (partialBlockMatrix p₁ A Q β) *ᵥ
          (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) + -(partialStackedMatrix A)ᵀ *ᵥ v.snd.ofLp)
        (-partialStackedMatrix A *ᵥ (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) +
          ((∑ i : Fin p, (β i)⁻¹) • 1) *ᵥ v.snd.ofLp) ∘ Sum.inr =
      -partialStackedMatrix A *ᵥ (fun s ↦ (v.fst.ofLp s.1).ofLp s.2) +
        ((∑ i : Fin p, (β i)⁻¹) • 1) *ᵥ v.snd.ofLp := rfl
  rw [hleft_eq, hright_eq]
  congr 1
  · rw [dotProduct_add, neg_mulVec, dotProduct_neg, dotProduct, dotProduct,
      Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sub_right, inner_toEuclideanLin_right, inner_toEuclideanLin_right, sub_eq_add_neg]
    congr 1
    rw [dotProduct]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine congrArg (fun z ↦ (u.fst.ofLp i).ofLp r * z) ?_
      refine Finset.sum_congr rfl fun r' _ ↦ ?_
      simp [Matrix.blockDiagonal'_apply]
    · intro i' _ hi'
      refine Finset.sum_eq_zero fun r' _ ↦ ?_
      simp [Matrix.blockDiagonal'_apply, hi'.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [inner_add_right, inner_neg_right, real_inner_smul_right, dotProduct_add, neg_mulVec,
      dotProduct_neg, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    · rw [PiLp.inner_apply, dotProduct]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [partialStacked_mulVec_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
    · rw [PiLp.inner_apply, dotProduct]
      refine congrArg (fun z ↦ (∑ i : Fin p, (β i)⁻¹) * z) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Sum-of-squares decomposition of the quadratic form induced by `partialMetricMatrix` for
`∀ i, 0 < β i`:
`ωᵀ H ω = ∑ i, ‖(√(β_i))⁻¹ λ - √(β_i) A_i x_i‖ ^ 2 + ∑_{i < p₁} x_iᵀ Q_i x_i`. -/
theorem quadForm_partialMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} (p₁ : ℕ)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    (Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ)
    {β : Fin p → ℝ} (hβ : ∀ i : Fin p, 0 < β i) (ω : MultiPrimalDual p d m) :
    quadForm (partialMetricMatrix p₁ A Q β) (multiPrimalDualEquiv p d m ω).ofLp =
      (∑ i : Fin p,
        ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < p₁),
          quadForm (Q i) (ω.fst.ofLp i).ofLp := by
  rw [quadForm_def, dotProduct_partialMetricMatrix]
  have hfst : (∑ i : Fin p,
      ⟪ω.fst.ofLp i, Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i) (ω.fst.ofLp i) -
          Matrix.toEuclideanLin (A i)ᵀ ω.snd⟫_ℝ) =
      (∑ i : Fin p, β i * ‖Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < p₁),
          quadForm (Q i) (ω.fst.ofLp i).ofLp) -
        ∑ i : Fin p, ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ := by
    have hterm : ∀ i : Fin p,
        ⟪ω.fst.ofLp i, Matrix.toEuclideanLin (partialBlockMatrix p₁ A Q β i) (ω.fst.ofLp i) -
            Matrix.toEuclideanLin (A i)ᵀ ω.snd⟫_ℝ =
          (β i * ‖Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 +
            (if i.val < p₁ then quadForm (Q i) (ω.fst.ofLp i).ofLp else 0)) -
          ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ := by
      intro i
      rw [inner_sub_right, inner_toEuclideanLin_right, ← quadForm_def,
        ← inner_toEuclideanLin_transpose, real_inner_comm (Matrix.toEuclideanLin (A i) _)]
      by_cases hi : i.val < p₁
      · simp only [partialBlockMatrix_lt A Q β hi, quadForm_add_matrix, quadForm_smul_matrix,
          partial_quadForm_gram_ofLp, hi, ↓reduceIte]
      · simp only [partialBlockMatrix_ge A Q β (Nat.le_of_not_lt hi), quadForm_smul_matrix,
          partial_quadForm_gram_ofLp, hi, ↓reduceIte, add_zero]
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hsnd : ⟪ω.snd, -(∑ i : Fin p, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)) +
        (∑ i : Fin p, (β i)⁻¹) • ω.snd⟫_ℝ =
      (∑ i : Fin p, (β i)⁻¹ * ‖ω.snd‖ ^ 2) -
        ∑ i : Fin p, ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ := by
    rw [inner_add_right, inner_neg_right, real_inner_smul_right, inner_sum,
      real_inner_self_eq_norm_sq, Finset.sum_mul]
    ring
  have hsq : ∀ i : Fin p,
      ‖(Real.sqrt (β i))⁻¹ • ω.snd -
        Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 =
      (β i)⁻¹ * ‖ω.snd‖ ^ 2 - 2 * ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ +
        β i * ‖Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 := by
    intro i
    have hsβ : 0 < Real.sqrt (β i) := Real.sqrt_pos.mpr (hβ i)
    have hsq_sqrt : Real.sqrt (β i) ^ 2 = β i := Real.sq_sqrt (hβ i).le
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsβ.le),
      Real.norm_of_nonneg hsβ.le, mul_pow, mul_pow, inv_pow, hsq_sqrt,
      real_inner_smul_left, real_inner_smul_right]
    have hcancel : (Real.sqrt (β i))⁻¹ *
        (Real.sqrt (β i) * ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ) =
        ⟪ω.snd, Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)⟫_ℝ := by
      rw [← mul_assoc, inv_mul_cancel₀ hsβ.ne', one_mul]
    rw [hcancel]
  rw [hfst, hsnd]
  simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- Unconditional positive semidefiniteness of `partialMetricMatrix p₁ A Q β` whenever
`∀ i, 0 < β i` and `∀ i, i.val < p₁ → (Q i).PosSemidef`. -/
theorem posSemidef_partialMetricMatrix {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosSemidef) :
    (partialMetricMatrix p₁ A Q β).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_partialMetricMatrix p₁ A β fun i hi ↦
        Matrix.isHermitian_iff_isSymm.mp (hQ i hi).isHermitian))
    fun v ↦ ?_
  let u : EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) := WithLp.toLp 2 v
  let ω : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm u
  have hω_ofLp : (multiPrimalDualEquiv p d m ω).ofLp = v := by simp [ω, u]
  have hstar : star v = (multiPrimalDualEquiv p d m ω).ofLp := by rw [hω_ofLp]; rfl
  rw [hstar, ← hω_ofLp, ← quadForm_def, quadForm_partialMetricMatrix p₁ A Q hβ ω]
  refine add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun i hi ↦ ?_)
  exact quadForm_nonneg_of_posSemidef (hQ i (Finset.mem_filter.mp hi).2) _

/-- Sharp necessary and sufficient positive-definiteness characterization for `partialMetricMatrix`:
when `1 ≤ p₁`, `p₁ ≤ p`, `∀ i, 0 < β i`, and `∀ i, i.val < p₁ → (Q i).PosDef`, the partial metric
matrix is positive definite if and only if every unproximalized constraint matrix `A i` (`p₁ ≤ i`)
has injective matrix-vector product `(A i).mulVec`. -/
theorem posDef_partialMetricMatrix_iff {p : ℕ} {d : Fin p → ℕ} {m : ℕ} {p₁ : ℕ}
    (hp₁_pos : 1 ≤ p₁) (hp₁_le : p₁ ≤ p)
    (A : ∀ i : Fin p, Matrix (Fin m) (Fin (d i)) ℝ)
    {Q : ∀ i : Fin p, Matrix (Fin (d i)) (Fin (d i)) ℝ}
    {β : Fin p → ℝ} (hβ : ∀ i : Fin p, 0 < β i)
    (hQ : ∀ i : Fin p, i.val < p₁ → (Q i).PosDef) :
    (partialMetricMatrix p₁ A Q β).PosDef ↔
      ∀ i : Fin p, p₁ ≤ i.val → Function.Injective (A i).mulVec := by
  have hp_pos : 0 < p := lt_of_lt_of_le (Nat.zero_lt_of_lt hp₁_pos) hp₁_le
  have hsymm : (partialMetricMatrix p₁ A Q β).IsSymm :=
    isSymm_partialMetricMatrix p₁ A β fun i hi ↦
      Matrix.isHermitian_iff_isSymm.mp (hQ i hi).isHermitian
  constructor
  · intro hpd i hi u v huv
    by_contra hne
    let w : EuclideanSpace ℝ (Fin (d i)) := WithLp.toLp 2 (u - v)
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hne
      exact sub_eq_zero.mp (congrArg (fun z : EuclideanSpace ℝ (Fin (d i)) ↦ z.ofLp) hw0)
    let x : MultiPrimal p d := WithLp.toLp 2 fun j ↦ if hj : j = i then hj ▸ w else 0
    let ω : MultiPrimalDual p d m := mkMultiPrimalDual x 0
    have hx_ne : ω.fst ≠ 0 := by
      intro hx0
      apply hw_ne
      have := congrArg (fun z : MultiPrimal p d ↦ z.ofLp i) hx0
      simpa [ω, x] using this
    have hω_ne : (multiPrimalDualEquiv p d m ω).ofLp ≠ 0 := by
      intro h0
      apply hx_ne
      have hω_eq : (multiPrimalDualEquiv p d m ω).ofLp = (multiPrimalDualEquiv p d m 0).ofLp := by
        rw [h0, map_zero]; rfl
      have hω0 : ω = 0 := (multiPrimalDualEquiv p d m).injective (WithLp.ofLp_injective 2 hω_eq)
      exact congrArg Prod.fst (congrArg (fun z : MultiPrimalDual p d m ↦ z.ofLp) hω0)
    have hpos : 0 < quadForm (partialMetricMatrix p₁ A Q β)
        (multiPrimalDualEquiv p d m ω).ofLp :=
      quadForm_pos_of_posDef hpd hω_ne
    have hAw : Matrix.toEuclideanLin (A i) w = 0 := by
      apply WithLp.ofLp_injective 2
      change (A i).mulVec (u - v) = 0
      rw [Matrix.mulVec_sub, huv, sub_self]
    have hsum1 : (∑ j : Fin p,
        ‖(Real.sqrt (β j))⁻¹ • ω.snd -
          Real.sqrt (β j) • Matrix.toEuclideanLin (A j) (ω.fst.ofLp j)‖ ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsnd0 : ω.snd = 0 := rfl
      rw [hsnd0, smul_zero, zero_sub, norm_neg]
      by_cases hj : j = i
      · subst hj
        have hxj : ω.fst.ofLp j = w := by simp [ω, x]
        rw [hxj, hAw, smul_zero, norm_zero, sq, mul_zero]
      · have hxj : ω.fst.ofLp j = 0 := by simp [ω, x, hj]
        rw [hxj, map_zero, smul_zero, norm_zero, sq, mul_zero]
    have hsum2 : (∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ j.val < p₁),
        quadForm (Q j) (ω.fst.ofLp j).ofLp) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j.val < p₁ := (Finset.mem_filter.mp hj).2
      have hji : j ≠ i := fun h ↦ absurd (h ▸ hj_lt) (Nat.not_lt.mpr hi)
      have hxj : ω.fst.ofLp j = 0 := by simp [ω, x, hji]
      rw [hxj]
      exact quadForm_zero (Q j)
    rw [quadForm_partialMetricMatrix p₁ A Q hβ ω, hsum1, hsum2, add_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro hinj
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
      fun v hv ↦ ?_
    let u : EuclideanSpace ℝ ((Σ i : Fin p, Fin (d i)) ⊕ Fin m) := WithLp.toLp 2 v
    let ω : MultiPrimalDual p d m := (multiPrimalDualEquiv p d m).symm u
    have hω_ofLp : (multiPrimalDualEquiv p d m ω).ofLp = v := by simp [ω, u]
    have hstar : star v = (multiPrimalDualEquiv p d m ω).ofLp := by rw [hω_ofLp]; rfl
    rw [hstar, ← hω_ofLp, ← quadForm_def, quadForm_partialMetricMatrix p₁ A Q hβ ω]
    have hnn1 : 0 ≤ ∑ i : Fin p,
        ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < p₁),
        quadForm (Q i) (ω.fst.ofLp i).ofLp :=
      Finset.sum_nonneg fun i hi ↦
        quadForm_nonneg_of_posSemidef (hQ i (Finset.mem_filter.mp hi).2).posSemidef _
    refine lt_of_le_of_ne (add_nonneg hnn1 hnn2) (Ne.symm fun hz ↦ hv ?_)
    have hsum1_zero : (∑ i : Fin p,
        ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2) = 0 := by
      linarith
    have hsum2_zero : (∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ i.val < p₁),
        quadForm (Q i) (ω.fst.ofLp i).ofLp) = 0 := by
      linarith
    have hterm1 : ∀ i : Fin p,
        (Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i) = 0 := by
      intro i
      have hsq0 : ‖(Real.sqrt (β i))⁻¹ • ω.snd -
          Real.sqrt (β i) • Matrix.toEuclideanLin (A i) (ω.fst.ofLp i)‖ ^ 2 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hsum1_zero
          i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hterm2 : ∀ i : Fin p, i.val < p₁ → ω.fst.ofLp i = 0 := by
      intro i hi
      have hq0 : quadForm (Q i) (ω.fst.ofLp i).ofLp = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦
          quadForm_nonneg_of_posSemidef (hQ j (Finset.mem_filter.mp hj).2).posSemidef _)
          |>.mp hsum2_zero i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact WithLp.ofLp_injective 2 ((quadForm_eq_zero_iff_of_posDef (hQ i hi)).mp hq0)
    let i₀ : Fin p := ⟨0, hp_pos⟩
    have hi₀_lt : i₀.val < p₁ := hp₁_pos
    have hxi₀ : ω.fst.ofLp i₀ = 0 := hterm2 i₀ hi₀_lt
    have hsnd0 : ω.snd = 0 := by
      have ht := hterm1 i₀
      rw [hxi₀, map_zero, smul_zero, sub_zero] at ht
      have hinv_ne : (Real.sqrt (β i₀))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (hβ i₀)).ne'
      exact (smul_eq_zero.mp ht).resolve_left hinv_ne
    have hfst0 : ∀ i : Fin p, ω.fst.ofLp i = 0 := by
      intro i
      by_cases hi : i.val < p₁
      · exact hterm2 i hi
      · have hge : p₁ ≤ i.val := Nat.le_of_not_lt hi
        have ht := hterm1 i
        rw [hsnd0, smul_zero, zero_sub, neg_eq_zero] at ht
        have hsβ_ne : Real.sqrt (β i) ≠ 0 := (Real.sqrt_pos.mpr (hβ i)).ne'
        have hAi0 : Matrix.toEuclideanLin (A i) (ω.fst.ofLp i) = 0 :=
          (smul_eq_zero.mp ht).resolve_left hsβ_ne
        have hmul0 : (A i).mulVec (ω.fst.ofLp i).ofLp = (A i).mulVec 0 := by
          rw [Matrix.mulVec_zero]
          exact congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w.ofLp) hAi0
        exact WithLp.ofLp_injective 2 (hinj i hge hmul0)
    have hω0 : ω = 0 := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (WithLp.ofLp_injective 2 (funext hfst0)) hsnd0
    rw [← hω_ofLp, hω0, map_zero]
    rfl

end MetricMatrix

end Papers.arxiv_2305_03922
