module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.EdgePerturbation

import Mathlib.Tactic.FinCases

/-!
# Algorithm `eKG2`, Wilkinson Perturbation Sensitivity, and Perron-Root Bounds

Formalization of Section 4.1.2 (`eKG2`), Remark 4, and Remark 5 of Silvia Noschese
and Lothar Reichel, *Network analysis with the aid of the path length matrix*
(`arXiv:2305.07978v1`):

1. **Unit left and right Perron vectors (`lines 757–763`)**: `IsRightPerronVec`, `IsLeftPerronVec`,
   positivity of the coordinate sum, and coincidence for symmetric matrices.
2. **Wilkinson perturbation matrix and exact sensitivity (`lines 763–774`)**:
   `wilkinsonMatrix leftVec rightVec = vecMulVec leftVec rightVec`, transpose and nonnegativity
   properties, the exact eigenvalue perturbation identity
   `δρ * (v ⬝ᵥ u') = ∑ i, ∑ j, wilkinsonMatrix v u' i j * E i j`, and rank-one / symmetric rank-two
   edge-sensitivity evaluations (`\eqref{Atilde1}`, `\eqref{Atilde2}`).
3. **Algorithm `eKG2` (`lines 765–817`)**: `IsEKG2Pair` characterizing support entries maximizing
   `W_K = y_K x_Kᵀ`, deterministic lexicographic tie-breaking selector `eKG2Pair`, the full
   `eKG2` algorithm returning `(Ã, e_G^K)`, rank-one/rank-two perturbed adjacency identities, and
   monotonicity `globalKEfficiency A K ≤ globalKEfficiency Ã K`.
4. **Remarks 4 and 5 (`lines 826–862`)**: `‖h_K‖₁ = n(n - 1) e_G^K`,
   `‖h_K‖_∞ ≤ ‖h_K‖₁`, and Collatz–Wielandt bounds
   `min_i h_i^K ≤ ρ_K ≤ max_i h_i^K ≤ n(n - 1) e_G^K`.

## Main declarations

- `IsRightPerronVec`, `isRightPerronVec_def`, `isRightPerronVec_iff`, `isRightPerronVec_sum_pos`
- `IsLeftPerronVec`, `isLeftPerronVec_def`, `isLeftPerronVec_iff`, `isSymm_isLeftPerronVec_iff`
- `wilkinsonMatrix`, `wilkinsonMatrix_def`, `wilkinsonMatrix_apply`, `wilkinsonMatrix_transpose`,
  `isSymm_wilkinsonMatrix_self`, `wilkinsonMatrix_nonneg`
- `eigenvalue_perturbation_exact`, `wilkinson_rankOne_edge_sensitivity`,
  `wilkinson_symmRankTwo_edge_sensitivity`
- `IsEKG2Pair`, `isEKG2Pair_def`, `isEKG2Pair_iff`, `isSymm_isEKG2Pair_iff`
- `eKG2Pair`, `eKG2Pair_def`, `eKG2Pair_spec`
- `eKG2`, `eKG2_def`, `eKG2_snd`, `eKG2_fst_eq_add_vecMulVec_of_false`,
  `eKG2_fst_eq_add_vecMulVec_of_true`, `isSimpleWeightMatrix_globalKEfficiency_le_eKG2`
- `harmonicKOut_l1_eq_efficiency_mul`, `harmonicKOut_sup_le_sum`,
  `collatz_wielandt_harmonicKIn_bounds`, `collatz_wielandt_harmonicKOut_bounds`,
  `isSymm_perronRoot_le_efficiency_mul`

## Source correspondence

- `main.tex`:
  - Section 4.1.2 (`eKG2`, lines 756–817): `IsRightPerronVec`, `IsLeftPerronVec`,
    `wilkinsonMatrix`, `eigenvalue_perturbation_exact`, `wilkinson_rankOne_edge_sensitivity`,
    `IsEKG2Pair`, `eKG2Pair`, `eKG2`.
  - Section 4.1.2, Remark 4 (lines 826–836): `harmonicKOut_l1_eq_efficiency_mul`,
    `harmonicKOut_sup_le_sum`, `isSimpleWeightMatrix_globalKEfficiency_le_eKG2`.
  - Section 4.1.2, Remark 5 (`\label{rho}`, lines 838–862):
    `collatz_wielandt_harmonicKIn_bounds`, `collatz_wielandt_harmonicKOut_bounds`,
    `isSymm_perronRoot_le_efficiency_mul`.
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### 1. Unit left and right Perron vectors (`lines 757–763`) -/

section PerronVectors

variable {V : Type*} [Fintype V]

/-- A vector `u : V → ℝ` is a unit right Perron vector of `M` for eigenvalue `ρ` if `0 < ρ`,
every entry `u i` is strictly positive, `∑ i, u i ^ 2 = 1`, and `M *ᵥ u = ρ • u`. -/
def IsRightPerronVec (M : Matrix V V ℝ) (ρ : ℝ) (u : V → ℝ) : Prop :=
  0 < ρ ∧ (∀ i, 0 < u i) ∧ (∑ i, u i ^ 2 = 1) ∧ M *ᵥ u = ρ • u

/-- Definitional unfolding of `IsRightPerronVec`. -/
theorem isRightPerronVec_def (M : Matrix V V ℝ) (ρ : ℝ) (u : V → ℝ) :
    IsRightPerronVec M ρ u ↔
      0 < ρ ∧ (∀ i, 0 < u i) ∧ (∑ i, u i ^ 2 = 1) ∧ M *ᵥ u = ρ • u := by
  rfl

/-- Characterization of `IsRightPerronVec`. -/
@[simp, grind =]
theorem isRightPerronVec_iff {M : Matrix V V ℝ} {ρ : ℝ} {u : V → ℝ} :
    IsRightPerronVec M ρ u ↔
      0 < ρ ∧ (∀ i, 0 < u i) ∧ (∑ i, u i ^ 2 = 1) ∧ M *ᵥ u = ρ • u := by
  rfl

/-- On any nonempty vertex type, the entry sum (`ℓ¹`-norm) of a right Perron vector is strictly
positive. -/
theorem isRightPerronVec_sum_pos [Nonempty V] {M : Matrix V V ℝ} {ρ : ℝ} {u : V → ℝ}
    (hu : IsRightPerronVec M ρ u) : 0 < ∑ i, u i :=
  Finset.sum_pos (fun i _ ↦ (isRightPerronVec_iff.mp hu).2.1 i) Finset.univ_nonempty

/-- A vector `v : V → ℝ` is a unit left Perron vector of `M` for eigenvalue `ρ` if it is a unit
right Perron vector of `Mᵀ` (`vᵀ M = ρ vᵀ`). -/
def IsLeftPerronVec (M : Matrix V V ℝ) (ρ : ℝ) (v : V → ℝ) : Prop :=
  IsRightPerronVec Mᵀ ρ v

/-- Definitional unfolding of `IsLeftPerronVec`. -/
theorem isLeftPerronVec_def (M : Matrix V V ℝ) (ρ : ℝ) (v : V → ℝ) :
    IsLeftPerronVec M ρ v ↔ IsRightPerronVec Mᵀ ρ v := by
  rfl

/-- Characterization of `IsLeftPerronVec`. -/
@[simp, grind =]
theorem isLeftPerronVec_iff {M : Matrix V V ℝ} {ρ : ℝ} {v : V → ℝ} :
    IsLeftPerronVec M ρ v ↔ IsRightPerronVec Mᵀ ρ v := by
  rfl

/-- For symmetric matrices (`Mᵀ = M`), unit left and right Perron vectors coincide. -/
theorem isSymm_isLeftPerronVec_iff {M : Matrix V V ℝ} (hM : M.IsSymm) (ρ : ℝ) (v : V → ℝ) :
    IsLeftPerronVec M ρ v ↔ IsRightPerronVec M ρ v := by
  rw [isLeftPerronVec_iff, hM]

end PerronVectors

/-! ### 2. Wilkinson perturbation matrix and exact sensitivity (`lines 763–774`) -/

section WilkinsonPerturbation

variable {V : Type*}

/-- The Wilkinson perturbation matrix `W = y xᵀ = vecMulVec leftVec rightVec`, whose `(i, j)`
entry `leftVec i * rightVec j` governs first-order eigenvalue sensitivity to perturbations of
entry `(i, j)`. -/
def wilkinsonMatrix (leftVec rightVec : V → ℝ) : Matrix V V ℝ :=
  vecMulVec leftVec rightVec

/-- Definitional unfolding of `wilkinsonMatrix`. -/
theorem wilkinsonMatrix_def (leftVec rightVec : V → ℝ) :
    wilkinsonMatrix leftVec rightVec = vecMulVec leftVec rightVec := by
  rfl

/-- Entrywise evaluation of `wilkinsonMatrix`. -/
@[simp, grind =]
theorem wilkinsonMatrix_apply (leftVec rightVec : V → ℝ) (i j : V) :
    wilkinsonMatrix leftVec rightVec i j = leftVec i * rightVec j := by
  rfl

/-- Transposing `wilkinsonMatrix leftVec rightVec` swaps the left and right vectors. -/
theorem wilkinsonMatrix_transpose (leftVec rightVec : V → ℝ) :
    (wilkinsonMatrix leftVec rightVec)ᵀ = wilkinsonMatrix rightVec leftVec := by
  ext i j
  simp [mul_comm]

/-- When left and right vectors coincide (`x = y`), `wilkinsonMatrix x x` is symmetric. -/
theorem isSymm_wilkinsonMatrix_self (x : V → ℝ) :
    (wilkinsonMatrix x x).IsSymm := by
  rw [Matrix.IsSymm, wilkinsonMatrix_transpose]

/-- Entrywise nonnegativity of `wilkinsonMatrix` for entrywise nonnegative vectors. -/
theorem wilkinsonMatrix_nonneg {leftVec rightVec : V → ℝ}
    (hl : ∀ i, 0 ≤ leftVec i) (hr : ∀ j, 0 ≤ rightVec j) (i j : V) :
    0 ≤ wilkinsonMatrix leftVec rightVec i j :=
  mul_nonneg (hl i) (hr j)

/-- **Exact Wilkinson eigenvalue perturbation identity** (`\cite[Section 2]{W}`, lines 763–764):
if `Mᵀ *ᵥ v = ρ • v` and `(M + E) *ᵥ u' = (ρ + δρ) • u'`, then
`δρ * (v ⬝ᵥ u') = ∑ i, ∑ j, wilkinsonMatrix v u' i j * E i j`. -/
theorem eigenvalue_perturbation_exact [Fintype V] {M E : Matrix V V ℝ} {ρ δρ : ℝ}
    {v u' : V → ℝ} (hv : Mᵀ *ᵥ v = ρ • v) (hu' : (M + E) *ᵥ u' = (ρ + δρ) • u') :
    δρ * (v ⬝ᵥ u') = ∑ i, ∑ j, wilkinsonMatrix v u' i j * E i j := by
  have hdot : v ⬝ᵥ ((M + E) *ᵥ u') = v ⬝ᵥ ((ρ + δρ) • u') := congrArg (dotProduct v) hu'
  have hlhs : v ⬝ᵥ ((M + E) *ᵥ u') = ρ * (v ⬝ᵥ u') + v ⬝ᵥ (E *ᵥ u') := by
    rw [add_mulVec, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose, hv,
      smul_dotProduct, smul_eq_mul]
  have hrhs : v ⬝ᵥ ((ρ + δρ) • u') = ρ * (v ⬝ᵥ u') + δρ * (v ⬝ᵥ u') := by
    rw [dotProduct_smul, smul_eq_mul, add_mul]
  have hve : v ⬝ᵥ (E *ᵥ u') = ∑ i, ∑ j, wilkinsonMatrix v u' i j * E i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, wilkinsonMatrix_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

/-- Rank-one edge sensitivity (`\eqref{Atilde1}`, lines 764–773): for a rank-one edge reduction
`E = (-γ) • vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1)`, the Wilkinson inner product equals
`γ * wilkinsonMatrix v u h₁ h₂`. -/
theorem wilkinson_rankOne_edge_sensitivity [Fintype V] [DecidableEq V]
    (v u : V → ℝ) (h₁ h₂ : V) (γ : ℝ) :
    let E : Matrix V V ℝ := (-γ) • vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1)
    ∑ i, ∑ j, wilkinsonMatrix v u i j * (-E i j) = γ * wilkinsonMatrix v u h₁ h₂ := by
  intro E
  have hentry : ∀ i j : V,
      wilkinsonMatrix v u i j * (-E i j) =
        if i = h₁ then (if j = h₂ then γ * wilkinsonMatrix v u h₁ h₂ else 0) else 0 := by
    intro i j
    dsimp only [E]
    rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply]
    by_cases hi : i = h₁ <;> by_cases hj : j = h₂
    · subst hi hj
      simp
      ring
    · subst hi
      simp [hj]
    · subst hj
      simp [hi]
    · simp [hi, hj]
  simp_rw [hentry]
  simp [Finset.sum_ite_eq']

/-- Symmetric rank-two edge sensitivity (`\eqref{Atilde2}`, lines 775–776): for an undirected edge
reduction `E = (-γ) • (1_{h₁} 1_{h₂}ᵀ + 1_{h₂} 1_{h₁}ᵀ)`, the Wilkinson inner product equals
`γ * (wilkinsonMatrix v u h₁ h₂ + wilkinsonMatrix v u h₂ h₁)`. -/
theorem wilkinson_symmRankTwo_edge_sensitivity [Fintype V] [DecidableEq V]
    (v u : V → ℝ) (h₁ h₂ : V) (γ : ℝ) :
    let E : Matrix V V ℝ :=
      (-γ) • (vecMulVec (Pi.single h₁ 1) (Pi.single h₂ 1) +
        vecMulVec (Pi.single h₂ 1) (Pi.single h₁ 1))
    ∑ i, ∑ j, wilkinsonMatrix v u i j * (-E i j) =
      γ * (wilkinsonMatrix v u h₁ h₂ + wilkinsonMatrix v u h₂ h₁) := by
  intro E
  have hsplit : ∀ i j : V,
      wilkinsonMatrix v u i j * (-E i j) =
        wilkinsonMatrix v u i j *
            (-((-γ) • vecMulVec (Pi.single h₁ (1 : ℝ)) (Pi.single h₂ (1 : ℝ))) i j) +
          wilkinsonMatrix v u i j *
            (-((-γ) • vecMulVec (Pi.single h₂ (1 : ℝ)) (Pi.single h₁ (1 : ℝ))) i j) := by
    intro i j
    dsimp only [E]
    rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [wilkinson_rankOne_edge_sensitivity v u h₁ h₂ γ,
    wilkinson_rankOne_edge_sensitivity v u h₂ h₁ γ]
  ring

end WilkinsonPerturbation

/-! ### 3. Algorithm `eKG2` (`lines 765–817`) -/

section AlgorithmEKG2

/-- A pair `(h₁, h₂)` satisfies `IsEKG2Pair A leftVec rightVec h₁ h₂` (`lines 765–771`) if
`0 < A h₁ h₂` and `(h₁, h₂)` maximizes `wilkinsonMatrix leftVec rightVec i j` among all positive
entries `0 < A i j`. -/
def IsEKG2Pair {V : Type*} (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) (h₁ h₂ : V) : Prop :=
  0 < A h₁ h₂ ∧
    ∀ i j : V, 0 < A i j →
      wilkinsonMatrix leftVec rightVec i j ≤ wilkinsonMatrix leftVec rightVec h₁ h₂

/-- Definitional unfolding of `IsEKG2Pair`. -/
theorem isEKG2Pair_def {V : Type*} (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ)
    (h₁ h₂ : V) :
    IsEKG2Pair A leftVec rightVec h₁ h₂ ↔
      0 < A h₁ h₂ ∧
        ∀ i j : V, 0 < A i j →
          wilkinsonMatrix leftVec rightVec i j ≤ wilkinsonMatrix leftVec rightVec h₁ h₂ := by
  rfl

/-- Characterization of `IsEKG2Pair`. -/
@[simp, grind =]
theorem isEKG2Pair_iff {V : Type*} {A : Matrix V V ℝ} {leftVec rightVec : V → ℝ}
    {h₁ h₂ : V} :
    IsEKG2Pair A leftVec rightVec h₁ h₂ ↔
      0 < A h₁ h₂ ∧
        ∀ i j : V, 0 < A i j →
          wilkinsonMatrix leftVec rightVec i j ≤ wilkinsonMatrix leftVec rightVec h₁ h₂ := by
  rfl

/-- In the undirected/symmetric case (`A.IsSymm` and `leftVec = rightVec = x`, lines 775–776),
`(h₁, h₂)` is an `eKG2` pair iff `(h₂, h₁)` is. -/
theorem isSymm_isEKG2Pair_iff {V : Type*} {A : Matrix V V ℝ} (hA : A.IsSymm)
    (x : V → ℝ) (h₁ h₂ : V) :
    IsEKG2Pair A x x h₁ h₂ ↔ IsEKG2Pair A x x h₂ h₁ := by
  simp only [isEKG2Pair_iff, hA.apply h₁ h₂, wilkinsonMatrix_apply, mul_comm (x h₁) (x h₂)]

private noncomputable def eKG2Score {V : Type*} (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ)
    (p : V × V) : ℝ :=
  if 0 < A p.1 p.2 then wilkinsonMatrix leftVec rightVec p.1 p.2 else -1

private noncomputable def eKG2MaxScore {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun q : V ×ₗ V ↦ eKG2Score A leftVec rightVec (ofLex q)

private noncomputable def eKG2Maximizers {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) : Finset (V ×ₗ V) :=
  Finset.univ.filter fun q : V ×ₗ V ↦
    eKG2Score A leftVec rightVec (ofLex q) = eKG2MaxScore A leftVec rightVec

private lemma eKG2Maximizers_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) :
    (eKG2Maximizers A leftVec rightVec).Nonempty := by
  obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : V ×ₗ V ↦ eKG2Score A leftVec rightVec (ofLex q))
  exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩

/-- Deterministic index selector for Algorithm `eKG2` (`lines 806–809`): picks `(h₁, h₂)`
maximizing `if 0 < A p.1 p.2 then wilkinsonMatrix leftVec rightVec p.1 p.2 else -1`, breaking ties
by selecting the lexicographically smallest pair in `V ×ₗ V`. -/
noncomputable def eKG2Pair {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) : V × V :=
  let maxScore :=
    Finset.univ.sup' Finset.univ_nonempty fun q : V ×ₗ V ↦
      if 0 < A (ofLex q).1 (ofLex q).2 then
        wilkinsonMatrix leftVec rightVec (ofLex q).1 (ofLex q).2
      else -1
  let S := Finset.univ.filter fun q : V ×ₗ V ↦
    (if 0 < A (ofLex q).1 (ofLex q).2 then
      wilkinsonMatrix leftVec rightVec (ofLex q).1 (ofLex q).2
    else -1) = maxScore
  have hS : S.Nonempty := eKG2Maximizers_nonempty A leftVec rightVec
  ofLex (S.min' hS)

/-- Definitional unfolding of `eKG2Pair`. -/
theorem eKG2Pair_def {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) :
    eKG2Pair A leftVec rightVec =
      let maxScore :=
        Finset.univ.sup' Finset.univ_nonempty fun q : V ×ₗ V ↦
          if 0 < A (ofLex q).1 (ofLex q).2 then
            wilkinsonMatrix leftVec rightVec (ofLex q).1 (ofLex q).2
          else -1
      let S := Finset.univ.filter fun q : V ×ₗ V ↦
        (if 0 < A (ofLex q).1 (ofLex q).2 then
          wilkinsonMatrix leftVec rightVec (ofLex q).1 (ofLex q).2
        else -1) = maxScore
      have hS : S.Nonempty := by
        obtain ⟨q, _, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun q : V ×ₗ V ↦
            if 0 < A (ofLex q).1 (ofLex q).2 then
              wilkinsonMatrix leftVec rightVec (ofLex q).1 (ofLex q).2
            else -1)
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq.symm⟩⟩
      ofLex (S.min' hS) := by
  rfl

/-- Whenever `A` has at least one positive entry and `leftVec`, `rightVec` are entrywise
nonnegative, `eKG2Pair A leftVec rightVec` satisfies `IsEKG2Pair`. -/
theorem eKG2Pair_spec {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {A : Matrix V V ℝ} {leftVec rightVec : V → ℝ}
    (hex : ∃ i j : V, 0 < A i j) (hl : ∀ i, 0 ≤ leftVec i) (hr : ∀ j, 0 ≤ rightVec j) :
    IsEKG2Pair A leftVec rightVec
      (eKG2Pair A leftVec rightVec).1 (eKG2Pair A leftVec rightVec).2 := by
  let p := eKG2Pair A leftVec rightVec
  have hmem : toLex p ∈ eKG2Maximizers A leftVec rightVec := by
    have hmin := Finset.min'_mem (eKG2Maximizers A leftVec rightVec)
      (eKG2Maximizers_nonempty A leftVec rightVec)
    simpa [p, eKG2Pair, eKG2Maximizers, eKG2MaxScore, eKG2Score] using hmin
  have hscore_eq : eKG2Score A leftVec rightVec p = eKG2MaxScore A leftVec rightVec := by
    simpa [eKG2Maximizers] using (Finset.mem_filter.mp hmem).2
  have hle_max : ∀ a b : V,
      eKG2Score A leftVec rightVec (a, b) ≤ eKG2Score A leftVec rightVec p := by
    intro a b
    rw [hscore_eq]
    exact Finset.le_sup' (fun q : V ×ₗ V ↦ eKG2Score A leftVec rightVec (ofLex q))
      (Finset.mem_univ (toLex (a, b)))
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hnonneg_i₀j₀ : 0 ≤ eKG2Score A leftVec rightVec (i₀, j₀) := by
    simp only [eKG2Score, hij₀, reduceIte]
    exact wilkinsonMatrix_nonneg hl hr i₀ j₀
  have hnonneg_p : 0 ≤ eKG2Score A leftVec rightVec p :=
    hnonneg_i₀j₀.trans (hle_max i₀ j₀)
  have hp_pos : 0 < A p.1 p.2 := by
    by_contra hnp
    simp only [eKG2Score, hnp, reduceIte] at hnonneg_p
    linarith
  refine isEKG2Pair_iff.mpr ⟨hp_pos, fun i j hij ↦ ?_⟩
  have h := hle_max i j
  simp only [eKG2Score, hij, hp_pos, reduceIte] at h
  exact h

/-- Algorithm `eKG2` (`lines 788–815`): selects the edge `(h₁, h₂) = eKG2Pair A leftVec rightVec`
maximizing `W = leftVec * rightVecᵀ` over `0 < A i j`, halves `A h₁ h₂` (and `A h₂ h₁` when
`flagsym = true`), and returns `(Ã, globalKEfficiency A K)`. -/
noncomputable def eKG2 {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) (flagsym : Bool) (K : ℕ) :
    Matrix V V ℝ × ℝ :=
  let p := eKG2Pair A leftVec rightVec
  (if flagsym then halveSymmEdge A p.1 p.2 else halveEdge A p.1 p.2, globalKEfficiency A K)

/-- Definitional unfolding of `eKG2`. -/
theorem eKG2_def {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) (flagsym : Bool) (K : ℕ) :
    eKG2 A leftVec rightVec flagsym K =
      let p := eKG2Pair A leftVec rightVec
      (if flagsym then halveSymmEdge A p.1 p.2 else halveEdge A p.1 p.2,
        globalKEfficiency A K) := by
  rfl

/-- The second output component of `eKG2` is the initial global `K`-efficiency `e_G^K`. -/
@[simp]
theorem eKG2_snd {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) (flagsym : Bool) (K : ℕ) :
    (eKG2 A leftVec rightVec flagsym K).2 = globalKEfficiency A K := by
  rfl

/-- Directed rank-one update formula `\eqref{Atilde1}` (`lines 773, 810`) for the matrix output of
`eKG2` when `flagsym = false`. -/
theorem eKG2_fst_eq_add_vecMulVec_of_false {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    (A : Matrix V V ℝ) (leftVec rightVec : V → ℝ) (K : ℕ) :
    let p := eKG2Pair A leftVec rightVec
    (eKG2 A leftVec rightVec false K).1 =
      A + (-A p.1 p.2 / 2) • vecMulVec (Pi.single p.1 1) (Pi.single p.2 1) := by
  intro p
  simp only [eKG2_def, Bool.false_eq_true, ite_false]
  exact halveEdge_eq_add_vecMulVec A p.1 p.2

/-- Undirected symmetric rank-two update formula `\eqref{Atilde2}` (`lines 776, 810–813`) for the
matrix output of `eKG2` when `flagsym = true` and `A` is symmetric with zero diagonal. -/
theorem eKG2_fst_eq_add_vecMulVec_of_true {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
    {A : Matrix V V ℝ} (hSym : A.IsSymm) (hdiag : ∀ i, A i i = 0)
    (leftVec rightVec : V → ℝ) (K : ℕ) :
    let p := eKG2Pair A leftVec rightVec
    (eKG2 A leftVec rightVec true K).1 =
      A + (-A p.1 p.2 / 2) •
        (vecMulVec (Pi.single p.1 1) (Pi.single p.2 1) +
          vecMulVec (Pi.single p.2 1) (Pi.single p.1 1)) := by
  intro p
  simp only [eKG2_def, ite_true]
  exact halveSymmEdge_eq_add_vecMulVec hSym (Or.inr (hdiag p.1))

/-- Applying `eKG2` to any simple weight matrix `A` never decreases global `K`-efficiency
(`Remark 4`, lines 826–828). -/
theorem isSimpleWeightMatrix_globalKEfficiency_le_eKG2 {V : Type*} [Fintype V] [LinearOrder V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (leftVec rightVec : V → ℝ) (flagsym : Bool) (K : ℕ) :
    (eKG2 A leftVec rightVec flagsym K).2 ≤
      globalKEfficiency (eKG2 A leftVec rightVec flagsym K).1 K := by
  rw [eKG2_snd, eKG2_def]
  dsimp only
  cases flagsym
  · exact globalKEfficiency_le_halveEdge hA _ _ K
  · exact globalKEfficiency_le_halveSymmEdge hA _ _ K

end AlgorithmEKG2

/-! ### 4. Remarks 4 and 5: Norm relations and Collatz–Wielandt bounds (`lines 826–862`) -/

section RemarksFourAndFive

/-- **Remark 4 (`line 833`)**: the `ℓ¹`-sum of harmonic `K`-out-centralities equals
`n (n - 1) e_G^K`. -/
theorem harmonicKOut_l1_eq_efficiency_mul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (K : ℕ) :
    ∑ i, harmonicKOut A K i =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * globalKEfficiency A K := by
  rw [globalKEfficiency_def]
  simp_rw [harmonicKOut_def]
  by_cases hcard : 2 ≤ Fintype.card V
  · have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
      linarith
    have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 := mul_ne_zero hn0 hn1
    field_simp
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hempty : ∀ i : V, Finset.univ.erase i = ∅ := fun i ↦ by
      ext j; simp [Subsingleton.elim j i]
    simp [hempty]

/-- **Remark 4 (`line 833`)**: `‖h_K‖_∞ ≤ ‖h_K‖₁`, i.e., every vertex's harmonic
`K`-out-centrality is bounded above by the sum of all harmonic `K`-out-centralities. -/
theorem harmonicKOut_sup_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (K : ℕ) (i : V) :
    harmonicKOut A K i ≤ ∑ j, harmonicKOut A K j :=
  Finset.single_le_sum (fun j _ ↦ harmonicKOut_nonneg hA K j) (Finset.mem_univ i)

/-- **Remark 5 (`\label{rho}`, lines 838–862, directed column-sum version)**: if `x` is a positive
right Perron vector of `A^{K,\star,-1}` with eigenvalue `ρ`, then `ρ` is bounded below by
`min_i harmonicKIn A K i` and above by `max_i harmonicKIn A K i`. -/
theorem collatz_wielandt_harmonicKIn_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} {K : ℕ} {ρ : ℝ} {x : V → ℝ}
    (hx : IsRightPerronVec (reciprocalPathLengthMatrix A K) ρ x) :
    (∃ i, harmonicKIn A K i ≤ ρ) ∧ (∃ i, ρ ≤ harmonicKIn A K i) := by
  obtain ⟨_, hxpos, _, heig⟩ := isRightPerronVec_iff.mp hx
  let M := reciprocalPathLengthMatrix A K
  have hsum_eig : ∑ i, (M *ᵥ x) i = ρ * ∑ i, x i := by
    have hcomp : ∀ i, (M *ᵥ x) i = ρ * x i := fun i ↦ by
      simpa [Pi.smul_apply, smul_eq_mul] using congrFun heig i
    simp_rw [hcomp, ← Finset.mul_sum]
  have hsum_col : ∑ i, (M *ᵥ x) i = ∑ j, harmonicKIn A K j * x j := by
    simp_rw [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, harmonicKIn_def]
    congr 1
    have hdiag : M j j = 0 := reciprocalPathLengthMatrix_diag A K j
    have herase := Finset.sum_erase_add (Finset.univ : Finset V) (fun i ↦ M i j) (Finset.mem_univ j)
    linarith
  have hbal : ∑ j, harmonicKIn A K j * x j = ρ * ∑ j, x j := hsum_col.symm.trans hsum_eig
  refine ⟨?_, ?_⟩
  · by_contra h
    push Not at h
    have hlt : ∑ j, ρ * x j < ∑ j, harmonicKIn A K j * x j :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
        mul_lt_mul_of_pos_right (h j) (hxpos j)
    rw [← Finset.mul_sum] at hlt
    linarith
  · by_contra h
    push Not at h
    have hlt : ∑ j, harmonicKIn A K j * x j < ∑ j, ρ * x j :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
        mul_lt_mul_of_pos_right (h j) (hxpos j)
    rw [← Finset.mul_sum] at hlt
    linarith

/-- **Remark 5 (`\label{rho}`, lines 838–862, symmetric/undirected version)**: for symmetric `A`
and a positive right Perron vector `x` of `A^{K,\star,-1}` with eigenvalue `ρ`,
`min_i h_i^K ≤ ρ ≤ max_i h_i^K`. -/
theorem collatz_wielandt_harmonicKOut_bounds {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hSym : A.IsSymm) {K : ℕ} {ρ : ℝ}
    {x : V → ℝ} (hx : IsRightPerronVec (reciprocalPathLengthMatrix A K) ρ x) :
    (∃ i, harmonicKOut A K i ≤ ρ) ∧ (∃ i, ρ ≤ harmonicKOut A K i) := by
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := collatz_wielandt_harmonicKIn_bounds hx
  rw [isSymm_harmonicKIn_eq_harmonicKOut hSym K] at hi₁ hi₂
  exact ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩

/-- **Remarks 4 and 5 combined (`lines 833–834, 841–845`)**: for symmetric `A`, the Perron root
`ρ_K` of `A^{K,\star,-1}` satisfies `ρ_K ≤ ‖h_K‖_∞ ≤ ‖h_K‖₁ = n (n - 1) e_G^K`. -/
theorem isSymm_perronRoot_le_efficiency_mul {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (hSym : A.IsSymm) {K : ℕ} {ρ : ℝ}
    {x : V → ℝ} (hx : IsRightPerronVec (reciprocalPathLengthMatrix A K) ρ x) :
    ρ ≤ (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * globalKEfficiency A K := by
  obtain ⟨_, ⟨i, hi⟩⟩ := collatz_wielandt_harmonicKOut_bounds hSym hx
  calc ρ ≤ harmonicKOut A K i := hi
    _ ≤ ∑ j, harmonicKOut A K j := harmonicKOut_sup_le_sum hA K i
    _ = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * globalKEfficiency A K :=
      harmonicKOut_l1_eq_efficiency_mul A K

end RemarksFourAndFive

end Papers.arxiv_2305_07978
