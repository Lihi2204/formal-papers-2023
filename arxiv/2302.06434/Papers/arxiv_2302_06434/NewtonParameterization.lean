module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06434.Defs
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.FiniteMean

/-!
# Laplacian Parameterization and Newton Subproblem Equivalence (`arXiv:2302.06434v3`)

Formalization of Subsection 3.2 (Definition 1), Appendix B, and the sample covariance adjoint
formula (`\eqref{ML}`, `\eqref{eq:assumption}`) of Medvedovsky–Treister–Routtenberg
(`arXiv:2302.06434v3`):

## Main declarations

- `laplacianParam_isSymm`, `laplacianParam_mulVec_one`, `laplacianParam_mem_feasible_iff`,
  `laplacianParam_leftInverse`, `laplacianParam_injective`, `laplacianParam_surjective_feasible`,
  `trace_laplacianParam_mul_eq_dotProduct`, `frobenius_inner_laplacianParam_eq_dotProduct`,
  `laplacianParamAdjoint_apply_of_isSymm`, `laplacianParam_three_example`: structural and
  adjoint properties of `\mathcal{P}` and `\mathcal{P}^*` (Definition 1, `\eqref{Lx matrix}`,
  `\eqref{eq:adjoint P}`, `\eqref{eq:P_example}`).
- `mcpMatrixPenalty_laplacianParam`, `hadamard_normSq_laplacianParam`,
  `newtonSubproblemObj_eq_paramNewtonObj`, `add_laplacianParam_mem_feasible_iff`,
  `isMinOn_newtonSubproblemObj_iff_paramNewtonObj`: Appendix B equivalence between the matrix
  Newton subproblem `\eqref{Newton Problem}` and the vector-parameterized subproblem
  `\eqref{Newton Problem 2}`.
- `laplacianParamAdjoint_sampleSecondMoment`,
  `laplacianParamAdjoint_sampleSecondMoment_pos_of_ne`,
  `laplacianParamAdjoint_sampleCovariance`: nonnegative and strictly positive pairwise-difference
  formulas for `\mathcal{P}^*(S)` (`\eqref{eq:assumption}`) on the canonical empirical covariance
  carriers `TauCeti.sampleSecondMoment` and `Matrix.sampleCovariance` (`\eqref{ML}`).

## Source correspondence

Corresponds to Section 2 (`\eqref{ML}`, `lines 189-194`), Subsection 3.2 (Definition 1,
`lines 395-410`), Appendix B (`lines 778-835`), and Appendix D.2 (`\eqref{eq:assumption}`,
`line 1004`) of `paper_AISTATS2024_CameraReady_476.tex`
(`arXiv:2302.06434v3`).

## Formalization notes

In `paper_AISTATS2024_CameraReady_476.tex:1004`, the summand
`([\mathbf{x}_q]_i - [\mathbf{x}_q]_i)^2` is a typographical slip for
`([\mathbf{x}_q]_i - [\mathbf{x}_q]_j)^2`; `laplacianParamAdjoint_sampleSecondMoment` formalizes
the intended formula. See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Properties of `\mathcal{P}` and `\mathcal{P}^*` (Definition 1, Appendix B) -/

section LaplacianParameterization

/-- `\mathcal{P}(w)` is symmetric for every weight vector `w` (Definition 1, `\eqref{Lx matrix}`).
-/
theorem laplacianParam_isSymm (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ) :
    (laplacianParam p w).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy j i with hij | rfl | hji
  · rw [laplacianParam_apply_of_gt w hij, laplacianParam_apply_of_lt w hij]
  · rfl
  · rw [laplacianParam_apply_of_lt w hji, laplacianParam_apply_of_gt w hji]

/-- Every row of `\mathcal{P}(w)` sums to zero: `\mathcal{P}(w)\mathbf{1} = 0`
(`\eqref{Lx matrix}`). -/
theorem laplacianParam_mulVec_one (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ) :
    laplacianParam p w *ᵥ 1 = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), laplacianParam_diag]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [lt_irrefl, ↓reduceDIte, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : j ≠ i := Finset.ne_of_mem_erase hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [laplacianParam_apply_of_gt w hlt]
    simp [hlt]
  · rw [laplacianParam_apply_of_lt w hgt]
    simp [not_lt.mpr hgt.le, hgt]

/-- `\mathcal{P}(w)` lies in the relaxed Laplacian cone `\mathcal{F}` iff `w \ge 0` componentwise
(`paper_AISTATS2024_CameraReady_476.tex:409-410, 800`). -/
theorem laplacianParam_mem_feasible_iff (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ) :
    laplacianParam p w ∈ feasibleLaplacianSet p ↔ ∀ k, 0 ≤ w k := by
  rw [mem_feasibleLaplacianSet_iff]
  refine ⟨fun ⟨_, hoff, _⟩ k ↦ ?_, fun hw ↦
    ⟨laplacianParam_isSymm p w, fun i j hij ↦ ?_, laplacianParam_mulVec_one p w⟩⟩
  · let ij := (lowerTriEquiv p).symm k
    have hle := hoff ij.1.1 ij.1.2 ij.2.ne'
    rw [laplacianParam_apply_of_gt w ij.2, Equiv.apply_symm_apply] at hle
    linarith
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · rw [laplacianParam_apply_of_lt w hlt]
      exact neg_nonpos.mpr (hw _)
    · rw [laplacianParam_apply_of_gt w hgt]
      exact neg_nonpos.mpr (hw _)

/-- Recovering the `k`-th weight from the strict lower triangle of `\mathcal{P}(w)`. -/
@[simp]
theorem laplacianParam_leftInverse (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ)
    (k : Fin (p * (p - 1) / 2)) :
    -laplacianParam p w ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 = w k := by
  let ij := (lowerTriEquiv p).symm k
  change -laplacianParam p w ij.1.1 ij.1.2 = w k
  rw [laplacianParam_apply_of_gt w ij.2, Equiv.apply_symm_apply, neg_neg]

/-- `\mathcal{P}` is injective on `\mathbb{R}^{p(p-1)/2}`. -/
theorem laplacianParam_injective (p : ℕ) : Function.Injective (laplacianParam p) := by
  intro w₁ w₂ h
  ext k
  have h1 := laplacianParam_leftInverse p w₁ k
  have h2 := laplacianParam_leftInverse p w₂ k
  rw [h] at h1
  linarith

/-- `\mathcal{P}` maps the nonnegative orthant onto `\mathcal{F}`: every `L \in \mathcal{F}` has
an explicit nonnegative weight representation `w_k = -L_{i,j}` for `(i, j)` corresponding to `k`.
-/
theorem laplacianParam_surjective_feasible (p : ℕ) {L : Matrix (Fin p) (Fin p) ℝ}
    (hL : L ∈ feasibleLaplacianSet p) :
    ∃ w : Fin (p * (p - 1) / 2) → ℝ, (∀ k, 0 ≤ w k) ∧ laplacianParam p w = L := by
  rw [mem_feasibleLaplacianSet_iff] at hL
  let w : Fin (p * (p - 1) / 2) → ℝ := fun k ↦
    -L ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2
  refine ⟨w, fun k ↦ ?_, ?_⟩
  · have hne : ((lowerTriEquiv p).symm k).1.1 ≠ ((lowerTriEquiv p).symm k).1.2 :=
      ((lowerTriEquiv p).symm k).2.ne'
    exact neg_nonneg.mpr (hL.2.1 _ _ hne)
  · have hoff : ∀ i j : Fin p, i ≠ j → laplacianParam p w i j = L i j := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [laplacianParam_apply_of_lt w hlt]
        dsimp [w]
        rw [Equiv.symm_apply_apply, neg_neg, hL.1.apply i j]
      · rw [laplacianParam_apply_of_gt w hgt]
        dsimp [w]
        rw [Equiv.symm_apply_apply, neg_neg]
    ext i j
    by_cases hij : i = j
    · subst hij
      have hrowP : (laplacianParam p w *ᵥ 1) i = 0 := by
        rw [laplacianParam_mulVec_one p w, Pi.zero_apply]
      have hrowL : (L *ᵥ 1) i = 0 := by
        rw [hL.2.2, Pi.zero_apply]
      simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one] at hrowP hrowL
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrowP hrowL
      have hsum :
          ∑ l ∈ Finset.univ.erase i, laplacianParam p w i l =
            ∑ l ∈ Finset.univ.erase i, L i l :=
        Finset.sum_congr rfl fun l hl ↦ hoff i l (Finset.ne_of_mem_erase hl).symm
      linarith
    · exact hoff i j hij

private lemma lowerTriEquiv_eq_iff {p : ℕ} (x : {x : Fin p × Fin p // x.2 < x.1})
    (k : Fin (p * (p - 1) / 2)) :
    lowerTriEquiv p x = k ↔
      x.1.1 = ((lowerTriEquiv p).symm k).1.1 ∧ x.1.2 = ((lowerTriEquiv p).symm k).1.2 := by
  rw [← Equiv.eq_symm_apply, Subtype.ext_iff, Prod.ext_iff]

lemma laplacianParam_single_apply (p : ℕ) (k : Fin (p * (p - 1) / 2)) (a b : Fin p) :
    let ij := (lowerTriEquiv p).symm k
    laplacianParam p (Pi.single k 1) a b =
      (if a = ij.1.1 ∧ b = ij.1.1 then 1 else 0) +
      (if a = ij.1.2 ∧ b = ij.1.2 then 1 else 0) -
      (if a = ij.1.1 ∧ b = ij.1.2 then 1 else 0) -
      (if a = ij.1.2 ∧ b = ij.1.1 then 1 else 0) := by
  dsimp only
  set ij := (lowerTriEquiv p).symm k
  have hji : ij.1.2 < ij.1.1 := ij.2
  let e : Fin (p * (p - 1) / 2) → ℝ := Pi.single k 1
  change laplacianParam p e a b = _
  rcases lt_trichotomy b a with hba | rfl | hab
  · rw [laplacianParam_apply_of_gt e hba]
    simp only [e, Pi.single_apply, lowerTriEquiv_eq_iff]
    have h1 : ¬ (a = ij.1.1 ∧ b = ij.1.1) := fun h ↦ by omega
    have h2 : ¬ (a = ij.1.2 ∧ b = ij.1.2) := fun h ↦ by omega
    have h4 : ¬ (a = ij.1.2 ∧ b = ij.1.1) := fun h ↦ by
      have : b < a := hba
      have : ij.1.2 < ij.1.1 := hji
      omega
    dsimp only [ij] at h1 h2 h4 ⊢
    simp [h1, h2, h4]
  · rw [laplacianParam_diag]
    have h3 : ¬ (b = ij.1.1 ∧ b = ij.1.2) := fun h ↦ by
      have : ij.1.2 < ij.1.1 := hji
      omega
    have h4 : ¬ (b = ij.1.2 ∧ b = ij.1.1) := fun h ↦ h3 ⟨h.2, h.1⟩
    simp only [and_self, h3, h4, ↓reduceIte, sub_zero]
    have hterm : ∀ l : Fin p,
        (if hlt : l < b then e (lowerTriEquiv p ⟨(b, l), hlt⟩)
          else if hgt : b < l then e (lowerTriEquiv p ⟨(l, b), hgt⟩) else 0) =
          (if b = ij.1.1 ∧ l = ij.1.2 then (1 : ℝ) else 0) +
          (if b = ij.1.2 ∧ l = ij.1.1 then (1 : ℝ) else 0) := by
      intro l
      by_cases hlt : l < b
      · have hno : ¬ (b = ij.1.2 ∧ l = ij.1.1) := fun h ↦ by
          have : l < b := hlt
          have : ij.1.2 < ij.1.1 := hji
          omega
        dsimp only [ij] at hno ⊢
        simp [hlt, e, Pi.single_apply, lowerTriEquiv_eq_iff, hno]
      · by_cases hgt : b < l
        · have hno : ¬ (b = ij.1.1 ∧ l = ij.1.2) := fun h ↦ by
            have : b < l := hgt
            have : ij.1.2 < ij.1.1 := hji
            omega
          dsimp only [ij] at hno ⊢
          simp [hlt, hgt, e, Pi.single_apply, lowerTriEquiv_eq_iff, hno, and_comm]
        · have hno1 : ¬ (b = ij.1.1 ∧ l = ij.1.2) := fun h ↦ by
            have : ¬ l < b := hlt
            have : ij.1.2 < ij.1.1 := hji
            omega
          have hno2 : ¬ (b = ij.1.2 ∧ l = ij.1.1) := fun h ↦ by
            have : ¬ b < l := hgt
            have : ij.1.2 < ij.1.1 := hji
            omega
          dsimp only [ij] at hno1 hno2 ⊢
          simp [hlt, hgt, hno1, hno2]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ l : Fin p, if b = ij.1.1 ∧ l = ij.1.2 then (1 : ℝ) else 0) =
        if b = ij.1.1 then 1 else 0 := by
      by_cases hb1 : b = ij.1.1 <;> simp [hb1]
    have hs2 : (∑ l : Fin p, if b = ij.1.2 ∧ l = ij.1.1 then (1 : ℝ) else 0) =
        if b = ij.1.2 then 1 else 0 := by
      by_cases hb2 : b = ij.1.2 <;> simp [hb2]
    rw [hs1, hs2]
  · rw [laplacianParam_apply_of_lt e hab]
    simp only [e, Pi.single_apply, lowerTriEquiv_eq_iff]
    have h1 : ¬ (a = ij.1.1 ∧ b = ij.1.1) := fun h ↦ by omega
    have h2 : ¬ (a = ij.1.2 ∧ b = ij.1.2) := fun h ↦ by omega
    have h3 : ¬ (a = ij.1.1 ∧ b = ij.1.2) := fun h ↦ by
      have : a < b := hab
      have : ij.1.2 < ij.1.1 := hji
      omega
    dsimp only [ij] at h1 h2 h3 ⊢
    simp [h1, h2, h3, and_comm]

private lemma trace_laplacianParam_single_mul (p : ℕ) (k : Fin (p * (p - 1) / 2))
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    (laplacianParam p (Pi.single k 1) * Y).trace = laplacianParamAdjoint p Y k := by
  set ij := (lowerTriEquiv p).symm k
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm : ∀ a b : Fin p,
      laplacianParam p (Pi.single k 1) a b * Y b a =
        (if a = ij.1.1 ∧ b = ij.1.1 then Y b a else 0) +
        (if a = ij.1.2 ∧ b = ij.1.2 then Y b a else 0) -
        (if a = ij.1.1 ∧ b = ij.1.2 then Y b a else 0) -
        (if a = ij.1.2 ∧ b = ij.1.1 then Y b a else 0) := by
    intro a b
    have h := laplacianParam_single_apply p k a b
    dsimp only at h
    rw [h]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum_pair : ∀ x y : Fin p,
      (∑ a : Fin p, ∑ b : Fin p, if a = x ∧ b = y then Y b a else 0) = Y y x := by
    intro x y
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [ha]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsum_pair ij.1.1 ij.1.1, hsum_pair ij.1.2 ij.1.2, hsum_pair ij.1.1 ij.1.2,
    hsum_pair ij.1.2 ij.1.1, laplacianParamAdjoint_apply]
  dsimp only [ij]
  ring

/-- Adjoint identity `\mathrm{Tr}(\mathcal{P}(w) Y) = \langle w, \mathcal{P}^*(Y) \rangle` for
arbitrary `w` and `Y` (`\eqref{grad by delta}`, `\eqref{eq:adjoint P}`). -/
theorem trace_laplacianParam_mul_eq_dotProduct (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    (laplacianParam p w * Y).trace = w ⬝ᵥ laplacianParamAdjoint p Y := by
  have hw : w = ∑ k : Fin (p * (p - 1) / 2), w k • Pi.single k (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum, Finset.sum_mul, Matrix.trace_sum]
  simp_rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, trace_laplacianParam_single_mul,
    smul_eq_mul]
  rfl

/-- Frobenius inner product form `\langle \mathcal{P}(w), Y \rangle_F = \langle w, \mathcal{P}^*(Y)
\rangle` (`paper_AISTATS2024_CameraReady_476.tex:873-880`). -/
theorem frobenius_inner_laplacianParam_eq_dotProduct (p : ℕ) (w : Fin (p * (p - 1) / 2) → ℝ)
    (Y : Matrix (Fin p) (Fin p) ℝ) :
    ⟪laplacianParam p w, Y⟫_ℝ = w ⬝ᵥ laplacianParamAdjoint p Y := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, (laplacianParam_isSymm p w).eq,
    trace_laplacianParam_mul_eq_dotProduct]

/-- For symmetric `Y`, `[\mathcal{P}^*(Y)]_k = Y_{i,i} + Y_{j,j} - 2 Y_{i,j}`
(`\eqref{eq:adjoint P}`). -/
theorem laplacianParamAdjoint_apply_of_isSymm (p : ℕ) {Y : Matrix (Fin p) (Fin p) ℝ}
    (hY : Y.IsSymm) (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    laplacianParamAdjoint p Y k = Y ij.1.1 ij.1.1 + Y ij.1.2 ij.1.2 - 2 * Y ij.1.1 ij.1.2 := by
  dsimp only
  rw [laplacianParamAdjoint_apply]
  rw [hY.apply ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2]
  ring

/-- Explicit `3 × 3` matrix formula `\eqref{eq:P_example}`
(`paper_AISTATS2024_CameraReady_476.tex:801-809`). -/
theorem laplacianParam_three_example (w : Fin 3 → ℝ) :
    laplacianParam 3 w =
      Matrix.of fun i j : Fin 3 ↦
        match i, j with
        | 0, 0 => w 0 + w 1
        | 0, 1 => -w 0
        | 0, 2 => -w 1
        | 1, 0 => -w 0
        | 1, 1 => w 0 + w 2
        | 1, 2 => -w 2
        | 2, 0 => -w 1
        | 2, 1 => -w 2
        | 2, 2 => w 1 + w 2 := by
  have hk0 : lowerTriEquiv 3 ⟨(1, 0), by decide⟩ = 0 := by
    apply Fin.ext; rw [lowerTriEquiv_apply, lowerTriIndex_def]; decide
  have hk1 : lowerTriEquiv 3 ⟨(2, 0), by decide⟩ = 1 := by
    apply Fin.ext; rw [lowerTriEquiv_apply, lowerTriIndex_def]; decide
  have hk2 : lowerTriEquiv 3 ⟨(2, 1), by decide⟩ = 2 := by
    apply Fin.ext; rw [lowerTriEquiv_apply, lowerTriIndex_def]; decide
  ext i j
  fin_cases i <;> fin_cases j
  · rw [laplacianParam_diag]; simp [Fin.sum_univ_three, hk0, hk1]
  · simp [laplacianParam_apply_of_lt w (show (0 : Fin 3) < 1 by decide), hk0]
  · simp [laplacianParam_apply_of_lt w (show (0 : Fin 3) < 2 by decide), hk1]
  · simp [laplacianParam_apply_of_gt w (show (0 : Fin 3) < 1 by decide), hk0]
  · rw [laplacianParam_diag]; simp [Fin.sum_univ_three, hk0, hk2]
  · simp [laplacianParam_apply_of_lt w (show (1 : Fin 3) < 2 by decide), hk2]
  · simp [laplacianParam_apply_of_gt w (show (0 : Fin 3) < 2 by decide), hk1]
  · simp [laplacianParam_apply_of_gt w (show (1 : Fin 3) < 2 by decide), hk2]
  · rw [laplacianParam_diag]; simp [Fin.sum_univ_three, hk1, hk2]

end LaplacianParameterization

/-! ### 2. Equivalence of Matrix and Vector Newton Problems (Appendix B) -/

section NewtonEquivalence

private lemma sum_offDiag_symm_eq_two_mul_lowerTri {p : ℕ} (f : Fin p → Fin p → ℝ)
    (hfSymm : ∀ i j, f i j = f j i) :
    (∑ i : Fin p, ∑ j : Fin p, if i ≠ j then f i j else 0) =
      2 * ∑ k : Fin (p * (p - 1) / 2),
        f ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 := by
  classical
  rw [← Fintype.sum_prod_type (fun x : Fin p × Fin p ↦ if x.1 ≠ x.2 then f x.1 x.2 else 0)]
  have hsplit : ∀ x : Fin p × Fin p,
      (if x.1 ≠ x.2 then f x.1 x.2 else 0) =
        (if x.2 < x.1 then f x.1 x.2 else 0) + (if x.1 < x.2 then f x.1 x.2 else 0) := by
    intro ⟨a, b⟩
    rcases lt_trichotomy b a with hba | rfl | hab
    · have hne : a ≠ b := hba.ne'
      have hnot : ¬ a < b := not_lt.mpr hba.le
      simp [hne, hba, hnot]
    · simp
    · have hne : a ≠ b := hab.ne
      have hnot : ¬ b < a := not_lt.mpr hab.le
      simp [hne, hab, hnot]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ x : Fin p × Fin p, if x.1 < x.2 then f x.1 x.2 else 0) =
        ∑ x : Fin p × Fin p, if x.2 < x.1 then f x.1 x.2 else 0 := by
    refine Fintype.sum_bijective (fun x : Fin p × Fin p ↦ (x.2, x.1))
      ⟨fun x y h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h),
       fun x ↦ ⟨(x.2, x.1), rfl⟩⟩ _ _ fun ⟨a, b⟩ ↦ ?_
    dsimp only
    rw [hfSymm a b]
  rw [hswap, ← two_mul]
  congr 1
  rw [← Finset.sum_filter]
  have hsub :
      (∑ x ∈ Finset.univ.filter (fun x : Fin p × Fin p ↦ x.2 < x.1), f x.1 x.2) =
        ∑ x : {x : Fin p × Fin p // x.2 < x.1}, f x.1.1 x.1.2 := by
    rw [Finset.sum_subtype]
    intro x
    simp
  rw [hsub]
  exact ((lowerTriEquiv p).symm.sum_comp fun x ↦ f x.1.1 x.1.2).symm

/-- Matrix MCP penalty on `\mathcal{P}(w)` equals twice the vector MCP penalty
(`\eqref{r mcp for vec}`). -/
theorem mcpMatrixPenalty_laplacianParam (p : ℕ) (γ lam : ℝ)
    (w : Fin (p * (p - 1) / 2) → ℝ) :
    mcpMatrixPenalty γ lam (laplacianParam p w) = 2 * mcpVecPenalty γ lam w := by
  rw [mcpMatrixPenalty_def, mcpVecPenalty_eq_sum]
  rw [sum_offDiag_symm_eq_two_mul_lowerTri (fun i j ↦ mcpScalar γ lam (laplacianParam p w i j))
    (fun i j ↦ by rw [(laplacianParam_isSymm p w).apply j i])]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let ij := (lowerTriEquiv p).symm k
  change mcpScalar γ lam (laplacianParam p w ij.1.1 ij.1.2) = mcpScalar γ lam (w k)
  rw [laplacianParam_apply_of_gt w ij.2, mcpScalar_neg, Equiv.apply_symm_apply]

/-- Hadamard Frobenius norm identity `\frac{1}{2}\|\varepsilon \odot \mathcal{P}(\delta)\|_F^2 =
\|\tilde{\varepsilon} \odot \delta\|_2^2` (`paper_AISTATS2024_CameraReady_476.tex:832`). -/
theorem hadamard_normSq_laplacianParam {p : ℕ} {eps : Matrix (Fin p) (Fin p) ℝ}
    (hepsSymm : eps.IsSymm) (hepsDiag : ∀ i, eps i i = 0)
    (delta : Fin (p * (p - 1) / 2) → ℝ) :
    (1 / 2 : ℝ) * ‖Matrix.hadamard eps (laplacianParam p delta)‖ ^ 2 =
      ∑ k : Fin (p * (p - 1) / 2), (upperTriVec eps k * delta k) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hdiag0 : ∀ i j : Fin p,
      Matrix.hadamard eps (laplacianParam p delta) i j *
          Matrix.hadamard eps (laplacianParam p delta) i j =
        if i ≠ j then (eps i j * laplacianParam p delta i j) ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.hadamard_apply, hepsDiag i]
    · simp [Matrix.hadamard_apply, hij, sq]
  simp_rw [hdiag0]
  rw [sum_offDiag_symm_eq_two_mul_lowerTri
    (fun i j ↦ (eps i j * laplacianParam p delta i j) ^ 2)
    (fun i j ↦ by rw [hepsSymm.apply j i, (laplacianParam_isSymm p delta).apply j i])]
  have hterm : ∀ k : Fin (p * (p - 1) / 2),
      (eps ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2 *
          laplacianParam p delta ((lowerTriEquiv p).symm k).1.1
            ((lowerTriEquiv p).symm k).1.2) ^ 2 =
        (upperTriVec eps k * delta k) ^ 2 := by
    intro k
    let ij := (lowerTriEquiv p).symm k
    change (eps ij.1.1 ij.1.2 * laplacianParam p delta ij.1.1 ij.1.2) ^ 2 =
      (upperTriVec eps k * delta k) ^ 2
    rw [laplacianParam_apply_of_gt delta ij.2, Equiv.apply_symm_apply, upperTriVec_apply]
    ring
  simp_rw [hterm]
  ring

/-- Objective identity connecting `\eqref{Newton Problem}` and `\eqref{Newton Problem 2}`
(`paper_AISTATS2024_CameraReady_476.tex:790-834`). -/
theorem newtonSubproblemObj_eq_paramNewtonObj (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    {eps : Matrix (Fin p) (Fin p) ℝ} (hepsSymm : eps.IsSymm) (hepsDiag : ∀ i, eps i i = 0)
    (w delta : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ) :
    newtonSubproblemObj p S (laplacianParam p w) Q eps (laplacianParam p delta) γ lam =
      smoothObj p S (laplacianParam p w) +
        paramNewtonObj p S Q (upperTriVec eps) w γ lam delta := by
  rw [newtonSubproblemObj_def, paramNewtonObj_def, ← map_add (laplacianParam p) w delta,
    mcpMatrixPenalty_laplacianParam, hadamard_normSq_laplacianParam hepsSymm hepsDiag delta]
  ring

/-- Feasibility equivalence `\mathcal{P}(w) + \mathcal{P}(\delta) \in \mathcal{F} \iff
\delta \ge -w` (`paper_AISTATS2024_CameraReady_476.tex:830-831`). -/
theorem add_laplacianParam_mem_feasible_iff (p : ℕ) (w delta : Fin (p * (p - 1) / 2) → ℝ) :
    laplacianParam p w + laplacianParam p delta ∈ feasibleLaplacianSet p ↔ ∀ k, -w k ≤ delta k := by
  rw [← map_add (laplacianParam p) w delta, laplacianParam_mem_feasible_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [Pi.add_apply]
  constructor <;> intro h <;> linarith

/-- Equivalence of constrained minimizers between `\eqref{Newton Problem}` and
`\eqref{Newton Problem 2}` (Appendix B, `paper_AISTATS2024_CameraReady_476.tex:778-835`). -/
theorem isMinOn_newtonSubproblemObj_iff_paramNewtonObj (p : ℕ) (S Q : Matrix (Fin p) (Fin p) ℝ)
    {eps : Matrix (Fin p) (Fin p) ℝ} (hepsSymm : eps.IsSymm) (hepsDiag : ∀ i, eps i i = 0)
    (w delta₀ : Fin (p * (p - 1) / 2) → ℝ) (γ lam : ℝ) :
    IsMinOn (paramNewtonObj p S Q (upperTriVec eps) w γ lam) {delta | ∀ k, -w k ≤ delta k}
      delta₀ ↔
    IsMinOn (fun Δ ↦ newtonSubproblemObj p S (laplacianParam p w) Q eps Δ γ lam)
      {Δ | laplacianParam p w + Δ ∈ feasibleLaplacianSet p} (laplacianParam p delta₀) := by
  constructor
  · intro hmin Δ hΔ
    have hΔ_feas : laplacianParam p w + Δ ∈ feasibleLaplacianSet p := hΔ
    rw [mem_feasibleLaplacianSet_iff] at hΔ_feas
    have hSymmP := laplacianParam_isSymm p w
    have hOneP := laplacianParam_mulVec_one p w
    let delta : Fin (p * (p - 1) / 2) → ℝ := fun k ↦
      -Δ ((lowerTriEquiv p).symm k).1.1 ((lowerTriEquiv p).symm k).1.2
    have hΔ_eq : laplacianParam p delta = Δ := by
      have hoff : ∀ i j : Fin p, i ≠ j → laplacianParam p delta i j = Δ i j := by
        intro i j hij
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · rw [laplacianParam_apply_of_lt delta hlt]
          dsimp [delta]
          rw [Equiv.symm_apply_apply, neg_neg]
          have hsym := hΔ_feas.1.apply i j
          have hsymP := hSymmP.apply i j
          simp only [Matrix.add_apply] at hsym
          linarith
        · rw [laplacianParam_apply_of_gt delta hgt]
          dsimp [delta]
          rw [Equiv.symm_apply_apply, neg_neg]
      ext i j
      by_cases hij : i = j
      · subst hij
        have hrow1 : ((laplacianParam p w + Δ) *ᵥ 1) i = 0 := by
          rw [hΔ_feas.2.2, Pi.zero_apply]
        have hrow2 : (laplacianParam p w *ᵥ 1) i = 0 := by
          rw [hOneP, Pi.zero_apply]
        have hrow3 : (laplacianParam p delta *ᵥ 1) i = 0 := by
          rw [laplacianParam_mulVec_one p delta, Pi.zero_apply]
        simp only [Matrix.mulVec, Matrix.add_apply, dotProduct, Pi.one_apply, mul_one,
          Finset.sum_add_distrib] at hrow1 hrow2 hrow3
        simp only [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hrow1 hrow2 hrow3
        have hsum :
            ∑ l ∈ Finset.univ.erase i, laplacianParam p delta i l =
              ∑ l ∈ Finset.univ.erase i, Δ i l :=
          Finset.sum_congr rfl fun l hl ↦ hoff i l (Finset.ne_of_mem_erase hl).symm
        linarith
      · exact hoff i j hij
    rw [← hΔ_eq]
    have hbox : delta ∈ {delta | ∀ k, -w k ≤ delta k} := by
      rw [← hΔ_eq] at hΔ
      exact (add_laplacianParam_mem_feasible_iff p w delta).mp hΔ
    change newtonSubproblemObj p S (laplacianParam p w) Q eps (laplacianParam p delta₀) γ lam ≤
      newtonSubproblemObj p S (laplacianParam p w) Q eps (laplacianParam p delta) γ lam
    rw [newtonSubproblemObj_eq_paramNewtonObj p S Q hepsSymm hepsDiag w delta₀ γ lam,
      newtonSubproblemObj_eq_paramNewtonObj p S Q hepsSymm hepsDiag w delta γ lam]
    have hle : paramNewtonObj p S Q (upperTriVec eps) w γ lam delta₀ ≤
        paramNewtonObj p S Q (upperTriVec eps) w γ lam delta := hmin hbox
    exact add_le_add le_rfl hle
  · intro hmin delta hbox
    have hΔ : laplacianParam p w + laplacianParam p delta ∈ feasibleLaplacianSet p :=
      (add_laplacianParam_mem_feasible_iff p w delta).mpr hbox
    have hle :
        newtonSubproblemObj p S (laplacianParam p w) Q eps (laplacianParam p delta₀) γ lam ≤
          newtonSubproblemObj p S (laplacianParam p w) Q eps (laplacianParam p delta) γ lam :=
      hmin hΔ
    change paramNewtonObj p S Q (upperTriVec eps) w γ lam delta₀ ≤
      paramNewtonObj p S Q (upperTriVec eps) w γ lam delta
    rw [newtonSubproblemObj_eq_paramNewtonObj p S Q hepsSymm hepsDiag w delta₀ γ lam,
      newtonSubproblemObj_eq_paramNewtonObj p S Q hepsSymm hepsDiag w delta γ lam] at hle
    linarith [hle]

end NewtonEquivalence

/-! ### 3. Empirical Covariance Matrix and Adjoint (`\eqref{ML}`, `\eqref{eq:assumption}`) -/

section SampleCovariance

/-- Adjoint of the empirical second-moment matrix `S = TauCeti.sampleSecondMoment x`
(`\eqref{ML}`, `\eqref{eq:assumption}`, `paper_AISTATS2024_CameraReady_476.tex:194, 1004`,
correcting the index typo `([x_q]_i - [x_q]_i)^2` to `([x_q]_i - [x_q]_j)^2`):
`[\mathcal{P}^*(S)]_k = \frac{1}{n} \sum_{q=1}^n ([x_q]_i - [x_q]_j)^2`. -/
theorem laplacianParamAdjoint_sampleSecondMoment {n p : ℕ} (x : Fin n → Fin p → ℝ)
    (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    laplacianParamAdjoint p (TauCeti.sampleSecondMoment x) k =
      (n : ℝ)⁻¹ * ∑ q : Fin n, (x q ij.1.1 - x q ij.1.2) ^ 2 := by
  dsimp only
  set ij := (lowerTriEquiv p).symm k
  rw [laplacianParamAdjoint_apply]
  simp only [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, star_trivial, smul_eq_mul]
  calc (n : ℝ)⁻¹ * ∑ q : Fin n, x q ij.1.1 * x q ij.1.1 +
        (n : ℝ)⁻¹ * ∑ q : Fin n, x q ij.1.2 * x q ij.1.2 -
        (n : ℝ)⁻¹ * ∑ q : Fin n, x q ij.1.1 * x q ij.1.2 -
        (n : ℝ)⁻¹ * ∑ q : Fin n, x q ij.1.2 * x q ij.1.1
      = (n : ℝ)⁻¹ * ∑ q : Fin n,
          (x q ij.1.1 * x q ij.1.1 + x q ij.1.2 * x q ij.1.2 -
            x q ij.1.1 * x q ij.1.2 - x q ij.1.2 * x q ij.1.1) := by
          simp only [← mul_add, ← mul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = (n : ℝ)⁻¹ * ∑ q : Fin n, (x q ij.1.1 - x q ij.1.2) ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl fun q _ ↦ by ring

/-- Strict positivity `[\mathcal{P}^*(S)]_k > 0` whenever `n > 0` and at least one sample differs
on the pair `(i, j)` corresponding to `k` (`\eqref{eq:assumption}`,
`paper_AISTATS2024_CameraReady_476.tex:1003-1005`). -/
theorem laplacianParamAdjoint_sampleSecondMoment_pos_of_ne {n p : ℕ} (hn : 0 < n)
    (x : Fin n → Fin p → ℝ) (k : Fin (p * (p - 1) / 2))
    (hne : let ij := (lowerTriEquiv p).symm k; ∃ q : Fin n, x q ij.1.1 ≠ x q ij.1.2) :
    0 < laplacianParamAdjoint p (TauCeti.sampleSecondMoment x) k := by
  have hformula := laplacianParamAdjoint_sampleSecondMoment x k
  dsimp only at hne hformula
  rw [hformula]
  obtain ⟨q₀, hq₀⟩ := hne
  have hterm_pos : 0 < (x q₀ ((lowerTriEquiv p).symm k).1.1 -
      x q₀ ((lowerTriEquiv p).symm k).1.2) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hq₀)
  have hsum_pos : 0 < ∑ q : Fin n,
      (x q ((lowerTriEquiv p).symm k).1.1 - x q ((lowerTriEquiv p).symm k).1.2) ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum
        (f := fun q ↦ (x q ((lowerTriEquiv p).symm k).1.1 -
          x q ((lowerTriEquiv p).symm k).1.2) ^ 2)
        (fun q _ ↦ sq_nonneg _) (Finset.mem_univ q₀))
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) hsum_pos

/-- Adjoint of `Matrix.sampleCovariance X` (`\eqref{ML}`, `\eqref{eq:assumption}`) expressed as
normalized squared differences across the columns of `X`. -/
theorem laplacianParamAdjoint_sampleCovariance {n p : ℕ} (X : Matrix (Fin p) (Fin n) ℝ)
    (k : Fin (p * (p - 1) / 2)) :
    let ij := (lowerTriEquiv p).symm k
    laplacianParamAdjoint p (Matrix.sampleCovariance X) k =
      (n : ℝ)⁻¹ * ∑ q : Fin n, (X ij.1.1 q - X ij.1.2 q) ^ 2 := by
  dsimp only
  rw [Matrix.sampleCovariance_eq_sampleSecondMoment]
  exact laplacianParamAdjoint_sampleSecondMoment (fun q i ↦ X i q) k

end SampleCovariance

end Papers.arxiv_2302_06434
