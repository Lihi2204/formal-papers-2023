module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v4), https://arxiv.org/abs/2307.02245v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2307_02245.MemorizedRisks
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Invariant Manifold and Gradient-Descent Divergence of Memorized Hard OKO Risk (Proposition 3)

Formalizes Appendix C Proposition 3 of Muttenthaler et al.,
*Set Learning for Accurate and Calibrated Models* (`arXiv:2307.02245v4`):

1. Symmetric two-parameter logit matrices `symLogitMatrix C a b` (entries `a` on the diagonal and
   `b` off-diagonal) and Euclidean coordinates `EuclideanSpace ℝ (Fin C × Fin C)`.
2. Exact closed-form evaluation of `hardRiskEuclid C k` on `symLogitEuclid C a b`.
3. Label-permutation invariance of `hardRiskEuclid C k` via
   `TauCeti.gradient_comp_linearIsometryEquiv_right` and exact evaluation of
   `∇ (hardRiskEuclid C k) (symLogitEuclid C a b)` via 1D directional derivatives.
4. Fixed-stepsize gradient descent (`Optimization.gdIter`) initialized in the invariant symmetric
   manifold diverges to `+∞` on every diagonal entry and `-∞` on every off-diagonal entry.

## Main declarations

- `Papers.arxiv_2307_02245.symLogitMatrix`, `Papers.arxiv_2307_02245.euclidToMatrix`,
  `Papers.arxiv_2307_02245.matrixToEuclid`, `Papers.arxiv_2307_02245.symLogitEuclid`.
- `Papers.arxiv_2307_02245.hardRiskEuclid`, `Papers.arxiv_2307_02245.symQ`,
  `Papers.arxiv_2307_02245.symWeight`.
- `Papers.arxiv_2307_02245.gradient_hardRiskEuclid_symLogit`: exact gradient formula on `ℱ`.
- `Papers.arxiv_2307_02245.gdIter_symLogit_divergence`,
  `Papers.arxiv_2307_02245.exists_gdIter_okoMatrixHardRisk_tendsto`: Proposition 3.

## Source correspondence

- Appendix C Proposition 3 in
  `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Gradient InnerProductSpace Real
open Finset Filter

namespace Papers.arxiv_2307_02245

section SymmetricManifold

/-- Symmetric two-parameter logit matrix `F(a, b)` with `a` on the diagonal and `b` elsewhere. -/
def symLogitMatrix (C : ℕ) (a b : ℝ) : Matrix (Fin C) (Fin C) ℝ :=
  fun i j ↦ if i = j then a else b

/-- Definitional unfolding of `symLogitMatrix`. -/
lemma symLogitMatrix_def (C : ℕ) (a b : ℝ) :
    symLogitMatrix C a b = fun i j ↦ if i = j then a else b := rfl

@[simp, grind =]
lemma symLogitMatrix_apply (C : ℕ) (a b : ℝ) (i j : Fin C) :
    symLogitMatrix C a b i j = if i = j then a else b := rfl

lemma symLogitMatrix_diag (C : ℕ) (a b : ℝ) (i : Fin C) :
    symLogitMatrix C a b i i = a := ite_eq_left_iff.mpr fun h ↦ absurd rfl h

lemma symLogitMatrix_of_ne (C : ℕ) (a b : ℝ) {i j : Fin C} (hne : i ≠ j) :
    symLogitMatrix C a b i j = b := ite_eq_right_iff.mpr fun h ↦ absurd h hne

/-- View a Euclidean vector over `Fin C × Fin C` as a `C × C` real matrix. -/
def euclidToMatrix {C : ℕ} (v : EuclideanSpace ℝ (Fin C × Fin C)) : Matrix (Fin C) (Fin C) ℝ :=
  fun i j ↦ v (i, j)

/-- Definitional unfolding of `euclidToMatrix`. -/
lemma euclidToMatrix_def {C : ℕ} (v : EuclideanSpace ℝ (Fin C × Fin C)) :
    euclidToMatrix v = fun i j ↦ v (i, j) := rfl

@[simp, grind =]
lemma euclidToMatrix_apply {C : ℕ} (v : EuclideanSpace ℝ (Fin C × Fin C)) (i j : Fin C) :
    euclidToMatrix v i j = v (i, j) := rfl

/-- Embed a `C × C` real matrix into `EuclideanSpace ℝ (Fin C × Fin C)`. -/
def matrixToEuclid {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) :
    EuclideanSpace ℝ (Fin C × Fin C) :=
  WithLp.toLp 2 (fun p : Fin C × Fin C ↦ F p.1 p.2)

/-- Definitional unfolding of `matrixToEuclid`. -/
lemma matrixToEuclid_def {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) :
    matrixToEuclid F = WithLp.toLp 2 (fun p : Fin C × Fin C ↦ F p.1 p.2) := rfl

@[simp, grind =]
lemma matrixToEuclid_apply {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) (p : Fin C × Fin C) :
    matrixToEuclid F p = F p.1 p.2 := rfl

@[simp]
lemma euclidToMatrix_matrixToEuclid {C : ℕ} (F : Matrix (Fin C) (Fin C) ℝ) :
    euclidToMatrix (matrixToEuclid F) = F := rfl

/-- Euclidean embedding of the symmetric logit matrix `F(a, b)`. -/
def symLogitEuclid (C : ℕ) (a b : ℝ) : EuclideanSpace ℝ (Fin C × Fin C) :=
  matrixToEuclid (symLogitMatrix C a b)

/-- Definitional unfolding of `symLogitEuclid`. -/
lemma symLogitEuclid_def (C : ℕ) (a b : ℝ) :
    symLogitEuclid C a b = matrixToEuclid (symLogitMatrix C a b) := rfl

@[simp, grind =]
lemma symLogitEuclid_apply (C : ℕ) (a b : ℝ) (p : Fin C × Fin C) :
    symLogitEuclid C a b p = if p.1 = p.2 then a else b := rfl

/-- Memorized hard OKO risk `ℛ_hard` viewed on `EuclideanSpace ℝ (Fin C × Fin C)`. -/
def hardRiskEuclid (C k : ℕ) (v : EuclideanSpace ℝ (Fin C × Fin C)) : ℝ :=
  okoMatrixHardRisk C k (euclidToMatrix v)

/-- Definitional unfolding of `hardRiskEuclid`. -/
lemma hardRiskEuclid_def (C k : ℕ) (v : EuclideanSpace ℝ (Fin C × Fin C)) :
    hardRiskEuclid C k v = okoMatrixHardRisk C k (euclidToMatrix v) := rfl

/-- Denominator `Q(a, b)` appearing in `hardRiskEuclid C k (symLogitEuclid C a b)`. -/
def symQ (C k : ℕ) (a b : ℝ) : ℝ :=
  Real.exp (2 * a + (k : ℝ) * b) + (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * b) +
    ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * b)

/-- Definitional unfolding of `symQ`. -/
lemma symQ_def (C k : ℕ) (a b : ℝ) :
    symQ C k a b =
      Real.exp (2 * a + (k : ℝ) * b) + (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * b) +
        ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * b) := rfl

lemma symQ_pos {C k : ℕ} (hkC : k + 1 ≤ C) (a b : ℝ) : 0 < symQ C k a b := by
  have hCk : 0 ≤ (C : ℝ) - (k : ℝ) - 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hkC
    push_cast at this
    linarith
  rw [symQ_def]
  positivity

/-- Positive gradient-magnitude weight `w(Δ)` depending only on `Δ = a - b`. -/
def symWeight (C k : ℕ) (Δ : ℝ) : ℝ :=
  ((k : ℝ) * Real.exp Δ + 2 * ((C : ℝ) - (k : ℝ) - 1)) /
    (Real.exp (2 * Δ) + (k : ℝ) * Real.exp Δ + ((C : ℝ) - (k : ℝ) - 1))

/-- Definitional unfolding of `symWeight`. -/
lemma symWeight_def (C k : ℕ) (Δ : ℝ) :
    symWeight C k Δ =
      ((k : ℝ) * Real.exp Δ + 2 * ((C : ℝ) - (k : ℝ) - 1)) /
        (Real.exp (2 * Δ) + (k : ℝ) * Real.exp Δ + ((C : ℝ) - (k : ℝ) - 1)) := rfl

lemma symWeight_pos {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C) (Δ : ℝ) :
    0 < symWeight C k Δ := by
  have hCk_nonneg : 0 ≤ (C : ℝ) - (k : ℝ) - 1 := by
    have : ((k + 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hkC
    push_cast at this
    linarith
  have hden : 0 < Real.exp (2 * Δ) + (k : ℝ) * Real.exp Δ + ((C : ℝ) - (k : ℝ) - 1) := by
    positivity
  have hnum : 0 < (k : ℝ) * Real.exp Δ + 2 * ((C : ℝ) - (k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hC2 : (2 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hC
      simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
      linarith
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hexp : 0 < Real.exp Δ := Real.exp_pos Δ
      nlinarith
  exact div_pos hnum hden

private lemma symQ_factor_eq (C k : ℕ) (a b : ℝ) :
    symQ C k a b = Real.exp (((k : ℝ) + 2) * b) *
      (Real.exp (2 * (a - b)) + (k : ℝ) * Real.exp (a - b) + ((C : ℝ) - (k : ℝ) - 1)) := by
  have e1 : Real.exp (((k : ℝ) + 2) * b) * Real.exp (2 * (a - b)) =
      Real.exp (2 * a + (k : ℝ) * b) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (((k : ℝ) + 2) * b) * Real.exp (a - b) =
      Real.exp (a + ((k : ℝ) + 1) * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [symQ_def]
  linear_combination -e1 - (k : ℝ) * e2

private lemma symWeight_mul_symQ_eq {C k : ℕ} (hkC : k + 1 ≤ C) (a b : ℝ) :
    symWeight C k (a - b) * symQ C k a b =
      (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * b) +
        2 * ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * b) := by
  have hden_pos : 0 < Real.exp (2 * (a - b)) + (k : ℝ) * Real.exp (a - b) +
      ((C : ℝ) - (k : ℝ) - 1) := by
    have hCk : 0 ≤ (C : ℝ) - (k : ℝ) - 1 := by
      have : ((k + 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hkC
      push_cast at this
      linarith
    positivity
  have e2 : Real.exp (((k : ℝ) + 2) * b) * Real.exp (a - b) =
      Real.exp (a + ((k : ℝ) + 1) * b) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [symWeight_def, div_mul_eq_mul_div, symQ_factor_eq, div_eq_iff hden_pos.ne']
  linear_combination (k : ℝ) * (Real.exp (2 * (a - b)) + (k : ℝ) * Real.exp (a - b) +
    ((C : ℝ) - (k : ℝ) - 1)) * e2

private lemma okoMatrixSetLogits_symLogitMatrix_eq {C k : ℕ} {i : Fin C} {S : Finset (Fin C)}
    (hS : S ∈ oddLabelSets C k i) (a b : ℝ) (c : Fin C) :
    okoMatrixSetLogits (symLogitMatrix C a b) i S c =
      if c = i then 2 * a + (k : ℝ) * b
      else if c ∈ S then a + ((k : ℝ) + 1) * b
      else ((k : ℝ) + 2) * b := by
  classical
  obtain ⟨hcard, hiS⟩ := mem_oddLabelSets_iff.mp hS
  rw [okoMatrixSetLogits_apply]
  split_ifs with hci hcS
  · subst hci
    have hsum : (∑ y ∈ S, symLogitMatrix C a b y c) = (k : ℝ) * b := by
      have hc : ∀ y ∈ S, symLogitMatrix C a b y c = b := fun y hy ↦
        symLogitMatrix_of_ne C a b fun h ↦ hiS (h ▸ hy)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [symLogitMatrix_diag, hsum]
  · have hne : i ≠ c := fun h ↦ hiS (h ▸ hcS)
    have hsplit := Finset.add_sum_erase S (fun y ↦ symLogitMatrix C a b y c) hcS
    have hrest : ∀ y ∈ S.erase c, symLogitMatrix C a b y c = b := fun y hy ↦
      symLogitMatrix_of_ne C a b (Finset.mem_erase.mp hy).1
    have hsum : (∑ y ∈ S, symLogitMatrix C a b y c) = a + (((k : ℝ) - 1) * b) := by
      rw [← hsplit, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hcS, hcard, nsmul_eq_mul, symLogitMatrix_diag]
      have hk1 : 1 ≤ k := by rw [← hcard]; exact Finset.card_pos.mpr ⟨c, hcS⟩
      rw [Nat.cast_sub hk1]
      ring
    rw [symLogitMatrix_of_ne C a b hne, hsum]
    ring
  · have hsum : (∑ y ∈ S, symLogitMatrix C a b y c) = (k : ℝ) * b := by
      have hc : ∀ y ∈ S, symLogitMatrix C a b y c = b := fun y hy ↦
        symLogitMatrix_of_ne C a b fun h ↦ hcS (h ▸ hy)
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [symLogitMatrix_of_ne C a b (Ne.symm hci), hsum]
    ring

private lemma sum_exp_okoMatrixSetLogits_symLogitMatrix {C k : ℕ} (hkC : k + 1 ≤ C)
    {i : Fin C} {S : Finset (Fin C)} (hS : S ∈ oddLabelSets C k i) (a b : ℝ) :
    ∑ c : Fin C, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c) = symQ C k a b := by
  classical
  obtain ⟨hcard, hiS⟩ := mem_oddLabelSets_iff.mp hS
  have hpart1 : (∑ c : Fin C, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c)) =
      Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S i) +
        ∑ c ∈ Finset.univ.erase i, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c) :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)).symm
  have hS_sub : S ⊆ Finset.univ.erase i := fun y hy ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hiS (h ▸ hy), Finset.mem_univ y⟩
  have hpart2 :
      (∑ c ∈ Finset.univ.erase i, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c)) =
        (∑ c ∈ S, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c)) +
          ∑ c ∈ (Finset.univ.erase i) \ S,
            Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c) := by
    rw [← Finset.sum_sdiff hS_sub, add_comm]
  have hterm_i : Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S i) =
      Real.exp (2 * a + (k : ℝ) * b) := by
    rw [okoMatrixSetLogits_symLogitMatrix_eq hS a b i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hsum_S : (∑ c ∈ S, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c)) =
      (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * b) := by
    have hc : ∀ c ∈ S, Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c) =
        Real.exp (a + ((k : ℝ) + 1) * b) := fun c hcS ↦ by
      have hne : c ≠ i := fun h ↦ hiS (h ▸ hcS)
      rw [okoMatrixSetLogits_symLogitMatrix_eq hS a b c,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd hcS h]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, hcard, nsmul_eq_mul]
  have hsum_rest :
      (∑ c ∈ (Finset.univ.erase i) \ S,
          Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c)) =
        ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * b) := by
    have hc : ∀ c ∈ (Finset.univ.erase i) \ S,
        Real.exp (okoMatrixSetLogits (symLogitMatrix C a b) i S c) =
          Real.exp (((k : ℝ) + 2) * b) := fun c hcR ↦ by
      have hm := Finset.mem_sdiff.mp hcR
      have hne : c ≠ i := (Finset.mem_erase.mp hm.1).1
      rw [okoMatrixSetLogits_symLogitMatrix_eq hS a b c,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hm.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hS_sub,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, hcard]
    have hcard_eq : C - 1 - k = C - (k + 1) := by omega
    rw [hcard_eq, Nat.cast_sub hkC]
    push_cast
    ring
  rw [hpart1, hpart2, hterm_i, hsum_S, hsum_rest, symQ_def]
  ring

private lemma hardRiskEuclid_symLogitEuclid {C k : ℕ} (hkC : k + 1 ≤ C) (a b : ℝ) :
    hardRiskEuclid C k (symLogitEuclid C a b) =
      ((C : ℝ) * ((C - 1).choose k : ℝ)) * (Real.log (symQ C k a b) - (2 * a + (k : ℝ) * b)) := by
  rw [hardRiskEuclid_def, okoMatrixHardRisk_def]
  have heq : euclidToMatrix (symLogitEuclid C a b) = symLogitMatrix C a b := rfl
  rw [heq]
  have hterm : ∀ i : Fin C, ∀ S ∈ oddLabelSets C k i,
      Real.log (Finset.univ.softmax (okoMatrixSetLogits (symLogitMatrix C a b) i S) i) =
        -(Real.log (symQ C k a b) - (2 * a + (k : ℝ) * b)) := fun i S hS ↦ by
    rw [Finset.softmax_apply, sum_exp_okoMatrixSetLogits_symLogitMatrix hkC hS a b,
      okoMatrixSetLogits_symLogitMatrix_eq hS a b i, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      Real.log_div (Real.exp_ne_zero _) (symQ_pos hkC a b).ne', Real.log_exp]
    ring
  have hsum : ∀ i : Fin C,
      (∑ S ∈ oddLabelSets C k i,
        Real.log (Finset.univ.softmax (okoMatrixSetLogits (symLogitMatrix C a b) i S) i)) =
      -((C - 1).choose k : ℝ) * (Real.log (symQ C k a b) - (2 * a + (k : ℝ) * b)) := fun i ↦ by
    rw [Finset.sum_congr rfl (hterm i), Finset.sum_const, card_oddLabelSets, nsmul_eq_mul]
    ring
  simp_rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end SymmetricManifold

section GradientEvaluation

private def permProdEquiv {C : ℕ} (σ : Equiv.Perm (Fin C)) :
    (Fin C × Fin C) ≃ (Fin C × Fin C) :=
  Equiv.prodCongr σ σ

private def permEuclidIso {C : ℕ} (σ : Equiv.Perm (Fin C)) :
    EuclideanSpace ℝ (Fin C × Fin C) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin C × Fin C) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (permProdEquiv σ)

private lemma permEuclidIso_apply {C : ℕ} (σ : Equiv.Perm (Fin C))
    (v : EuclideanSpace ℝ (Fin C × Fin C)) (i j : Fin C) :
    permEuclidIso σ v (i, j) = v (σ.symm i, σ.symm j) := by
  simp [permEuclidIso, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
    permProdEquiv]

private lemma permEuclidIso_symm_apply {C : ℕ} (σ : Equiv.Perm (Fin C))
    (v : EuclideanSpace ℝ (Fin C × Fin C)) (i j : Fin C) :
    (permEuclidIso σ).symm v (i, j) = v (σ i, σ j) := by
  rw [permEuclidIso, LinearIsometryEquiv.piLpCongrLeft_symm]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply, permProdEquiv]

private lemma permEuclidIso_symLogitEuclid {C : ℕ} (σ : Equiv.Perm (Fin C)) (a b : ℝ) :
    permEuclidIso σ (symLogitEuclid C a b) = symLogitEuclid C a b := by
  ext p
  rcases p with ⟨i, j⟩
  rw [permEuclidIso_apply, symLogitEuclid_apply, symLogitEuclid_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : σ.symm i ≠ σ.symm j := fun h ↦ hij (σ.symm.injective h)
    simp [hij, hne]

private lemma okoMatrixSetLogits_perm {C : ℕ} (σ : Equiv.Perm (Fin C))
    (v : EuclideanSpace ℝ (Fin C × Fin C)) (i : Fin C) (S : Finset (Fin C)) (c : Fin C) :
    okoMatrixSetLogits (euclidToMatrix (permEuclidIso σ v)) i S c =
      okoMatrixSetLogits (euclidToMatrix v) (σ.symm i) (S.image σ.symm) (σ.symm c) := by
  rw [okoMatrixSetLogits_apply, okoMatrixSetLogits_apply, euclidToMatrix_apply,
    euclidToMatrix_apply, permEuclidIso_apply]
  congr 1
  rw [Finset.sum_image (fun x _ y _ h ↦ σ.symm.injective h)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [euclidToMatrix_apply, permEuclidIso_apply]
  rfl

private lemma softmax_comp_perm {C : ℕ} (e : Equiv.Perm (Fin C)) (u : Fin C → ℝ) (i : Fin C) :
    Finset.univ.softmax (fun c ↦ u (e c)) i = Finset.univ.softmax u (e i) := by
  rw [Finset.softmax_apply, Finset.softmax_apply]
  congr 1
  exact Equiv.sum_comp e (fun c ↦ Real.exp (u c))

private lemma hardRiskEuclid_comp_permEuclidIso {C k : ℕ} (σ : Equiv.Perm (Fin C)) :
    hardRiskEuclid C k ∘ permEuclidIso σ = hardRiskEuclid C k := by
  ext v
  simp only [Function.comp_apply, hardRiskEuclid_def, okoMatrixHardRisk_def]
  congr 1
  conv_lhs => rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun S _ ↦ S.image σ.symm) ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨hcard, hiS⟩ := mem_oddLabelSets_iff.mp hS
    rw [mem_oddLabelSets_iff]
    refine ⟨?_, ?_⟩
    · rw [Finset.card_image_of_injective S σ.symm.injective, hcard]
    · simp only [Finset.mem_image, not_exists, not_and]
      intro y hy heq
      have hy_eq : y = σ i := by rw [← heq, σ.apply_symm_apply]
      exact hiS (hy_eq ▸ hy)
  · intro S₁ _ S₂ _ h
    ext x
    have : σ.symm x ∈ S₁.image σ.symm ↔ σ.symm x ∈ S₂.image σ.symm := by rw [h]
    simpa [Finset.mem_image, σ.symm.injective.eq_iff] using this
  · intro T hT
    obtain ⟨hcard, hiT⟩ := mem_oddLabelSets_iff.mp hT
    refine ⟨T.image σ, mem_oddLabelSets_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.card_image_of_injective T σ.injective, hcard]
    · simp only [Finset.mem_image, not_exists, not_and]
      intro y hy heq
      exact hiT ((σ.injective heq) ▸ hy)
    · ext x
      simp [Finset.mem_image]
  · intro S _
    congr 1
    have hfun : okoMatrixSetLogits (euclidToMatrix (permEuclidIso σ v)) (σ i) S =
        fun c ↦ okoMatrixSetLogits (euclidToMatrix v) i (S.image σ.symm) (σ.symm c) := by
      ext c
      rw [okoMatrixSetLogits_perm, σ.symm_apply_apply]
    rw [hfun, softmax_comp_perm, σ.symm_apply_apply]

private lemma exists_perm_pair {C : ℕ} {i j i' j' : Fin C} (hij : i ≠ j) (hij' : i' ≠ j') :
    ∃ σ : Equiv.Perm (Fin C), σ i = i' ∧ σ j = j' := by
  let σ₁ : Equiv.Perm (Fin C) := Equiv.swap i i'
  let σ := σ₁.trans (Equiv.swap (σ₁ j) j')
  have h1 : σ₁ j ≠ i' := fun h ↦
    hij (σ₁.injective (h.trans (Equiv.swap_apply_left i i').symm)).symm
  refine ⟨σ, ?_, ?_⟩
  · change Equiv.swap (σ₁ j) j' (σ₁ i) = i'
    have hsi : σ₁ i = i' := Equiv.swap_apply_left i i'
    rw [hsi, Equiv.swap_apply_of_ne_of_ne h1.symm hij']
  · change Equiv.swap (σ₁ j) j' (σ₁ j) = j'
    exact Equiv.swap_apply_left (σ₁ j) j'

private lemma gradient_hardRiskEuclid_symLogit_form {C k : ℕ} (hC : 2 ≤ C) (a b : ℝ) :
    ∃ gDiag gOff : ℝ,
      ∇ (hardRiskEuclid C k) (symLogitEuclid C a b) = symLogitEuclid C gDiag gOff := by
  let i₀ : Fin C := ⟨0, by omega⟩
  let j₀ : Fin C := ⟨1, by omega⟩
  have hij₀ : i₀ ≠ j₀ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  let g := ∇ (hardRiskEuclid C k) (symLogitEuclid C a b)
  refine ⟨g (i₀, i₀), g (i₀, j₀), ?_⟩
  ext p
  rcases p with ⟨i, j⟩
  rw [symLogitEuclid_apply]
  dsimp only
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let σ : Equiv.Perm (Fin C) := Equiv.swap i i₀
    have hgrad : (permEuclidIso σ).symm g = g := by
      have h := TauCeti.gradient_comp_linearIsometryEquiv_right (permEuclidIso σ)
        (hardRiskEuclid C k) (symLogitEuclid C a b)
      rw [hardRiskEuclid_comp_permEuclidIso, permEuclidIso_symLogitEuclid] at h
      exact h.symm
    have he := congrArg (fun u : EuclideanSpace ℝ (Fin C × Fin C) ↦ u (i, i)) hgrad
    rw [permEuclidIso_symm_apply] at he
    have hsi : σ i = i₀ := Equiv.swap_apply_left i i₀
    rw [← he, hsi]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    obtain ⟨σ, hsi, hsj⟩ := exists_perm_pair hij hij₀
    have hgrad : (permEuclidIso σ).symm g = g := by
      have h := TauCeti.gradient_comp_linearIsometryEquiv_right (permEuclidIso σ)
        (hardRiskEuclid C k) (symLogitEuclid C a b)
      rw [hardRiskEuclid_comp_permEuclidIso, permEuclidIso_symLogitEuclid] at h
      exact h.symm
    have he := congrArg (fun u : EuclideanSpace ℝ (Fin C × Fin C) ↦ u (i, j)) hgrad
    rw [permEuclidIso_symm_apply, hsi, hsj] at he
    exact he.symm

private lemma differentiableAt_hardRiskEuclid {C k : ℕ}
    (v : EuclideanSpace ℝ (Fin C × Fin C)) :
    DifferentiableAt ℝ (hardRiskEuclid C k) v := by
  have hrewrite : hardRiskEuclid C k = fun u ↦ -∑ i : Fin C, ∑ S ∈ oddLabelSets C k i,
      (okoMatrixSetLogits (euclidToMatrix u) i S i -
        Real.log (∑ c : Fin C, Real.exp (okoMatrixSetLogits (euclidToMatrix u) i S c))) := by
    ext u
    rw [hardRiskEuclid_def, okoMatrixHardRisk_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    have hsum : 0 < ∑ c : Fin C, Real.exp (okoMatrixSetLogits (euclidToMatrix u) i S c) :=
      Finset.sum_pos (fun c _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩
    rw [Finset.softmax_apply, Real.log_div (Real.exp_ne_zero _) hsum.ne', Real.log_exp]
  rw [hrewrite]
  have hlogit : ∀ i S c,
      DifferentiableAt ℝ (fun u : EuclideanSpace ℝ (Fin C × Fin C) ↦
        okoMatrixSetLogits (euclidToMatrix u) i S c) v := fun i S c ↦ by
    let L : EuclideanSpace ℝ (Fin C × Fin C) →L[ℝ] ℝ :=
      (2 : ℝ) • EuclideanSpace.proj (i, c) + ∑ y ∈ S, EuclideanSpace.proj (y, c)
    have hL : (fun u : EuclideanSpace ℝ (Fin C × Fin C) ↦ L u) =
        fun u ↦ okoMatrixSetLogits (euclidToMatrix u) i S c := by
      ext u
      simp [L, smul_eq_mul, okoMatrixSetLogits_apply, euclidToMatrix_apply]
    rw [← hL]
    exact L.differentiableAt
  refine DifferentiableAt.neg (DifferentiableAt.fun_sum fun i _ ↦
    DifferentiableAt.fun_sum fun S _ ↦ ?_)
  refine (hlogit i S i).sub (DifferentiableAt.log ?_ ?_)
  · exact DifferentiableAt.fun_sum fun c _ ↦ (hlogit i S c).exp
  · exact (Finset.sum_pos (fun c _ ↦ Real.exp_pos _) ⟨i, Finset.mem_univ i⟩).ne'

private lemma hasDerivAt_hardRiskEuclid_diag {C k : ℕ} (hkC : k + 1 ≤ C) (a b : ℝ) :
    HasDerivAt (fun t ↦ hardRiskEuclid C k (symLogitEuclid C t b))
      (-((C : ℝ) * ((C - 1).choose k : ℝ)) * symWeight C k (a - b)) a := by
  have heq : (fun t ↦ hardRiskEuclid C k (symLogitEuclid C t b)) =
      fun t ↦ ((C : ℝ) * ((C - 1).choose k : ℝ)) *
        (Real.log (symQ C k t b) - (2 * t + (k : ℝ) * b)) :=
    funext fun t ↦ hardRiskEuclid_symLogitEuclid hkC t b
  rw [heq]
  have h1 : HasDerivAt (fun t ↦ 2 * t + (k : ℝ) * b) 2 a := by
    simpa using ((hasDerivAt_id a).const_mul 2).add_const ((k : ℝ) * b)
  have h2 : HasDerivAt (fun t ↦ t + ((k : ℝ) + 1) * b) 1 a := by
    simpa using (hasDerivAt_id a).add_const (((k : ℝ) + 1) * b)
  have hQ : HasDerivAt (fun t ↦ symQ C k t b)
      (2 * Real.exp (2 * a + (k : ℝ) * b) +
        (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * b)) a := by
    have hqeq : (fun t ↦ symQ C k t b) =
        fun t ↦ Real.exp (2 * t + (k : ℝ) * b) + (k : ℝ) * Real.exp (t + ((k : ℝ) + 1) * b) +
          ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * b) := by
      ext t; rfl
    rw [hqeq]
    convert (h1.exp.add (h2.exp.const_mul (k : ℝ))).add_const _ using 1
    ring
  have hlog : HasDerivAt (fun t ↦ Real.log (symQ C k t b) - (2 * t + (k : ℝ) * b))
      (-symWeight C k (a - b)) a := by
    convert (hQ.log (symQ_pos hkC a b).ne').sub h1 using 1
    have hW := symWeight_mul_symQ_eq hkC a b
    rw [div_sub' (symQ_pos hkC a b).ne', eq_div_iff (symQ_pos hkC a b).ne']
    rw [symQ_def] at hW ⊢
    linear_combination -hW
  convert hlog.const_mul ((C : ℝ) * ((C - 1).choose k : ℝ)) using 1
  ring

private lemma hasDerivAt_hardRiskEuclid_off {C k : ℕ} (hkC : k + 1 ≤ C) (a b : ℝ) :
    HasDerivAt (fun s ↦ hardRiskEuclid C k (symLogitEuclid C a s))
      (((C : ℝ) * ((C - 1).choose k : ℝ)) * symWeight C k (a - b)) b := by
  have heq : (fun s ↦ hardRiskEuclid C k (symLogitEuclid C a s)) =
      fun s ↦ ((C : ℝ) * ((C - 1).choose k : ℝ)) *
        (Real.log (symQ C k a s) - (2 * a + (k : ℝ) * s)) :=
    funext fun s ↦ hardRiskEuclid_symLogitEuclid hkC a s
  rw [heq]
  have h1 : HasDerivAt (fun s ↦ 2 * a + (k : ℝ) * s) (k : ℝ) b := by
    simpa using (((hasDerivAt_id b).const_mul (k : ℝ)).const_add (2 * a))
  have h2 : HasDerivAt (fun s ↦ a + ((k : ℝ) + 1) * s) ((k : ℝ) + 1) b := by
    simpa using (((hasDerivAt_id b).const_mul ((k : ℝ) + 1)).const_add a)
  have h3 : HasDerivAt (fun s ↦ ((k : ℝ) + 2) * s) ((k : ℝ) + 2) b := by
    simpa using (hasDerivAt_id b).const_mul ((k : ℝ) + 2)
  have hQ : HasDerivAt (fun s ↦ symQ C k a s)
      ((k : ℝ) * Real.exp (2 * a + (k : ℝ) * b) +
        (k : ℝ) * ((k : ℝ) + 1) * Real.exp (a + ((k : ℝ) + 1) * b) +
        ((C : ℝ) - (k : ℝ) - 1) * ((k : ℝ) + 2) * Real.exp (((k : ℝ) + 2) * b)) b := by
    have hqeq : (fun s ↦ symQ C k a s) =
        fun s ↦ Real.exp (2 * a + (k : ℝ) * s) + (k : ℝ) * Real.exp (a + ((k : ℝ) + 1) * s) +
          ((C : ℝ) - (k : ℝ) - 1) * Real.exp (((k : ℝ) + 2) * s) := by
      ext s; rfl
    rw [hqeq]
    convert (h1.exp.add (h2.exp.const_mul (k : ℝ))).add
      (h3.exp.const_mul ((C : ℝ) - (k : ℝ) - 1)) using 1
    ring
  have hlog : HasDerivAt (fun s ↦ Real.log (symQ C k a s) - (2 * a + (k : ℝ) * s))
      (symWeight C k (a - b)) b := by
    convert (hQ.log (symQ_pos hkC a b).ne').sub h1 using 1
    have hW := symWeight_mul_symQ_eq hkC a b
    rw [div_sub' (symQ_pos hkC a b).ne', eq_div_iff (symQ_pos hkC a b).ne']
    rw [symQ_def] at hW ⊢
    linear_combination hW
  convert hlog.const_mul ((C : ℝ) * ((C - 1).choose k : ℝ)) using 1

/-- Exact closed-form formula for the gradient of `hardRiskEuclid C k` at `symLogitEuclid C a b`. -/
theorem gradient_hardRiskEuclid_symLogit {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C) (a b : ℝ) :
    ∇ (hardRiskEuclid C k) (symLogitEuclid C a b) =
      symLogitEuclid C
        (-((C - 1).choose k : ℝ) * symWeight C k (a - b))
        (((C - 1 : ℝ)⁻¹ * ((C - 1).choose k : ℝ)) * symWeight C k (a - b)) := by
  obtain ⟨gDiag, gOff, hgrad⟩ := gradient_hardRiskEuclid_symLogit_form (k := k) hC a b
  have hgrad_at : HasGradientAt (hardRiskEuclid C k) (symLogitEuclid C gDiag gOff)
      (symLogitEuclid C a b) := by
    rw [← hgrad]
    exact (differentiableAt_hardRiskEuclid (symLogitEuclid C a b)).hasGradientAt
  let diagDir : EuclideanSpace ℝ (Fin C × Fin C) := symLogitEuclid C 1 0
  let offDir : EuclideanSpace ℝ (Fin C × Fin C) := symLogitEuclid C 0 1
  have hline1 :
      (fun t : ℝ ↦ symLogitEuclid C t b) = fun t ↦ symLogitEuclid C 0 b + t • diagDir := by
    ext t p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symLogitEuclid_apply, diagDir]
    split_ifs <;> ring
  have hline2 :
      (fun s : ℝ ↦ symLogitEuclid C a s) = fun s ↦ symLogitEuclid C a 0 + s • offDir := by
    ext s p
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, symLogitEuclid_apply, offDir]
    split_ifs <;> ring
  have hcurve1 : HasDerivAt (fun t : ℝ ↦ symLogitEuclid C t b) diagDir a := by
    rw [hline1]
    have hsm : HasDerivAt (fun t : ℝ ↦ t • diagDir) ((1 : ℝ) • diagDir) a :=
      (hasDerivAt_id a).smul_const diagDir
    simpa [one_smul] using hsm.const_add (symLogitEuclid C 0 b)
  have hcurve2 : HasDerivAt (fun s : ℝ ↦ symLogitEuclid C a s) offDir b := by
    rw [hline2]
    have hsm : HasDerivAt (fun s : ℝ ↦ s • offDir) ((1 : ℝ) • offDir) b :=
      (hasDerivAt_id b).smul_const offDir
    simpa [one_smul] using hsm.const_add (symLogitEuclid C a 0)
  have hd1 := hgrad_at.hasFDerivAt.comp_hasDerivAt a hcurve1
  have hd2 := hgrad_at.hasFDerivAt.comp_hasDerivAt b hcurve2
  have hval1 : ⟪symLogitEuclid C gDiag gOff, diagDir⟫_ℝ = (C : ℝ) * gDiag := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, conj_trivial]
    have hrow : ∀ i : Fin C, (∑ j : Fin C, diagDir (i, j) * symLogitEuclid C gDiag gOff (i, j)) =
        gDiag := fun i ↦ by
      rw [Finset.sum_eq_single i
        (fun j _ hne ↦ by simp [diagDir, symLogitEuclid_apply, hne.symm])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp [diagDir, symLogitEuclid_apply]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hval2 : ⟪symLogitEuclid C gDiag gOff, offDir⟫_ℝ = (C : ℝ) * ((C : ℝ) - 1) * gOff := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [RCLike.inner_apply, conj_trivial]
    have hrow : ∀ i : Fin C, (∑ j : Fin C, offDir (i, j) * symLogitEuclid C gDiag gOff (i, j)) =
        ((C : ℝ) - 1) * gOff := fun i ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have h0 : offDir (i, i) * symLogitEuclid C gDiag gOff (i, i) = 0 := by
        simp [offDir, symLogitEuclid_apply]
      have hrest : ∀ j ∈ Finset.univ.erase i,
          offDir (i, j) * symLogitEuclid C gDiag gOff (i, j) = gOff := fun j hj ↦ by
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        simp [offDir, symLogitEuclid_apply, hne]
      rw [h0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ C), Nat.cast_one]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have heq1 : (C : ℝ) * gDiag = -((C : ℝ) * ((C - 1).choose k : ℝ)) * symWeight C k (a - b) := by
    have h := hd1.unique (hasDerivAt_hardRiskEuclid_diag hkC a b)
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, hval1] using h
  have heq2 : (C : ℝ) * ((C : ℝ) - 1) * gOff =
      ((C : ℝ) * ((C - 1).choose k : ℝ)) * symWeight C k (a - b) := by
    have h := hd2.unique (hasDerivAt_hardRiskEuclid_off hkC a b)
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply, hval2] using h
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hC
    linarith
  have hgDiag : gDiag = -((C - 1).choose k : ℝ) * symWeight C k (a - b) := by
    apply mul_left_cancel₀ hC_pos.ne'
    linarith
  have hgOff : gOff = ((C - 1 : ℝ)⁻¹ * ((C - 1).choose k : ℝ)) * symWeight C k (a - b) := by
    apply mul_left_cancel₀ (mul_pos hC_pos hCm1_pos).ne'
    have hinv : ((C : ℝ) - 1) * (C - 1 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hCm1_pos.ne'
    calc
      (C : ℝ) * ((C : ℝ) - 1) * gOff
          = ((C : ℝ) * ((C - 1).choose k : ℝ)) * symWeight C k (a - b) := heq2
      _ = (C : ℝ) * (((C : ℝ) - 1) * (C - 1 : ℝ)⁻¹) * ((C - 1).choose k : ℝ) *
            symWeight C k (a - b) := by rw [hinv]; ring
      _ = (C : ℝ) * ((C : ℝ) - 1) *
            (((C - 1 : ℝ)⁻¹ * ((C - 1).choose k : ℝ)) * symWeight C k (a - b)) := by ring
  rw [hgrad, hgDiag, hgOff]

end GradientEvaluation

section IntegralCurveDivergence

/-- Recursive `(a_t, b_t)` trajectory of fixed-stepsize gradient descent on `hardRiskEuclid` inside
the symmetric logit manifold `ℱ`. -/
def symGDParams (C k : ℕ) (η a₀ b₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a₀, b₀)
  | t + 1 =>
    let p := symGDParams C k η a₀ b₀ t
    let step := η * ((C - 1).choose k : ℝ) * symWeight C k (p.1 - p.2)
    (p.1 + step, p.2 - (C - 1 : ℝ)⁻¹ * step)

/-- Definitional unfolding of `symGDParams`. -/
lemma symGDParams_def (C k : ℕ) (η a₀ b₀ : ℝ) (t : ℕ) :
    symGDParams C k η a₀ b₀ t =
      match t with
      | 0 => (a₀, b₀)
      | n + 1 =>
        let p := symGDParams C k η a₀ b₀ n
        let step := η * ((C - 1).choose k : ℝ) * symWeight C k (p.1 - p.2)
        (p.1 + step, p.2 - (C - 1 : ℝ)⁻¹ * step) := by
  cases t <;> rfl

lemma gdIter_symLogitEuclid_eq {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C)
    (η a₀ b₀ : ℝ) (t : ℕ) :
    Optimization.gdIter (gradient (hardRiskEuclid C k)) (fun _ ↦ η)
        (symLogitEuclid C a₀ b₀) t =
      symLogitEuclid C (symGDParams C k η a₀ b₀ t).1 (symGDParams C k η a₀ b₀ t).2 := by
  induction t with
  | zero => rfl
  | succ n ih =>
    rw [Optimization.gdIter_succ, ih, gradient_hardRiskEuclid_symLogit hC hkC]
    ext p
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, symLogitEuclid_apply, symGDParams]
    split_ifs <;> ring

private lemma symGDParams_linear_relations {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C)
    {η : ℝ} (hη : 0 < η) (a₀ b₀ : ℝ) :
    ∀ t : ℕ,
      (symGDParams C k η a₀ b₀ t).1 - a₀ =
        (((C : ℝ) - 1) / (C : ℝ)) *
          (((symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2) - (a₀ - b₀)) ∧
      (symGDParams C k η a₀ b₀ t).2 - b₀ =
        -((C : ℝ)⁻¹) *
          (((symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2) - (a₀ - b₀)) ∧
      a₀ - b₀ ≤ (symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2 := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hC
    linarith
  have hC_ne : (C : ℝ) ≠ 0 := hC_pos.ne'
  have hCm1_ne : (C : ℝ) - 1 ≠ 0 := hCm1_pos.ne'
  intro t
  induction t with
  | zero => simp [symGDParams]
  | succ n ih =>
    obtain ⟨iha, ihb, ihd⟩ := ih
    set a := (symGDParams C k η a₀ b₀ n).1
    set b := (symGDParams C k η a₀ b₀ n).2
    set step := η * ((C - 1).choose k : ℝ) * symWeight C k (a - b)
    have hch : 0 < ((C - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ C - 1)
    have hw : 0 < symWeight C k (a - b) := symWeight_pos hC hkC (a - b)
    have hstep : 0 < step := mul_pos (mul_pos hη hch) hw
    have hinv_nn : 0 ≤ (C - 1 : ℝ)⁻¹ := inv_nonneg.mpr hCm1_pos.le
    have ha_next : (symGDParams C k η a₀ b₀ (n + 1)).1 = a + step := rfl
    have hb_next : (symGDParams C k η a₀ b₀ (n + 1)).2 = b - (C - 1 : ℝ)⁻¹ * step := rfl
    rw [ha_next, hb_next]
    refine ⟨?_, ?_, ?_⟩
    · have hc : (((C : ℝ) - 1) / (C : ℝ)) * (step + (C - 1 : ℝ)⁻¹ * step) = step := by
        field_simp [hC_ne, hCm1_ne]
        ring
      calc
        a + step - a₀ = (a - a₀) + step := by ring
        _ = (((C : ℝ) - 1) / (C : ℝ)) * ((a - b) - (a₀ - b₀)) +
              (((C : ℝ) - 1) / (C : ℝ)) * (step + (C - 1 : ℝ)⁻¹ * step) := by rw [iha, hc]
        _ = (((C : ℝ) - 1) / (C : ℝ)) *
              ((a + step - (b - (C - 1 : ℝ)⁻¹ * step)) - (a₀ - b₀)) := by ring
    · have hc : -((C : ℝ)⁻¹) * (step + (C - 1 : ℝ)⁻¹ * step) = -(C - 1 : ℝ)⁻¹ * step := by
        field_simp [hC_ne, hCm1_ne]
        ring
      calc
        b - (C - 1 : ℝ)⁻¹ * step - b₀ = (b - b₀) + (-(C - 1 : ℝ)⁻¹ * step) := by ring
        _ = -((C : ℝ)⁻¹) * ((a - b) - (a₀ - b₀)) +
              -((C : ℝ)⁻¹) * (step + (C - 1 : ℝ)⁻¹ * step) := by rw [ihb, hc]
        _ = -((C : ℝ)⁻¹) * ((a + step - (b - (C - 1 : ℝ)⁻¹ * step)) - (a₀ - b₀)) := by ring
    · have hinc : 0 ≤ (1 + (C - 1 : ℝ)⁻¹) * step := mul_nonneg (by linarith) hstep.le
      linarith

/-- Proposition 3, constructive trajectory: for any `C ≥ 2`,
`k + 1 ≤ C`, fixed stepsize `η > 0`, and any symmetric initialization `symLogitEuclid C a₀ b₀`,
every diagonal entry diverges to `+∞` and every off-diagonal entry diverges to `-∞`. -/
theorem gdIter_symLogit_divergence {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C)
    {η : ℝ} (hη : 0 < η) (a₀ b₀ : ℝ) :
    (∀ i : Fin C,
      Tendsto (fun t ↦
        euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k)) (fun _ ↦ η)
          (symLogitEuclid C a₀ b₀) t) i i) atTop atTop) ∧
    ∀ i j : Fin C, i ≠ j →
      Tendsto (fun t ↦
        euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k)) (fun _ ↦ η)
          (symLogitEuclid C a₀ b₀) t) i j) atTop atBot := by
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  have hCm1_pos : (0 : ℝ) < (C : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hC
    linarith
  have hinv_nn : 0 ≤ (C - 1 : ℝ)⁻¹ := inv_nonneg.mpr hCm1_pos.le
  let Δ : ℕ → ℝ := fun t ↦ (symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2
  have hmono : Monotone Δ := monotone_nat_of_le_succ fun t ↦ by
    dsimp only [Δ, symGDParams]
    have hch : 0 < ((C - 1).choose k : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k ≤ C - 1)
    have hw : 0 < symWeight C k ((symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2) :=
      symWeight_pos hC hkC _
    have hstep : 0 ≤ η * ((C - 1).choose k : ℝ) *
        symWeight C k ((symGDParams C k η a₀ b₀ t).1 - (symGDParams C k η a₀ b₀ t).2) :=
      mul_nonneg (mul_nonneg hη.le hch.le) hw.le
    nlinarith
  have hΔ_tendsto : Tendsto Δ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    by_cases hB : ∃ t₀ : ℕ, B ≤ Δ t₀
    · obtain ⟨t₀, ht₀⟩ := hB
      exact ⟨t₀, fun t ht ↦ le_trans ht₀ (hmono ht)⟩
    · exfalso
      push Not at hB
      have hCk_nonneg : 0 ≤ (C : ℝ) - (k : ℝ) - 1 := by
        have : ((k + 1 : ℕ) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hkC
        push_cast at this
        linarith
      let numLo : ℝ := (k : ℝ) * Real.exp (a₀ - b₀) + 2 * ((C : ℝ) - (k : ℝ) - 1)
      let denHi : ℝ := Real.exp (2 * B) + (k : ℝ) * Real.exp B + ((C : ℝ) - (k : ℝ) - 1)
      have hnumLo : 0 < numLo := by
        dsimp only [numLo]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have hC2 : (2 : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr hC
          simp only [Nat.cast_zero, zero_mul, zero_add, sub_zero]
          linarith
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
          have hexp : 0 < Real.exp (a₀ - b₀) := Real.exp_pos _
          nlinarith
      have hdenHi : 0 < denHi := by
        dsimp only [denHi]
        positivity
      have hw_lb : ∀ t : ℕ, numLo / denHi ≤ symWeight C k (Δ t) := fun t ↦ by
        have hlo : a₀ - b₀ ≤ Δ t := (symGDParams_linear_relations hC hkC hη a₀ b₀ t).2.2
        have hhi : Δ t < B := hB t
        have hnum_le : numLo ≤ (k : ℝ) * Real.exp (Δ t) + 2 * ((C : ℝ) - (k : ℝ) - 1) := by
          dsimp only [numLo]
          have : Real.exp (a₀ - b₀) ≤ Real.exp (Δ t) := Real.exp_le_exp.mpr hlo
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        have hden_pos : 0 < Real.exp (2 * Δ t) + (k : ℝ) * Real.exp (Δ t) +
            ((C : ℝ) - (k : ℝ) - 1) := by
          positivity
        have hden_le : Real.exp (2 * Δ t) + (k : ℝ) * Real.exp (Δ t) + ((C : ℝ) - (k : ℝ) - 1) ≤
            denHi := by
          dsimp only [denHi]
          have e1 : Real.exp (2 * Δ t) ≤ Real.exp (2 * B) := Real.exp_le_exp.mpr (by linarith)
          have e2 : Real.exp (Δ t) ≤ Real.exp B := Real.exp_le_exp.mpr hhi.le
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [symWeight_def]
        exact div_le_div₀ (lt_of_lt_of_le hnumLo hnum_le).le hnum_le hden_pos hden_le
      let c₀ : ℝ := η * (1 + (C - 1 : ℝ)⁻¹) * ((C - 1).choose k : ℝ) * (numLo / denHi)
      have hc₀ : 0 < c₀ := by
        have hch : 0 < ((C - 1).choose k : ℝ) := by
          exact_mod_cast Nat.choose_pos (by omega : k ≤ C - 1)
        have h1p : 0 < 1 + (C - 1 : ℝ)⁻¹ := by linarith
        dsimp only [c₀]
        positivity
      have hlin : ∀ t : ℕ, (a₀ - b₀) + (t : ℝ) * c₀ ≤ Δ t := fun t ↦ by
        induction t with
        | zero => simp [Δ, symGDParams]
        | succ n ih =>
          have hstep : Δ (n + 1) - Δ n =
              η * (1 + (C - 1 : ℝ)⁻¹) * ((C - 1).choose k : ℝ) * symWeight C k (Δ n) := by
            dsimp only [Δ, symGDParams]
            ring
          have hinc : c₀ ≤ Δ (n + 1) - Δ n := by
            rw [hstep]
            have hch : 0 ≤ ((C - 1).choose k : ℝ) := Nat.cast_nonneg _
            have h1p : 0 ≤ 1 + (C - 1 : ℝ)⁻¹ := by linarith
            have hfac : 0 ≤ η * (1 + (C - 1 : ℝ)⁻¹) * ((C - 1).choose k : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_left (hw_lb n) hfac
          push_cast
          linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((B - (a₀ - b₀)) / c₀)
      have hlt : B < (a₀ - b₀) + (N : ℝ) * c₀ := by
        have := (div_lt_iff₀ hc₀).mp hN
        linarith
      exact (hB N).not_ge (le_trans hlt.le (hlin N))
  have ha_tendsto : Tendsto (fun t ↦ (symGDParams C k η a₀ b₀ t).1) atTop atTop := by
    have hcoeff : 0 < ((C : ℝ) - 1) / (C : ℝ) := div_pos hCm1_pos hC_pos
    have hlin : (fun t ↦ (symGDParams C k η a₀ b₀ t).1) =
        fun t ↦ (((C : ℝ) - 1) / (C : ℝ)) * (Δ t - (a₀ - b₀)) + a₀ := by
      ext t
      have ha := (symGDParams_linear_relations hC hkC hη a₀ b₀ t).1
      linarith
    rw [hlin]
    exact ((hΔ_tendsto.atTop_add (tendsto_const_nhds (x := -(a₀ - b₀)))).const_mul_atTop
      hcoeff).atTop_add tendsto_const_nhds
  have hb_tendsto : Tendsto (fun t ↦ (symGDParams C k η a₀ b₀ t).2) atTop atBot := by
    have hcoeff : 0 < ((C : ℝ)⁻¹) := inv_pos.mpr hC_pos
    have hlin : (fun t ↦ (symGDParams C k η a₀ b₀ t).2) =
        fun t ↦ -(((C : ℝ)⁻¹) * (Δ t - (a₀ - b₀))) + b₀ := by
      ext t
      have hb := (symGDParams_linear_relations hC hkC hη a₀ b₀ t).2.1
      linarith
    rw [hlin]
    have hpos_top : Tendsto (fun t ↦ ((C : ℝ)⁻¹) * (Δ t - (a₀ - b₀))) atTop atTop :=
      (hΔ_tendsto.atTop_add (tendsto_const_nhds (x := -(a₀ - b₀)))).const_mul_atTop hcoeff
    exact (tendsto_neg_atTop_atBot.comp hpos_top).atBot_add tendsto_const_nhds
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have heq : (fun t ↦ euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k))
        (fun _ ↦ η) (symLogitEuclid C a₀ b₀) t) i i) =
        fun t ↦ (symGDParams C k η a₀ b₀ t).1 := by
      ext t
      rw [gdIter_symLogitEuclid_eq hC hkC η a₀ b₀ t, euclidToMatrix_apply, symLogitEuclid_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    rw [heq]
    exact ha_tendsto
  · have heq : (fun t ↦ euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k))
        (fun _ ↦ η) (symLogitEuclid C a₀ b₀) t) i j) =
        fun t ↦ (symGDParams C k η a₀ b₀ t).2 := by
      ext t
      rw [gdIter_symLogitEuclid_eq hC hkC η a₀ b₀ t, euclidToMatrix_apply, symLogitEuclid_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    rw [heq]
    exact hb_tendsto

/-- Proposition 3: for `2 ≤ C`, `k + 1 ≤ C`, and any fixed gradient
descent stepsize `η > 0`, there exists an initial point `F₀` whose fixed-stepsize gradient descent
sequence under `hardRiskEuclid C k` satisfies `F^{(t)}_{i,i} → +∞` and `F^{(t)}_{i,j} → -∞`
for all `i ≠ j`. -/
theorem exists_gdIter_okoMatrixHardRisk_tendsto {C k : ℕ} (hC : 2 ≤ C) (hkC : k + 1 ≤ C)
    {η : ℝ} (hη : 0 < η) :
    ∃ F₀ : EuclideanSpace ℝ (Fin C × Fin C),
      (∀ i : Fin C,
        Tendsto (fun t ↦
          euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k)) (fun _ ↦ η) F₀ t)
            i i) atTop atTop) ∧
      ∀ i j : Fin C, i ≠ j →
        Tendsto (fun t ↦
          euclidToMatrix (Optimization.gdIter (gradient (hardRiskEuclid C k)) (fun _ ↦ η) F₀ t)
            i j) atTop atBot :=
  ⟨symLogitEuclid C 0 0, gdIter_symLogit_divergence hC hkC hη 0 0⟩

end IntegralCurveDivergence

end Papers.arxiv_2307_02245
