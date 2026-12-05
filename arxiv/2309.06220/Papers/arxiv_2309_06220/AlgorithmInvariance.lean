module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Find
public import Papers.arxiv_2309_06220.MainAlgorithm

import Mathlib.Tactic.Ring

/-!
# Iteration, Soundness, and Symmetries of Algorithm 2.4

Defines `MainAlgIter` and `MainAlgAccepts` for Algorithm 2.4 (`\label{main_alg}`), together with
monotonicity, soundness (`MainAlgAccepts 𝒪 π hπ H → IsMinimisable 𝒪 H`), `GL_4(𝒪)` covariance, and
`dualQuad` invariance, proved under standard Lean axioms from Tom Fisher and Mengzhen Liu,
*Minimisation of 2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 2, 3, and 5).

## Source correspondence

`main.tex` (`arXiv:2309.06220`):
- Section 2, Algorithm 2.4 (`\label{main_alg}`, lines 365–400).
- Section 3, Remark 3.3 and soundness (lines 487–500).
- Section 5, duality symmetry (lines 783–795). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Step 4/5 Selection, `MainAlgIter`, and Soundness -/

section MainAlgorithmCore

/-- Existence of a Step-4 candidate with `0 ≤ valQuad`. -/
def Step4HasNonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∃ P ∈ step4Candidates 𝒪 (K := K) π hπ H,
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)

/-- Definitional unfolding of `Step4HasNonneg`. -/
theorem step4HasNonneg_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step4HasNonneg 𝒪 (K := K) π hπ H ↔
      ∃ P ∈ step4Candidates 𝒪 (K := K) π hπ H,
        0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by rfl

/-- Existence of a Step-5 candidate with `0 ≤ valQuad`. -/
def Step5HasNonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  ∃ P ∈ step5Candidates 𝒪 (K := K) π hπ H,
    0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)

/-- Definitional unfolding of `Step5HasNonneg`. -/
theorem step5HasNonneg_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step5HasNonneg 𝒪 (K := K) π hπ H ↔
      ∃ P ∈ step5Candidates 𝒪 (K := K) π hπ H,
        0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by rfl

/-- Predicate expressing that `P ∈ step4Candidates` with `hP : 0 ≤ valQuad` minimizes the residue
rank of `liftIntegralAct 𝒪 H P hP` over all `0 ≤ valQuad` Step-4 candidates. -/
noncomputable def Step4MinRankP (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) : Prop :=
  P ∈ step4Candidates 𝒪 (K := K) π hπ H ∧
    ∀ Q ∈ step4Candidates 𝒪 (K := K) π hπ H,
      ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ))

/-- Definitional unfolding of `Step4MinRankP`. -/
theorem step4MinRankP_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    Step4MinRankP 𝒪 (K := K) π hπ H P hP ↔
      P ∈ step4Candidates 𝒪 (K := K) π hπ H ∧
        ∀ Q ∈ step4Candidates 𝒪 (K := K) π hπ H,
          ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
            rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
              rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ)) := by rfl

/-- Predicate expressing that `P ∈ step5Candidates` with `hP : 0 ≤ valQuad` minimizes the residue
rank of `liftIntegralAct 𝒪 H P hP` over all `0 ≤ valQuad` Step-5 candidates. -/
noncomputable def Step5MinRankP (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) : Prop :=
  P ∈ step5Candidates 𝒪 (K := K) π hπ H ∧
    ∀ Q ∈ step5Candidates 𝒪 (K := K) π hπ H,
      ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ))

/-- Definitional unfolding of `Step5MinRankP`. -/
theorem step5MinRankP_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    Step5MinRankP 𝒪 (K := K) π hπ H P hP ↔
      P ∈ step5Candidates 𝒪 (K := K) π hπ H ∧
        ∀ Q ∈ step5Candidates 𝒪 (K := K) π hπ H,
          ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
            rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
              rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ)) := by rfl

private theorem exists_minRankP_of_hasNonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (C : Set (Matrix.ProjGenLinGroup (Fin 4) K)) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (h : ∃ P ∈ C, 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    ∃ (P : Matrix.ProjGenLinGroup (Fin 4) K)
      (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)),
      P ∈ C ∧ ∀ Q ∈ C, ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ)) := by
  classical
  let R : ℕ → Prop := fun r ↦
    ∃ P ∈ C, ∃ hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P),
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) = r
  have hex : ∃ r, R r := by
    obtain ⟨P, hP, hn⟩ := h
    exact ⟨rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hn)), P, hP, hn, rfl⟩
  obtain ⟨P, hP, hn, hr⟩ := Nat.find_spec hex
  refine ⟨P, hn, hP, fun Q hQ hQn ↦ ?_⟩
  rw [hr]
  exact Nat.find_min' hex ⟨Q, hQ, hQn, rfl⟩

/-- Whenever `Step4HasNonneg` holds, a minimum-rank `P ∈ step4Candidates` exists. -/
theorem exists_step4MinRankP_of_step4HasNonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (h : Step4HasNonneg 𝒪 (K := K) π hπ H) :
    ∃ (P : Matrix.ProjGenLinGroup (Fin 4) K)
      (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)),
      Step4MinRankP 𝒪 (K := K) π hπ H P hP :=
  exists_minRankP_of_hasNonneg 𝒪 _ H h

/-- Whenever `Step5HasNonneg` holds, a minimum-rank `P ∈ step5Candidates` exists. -/
theorem exists_step5MinRankP_of_step5HasNonneg (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (h : Step5HasNonneg 𝒪 (K := K) π hπ H) :
    ∃ (P : Matrix.ProjGenLinGroup (Fin 4) K)
      (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)),
      Step5MinRankP 𝒪 (K := K) π hπ H P hP :=
  exists_minRankP_of_hasNonneg 𝒪 _ H h

/-- Steps 1–3 immediate acceptance of Algorithm 2.4. -/
def ImmediateAccepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  rankQuad (redQuad 𝒪 H) = 0 ∨ Step2Accepts 𝒪 (K := K) π hπ H ∨
    Step3Accepts 𝒪 (K := K) π hπ.ne_zero H

/-- Definitional unfolding of `ImmediateAccepts`. -/
theorem immediateAccepts_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    ImmediateAccepts 𝒪 (K := K) π hπ H ↔
      rankQuad (redQuad 𝒪 H) = 0 ∨ Step2Accepts 𝒪 (K := K) π hπ H ∨
        Step3Accepts 𝒪 (K := K) π hπ.ne_zero H := by rfl

/-- Acceptance predicate for Algorithm 2.4 (`\label{main_alg}`) with remaining Step-1 return
budget `fuel : ℕ`. At `fuel = 0` (Step 6 after the final return), only `rank Hbar = 0` (`v(H) > 0`)
returns `TRUE`. -/
noncomputable def MainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π) :
    ℕ → QuadraticForm 𝒪 (Fin 6 → 𝒪) → Prop
  | 0, H => rankQuad (redQuad 𝒪 H) = 0
  | n + 1, H =>
    ImmediateAccepts 𝒪 (K := K) π hπ H ∨
      (¬ ImmediateAccepts 𝒪 (K := K) π hπ H ∧
        @ite Prop (Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H) (Classical.propDecidable _)
          (∀ P hP, Step4MinRankP 𝒪 (K := K) π hπ.ne_zero H P hP →
            MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H P hP))
          (@ite Prop (Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H) (Classical.propDecidable _)
            (∀ P hP, Step5MinRankP 𝒪 (K := K) π hπ.ne_zero H P hP →
              MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H P hP))
            False))

/-- Reduction of `MainAlgIter` at `fuel = 0`. -/
@[simp] theorem mainAlgIter_zero (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgIter 𝒪 (K := K) π hπ 0 H ↔ rankQuad (redQuad 𝒪 H) = 0 := by
  rfl

/-- Reduction of `MainAlgIter` at `fuel = n + 1`. -/
theorem mainAlgIter_succ (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgIter 𝒪 (K := K) π hπ (n + 1) H ↔
      ImmediateAccepts 𝒪 (K := K) π hπ H ∨
        (¬ ImmediateAccepts 𝒪 (K := K) π hπ H ∧
          @ite Prop (Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H) (Classical.propDecidable _)
            (∀ P hP, Step4MinRankP 𝒪 (K := K) π hπ.ne_zero H P hP →
              MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H P hP))
            (@ite Prop (Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H) (Classical.propDecidable _)
              (∀ P hP, Step5MinRankP 𝒪 (K := K) π hπ.ne_zero H P hP →
                MainAlgIter 𝒪 (K := K) π hπ n (liftIntegralAct 𝒪 H P hP))
              False)) := by
  rfl

/-- Acceptance predicate for Algorithm 2.4 (`\label{main_alg}`), allowing at most `4` returns to
Step 1 (`MainAlgIter 𝒪 π hπ 4 H`). -/
noncomputable def MainAlgAccepts (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) : Prop :=
  MainAlgIter 𝒪 (K := K) π hπ 4 H

/-- Definitional unfolding of `MainAlgAccepts`. -/
theorem mainAlgAccepts_def (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgAccepts 𝒪 (K := K) π hπ H ↔ MainAlgIter 𝒪 (K := K) π hπ 4 H := by rfl

/-- Monotonicity of `MainAlgIter` in `fuel`. -/
theorem mainAlgIter_mono (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    {m n : ℕ} (hmn : m ≤ n) :
    ∀ H : QuadraticForm 𝒪 (Fin 6 → 𝒪),
      MainAlgIter 𝒪 (K := K) π hπ m H → MainAlgIter 𝒪 (K := K) π hπ n H := by
  have step (k : ℕ) : ∀ H : QuadraticForm 𝒪 (Fin 6 → 𝒪),
      MainAlgIter 𝒪 (K := K) π hπ k H → MainAlgIter 𝒪 (K := K) π hπ (k + 1) H := by
    induction k with
    | zero =>
        intro H h0
        rw [mainAlgIter_succ, immediateAccepts_def]
        rw [mainAlgIter_zero] at h0
        exact Or.inl (Or.inl h0)
    | succ k ih =>
        intro H hk
        rw [mainAlgIter_succ] at hk ⊢
        rcases hk with himm | ⟨hnimm, hrec⟩
        · exact Or.inl himm
        · refine Or.inr ⟨hnimm, ?_⟩
          by_cases h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H
          · simp only [h4, ↓reduceIte] at hrec ⊢
            exact fun P hP hmin ↦ ih _ (hrec P hP hmin)
          · simp only [h4, ↓reduceIte] at hrec ⊢
            by_cases h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H
            · simp only [h5, ↓reduceIte] at hrec ⊢
              exact fun P hP hmin ↦ ih _ (hrec P hP hmin)
            · simp only [h5, ↓reduceIte] at hrec ⊢
  induction hmn with
  | refl => intro _ h; exact h
  | step _ ih => intro H h; exact step _ H (ih H h)

/-- Any form with `0 < valQuad` (`rank Hbar = 0`) is accepted by `MainAlgIter` at every fuel. -/
theorem mainAlgIter_of_valQuad_pos (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hpos : 0 < valQuad 𝒪 (mapQuad (algebraMap 𝒪 K) H)) :
    MainAlgIter 𝒪 (K := K) π hπ n H :=
  mainAlgIter_mono 𝒪 π hπ (Nat.zero_le n) H
    ((mainAlgIter_zero 𝒪 π hπ H).mpr ((rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 H).mpr hpos))

/-- Soundness of `MainAlgIter`: acceptance implies `IsMinimisable`. -/
theorem mainAlgIter_sound (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π) :
    ∀ (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)),
      MainAlgIter 𝒪 (K := K) π hπ n H → IsMinimisable 𝒪 (K := K) H := by
  intro n
  induction n with
  | zero =>
      intro H h0
      rw [mainAlgIter_zero, rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K)] at h0
      exact (isMinimisable_def 𝒪 H).mpr ⟨1, by rw [quadPGLAct_one]; exact h0⟩
  | succ n ih =>
      intro H hn
      rw [mainAlgIter_succ, immediateAccepts_def] at hn
      rcases hn with (h1 | h2 | h3) | ⟨_, hrec⟩
      · rw [rankQuad_redQuad_eq_zero_iff_valQuad_pos 𝒪 (K := K)] at h1
        exact (isMinimisable_def 𝒪 H).mpr ⟨1, by rw [quadPGLAct_one]; exact h1⟩
      · rw [step2Accepts_def] at h2
        rcases h2 with ⟨_, U, W, hW⟩
        obtain ⟨⟨P, hP⟩, hpos⟩ := step2_toTrySet_valQuad_pos 𝒪 hπ hW
        refine (isMinimisable_def 𝒪 H).mpr
          ⟨Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U) * P, ?_⟩
        rw [← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]
        exact hpos P hP
      · rw [step3Accepts_def] at h3
        rcases h3 with ⟨_, W, _, P, _, hpos⟩
        exact (isMinimisable_def 𝒪 H).mpr ⟨P, hpos⟩
      · by_cases h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H
        · simp only [h4, ↓reduceIte] at hrec
          obtain ⟨P, hP, hmin⟩ := exists_step4MinRankP_of_step4HasNonneg 𝒪 π hπ.ne_zero H h4
          obtain ⟨Q, hQ⟩ := (isMinimisable_def 𝒪 _).mp (ih _ (hrec P hP hmin))
          refine (isMinimisable_def 𝒪 H).mpr ⟨P * Q, ?_⟩
          rwa [← quadPGLAct_mul, ← mapQuad_algebraMap_liftIntegralAct 𝒪 H P hP]
        · simp only [h4, ↓reduceIte] at hrec
          by_cases h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H
          · simp only [h5, ↓reduceIte] at hrec
            obtain ⟨P, hP, hmin⟩ := exists_step5MinRankP_of_step5HasNonneg 𝒪 π hπ.ne_zero H h5
            obtain ⟨Q, hQ⟩ := (isMinimisable_def 𝒪 _).mp (ih _ (hrec P hP hmin))
            refine (isMinimisable_def 𝒪 H).mpr ⟨P * Q, ?_⟩
            rwa [← quadPGLAct_mul, ← mapQuad_algebraMap_liftIntegralAct 𝒪 H P hP]
          · simp only [h5, ↓reduceIte] at hrec

/-- Soundness of Algorithm 2.4: `MainAlgAccepts 𝒪 π hπ H → IsMinimisable 𝒪 H`. -/
theorem mainAlgAccepts_sound (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hacc : MainAlgAccepts 𝒪 (K := K) π hπ H) :
    IsMinimisable 𝒪 (K := K) H :=
  mainAlgIter_sound 𝒪 π hπ 4 H hacc

end MainAlgorithmCore

/-! ### 2. `GL_4(𝒪)` Covariance -/

section GL4OCovariance

private theorem step3Accepts_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    Step3Accepts 𝒪 (K := K) π hπ (quadGLOAct H U) ↔ Step3Accepts 𝒪 (K := K) π hπ H := by
  let U_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
  let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
    Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
  rw [step3Accepts_def, step3Accepts_def, rankQuad_redQuad_quadGLOAct, step5Subspaces_quadGLOAct]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨W', ⟨W, hW, rfl⟩, P, hP, hpos⟩
    have hmem : P₀ * P ∈ toTrySet 𝒪 (K := K) π hπ W := by
      rw [toTrySet_comap 𝒪 π hπ W U]; exact ⟨P, hP, rfl⟩
    refine ⟨W, hW, P₀ * P, hmem, ?_⟩
    rwa [← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]
  · rintro ⟨W, hW, Q, hQ, hpos⟩
    rw [toTrySet_comap 𝒪 π hπ W U] at hQ
    obtain ⟨P, hP, rfl⟩ := hQ
    refine ⟨W.comap (wedge2 U_bar.1).mulVecLin, ⟨W, hW, rfl⟩, P, hP, ?_⟩
    rwa [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul]

/-- Covariance of `step4Candidates` under `quadGLOAct`. -/
theorem step4Candidates_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
    step4Candidates 𝒪 (K := K) π hπ (quadGLOAct H U) =
      (fun P ↦ P₀⁻¹ * P) '' step4Candidates 𝒪 (K := K) π hπ H := by
  intro P₀
  let k := IsLocalRing.ResidueField 𝒪
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (V : GL (Fin 4) 𝒪) :
      let PV : Matrix.ProjGenLinGroup (Fin 4) K :=
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) V)
      ∀ Q ∈ step4Candidates 𝒪 (K := K) π hπ H₀,
        PV⁻¹ * Q ∈ step4Candidates 𝒪 (K := K) π hπ (quadGLOAct H₀ V) := by
    intro PV Q hQ
    let V_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) V
    rw [step4Candidates_def, Set.mem_ofPred_eq] at hQ
    rcases hQ with ⟨hrk, ℓ, m, hℓ, hfac, hmem⟩
    rw [step4Candidates_def, Set.mem_ofPred_eq]
    refine ⟨by simpa only [rankQuad_redQuad_quadGLOAct] using hrk, ?_⟩
    let ℓ' : (Fin 6 → k) →ₗ[k] k :=
      ((V_bar.1.det : k)⁻¹ • ℓ).comp (wedge2 V_bar.1).mulVecLin
    let m' : (Fin 6 → k) →ₗ[k] k := m.comp (wedge2 V_bar.1).mulVecLin
    have hdet : (V_bar.1.det : k)⁻¹ ≠ 0 :=
      inv_ne_zero (Matrix.GeneralLinearGroup.det_ne_zero V_bar)
    have hℓ' : ℓ' ≠ 0 := fun h0 ↦ hℓ <| LinearMap.ext fun z ↦ by
      have hz := congrFun (congrArg DFunLike.coe h0) (wedge2 V_bar⁻¹.1 *ᵥ z)
      simp only [ℓ', LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        ← wedge2_mul, V_bar.mul_inv, wedge2_one, Matrix.one_mulVec, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.zero_apply, mul_eq_zero, hdet, false_or] at hz
      exact hz
    have hker : LinearMap.ker ℓ' = (LinearMap.ker ℓ).comap (wedge2 V_bar.1).mulVecLin := by
      ext z
      simp only [ℓ', LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply,
        LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, hdet, false_or, Submodule.mem_comap]
    have hortho : orthoG (LinearMap.ker ℓ') =
        (orthoG (LinearMap.ker ℓ)).comap
          (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) V).1).mulVecLin := by
      change orthoG (LinearMap.ker ℓ') = (orthoG (LinearMap.ker ℓ)).comap (wedge2 V_bar.1).mulVecLin
      rw [hker, comap_wedge2_eq_map_inv, orthoG_map_wedge2, ← comap_wedge2_eq_map_inv]
    refine ⟨ℓ', m', hℓ', fun z ↦ ?_, ?_⟩
    · rw [redQuad_quadGLOAct, quadGLOAct_def, smul_apply, smul_eq_mul, QuadraticMap.comp_apply,
        Matrix.mulVecLin_apply, hfac]
      simp only [ℓ', m', LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearMap.smul_apply,
        smul_eq_mul, Units.val_inv_eq_inv_val, Matrix.GeneralLinearGroup.val_det_apply]
      ring
    · rw [hortho]
      have hm := hmem
      rw [toTrySet_comap 𝒪 π hπ _ V] at hm
      obtain ⟨P, hP, hPQ⟩ := hm
      simpa [PV, ← hPQ] using hP
  ext P
  simp only [Set.mem_image]
  constructor
  · intro hP
    refine ⟨P₀ * P, ?_, by simp⟩
    have hback := himp (quadGLOAct H U) U⁻¹ P hP
    have hPU :
        (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U⁻¹))⁻¹ =
          P₀ := by
      simp [P₀, map_inv]
    rwa [quadGLOAct_mul, mul_inv_cancel, quadGLOAct_one, hPU] at hback
  · rintro ⟨Q, hQ, rfl⟩
    exact himp H U Q hQ

/-- Covariance of `step5Candidates` under `quadGLOAct`. -/
theorem step5Candidates_quadGLOAct (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
    step5Candidates 𝒪 (K := K) π hπ (quadGLOAct H U) =
      (fun P ↦ P₀⁻¹ * P) '' step5Candidates 𝒪 (K := K) π hπ H := by
  intro P₀
  ext P
  simp only [Set.mem_image, step5Candidates_def, Set.mem_ofPred_eq, rankQuad_redQuad_quadGLOAct,
    step5Subspaces_quadGLOAct]
  constructor
  · rintro ⟨hrk, W', ⟨W, hW, rfl⟩, hP⟩
    refine ⟨P₀ * P, ⟨hrk, W, hW, ?_⟩, by simp⟩
    rw [toTrySet_comap 𝒪 π hπ W U]; exact ⟨P, hP, rfl⟩
  · rintro ⟨Q, ⟨hrk, W, hW, hQ⟩, rfl⟩
    rw [toTrySet_comap 𝒪 π hπ W U] at hQ
    obtain ⟨P, hP, hPQ⟩ := hQ
    refine ⟨hrk, _, ⟨W, hW, rfl⟩, ?_⟩
    simpa [P₀, ← hPQ] using hP

private theorem hasNonneg_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪)
    (C₁ C₂ : Set (Matrix.ProjGenLinGroup (Fin 4) K))
    (hC : C₁ = (fun P ↦
      (Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U))⁻¹ * P) '' C₂) :
    (∃ P ∈ C₁, 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) P)) ↔
      (∃ P ∈ C₂, 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) := by
  rw [hC]; simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hval⟩
    refine ⟨Q, hQ, ?_⟩
    rwa [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, mul_inv_cancel_left] at hval
  · rintro ⟨Q, hQ, hval⟩
    refine ⟨_, ⟨Q, hQ, rfl⟩, ?_⟩
    rwa [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, mul_inv_cancel_left]

private theorem minRankP_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪)
    (C₁ C₂ : Set (Matrix.ProjGenLinGroup (Fin 4) K))
    (hC : C₁ = (fun P ↦
      (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U))⁻¹ * P) '' C₂)
    (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) P)) :
    let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
    (P ∈ C₁ ∧ ∀ Q ∈ C₁, ∀ hQ : 0 ≤
        valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) Q),
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (quadGLOAct H U) P hP)) ≤
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (quadGLOAct H U) Q hQ))) ↔
    (P₀ * P ∈ C₂ ∧ ∀ Q ∈ C₂, ∀ hQ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q),
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H (P₀ * P)
        (by rwa [← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]))) ≤
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H Q hQ))) := by
  intro P₀
  have hval (Q : Matrix.ProjGenLinGroup (Fin 4) K) :
      valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) Q) =
        valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (P₀ * Q)) := by
    rw [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul]
  have hP₀ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (P₀ * P)) := by
    rwa [← hval P]
  have hl : liftIntegralAct 𝒪 (quadGLOAct H U) P hP =
      liftIntegralAct 𝒪 H (P₀ * P) hP₀ := liftIntegralAct_quadGLOAct 𝒪 H U P hP hP₀
  rw [hC]; simp only [Set.mem_image, hl]
  refine and_congr
    ⟨by rintro ⟨Q, hQ, hPQ⟩; simpa [P₀, ← hPQ] using hQ,
      fun hmem ↦ ⟨P₀ * P, hmem, by simp [P₀]⟩⟩
    ⟨fun h Q hQ hQn ↦ by
      have hQ' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U))
          (P₀⁻¹ * Q)) := by
        rwa [hval, mul_inv_cancel_left]
      have h1 := h (P₀⁻¹ * Q) ⟨Q, hQ, by simp [P₀]⟩ hQ'
      have hlQ : liftIntegralAct 𝒪 (quadGLOAct H U) (P₀⁻¹ * Q) hQ' =
          liftIntegralAct 𝒪 H Q hQn := by
        rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct,
          mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul]
        simp [P₀]
      rwa [hlQ] at h1,
    fun h Q' hQ' hQ'n ↦ by
      rcases hQ' with ⟨Q, hQ, rfl⟩
      have hQn : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) Q) := by
        rwa [hval, mul_inv_cancel_left] at hQ'n
      have hlQ : liftIntegralAct 𝒪 (quadGLOAct H U) (P₀⁻¹ * Q) hQ'n =
          liftIntegralAct 𝒪 H Q hQn := by
        rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct,
          mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul]
        simp [P₀]
      rw [hlQ]
      exact h Q hQ hQn⟩

private theorem immediateAccepts_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    ImmediateAccepts 𝒪 (K := K) π hπ (quadGLOAct H U) ↔ ImmediateAccepts 𝒪 (K := K) π hπ H := by
  rw [immediateAccepts_def, immediateAccepts_def, rankQuad_redQuad_quadGLOAct,
    step2Accepts_quadGLOAct_iff, step3Accepts_quadGLOAct_iff]

/-- `GL_4(𝒪)` covariance of `MainAlgIter`. -/
theorem mainAlgIter_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) :
    ∀ (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪),
      MainAlgIter 𝒪 (K := K) π hπ n (quadGLOAct H U) ↔ MainAlgIter 𝒪 (K := K) π hπ n H := by
  intro n
  induction n with
  | zero =>
      intro H U; rw [mainAlgIter_zero, mainAlgIter_zero, rankQuad_redQuad_quadGLOAct]
  | succ n ih =>
      intro H U
      let P₀ : Matrix.ProjGenLinGroup (Fin 4) K :=
        Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U)
      have hval (P : Matrix.ProjGenLinGroup (Fin 4) K) :
          valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U)) P) =
            valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (P₀ * P)) := by
        rw [mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul]
      have h4has : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero (quadGLOAct H U) ↔
          Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step4HasNonneg_def, step4HasNonneg_def]
        exact hasNonneg_quadGLOAct_iff 𝒪 (K := K) H U _ _
          (step4Candidates_quadGLOAct 𝒪 π hπ.ne_zero H U)
      have h5has : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero (quadGLOAct H U) ↔
          Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step5HasNonneg_def, step5HasNonneg_def]
        exact hasNonneg_quadGLOAct_iff 𝒪 (K := K) H U _ _
          (step5Candidates_quadGLOAct 𝒪 π hπ.ne_zero H U)
      rw [mainAlgIter_succ, mainAlgIter_succ, immediateAccepts_quadGLOAct_iff]
      refine or_congr_right (and_congr_right fun _ ↦ ?_)
      rw [h4has, h5has]
      by_cases h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H
      · simp only [h4, ↓reduceIte]
        have hm := minRankP_quadGLOAct_iff 𝒪 (K := K) H U _ _
          (step4Candidates_quadGLOAct 𝒪 π hπ.ne_zero H U)
        constructor
        · intro h Q hQ hmin
          have hQn : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U))
              (P₀⁻¹ * Q)) := by
            rwa [hval, mul_inv_cancel_left]
          have hmQ := (step4MinRankP_def _ _ _ _ _ _).mp hmin
          have hP₀ := h (P₀⁻¹ * Q) hQn ((step4MinRankP_def _ _ _ _ _ _).mpr
            ((hm (P₀⁻¹ * Q) hQn).mpr ⟨by simpa [P₀] using hmQ.1, fun R hR hRn ↦ by
              have hlt : liftIntegralAct 𝒪 H
                  (Matrix.ProjGenLinGroup.mk
                    (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U) * (P₀⁻¹ * Q))
                  (by rw [← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]; exact hQn) =
                  liftIntegralAct 𝒪 H Q hQ := by
                rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct]
                simp [P₀]
              rw [hlt]
              exact hmQ.2 R hR hRn⟩))
          have hlQ : liftIntegralAct 𝒪 (quadGLOAct H U) (P₀⁻¹ * Q) hQn =
              liftIntegralAct 𝒪 H Q hQ := by
            rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct,
              mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, mul_inv_cancel_left]
          rwa [hlQ] at hP₀
        · intro h P hP hmin
          have hP₀ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (P₀ * P)) := by
            rwa [← hval P]
          rw [liftIntegralAct_quadGLOAct 𝒪 H U P hP hP₀]
          exact h (P₀ * P) hP₀ ((step4MinRankP_def _ _ _ _ _ _).mpr
            ((hm P hP).mp ((step4MinRankP_def _ _ _ _ _ _).mp hmin)))
      · simp only [h4, ↓reduceIte]
        by_cases h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H
        · simp only [h5, ↓reduceIte]
          have hm := minRankP_quadGLOAct_iff 𝒪 (K := K) H U _ _
            (step5Candidates_quadGLOAct 𝒪 π hπ.ne_zero H U)
          constructor
          · intro h Q hQ hmin
            have hQn : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (quadGLOAct H U))
                (P₀⁻¹ * Q)) := by
              rwa [hval, mul_inv_cancel_left]
            have hmQ := (step5MinRankP_def _ _ _ _ _ _).mp hmin
            have hP₀ := h (P₀⁻¹ * Q) hQn ((step5MinRankP_def _ _ _ _ _ _).mpr
              ((hm (P₀⁻¹ * Q) hQn).mpr ⟨by simpa [P₀] using hmQ.1, fun R hR hRn ↦ by
                have hlt : liftIntegralAct 𝒪 H
                    (Matrix.ProjGenLinGroup.mk
                      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U) * (P₀⁻¹ * Q))
                    (by rw [← quadPGLAct_mul, ← mapQuad_algebraMap_quadGLOAct]; exact hQn) =
                    liftIntegralAct 𝒪 H Q hQ := by
                  rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct]
                  simp [P₀]
                rw [hlt]
                exact hmQ.2 R hR hRn⟩))
            have hlQ : liftIntegralAct 𝒪 (quadGLOAct H U) (P₀⁻¹ * Q) hQn =
                liftIntegralAct 𝒪 H Q hQ := by
              rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct,
                mapQuad_algebraMap_quadGLOAct, quadPGLAct_mul, mul_inv_cancel_left]
            rwa [hlQ] at hP₀
          · intro h P hP hmin
            have hP₀ : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) (P₀ * P)) := by
              rwa [← hval P]
            rw [liftIntegralAct_quadGLOAct 𝒪 H U P hP hP₀]
            exact h (P₀ * P) hP₀ ((step5MinRankP_def _ _ _ _ _ _).mpr
              ((hm P hP).mp ((step5MinRankP_def _ _ _ _ _ _).mp hmin)))
        · simp only [h5, ↓reduceIte]

/-- `GL_4(𝒪)` covariance of `MainAlgAccepts`. -/
theorem mainAlgAccepts_quadGLOAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    MainAlgAccepts 𝒪 (K := K) π hπ (quadGLOAct H U) ↔ MainAlgAccepts 𝒪 (K := K) π hπ H :=
  mainAlgIter_quadGLOAct_iff 𝒪 π hπ 4 H U

end GL4OCovariance

/-! ### 3. Duality Invariance (`dualQuad`) -/

section DualityInvariance

private theorem step3Accepts_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    Step3Accepts 𝒪 (K := K) π hπ (dualQuad H) ↔ Step3Accepts 𝒪 (K := K) π hπ H := by
  rw [step3Accepts_def, step3Accepts_def, rankQuad_redQuad_dualQuad, step5Subspaces_dualQuad]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨W', ⟨W, hW, rfl⟩, hpos⟩
    exact ⟨W, hW, (exists_mem_toTrySet_valQuad_pos_dualQuad_iff 𝒪 π hπ H W).mp hpos⟩
  · rintro ⟨W, hW, hpos⟩
    exact ⟨_, ⟨W, hW, rfl⟩, (exists_mem_toTrySet_valQuad_pos_dualQuad_iff 𝒪 π hπ H W).mpr hpos⟩

private theorem orthoG_map_bG {k : Type*} [Field k] (W : Submodule k (Fin 6 → k)) :
    orthoG (W.map (bG k).mulVecLin) = (orthoG W).map (bG k).mulVecLin := by
  have hpol (u v : Fin 6 → k) :
      QuadraticMap.polar (kleinG k) (bG k *ᵥ u) (bG k *ᵥ v) =
        QuadraticMap.polar (kleinG k) u v := by
    have hcomp := kleinG_comp_bG k
    have hx (x : Fin 6 → k) : kleinG k (bG k *ᵥ x) = kleinG k x :=
      congrFun (congrArg DFunLike.coe hcomp) x
    simp only [QuadraticMap.polar, ← Matrix.mulVec_add, hx]
  ext z
  simp only [mem_orthoG_iff, Submodule.mem_map, Matrix.mulVecLin_apply]
  constructor
  · intro hz
    refine ⟨bG k *ᵥ z, fun w hw ↦ ?_, by simp [Matrix.mulVec_mulVec]⟩
    rw [← hpol, show bG k *ᵥ (bG k *ᵥ z) = z by simp [Matrix.mulVec_mulVec]]
    exact hz _ ⟨w, hw, rfl⟩
  · rintro ⟨z₀, hz₀, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hpol]; exact hz₀ w hw

private theorem exists_dual_step4_mem_of_mem (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {P : Matrix.ProjGenLinGroup (Fin 4) K} (hP : P ∈ step4Candidates 𝒪 (K := K) π hπ H) :
    ∃ P' ∈ step4Candidates 𝒪 (K := K) π hπ (dualQuad H), ∃ Q : GL (Fin 4) 𝒪,
      pglInvTranspose P = P' * Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  let k := IsLocalRing.ResidueField 𝒪
  rw [step4Candidates_def, Set.mem_ofPred_eq] at hP
  rcases hP with ⟨hrk, ℓ, m, hℓ, hfac, hmem⟩
  let ℓ' : (Fin 6 → k) →ₗ[k] k := ℓ.comp (bG k).mulVecLin
  let m' : (Fin 6 → k) →ₗ[k] k := m.comp (bG k).mulVecLin
  have hℓ' : ℓ' ≠ 0 := fun h0 ↦ hℓ <| LinearMap.ext fun z ↦ by
    have hz := congrFun (congrArg DFunLike.coe h0) (bG k *ᵥ z)
    simpa [ℓ', Matrix.mulVec_mulVec] using hz
  have hker : LinearMap.ker ℓ' = (LinearMap.ker ℓ).map (bG k).mulVecLin := by
    ext z
    simp only [ℓ', LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Submodule.mem_map]
    exact ⟨fun hz ↦ ⟨bG k *ᵥ z, hz, by simp [Matrix.mulVec_mulVec]⟩,
      by rintro ⟨w, hw, rfl⟩; simpa [Matrix.mulVec_mulVec] using hw⟩
  obtain ⟨P', hP', Q, hPQ⟩ := exists_dual_mem_toTrySet_of_mem 𝒪 π hπ hmem
  refine ⟨P', ?_, Q, hPQ⟩
  rw [step4Candidates_def, Set.mem_ofPred_eq]
  refine ⟨by simpa using hrk, ℓ', m', hℓ', fun z ↦ ?_, ?_⟩
  · rw [redQuad_dualQuad, dualQuad_apply, ← bG_mulVec]; exact hfac _
  · rwa [hker, orthoG_map_bG]

private theorem exists_dual_step5_mem_of_mem (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    {P : Matrix.ProjGenLinGroup (Fin 4) K} (hP : P ∈ step5Candidates 𝒪 (K := K) π hπ H) :
    ∃ P' ∈ step5Candidates 𝒪 (K := K) π hπ (dualQuad H), ∃ Q : GL (Fin 4) 𝒪,
      pglInvTranspose P = P' * Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q) := by
  rw [step5Candidates_def, Set.mem_ofPred_eq] at hP
  rcases hP with ⟨hrk, W, hW, hmem⟩
  obtain ⟨P', hP', Q, hPQ⟩ := exists_dual_mem_toTrySet_of_mem 𝒪 π hπ hmem
  refine ⟨P', ?_, Q, hPQ⟩
  rw [step5Candidates_def, Set.mem_ofPred_eq]
  refine ⟨by simpa using hrk, W.map (bG (IsLocalRing.ResidueField 𝒪)).mulVecLin, ?_, hP'⟩
  rw [step5Subspaces_dualQuad]; exact ⟨W, hW, rfl⟩

private theorem hasNonneg_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (C : QuadraticForm 𝒪 (Fin 6 → 𝒪) → Set (Matrix.ProjGenLinGroup (Fin 4) K))
    (hdual : ∀ H₀ {P}, P ∈ C H₀ → ∃ P' ∈ C (dualQuad H₀), ∃ Q : GL (Fin 4) 𝒪,
      pglInvTranspose P = P' * Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q))
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    (∃ P ∈ C (dualQuad H),
        0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) P)) ↔
      (∃ P ∈ C H, 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) := by
  have himp (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
      (∃ P ∈ C H₀, 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H₀) P)) →
        (∃ P ∈ C (dualQuad H₀),
          0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P)) := by
    rintro ⟨P, hP, hval⟩
    obtain ⟨P', hP', Q, hPQ⟩ := hdual H₀ hP
    refine ⟨P', hP', ?_⟩
    rwa [← valQuad_quadPGLAct_mul_glO 𝒪 (mapQuad (algebraMap 𝒪 K) (dualQuad H₀)) P' Q, ← hPQ,
      mapQuad_dualQuad, ← dualQuad_quadPGLAct, valQuad_dualQuad]
  exact ⟨fun h ↦ by simpa using himp (dualQuad H) h, himp H⟩

private theorem immediateAccepts_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    ImmediateAccepts 𝒪 (K := K) π hπ (dualQuad H) ↔ ImmediateAccepts 𝒪 (K := K) π hπ H := by
  rw [immediateAccepts_def, immediateAccepts_def, rankQuad_redQuad_dualQuad,
    step2Accepts_dualQuad_iff, step3Accepts_dualQuad_iff]

private theorem minRankP_dual_step (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (C : QuadraticForm 𝒪 (Fin 6 → 𝒪) → Set (Matrix.ProjGenLinGroup (Fin 4) K))
    (hdual : ∀ H₀ {P}, P ∈ C H₀ → ∃ P' ∈ C (dualQuad H₀), ∃ Q : GL (Fin 4) 𝒪,
      pglInvTranspose P =
        P' * Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) Q))
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) {P' : Matrix.ProjGenLinGroup (Fin 4) K}
    (hP' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) P'))
    (hP'mem : P' ∈ C (dualQuad H))
    (hmin' : ∀ Q' ∈ C (dualQuad H),
      ∀ hQ' : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) Q'),
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H) P' hP')) ≤
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H) Q' hQ'))) :
    ∃ (P : Matrix.ProjGenLinGroup (Fin 4) K)
      (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P))
      (Q : GL (Fin 4) 𝒪),
      P ∈ C H ∧
      liftIntegralAct 𝒪 (dualQuad H) P' hP' =
        quadGLOAct (dualQuad (liftIntegralAct 𝒪 H P hP)) (glInvTranspose Q) ∧
      (∀ R ∈ C H, ∀ hR : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) R),
        rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤
          rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H R hR))) := by
  obtain ⟨P, hPmem, Q, hPQ⟩ := hdual (dualQuad H) hP'mem
  rw [dualQuad_dualQuad] at hPmem
  have hP_nonneg : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P) := by
    have h1 := valQuad_quadPGLAct_mul_glO 𝒪 (mapQuad (algebraMap 𝒪 K) H) P Q
    rw [← hPQ, ← valQuad_dualQuad, dualQuad_quadPGLAct, pglInvTranspose_pglInvTranspose,
      ← mapQuad_dualQuad] at h1
    rwa [← h1]
  have hlft : liftIntegralAct 𝒪 (dualQuad H) P' hP' =
      quadGLOAct (dualQuad (liftIntegralAct 𝒪 H P hP_nonneg)) (glInvTranspose Q) := by
    rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_quadGLOAct, mapQuad_dualQuad,
      mapQuad_algebraMap_liftIntegralAct, map_glInvTranspose, ← pglInvTranspose_mk,
      ← dualQuad_quadPGLAct, quadPGLAct_mul, ← hPQ, dualQuad_quadPGLAct,
      pglInvTranspose_pglInvTranspose, ← mapQuad_dualQuad]
  refine ⟨P, hP_nonneg, Q, hPmem, hlft, fun R hR hRn ↦ ?_⟩
  obtain ⟨R', hR'mem, Q', hRQ'⟩ := hdual H hR
  have hinv : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H))
      (pglInvTranspose R)) := by
    rwa [mapQuad_dualQuad, ← dualQuad_quadPGLAct, valQuad_dualQuad]
  have hR'n : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) (dualQuad H)) R') := by
    rwa [← valQuad_quadPGLAct_mul_glO 𝒪 (mapQuad (algebraMap 𝒪 K) (dualQuad H)) R' Q', ← hRQ']
  have hlftR : liftIntegralAct 𝒪 (dualQuad H) (pglInvTranspose R) hinv =
      quadGLOAct (liftIntegralAct 𝒪 (dualQuad H) R' hR'n) Q' := by
    rw [← liftIntegralAct_mul_glO 𝒪 (dualQuad H) R' Q' hR'n (by rwa [← hRQ'])]
    apply (liftIntegralAct_eq_iff _ _ _ _ _).mpr
    rw [mapQuad_algebraMap_liftIntegralAct, hRQ']
  have hrk1 : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP_nonneg)) =
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H) P' hP')) := by
    rw [hlft, rankQuad_redQuad_quadGLOAct, rankQuad_redQuad_dualQuad]
  have hrk2 : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H R hRn)) =
      rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 (dualQuad H) R' hR'n)) := by
    rw [← rankQuad_redQuad_dualQuad 𝒪 (liftIntegralAct 𝒪 H R hRn),
      dualQuad_liftIntegralAct 𝒪 H R hRn hinv, hlftR, rankQuad_redQuad_quadGLOAct]
  rw [hrk1, hrk2]
  exact hmin' R' hR'mem hR'n

private theorem mainAlgIter_dualQuad_imp (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) :
    ∀ (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)),
      MainAlgIter 𝒪 (K := K) π hπ n H → MainAlgIter 𝒪 (K := K) π hπ n (dualQuad H) := by
  intro n
  induction n with
  | zero =>
      intro H h
      rw [mainAlgIter_zero] at h ⊢
      rwa [rankQuad_redQuad_dualQuad]
  | succ n ih =>
      intro H hn
      have h4has : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero (dualQuad H) ↔
          Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step4HasNonneg_def, step4HasNonneg_def]
        exact hasNonneg_dualQuad_iff 𝒪 (K := K) (step4Candidates 𝒪 π hπ.ne_zero)
          (fun H₀ _ hP ↦ exists_dual_step4_mem_of_mem 𝒪 π hπ.ne_zero H₀ hP) H
      have h5has : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero (dualQuad H) ↔
          Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
        rw [step5HasNonneg_def, step5HasNonneg_def]
        exact hasNonneg_dualQuad_iff 𝒪 (K := K) (step5Candidates 𝒪 π hπ.ne_zero)
          (fun H₀ _ hP ↦ exists_dual_step5_mem_of_mem 𝒪 π hπ.ne_zero H₀ hP) H
      rw [mainAlgIter_succ] at hn ⊢
      rcases hn with himm | ⟨hnimm, hrec⟩
      · exact Or.inl ((immediateAccepts_dualQuad_iff 𝒪 π hπ H).mpr himm)
      · refine Or.inr ⟨fun h ↦ hnimm ((immediateAccepts_dualQuad_iff 𝒪 π hπ H).mp h), ?_⟩
        rw [h4has, h5has]
        by_cases h4 : Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H
        · simp only [h4, ↓reduceIte] at hrec ⊢
          intro P' hP' hmin'
          rw [step4MinRankP_def] at hmin'
          obtain ⟨P, hP_nonneg, Q, hPmem, hlft, hmin⟩ := minRankP_dual_step 𝒪
            (step4Candidates 𝒪 π hπ.ne_zero)
            (fun H₀ _ hP ↦ exists_dual_step4_mem_of_mem 𝒪 π hπ.ne_zero H₀ hP)
            H hP' hmin'.1 hmin'.2
          rw [hlft, mainAlgIter_quadGLOAct_iff]
          exact ih _ (hrec P hP_nonneg ((step4MinRankP_def _ _ _ _ _ _).mpr ⟨hPmem, hmin⟩))
        · simp only [h4, ↓reduceIte] at hrec ⊢
          by_cases h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H
          · simp only [h5, ↓reduceIte] at hrec ⊢
            intro P' hP' hmin'
            rw [step5MinRankP_def] at hmin'
            obtain ⟨P, hP_nonneg, Q, hPmem, hlft, hmin⟩ := minRankP_dual_step 𝒪
              (step5Candidates 𝒪 π hπ.ne_zero)
              (fun H₀ _ hP ↦ exists_dual_step5_mem_of_mem 𝒪 π hπ.ne_zero H₀ hP)
              H hP' hmin'.1 hmin'.2
            rw [hlft, mainAlgIter_quadGLOAct_iff]
            exact ih _ (hrec P hP_nonneg ((step5MinRankP_def _ _ _ _ _ _).mpr ⟨hPmem, hmin⟩))
          · simp only [h5, ↓reduceIte] at hrec ⊢

/-- `dualQuad` invariance of `MainAlgIter`. -/
theorem mainAlgIter_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (n : ℕ) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgIter 𝒪 (K := K) π hπ n (dualQuad H) ↔ MainAlgIter 𝒪 (K := K) π hπ n H :=
  ⟨fun h ↦ by simpa using mainAlgIter_dualQuad_imp 𝒪 π hπ n (dualQuad H) h,
    mainAlgIter_dualQuad_imp 𝒪 π hπ n H⟩

/-- `dualQuad` invariance of `MainAlgAccepts`. -/
theorem mainAlgAccepts_dualQuad_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) :
    MainAlgAccepts 𝒪 (K := K) π hπ (dualQuad H) ↔ MainAlgAccepts 𝒪 (K := K) π hπ H :=
  mainAlgIter_dualQuad_iff 𝒪 π hπ 4 H

end DualityInvariance

end Papers.arxiv_2309_06220
