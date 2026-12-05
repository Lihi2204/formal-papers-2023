/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03626.Convergence

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Randomized Progressive Training (RPT) and PT-Sketch

Formalizes Section 1.1 (deterministic Progressive Training, Algorithm 1) and Section 3
(block-decomposed formulation, PT-sketch operator `C` in Definition 1, Randomized Progressive
Training in Algorithm 2, and convergence guarantees instantiating Theorems 1–3) of Szlendak,
Gasanov, and Richtárik (2023), `arXiv:2306.03626v1`, together with a permutation-convention
counterexample and a non-degenerate unequal-block-dimension convergence witness.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_03626

/-! ### Block decomposition and deterministic Progressive Training (Algorithm 1) -/

section DeterministicPT

/-- Block-decomposed coordinate index type `Σ i : Fin B, Fin (d i)` (`example_paper.tex:147`). -/
abbrev BlockIndex (B : ℕ) (d : Fin B → ℕ) : Type := Σ i : Fin B, Fin (d i)

variable {B : ℕ} {d : Fin B → ℕ}

section Alg1

variable (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))

/-- Block-truncated gradient `G_b f(x)` retaining blocks `i ≤ b` (`example_paper.tex:150–152`). -/
def ptBlockGrad (b : Fin B) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    EuclideanSpace ℝ (BlockIndex B d) :=
  WithLp.toLp 2 fun idx : BlockIndex B d ↦ if idx.1 ≤ b then (g x).ofLp idx else 0

/-- Defining formula for `ptBlockGrad`. -/
theorem ptBlockGrad_def (b : Fin B) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    ptBlockGrad g b x = WithLp.toLp 2 fun idx : BlockIndex B d ↦
      if idx.1 ≤ b then (g x).ofLp idx else 0 := by unfold ptBlockGrad; rfl

/-- Coordinatewise evaluation of `ptBlockGrad`. -/
@[simp, grind =]
theorem ptBlockGrad_apply (b : Fin B) (x : EuclideanSpace ℝ (BlockIndex B d))
    (idx : BlockIndex B d) :
    (ptBlockGrad g b x).ofLp idx = if idx.1 ≤ b then (g x).ofLp idx else 0 := by
  unfold ptBlockGrad; rfl

/-- Single epoch `b` of deterministic Progressive Training (Algorithm 1, lines 3–5). -/
def ptEpochStep (γ : ℝ) (b : Fin B) (T : ℕ) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    EuclideanSpace ℝ (BlockIndex B d) :=
  (fun y ↦ y - γ • ptBlockGrad g b y)^[T] x

/-- Defining formula for `ptEpochStep`. -/
theorem ptEpochStep_def (γ : ℝ) (b : Fin B) (T : ℕ) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    ptEpochStep g γ b T x = (fun y ↦ y - γ • ptBlockGrad g b y)^[T] x := by
  unfold ptEpochStep; rfl

/-- Zero-step epoch identity `ptEpochStep g γ b 0 x = x`. -/
@[simp, grind =]
theorem ptEpochStep_zero (γ : ℝ) (b : Fin B) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    ptEpochStep g γ b 0 x = x := by unfold ptEpochStep; rfl

/-- Successor-step epoch recurrence for `ptEpochStep`. -/
@[simp, grind =]
theorem ptEpochStep_succ (γ : ℝ) (b : Fin B) (T : ℕ) (x : EuclideanSpace ℝ (BlockIndex B d)) :
    ptEpochStep g γ b (T + 1) x =
      ptEpochStep g γ b T x - γ • ptBlockGrad g b (ptEpochStep g γ b T x) := by
  unfold ptEpochStep; exact Function.iterate_succ_apply' (fun y ↦ y - γ • ptBlockGrad g b y) T x

/-- Deterministic Progressive Training (Algorithm 1). -/
def progressiveTraining (γ : Fin B → ℝ) (T : Fin B → ℕ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) :
    EuclideanSpace ℝ (BlockIndex B d) :=
  (List.finRange B).foldl (fun x b ↦ ptEpochStep g (γ b) b (T b) x) x₀

/-- Defining formula for `progressiveTraining`. -/
theorem progressiveTraining_def (γ : Fin B → ℝ) (T : Fin B → ℕ)
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) :
    progressiveTraining g γ T x₀ =
      (List.finRange B).foldl (fun x b ↦ ptEpochStep g (γ b) b (T b) x) x₀ := by
  unfold progressiveTraining; rfl

/-- Evaluation lemma for `progressiveTraining`. -/
@[simp, grind =]
theorem progressiveTraining_apply (γ : Fin B → ℝ) (T : Fin B → ℕ)
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) :
    progressiveTraining g γ T x₀ =
      (List.finRange B).foldl (fun x b ↦ ptEpochStep g (γ b) b (T b) x) x₀ := by
  unfold progressiveTraining; rfl

end Alg1

/-- `i`-th diagonal subblock `L_i` of size `d i × d i` (`example_paper.tex:325–326`). -/
def blockSubmatrix (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (i : Fin B) :
    Matrix (Fin (d i)) (Fin (d i)) ℝ := L.submatrix (fun j ↦ ⟨i, j⟩) (fun j ↦ ⟨i, j⟩)

/-- Defining formula for `blockSubmatrix`. -/
theorem blockSubmatrix_def (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (i : Fin B) :
    blockSubmatrix L i = L.submatrix (fun j ↦ ⟨i, j⟩) (fun j ↦ ⟨i, j⟩) := by
  unfold blockSubmatrix; rfl

/-- Entrywise evaluation of `blockSubmatrix`. -/
@[simp, grind =]
theorem blockSubmatrix_apply
    (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (i : Fin B) (j k : Fin (d i)) :
    blockSubmatrix L i j k = L ⟨i, j⟩ ⟨i, k⟩ := by unfold blockSubmatrix; rfl

/-- Block smoothness constant `L_i := λ_max(L_i)` (`example_paper.tex:326`). -/
def blockSmoothnessConst [∀ i, Nonempty (Fin (d i))]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef) (i : Fin B) : ℝ :=
  ((hL.submatrix (fun j : Fin (d i) ↦ ⟨i, j⟩)).isHermitian).maxEigenvalue

/-- Defining formula for `blockSmoothnessConst`. -/
theorem blockSmoothnessConst_def [∀ i, Nonempty (Fin (d i))]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef) (i : Fin B) :
    blockSmoothnessConst hL i =
      ((hL.submatrix (fun j : Fin (d i) ↦ ⟨i, j⟩)).isHermitian).maxEigenvalue := by
  unfold blockSmoothnessConst; rfl

private lemma posSemidef_maxEigenvalue_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) : 0 ≤ hM.isHermitian.maxEigenvalue := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact (hM.eigenvalues_nonneg i).trans (hM.isHermitian.eigenvalues_le_maxEigenvalue i)

/-- Nonnegativity of `blockSmoothnessConst hL i` for positive semidefinite `L`. -/
theorem blockSmoothnessConst_nonneg [∀ i, Nonempty (Fin (d i))]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef) (i : Fin B) :
    0 ≤ blockSmoothnessConst hL i :=
  posSemidef_maxEigenvalue_nonneg (hL.submatrix (fun j : Fin (d i) ↦ ⟨i, j⟩))

/-- Strict positivity of `blockSmoothnessConst hL.posSemidef i` for positive definite `L`. -/
theorem blockSmoothnessConst_pos_of_posDef [∀ i, Nonempty (Fin (d i))]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosDef) (i : Fin B) :
    0 < blockSmoothnessConst hL.posSemidef i := by
  rw [blockSmoothnessConst_def]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin (d i)))
  let v : Fin (d i) → ℝ := Pi.single j₀ 1
  let w : BlockIndex B d → ℝ := Pi.single ⟨i, j₀⟩ 1
  have hw_ne : w ≠ 0 := fun h ↦ by simpa [w] using congrFun h ⟨i, j₀⟩
  have hpos := hL.dotProduct_mulVec_pos hw_ne
  rw [star_trivial] at hpos
  have hquad : dotProduct v ((L.submatrix (fun j ↦ ⟨i, j⟩) (fun j ↦ ⟨i, j⟩)) *ᵥ v) =
      dotProduct w (L *ᵥ w) := by simp [v, w, dotProduct, mulVec, Pi.single_apply]
  have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct, Pi.single_apply]
  have hray := (hL.posSemidef.submatrix
    (fun j : Fin (d i) ↦ ⟨i, j⟩)).isHermitian.dotProduct_le_maxEigenvalue_mul v
  rw [hv_norm, mul_one] at hray; linarith

end DeterministicPT

/-! ### PT-sketch operator (Definition 1) and RPT (Algorithm 2) -/

section PTSketch

variable {B : ℕ} {d : Fin B → ℕ}

/-- Stage multiplier `ξ^i_j = 1 / p_j` for `j ≤ i` (`example_paper.tex:339–344`). -/
def ptStageWeight (p : Fin B → ℝ) (i j : Fin B) : ℝ := if j ≤ i then (p j)⁻¹ else 0

/-- Defining formula for `ptStageWeight`. -/
theorem ptStageWeight_def (p : Fin B → ℝ) (i j : Fin B) :
    ptStageWeight p i j = if j ≤ i then (p j)⁻¹ else 0 := by unfold ptStageWeight; rfl

/-- Evaluation lemma for `ptStageWeight`. -/
@[simp, grind =]
theorem ptStageWeight_apply (p : Fin B → ℝ) (i j : Fin B) :
    ptStageWeight p i j = if j ≤ i then (p j)⁻¹ else 0 := by unfold ptStageWeight; rfl

/-- Stage-`i` diagonal PT-sketch matrix `C_i` (`example_paper.tex:334–336`). -/
def ptSketchMatrix (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) (i : Fin B) :
    Matrix (BlockIndex B d) (BlockIndex B d) ℝ := diagonal fun idx ↦ ptStageWeight p i (σ idx.1)

/-- Defining formula for `ptSketchMatrix`. -/
theorem ptSketchMatrix_def (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) (i : Fin B) :
    ptSketchMatrix (d := d) p σ i = diagonal fun idx ↦ ptStageWeight p i (σ idx.1) := by
  unfold ptSketchMatrix; rfl

/-- Evaluation lemma for `ptSketchMatrix`. -/
@[simp, grind =]
theorem ptSketchMatrix_apply (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) (i : Fin B) :
    ptSketchMatrix (d := d) p σ i = diagonal fun idx ↦ ptStageWeight p i (σ idx.1) := by
  unfold ptSketchMatrix; rfl

/-- Stage probability `p_i - p_{i+1}` (with `p_B = 0`) (`example_paper.tex:333,345`). -/
def ptStageProb (p : Fin B → ℝ) (i : Fin B) : ℝ :=
  p i - if h : (i : ℕ) + 1 < B then p ⟨(i : ℕ) + 1, h⟩ else 0

/-- Defining formula for `ptStageProb`. -/
theorem ptStageProb_def (p : Fin B → ℝ) (i : Fin B) :
    ptStageProb p i = p i - if h : (i : ℕ) + 1 < B then p ⟨(i : ℕ) + 1, h⟩ else 0 := by
  unfold ptStageProb; rfl

private def pExt (p : Fin B → ℝ) (r : ℕ) : ℝ := if h : r < B then p ⟨r, h⟩ else 0

private lemma sum_Ico_pExt_sub (p : Fin B → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (pExt p r - pExt p (r + 1)) = pExt p a - pExt p b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih => rw [Finset.sum_Ico_succ_top hak, ih]; ring

/-- Tail sum identity `∑_{i ≥ k} (p_i - p_{i+1}) = p_k` for any `k : Fin B`. -/
theorem sum_ptStageProb_ge (p : Fin B → ℝ) (k : Fin B) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin B ↦ k ≤ i), ptStageProb p i = p k := by
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin B ↦ k ≤ i), ptStageProb p i =
      ∑ r ∈ Finset.Ico k.1 B, (pExt p r - pExt p (r + 1)) := by
    refine Finset.sum_nbij' (fun i : Fin B ↦ i.1) (fun r : ℕ ↦ if h : r < B then ⟨r, h⟩ else k)
      (fun i hi ↦ ?_) (fun r hr ↦ ?_) (fun i _ ↦ ?_) (fun r hr ↦ ?_) (fun i _ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hi
      exact Finset.mem_Ico.mpr ⟨hi, i.2⟩
    · obtain ⟨hkr, hrB⟩ := Finset.mem_Ico.mp hr
      simp only [hrB, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; exact hkr
    · simp [i.2]
    · obtain ⟨_, hrB⟩ := Finset.mem_Ico.mp hr; simp [hrB]
    · simp only [ptStageProb, pExt, i.2, ↓reduceDIte]
  rw [hbij, sum_Ico_pExt_sub p k.2.le]; simp [pExt, k.2]

/-- Total sum of stage probabilities equals `p 0` when `0 < B`. -/
theorem sum_ptStageProb (hB : 0 < B) (p : Fin B → ℝ) :
    ∑ i : Fin B, ptStageProb p i = p ⟨0, hB⟩ := by
  have hfilt : (Finset.univ : Finset (Fin B)) =
      Finset.univ.filter (fun i : Fin B ↦ ⟨0, hB⟩ ≤ i) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]; exact Nat.zero_le i.1
  rw [hfilt, sum_ptStageProb_ge]

/-- Nonnegativity of `ptStageProb p i` when `p` is antitone and positive. -/
theorem ptStageProb_nonneg {p : Fin B → ℝ} (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i)
    (i : Fin B) : 0 ≤ ptStageProb p i := by
  rw [ptStageProb_def]; split_ifs with h
  · exact sub_nonneg.2 (hp_anti (Fin.le_def.mpr (Nat.le_succ i.1)))
  · rw [sub_zero]; exact (hp_pos i).le

/-- Discrete probability distribution on stages `Fin B` (`example_paper.tex:345`). -/
def ptSketchMeasure (p : Fin B → ℝ) : Measure (Fin B) :=
  Measure.sum fun i : Fin B ↦ ENNReal.ofReal (ptStageProb p i) • Measure.dirac i

/-- Defining formula for `ptSketchMeasure`. -/
theorem ptSketchMeasure_def (p : Fin B → ℝ) :
    ptSketchMeasure p =
      Measure.sum fun i : Fin B ↦ ENNReal.ofReal (ptStageProb p i) • Measure.dirac i := by
  unfold ptSketchMeasure; rfl

/-- `ptSketchMeasure p` is a probability measure when `B > 0`, `p 0 = 1`, `p` is antitone,
and `p` is strictly positive. -/
theorem isProbabilityMeasure_ptSketchMeasure [Nonempty (Fin B)] {p : Fin B → ℝ}
    (hp₁ : ∀ h : 0 < B, p ⟨0, h⟩ = 1) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i) :
    IsProbabilityMeasure (ptSketchMeasure p) := by
  have hB : 0 < B := by simpa using Fintype.card_pos (α := Fin B)
  refine ⟨?_⟩
  rw [ptSketchMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one, tsum_fintype]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ptStageProb_nonneg hp_anti hp_pos i),
    sum_ptStageProb hB p, hp₁ hB, ENNReal.ofReal_one]

/-- Diagonal probability matrix `P = Diag((p_{σ(b)})_{d_b})` (`example_paper.tex:360`). -/
def ptProbMatrix (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    Matrix (BlockIndex B d) (BlockIndex B d) ℝ := diagonal fun idx ↦ p (σ idx.1)

/-- Defining formula for `ptProbMatrix`. -/
theorem ptProbMatrix_def (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ptProbMatrix (d := d) p σ = diagonal fun idx ↦ p (σ idx.1) := by unfold ptProbMatrix; rfl

/-- Evaluation lemma for `ptProbMatrix`. -/
@[simp, grind =]
theorem ptProbMatrix_apply (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ptProbMatrix (d := d) p σ = diagonal fun idx ↦ p (σ idx.1) := by unfold ptProbMatrix; rfl

/-- Inverse square-root probability matrix `P^{-1/2} = Diag((p_{σ(b)}^{-1/2})_{d_b})`. -/
def ptInvSqrtProbMatrix (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    Matrix (BlockIndex B d) (BlockIndex B d) ℝ := diagonal fun idx ↦ (Real.sqrt (p (σ idx.1)))⁻¹

/-- Defining formula for `ptInvSqrtProbMatrix`. -/
theorem ptInvSqrtProbMatrix_def (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ptInvSqrtProbMatrix (d := d) p σ = diagonal fun idx ↦ (Real.sqrt (p (σ idx.1)))⁻¹ := by
  unfold ptInvSqrtProbMatrix; rfl

/-- Evaluation lemma for `ptInvSqrtProbMatrix`. -/
@[simp, grind =]
theorem ptInvSqrtProbMatrix_apply (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ptInvSqrtProbMatrix (d := d) p σ = diagonal fun idx ↦ (Real.sqrt (p (σ idx.1)))⁻¹ := by
  unfold ptInvSqrtProbMatrix; rfl

/-- `P^{-1/2} L P^{-1/2}` is positive semidefinite for the PT-sketch probability matrix. -/
theorem ptInvSqrtProbMatrix_mul_posSemidef {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ}
    (hL : L.PosSemidef) (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    (ptInvSqrtProbMatrix (d := d) p σ * L * ptInvSqrtProbMatrix (d := d) p σ).PosSemidef := by
  have hstar : (ptInvSqrtProbMatrix (d := d) p σ)ᴴ = ptInvSqrtProbMatrix (d := d) p σ := by simp
  have h1 := hL.conjTranspose_mul_mul_same (ptInvSqrtProbMatrix (d := d) p σ)
  rwa [hstar] at h1

/-- Key smoothness quantity `L_P := λ_max(P^{-1/2} L P^{-1/2})` (`example_paper.tex:259,360`). -/
def ptKeySmoothnessConst [Nonempty (BlockIndex B d)]
    (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (hL : L.PosSemidef)
    (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) : ℝ :=
  ((ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ).isHermitian).maxEigenvalue

/-- Defining formula for `ptKeySmoothnessConst`. -/
theorem ptKeySmoothnessConst_def [Nonempty (BlockIndex B d)]
    (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (hL : L.PosSemidef)
    (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) :
    ptKeySmoothnessConst L hL p σ =
      ((ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ).isHermitian).maxEigenvalue := by
  unfold ptKeySmoothnessConst; rfl

/-- Nonnegativity of `ptKeySmoothnessConst L hL p σ` for positive semidefinite `L`. -/
theorem ptKeySmoothnessConst_nonneg [Nonempty (BlockIndex B d)]
    (L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ) (hL : L.PosSemidef)
    (p : Fin B → ℝ) (σ : Equiv.Perm (Fin B)) : 0 ≤ ptKeySmoothnessConst L hL p σ := by
  rw [ptKeySmoothnessConst_def]
  exact posSemidef_maxEigenvalue_nonneg (ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ)

section SketchAndAlg2

variable (p : Fin B → ℝ) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i) (σ : Equiv.Perm (Fin B))

/-- **PT-sketch operator** `C` (`\label{def:PTsketch}`, `example_paper.tex:332–346`). -/
def ptSketch : UnbiasedCoordSketch (BlockIndex B d) (Fin B) (ptSketchMeasure p) where
  activeSet i := Finset.univ.filter (fun idx : BlockIndex B d ↦ σ idx.1 ≤ i)
  prob idx := p (σ idx.1)
  prob_pos idx := hp_pos (σ idx.1)
  measurableSet_mem _ := (Set.toFinite _).measurableSet
  prob_eq_measureReal idx := by
    have hset : {i : Fin B | idx ∈ Finset.univ.filter (fun idx' : BlockIndex B d ↦ σ idx'.1 ≤ i)} =
        {i : Fin B | σ idx.1 ≤ i} := by ext i; simp
    have hmeas : MeasurableSet {i : Fin B | σ idx.1 ≤ i} := (Set.toFinite _).measurableSet
    rw [hset, Measure.real, ptSketchMeasure_def, Measure.sum_apply _ hmeas]
    simp only [smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator, Set.mem_ofPred_eq,
      Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, tsum_fintype]
    rw [← Finset.sum_filter,
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ ptStageProb_nonneg hp_anti hp_pos i),
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ ptStageProb_nonneg hp_anti hp_pos i),
      sum_ptStageProb_ge]

/-- Marginal inclusion probability of coordinate `idx` under `ptSketch` is `p (σ idx.1)`. -/
@[simp, grind =]
theorem ptSketch_prob (idx : BlockIndex B d) :
    (ptSketch (d := d) p hp_anti hp_pos σ).prob idx = p (σ idx.1) := by unfold ptSketch; rfl

/-- Stage-`i` matrix of `ptSketch` coincides with `ptSketchMatrix p σ i`. -/
@[simp, grind =]
theorem ptSketch_sketchMatrix (i : Fin B) :
    (ptSketch (d := d) p hp_anti hp_pos σ).sketchMatrix i = ptSketchMatrix p σ i := by
  rw [UnbiasedCoordSketch.sketchMatrix_def]; ext idx₁ idx₂
  by_cases h : idx₁ = idx₂
  · subst h; simp [ptSketch, ptSketchMatrix, ptStageWeight]
  · simp [ptSketchMatrix, h]

/-- `ptProbMatrix p σ` equals `diagonal (ptSketch ...).prob`. -/
theorem ptProbMatrix_eq_diagonal_prob :
    ptProbMatrix (d := d) p σ = diagonal (ptSketch (d := d) p hp_anti hp_pos σ).prob := by
  unfold ptProbMatrix ptSketch; rfl

/-- **Randomized Progressive Training (RPT)** iterates `(x^t)_{t = 0}^∞`. -/
def rptIterate (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (ω : ℕ → Fin B) :
    ℕ → EuclideanSpace ℝ (BlockIndex B d) :=
  skgdIterate (ptSketch p hp_anti hp_pos σ) g γ x₀ ω

/-- Bridge identity showing `rptIterate` is `skgdIterate` with `ptSketch`. -/
theorem rptIterate_eq_skgdIterate
    (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) :
    rptIterate p hp_anti hp_pos σ g γ x₀ =
      skgdIterate (ptSketch p hp_anti hp_pos σ) g γ x₀ := by unfold rptIterate; rfl

/-- Initial iterate `rptIterate ... ω 0 = x₀`. -/
@[simp, grind =]
theorem rptIterate_zero
    (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (ω : ℕ → Fin B) :
    rptIterate p hp_anti hp_pos σ g γ x₀ ω 0 = x₀ := skgdIterate_zero _ g γ x₀ ω

/-- Step recurrence `x^{t+1} = x^t - γ C_{ω(t)} ∇f(x^t)` for RPT (Algorithm 2, line 4). -/
@[simp, grind =]
theorem rptIterate_succ
    (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (ω : ℕ → Fin B) (t : ℕ) :
    rptIterate p hp_anti hp_pos σ g γ x₀ ω (t + 1) =
      rptIterate p hp_anti hp_pos σ g γ x₀ ω t -
        γ • WithLp.toLp 2 (ptSketchMatrix p σ (ω t) *ᵥ
          (g (rptIterate p hp_anti hp_pos σ g γ x₀ ω t)).ofLp) := by
  rw [rptIterate_eq_skgdIterate, skgdIterate_succ, ptSketch_sketchMatrix]

end SketchAndAlg2

/-- Bridge `keySmoothnessConst L hL (ptSketch ...) = ptKeySmoothnessConst L hL p σ`. -/
theorem ptSketch_keySmoothnessConst_eq [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef)
    (p : Fin B → ℝ) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i) (σ : Equiv.Perm (Fin B)) :
    keySmoothnessConst L hL (ptSketch (d := d) p hp_anti hp_pos σ) =
      ptKeySmoothnessConst L hL p σ := by
  rw [keySmoothnessConst_def, ptKeySmoothnessConst_def]
  have hinv : (ptSketch (d := d) p hp_anti hp_pos σ).invSqrtProbMatrix =
      ptInvSqrtProbMatrix (d := d) p σ := by
    rw [UnbiasedCoordSketch.invSqrtProbMatrix_apply, ptInvSqrtProbMatrix_def]; simp [ptSketch_prob]
  congr 1; rw [hinv]

end PTSketch

/-! ### RPT Convergence Theorems (instantiating Theorems 1–3, `example_paper.tex:360`) -/

section RPTConvergence

variable {B : ℕ} {d : Fin B → ℕ}

section AvgAndMin

variable (p : Fin B → ℝ) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i) (σ : Equiv.Perm (Fin B))
  (g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d))
  (γ : ℝ) (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (ω : ℕ → Fin B) (T : ℕ)

/-- Ergodic average iterate `x̄^T = (1 / (T + 1)) ∑_{t = 0}^T x^t` of RPT. -/
def rptErgodicAvg : EuclideanSpace ℝ (BlockIndex B d) :=
  skgdErgodicAvg (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T

/-- Defining formula for `rptErgodicAvg`. -/
theorem rptErgodicAvg_def :
    rptErgodicAvg p hp_anti hp_pos σ g γ x₀ ω T =
      skgdErgodicAvg (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T := by unfold rptErgodicAvg; rfl

/-- Evaluation lemma for `rptErgodicAvg`. -/
@[simp, grind =]
theorem rptErgodicAvg_apply :
    rptErgodicAvg p hp_anti hp_pos σ g γ x₀ ω T =
      skgdErgodicAvg (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T := by unfold rptErgodicAvg; rfl

/-- Best iterate `x̂^T = argmin_{t = 0, ..., T} ‖∇f(x^t)‖^2` of RPT. -/
def rptMinGradIterate : EuclideanSpace ℝ (BlockIndex B d) :=
  skgdMinGradIterate (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T

/-- Defining formula for `rptMinGradIterate`. -/
theorem rptMinGradIterate_def :
    rptMinGradIterate p hp_anti hp_pos σ g γ x₀ ω T =
      skgdMinGradIterate (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T := by
  unfold rptMinGradIterate; rfl

/-- Evaluation lemma for `rptMinGradIterate`. -/
@[simp, grind =]
theorem rptMinGradIterate_apply :
    rptMinGradIterate p hp_anti hp_pos σ g γ x₀ ω T =
      skgdMinGradIterate (ptSketch p hp_anti hp_pos σ) g γ x₀ ω T := by
  unfold rptMinGradIterate; rfl

end AvgAndMin

private lemma rpt_isProb [Nonempty (BlockIndex B d)] {p : Fin B → ℝ}
    (hp₁ : ∀ h : 0 < B, p ⟨0, h⟩ = 1) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i) :
    IsProbabilityMeasure (ptSketchMeasure p) := by
  have : Nonempty (Fin B) := ⟨(Classical.arbitrary (BlockIndex B d)).1⟩
  exact isProbabilityMeasure_ptSketchMeasure hp₁ hp_anti hp_pos

section ConvergenceRates

variable [Nonempty (BlockIndex B d)]
  (p : Fin B → ℝ) (hp₁ : ∀ h : 0 < B, p ⟨0, h⟩ = 1) (hp_anti : Antitone p)
  (hp_pos : ∀ i, 0 < p i) (σ : Equiv.Perm (Fin B))
  {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} {f : EuclideanSpace ℝ (BlockIndex B d) → ℝ}
  {g : EuclideanSpace ℝ (BlockIndex B d) → EuclideanSpace ℝ (BlockIndex B d)}
  (hf : IsMatrixSmooth L f g)

include hp₁

/-- **RPT Strongly Convex Convergence (Theorem 1, `example_paper.tex:360`)**. -/
theorem rpt_stronglyConvex {μ : ℝ} (hsc : IsStronglyConvexDiff μ f g)
    {xStar : EuclideanSpace ℝ (BlockIndex B d)} (hmin : IsGlobalMin f xStar)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / ptKeySmoothnessConst L hf.posSemidef p σ)
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (k : ℕ) :
    ∫ ω, ‖rptIterate p hp_anti hp_pos σ g γ x₀ ω k - xStar‖ ^ 2
        ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ (1 - γ * μ) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have := rpt_isProb (d := d) hp₁ hp_anti hp_pos
  rw [← ptSketch_keySmoothnessConst_eq hf.posSemidef p hp_anti hp_pos σ] at hγ
  exact thm_rcdStronglyConvex hf hsc hmin (ptSketch (d := d) p hp_anti hp_pos σ) hγ0 hγ x₀ k

/-- **RPT General Convex Convergence (Theorem 2, `example_paper.tex:360`)**. -/
theorem rpt_convex (hconv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (BlockIndex B d)} (hmin : IsGlobalMin f xStar)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / (2 * ptKeySmoothnessConst L hf.posSemidef p σ))
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (T : ℕ) :
    ∫ ω, (f (rptErgodicAvg p hp_anti hp_pos σ g γ x₀ ω T) - f xStar)
        ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ ‖x₀ - xStar‖ ^ 2 / (γ * ((T : ℝ) + 1)) := by
  have := rpt_isProb (d := d) hp₁ hp_anti hp_pos
  rw [← ptSketch_keySmoothnessConst_eq hf.posSemidef p hp_anti hp_pos σ] at hγ
  exact thm_rcdConvex hf hconv hmin (ptSketch (d := d) p hp_anti hp_pos σ) hγ0 hγ x₀ T

/-- **RPT Convex Iteration Complexity (Theorem 2, `example_paper.tex:360`)**. -/
theorem rpt_convex_complexity (hconv : ConvexOn ℝ Set.univ f)
    {xStar : EuclideanSpace ℝ (BlockIndex B d)} (hmin : IsGlobalMin f xStar)
    (hLP : 0 < ptKeySmoothnessConst L hf.posSemidef p σ)
    {γ : ℝ} (hγ : γ = 1 / (2 * ptKeySmoothnessConst L hf.posSemidef p σ))
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 2 * ptKeySmoothnessConst L hf.posSemidef p σ * ‖x₀ - xStar‖ ^ 2 / ε ≤
      (T : ℝ) + 1) :
    ∫ ω, (f (rptErgodicAvg p hp_anti hp_pos σ g γ x₀ ω T) - f xStar)
        ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ ε := by
  have := rpt_isProb (d := d) hp₁ hp_anti hp_pos
  have hbr := ptSketch_keySmoothnessConst_eq hf.posSemidef p hp_anti hp_pos σ
  rw [← hbr] at hLP hγ hT
  exact thm_rcdConvex_complexity hf hconv hmin (ptSketch (d := d) p hp_anti hp_pos σ)
    hLP hγ x₀ hε T hT

/-- **RPT Nonconvex Convergence (Theorem 3, `example_paper.tex:360`)**. -/
theorem rpt_nonconvex {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ : γ ≤ 1 / ptKeySmoothnessConst L hf.posSemidef p σ)
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) (T : ℕ) :
    ∫ ω, ‖g (rptMinGradIterate p hp_anti hp_pos σ g γ x₀ ω T)‖ ^ 2
        ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ 2 * (f x₀ - fStar) / (γ * ((T : ℝ) + 1)) := by
  have := rpt_isProb (d := d) hp₁ hp_anti hp_pos
  rw [← ptSketch_keySmoothnessConst_eq hf.posSemidef p hp_anti hp_pos σ] at hγ
  exact thm_rcdNonconvex hf hlb (ptSketch (d := d) p hp_anti hp_pos σ) hγ0 hγ x₀ T

/-- **RPT Nonconvex Iteration Complexity (Theorem 3, `example_paper.tex:360`)**. -/
theorem rpt_nonconvex_complexity {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    (hLP : 0 < ptKeySmoothnessConst L hf.posSemidef p σ)
    {γ : ℝ} (hγ : γ = 1 / ptKeySmoothnessConst L hf.posSemidef p σ)
    (x₀ : EuclideanSpace ℝ (BlockIndex B d)) {ε : ℝ} (hε : 0 < ε) (T : ℕ)
    (hT : 2 * ptKeySmoothnessConst L hf.posSemidef p σ * (f x₀ - fStar) / ε ≤
      (T : ℝ) + 1) :
    ∫ ω, ‖g (rptMinGradIterate p hp_anti hp_pos σ g γ x₀ ω T)‖ ^ 2
        ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ ε := by
  have := rpt_isProb (d := d) hp₁ hp_anti hp_pos
  have hbr := ptSketch_keySmoothnessConst_eq hf.posSemidef p hp_anti hp_pos σ
  rw [← hbr] at hLP hγ hT
  exact thm_rcdNonconvex_complexity hf hlb (ptSketch (d := d) p hp_anti hp_pos σ)
    hLP hγ x₀ hε T hT

end ConvergenceRates

end RPTConvergence

/-! ### Permutation Convention Counterexample and Non-Degenerate Witness -/

section CounterexamplesAndWitnesses

private lemma maxEigenvalue_diagonal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (M : ℝ) (hM_le : ∀ i, w i ≤ M) (i₀ : ι) (hi₀ : w i₀ = M) :
    ((PosSemidef.diagonal (d := w) hw).isHermitian).maxEigenvalue = M := by
  have hA := (PosSemidef.diagonal (d := w) hw).isHermitian
  refine le_antisymm ?_ ?_
  · obtain ⟨r, hr⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : ι → ℝ := ⇑(hA.eigenvectorBasis r)
    have hu_norm : dotProduct u u = 1 := by
      have h1 := hA.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct u u = ‖hA.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [u, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have heval : hA.maxEigenvalue = dotProduct u (diagonal w *ᵥ u) := by
      rw [← hr, hA.mulVec_eigenvectorBasis r, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
    rw [heval]
    calc dotProduct u (diagonal w *ᵥ u)
        = ∑ i : ι, w i * (u i) ^ 2 := by
          simp only [dotProduct, mulVec_diagonal]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ ∑ i : ι, M * (u i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hM_le i) (sq_nonneg _)
      _ = M := by rw [← Finset.mul_sum]; simpa [dotProduct, sq] using congrArg (M * ·) hu_norm
  · set v : ι → ℝ := Pi.single i₀ 1
    have hv_norm : dotProduct v v = 1 := by simp [v, dotProduct, Pi.single_apply]
    have hq := hA.dotProduct_le_maxEigenvalue_mul v
    rw [hv_norm, mul_one] at hq
    have hquad : dotProduct v (diagonal w *ᵥ v) = M := by
      simp [v, dotProduct, mulVec_diagonal, Pi.single_apply, hi₀]
    linarith

private lemma ptKeySmoothnessConst_diagonal {B : ℕ} {d : Fin B → ℕ} [Nonempty (BlockIndex B d)]
    {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ} (hL : L.PosSemidef) (L_blk : Fin B → ℝ)
    (hL_eq : L = diagonal fun idx : BlockIndex B d ↦ L_blk idx.1)
    {p : Fin B → ℝ} (hp_pos : ∀ i, 0 < p i) (σ : Equiv.Perm (Fin B))
    (M : ℝ) (hM_le : ∀ b : Fin B, L_blk b / p (σ b) ≤ M)
    (b₀ : Fin B) (j₀ : Fin (d b₀)) (hb₀ : L_blk b₀ / p (σ b₀) = M) :
    ptKeySmoothnessConst L hL p σ = M := by
  subst hL_eq; rw [ptKeySmoothnessConst_def]
  let w : BlockIndex B d → ℝ := fun idx ↦ L_blk idx.1 / p (σ idx.1)
  have hw_nn : ∀ idx, 0 ≤ w idx := fun idx ↦ div_nonneg (by
    simpa [dotProduct, mulVec, Pi.single_apply] using hL.dotProduct_mulVec_nonneg (Pi.single idx 1))
    (hp_pos _).le
  have hmat : ptInvSqrtProbMatrix (d := d) p σ *
      (diagonal fun idx : BlockIndex B d ↦ L_blk idx.1) *
      ptInvSqrtProbMatrix (d := d) p σ = diagonal w := by
    ext idx₁ idx₂
    by_cases h : idx₁ = idx₂
    · subst h; simp only [ptInvSqrtProbMatrix_apply, mul_diagonal, diagonal_apply_eq, w]
      rw [mul_comm _ (L_blk idx₁.1), mul_assoc, ← mul_inv,
        Real.mul_self_sqrt (hp_pos _).le, div_eq_mul_inv]
    · simp [ptInvSqrtProbMatrix_apply, h]
  have hcong : ((ptInvSqrtProbMatrix_mul_posSemidef (d := d) hL p σ).isHermitian).maxEigenvalue =
      ((PosSemidef.diagonal (d := w) hw_nn).isHermitian).maxEigenvalue := by congr 1
  rw [hcong]; exact maxEigenvalue_diagonal_eq hw_nn M (fun idx ↦ hM_le idx.1) ⟨b₀, j₀⟩ hb₀

private lemma blockSmoothnessConst_diagonal {B : ℕ} {d : Fin B → ℕ}
    [∀ i, Nonempty (Fin (d i))] {L : Matrix (BlockIndex B d) (BlockIndex B d) ℝ}
    (hL : L.PosSemidef) (L_blk : Fin B → ℝ)
    (hL_eq : L = diagonal fun idx : BlockIndex B d ↦ L_blk idx.1) (b : Fin B) :
    blockSmoothnessConst hL b = L_blk b := by
  subst hL_eq; rw [blockSmoothnessConst_def]
  obtain ⟨j₀⟩ := (inferInstance : Nonempty (Fin (d b)))
  let wb : Fin (d b) → ℝ := fun _ ↦ L_blk b
  have hwb_nn : ∀ j, 0 ≤ wb j := fun _ ↦ by
    simpa [wb, dotProduct, mulVec, Pi.single_apply] using
      hL.dotProduct_mulVec_nonneg (Pi.single ⟨b, j₀⟩ 1)
  have hsub : (diagonal fun idx : BlockIndex B d ↦ L_blk idx.1).submatrix
      (fun j : Fin (d b) ↦ ⟨b, j⟩) (fun j : Fin (d b) ↦ ⟨b, j⟩) = diagonal wb := by
    ext j k; by_cases h : j = k <;> simp [wb, h]
  have hcong : ((hL.submatrix (fun j : Fin (d b) ↦ ⟨b, j⟩)).isHermitian).maxEigenvalue =
      ((PosSemidef.diagonal (d := wb) hwb_nn).isHermitian).maxEigenvalue := by congr 1
  rw [hcong]; exact maxEigenvalue_diagonal_eq hwb_nn (L_blk b) (fun _ ↦ le_rfl) j₀ rfl

private lemma diagQuad_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (hw : ∀ i, 1 ≤ w i) :
    let L : Matrix ι ι ℝ := diagonal fun i ↦ 2 * w i
    let f : EuclideanSpace ℝ ι → ℝ := fun x ↦ ∑ i : ι, w i * (x.ofLp i) ^ 2
    let g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun x ↦ WithLp.toLp 2 fun i : ι ↦ (2 * w i) * x.ofLp i
    IsMatrixSmooth L f g ∧ IsStronglyConvexDiff 2 f g ∧ ConvexOn ℝ Set.univ f ∧
      IsGlobalMin f 0 ∧ IsLowerBounded f 0 := by
  intro L f g
  have hfderiv : ∀ x : EuclideanSpace ℝ ι, HasFDerivAt f (innerSL ℝ (g x)) x := by
    intro x
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ w i * (z.ofLp i) ^ 2)
          ((2 * w i * x.ofLp i) • (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) x := by
      intro i _
      have hp := (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt (x := x)
      refine (((hp.mul hp).const_mul (w i)).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ by simp [sq])).congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ ι ↦ ∑ i : ι, w i * (z.ofLp i) ^ 2)
        (∑ i ∈ (Finset.univ : Finset ι),
          (2 * w i * x.ofLp i) • (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ)) x :=
      (HasFDerivAt.sum hterm).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by simp)
    refine hsum.congr_fderiv ?_; ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      innerSL_apply_apply]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, star_trivial, g]
  have hquad : ∀ x y : EuclideanSpace ℝ ι,
      f x - f y - ⟪g y, x - y⟫ = ∑ i : ι, w i * (x.ofLp i - y.ofLp i) ^ 2 := by
    intro x y; rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [f, g, dotProduct, WithLp.ofLp_sub, Pi.sub_apply, star_trivial,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hf : IsMatrixSmooth L f g := by
    refine ⟨PosSemidef.diagonal (fun i ↦ by simp only [Pi.zero_apply]; linarith [hw i]),
      hfderiv, fun x y ↦ ?_⟩
    rw [hquad x y]
    simp only [L, dotProduct, mulVec_diagonal, WithLp.ofLp_sub, Pi.sub_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by linarith
  have hsc : IsStronglyConvexDiff 2 f g := by
    rw [isStronglyConvexDiff_iff]; refine ⟨by norm_num, hfderiv, fun x y ↦ ?_⟩
    rw [hquad x y, EuclideanSpace.norm_sq_eq]
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
      show (2 / 2 : ℝ) * ∑ i : ι, (x.ofLp i - y.ofLp i) ^ 2 =
        ∑ i : ι, 1 * (x.ofLp i - y.ofLp i) ^ 2 by simp]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  have hconv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [f, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwi : 0 ≤ w i := by linarith [hw i]
    have hq : (a * x.ofLp i + b * y.ofLp i) ^ 2 ≤ a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2 := by
      have hid : (a * x.ofLp i + b * y.ofLp i) ^ 2 + a * b * (x.ofLp i - y.ofLp i) ^ 2 =
          a * (x.ofLp i) ^ 2 + b * (y.ofLp i) ^ 2 := by
        rw [← one_mul (a * (x.ofLp i) ^ 2), ← one_mul (b * (y.ofLp i) ^ 2), ← hab]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (x.ofLp i - y.ofLp i)]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hmin : IsGlobalMin f 0 := by
    rw [isGlobalMin_iff]; intro x _; rw [show f 0 = 0 by simp [f]]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw i]) (sq_nonneg _)
  exact ⟨hf, hsc, hconv, hmin, by simpa [f] using hmin.isLowerBounded⟩

/-- **Permutation convention counterexample (`example_paper.tex:335,395–396,425,434–438`)**:
on `B = 3` blocks with `ptSketchMatrix` assigning rank `σ b` and marginal probability `p (σ b)`
to block `b`, taking the 3-cycle `σ : 0 ↦ 1 ↦ 2 ↦ 0` demonstrates why functional indexing of
`C_i` requires `σ.symm` (`σ⁻¹`) in cost, upper-bound, and schedule formulas. -/
theorem rpt_sigma_convention_counterexample :
    let d : Fin 3 → ℕ := fun _ ↦ 1
    let σ : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
    let c : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    let L_b : Fin 3 → ℝ := ![1, 9, 4]
    let p : Fin 3 → ℝ := ![1, 2 / 3, 1 / 3]
    let c' : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]
    let p' : Fin 3 → ℝ := ![1, 1 / 2, 1 / 10]
    let L_mat : Matrix (BlockIndex 3 d) (BlockIndex 3 d) ℝ :=
      diagonal fun idx ↦ if idx.1 = 0 then 1 else if idx.1 = 1 then 100 else 1
    let M : ℝ := Real.sqrt (L_b 1 / c 1)
    let σStar : Equiv.Perm (Fin 3) := σ.symm
    let pStar : Fin 3 → ℝ := fun i ↦ Real.sqrt (L_b (σStar.symm i) / c (σStar.symm i)) / M
    (σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0) ∧
    ((∑ i : Fin 3, ptStageProb p' i *
        ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ i), c' (σ.symm j)) =
      ∑ i : Fin 3, p' i * c' (σ.symm i)) ∧
    ((∑ i : Fin 3, p' i * c' (σ i)) ≠ (∑ i : Fin 3, p' i * c' (σ.symm i))) ∧
    (Real.sqrt (L_b (σ 1) / c (σ 1)) ≤ Real.sqrt (L_b (σ 0) / c (σ 0)) ∧
      Real.sqrt (L_b (σ 2) / c (σ 2)) ≤ Real.sqrt (L_b (σ 1) / c (σ 1)) ∧
      (∀ i : Fin 3, p i = Real.sqrt (L_b (σ i) / c (σ i)) / M) ∧
      (∑ b : Fin 3, Real.sqrt (L_b b * c b)) ^ 2 = 12 ∧
      (∑ i : Fin 3, L_b (σ.symm i) / p i) * (∑ i : Fin 3, p i * c (σ.symm i)) = 65 / 3 ∧
      (∑ b : Fin 3, Real.sqrt (L_b b * c b)) ^ 2 <
        (∑ i : Fin 3, L_b (σ.symm i) / p i) * (∑ i : Fin 3, p i * c (σ.symm i)) ∧
      (∀ i : Fin 3, pStar i = p i) ∧
      (∑ i : Fin 3, L_b (σStar.symm i) / pStar i) * (∑ i : Fin 3, pStar i * c (σStar.symm i)) =
        (∑ b : Fin 3, Real.sqrt (L_b b * c b)) ^ 2) ∧
    ∃ hL : L_mat.PosSemidef,
      ptKeySmoothnessConst L_mat hL p' σ * (∑ i : Fin 3, p' i * c' (σ.symm i)) = 525 ∧
      (∑ i : Fin 3, blockSmoothnessConst hL (σ i) / p' i) * (∑ i : Fin 3, p' i * c' (σ i)) =
        238 / 5 ∧
      (∑ i : Fin 3, blockSmoothnessConst hL (σ i) / p' i) * (∑ i : Fin 3, p' i * c' (σ i)) <
        ptKeySmoothnessConst L_mat hL p' σ * (∑ i : Fin 3, p' i * c' (σ.symm i)) := by
  intro d σ c L_b p c' p' L_mat M σStar pStar
  have hσ : σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := by decide
  have hσs : σ.symm 0 = 2 ∧ σ.symm 1 = 0 ∧ σ.symm 2 = 1 := by decide
  have hstage : (∑ i : Fin 3, ptStageProb p' i *
      ∑ j ∈ Finset.univ.filter (fun j : Fin 3 ↦ j ≤ i), c' (σ.symm j)) =
      ∑ i : Fin 3, p' i * c' (σ.symm i) := by
    simp only [Fin.sum_univ_three, Finset.sum_filter, ptStageProb_def, hσs.1, hσs.2.1, hσs.2.2]
    norm_num [p', c']
  have hcost_ne : (∑ i : Fin 3, p' i * c' (σ i)) ≠ (∑ i : Fin 3, p' i * c' (σ.symm i)) := by
    simp only [Fin.sum_univ_three, hσ.1, hσ.2.1, hσ.2.2, hσs.1, hσs.2.1, hσs.2.2]
    norm_num [p', c']
  have hr0 : Real.sqrt (L_b 0 / c 0) = Real.sqrt 3 := by
    rw [show L_b 0 / c 0 = 3 by norm_num [L_b, c]]
  have hr1 : Real.sqrt (L_b 1 / c 1) = 3 * Real.sqrt 3 := by
    rw [show L_b 1 / c 1 = 3 ^ 2 * 3 by norm_num [L_b, c],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hr2 : Real.sqrt (L_b 2 / c 2) = 2 * Real.sqrt 3 := by
    rw [show L_b 2 / c 2 = 2 ^ 2 * 3 by norm_num [L_b, c],
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hM : M = 3 * Real.sqrt 3 := hr1
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hs1 : Real.sqrt (L_b (σ 1) / c (σ 1)) ≤ Real.sqrt (L_b (σ 0) / c (σ 0)) := by
    rw [hσ.1, hσ.2.1, hr1, hr2]; linarith
  have hs2 : Real.sqrt (L_b (σ 2) / c (σ 2)) ≤ Real.sqrt (L_b (σ 1) / c (σ 1)) := by
    rw [hσ.2.1, hσ.2.2, hr2, hr0]; linarith
  have hp_eq : ∀ i : Fin 3, p i = Real.sqrt (L_b (σ i) / c (σ i)) / M := by
    intro i; fin_cases i
    · change p 0 = Real.sqrt (L_b (σ 0) / c (σ 0)) / M
      rw [hσ.1, hr1, hM, div_self (by positivity)]; norm_num [p]
    · change p 1 = Real.sqrt (L_b (σ 1) / c (σ 1)) / M
      rw [hσ.2.1, hr2, hM]; norm_num [p]; field_simp
    · change p 2 = Real.sqrt (L_b (σ 2) / c (σ 2)) / M
      rw [hσ.2.2, hr0, hM]; norm_num [p]; field_simp
  have hopt : (∑ b : Fin 3, Real.sqrt (L_b b * c b)) ^ 2 = 12 := by
    have h0 : Real.sqrt (L_b 0 * c 0) = Real.sqrt 3 / 3 := by
      rw [show L_b 0 * c 0 = 3 / 3 ^ 2 by norm_num [L_b, c],
        Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h1 : Real.sqrt (L_b 1 * c 1) = Real.sqrt 3 := by
      rw [show L_b 1 * c 1 = 3 by norm_num [L_b, c]]
    have h2 : Real.sqrt (L_b 2 * c 2) = 2 * Real.sqrt 3 / 3 := by
      rw [show L_b 2 * c 2 = 2 ^ 2 * 3 / 3 ^ 2 by norm_num [L_b, c], Real.sqrt_div (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [Fin.sum_univ_three, h0, h1, h2,
      show Real.sqrt 3 / 3 + Real.sqrt 3 + 2 * Real.sqrt 3 / 3 = 2 * Real.sqrt 3 by ring,
      mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hbad : (∑ i : Fin 3, L_b (σ.symm i) / p i) * (∑ i : Fin 3, p i * c (σ.symm i)) = 65 / 3 := by
    simp only [Fin.sum_univ_three, hσs.1, hσs.2.1, hσs.2.2]; norm_num [L_b, p, c]
  have hpS : ∀ i : Fin 3, pStar i = p i := fun i ↦ by
    have hss : σStar.symm i = σ i := rfl; simp only [pStar, hss, hp_eq i]
  have hgood : (∑ i : Fin 3, L_b (σStar.symm i) / pStar i) *
      (∑ i : Fin 3, pStar i * c (σStar.symm i)) = (∑ b : Fin 3, Real.sqrt (L_b b * c b)) ^ 2 := by
    rw [hopt]; simp only [Fin.sum_univ_three, hpS]
    change (L_b 1 / p 0 + L_b 2 / p 1 + L_b 0 / p 2) * (p 0 * c 1 + p 1 * c 2 + p 2 * c 0) = 12
    norm_num [L_b, p, c]
  have hL : L_mat.PosSemidef := PosSemidef.diagonal fun idx ↦ by fin_cases idx <;> norm_num [L_mat]
  let L_blk : Fin 3 → ℝ := fun b ↦ if b = 0 then 1 else if b = 1 then 100 else 1
  have hp'_pos : ∀ i : Fin 3, 0 < p' i := fun i ↦ by fin_cases i <;> norm_num [p']
  have hLP : ptKeySmoothnessConst L_mat hL p' σ = 1000 := by
    refine ptKeySmoothnessConst_diagonal hL L_blk rfl hp'_pos σ 1000 (fun b ↦ ?_) 1 ⟨0,
      by decide⟩ ?_
    · fin_cases b
      · change L_blk 0 / p' (σ 0) ≤ 1000; rw [hσ.1]; norm_num [L_blk, p']
      · change L_blk 1 / p' (σ 1) ≤ 1000; rw [hσ.2.1]; norm_num [L_blk, p']
      · change L_blk 2 / p' (σ 2) ≤ 1000; rw [hσ.2.2]; norm_num [L_blk, p']
    · rw [hσ.2.1]; norm_num [L_blk, p']
  have hblk : ∀ b : Fin 3, blockSmoothnessConst hL b = L_blk b :=
    fun b ↦ blockSmoothnessConst_diagonal hL L_blk rfl b
  have htc : ptKeySmoothnessConst L_mat hL p' σ * (∑ i : Fin 3, p' i * c' (σ.symm i)) = 525 := by
    rw [hLP]; simp only [Fin.sum_univ_three, hσs.1, hσs.2.1, hσs.2.2]; norm_num [p', c']
  have hbc : (∑ i : Fin 3, blockSmoothnessConst hL (σ i) / p' i) *
      (∑ i : Fin 3, p' i * c' (σ i)) = 238 / 5 := by
    simp only [Fin.sum_univ_three, hσ.1, hσ.2.1, hσ.2.2, hblk]; norm_num [L_blk, p', c']
  refine ⟨hσ, hstage, hcost_ne,
    ⟨hs1, hs2, hp_eq, hopt, hbad, by linarith, hpS, hgood⟩, ⟨hL, htc, hbc, by linarith⟩⟩

/-- **Non-degenerate unequal-block-dimension witness (`example_paper.tex:158–173,332–361`)**:
on `B = 2` with unequal block dimensions `d = ![1, 2]` (3D total space), `σ = Equiv.swap 0 1`,
`p = ![1, 1/2]`, `L = diag(2, 4, 4)`, and `f(x) = x₀² + 2(x₁² + x₂²)`, verifies Algorithm 1,
`ptKeySmoothnessConst`, and all three RPT convergence theorems. -/
theorem rpt_convergence_witness :
    let d : Fin 2 → ℕ := ![1, 2]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let p : Fin 2 → ℝ := ![1, 1 / 2]
    let L : Matrix (BlockIndex 2 d) (BlockIndex 2 d) ℝ :=
      diagonal fun idx ↦ if idx.1 = 0 then 2 else 4
    let f : EuclideanSpace ℝ (BlockIndex 2 d) → ℝ :=
      fun x ↦ ∑ idx : BlockIndex 2 d, (if idx.1 = 0 then (1 : ℝ) else 2) * (x.ofLp idx) ^ 2
    let g : EuclideanSpace ℝ (BlockIndex 2 d) → EuclideanSpace ℝ (BlockIndex 2 d) :=
      fun x ↦ WithLp.toLp 2 fun idx ↦ (if idx.1 = 0 then (2 : ℝ) else 4) * x.ofLp idx
    let γ : ℝ := 1 / 8
    let x₀ : EuclideanSpace ℝ (BlockIndex 2 d) := WithLp.toLp 2 fun _ ↦ 1
    ∃ (hp₁ : ∀ h : 0 < 2, p ⟨0, h⟩ = 1) (hp_anti : Antitone p) (hp_pos : ∀ i, 0 < p i)
      (_ : IsProbabilityMeasure (ptSketchMeasure p))
      (hf : IsMatrixSmooth L f g) (_ : ConvexOn ℝ Set.univ f)
      (_ : IsStronglyConvexDiff 2 f g) (_ : IsGlobalMin f 0)
      (_ : IsLowerBounded f 0),
      Fintype.card (BlockIndex 2 d) = 3 ∧
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨0, ⟨0, by decide⟩⟩ = 9 / 16 ∧
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨1, ⟨0, by decide⟩⟩ = 1 / 2 ∧
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨1, ⟨1, by decide⟩⟩ = 1 / 2 ∧
      @ptKeySmoothnessConst 2 d ⟨⟨0, ⟨0, by decide⟩⟩⟩ L hf.posSemidef p σ = 4 ∧
      @ptKeySmoothnessConst 2 d ⟨⟨0, ⟨0, by decide⟩⟩⟩ L hf.posSemidef p
        (Equiv.refl (Fin 2)) = 8 ∧
      (∀ k : ℕ, ∫ ω, ‖rptIterate p hp_anti hp_pos σ g γ x₀ ω k - 0‖ ^ 2
          ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ (1 - γ * 2) ^ k * ‖x₀ - 0‖ ^ 2) ∧
      (∀ T : ℕ, ∫ ω, (f (rptErgodicAvg p hp_anti hp_pos σ g γ x₀ ω T) - f 0)
          ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ ‖x₀ - 0‖ ^ 2 / (γ * ((T : ℝ) + 1))) ∧
      (∀ T : ℕ, ∫ ω, ‖g (rptMinGradIterate p hp_anti hp_pos σ g γ x₀ ω T)‖ ^ 2
          ∂skgdTrajectoryMeasure (ptSketchMeasure p) ≤ 2 * (f x₀ - 0) / (γ * ((T : ℝ) + 1))) := by
  intro d σ p L f g γ x₀
  have : Nonempty (BlockIndex 2 d) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
  have hp₁ : ∀ h : 0 < 2, p ⟨0, h⟩ = 1 := fun _ ↦ rfl
  have hp_anti : Antitone p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]; norm_num
  have hp_pos : ∀ i : Fin 2, 0 < p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hprob : IsProbabilityMeasure (ptSketchMeasure p) :=
    isProbabilityMeasure_ptSketchMeasure hp₁ hp_anti hp_pos
  obtain ⟨hf_w, hsc_w, hconv_w, hmin_w, hlb_w⟩ := diagQuad_props (ι := BlockIndex 2 d)
    (fun idx ↦ if idx.1 = 0 then 1 else 2) (fun idx ↦ by split_ifs <;> norm_num)
  have hL_eq : (diagonal fun idx : BlockIndex 2 d ↦ 2 * if idx.1 = 0 then (1 : ℝ) else 2) = L := by
    ext i j; by_cases h : i = j <;> simp [L, h]; split_ifs <;> norm_num
  have hg_eq : (fun x : EuclideanSpace ℝ (BlockIndex 2 d) ↦ WithLp.toLp 2 fun idx ↦
      (2 * if idx.1 = 0 then (1 : ℝ) else 2) * x.ofLp idx) = g := by
    ext x idx; simp [g]; split_ifs <;> norm_num
  rw [hL_eq, hg_eq] at hf_w
  rw [hg_eq] at hsc_w
  have hcard : Fintype.card (BlockIndex 2 d) = 3 := by decide
  have hpt :
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨0, ⟨0, by decide⟩⟩ = 9 / 16 ∧
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨1, ⟨0, by decide⟩⟩ = 1 / 2 ∧
      (progressiveTraining g (fun _ ↦ γ) (fun _ ↦ 1) x₀).ofLp ⟨1, ⟨1, by decide⟩⟩ = 1 / 2 := by
    have hlist : List.finRange 2 = [0, 1] := by decide
    simp only [progressiveTraining_apply, hlist, List.foldl_cons, List.foldl_nil,
      ptEpochStep_succ, ptEpochStep_zero]
    refine ⟨?_, ?_, ?_⟩ <;> simp [ptBlockGrad_apply, g, x₀, γ] <;> norm_num
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  let L_blk : Fin 2 → ℝ := fun b ↦ if b = 0 then 2 else 4
  have hLP_swap : ptKeySmoothnessConst L hf_w.posSemidef p σ = 4 := by
    refine ptKeySmoothnessConst_diagonal hf_w.posSemidef L_blk rfl hp_pos σ 4 (fun b ↦ ?_)
      1 ⟨0, by decide⟩ ?_
    · fin_cases b
      · change L_blk 0 / p (σ 0) ≤ 4; rw [hσ0]; norm_num [L_blk, p]
      · change L_blk 1 / p (σ 1) ≤ 4; rw [hσ1]; norm_num [L_blk, p]
    · rw [hσ1]; norm_num [L_blk, p]
  have hLP_id : ptKeySmoothnessConst L hf_w.posSemidef p (Equiv.refl (Fin 2)) = 8 := by
    refine ptKeySmoothnessConst_diagonal hf_w.posSemidef L_blk rfl hp_pos (Equiv.refl (Fin 2)) 8
      (fun b ↦ ?_) 1 ⟨0, by decide⟩ ?_
    · fin_cases b
      · change L_blk 0 / p ((Equiv.refl (Fin 2)) 0) ≤ 8; simp [L_blk, p]; norm_num
      · change L_blk 1 / p ((Equiv.refl (Fin 2)) 1) ≤ 8; simp [L_blk, p]; norm_num
    · simp [L_blk, p]; norm_num
  have hγ0 : (0 : ℝ) < γ := by norm_num
  have hγ_sc : γ ≤ 1 / ptKeySmoothnessConst L hf_w.posSemidef p σ := by rw [hLP_swap]; norm_num
  have hγ_cv : γ ≤ 1 / (2 * ptKeySmoothnessConst L hf_w.posSemidef p σ) := by
    rw [hLP_swap]; norm_num
  exact ⟨hp₁, hp_anti, hp_pos, hprob, hf_w, hconv_w, hsc_w, hmin_w, hlb_w,
    hcard, hpt.1, hpt.2.1, hpt.2.2, hLP_swap, hLP_id,
    fun k ↦ rpt_stronglyConvex p hp₁ hp_anti hp_pos σ hf_w hsc_w hmin_w hγ0 hγ_sc x₀ k,
    fun T ↦ rpt_convex p hp₁ hp_anti hp_pos σ hf_w hconv_w hmin_w hγ0 hγ_cv x₀ T,
    fun T ↦ by simpa [f] using rpt_nonconvex p hp₁ hp_anti hp_pos σ hf_w hlb_w hγ0 hγ_sc x₀ T⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2306_03626

end
