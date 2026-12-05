module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Capacity of the treelike
   sign perceptrons neural networks with one hidden layer – RDT based upper bounds",
   arXiv:2312.08244, https://arxiv.org/abs/2312.08244, DOI:
   https://doi.org/10.1109/tit.2026.3732615. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08244.Defs

import PaperLib.Probability.RandomMatrix.GordonMinimaxTail
import Mathlib.Topology.Instances.Matrix
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Borel Measurability, Label Symmetry, and Gordon Minimax Comparison

Borel measurability of treelike committee machine memorization events, invariance of Gaussian
memorization and failure probabilities under binary label flips, compactness of the dual multiplier
and weight index spaces, and the finite-scale Gordon minimax comparison between `randomDual` and
`randomPrimal`, all proved under standard Lean axioms.

## Main declarations

* `measurableSet_memorizesData`, `measurableSet_memorizesAllOnes`,
  `measureReal_memorizesData_eq_memorizesAllOnes`.
* `continuous_randomDual`, `measureReal_randomDual_gt_le_randomPrimal_pos_add`.
* Shared index-space helpers `FeasibleQ`, `UnitFrob`, `nonempty_feasibleQ`,
  `nonempty_sphericalWeights`, `nonempty_unitFrob`, `continuous_randomDualObj_unitFrob`,
  `bddBelow_randomDual_sup`, `ciInf_prod_of_bddBelow`, `sum_col_norm_sq_eq_frobeniusNorm_sq`.

## Source correspondence

* `nncapsph2lay.tex` (`arXiv:2312.08244v1`):
  `\label{sec:ubrdt}`, `\label{eq:ta15}`, `\label{eq:ta16}`, `\label{eq:ta17}`.
-/

public section

namespace Papers.arxiv_2312_08244

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix NNReal Topology

private def matrixToEuclidean (m k : ℕ) :
    Matrix (Fin m) (Fin k) ℝ ≃ₜ EuclideanSpace ℝ (Fin m × Fin k) where
  toFun M := WithLp.toLp 2 fun p ↦ M p.1 p.2
  invFun v := Matrix.of fun i j ↦ v.ofLp (i, j)
  left_inv M := by ext i j; rfl
  right_inv v := by ext ⟨i, j⟩; rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine continuous_matrix fun i j ↦ ?_
    exact (EuclideanSpace.proj (i, j)).continuous

@[local fun_prop]
private lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma probReal_compl_eq {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) :
    μ.real sᶜ = 1 - μ.real s := by
  rw [measureReal_compl hs]; simp [Measure.real]

/-! ### 1. Borel measurability of memorization events and binary-label invariance -/

private noncomputable def signCodeOfReal (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

private def signCodeVal : Fin 3 → ℝ
  | 0 => -1 | 1 => 0 | 2 => 1

private def signCodeCell : Fin 3 → ℝ → ℝ → Prop
  | 0, ε, u => u ≤ -ε | 1, _, u => u = 0 | 2, ε, u => ε ≤ u

private lemma signCodeVal_ofReal (x : ℝ) : signCodeVal (signCodeOfReal x) = Real.sign x := by
  dsimp [signCodeOfReal]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.sign_of_neg hx]; rfl
  · simp [signCodeVal]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx.le),
      ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne', Real.sign_of_pos hx]; rfl

private lemma isClosed_signCodeCell (s : Fin 3) (ε : ℝ) {α : Type*} [TopologicalSpace α]
    {f : α → ℝ} (hf : Continuous f) : IsClosed {x : α | signCodeCell s ε (f x)} := by
  fin_cases s
  · exact isClosed_le hf continuous_const
  · exact isClosed_eq hf continuous_const
  · exact isClosed_le continuous_const hf

private lemma sign_eq_of_signCodeCell {s : Fin 3} {ε u : ℝ} (hε : 0 < ε)
    (h : signCodeCell s ε u) : Real.sign u = signCodeVal s := by
  fin_cases s
  · exact Real.sign_of_neg (lt_of_le_of_lt h (neg_lt_zero.mpr hε))
  · rw [show u = 0 from h]; simp [signCodeVal]
  · exact Real.sign_of_pos (lt_of_lt_of_le hε h)

/-- For any architecture `(d, δ, m)` and target vector `y`, the set of input matrices memorized
by a spherical treelike committee machine is Borel measurable (`F_σ` via compact projection). -/
theorem measurableSet_memorizesData (d δ m : ℕ) (y : Fin m → ℝ) :
    MeasurableSet {X : Matrix (Fin m) (Fin (d * δ)) ℝ | MemorizesData d δ m X y} := by
  classical
  let K : (Fin m → Fin d → Fin 3) → ℕ →
      Set (Matrix (Fin m) (Fin (d * δ)) ℝ × SphericalTcmWeights d δ) :=
    fun S n ↦ {p | ∀ (k : Fin m) (j : Fin d),
      signCodeCell (S k j) (1 / ((n : ℝ) + 1)) ((tcmWeightMatrix p.2 *ᵥ p.1 k) j)}
  have hK_closed (S : Fin m → Fin d → Fin 3) (n : ℕ) : IsClosed (K S n) := by
    have heq : K S n = ⋂ (k : Fin m) (j : Fin d), {p |
        signCodeCell (S k j) (1 / ((n : ℝ) + 1))
          (∑ u : Fin δ, p.1 k (blockIndex j u) * (p.2 j).1 u)} := by
      ext p; simp only [K, Set.mem_ofPred_eq, Set.mem_iInter, tcmWeightMatrix_mulVec_apply]
    rw [heq]
    refine isClosed_iInter fun k ↦ isClosed_iInter fun j ↦ isClosed_signCodeCell _ _ ?_
    refine continuous_finset_sum_local Finset.univ fun u _ ↦ ?_
    have h1 : Continuous fun p : Matrix (Fin m) (Fin (d * δ)) ℝ × SphericalTcmWeights d δ ↦
        p.1 k (blockIndex j u) :=
      (Continuous.matrix_elem continuous_fst k (blockIndex j u))
    have h2 : Continuous fun p : Matrix (Fin m) (Fin (d * δ)) ℝ × SphericalTcmWeights d δ ↦
        (p.2 j).1.ofLp u :=
      ((continuous_apply u).comp (PiLp.continuous_ofLp 2 _)).comp
        (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))
    exact h1.mul h2
  let ValidS := {S : Fin m → Fin d → Fin 3 //
    ∀ k : Fin m, Real.sign (∑ j : Fin d, signCodeVal (S k j)) = y k}
  have hset : {X : Matrix (Fin m) (Fin (d * δ)) ℝ | MemorizesData d δ m X y} =
      ⋃ (S : ValidS) (n : ℕ), Prod.fst '' K S.1 n := by
    ext X
    simp only [Set.mem_ofPred_eq, memorizesData_iff, Set.mem_iUnion, Set.mem_image, Prod.exists,
      exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨z, hz⟩
      let S : Fin m → Fin d → Fin 3 := fun k j ↦ signCodeOfReal ((tcmWeightMatrix z *ᵥ X k) j)
      have hS : ∀ k : Fin m, Real.sign (∑ j : Fin d, signCodeVal (S k j)) = y k := fun k ↦ by
        simp_rw [S, signCodeVal_ofReal, ← committeeOutput_apply]; exact hz k
      let B : Finset (Fin m × Fin d) :=
        Finset.univ.filter fun q ↦ (tcmWeightMatrix z *ᵥ X q.1) q.2 ≠ 0
      obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ q ∈ B,
          1 / ((n : ℝ) + 1) ≤ |(tcmWeightMatrix z *ᵥ X q.1) q.2| := by
        by_cases hB : B.Nonempty
        · obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((Finset.lt_inf'_iff hB).mpr fun q hq ↦
            abs_pos.mpr (Finset.mem_filter.mp hq).2)
          exact ⟨n, fun q hq ↦ le_of_lt (hn.trans_le (Finset.inf'_le _ hq))⟩
        · exact ⟨0, fun q hq ↦ False.elim (hB ⟨q, hq⟩)⟩
      refine ⟨⟨S, hS⟩, n, z, fun k j ↦ ?_⟩
      dsimp only [S, signCodeOfReal]
      rcases lt_trichotomy ((tcmWeightMatrix z *ᵥ X k) j) 0 with hlt | heq | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; dsimp [signCodeCell]
        have hle := hn (k, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hlt⟩)
        rw [abs_of_neg hlt] at hle; linarith
      · rw [heq]; simp [signCodeCell]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le),
          ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
        dsimp [signCodeCell]
        have hle := hn (k, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hgt⟩)
        rwa [abs_of_pos hgt] at hle
    · rintro ⟨⟨S, hS⟩, n, z, hzn⟩
      exact ⟨z, fun k ↦ by
        rw [committeeOutput_apply, ← hS k]
        exact congr_arg Real.sign (Finset.sum_congr rfl fun j _ ↦
          sign_eq_of_signCodeCell (by positivity) (hzn k j))⟩
  rw [hset]
  have : OpensMeasurableSpace (Matrix (Fin m) (Fin (d * δ)) ℝ) := by
    change OpensMeasurableSpace (Fin m → Fin (d * δ) → ℝ)
    infer_instance
  exact MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun n ↦
    (isClosedMap_fst_of_compactSpace _ (hK_closed S.1 n)).measurableSet

/-- All-ones memorization `{X | MemorizesAllOnes d δ m X}` is Borel measurable. -/
theorem measurableSet_memorizesAllOnes (d δ m : ℕ) :
    MeasurableSet {X : Matrix (Fin m) (Fin (d * δ)) ℝ | MemorizesAllOnes d δ m X} := by
  have heq : {X : Matrix (Fin m) (Fin (d * δ)) ℝ | MemorizesAllOnes d δ m X} =
      {X | MemorizesData d δ m X (fun _ ↦ 1)} := Set.ext fun X ↦ memorizesAllOnes_def d δ m X
  rw [heq]; exact measurableSet_memorizesData d δ m (fun _ ↦ 1)

/-- Under standard Gaussian inputs, binary labels `y k ∈ {1, -1}` leave both the memorization
probability and the memorization failure probability invariant by left orthogonal symmetry. -/
theorem measureReal_memorizesData_eq_memorizesAllOnes {d δ m : ℕ} {y : Fin m → ℝ}
    (hy : ∀ k : Fin m, y k = 1 ∨ y k = -1) :
    (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | MemorizesData d δ m X y} =
      (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | MemorizesAllOnes d δ m X} ∧
    (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | ¬ MemorizesData d δ m X y} =
      (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | ¬ MemorizesAllOnes d δ m X} := by
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal y
  have hDT : Dᵀ = D := by
    ext i j; simp only [D, Matrix.transpose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hD : Dᵀ * D = 1 := by
    rw [hDT, Matrix.diagonal_mul_diagonal]; ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      rcases hy i with h | h <;> rw [h] <;> ring
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hmp := TauCeti.Probability.measurePreserving_mul_left_stdGaussianMatrix (n := d * δ) hD
  have hmul (X : Matrix (Fin m) (Fin (d * δ)) ℝ) :
      D * X = Matrix.of fun k c ↦ y k * X k c := by ext k c; simp [D, Matrix.diagonal_mul]
  have hpre : (fun X ↦ D * X) ⁻¹' {X | MemorizesAllOnes d δ m X} =
      {X | MemorizesData d δ m X y} :=
    Set.ext fun X ↦ by simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmul]; exact
      (memorizesData_iff_memorizesAllOnes_mul X hy).symm
  have hm1 := hmp.measureReal_preimage (measurableSet_memorizesAllOnes d δ m).nullMeasurableSet
  rw [hpre] at hm1
  refine ⟨hm1, ?_⟩
  have hset1 : {X : Matrix (Fin m) (Fin (d * δ)) ℝ | ¬ MemorizesData d δ m X y} =
      {X | MemorizesData d δ m X y}ᶜ := rfl
  have hset2 : {X : Matrix (Fin m) (Fin (d * δ)) ℝ | ¬ MemorizesAllOnes d δ m X} =
      {X | MemorizesAllOnes d δ m X}ᶜ := rfl
  have hc1 := probReal_compl_eq (TauCeti.Probability.stdGaussianMatrix m (d * δ))
    (measurableSet_memorizesData d δ m y)
  have hc2 := probReal_compl_eq (TauCeti.Probability.stdGaussianMatrix m (d * δ))
    (measurableSet_memorizesAllOnes d δ m)
  rw [hset1, hset2, hc1, hc2, hm1]

/-! ### 2. Index-space compactness and Gordon comparison (`randomDual` vs `randomPrimal`) -/

/-- Feasible pre-activation matrices `Q` satisfying `signDiscrepancy Q = 0`. -/
abbrev FeasibleQ (m d : ℕ) : Type :=
  {Q : Matrix (Fin m) (Fin d) ℝ // signDiscrepancy Q = 0}

/-- Unit-Frobenius-norm Lagrange multiplier matrices `Λ`. -/
abbrev UnitFrob (m d : ℕ) : Type :=
  {Λ : Matrix (Fin m) (Fin d) ℝ // frobeniusNorm Λ = 1}

/-- When `1 ≤ d`, the all-ones matrix lies in `FeasibleQ m d`. -/
lemma nonempty_feasibleQ (m : ℕ) {d : ℕ} (hd : 1 ≤ d) : Nonempty (FeasibleQ m d) := by
  refine ⟨⟨Matrix.of fun _ _ ↦ 1, signDiscrepancy_eq_zero_iff_sum_ge_one.mpr fun _ ↦ ?_⟩⟩
  simp only [Matrix.of_apply, Real.sign_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]; exact_mod_cast hd

/-- When `1 ≤ δ`, standard basis vectors witness nonemptiness of `SphericalTcmWeights d δ`. -/
lemma nonempty_sphericalWeights (d : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) :
    Nonempty (SphericalTcmWeights d δ) :=
  ⟨fun _ ↦ ⟨EuclideanSpace.single ⟨0, hδ⟩ 1, by simp⟩⟩

/-- When `1 ≤ m` and `1 ≤ d`, the single-entry matrix `E_{0,0}` witnesses `UnitFrob m d`. -/
lemma nonempty_unitFrob {m d : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d) :
    Nonempty (UnitFrob m d) := by
  let i₀ : Fin m := ⟨0, hm⟩; let j₀ : Fin d := ⟨0, hd⟩
  refine ⟨⟨Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0, ?_⟩⟩
  rw [frobeniusNorm_eq_sqrt, Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi]
  · simp

/-- `UnitFrob m d` is compact as the preimage of the Euclidean unit sphere. -/
instance instCompactSpaceUnitFrob (m d : ℕ) : CompactSpace (UnitFrob m d) := by
  have heq : {Λ : Matrix (Fin m) (Fin d) ℝ | frobeniusNorm Λ = 1} =
      (matrixToEuclidean m d) ⁻¹' Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Fin d)) 1 := by
    ext Λ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_sphere_zero_iff_norm, frobeniusNorm_def]
    rfl
  have hcomp : IsCompact {Λ : Matrix (Fin m) (Fin d) ℝ | frobeniusNorm Λ = 1} :=
    heq ▸ (matrixToEuclidean m d).isCompact_preimage.mpr (isCompact_sphere 0 1)
  exact isCompact_iff_compactSpace.mp hcomp

private instance instSecondCountableMatrix (m k : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin k) ℝ) :=
  (matrixToEuclidean m k).secondCountableTopology

private instance instSecondCountableFeasibleQ (m d : ℕ) :
    SecondCountableTopology (FeasibleQ m d) :=
  TopologicalSpace.Subtype.secondCountableTopology
    {Q : Matrix (Fin m) (Fin d) ℝ | signDiscrepancy Q = 0}

private instance instSecondCountableUnitFrob (m d : ℕ) :
    SecondCountableTopology (UnitFrob m d) :=
  TopologicalSpace.Subtype.secondCountableTopology
    {Λ : Matrix (Fin m) (Fin d) ℝ | frobeniusNorm Λ = 1}

private instance instSecondCountableSphericalTcmWeights (d δ : ℕ) :
    SecondCountableTopology (SphericalTcmWeights d δ) :=
  inferInstanceAs (SecondCountableTopology
    (Fin d → Metric.sphere (0 : EuclideanSpace ℝ (Fin δ)) 1))

private lemma neg_mem_unitFrob {m d : ℕ} (Λ : UnitFrob m d) : frobeniusNorm (-Λ.1) = 1 := by
  rw [frobeniusNorm_def]
  have heq : (WithLp.toLp 2 fun p : Fin m × Fin d ↦ (-Λ.1) p.1 p.2) =
      -(WithLp.toLp 2 fun p : Fin m × Fin d ↦ Λ.1 p.1 p.2) := by ext ⟨i, j⟩; rfl
  rw [heq, norm_neg, ← frobeniusNorm_def, Λ.2]

private lemma col_norm_le_frobeniusNorm {m d : ℕ} (Λ : Matrix (Fin m) (Fin d) ℝ) (j : Fin d) :
    ‖WithLp.toLp 2 fun i : Fin m ↦ Λ i j‖ ≤ frobeniusNorm Λ := by
  rw [← Real.sqrt_sq (norm_nonneg _), frobeniusNorm_eq_sqrt]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  have hterm : (∑ i : Fin m, ‖Λ i j‖ ^ 2) = ∑ i : Fin m, (Λ i j) ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [hterm]
  exact Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (Λ i j'))
    (Finset.mem_univ j)

/-- Sum of squared Euclidean column norms equals the squared Frobenius norm. -/
lemma sum_col_norm_sq_eq_frobeniusNorm_sq {m d : ℕ} (Λ : Matrix (Fin m) (Fin d) ℝ) :
    (∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ i j‖ ^ 2) = frobeniusNorm Λ ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]

/-- Continuity of the inner dual objective `Λ ↦ randomDualObj G H Q z Λ.1` on `UnitFrob m d`. -/
lemma continuous_randomDualObj_unitFrob {d δ m : ℕ}
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ)
    (Q : Matrix (Fin m) (Fin d) ℝ) (z : SphericalTcmWeights d δ) :
    Continuous fun Λ : UnitFrob m d ↦ randomDualObj G H Q z Λ.1 := by
  simp_rw [randomDualObj_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply]
  have hcont_entry (i : Fin m) (j : Fin d) : Continuous fun Λ : UnitFrob m d ↦ Λ.1 i j :=
    Continuous.matrix_elem continuous_subtype_val i j
  have htrG : Continuous fun Λ : UnitFrob m d ↦ ∑ j : Fin d, ∑ i : Fin m, Λ.1 i j * G i j :=
    continuous_finset_sum_local _ fun j _ ↦ continuous_finset_sum_local _ fun i _ ↦
      (hcont_entry i j).mul continuous_const
  have htrQ : Continuous fun Λ : UnitFrob m d ↦ ∑ j : Fin d, ∑ i : Fin m, Λ.1 i j * Q i j :=
    continuous_finset_sum_local _ fun j _ ↦ continuous_finset_sum_local _ fun i _ ↦
      (hcont_entry i j).mul continuous_const
  have hH : Continuous fun Λ : UnitFrob m d ↦
      ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * ∑ u : Fin δ, H u j * (z j).1 u :=
    continuous_finset_sum_local _ fun j _ ↦
      (continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i ↦ hcont_entry i j))).mul continuous_const
  exact (htrG.add hH).sub htrQ

/-- Curried `ciInf` over a product type when the range is bounded below. -/
lemma ciInf_prod_of_bddBelow {α β : Type*} [Nonempty α] [Nonempty β] {f : α × β → ℝ}
    (hbdd : BddBelow (Set.range f)) :
    (⨅ p : α × β, f p) = ⨅ (a : α) (b : β), f (a, b) := by
  obtain ⟨L, hL⟩ := hbdd
  have hbdd_b (a : α) : BddBelow (Set.range fun b : β ↦ f (a, b)) :=
    ⟨L, by rintro _ ⟨b, rfl⟩; exact hL ⟨(a, b), rfl⟩⟩
  have hbdd_a : BddBelow (Set.range fun a : α ↦ ⨅ b : β, f (a, b)) :=
    ⟨L, by rintro _ ⟨a, rfl⟩; exact le_ciInf fun b ↦ hL ⟨(a, b), rfl⟩⟩
  exact le_antisymm (le_ciInf fun a ↦ le_ciInf fun b ↦ ciInf_le ⟨L, hL⟩ (a, b))
    (le_ciInf fun ⟨a, b⟩ ↦ (ciInf_le hbdd_a a).trans (ciInf_le (hbdd_b a) b))

/-- Lower boundedness of the inner supremum `⨆ Λ, randomDualObj G H Q z Λ` over `(Q, z)`. -/
lemma bddBelow_randomDual_sup {d δ m : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
    BddBelow (Set.range fun p : FeasibleQ m d × SphericalTcmWeights d δ ↦
      ⨆ Λ : UnitFrob m d, randomDualObj G H p.1.1 p.2 Λ.1) := by
  obtain ⟨Λ₀⟩ := nonempty_unitFrob hm hd
  let Λneg : UnitFrob m d := ⟨-Λ₀.1, neg_mem_unitFrob Λ₀⟩
  refine ⟨-(∑ j : Fin d, ∑ u : Fin δ, |H u j|), ?_⟩
  rintro _ ⟨⟨Q, z⟩, rfl⟩
  have hbdd : BddAbove (Set.range fun Λ : UnitFrob m d ↦ randomDualObj G H Q.1 z Λ.1) :=
    (isCompact_range (continuous_randomDualObj_unitFrob G H Q.1 z)).bddAbove
  have h1 := le_ciSup hbdd Λ₀; have h2 := le_ciSup hbdd Λneg
  have hsum_eq : randomDualObj G H Q.1 z Λ₀.1 + randomDualObj G H Q.1 z Λneg.1 =
      2 * ∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ₀.1 i j‖ * ∑ u : Fin δ, H u j * (z j).1 u := by
    rw [randomDualObj_def, randomDualObj_def]
    have htrG : (Λneg.1ᵀ * G).trace = -(Λ₀.1ᵀ * G).trace := by
      simp [Λneg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]
    have htrQ : (Λneg.1ᵀ * Q.1).trace = -(Λ₀.1ᵀ * Q.1).trace := by
      simp [Λneg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]
    have hcol (j : Fin d) : ‖WithLp.toLp 2 fun i ↦ Λneg.1 i j‖ =
        ‖WithLp.toLp 2 fun i ↦ Λ₀.1 i j‖ := by
      rw [show (WithLp.toLp 2 fun i ↦ Λneg.1 i j) = -(WithLp.toLp 2 fun i ↦ Λ₀.1 i j) from rfl,
        norm_neg]
    simp_rw [htrG, htrQ, hcol]; ring
  have hlow : -(∑ j : Fin d, ∑ u : Fin δ, |H u j|) ≤
      ∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ₀.1 i j‖ * ∑ u : Fin δ, H u j * (z j).1 u := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le ?_
    rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      ((col_norm_le_frobeniusNorm Λ₀.1 j).trans_eq Λ₀.2)).trans ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    rw [abs_mul]
    have hzu : |(z j).1 u| ≤ 1 := by
      calc |(z j).1 u| = ‖(z j).1.ofLp u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖(z j).1‖ := PiLp.norm_apply_le (z j).1 u
        _ = 1 := mem_sphere_zero_iff_norm.mp (z j).2
    exact mul_le_of_le_one_right (abs_nonneg _) hzu
  linarith

private lemma real_iSup_empty {ι : Type*} [IsEmpty ι] (f : ι → ℝ) : (⨆ i, f i) = 0 := by
  rw [iSup, Set.range_eq_empty, Real.sSup_empty]

private lemma real_iInf_zero (ι : Type*) : (⨅ _ : ι, (0 : ℝ)) = 0 := by
  by_cases h : Nonempty ι
  · exact ciInf_const
  · rw [not_nonempty_iff] at h; rw [iInf, Set.range_eq_empty, Real.sInf_empty]

/-- When any of `d`, `δ`, or `m` vanishes, `randomDual d δ m G H = 0`. -/
lemma randomDual_eq_zero_of_degenerate {d δ m : ℕ}
    (h : d = 0 ∨ δ = 0 ∨ m = 0) (G : Matrix (Fin m) (Fin d) ℝ)
    (H : Matrix (Fin δ) (Fin d) ℝ) : randomDual d δ m G H = 0 := by
  rw [randomDual_def]
  rcases h with rfl | rfl | rfl
  · simp
  · simp
  · have : IsEmpty (UnitFrob 0 d) := ⟨fun Λ ↦ by
      have h0 : frobeniusNorm Λ.1 = 0 :=
        frobeniusNorm_eq_zero_iff.mpr (Matrix.ext fun i ↦ Fin.elim0 i)
      linarith [Λ.2]⟩
    simp_rw [real_iSup_empty, real_iInf_zero, mul_zero]

private def blockProdEquiv (d : ℕ) {δ : ℕ} (hδ : 1 ≤ δ) : Fin d × Fin δ ≃ Fin (d * δ) where
  toFun p := blockIndex p.1 p.2
  invFun c := (⟨c.1 / δ, Nat.div_lt_of_lt_mul (Nat.mul_comm d δ ▸ c.2)⟩,
    ⟨c.1 % δ, Nat.mod_lt _ hδ⟩)
  left_inv := fun ⟨j, u⟩ ↦ by
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · rw [mul_comm j.1 δ, Nat.mul_add_div hδ, Nat.div_eq_of_lt u.2, add_zero]
    · rw [mul_comm j.1 δ, Nat.mul_add_mod, Nat.mod_eq_of_lt u.2]
  right_inv c := Fin.ext (Nat.div_add_mod' c.1 δ)

/-- Finite-scale probabilistic minimax comparison via Gordon's Gaussian comparison theorem: for
`1 ≤ d`, `1 ≤ δ`, `1 ≤ m`, and any `t : ℝ`, the upper tail probability of `randomDual` is bounded
by the probability that `randomPrimal` is strictly positive plus the upper tail of a `d`-dimensional
standard Gaussian Euclidean norm divided by `√(d * δ)`. -/
theorem measureReal_randomDual_gt_le_randomPrimal_pos_add
    {d δ m : ℕ} (hd : 1 ≤ d) (hδ : 1 ≤ δ) (hm : 1 ≤ m) (t : ℝ) :
    ((TauCeti.Probability.stdGaussianMatrix m d).prod
        (TauCeti.Probability.stdGaussianMatrix δ d)).real
      {p | t < randomDual d δ m p.1 p.2} ≤
    (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real
      {X | 0 < randomPrimal d δ m X} +
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
      {g | t < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)} := by
  have : Nonempty (FeasibleQ m d) := nonempty_feasibleQ m hd
  have : Nonempty (SphericalTcmWeights d δ) := nonempty_sphericalWeights d hδ
  have : Nonempty (UnitFrob m d) := nonempty_unitFrob hm hd
  let I := FeasibleQ m d × SphericalTcmWeights d δ
  let J := UnitFrob m d
  let ι₁ := (Fin m × (Fin d × Fin δ)) ⊕ Fin d
  let ι₂ := (Fin m × Fin d) ⊕ (Fin δ × Fin d)
  let A : I → J → ι₁ → ℝ := fun p Λ a ↦ match a with
    | Sum.inl ⟨i, j, u⟩ => Λ.1 i j * (p.2 j).1 u
    | Sum.inr j => ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖
  let B : I → J → ι₂ → ℝ := fun p Λ b ↦ match b with
    | Sum.inl ⟨i, j⟩ => Λ.1 i j
    | Sum.inr ⟨u, j⟩ => ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * (p.2 j).1 u
  let c : I → J → ℝ := fun p Λ ↦ -(Λ.1ᵀ * p.1.1).trace
  have hA_cont (a : ι₁) : Continuous fun q : I × J ↦ A q.1 q.2 a := by
    cases a with
    | inl r =>
      rcases r with ⟨i, j, u⟩
      have h1 : Continuous fun q : I × J ↦ q.2.1 i j :=
        Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) i j
      have h2 : Continuous fun q : I × J ↦ (q.1.2 j).1.ofLp u :=
        ((continuous_apply u).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.comp ((continuous_apply j).comp
            (continuous_snd.comp continuous_fst)))
      exact h1.mul h2
    | inr j =>
      refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
      exact Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) i j
  have hB_cont (b : ι₂) : Continuous fun q : I × J ↦ B q.1 q.2 b := by
    cases b with
    | inl r =>
      rcases r with ⟨i, j⟩
      exact Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) i j
    | inr r =>
      rcases r with ⟨u, j⟩
      refine Continuous.mul ?_ ?_
      · refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
        exact Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) i j
      · exact ((continuous_apply u).comp (PiLp.continuous_ofLp 2 _)).comp
          (continuous_subtype_val.comp ((continuous_apply j).comp
            (continuous_snd.comp continuous_fst)))
  have hc_cont : Continuous fun q : I × J ↦ c q.1 q.2 := by
    simp_rw [c, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    refine Continuous.neg (continuous_finset_sum_local _ fun j _ ↦
      continuous_finset_sum_local _ fun i _ ↦ ?_)
    have h1 : Continuous fun q : I × J ↦ q.2.1 i j :=
      Continuous.matrix_elem (continuous_subtype_val.comp continuous_snd) i j
    have h2 : Continuous fun q : I × J ↦ q.1.1.1 i j :=
      Continuous.matrix_elem
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) i j
    exact h1.mul h2
  have hcov_diff_eq (p₁ p₂ : I) (Λ₁ Λ₂ : J) :
      (∑ a : ι₁, A p₁ Λ₁ a * A p₂ Λ₂ a) - (∑ b : ι₂, B p₁ Λ₁ b * B p₂ Λ₂ b) =
        ∑ j : Fin d,
          (‖WithLp.toLp 2 fun i : Fin m ↦ Λ₁.1 i j‖ *
              ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₂.1 i j‖ -
            ∑ i : Fin m, Λ₁.1 i j * Λ₂.1 i j) *
          (1 - ∑ u : Fin δ, (p₁.2 j).1 u * (p₂.2 j).1 u) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hA1 : (∑ q : Fin m × (Fin d × Fin δ), A p₁ Λ₁ (.inl q) * A p₂ Λ₂ (.inl q)) =
        ∑ j : Fin d, (∑ i : Fin m, Λ₁.1 i j * Λ₂.1 i j) *
          (∑ u : Fin δ, (p₁.2 j).1 u * (p₂.2 j).1 u) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp [A]; ring
    have hB1 : (∑ q : Fin m × Fin d, B p₁ Λ₁ (.inl q) * B p₂ Λ₂ (.inl q)) =
        ∑ j : Fin d, ∑ i : Fin m, Λ₁.1 i j * Λ₂.1 i j := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hB2 : (∑ q : Fin δ × Fin d, B p₁ Λ₁ (.inr q) * B p₂ Λ₂ (.inr q)) =
        ∑ j : Fin d, (‖WithLp.toLp 2 fun i : Fin m ↦ Λ₁.1 i j‖ *
            ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₂.1 i j‖) *
          ∑ u : Fin δ, (p₁.2 j).1 u * (p₂.2 j).1 u := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by dsimp [B]; ring
    rw [hA1, hB1, hB2]; dsimp only [A]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hz_self (z : SphericalTcmWeights d δ) (j : Fin d) :
      ∑ u : Fin δ, (z j).1 u * (z j).1 u = 1 := by
    have hn : ‖(z j).1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp (z j).2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hn; simpa [Real.norm_eq_abs, sq_abs, sq] using hn
  have hvar (p : I) (Λ : J) : ∑ a : ι₁, (A p Λ a) ^ 2 = ∑ b : ι₂, (B p Λ b) ^ 2 := by
    refine sub_eq_zero.mp ?_
    simpa only [sq] using (hcov_diff_eq p p Λ Λ).trans <| Finset.sum_eq_zero fun j _ ↦ by
      rw [hz_self p.2 j, sub_self, mul_zero]
  have hcov_same (p : I) (Λ₁ Λ₂ : J) (_ : Λ₁ ≠ Λ₂) :
      ∑ a : ι₁, A p Λ₁ a * A p Λ₂ a ≤ ∑ b : ι₂, B p Λ₁ b * B p Λ₂ b := by
    refine sub_nonpos.mp ((hcov_diff_eq p p Λ₁ Λ₂).trans_le ?_)
    rw [Finset.sum_eq_zero fun j _ ↦ by rw [hz_self p.2 j, sub_self, mul_zero]]
  have hcov_diff (p₁ p₂ : I) (Λ₁ Λ₂ : J) (_ : p₁ ≠ p₂) :
      ∑ b : ι₂, B p₁ Λ₁ b * B p₂ Λ₂ b ≤ ∑ a : ι₁, A p₁ Λ₁ a * A p₂ Λ₂ a := by
    refine sub_nonneg.mp ((hcov_diff_eq p₁ p₂ Λ₁ Λ₂).trans_ge ?_)
    refine Finset.sum_nonneg fun j _ ↦ mul_nonneg ?_ ?_
    · have hcs := real_inner_le_norm (WithLp.toLp 2 fun i : Fin m ↦ Λ₁.1 i j)
        (WithLp.toLp 2 fun i : Fin m ↦ Λ₂.1 i j)
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hcs
      have hcomm : (∑ i : Fin m, Λ₂.1 i j * Λ₁.1 i j) = ∑ i : Fin m, Λ₁.1 i j * Λ₂.1 i j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    · have hcs := real_inner_le_norm (p₁.2 j).1 (p₂.2 j).1
      rw [mem_sphere_zero_iff_norm.mp (p₁.2 j).2, mem_sphere_zero_iff_norm.mp (p₂.2 j).2,
        mul_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hcs
      have hcomm : (∑ u : Fin δ, (p₂.2 j).1 u * (p₁.2 j).1 u) =
          ∑ u : Fin δ, (p₁.2 j).1 u * (p₂.2 j).1 u :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
  obtain ⟨Λ₀⟩ := nonempty_unitFrob hm hd
  let Λneg : J := ⟨-Λ₀.1, neg_mem_unitFrob Λ₀⟩
  have hbddX (g : ι₁ → ℝ) :
      BddBelow (Set.range fun p : I ↦ ⨆ Λ : J, (∑ a : ι₁, A p Λ a * g a + c p Λ)) := by
    refine ⟨-(∑ j : Fin d, |g (.inr j)|), ?_⟩
    rintro _ ⟨p, rfl⟩
    have hcont : Continuous fun Λ : J ↦ ∑ a : ι₁, A p Λ a * g a + c p Λ :=
      (continuous_finset_sum_local _ fun a _ ↦
        ((hA_cont a).comp (Continuous.prodMk_right p)).mul continuous_const).add
        (hc_cont.comp (Continuous.prodMk_right p))
    have hbdd := (isCompact_range hcont).bddAbove
    have h1 := le_ciSup hbdd Λ₀; have h2 := le_ciSup hbdd Λneg
    have havg : (∑ a : ι₁, A p Λ₀ a * g a + c p Λ₀) + (∑ a : ι₁, A p Λneg a * g a + c p Λneg) =
        2 * ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₀.1 i j‖ * g (.inr j) := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hinl : (∑ q : Fin m × (Fin d × Fin δ), A p Λneg (.inl q) * g (.inl q)) =
          -(∑ q : Fin m × (Fin d × Fin δ), A p Λ₀ (.inl q) * g (.inl q)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun ⟨i, j, u⟩ _ ↦ by dsimp [A, Λneg]; ring
      have hinr : (∑ j : Fin d, A p Λneg (.inr j) * g (.inr j)) =
          ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₀.1 i j‖ * g (.inr j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          dsimp [A]
          rw [show (WithLp.toLp 2 fun i : Fin m ↦ Λneg.1 i j) =
            -(WithLp.toLp 2 fun i : Fin m ↦ Λ₀.1 i j) from rfl, norm_neg]
      have hcneg : c p Λneg = -c p Λ₀ := by
        simp [c, Λneg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.trace_neg]
      rw [hinl, hinr, hcneg]; dsimp [A]; ring
    have hlow : -(∑ j : Fin d, |g (.inr j)|) ≤
        ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ₀.1 i j‖ * g (.inr j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ neg_le_of_abs_le ?_
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_of_le_one_left (abs_nonneg _)
        ((col_norm_le_frobeniusNorm Λ₀.1 j).trans_eq Λ₀.2)
    linarith
  have hFY_eq (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) (p : I) (Λ : J) :
      (∑ b : ι₂, B p Λ b * (Sum.elim (fun q : Fin m × Fin d ↦ G q.1 q.2)
          (fun q : Fin δ × Fin d ↦ H q.1 q.2)) b + c p Λ) =
        randomDualObj G H p.1.1 p.2 Λ.1 := by
    rw [Fintype.sum_sum_type, randomDualObj_def]
    have h1 : (∑ q : Fin m × Fin d, Λ.1 q.1 q.2 * G q.1 q.2) = (Λ.1ᵀ * G).trace := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have h2 : (∑ q : Fin δ × Fin d,
          (‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i q.2‖ * (p.2 q.2).1 q.1) * H q.1 q.2) =
        ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ *
          ∑ u : Fin δ, H u j * (p.2 j).1 u := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
    dsimp [B, c]; rw [h1, h2]; ring
  have hbddY (h : ι₂ → ℝ) :
      BddBelow (Set.range fun p : I ↦ ⨆ Λ : J, (∑ b : ι₂, B p Λ b * h b + c p Λ)) := by
    let G : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ h (.inl (i, j))
    let H : Matrix (Fin δ) (Fin d) ℝ := Matrix.of fun u j ↦ h (.inr (u, j))
    have hη : h = Sum.elim (fun q : Fin m × Fin d ↦ G q.1 q.2)
        (fun q : Fin δ × Fin d ↦ H q.1 q.2) := by ext b; cases b <;> rfl
    rw [hη]; simp_rw [hFY_eq]; exact bddBelow_randomDual_sup hm hd G H
  let s : ℝ := t * √(d * δ : ℝ)
  have hsqrt_pos : 0 < √(d * δ : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hd hδ)
  have hgordon := ProbabilityTheory.measureReal_iInf_iSup_real_gt_le_pi_gaussianReal
    A B c s hA_cont hB_cont hc_cont hvar hcov_same hcov_diff hbddX hbddY
  let μGH := (TauCeti.Probability.stdGaussianMatrix m d).prod
    (TauCeti.Probability.stdGaussianMatrix δ d)
  let μXg := (TauCeti.Probability.stdGaussianMatrix m (d * δ)).prod
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  let eMat (r k : ℕ) : Matrix (Fin r) (Fin k) ℝ ≃ᵐ (Fin r × Fin k → ℝ) :=
    { toFun := fun M q ↦ M q.1 q.2, invFun := fun x ↦ Matrix.of fun i j ↦ x (i, j)
      left_inv := fun M ↦ by ext i j; rfl, right_inv := fun x ↦ by ext ⟨i, j⟩; rfl
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
      measurable_invFun := by
        change Measurable fun x : Fin r × Fin k → ℝ ↦ Matrix.of fun i j ↦ x (i, j); fun_prop }
  let e₂ : (Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ) ≃ᵐ (ι₂ → ℝ) :=
    ((eMat m d).prodCongr (eMat δ d)).trans (MeasurableEquiv.sumPiEquivProdPi fun _ : ι₂ ↦ ℝ).symm
  have hmp₂ : MeasurePreserving e₂ μGH (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι₂ ↦ gaussianReal 0 1)).symm.comp
      ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m d).prod
        (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix δ d))
  let eb : Fin m × (Fin d × Fin δ) ≃ Fin m × Fin (d * δ) :=
    Equiv.prodCongr (Equiv.refl (Fin m)) (blockProdEquiv d hδ)
  let eX : Matrix (Fin m) (Fin (d * δ)) ℝ ≃ᵐ (Fin m × (Fin d × Fin δ) → ℝ) :=
    { toFun := fun X q ↦ X q.1 (blockIndex q.2.1 q.2.2)
      invFun := fun x ↦ Matrix.of fun i col ↦ x (eb.symm (i, col))
      left_inv := fun X ↦ by
        ext i col; simpa [eb, blockProdEquiv] using
          congr_arg (fun p ↦ X p.1 p.2) (eb.right_inv (i, col))
      right_inv := fun x ↦ by ext ⟨i, j, u⟩; exact congr_arg x (eb.left_inv (i, (j, u)))
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ Matrix.measurable_apply
      measurable_invFun := by
        change Measurable fun x : Fin m × (Fin d × Fin δ) → ℝ ↦
          Matrix.of fun i col ↦ x (eb.symm (i, col)); fun_prop }
  have hmp_eX : MeasurePreserving eX (TauCeti.Probability.stdGaussianMatrix m (d * δ))
      (Measure.pi fun _ : Fin m × (Fin d × Fin δ) ↦ gaussianReal 0 1) :=
    (TauCeti.measurePreserving_pi_comp_embedding
      (fun _ : Fin m × Fin (d * δ) ↦ gaussianReal 0 1) eb.toEmbedding).comp
      (TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix m (d * δ))
  let e₁ : (Matrix (Fin m) (Fin (d * δ)) ℝ × (Fin d → ℝ)) ≃ᵐ (ι₁ → ℝ) :=
    (eX.prodCongr (MeasurableEquiv.refl (Fin d → ℝ))).trans
      (MeasurableEquiv.sumPiEquivProdPi fun _ : ι₁ ↦ ℝ).symm
  have hmp₁ : MeasurePreserving e₁ μXg (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1) :=
    (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι₁ ↦ gaussianReal 0 1)).symm.comp
      (hmp_eX.prod (MeasurePreserving.id _))
  have hLHS_eq : μGH.real {p | t < randomDual d δ m p.1 p.2} =
      (Measure.pi fun _ : ι₂ ↦ gaussianReal 0 1).real
        {h | s < ⨅ p : I, ⨆ Λ : J, (∑ b : ι₂, B p Λ b * h b + c p Λ)} := by
    rw [← hmp₂.map_eq, Measure.real, Measure.real, e₂.map_apply]
    congr 2; ext ⟨G, H⟩
    have he₂_apply : e₂ (G, H) = Sum.elim (fun q : Fin m × Fin d ↦ G q.1 q.2)
        (fun q : Fin δ × Fin d ↦ H q.1 q.2) := by ext b; cases b <;> rfl
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, he₂_apply, hFY_eq]
    rw [randomDual_def, ← ciInf_prod_of_bddBelow (bddBelow_randomDual_sup hm hd G H),
      one_div_mul_eq_div, lt_div_iff₀ hsqrt_pos]
  have hRHS_eq : (Measure.pi fun _ : ι₁ ↦ gaussianReal 0 1).real
        {g | s < ⨅ p : I, ⨆ Λ : J, (∑ a : ι₁, A p Λ a * g a + c p Λ)} =
      μXg.real (e₁ ⁻¹' {g | s < ⨅ p : I, ⨆ Λ : J, (∑ a : ι₁, A p Λ a * g a + c p Λ)}) := by
    rw [← hmp₁.map_eq, Measure.real, Measure.real, e₁.map_apply]
  have hsub : e₁ ⁻¹' {g | s < ⨅ p : I, ⨆ Λ : J, (∑ a : ι₁, A p Λ a * g a + c p Λ)} ⊆
      ({X | 0 < randomPrimal d δ m X} ×ˢ Set.univ) ∪
      (Set.univ ×ˢ {g : Fin d → ℝ | t < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)}) := by
    rintro ⟨X, gVec⟩ hmem
    by_contra hnot
    simp only [Set.mem_union, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and,
      not_or, not_lt] at hnot
    rcases hnot with ⟨hnp, hng⟩
    have hrp0 : randomPrimal d δ m X = 0 := le_antisymm hnp (randomPrimal_nonneg hd hδ X)
    obtain ⟨z₀, hz₀⟩ := memorizesAllOnes_iff.mp
      ((memorizesAllOnes_iff_randomPrimal_eq_zero hd hδ X).mpr hrp0)
    let Q₀ : Matrix (Fin m) (Fin d) ℝ :=
      Matrix.of fun i j ↦ (inputBlock d δ m X j *ᵥ fun u ↦ (z₀ j).1 u) i
    have hQ₀ : signDiscrepancy Q₀ = 0 := by
      rw [signDiscrepancy_eq_zero_iff]; intro i
      have hi := hz₀ i; rw [committeeOutput_apply] at hi; simpa [Q₀] using hi
    let p₀ : I := (⟨Q₀, hQ₀⟩, z₀)
    have hFX_p₀ (Λ : J) :
        (∑ a : ι₁, A p₀ Λ a * e₁ (X, gVec) a + c p₀ Λ) ≤ ‖WithLp.toLp 2 gVec‖ := by
      have he₁_inl (i : Fin m) (j : Fin d) (u : Fin δ) :
          e₁ (X, gVec) (.inl (i, (j, u))) = X i (blockIndex j u) := rfl
      have he₁_inr (j : Fin d) : e₁ (X, gVec) (.inr j) = gVec j := rfl
      rw [Fintype.sum_sum_type]
      have hcancel : (∑ q : Fin m × (Fin d × Fin δ), A p₀ Λ (.inl q) * e₁ (X, gVec) (.inl q)) +
          c p₀ Λ = 0 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        have hsum1 : (∑ j : Fin d, ∑ i : Fin m, ∑ u : Fin δ,
              (Λ.1 i j * (z₀ j).1 u) * X i (blockIndex j u)) =
            ∑ j : Fin d, ∑ i : Fin m, Λ.1 i j * Q₀ i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            simp only [Q₀, Matrix.of_apply, Matrix.mulVec, dotProduct, inputBlock_apply,
              Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
        have htr : c p₀ Λ = -(∑ j : Fin d, ∑ i : Fin m, Λ.1 i j * Q₀ i j) := by
          simp [c, p₀, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
        dsimp [A, p₀]; simp_rw [he₁_inl]; rw [hsum1, htr, add_neg_cancel]
      have hrem : (∑ a : Fin d, A p₀ Λ (.inr a) * e₁ (X, gVec) (.inr a)) =
          ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * gVec j :=
        Finset.sum_congr rfl fun j _ ↦ by dsimp [A]; rw [he₁_inr]
      have hlin : (∑ q : Fin m × (Fin d × Fin δ), A p₀ Λ (.inl q) * e₁ (X, gVec) (.inl q)) +
          (∑ a : Fin d, A p₀ Λ (.inr a) * e₁ (X, gVec) (.inr a)) + c p₀ Λ =
          ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * gVec j := by linarith
      rw [hlin]
      let uVec : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖
      have hu_norm : ‖uVec‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg uVec), EuclideanSpace.norm_sq_eq]
        have hsq : (∑ j : Fin d, ‖uVec.ofLp j‖ ^ 2) = 1 := by
          simp only [uVec, Real.norm_eq_abs, sq_abs]
          rw [sum_col_norm_sq_eq_frobeniusNorm_sq, Λ.2, one_pow]
        rw [hsq, Real.sqrt_one]
      have hcs := real_inner_le_norm uVec (WithLp.toLp 2 gVec)
      rw [hu_norm, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct] at hcs
      have hcomm : (∑ j : Fin d, gVec j * ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖) =
          ∑ j : Fin d, ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖ * gVec j :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hinf_le : (⨅ p : I, ⨆ Λ : J, (∑ a : ι₁, A p Λ a * e₁ (X, gVec) a + c p Λ)) ≤
        ‖WithLp.toLp 2 gVec‖ := (ciInf_le (hbddX (e₁ (X, gVec))) p₀).trans (ciSup_le hFX_p₀)
    have hg_le : ‖WithLp.toLp 2 gVec‖ ≤ s := (div_le_iff₀ hsqrt_pos).mp hng
    have hmem' : s < ⨅ p : I, ⨆ Λ : J, (∑ a : ι₁, A p Λ a * e₁ (X, gVec) a + c p Λ) := hmem
    linarith
  have hprod1 : μXg.real ({X | 0 < randomPrimal d δ m X} ×ˢ Set.univ) =
      (TauCeti.Probability.stdGaussianMatrix m (d * δ)).real {X | 0 < randomPrimal d δ m X} := by
    simp [μXg, Measure.real, Measure.prod_prod]
  have hprod2 : μXg.real (Set.univ ×ˢ {g : Fin d → ℝ | t < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)}) =
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).real
        {g | t < ‖WithLp.toLp 2 g‖ / √(d * δ : ℝ)} := by
    simp [μXg, Measure.real, Measure.prod_prod]
  rw [hLHS_eq]
  exact hgordon.trans (hRHS_eq ▸ (measureReal_mono hsub).trans
    ((measureReal_union_le _ _).trans_eq (by rw [hprod1, hprod2])))

/-- Pointwise Lipschitz estimate for the scaled random dual objective with respect to the matrix
Frobenius norm on `(G, H)`. -/
theorem abs_scaled_randomDual_sub_le (d δ m : ℕ)
    (G₁ G₂ : Matrix (Fin m) (Fin d) ℝ) (H₁ H₂ : Matrix (Fin δ) (Fin d) ℝ) :
    |√(d * δ : ℝ) * randomDual d δ m G₁ H₁ - √(d * δ : ℝ) * randomDual d δ m G₂ H₂| ≤
      frobeniusNorm (G₁ - G₂) + frobeniusNorm (H₁ - H₂) := by
  by_cases hdeg : d = 0 ∨ δ = 0 ∨ m = 0
  · rw [randomDual_eq_zero_of_degenerate hdeg, randomDual_eq_zero_of_degenerate hdeg]
    simp only [mul_zero, sub_self, abs_zero]
    exact add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
  · push Not at hdeg; rcases hdeg with ⟨hd0, hδ0, hm0⟩
    have hd := Nat.pos_of_ne_zero hd0; have hδ := Nat.pos_of_ne_zero hδ0
    have hm := Nat.pos_of_ne_zero hm0
    have : Nonempty (FeasibleQ m d) := nonempty_feasibleQ m hd
    have : Nonempty (SphericalTcmWeights d δ) := nonempty_sphericalWeights d hδ
    have : Nonempty (UnitFrob m d) := nonempty_unitFrob hm hd
    have hsqrt_ne : √(d * δ : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos hd hδ))
    let I := FeasibleQ m d × SphericalTcmWeights d δ; let J := UnitFrob m d
    have hscale (G : Matrix (Fin m) (Fin d) ℝ) (H : Matrix (Fin δ) (Fin d) ℝ) :
        √(d * δ : ℝ) * randomDual d δ m G H =
          ⨅ p : I, ⨆ Λ : J, randomDualObj G H p.1.1 p.2 Λ.1 := by
      rw [randomDual_def, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul,
        ← ciInf_prod_of_bddBelow (bddBelow_randomDual_sup hm hd G H)]
    rw [hscale G₁ H₁, hscale G₂ H₂]
    have hpt (G' G'' : Matrix (Fin m) (Fin d) ℝ) (H' H'' : Matrix (Fin δ) (Fin d) ℝ)
        (p : I) (Λ : J) : randomDualObj G' H' p.1.1 p.2 Λ.1 ≤
          randomDualObj G'' H'' p.1.1 p.2 Λ.1 +
            (frobeniusNorm (G' - G'') + frobeniusNorm (H' - H'')) := by
      have hdiff : randomDualObj G' H' p.1.1 p.2 Λ.1 - randomDualObj G'' H'' p.1.1 p.2 Λ.1 =
          (Λ.1ᵀ * (G' - G'')).trace + ∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ.1 i j‖ *
            ∑ u : Fin δ, (H' - H'') u j * (p.2 j).1 u := by
        rw [randomDualObj_def, randomDualObj_def]
        have htr : (Λ.1ᵀ * G').trace - (Λ.1ᵀ * G'').trace = (Λ.1ᵀ * (G' - G'')).trace := by
          rw [Matrix.mul_sub, Matrix.trace_sub]
        have hsum : (∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ.1 i j‖ *
              ∑ u : Fin δ, H' u j * (p.2 j).1 u) -
            (∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ.1 i j‖ *
              ∑ u : Fin δ, H'' u j * (p.2 j).1 u) =
            ∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ.1 i j‖ *
              ∑ u : Fin δ, (H' - H'') u j * (p.2 j).1 u := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          exact congr_arg _ (Finset.sum_congr rfl fun u _ ↦ by simp [Matrix.sub_apply, sub_mul])
        linarith
      have hG : (Λ.1ᵀ * (G' - G'')).trace ≤ frobeniusNorm (G' - G'') := by
        have h := (le_abs_self _).trans (abs_trace_transpose_mul_le Λ.1 (G' - G''))
        rwa [Λ.2, one_mul] at h
      let uVec : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ ‖WithLp.toLp 2 fun i : Fin m ↦ Λ.1 i j‖
      let vVec : EuclideanSpace ℝ (Fin d) :=
        WithLp.toLp 2 fun j : Fin d ↦ ‖WithLp.toLp 2 fun u : Fin δ ↦ (H' - H'') u j‖
      have hstep1 : (∑ j : Fin d, ‖WithLp.toLp 2 fun i ↦ Λ.1 i j‖ *
            ∑ u : Fin δ, (H' - H'') u j * (p.2 j).1 u) ≤
          ∑ j : Fin d, uVec.ofLp j * vVec.ofLp j :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by
          have hcs := real_inner_le_norm (WithLp.toLp 2 fun u : Fin δ ↦ (H' - H'') u j) (p.2 j).1
          rw [mem_sphere_zero_iff_norm.mp (p.2 j).2, mul_one,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hcs
          have hc : (∑ u : Fin δ, (p.2 j).1 u * (H' - H'') u j) =
              ∑ u : Fin δ, (H' - H'') u j * (p.2 j).1 u :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          linarith) (norm_nonneg _)
      have hu : ‖uVec‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg uVec), EuclideanSpace.norm_sq_eq]
        have hsq : (∑ j : Fin d, ‖uVec.ofLp j‖ ^ 2) = 1 := by
          simp only [uVec, Real.norm_eq_abs, sq_abs]
          rw [sum_col_norm_sq_eq_frobeniusNorm_sq, Λ.2, one_pow]
        rw [hsq, Real.sqrt_one]
      have hv : ‖vVec‖ = frobeniusNorm (H' - H'') := by
        rw [← Real.sqrt_sq (norm_nonneg vVec), EuclideanSpace.norm_sq_eq]
        have hsq : (∑ j : Fin d, ‖vVec.ofLp j‖ ^ 2) = frobeniusNorm (H' - H'') ^ 2 := by
          simp only [vVec, Real.norm_eq_abs, sq_abs]
          exact sum_col_norm_sq_eq_frobeniusNorm_sq (H' - H'')
        rw [hsq, Real.sqrt_sq (frobeniusNorm_nonneg _)]
      have hcs := real_inner_le_norm uVec vVec
      rw [hu, hv, one_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at hcs
      have hc : (∑ j : Fin d, vVec.ofLp j * uVec.ofLp j) =
          ∑ j : Fin d, uVec.ofLp j * vVec.ofLp j := Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      linarith
    have hinf_le (G' G'' : Matrix (Fin m) (Fin d) ℝ) (H' H'' : Matrix (Fin δ) (Fin d) ℝ) :
        (⨅ p : I, ⨆ Λ : J, randomDualObj G' H' p.1.1 p.2 Λ.1) ≤
          (⨅ p : I, ⨆ Λ : J, randomDualObj G'' H'' p.1.1 p.2 Λ.1) +
            (frobeniusNorm (G' - G'') + frobeniusNorm (H' - H'')) := by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun p ↦ sub_le_iff_le_add.mpr
        ((ciInf_le (bddBelow_randomDual_sup hm hd G' H') p).trans (ciSup_le fun Λ ↦ ?_))
      have hsup := le_ciSup
        (isCompact_range (continuous_randomDualObj_unitFrob G'' H'' p.1.1 p.2)).bddAbove Λ
      linarith [hpt G' G'' H' H'' p Λ]
    have hsymmG : frobeniusNorm (G₂ - G₁) = frobeniusNorm (G₁ - G₂) := by
      rw [frobeniusNorm_def, frobeniusNorm_def, show (WithLp.toLp 2 fun q : Fin m × Fin d ↦
        (G₂ - G₁) q.1 q.2) = -(WithLp.toLp 2 fun q ↦ (G₁ - G₂) q.1 q.2) by ext ⟨i, j⟩; simp,
        norm_neg]
    have hsymmH : frobeniusNorm (H₂ - H₁) = frobeniusNorm (H₁ - H₂) := by
      rw [frobeniusNorm_def, frobeniusNorm_def, show (WithLp.toLp 2 fun q : Fin δ × Fin d ↦
        (H₂ - H₁) q.1 q.2) = -(WithLp.toLp 2 fun q ↦ (H₁ - H₂) q.1 q.2) by ext ⟨u, j⟩; simp,
        norm_neg]
    have h1 := hinf_le G₁ G₂ H₁ H₂; have h2 := hinf_le G₂ G₁ H₂ H₁
    rw [hsymmG, hsymmH] at h2; rw [abs_le]; constructor <;> linarith

/-- Viewing `(G, H)` in `EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d))`, the scaled random
dual functional `√(d * δ) * randomDual d δ m G H` is `√2`-Lipschitz. -/
theorem lipschitzWith_scaled_randomDual_euclidean (d δ m : ℕ) :
    LipschitzWith (NNReal.sqrt 2)
      (fun v : EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)) ↦
        √(d * δ : ℝ) * randomDual d δ m
          (Matrix.of fun i j ↦ v.ofLp (.inl (i, j)))
          (Matrix.of fun u j ↦ v.ofLp (.inr (u, j)))) := by
  refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  let G₁ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ v₁.ofLp (.inl (i, j))
  let H₁ : Matrix (Fin δ) (Fin d) ℝ := Matrix.of fun u j ↦ v₁.ofLp (.inr (u, j))
  let G₂ : Matrix (Fin m) (Fin d) ℝ := Matrix.of fun i j ↦ v₂.ofLp (.inl (i, j))
  let H₂ : Matrix (Fin δ) (Fin d) ℝ := Matrix.of fun u j ↦ v₂.ofLp (.inr (u, j))
  refine (abs_scaled_randomDual_sub_le d δ m G₁ G₂ H₁ H₂).trans ?_
  have hsq : frobeniusNorm (G₁ - G₂) ^ 2 + frobeniusNorm (H₁ - H₂) ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    · simp [G₁, G₂, Real.norm_eq_abs, sq_abs]
    · simp [H₁, H₂, Real.norm_eq_abs, sq_abs]
  have hcs : (frobeniusNorm (G₁ - G₂) + frobeniusNorm (H₁ - H₂)) ^ 2 ≤
      (((NNReal.sqrt 2 : ℝ≥0) : ℝ) * ‖v₁ - v₂‖) ^ 2 := by
    have h2 : ((NNReal.sqrt 2 : ℝ≥0) : ℝ) ^ 2 = 2 := by exact_mod_cast NNReal.sq_sqrt 2
    rw [mul_pow, h2, ← hsq]
    nlinarith [sq_nonneg (frobeniusNorm (G₁ - G₂) - frobeniusNorm (H₁ - H₂))]
  exact le_of_sq_le_sq hcs (by positivity)

/-- Continuity of `(G, H) ↦ randomDual d δ m G H` on the matrix pair space. -/
theorem continuous_randomDual (d δ m : ℕ) :
    Continuous fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
      randomDual d δ m p.1 p.2 := by
  by_cases hdeg : d = 0 ∨ δ = 0 ∨ m = 0
  · simp_rw [randomDual_eq_zero_of_degenerate hdeg]; exact continuous_const
  · push Not at hdeg; rcases hdeg with ⟨hd0, hδ0, _⟩
    have hsqrt_ne : √(d * δ : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr
      (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero hδ0)))
    have heq : (fun p : Matrix (Fin m) (Fin d) ℝ × Matrix (Fin δ) (Fin d) ℝ ↦
        randomDual d δ m p.1 p.2) = fun p ↦ (√(d * δ : ℝ))⁻¹ *
          ((fun v : EuclideanSpace ℝ ((Fin m × Fin d) ⊕ (Fin δ × Fin d)) ↦
            √(d * δ : ℝ) * randomDual d δ m
              (Matrix.of fun i j ↦ v.ofLp (.inl (i, j)))
              (Matrix.of fun u j ↦ v.ofLp (.inr (u, j))))
            (WithLp.toLp 2 (Sum.elim (fun q ↦ p.1 q.1 q.2) (fun q ↦ p.2 q.1 q.2)))) := by
      ext ⟨G, H⟩; dsimp
      rw [show (Matrix.of fun i j ↦ G i j) = G from rfl,
        show (Matrix.of fun u j ↦ H u j) = H from rfl, inv_mul_cancel_left₀ hsqrt_ne]
    rw [heq]
    refine continuous_const.mul ((lipschitzWith_scaled_randomDual_euclidean d δ m).continuous.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun b ↦ ?_)))
    cases b with
    | inl q =>
      exact Continuous.matrix_elem continuous_fst q.1 q.2
    | inr q =>
      exact Continuous.matrix_elem continuous_snd q.1 q.2

end Papers.arxiv_2312_08244
