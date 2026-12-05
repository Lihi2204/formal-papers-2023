module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import Mathlib.InformationTheory.Hamming
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Uniform.Basic
public import Papers.arxiv_2310_03224.Operators
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Uniform Dither Expectations and Hoeffding Concentration Bounds

Formalization of Section IV.A (Definitions 1–2, low-rank max-norm ball `\label{n_2}`) and
Appendix A (uniform dither integrals, Hoeffding's inequality Lemma 3, and pointwise
concentration) of Arian Eamaz, Farhang Yeganegi, and Mojtaba Soltanalian, *"Matrix Completion from
One-Bit Dither Samples"* (`arXiv:2310.03224v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Covering nets, Kolmogorov entropy, unconditional Lemma 2, and
Corollary 1 sample-complexity rates reside in `Papers.arxiv_2310_03224.CoveringAndRates`.

## Main declarations

- `avgDitherDist`, `sampleAvgDitherDist`: average dither distances on fixed masks and joint
  random locations, with `1`-Lipschitz bounds (`abs_avgDitherDist_sub_le`,
  `abs_avgDitherDist_sub_le_frobenius`, `abs_sampleAvgDitherDist_sub_le_frobenius`).
- `IsConsistentReconstruction`, `lowRankMaxBall`: consistent reconstruction, equivalences with
  `oneBitDataMatrix` and `normalizedHammingDist`, `ℓ₁`-slack identity
  (`avgDitherDist_eq_l1_oneBitMCOp`), and midpoint rank-doubling counterexample
  (`exists_midpoint_not_mem_lowRankMaxBall`).
- `integral_abs_sub_eq`, `integral_abs_sub_uniformMeasure`,
  `expectation_avgDitherDist_of_hasLaw_uniformMeasure`,
  `expectation_avgDitherDist_univ_of_hasLaw_uniformMeasure`, `expectation_sampleAvgDitherDist`,
  `exists_properSubset_expectation_avgDitherDist_ne`: exact uniform-dither and joint-sampling
  expectations and the proper-subset separation witness.
- `hoeffding_oneSided_sampleMean_le`, `hoeffding_twoSided_sampleMean_le`,
  `hoeffding_ditherDist_pointwise_le`, `hoeffding_avgDitherDist_fixedMask_le`,
  `hoeffding_sampleAvgDitherDist_le`: Hoeffding concentration bounds.
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma abs_mean_sub_le {ι : Type*} [Fintype ι] (f g : ι → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hfg : ∀ i, |f i - g i| ≤ ρ) :
    |(1 / (Fintype.card ι : ℝ)) * ∑ i, f i -
      (1 / (Fintype.card ι : ℝ)) * ∑ i, g i| ≤ ρ := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · simp [h0, hρ]
  have hc_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.mpr hc_pos)]
  have hsum : |∑ i : ι, (f i - g i)| ≤ (Fintype.card ι : ℝ) * ρ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hfg i).trans (by simp)
  calc (1 / (Fintype.card ι : ℝ)) * |∑ i : ι, (f i - g i)|
      ≤ (1 / (Fintype.card ι : ℝ)) * ((Fintype.card ι : ℝ) * ρ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ρ := by rw [← mul_assoc, one_div_mul_cancel hc_pos.ne', one_mul]

private lemma two_mul_sum_half_nnnorm_sq {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    (2 : ℝ) * ↑(∑ i ∈ s, ((‖b i - a i‖₊ / 2 : ℝ≥0) ^ 2)) =
      (1 / 2 : ℝ) * ∑ i ∈ s, (b i - a i) ^ 2 := by
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnorm : (‖b i - a i‖ : ℝ) ^ 2 = (b i - a i) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
  calc (2 : ℝ) * ((‖b i - a i‖ : ℝ) / 2) ^ 2 = (1 / 2 : ℝ) * (‖b i - a i‖ : ℝ) ^ 2 := by ring
    _ = (1 / 2 : ℝ) * (b i - a i) ^ 2 := by rw [hnorm]

end Helpers

/-! ### 1. Average Dither Distances -/

section AvgDitherDist

variable {I J : Type*} {m m' : ℕ}

/-- Average dither distance on a fixed observation mask `Ω`:
`T_ave(X) = (1 / (m |Ω|)) ∑_{(ℓ, (i,j))} |X_{i,j} - Γ^{(ℓ)}_{i,j}|`. -/
noncomputable def avgDitherDist (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X : Matrix I J ℝ) : ℝ :=
  (1 / ((m : ℝ) * (Ω.card : ℝ))) *
    ∑ p : Fin m × Ω, |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2|

/-- Definitional expansion of `avgDitherDist`. -/
theorem avgDitherDist_def (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X : Matrix I J ℝ) :
    avgDitherDist Ω Γ X =
      (1 / ((m : ℝ) * (Ω.card : ℝ))) *
        ∑ p : Fin m × Ω, |X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2| := by rfl

/-- `avgDitherDist` is nonnegative. -/
theorem avgDitherDist_nonneg (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X : Matrix I J ℝ) : 0 ≤ avgDitherDist Ω Γ X := by
  rw [avgDitherDist_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- `avgDitherDist` is `1`-Lipschitz with respect to the entrywise sup distance on `Ω`. -/
theorem abs_avgDitherDist_sub_le (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Y : Matrix I J ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hXY : ∀ ω ∈ Ω, |X ω.1 ω.2 - Y ω.1 ω.2| ≤ ρ) :
    |avgDitherDist Ω Γ X - avgDitherDist Ω Γ Y| ≤ ρ := by
  rw [avgDitherDist_def, avgDitherDist_def]
  have hcard : (Fintype.card (Fin m × Ω) : ℝ) = (m : ℝ) * (Ω.card : ℝ) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  rw [← hcard]
  refine abs_mean_sub_le _ _ hρ fun p ↦ ?_
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact hXY p.2.1 p.2.2

open scoped Matrix.Norms.Frobenius in
/-- `avgDitherDist` is `1`-Lipschitz with respect to the Frobenius norm `‖X - Y‖`. -/
theorem abs_avgDitherDist_sub_le_frobenius [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ) (X Y : Matrix I J ℝ) :
    |avgDitherDist Ω Γ X - avgDitherDist Ω Γ Y| ≤ ‖X - Y‖ :=
  abs_avgDitherDist_sub_le Ω Γ X Y (norm_nonneg _) fun ω _ ↦ by
    simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
      Matrix.norm_apply_le_frobenius_norm (X - Y) ω.1 ω.2

/-- Joint-sampling average dither distance over sampled entry locations `loc` and dithers `τ`:
`(1 / (m m')) ∑ p, |X (loc p).1 (loc p).2 - τ p|`. -/
noncomputable def sampleAvgDitherDist (loc : Fin m × Fin m' → I × J)
    (τ : Fin m × Fin m' → ℝ) (X : Matrix I J ℝ) : ℝ :=
  (1 / ((m : ℝ) * (m' : ℝ))) * ∑ p : Fin m × Fin m', |X (loc p).1 (loc p).2 - τ p|

/-- Definitional expansion of `sampleAvgDitherDist`. -/
theorem sampleAvgDitherDist_def (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ)
    (X : Matrix I J ℝ) :
    sampleAvgDitherDist loc τ X =
      (1 / ((m : ℝ) * (m' : ℝ))) * ∑ p : Fin m × Fin m', |X (loc p).1 (loc p).2 - τ p| := by rfl

/-- `sampleAvgDitherDist` is nonnegative. -/
theorem sampleAvgDitherDist_nonneg (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ)
    (X : Matrix I J ℝ) : 0 ≤ sampleAvgDitherDist loc τ X := by
  rw [sampleAvgDitherDist_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- `sampleAvgDitherDist` is `1`-Lipschitz with respect to the Frobenius norm `‖X - Y‖`. -/
theorem abs_sampleAvgDitherDist_sub_le_frobenius [Fintype I] [Fintype J]
    (loc : Fin m × Fin m' → I × J) (τ : Fin m × Fin m' → ℝ) (X Y : Matrix I J ℝ) :
    |sampleAvgDitherDist loc τ X - sampleAvgDitherDist loc τ Y| ≤ ‖X - Y‖ := by
  rw [sampleAvgDitherDist_def, sampleAvgDitherDist_def]
  have hcard : (Fintype.card (Fin m × Fin m') : ℝ) = (m : ℝ) * (m' : ℝ) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  rw [← hcard]
  refine abs_mean_sub_le _ _ (norm_nonneg _) fun p ↦ ?_
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
    Matrix.norm_apply_le_frobenius_norm (X - Y) (loc p).1 (loc p).2

end AvgDitherDist

/-! ### 2. Consistent Reconstruction and Low-Rank Max-Norm Ball -/

section ConsistencyAndLowRankBall

variable {I J : Type*} {m : ℕ}

/-- Consistent reconstruction property (Definition 2): `X` and
`Xbar` agree in one-bit quantized signs across all `(ℓ, (i, j)) ∈ Fin m × Ω`. -/
def IsConsistentReconstruction (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) : Prop :=
  ∀ (ℓ : Fin m) (ω : Ω),
    oneBitSign (X ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2) =
      oneBitSign (Xbar ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2)

/-- Definitional expansion of `IsConsistentReconstruction`. -/
theorem isConsistentReconstruction_def (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) :
    IsConsistentReconstruction Ω Γ X Xbar ↔
      ∀ (ℓ : Fin m) (ω : Ω),
        oneBitSign (X ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2) =
          oneBitSign (Xbar ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2) := by rfl

/-- Simp characterization of `IsConsistentReconstruction`. -/
@[simp, grind =]
theorem isConsistentReconstruction_iff (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X Xbar : Matrix I J ℝ) :
    IsConsistentReconstruction Ω Γ X Xbar ↔
      ∀ (ℓ : Fin m) (ω : Ω),
        oneBitSign (X ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2) =
          oneBitSign (Xbar ω.1.1 ω.1.2 - Γ ℓ ω.1.1 ω.1.2) := by rfl

/-- Reflexivity of `IsConsistentReconstruction`. -/
theorem isConsistentReconstruction_refl (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X : Matrix I J ℝ) : IsConsistentReconstruction Ω Γ X X :=
  fun _ _ ↦ rfl

/-- Symmetry of `IsConsistentReconstruction`. -/
theorem isConsistentReconstruction_symm {Ω : Finset (I × J)} {Γ : Fin m → Matrix I J ℝ}
    {X Xbar : Matrix I J ℝ} (h : IsConsistentReconstruction Ω Γ X Xbar) :
    IsConsistentReconstruction Ω Γ Xbar X :=
  fun ℓ ω ↦ (h ℓ ω).symm

/-- Transitivity of `IsConsistentReconstruction`. -/
theorem isConsistentReconstruction_trans {Ω : Finset (I × J)} {Γ : Fin m → Matrix I J ℝ}
    {X Y Z : Matrix I J ℝ} (h₁ : IsConsistentReconstruction Ω Γ X Y)
    (h₂ : IsConsistentReconstruction Ω Γ Y Z) :
    IsConsistentReconstruction Ω Γ X Z :=
  fun ℓ ω ↦ (h₁ ℓ ω).trans (h₂ ℓ ω)

/-- Equivalence between `\eqref{a_1}` and masked one-bit matrix agreement `\eqref{a_2}`. -/
theorem isConsistentReconstruction_iff_oneBitDataMatrix_eq (Ω : Finset (I × J))
    (Γ : Fin m → Matrix I J ℝ) (X Xbar : Matrix I J ℝ) :
    IsConsistentReconstruction Ω Γ X Xbar ↔
      ∀ ℓ : Fin m,
        oneBitDataMatrix (Ω : Set (I × J)) X (Γ ℓ) =
          oneBitDataMatrix (Ω : Set (I × J)) Xbar (Γ ℓ) := by
  rw [isConsistentReconstruction_iff]
  refine ⟨fun h ℓ ↦ ?_, fun h ℓ ω ↦ ?_⟩
  · ext i j
    by_cases hij : (i, j) ∈ Ω
    · rw [oneBitDataMatrix_apply_of_mem _ _ hij, oneBitDataMatrix_apply_of_mem _ _ hij,
        h ℓ ⟨(i, j), hij⟩]
    · rw [oneBitDataMatrix_apply_of_notMem _ _ hij, oneBitDataMatrix_apply_of_notMem _ _ hij]
  · have hmat := congr_fun (congr_fun (h ℓ) ω.1.1) ω.1.2
    have hω : (ω.1.1, ω.1.2) ∈ (Ω : Set (I × J)) := ω.2
    rwa [oneBitDataMatrix_apply_of_mem _ _ hω, oneBitDataMatrix_apply_of_mem _ _ hω] at hmat

/-- Equivalence between `IsConsistentReconstruction` and vanishing `normalizedHammingDist` on
nonempty `Fin m × Ω`. -/
theorem isConsistentReconstruction_iff_normalizedHammingDist_eq_zero (Ω : Finset (I × J))
    (hΩ : Ω.Nonempty) (Γ : Fin m → Matrix I J ℝ) (hm : 0 < m) (X Xbar : Matrix I J ℝ) :
    IsConsistentReconstruction Ω Γ X Xbar ↔
      normalizedHammingDist
        (fun p : Fin m × Ω ↦ oneBitSign (X p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2))
        (fun p : Fin m × Ω ↦ oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2)) = 0 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty Ω := hΩ.to_subtype
  rw [normalizedHammingDist_eq_zero_iff, funext_iff, Prod.forall, isConsistentReconstruction_iff]

/-- Equivalence of the two formulas in `\eqref{a_3}` under consistent reconstruction. -/
theorem avgDitherDist_eq_l1_oneBitMCOp_of_consistent (Ω : Finset (I × J))
    (Γ : Fin m → Matrix I J ℝ) (X Xbar : Matrix I J ℝ)
    (hcons : IsConsistentReconstruction Ω Γ X Xbar) :
    let R : Fin m → Matrix I J ℝ := fun ℓ ↦ oneBitDataMatrix (Ω : Set (I × J)) X (Γ ℓ)
    let t : Fin m × Ω → ℝ := oneBitThresholdVec Ω R Γ
    (1 / ((m : ℝ) * (Ω.card : ℝ))) * (∑ p : Fin m × Ω, |oneBitMCOp Ω R Xbar p - t p|) =
      avgDitherDist Ω Γ Xbar := by
  intro R t
  rw [avgDitherDist_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hω : (p.2.1.1, p.2.1.2) ∈ (Ω : Set (I × J)) := p.2.2
  have hR : R p.1 p.2.1.1 p.2.1.2 =
      oneBitSign (Xbar p.2.1.1 p.2.1.2 - Γ p.1 p.2.1.1 p.2.1.2) := by
    dsimp only [R]
    rw [oneBitDataMatrix_apply_of_mem _ _ hω, (isConsistentReconstruction_iff _ _ _ _).mp hcons]
  dsimp only [t]
  rw [oneBitMCOp_apply, oneBitThresholdVec_apply, ← mul_sub, abs_mul, hR, abs_oneBitSign, one_mul]

/-- Self-consistency specialization of `avgDitherDist_eq_l1_oneBitMCOp_of_consistent`
(`\eqref{a_3}`). -/
theorem avgDitherDist_eq_l1_oneBitMCOp (Ω : Finset (I × J)) (Γ : Fin m → Matrix I J ℝ)
    (X : Matrix I J ℝ) :
    let R : Fin m → Matrix I J ℝ := fun ℓ ↦ oneBitDataMatrix (Ω : Set (I × J)) X (Γ ℓ)
    let t : Fin m × Ω → ℝ := oneBitThresholdVec Ω R Γ
    (1 / ((m : ℝ) * (Ω.card : ℝ))) * (∑ p : Fin m × Ω, |oneBitMCOp Ω R X p - t p|) =
      avgDitherDist Ω Γ X :=
  avgDitherDist_eq_l1_oneBitMCOp_of_consistent Ω Γ X X (isConsistentReconstruction_refl Ω Γ X)

/-- Concrete witness showing the un-absoluted slack average differs from `avgDitherDist` at an
inconsistent matrix. -/
theorem exists_unfeasible_sum_oneBitMCOp_ne_avgDitherDist :
    ∃ (Ω : Finset (Fin 1 × Fin 1)) (Γ : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ)
      (X Xbar : Matrix (Fin 1) (Fin 1) ℝ),
      let R : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ :=
        fun ℓ ↦ oneBitDataMatrix (Ω : Set (Fin 1 × Fin 1)) X (Γ ℓ)
      let t : Fin 1 × Ω → ℝ := oneBitThresholdVec Ω R Γ
      (1 / ((1 : ℝ) * (Ω.card : ℝ))) * (∑ p : Fin 1 × Ω, (oneBitMCOp Ω R Xbar p - t p)) ≠
        avgDitherDist Ω Γ Xbar := by
  refine ⟨Finset.univ, fun _ ↦ 0, Matrix.of (fun _ _ ↦ (1 : ℝ)),
    Matrix.of (fun _ _ ↦ (-1 : ℝ)), ?_⟩
  simp [avgDitherDist_def, oneBitMCOp_apply, oneBitThresholdVec_apply,
    oneBitDataMatrix_apply, oneBitSign_def]
  norm_num

/-- Low-rank max-norm ball `K_r = {X ∈ ℝ^{I × J} | rank(X) ≤ r, ‖X‖_max ≤ α}`. -/
def lowRankMaxBall [Fintype J] (r : ℕ) (α : ℝ) : Set (Matrix I J ℝ) :=
  {X | X.rank ≤ r ∧ ∀ i j, |X i j| ≤ α}

/-- Definitional expansion of `lowRankMaxBall`. -/
theorem lowRankMaxBall_def [Fintype J] (r : ℕ) (α : ℝ) :
    lowRankMaxBall (I := I) (J := J) r α = {X | X.rank ≤ r ∧ ∀ i j, |X i j| ≤ α} := by rfl

/-- Membership characterization of `lowRankMaxBall`. -/
@[simp, grind =]
theorem mem_lowRankMaxBall_iff [Fintype J] (r : ℕ) (α : ℝ) (X : Matrix I J ℝ) :
    X ∈ lowRankMaxBall r α ↔ X.rank ≤ r ∧ ∀ i j, |X i j| ≤ α := by rfl

/-- For `0 ≤ α`, `0 ∈ lowRankMaxBall r α`. -/
theorem zero_mem_lowRankMaxBall [Fintype J] (r : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    (0 : Matrix I J ℝ) ∈ lowRankMaxBall r α :=
  ⟨by simp, fun _ _ ↦ by simp [hα]⟩

/-- Monotonicity of `lowRankMaxBall` in the rank bound `r`. -/
theorem lowRankMaxBall_mono_rank [Fintype J] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (α : ℝ) :
    (lowRankMaxBall r₁ α : Set (Matrix I J ℝ)) ⊆ lowRankMaxBall r₂ α :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁.trans hr, h₂⟩

open scoped Matrix.Norms.Frobenius in
/-- Every matrix `X ∈ lowRankMaxBall r α` satisfies `‖X‖_F² ≤ |I| |J| α²`. -/
theorem sq_frobeniusNorm_le_of_mem_lowRankMaxBall [Fintype I] [Fintype J]
    {r : ℕ} {α : ℝ} {X : Matrix I J ℝ} (hX : X ∈ lowRankMaxBall r α) :
    ‖X‖ ^ 2 ≤ (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * α ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
  have hterm : ∀ i j, X i j * X i j ≤ α ^ 2 := fun i j ↦ by
    rw [← sq, ← sq_abs (X i j)]
    exact sq_le_sq.mpr (by rw [abs_abs]; exact (hX.2 i j).trans (le_abs_self α))
  calc ∑ i : I, ∑ j : J, X i j * X i j
      ≤ ∑ _i : I, ∑ _j : J, α ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * α ^ 2 := by simp [mul_assoc]

/-- The midpoint `(1/2)(X + Xbar)` of two matrices in `lowRankMaxBall r α` lies in
`lowRankMaxBall (2 * r) α`. -/
theorem midpoint_mem_lowRankMaxBall [Fintype J] {r : ℕ} {α : ℝ}
    {X Xbar : Matrix I J ℝ} (hX : X ∈ lowRankMaxBall r α) (hXbar : Xbar ∈ lowRankMaxBall r α) :
    (1 / 2 : ℝ) • (X + Xbar) ∈ lowRankMaxBall (2 * r) α := by
  rw [mem_lowRankMaxBall_iff] at hX hXbar ⊢
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (by norm_num))]
    exact (Matrix.rank_add_le X Xbar).trans (by omega)
  · simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have htri : |X i j + Xbar i j| ≤ |X i j| + |Xbar i j| := abs_add_le _ _
    linarith [hX.2 i j, hXbar.2 i j]

/-- Counterexample for `README.md#formalization-notes` (Appendix A, line 1311): the midpoint of two
rank-`1`
matrices in `lowRankMaxBall 1 1` can have rank `2` and leave `lowRankMaxBall 1 1`. -/
theorem exists_midpoint_not_mem_lowRankMaxBall :
    ∃ X Xbar : Matrix (Fin 2) (Fin 2) ℝ,
      X ∈ lowRankMaxBall 1 1 ∧ Xbar ∈ lowRankMaxBall 1 1 ∧
      (1 / 2 : ℝ) • (X + Xbar) ∉ lowRankMaxBall 1 1 := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 (1 : ℝ)
  let Xbar : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 1 1 (1 : ℝ)
  refine ⟨X, Xbar, ?_⟩
  have hmid : (1 / 2 : ℝ) • (X + Xbar) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [X, Xbar, Matrix.single]
  have htop : LinearMap.range (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).mulVecLin) = ⊤ :=
    LinearMap.range_eq_top.mpr fun v ↦ ⟨(2 : ℝ) • v, by ext i; simp⟩
  have hrank2 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).rank = 2 := by
    rw [Matrix.rank, htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  refine ⟨⟨(Matrix.rank_single_one (0 : Fin 2) 0).le, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [X, Matrix.single]⟩,
    ⟨(Matrix.rank_single_one (1 : Fin 2) 1).le, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Xbar, Matrix.single]⟩, ?_⟩
  rw [hmid, mem_lowRankMaxBall_iff, hrank2]; omega

end ConsistencyAndLowRankBall

/-! ### 3. Uniform Dither Expectations -/

section UniformDitherExpectations

/-- Single-entry uniform dither interval integral:
for `|x| ≤ α`, `∫ τ in -α..α, |x - τ| = α² + x²`. -/
theorem integral_abs_sub_eq {α x : ℝ} (hx : |x| ≤ α) :
    ∫ τ in -α..α, |x - τ| = α ^ 2 + x ^ 2 := by
  have hx_b : -α ≤ x ∧ x ≤ α := abs_le.mp hx
  have h1 : IntervalIntegrable (fun τ ↦ |x - τ|) volume (-α) x :=
    (continuous_const.sub continuous_id).abs.intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun τ ↦ |x - τ|) volume x α :=
    (continuous_const.sub continuous_id).abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hl : (∫ τ in -α..x, |x - τ|) = ∫ τ in -α..x, (x - τ) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hx_b.1] at hτ; exact abs_of_nonneg (sub_nonneg.mpr hτ.2)
  have hr : (∫ τ in x..α, |x - τ|) = ∫ τ in x..α, (τ - x) :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [Set.uIcc_of_le hx_b.2] at hτ; rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hτ.1)
  have hint_id : ∀ a b : ℝ, IntervalIntegrable (fun τ : ℝ ↦ τ) volume a b :=
    fun a b ↦ continuous_id.intervalIntegrable a b
  rw [hl, hr, intervalIntegral.integral_sub intervalIntegrable_const (hint_id _ _),
    intervalIntegral.integral_sub (hint_id _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const, integral_id, integral_id]
  simp only [smul_eq_mul]; ring

/-- Uniform-measure expectation of `|x - τ|` for `τ ~ U(-α, α]`:
`∫ τ, |x - τ| ∂(uniformMeasure (-α) α) = α / 2 + x² / (2 α)`. -/
theorem integral_abs_sub_uniformMeasure {α x : ℝ} (hα : 0 < α) (hx : |x| ≤ α) :
    ∫ τ, |x - τ| ∂TauCeti.Probability.uniformMeasure (-α) α = α / 2 + x ^ 2 / (2 * α) := by
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith), integral_abs_sub_eq hx,
    smul_eq_mul]
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hα_ne]; ring

private lemma integrable_abs_sub_uniformMeasure (α x : ℝ) :
    Integrable (fun τ ↦ |x - τ|) (TauCeti.Probability.uniformMeasure (-α) α) :=
  TauCeti.Probability.integrable_uniformMeasure
    (((continuous_const.sub continuous_id).abs.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self)

open scoped Matrix.Norms.Frobenius in
/-- Conditional expectation of `avgDitherDist` over uniform dithers `Γ^{(ℓ)}_{i,j} ~ U(-α, α]`
for a fixed nonempty sample mask `Ω`. -/
theorem expectation_avgDitherDist_of_hasLaw_uniformMeasure {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [Fintype I] [Fintype J] {m : ℕ} (hm : 0 < m)
    (Ω : Finset (I × J)) (hΩ : Ω.Nonempty) {α : ℝ} (hα : 0 < α)
    (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hlaw : ∀ (ℓ : Fin m) (ω' : Ω),
      HasLaw (fun ω ↦ Γ ω ℓ ω'.1.1 ω'.1.2) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (X : Matrix I J ℝ) (hX : ∀ ω' ∈ Ω, |X ω'.1 ω'.2| ≤ α) :
    μ[fun ω ↦ avgDitherDist Ω (Γ ω) X] =
      α / 2 + ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ)) := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hΩ_ne : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hint : ∀ p : Fin m × Ω,
      Integrable (fun ω ↦ |X p.2.1.1 p.2.1.2 - Γ ω p.1 p.2.1.1 p.2.1.2|) μ := fun p ↦
    (hlaw p.1 p.2).integrable_fun_comp (integrable_abs_sub_uniformMeasure α (X p.2.1.1 p.2.1.2))
  have hexp : ∀ p : Fin m × Ω,
      μ[fun ω ↦ |X p.2.1.1 p.2.1.2 - Γ ω p.1 p.2.1.1 p.2.1.2|] =
        α / 2 + (X p.2.1.1 p.2.1.2) ^ 2 / (2 * α) := fun p ↦ by
    have hmeas : AEStronglyMeasurable (fun τ : ℝ ↦ |X p.2.1.1 p.2.1.2 - τ|)
        (TauCeti.Probability.uniformMeasure (-α) α) :=
      (continuous_const.sub continuous_id).abs.aestronglyMeasurable
    exact ((hlaw p.1 p.2).integral_comp hmeas).trans
      (integral_abs_sub_uniformMeasure hα (hX p.2.1 p.2.2))
  have hprod_sum : (∑ p : Fin m × Ω, (X p.2.1.1 p.2.1.2) ^ 2) =
      (m : ℝ) * ∑ ω' ∈ Ω, (X ω'.1 ω'.2) ^ 2 := by
    rw [Fintype.sum_prod_type]
    change (∑ _x : Fin m, ∑ y : Ω, (X y.1.1 y.1.2) ^ 2) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_coe_sort Ω (fun ω' ↦ (X ω'.1 ω'.2) ^ 2)]
  simp only [avgDitherDist_def]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint p]
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul, Nat.cast_mul,
    ← Finset.sum_div, hprod_sum, ← sq_frobeniusNorm_maskProj_eq_sum]
  field_simp [hm_ne, hΩ_ne, hα_ne]

open scoped Matrix.Norms.Frobenius in
/-- Full-mask specialization (`Ω = Finset.univ`) of
`expectation_avgDitherDist_of_hasLaw_uniformMeasure`. -/
theorem expectation_avgDitherDist_univ_of_hasLaw_uniformMeasure {Ω₀ I J : Type*}
    [MeasurableSpace Ω₀] {μ : Measure Ω₀} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {m : ℕ} (hm : 0 < m) {α : ℝ} (hα : 0 < α) (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hlaw : ∀ (ℓ : Fin m) (i : I) (j : J),
      HasLaw (fun ω ↦ Γ ω ℓ i j) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (X : Matrix I J ℝ) (hX : ∀ i j, |X i j| ≤ α) :
    μ[fun ω ↦ avgDitherDist Finset.univ (Γ ω) X] =
      α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := by
  have h := expectation_avgDitherDist_of_hasLaw_uniformMeasure hm Finset.univ Finset.univ_nonempty
    hα Γ (fun ℓ ω' ↦ hlaw ℓ ω'.1.1 ω'.1.2) X (fun ω' _ ↦ hX ω'.1 ω'.2)
  simpa [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] using h

private lemma integral_uniformOn_univ {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι → ℝ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn (Set.univ : Set ι) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ x : ι, f x := by
  have hmeas : ProbabilityTheory.uniformOn (Set.univ : Set ι) =
      ((Fintype.card ι : ℝ≥0∞))⁻¹ • Measure.count := by
    ext s _
    rw [ProbabilityTheory.uniformOn_univ, smul_apply, smul_eq_mul,
      ENNReal.div_eq_inv_mul, mul_comm]
  rw [hmeas, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    MeasureTheory.integral_count]

private lemma measurable_entry_sub_abs {I J : Type*} [Finite I] [Finite J]
    [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)] (X : Matrix I J ℝ) :
    Measurable fun q : (I × J) × ℝ ↦ |X q.1.1 q.1.2 - q.2| := by
  have hX : Measurable fun p : I × J ↦ X p.1 p.2 := fun s _ ↦ (Set.toFinite _).measurableSet
  exact continuous_abs.measurable.comp ((hX.comp measurable_fst).sub measurable_snd)

private lemma integrable_entry_sub_abs_prod {I J : Type*} [Finite I] [Finite J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {α : ℝ} (hα : 0 < α) (X : Matrix I J ℝ) (hX : ∀ i j, |X i j| ≤ α) :
    Integrable (fun q : (I × J) × ℝ ↦ |X q.1.1 q.1.2 - q.2|)
      ((ProbabilityTheory.uniformOn (Set.univ : Set (I × J))).prod
        (TauCeti.Probability.uniformMeasure (-α) α)) := by
  let ν₀ : Measure (I × J) := ProbabilityTheory.uniformOn (Set.univ : Set (I × J))
  let ν₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-α) α
  have : IsProbabilityMeasure ν₀ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have : IsProbabilityMeasure ν₁ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith)
  have : IsProbabilityMeasure (ν₀.prod ν₁) := by dsimp [ν₀, ν₁]; infer_instance
  refine Integrable.of_bound (measurable_entry_sub_abs X).aestronglyMeasurable (2 * α) ?_
  have hzero_ν₁ : ν₁ (Set.Ioc (-α) α)ᶜ = 0 :=
    ae_iff.mp TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hzero : (ν₀.prod ν₁) (Set.univ ×ˢ (Set.Ioc (-α) α)ᶜ) = 0 := by
    rw [Measure.prod_prod, hzero_ν₁, mul_zero]
  have hae : ∀ᵐ q ∂(ν₀.prod ν₁), q.2 ∈ Set.Ioc (-α) α := by
    rw [ae_iff]; convert hzero using 2; ext q; simp
  filter_upwards [hae] with q hq
  rw [Real.norm_eq_abs, abs_abs]
  have hq_abs : |q.2| ≤ α := abs_le.mpr ⟨hq.1.le, hq.2⟩
  exact (abs_sub _ _).trans (by linarith [hX q.1.1 q.1.2, hq_abs])

open scoped Matrix.Norms.Frobenius in
/-- Joint expectation over uniform entry sampling `loc` on `I × J` and independent uniform dithers
`τ ~ U(-α, α]`. -/
theorem expectation_sampleAvgDitherDist {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {α : ℝ} (hα : 0 < α)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (X : Matrix I J ℝ) (hX : ∀ i j, |X i j| ≤ α) :
    μ[fun ω ↦ sampleAvgDitherDist (loc ω) (τ ω) X] =
      α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := by
  let ν₀ : Measure (I × J) := ProbabilityTheory.uniformOn (Set.univ : Set (I × J))
  let ν₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-α) α
  have : IsProbabilityMeasure ν₁ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by linarith)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm'_ne : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm'.ne'
  have hI_ne : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hJ_ne : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα_ne : α ≠ 0 := hα.ne'
  have hint_prod := integrable_entry_sub_abs_prod hα X hX
  have hpair : ∀ p : Fin m × Fin m', HasLaw (fun ω ↦ (loc ω p, τ ω p)) (ν₀.prod ν₁) μ :=
    fun p ↦ (hindep p).hasLaw_prod (hloc p) (hτ p)
  have hint : ∀ p : Fin m × Fin m',
      Integrable (fun ω ↦ |X (loc ω p).1 (loc ω p).2 - τ ω p|) μ := fun p ↦
    (hpair p).integrable_fun_comp hint_prod
  have hprod_int :
      ∫ q : (I × J) × ℝ, |X q.1.1 q.1.2 - q.2| ∂(ν₀.prod ν₁) =
        α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := by
    rw [integral_prod _ hint_prod]
    simp_rw [fun ij : I × J ↦ integral_abs_sub_uniformMeasure hα (hX ij.1 ij.2)]
    rw [integral_uniformOn_univ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, ← Finset.sum_div]
    have hnorm := sq_frobeniusNorm_maskProj_eq_sum (Finset.univ : Finset (I × J)) X
    rw [Finset.coe_univ, maskProj_univ] at hnorm
    rw [← hnorm]; field_simp [hI_ne, hJ_ne, hα_ne]
  have hexp : ∀ p : Fin m × Fin m',
      μ[fun ω ↦ |X (loc ω p).1 (loc ω p).2 - τ ω p|] =
        α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) := fun p ↦
    ((hpair p).integral_comp (measurable_entry_sub_abs X).aestronglyMeasurable).trans hprod_int
  simp only [sampleAvgDitherDist_def]
  rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint p]
  simp only [hexp, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_mul]
  field_simp [hm_ne, hm'_ne]

open scoped Matrix.Norms.Frobenius in
/-- Erratum 1 separation witness (`2 × 2`): on a proper subset `Ω ⊂neq Finset.univ`, the fixed-mask
uniform-dither expectation `\eqref{a_30}` differs from the full-matrix expectation
`\eqref{ghombol}`. -/
theorem exists_properSubset_expectation_avgDitherDist_ne :
    ∃ (Ω : Finset (Fin 2 × Fin 2)) (μ : Measure (Fin 1 × Ω → ℝ))
      (Γ : (Fin 1 × Ω → ℝ) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      IsProbabilityMeasure μ ∧ Ω.Nonempty ∧ Ω ⊂ Finset.univ ∧
      (∀ i j, |X i j| ≤ 1) ∧
      (∀ (ℓ : Fin 1) (ω' : Ω),
        HasLaw (fun ω ↦ Γ ω ℓ ω'.1.1 ω'.1.2) (TauCeti.Probability.uniformMeasure (-1) 1) μ) ∧
      μ[fun ω ↦ avgDitherDist Ω (Γ ω) X] ≠
        1 / 2 + ‖X‖ ^ 2 / (2 * 1 * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ))) := by
  let Ω : Finset (Fin 2 × Fin 2) := {((0 : Fin 2), (0 : Fin 2))}
  let ν : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  have : IsProbabilityMeasure ν := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by norm_num)
  let μ : Measure (Fin 1 × Ω → ℝ) := Measure.pi fun _ ↦ ν
  let Γ : (Fin 1 × Ω → ℝ) → Fin 1 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ℓ ↦
    Matrix.of fun i j ↦ if h : (i, j) ∈ Ω then ω (ℓ, ⟨(i, j), h⟩) else 0
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
  have hΩ_ne : Ω.Nonempty := ⟨(0, 0), by simp [Ω]⟩
  have hΩ_ssub : Ω ⊂ Finset.univ := ⟨Finset.subset_univ _, fun hsub ↦ by
    have hmem : ((1 : Fin 2), (1 : Fin 2)) ∈ Ω := hsub (Finset.mem_univ _)
    simp [Ω] at hmem⟩
  have hX : ∀ i j : Fin 2, |X i j| ≤ 1 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [X, Matrix.single]
  have hlaw : ∀ (ℓ : Fin 1) (ω' : Ω), HasLaw (fun ω ↦ Γ ω ℓ ω'.1.1 ω'.1.2) ν μ := fun ℓ ω' ↦ by
    have heq : (fun ω : Fin 1 × Ω → ℝ ↦ Γ ω ℓ ω'.1.1 ω'.1.2) = fun ω ↦ ω (ℓ, ω') := by
      ext ω; simp only [Γ, Matrix.of_apply, ω'.2, ↓reduceDIte]
    rw [heq]; exact (measurePreserving_eval (fun _ : Fin 1 × Ω ↦ ν) (ℓ, ω')).hasLaw
  have hexp := expectation_avgDitherDist_of_hasLaw_uniformMeasure (I := Fin 2) (J := Fin 2)
    zero_lt_one Ω hΩ_ne zero_lt_one Γ hlaw X (fun ω' _ ↦ hX ω'.1 ω'.2)
  have hmask : ‖maskProj (Ω : Set (Fin 2 × Fin 2)) X‖ ^ 2 = 1 := by
    rw [sq_frobeniusNorm_maskProj_eq_sum, Finset.sum_singleton]; simp [X, Matrix.single]
  have hfull : ‖X‖ ^ 2 = 1 := by
    have hnorm := sq_frobeniusNorm_maskProj_eq_sum (Finset.univ : Finset (Fin 2 × Fin 2)) X
    rw [Finset.coe_univ, maskProj_univ] at hnorm
    rw [hnorm, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, X, Matrix.single_apply]
    norm_num
  refine ⟨Ω, μ, Γ, X, inferInstance, hΩ_ne, hΩ_ssub, hX, hlaw, ?_⟩
  rw [hexp, hmask, hfull]; simp [Ω]; norm_num

end UniformDitherExpectations

/-! ### 4. Hoeffding's Inequality and Pointwise Concentration -/

section HoeffdingAndConcentration

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]

/-- One-sided Hoeffding inequality for the sample mean of independent bounded random variables
`X_i ∈ [a_i, b_i]` (Lemma 3). -/
theorem hoeffding_oneSided_sampleMean_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω₀ → ℝ) (a b : ι → ℝ) (hindep : iIndepFun X μ)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hbnd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (X i ω - μ[X i])} ≤
      Real.exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let g : ι → ℝ → ℝ := fun i x ↦ x - μ[X i]
  let Y : ι → Ω₀ → ℝ := fun i ↦ g i ∘ X i
  let c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hindepY : iIndepFun Y μ := hindep.comp g fun i ↦ measurable_id.sub_const (μ[X i])
  have hsubG : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbnd i hi)
  have hset : {ω | t ≤ (1 / (s.card : ℝ)) * ∑ i ∈ s, (X i ω - μ[X i])} =
      {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, Y i ω} := by
    ext ω; simp only [Set.mem_ofPred, Y, g, Function.comp_apply, one_div]
    rw [le_inv_mul_iff₀ hcard_pos]
  rw [hset]
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG
    (mul_nonneg hcard_pos.le ht)).trans_eq ?_
  congr 1; rw [two_mul_sum_half_nnnorm_sq]; ring

/-- Two-sided Hoeffding inequality for the sample mean of independent bounded random variables
`X_i ∈ [a_i, b_i]` (Lemma 3). -/
theorem hoeffding_twoSided_sampleMean_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (X : ι → Ω₀ → ℝ) (a b : ι → ℝ) (hindep : iIndepFun X μ)
    (hmeas : ∀ i ∈ s, AEMeasurable (X i) μ)
    (hbnd : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (s.card : ℝ)) * ∑ i ∈ s, (X i ω - μ[X i])|} ≤
      2 * Real.exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  let g : ι → ℝ → ℝ := fun i x ↦ x - μ[X i]
  let Y : ι → Ω₀ → ℝ := fun i ↦ g i ∘ X i
  let negG : ι → ℝ → ℝ := fun _ x ↦ -x
  let negY : ι → Ω₀ → ℝ := fun i ↦ negG i ∘ Y i
  let c : ι → ℝ≥0 := fun i ↦ (‖b i - a i‖₊ / 2) ^ 2
  have hindepY : iIndepFun Y μ := hindep.comp g fun i ↦ measurable_id.sub_const (μ[X i])
  have hindepNegY : iIndepFun negY μ := hindepY.comp negG fun _ ↦ measurable_neg
  have hsubG_pos : ∀ i ∈ s, HasSubgaussianMGF (Y i) (c i) μ := fun i hi ↦
    hasSubgaussianMGF_of_mem_Icc (hmeas i hi) (hbnd i hi)
  have hsubG_neg : ∀ i ∈ s, HasSubgaussianMGF (negY i) (c i) μ := fun i hi ↦
    (hsubG_pos i hi).neg
  have hsub : {ω | t ≤ |(1 / (s.card : ℝ)) * ∑ i ∈ s, (X i ω - μ[X i])|} ⊆
      {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, Y i ω} ∪
        {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, negY i ω} := by
    intro ω hω
    simp only [Set.mem_ofPred, Set.mem_union, Y, negY, g, negG, Function.comp_apply,
      one_div] at hω ⊢
    rw [abs_mul, abs_inv, abs_of_pos hcard_pos, le_inv_mul_iff₀ hcard_pos, le_abs] at hω
    rcases hω with h1 | h2
    · exact Or.inl h1
    · right; rwa [Finset.sum_neg_distrib]
  have h1 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepY hsubG_pos
    (mul_nonneg hcard_pos.le ht)
  have h2 := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindepNegY hsubG_neg
    (mul_nonneg hcard_pos.le ht)
  have hexp : Real.exp (-((s.card : ℝ) * t) ^ 2 / (2 * ↑(∑ i ∈ s, c i))) =
      Real.exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
    congr 1; rw [two_mul_sum_half_nnnorm_sq]; ring
  calc μ.real {ω | t ≤ |(1 / (s.card : ℝ)) * ∑ i ∈ s, (X i ω - μ[X i])|}
      ≤ μ.real ({ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, Y i ω} ∪
          {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, negY i ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, Y i ω} +
          μ.real {ω | (s.card : ℝ) * t ≤ ∑ i ∈ s, negY i ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-((s.card : ℝ) * t) ^ 2 / (2 * ↑(∑ i ∈ s, c i))) +
          Real.exp (-((s.card : ℝ) * t) ^ 2 / (2 * ↑(∑ i ∈ s, c i))) := add_le_add h1 h2
    _ = 2 * Real.exp (-2 * (s.card : ℝ) ^ 2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
        rw [hexp, two_mul]

/-- Pointwise Hoeffding concentration bound for `m * m'` independent dither distance variables
in `[0, 2 α]`. -/
theorem hoeffding_ditherDist_pointwise_le {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Nonempty ι₁] [Nonempty ι₂] {α : ℝ} (hα : 0 < α) (d : ι₁ × ι₂ → Ω₀ → ℝ)
    (hindep : iIndepFun d μ) (hmeas : ∀ p : ι₁ × ι₂, AEMeasurable (d p) μ)
    (hbnd : ∀ p : ι₁ × ι₂, ∀ᵐ ω ∂μ, d p ω ∈ Set.Icc (0 : ℝ) (2 * α))
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |(1 / ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ))) *
        ∑ p : ι₁ × ι₂, (d p ω - μ[d p])|} ≤
      2 * Real.exp (-ε ^ 2 * ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) / (2 * α ^ 2)) := by
  have huniv : (Finset.univ : Finset (ι₁ × ι₂)).Nonempty := Finset.univ_nonempty
  have hcard : ((Finset.univ : Finset (ι₁ × ι₂)).card : ℝ) =
      (Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ) := by
    simp [Fintype.card_prod, Nat.cast_mul]
  have hhoeff := hoeffding_twoSided_sampleMean_le (s := (Finset.univ : Finset (ι₁ × ι₂)))
    huniv d (fun _ ↦ (0 : ℝ)) (fun _ ↦ 2 * α) hindep (fun p _ ↦ hmeas p) (fun p _ ↦ hbnd p) hε
  rw [hcard] at hhoeff
  refine hhoeff.trans_eq ?_
  congr 2
  have h1_ne : (Fintype.card ι₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2_ne : (Fintype.card ι₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hα_ne : α ≠ 0 := hα.ne'
  have hdenom : (∑ _p : ι₁ × ι₂, (2 * α - (0 : ℝ)) ^ 2) =
      ((Fintype.card ι₁ : ℝ) * (Fintype.card ι₂ : ℝ)) * (4 * α ^ 2) := by
    simp only [sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_mul]; ring
  rw [hdenom]; field_simp [h1_ne, h2_ne, hα_ne]; ring

open scoped Matrix.Norms.Frobenius in
/-- Pointwise Hoeffding concentration of `avgDitherDist Ω (Γ ω) X` under independent uniform
dithers `Γ ω ℓ i j ~ U(-α, α]`. -/
theorem hoeffding_avgDitherDist_fixedMask_le {I J : Type*} [Fintype I] [Fintype J]
    {m : ℕ} (hm : 0 < m) (Ω : Finset (I × J)) (hΩ : Ω.Nonempty) {α : ℝ} (hα : 0 < α)
    (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Ω) ω ↦ Γ ω p.1 p.2.1.1 p.2.1.2) μ)
    (hlaw : ∀ (ℓ : Fin m) (ω' : Ω),
      HasLaw (fun ω ↦ Γ ω ℓ ω'.1.1 ω'.1.2) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (X : Matrix I J ℝ) (hX : ∀ ω' ∈ Ω, |X ω'.1 ω'.2| ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |avgDitherDist Ω (Γ ω) X -
        (α / 2 + ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ)))|} ≤
      2 * Real.exp (-t ^ 2 * ((m : ℝ) * (Ω.card : ℝ)) / (2 * α ^ 2)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty Ω := hΩ.to_subtype
  let d : Fin m × Ω → Ω₀ → ℝ := fun p ω ↦ |X p.2.1.1 p.2.1.2 - Γ ω p.1 p.2.1.1 p.2.1.2|
  have hindep_d : iIndepFun d μ := hindep.comp (fun p τ ↦ |X p.2.1.1 p.2.1.2 - τ|)
    fun p ↦ continuous_abs.measurable.comp (measurable_const.sub measurable_id)
  have hmeas_d : ∀ p, AEMeasurable (d p) μ := fun p ↦
    (continuous_abs.measurable.comp
      (measurable_const.sub measurable_id)).aemeasurable.comp_aemeasurable
      (hlaw p.1 p.2).aemeasurable
  have hbnd_d : ∀ p, ∀ᵐ ω ∂μ, d p ω ∈ Set.Icc (0 : ℝ) (2 * α) := fun p ↦ by
    have hae : ∀ᵐ ω ∂μ, Γ ω p.1 p.2.1.1 p.2.1.2 ∈ Set.Ioc (-α) α := by
      have h1 : ∀ᵐ x ∂μ.map (fun ω ↦ Γ ω p.1 p.2.1.1 p.2.1.2), x ∈ Set.Ioc (-α) α := by
        rw [(hlaw p.1 p.2).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      exact ae_of_ae_map (hlaw p.1 p.2).aemeasurable h1
    filter_upwards [hae] with ω hω
    exact ⟨abs_nonneg _,
      (abs_sub _ _).trans (by linarith [hX p.2.1 p.2.2, abs_le.mpr ⟨hω.1.le, hω.2⟩])⟩
  have hint_d : ∀ p, Integrable (d p) μ := fun p ↦
    (hlaw p.1 p.2).integrable_fun_comp (integrable_abs_sub_uniformMeasure α (X p.2.1.1 p.2.1.2))
  have hexp_eq : ∀ ω : Ω₀,
      avgDitherDist Ω (Γ ω) X -
        (α / 2 + ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ))) =
      (1 / ((Fintype.card (Fin m) : ℝ) * (Fintype.card Ω : ℝ))) *
        ∑ p : Fin m × Ω, (d p ω - μ[d p]) := fun ω ↦ by
    have hexp := expectation_avgDitherDist_of_hasLaw_uniformMeasure hm Ω hΩ hα Γ hlaw X hX
    rw [← hexp]; simp only [avgDitherDist_def]
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_d p]
    simp only [Fintype.card_fin, Fintype.card_coe, Finset.sum_sub_distrib]; ring
  have hpt := hoeffding_ditherDist_pointwise_le hα d hindep_d hmeas_d hbnd_d ht
  simp only [Fintype.card_fin, Fintype.card_coe] at hpt
  convert hpt using 2; ext ω; simp only [Set.mem_ofPred]; rw [hexp_eq ω]
  simp only [Fintype.card_fin, Fintype.card_coe]

open scoped Matrix.Norms.Frobenius in
/-- Pointwise Hoeffding concentration of `sampleAvgDitherDist (loc ω) (τ ω) X` under independent
uniform entry-dither pairs `(loc ω p, τ ω p)`. -/
theorem hoeffding_sampleAvgDitherDist_le {I J : Type*} [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {α : ℝ} (hα : 0 < α)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (X : Matrix I J ℝ) (hX : ∀ i j, |X i j| ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |sampleAvgDitherDist (loc ω) (τ ω) X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))|} ≤
      2 * Real.exp (-t ^ 2 * ((m : ℝ) * (m' : ℝ)) / (2 * α ^ 2)) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have : Nonempty (Fin m') := Fin.pos_iff_nonempty.mp hm'
  let d : Fin m × Fin m' → Ω₀ → ℝ := fun p ω ↦ |X (loc ω p).1 (loc ω p).2 - τ ω p|
  let f : (I × J) × ℝ → ℝ := fun q ↦ |X q.1.1 q.1.2 - q.2|
  have hindep_d : iIndepFun d μ := hindep.comp (fun _ ↦ f) (fun _ ↦ measurable_entry_sub_abs X)
  have hmeas_d : ∀ p, AEMeasurable (d p) μ := fun p ↦
    (measurable_entry_sub_abs X).aemeasurable.comp_aemeasurable
      ((hindep_pair p).hasLaw_prod (hloc p) (hτ p)).aemeasurable
  have hbnd_d : ∀ p, ∀ᵐ ω ∂μ, d p ω ∈ Set.Icc (0 : ℝ) (2 * α) := fun p ↦ by
    have hae : ∀ᵐ ω ∂μ, τ ω p ∈ Set.Ioc (-α) α := by
      have h1 : ∀ᵐ x ∂μ.map (fun ω ↦ τ ω p), x ∈ Set.Ioc (-α) α := by
        rw [(hτ p).map_eq]; exact TauCeti.Probability.ae_mem_Ioc_uniformMeasure
      exact ae_of_ae_map (hτ p).aemeasurable h1
    filter_upwards [hae] with ω hω
    exact ⟨abs_nonneg _, (abs_sub _ _).trans
      ((add_le_add (hX (loc ω p).1 (loc ω p).2) (abs_le.mpr ⟨hω.1.le, hω.2⟩)).trans_eq
        (two_mul α).symm)⟩
  have hint_d : ∀ p, Integrable (d p) μ := fun p ↦
    ((hindep_pair p).hasLaw_prod (hloc p) (hτ p)).integrable_fun_comp
      (integrable_entry_sub_abs_prod hα X hX)
  have hexp_eq : ∀ ω : Ω₀,
      sampleAvgDitherDist (loc ω) (τ ω) X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))) =
      (1 / ((Fintype.card (Fin m) : ℝ) * (Fintype.card (Fin m') : ℝ))) *
        ∑ p : Fin m × Fin m', (d p ω - μ[d p]) := fun ω ↦ by
    have hexp := expectation_sampleAvgDitherDist hm hm' hα loc τ hloc hτ hindep_pair X hX
    rw [← hexp]; simp only [sampleAvgDitherDist_def]
    rw [integral_const_mul, integral_finsetSum _ fun p _ ↦ hint_d p]
    simp only [Fintype.card_fin, Finset.sum_sub_distrib]; ring
  have hpt := hoeffding_ditherDist_pointwise_le hα d hindep_d hmeas_d hbnd_d ht
  simp only [Fintype.card_fin] at hpt
  convert hpt using 2; ext ω; simp only [Set.mem_ofPred]; rw [hexp_eq ω]
  simp only [Fintype.card_fin]

end HoeffdingAndConcentration

end Papers.arxiv_2310_03224
