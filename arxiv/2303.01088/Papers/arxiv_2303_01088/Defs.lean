module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhijun Ning, Zhongquan Tan, "The asymptotic
   relation between the first crossing point and the last exit time of Gaussian order statistics
   sequences", arXiv:2303.01088, https://arxiv.org/abs/2303.01088. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Probability.GaussianTail.MillsRatio
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Definitions for Gaussian Order Statistics Crossing and Last Exit Times

This file establishes the canonical probability-theoretic objects and normalization functions
used throughout the formalization of Ning and Tan, *"The asymptotic relation between the first
crossing point and the last exit time of Gaussian order statistics sequences"*
(`arXiv:2303.01088v1`). All results use standard Lean axioms.

## Main definitions

* `IsStationaryStdGaussianSeq`: doubly infinite stationary standardized Gaussian sequence.
* `IsIndepCopyGaussianArray`: `d` independent copies of a stationary standardized Gaussian
  sequence indexed by `ℤ × Fin d`.
* `orderStatSeq`: the `r`-th largest order statistic `O_{i, d}^{(r)}(X)` at each time `i : ℤ`.
* `firstCrossing` (`Υ`) and `lastExit` (`τ`): first crossing point and last exit time over
  linear boundaries `-β * i` and `β * i`.
* `normA`, `normUWeak`, `normRho`, `normB`, `normUStrongOne`, `normUStrongFull`, `maxNormA`,
  `maxNormBLiteral`, `maxNormBRepaired`: normalization functions and asymptotic identities.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2303_01088

public section

/-! ### 1. Stationary Standardized Gaussian Sequences and Independent-Copy Arrays -/

/-- A doubly infinite stationary standardized Gaussian sequence `X : ℤ → Ω → ℝ` under a
probability measure `P` with autocorrelation function `r : ℕ → ℝ` (`r 0 = 1`). -/
structure IsStationaryStdGaussianSeq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) : Prop where
  /-- `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Each coordinate `X i` is measurable. -/
  measurable : ∀ i : ℤ, Measurable (X i)
  /-- `X` is a Gaussian process under `P`. -/
  isGaussianProcess : IsGaussianProcess X P
  /-- Each coordinate has mean zero. -/
  mean_zero : ∀ i : ℤ, ∫ ω, X i ω ∂P = 0
  /-- The covariance between `X i` and `X j` equals `r |i - j|`. -/
  cov_eq : ∀ i j : ℤ, cov[X i, X j; P] = r (i - j).natAbs
  /-- Unit variance normalization `r 0 = 1`. -/
  corr_zero : r 0 = 1

/-- `d` independent copies of a stationary standardized Gaussian sequence with autocorrelation
function `r : ℕ → ℝ`, jointly Gaussian as a process indexed by `ℤ × Fin d`. -/
structure IsIndepCopyGaussianArray {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (X : ℤ → Fin d → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) : Prop where
  /-- `P` is a probability measure. -/
  isProb : IsProbabilityMeasure P
  /-- Each entry `X i j` is measurable. -/
  measurable : ∀ (i : ℤ) (j : Fin d), Measurable (X i j)
  /-- The flattened family `(i, j) ↦ X i j` is a Gaussian process under `P`. -/
  isGaussianProcess : IsGaussianProcess (fun p : ℤ × Fin d ↦ X p.1 p.2) P
  /-- Each entry has mean zero. -/
  mean_zero : ∀ (i : ℤ) (j : Fin d), ∫ ω, X i j ω ∂P = 0
  /-- Different copies are uncorrelated and each copy has autocorrelation `r`. -/
  cov_eq : ∀ (i j : ℤ) (l k : Fin d),
    cov[X i l, X j k; P] = if l = k then r (i - j).natAbs else 0
  /-- Unit variance normalization `r 0 = 1`. -/
  corr_zero : r 0 = 1

/-- Each column `j : Fin d` of an independent-copy Gaussian array is a stationary standardized
Gaussian sequence with the same autocorrelation function `r`. -/
theorem IsIndepCopyGaussianArray.column {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r) (j : Fin d) :
    IsStationaryStdGaussianSeq (fun i ↦ X i j) P r where
  isProb := hX.isProb
  measurable i := hX.measurable i j
  isGaussianProcess := hX.isGaussianProcess.comp_right (fun i ↦ (i, j))
  mean_zero i := hX.mean_zero i j
  cov_eq i k := by simpa using hX.cov_eq i k j j
  corr_zero := hX.corr_zero

/-- A stationary standardized Gaussian sequence yields a `1`-column independent-copy Gaussian
array. -/
theorem IsStationaryStdGaussianSeq.toIndepCopyOne {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r) :
    IsIndepCopyGaussianArray (d := 1) (fun i _ ↦ X i) P r where
  isProb := hX.isProb
  measurable i _ := hX.measurable i
  isGaussianProcess := hX.isGaussianProcess.comp_right Prod.fst
  mean_zero i _ := hX.mean_zero i
  cov_eq i j l k := by simp [Subsingleton.elim l k, hX.cov_eq]
  corr_zero := hX.corr_zero

/-- Each entry `X i j` of an independent-copy Gaussian array has standard normal distribution. -/
theorem IsIndepCopyGaussianArray.hasLaw_eval {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r) (i : ℤ) (j : Fin d) :
    HasLaw (X i j) (gaussianReal 0 1) P := by
  have hG : HasGaussianLaw (X i j) P := hX.isGaussianProcess.hasGaussianLaw_eval (i, j)
  have hvar : Var[X i j; P] = 1 := by
    rw [← covariance_self (hX.measurable i j).aemeasurable, hX.cov_eq]
    simp [hX.corr_zero]
  refine ⟨(hX.measurable i j).aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hX.mean_zero i j, hvar]
  simp

/-- The autocorrelation function of a stationary standardized Gaussian sequence defines a
positive semidefinite covariance kernel on `ℤ`. -/
theorem IsStationaryStdGaussianSeq.isCovarianceKernel {Ω : Type*} [MeasurableSpace Ω]
    {X : ℤ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsStationaryStdGaussianSeq X P r) :
    IsCovarianceKernel (fun i j : ℤ ↦ r (i - j).natAbs) := by
  have : IsProbabilityMeasure P := hX.isProb
  have hmem : ∀ i : ℤ, MemLp (X i) 2 P := fun i ↦
    (hX.isGaussianProcess.hasGaussianLaw_eval i).memLp_two
  have hK := isCovarianceKernel_covariance P hmem
  have hfun : (fun i j : ℤ ↦ cov[X i, X j; P]) = (fun i j : ℤ ↦ r (i - j).natAbs) := by
    ext i j; exact hX.cov_eq i j
  rwa [hfun] at hK

/-- When `0 < d`, the autocorrelation function of an independent-copy Gaussian array defines a
positive semidefinite covariance kernel on `ℤ`. -/
theorem IsIndepCopyGaussianArray.isCovarianceKernel {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r) (hd : 0 < d) :
    IsCovarianceKernel (fun i j : ℤ ↦ r (i - j).natAbs) :=
  (hX.column ⟨0, hd⟩).isCovarianceKernel

/-- At any fixed time `i : ℤ`, the `d` entries `(X i j)_{j : Fin d}` are mutually independent. -/
theorem IsIndepCopyGaussianArray.iIndepFun_row {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r) (i : ℤ) :
    iIndepFun (fun j : Fin d ↦ X i j) P := by
  let U : Finset (Fin d) := Finset.univ
  have hGproc : IsGaussianProcess (fun j : Fin d ↦ X i j) P :=
    hX.isGaussianProcess.comp_right (fun j ↦ (i, j))
  have hGfin : HasGaussianLaw (fun ω (j : U) ↦ X i j.1 ω) P := hGproc.hasGaussianLaw U
  have hGrow : HasGaussianLaw (fun ω (j : Fin d) ↦ X i j ω) P :=
    HasGaussianLaw.map_of_measurable
      (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.proj ⟨j, Finset.mem_univ j⟩)
      hGfin (ContinuousLinearMap.continuous _).measurable
  refine hGrow.iIndepFun_of_covariance_eq_zero fun l k hlk ↦ ?_
  rw [hX.cov_eq]; simp [hlk]

/-- When `r n = 0` for all `n ≥ 1`, the row vectors `ω ↦ (X i · ω)` indexed by any finite set
`I : Finset ℤ` are mutually independent. -/
theorem IsIndepCopyGaussianArray.iIndepFun_of_iid {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r) (hr : ∀ n, 1 ≤ n → r n = 0) :
    ∀ (I : Finset ℤ), iIndepFun (fun (i : I) ω (j : Fin d) ↦ X i.1 j ω) P := by
  intro I
  let S : Finset (ℤ × Fin d) := I ×ˢ Finset.univ
  have hGS : HasGaussianLaw (fun ω (p : S) ↦ X p.1.1 p.1.2 ω) P :=
    hX.isGaussianProcess.hasGaussianLaw S
  have hGcur : HasGaussianLaw (fun ω (i : I) (j : Fin d) ↦ X i.1 j ω) P :=
    HasGaussianLaw.map_of_measurable
      (ContinuousLinearMap.pi fun (i : I) ↦ ContinuousLinearMap.pi fun (j : Fin d) ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ)
          ⟨(i.1, j), Finset.mem_product.mpr ⟨i.2, Finset.mem_univ j⟩⟩)
      hGS (ContinuousLinearMap.continuous _).measurable
  refine hGcur.iIndepFun_of_covariance_eval fun i₁ i₂ hi l k ↦ ?_
  rw [hX.cov_eq]
  split_ifs with hlk
  · apply hr
    have hsub : i₁.1 - i₂.1 ≠ 0 := sub_ne_zero.mpr (fun h ↦ hi (Subtype.ext h))
    exact Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hsub)
  · rfl

private theorem isCovarianceKernel_mul_ind {T S : Type*} {K : S → S → ℝ}
    (hK : IsCovarianceKernel K) (g : T → S) (w : T → ℝ) :
    IsCovarianceKernel (fun p q ↦ w p * w q * K (g p) (g q)) := by
  rw [isCovarianceKernel_iff]
  intro I
  have hKg : (Matrix.of fun p q : I ↦ K (g p.1) (g q.1)).PosSemidef :=
    (isCovarianceKernel_iff.mp (hK.comp g)) I
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hKg ⊢
  refine ⟨?_, ?_⟩
  · ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hK.symm (g q.1) (g p.1)]; ring
  · intro x
    let y : I → ℝ := fun p ↦ w p.1 * x p
    convert hKg.2 y using 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

private theorem isCovarianceKernel_finset_sum {T ι : Type*} (s : Finset ι)
    (K : ι → T → T → ℝ) (hK : ∀ a ∈ s, IsCovarianceKernel (K a)) :
    IsCovarianceKernel (fun p q ↦ ∑ a ∈ s, K a p q) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (isCovarianceKernel_zero (T := T))
  | @insert a s ha ih =>
    have hsum := (hK a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hK b (Finset.mem_insert_of_mem hb))
    have hfun : (fun p q ↦ K a p q + ∑ b ∈ s, K b p q) =
        (fun p q ↦ ∑ b ∈ insert a s, K b p q) := by
      ext p q; simp [Finset.sum_insert ha]
    rwa [hfun] at hsum

private theorem isCovarianceKernel_prod {d : ℕ} {r : ℕ → ℝ}
    (hK : IsCovarianceKernel (fun i j : ℤ ↦ r (i - j).natAbs)) :
    IsCovarianceKernel (fun p q : ℤ × Fin d ↦
      if p.2 = q.2 then r (p.1 - q.1).natAbs else 0) := by
  have hsum := isCovarianceKernel_finset_sum (Finset.univ : Finset (Fin d))
    (fun l (p q : ℤ × Fin d) ↦
      (if p.2 = l then (1 : ℝ) else 0) * (if q.2 = l then (1 : ℝ) else 0) *
        r (p.1 - q.1).natAbs)
    (fun l _ ↦ isCovarianceKernel_mul_ind hK Prod.fst (fun p ↦ if p.2 = l then 1 else 0))
  have hfun : (fun p q : ℤ × Fin d ↦
      ∑ l : Fin d, (if p.2 = l then (1 : ℝ) else 0) * (if q.2 = l then (1 : ℝ) else 0) *
        r (p.1 - q.1).natAbs) =
      (fun p q : ℤ × Fin d ↦ if p.2 = q.2 then r (p.1 - q.1).natAbs else 0) := by
    ext p q
    by_cases hpq : p.2 = q.2
    · rw [Finset.sum_eq_single p.2]
      · simp [hpq]
      · intro l _ hl; simp [Ne.symm hl]
      · intro h; exact absurd (Finset.mem_univ p.2) h
    · simp only [hpq, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hpl : p.2 = l
      · have hql : q.2 ≠ l := fun h ↦ hpq (hpl.trans h.symm)
        simp [hpl, hql]
      · simp [hpl]
  rwa [hfun] at hsum

/-- Existence (non-vacuity) of an independent-copy Gaussian array for any valid autocorrelation
function `r` with `r 0 = 1`. -/
theorem exists_isIndepCopyGaussianArray {d : ℕ} {r : ℕ → ℝ}
    (hK : IsCovarianceKernel (fun i j : ℤ ↦ r (i - j).natAbs)) (hr0 : r 0 = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Fin d → Ω → ℝ),
      IsIndepCopyGaussianArray X P r := by
  let Kprod : (ℤ × Fin d) → (ℤ × Fin d) → ℝ :=
    fun p q ↦ if p.2 = q.2 then r (p.1 - q.1).natAbs else 0
  have hKprod : IsCovarianceKernel Kprod := isCovarianceKernel_prod hK
  refine ⟨(ℤ × Fin d) → ℝ, inferInstance, gaussianProcessLaw 0 Kprod hKprod,
    fun i j ω ↦ ω (i, j), ?_⟩
  exact
    { isProb := inferInstance
      measurable := fun i j ↦ measurable_pi_apply (i, j)
      isGaussianProcess := isGaussianProcess_eval_gaussianProcessLaw 0 Kprod hKprod
      mean_zero := fun i j ↦ by
        rw [integral_eval_gaussianProcessLaw 0 Kprod hKprod (i, j)]; rfl
      cov_eq := fun i j l k ↦ by
        rw [covariance_eval_gaussianProcessLaw 0 Kprod hKprod (i, l) (j, k)]
      corr_zero := hr0 }

/-- Existence of an i.i.d. `d`-column standard Gaussian array. -/
theorem exists_iid_isIndepCopyGaussianArray (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℤ → Fin d → Ω → ℝ),
      IsIndepCopyGaussianArray X P (fun n ↦ if n = 0 then 1 else 0) := by
  have hK : IsCovarianceKernel (fun i j : ℤ ↦ if (i - j).natAbs = 0 then (1 : ℝ) else 0) := by
    rw [isCovarianceKernel_iff]
    intro I
    have hM : (Matrix.of fun i j : I ↦
        if (i.1 - j.1).natAbs = 0 then (1 : ℝ) else 0) = (1 : Matrix I I ℝ) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply, Int.natAbs_eq_zero, sub_eq_zero]
      by_cases h : i = j
      · subst h; simp
      · have hne : i.1 ≠ j.1 := fun h1 ↦ h (Subtype.ext h1)
        simp [h, hne]
    rw [hM]
    exact Matrix.PosSemidef.one
  exact exists_isIndepCopyGaussianArray hK (by simp)

/-! ### 2. Order Statistics Sequence, First Crossing Point, and Last Exit Time -/

/-- The `r`-th largest order statistic `O_{i, d}^{(r)}(X)` at time `i : ℤ`, defined on top of
`TauCeti.orderStatistic` at index `d - r`. -/
noncomputable def orderStatSeq {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) : ℝ :=
  TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun j ↦ X i j ω)

/-- Definitional unfolding of `orderStatSeq`. -/
theorem orderStatSeq_def {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) :
    orderStatSeq hr₁ hrd X i ω =
      TauCeti.orderStatistic ⟨d - r, by omega⟩ (fun j ↦ X i j ω) := by
  rfl

/-- `orderStatSeq hr₁ hrd X i ω ≤ t` holds iff strictly fewer than `r` coordinates exceed `t`. -/
@[simp]
theorem orderStatSeq_le_iff {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) (t : ℝ) :
    orderStatSeq hr₁ hrd X i ω ≤ t ↔
      (Finset.univ.filter fun j : Fin d ↦ t < X i j ω).card < r := by
  rw [orderStatSeq_def, TauCeti.orderStatistic_le_iff]
  have hsplit : (Finset.univ.filter fun j : Fin d ↦ X i j ω ≤ t).card +
      (Finset.univ.filter fun j : Fin d ↦ t < X i j ω).card = d := by
    have hcomp : (Finset.univ.filter fun j : Fin d ↦ t < X i j ω) =
        (Finset.univ.filter fun j : Fin d ↦ ¬ X i j ω ≤ t) := by
      ext j; simp [not_le]
    rw [hcomp, Finset.card_filter_add_card_filter_not]
    simp
  change d - r < (Finset.univ.filter fun j : Fin d ↦ X i j ω ≤ t).card ↔ _
  omega

/-- `t < orderStatSeq hr₁ hrd X i ω` holds iff at least `r` coordinates exceed `t`. -/
@[simp]
theorem orderStatSeq_gt_iff {Ω : Type*} {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) (t : ℝ) :
    t < orderStatSeq hr₁ hrd X i ω ↔
      r ≤ (Finset.univ.filter fun j : Fin d ↦ t < X i j ω).card := by
  rw [← not_le, orderStatSeq_le_iff, not_lt]

/-- For `r = 1`, `orderStatSeq` is the coordinatewise maximum `sup'`. -/
theorem orderStatSeq_one_eq_sup' {Ω : Type*} {d : ℕ} (hd : 1 ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) :
    orderStatSeq (le_refl 1) hd X i ω =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ X i j ω) := by
  apply le_antisymm
  · rw [orderStatSeq_le_iff]
    have hempty : (Finset.univ.filter fun j : Fin d ↦
        Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun k ↦ X i k ω) <
          X i j ω) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      exact fun j _ ↦ not_lt.mpr (Finset.le_sup' (fun k ↦ X i k ω) (Finset.mem_univ j))
    rw [hempty]; simp
  · rw [Finset.sup'_le_iff]
    intro j _
    by_contra hlt
    push Not at hlt
    have hcard : 1 ≤ (Finset.univ.filter fun k : Fin d ↦
        orderStatSeq (le_refl 1) hd X i ω < X i k ω).card :=
      Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩⟩
    have hle : orderStatSeq (le_refl 1) hd X i ω ≤ orderStatSeq (le_refl 1) hd X i ω := le_rfl
    rw [orderStatSeq_le_iff] at hle
    omega

/-- For `r = d`, `orderStatSeq` is the coordinatewise minimum `inf'`. -/
theorem orderStatSeq_full_eq_inf' {Ω : Type*} {d : ℕ} (hd : 1 ≤ d)
    (X : ℤ → Fin d → Ω → ℝ) (i : ℤ) (ω : Ω) :
    orderStatSeq hd (le_refl d) X i ω =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) (fun j ↦ X i j ω) := by
  have : NeZero d := ⟨by omega⟩
  rw [orderStatSeq_def]
  have hk : (⟨d - d, by omega⟩ : Fin d) = 0 := by ext; simp
  rw [hk, TauCeti.orderStatistic_zero]

/-- Measurability of `orderStatSeq` at any time `i : ℤ`. -/
theorem measurable_orderStatSeq {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    (hr₁ : 1 ≤ r) (hrd : r ≤ d) {X : ℤ → Fin d → Ω → ℝ} {i : ℤ}
    (hX : ∀ j : Fin d, Measurable (X i j)) :
    Measurable (orderStatSeq hr₁ hrd X i) := by
  have hfun : orderStatSeq hr₁ hrd X i =
      (TauCeti.orderStatistic ⟨d - r, by omega⟩) ∘ (fun ω j ↦ X i j ω) := by
    ext ω; exact orderStatSeq_def hr₁ hrd X i ω
  rw [hfun]
  exact (TauCeti.measurable_orderStatistic ⟨d - r, by omega⟩).comp (measurable_pi_iff.mpr hX)

private theorem measureReal_gt_eq_gaussianQ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (i : ℤ) (j : Fin d) (t : ℝ) :
    P.real {ω | t < X i j ω} = gaussianQ t := by
  have hlaw := hX.hasLaw_eval i j
  have hmap : P.real (X i j ⁻¹' Set.Ioi t) = (gaussianReal 0 1).real (Set.Ioi t) := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply (hX.measurable i j) measurableSet_Ioi]
  exact hmap.trans (gaussianQ_eq_measureReal_Ioi t).symm

private theorem measureReal_le_eq_one_sub_gaussianQ {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (i : ℤ) (j : Fin d) (t : ℝ) :
    P.real {ω | X i j ω ≤ t} = 1 - gaussianQ t := by
  have : IsProbabilityMeasure P := hX.isProb
  have hcompl : {ω | X i j ω ≤ t} = {ω | t < X i j ω}ᶜ := by ext ω; simp [not_lt]
  have hm : MeasurableSet {ω | t < X i j ω} :=
    measurableSet_lt measurable_const (hX.measurable i j)
  rw [hcompl, probReal_compl_eq_one_sub hm, measureReal_gt_eq_gaussianQ hX]

private theorem tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Exact binomial tail probability of `orderStatSeq` at a single time `i : ℤ`. -/
theorem measureReal_orderStatSeq_gt_eq {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) (i : ℤ) (t : ℝ) :
    P.real {ω | t < orderStatSeq hr₁ hrd X i ω} =
      ∑ k ∈ Finset.Icc r d,
        (Nat.choose d k : ℝ) * (gaussianQ t) ^ k * (1 - gaussianQ t) ^ (d - k) := by
  have : IsProbabilityMeasure P := hX.isProb
  let E : Finset (Fin d) → Set Ω := fun S ↦
    ⋂ j : Fin d, if j ∈ S then {ω | t < X i j ω} else {ω | X i j ω ≤ t}
  have hE_meas : ∀ S : Finset (Fin d), MeasurableSet (E S) := fun S ↦
    MeasurableSet.iInter fun j ↦ by
      split_ifs
      · exact measurableSet_lt measurable_const (hX.measurable i j)
      · exact measurableSet_le (hX.measurable i j) measurable_const
  have hE_eq : ∀ S : Finset (Fin d),
      E S = {ω | (Finset.univ.filter fun j : Fin d ↦ t < X i j ω) = S} := by
    intro S; ext ω
    simp only [E, Set.mem_iInter, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h j
      specialize h j
      by_cases hj : j ∈ S
      · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact ⟨fun _ ↦ hj, fun _ ↦ h⟩
      · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq] at h
        exact ⟨fun hlt ↦ absurd hlt (not_lt.mpr h), fun h' ↦ absurd h' hj⟩
    · intro h j
      specialize h j
      split_ifs with hj
      · exact h.mpr hj
      · exact not_lt.mp fun hlt ↦ hj (h.mp hlt)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Finset (Fin d)))) E := by
    intro S₁ _ S₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; rw [hE_eq] at h1 h2; exact hne (h1.symm.trans h2)
  have hunion : {ω | t < orderStatSeq hr₁ hrd X i ω} =
      ⋃ k ∈ Finset.Icc r d, ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), E S := by
    ext ω
    simp only [Set.mem_ofPred_eq, orderStatSeq_gt_iff, Set.mem_iUnion, Finset.mem_Icc,
      Finset.mem_powersetCard, Finset.subset_univ, true_and, hE_eq]
    constructor
    · intro hr
      refine ⟨(Finset.univ.filter fun j : Fin d ↦ t < X i j ω).card,
        ⟨hr, (Finset.card_le_univ _).trans (by simp)⟩,
        Finset.univ.filter fun j : Fin d ↦ t < X i j ω, rfl, rfl⟩
    · rintro ⟨k, ⟨hrk, _⟩, S, hScard, hSeq⟩
      rw [hSeq, hScard]; exact hrk
  have hE_prob : ∀ S : Finset (Fin d),
      P.real (E S) = (gaussianQ t) ^ S.card * (1 - gaussianQ t) ^ (d - S.card) := by
    intro S
    have hP : P (E S) = ∏ j : Fin d,
        P (if j ∈ S then {ω | t < X i j ω} else {ω | X i j ω ≤ t}) :=
      (hX.iIndepFun_row i).meas_iInter fun j ↦ by
        split_ifs
        · exact ⟨Set.Ioi t, measurableSet_Ioi, rfl⟩
        · exact ⟨Set.Iic t, measurableSet_Iic, rfl⟩
    have hPreal : P.real (E S) = ∏ j : Fin d,
        if j ∈ S then gaussianQ t else (1 - gaussianQ t) := by
      rw [measureReal_def, hP, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      split_ifs
      · exact measureReal_gt_eq_gaussianQ hX i j t
      · exact measureReal_le_eq_one_sub_gaussianQ hX i j t
    rw [hPreal, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.univ.filter (· ∈ S)).card = S.card := by congr 1; ext j; simp
    have h2 : (Finset.univ.filter (· ∉ S)).card = d - S.card := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin d))) (p := (· ∈ S))
      rw [h1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [h1, h2]
  have hdisj_k : Set.PairwiseDisjoint (↑(Finset.Icc r d))
      (fun k ↦ ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)), E S) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      hE_eq, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with ⟨S₁, hS₁, hEq₁⟩; rcases h2 with ⟨S₂, hS₂, hEq₂⟩
    exact hne (hS₁.symm.trans (congrArg Finset.card (hEq₁.symm.trans hEq₂) |>.trans hS₂))
  rw [hunion, measureReal_biUnion_finset hdisj_k
    (fun k _ ↦ Finset.measurableSet_biUnion _ fun S _ ↦ hE_meas S)
    (fun _ _ ↦ measure_ne_top P _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_biUnion_finset (hdisj.subset (fun S _ ↦ Finset.mem_univ S))
    (fun S _ ↦ hE_meas S) (fun _ _ ↦ measure_ne_top P _)]
  have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin d)),
      P.real (E S) = (gaussianQ t) ^ k * (1 - gaussianQ t) ^ (d - k) := fun S hS ↦ by
    rw [hE_prob S, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Universal upper bound `P(O_{i, d}^{(r)}(X) > t) ≤ C(d, r) * gaussianQ(t)^r` valid for all
`t : ℝ`, proved via a union bound over `r`-element subsets of `Fin d`. -/
theorem measureReal_orderStatSeq_gt_le_choose_mul {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) (i : ℤ) (t : ℝ) :
    P.real {ω | t < orderStatSeq hr₁ hrd X i ω} ≤
      (Nat.choose d r : ℝ) * (gaussianQ t) ^ r := by
  have : IsProbabilityMeasure P := hX.isProb
  have hsub : {ω | t < orderStatSeq hr₁ hrd X i ω} ⊆
      ⋃ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)),
        ⋂ j ∈ S, {ω | t < X i j ω} := by
    intro ω hω
    rw [Set.mem_ofPred_eq, orderStatSeq_gt_iff] at hω
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
    exact Set.mem_iInter₂.mpr fun j hj ↦ (Finset.mem_filter.mp (hSsub hj)).2
  calc
    P.real {ω | t < orderStatSeq hr₁ hrd X i ω}
        ≤ P.real (⋃ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)),
            ⋂ j ∈ S, {ω | t < X i j ω}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)),
          P.real (⋂ j ∈ S, {ω | t < X i j ω}) := measureReal_biUnion_finset_le _ _
    _ = ∑ _S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin d)), (gaussianQ t) ^ r := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hP : P (⋂ j ∈ S, {ω | t < X i j ω}) = ∏ j ∈ S, P {ω | t < X i j ω} :=
            (hX.iIndepFun_row i).meas_biInter fun j _ ↦ ⟨Set.Ioi t, measurableSet_Ioi, rfl⟩
          rw [measureReal_def, hP, ENNReal.toReal_prod]
          have hprod : (∏ j ∈ S, (P {ω | t < X i j ω}).toReal) = ∏ _j ∈ S, gaussianQ t :=
            Finset.prod_congr rfl fun j _ ↦ measureReal_gt_eq_gaussianQ hX i j t
          rw [hprod, Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]
    _ = (Nat.choose d r : ℝ) * (gaussianQ t) ^ r := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]

/-- Exact asymptotic equivalence of the single-index order-statistic tail:
`P(O_{i, d}^{(r)}(X) > t) / (C(d, r) * gaussianQ(t)^r) → 1` as `t → ∞`. -/
theorem tendsto_measureReal_orderStatSeq_gt_div {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d) (i : ℤ) :
    Tendsto (fun t : ℝ ↦
        P.real {ω | t < orderStatSeq hr₁ hrd X i ω} /
          ((Nat.choose d r : ℝ) * (gaussianQ t) ^ r))
      atTop (𝓝 1) := by
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have hfun : (fun t : ℝ ↦
      P.real {ω | t < orderStatSeq hr₁ hrd X i ω} /
        ((Nat.choose d r : ℝ) * (gaussianQ t) ^ r)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.Icc r d,
        ((Nat.choose d k : ℝ) / (Nat.choose d r : ℝ)) *
          (gaussianQ t) ^ (k - r) * (1 - gaussianQ t) ^ (d - k) := by
    ext t
    rw [measureReal_orderStatSeq_gt_eq hX hr₁ hrd i t, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : (gaussianQ t) ^ k = (gaussianQ t) ^ r * (gaussianQ t) ^ (k - r) := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1]
    rw [hpow]
    field_simp [hch_pos.ne', gaussianQ_ne_zero t]
  rw [hfun]
  have hsum_lim : Tendsto (fun t : ℝ ↦ ∑ k ∈ Finset.Icc r d,
      ((Nat.choose d k : ℝ) / (Nat.choose d r : ℝ)) *
        (gaussianQ t) ^ (k - r) * (1 - gaussianQ t) ^ (d - k))
      atTop (𝓝 (∑ k ∈ Finset.Icc r d, if k = r then (1 : ℝ) else 0)) := by
    refine tendsto_finset_sum_real _ fun k hk ↦ ?_
    have hrk : r ≤ k := (Finset.mem_Icc.mp hk).1
    have h1sub : Tendsto (fun t : ℝ ↦ (1 - gaussianQ t) ^ (d - k)) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_gaussianQ_atTop).pow (d - k)
    by_cases hkr : k = r
    · subst hkr
      simp only [↓reduceIte, Nat.sub_self, pow_zero, mul_one, div_self hch_pos.ne', one_mul]
      exact h1sub
    · simp only [hkr, ↓reduceIte]
      have hpos : 0 < k - r := Nat.sub_pos_of_lt (lt_of_le_of_ne hrk (Ne.symm hkr))
      have hpow0 : Tendsto (fun t : ℝ ↦ (gaussianQ t) ^ (k - r)) atTop (𝓝 0) := by
        simpa [zero_pow hpos.ne'] using tendsto_gaussianQ_atTop.pow (k - r)
      simpa using (tendsto_const_nhds.mul hpow0).mul h1sub
  have hval : (∑ k ∈ Finset.Icc r d, if k = r then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']; simp [Finset.mem_Icc, hrd]
  rwa [hval] at hsum_lim

/-- Asymptotic Mills-ratio equivalence of the standard Gaussian upper tail `gaussianQ`. -/
theorem tendsto_gaussianQ_div_mills_asymp :
    Tendsto (fun t : ℝ ↦
        gaussianQ t / ((Real.sqrt (2 * Real.pi) * t)⁻¹ * Real.exp (-(t ^ 2) / 2)))
      atTop (𝓝 1) := by
  refine tendsto_mul_millsRatio_atTop.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [millsRatio_def, gaussianPDFReal_def]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-(t ^ 2) / 2) ≠ 0 := (Real.exp_pos _).ne'
  simp only [NNReal.coe_one, mul_one, sub_zero]
  field_simp [ht.ne', hpi, hexp]

/-- The first crossing point `Υ_β(Y) = inf { i ∈ ℤ : Y_i > -β i }` valued in `EReal`. -/
noncomputable def firstCrossing {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) : EReal :=
  ⨅ (i : ℤ) (_ : -β * (i : ℝ) < Y i ω), ((i : ℝ) : EReal)

/-- Definitional unfolding of `firstCrossing`. -/
theorem firstCrossing_def {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    firstCrossing β Y ω = ⨅ (i : ℤ) (_ : -β * (i : ℝ) < Y i ω), ((i : ℝ) : EReal) := by
  rfl

/-- The last exit time `τ_β(Y) = sup { i ∈ ℕ : Y_i > β i }` valued in `EReal`. -/
noncomputable def lastExit {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) : EReal :=
  ⨆ (i : ℕ) (_ : β * (i : ℝ) < Y i ω), ((i : ℝ) : EReal)

/-- Definitional unfolding of `lastExit`. -/
theorem lastExit_def {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (ω : Ω) :
    lastExit β Y ω = ⨆ (i : ℕ) (_ : β * (i : ℝ) < Y i ω), ((i : ℝ) : EReal) := by
  rfl

/-- Characterization of the lower tail event `-(u : EReal) ≤ firstCrossing β Y ω`. -/
@[simp]
theorem firstCrossing_ge_iff {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    -(u : EReal) ≤ firstCrossing β Y ω ↔
      ∀ i : ℤ, (i : ℝ) < -u → Y i ω ≤ -β * (i : ℝ) := by
  rw [firstCrossing_def, ← EReal.coe_neg]
  simp only [le_iInf_iff, EReal.coe_le_coe_iff]
  exact ⟨fun h i hi ↦ not_lt.mp fun hlt ↦ not_le.mpr hi (h i hlt),
    fun h i hlt ↦ not_lt.mp fun hi ↦ not_le.mpr hlt (h i hi)⟩

/-- Characterization of the upper tail event `lastExit β Y ω ≤ (u : EReal)`. -/
@[simp]
theorem lastExit_le_iff {Ω : Type*} (β : ℝ) (Y : ℤ → Ω → ℝ) (u : ℝ) (ω : Ω) :
    lastExit β Y ω ≤ (u : EReal) ↔
      ∀ i : ℕ, u < (i : ℝ) → Y i ω ≤ β * (i : ℝ) := by
  rw [lastExit_def]
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]
  exact ⟨fun h i hi ↦ not_lt.mp fun hlt ↦ not_le.mpr hi (h i hlt),
    fun h i hlt ↦ not_lt.mp fun hi ↦ not_le.mpr hlt (h i hi)⟩

/-- Measurability of the event `{ω | -(u : EReal) ≤ firstCrossing β Y ω}`. -/
theorem measurableSet_firstCrossing_ge {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) {Y : ℤ → Ω → ℝ} (hY : ∀ i : ℤ, Measurable (Y i)) (u : ℝ) :
    MeasurableSet {ω | -(u : EReal) ≤ firstCrossing β Y ω} := by
  have heq : {ω | -(u : EReal) ≤ firstCrossing β Y ω} =
      ⋂ i : ℤ, ⋂ (_ : (i : ℝ) < -u), {ω | Y i ω ≤ -β * (i : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, firstCrossing_ge_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hY i) measurable_const

/-- Measurability of the event `{ω | lastExit β Y ω ≤ (u : EReal)}`. -/
theorem measurableSet_lastExit_le {Ω : Type*} [MeasurableSpace Ω]
    (β : ℝ) {Y : ℤ → Ω → ℝ} (hY : ∀ i : ℕ, Measurable (Y i)) (u : ℝ) :
    MeasurableSet {ω | lastExit β Y ω ≤ (u : EReal)} := by
  have heq : {ω | lastExit β Y ω ≤ (u : EReal)} =
      ⋂ i : ℕ, ⋂ (_ : u < (i : ℝ)), {ω | Y i ω ≤ β * (i : ℝ)} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, lastExit_le_iff]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_le (hY i) measurable_const

private theorem summable_orderStatSeq_tail {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β : ℝ} (hβ : 0 < β) (s : ℕ → ℤ) :
    (∑' n : ℕ, P {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (s n) ω}) ≠ ∞ := by
  have : IsProbabilityMeasure P := hX.isProb
  have hreal_summ : Summable (fun n : ℕ ↦
      P.real {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (s n) ω}) := by
    have hgeom : Summable (fun n : ℕ ↦
        (Nat.choose d r : ℝ) * (Real.exp (-(β ^ 2 / 2))) ^ n) := by
      refine Summable.mul_left _ (summable_geometric_of_lt_one (Real.exp_nonneg _) ?_)
      rw [Real.exp_lt_one_iff]
      exact neg_lt_zero.mpr (by positivity)
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) ?_
      (hgeom.add (summable_of_ne_finset_zero (s := {0}) (f := fun n ↦
        if n = 0 then (Nat.choose d r : ℝ) else 0) (by intro n hn; simp_all)))
    intro n
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, ↓reduceIte]
      calc
        P.real {ω | (0 : ℝ) < orderStatSeq hr₁ hrd X (s 0) ω}
            ≤ (Nat.choose d r : ℝ) * (gaussianQ 0) ^ r :=
              measureReal_orderStatSeq_gt_le_choose_mul hX hr₁ hrd (s 0) 0
        _ ≤ (Nat.choose d r : ℝ) * 1 := by
              gcongr; exact pow_le_one₀ (gaussianQ_nonneg 0) (gaussianQ_lt_one 0).le
        _ ≤ (Nat.choose d r : ℝ) + (Nat.choose d r : ℝ) := by
              linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose d r)]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      have hq : gaussianQ (β * (n : ℝ)) ≤ Real.exp (-(β ^ 2 / 2) * (n : ℝ)) := by
        calc
          gaussianQ (β * (n : ℝ))
              ≤ (1 / 2) * Real.exp (-((β * (n : ℝ)) ^ 2) / 2) :=
                gaussianQ_le_half_mul_exp_neg_sq_div_two (by positivity)
          _ ≤ Real.exp (-((β * (n : ℝ)) ^ 2) / 2) := by
                have := Real.exp_nonneg (-((β * (n : ℝ)) ^ 2) / 2); linarith
          _ ≤ Real.exp (-(β ^ 2 / 2) * (n : ℝ)) := by
                apply Real.exp_le_exp.mpr
                have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
                nlinarith [sq_nonneg β]
      have hpow_le : (gaussianQ (β * (n : ℝ))) ^ r ≤ (Real.exp (-(β ^ 2 / 2))) ^ n := by
        rw [← Real.exp_nat_mul]
        calc
          (gaussianQ (β * (n : ℝ))) ^ r
              ≤ (gaussianQ (β * (n : ℝ))) ^ 1 :=
                pow_le_pow_of_le_one (gaussianQ_nonneg _) (gaussianQ_lt_one _).le hr₁
          _ = gaussianQ (β * (n : ℝ)) := pow_one _
          _ ≤ Real.exp (-(β ^ 2 / 2) * (n : ℝ)) := hq
          _ = Real.exp ((n : ℝ) * -(β ^ 2 / 2)) := by ring_nf
      calc
        P.real {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (s n) ω}
            ≤ (Nat.choose d r : ℝ) * (gaussianQ (β * (n : ℝ))) ^ r :=
              measureReal_orderStatSeq_gt_le_choose_mul hX hr₁ hrd (s n) _
        _ ≤ (Nat.choose d r : ℝ) * (Real.exp (-(β ^ 2 / 2))) ^ n := by gcongr
        _ ≤ (Nat.choose d r : ℝ) * (Real.exp (-(β ^ 2 / 2))) ^ n +
              (if n = 0 then (Nat.choose d r : ℝ) else 0) := by simp [hn]
  have htsum_eq : (∑' n : ℕ, P {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (s n) ω}) =
      ENNReal.ofReal (∑' n : ℕ, P.real {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (s n) ω}) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hreal_summ]
    exact tsum_congr fun _ ↦ (ofReal_measureReal (measure_ne_top P _)).symm
  rw [htsum_eq]
  exact ENNReal.ofReal_ne_top

/-- For `β > 0`, the first crossing point `firstCrossing β (orderStatSeq hr₁ hrd X)` is almost
surely not `⊥`. -/
theorem firstCrossing_ae_ne_bot {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, firstCrossing β (orderStatSeq hr₁ hrd X) ω ≠ ⊥ := by
  let A : ℕ → Set Ω := fun n ↦ {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (-(n : ℤ)) ω}
  have hsub : {ω | firstCrossing β (orderStatSeq hr₁ hrd X) ω = ⊥} ⊆ limsup A atTop := by
    intro ω hbot
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    have hnot : ¬ (-((N : ℝ) : EReal) ≤ firstCrossing β (orderStatSeq hr₁ hrd X) ω) := by
      rw [Set.mem_ofPred_eq] at hbot; rw [hbot]; simp
    rw [firstCrossing_ge_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨i, hiN, hgt⟩
    have hi_neg : i < 0 := by
      have : (i : ℝ) < 0 := lt_of_lt_of_le hiN (neg_nonpos.mpr (Nat.cast_nonneg N))
      exact_mod_cast this
    refine ⟨i.natAbs, ?_, ?_⟩
    · have hi_eq : -(i.natAbs : ℤ) = i := by omega
      have h1 : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
      have : (N : ℝ) < (i.natAbs : ℝ) := by linarith
      exact Nat.le_of_lt (by exact_mod_cast this)
    · have hi_eq : -(i.natAbs : ℤ) = i := by omega
      have h1 : -((i.natAbs : ℕ) : ℝ) = (i : ℝ) := by exact_mod_cast hi_eq
      change β * (i.natAbs : ℝ) < orderStatSeq hr₁ hrd X (-(i.natAbs : ℤ)) ω
      rw [hi_eq]
      have : -β * (i : ℝ) = β * (i.natAbs : ℝ) := by rw [← h1]; ring
      rwa [← this]
  have hzero : P (limsup A atTop) = 0 :=
    measure_limsup_atTop_eq_zero (summable_orderStatSeq_tail hX hr₁ hrd hβ (fun n ↦ -(n : ℤ)))
  rw [ae_iff]; simp only [not_not]
  exact measure_mono_null hsub hzero

/-- For `β > 0`, the last exit time `lastExit β (orderStatSeq hr₁ hrd X)` is almost surely not
`⊤`. -/
theorem lastExit_ae_ne_top {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, lastExit β (orderStatSeq hr₁ hrd X) ω ≠ ⊤ := by
  let A : ℕ → Set Ω := fun n ↦ {ω | β * (n : ℝ) < orderStatSeq hr₁ hrd X (n : ℤ) ω}
  have hsub : {ω | lastExit β (orderStatSeq hr₁ hrd X) ω = ⊤} ⊆ limsup A atTop := by
    intro ω htop
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
    intro N
    have hnot : ¬ (lastExit β (orderStatSeq hr₁ hrd X) ω ≤ ((N : ℝ) : EReal)) := by
      rw [Set.mem_ofPred_eq] at htop; rw [htop]; simp
    rw [lastExit_le_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨n, hnN, hgt⟩
    exact ⟨n, Nat.le_of_lt (by exact_mod_cast hnN), hgt⟩
  have hzero : P (limsup A atTop) = 0 :=
    measure_limsup_atTop_eq_zero (summable_orderStatSeq_tail hX hr₁ hrd hβ (fun n ↦ (n : ℤ)))
  rw [ae_iff]; simp only [not_not]
  exact measure_mono_null hsub hzero

/-- For `β > 0`, the first crossing point `firstCrossing β (orderStatSeq hr₁ hrd X)` is almost
surely not `⊤`. -/
theorem firstCrossing_ae_ne_top {Ω : Type*} [MeasurableSpace Ω] {d r : ℕ}
    {X : ℤ → Fin d → Ω → ℝ} {P : Measure Ω} {r_cov : ℕ → ℝ}
    (hX : IsIndepCopyGaussianArray X P r_cov) (hr₁ : 1 ≤ r) (hrd : r ≤ d)
    {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, firstCrossing β (orderStatSeq hr₁ hrd X) ω ≠ ⊤ := by
  have : IsProbabilityMeasure P := hX.isProb
  rw [ae_iff]; simp only [not_not]
  have hle : ∀ n : ℕ,
      P.real {ω | firstCrossing β (orderStatSeq hr₁ hrd X) ω = ⊤} ≤
        (d : ℝ) * gaussianQ (β * (n : ℝ)) := by
    intro n
    have hsub : {ω | firstCrossing β (orderStatSeq hr₁ hrd X) ω = ⊤} ⊆
        ⋃ j : Fin d, {ω | X (n : ℤ) j ω ≤ -β * (n : ℝ)} := by
      intro ω htop
      rw [Set.mem_ofPred_eq] at htop
      have hle_os : orderStatSeq hr₁ hrd X (n : ℤ) ω ≤ -β * (n : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hlt_top : firstCrossing β (orderStatSeq hr₁ hrd X) ω ≤ ((n : ℝ) : EReal) := by
          rw [firstCrossing_def]
          exact iInf_le_of_le (n : ℤ) (iInf_le_of_le (by simpa using hgt) le_rfl)
        rw [htop] at hlt_top
        exact not_le.mpr (EReal.coe_lt_top (n : ℝ)) hlt_top
      rw [orderStatSeq_le_iff] at hle_os
      have hex : ∃ j : Fin d, X (n : ℤ) j ω ≤ -β * (n : ℝ) := by
        by_contra hall
        push Not at hall
        have hall_eq : (Finset.univ.filter fun j : Fin d ↦ -β * (n : ℝ) < X (n : ℤ) j ω) =
            Finset.univ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact hall j
        rw [hall_eq, Finset.card_univ, Fintype.card_fin] at hle_os
        omega
      rcases hex with ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    calc
      P.real {ω | firstCrossing β (orderStatSeq hr₁ hrd X) ω = ⊤}
          ≤ P.real (⋃ j : Fin d, {ω | X (n : ℤ) j ω ≤ -β * (n : ℝ)}) :=
            measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ j : Fin d, P.real {ω | X (n : ℤ) j ω ≤ -β * (n : ℝ)} :=
            measureReal_iUnion_fintype_le _
      _ = ∑ _j : Fin d, gaussianQ (β * (n : ℝ)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [measureReal_le_eq_one_sub_gaussianQ hX (n : ℤ) j (-β * (n : ℝ))]
            have hneg : -β * (n : ℝ) = -(β * (n : ℝ)) := by ring
            rw [hneg, gaussianQ_neg]; ring
      _ = (d : ℝ) * gaussianQ (β * (n : ℝ)) := by simp
  have htend : Tendsto (fun n : ℕ ↦ (d : ℝ) * gaussianQ (β * (n : ℝ))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ β * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hβ tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (tendsto_gaussianQ_atTop.comp hmul)
  have hreal0 : P.real {ω | firstCrossing β (orderStatSeq hr₁ hrd X) ω = ⊤} = 0 :=
    le_antisymm (ge_of_tendsto htend (Eventually.of_forall hle)) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0

/-! ### 3. Normalization Functions and Asymptotic Identities -/

/-- The primary normalization function `a_β` for the `r`-th largest of `d` sequences. -/
noncomputable def normA (d r : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt ((2 / (r : ℝ)) *
    (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
      Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))))

/-- Definitional unfolding of `normA`. -/
theorem normA_def (d r : ℕ) (β : ℝ) :
    normA d r β = Real.sqrt ((2 / (r : ℝ)) *
      (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
        Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2)))) := by
  rfl

/-- Weakly dependent boundary level `u_β(x) = (a_β + x / (r * a_β)) / β`. -/
noncomputable def normUWeak (d r : ℕ) (β x : ℝ) : ℝ :=
  (normA d r β + x / ((r : ℝ) * normA d r β)) * β⁻¹

/-- Definitional unfolding of `normUWeak`. -/
theorem normUWeak_def (d r : ℕ) (β x : ℝ) :
    normUWeak d r β x = (normA d r β + x / ((r : ℝ) * normA d r β)) * β⁻¹ := by
  rfl

/-- Applied form of `normUWeak`. -/
@[simp]
theorem normUWeak_apply (d r : ℕ) (β x : ℝ) :
    normUWeak d r β x = (normA d r β + x / ((r : ℝ) * normA d r β)) * β⁻¹ := by
  rfl

/-- Strong-dependence correlation scaling `ρ_β = γ / |log β|`. -/
noncomputable def normRho (γ β : ℝ) : ℝ :=
  γ / |Real.log β|

/-- Definitional unfolding of `normRho`. -/
theorem normRho_def (γ β : ℝ) : normRho γ β = γ / |Real.log β| := by
  rfl

/-- Applied form of `normRho`. -/
@[simp]
theorem normRho_apply (γ β : ℝ) : normRho γ β = γ / |Real.log β| := by
  rfl

/-- Strongly dependent shift function `b_β = √(1 - ρ) * a_{β / √(1 - ρ)}`. -/
noncomputable def normB (d r : ℕ) (β ρ : ℝ) : ℝ :=
  Real.sqrt (1 - ρ) * normA d r (β / Real.sqrt (1 - ρ))

/-- Definitional unfolding of `normB`. -/
theorem normB_def (d r : ℕ) (β ρ : ℝ) :
    normB d r β ρ = Real.sqrt (1 - ρ) * normA d r (β / Real.sqrt (1 - ρ)) := by
  rfl

/-- Applied form of `normB`. -/
@[simp]
theorem normB_apply (d r : ℕ) (β ρ : ℝ) :
    normB d r β ρ = Real.sqrt (1 - ρ) * normA d r (β / Real.sqrt (1 - ρ)) := by
  rfl

/-- Strongly dependent boundary level for `r = 1`: `(b_β + √ρ * x) / β`. -/
noncomputable def normUStrongOne (d : ℕ) (β ρ x : ℝ) : ℝ :=
  (normB d 1 β ρ + Real.sqrt ρ * x) * β⁻¹

/-- Definitional unfolding of `normUStrongOne`. -/
theorem normUStrongOne_def (d : ℕ) (β ρ x : ℝ) :
    normUStrongOne d β ρ x = (normB d 1 β ρ + Real.sqrt ρ * x) * β⁻¹ := by
  rfl

/-- Applied form of `normUStrongOne`. -/
@[simp]
theorem normUStrongOne_apply (d : ℕ) (β ρ x : ℝ) :
    normUStrongOne d β ρ x = (normB d 1 β ρ + Real.sqrt ρ * x) * β⁻¹ := by
  rfl

/-- Strongly dependent boundary level for `r = d`: `(b_β + √ρ * d⁻¹ * x) / β`. -/
noncomputable def normUStrongFull (d : ℕ) (β ρ x : ℝ) : ℝ :=
  (normB d d β ρ + Real.sqrt ρ * (d : ℝ)⁻¹ * x) * β⁻¹

/-- Definitional unfolding of `normUStrongFull`. -/
theorem normUStrongFull_def (d : ℕ) (β ρ x : ℝ) :
    normUStrongFull d β ρ x = (normB d d β ρ + Real.sqrt ρ * (d : ℝ)⁻¹ * x) * β⁻¹ := by
  rfl

/-- Applied form of `normUStrongFull`. -/
@[simp]
theorem normUStrongFull_apply (d : ℕ) (β ρ x : ℝ) :
    normUStrongFull d β ρ x = (normB d d β ρ + Real.sqrt ρ * (d : ℝ)⁻¹ * x) * β⁻¹ := by
  rfl

/-- Extreme-value scale sequence `a_n = √(2 r log n)` for maxima of order statistics. -/
noncomputable def maxNormA (r n : ℕ) : ℝ :=
  Real.sqrt (2 * (r : ℝ) * Real.log n)

/-- Definitional unfolding of `maxNormA`. -/
theorem maxNormA_def (r n : ℕ) : maxNormA r n = Real.sqrt (2 * (r : ℝ) * Real.log n) := by
  rfl

/-- Applied form of `maxNormA`. -/
@[simp]
theorem maxNormA_apply (r n : ℕ) : maxNormA r n = Real.sqrt (2 * (r : ℝ) * Real.log n) := by
  rfl

/-- Literal source normalization sequence `b_n` for maxima of order statistics. -/
noncomputable def maxNormBLiteral (d r n : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * maxNormA r n +
    (maxNormA r n)⁻¹ * Real.log
      ((maxNormA r n) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2))

/-- Definitional unfolding of `maxNormBLiteral`. -/
theorem maxNormBLiteral_def (d r n : ℕ) :
    maxNormBLiteral d r n =
      (r : ℝ)⁻¹ * maxNormA r n +
        (maxNormA r n)⁻¹ * Real.log
          ((maxNormA r n) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
            (2 * Real.pi) ^ (-(r : ℝ) / 2)) := by
  rfl

/-- Repaired normalization sequence `b_n` with the factor `(a_n / r)^{-r}` inside the logarithm. -/
noncomputable def maxNormBRepaired (d r n : ℕ) : ℝ :=
  (r : ℝ)⁻¹ * maxNormA r n +
    (maxNormA r n)⁻¹ * Real.log
      ((maxNormA r n / (r : ℝ)) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
        (2 * Real.pi) ^ (-(r : ℝ) / 2))

/-- Definitional unfolding of `maxNormBRepaired`. -/
theorem maxNormBRepaired_def (d r n : ℕ) :
    maxNormBRepaired d r n =
      (r : ℝ)⁻¹ * maxNormA r n +
        (maxNormA r n)⁻¹ * Real.log
          ((maxNormA r n / (r : ℝ)) ^ (-(r : ℝ)) * (Nat.choose d r : ℝ) *
            (2 * Real.pi) ^ (-(r : ℝ) / 2)) := by
  rfl

private theorem tendsto_log_inv_atTop_nhdsWithin :
    Tendsto (fun β : ℝ ↦ Real.log β⁻¹) (𝓝[>] 0) atTop :=
  Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero

private theorem tendsto_log_div_self_zero :
    Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_normA_sq_div_two_div_r_log {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    Tendsto (fun β : ℝ ↦
        ((2 / (r : ℝ)) *
          (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
            Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2)))) /
          ((2 / (r : ℝ)) * Real.log β⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hL : Tendsto (fun β : ℝ ↦ (2 / (r : ℝ)) * Real.log β⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop h2r_pos tendsto_log_inv_atTop_nhdsWithin
  have hterm1 : Tendsto (fun β : ℝ ↦
      (((r : ℝ) + 1) / 2) * (2 / (r : ℝ)) *
        (Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) / ((2 / (r : ℝ)) * Real.log β⁻¹)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_log_div_self_zero.comp hL)
  have hch_ne : (Nat.choose d r : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hrd)).ne'
  set C : ℝ := Real.log (Nat.choose d r : ℝ) +
    Real.log ((r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))
  have hC_eq : Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2)) =
      C := by
    rw [mul_assoc, Real.log_mul hch_ne (by positivity)]
  have hlim : Tendsto (fun β : ℝ ↦
      1 - (((r : ℝ) + 1) / 2) * (2 / (r : ℝ)) *
        (Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) / ((2 / (r : ℝ)) * Real.log β⁻¹)) +
        C / Real.log β⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub hterm1).add
      (tendsto_const_nhds.div_atTop tendsto_log_inv_atTop_nhdsWithin)
  refine hlim.congr' ?_
  filter_upwards [tendsto_log_inv_atTop_nhdsWithin.eventually_gt_atTop 0] with β hβlog
  rw [hC_eq]
  set L : ℝ := Real.log β⁻¹
  have hLne : L ≠ 0 := hβlog.ne'
  field_simp [h2r_pos.ne', hLne]

/-- As `β → 0⁺`, the radicand inside `normA d r β` is eventually positive, so `(normA d r β)^2`
equals the radicand. -/
theorem eventually_normA_sq_eq {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    ∀ᶠ β in 𝓝[>] (0 : ℝ), (normA d r β) ^ 2 =
      (2 / (r : ℝ)) *
        (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
          Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  filter_upwards [(tendsto_normA_sq_div_two_div_r_log hr₁ hrd).eventually
    (Ioi_mem_nhds zero_lt_one), tendsto_log_inv_atTop_nhdsWithin.eventually_gt_atTop 0]
    with β hrat hβlog
  have hnum_pos : 0 < (2 / (r : ℝ)) *
      (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
        Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))) :=
    (div_pos_iff_of_pos_right (mul_pos h2r_pos hβlog)).mp hrat
  rw [normA_def, Real.sq_sqrt hnum_pos.le]

/-- As `β → 0⁺`, `normA d r β / √((2 / r) * log β⁻¹) → 1`. -/
theorem tendsto_normA_div_sqrt_log {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    Tendsto (fun β : ℝ ↦ normA d r β / Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹))
      (𝓝[>] 0) (𝓝 1) := by
  have hsqrt : Tendsto (fun β : ℝ ↦ Real.sqrt (
      ((2 / (r : ℝ)) *
        (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
          Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2)))) /
        ((2 / (r : ℝ)) * Real.log β⁻¹))) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_sqrt.tendsto 1).comp (tendsto_normA_sq_div_two_div_r_log hr₁ hrd)
    simpa [Function.comp_def] using h
  refine hsqrt.congr' ?_
  filter_upwards [eventually_normA_sq_eq hr₁ hrd] with β hsq
  have hnum : 0 ≤ (2 / (r : ℝ)) *
      (Real.log β⁻¹ - (((r : ℝ) + 1) / 2) * Real.log ((2 / (r : ℝ)) * Real.log β⁻¹) +
        Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))) := by
    rw [← hsq]; exact sq_nonneg _
  rw [Real.sqrt_div hnum, normA_def]

/-- As `β → 0⁺`, `normA d r β → +∞`. -/
theorem tendsto_normA_atTop {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    Tendsto (normA d r) (𝓝[>] 0) atTop := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hL : Tendsto (fun β : ℝ ↦ Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop h2r_pos tendsto_log_inv_atTop_nhdsWithin)
  have hmul := Filter.Tendsto.pos_mul_atTop zero_lt_one (tendsto_normA_div_sqrt_log hr₁ hrd) hL
  refine hmul.congr' ?_
  filter_upwards [tendsto_log_inv_atTop_nhdsWithin.eventually_gt_atTop 0] with β hβlog
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (mul_pos h2r_pos hβlog)).ne'

/-- As `β → 0⁺`, `β * normA d r β → 0`. -/
theorem tendsto_beta_mul_normA_zero {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) :
    Tendsto (fun β : ℝ ↦ β * normA d r β) (𝓝[>] 0) (𝓝 0) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hlog_div : Tendsto (fun β : ℝ ↦ Real.log β⁻¹ / β⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_div_self_zero.comp tendsto_inv_nhdsGT_zero
  have hsq : Tendsto (fun β : ℝ ↦ β * Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hinner : Tendsto (fun β : ℝ ↦ (2 / (r : ℝ)) * (β * (Real.log β⁻¹ / β⁻¹)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul hlog_div)
    have hrt : Tendsto (fun β : ℝ ↦ Real.sqrt ((2 / (r : ℝ)) * (β * (Real.log β⁻¹ / β⁻¹))))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hinner
    refine hrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : 0 < β)
    have heq : (2 / (r : ℝ)) * (β * (Real.log β⁻¹ / β⁻¹)) =
        β ^ 2 * ((2 / (r : ℝ)) * Real.log β⁻¹) := by field_simp [hβ.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]
  have hprod : Tendsto (fun β : ℝ ↦
      (normA d r β / Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) *
        (β * Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_normA_div_sqrt_log hr₁ hrd).mul hsq
  refine hprod.congr' ?_
  filter_upwards [tendsto_log_inv_atTop_nhdsWithin.eventually_gt_atTop 0] with β hβlog
  set s := Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)
  have hs : s ≠ 0 := (Real.sqrt_pos.mpr (mul_pos h2r_pos hβlog)).ne'
  field_simp [hs]

/-- Exact asymptotic prefactor identity for `normUWeak d r β x`:
`C(d, r) * (2π)^(-r/2) * r⁻¹ * β⁻¹ * (β * normUWeak d r β x)^(-(r+1)) *`
`exp(-(r/2) * (β * normUWeak d r β x)^2) → exp(-x)` as `β → 0⁺`. -/
theorem tendsto_normUWeak_prefactor {d r : ℕ} (hr₁ : 1 ≤ r) (hrd : r ≤ d) (x : ℝ) :
    Tendsto (fun β : ℝ ↦
        (Nat.choose d r : ℝ) * (2 * Real.pi) ^ (-(r : ℝ) / 2) * (r : ℝ)⁻¹ * β⁻¹ *
          (β * normUWeak d r β x) ^ (-((r : ℝ) + 1)) *
          Real.exp (-(r : ℝ) / 2 * (β * normUWeak d r β x) ^ 2))
      (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2r_pos : (0 : ℝ) < 2 / (r : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (Nat.choose d r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hrd)
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ (-(r : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hC_pos : 0 < (Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2) := by
    positivity
  have hA := tendsto_normA_atTop hr₁ hrd
  have hL_sqrt : Tendsto (fun β : ℝ ↦ Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹))
      (𝓝[>] 0) atTop :=
    Real.tendsto_sqrt_atTop.comp (Tendsto.const_mul_atTop h2r_pos tendsto_log_inv_atTop_nhdsWithin)
  have hratio : Tendsto (fun β : ℝ ↦
      (normA d r β + x / ((r : ℝ) * normA d r β)) /
        Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) (𝓝[>] 0) (𝓝 1) := by
    have hrem : Tendsto (fun β : ℝ ↦
        x / ((r : ℝ) * normA d r β * Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)))
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((Tendsto.const_mul_atTop hr_pos hA).atTop_mul_atTop₀ hL_sqrt)
    have hsum : Tendsto (fun β : ℝ ↦
        normA d r β / Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹) +
          x / ((r : ℝ) * normA d r β * Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)))
        (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_normA_div_sqrt_log hr₁ hrd).add hrem
    refine hsum.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0, hL_sqrt.eventually_gt_atTop 0] with β hApos hLpos
    field_simp [hr_pos.ne', hApos.ne', hLpos.ne']
  have hpow_lim : Tendsto (fun β : ℝ ↦
      ((normA d r β + x / ((r : ℝ) * normA d r β)) /
        Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) ^ (-((r : ℝ) + 1))) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ t ^ (-((r : ℝ) + 1))) 1 :=
      Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
    simpa [Function.comp_def] using hcont.tendsto.comp hratio
  have hexp_rem : Tendsto (fun β : ℝ ↦
      Real.exp (-(x ^ 2 / (2 * (r : ℝ) * (normA d r β) ^ 2)))) (𝓝[>] 0) (𝓝 1) := by
    have hden : Tendsto (fun β : ℝ ↦ 2 * (r : ℝ) * (normA d r β) ^ 2) (𝓝[>] 0) atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      simpa [sq] using hA.atTop_mul_atTop₀ hA
    have harg : Tendsto (fun β : ℝ ↦ -(x ^ 2 / (2 * (r : ℝ) * (normA d r β) ^ 2)))
        (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop hden).neg
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
  have hlim : Tendsto (fun β : ℝ ↦
      ((normA d r β + x / ((r : ℝ) * normA d r β)) /
        Real.sqrt ((2 / (r : ℝ)) * Real.log β⁻¹)) ^ (-((r : ℝ) + 1)) *
        Real.exp (-x) * Real.exp (-(x ^ 2 / (2 * (r : ℝ) * (normA d r β) ^ 2))))
      (𝓝[>] 0) (𝓝 (Real.exp (-x))) := by
    simpa using (hpow_lim.mul tendsto_const_nhds).mul hexp_rem
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, eventually_normA_sq_eq hr₁ hrd,
    hA.eventually_gt_atTop 0, tendsto_log_inv_atTop_nhdsWithin.eventually_gt_atTop 0,
    hratio.eventually (Ioi_mem_nhds zero_lt_one)] with β (hβ : 0 < β) hAsq hApos hβlog hrat_pos
  set L : ℝ := (2 / (r : ℝ)) * Real.log β⁻¹
  have hL_pos : 0 < L := mul_pos h2r_pos hβlog
  have hsqrtL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  set A : ℝ := normA d r β
  set u : ℝ := A + x / ((r : ℝ) * A)
  have hu_pos : 0 < u := (div_pos_iff_of_pos_right hsqrtL_pos).mp hrat_pos
  have hβu : β * normUWeak d r β x = u := by
    rw [normUWeak_apply, mul_comm, inv_mul_cancel_right₀ hβ.ne']
  rw [hβu]
  have hsq_expand : -(r : ℝ) / 2 * u ^ 2 =
      -(r : ℝ) / 2 * A ^ 2 + (-x) + -(x ^ 2 / (2 * (r : ℝ) * A ^ 2)) := by
    dsimp only [u]; field_simp [hr_pos.ne', hApos.ne']; ring
  have hexp_A : -(r : ℝ) / 2 * A ^ 2 =
      -Real.log β⁻¹ + (((r : ℝ) + 1) / 2) * Real.log L -
        Real.log ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2)) := by
    rw [hAsq]; field_simp [hr_pos.ne']; ring
  have hexp_eval : Real.exp (-(r : ℝ) / 2 * A ^ 2) =
      β * (Real.sqrt L) ^ ((r : ℝ) + 1) *
        ((Nat.choose d r : ℝ) * (r : ℝ)⁻¹ * (2 * Real.pi) ^ (-(r : ℝ) / 2))⁻¹ := by
    rw [hexp_A, Real.exp_sub, Real.exp_add, Real.exp_neg, Real.exp_log (inv_pos.mpr hβ), inv_inv,
      Real.exp_log hC_pos]
    have hLpow : Real.exp ((((r : ℝ) + 1) / 2) * Real.log L) =
        (Real.sqrt L) ^ ((r : ℝ) + 1) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le, Real.rpow_def_of_pos hL_pos]
      congr 1; ring
    rw [hLpow, div_eq_mul_inv]
  have hpow_split : (u / Real.sqrt L) ^ (-((r : ℝ) + 1)) =
      u ^ (-((r : ℝ) + 1)) * (Real.sqrt L) ^ ((r : ℝ) + 1) := by
    rw [Real.div_rpow hu_pos.le hsqrtL_pos.le, Real.rpow_neg hsqrtL_pos.le, div_inv_eq_mul]
  rw [hsq_expand, Real.exp_add, Real.exp_add, hexp_eval, hpow_split]
  field_simp [hβ.ne', hC_pos.ne', hr_pos.ne', hch_pos.ne', hpi_pos.ne']

/-! ### 4. Discrete Gaussian Tail Sum Bounds and Asymptotics -/

private theorem antitoneOn_pow_exp_neg_sq {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p) :
    AntitoneOn (fun t : ℝ ↦ t ^ (-p) * Real.exp (-c * t ^ 2)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have hb0 : 0 < b := hb
  have h1 : b ^ (-p) ≤ a ^ (-p) := by
    rw [Real.rpow_neg hb0.le, Real.rpow_neg ha0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha0 p) (Real.rpow_le_rpow ha0.le hab hp)
  have h2 : Real.exp (-c * b ^ 2) ≤ Real.exp (-c * a ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (show -b ≤ a by linarith) hab])
  exact mul_le_mul h1 h2 (Real.exp_nonneg _) (Real.rpow_nonneg ha0.le _)

private theorem intervalIntegral_mul_exp_neg_sq {c a b : ℝ} (hc : 0 < c) :
    ∫ t in a..b, t * Real.exp (-c * t ^ 2) =
      (2 * c)⁻¹ * (Real.exp (-c * a ^ 2) - Real.exp (-c * b ^ 2)) := by
  let F : ℝ → ℝ := fun t ↦ -(2 * c)⁻¹ * Real.exp (-c * t ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (t * Real.exp (-c * t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -c * x ^ 2) (-c * (2 * t)) t := by
      simpa [mul_assoc] using (hasDerivAt_pow 2 t).const_mul (-c)
    convert (h1.exp.const_mul (-(2 * c)⁻¹)) using 1
    field_simp [hc.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ t * Real.exp (-c * t ^ 2)) volume a b :=
    (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; ring

private theorem continuousOn_pow_exp_neg_sq (c p : ℝ) :
    ContinuousOn (fun t : ℝ ↦ t ^ (-p) * Real.exp (-c * t ^ 2)) (Set.Ioi 0) :=
  (ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl (Set.mem_Ioi.mp ht).ne').mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).continuousOn

private theorem sum_integral_step {c p a β : ℝ} (hβ : 0 < β) (ha : 0 < a) (N : ℕ) :
    ∑ k ∈ Finset.range N,
      ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β),
        t ^ (-p) * Real.exp (-c * t ^ 2) =
      ∫ t in a..(a + (N : ℝ) * β), t ^ (-p) * Real.exp (-c * t ^ 2) := by
  have h := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ a + (k : ℝ) * β) (n := N)
    (f := fun t : ℝ ↦ t ^ (-p) * Real.exp (-c * t ^ 2)) (μ := volume) fun k _ ↦ by
      have hle : a + (k : ℝ) * β ≤ a + ((k + 1 : ℕ) : ℝ) * β := by push_cast; nlinarith
      refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1)
  simpa using h

private theorem sum_pow_exp_neg_sq_shift_le {β c p a : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hp : 0 ≤ p) (ha : 0 < a) (N : ℕ) :
    ∑ k ∈ Finset.range N, (a + ((k + 1 : ℕ) : ℝ) * β) ^ (-p) *
        Real.exp (-c * (a + ((k + 1 : ℕ) : ℝ) * β) ^ 2) ≤
      (2 * c * β)⁻¹ * a ^ (-(p + 1)) * Real.exp (-c * a ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-p) * Real.exp (-c * t ^ 2)
  have hanti : AntitoneOn f (Set.Ioi 0) := antitoneOn_pow_exp_neg_sq hc hp
  have hstep : ∀ k : ℕ,
      β * f (a + ((k + 1 : ℕ) : ℝ) * β) ≤
        ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t := fun k ↦ by
    have hle : a + (k : ℝ) * β ≤ a + ((k + 1 : ℕ) : ℝ) * β := by push_cast; nlinarith
    have hint : IntervalIntegrable f volume (a + (k : ℝ) * β) (a + ((k + 1 : ℕ) : ℝ) * β) := by
      refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1)
    calc
      β * f (a + ((k + 1 : ℕ) : ℝ) * β)
          = ∫ _t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β),
              f (a + ((k + 1 : ℕ) : ℝ) * β) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
      _ ≤ ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const hint fun t ht ↦
              hanti (Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1))
                (Set.mem_Ioi.mpr (by positivity)) ht.2
  have hN_le : a ≤ a + (N : ℝ) * β := le_add_of_nonneg_right (by positivity)
  have hintN : IntervalIntegrable f volume a (a + (N : ℝ) * β) := by
    refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hN_le]
    exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha ht.1)
  have hint_rhs : IntervalIntegrable
      (fun t : ℝ ↦ a ^ (-(p + 1)) * (t * Real.exp (-c * t ^ 2))) volume a (a + (N : ℝ) * β) :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))))).intervalIntegrable _ _
  have hmul_le : β * ∑ k ∈ Finset.range N, f (a + ((k + 1 : ℕ) : ℝ) * β) ≤
      (2 * c)⁻¹ * a ^ (-(p + 1)) * Real.exp (-c * a ^ 2) := by
    calc
      β * ∑ k ∈ Finset.range N, f (a + ((k + 1 : ℕ) : ℝ) * β)
          = ∑ k ∈ Finset.range N, β * f (a + ((k + 1 : ℕ) : ℝ) * β) := Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range N,
            ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = ∫ t in a..(a + (N : ℝ) * β), f t := sum_integral_step hβ ha N
      _ ≤ ∫ t in a..(a + (N : ℝ) * β), a ^ (-(p + 1)) * (t * Real.exp (-c * t ^ 2)) := by
            refine intervalIntegral.integral_mono_on hN_le hintN hint_rhs fun t ht ↦ ?_
            have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
            have hpow : t ^ (-p) = t ^ (-(p + 1)) * t := by
              rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
            have hpow_le : t ^ (-(p + 1)) ≤ a ^ (-(p + 1)) := by
              rw [Real.rpow_neg ht0.le, Real.rpow_neg ha.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos ha _)
                (Real.rpow_le_rpow ha.le ht.1 (by linarith))
            dsimp only [f]; rw [hpow, mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = a ^ (-(p + 1)) * ((2 * c)⁻¹ *
            (Real.exp (-c * a ^ 2) - Real.exp (-c * (a + (N : ℝ) * β) ^ 2))) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral_mul_exp_neg_sq hc]
      _ ≤ (2 * c)⁻¹ * a ^ (-(p + 1)) * Real.exp (-c * a ^ 2) := by
            have hexp_nonneg : 0 ≤ Real.exp (-c * (a + (N : ℝ) * β) ^ 2) := Real.exp_nonneg _
            have hfac : 0 ≤ a ^ (-(p + 1)) * (2 * c)⁻¹ := by positivity
            nlinarith
  have hdiv := (le_div_iff₀' hβ).mpr hmul_le
  convert hdiv using 1
  field_simp [hc.ne', hβ.ne']

private theorem summable_pow_exp_neg_sq {β c p a : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hp : 0 ≤ p) (ha : 0 < a) :
    Summable (fun k : ℕ ↦ (a + (k : ℝ) * β) ^ (-p) * Real.exp (-c * (a + (k : ℝ) * β) ^ 2)) :=
  (summable_nat_add_iff 1).mp <|
    summable_of_sum_range_le (fun _ ↦ by positivity) (sum_pow_exp_neg_sq_shift_le hβ hc hp ha)

/-- Integral-comparison upper bound for discrete Gaussian tail sums: for all `β > 0`, `c > 0`,
`p ≥ 0`, and `u > 0`, `∑' k : ℕ, ((u + k) * β)^(-p) * exp(-c * ((u + k) * β)^2)` is bounded by
`(u * β)^(-p) * exp(-c * (u * β)^2) * (1 + (2 * c * u * β^2)⁻¹)`. -/
theorem tsum_pow_exp_neg_sq_le {β c p u : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hp : 0 ≤ p) (hu : 0 < u) :
    ∑' k : ℕ, ((u + (k : ℝ)) * β) ^ (-p) * Real.exp (-c * ((u + (k : ℝ)) * β) ^ 2) ≤
      (u * β) ^ (-p) * Real.exp (-c * (u * β) ^ 2) * (1 + (2 * c * u * β ^ 2)⁻¹) := by
  set a : ℝ := u * β
  have ha : 0 < a := mul_pos hu hβ
  have hrew : (fun k : ℕ ↦
      ((u + (k : ℝ)) * β) ^ (-p) * Real.exp (-c * ((u + (k : ℝ)) * β) ^ 2)) =
      fun k : ℕ ↦ (a + (k : ℝ) * β) ^ (-p) * Real.exp (-c * (a + (k : ℝ) * β) ^ 2) := by
    ext k; simp only [a]; ring_nf
  rw [hrew]
  have hsumm := summable_pow_exp_neg_sq hβ hc hp ha
  rw [hsumm.tsum_eq_zero_add]
  have hshift_le :
      ∑' k : ℕ, (a + ((k + 1 : ℕ) : ℝ) * β) ^ (-p) *
          Real.exp (-c * (a + ((k + 1 : ℕ) : ℝ) * β) ^ 2) ≤
        (2 * c * β)⁻¹ * a ^ (-(p + 1)) * Real.exp (-c * a ^ 2) :=
    (hsumm.comp_injective Nat.succ_injective).tsum_le_of_sum_range_le
      (sum_pow_exp_neg_sq_shift_le hβ hc hp ha)
  have hzero : (a + ((0 : ℕ) : ℝ) * β) ^ (-p) * Real.exp (-c * (a + ((0 : ℕ) : ℝ) * β) ^ 2) =
      a ^ (-p) * Real.exp (-c * a ^ 2) := by simp
  rw [hzero]
  have hrhs_eq : a ^ (-p) * Real.exp (-c * a ^ 2) +
      (2 * c * β)⁻¹ * a ^ (-(p + 1)) * Real.exp (-c * a ^ 2) =
      a ^ (-p) * Real.exp (-c * a ^ 2) * (1 + (2 * c * u * β ^ 2)⁻¹) := by
    have hpow : a ^ (-(p + 1)) = a ^ (-p) * a⁻¹ := by
      rw [← Real.rpow_neg_one a, ← Real.rpow_add ha]; congr 1; ring
    rw [hpow]; dsimp only [a]; field_simp [hc.ne', hu.ne', hβ.ne']
  linarith

private theorem tsum_pow_exp_neg_sq_lower {β c p a : ℝ}
    (hβ : 0 < β) (hc : 0 < c) (hp : 0 ≤ p) (ha : 0 < a) :
    (2 * c * β)⁻¹ * (a + 1) ^ (-(p + 1)) *
        (Real.exp (-c * a ^ 2) - Real.exp (-c * (a + 1) ^ 2)) ≤
      ∑' k : ℕ, (a + (k : ℝ) * β) ^ (-p) * Real.exp (-c * (a + (k : ℝ) * β) ^ 2) := by
  let f : ℝ → ℝ := fun t ↦ t ^ (-p) * Real.exp (-c * t ^ 2)
  have hanti : AntitoneOn f (Set.Ioi 0) := antitoneOn_pow_exp_neg_sq hc hp
  set N : ℕ := Nat.ceil β⁻¹
  have h1leNβ : 1 ≤ (N : ℝ) * β := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil β⁻¹) hβ.le
    rwa [inv_mul_cancel₀ hβ.ne'] at this
  have hstep : ∀ k : ℕ,
      ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t ≤
        β * f (a + (k : ℝ) * β) := fun k ↦ by
    have hle : a + (k : ℝ) * β ≤ a + ((k + 1 : ℕ) : ℝ) * β := by push_cast; nlinarith
    have hint : IntervalIntegrable f volume (a + (k : ℝ) * β) (a + ((k + 1 : ℕ) : ℝ) * β) := by
      refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1)
    calc
      ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t
          ≤ ∫ _t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f (a + (k : ℝ) * β) :=
            intervalIntegral.integral_mono_on hle hint intervalIntegrable_const fun t ht ↦
              hanti (Set.mem_Ioi.mpr (by positivity))
                (Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1)) ht.1
      _ = β * f (a + (k : ℝ) * β) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
  have ha1 : a ≤ a + 1 := by linarith
  have ha1N : a + 1 ≤ a + (N : ℝ) * β := by linarith
  have hint_a1 : IntervalIntegrable f volume a (a + 1) := by
    refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ha1]
    exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le ha ht.1)
  have hint_1N : IntervalIntegrable f volume (a + 1) (a + (N : ℝ) * β) := by
    refine ((continuousOn_pow_exp_neg_sq c p).mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le ha1N]
    exact fun t ht ↦ Set.mem_Ioi.mpr (lt_of_lt_of_le (by positivity) ht.1)
  have hint_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (a + 1) ^ (-(p + 1)) * (t * Real.exp (-c * t ^ 2))) volume a (a + 1) :=
    (continuous_const.mul (continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2))))).intervalIntegrable _ _
  have hmul : (2 * c)⁻¹ * (a + 1) ^ (-(p + 1)) *
      (Real.exp (-c * a ^ 2) - Real.exp (-c * (a + 1) ^ 2)) ≤
      β * ∑' k : ℕ, f (a + (k : ℝ) * β) := by
    calc
      (2 * c)⁻¹ * (a + 1) ^ (-(p + 1)) *
          (Real.exp (-c * a ^ 2) - Real.exp (-c * (a + 1) ^ 2))
          = ∫ t in a..(a + 1), (a + 1) ^ (-(p + 1)) * (t * Real.exp (-c * t ^ 2)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral_mul_exp_neg_sq hc]; ring
      _ ≤ ∫ t in a..(a + 1), f t := by
            refine intervalIntegral.integral_mono_on ha1 hint_lhs hint_a1 fun t ht ↦ ?_
            have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
            have hpow : t ^ (-p) = t ^ (-(p + 1)) * t := by
              rw [← Real.rpow_add_one ht0.ne']; congr 1; ring
            have hpow_le : (a + 1) ^ (-(p + 1)) ≤ t ^ (-(p + 1)) := by
              rw [Real.rpow_neg (by positivity), Real.rpow_neg ht0.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _)
                (Real.rpow_le_rpow ht0.le ht.2 (by linarith))
            dsimp only [f]; rw [hpow, mul_assoc]
            exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ ≤ ∫ t in a..(a + (N : ℝ) * β), f t := by
            rw [← intervalIntegral.integral_add_adjacent_intervals hint_a1 hint_1N]
            have hnonneg : 0 ≤ ∫ t in (a + 1)..(a + (N : ℝ) * β), f t :=
              intervalIntegral.integral_nonneg ha1N fun t ht ↦
                mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _) (Real.exp_nonneg _)
            linarith
      _ = ∑ k ∈ Finset.range N,
            ∫ t in (a + (k : ℝ) * β)..(a + ((k + 1 : ℕ) : ℝ) * β), f t :=
            (sum_integral_step hβ ha N).symm
      _ ≤ ∑ k ∈ Finset.range N, β * f (a + (k : ℝ) * β) :=
            Finset.sum_le_sum fun k _ ↦ hstep k
      _ = β * ∑ k ∈ Finset.range N, f (a + (k : ℝ) * β) := (Finset.mul_sum _ _ _).symm
      _ ≤ β * ∑' k : ℕ, f (a + (k : ℝ) * β) := by
            gcongr
            exact (summable_pow_exp_neg_sq hβ hc hp ha).sum_le_tsum (Finset.range N)
              (fun _ _ ↦ by dsimp only [f]; positivity)
  have hdiv := (div_le_iff₀' hβ).mpr hmul
  convert hdiv using 1
  field_simp [hc.ne', hβ.ne']

/-- Exact asymptotic for discrete Gaussian tail sums: if `t₀ β → +∞` and `β * t₀ β → 0` as
`β → 0⁺`, then for any `p ≥ 0` and `c > 0`,
`(∑' k : ℕ, (t₀ β + k * β)^(-p) * exp(-c * (t₀ β + k * β)^2)) /`
`((2 * c * β)⁻¹ * (t₀ β)^(-(p + 1)) * exp(-c * (t₀ β)^2)) → 1`. -/
theorem tendsto_tsum_pow_exp_neg_sq_div {p c : ℝ} (hp : 0 ≤ p) (hc : 0 < c)
    {t₀ : ℝ → ℝ} (ht₀ : Tendsto t₀ (𝓝[>] 0) atTop)
    (hβt₀ : Tendsto (fun β : ℝ ↦ β * t₀ β) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun β : ℝ ↦
        (∑' k : ℕ, (t₀ β + (k : ℝ) * β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * β) ^ 2)) /
          ((2 * c * β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2)))
      (𝓝[>] 0) (𝓝 1) := by
  have hlower_lim : Tendsto (fun β : ℝ ↦
      (1 + (t₀ β)⁻¹) ^ (-(p + 1)) * (1 - Real.exp (-c * (2 * t₀ β + 1)))) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun β : ℝ ↦ (1 + (t₀ β)⁻¹) ^ (-(p + 1))) (𝓝[>] 0) (𝓝 1) := by
      have hbase : Tendsto (fun β : ℝ ↦ 1 + (t₀ β)⁻¹) (𝓝[>] 0) (𝓝 1) := by
        simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp ht₀)
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-(p + 1))) 1 :=
        Real.continuousAt_rpow_const 1 _ (Or.inl one_ne_zero)
      simpa [Function.comp_def] using hcont.tendsto.comp hbase
    have h2 : Tendsto (fun β : ℝ ↦ 1 - Real.exp (-c * (2 * t₀ β + 1))) (𝓝[>] 0) (𝓝 1) := by
      have harg : Tendsto (fun β : ℝ ↦ -c * (2 * t₀ β + 1)) (𝓝[>] 0) atBot := by
        have hpos : Tendsto (fun β : ℝ ↦ c * (2 * t₀ β + 1)) (𝓝[>] 0) atTop :=
          Tendsto.const_mul_atTop hc
            ((Tendsto.const_mul_atTop two_pos ht₀).atTop_add tendsto_const_nhds)
        have heq : (fun β : ℝ ↦ -c * (2 * t₀ β + 1)) = fun β ↦ -(c * (2 * t₀ β + 1)) := by
          ext β; ring
        rw [heq]
        exact tendsto_neg_atTop_atBot.comp hpos
      simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp harg)
    simpa using h1.mul h2
  have hupper_lim : Tendsto (fun β : ℝ ↦ 1 + 2 * c * (β * t₀ β)) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hβt₀)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_lim hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, ht₀.eventually_gt_atTop 0] with β (hβ : 0 < β) ha
    have hden_pos : 0 < (2 * c * β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2) := by
      positivity
    rw [le_div_iff₀ hden_pos]
    refine le_trans ?_ (tsum_pow_exp_neg_sq_lower hβ hc hp ha)
    have hpow : (1 + (t₀ β)⁻¹) ^ (-(p + 1)) * (t₀ β) ^ (-(p + 1)) = (t₀ β + 1) ^ (-(p + 1)) := by
      rw [← Real.mul_rpow (by positivity) ha.le]; congr 1; field_simp [ha.ne']
    have hexp : (1 - Real.exp (-c * (2 * t₀ β + 1))) * Real.exp (-c * (t₀ β) ^ 2) =
        Real.exp (-c * (t₀ β) ^ 2) - Real.exp (-c * (t₀ β + 1) ^ 2) := by
      rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
    have heq : (1 + (t₀ β)⁻¹) ^ (-(p + 1)) * (1 - Real.exp (-c * (2 * t₀ β + 1))) *
        ((2 * c * β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2)) =
        (2 * c * β)⁻¹ * ((1 + (t₀ β)⁻¹) ^ (-(p + 1)) * (t₀ β) ^ (-(p + 1))) *
          ((1 - Real.exp (-c * (2 * t₀ β + 1))) * Real.exp (-c * (t₀ β) ^ 2)) := by ring
    rw [heq, hpow, hexp]
  · filter_upwards [self_mem_nhdsWithin, ht₀.eventually_gt_atTop 0] with β (hβ : 0 < β) ha
    have hden_pos : 0 < (2 * c * β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2) := by
      positivity
    rw [div_le_iff₀ hden_pos]
    have hup := tsum_pow_exp_neg_sq_le (u := t₀ β / β) hβ hc hp (div_pos ha hβ)
    have hrew : (fun k : ℕ ↦
        ((t₀ β / β + (k : ℝ)) * β) ^ (-p) * Real.exp (-c * ((t₀ β / β + (k : ℝ)) * β) ^ 2)) =
        fun k : ℕ ↦ (t₀ β + (k : ℝ) * β) ^ (-p) * Real.exp (-c * (t₀ β + (k : ℝ) * β) ^ 2) := by
      ext k
      have h1 : (t₀ β / β + (k : ℝ)) * β = t₀ β + (k : ℝ) * β := by
        rw [add_mul, div_mul_cancel₀ _ hβ.ne']
      rw [h1]
    rw [hrew, div_mul_cancel₀ _ hβ.ne'] at hup
    refine le_trans hup ?_
    have hpow : (t₀ β) ^ (-p) = (t₀ β) ^ (-(p + 1)) * t₀ β := by
      rw [← Real.rpow_add_one ha.ne']; congr 1; ring
    have heq : (t₀ β) ^ (-p) * Real.exp (-c * (t₀ β) ^ 2) *
        (1 + (2 * c * (t₀ β / β) * β ^ 2)⁻¹) =
        (1 + 2 * c * (β * t₀ β)) *
          ((2 * c * β)⁻¹ * (t₀ β) ^ (-(p + 1)) * Real.exp (-c * (t₀ β) ^ 2)) := by
      rw [hpow]; field_simp [hc.ne', hβ.ne', ha.ne']; ring
    rw [heq]

end

end Papers.arxiv_2303_01088
