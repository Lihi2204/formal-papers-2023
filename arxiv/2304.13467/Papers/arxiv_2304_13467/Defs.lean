module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, "Polynomial-Time Solvers for
   the Discrete $\infty$-Optimal Transport Problems", arXiv:2304.13467 (v1),
   https://arxiv.org/abs/2304.13467v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.DiscreteSupremal
public import PaperLib.MeasureTheory.OptimalTransport.SupremalLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 1–2 Setup: $\infty$-Optimal Transport, Discrete Problems, and Constructive Argsort

Formalizes the Section 1 continuous and discrete optimal transport definitions (`OTInf`, `OTp`,
`MongeOTInf`, integral representation of `OTp`, Polish Borel attainment of `OTInf`, non-convexity
of `essSup`, and $L^p \to L^\infty$ convergence) from Meyer Scetbon (2023), together with the
discrete Kantorovich and Monge matrix problems, their canonical measure-theoretic bridges via
`PaperLib.MeasureTheory.OptimalTransport`, and the constructive $O(nm \log(nm))$
comparison-counted merge-sort procedure `argsortMatrix` (`Argsort(C)`) used in Algorithms 1 and 2.

## Main declarations

- `Papers.arxiv_2304_13467.OTInf`, `OTp`, `MongeOTInf`, `costENN`, `otInf_le_mongeOTInf`,
  `otp_eq_iInf_lintegral_rpow`, `exists_isCoupling_otInf_of_lowerSemicontinuous`,
  `exists_not_convex_essSup_coupling`, `exists_not_convex_essSup_euclideanSpace`,
  `otp_lintegral_convex_comb`, `tendsto_otp_atTop_of_lowerSemicontinuous`,
  `tendsto_otp_atTop_discrete`.
- `Papers.arxiv_2304_13467.IsPositiveSimplex`, `discreteMeasure`, `uniformMeasure`,
  `costMatrix`, `kantDiscreteObj`, `kantDiscreteOpt`, `mongeDiscreteObj`, `mongeDiscreteOpt`,
  `exists_perm_mongeDiscreteOpt`, `otInf_discreteMeasure_eq`, `mongeOTInf_uniformMeasure_eq`,
  `otInf_uniformMeasure_eq_mongeOTInf`.
- `Papers.arxiv_2304_13467.mergeLists`, `mergeSortOps`, `allGridPairs`, `argsortMatrix`,
  `argsortMatrix_length`, `argsortMatrix_nodup`, `mem_argsortMatrix`, `argsortMatrix_pairwise`,
  `argsortMatrix_mono`, `argsortMatrix_ops_le`, `prefixSupport`.

## Source correspondence

- `neurips_2023.tex` (`arXiv:2304.13467v1`), Section 1 (eqs.
  , , ) and Section 2
  ( and `Argsort(C)` setup).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13467

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Continuous Formulations: $\mathrm{OT}_\infty$, $\mathrm{OT}_p$, and $\mathcal{M}_\infty$
-/

section ContinuousSetup

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Lift a real-valued cost function `c : X × Y → ℝ` to `ℝ≥0∞` via `ENNReal.ofReal`. -/
noncomputable def costENN (c : X × Y → ℝ) : X × Y → ℝ≥0∞ :=
  fun z ↦ ENNReal.ofReal (c z)

/-- The Kantorovich $\infty$-optimal transport cost
`OT_∞(μ, ν) := inf_{γ ∈ Π(μ, ν)} γ-esssup c(x, y)`. -/
noncomputable def OTInf (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  supTransportCost c μ ν

/-- The $p$-optimal transport cost `OT_p(μ, ν) := inf_{γ ∈ Π(μ, ν)} ‖c‖_{L^p(γ)}`. -/
noncomputable def OTp (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  lpTransportCost c p μ ν

/-- The Monge $\infty$-optimal transport cost
`M_∞(μ, ν) := inf_{T#μ = ν} μ-esssup c(x, T(x))`. -/
noncomputable def MongeOTInf (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) : ℝ≥0∞ :=
  mongeSupTransportCost c μ ν

/-- Definitional unfolding of `OTInf` in terms of `MeasureTheory.supTransportCost`. -/
theorem otInf_def (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    OTInf c μ ν = supTransportCost c μ ν := rfl

/-- Definitional unfolding of `OTp` in terms of `MeasureTheory.lpTransportCost`. -/
theorem otp_def (c : X × Y → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    OTp c p μ ν = lpTransportCost c p μ ν := rfl

/-- Definitional unfolding of `MongeOTInf` in terms of `MeasureTheory.mongeSupTransportCost`. -/
theorem mongeOTInf_def (c : X × Y → ℝ≥0∞) (μ : Measure X) (ν : Measure Y) :
    MongeOTInf c μ ν = mongeSupTransportCost c μ ν := rfl

/-- For finite nonzero exponent `0 < p < ∞` and measurable cost `c`, `OTp c p μ ν` equals
`inf_{γ ∈ Π(μ, ν)} (∫⁻ z, c(z)^p dγ)^{1/p}`. -/
theorem otp_eq_iInf_lintegral_rpow {c : X × Y → ℝ≥0∞} (hc : Measurable c) {p : ℝ≥0∞}
    (hp0 : 0 < p) (hp : p ≠ ⊤) (μ : Measure X) (ν : Measure Y) :
    OTp c p μ ν =
      ⨅ (γ : Measure (X × Y)) (_ : TauCeti.IsCoupling γ μ ν),
        (∫⁻ z, c z ^ p.toReal ∂γ) ^ (1 / p.toReal) :=
  lpTransportCost_eq_iInf_lintegral_rpow hc hp0 hp μ ν

/-- Kantorovich $\infty$-OT relaxes the Monge $\infty$-OT problem: `OT_∞(μ, ν) ≤ M_∞(μ, ν)`. -/
theorem otInf_le_mongeOTInf {c : X × Y → ℝ≥0∞} (hc : Measurable c) (μ : Measure X)
    (ν : Measure Y) : OTInf c μ ν ≤ MongeOTInf c μ ν :=
  supTransportCost_le_mongeSupTransportCost hc μ ν

/-- On Euclidean spaces `ℝ^d` (`EuclideanSpace ℝ (Fin d)`), `OT_∞ ≤ M_∞` for measurable costs. -/
theorem otInf_le_mongeOTInf_euclideanSpace (d : ℕ)
    {c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hc : Measurable c)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) : OTInf c μ ν ≤ MongeOTInf c μ ν :=
  otInf_le_mongeOTInf hc μ ν

/-- **Non-convexity of `γ ↦ essSup c γ`** on the coupling polytope `Π(μ, ν)`. -/
theorem exists_not_convex_essSup_coupling :
    ∃ (μ ν : Measure ℝ) (c : ℝ × ℝ → ℝ≥0∞) (γ₁ γ₂ : Measure (ℝ × ℝ)),
      TauCeti.IsCoupling γ₁ μ ν ∧ TauCeti.IsCoupling γ₂ μ ν ∧
        (1 / 2 : ℝ≥0∞) * essSup c γ₁ + (1 / 2 : ℝ≥0∞) * essSup c γ₂ <
          essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) :=
  MeasureTheory.exists_not_convex_essSup_coupling

/-- **Non-convexity of `γ ↦ essSup c γ` in `ℝ^d` (`d ≥ 1`)** using two Dirac points `0` and `e₀`.
-/
theorem exists_not_convex_essSup_euclideanSpace {d : ℕ} (hd : 0 < d) :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
      (c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
      (γ₁ γ₂ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))),
      TauCeti.IsCoupling γ₁ μ ν ∧ TauCeti.IsCoupling γ₂ μ ν ∧
        (1 / 2 : ℝ≥0∞) * essSup c γ₁ + (1 / 2 : ℝ≥0∞) * essSup c γ₂ <
          essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := by
  let idx0 : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single idx0 1
  let W₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then (2 : ℝ)⁻¹ else 0
  let W₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i ≠ j then (2 : ℝ)⁻¹ else 0
  have hW₁ : IsDiscreteCoupling (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) W₁ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₁],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, W₁],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, W₁]⟩
  have hW₂ : IsDiscreteCoupling (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) W₂ := by
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [W₂],
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two, W₂],
      fun j ↦ by fin_cases j <;> norm_num [Fin.sum_univ_two, W₂]⟩
  let x : Fin 2 → EuclideanSpace ℝ (Fin d) := ![0, e₀]
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := finiteProbMeasure x (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹)
  let c : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun p ↦ edist p.1 p.2
  let γ₁ := discreteCouplingMeasure x x W₁
  let γ₂ := discreteCouplingMeasure x x W₂
  have hγ₁ : TauCeti.IsCoupling γ₁ μ μ := isCoupling_discreteCouplingMeasure x x hW₁
  have hγ₂ : TauCeti.IsCoupling γ₂ μ μ := isCoupling_discreteCouplingMeasure x x hW₂
  have he₁ : essSup c γ₁ = 0 := by
    rw [essSup_discreteCouplingMeasure]
    refine le_antisymm (iSup₂_le fun ⟨i, j⟩ hij ↦ ?_) bot_le
    fin_cases i <;> fin_cases j <;> simp_all [W₁, c, x]
  have he₀_nn : ‖e₀‖₊ = 1 := NNReal.eq (by simp [e₀])
  have he₂ : essSup c γ₂ ≤ 1 := by
    rw [essSup_discreteCouplingMeasure]
    refine iSup₂_le fun ⟨i, j⟩ hij ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [W₂] at hij
    · simp [c, x, edist_zero_left, he₀_nn]
    · simp [c, x, edist_zero_right, eNorm_eq_nnNorm, he₀_nn]
    · simp [W₂] at hij
  have hmid : (1 : ℝ≥0∞) ≤ essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := by
    by_contra hlt
    push Not at hlt
    have hae := ae_iff.1
      (ENNReal.ae_le_essSup c (μ := (1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂))
    have hpt : (0, e₀) ∈ {p | ¬ c p ≤ essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂)} := by
      simpa [c, edist_zero_left, he₀_nn] using hlt
    have hzero : ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) {(0, e₀)} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.2 hpt) hae
    have hγ₂_eval : γ₂ {(0, e₀)} =
        ∑ p : Fin 2 × Fin 2, ENNReal.ofReal (W₂ p.1 p.2) *
          ({(0, e₀)} : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).indicator
            1 (x p.1, x p.2) := by
      dsimp only [γ₂]
      rw [discreteCouplingMeasure_eq_finiteProbMeasure,
        finiteProbMeasure_apply_of_measurableSingletonClass]
    have hγ₂_pos : 0 < γ₂ {(0, e₀)} := by
      rw [hγ₂_eval]
      let f : Fin 2 × Fin 2 → ℝ≥0∞ := fun p ↦
        ENNReal.ofReal (W₂ p.1 p.2) *
          ({(0, e₀)} : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))).indicator
            1 (x p.1, x p.2)
      have hterm : (0 : ℝ≥0∞) < f (0, 1) := by
        simp [f, W₂, x]
      exact hterm.trans_le (Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le) (Finset.mem_univ _))
    have hpos : 0 < ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) {(0, e₀)} := by
      have hmul : (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) * γ₂ {(0, e₀)} :=
        ENNReal.mul_pos (by simp) hγ₂_pos.ne'
      exact hmul.trans_le (by simp)
    exact hpos.ne' hzero
  exact ⟨μ, μ, c, γ₁, γ₂, hγ₁, hγ₂, by
    calc (1 / 2 : ℝ≥0∞) * essSup c γ₁ + (1 / 2 : ℝ≥0∞) * essSup c γ₂
        ≤ (1 / 2 : ℝ≥0∞) * 0 + (1 / 2 : ℝ≥0∞) * 1 := by gcongr; exact he₁.le
      _ = (1 / 2 : ℝ≥0∞) := by simp
      _ < 1 := ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
      _ ≤ essSup c ((1 / 2 : ℝ≥0∞) • γ₁ + (1 / 2 : ℝ≥0∞) • γ₂) := hmid⟩

/-- Power-integral objective of `OT_p` is affine under convex combinations of couplings, in contrast
to `essSup`. -/
theorem otp_lintegral_convex_comb {μ : Measure X} {ν : Measure Y} {π₁ π₂ : Measure (X × Y)}
    (hπ₁ : TauCeti.IsCoupling π₁ μ ν) (hπ₂ : TauCeti.IsCoupling π₂ μ ν)
    {a b : ℝ≥0} (hab : a + b = 1) (c : X × Y → ℝ≥0∞) (q : ℝ) :
    TauCeti.IsCoupling (a • π₁ + b • π₂) μ ν ∧
      ∫⁻ z, c z ^ q ∂(a • π₁ + b • π₂) =
        (a : ℝ≥0∞) * ∫⁻ z, c z ^ q ∂π₁ + (b : ℝ≥0∞) * ∫⁻ z, c z ^ q ∂π₂ :=
  lintegral_convex_comb_coupling hπ₁ hπ₂ hab c q

/-- Attainment of `OTInf c μ ν` by an optimal coupling on Polish Borel spaces for lower
semicontinuous costs and finite marginals admitting a coupling. -/
theorem exists_isCoupling_otInf_of_lowerSemicontinuous
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] (hcoup : ∃ γ, TauCeti.IsCoupling γ μ ν) :
    ∃ γ, TauCeti.IsCoupling γ μ ν ∧ essSup c γ = OTInf c μ ν :=
  exists_isCoupling_supTransportCost_eq_of_lowerSemicontinuous hc μ ν hcoup

/-- Convergence `OT_p(μ, ν) → OT_∞(μ, ν)` as `p → ∞` for lower semicontinuous costs on Polish
Borel spaces (including `ℝ^d`). -/
theorem tendsto_otp_atTop_of_lowerSemicontinuous
    [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] :
    Tendsto (fun p : ℝ≥0 ↦ OTp c p μ ν) atTop (𝓝 (OTInf c μ ν)) :=
  tendsto_lpTransportCost_atTop_of_lowerSemicontinuous hc μ ν

/-- Convergence `OT_p(μ, ν) → OT_∞(μ, ν)` as `p → ∞` for arbitrary discrete probability measures
and arbitrary costs. -/
theorem tendsto_otp_atTop_discrete {ι κ : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (x : ι → X) (y : κ → Y) {w : ι → ℝ} {v : κ → ℝ} (hw : IsWeightVec w) (hv : IsWeightVec v)
    (c : X × Y → ℝ≥0∞) :
    Tendsto (fun p : ℝ≥0 ↦ OTp c p (finiteProbMeasure x w) (finiteProbMeasure y v))
      atTop (𝓝 (OTInf c (finiteProbMeasure x w) (finiteProbMeasure y v))) :=
  tendsto_lpTransportCost_atTop_finiteProbMeasure x y hw hv c

end ContinuousSetup

/-! ### 2. Discrete Matrix Setup, Marginals in $\Delta_n^+$, and Canonical Bridges -/

section DiscreteSetup

/-- The positive probability simplex `Δ_n^+`: vectors `a : Fin n → ℝ` with strictly positive
entries summing to `1`. -/
def IsPositiveSimplex {n : ℕ} (a : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < a i) ∧ ∑ i : Fin n, a i = 1

/-- Definitional characterization of `IsPositiveSimplex`. -/
@[simp] theorem isPositiveSimplex_iff {n : ℕ} (a : Fin n → ℝ) :
    IsPositiveSimplex a ↔ (∀ i : Fin n, 0 < a i) ∧ ∑ i : Fin n, a i = 1 := Iff.rfl

/-- Every vector in the positive simplex `Δ_n^+` is a canonical `MeasureTheory.IsWeightVec`. -/
theorem IsPositiveSimplex.isWeightVec {n : ℕ} {a : Fin n → ℝ} (ha : IsPositiveSimplex a) :
    IsWeightVec a :=
  ⟨fun i ↦ (ha.1 i).le, ha.2⟩

/-- The uniform weight vector `(1/n, …, 1/n)` lies in `Δ_n^+` whenever `n ≥ 1`. -/
theorem isPositiveSimplex_uniform {n : ℕ} [NeZero n] :
    IsPositiveSimplex (fun _ : Fin n ↦ (n : ℝ)⁻¹) := by
  refine ⟨fun _ ↦ inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)), ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, NeZero.ne n]

/-- Finite discrete measure `∑ i, a_i δ_{x_i}` built from `MeasureTheory.finiteProbMeasure`. -/
noncomputable def discreteMeasure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin n → X) (a : Fin n → ℝ) : Measure X :=
  finiteProbMeasure x a

/-- Uniform discrete probability measure `(1/n) ∑ i, δ_{x_i}`. -/
noncomputable def uniformMeasure {X : Type*} [MeasurableSpace X] {n : ℕ}
    (x : Fin n → X) : Measure X :=
  uniformProbMeasure x

/-- Cost matrix `C_{i, j} := c (x_i, y_j)` induced by cost `c` on finite supports `x`, `y`. -/
def costMatrix {X Y : Type*} {n m : ℕ} (c : X × Y → ℝ) (x : Fin n → X) (y : Fin m → Y) :
    Fin n → Fin m → ℝ :=
  fun i j ↦ c (x i, y j)

/-- Objective `max_{(i,j) : P_{i,j} > 0} C_{i, j}` of discrete coupling `P`. -/
noncomputable def kantDiscreteObj {n m : ℕ} (C : Fin n → Fin m → ℝ) (P : Fin n → Fin m → ℝ) : ℝ :=
  discreteSupCost C P

/-- Optimal value of the general discrete Kantorovich $\infty$-OT problem. -/
noncomputable def kantDiscreteOpt {n m : ℕ} (C : Fin n → Fin m → ℝ) (a : Fin n → ℝ)
    (b : Fin m → ℝ) : ℝ :=
  sInf ((discreteSupCost C) '' {P : Fin n → Fin m → ℝ | IsDiscreteCoupling a b P})

/-- Objective `max_{1 ≤ i ≤ n} C_{i, σ(i)}` of the discrete Monge problem. -/
noncomputable def mongeDiscreteObj {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ℝ :=
  mongeSupCost C σ

/-- Optimal value `min_{σ ∈ S_n} max_i C_{i, σ(i)}` of the discrete Monge $\infty$-OT problem. -/
noncomputable def mongeDiscreteOpt {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) : ℝ :=
  minMongeSupCost C

/-- Well-posedness of the discrete Monge $\infty$-OT problem: at least one permutation `σ ∈ S_n`
attains `mongeDiscreteOpt C`. -/
theorem exists_perm_mongeDiscreteOpt {n : ℕ} [NeZero n] (C : Fin n → Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), mongeDiscreteObj C σ = mongeDiscreteOpt C :=
  exists_perm_mongeSupCost_eq_minMongeSupCost C

/-- Exact bridge between continuous `OTInf` on discrete measures and `kantDiscreteOpt`. -/
theorem otInf_discreteMeasure_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n m : ℕ}
    (x : Fin n → X) (y : Fin m → Y) {a : Fin n → ℝ} {b : Fin m → ℝ}
    (ha : IsWeightVec a) (hb : IsWeightVec b) {c : X × Y → ℝ}
    (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    OTInf (costENN c) (discreteMeasure x a) (discreteMeasure y b) =
      ENNReal.ofReal (kantDiscreteOpt (costMatrix c x y) a b) :=
  supTransportCost_finiteProbMeasure_ofReal_eq x y ha hb hc

/-- Exact bridge between continuous `MongeOTInf` on injective uniform measures and
`mongeDiscreteOpt`. -/
theorem mongeOTInf_uniformMeasure_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {n : ℕ} [NeZero n]
    {x : Fin n → X} (hx : Function.Injective x) (y : Fin n → Y) (c : X × Y → ℝ) :
    MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) =
      ENNReal.ofReal (mongeDiscreteOpt (costMatrix c x y)) :=
  mongeSupTransportCost_uniformProbMeasure_ofReal_eq hx y c

/-- Exact equivalence between uniform `OTInf` and uniform `MongeOTInf` via Birkhoff's theorem. -/
theorem otInf_uniformMeasure_eq_mongeOTInf {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {n : ℕ} [NeZero n] {x : Fin n → X} (hx : Function.Injective x) (y : Fin n → Y)
    {c : X × Y → ℝ} (hc : ∀ i j, 0 ≤ c (x i, y j)) :
    OTInf (costENN c) (uniformMeasure x) (uniformMeasure y) =
      MongeOTInf (costENN c) (uniformMeasure x) (uniformMeasure y) :=
  supTransportCost_uniformProbMeasure_eq_mongeSupTransportCost hx y hc

end DiscreteSetup

/-! ### 3. Constructive Operation-Counted Merge Sort `argsortMatrix` and Prefix Supports -/

section Argsort

/-- Merge two sorted lists under Boolean comparator `le`, counting comparisons in `ops`. -/
def mergeLists {α : Type*} (le : α → α → Bool) :
    List α → List α → ℕ → List α × ℕ
  | [], ys, ops => (ys, ops)
  | xs, [], ops => (xs, ops)
  | x :: xs, y :: ys, ops =>
      if le x y then
        let r := mergeLists le xs (y :: ys) (ops + 1)
        (x :: r.1, r.2)
      else
        let r := mergeLists le (x :: xs) ys (ops + 1)
        (y :: r.1, r.2)

private lemma mergeLists_perm {α : Type*} (le : α → α → Bool) :
    ∀ (xs ys : List α) (ops : ℕ), (mergeLists le xs ys ops).1.Perm (xs ++ ys)
  | [], ys, _ => by simp [mergeLists]
  | x :: xs, [], _ => by simp [mergeLists]
  | x :: xs, y :: ys, ops => by
    unfold mergeLists
    split_ifs
    · exact List.Perm.cons x (mergeLists_perm le xs (y :: ys) (ops + 1))
    · have ih := mergeLists_perm le (x :: xs) ys (ops + 1)
      exact (List.Perm.cons y ih).trans List.perm_middle.symm

private lemma mergeLists_ops_le {α : Type*} (le : α → α → Bool) :
    ∀ (xs ys : List α) (ops : ℕ),
      (mergeLists le xs ys ops).2 ≤ ops + xs.length + ys.length
  | [], ys, ops => by unfold mergeLists; omega
  | x :: xs, [], ops => by unfold mergeLists; omega
  | x :: xs, y :: ys, ops => by
    unfold mergeLists
    split_ifs
    · have ih := mergeLists_ops_le le xs (y :: ys) (ops + 1)
      simp only [List.length_cons] at ih ⊢
      omega
    · have ih := mergeLists_ops_le le (x :: xs) ys (ops + 1)
      simp only [List.length_cons] at ih ⊢
      omega

private lemma mergeLists_pairwise {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true) :
    ∀ (xs ys : List α) (ops : ℕ),
      xs.Pairwise (fun a b ↦ le a b = true) → ys.Pairwise (fun a b ↦ le a b = true) →
      (mergeLists le xs ys ops).1.Pairwise (fun a b ↦ le a b = true)
  | [], ys, _, _, hys => by simpa [mergeLists] using hys
  | x :: xs, [], _, hxs, _ => by simpa [mergeLists] using hxs
  | x :: xs, y :: ys, ops, hxs, hys => by
    unfold mergeLists
    have hx_pair := List.pairwise_cons.mp hxs
    have hy_pair := List.pairwise_cons.mp hys
    split_ifs with hxy
    · have ih := mergeLists_pairwise le htot htrans xs (y :: ys) (ops + 1) hx_pair.2 hys
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
      rcases List.mem_append.mp ((mergeLists_perm le xs (y :: ys) (ops + 1)).mem_iff.mp hz) with
        hz1 | hz2
      · exact hx_pair.1 z hz1
      · rcases List.mem_cons.mp hz2 with rfl | hz3
        · exact hxy
        · exact htrans x y z hxy (hy_pair.1 z hz3)
    · have hyx : le y x = true := (htot x y).resolve_left (by simp [hxy])
      have ih := mergeLists_pairwise le htot htrans (x :: xs) ys (ops + 1) hxs hy_pair.2
      refine List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, ih⟩
      rcases List.mem_append.mp ((mergeLists_perm le (x :: xs) ys (ops + 1)).mem_iff.mp hz) with
        hz1 | hz2
      · rcases List.mem_cons.mp hz1 with rfl | hz3
        · exact hyx
        · exact htrans y x z hyx (hx_pair.1 z hz3)
      · exact hy_pair.1 z hz2

/-- Top-down binary merge sort with explicit operation counter `ops`. -/
def mergeSortOps {α : Type*} (le : α → α → Bool) (l : List α) (ops : ℕ) : List α × ℕ :=
  if l.length < 2 then (l, ops)
  else
    let mid := l.length / 2
    let left := l.take mid
    let right := l.drop mid
    let r1 := mergeSortOps le left ops
    let r2 := mergeSortOps le right r1.2
    mergeLists le r1.1 r2.1 (r2.2 + l.length)
termination_by l.length
decreasing_by
  · simp only [List.length_take]; omega
  · simp only [List.length_drop]; omega

private lemma mergeSortOps_perm {α : Type*} (le : α → α → Bool) (l : List α) (ops : ℕ) :
    (mergeSortOps le l ops).1.Perm l := by
  unfold mergeSortOps
  split_ifs with hlen
  · exact List.Perm.refl l
  · set mid := l.length / 2
    set left := l.take mid
    set right := l.drop mid
    have hlt1 : left.length < l.length := by simp [left, mid]; omega
    have hlt2 : right.length < l.length := by simp [right, mid]; omega
    have ih1 := mergeSortOps_perm le left ops
    have ih2 := mergeSortOps_perm le right (mergeSortOps le left ops).2
    have hpm := mergeLists_perm le (mergeSortOps le left ops).1
      (mergeSortOps le right (mergeSortOps le left ops).2).1
      ((mergeSortOps le right (mergeSortOps le left ops).2).2 + l.length)
    exact hpm.trans ((ih1.append ih2).trans (by simp [left, right, List.take_append_drop]))
termination_by l.length

private lemma mergeSortOps_pairwise {α : Type*} (le : α → α → Bool)
    (htot : ∀ a b, le a b = true ∨ le b a = true)
    (htrans : ∀ a b c, le a b = true → le b c = true → le a c = true)
    (l : List α) (ops : ℕ) :
    (mergeSortOps le l ops).1.Pairwise (fun a b ↦ le a b = true) := by
  unfold mergeSortOps
  split_ifs with hlen
  · cases l with
    | nil => simp
    | cons _ tl =>
      cases tl with
      | nil => simp
      | cons _ _ => simp at hlen
  · set mid := l.length / 2
    set left := l.take mid
    set right := l.drop mid
    have hlt1 : left.length < l.length := by simp [left, mid]; omega
    have hlt2 : right.length < l.length := by simp [right, mid]; omega
    have ih1 := mergeSortOps_pairwise le htot htrans left ops
    have ih2 := mergeSortOps_pairwise le htot htrans right (mergeSortOps le left ops).2
    exact mergeLists_pairwise le htot htrans _ _ _ ih1 ih2
termination_by l.length

private lemma clog_two_half_add_one_le {N : ℕ} (hN : 2 ≤ N) :
    Nat.clog 2 (N / 2) + 1 ≤ Nat.clog 2 N ∧ Nat.clog 2 (N - N / 2) + 1 ≤ Nat.clog 2 N := by
  have hc_pos : 0 < Nat.clog 2 N := Nat.clog_pos (by decide) (by omega)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hc_pos.ne'
  have hle_pow : N ≤ 2 ^ (k + 1) := (Nat.clog_le_iff_le_pow (by decide)).mp hk.le
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [hpow] at hle_pow
  have h1 : N / 2 ≤ 2 ^ k := by omega
  have h2 : N - N / 2 ≤ 2 ^ k := by omega
  have hc1 := (Nat.clog_le_iff_le_pow (by decide)).mpr h1
  have hc2 := (Nat.clog_le_iff_le_pow (by decide)).mpr h2
  omega

private lemma mergeSortOps_ops_le {α : Type*} (le : α → α → Bool) (l : List α) (ops : ℕ) :
    (mergeSortOps le l ops).2 ≤ ops + 2 * l.length * Nat.clog 2 l.length := by
  unfold mergeSortOps
  split_ifs with hlen
  · omega
  · have hN : 2 ≤ l.length := Nat.le_of_not_lt hlen
    set mid := l.length / 2
    set left := l.take mid
    set right := l.drop mid
    have hlt1 : left.length < l.length := by simp [left, mid]; omega
    have hlt2 : right.length < l.length := by simp [right, mid]; omega
    have hlen1 : left.length = l.length / 2 := by simp [left, mid]; omega
    have hlen2 : right.length = l.length - l.length / 2 := by simp [right, mid]
    have hsum_len : left.length + right.length = l.length := by omega
    have ih1 := mergeSortOps_ops_le le left ops
    have ih2 := mergeSortOps_ops_le le right (mergeSortOps le left ops).2
    have hm := mergeLists_ops_le le (mergeSortOps le left ops).1
      (mergeSortOps le right (mergeSortOps le left ops).2).1
      ((mergeSortOps le right (mergeSortOps le left ops).2).2 + l.length)
    have hplen1 : (mergeSortOps le left ops).1.length = left.length :=
      (mergeSortOps_perm le left ops).length_eq
    have hplen2 :
        (mergeSortOps le right (mergeSortOps le left ops).2).1.length = right.length :=
      (mergeSortOps_perm le right (mergeSortOps le left ops).2).length_eq
    obtain ⟨hc1, hc2⟩ := clog_two_half_add_one_le hN
    rw [← hlen1] at hc1
    rw [← hlen2] at hc2
    have hcl1 : 2 * left.length * Nat.clog 2 left.length ≤
        2 * left.length * (Nat.clog 2 l.length - 1) := by
      gcongr; omega
    have hcl2 : 2 * right.length * Nat.clog 2 right.length ≤
        2 * right.length * (Nat.clog 2 l.length - 1) := by
      gcongr; omega
    have hclog_pos : 1 ≤ Nat.clog 2 l.length := Nat.clog_pos (by decide) (by omega)
    change (mergeLists le (mergeSortOps le left ops).1
        (mergeSortOps le right (mergeSortOps le left ops).2).1
        ((mergeSortOps le right (mergeSortOps le left ops).2).2 + l.length)).2 ≤
      ops + 2 * l.length * Nat.clog 2 l.length
    calc (mergeLists le (mergeSortOps le left ops).1
          (mergeSortOps le right (mergeSortOps le left ops).2).1
          ((mergeSortOps le right (mergeSortOps le left ops).2).2 + l.length)).2
        ≤ (mergeSortOps le right (mergeSortOps le left ops).2).2 +
            l.length + left.length + right.length := by
          omega
      _ ≤ (mergeSortOps le left ops).2 + 2 * right.length * Nat.clog 2 right.length +
            2 * l.length := by
          omega
      _ ≤ ops + 2 * left.length * Nat.clog 2 left.length +
            2 * right.length * Nat.clog 2 right.length + 2 * l.length := by
          omega
      _ ≤ ops + 2 * left.length * (Nat.clog 2 l.length - 1) +
            2 * right.length * (Nat.clog 2 l.length - 1) + 2 * l.length := by
          omega
      _ = ops + 2 * l.length * (Nat.clog 2 l.length - 1 + 1) := by
          rw [← hsum_len]; ring
      _ = ops + 2 * l.length * Nat.clog 2 l.length := by
          rw [Nat.sub_add_cancel hclog_pos]
termination_by l.length

/-- Enumerate all pairs `(i, j) ∈ Fin n × Fin m` in row-major order. -/
def allGridPairs (n m : ℕ) : List (Fin n × Fin m) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange m).map fun j ↦ (i, j)

@[simp] theorem allGridPairs_length (n m : ℕ) : (allGridPairs n m).length = n * m := by
  simp [allGridPairs, List.length_flatMap]

@[simp] theorem mem_allGridPairs (n m : ℕ) (p : Fin n × Fin m) : p ∈ allGridPairs n m := by
  simp [allGridPairs]

/-- `allGridPairs n m` enumerates every coordinate pair in `Fin n × Fin m` without duplicates. -/
theorem allGridPairs_nodup (n m : ℕ) : (allGridPairs n m).Nodup := by
  dsimp only [allGridPairs]
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact (List.nodup_finRange m).map fun j₁ j₂ h ↦ (Prod.mk.inj h).2
  · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne ↦ ?_
    intro x hx₁ hx₂
    simp only [List.mem_map, List.mem_finRange, true_and] at hx₁ hx₂
    obtain ⟨j₁, hj₁⟩ := hx₁
    obtain ⟨j₂, hj₂⟩ := hx₂
    exact hne (Prod.mk.inj (hj₁.trans hj₂.symm)).1

/-- Constructive `Argsort(C)` sorting all `n * m` index pairs `(i, j)` of `C : Fin n → Fin m → ℝ`
in non-decreasing order with an explicit `O(nm log(nm))` algebraic operation counter. -/
noncomputable def argsortMatrix {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    List (Fin n × Fin m) × ℕ :=
  let _ : DecidablePred (fun p : (Fin n × Fin m) × (Fin n × Fin m) ↦
      C p.1.1 p.1.2 ≤ C p.2.1 p.2.2) := fun _ ↦ Classical.propDecidable _
  let pairs := allGridPairs n m
  mergeSortOps (fun p q ↦ decide (C p.1 p.2 ≤ C q.1 q.2)) pairs (n * m)

/-- Output length of `argsortMatrix C` equals `n * m`. -/
theorem argsortMatrix_length {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    (argsortMatrix C).1.length = n * m := by
  dsimp only [argsortMatrix]
  exact ((mergeSortOps_perm _ _ _).length_eq).trans (allGridPairs_length n m)

/-- Every index pair `(i, j) : Fin n × Fin m` appears in `(argsortMatrix C).1`. -/
@[simp] theorem mem_argsortMatrix {n m : ℕ} (C : Fin n → Fin m → ℝ) (p : Fin n × Fin m) :
    p ∈ (argsortMatrix C).1 := by
  dsimp only [argsortMatrix]
  exact (mergeSortOps_perm _ _ _).mem_iff.mpr (mem_allGridPairs n m p)

/-- The sorted index list `(argsortMatrix C).1` contains no duplicates. -/
theorem argsortMatrix_nodup {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    (argsortMatrix C).1.Nodup := by
  dsimp only [argsortMatrix]
  exact (mergeSortOps_perm _ _ _).nodup_iff.mpr (allGridPairs_nodup n m)

/-- Pairwise non-decreasing ordering of `(argsortMatrix C).1`. -/
theorem argsortMatrix_pairwise {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    (argsortMatrix C).1.Pairwise fun a b ↦ C a.1 a.2 ≤ C b.1 b.2 := by
  let _ : DecidablePred (fun p : (Fin n × Fin m) × (Fin n × Fin m) ↦
      C p.1.1 p.1.2 ≤ C p.2.1 p.2.2) := fun _ ↦ Classical.propDecidable _
  change (mergeSortOps (fun p q ↦ decide (C p.1 p.2 ≤ C q.1 q.2))
    (allGridPairs n m) (n * m)).1.Pairwise fun a b ↦ C a.1 a.2 ≤ C b.1 b.2
  have hpw := mergeSortOps_pairwise
    (fun p q : Fin n × Fin m ↦ decide (C p.1 p.2 ≤ C q.1 q.2))
    (fun a b ↦ by
      rcases le_total (C a.1 a.2) (C b.1 b.2) with h | h
      · exact Or.inl (decide_eq_true h)
      · exact Or.inr (decide_eq_true h))
    (fun a b c hab hbc ↦ decide_eq_true ((of_decide_eq_true hab).trans (of_decide_eq_true hbc)))
    (allGridPairs n m) (n * m)
  exact hpw.imp fun h ↦ of_decide_eq_true h

/-- Index monotonicity of `(argsortMatrix C).1`: `j₁ ≤ j₂` implies
`C pairs[j₁].1 pairs[j₁].2 ≤ C pairs[j₂].1 pairs[j₂].2`. -/
theorem argsortMatrix_mono {n m : ℕ} (C : Fin n → Fin m → ℝ) {j₁ j₂ : ℕ}
    (hle : j₁ ≤ j₂) (hj₂ : j₂ < (argsortMatrix C).1.length) :
    C (argsortMatrix C).1[j₁].1 (argsortMatrix C).1[j₁].2 ≤
      C (argsortMatrix C).1[j₂].1 (argsortMatrix C).1[j₂].2 := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp (argsortMatrix_pairwise C)) j₁ j₂ (by omega) hj₂ hlt

/-- Explicit `O(nm log(nm))` algebraic operation bound for `argsortMatrix C`. -/
theorem argsortMatrix_ops_le {n m : ℕ} (C : Fin n → Fin m → ℝ) :
    (argsortMatrix C).2 ≤ n * m + 2 * (n * m) * Nat.clog 2 (n * m) := by
  let _ : DecidablePred (fun p : (Fin n × Fin m) × (Fin n × Fin m) ↦
      C p.1.1 p.1.2 ≤ C p.2.1 p.2.2) := fun _ ↦ Classical.propDecidable _
  change (mergeSortOps (fun p q ↦ decide (C p.1 p.2 ≤ C q.1 q.2))
    (allGridPairs n m) (n * m)).2 ≤ n * m + 2 * (n * m) * Nat.clog 2 (n * m)
  have hle := mergeSortOps_ops_le
    (fun p q : Fin n × Fin m ↦ decide (C p.1 p.2 ≤ C q.1 q.2)) (allGridPairs n m) (n * m)
  rwa [allGridPairs_length] at hle

/-- Binary prefix indicator matrix `P_temp` supported on the first `k` sorted pairs of `pairs`.
-/
def prefixSupport {n m : ℕ} (pairs : List (Fin n × Fin m)) (k : ℕ) : Fin n → Fin m → ℝ :=
  fun i j ↦ if (i, j) ∈ pairs.take k then 1 else 0

/-- Entries of `prefixSupport pairs k` are either `0` or `1` (hence nonnegative). -/
theorem prefixSupport_nonneg {n m : ℕ} (pairs : List (Fin n × Fin m)) (k : ℕ)
    (i : Fin n) (j : Fin m) : 0 ≤ prefixSupport pairs k i j := by
  dsimp only [prefixSupport]
  split_ifs <;> norm_num

/-- Strict positivity of `prefixSupport pairs k i j` characterizes membership in `pairs.take k`.
-/
@[simp] theorem prefixSupport_pos_iff {n m : ℕ} (pairs : List (Fin n × Fin m)) (k : ℕ)
    (i : Fin n) (j : Fin m) : 0 < prefixSupport pairs k i j ↔ (i, j) ∈ pairs.take k := by
  dsimp only [prefixSupport]
  split_ifs <;> simp [*]

/-- Vanishing of `prefixSupport pairs k i j` characterizes non-membership in `pairs.take k`. -/
@[simp] theorem prefixSupport_eq_zero_iff {n m : ℕ} (pairs : List (Fin n × Fin m)) (k : ℕ)
    (i : Fin n) (j : Fin m) : prefixSupport pairs k i j = 0 ↔ (i, j) ∉ pairs.take k := by
  dsimp only [prefixSupport]
  split_ifs <;> simp [*]

end Argsort

end Papers.arxiv_2304_13467
