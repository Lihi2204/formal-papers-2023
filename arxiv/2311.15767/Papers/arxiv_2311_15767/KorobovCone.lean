module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krieg, Peter Kritzer, "Homogeneous
   algorithms and solvable problems on cones", arXiv:2311.15767,
   https://arxiv.org/abs/2311.15767, DOI: https://doi.org/10.1016/j.jco.2024.101840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15767.KorobovSpace

/-!
# Korobov Pilot-Sample Cones and Rank-1 Lattice Algorithms (`sec:cone_simple` / Section 4.3.2)

Formalization of the algorithmic analysis in Section 4.3.2 (`L1467-1519`) of David Krieg and Peter
Kritzer, *Homogeneous algorithms and solvable problems on cones* (`arXiv:2311.15767`), on the
weighted Korobov Hilbert space `KorobovSpace d α γ` defined as
`UnitAddTorus.WeightedFourierSpace d (QMC.korobovWeight α γ)` in
`Papers.«arxiv-2311.15767».KorobovSpace`:

1. **Rank-1 lattice Fourier approximation (`eq:lattice`, `L1491-1497`)**:
   `latticeFourierCoeff`, `rankOneLatticeApprox`, and `rankOneLatticeApproxL2` using the CBC
   generating vector `QMC.cbcKorobovGenVec N hn d α γ` and standard point-evaluation information
   `standardInfoKorobov`, together with `ℂ`-linearity, homogeneity, and the explicit Fourier series
   representation `evalFun_rankOneLatticeApprox`.
2. **Exact aliasing identity and CBC worst-case error bounds**:
   `latticeFourierCoeff_sub_coeff` via `QMC.avg_mFourier_rankOneLattice`, Cauchy-Schwarz bound
   `norm_latticeFourierCoeff_sub_coeff_sq_le`, error bounds
   `norm_T_korobov_sub_rankOneLatticeApprox_le` and
   `norm_korobovEmbedL2_sub_rankOneLatticeApproxL2_le` in terms of `QMC.latticeAliasingSum`,
   and worst-case ball bounds using `QMC.korobov_cbc_upper_bound`.
3. **Uniform solvability, weak solvability, cost bound, and two-stage lattice realization**:
   `isUniformlySolvable_T_korobov_std`, `isUniformlySolvable_S_korobov_std`,
   `korobovCone_weaklySolvable_std`, `korobovCone_cost_on_cone` (Corollary 2 / `eq:cost-on-cone`,
   `L1517-1518`), `korobovCone_explicit_lattice_twoStage` via `varAlg_of_explicit_hom_algs`
   (`rem:explicit-algorithms`, `L1475-1500`), and the concrete `d = 1` witness
   `korobovCone_witness`.

## Main declarations

* `Papers.«arxiv-2311.15767».latticeFourierCoeff`,
  `Papers.«arxiv-2311.15767».rankOneLatticeApprox`,
  `Papers.«arxiv-2311.15767».rankOneLatticeApproxL2`,
  `Papers.«arxiv-2311.15767».evalFun_rankOneLatticeApprox`.
* `Papers.«arxiv-2311.15767».latticeFourierCoeff_sub_coeff`,
  `Papers.«arxiv-2311.15767».norm_T_korobov_sub_rankOneLatticeApprox_le`,
  `Papers.«arxiv-2311.15767».norm_korobovEmbedL2_sub_rankOneLatticeApproxL2_le`,
  `Papers.«arxiv-2311.15767».worstCaseErr_rankOneLatticeApprox_cbc_le`,
  `Papers.«arxiv-2311.15767».worstCaseErr_rankOneLatticeApproxL2_cbc_le`.
* `Papers.«arxiv-2311.15767».isUniformlySolvable_T_korobov_std`,
  `Papers.«arxiv-2311.15767».isUniformlySolvable_S_korobov_std`,
  `Papers.«arxiv-2311.15767».korobovCone_weaklySolvable_std`,
  `Papers.«arxiv-2311.15767».korobovCone_cost_on_cone`,
  `Papers.«arxiv-2311.15767».korobovCone_explicit_lattice_twoStage`,
  `Papers.«arxiv-2311.15767».korobovCone_witness`.

## Source correspondence

* `Krieg_Kritzer_Accepted_Manuscript_2024.tex` (`arXiv:2311.15767`):
  - Section 4.3.2 (`eq:lattice`, `L1491-1497`): `latticeFourierCoeff`, `rankOneLatticeApprox`,
    `rankOneLatticeApproxL2`, `evalFun_rankOneLatticeApprox`.
  - Section 4.3.2 (`L1475-1500`): CBC aliasing bounds and
    `korobovCone_explicit_lattice_twoStage`.
  - Section 4.3.2 (`L1517-1518`): `isUniformlySolvable_T_korobov_std`,
    `isUniformlySolvable_S_korobov_std`, `korobovCone_weaklySolvable_std`,
    `korobovCone_cost_on_cone`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_15767

noncomputable section

open scoped ENNReal Topology ComplexConjugate
open MeasureTheory

/-! ### 1. Rank-1 Lattice Fourier Coefficients and Approximations (`eq:lattice`, `L1491-1497`) -/

section LatticeAlgorithms

/-- Discrete rank-1 lattice Fourier coefficient approximation
`(1 / N) ∑_{l = 0}^{N - 1} f(x_l) e^{-2π i k · x_l}` (`eq:lattice`, `L1494`). -/
def latticeFourierCoeff {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ} (N : ℕ) (z : Fin d → ℤ)
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ l : Fin N,
    UnitAddTorus.WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N z l) *
      UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l)

theorem latticeFourierCoeff_def {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ} (N : ℕ) (z : Fin d → ℤ)
    (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    latticeFourierCoeff N z f k =
      (N : ℂ)⁻¹ * ∑ l : Fin N,
        UnitAddTorus.WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N z l) *
          UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l) := by
  rfl

theorem latticeFourierCoeff_add {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (z : Fin d → ℤ) (f g : KorobovSpace d α γ) (k : Fin d → ℤ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    latticeFourierCoeff N z (f + g) k =
      latticeFourierCoeff N z f k + latticeFourierCoeff N z g k := by
  simp only [latticeFourierCoeff_def]
  have heval : ∀ x,
      UnitAddTorus.WeightedFourierSpace.evalFun (f + g) x =
        UnitAddTorus.WeightedFourierSpace.evalFun f x +
          UnitAddTorus.WeightedFourierSpace.evalFun g x := fun x ↦ by
    rw [← congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun (f + g)) x,
      ← congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun f) x,
      ← congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun g) x,
      RKHS.coe_add, Pi.add_apply]
  simp only [heval, add_mul, Finset.sum_add_distrib, mul_add]

theorem latticeFourierCoeff_smul {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (z : Fin d → ℤ) (c : ℂ) (f : KorobovSpace d α γ) (k : Fin d → ℤ) :
    latticeFourierCoeff N z (c • f) k = c * latticeFourierCoeff N z f k := by
  simp only [latticeFourierCoeff_def, UnitAddTorus.WeightedFourierSpace.evalFun_apply,
    UnitAddTorus.WeightedFourierSpace.coeff_smul, mul_assoc, tsum_mul_left,
    ← Finset.mul_sum]
  ring

/-- Explicit `N`-point CBC rank-1 lattice algorithm `Ã_N` (`eq:lattice`, `L1491-1497`) into
`KorobovSpace d α γ` using only `standardInfoKorobov`. -/
def rankOneLatticeApprox {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    Alg N ℂ (KorobovSpace d α γ) (KorobovSpace d α γ) (standardInfoKorobov d α γ) :=
  let z := QMC.cbcKorobovGenVec N hn d α γ
  let info := InfoMapping.nonAdaptive
    (fun l : Fin N ↦
      (RKHS.eval (KorobovSpace d α γ) (QMC.rankOneLatticePoint N z l) :
        KorobovSpace d α γ → ℂ))
    (fun l ↦ eval_mem_standardInfoKorobov d α γ (QMC.rankOneLatticePoint N z l))
  let recov : (Fin N → ℂ) → KorobovSpace d α γ := fun y ↦
    ∑ k ∈ korobovPilotSet d α γ M,
      ((N : ℂ)⁻¹ * ∑ l : Fin N,
          y l * UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l)) •
        UnitAddTorus.WeightedFourierSpace.fourierMode k
  Alg.mk info recov

theorem rankOneLatticeApprox_isNonAdaptive {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).info.IsNonAdaptive := by
  dsimp only [rankOneLatticeApprox]
  exact InfoMapping.isNonAdaptive_nonAdaptive _ _

theorem rankOneLatticeApprox_eval_apply {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ) (f : KorobovSpace d α γ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApprox N hn M).eval f =
      ∑ k ∈ korobovPilotSet d α γ M,
        latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k •
          UnitAddTorus.WeightedFourierSpace.fourierMode k := by
  dsimp only [rankOneLatticeApprox]
  rw [Alg.eval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [latticeFourierCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [InfoMapping.nonAdaptive_eval, RKHS.eval_apply,
    congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun f)]

theorem rankOneLatticeApprox_coeff {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ) (f : KorobovSpace d α γ) (k : Fin d → ℤ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ((rankOneLatticeApprox N hn M).eval f).coeff k =
      if k ∈ korobovPilotSet d α γ M then
        latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k
      else 0 := by
  classical
  rw [rankOneLatticeApprox_eval_apply, UnitAddTorus.WeightedFourierSpace.coeff_sum]
  simp only [UnitAddTorus.WeightedFourierSpace.coeff_smul,
    UnitAddTorus.WeightedFourierSpace.coeff_fourierMode]
  by_cases hk : k ∈ korobovPilotSet d α γ M
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hjk, mul_zero]
    · intro h; exact absurd hk h
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    exact Finset.sum_eq_zero fun j hj ↦ by
      have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- Pointwise evaluation of `rankOneLatticeApprox` equals the truncated lattice Fourier polynomial
`eq:lattice` (`L1492-1495`). -/
theorem evalFun_rankOneLatticeApprox {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ) (f : KorobovSpace d α γ) (x : UnitAddTorus (Fin d))
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    UnitAddTorus.WeightedFourierSpace.evalFun ((rankOneLatticeApprox N hn M).eval f) x =
      ∑ k ∈ korobovPilotSet d α γ M,
        latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k *
          UnitAddTorus.mFourier k x := by
  classical
  rw [UnitAddTorus.WeightedFourierSpace.evalFun_apply]
  have hfun : (fun k : Fin d → ℤ ↦
        ((rankOneLatticeApprox N hn M).eval f).coeff k * UnitAddTorus.mFourier k x) =
      fun k : Fin d → ℤ ↦
        if k ∈ korobovPilotSet d α γ M then
          latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k *
            UnitAddTorus.mFourier k x
        else 0 := by
    ext k
    rw [rankOneLatticeApprox_coeff]
    split_ifs <;> simp
  rw [hfun, tsum_eq_sum (s := korobovPilotSet d α γ M) (fun k hk ↦ by simp [hk])]
  exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]

theorem rankOneLatticeApprox_isLinear {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsLinearMap ℂ (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).eval where
  map_add f g := by
    ext k
    rw [UnitAddTorus.WeightedFourierSpace.coeff_add, rankOneLatticeApprox_coeff,
      rankOneLatticeApprox_coeff, rankOneLatticeApprox_coeff]
    split_ifs
    · exact latticeFourierCoeff_add N _ f g k
    · simp
  map_smul c f := by
    ext k
    rw [UnitAddTorus.WeightedFourierSpace.coeff_smul, rankOneLatticeApprox_coeff,
      rankOneLatticeApprox_coeff]
    split_ifs
    · exact latticeFourierCoeff_smul N _ c f k
    · simp

theorem rankOneLatticeApprox_isHomogeneous {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsHomogeneous ℂ (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).eval :=
  fun c f ↦ (rankOneLatticeApprox_isLinear N hn M).map_smul c f

theorem rankOneLatticeApprox_isPosHomogeneous {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsPosHomogeneous ℂ (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).eval :=
  (rankOneLatticeApprox_isHomogeneous N hn M).isPosHomogeneous

theorem rankOneLatticeApprox_isNonAdaptiveHom {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).IsNonAdaptiveHom :=
  ⟨rankOneLatticeApprox_isNonAdaptive N hn M, rankOneLatticeApprox_isHomogeneous N hn M⟩

/-- Explicit `N`-point CBC rank-1 lattice algorithm mapping into `Lp ℂ 2 volume` for approximating
`korobovEmbedL2` (`L1499-1500`). -/
def rankOneLatticeApproxL2 {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    Alg N ℂ (KorobovSpace d α γ) (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
      (standardInfoKorobov d α γ) :=
  let z := QMC.cbcKorobovGenVec N hn d α γ
  let info := InfoMapping.nonAdaptive
    (fun l : Fin N ↦
      (RKHS.eval (KorobovSpace d α γ) (QMC.rankOneLatticePoint N z l) :
        KorobovSpace d α γ → ℂ))
    (fun l ↦ eval_mem_standardInfoKorobov d α γ (QMC.rankOneLatticePoint N z l))
  let recov : (Fin N → ℂ) → Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))) := fun y ↦
    ∑ k ∈ korobovPilotSet d α γ M',
      ((N : ℂ)⁻¹ * ∑ l : Fin N,
          y l * UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l)) •
        korobovL2Basis d k
  Alg.mk info recov

theorem rankOneLatticeApproxL2_isNonAdaptive {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').info.IsNonAdaptive := by
  dsimp only [rankOneLatticeApproxL2]
  exact InfoMapping.isNonAdaptive_nonAdaptive _ _

theorem rankOneLatticeApproxL2_eval_apply {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ) (f : KorobovSpace d α γ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApproxL2 N hn M').eval f =
      ∑ k ∈ korobovPilotSet d α γ M',
        latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k • korobovL2Basis d k := by
  dsimp only [rankOneLatticeApproxL2]
  rw [Alg.eval_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [latticeFourierCoeff_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [InfoMapping.nonAdaptive_eval, RKHS.eval_apply,
    congrFun (UnitAddTorus.WeightedFourierSpace.coe_eq_evalFun f)]

theorem rankOneLatticeApproxL2_eq_embed {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ) (f : KorobovSpace d α γ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApproxL2 N hn M').eval f =
      korobovEmbedL2 d α γ ((rankOneLatticeApprox N hn M').eval f) := by
  rw [rankOneLatticeApproxL2_eval_apply, rankOneLatticeApprox_eval_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, korobovEmbedL2_fourierMode]

theorem rankOneLatticeApproxL2_repr {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ) (f : KorobovSpace d α γ) (k : Fin d → ℤ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (korobovL2Basis d).repr ((rankOneLatticeApproxL2 N hn M').eval f) k =
      if k ∈ korobovPilotSet d α γ M' then
        latticeFourierCoeff N (QMC.cbcKorobovGenVec N hn d α γ) f k
      else 0 := by
  rw [rankOneLatticeApproxL2_eq_embed, korobovL2Basis_repr_korobovEmbedL2,
    rankOneLatticeApprox_coeff]

theorem rankOneLatticeApproxL2_isLinear {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsLinearMap ℂ (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').eval where
  map_add f g := by
    simp only [rankOneLatticeApproxL2_eq_embed]
    rw [(rankOneLatticeApprox_isLinear N hn M').map_add, map_add]
  map_smul c f := by
    simp only [rankOneLatticeApproxL2_eq_embed]
    rw [(rankOneLatticeApprox_isLinear N hn M').map_smul, map_smul]

theorem rankOneLatticeApproxL2_isHomogeneous {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsHomogeneous ℂ (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').eval :=
  fun c f ↦ (rankOneLatticeApproxL2_isLinear N hn M').map_smul c f

theorem rankOneLatticeApproxL2_isPosHomogeneous {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsPosHomogeneous ℂ (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').eval :=
  (rankOneLatticeApproxL2_isHomogeneous N hn M').isPosHomogeneous

theorem rankOneLatticeApproxL2_isNonAdaptiveHom {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (N : ℕ) (hn : 2 ≤ N) (M' : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').IsNonAdaptiveHom :=
  ⟨rankOneLatticeApproxL2_isNonAdaptive N hn M', rankOneLatticeApproxL2_isHomogeneous N hn M'⟩

end LatticeAlgorithms

/-! ### 2. Exact Aliasing Formula and CBC Error Bounds -/

section AliasingBounds

/-- Exact aliasing expansion for lattice Fourier coefficients via `QMC.avg_mFourier_rankOneLattice`:
`f̂_N(k) - f̂(k) = ∑'_{l ≠ 0, N ∣ ⟨l, z⟩} f̂(k + l)`. -/
theorem latticeFourierCoeff_sub_coeff {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    {N : ℕ} (hn : 0 < N) (z : Fin d → ℤ) (f : KorobovSpace d α γ) (k : Fin d → ℤ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    latticeFourierCoeff N z f k - f.coeff k =
      ∑' l : Fin d → ℤ,
        if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then f.coeff (k + l) else 0 := by
  classical
  have hsum_l : ∀ l : Fin N,
      HasSum (fun h : Fin d → ℤ ↦
          f.coeff h * UnitAddTorus.mFourier (h - k) (QMC.rankOneLatticePoint N z l))
        (UnitAddTorus.WeightedFourierSpace.evalFun f (QMC.rankOneLatticePoint N z l) *
          UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l)) := by
    intro l
    have h0 := (UnitAddTorus.WeightedFourierSpace.summable_coeff_mul_mFourier f
      (QMC.rankOneLatticePoint N z l)).hasSum.mul_right
      (UnitAddTorus.mFourier (-k) (QMC.rankOneLatticePoint N z l))
    rw [← UnitAddTorus.WeightedFourierSpace.evalFun_apply] at h0
    refine h0.congr_fun fun h ↦ ?_
    rw [mul_assoc, ← UnitAddTorus.mFourier_add, sub_eq_add_neg]
  have hsum_fin :
      HasSum (fun h : Fin d → ℤ ↦
          f.coeff h * ((N : ℂ)⁻¹ * ∑ l : Fin N,
            UnitAddTorus.mFourier (h - k) (QMC.rankOneLatticePoint N z l)))
        (latticeFourierCoeff N z f k) := by
    have h1 := (hasSum_sum fun l (_ : l ∈ Finset.univ) ↦ hsum_l l).mul_left ((N : ℂ)⁻¹)
    rw [← latticeFourierCoeff_def] at h1
    refine h1.congr_fun fun h ↦ ?_
    simp only [Finset.mul_sum, mul_left_comm]
  have hsum_ite :
      HasSum (fun h : Fin d → ℤ ↦
          if (N : ℤ) ∣ QMC.intDot (h - k) z then f.coeff h else 0)
        (latticeFourierCoeff N z f k) := by
    refine hsum_fin.congr_fun fun h ↦ ?_
    rw [QMC.avg_mFourier_rankOneLattice hn]
    split_ifs <;> simp
  have hsum_k : HasSum (fun h : Fin d → ℤ ↦ if h = k then f.coeff h else 0) (f.coeff k) := by
    refine (hasSum_ite_eq k (f.coeff k)).congr_fun fun h ↦ ?_
    by_cases hhk : h = k
    · subst hhk; simp
    · simp [hhk]
  have hsum_sub := hsum_ite.sub hsum_k
  have hsum_clean :
      HasSum (fun h : Fin d → ℤ ↦
          if h ≠ k ∧ (N : ℤ) ∣ QMC.intDot (h - k) z then f.coeff h else 0)
        (latticeFourierCoeff N z f k - f.coeff k) := by
    refine hsum_sub.congr_fun fun h ↦ ?_
    by_cases hk : h = k
    · subst hk; simp
    · by_cases hd : (N : ℤ) ∣ QMC.intDot (h - k) z <;> simp [hk, hd]
  have hsum_shift :
      HasSum (fun l : Fin d → ℤ ↦
          if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then f.coeff (k + l) else 0)
        (latticeFourierCoeff N z f k - f.coeff k) := by
    have hshift := (Equiv.addLeft k).hasSum_iff.mpr hsum_clean
    refine hshift.congr_fun fun l ↦ ?_
    simp only [Function.comp_apply, Equiv.coe_addLeft, add_sub_cancel_left, ne_eq, add_eq_left]
  exact hsum_shift.tsum_eq.symm

/-- Cauchy-Schwarz aliasing bound on `‖f̂_N(k) - f̂(k)‖ ^ 2`. -/
theorem norm_latticeFourierCoeff_sub_coeff_sq_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    {N : ℕ} (hn : 0 < N) (z : Fin d → ℤ) (f : KorobovSpace d α γ) (k : Fin d → ℤ)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [hr_inv : Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2 ≤
      (∑' l : Fin d → ℤ,
        if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then (QMC.korobovWeight α γ (k + l))⁻¹ else 0) *
        ‖f‖ ^ 2 := by
  classical
  let P : (Fin d → ℤ) → Prop := fun l ↦ l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z
  let a : (Fin d → ℤ) → ℝ := fun l ↦
    if P l then (Real.sqrt (QMC.korobovWeight α γ (k + l)))⁻¹ else 0
  let b : (Fin d → ℤ) → ℝ := fun l ↦
    if P l then Real.sqrt (QMC.korobovWeight α γ (k + l)) * ‖f.coeff (k + l)‖ else 0
  have ha : ∀ l, 0 ≤ a l := fun l ↦ by
    by_cases hl : P l
    · simp [a, hl, inv_nonneg.mpr (Real.sqrt_nonneg _)]
    · simp [a, hl]
  have hb : ∀ l, 0 ≤ b l := fun l ↦ by
    by_cases hl : P l
    · simp [b, hl, mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)]
    · simp [b, hl]
  have ha2_eq : (fun l : Fin d → ℤ ↦ a l ^ 2) =
      fun l ↦ if P l then (QMC.korobovWeight α γ (k + l))⁻¹ else 0 := by
    ext l
    by_cases hl : P l
    · simp [a, hl, inv_pow, Real.sq_sqrt (hr.out (k + l)).le]
    · simp [a, hl]
  have ha2_bound : Summable fun l : Fin d → ℤ ↦ (QMC.korobovWeight α γ (k + l))⁻¹ :=
    (Equiv.addLeft k).summable_iff.mpr hr_inv.out
  have ha2 : Summable fun l : Fin d → ℤ ↦ a l ^ 2 := by
    rw [ha2_eq]
    refine Summable.of_nonneg_of_le (fun l ↦ ?_) (fun l ↦ ?_) ha2_bound
    · by_cases hl : P l <;> simp [hl, inv_nonneg.mpr (hr.out _).le]
    · by_cases hl : P l <;> simp [hl, inv_nonneg.mpr (hr.out _).le]
  have hb2_bound : Summable fun l : Fin d → ℤ ↦
      QMC.korobovWeight α γ (k + l) * ‖f.coeff (k + l)‖ ^ 2 :=
    (Equiv.addLeft k).summable_iff.mpr f.summable_weighted_sq
  have hb2 : Summable fun l : Fin d → ℤ ↦ b l ^ 2 := by
    refine Summable.of_nonneg_of_le (fun l ↦ sq_nonneg _) (fun l ↦ ?_) hb2_bound
    by_cases hl : P l
    · simp only [b, hl, ↓reduceIte, mul_pow, Real.sq_sqrt (hr.out (k + l)).le, le_refl]
    · simp [b, hl, mul_nonneg (hr.out _).le (sq_nonneg _)]
  have hcs := tsum_mul_le_sqrt_mul_sqrt ha hb ha2 hb2
  have hab_eq : (fun l : Fin d → ℤ ↦ a l * b l) =
      fun l ↦ if P l then ‖f.coeff (k + l)‖ else 0 := by
    ext l
    by_cases hl : P l
    · simp only [a, b, hl, ↓reduceIte, ← mul_assoc]
      rw [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hr.out (k + l))).ne', one_mul]
    · simp [a, b, hl]
  have hterm_sum : Summable fun l : Fin d → ℤ ↦
      ‖if P l then f.coeff (k + l) else 0‖ := by
    have hnorm : (fun l : Fin d → ℤ ↦ ‖if P l then f.coeff (k + l) else 0‖) =
        fun l ↦ a l * b l := by
      ext l
      rw [congrFun hab_eq l]
      by_cases hl : P l <;> simp [hl]
    rw [hnorm]
    exact hcs.1
  have hnorm_le : ‖latticeFourierCoeff N z f k - f.coeff k‖ ≤
      ∑' l : Fin d → ℤ, a l * b l := by
    rw [latticeFourierCoeff_sub_coeff hn z f k]
    refine (norm_tsum_le_tsum_norm hterm_sum).trans_eq ?_
    rw [hab_eq]
    refine tsum_congr fun l ↦ ?_
    by_cases hl : P l <;> simp [hl]
  have hsq1 : ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2 ≤
      (∑' l : Fin d → ℤ, a l * b l) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hsq2 : (∑' l : Fin d → ℤ, a l * b l) ^ 2 ≤
      (∑' l : Fin d → ℤ, a l ^ 2) * (∑' l : Fin d → ℤ, b l ^ 2) := by
    calc (∑' l : Fin d → ℤ, a l * b l) ^ 2
        ≤ (Real.sqrt (∑' l : Fin d → ℤ, a l ^ 2) * Real.sqrt (∑' l : Fin d → ℤ, b l ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (tsum_nonneg fun l ↦ mul_nonneg (ha l) (hb l)) hcs.2 2
      _ = (Real.sqrt (∑' l : Fin d → ℤ, a l ^ 2)) ^ 2 *
            (Real.sqrt (∑' l : Fin d → ℤ, b l ^ 2)) ^ 2 := mul_pow _ _ _
      _ = (∑' l : Fin d → ℤ, a l ^ 2) * (∑' l : Fin d → ℤ, b l ^ 2) := by
          rw [Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _),
            Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)]
  have hb2_le : (∑' l : Fin d → ℤ, b l ^ 2) ≤ ‖f‖ ^ 2 := by
    have h1 : (∑' l : Fin d → ℤ, b l ^ 2) ≤
        ∑' l : Fin d → ℤ, QMC.korobovWeight α γ (k + l) * ‖f.coeff (k + l)‖ ^ 2 := by
      refine hb2.tsum_le_tsum (fun l ↦ ?_) hb2_bound
      by_cases hl : P l
      · simp only [b, hl, ↓reduceIte, mul_pow, Real.sq_sqrt (hr.out (k + l)).le, le_refl]
      · simp [b, hl, mul_nonneg (hr.out _).le (sq_nonneg _)]
    have h2 : (∑' l : Fin d → ℤ, QMC.korobovWeight α γ (k + l) * ‖f.coeff (k + l)‖ ^ 2) =
        ‖f‖ ^ 2 := by
      calc (∑' l : Fin d → ℤ, QMC.korobovWeight α γ (k + l) * ‖f.coeff (k + l)‖ ^ 2)
          = ∑' j : Fin d → ℤ, QMC.korobovWeight α γ j * ‖f.coeff j‖ ^ 2 :=
            (Equiv.addLeft k).tsum_eq (fun j ↦ QMC.korobovWeight α γ j * ‖f.coeff j‖ ^ 2)
        _ = ‖f‖ ^ 2 := (UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum f).symm
    exact h1.trans_eq h2
  calc ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2
      ≤ (∑' l : Fin d → ℤ, a l ^ 2) * (∑' l : Fin d → ℤ, b l ^ 2) := hsq1.trans hsq2
    _ ≤ (∑' l : Fin d → ℤ, a l ^ 2) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hb2_le (tsum_nonneg fun _ ↦ sq_nonneg _)
    _ = (∑' l : Fin d → ℤ,
          if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then (QMC.korobovWeight α γ (k + l))⁻¹ else 0) *
          ‖f‖ ^ 2 := by
        simp_rw [ha2_eq]
        dsimp only [P]

/-- Uniform `KorobovSpace` error bound for `rankOneLatticeApprox` approximating `T_korobov`
in terms of the CBC lattice aliasing sum (`‖T f - Ã_N f‖_ℱ ≤ M * √(𝒮_N(z)) * ‖f‖_ℱ`). -/
theorem norm_T_korobov_sub_rankOneLatticeApprox_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (N : ℕ) (hn : 2 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (f : KorobovSpace d α γ)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [hr_inv : Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ‖T_korobov d α γ M f - (rankOneLatticeApprox N hn M).eval f‖ ≤
      M * Real.sqrt (QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
        (QMC.cbcKorobovGenVec N hn d α γ)) * ‖f‖ := by
  classical
  let z := QMC.cbcKorobovGenVec N hn d α γ
  let A := korobovPilotSet d α γ M
  let S_N := QMC.latticeAliasingSum N (QMC.korobovWeight α γ) z
  have hS_nn : 0 ≤ S_N := QMC.latticeAliasingSum_nonneg N z fun h ↦ (hr.out h).le
  have hnorm_sq : ‖T_korobov d α γ M f - (rankOneLatticeApprox N hn M).eval f‖ ^ 2 =
      ∑ k ∈ A, QMC.korobovWeight α γ k * ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2 := by
    rw [UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum]
    have hterm : (fun k : Fin d → ℤ ↦
          QMC.korobovWeight α γ k *
            ‖(T_korobov d α γ M f - (rankOneLatticeApprox N hn M).eval f).coeff k‖ ^ 2) =
        fun k ↦ if k ∈ A then
          QMC.korobovWeight α γ k * ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2 else 0 := by
      ext k
      rw [UnitAddTorus.WeightedFourierSpace.coeff_sub, T_korobov_coeff,
        rankOneLatticeApprox_coeff]
      by_cases hk : k ∈ A
      · simp only [A, hk, ↓reduceIte, norm_sub_rev]
        rfl
      · simp [A, hk]
    rw [hterm, tsum_eq_sum (s := A) (fun k hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  have hN0 : 0 < N := by omega
  have hsq_le : ‖T_korobov d α γ M f - (rankOneLatticeApprox N hn M).eval f‖ ^ 2 ≤
      (M * Real.sqrt S_N * ‖f‖) ^ 2 := by
    rw [hnorm_sq]
    let inner : (Fin d → ℤ) → ℝ := fun k ↦
      ∑' l : Fin d → ℤ,
        if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then (QMC.korobovWeight α γ (k + l))⁻¹ else 0
    have hinner_nn : ∀ k, 0 ≤ inner k := fun k ↦
      tsum_nonneg fun l ↦ by
        split_ifs
        · exact inv_nonneg.mpr (hr.out _).le
        · exact le_rfl
    have hr_le : ∀ k ∈ A, QMC.korobovWeight α γ k ≤ M ^ 2 * (QMC.korobovWeight α γ k)⁻¹ := by
      intro k hk
      have hrk : QMC.korobovWeight α γ k ≤ M :=
        (mem_korobovPilotSet (by linarith) hγ).mp hk
      have hrpos : 0 < QMC.korobovWeight α γ k := hr.out k
      have hsq : (QMC.korobovWeight α γ k) ^ 2 ≤ M ^ 2 :=
        pow_le_pow_left₀ hrpos.le hrk 2
      calc QMC.korobovWeight α γ k
          = (QMC.korobovWeight α γ k) ^ 2 * (QMC.korobovWeight α γ k)⁻¹ := by
            rw [sq, mul_assoc, mul_inv_cancel₀ hrpos.ne', mul_one]
        _ ≤ M ^ 2 * (QMC.korobovWeight α γ k)⁻¹ :=
            mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hrpos.le)
    have hsum1 : ∑ k ∈ A, QMC.korobovWeight α γ k *
          ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2 ≤
        ∑ k ∈ A, QMC.korobovWeight α γ k * (inner k * ‖f‖ ^ 2) := by
      refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hr.out k).le
      exact norm_latticeFourierCoeff_sub_coeff_sq_le hN0 z f k
    have hsum2 : ∑ k ∈ A, QMC.korobovWeight α γ k * (inner k * ‖f‖ ^ 2) ≤
        ∑ k ∈ A, M ^ 2 * ‖f‖ ^ 2 * ((QMC.korobovWeight α γ k)⁻¹ * inner k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      calc QMC.korobovWeight α γ k * (inner k * ‖f‖ ^ 2)
          ≤ (M ^ 2 * (QMC.korobovWeight α γ k)⁻¹) * (inner k * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hr_le k hk) (mul_nonneg (hinner_nn k) (sq_nonneg _))
        _ = M ^ 2 * ‖f‖ ^ 2 * ((QMC.korobovWeight α γ k)⁻¹ * inner k) := by ring
    have hsum3 : (∑ k ∈ A, (QMC.korobovWeight α γ k)⁻¹ * inner k) ≤ S_N := by
      refine (QMC.summable_latticeAliasingSum_outer N z
        (fun h ↦ (hr.out h).le) hr_inv.out).sum_le_tsum A fun k _ ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (hr.out k).le) (hinner_nn k)
    calc ∑ k ∈ A, QMC.korobovWeight α γ k * ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2
        ≤ M ^ 2 * ‖f‖ ^ 2 * ∑ k ∈ A, (QMC.korobovWeight α γ k)⁻¹ * inner k :=
          (hsum1.trans hsum2).trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ M ^ 2 * ‖f‖ ^ 2 * S_N := mul_le_mul_of_nonneg_left hsum3 (by positivity)
      _ = (M * Real.sqrt S_N * ‖f‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hS_nn]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_le

/-- Worst-case unit-ball error bound of `rankOneLatticeApprox` for `T_korobov` in terms of the
CBC aliasing sum. -/
theorem worstCaseErr_rankOneLatticeApprox_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (N : ℕ) (hn : 2 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    worstCaseErr (rankOneLatticeApprox N hn M).eval (T_korobov d α γ M)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤
      ENNReal.ofReal (M * Real.sqrt (QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
        (QMC.cbcKorobovGenVec N hn d α γ))) := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  have hle := norm_T_korobov_sub_rankOneLatticeApprox_le hα hγ N hn hM f
  calc ‖T_korobov d α γ M f - (rankOneLatticeApprox N hn M).eval f‖
      ≤ M * Real.sqrt (QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) * ‖f‖ := hle
    _ ≤ M * Real.sqrt (QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) * 1 :=
        mul_le_mul_of_nonneg_left hf1 (mul_nonneg hM (Real.sqrt_nonneg _))
    _ = M * Real.sqrt (QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) := mul_one _

/-- Quantitative CBC worst-case unit-ball error bound of `rankOneLatticeApprox` for `T_korobov`
using `QMC.korobov_cbc_upper_bound` at decay parameter `λ = 1`. -/
theorem worstCaseErr_rankOneLatticeApprox_cbc_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (N : ℕ) (hn : 2 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    worstCaseErr (rankOneLatticeApprox N hn M).eval (T_korobov d α γ M)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤
      ENNReal.ofReal (M * Real.sqrt (QMC.korobovTau α 1 * (QMC.korobovC α γ 1) ^ 2 /
        (Nat.totient N : ℝ))) := by
  have hlam : (1 : ℝ) ∈ Set.Ioc (1 / (2 * α)) 1 :=
    ⟨(div_lt_one (by linarith)).mpr (by linarith), le_rfl⟩
  have hcbc := QMC.korobov_cbc_upper_bound (d := d) hn hα hγ hlam
  simp only [div_one, Real.rpow_one] at hcbc
  exact (worstCaseErr_rankOneLatticeApprox_le hα hγ N hn hM).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcbc) hM))

/-- Uniform `L²` error bound for `rankOneLatticeApproxL2` approximating `korobovEmbedL2`
(`‖S f - Ã_N(M') f‖_L² ≤ √((M')⁻¹ + M' * 𝒮_N(z)) * ‖f‖_ℱ`). -/
theorem norm_korobovEmbedL2_sub_rankOneLatticeApproxL2_le {d : ℕ} {α : ℝ}
    {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u)
    (N : ℕ) (hn : 2 ≤ N) {M' : ℝ} (hM' : 0 < M') (f : KorobovSpace d α γ)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [hr_inv : Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ‖korobovEmbedL2 d α γ f - (rankOneLatticeApproxL2 N hn M').eval f‖ ≤
      Real.sqrt ((M')⁻¹ + M' * QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
        (QMC.cbcKorobovGenVec N hn d α γ)) * ‖f‖ := by
  classical
  let z := QMC.cbcKorobovGenVec N hn d α γ
  let A := korobovPilotSet d α γ M'
  let S_N := QMC.latticeAliasingSum N (QMC.korobovWeight α γ) z
  have hS_nn : 0 ≤ S_N := QMC.latticeAliasingSum_nonneg N z fun h ↦ (hr.out h).le
  let diff := korobovEmbedL2 d α γ f - (rankOneLatticeApproxL2 N hn M').eval f
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hhas := lp.hasSum_norm h2 ((korobovL2Basis d).repr diff)
  simp only [(korobovL2Basis d).repr.norm_map] at hhas
  have hnorm_sq : ‖diff‖ ^ 2 =
      ∑' k : Fin d → ℤ,
        ‖if k ∈ A then f.coeff k - latticeFourierCoeff N z f k else f.coeff k‖ ^ 2 := by
    have hfun : (fun k : Fin d → ℤ ↦ ‖((korobovL2Basis d).repr diff) k‖ ^ (2 : ℝ≥0∞).toReal) =
        fun k ↦ ‖if k ∈ A then f.coeff k - latticeFourierCoeff N z f k
          else f.coeff k‖ ^ 2 := by
      ext k
      have hk_repr : (korobovL2Basis d).repr diff k =
          if k ∈ A then f.coeff k - latticeFourierCoeff N z f k else f.coeff k := by
        dsimp only [z]
        simp only [diff, map_sub, lp.coeFn_sub, Pi.sub_apply,
          korobovL2Basis_repr_korobovEmbedL2, rankOneLatticeApproxL2_repr]
        split_ifs <;> simp
      rw [hk_repr]
      simp
    rw [hfun] at hhas
    simpa using hhas.tsum_eq.symm
  let headTerm : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ A then ‖f.coeff k - latticeFourierCoeff N z f k‖ ^ 2 else 0
  let tailTerm : (Fin d → ℤ) → ℝ := fun k ↦
    if k ∈ A then 0 else ‖f.coeff k‖ ^ 2
  have hhead_sum : Summable headTerm :=
    summable_of_ne_finset_zero (s := A) fun k hk ↦ by simp [headTerm, hk]
  have htail_bound : Summable fun k : Fin d → ℤ ↦
      (M')⁻¹ * (QMC.korobovWeight α γ k * ‖f.coeff k‖ ^ 2) :=
    f.summable_weighted_sq.mul_left (M')⁻¹
  have htail_le : ∀ k : Fin d → ℤ,
      tailTerm k ≤ (M')⁻¹ * (QMC.korobovWeight α γ k * ‖f.coeff k‖ ^ 2) := by
    intro k
    by_cases hk : k ∈ A
    · simp only [tailTerm, hk, ↓reduceIte]
      exact mul_nonneg (inv_nonneg.mpr hM'.le) (mul_nonneg (hr.out k).le (sq_nonneg _))
    · simp only [tailTerm, hk, ↓reduceIte]
      have hgt : M' < QMC.korobovWeight α γ k := by
        by_contra hle
        exact hk ((mem_korobovPilotSet (by linarith) hγ).mpr (not_lt.mp hle))
      have h1 : (1 : ℝ) ≤ (M')⁻¹ * QMC.korobovWeight α γ k := by
        calc (1 : ℝ) = (M')⁻¹ * M' := (inv_mul_cancel₀ hM'.ne').symm
          _ ≤ (M')⁻¹ * QMC.korobovWeight α γ k :=
              mul_le_mul_of_nonneg_left hgt.le (inv_nonneg.mpr hM'.le)
      calc ‖f.coeff k‖ ^ 2
          = 1 * ‖f.coeff k‖ ^ 2 := (one_mul _).symm
        _ ≤ ((M')⁻¹ * QMC.korobovWeight α γ k) * ‖f.coeff k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = (M')⁻¹ * (QMC.korobovWeight α γ k * ‖f.coeff k‖ ^ 2) := mul_assoc _ _ _
  have htail_sum : Summable tailTerm :=
    Summable.of_nonneg_of_le (fun k ↦ by by_cases hk : k ∈ A <;> simp [tailTerm, hk])
      htail_le htail_bound
  have hsplit : ‖diff‖ ^ 2 =
      (∑ k ∈ A, ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2) +
        (∑' k : Fin d → ℤ, tailTerm k) := by
    rw [hnorm_sq]
    have hfun_add : (fun k : Fin d → ℤ ↦
          ‖if k ∈ A then f.coeff k - latticeFourierCoeff N z f k else f.coeff k‖ ^ 2) =
        fun k ↦ headTerm k + tailTerm k := by
      ext k
      by_cases hk : k ∈ A <;> simp [headTerm, tailTerm, hk]
    rw [hfun_add, hhead_sum.tsum_add htail_sum]
    congr 1
    rw [tsum_eq_sum (s := A) (fun k hk ↦ by simp [headTerm, hk])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [headTerm, hk, norm_sub_rev]
  have hN0 : 0 < N := by omega
  let inner : (Fin d → ℤ) → ℝ := fun k ↦
    ∑' l : Fin d → ℤ,
      if l ≠ 0 ∧ (N : ℤ) ∣ QMC.intDot l z then (QMC.korobovWeight α γ (k + l))⁻¹ else 0
  have hinner_nn : ∀ k, 0 ≤ inner k := fun k ↦
    tsum_nonneg fun l ↦ by
      split_ifs
      · exact inv_nonneg.mpr (hr.out _).le
      · exact le_rfl
  have hhead_le : (∑ k ∈ A, ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2) ≤
      M' * S_N * ‖f‖ ^ 2 := by
    have h1 : (∑ k ∈ A, ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2) ≤
        ∑ k ∈ A, inner k * ‖f‖ ^ 2 :=
      Finset.sum_le_sum fun k _ ↦ norm_latticeFourierCoeff_sub_coeff_sq_le hN0 z f k
    have h2' : ∑ k ∈ A, inner k * ‖f‖ ^ 2 ≤
        ∑ k ∈ A, M' * ‖f‖ ^ 2 * ((QMC.korobovWeight α γ k)⁻¹ * inner k) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hrk : QMC.korobovWeight α γ k ≤ M' :=
        (mem_korobovPilotSet (by linarith) hγ).mp hk
      have h1_le : (1 : ℝ) ≤ M' * (QMC.korobovWeight α γ k)⁻¹ :=
        (le_mul_inv_iff₀ (hr.out k)).mpr (by simpa using hrk)
      calc inner k * ‖f‖ ^ 2
          = 1 * (inner k * ‖f‖ ^ 2) := (one_mul _).symm
        _ ≤ (M' * (QMC.korobovWeight α γ k)⁻¹) * (inner k * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1_le (mul_nonneg (hinner_nn k) (sq_nonneg _))
        _ = M' * ‖f‖ ^ 2 * ((QMC.korobovWeight α γ k)⁻¹ * inner k) := by ring
    have h3 : (∑ k ∈ A, (QMC.korobovWeight α γ k)⁻¹ * inner k) ≤ S_N := by
      refine (QMC.summable_latticeAliasingSum_outer N z
        (fun h ↦ (hr.out h).le) hr_inv.out).sum_le_tsum A fun k _ ↦ ?_
      exact mul_nonneg (inv_nonneg.mpr (hr.out k).le) (hinner_nn k)
    calc ∑ k ∈ A, ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2
        ≤ M' * ‖f‖ ^ 2 * ∑ k ∈ A, (QMC.korobovWeight α γ k)⁻¹ * inner k :=
          (h1.trans h2').trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ M' * ‖f‖ ^ 2 * S_N := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = M' * S_N * ‖f‖ ^ 2 := by ring
  have htail_tsum_le : (∑' k : Fin d → ℤ, tailTerm k) ≤ (M')⁻¹ * ‖f‖ ^ 2 := by
    calc (∑' k : Fin d → ℤ, tailTerm k)
        ≤ ∑' k : Fin d → ℤ, (M')⁻¹ * (QMC.korobovWeight α γ k * ‖f.coeff k‖ ^ 2) :=
          htail_sum.tsum_le_tsum htail_le htail_bound
      _ = (M')⁻¹ * ∑' k : Fin d → ℤ, QMC.korobovWeight α γ k * ‖f.coeff k‖ ^ 2 :=
          tsum_mul_left
      _ = (M')⁻¹ * ‖f‖ ^ 2 := by rw [← UnitAddTorus.WeightedFourierSpace.norm_sq_eq_tsum f]
  have hsq_total : ‖diff‖ ^ 2 ≤ (Real.sqrt ((M')⁻¹ + M' * S_N) * ‖f‖) ^ 2 := by
    calc ‖diff‖ ^ 2
        = (∑ k ∈ A, ‖latticeFourierCoeff N z f k - f.coeff k‖ ^ 2) +
            (∑' k : Fin d → ℤ, tailTerm k) := hsplit
      _ ≤ M' * S_N * ‖f‖ ^ 2 + (M')⁻¹ * ‖f‖ ^ 2 := add_le_add hhead_le htail_tsum_le
      _ = ((M')⁻¹ + M' * S_N) * ‖f‖ ^ 2 := by ring
      _ = (Real.sqrt ((M')⁻¹ + M' * S_N) * ‖f‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_total

/-- Worst-case unit-ball `L²` error bound of `rankOneLatticeApproxL2` for `korobovEmbedL2`
in terms of the CBC lattice aliasing sum. -/
theorem worstCaseErr_rankOneLatticeApproxL2_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (N : ℕ) (hn : 2 ≤ N) {M' : ℝ} (hM' : 0 < M')
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    worstCaseErr (rankOneLatticeApproxL2 N hn M').eval (korobovEmbedL2 d α γ)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤
      ENNReal.ofReal (Real.sqrt ((M')⁻¹ + M' * QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
        (QMC.cbcKorobovGenVec N hn d α γ))) := by
  rw [worstCaseErr_def]
  refine iSup₂_le fun f hf ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  have hle := norm_korobovEmbedL2_sub_rankOneLatticeApproxL2_le hα hγ N hn hM' f
  calc ‖korobovEmbedL2 d α γ f - (rankOneLatticeApproxL2 N hn M').eval f‖
      ≤ Real.sqrt ((M')⁻¹ + M' * QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) * ‖f‖ := hle
    _ ≤ Real.sqrt ((M')⁻¹ + M' * QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) * 1 :=
        mul_le_mul_of_nonneg_left hf1 (Real.sqrt_nonneg _)
    _ = Real.sqrt ((M')⁻¹ + M' * QMC.latticeAliasingSum N (QMC.korobovWeight α γ)
          (QMC.cbcKorobovGenVec N hn d α γ)) := mul_one _

/-- Quantitative CBC worst-case unit-ball `L²` error bound of `rankOneLatticeApproxL2` for
`korobovEmbedL2` using `QMC.korobov_cbc_upper_bound` at decay parameter `λ = 1`. -/
theorem worstCaseErr_rankOneLatticeApproxL2_cbc_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (N : ℕ) (hn : 2 ≤ N) {M' : ℝ} (hM' : 0 < M')
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    worstCaseErr (rankOneLatticeApproxL2 N hn M').eval (korobovEmbedL2 d α γ)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤
      ENNReal.ofReal (Real.sqrt ((M')⁻¹ + M' * (QMC.korobovTau α 1 *
        (QMC.korobovC α γ 1) ^ 2 / (Nat.totient N : ℝ)))) := by
  have hlam : (1 : ℝ) ∈ Set.Ioc (1 / (2 * α)) 1 :=
    ⟨(div_lt_one (by linarith)).mpr (by linarith), le_rfl⟩
  have hcbc := QMC.korobov_cbc_upper_bound (d := d) hn hα hγ hlam
  simp only [div_one, Real.rpow_one] at hcbc
  refine (worstCaseErr_rankOneLatticeApproxL2_le hα hγ N hn hM').trans
    (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcbc hM'.le)

end AliasingBounds

/-! ### 3. Solvability on Unit Ball and Korobov Cones (`L1475-1519`) -/

section KorobovConeSolvability

/-- There exist arbitrarily large prime numbers `N ≥ 2` with `Nat.totient N ≥ K`. -/
theorem exists_prime_totient_ge (K : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ Nat.Prime N ∧ K ≤ Nat.totient N := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 2 (K + 1))
  refine ⟨p, (le_max_left 2 (K + 1)).trans hp_ge, hp_prime, ?_⟩
  rw [Nat.totient_prime hp_prime]
  have hKp : K + 1 ≤ p := (le_max_right 2 (K + 1)).trans hp_ge
  omega

/-- For any `δ > 0`, an explicit CBC rank-1 lattice algorithm `rankOneLatticeApprox` achieves
unit-ball worst-case error at most `δ` for approximating `T_korobov` using `standardInfoKorobov`. -/
theorem exists_rankOneLatticeApprox_err_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (M : ℝ) {δ : ℝ} (hδ : 0 < δ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ∃ (N : ℕ) (hn : 2 ≤ N),
      worstCaseErr (rankOneLatticeApprox (d := d) (α := α) (γ := γ) N hn M).eval
          (T_korobov d α γ M)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤ ENNReal.ofReal δ := by
  by_cases hM : 0 < M
  · let Aconst : ℝ := QMC.korobovTau α 1 * (QMC.korobovC α γ 1) ^ 2
    have hA_nn : 0 ≤ Aconst := mul_nonneg (QMC.korobovTau_pos α 1).le (sq_nonneg _)
    let K : ℕ := Nat.ceil (M ^ 2 * Aconst / δ ^ 2) + 1
    obtain ⟨N, hn, _, htot⟩ := exists_prime_totient_ge K
    refine ⟨N, hn, (worstCaseErr_rankOneLatticeApprox_cbc_le hα hγ N hn hM.le).trans
      (ENNReal.ofReal_le_ofReal ?_)⟩
    have hNtot : (0 : ℝ) < (Nat.totient N : ℝ) := by
      have hK_pos : 0 < K := Nat.succ_pos _
      exact Nat.cast_pos.mpr (lt_of_lt_of_le hK_pos htot)
    have hK_le : M ^ 2 * Aconst / δ ^ 2 ≤ (Nat.totient N : ℝ) := by
      have h1 : M ^ 2 * Aconst / δ ^ 2 ≤ (K : ℝ) := by
        calc M ^ 2 * Aconst / δ ^ 2
            ≤ (Nat.ceil (M ^ 2 * Aconst / δ ^ 2) : ℝ) := Nat.le_ceil _
          _ ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
      exact h1.trans (by exact_mod_cast htot)
    have hsqrt_le : M * Real.sqrt (Aconst / (Nat.totient N : ℝ)) ≤ δ := by
      have hsq : (M * Real.sqrt (Aconst / (Nat.totient N : ℝ))) ^ 2 ≤ δ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hA_nn hNtot.le)]
        calc M ^ 2 * (Aconst / (Nat.totient N : ℝ))
            = (M ^ 2 * Aconst) / (Nat.totient N : ℝ) := by ring
          _ ≤ δ ^ 2 := (div_le_iff₀ hNtot).mpr (by
              have h2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hK_le
              nlinarith)
      exact (sq_le_sq₀ (mul_nonneg hM.le (Real.sqrt_nonneg _)) hδ.le).mp hsq
    exact hsqrt_le
  · refine ⟨2, le_rfl, ?_⟩
    have hM_le : M ≤ 0 := not_lt.mp hM
    have hP_empty : korobovPilotSet d α γ M = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro k hk
      have hle : QMC.korobovWeight α γ k ≤ M := (mem_korobovPilotSet (by linarith) hγ).mp hk
      linarith [QMC.korobovWeight_pos (α := α) hγ k]
    rw [worstCaseErr_def]
    refine iSup₂_le fun f _ ↦ ?_
    have hT0 : T_korobov d α γ M f = 0 := by rw [T_korobov_apply, hP_empty, Finset.sum_empty]
    have hA0 : (rankOneLatticeApprox (d := d) (α := α) (γ := γ) 2 le_rfl M).eval f = 0 := by
      rw [rankOneLatticeApprox_eval_apply, hP_empty, Finset.sum_empty]
    rw [hT0, hA0, sub_zero, nnNorm_zero, ENNReal.coe_zero]
    exact zero_le

/-- Uniform solvability of `(T_korobov, B_ℱ, standardInfoKorobov)` (`L1478`, `L1491-1497`). -/
theorem isUniformlySolvable_T_korobov_std {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (M : ℝ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsUniformlySolvable (T_korobov d α γ M)
      (Metric.closedBall (0 : KorobovSpace d α γ) 1) (standardInfoKorobov d α γ) := by
  intro ε hε
  obtain ⟨N, hn, hN⟩ := exists_rankOneLatticeApprox_err_le hα hγ M hε
  exact ⟨N, rankOneLatticeApprox N hn M, hN⟩

/-- For any `δ > 0`, an explicit CBC rank-1 lattice algorithm `rankOneLatticeApproxL2` achieves
unit-ball worst-case `L²` error at most `δ` for `korobovEmbedL2` using `standardInfoKorobov`. -/
theorem exists_rankOneLatticeApproxL2_err_le {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) {δ : ℝ} (hδ : 0 < δ)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ∃ (N : ℕ) (hn : 2 ≤ N) (M' : ℝ),
      0 < M' ∧
        worstCaseErr (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').eval
            (korobovEmbedL2 d α γ)
          (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤ ENNReal.ofReal δ := by
  let M' : ℝ := 2 / δ ^ 2
  have hM' : 0 < M' := by positivity
  let Aconst : ℝ := QMC.korobovTau α 1 * (QMC.korobovC α γ 1) ^ 2
  have hA_nn : 0 ≤ Aconst := mul_nonneg (QMC.korobovTau_pos α 1).le (sq_nonneg _)
  let K : ℕ := Nat.ceil (2 * M' * Aconst / δ ^ 2) + 1
  obtain ⟨N, hn, _, htot⟩ := exists_prime_totient_ge K
  refine ⟨N, hn, M', hM', (worstCaseErr_rankOneLatticeApproxL2_cbc_le hα hγ N hn hM').trans
    (ENNReal.ofReal_le_ofReal ?_)⟩
  have hNtot : (0 : ℝ) < (Nat.totient N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.succ_pos _) htot)
  have hK_le : 2 * M' * Aconst / δ ^ 2 ≤ (Nat.totient N : ℝ) := by
    have h1 : 2 * M' * Aconst / δ ^ 2 ≤ (K : ℝ) := by
      calc 2 * M' * Aconst / δ ^ 2
          ≤ (Nat.ceil (2 * M' * Aconst / δ ^ 2) : ℝ) := Nat.le_ceil _
        _ ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
    exact h1.trans (by exact_mod_cast htot)
  have hterm1 : (M')⁻¹ = δ ^ 2 / 2 := by
    dsimp only [M']
    rw [inv_div]
  have hterm2 : M' * (Aconst / (Nat.totient N : ℝ)) ≤ δ ^ 2 / 2 := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hK_le
    calc M' * (Aconst / (Nat.totient N : ℝ))
        = (M' * Aconst) / (Nat.totient N : ℝ) := by ring
      _ ≤ δ ^ 2 / 2 := (div_le_iff₀ hNtot).mpr (by nlinarith)
  have hsum_le : (M')⁻¹ + M' * (Aconst / (Nat.totient N : ℝ)) ≤ δ ^ 2 := by linarith
  calc Real.sqrt ((M')⁻¹ + M' * (Aconst / (Nat.totient N : ℝ)))
      ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = δ := Real.sqrt_sq hδ.le

/-- Uniform solvability of `(korobovEmbedL2, B_ℱ, standardInfoKorobov)` (`L1479`, `L1499-1500`). -/
theorem isUniformlySolvable_S_korobov_std {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsUniformlySolvable (korobovEmbedL2 d α γ)
      (Metric.closedBall (0 : KorobovSpace d α γ) 1) (standardInfoKorobov d α γ) := by
  intro ε hε
  obtain ⟨N, hn, M', _, hN⟩ := exists_rankOneLatticeApproxL2_err_le hα hγ hε
  exact ⟨N, rankOneLatticeApproxL2 N hn M', hN⟩

/-- Explicit two-stage CBC rank-1 lattice algorithm realization (`rem:explicit-algorithms`,
`L1475-1500`) on `korobovCone d α γ M t` using only `standardInfoKorobov`:
Stage 1 runs `rankOneLatticeApprox` (`N₁` points) with unit-ball error `≤ 1 / (2 * t)`, and
Stage 2 runs `rankOneLatticeApproxL2` (`N₂ q` points) when `q ≠ 0` with unit-ball error
`≤ ε / (2 * t * ‖q‖)`. -/
theorem korobovCone_explicit_lattice_twoStage {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (M : ℝ) {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    ∃ (N₁ : ℕ) (hn₁ : 2 ≤ N₁)
      (N₂ : KorobovSpace d α γ → ℕ) (hn₂ : ∀ q, 2 ≤ N₂ q) (M₂ : KorobovSpace d α γ → ℝ)
      (A : VarAlg ℂ (KorobovSpace d α γ) (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
        (standardInfoKorobov d α γ) (korobovCone d α γ M t)),
      let Q := rankOneLatticeApprox (d := d) (α := α) (γ := γ) N₁ hn₁ M
      IsEpsApprox A (korobovEmbedL2 d α γ) ε ∧
      (∀ f ∈ korobovCone d α γ M t, Q.eval f = 0 → A.cost f = N₁) ∧
      (∀ f ∈ korobovCone d α γ M t, Q.eval f ≠ 0 → A.cost f = N₁ + N₂ (Q.eval f)) ∧
      (∀ f : KorobovSpace d α γ, Q.eval f = 0 → A.eval f = 0) ∧
      (∀ f : KorobovSpace d α γ, Q.eval f ≠ 0 →
        A.eval f = (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ)
          (N₂ (Q.eval f)) (hn₂ (Q.eval f)) (M₂ (Q.eval f))).eval f) := by
  classical
  have hAss : GeneralConeAss ℂ (korobovEmbedL2 d α γ) (T_korobov d α γ M)
      (standardInfoKorobov d α γ) t :=
    ⟨ht, (korobovEmbedL2 d α γ).toLinearMap.isLinear, (T_korobov d α γ M).toLinearMap.isLinear,
      standardInfoKorobov_isLinear d α γ⟩
  have hΛ_ne : (standardInfoKorobov d α γ).Nonempty := standardInfoKorobov_nonempty d α γ
  have hQ_thr : 0 < 1 / (2 * t) := by positivity
  obtain ⟨N₁, hn₁, hQ_err⟩ := exists_rankOneLatticeApprox_err_le hα hγ M hQ_thr
  let Q := rankOneLatticeApprox (d := d) (α := α) (γ := γ) N₁ hn₁ M
  have hstep2 : ∀ q : KorobovSpace d α γ,
      ∃ (N : ℕ) (hn : 2 ≤ N) (M' : ℝ),
        0 < M' ∧
        (q ≠ 0 →
          worstCaseErr (rankOneLatticeApproxL2 (d := d) (α := α) (γ := γ) N hn M').eval
              (korobovEmbedL2 d α γ)
            (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤
            ENNReal.ofReal (ε / (2 * t * ‖q‖))) := by
    intro q
    by_cases hq : q = 0
    · exact ⟨2, le_rfl, 1, zero_lt_one, fun h ↦ absurd hq h⟩
    · have hthr : 0 < ε / (2 * t * ‖q‖) :=
        div_pos hε (mul_pos (mul_pos two_pos ht) (norm_pos_iff.mpr hq))
      obtain ⟨N, hn, M', hM', hN⟩ := exists_rankOneLatticeApproxL2_err_le hα hγ hthr
      exact ⟨N, hn, M', hM', fun _ ↦ hN⟩
  let N₂ : KorobovSpace d α γ → ℕ := fun q ↦ (hstep2 q).choose
  let hn₂ : ∀ q, 2 ≤ N₂ q := fun q ↦ (hstep2 q).choose_spec.choose
  let M₂ : KorobovSpace d α γ → ℝ := fun q ↦ (hstep2 q).choose_spec.choose_spec.choose
  let AFn : (q : KorobovSpace d α γ) →
      Alg (N₂ q) ℂ (KorobovSpace d α γ) (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
        (standardInfoKorobov d α γ) :=
    fun q ↦ rankOneLatticeApproxL2 (N₂ q) (hn₂ q) (M₂ q)
  have hA_hom : ∀ q ≠ 0, IsPosHomogeneous ℂ (AFn q).eval :=
    fun q _ ↦ rankOneLatticeApproxL2_isPosHomogeneous (N₂ q) (hn₂ q) (M₂ q)
  have hA_err : ∀ q ≠ 0,
      worstCaseErr (AFn q).eval (korobovEmbedL2 d α γ)
        (Metric.closedBall (0 : KorobovSpace d α γ) 1) ≤ ENNReal.ofReal (ε / (2 * t * ‖q‖)) :=
    fun q hq ↦ (hstep2 q).choose_spec.choose_spec.choose_spec.2 hq
  have hret := varAlg_of_explicit_hom_algs hAss hΛ_ne hε
    Q (rankOneLatticeApprox_isPosHomogeneous N₁ hn₁ M) hQ_err N₂ AFn hA_hom hA_err
  rw [← korobovCone_def] at hret
  obtain ⟨A, hA_eps, hA_c0, hA_cne, hA_e0, hA_ene⟩ := hret
  exact ⟨N₁, hn₁, N₂, hn₂, M₂, A, hA_eps, hA_c0, hA_cne, hA_e0, hA_ene⟩

/-- Weak solvability of `(korobovEmbedL2, korobovCone d α γ M t, standardInfoKorobov)`
(`L1517-1518`). -/
theorem korobovCone_weaklySolvable_std {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) (M : ℝ) {t : ℝ} (ht : 0 < t)
    [Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    IsWeaklySolvable (korobovEmbedL2 d α γ) (korobovCone d α γ M t)
      (standardInfoKorobov d α γ) := by
  intro ε hε
  obtain ⟨_, _, _, _, _, A, hA_eps, _⟩ :=
    korobovCone_explicit_lattice_twoStage hα hγ M ht hε
  exact ⟨A, hA_eps⟩

/-- Corollary 2 (`eq:cost-on-cone`, `L1325`, `L1517-1518`) on the Korobov pilot-sample cone
`korobovCone d α γ M t` using standard point-evaluation information `standardInfoKorobov`, when
`𝒜_{d, M}` is nonempty (for instance when `γ ∅ = 1` and `1 ≤ M`). -/
theorem korobovCone_cost_on_cone {d : ℕ} {α : ℝ} {γ : Finset (Fin d) → ℝ}
    (hα : 1 / 2 < α) (hγ : ∀ u, 0 < γ u) {M : ℝ}
    (hM_ne : (korobovPilotSet d α γ M).Nonempty) {t : ℝ} (ht : 0 < t)
    [hr : Fact (∀ k, 0 < QMC.korobovWeight α γ k)]
    [Fact (Summable fun k ↦ (QMC.korobovWeight α γ k)⁻¹)] :
    let σ_min := (korobovPilotSet d α γ M).inf' hM_ne
      (fun k ↦ (Real.sqrt (QMC.korobovWeight α γ k))⁻¹)
    IsWeaklySolvable (korobovEmbedL2 d α γ) (korobovCone d α γ M t)
        (standardInfoKorobov d α γ) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ A : VarAlg ℂ (KorobovSpace d α γ)
            (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin d))))
            (standardInfoKorobov d α γ) (korobovCone d α γ M t),
          IsEpsApprox A (korobovEmbedL2 d α γ) ε ∧
          (A.cost 0 : ℕ∞) ≤
            2 * infoComp (σ_min / (5 * t)) (korobovEmbedL2 d α γ)
              (Metric.closedBall (0 : KorobovSpace d α γ) 1) (standardInfoKorobov d α γ) ∧
          (∀ f ∈ korobovCone d α γ M t, f ≠ 0 →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (min (σ_min / (5 * t)) (ε / (7 * t * ‖f‖)))
                (korobovEmbedL2 d α γ) (Metric.closedBall (0 : KorobovSpace d α γ) 1)
                (standardInfoKorobov d α γ)) ∧
          (∀ f ∈ korobovCone d α γ M t, ε < σ_min * ‖f‖ →
            (A.cost f : ℕ∞) ≤
              2 * infoComp (ε / (7 * t * ‖f‖))
                (korobovEmbedL2 d α γ) (Metric.closedBall (0 : KorobovSpace d α γ) 1)
                (standardInfoKorobov d α γ)) := by
  intro σ_min
  have hcor := cor_cost_on_cone_hilbert (korobovHilbertBasis d α γ) (korobovL2Basis d)
    (fun k ↦ (Real.sqrt (QMC.korobovWeight α γ k))⁻¹)
    (fun k ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hr.out k)))
    (korobovEmbedL2 d α γ) (korobovEmbedL2_korobovHilbertBasis d α γ)
    hM_ne (standardInfoKorobov_isLinear d α γ) (standardInfoKorobov_nonempty d α γ) ht
    (isUniformlySolvable_S_korobov_std hα hγ)
  dsimp only at hcor
  rwa [← T_korobov_eq_hilbert_proj, ← korobovCone_def] at hcor

/-- Concrete joint witness at `d = 1`, `α = 1`, `γ := fun _ ↦ 1`, `M = 1`, `t = 2`:
`korobovPosFact` and `korobovInvSummableFact` inhabit both `Fact` typeclasses and satisfy
`korobovCone_explicit_lattice_twoStage` and `korobovCone_cost_on_cone` with zero `Fact`
assumptions. -/
theorem korobovCone_witness :
    let γ : Finset (Fin 1) → ℝ := fun _ ↦ 1
    let _ : Fact (∀ k, 0 < QMC.korobovWeight (d := 1) 1 γ k) :=
      korobovPosFact (d := 1) (α := 1) (γ := γ) fun _ ↦ zero_lt_one
    let _ : Fact (Summable fun k ↦ (QMC.korobovWeight (d := 1) 1 γ k)⁻¹) :=
      korobovInvSummableFact (d := 1) (α := 1) (γ := γ) (by norm_num) fun _ ↦ zero_lt_one
    let hM_ne : (korobovPilotSet 1 1 γ 1).Nonempty :=
      korobovPilotSet_nonempty (d := 1) (α := 1) (γ := γ) zero_lt_one
        (fun _ ↦ zero_lt_one) rfl le_rfl
    let σ_min := (korobovPilotSet 1 1 γ 1).inf' hM_ne
      (fun k ↦ (Real.sqrt (QMC.korobovWeight 1 γ k))⁻¹)
    Nontrivial (KorobovSpace 1 1 γ) ∧
      (UnitAddTorus.WeightedFourierSpace.fourierMode (d := 1)
        (r := QMC.korobovWeight (d := 1) 1 γ) 0) ∈ korobovCone 1 1 γ 1 2 ∧
      (UnitAddTorus.WeightedFourierSpace.fourierMode (d := 1)
        (r := QMC.korobovWeight (d := 1) 1 γ) 0 ≠ 0) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ (N₁ : ℕ) (hn₁ : 2 ≤ N₁)
          (N₂ : KorobovSpace 1 1 γ → ℕ) (hn₂ : ∀ q, 2 ≤ N₂ q) (M₂ : KorobovSpace 1 1 γ → ℝ)
          (A : VarAlg ℂ (KorobovSpace 1 1 γ)
            (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))))
            (standardInfoKorobov 1 1 γ) (korobovCone 1 1 γ 1 2)),
          let Q := rankOneLatticeApprox (d := 1) (α := 1) (γ := γ) N₁ hn₁ 1
          IsEpsApprox A (korobovEmbedL2 1 1 γ) ε ∧
          (∀ f ∈ korobovCone 1 1 γ 1 2, Q.eval f = 0 → A.cost f = N₁) ∧
          (∀ f ∈ korobovCone 1 1 γ 1 2, Q.eval f ≠ 0 → A.cost f = N₁ + N₂ (Q.eval f)) ∧
          (∀ f : KorobovSpace 1 1 γ, Q.eval f = 0 → A.eval f = 0) ∧
          (∀ f : KorobovSpace 1 1 γ, Q.eval f ≠ 0 →
            A.eval f = (rankOneLatticeApproxL2 (d := 1) (α := 1) (γ := γ)
              (N₂ (Q.eval f)) (hn₂ (Q.eval f)) (M₂ (Q.eval f))).eval f)) ∧
      (IsWeaklySolvable (korobovEmbedL2 1 1 γ) (korobovCone 1 1 γ 1 2)
          (standardInfoKorobov 1 1 γ) ∧
        ∀ ε : ℝ, 0 < ε →
          ∃ A : VarAlg ℂ (KorobovSpace 1 1 γ)
              (Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 1))))
              (standardInfoKorobov 1 1 γ) (korobovCone 1 1 γ 1 2),
            IsEpsApprox A (korobovEmbedL2 1 1 γ) ε ∧
            (A.cost 0 : ℕ∞) ≤
              2 * infoComp (σ_min / (5 * 2)) (korobovEmbedL2 1 1 γ)
                (Metric.closedBall (0 : KorobovSpace 1 1 γ) 1) (standardInfoKorobov 1 1 γ) ∧
            (∀ f ∈ korobovCone 1 1 γ 1 2, f ≠ 0 →
              (A.cost f : ℕ∞) ≤
                2 * infoComp (min (σ_min / (5 * 2)) (ε / (7 * 2 * ‖f‖)))
                  (korobovEmbedL2 1 1 γ) (Metric.closedBall (0 : KorobovSpace 1 1 γ) 1)
                  (standardInfoKorobov 1 1 γ)) ∧
            (∀ f ∈ korobovCone 1 1 γ 1 2, ε < σ_min * ‖f‖ →
              (A.cost f : ℕ∞) ≤
                2 * infoComp (ε / (7 * 2 * ‖f‖))
                  (korobovEmbedL2 1 1 γ) (Metric.closedBall (0 : KorobovSpace 1 1 γ) 1)
                  (standardInfoKorobov 1 1 γ))) := by
  intro γ hpos hinv hM_ne σ_min
  let e₀ : KorobovSpace 1 1 γ :=
    UnitAddTorus.WeightedFourierSpace.fourierMode (d := 1) (r := QMC.korobovWeight 1 γ) 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : KorobovSpace 1 1 γ ↦ f.coeff 0) h0
    simp [e₀] at hcoeff
  have hnt : Nontrivial (KorobovSpace 1 1 γ) := ⟨⟨e₀, 0, he₀_ne⟩⟩
  have h0_mem : (0 : Fin 1 → ℤ) ∈ korobovPilotSet 1 1 γ 1 :=
    (mem_korobovPilotSet (d := 1) (α := 1) (γ := γ) zero_lt_one fun _ ↦ zero_lt_one).mpr
      (by simp [γ])
  have hTe₀ : T_korobov 1 1 γ 1 e₀ = e₀ := by
    ext k
    rw [T_korobov_coeff]
    by_cases hk : k = 0
    · subst hk; simp [h0_mem]
    · simp [e₀, hk]
  have he₀_cone : e₀ ∈ korobovCone 1 1 γ 1 2 := by
    rw [mem_korobovCone_iff, hTe₀]
    linarith [norm_nonneg e₀]
  exact ⟨hnt, he₀_cone, he₀_ne,
    fun ε hε ↦ korobovCone_explicit_lattice_twoStage (d := 1) (α := 1) (γ := γ)
      (by norm_num) (fun _ ↦ zero_lt_one) 1 (by norm_num : (0 : ℝ) < 2) hε,
    korobovCone_cost_on_cone (d := 1) (α := 1) (γ := γ)
      (by norm_num) (fun _ ↦ zero_lt_one) hM_ne (by norm_num : (0 : ℝ) < 2)⟩

end KorobovConeSolvability

end

end Papers.arxiv_2311_15767
