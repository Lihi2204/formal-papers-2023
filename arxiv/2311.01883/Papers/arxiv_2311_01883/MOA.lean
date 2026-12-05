module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.DichotomicMinmax
public import Papers.arxiv_2311_01883.SingleObjOptPess

/-!
# Multiobjective Optimizer's Approach (MOA)

This module formalizes Section 5.2 of Chlumsky-Harttmann, Schmidt, and
Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`),
covering:

1. **Product-uncertainty scalarization reformulation**:
   `weightedRobustObj`, `barUncertainty`, `barWeightedObj`, `lem_hilfslemma`,
   `lem_hilfslemma_isMinOn`, and coordinatewise extreme-point attainment
   `exists_mem_extremePoints_isMaxOn_barWeightedObj`.
2. **Baseline MOA and warm-start modifications (`MOA-ws1`, `MOA-ws2`)**:
   `IsMOAInit`, `IsMOAStep`, `IsMOARun`, `IsMOAWS1Run`, `IsMOAWS2Run`, reduction to
   `IsDichotomicRun`, correctness theorems `lem_moa_works_finite`, `lem_moa_works_polytope`,
   `lem_moa_ws1_works_finite`, `lem_moa_ws1_works_polytope`, `lem_moa_ws2_works_finite`,
   `lem_moa_ws2_works_polytope`, existence theorems `exists_moaRun_of_isBRO`,
   `exists_moaWS1Run_of_isBRO`, `exists_moaWS2Run_of_isBRO`, and a concrete worked witness.

## Main declarations

- **Product-uncertainty reformulation**:
  `Papers.arxiv_2311_01883.weightedRobustObj`, `Papers.arxiv_2311_01883.barUncertainty`,
  `Papers.arxiv_2311_01883.barWeightedObj`,
  `Papers.arxiv_2311_01883.extremePoints_barUncertainty`,
  `Papers.arxiv_2311_01883.lem_hilfslemma`, `Papers.arxiv_2311_01883.lem_hilfslemma_isMinOn`,
  `Papers.arxiv_2311_01883.exists_mem_extremePoints_isMaxOn_barWeightedObj`.
- **MOA and warm-start variants**:
  `Papers.arxiv_2311_01883.IsMOAInit`, `Papers.arxiv_2311_01883.IsMOAStep`,
  `Papers.arxiv_2311_01883.IsMOARun`, `Papers.arxiv_2311_01883.IsMOAWS1Run`,
  `Papers.arxiv_2311_01883.IsMOAWS2Run`, `Papers.arxiv_2311_01883.IsMOARun.isDichotomicRun`,
  `Papers.arxiv_2311_01883.IsMOAWS1Run.isDichotomicRun`,
  `Papers.arxiv_2311_01883.IsMOAWS2Run.isDichotomicRun`,
  `Papers.arxiv_2311_01883.lem_moa_works_finite`,
  `Papers.arxiv_2311_01883.lem_moa_works_polytope`,
  `Papers.arxiv_2311_01883.exists_moaRun_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_moaWS1Run_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_moaWS2Run_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_nontrivial_moa_witness`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section `\label{sec:MOA}`:

- `\eqref{eq:PUlambda}`, `\eqref{eq:PU_bar}`, and `\label{lem:Hilfslemma}`:
  `Papers.arxiv_2311_01883.lem_hilfslemma`,
  `Papers.arxiv_2311_01883.lem_hilfslemma_isMinOn`.
- `\label{algo:MOA}` and `\label{lem:MOA-works}`:
  `Papers.arxiv_2311_01883.IsMOAInit`, `Papers.arxiv_2311_01883.IsMOAStep`,
  `Papers.arxiv_2311_01883.IsMOARun`, `Papers.arxiv_2311_01883.lem_moa_works_finite`,
  `Papers.arxiv_2311_01883.lem_moa_works_polytope`,
  `Papers.arxiv_2311_01883.exists_moaRun_of_isBRO`.
- Warm-start modifications `MOA-ws1` and `MOA-ws2`:
  `Papers.arxiv_2311_01883.IsMOAWS1Run`, `Papers.arxiv_2311_01883.IsMOAWS2Run`,
  `Papers.arxiv_2311_01883.exists_moaWS1Run_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_moaWS2Run_of_isBRO`.

## Formalization Notes

In `arXiv:2311.01883v1`, the proof of Lemma `\label{lem:MOA-works}` states that quasiconvexity of
`\bar{f}_\lambda(x, \bar{\xi}) = \lambda_1 f_1(x, \xi_1) + \lambda_2 f_2(x, \xi_2)` on
`\bar{\mathcal{U}} = \mathcal{U} \times \mathcal{U}` is inherited from quasiconvexity of
`f_1(x, \cdot)` and `f_2(x, \cdot)` on `\mathcal{U}`. Nonnegative sums of quasiconvex functions
need not be quasiconvex (see `Papers/arxiv_2311_01883/ErrataCounterexamples.lean`). Nevertheless,
because `\bar{f}_\lambda(x, (\xi_1, \xi_2))` is separable in `\xi_1` and `\xi_2` with
`\lambda \ge 0`, maximizing `\bar{f}_\lambda(x, \cdot)` over `\mathcal{U} \times \mathcal{U}`
reduces to maximizing each component `f_i(x, \cdot)` independently over `\mathcal{U}`, which
attains its maximum on `\ext(\mathcal{U}) \times \ext(\mathcal{U}) = \ext(\bar{\mathcal{U}})`
(`exists_mem_extremePoints_isMaxOn_barWeightedObj`), preserving Lemma `\label{lem:MOA-works}`.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Pointwise

/-! ### Product-uncertainty scalarization reformulation (`lem:Hilfslemma`) -/

section Hilfslemma

/-- Weighted scalarized robust objective `∑ i : Fin 2, lam i * robustObj f U x i` of
`P(U, lam)` (`\eqref{eq:PUlambda}`). -/
@[expose] noncomputable def weightedRobustObj {U_dec Ξ : Type*} (U : Set Ξ)
    (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ) (x : U_dec) : ℝ :=
  ∑ i : Fin 2, lam i * robustObj f U x i

/-- Definitional equality for `Papers.arxiv_2311_01883.weightedRobustObj`. -/
theorem weightedRobustObj_def {U_dec Ξ : Type*} (U : Set Ξ)
    (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ) :
    weightedRobustObj U f lam = fun x ↦ ∑ i : Fin 2, lam i * robustObj f U x i := rfl

/-- Evaluation lemma for `Papers.arxiv_2311_01883.weightedRobustObj`. -/
@[simp, grind =]
theorem weightedRobustObj_apply {U_dec Ξ : Type*} (U : Set Ξ)
    (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ) (x : U_dec) :
    weightedRobustObj U f lam x = ∑ i : Fin 2, lam i * robustObj f U x i := rfl

/-- Product uncertainty set `Ū = U × U` (`Fin 2 → Ξ`) used in `\eqref{eq:PU_bar}`. -/
@[expose] def barUncertainty {Ξ : Type*} (U : Set Ξ) : Set (Fin 2 → Ξ) :=
  {ξbar | ∀ i : Fin 2, ξbar i ∈ U}

/-- Definitional equality for `Papers.arxiv_2311_01883.barUncertainty`. -/
theorem barUncertainty_def {Ξ : Type*} (U : Set Ξ) :
    barUncertainty U = {ξbar | ∀ i : Fin 2, ξbar i ∈ U} := rfl

/-- Membership characterization for `Papers.arxiv_2311_01883.barUncertainty`. -/
@[simp, grind =]
theorem mem_barUncertainty_iff {Ξ : Type*} {U : Set Ξ} {ξbar : Fin 2 → Ξ} :
    ξbar ∈ barUncertainty U ↔ ∀ i : Fin 2, ξbar i ∈ U := Iff.rfl

/-- Nonemptiness of `barUncertainty U`. -/
theorem barUncertainty_nonempty {Ξ : Type*} {U : Set Ξ} (hU : U.Nonempty) :
    (barUncertainty U).Nonempty := ⟨fun _ ↦ hU.some, fun _ ↦ hU.some_mem⟩

/-- Finiteness of `barUncertainty U` when `U` is finite. -/
theorem barUncertainty_finite {Ξ : Type*} {U : Set Ξ} (hU : U.Finite) :
    (barUncertainty U).Finite := by
  rw [show barUncertainty U = Set.pi Set.univ fun _ : Fin 2 ↦ U by ext; simp]
  exact Set.Finite.pi fun _ ↦ hU

/-- Compactness of `barUncertainty U` when `U` is compact. -/
theorem isCompact_barUncertainty {Ξ : Type*} [TopologicalSpace Ξ] {U : Set Ξ}
    (hU : IsCompact U) : IsCompact (barUncertainty U) := by
  rw [show barUncertainty U = Set.pi Set.univ fun _ : Fin 2 ↦ U by ext; simp]
  exact isCompact_univ_pi fun _ ↦ hU

/-- Extreme points of the product set `barUncertainty U` coincide with products of extreme points
of `U`. -/
theorem extremePoints_barUncertainty {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Set E) :
    (barUncertainty U).extremePoints ℝ = barUncertainty (U.extremePoints ℝ) := by
  classical
  ext ξbar; simp only [mem_extremePoints_iff_left, mem_barUncertainty_iff]
  refine ⟨fun ⟨hξbar, hex⟩ i ↦ ⟨hξbar i, fun x hx y hy ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩,
    fun hall ↦ ⟨fun i ↦ (hall i).1, fun xbar hxbar ybar hybar ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩⟩
  · let xbar : Fin 2 → E := Function.update ξbar i x
    let ybar : Fin 2 → E := Function.update ξbar i y
    have hxbar : ∀ j, xbar j ∈ U := fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [xbar, *]
    have hybar : ∀ j, ybar j ∈ U := fun j ↦ by
      by_cases hji : j = i <;> [subst hji; skip] <;> simp [ybar, *]
    have hcomb_bar : a • xbar + b • ybar = ξbar := by
      ext j; by_cases hji : j = i
      · subst hji; simpa [xbar, ybar] using hcomb
      · simp [xbar, ybar, hji, ← add_smul, hab]
    simpa [xbar] using congrFun (hex xbar hxbar ybar hybar ⟨a, b, ha, hb, hab, hcomb_bar⟩) i
  · ext i; exact (hall i).2 (xbar i) (hxbar i) (ybar i) (hybar i)
      ⟨a, b, ha, hb, hab, congrFun hcomb i⟩

/-- Product-uncertainty scalarized objective `f̄_lam(x, ξbar) = ∑ i : Fin 2, lam i * f x (ξbar i) i`
in `\eqref{eq:PU_bar}`. -/
@[expose] def barWeightedObj {U_dec Ξ : Type*} (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ)
    (x : U_dec) (ξbar : Fin 2 → Ξ) : ℝ := ∑ i : Fin 2, lam i * f x (ξbar i) i

/-- Definitional equality for `Papers.arxiv_2311_01883.barWeightedObj`. -/
theorem barWeightedObj_def {U_dec Ξ : Type*} (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ) :
    barWeightedObj f lam = fun x ξbar ↦ ∑ i : Fin 2, lam i * f x (ξbar i) i := rfl

/-- Evaluation lemma for `Papers.arxiv_2311_01883.barWeightedObj`. -/
@[simp, grind =]
theorem barWeightedObj_apply {U_dec Ξ : Type*} (f : U_dec → Ξ → Fin 2 → ℝ) (lam : Fin 2 → ℝ)
    (x : U_dec) (ξbar : Fin 2 → Ξ) :
    barWeightedObj f lam x ξbar = ∑ i : Fin 2, lam i * f x (ξbar i) i := rfl

/-- Lemma `lem:Hilfslemma`: for `0 ≤ lam`, nonempty `U`, and upper-bounded `f x · i` on `U`,
the weighted robust objective `∑ i, lam i * robustObj f U x i` equals the single-objective robust
counterpart `singleRobustObj (barWeightedObj f lam) (barUncertainty U) x`. -/
theorem lem_hilfslemma {U_dec Ξ : Type*} {U : Set Ξ} {f : U_dec → Ξ → Fin 2 → ℝ}
    {lam : Fin 2 → ℝ} {x : U_dec} (hU_ne : U.Nonempty) (hlam : ∀ i : Fin 2, 0 ≤ lam i)
    (hbdd : ∀ i : Fin 2, BddAbove ((fun ξ ↦ f x ξ i) '' U)) :
    weightedRobustObj U f lam x =
      singleRobustObj (barWeightedObj f lam) (barUncertainty U) x := by
  have hbdd_bar : BddAbove ((fun ξbar ↦ barWeightedObj f lam x ξbar) '' barUncertainty U) := by
    refine ⟨weightedRobustObj U f lam x, ?_⟩; rintro _ ⟨ξbar, hξbar, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_robustObj_of_mem (hbdd i) (hξbar i)) (hlam i)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · have hex_i : ∀ i : Fin 2, ∃ ξ ∈ U,
        lam i * robustObj f U x i ≤ lam i * f x ξ i + ε / 2 := fun i ↦ by
      rcases eq_or_lt_of_le (hlam i) with hi0 | hipos
      · exact ⟨hU_ne.some, hU_ne.some_mem, by simp [← hi0]; linarith⟩
      · have hlt : robustObj f U x i - (ε / 2) / lam i < robustObj f U x i :=
          sub_lt_self _ (div_pos (half_pos hε) hipos)
        rw [robustObj_apply, lt_csSup_iff (hbdd i) (hU_ne.image _)] at hlt
        obtain ⟨_, ⟨ξ, hξ, rfl⟩, hgt⟩ := hlt
        have hmul := mul_lt_mul_of_pos_left hgt hipos
        rw [mul_sub, mul_div_cancel₀ _ hipos.ne', ← robustObj_apply] at hmul
        exact ⟨ξ, hξ, by linarith⟩
    obtain ⟨ξ₀, hξ₀, hle₀⟩ := hex_i 0; obtain ⟨ξ₁, hξ₁, hle₁⟩ := hex_i 1
    let ξbar : Fin 2 → Ξ := ![ξ₀, ξ₁]
    have hξbar : ξbar ∈ barUncertainty U := fun i ↦ by fin_cases i <;> assumption
    have hle_sup := le_singleRobustObj_of_mem (h := barWeightedObj f lam) (x := x) hbdd_bar hξbar
    have hbar_val : barWeightedObj f lam x ξbar = lam 0 * f x ξ₀ 0 + lam 1 * f x ξ₁ 1 := by
      simp [barWeightedObj_apply, Fin.sum_univ_two, ξbar]
    rw [weightedRobustObj_apply, Fin.sum_univ_two]; linarith
  · rw [singleRobustObj_apply]; refine csSup_le ((barUncertainty_nonempty hU_ne).image _) ?_
    rintro _ ⟨ξbar, hξbar, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_robustObj_of_mem (hbdd i) (hξbar i)) (hlam i)

/-- Minimizer equivalence for Lemma `lem:Hilfslemma`: `x` minimizes `weightedRobustObj U f lam`
over `X` if and only if `x` minimizes `singleRobustObj (barWeightedObj f lam) (barUncertainty U)`
over `X`. -/
theorem lem_hilfslemma_isMinOn {U_dec Ξ : Type*} {X : Set U_dec} {U : Set Ξ}
    {f : U_dec → Ξ → Fin 2 → ℝ} {lam : Fin 2 → ℝ} {x : U_dec}
    (hU_ne : U.Nonempty) (hlam : ∀ i : Fin 2, 0 ≤ lam i)
    (hbdd : ∀ z ∈ X, ∀ i : Fin 2, BddAbove ((fun ξ ↦ f z ξ i) '' U)) (hx : x ∈ X) :
    IsMinOn (weightedRobustObj U f lam) X x ↔
      IsMinOn (singleRobustObj (barWeightedObj f lam) (barUncertainty U)) X x := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal]
  exact forall₂_congr fun z hz ↦ by
    rw [lem_hilfslemma hU_ne hlam (hbdd x hx), lem_hilfslemma hU_ne hlam (hbdd z hz)]

/-- Coordinatewise extreme-point maximization of `barWeightedObj f lam x` over `barUncertainty U`
for `0 ≤ lam`, without requiring joint quasiconvexity of `barWeightedObj f lam x`. -/
theorem exists_mem_extremePoints_isMaxOn_barWeightedObj {U_dec E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {f : U_dec → E → Fin 2 → ℝ} {lam : Fin 2 → ℝ} {x : U_dec}
    (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U)
    (hqc : ∀ i : Fin 2, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i))
    (hlam : ∀ i : Fin 2, 0 ≤ lam i) :
    ∃ ξbar ∈ (barUncertainty U).extremePoints ℝ,
      IsMaxOn (fun ηbar ↦ barWeightedObj f lam x ηbar) (barUncertainty U) ξbar := by
  obtain ⟨ξ₀, hξ₀_ext, hmax₀⟩ :=
    exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU (hqc 0)
  obtain ⟨ξ₁, hξ₁_ext, hmax₁⟩ :=
    exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU (hqc 1)
  refine ⟨![ξ₀, ξ₁], extremePoints_barUncertainty U ▸ fun i ↦ by fin_cases i <;> assumption,
    fun ηbar hηbar ↦ ?_⟩
  change barWeightedObj f lam x ηbar ≤ barWeightedObj f lam x ![ξ₀, ξ₁]
  simp only [barWeightedObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact add_le_add (mul_le_mul_of_nonneg_left (hmax₀ (hηbar 0)) (hlam 0))
    (mul_le_mul_of_nonneg_left (hmax₁ (hηbar 1)) (hlam 1))

end Hilfslemma

/-! ### Algorithm `algo:MOA` and warm-start variants (`MOA-ws1`, `MOA-ws2`) -/

section MOA

/-- Initialization phase (lines 2–13) of Algorithm `algo:MOA`: four single-objective
optimization–pessimization runs (`algo:OptPess-single-objective`) computing the lexicographic
boundary points `(xL, yL)` and `(xR, yR)` and initializing `(L₀, Y₀, X₀)`. -/
def IsMOAInit {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ U_init3 : Set (Fin m → ℝ))
    (U_seq1 U_seq2 U_seq3 U_seq4 : ℕ → Set (Fin m → ℝ))
    (x_seq1 x_seq2 x_seq3 x_seq4 : ℕ → Fin n → ℝ) (ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 : ℕ → Fin m → ℝ)
    (K1 K2 K3 K4 : ℕ) (L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y₀ : Finset (Fin 2 → ℝ)) (X₀ : Finset (Fin n → ℝ)) : Prop :=
  let X := broFeasibleSet P k_int
  let ε₁ := singleRobustObj (fun x ξ ↦ f x ξ 0) U (x_seq1 K1)
  let ε₂ := singleRobustObj (fun x ξ ↦ f x ξ 1) U (x_seq3 K3)
  let xL := x_seq2 K2; let yL := robustObj f U xL; let xR := x_seq4 K4; let yR := robustObj f U xR
  IsSingleOptPessRun X U (fun x ξ ↦ f x ξ 0) U₀ U_seq1 x_seq1 ξ_seq1 K1 ∧
  IsSingleOptPessRun {x ∈ X | robustObj f U x 0 ≤ ε₁} U (fun x ξ ↦ f x ξ 1)
    (U_seq1 (K1 + 1)) U_seq2 x_seq2 ξ_seq2 K2 ∧
  IsSingleOptPessRun X U (fun x ξ ↦ f x ξ 1) U_init3 U_seq3 x_seq3 ξ_seq3 K3 ∧
  IsSingleOptPessRun {x ∈ X | robustObj f U x 1 ≤ ε₂} U (fun x ξ ↦ f x ξ 0)
    (U_seq3 (K3 + 1)) U_seq4 x_seq4 ξ_seq4 K4 ∧
  (yL = yR → L₀ = [] ∧ (X₀ : Set (Fin n → ℝ)) = {xL}) ∧
  (yL ≠ yR → L₀ = [(yL, yR)] ∧ (X₀ : Set (Fin n → ℝ)) = {xL, xR}) ∧
  (Y₀ : Set (Fin 2 → ℝ)) = {yL, yR}

/-- Any valid initialization `IsMOAInit` on a `(BRO)` instance induces `IsDichotomicInit`. -/
theorem IsMOAInit.isDichotomicInit {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ U_init3 : Set (Fin m → ℝ)} {U_seq1 U_seq2 U_seq3 U_seq4 : ℕ → Set (Fin m → ℝ)}
    {x_seq1 x_seq2 x_seq3 x_seq4 : ℕ → Fin n → ℝ} {ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 : ℕ → Fin m → ℝ}
    {K1 K2 K3 K4 : ℕ} {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset (Fin n → ℝ)} (hbro : IsBRO P k_int U f)
    (hinit : IsMOAInit P k_int U f U₀ U_init3 U_seq1 U_seq2 U_seq3 U_seq4
      x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4 L₀ Y₀ X₀) :
    IsDichotomicInit (broFeasibleSet P k_int) (robustObj f U)
      (x_seq2 K2) (x_seq4 K4) L₀ Y₀ X₀ := by
  let X := broFeasibleSet P k_int
  have hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x hx i ↦
    hbro.isCompact_U.bddAbove_image (hbro.isBROFiniteObj.2 x hx i)
  obtain ⟨hrun1, hrun2, hrun3, hrun4, hL0_eq, hL0_ne, hY₀⟩ := hinit
  have hopt1 := lem_optPessSingleObjective_optimal hrun1 fun x hx ↦ hbdd x hx 0
  have hopt2 := lem_optPessSingleObjective_optimal hrun2 fun x hx ↦ hbdd x hx.1 1
  have hopt3 := lem_optPessSingleObjective_optimal hrun3 fun x hx ↦ hbdd x hx 1
  have hopt4 := lem_optPessSingleObjective_optimal hrun4 fun x hx ↦ hbdd x hx.1 0
  have hlexL : IsLexMinLeft (robustObj f U '' X) (robustObj f U (x_seq2 K2)) := by
    rw [isLexMinLeft_iff]; refine ⟨⟨x_seq2 K2, hopt2.1.1, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hopt2.1.2.trans ((robustObj_apply_eq_singleRobustObj f U x 0).symm ▸ hopt1.2.1 hx)
    · rintro _ ⟨x, hx, rfl⟩ hx0
      have hmin2 : singleRobustObj (fun u ξ ↦ f u ξ 1) U (x_seq2 K2) ≤
          singleRobustObj (fun u ξ ↦ f u ξ 1) U x := hopt2.2.1 ⟨hx, hx0.trans hopt2.1.2⟩
      simpa only [robustObj_apply_eq_singleRobustObj] using hmin2
  have hlexR : IsLexMinRight (robustObj f U '' X) (robustObj f U (x_seq4 K4)) := by
    rw [isLexMinRight_iff]; refine ⟨⟨x_seq4 K4, hopt4.1.1, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hopt4.1.2.trans ((robustObj_apply_eq_singleRobustObj f U x 1).symm ▸ hopt3.2.1 hx)
    · rintro _ ⟨x, hx, rfl⟩ hx1
      have hmin4 : singleRobustObj (fun u ξ ↦ f u ξ 0) U (x_seq4 K4) ≤
          singleRobustObj (fun u ξ ↦ f u ξ 0) U x := hopt4.2.1 ⟨hx, hx1.trans hopt4.1.2⟩
      simpa only [robustObj_apply_eq_singleRobustObj] using hmin4
  exact isDichotomicInit_iff.mpr ⟨hopt2.1.1, hopt4.1.1, hlexL, hlexR, hL0_eq, hL0_ne, hY₀⟩

/-- One outer dichotomic iteration (lines 14–23) of Algorithm `algo:MOA` using
`IsSingleOptPessRun` on `barWeightedObj f lam` over `barUncertainty U` initialized at
`barUncertainty U_init`. -/
def IsMOAStep {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U_init : Set (Fin m → ℝ))
    (L_t : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))) (Y_t : Finset (Fin 2 → ℝ))
    (X_t : Finset (Fin n → ℝ)) (L_next : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Y_next : Finset (Fin 2 → ℝ)) (X_next : Finset (Fin n → ℝ))
    (Ubar_seq : ℕ → Set (Fin 2 → Fin m → ℝ)) (x_seq : ℕ → Fin n → ℝ)
    (ξbar_seq : ℕ → Fin 2 → Fin m → ℝ) (K_sub : ℕ) : Prop :=
  ∃ (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))),
    L_t = (yl, yr) :: rest ∧
    let lam := chordNormal yl yr; let x_star := x_seq K_sub; let y_star := robustObj f U x_star
    IsSingleOptPessRun (broFeasibleSet P k_int) (barUncertainty U) (barWeightedObj f lam)
      (barUncertainty U_init) Ubar_seq x_seq ξbar_seq K_sub ∧
    (∑ i, lam i * y_star i < ∑ i, lam i * yl i →
      L_next = rest ++ [(yl, y_star), (y_star, yr)] ∧
      (Y_next : Set (Fin 2 → ℝ)) = insert y_star (Y_t : Set (Fin 2 → ℝ)) ∧
      (X_next : Set (Fin n → ℝ)) = insert x_star (X_t : Set (Fin n → ℝ))) ∧
    (¬ ∑ i, lam i * y_star i < ∑ i, lam i * yl i →
      L_next = rest ∧ Y_next = Y_t ∧ X_next = X_t)

/-- Any valid step `IsMOAStep` on a `(BRO)` instance whose active pair `(yl, yr)` satisfies
`yl 0 < yr 0` and `yr 1 < yl 1` induces `IsDichotomicStep`. -/
theorem IsMOAStep.isDichotomicStep {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U_init : Set (Fin m → ℝ)} {L_t L_next : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y_t Y_next : Finset (Fin 2 → ℝ)} {X_t X_next : Finset (Fin n → ℝ)}
    {Ubar_seq : ℕ → Set (Fin 2 → Fin m → ℝ)} {x_seq : ℕ → Fin n → ℝ}
    {ξbar_seq : ℕ → Fin 2 → Fin m → ℝ} {K_sub : ℕ} (hbro : IsBRO P k_int U f)
    (hpair : ∀ p ∈ L_t, p.1 0 < p.2 0 ∧ p.2 1 < p.1 1)
    (hstep : IsMOAStep P k_int U f U_init L_t Y_t X_t L_next Y_next X_next
      Ubar_seq x_seq ξbar_seq K_sub) :
    IsDichotomicStep (broFeasibleSet P k_int) (robustObj f U)
      L_t Y_t X_t L_next Y_next X_next := by
  obtain ⟨yl, yr, rest, hLt, hrun_sub, hlt_branch, hge_branch⟩ := hstep
  obtain ⟨hlt0, hlt1⟩ := hpair (yl, yr) (hLt ▸ List.mem_cons_self ..)
  have hlam_pos := chordNormal_pos hlt0 hlt1
  have hbdd_f : ∀ x ∈ broFeasibleSet P k_int, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) :=
    fun x hx i ↦ hbro.isCompact_U.bddAbove_image (hbro.isBROFiniteObj.2 x hx i)
  have hopt := lem_optPessSingleObjective_optimal hrun_sub fun x hx ↦
    ⟨weightedRobustObj U f (chordNormal yl yr) x, by
      rintro _ ⟨ξbar, hξbar, rfl⟩
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (le_robustObj_of_mem (hbdd_f x hx i) (hξbar i)) (hlam_pos i).le⟩
  exact isDichotomicStep_iff.mpr ⟨yl, yr, rest, x_seq K_sub, hLt, hopt.1,
    (lem_hilfslemma_isMinOn hbro.nonempty_U (fun i ↦ (hlam_pos i).le) hbdd_f hopt.1).mpr hopt.2.1,
    hlt_branch, hge_branch⟩

/-- A complete terminating run of baseline Algorithm `algo:MOA` (re-initializing every subproblem
from `U₀` / `barUncertainty U₀`). -/
def IsMOARun {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) : Prop :=
  (∃ U_seq1 U_seq2 U_seq3 U_seq4 x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4
      K1 K2 K3 K4,
    IsMOAInit P k_int U f U₀ U₀ U_seq1 U_seq2 U_seq3 U_seq4
      x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4
      (Lseq 0) (Yseq 0) (Xseq 0)) ∧
  (∀ t < T, ∃ Ubar_seq x_seq ξbar_seq K_sub,
    IsMOAStep P k_int U f U₀ (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
      (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub) ∧ Lseq T = []

/-- Warm-start Variant 1 (`MOA-ws1`): initializes each single-objective call with the final
accumulated scenario set `U_final` of all previous calls. -/
def IsMOAWS1Run {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) : Prop :=
  ∃ U_acum : ℕ → Set (Fin m → ℝ),
    (∃ U_seq1 U_seq2 U_seq3 U_seq4 x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4
        K1 K2 K3 K4,
      IsMOAInit P k_int U f U₀ (U_seq2 (K2 + 1)) U_seq1 U_seq2 U_seq3 U_seq4
        x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4
        (Lseq 0) (Yseq 0) (Xseq 0) ∧ U_acum 0 = U_seq4 (K4 + 1)) ∧
    (∀ t < T, ∃ Ubar_seq x_seq ξbar_seq K_sub,
      IsMOAStep P k_int U f (U_acum t) (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
        (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub ∧
      U_acum (t + 1) =
        U_acum t ∪ {ξ | ∃ ξbar ∈ Ubar_seq (K_sub + 1), ∃ i, ξ = ξbar i}) ∧ Lseq T = []

/-- Warm-start Variant 2 (`MOA-ws2`): initializes each single-objective call with `U₀` augmented
only by the worst-case scenarios `ξ^{WC}` of previously found optimal solutions `xL`, `xR`, and
`x*`. -/
def IsMOAWS2Run {n m : ℕ} (P : Set (Fin n → ℝ)) (k_int : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) (U₀ : Set (Fin m → ℝ))
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) : Prop :=
  ∃ U_wc : ℕ → Set (Fin m → ℝ),
    (∃ U_seq1 U_seq2 U_seq3 U_seq4 x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4
        K1 K2 K3 K4,
      IsMOAInit P k_int U f U₀ (U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2}) U_seq1 U_seq2 U_seq3 U_seq4
        x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4
        (Lseq 0) (Yseq 0) (Xseq 0) ∧ U_wc 0 = U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2, ξ_seq3 K3, ξ_seq4 K4}) ∧
    (∀ t < T, ∃ Ubar_seq x_seq ξbar_seq K_sub,
      IsMOAStep P k_int U f (U_wc t) (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
        (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub ∧
      U_wc (t + 1) = U_wc t ∪ {(ξbar_seq K_sub) 0, (ξbar_seq K_sub) 1}) ∧ Lseq T = []

private def IsPFWeightedMin (Y : Set (Fin 2 → ℝ)) (y : Fin 2 → ℝ) : Prop :=
  y ∈ paretoFrontSet Y ∧ ∃ μ : Fin 2 → ℝ,
    (∀ i, 0 ≤ μ i) ∧ μ ≠ 0 ∧ IsMinOn (fun z ↦ ∑ i, μ i * z i) Y y

private lemma isDichotomicInit_pair_supp_bounds {n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {xL xR : Fin n → ℝ}
    {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset (Fin n → ℝ)}
    (hdich0 : IsDichotomicInit X (robustObj f U) xL xR L₀ Y₀ X₀) :
    ∀ p ∈ L₀, IsPFWeightedMin (robustObj f U '' X) p.1 ∧
      IsPFWeightedMin (robustObj f U '' X) p.2 ∧ p.1 0 < p.2 0 ∧ p.2 1 < p.1 1 := by
  obtain ⟨_, _, hlexL, hlexR, hL0_eq, hL0_ne, _⟩ := isDichotomicInit_iff.mp hdich0
  by_cases heq : robustObj f U xL = robustObj f U xR
  · simp [(hL0_eq heq).1]
  · rw [(hL0_ne heq).1]; intro p hp; simp only [List.mem_singleton] at hp; subst hp
    have h0_le := hlexL.fst_le hlexR.mem; have h1_le := hlexR.snd_le hlexL.mem
    have h0_lt : robustObj f U xL 0 < robustObj f U xR 0 := lt_of_le_of_ne h0_le fun h0 ↦
      heq (by ext i; fin_cases i
              · exact h0
              · exact le_antisymm (hlexL.snd_le_of_fst_le hlexR.mem h0.ge) h1_le)
    have h1_lt : robustObj f U xR 1 < robustObj f U xL 1 := lt_of_le_of_ne h1_le fun h1 ↦
      heq (by ext i; fin_cases i
              · exact le_antisymm h0_le (hlexR.fst_le_of_snd_le hlexL.mem h1.ge)
              · exact h1.symm)
    exact ⟨⟨hlexL.mem_paretoFrontSet, ![1, 0], fun i ↦ by fin_cases i <;> norm_num,
        fun h ↦ by have := congrFun h 0; norm_num at this, hlexL.isMinOn_weighted⟩,
      ⟨hlexR.mem_paretoFrontSet, ![0, 1], fun i ↦ by fin_cases i <;> norm_num,
        fun h ↦ by have := congrFun h 1; norm_num at this, hlexR.isMinOn_weighted⟩, h0_lt, h1_lt⟩

private lemma pair_supp_bounds_of_isDichotomicStep {n m : ℕ} {X : Set (Fin n → ℝ)}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {L₁ L₂ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Y₁ Y₂ : Finset (Fin 2 → ℝ)}
    {X₁ X₂ : Finset (Fin n → ℝ)} (hstep_d : IsDichotomicStep X (robustObj f U) L₁ Y₁ X₁ L₂ Y₂ X₂)
    (hpair : ∀ p ∈ L₁, IsPFWeightedMin (robustObj f U '' X) p.1 ∧
      IsPFWeightedMin (robustObj f U '' X) p.2 ∧ p.1 0 < p.2 0 ∧ p.2 1 < p.1 1) :
    ∀ q ∈ L₂, IsPFWeightedMin (robustObj f U '' X) q.1 ∧
      IsPFWeightedMin (robustObj f U '' X) q.2 ∧ q.1 0 < q.2 0 ∧ q.2 1 < q.1 1 := by
  obtain ⟨yl, yr, rest, xStar, hLt, hxStar, hmin_w, hlt_br, hge_br⟩ :=
    isDichotomicStep_iff.mp hstep_d
  obtain ⟨⟨hyl_pf, μl, hμl0, hμl_ne, hμl_min⟩, ⟨hyr_pf, μr, hμr0, hμr_ne, hμr_min⟩, hlt0, hlt1⟩ :=
    hpair (yl, yr) (hLt ▸ List.mem_cons_self ..)
  by_cases hstrict :
      ∑ i, chordNormal yl yr i * robustObj f U xStar i < ∑ i, chordNormal yl yr i * yl i
  · rw [(hlt_br hstrict).1]
    have hmin_Y : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) (robustObj f U '' X)
        (robustObj f U xStar) := by rintro _ ⟨x, hx, rfl⟩; exact hmin_w hx
    have hsplit := strict_split_between_of_isMinOn hyl_pf hyr_pf hlt0 hlt1
      hμl0 hμl_ne hμl_min hμr0 hμr_ne hμr_min ⟨xStar, hxStar, rfl⟩ hmin_Y hstrict
    have hcn_pos := chordNormal_pos hlt0 hlt1
    have hSstar : IsPFWeightedMin (robustObj f U '' X) (robustObj f U xStar) :=
      ⟨supportedNondominatedSet_subset_paretoFrontSet _ hsplit.1, chordNormal yl yr,
        fun i ↦ (hcn_pos i).le, fun h ↦ (hcn_pos 0).ne' (congrFun h 0), hmin_Y⟩
    intro q hq; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq_rest | rfl | rfl
    · exact hpair q (hLt ▸ List.mem_cons_of_mem (yl, yr) hq_rest)
    · exact ⟨⟨hyl_pf, μl, hμl0, hμl_ne, hμl_min⟩, hSstar, hsplit.2.1.1, hsplit.2.2.2⟩
    · exact ⟨hSstar, ⟨hyr_pf, μr, hμr0, hμr_ne, hμr_min⟩, hsplit.2.1.2, hsplit.2.2.1⟩
  · rw [(hge_br hstrict).1]; exact fun q hq ↦ hpair q (hLt ▸ List.mem_cons_of_mem (yl, yr) hq)

private lemma isDichotomicRun_of_moa_init_and_steps {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {xL xR : Fin n → ℝ}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hbro : IsBRO P k_int U f)
    (hinit : IsDichotomicInit (broFeasibleSet P k_int) (robustObj f U)
      xL xR (Lseq 0) (Yseq 0) (Xseq 0))
    (hsteps : ∀ t < T, ∃ U_init Ubar_seq x_seq ξbar_seq K_sub,
      IsMOAStep P k_int U f U_init (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
        (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub)
    (hterm : Lseq T = []) :
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U) Lseq Yseq Xseq T := by
  let X := broFeasibleSet P k_int
  have hinv : ∀ t ≤ T, (∀ p ∈ Lseq t, IsPFWeightedMin (robustObj f U '' X) p.1 ∧
      IsPFWeightedMin (robustObj f U '' X) p.2 ∧ p.1 0 < p.2 0 ∧ p.2 1 < p.1 1) ∧
      (∀ t' < t, IsDichotomicStep X (robustObj f U)
        (Lseq t') (Yseq t') (Xseq t') (Lseq (t' + 1)) (Yseq (t' + 1)) (Xseq (t' + 1))) := by
    intro t; induction t with
    | zero => exact fun _ ↦ ⟨isDichotomicInit_pair_supp_bounds hinit,
        fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht; obtain ⟨hpair_t, hsteps_t⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨_, _, _, _, _, hstep_moa⟩ := hsteps t ht
      have hstep_d := hstep_moa.isDichotomicStep hbro fun p hp ↦ (hpair_t p hp).2.2
      refine ⟨pair_supp_bounds_of_isDichotomicStep hstep_d hpair_t, fun t' ht' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht' with hlt | rfl
      · exact hsteps_t t' hlt
      · exact hstep_d
  exact isDichotomicRun_iff.mpr ⟨⟨xL, xR, hinit⟩, (hinv T le_rfl).2, hterm⟩

/-- Every terminating run `IsMOARun` on a `(BRO)` instance induces `IsDichotomicRun`. -/
theorem IsMOARun.isDichotomicRun {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hbro : IsBRO P k_int U f)
    (hrun : IsMOARun P k_int U f U₀ Lseq Yseq Xseq T) :
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U) Lseq Yseq Xseq T := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinit⟩, hsteps, hterm⟩ := hrun
  exact isDichotomicRun_of_moa_init_and_steps hbro (hinit.isDichotomicInit hbro)
    (fun t ht ↦ ⟨U₀, hsteps t ht⟩) hterm

/-- Every terminating warm-start run `IsMOAWS1Run` on a `(BRO)` instance induces
`IsDichotomicRun`. -/
theorem IsMOAWS1Run.isDichotomicRun {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hbro : IsBRO P k_int U f)
    (hrun : IsMOAWS1Run P k_int U f U₀ Lseq Yseq Xseq T) :
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U) Lseq Yseq Xseq T := by
  obtain ⟨U_acum, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinit, -⟩, hsteps, hterm⟩ := hrun
  exact isDichotomicRun_of_moa_init_and_steps hbro (hinit.isDichotomicInit hbro)
    (fun t ht ↦ let ⟨Ub, xs, ξs, Ks, hs, _⟩ := hsteps t ht; ⟨U_acum t, Ub, xs, ξs, Ks, hs⟩) hterm

/-- Every terminating warm-start run `IsMOAWS2Run` on a `(BRO)` instance induces
`IsDichotomicRun`. -/
theorem IsMOAWS2Run.isDichotomicRun {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hbro : IsBRO P k_int U f)
    (hrun : IsMOAWS2Run P k_int U f U₀ Lseq Yseq Xseq T) :
    IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U) Lseq Yseq Xseq T := by
  obtain ⟨U_wc, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinit, -⟩, hsteps, hterm⟩ := hrun
  exact isDichotomicRun_of_moa_init_and_steps hbro (hinit.isDichotomicInit hbro)
    (fun t ht ↦ let ⟨Ub, xs, ξs, Ks, hs, _⟩ := hsteps t ht; ⟨U_wc t, Ub, xs, ξs, Ks, hs⟩) hterm

private lemma isCompact_image_robustObj_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k_int U f) :
    IsCompact (robustObj f U '' broFeasibleSet P k_int) := by
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k_int ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hbro.isBROFiniteObj.1 hbro.isBROFiniteObj.2
  exact hbro.isCompact_feasible.image_of_continuousOn
    (continuousOn_robustObj_of_isCompact hbro.nonempty_U hbro.isCompact_U hjoint)

private lemma moa_correctness_of_isDichotomicRun {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hbro : IsBRO P k_int U f)
    (hdich : IsDichotomicRun (broFeasibleSet P k_int) (robustObj f U) Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) := by
  have hcorr := dichotomicSearch_correctness (isCompact_image_robustObj_of_isBRO hbro)
    (finite_extremeSupportedNondominatedSet_bro hbro) hdich
  exact ⟨hcorr.1, hcorr.2.2.1, hcorr.2.2.2.1, hcorr.2.2.2.2.1⟩

/-- Lemma `lem:MOA-works` (finite `U` case): any terminating run of `algo:MOA` returns all
extreme supported nondominated points (after `dichotomicCornerFilter`) and an extreme supported
representative set of `BRO(U)` in finitely many outer dichotomic iterations. -/
theorem lem_moa_works_finite {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOARun P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inl ⟨hU_fin, hU_ne, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

/-- Lemma `lem:MOA-works` (polytopal `U` case): any terminating run of `algo:MOA` returns all
extreme supported nondominated points (after `dichotomicCornerFilter`) and an extreme supported
representative set of `BRO(U)` in finitely many outer dichotomic iterations. -/
theorem lem_moa_works_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU : Convex.IsCompactPolyhedron U)
    (hf : IsBROPolytopeObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOARun P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

/-- Warm-start variant `MOA-ws1` correctness (finite `U` case). -/
theorem lem_moa_ws1_works_finite {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOAWS1Run P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inl ⟨hU_fin, hU_ne, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

/-- Warm-start variant `MOA-ws1` correctness (polytopal `U` case). -/
theorem lem_moa_ws1_works_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU : Convex.IsCompactPolyhedron U)
    (hf : IsBROPolytopeObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOAWS1Run P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

/-- Warm-start variant `MOA-ws2` correctness (finite `U` case). -/
theorem lem_moa_ws2_works_finite {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ} {U : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOAWS2Run P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inl ⟨hU_fin, hU_ne, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

/-- Warm-start variant `MOA-ws2` correctness (polytopal `U` case). -/
theorem lem_moa_ws2_works_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))} {Yseq : ℕ → Finset (Fin 2 → ℝ)}
    {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ} (hP : Convex.IsCompactPolyhedron P) (hk : k_int ≤ n)
    (hX_ne : (broFeasibleSet P k_int).Nonempty) (hU : Convex.IsCompactPolyhedron U)
    (hf : IsBROPolytopeObj (broFeasibleSet P k_int) U f)
    (hrun : IsMOAWS2Run P k_int U f U₀ Lseq Yseq Xseq T) :
    ((Xseq T : Set (Fin n → ℝ)) ⊆ broFeasibleSet P k_int ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k_int)) ∧
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k_int) (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) :=
  have hbro := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  moa_correctness_of_isDichotomicRun hbro (hrun.isDichotomicRun hbro)

private lemma exists_singleOptPess_coord_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {S : Set (Fin n → ℝ)} {U_init : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hS_sub : S ⊆ broFeasibleSet P k_int)
    (hS_ne : S.Nonempty) (hS_comp : IsCompact S)
    (hU_init_fin : U_init.Finite) (hU_init_ne : U_init.Nonempty) (hU_init_sub : U_init ⊆ U)
    (i : Fin 2) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (x_seq : ℕ → Fin n → ℝ)
      (ξ_seq : ℕ → Fin m → ℝ) (K : ℕ),
      IsSingleOptPessRun S U (fun x ξ ↦ f x ξ i) U_init U_seq x_seq ξ_seq K ∧
      x_seq K ∈ S ∧
      IsMinOn (singleRobustObj (fun x ξ ↦ f x ξ i) U) S (x_seq K) ∧
      singleOptVal S U (fun x ξ ↦ f x ξ i) =
        singleRobustObj (fun x ξ ↦ f x ξ i) U (x_seq K) ∧
      U_seq (K + 1) ⊆ U ∧ (U_seq (K + 1)).Finite ∧ (U_seq (K + 1)).Nonempty ∧
      ξ_seq K ∈ U := by
  have hcont_x : ∀ ξ ∈ U, ContinuousOn (fun x ↦ f x ξ i) S := fun ξ hξ ↦
    ((hbro.isBROFiniteObj.1 ξ hξ i).mk'.continuous_of_finiteDimensional).continuousOn
  have hU_reg : U.Finite ∨ (Convex.IsCompactPolyhedron U ∧
      ∀ x ∈ S, ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) ∧
        QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i)) := by
    rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, -⟩ | ⟨hU_poly, hf_poly⟩
    · exact Or.inl hU_fin
    · exact Or.inr ⟨hU_poly, fun x hx ↦
        ⟨(hf_poly.2 x (hS_sub hx) i).2, (hf_poly.2 x (hS_sub hx) i).1⟩⟩
  obtain ⟨U_seq, x_seq, ξ_seq, K, hrun, hxK, hmin, hval⟩ :=
    exists_singleOptPessRun_of_isCompact hS_ne hS_comp hcont_x hU_reg
      hU_init_fin hU_init_ne hU_init_sub
  exact ⟨U_seq, x_seq, ξ_seq, K, hrun, hxK, hmin, hval,
    hrun.subset_U (K + 1) le_rfl, hrun.finite (K + 1) le_rfl,
    hrun.nonempty (K + 1) le_rfl,
    (isSingleOptPessStep_iff.mp ((isSingleOptPessRun_iff.mp hrun).2.2.2.2.1 K le_rfl)).2.2.1⟩

private lemma exists_singleOptPess_barWeighted_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)}
    {k_int : ℕ} {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U_init : Set (Fin m → ℝ)} {lam : Fin 2 → ℝ}
    (hbro : IsBRO P k_int U f) (hlam : ∀ i : Fin 2, 0 ≤ lam i)
    (hU_init_fin : U_init.Finite) (hU_init_ne : U_init.Nonempty) (hU_init_sub : U_init ⊆ U) :
    ∃ (Ubar_seq : ℕ → Set (Fin 2 → Fin m → ℝ)) (x_seq : ℕ → Fin n → ℝ)
      (ξbar_seq : ℕ → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsSingleOptPessRun (broFeasibleSet P k_int) (barUncertainty U) (barWeightedObj f lam)
        (barUncertainty U_init) Ubar_seq x_seq ξbar_seq K ∧
      Ubar_seq (K + 1) ⊆ barUncertainty U ∧ (Ubar_seq (K + 1)).Finite ∧
      ξbar_seq K ∈ barUncertainty U ∧
      IsMinOn (weightedRobustObj U f lam) (broFeasibleSet P k_int) (x_seq K) := by
  classical
  let X := broFeasibleSet P k_int
  have hbdd_f : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x hx i ↦
    hbro.isCompact_U.bddAbove_image (hbro.isBROFiniteObj.2 x hx i)
  have hbdd_bar : ∀ x ∈ X,
      BddAbove ((fun ξbar ↦ barWeightedObj f lam x ξbar) '' barUncertainty U) := fun x hx ↦ by
    refine ⟨weightedRobustObj U f lam x, ?_⟩; rintro _ ⟨ξbar, hξbar, rfl⟩
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (le_robustObj_of_mem (hbdd_f x hx i) (hξbar i)) (hlam i)
  have hopt_sub : ∀ Ubar' ⊆ barUncertainty U, Ubar'.Finite → Ubar'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj (barWeightedObj f lam) Ubar') X x := by
    intro Ubar' hsub hfin hne
    refine hbro.isCompact_feasible.exists_isMinOn hbro.feasible_nonempty ?_
    refine continuousOn_singleRobustObj_of_finite hfin hne fun ξbar hξbar ↦ ?_
    have hterm : ∀ i : Fin 2, Continuous (fun x : Fin n → ℝ ↦ lam i * f x (ξbar i) i) :=
      fun i ↦ continuous_const.mul
        (hbro.isBROFiniteObj.1 (ξbar i) (hsub hξbar i) i).mk'.continuous_of_finiteDimensional
    have hsum : Continuous (fun x : Fin n → ℝ ↦
        lam 0 * f x (ξbar 0) 0 + lam 1 * f x (ξbar 1) 1) := (hterm 0).add (hterm 1)
    exact (by simpa only [barWeightedObj_def, Fin.sum_univ_two] using hsum :
      Continuous fun x ↦ barWeightedObj f lam x ξbar).continuousOn
  obtain ⟨Sbar, hSbar_sub, hSbar_fin, hpess⟩ : ∃ Sbar : Set (Fin 2 → Fin m → ℝ),
      Sbar ⊆ barUncertainty U ∧ Sbar.Finite ∧
      ∀ x ∈ X, ∃ ξbar ∈ Sbar,
        IsMaxOn (fun ηbar ↦ barWeightedObj f lam x ηbar) (barUncertainty U) ξbar := by
    rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, -⟩ | ⟨hU_poly, hf_poly⟩
    · exact ⟨barUncertainty U, Subset.rfl, barUncertainty_finite hU_fin, fun x _ ↦
        exists_isMaxOn_of_finite (barUncertainty_finite hU_fin)
          (barUncertainty_nonempty hbro.nonempty_U) x⟩
    · have hext_fin :=
        (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU_poly).2.extremePoints_finite
      refine ⟨barUncertainty (U.extremePoints ℝ), fun ξbar hξbar i ↦ extremePoints_subset (hξbar i),
        barUncertainty_finite hext_fin, fun x hx ↦ ?_⟩
      obtain ⟨ξbar, hξbar, hmax⟩ := exists_mem_extremePoints_isMaxOn_barWeightedObj
        (Or.inr hU_poly) (fun i ↦ (hf_poly.2 x hx i).1) hlam
      exact ⟨ξbar, extremePoints_barUncertainty U ▸ hξbar, hmax⟩
  let Sub := {W : Set (Fin 2 → Fin m → ℝ) // W ⊆ barUncertainty U ∧ W.Finite ∧ W.Nonempty}
  let step : Sub → Sub × (Fin n → ℝ) × (Fin 2 → Fin m → ℝ) := fun W ↦
    let x := (hopt_sub W.1 W.2.1 W.2.2.1 W.2.2.2).choose
    let hx := (hopt_sub W.1 W.2.1 W.2.2.1 W.2.2.2).choose_spec
    let ξbar := (hpess x hx.1).choose
    (⟨insert ξbar W.1, Set.insert_subset_iff.mpr ⟨hSbar_sub (hpess x hx.1).choose_spec.1, W.2.1⟩,
      W.2.2.1.insert ξbar, W.2.2.2.mono (Set.subset_insert _ _)⟩, x, ξbar)
  let W_seq : ℕ → Sub := Nat.rec ⟨barUncertainty U_init, fun _ h i ↦ hU_init_sub (h i),
    barUncertainty_finite hU_init_fin, barUncertainty_nonempty hU_init_ne⟩ fun _ W ↦ (step W).1
  let Ubar_seq : ℕ → Set (Fin 2 → Fin m → ℝ) := fun k ↦ (W_seq k).1
  let x_seq : ℕ → Fin n → ℝ := fun k ↦ (step (W_seq k)).2.1
  let ξbar_seq : ℕ → Fin 2 → Fin m → ℝ := fun k ↦ (step (W_seq k)).2.2
  have hstep_all : ∀ k, IsSingleOptPessStep X (barUncertainty U) (barWeightedObj f lam)
      (Ubar_seq k) (Ubar_seq (k + 1)) (x_seq k) (ξbar_seq k) ∧ ξbar_seq k ∈ Sbar := fun k ↦ by
    have hx := (hopt_sub (W_seq k).1 (W_seq k).2.1 (W_seq k).2.2.1 (W_seq k).2.2.2).choose_spec
    have hξ := (hpess (x_seq k) hx.1).choose_spec
    exact ⟨isSingleOptPessStep_iff.mpr ⟨hx.1, hx.2, hSbar_sub hξ.1, hξ.2, rfl⟩, hξ.1⟩
  have hle_all : ∀ k, singleRobustObj (barWeightedObj f lam) (Ubar_seq k) (x_seq k) ≤
      singleRobustObj (barWeightedObj f lam) (barUncertainty U) (x_seq k) := fun k ↦
    singleRobustObj_le_of_subset (W_seq k).2.1 (W_seq k).2.2.2
      (hbdd_bar (x_seq k) (isSingleOptPessStep_iff.mp (hstep_all k).1).1)
  have hex_term : ∃ k, singleRobustObj (barWeightedObj f lam) (barUncertainty U) (x_seq k) =
      singleRobustObj (barWeightedObj f lam) (Ubar_seq k) (x_seq k) := by
    by_contra hno; push Not at hno
    have hcard : ∀ k, (Ubar_seq k ∩ Sbar).ncard = (barUncertainty U_init ∩ Sbar).ncard + k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        have hs_step := isSingleOptPessStep_iff.mp (hstep_all k).1
        have hnot : ξbar_seq k ∉ Ubar_seq k := fun hm ↦ by
          have h1 := singleRobustObj_eq_of_isMaxOn hs_step.2.2.1 hs_step.2.2.2.1
          have h2 : barWeightedObj f lam (x_seq k) (ξbar_seq k) ≤
              singleRobustObj (barWeightedObj f lam) (Ubar_seq k) (x_seq k) :=
            le_singleRobustObj_of_mem (((W_seq k).2.2.1.image _).bddAbove) hm
          linarith [lt_of_le_of_ne (hle_all k) (Ne.symm (hno k))]
        rw [hs_step.2.2.2.2, Set.insert_inter_of_mem (hstep_all k).2,
          Set.ncard_insert_of_notMem (fun hm : ξbar_seq k ∈ Ubar_seq k ∩ Sbar ↦ hnot hm.1)
            (hSbar_fin.subset Set.inter_subset_right), ih, Nat.add_assoc]
    have hle_S := Set.ncard_le_ncard (s := Ubar_seq (Sbar.ncard + 1) ∩ Sbar)
      Set.inter_subset_right hSbar_fin
    have heq_S := hcard (Sbar.ncard + 1); omega
  let K := Nat.find hex_term
  have hrun : IsSingleOptPessRun X (barUncertainty U) (barWeightedObj f lam)
      (barUncertainty U_init) Ubar_seq x_seq ξbar_seq K :=
    isSingleOptPessRun_iff.mpr ⟨rfl, barUncertainty_finite hU_init_fin,
      barUncertainty_nonempty hU_init_ne, fun _ h i ↦ hU_init_sub (h i),
      fun k _ ↦ (hstep_all k).1,
      fun k hk ↦ lt_of_le_of_ne (hle_all k) (Ne.symm (Nat.find_min hex_term hk)),
      Nat.find_spec hex_term⟩
  have hopt := lem_optPessSingleObjective_optimal hrun hbdd_bar
  exact ⟨Ubar_seq, x_seq, ξbar_seq, K, hrun, hrun.subset_U (K + 1) le_rfl,
    hrun.finite (K + 1) le_rfl,
    (isSingleOptPessStep_iff.mp ((isSingleOptPessRun_iff.mp hrun).2.2.2.2.1 K le_rfl)).2.2.1,
    (lem_hilfslemma_isMinOn hbro.nonempty_U hlam hbdd_f hopt.1).mpr hopt.2.1⟩

private lemma exists_moaInit_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U_init1 U_init3 : Set (Fin m → ℝ)} (hbro : IsBRO P k_int U f)
    (hU1_fin : U_init1.Finite) (hU1_ne : U_init1.Nonempty) (hU1_sub : U_init1 ⊆ U)
    (hU3_fin : U_init3.Finite) (hU3_ne : U_init3.Nonempty) (hU3_sub : U_init3 ⊆ U) :
    ∃ (U_seq1 U_seq2 U_seq3 U_seq4 : ℕ → Set (Fin m → ℝ))
      (x_seq1 x_seq2 x_seq3 x_seq4 : ℕ → Fin n → ℝ)
      (ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 : ℕ → Fin m → ℝ) (K1 K2 K3 K4 : ℕ)
      (L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Y₀ : Finset (Fin 2 → ℝ)) (X₀ : Finset (Fin n → ℝ)),
      IsMOAInit P k_int U f U_init1 U_init3 U_seq1 U_seq2 U_seq3 U_seq4
        x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4 L₀ Y₀ X₀ ∧
      IsDichotomicInit (broFeasibleSet P k_int) (robustObj f U)
        (x_seq2 K2) (x_seq4 K4) L₀ Y₀ X₀ ∧
      (U_seq2 (K2 + 1) ⊆ U ∧ (U_seq2 (K2 + 1)).Finite ∧ (U_seq2 (K2 + 1)).Nonempty) ∧
      (U_seq4 (K4 + 1) ⊆ U ∧ (U_seq4 (K4 + 1)).Finite ∧ (U_seq4 (K4 + 1)).Nonempty) ∧
      (ξ_seq1 K1 ∈ U ∧ ξ_seq2 K2 ∈ U ∧ ξ_seq3 K3 ∈ U ∧ ξ_seq4 K4 ∈ U) := by
  classical
  let X := broFeasibleSet P k_int
  have hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x hx i ↦
    hbro.isCompact_U.bddAbove_image (hbro.isBROFiniteObj.2 x hx i)
  have hslice_comp : ∀ (i : Fin 2) (c : ℝ), IsCompact {x ∈ X | robustObj f U x i ≤ c} := by
    intro i c
    have heq : {x ∈ X | robustObj f U x i ≤ c} = X ∩ ⋂ ξ ∈ U, {x | f x ξ i ≤ c} := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, and_congr_right_iff]
      intro hx; rw [robustObj_apply, csSup_le_iff (hbdd x hx i) (hbro.nonempty_U.image _)]
      simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rw [heq]; exact hbro.isCompact_feasible.inter_right (isClosed_biInter fun ξ hξ ↦
      isClosed_le ((hbro.isBROFiniteObj.1 ξ hξ i).mk'.continuous_of_finiteDimensional)
        continuous_const)
  obtain ⟨U_seq1, x_seq1, ξ_seq1, K1, hrun1, hx1_X, _, _, hU1K_sub, hU1K_fin, hU1K_ne, hξ1_U⟩ :=
    exists_singleOptPess_coord_of_isBRO hbro Subset.rfl hbro.feasible_nonempty
      hbro.isCompact_feasible hU1_fin hU1_ne hU1_sub 0
  let ε₁ := singleRobustObj (fun x ξ ↦ f x ξ 0) U (x_seq1 K1)
  obtain ⟨U_seq2, x_seq2, ξ_seq2, K2, hrun2, _, _, _, hU2K_sub, hU2K_fin, hU2K_ne, hξ2_U⟩ :=
    exists_singleOptPess_coord_of_isBRO hbro (S := {x ∈ X | robustObj f U x 0 ≤ ε₁})
      (fun _ hx ↦ hx.1) ⟨x_seq1 K1, hx1_X, (robustObj_apply_eq_singleRobustObj f U _ 0).le⟩
      (hslice_comp 0 ε₁) hU1K_fin hU1K_ne hU1K_sub 1
  obtain ⟨U_seq3, x_seq3, ξ_seq3, K3, hrun3, hx3_X, _, _, hU3K_sub, hU3K_fin, hU3K_ne, hξ3_U⟩ :=
    exists_singleOptPess_coord_of_isBRO hbro Subset.rfl hbro.feasible_nonempty
      hbro.isCompact_feasible hU3_fin hU3_ne hU3_sub 1
  let ε₂ := singleRobustObj (fun x ξ ↦ f x ξ 1) U (x_seq3 K3)
  obtain ⟨U_seq4, x_seq4, ξ_seq4, K4, hrun4, _, _, _, hU4K_sub, hU4K_fin, hU4K_ne, hξ4_U⟩ :=
    exists_singleOptPess_coord_of_isBRO hbro (S := {x ∈ X | robustObj f U x 1 ≤ ε₂})
      (fun _ hx ↦ hx.1) ⟨x_seq3 K3, hx3_X, (robustObj_apply_eq_singleRobustObj f U _ 1).le⟩
      (hslice_comp 1 ε₂) hU3K_fin hU3K_ne hU3K_sub 0
  let xL := x_seq2 K2; let yL := robustObj f U xL; let xR := x_seq4 K4; let yR := robustObj f U xR
  let L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := if yL = yR then [] else [(yL, yR)]
  let Y₀ : Finset (Fin 2 → ℝ) := {yL, yR}
  let X₀ : Finset (Fin n → ℝ) := if yL = yR then {xL} else {xL, xR}
  have hinit : IsMOAInit P k_int U f U_init1 U_init3 U_seq1 U_seq2 U_seq3 U_seq4
      x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4 L₀ Y₀ X₀ :=
    ⟨hrun1, hrun2, hrun3, hrun4, fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h],
      fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h], by simp [Y₀, xL, yL, xR, yR]⟩
  exact ⟨U_seq1, U_seq2, U_seq3, U_seq4, x_seq1, x_seq2, x_seq3, x_seq4,
    ξ_seq1, ξ_seq2, ξ_seq3, ξ_seq4, K1, K2, K3, K4, L₀, Y₀, X₀, hinit,
    hinit.isDichotomicInit hbro, ⟨hU2K_sub, hU2K_fin, hU2K_ne⟩,
    ⟨hU4K_sub, hU4K_fin, hU4K_ne⟩, ⟨hξ1_U, hξ2_U, hξ3_U, hξ4_U⟩⟩

private lemma mem_lowerBoundarySet_of_isMinOn_pos {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0))
    (hHull : Y ⊆ convexHull ℝ (extremeSupportedNondominatedSet Y) + {d : Fin 2 → ℝ | 0 ≤ d})
    {lam : Fin 2 → ℝ} (hlam : ∀ i, 0 < lam i) {yStar : Fin 2 → ℝ} (hyStar : yStar ∈ Y)
    (hmin : IsMinOn (fun z ↦ ∑ i, lam i * z i) Y yStar) : yStar ∈ lowerBoundarySet e := by
  have hclass := weighted_sum_minimizer_classification (by omega) he_range he_mono hHull hlam
  by_cases hneq : ∀ (j : ℕ) (hj : j + 1 < r),
      lam 0 / lam 1 ≠ edgeSlope (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩)
  · obtain ⟨kStar, _, huniq⟩ := hclass.2.1 hneq
    rw [huniq yStar hyStar (hmin (extremeSupportedNondominatedSet_subset Y
      (he_range.subset ⟨kStar, rfl⟩)))]
    exact mem_lowerBoundarySet_self e kStar
  · push Not at hneq; obtain ⟨j, hj, heq⟩ := hneq
    exact (mem_lowerBoundarySet_iff_of_two_le hr).mpr ⟨j, hj, (hclass.2.2 j hj heq).2.2 yStar
      hyStar (hmin (extremeSupportedNondominatedSet_subset Y
        (he_range.subset ⟨⟨j, by omega⟩, rfl⟩)))⟩

private lemma not_mem_openSegment_of_dichotomic_split {Y : Set (Fin 2 → ℝ)} {r : ℕ} (hr : 2 ≤ r)
    {e : Fin r → Fin 2 → ℝ} (he_range : Set.range e = extremeSupportedNondominatedSet Y)
    (he_mono : StrictMono (fun k ↦ e k 0)) {yl yr yStar : Fin 2 → ℝ} {Y₁ : Finset (Fin 2 → ℝ)}
    (hyl : yl ∈ lowerBoundarySet e) (hyr : yr ∈ lowerBoundarySet e) (h0 : yl 0 < yr 0)
    (hno_between : ∀ y ∈ Y₁, ¬ (yl 0 < y 0 ∧ y 0 < yr 0)) {j : ℕ} (hj : j + 1 < r)
    (hyStar_seg : yStar ∈ openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩))
    (hyStar_min : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) Y yStar)
    (hstrict : ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i) :
    ∀ w ∈ Y₁, w ∉ openSegment ℝ (e ⟨j, by omega⟩) (e ⟨j + 1, hj⟩) := by
  have he_sub := he_range.subset
  let φ : (Fin 2 → ℝ) → ℝ := fun z ↦ ∑ i, chordNormal yl yr i * z i
  have hφ_comb : ∀ θ : ℝ, φ ((1 - θ) • e ⟨j, by omega⟩ + θ • e ⟨j + 1, hj⟩) =
      (1 - θ) * φ (e ⟨j, by omega⟩) + θ * φ (e ⟨j + 1, hj⟩) := fun θ ↦ by
    simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]; ring
  rw [openSegment_eq_image] at hyStar_seg; obtain ⟨t, ht, rfl⟩ := hyStar_seg
  have hle_j : φ _ ≤ φ (e ⟨j, by omega⟩) :=
    hyStar_min (extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨j, by omega⟩, rfl⟩))
  have hle_j1 : φ _ ≤ φ (e ⟨j + 1, hj⟩) :=
    hyStar_min (extremeSupportedNondominatedSet_subset Y (he_sub ⟨⟨j + 1, hj⟩, rfl⟩))
  have hφ_eq : φ (e ⟨j, by omega⟩) = φ (e ⟨j + 1, hj⟩) := by
    rw [hφ_comb t] at hle_j hle_j1; nlinarith [ht.1, ht.2]
  have hs_eq := (edgeSlope_eq_iff_chordNormal_dot_eq h0 (he_mono (show (⟨j, by omega⟩ : Fin r) <
    ⟨j + 1, hj⟩ from Nat.lt_succ_self j))).mpr hφ_eq
  have hyl_lt : yl 0 < e ⟨j, by omega⟩ 0 := by
    by_contra hnot; push Not at hnot
    by_cases hyr_le : yr 0 ≤ e ⟨j + 1, hj⟩ 0
    · obtain ⟨hyl_seg, _, _⟩ :=
        edgeSlope_eq_of_mem_lowerBoundarySet_segment hr he_mono hj hyl hyr h0 hnot hyr_le
      rw [segment_eq_image] at hyl_seg; obtain ⟨tl, -, hyl_eq⟩ := hyl_seg
      have hφ_yl : φ yl = φ (e ⟨j, by omega⟩) := by
        rw [← hyl_eq]; dsimp only; rw [hφ_comb tl, ← hφ_eq]; ring
      change φ ((1 - t) • e ⟨j, by omega⟩ + t • e ⟨j + 1, hj⟩) < φ yl at hstrict
      rw [hφ_comb t, ← hφ_eq, hφ_yl] at hstrict; linarith
    · exact absurd hs_eq (edgeSlope_lt_of_mem_lowerBoundarySet_right hr he_sub he_mono hj hyl hyr
        h0 hnot (lt_of_not_ge hyr_le)).ne'
  have hyr_gt : e ⟨j + 1, hj⟩ 0 < yr 0 := by
    by_contra hnot; exact absurd hs_eq (edgeSlope_gt_of_mem_lowerBoundarySet_left hr he_sub he_mono
      hj hyl hyr h0 hyl_lt (le_of_not_gt hnot)).ne
  intro w hwY hw_open; obtain ⟨hw0, hw1⟩ := fst_bounds_of_mem_openSegment he_mono hj hw_open
  exact hno_between w hwY ⟨hyl_lt.trans hw0, hw1.trans hyr_gt⟩

private lemma card_le_two_mul_sub_one_of_lowerBoundary {r : ℕ} (hr : 2 ≤ r) {e : Fin r → Fin 2 → ℝ}
    (S_fin : Finset (Fin 2 → ℝ)) (hsub : (S_fin : Set (Fin 2 → ℝ)) ⊆ lowerBoundarySet e)
    (huniq : ∀ j : Fin (r - 1), ∀ {u v}, u ∈ S_fin → v ∈ S_fin →
      u ∈ openSegment ℝ (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩) →
      v ∈ openSegment ℝ (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩) → u = v) :
    S_fin.card ≤ 2 * r - 1 := by
  classical
  have hmem : ∀ y : S_fin, y.1 ∈ Set.range e ∨ ∃ j : Fin (r - 1),
      y.1 ∈ openSegment ℝ (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩) := fun y ↦ by
    have hy := hsub y.2
    rwa [lowerBoundarySet_eq_range_union_openSegment hr e, Set.mem_union, Set.mem_iUnion] at hy
  let g : S_fin → Fin r ⊕ Fin (r - 1) := fun y ↦
    if hrng : y.1 ∈ Set.range e then Sum.inl (Classical.choose hrng)
    else Sum.inr (Classical.choose ((hmem y).resolve_left hrng))
  have hg_inj : Function.Injective g := fun a b hab ↦ by
    dsimp [g] at hab; by_cases ha : a.1 ∈ Set.range e <;> by_cases hb : b.1 ∈ Set.range e
    · simp only [ha, hb, ↓reduceDIte, Sum.inl.injEq] at hab
      exact Subtype.ext (by rw [← Classical.choose_spec ha, ← Classical.choose_spec hb, hab])
    · simp [ha, hb] at hab
    · simp [ha, hb] at hab
    · simp only [ha, hb, ↓reduceDIte, Sum.inr.injEq] at hab
      exact Subtype.ext (huniq _ a.2 b.2 (hab ▸ Classical.choose_spec ((hmem a).resolve_left ha))
        (Classical.choose_spec ((hmem b).resolve_left hb)))
  have hle := Fintype.card_le_of_injective g hg_inj
  rw [Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle; omega

private lemma false_of_infinite_dichotomic_steps {U : Type*} {S : Set U} {J : U → Fin 2 → ℝ}
    (hY_comp : IsCompact (J '' S)) (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite)
    {xL xR : U} {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset U}
    (hdich0 : IsDichotomicInit S J xL xR (Lseq 0) (Yseq 0) (Xseq 0)) (hno : ∀ t, Lseq t ≠ [])
    (hSteps : ∀ t, IsDichotomicStep S J (Lseq t) (Yseq t) (Xseq t)
      (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1)))
    (hbnd : ∀ t (p : (Fin 2 → ℝ) × (Fin 2 → ℝ)), p ∈ Lseq t → p.1 0 < p.2 0 ∧ p.2 1 < p.1 1) :
    False := by
  obtain ⟨_, _, hxL_lex, hxR_lex, heq_LR, hne_LR, hY0⟩ := isDichotomicInit_iff.mp hdich0
  have hESN_ne : (extremeSupportedNondominatedSet (J '' S)).Nonempty :=
    ⟨J xL, hxL_lex.mem_extremeSupportedNondominatedSet⟩
  have hHull :=
    subset_convexHull_extremeSupportedNondominatedSet_add_orthant hY_comp hESN_fin hESN_ne
  let r := (extremeSupportedNondominatedSet (J '' S)).ncard
  have hr : 0 < r := (Set.ncard_pos hESN_fin).mpr hESN_ne
  let e := sortedESN (J '' S)
  have he_range := sortedESN_range hESN_fin; have he_mono := sortedESN_strictMono_fst hESN_fin
  by_cases hr1 : r = 1
  · obtain ⟨kL, hkL⟩ : J xL ∈ Set.range e :=
      he_range.symm ▸ hxL_lex.mem_extremeSupportedNondominatedSet
    obtain ⟨kR, hkR⟩ : J xR ∈ Set.range e :=
      he_range.symm ▸ hxR_lex.mem_extremeSupportedNondominatedSet
    exact hno 0 (heq_LR (by rw [← hkL, ← hkR]; congr 1; exact Fin.ext (by omega))).1
  · have hr2 : 2 ≤ r := by omega
    have he0_eq : J xL = e ⟨0, hr⟩ := hxL_lex.eq <| by
      have h := isLexMinLeft_e_zero hr he_range he_mono hHull
      exact isLexMinLeft_iff.mpr ⟨h.1, h.2.1, fun z hz hz0 ↦ (h.2.2 z hz hz0).1⟩
    have heR_eq : J xR = e ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ := hxR_lex.eq <| by
      have h := isLexMinRight_e_last hr he_range he_mono hHull
      exact isLexMinRight_iff.mpr ⟨h.1, h.2.1, fun z hz hz1 ↦ (h.2.2 z hz hz1).1⟩
    have hinv : ∀ t : ℕ,
        (∀ y ∈ Yseq t, y ∈ paretoFrontSet (J '' S) ∧ y ∈ lowerBoundarySet e ∧
          ∃ μ : Fin 2 → ℝ, (∀ i, 0 ≤ μ i) ∧ μ ≠ 0 ∧ IsMinOn (fun z ↦ ∑ i, μ i * z i) (J '' S) y) ∧
        (2 * (Yseq t).card = (Lseq t).length + t + 3) ∧
        (∀ p ∈ Lseq t, p.1 ∈ Yseq t ∧ p.2 ∈ Yseq t ∧ p.1 0 < p.2 0 ∧
          ∀ y ∈ Yseq t, ¬ (p.1 0 < y 0 ∧ y 0 < p.2 0)) ∧
        (∀ j : Fin (r - 1), ∀ {u v}, u ∈ Yseq t → v ∈ Yseq t →
          u ∈ openSegment ℝ (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩) →
          v ∈ openSegment ℝ (e ⟨j.1, by omega⟩) (e ⟨j.1 + 1, by omega⟩) → u = v) ∧
        (Lseq t).Nodup := by
      intro t; induction t with
      | zero =>
        have h0R : J xL 0 < J xR 0 := he0_eq ▸ heR_eq ▸ he_mono (Fin.mk_lt_mk.mpr (by omega))
        have hne_Jx : J xL ≠ J xR := fun h ↦ h0R.ne (congrFun h 0)
        obtain ⟨hL0, -⟩ := hne_LR hne_Jx
        have hcard0 : (Yseq 0).card = 2 := by
          rw [← Set.ncard_coe_finset, hY0, Set.ncard_pair hne_Jx]
        refine ⟨?_, by rw [hL0, hcard0]; norm_num, ?_, ?_, by rw [hL0]; simp⟩
        · intro y hy; rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl
          · exact ⟨hxL_lex.mem_paretoFrontSet, he0_eq ▸ mem_lowerBoundarySet_self e _, ![1, 0],
              fun i ↦ by fin_cases i <;> norm_num,
              fun h ↦ by have := congrFun h 0; norm_num at this, hxL_lex.isMinOn_weighted⟩
          · exact ⟨hxR_lex.mem_paretoFrontSet, heR_eq ▸ mem_lowerBoundarySet_self e _, ![0, 1],
              fun i ↦ by fin_cases i <;> norm_num,
              fun h ↦ by have := congrFun h 1; norm_num at this, hxR_lex.isMinOn_weighted⟩
        · rw [hL0]; rintro p hp; rw [List.mem_singleton] at hp; subst hp
          refine ⟨by rw [← Finset.mem_coe, hY0]; exact Set.mem_insert _ _,
            by rw [← Finset.mem_coe, hY0]; exact Set.mem_insert_of_mem _ rfl, h0R,
            fun y hy ⟨_, _⟩ ↦ ?_⟩
          rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
          rcases hy with rfl | rfl <;> linarith
        · intro j u v hu _ hu_seg _
          rw [← Finset.mem_coe, hY0, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · exact False.elim (Set.disjoint_left.mp (disjoint_range_openSegment he_mono (by omega))
              (he0_eq ▸ ⟨⟨0, hr⟩, rfl⟩) hu_seg)
          · exact False.elim (Set.disjoint_left.mp (disjoint_range_openSegment he_mono (by omega))
              (heR_eq ▸ ⟨⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩, rfl⟩) hu_seg)
      | succ t ih =>
        obtain ⟨hY_inv, hcard_eq, hL_inv, hseg_uniq, hL_nodup⟩ := ih
        obtain ⟨yl, yr, L_rest, xStar, hLt, hxStar_S, hxStar_min, hsplit, hnosplit⟩ :=
          isDichotomicStep_iff.mp (hSteps t)
        have hmem_hd : (yl, yr) ∈ Lseq t := hLt ▸ List.mem_cons_self ..
        obtain ⟨hyl_Y, hyr_Y, h0lr, hno_between⟩ := hL_inv (yl, yr) hmem_hd
        obtain ⟨_, h1lr⟩ := hbnd t (yl, yr) hmem_hd
        have hcn_pos := chordNormal_pos h0lr h1lr
        obtain ⟨hyl_pf, hyl_lb, μl, hμl0, hμl_ne, hμl_min⟩ := hY_inv yl hyl_Y
        obtain ⟨hyr_pf, hyr_lb, μr, hμr0, hμr_ne, hμr_min⟩ := hY_inv yr hyr_Y
        have hmin_Y : IsMinOn (fun z ↦ ∑ i, chordNormal yl yr i * z i) (J '' S) (J xStar) := by
          rintro _ ⟨x, hx, rfl⟩; exact hxStar_min hx
        by_cases himp : ∑ i, chordNormal yl yr i * J xStar i < ∑ i, chordNormal yl yr i * yl i
        · obtain ⟨hL_succ, hY_succ, _⟩ := hsplit himp
          obtain ⟨hyStar_sn, ⟨hl_fst, hr_fst⟩, _⟩ := strict_split_between_of_isMinOn
            hyl_pf hyr_pf h0lr h1lr hμl0 hμl_ne hμl_min hμr0 hμr_ne hμr_min
            ⟨xStar, hxStar_S, rfl⟩ hmin_Y himp
          have hyStar_lb := mem_lowerBoundarySet_of_isMinOn_pos hr2 he_range he_mono hHull
            hcn_pos ⟨xStar, hxStar_S, rfl⟩ hmin_Y
          have hyStar_not_Y : J xStar ∉ Yseq t := fun hm ↦ hno_between _ hm ⟨hl_fst, hr_fst⟩
          have hY_sub : Yseq t ⊆ Yseq (t + 1) := fun y hy ↦ by
            rw [← Finset.mem_coe, hY_succ]; exact Set.mem_insert_of_mem _ hy
          have hyStar_Y1 : J xStar ∈ Yseq (t + 1) := by
            rw [← Finset.mem_coe, hY_succ]; exact Set.mem_insert _ _
          have hcard_succ : (Yseq (t + 1)).card = (Yseq t).card + 1 := by
            rw [← Set.ncard_coe_finset (Yseq (t + 1)), hY_succ,
              Set.ncard_insert_of_notMem (by simpa using hyStar_not_Y) (Finset.finite_toSet _),
              Set.ncard_coe_finset]
          have hL_nodup_t := List.nodup_cons.mp (hLt ▸ hL_nodup)
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro y hy; rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy
            rcases hy with rfl | hy
            · exact ⟨supportedNondominatedSet_subset_paretoFrontSet _ hyStar_sn, hyStar_lb,
                chordNormal yl yr, fun i ↦ (hcn_pos i).le,
                fun h ↦ (hcn_pos 0).ne' (congrFun h 0), hmin_Y⟩
            · exact hY_inv y hy
          · rw [hL_succ, List.length_append, hcard_succ]; rw [hLt, List.length_cons] at hcard_eq
            simp only [List.length_cons, List.length_nil]; omega
          · intro p hp; rw [hL_succ, List.mem_append, List.mem_cons, List.mem_singleton] at hp
            rcases hp with hp_rest | rfl | rfl
            · obtain ⟨hp1, hp2, hp0, hp_no⟩ := hL_inv p (hLt ▸ List.mem_cons_of_mem _ hp_rest)
              refine ⟨hY_sub hp1, hY_sub hp2, hp0, fun y hy ↦ ?_⟩
              rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
              · rintro ⟨hpy1, hpy2⟩
                have hyl_le : yl 0 ≤ p.1 0 := by
                  by_contra hlt; push Not at hlt
                  rcases not_and_or.mp (hp_no yl hyl_Y) with h | h <;> [exact h hlt; linarith]
                have hyr_ge : p.2 0 ≤ yr 0 := by
                  by_contra hlt; push Not at hlt
                  rcases not_and_or.mp (hp_no yr hyr_Y) with h | h <;> [linarith; exact h hlt]
                have hp1_0 : p.1 0 = yl 0 := by
                  by_contra hne0; exact hno_between p.1 hp1
                    ⟨lt_of_le_of_ne hyl_le (Ne.symm hne0), hp0.trans_le hyr_ge⟩
                have hp2_0 : p.2 0 = yr 0 := by
                  by_contra hne0; exact hno_between p.2 hp2
                    ⟨hyl_le.trans_lt hp0, lt_of_le_of_ne hyr_ge hne0⟩
                have hp_eq : p = (yl, yr) := Prod.ext
                  (lowerBoundarySet_fst_inj hr he_mono (hY_inv p.1 hp1).2.1 hyl_lb hp1_0)
                  (lowerBoundarySet_fst_inj hr he_mono (hY_inv p.2 hp2).2.1 hyr_lb hp2_0)
                exact hL_nodup_t.1 (hp_eq ▸ hp_rest)
              · exact hp_no y hy
            · refine ⟨hY_sub hyl_Y, hyStar_Y1, hl_fst, fun y hy ↦ ?_⟩
              rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
              · exact fun ⟨_, h⟩ ↦ lt_irrefl _ h
              · exact fun ⟨h1, h2⟩ ↦ hno_between y hy ⟨h1, h2.trans hr_fst⟩
            · refine ⟨hyStar_Y1, hY_sub hyr_Y, hr_fst, fun y hy ↦ ?_⟩
              rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hy; rcases hy with rfl | hy
              · exact fun ⟨h, _⟩ ↦ lt_irrefl _ h
              · exact fun ⟨h1, h2⟩ ↦ hno_between y hy ⟨hl_fst.trans h1, h2⟩
          · intro j u v hu hv hu_seg hv_seg
            rw [← Finset.mem_coe, hY_succ, Set.mem_insert_iff] at hu hv
            rcases hu with rfl | hu <;> rcases hv with rfl | hv
            · rfl
            · exact absurd hv_seg (not_mem_openSegment_of_dichotomic_split hr2 he_range he_mono
                hyl_lb hyr_lb h0lr hno_between (by omega) hu_seg hmin_Y himp v hv)
            · exact absurd hu_seg (not_mem_openSegment_of_dichotomic_split hr2 he_range he_mono
                hyl_lb hyr_lb h0lr hno_between (by omega) hv_seg hmin_Y himp u hu)
            · exact hseg_uniq j hu hv hu_seg hv_seg
          · rw [hL_succ, List.nodup_append]; refine ⟨hL_nodup_t.2, ?_, ?_⟩
            · rw [List.nodup_cons, List.mem_singleton]
              exact ⟨fun heq ↦ hl_fst.ne (congrFun (congrArg Prod.fst heq) 0), by simp⟩
            · intro a ha b hb; rw [List.mem_cons, List.mem_singleton] at hb
              have ha_inv := hL_inv a (hLt ▸ List.mem_cons_of_mem _ ha)
              rcases hb with rfl | rfl <;> intro heq
              · have h2 : a.2 = J xStar := congrArg Prod.snd heq
                exact hyStar_not_Y (h2 ▸ ha_inv.2.1)
              · have h1 : a.1 = J xStar := congrArg Prod.fst heq
                exact hyStar_not_Y (h1 ▸ ha_inv.1)
        · obtain ⟨hL_succ, hY_succ, _⟩ := hnosplit himp
          refine ⟨hY_succ ▸ hY_inv, ?_, ?_, fun j u v ↦ by rw [hY_succ]; exact @hseg_uniq j u v,
            by rw [hL_succ]; exact (hLt ▸ hL_nodup).of_cons⟩
          · rw [hL_succ, hY_succ]; rw [hLt, List.length_cons] at hcard_eq; omega
          · intro p hp; rw [hL_succ] at hp; rw [hY_succ]
            exact hL_inv p (hLt ▸ List.mem_cons_of_mem _ hp)
    obtain ⟨hY_inv, hcard_eq, _, hseg_uniq, _⟩ := hinv (4 * r)
    have hY_le := card_le_two_mul_sub_one_of_lowerBoundary hr2 (Yseq (4 * r))
      (fun y hy ↦ (hY_inv y hy).2.1) hseg_uniq
    omega

private lemma exists_moaRun_from_init_and_update {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {xL xR : Fin n → ℝ} {L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Y₀ : Finset (Fin 2 → ℝ)} {X₀ : Finset (Fin n → ℝ)} (hbro : IsBRO P k_int U f)
    (hdich0 : IsDichotomicInit (broFeasibleSet P k_int) (robustObj f U) xL xR L₀ Y₀ X₀)
    (U_s0 : Set (Fin m → ℝ)) (hU0_sub : U_s0 ⊆ U) (hU0_fin : U_s0.Finite) (hU0_ne : U_s0.Nonempty)
    (upd : Set (Fin m → ℝ) → Set (Fin 2 → Fin m → ℝ) → (Fin 2 → Fin m → ℝ) → Set (Fin m → ℝ))
    (hupd : ∀ W Wbar ξbar, W ⊆ U → W.Finite → W.Nonempty →
      Wbar ⊆ barUncertainty U → Wbar.Finite → ξbar ∈ barUncertainty U →
      upd W Wbar ξbar ⊆ U ∧ (upd W Wbar ξbar).Finite ∧ (upd W Wbar ξbar).Nonempty) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ))
      (Useq : ℕ → Set (Fin m → ℝ)),
      Lseq 0 = L₀ ∧ Yseq 0 = Y₀ ∧ Xseq 0 = X₀ ∧ Useq 0 = U_s0 ∧
      (∀ t < T, ∃ (Ubar_seq : ℕ → Set (Fin 2 → Fin m → ℝ))
        (x_seq : ℕ → Fin n → ℝ) (ξbar_seq : ℕ → Fin 2 → Fin m → ℝ) (K_sub : ℕ),
        IsMOAStep P k_int U f (Useq t) (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
          (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub ∧
        Useq (t + 1) = upd (Useq t) (Ubar_seq (K_sub + 1)) (ξbar_seq K_sub)) ∧
      Lseq T = [] := by
  classical
  let X := broFeasibleSet P k_int
  let SubU := {W : Set (Fin m → ℝ) // W ⊆ U ∧ W.Finite ∧ W.Nonempty}
  let runAt : ∀ (s : SubU) (yl yr : Fin 2 → ℝ), yl 0 < yr 0 → yr 1 < yl 1 →
      {p : (ℕ → Set (Fin 2 → Fin m → ℝ)) × (ℕ → Fin n → ℝ) × (ℕ → Fin 2 → Fin m → ℝ) × ℕ //
        IsSingleOptPessRun X (barUncertainty U) (barWeightedObj f (chordNormal yl yr))
          (barUncertainty s.1) p.1 p.2.1 p.2.2.1 p.2.2.2 ∧
        p.1 (p.2.2.2 + 1) ⊆ barUncertainty U ∧ (p.1 (p.2.2.2 + 1)).Finite ∧
        p.2.2.1 p.2.2.2 ∈ barUncertainty U ∧
        IsMinOn (weightedRobustObj U f (chordNormal yl yr)) X (p.2.1 p.2.2.2)} :=
    fun s yl yr hlt0 hlt1 ↦ by
      have hex := exists_singleOptPess_barWeighted_of_isBRO hbro
        (fun i ↦ (chordNormal_pos hlt0 hlt1 i).le) s.2.2.1 s.2.2.2 s.2.1
      exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        hex.choose_spec.choose_spec.choose_spec.choose),
        hex.choose_spec.choose_spec.choose_spec.choose_spec⟩
  let next : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset (Fin n → ℝ) × SubU →
      List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × Finset (Fin 2 → ℝ) × Finset (Fin n → ℝ) × SubU :=
    fun st ↦ match st.1 with
      | [] => st
      | (yl, yr) :: rest =>
        if h : yl 0 < yr 0 ∧ yr 1 < yl 1 then
          let p := runAt st.2.2.2 yl yr h.1 h.2
          let xStar := p.1.2.1 p.1.2.2.2
          let yStar := robustObj f U xStar
          let s' : SubU := ⟨upd st.2.2.2.1 (p.1.1 (p.1.2.2.2 + 1)) (p.1.2.2.1 p.1.2.2.2),
            hupd _ _ _ st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1⟩
          if ∑ i, chordNormal yl yr i * yStar i < ∑ i, chordNormal yl yr i * yl i then
            (rest ++ [(yl, yStar), (yStar, yr)], insert yStar st.2.1, insert xStar st.2.2.1, s')
          else (rest, st.2.1, st.2.2.1, s')
        else (rest, st.2.1, st.2.2.1, st.2.2.2)
  let seq := fun t ↦ Nat.iterate next t (L₀, Y₀, X₀, (⟨U_s0, hU0_sub, hU0_fin, hU0_ne⟩ : SubU))
  let Lseq := fun t ↦ (seq t).1; let Yseq := fun t ↦ (seq t).2.1
  let Xseq := fun t ↦ (seq t).2.2.1; let sSeq := fun t ↦ (seq t).2.2.2
  have hstep_b : ∀ t (yl yr : Fin 2 → ℝ) (rest : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (hlt0 : yl 0 < yr 0) (hlt1 : yr 1 < yl 1), Lseq t = (yl, yr) :: rest →
      let p := runAt (sSeq t) yl yr hlt0 hlt1
      IsMOAStep P k_int U f (sSeq t).1 (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
        (Xseq (t + 1)) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 ∧
      (sSeq (t + 1)).1 = upd (sSeq t).1 (p.1.1 (p.1.2.2.2 + 1)) (p.1.2.2.1 p.1.2.2.2) := by
    intro t yl yr rest hlt0 hlt1 hLt
    have hseq_succ : seq (t + 1) = next (seq t) := Function.iterate_succ_apply' next t _
    have hseq_eq : seq t = ((yl, yr) :: rest, Yseq t, Xseq t, sSeq t) :=
      Prod.ext hLt (Prod.ext rfl (Prod.ext rfl rfl))
    set p := runAt (sSeq t) yl yr hlt0 hlt1 with hp_def
    let s' : SubU := ⟨upd (sSeq t).1 (p.1.1 (p.1.2.2.2 + 1)) (p.1.2.2.1 p.1.2.2.2),
      hupd _ _ _ (sSeq t).2.1 (sSeq t).2.2.1 (sSeq t).2.2.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1⟩
    have hnext_eq : seq (t + 1) =
        if ∑ i, chordNormal yl yr i * robustObj f U (p.1.2.1 p.1.2.2.2) i <
            ∑ i, chordNormal yl yr i * yl i then
          (rest ++ [(yl, robustObj f U (p.1.2.1 p.1.2.2.2)),
            (robustObj f U (p.1.2.1 p.1.2.2.2), yr)],
           insert (robustObj f U (p.1.2.1 p.1.2.2.2)) (Yseq t),
           insert (p.1.2.1 p.1.2.2.2) (Xseq t), s')
        else (rest, Yseq t, Xseq t, s') := by
      rw [hseq_succ, hseq_eq]; dsimp only [next]
      split_ifs with h <;> first | rw [← hp_def] | exact absurd ⟨hlt0, hlt1⟩ h
    refine ⟨⟨yl, yr, rest, hLt, p.2.1, fun himp ↦ ?_, fun himp ↦ ?_⟩, ?_⟩
    · have hnxt := hnext_eq.trans (ite_eq_left_iff.mpr fun h ↦ absurd himp h)
      exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
    · have hnxt := hnext_eq.trans (ite_eq_right_iff.mpr fun h ↦ absurd h himp)
      exact ⟨by simp [Lseq, hnxt], by simp [Yseq, hnxt], by simp [Xseq, hnxt]⟩
    · rw [show (sSeq (t + 1)).1 = (seq (t + 1)).2.2.2.1 from rfl, hnext_eq]; split_ifs <;> rfl
  have hprefix : ∀ N, (∀ t < N, Lseq t ≠ []) →
      (∀ p ∈ Lseq N, IsPFWeightedMin (robustObj f U '' X) p.1 ∧
        IsPFWeightedMin (robustObj f U '' X) p.2 ∧ p.1 0 < p.2 0 ∧ p.2 1 < p.1 1) ∧
      (∀ t < N, ∃ Ubar_seq x_seq ξbar_seq K_sub,
        IsMOAStep P k_int U f (sSeq t).1 (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1))
          (Xseq (t + 1)) Ubar_seq x_seq ξbar_seq K_sub ∧
        (sSeq (t + 1)).1 = upd (sSeq t).1 (Ubar_seq (K_sub + 1)) (ξbar_seq K_sub)) ∧
      (∀ t < N, IsDichotomicStep X (robustObj f U)
        (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1))) := by
    intro N; induction N with
    | zero => exact fun _ ↦ ⟨isDichotomicInit_pair_supp_bounds hdich0,
        fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro hne; obtain ⟨hpair_N, hmoa_N, hdich_N⟩ := ih fun t ht ↦ hne t (Nat.lt_succ_of_lt ht)
      cases hLN : Lseq N with
      | nil => exact absurd hLN (hne N (Nat.lt_succ_self N))
      | cons hd rest =>
        rcases hd with ⟨yl, yr⟩
        obtain ⟨_, _, hlt0, hlt1⟩ := hpair_N (yl, yr) (hLN ▸ List.mem_cons_self ..)
        obtain ⟨hstep_moa, hupd_N⟩ := hstep_b N yl yr rest hlt0 hlt1 hLN
        have hstep_d := hstep_moa.isDichotomicStep hbro fun p hp ↦ (hpair_N p hp).2.2
        refine ⟨pair_supp_bounds_of_isDichotomicStep hstep_d hpair_N, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hmoa_N t hlt
          · exact ⟨_, _, _, _, hstep_moa, hupd_N⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
          · exact hdich_N t hlt
          · exact hstep_d
  have hterm_ex : ∃ t, Lseq t = [] := by
    by_contra hno; push Not at hno
    exact false_of_infinite_dichotomic_steps (isCompact_image_robustObj_of_isBRO hbro)
      (finite_extremeSupportedNondominatedSet_bro hbro) hdich0 hno
      (fun t ↦ (hprefix (t + 1) fun s _ ↦ hno s).2.2 t (Nat.lt_succ_self t))
      (fun t p hp ↦ ⟨((hprefix t fun s _ ↦ hno s).1 p hp).2.2.1,
        ((hprefix t fun s _ ↦ hno s).1 p hp).2.2.2⟩)
  exact ⟨Nat.find hterm_ex, Lseq, Yseq, Xseq, fun t ↦ (sSeq t).1, rfl, rfl, rfl, rfl,
    (hprefix (Nat.find hterm_ex) fun _ ht ↦ Nat.find_min hterm_ex ht).2.1,
    Nat.find_spec hterm_ex⟩

/-- Existence and finite termination of baseline Algorithm `algo:MOA` on every `(BRO)` instance
starting from any nonempty finite initial scenario subset `U₀ ⊆ U`. -/
theorem exists_moaRun_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ),
      IsMOARun P k_int U f U₀ Lseq Yseq Xseq T := by
  obtain ⟨U_seq1, U_seq2, U_seq3, U_seq4, x_seq1, x_seq2, x_seq3, x_seq4,
    ξ_seq1, ξ_seq2, ξ_seq3, ξ_seq4, K1, K2, K3, K4, L₀, Y₀, X₀, hinit, hdich0, -, -, -⟩ :=
    exists_moaInit_of_isBRO hbro hU₀_fin hU₀_ne hU₀_sub hU₀_fin hU₀_ne hU₀_sub
  obtain ⟨T, Lseq, Yseq, Xseq, Useq, hL0, hY0, hX0, hU0, hsteps, hterm⟩ :=
    exists_moaRun_from_init_and_update hbro hdich0 U₀ hU₀_sub hU₀_fin hU₀_ne
      (fun W _ _ ↦ W) (fun _ _ _ h1 h2 h3 _ _ _ ↦ ⟨h1, h2, h3⟩)
  have hU_const : ∀ t ≤ T, Useq t = U₀ := by
    intro t; induction t with
    | zero => exact fun _ ↦ hU0
    | succ t ih =>
      intro ht; obtain ⟨_, _, _, _, -, hUt⟩ := hsteps t ht
      exact hUt.trans (ih (Nat.le_of_succ_le ht))
  refine ⟨Lseq, Yseq, Xseq, T, ⟨U_seq1, U_seq2, U_seq3, U_seq4, x_seq1, x_seq2, x_seq3, x_seq4,
      ξ_seq1, ξ_seq2, ξ_seq3, ξ_seq4, K1, K2, K3, K4, hL0 ▸ hY0 ▸ hX0 ▸ hinit⟩,
    fun t ht ↦ ?_, hterm⟩
  obtain ⟨Ubar_seq, x_seq, ξbar_seq, K_sub, hstep, -⟩ := hsteps t ht
  exact ⟨Ubar_seq, x_seq, ξbar_seq, K_sub, hU_const t (Nat.le_of_lt ht) ▸ hstep⟩

/-- Existence and finite termination of warm-start variant `MOA-ws1` on every `(BRO)` instance
starting from any nonempty finite initial scenario subset `U₀ ⊆ U`. -/
theorem exists_moaWS1Run_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ),
      IsMOAWS1Run P k_int U f U₀ Lseq Yseq Xseq T := by
  classical
  obtain ⟨U_seq1, U_seq2, _, _, x_seq1, x_seq2, _, _, ξ_seq1, ξ_seq2, _, _,
    K1, K2, _, _, _, _, _, hinit12, -, hU2K, -, -⟩ :=
    exists_moaInit_of_isBRO hbro hU₀_fin hU₀_ne hU₀_sub hU₀_fin hU₀_ne hU₀_sub
  obtain ⟨_, _, U_seq3, U_seq4, _, _, x_seq3, x_seq4, _, _, ξ_seq3, ξ_seq4,
    _, _, K3, K4, _, _, _, hinit34, -, -, hU4K, -⟩ :=
    exists_moaInit_of_isBRO hbro hU₀_fin hU₀_ne hU₀_sub hU2K.2.1 hU2K.2.2 hU2K.1
  let xL := x_seq2 K2; let yL := robustObj f U xL; let xR := x_seq4 K4; let yR := robustObj f U xR
  let L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := if yL = yR then [] else [(yL, yR)]
  let Y₀ : Finset (Fin 2 → ℝ) := {yL, yR}
  let X₀ : Finset (Fin n → ℝ) := if yL = yR then {xL} else {xL, xR}
  have hinit : IsMOAInit P k_int U f U₀ (U_seq2 (K2 + 1)) U_seq1 U_seq2 U_seq3 U_seq4
      x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4 L₀ Y₀ X₀ :=
    ⟨hinit12.1, hinit12.2.1, hinit34.2.2.1, hinit34.2.2.2.1,
      fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h], fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h],
      by simp [Y₀, xL, yL, xR, yR]⟩
  obtain ⟨T, Lseq, Yseq, Xseq, Useq, hL0, hY0, hX0, hU0, hsteps, hterm⟩ :=
    exists_moaRun_from_init_and_update hbro (hinit.isDichotomicInit hbro)
      (U_seq4 (K4 + 1)) hU4K.1 hU4K.2.1 hU4K.2.2
      (fun W Wbar _ ↦ W ∪ {ξ | ∃ ξbar ∈ Wbar, ∃ i, ξ = ξbar i})
      (fun W Wbar _ hW_sub hW_fin hW_ne hWbar_sub hWbar_fin _ ↦ by
        have hsub : {ξ | ∃ ξbar ∈ Wbar, ∃ i, ξ = ξbar i} ⊆ U := by
          rintro ξ ⟨ξbar, hξbar, i, rfl⟩; exact hWbar_sub hξbar i
        have hfin : ({ξ | ∃ ξbar ∈ Wbar, ∃ i, ξ = ξbar i}).Finite :=
          (Set.finite_iUnion fun i : Fin 2 ↦ hWbar_fin.image fun ξbar ↦ ξbar i).subset
            fun ξ ⟨ξbar, hξ, i, h⟩ ↦ Set.mem_iUnion.mpr ⟨i, ξbar, hξ, h.symm⟩
        exact ⟨Set.union_subset hW_sub hsub, hW_fin.union hfin, hW_ne.mono Set.subset_union_left⟩)
  exact ⟨Lseq, Yseq, Xseq, T, Useq, ⟨U_seq1, U_seq2, U_seq3, U_seq4, x_seq1, x_seq2, x_seq3,
    x_seq4, ξ_seq1, ξ_seq2, ξ_seq3, ξ_seq4, K1, K2, K3, K4, hL0 ▸ hY0 ▸ hX0 ▸ hinit, hU0⟩,
    hsteps, hterm⟩

/-- Existence and finite termination of warm-start variant `MOA-ws2` on every `(BRO)` instance
starting from any nonempty finite initial scenario subset `U₀ ⊆ U`. -/
theorem exists_moaWS2Run_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k_int : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ} {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k_int U f) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ),
      IsMOAWS2Run P k_int U f U₀ Lseq Yseq Xseq T := by
  classical
  obtain ⟨U_seq1, U_seq2, _, _, x_seq1, x_seq2, _, _, ξ_seq1, ξ_seq2, _, _,
    K1, K2, _, _, _, _, _, hinit12, -, -, -, ⟨hξ1_U, hξ2_U, -, -⟩⟩ :=
    exists_moaInit_of_isBRO hbro hU₀_fin hU₀_ne hU₀_sub hU₀_fin hU₀_ne hU₀_sub
  have hU3_sub : U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2} ⊆ U := Set.union_subset hU₀_sub
    (Set.insert_subset_iff.mpr ⟨hξ1_U, Set.singleton_subset_iff.mpr hξ2_U⟩)
  have hU3_fin : (U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2}).Finite :=
    hU₀_fin.union ((Set.finite_singleton _).insert _)
  obtain ⟨_, _, U_seq3, U_seq4, _, _, x_seq3, x_seq4, _, _, ξ_seq3, ξ_seq4,
    _, _, K3, K4, _, _, _, hinit34, -, -, -, ⟨-, -, hξ3_U, hξ4_U⟩⟩ :=
    exists_moaInit_of_isBRO hbro hU₀_fin hU₀_ne hU₀_sub hU3_fin
      (hU₀_ne.mono Set.subset_union_left) hU3_sub
  let xL := x_seq2 K2; let yL := robustObj f U xL; let xR := x_seq4 K4; let yR := robustObj f U xR
  let L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := if yL = yR then [] else [(yL, yR)]
  let Y₀ : Finset (Fin 2 → ℝ) := {yL, yR}
  let X₀ : Finset (Fin n → ℝ) := if yL = yR then {xL} else {xL, xR}
  have hinit : IsMOAInit P k_int U f U₀ (U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2}) U_seq1 U_seq2 U_seq3 U_seq4
      x_seq1 x_seq2 x_seq3 x_seq4 ξ_seq1 ξ_seq2 ξ_seq3 ξ_seq4 K1 K2 K3 K4 L₀ Y₀ X₀ :=
    ⟨hinit12.1, hinit12.2.1, hinit34.2.2.1, hinit34.2.2.2.1,
      fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h], fun h ↦ by simp [L₀, X₀, xL, yL, xR, yR, h],
      by simp [Y₀, xL, yL, xR, yR]⟩
  have hU0_wc_sub : U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2, ξ_seq3 K3, ξ_seq4 K4} ⊆ U :=
    Set.union_subset hU₀_sub (Set.insert_subset_iff.mpr ⟨hξ1_U, Set.insert_subset_iff.mpr
      ⟨hξ2_U, Set.insert_subset_iff.mpr ⟨hξ3_U, Set.singleton_subset_iff.mpr hξ4_U⟩⟩⟩)
  obtain ⟨T, Lseq, Yseq, Xseq, Useq, hL0, hY0, hX0, hU0, hsteps, hterm⟩ :=
    exists_moaRun_from_init_and_update hbro (hinit.isDichotomicInit hbro)
      (U₀ ∪ {ξ_seq1 K1, ξ_seq2 K2, ξ_seq3 K3, ξ_seq4 K4}) hU0_wc_sub
      (hU₀_fin.union (((Set.finite_singleton _).insert _).insert _ |>.insert _))
      (hU₀_ne.mono Set.subset_union_left)
      (fun W _ ξbar ↦ W ∪ {ξbar 0, ξbar 1})
      (fun W _ ξbar hW_sub hW_fin hW_ne _ _ hξbar ↦
        ⟨Set.union_subset hW_sub (Set.insert_subset_iff.mpr
          ⟨hξbar 0, Set.singleton_subset_iff.mpr (hξbar 1)⟩),
          hW_fin.union ((Set.finite_singleton _).insert _), hW_ne.mono Set.subset_union_left⟩)
  exact ⟨Lseq, Yseq, Xseq, T, Useq, ⟨U_seq1, U_seq2, U_seq3, U_seq4, x_seq1, x_seq2, x_seq3,
    x_seq4, ξ_seq1, ξ_seq2, ξ_seq3, ξ_seq4, K1, K2, K3, K4, hL0 ▸ hY0 ▸ hX0 ▸ hinit, hU0⟩,
    hsteps, hterm⟩

end MOA

/-! ### Non-degenerate mixed-integer witness -/

section Witness

private lemma isCompactPolyhedron_box {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc a b) := by
  have hcomp : IsCompact (Set.Icc a b) :=
    Set.pi_univ_Icc a b ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  let A : Matrix (Fin (n + n)) (Fin n) ℝ := Matrix.of fun r j ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr i => if i = j then -1 else 0
  let rhs : Fin (n + n) → ℝ := fun r ↦
    match finSumFinEquiv.symm r with
    | Sum.inl i => b i
    | Sum.inr i => -a i
  refine isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr
    ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, hcomp.isBounded, n + n, A, rhs, ?_⟩
  ext x; simp only [Set.mem_Icc, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
    dotProduct]
  refine ⟨fun ⟨hax, hxb⟩ r ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
  · dsimp only [A, rhs, Matrix.of_apply]
    cases finSumFinEquiv.symm r <;>
      simp only [ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, neg_le_neg_iff] <;> [exact hxb _; exact hax _]
  · have hi := h (finSumFinEquiv (Sum.inr i))
    simpa only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, neg_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_le_neg_iff] using hi
  · have hi := h (finSumFinEquiv (Sum.inl i))
    simpa only [A, rhs, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] using hi

/-- Concrete non-degenerate mixed-integer `(BRO)` witness for Algorithm `algo:MOA` and
Lemma `lem:MOA-works`: on `X = {0, 1} × [0, 1]` (`k_int = 1`) with polytopal uncertainty
`U = [-1, 1]` and initial subset `U₀ = {-1}`, there exists a terminating `IsMOARun` recovering the
exact extreme supported nondominated set of `BRO(U)`. -/
theorem exists_nontrivial_moa_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (U U₀ : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin 2 → ℝ)) (T : ℕ),
      let X := broFeasibleSet P 1
      let Y := robustObj f U '' X
      IsBRO P 1 U f ∧
      IsMOARun P 1 U f U₀ Lseq Yseq Xseq T ∧
      (dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U)
        {x ∈ (Xseq T : Set (Fin 2 → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} := by
  let P : Set (Fin 2 → ℝ) := Set.Icc ![0, 0] ![1, 1]
  let U : Set (Fin 1 → ℝ) := Set.Icc ![-1] ![1]
  let U₀ : Set (Fin 1 → ℝ) := {![-1]}
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ξ ↦
    ![x 0 + x 1 + ξ 0 * x 1, -2 * x 0 - x 1 - ξ 0 * x 1]
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_box fun i ↦ by
    fin_cases i <;> norm_num
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_box fun i ↦ by
    fin_cases i; norm_num
  have hX_ne : (broFeasibleSet P 1).Nonempty := ⟨![0, 0], mem_broFeasibleSet_iff.mpr
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num⟩,
      fun i hi ↦ ⟨0, by obtain rfl : i = 0 := Fin.ext (by omega); norm_num⟩⟩⟩
  have hlin_f : ∀ ξ ∈ U, ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i) := fun ξ _ i ↦ by
    fin_cases i <;> exact { map_add := fun x y ↦ by simp [f]; ring,
                            map_smul := fun c x ↦ by simp [f]; ring }
  have hqc_f : ∀ x ∈ broFeasibleSet P 1, ∀ i,
      QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := fun x _ i ↦ by
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ U, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : f x (a • ξ₁ + b • ξ₂) i = a * f x ξ₁ i + b * f x ξ₂ i := by
      obtain rfl : b = 1 - a := by linarith
      fin_cases i <;> (simp [f]; ring)
    have hle1 := mul_le_mul_of_nonneg_left (le_max_left (f x ξ₁ i) (f x ξ₂ i)) ha
    have hle2 := mul_le_mul_of_nonneg_left (le_max_right (f x ξ₁ i) (f x ξ₂ i)) hb
    linarith [haff, show a * max (f x ξ₁ i) (f x ξ₂ i) + b * max (f x ξ₁ i) (f x ξ₂ i) =
      max (f x ξ₁ i) (f x ξ₂ i) by rw [← add_mul, hab, one_mul]]
  have hcont_f : ∀ x ∈ broFeasibleSet P 1, ∀ i,
      ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) := fun x _ i ↦
    (show Continuous fun ξ : Fin 1 → ℝ ↦ f x ξ i by fin_cases i <;> (dsimp [f]; fun_prop))
      |>.continuousOn
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 1) U f :=
    isBROPolytopeObj_iff.mpr ⟨hlin_f, fun x hx i ↦ ⟨hqc_f x hx i, hcont_f x hx i⟩⟩
  have hbro : IsBRO P 1 U f := isBRO_iff.mpr ⟨hP, by omega, hX_ne, Or.inr ⟨hU, hf_poly⟩⟩
  have hU₀_sub : U₀ ⊆ U := Set.singleton_subset_iff.mpr
    ⟨fun i ↦ by fin_cases i; norm_num, fun i ↦ by fin_cases i; norm_num⟩
  obtain ⟨Lseq, Yseq, Xseq, T, hrun⟩ :=
    exists_moaRun_of_isBRO hbro (Set.finite_singleton _) (Set.singleton_nonempty _) hU₀_sub
  have hcorr := lem_moa_works_polytope hP (by omega) hX_ne hU hf_poly hrun
  exact ⟨P, U, U₀, f, Lseq, Yseq, Xseq, T, hbro, hrun, hcorr.2.1, hcorr.2.2.1⟩

end Witness

end Papers.arxiv_2311_01883
