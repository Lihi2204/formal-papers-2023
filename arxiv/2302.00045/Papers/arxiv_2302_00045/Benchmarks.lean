module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Xiaojing Ye, Haomin Zhou,
   "Neural Control of Parametric Solutions for High-Dimensional Evolution PDEs",
   arXiv:2302.00045, https://arxiv.org/abs/2302.00045, DOI: https://doi.org/10.1137/23m1549870.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicEnergy
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2302_00045.Basic

/-!
# 10D Dirichlet Heat and 2D Allen–Cahn Benchmark PDEs

Formalization of the 10D Dirichlet heat initial value problem (with exact sine-product modal
solution operator) and the 2D Dirichlet Allen–Cahn reaction-diffusion benchmark (with bivariate
Chebyshev initial class and dissipative difference bounds) from `arXiv:2302.00045` (Sections 4.4
and 4.5).

## Main declarations

- **10D Dirichlet heat PDE and sine-product initial class (Section 4.4)**:
  `heatOp`, `semilinearParabolicOp_id_zero_zero_eq_heatOp`, `heatBenchmarkDomain`,
  `heatBdryFactor`, `contDiff_heatBdryFactor`, `heatBdryFactor_pos_of_mem`,
  `heatBdryFactor_eq_zero_on_frontier`, `heatMode1`,
  `heatMode2`, `heatMode3`, `heatMode4`, `heatModeIndex`, `heatModeEigenvalue`, `heatModeFun`,
  `laplacian_heatModeFun`, `heatBenchmarkInit`, `heatBenchmarkInitialClass`, `heatBenchmarkSol`,
  `isEvolutionIVPSolution_heatBenchmarkSol`, `heatModalCoeff`, `heatBenchmarkSolOp`,
  `isSolutionOperatorOn_heatBenchmarkSolOp`, `exists_mem_heatBenchmarkInitialClass_and_not`.
- **2D Allen–Cahn PDE and Chebyshev initial class (Section 4.5)**:
  `allenCahnDomain`, `allenCahnBdryFactor`, `contDiff_allenCahnBdryFactor`,
  `allenCahnBdryFactor_pos_of_mem`, `allenCahnBdryFactor_eq_zero_on_frontier`,
  `allenCahnReaction`, `allenCahnReaction_oneSided_mono`,
  `abs_allenCahnReaction_sub_le_of_mem_Icc`, `not_exists_global_lipschitz_allenCahnReaction`,
  `allenCahnOp`, `allenCahnOp_eq_laplacian_add`, `setIntegral_sub_mul_allenCahnOp_sub_le`,
  `allenCahnChebyshevInit`, `allenCahnInitialClass`, `contDiff_of_mem_allenCahnInitialClass`,
  `eq_zero_on_frontier_of_mem_allenCahnInitialClass`, `exists_mem_allenCahnInitialClass_and_not`.

## Source correspondence

From `main.tex` (`arXiv:2302.00045`):
- Section 4.4 (`\eqref{eq:ivp-heat-eq}`, `\eqref{eq:ivp-heat-initials}`, lines 1437–1487):
  `heatOp`, `semilinearParabolicOp_id_zero_zero_eq_heatOp`, `heatBenchmarkDomain`,
  `heatBdryFactor`, `heatMode1`,
  `heatMode2`, `heatMode3`, `heatMode4`, `heatModeFun`, `heatBenchmarkInit`,
  `heatBenchmarkInitialClass`, `heatBenchmarkSol`, `isEvolutionIVPSolution_heatBenchmarkSol`,
  `heatBenchmarkSolOp`, `isSolutionOperatorOn_heatBenchmarkSolOp`.
- Section 4.5 (`\eqref{eq:ivp-AC-eq}`, `\eqref{eq:ivp-AC-initials}`, lines 1498–1515):
  `allenCahnDomain`, `allenCahnBdryFactor`, `allenCahnReaction`, `allenCahnOp`,
  `allenCahnOp_eq_laplacian_add`, `setIntegral_sub_mul_allenCahnOp_sub_le`,
  `allenCahnChebyshevInit`, `allenCahnInitialClass`, `contDiff_of_mem_allenCahnInitialClass`,
  `eq_zero_on_frontier_of_mem_allenCahnInitialClass`.

## Formalization Notes

See `README.md#formalization-notes`: in `main.tex` line 1479 (`\eqref{eq:ivp-heat-initials}`),
`g_2(x)` omits `i ≠ 1` in `∏_{i ≠ 1}^{10} sin(π x_i)` (compare `g_3, g_4` on lines 1480–1481);
`heatMode2` uses the wave-number vector `(2, 1, ..., 1)` with eigenvalue `13 π^2`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2302_00045

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Gradient Matrix RealInnerProductSpace Topology

/-! ### 3. 10D Dirichlet Heat PDE and Sine-Product Initial Class (Section 4.4) -/

section HeatBenchmark
private lemma left_endpoint_mem_frontier_openBox {d : ℕ} [NeZero d] {a b : Fin d → ℝ}
    (hab : ∀ i, a i < b i) :
    (WithLp.equiv 2 (Fin d → ℝ)).symm a ∈
      frontier (openBox a b : Set (EuclideanSpace ℝ (Fin d))) := by
  let x_a : EuclideanSpace ℝ (Fin d) := (WithLp.equiv 2 (Fin d → ℝ)).symm a
  let x_m : EuclideanSpace ℝ (Fin d) :=
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (a i + b i) / 2
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • x_a + t • x_m
  refine ⟨?_, ?_⟩
  · have hcont : Continuous γ := by fun_prop
    have hγ0 : γ 0 = x_a := by simp [γ]
    have htend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 x_a) :=
      hγ0 ▸ (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [coe_openBox]; intro i
    change a i < (1 - t) * a i + t * ((a i + b i) / 2) ∧
      (1 - t) * a i + t * ((a i + b i) / 2) < b i
    constructor <;> nlinarith [hab i, ht.1, ht.2]
  · rw [(openBox a b).isOpen.interior_eq, coe_openBox]
    intro hin; exact lt_irrefl (a 0) (hin 0).1

/-- Spatial heat operator `heatOp u x = Δ u x` on `EuclideanSpace ℝ (Fin d)`. -/
def heatOp {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := Δ u x

theorem heatOp_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ) : heatOp u = Δ u := rfl

@[simp, grind =] theorem heatOp_apply {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : heatOp u x = Δ u x := rfl

/-- Exact bridge from `semilinearParabolicOp` (`A = id`, `b = 0`, `f = 0`) to `heatOp` for `C²` `u`.
-/
theorem semilinearParabolicOp_id_zero_zero_eq_heatOp {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    semilinearParabolicOp
        (fun _ ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 (fun _ _ ↦ 0) u x =
      heatOp u x := by
  rw [semilinearParabolicOp_apply, heatOp_apply]
  simp only [ContinuousLinearMap.id_apply, Pi.zero_apply, inner_zero_left, add_zero]
  exact spatialDiv_spatialGrad hu

/-- The 10-dimensional unit hypercube `(0, 1)^{10}` for the heat benchmark. -/
def heatBenchmarkDomain : Opens (EuclideanSpace ℝ (Fin 10)) :=
  openBox (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1)

theorem heatBenchmarkDomain_def :
    heatBenchmarkDomain = openBox (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) := rfl

@[simp, grind =] theorem coe_heatBenchmarkDomain :
    (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) =
      {x | ∀ i : Fin 10, 0 < x i ∧ x i < 1} := by rw [heatBenchmarkDomain_def, coe_openBox]

/-- `heatBenchmarkDomain` is bounded. -/
theorem isBounded_heatBenchmarkDomain :
    IsBounded (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) := isBounded_openBox _ _

/-- `heatBenchmarkDomain` is nonempty. -/
theorem nonempty_heatBenchmarkDomain :
    (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))).Nonempty :=
  (nonempty_openBox_iff _ _).mpr fun _ ↦ zero_lt_one

/-- Product polynomial boundary distance factor `α(x) = ∏_{i=1}^{10} 4 (x_i - x_i^2)` on
`(0, 1)^{10}` from `main.tex` line 1449. -/
def heatBdryFactor (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  ∏ i : Fin 10, 4 * (x i - x i ^ 2)

theorem heatBdryFactor_def :
    heatBdryFactor = fun x : EuclideanSpace ℝ (Fin 10) ↦ ∏ i : Fin 10, 4 * (x i - x i ^ 2) := rfl

@[simp, grind =] theorem heatBdryFactor_apply (x : EuclideanSpace ℝ (Fin 10)) :
    heatBdryFactor x = ∏ i : Fin 10, 4 * (x i - x i ^ 2) := rfl

/-- `heatBdryFactor` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_heatBdryFactor : ContDiff ℝ ⊤ heatBdryFactor := by
  rw [heatBdryFactor_def]
  suffices h : ∀ s : Finset (Fin 10),
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 10) ↦ ∏ i ∈ s, 4 * (x i - x i ^ 2)) from
    h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      have hxi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ⊤)
      exact (contDiff_const.mul (hxi.sub (hxi.pow 2))).mul ih

/-- `heatBdryFactor` is strictly positive throughout `heatBenchmarkDomain = (0, 1)^{10}`. -/
theorem heatBdryFactor_pos_of_mem {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ heatBenchmarkDomain) : 0 < heatBdryFactor x := by
  rw [heatBdryFactor_apply]
  have hx' := (mem_openBox_iff _ _ x).mp hx
  exact Finset.prod_pos fun i _ ↦ by nlinarith [(hx' i).1, (hx' i).2]

/-- `heatBdryFactor` vanishes identically on `frontier heatBenchmarkDomain`. -/
theorem heatBdryFactor_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ frontier (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10)))) :
    heatBdryFactor x = 0 := by
  rw [heatBdryFactor_apply]
  obtain ⟨i, hxi | hxi⟩ := mem_frontier_openBox_exists_eq _ _ hx
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi])
  · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hxi])

/-- First 10D heat benchmark wave-number vector `(1, 1, ..., 1)` (eigenvalue `10 * π^2`). -/
def heatMode1 : Fin 10 → ℕ := fun _ ↦ 1

/-- Second 10D heat benchmark wave-number vector `(2, 1, 1, ..., 1)` (eigenvalue `13 * π^2`). -/
def heatMode2 : Fin 10 → ℕ := fun i ↦ if i = 0 then 2 else 1

/-- Third 10D heat benchmark wave-number vector `(1, 2, 1, ..., 1)` (eigenvalue `13 * π^2`). -/
def heatMode3 : Fin 10 → ℕ := fun i ↦ if i = 1 then 2 else 1

/-- Fourth 10D heat benchmark wave-number vector `(2, 2, 1, ..., 1)` (eigenvalue `16 * π^2`). -/
def heatMode4 : Fin 10 → ℕ := fun i ↦ if i = 0 ∨ i = 1 then 2 else 1

theorem heatMode1_def : heatMode1 = fun _ ↦ 1 := rfl
theorem heatMode2_def : heatMode2 = fun i ↦ if i = 0 then 2 else 1 := rfl
theorem heatMode3_def : heatMode3 = fun i ↦ if i = 1 then 2 else 1 := rfl
theorem heatMode4_def : heatMode4 = fun i ↦ if i = 0 ∨ i = 1 then 2 else 1 := rfl

@[simp, grind =] theorem heatMode1_apply (i : Fin 10) : heatMode1 i = 1 := rfl
@[simp, grind =] theorem heatMode2_apply (i : Fin 10) : heatMode2 i = if i = 0 then 2 else 1 := rfl
@[simp, grind =] theorem heatMode3_apply (i : Fin 10) : heatMode3 i = if i = 1 then 2 else 1 := rfl
@[simp, grind =]
theorem heatMode4_apply (i : Fin 10) : heatMode4 i = if i = 0 ∨ i = 1 then 2 else 1 := rfl

/-- Indexed family of the four 10D heat benchmark wave-number vectors. -/
def heatModeIndex : Fin 4 → Fin 10 → ℕ
  | 0 => heatMode1 | 1 => heatMode2 | 2 => heatMode3 | 3 => heatMode4

/-- Every coordinate of `heatModeIndex j` is strictly positive. -/
theorem heatModeIndex_pos (j : Fin 4) (i : Fin 10) : 0 < heatModeIndex j i := by
  fin_cases j
  · exact Nat.one_pos
  · dsimp only [heatModeIndex, heatMode2_def]; split_ifs <;> decide
  · dsimp only [heatModeIndex, heatMode3_def]; split_ifs <;> decide
  · dsimp only [heatModeIndex, heatMode4_def]; split_ifs <;> decide

/-- The four wave-number vectors `heatModeIndex 0..3` are pairwise distinct. -/
theorem heatModeIndex_injective : Function.Injective heatModeIndex := by
  intro j₁ j₂ h; have h0 := congrFun h 0; have h1 := congrFun h 1
  fin_cases j₁ <;> fin_cases j₂ <;>
    simp [heatModeIndex, heatMode1_apply, heatMode2_apply, heatMode3_apply, heatMode4_apply]
      at h0 h1 ⊢

/-- Exact Dirichlet Laplacian eigenvalues `10 π^2, 13 π^2, 13 π^2, 16 π^2` of the four 10D modes.
-/
def heatModeEigenvalue : Fin 4 → ℝ
  | 0 => 10 * Real.pi ^ 2 | 1 => 13 * Real.pi ^ 2 | 2 => 13 * Real.pi ^ 2 | 3 => 16 * Real.pi ^ 2

@[simp, grind =] theorem heatModeEigenvalue_zero : heatModeEigenvalue 0 = 10 * Real.pi ^ 2 := rfl
@[simp, grind =] theorem heatModeEigenvalue_one : heatModeEigenvalue 1 = 13 * Real.pi ^ 2 := rfl
@[simp, grind =] theorem heatModeEigenvalue_two : heatModeEigenvalue 2 = 13 * Real.pi ^ 2 := rfl
@[simp, grind =] theorem heatModeEigenvalue_three : heatModeEigenvalue 3 = 16 * Real.pi ^ 2 := rfl

/-- The four 10D sine-product basis functions `g_1, g_2, g_3, g_4` defined via `boxSineMode`. -/
def heatModeFun (j : Fin 4) : EuclideanSpace ℝ (Fin 10) → ℝ :=
  boxSineMode (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) (heatModeIndex j)

theorem heatModeFun_def (j : Fin 4) :
    heatModeFun j = boxSineMode (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) (heatModeIndex j) := rfl

@[simp, grind =] theorem heatModeFun_apply (j : Fin 4) (x : EuclideanSpace ℝ (Fin 10)) :
    heatModeFun j x = boxSineMode (fun _ : Fin 10 ↦ (0 : ℝ)) (fun _ ↦ 1) (heatModeIndex j) x := rfl

/-- Explicit product formula `g_1(x) = ∏ i, sin (π x_i)`. -/
theorem heatModeFun_zero_eq (x : EuclideanSpace ℝ (Fin 10)) :
    heatModeFun 0 x = ∏ i : Fin 10, Real.sin (Real.pi * x i) := by
  rw [heatModeFun_apply, boxSineMode_apply]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [heatModeIndex]

/-- Explicit product formula `g_2(x) = sin (2π x_0) * ∏_{i ≠ 0} sin (π x_i)`. -/
theorem heatModeFun_one_eq (x : EuclideanSpace ℝ (Fin 10)) :
    heatModeFun 1 x =
      Real.sin (2 * Real.pi * x 0) * ∏ i ∈ Finset.univ.erase 0, Real.sin (Real.pi * x i) := by
  rw [heatModeFun_apply, boxSineMode_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 10))]
  exact congrArg₂ _ (by simp [heatModeIndex])
    (Finset.prod_congr rfl fun i hi ↦ by simp [heatModeIndex, Finset.ne_of_mem_erase hi])

/-- Explicit product formula `g_3(x) = sin (2π x_1) * ∏_{i ≠ 1} sin (π x_i)`. -/
theorem heatModeFun_two_eq (x : EuclideanSpace ℝ (Fin 10)) :
    heatModeFun 2 x =
      Real.sin (2 * Real.pi * x 1) * ∏ i ∈ Finset.univ.erase 1, Real.sin (Real.pi * x i) := by
  rw [heatModeFun_apply, boxSineMode_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (1 : Fin 10))]
  exact congrArg₂ _ (by simp [heatModeIndex])
    (Finset.prod_congr rfl fun i hi ↦ by simp [heatModeIndex, Finset.ne_of_mem_erase hi])

/-- Explicit product formula
`g_4(x) = sin (2π x_0) * sin (2π x_1) * ∏_{i ∉ {0, 1}} sin (π x_i)`. -/
theorem heatModeFun_three_eq (x : EuclideanSpace ℝ (Fin 10)) :
    heatModeFun 3 x = Real.sin (2 * Real.pi * x 0) * Real.sin (2 * Real.pi * x 1) *
      ∏ i ∈ (Finset.univ.erase 0).erase 1, Real.sin (Real.pi * x i) := by
  rw [heatModeFun_apply, boxSineMode_apply,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin 10)),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (1 : Fin 10)⟩),
    ← mul_assoc]
  refine congrArg₂ _ (congrArg₂ _ (by simp [heatModeIndex]) (by simp [heatModeIndex]))
    (Finset.prod_congr rfl fun i hi ↦ ?_)
  have hi1 : i ≠ 1 := (Finset.mem_erase.mp hi).1
  have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
  simp [heatModeIndex, hi0, hi1]

/-- Every `heatModeFun j` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_heatModeFun (j : Fin 4) : ContDiff ℝ ⊤ (heatModeFun j) :=
  contDiff_boxSineMode _ _ (heatModeIndex j)

/-- Every `heatModeFun j` vanishes identically on `frontier heatBenchmarkDomain`. -/
theorem heatModeFun_eq_zero_on_frontier (j : Fin 4) {x : EuclideanSpace ℝ (Fin 10)}
    (hx : x ∈ frontier (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10)))) :
    heatModeFun j x = 0 :=
  boxSineMode_eq_zero_on_frontier (fun _ ↦ zero_lt_one) (heatModeIndex j) hx

private lemma sum_heatModeIndex_sq (j : Fin 4) :
    ∑ i : Fin 10, ((heatModeIndex j i : ℝ) * Real.pi / (1 - 0)) ^ 2 = heatModeEigenvalue j := by
  have hsum_nat : (∑ i : Fin 10, (heatModeIndex j i) ^ 2 : ℕ) =
      match j with | 0 => 10 | 1 => 13 | 2 => 13 | 3 => 16 := by fin_cases j <;> decide
  have hrew : ∑ i : Fin 10, ((heatModeIndex j i : ℝ) * Real.pi / (1 - 0)) ^ 2 =
      ((∑ i : Fin 10, (heatModeIndex j i) ^ 2 : ℕ) : ℝ) * Real.pi ^ 2 := by
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, hsum_nat]; fin_cases j <;> simp [heatModeEigenvalue]

/-- Exact pointwise Laplacian `Δ (heatModeFun j) x = -heatModeEigenvalue j * heatModeFun j x`. -/
theorem laplacian_heatModeFun (j : Fin 4) (x : EuclideanSpace ℝ (Fin 10)) :
    Δ (heatModeFun j) x = -heatModeEigenvalue j * heatModeFun j x := by
  rw [heatModeFun_def, laplacian_boxSineMode, sum_heatModeIndex_sq]

/-- Exact $L^2((0, 1)^{10})$ orthogonality and norm `(1 / 2) ^ 10` of `heatModeFun`. -/
theorem setIntegral_heatModeFun_mul (j l : Fin 4) :
    ∫ x in (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))),
        heatModeFun j x * heatModeFun l x = if j = l then (1 / 2 : ℝ) ^ 10 else 0 := by
  rw [heatBenchmarkDomain_def, heatModeFun_def, heatModeFun_def,
    setIntegral_boxSineMode_mul (fun _ ↦ zero_lt_one) (heatModeIndex_pos j) (heatModeIndex_pos l),
    if_congr heatModeIndex_injective.eq_iff rfl rfl]
  split_ifs <;> simp [sub_zero]

/-- Linear combination `∑ j : Fin 4, c j * g_j(x)` of the four 10D sine-product modes. -/
def heatBenchmarkInit (c : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  ∑ j : Fin 4, c j * heatModeFun j x

theorem heatBenchmarkInit_def (c : Fin 4 → ℝ) :
    heatBenchmarkInit c = fun x ↦ ∑ j : Fin 4, c j * heatModeFun j x := rfl

@[simp, grind =] theorem heatBenchmarkInit_apply (c : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    heatBenchmarkInit c x = ∑ j : Fin 4, c j * heatModeFun j x := rfl

/-- The 10D heat benchmark initial-condition class
`𝒢_heat = {∑_{i=1}^4 c_i g_i | ∀ i, |c_i| ≤ 1}`. -/
def heatBenchmarkInitialClass : Set (EuclideanSpace ℝ (Fin 10) → ℝ) :=
  {g | ∃ c : Fin 4 → ℝ, (∀ j : Fin 4, |c j| ≤ 1) ∧ g = heatBenchmarkInit c}

theorem heatBenchmarkInitialClass_def : heatBenchmarkInitialClass =
    {g | ∃ c : Fin 4 → ℝ, (∀ j : Fin 4, |c j| ≤ 1) ∧ g = heatBenchmarkInit c} := rfl

@[simp, grind =] theorem mem_heatBenchmarkInitialClass_iff {g : EuclideanSpace ℝ (Fin 10) → ℝ} :
    g ∈ heatBenchmarkInitialClass ↔
      ∃ c : Fin 4 → ℝ, (∀ j : Fin 4, |c j| ≤ 1) ∧ g = heatBenchmarkInit c := Iff.rfl

/-- Explicit analytical modal solution of the 10D heat IVP:
`c_0 e^{-10 π^2 t} g_1 + c_1 e^{-13 π^2 t} g_2 + c_2 e^{-13 π^2 t} g_3 + c_3 e^{-16 π^2 t} g_4`.
-/
def heatBenchmarkSol (c : Fin 4 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 10)) : ℝ :=
  c 0 * Real.exp (-10 * Real.pi ^ 2 * t) * heatModeFun 0 x +
    c 1 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 1 x +
    c 2 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 2 x +
    c 3 * Real.exp (-16 * Real.pi ^ 2 * t) * heatModeFun 3 x

theorem heatBenchmarkSol_def (c : Fin 4 → ℝ) : heatBenchmarkSol c = fun t x ↦
    c 0 * Real.exp (-10 * Real.pi ^ 2 * t) * heatModeFun 0 x +
      c 1 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 1 x +
      c 2 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 2 x +
      c 3 * Real.exp (-16 * Real.pi ^ 2 * t) * heatModeFun 3 x := rfl

@[simp, grind =] theorem heatBenchmarkSol_apply (c : Fin 4 → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) : heatBenchmarkSol c t x =
      c 0 * Real.exp (-10 * Real.pi ^ 2 * t) * heatModeFun 0 x +
        c 1 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 1 x +
        c 2 * Real.exp (-13 * Real.pi ^ 2 * t) * heatModeFun 2 x +
        c 3 * Real.exp (-16 * Real.pi ^ 2 * t) * heatModeFun 3 x := rfl

/-- Equivalence between the 4-term closed form `heatBenchmarkSol` and the `Fin 4` eigenmode sum. -/
theorem heatBenchmarkSol_eq_sum (c : Fin 4 → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    heatBenchmarkSol c t x =
      ∑ j : Fin 4, (c j * Real.exp (-heatModeEigenvalue j * t)) * heatModeFun j x := by
  rw [Fin.sum_univ_four, heatBenchmarkSol_apply]
  simp only [heatModeEigenvalue_zero, heatModeEigenvalue_one, heatModeEigenvalue_two,
    heatModeEigenvalue_three, neg_mul]

private lemma laplacian_linear_comb_four (a : Fin 4 → ℝ) (x : EuclideanSpace ℝ (Fin 10)) :
    Δ (fun y ↦ ∑ j : Fin 4, a j * heatModeFun j y) x =
      ∑ j : Fin 4, a j * (-heatModeEigenvalue j * heatModeFun j x) := by
  have hsmul : ∀ j : Fin 4, ContDiff ℝ 2 (a j • heatModeFun j) := fun j ↦
    contDiff_const.smul ((contDiff_heatModeFun j).of_le le_top)
  let f01 : EuclideanSpace ℝ (Fin 10) → ℝ := fun y ↦ (a 0 • heatModeFun 0) y +
    (a 1 • heatModeFun 1) y
  let f23 : EuclideanSpace ℝ (Fin 10) → ℝ := fun y ↦ (a 2 • heatModeFun 2) y +
    (a 3 • heatModeFun 3) y
  have h01 := ((hsmul 0).contDiffAt (x := x)).laplacian_add ((hsmul 1).contDiffAt (x := x))
  have h23 := ((hsmul 2).contDiffAt (x := x)).laplacian_add ((hsmul 3).contDiffAt (x := x))
  have h0123 := (((hsmul 0).add (hsmul 1)).contDiffAt (x := x)).laplacian_add
    (((hsmul 2).add (hsmul 3)).contDiffAt (x := x))
  have hfun : (fun y ↦ ∑ j : Fin 4, a j * heatModeFun j y) = f01 + f23 := by
    ext y; rw [Fin.sum_univ_four]; simp only [f01, f23, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hfun]; change Δ (f01 + f23) x = _; rw [h0123]
  change Δ (a 0 • heatModeFun 0 + a 1 • heatModeFun 1) x +
    Δ (a 2 • heatModeFun 2 + a 3 • heatModeFun 3) x = _
  rw [h01, h23, Fin.sum_univ_four]
  simp only [laplacian_smul _ ((contDiff_heatModeFun _).of_le le_top).contDiffAt,
    laplacian_heatModeFun, smul_eq_mul]
  ring

/-- **Exact 10D heat IVP solution theorem**: for every `c : Fin 4 → ℝ` and `T : ℝ`,
`heatBenchmarkSol c` solves `IsEvolutionIVPSolution Δ heatBenchmarkDomain T` with initial datum
`heatBenchmarkInit c`. -/
theorem isEvolutionIVPSolution_heatBenchmarkSol (c : Fin 4 → ℝ) (T : ℝ) :
    IsEvolutionIVPSolution Δ (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) T
      (heatBenchmarkInit c) (heatBenchmarkSol c) := by
  rw [isEvolutionIVPSolution_iff]
  refine ⟨fun t _ x _ ↦ ?_, fun x _ ↦ ?_, fun t _ x hx ↦ ?_⟩
  · have hlap : Δ (heatBenchmarkSol c t) x =
        ∑ j : Fin 4, (c j * Real.exp (-heatModeEigenvalue j * t)) *
          (-heatModeEigenvalue j * heatModeFun j x) := by
      rw [show heatBenchmarkSol c t =
          fun y ↦ ∑ j : Fin 4, (c j * Real.exp (-heatModeEigenvalue j * t)) * heatModeFun j y from
          funext (heatBenchmarkSol_eq_sum c t)]
      exact laplacian_linear_comb_four _ x
    rw [hlap, show (fun s ↦ heatBenchmarkSol c s x) =
        fun s ↦ ∑ j : Fin 4, (c j * Real.exp (-heatModeEigenvalue j * s)) * heatModeFun j x from
        funext fun s ↦ heatBenchmarkSol_eq_sum c s x]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-heatModeEigenvalue j * s))
        (Real.exp (-heatModeEigenvalue j * t) * (-heatModeEigenvalue j)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-heatModeEigenvalue j)).exp
    convert (hexp.const_mul (c j)).mul_const (heatModeFun j x) using 1; ring
  · rw [heatBenchmarkSol_eq_sum, heatBenchmarkInit_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  · rw [heatBenchmarkSol_eq_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [heatModeFun_eq_zero_on_frontier j hx, mul_zero]

/-- Explicit $L^2((0, 1)^{10})$ Fourier-sine projection recovering modal coefficients without
choice. -/
def heatModalCoeff (g : EuclideanSpace ℝ (Fin 10) → ℝ) (j : Fin 4) : ℝ :=
  (2 : ℝ) ^ 10 *
    ∫ x in (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))), g x * heatModeFun j x

theorem heatModalCoeff_def (g : EuclideanSpace ℝ (Fin 10) → ℝ) : heatModalCoeff g = fun j ↦
    (2 : ℝ) ^ 10 *
      ∫ x in (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))), g x * heatModeFun j x := rfl

@[simp, grind =] theorem heatModalCoeff_apply (g : EuclideanSpace ℝ (Fin 10) → ℝ) (j : Fin 4) :
    heatModalCoeff g j = (2 : ℝ) ^ 10 *
      ∫ x in (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))), g x * heatModeFun j x := rfl

/-- Exact biorthogonality `heatModalCoeff (heatBenchmarkInit c) = c` for all `c : Fin 4 → ℝ`. -/
@[simp, grind =] theorem heatModalCoeff_heatBenchmarkInit (c : Fin 4 → ℝ) :
    heatModalCoeff (heatBenchmarkInit c) = c := by
  ext j; rw [heatModalCoeff_apply]
  have hint : ∀ l : Fin 4, IntegrableOn (fun x ↦ c l * (heatModeFun l x * heatModeFun j x))
      (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) volume := fun l ↦
    (((contDiff_heatModeFun l).continuous.mul
      (contDiff_heatModeFun j).continuous).const_mul (c l)).continuousOn.integrableOn_compact
        isBounded_heatBenchmarkDomain.isCompact_closure |>.mono_set subset_closure
  have hexp : (fun x ↦ heatBenchmarkInit c x * heatModeFun j x) =
      fun x ↦ ∑ l : Fin 4, c l * (heatModeFun l x * heatModeFun j x) := by
    ext x; rw [heatBenchmarkInit_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hexp, integral_finsetSum Finset.univ fun l _ ↦ hint l]
  simp_rw [integral_const_mul, setIntegral_heatModeFun_mul]
  rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
    (fun hj ↦ absurd (Finset.mem_univ j) hj)]
  simp only [↓reduceIte]; ring

/-- Explicit modal solution operator `S_Δ(g) = heatBenchmarkSol (heatModalCoeff g)` for the 10D
heat equation. -/
def heatBenchmarkSolOp (g : EuclideanSpace ℝ (Fin 10) → ℝ) :
    ℝ → EuclideanSpace ℝ (Fin 10) → ℝ := heatBenchmarkSol (heatModalCoeff g)

theorem heatBenchmarkSolOp_def :
    heatBenchmarkSolOp = fun g ↦ heatBenchmarkSol (heatModalCoeff g) := rfl

@[simp, grind =] theorem heatBenchmarkSolOp_apply (g : EuclideanSpace ℝ (Fin 10) → ℝ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 10)) :
    heatBenchmarkSolOp g t x = heatBenchmarkSol (heatModalCoeff g) t x := rfl

@[simp, grind =] theorem heatBenchmarkSolOp_heatBenchmarkInit (c : Fin 4 → ℝ) :
    heatBenchmarkSolOp (heatBenchmarkInit c) = heatBenchmarkSol c := by
  ext t x; rw [heatBenchmarkSolOp_apply, heatModalCoeff_heatBenchmarkInit]

/-- **Exact solution-operator theorem on `𝒢_heat`**: `heatBenchmarkSolOp` satisfies
`IsSolutionOperatorOn Δ heatBenchmarkDomain T heatBenchmarkInitialClass` for every horizon `T`. -/
theorem isSolutionOperatorOn_heatBenchmarkSolOp (T : ℝ) :
    IsSolutionOperatorOn Δ (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) T
      heatBenchmarkInitialClass heatBenchmarkSolOp := by
  rw [isSolutionOperatorOn_iff]; rintro g ⟨c, _, rfl⟩
  rw [heatBenchmarkSolOp_heatBenchmarkInit]; exact isEvolutionIVPSolution_heatBenchmarkSol c T

/-- Non-vacuity and non-tautology witness for `heatBenchmarkInitialClass`. -/
theorem exists_mem_heatBenchmarkInitialClass_and_not :
    ∃ g_pos g_neg : EuclideanSpace ℝ (Fin 10) → ℝ,
      (∃ x ∈ heatBenchmarkDomain, g_pos x ≠ 0) ∧
      g_pos ∈ heatBenchmarkInitialClass ∧ g_neg ∉ heatBenchmarkInitialClass := by
  let x_mid : EuclideanSpace ℝ (Fin 10) := (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
  refine ⟨heatModeFun 0, fun _ ↦ 1, ⟨x_mid, ?_, ?_⟩, ?_, ?_⟩
  · rw [heatBenchmarkDomain_def, mem_openBox_iff]
    intro _; change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1; norm_num
  · rw [heatModeFun_zero_eq, Finset.prod_eq_one fun _ _ ↦ ?_]
    · exact one_ne_zero
    · change Real.sin (Real.pi * (1 / 2 : ℝ)) = 1
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  · refine ⟨fun j ↦ if j = 0 then 1 else 0, fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
    ext x; rw [heatBenchmarkInit_apply, Fin.sum_univ_four]; simp
  · rintro ⟨c, _, hc⟩
    let x_fr : EuclideanSpace ℝ (Fin 10) := (WithLp.equiv 2 (Fin 10 → ℝ)).symm fun _ ↦ (0 : ℝ)
    have h_fr : x_fr ∈ frontier (heatBenchmarkDomain : Set (EuclideanSpace ℝ (Fin 10))) := by
      rw [heatBenchmarkDomain_def]
      exact left_endpoint_mem_frontier_openBox (d := 10) (fun _ ↦ zero_lt_one)
    have hval := congrFun hc x_fr
    rw [heatBenchmarkInit_apply,
      Finset.sum_eq_zero fun j _ ↦ by rw [heatModeFun_eq_zero_on_frontier j h_fr, mul_zero]]
      at hval
    exact one_ne_zero hval
end HeatBenchmark

/-! ### 4. 2D Allen–Cahn PDE and Chebyshev Initial Class (Section 4.5) -/

section AllenCahnBenchmark
/-- Planar open square `(-1, 1)^2` for the 2D Allen–Cahn benchmark. -/
def allenCahnDomain : Opens (EuclideanSpace ℝ (Fin 2)) :=
  openBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1)

theorem allenCahnDomain_def :
    allenCahnDomain = openBox (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ ↦ 1) := rfl

@[simp, grind =] theorem coe_allenCahnDomain :
    (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | ∀ i : Fin 2, -1 < x i ∧ x i < 1} := by rw [allenCahnDomain_def, coe_openBox]

/-- `allenCahnDomain` is bounded. -/
theorem isBounded_allenCahnDomain :
    IsBounded (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))) := isBounded_openBox _ _

/-- `allenCahnDomain` is nonempty. -/
theorem nonempty_allenCahnDomain :
    (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  (nonempty_openBox_iff _ _).mpr fun _ ↦ by norm_num

/-- Quartic boundary distance factor `α(x) = (1 - x_0^2) * (1 - x_1^2)` on `(-1, 1)^2`. -/
def allenCahnBdryFactor (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 - x 0 ^ 2) * (1 - x 1 ^ 2)

theorem allenCahnBdryFactor_def :
    allenCahnBdryFactor = fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 - x 0 ^ 2) * (1 - x 1 ^ 2) := rfl

@[simp, grind =] theorem allenCahnBdryFactor_apply (x : EuclideanSpace ℝ (Fin 2)) :
    allenCahnBdryFactor x = (1 - x 0 ^ 2) * (1 - x 1 ^ 2) := rfl

/-- `allenCahnBdryFactor` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_allenCahnBdryFactor : ContDiff ℝ ⊤ allenCahnBdryFactor := by
  rw [allenCahnBdryFactor_def]
  have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff (n := ⊤)
  have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff (n := ⊤)
  exact (contDiff_const.sub (hc0.pow 2)).mul (contDiff_const.sub (hc1.pow 2))

/-- `allenCahnBdryFactor` is strictly positive throughout `allenCahnDomain = (-1, 1)^2`. -/
theorem allenCahnBdryFactor_pos_of_mem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ allenCahnDomain) : 0 < allenCahnBdryFactor x := by
  rw [allenCahnBdryFactor_apply]; have hx' := (mem_openBox_iff _ _ x).mp hx
  exact mul_pos (by nlinarith [(hx' 0).1, (hx' 0).2]) (by nlinarith [(hx' 1).1, (hx' 1).2])

/-- `allenCahnBdryFactor` vanishes identically on `frontier allenCahnDomain`. -/
theorem allenCahnBdryFactor_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2)))) :
    allenCahnBdryFactor x = 0 := by
  rw [allenCahnBdryFactor_apply]
  obtain ⟨i, hxi | hxi⟩ := mem_frontier_openBox_exists_eq _ _ hx <;> (fin_cases i <;> simp_all)

/-- Cubic bistable Allen–Cahn reaction term `f(r) = (3 / 2) * (r - r^3)`. -/
def allenCahnReaction (r : ℝ) : ℝ := (3 / 2 : ℝ) * (r - r ^ 3)

theorem allenCahnReaction_def : allenCahnReaction = fun r : ℝ ↦ (3 / 2 : ℝ) * (r - r ^ 3) := rfl

@[simp, grind =] theorem allenCahnReaction_apply (r : ℝ) :
    allenCahnReaction r = (3 / 2 : ℝ) * (r - r ^ 3) := rfl

/-- `allenCahnReaction` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_allenCahnReaction : ContDiff ℝ ⊤ allenCahnReaction :=
  contDiff_const.mul (contDiff_id.sub (contDiff_id.pow 3))

/-- **Global one-sided monotonicity** of the Allen–Cahn cubic reaction on all of `ℝ`:
`(r₁ - r₂) * (f r₁ - f r₂) ≤ (3 / 2) * (r₁ - r₂) ^ 2` for all `r₁, r₂ : ℝ`. -/
theorem allenCahnReaction_oneSided_mono (r₁ r₂ : ℝ) :
    (r₁ - r₂) * (allenCahnReaction r₁ - allenCahnReaction r₂) ≤ (3 / 2 : ℝ) * (r₁ - r₂) ^ 2 := by
  rw [allenCahnReaction_apply, allenCahnReaction_apply]
  have hpos : 0 ≤ (r₁ - r₂) ^ 2 * ((r₁ + r₂ / 2) ^ 2 + (3 / 4 : ℝ) * r₂ ^ 2) := by positivity
  linarith [show (3 / 2 : ℝ) * (r₁ - r₂) ^ 2 -
      (r₁ - r₂) * ((3 / 2 : ℝ) * (r₁ - r₁ ^ 3) - (3 / 2 : ℝ) * (r₂ - r₂ ^ 3)) =
    (3 / 2 : ℝ) * ((r₁ - r₂) ^ 2 * ((r₁ + r₂ / 2) ^ 2 + (3 / 4 : ℝ) * r₂ ^ 2)) by ring]

/-- **Local Lipschitz bound** of `allenCahnReaction` on every symmetric interval `[-R, R]`:
`|f r₁ - f r₂| ≤ (3 / 2) * (1 + 3 * R ^ 2) * |r₁ - r₂|`. -/
theorem abs_allenCahnReaction_sub_le_of_mem_Icc {R r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (-R) R) (hr₂ : r₂ ∈ Icc (-R) R) :
    |allenCahnReaction r₁ - allenCahnReaction r₂| ≤
      (3 / 2 : ℝ) * (1 + 3 * R ^ 2) * |r₁ - r₂| := by
  have hR : 0 ≤ R := by linarith [hr₁.1, hr₁.2]
  have ha₁ : |r₁| ≤ R := abs_le.mpr hr₁; have ha₂ : |r₂| ≤ R := abs_le.mpr hr₂
  have hfac : allenCahnReaction r₁ - allenCahnReaction r₂ =
      (3 / 2 : ℝ) * (1 - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)) * (r₁ - r₂) := by
    rw [allenCahnReaction_apply, allenCahnReaction_apply]; ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hquad : |1 - (r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2)| ≤ 1 + 3 * R ^ 2 := by
    have hq_nonneg : 0 ≤ r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 := by
      nlinarith [sq_nonneg (r₁ + r₂ / 2), sq_nonneg r₂]
    have h12 : r₁ * r₂ ≤ |r₁| * |r₂| := (le_abs_self (r₁ * r₂)).trans_eq (abs_mul r₁ r₂)
    have hmul : |r₁| * |r₂| ≤ R * R := mul_le_mul ha₁ ha₂ (abs_nonneg _) hR
    have hs₁ : r₁ ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp ha₁]
    have hs₂ : r₂ ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp ha₂]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad (by norm_num)) (abs_nonneg _)

/-- `allenCahnReaction` is **not** globally Lipschitz on `ℝ`. -/
theorem not_exists_global_lipschitz_allenCahnReaction :
    ¬ ∃ L : ℝ, ∀ r₁ r₂ : ℝ, |allenCahnReaction r₁ - allenCahnReaction r₂| ≤ L * |r₁ - r₂| := by
  rintro ⟨L, hL⟩; let M : ℝ := max L 0 + 2
  have hM_pos : 0 < M := by positivity
  have hbound := hL M 0
  rw [allenCahnReaction_apply, allenCahnReaction_apply, sub_zero, abs_of_pos hM_pos] at hbound
  have hcube : (3 / 2 : ℝ) * (M ^ 3 - M) ≤ |(3 / 2 : ℝ) * (M - M ^ 3) - 0| := by
    rw [sub_zero, ← abs_neg,
      show -((3 / 2 : ℝ) * (M - M ^ 3)) = (3 / 2 : ℝ) * (M ^ 3 - M) by ring]
    exact le_abs_self _
  have hcancel : (3 / 2 : ℝ) * (M ^ 2 - 1) ≤ L :=
    le_of_mul_le_mul_left (by linarith [hcube, hbound]) hM_pos
  nlinarith [show L + 2 ≤ M by dsimp only [M]; linarith [le_max_left L 0],
    show 2 ≤ M by dsimp only [M]; linarith [le_max_right L 0]]

/-- Divergence-form spatial Allen–Cahn operator `ε_ac Δ u + (3 / 2) * (u - u^3)` defined via
`semilinearParabolicOp`. -/
def allenCahnOp {d : ℕ} (ε_ac : ℝ) :
    (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ :=
  semilinearParabolicOp
    (fun _ ↦ ε_ac • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
    0 (fun _ ↦ allenCahnReaction)

theorem allenCahnOp_def {d : ℕ} (ε_ac : ℝ) : allenCahnOp (d := d) ε_ac =
    semilinearParabolicOp (fun _ ↦ ε_ac • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      0 (fun _ ↦ allenCahnReaction) := rfl

@[simp, grind =] theorem allenCahnOp_apply {d : ℕ} (ε_ac : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : allenCahnOp ε_ac u x =
      spatialDiv (fun y ↦ ε_ac • spatialGrad u y) x + (3 / 2 : ℝ) * (u x - u x ^ 3) := by
  simp [allenCahnOp_def, semilinearParabolicOp_apply, allenCahnReaction_apply]

/-- Exact classical pointwise formula
`allenCahnOp ε_ac u x = ε_ac * Δ u x + (3 / 2) * (u x - u x ^ 3)` for `C²` scalar functions `u`. -/
theorem allenCahnOp_eq_laplacian_add {d : ℕ} (ε_ac : ℝ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hu : ContDiffAt ℝ 2 u x) :
    allenCahnOp ε_ac u x = ε_ac * Δ u x + (3 / 2 : ℝ) * (u x - u x ^ 3) := by
  rw [allenCahnOp_apply]
  have hgrad_diff : DifferentiableAt ℝ (spatialGrad u) x := by
    rw [funext (spatialGrad_eq_gradient u)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.differentiableAt.comp x
      ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hgrad_const : spatialGrad (fun _ : EuclideanSpace ℝ (Fin d) ↦ ε_ac) x = 0 := by
    ext i; simp [spatialGrad_apply]
  rw [spatialDiv_smul (differentiableAt_const ε_ac) hgrad_diff, hgrad_const, inner_zero_left,
    zero_add, spatialDiv_spatialGrad hu]

private lemma memLp_two_allenCahnDomain_of_continuous {E : Type} [NormedAddCommGroup E]
    {g : EuclideanSpace ℝ (Fin 2) → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hfin :
      IsFiniteMeasure (volume.restrict (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr isBounded_allenCahnDomain.measure_lt_top.ne
  obtain ⟨C, hC⟩ :=
    isBounded_allenCahnDomain.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem allenCahnDomain.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

/-- **Dissipative $L^2((-1, 1)^2)$ difference pairing inequality** for `allenCahnOp`: for `0 ≤ ε_ac`
and `C²` functions `u, v` agreeing on `frontier allenCahnDomain`,
`∫ (u - v) (allenCahnOp ε_ac u - allenCahnOp ε_ac v) ≤ (3 / 2 - ε_ac / 4) * ∫ (u - v)^2`. -/
theorem setIntegral_sub_mul_allenCahnOp_sub_le {ε_ac : ℝ} (hε : 0 ≤ ε_ac)
    {u v : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hbc : ∀ x ∈ frontier (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))), u x = v x) :
    ∫ x in allenCahnDomain, (u x - v x) * (allenCahnOp ε_ac u x - allenCahnOp ε_ac v x) ≤
      (3 / 2 - ε_ac / 4) * ∫ x in allenCahnDomain, (u x - v x) ^ 2 := by
  let A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ ε_ac • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  have hgrad_cont : ∀ {w : EuclideanSpace ℝ (Fin 2) → ℝ}, ContDiff ℝ 2 w →
      ContDiff ℝ 1 (spatialGrad w) := fun {w} hw ↦ by
    rw [funext (spatialGrad_eq_gradient w)]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp
      (hw.fderiv_right (m := 1) (by norm_num))
  have hdiv_cont : ∀ {g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      ContDiff ℝ 1 g → Continuous (spatialDiv g) := fun {g} hg ↦ by
    rw [funext (spatialDiv_def g)]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg).partialDeriv
        (m := 0) (by norm_num) i).continuous
  have hslab : ∀ x ∈ (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))),
      x 0 ∈ Icc (-1 : ℝ) 1 := fun x hx ↦ by
    have hx0 := (mem_openBox_iff _ _ x).mp hx 0; exact ⟨hx0.1.le, hx0.2.le⟩
  have hpoinc : ∫ x in allenCahnDomain, (u x - v x) ^ 2 ≤
      4 * ∫ x in allenCahnDomain, ‖spatialGrad (fun y ↦ u y - v y) x‖ ^ 2 := by
    have hp := setIntegral_sq_le_mul_setIntegral_norm_spatialGrad_sq_of_subset_slab
      isBounded_allenCahnDomain hslab (hu.sub hv).continuous.continuousOn
      (fun x hx ↦ sub_eq_zero.mpr (hbc x hx)) ((hu.sub hv).of_le one_le_two).contDiffOn
      (memLp_two_allenCahnDomain_of_continuous (hgrad_cont (hu.sub hv)).continuous)
    have h4 : (1 - (-1) : ℝ) ^ 2 = 4 := by norm_num
    rwa [h4] at hp
  have hdiv0 : spatialDiv (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = 0 := by
    ext x; simp [spatialDiv_apply]
  have hAu : ContDiff ℝ 1 (fun y ↦ A y (spatialGrad u y)) :=
    (contDiff_const (c := ε_ac)).smul (hgrad_cont hu)
  have hAv : ContDiff ℝ 1 (fun y ↦ A y (spatialGrad v y)) :=
    (contDiff_const (c := ε_ac)).smul (hgrad_cont hv)
  have hmain := setIntegral_sub_mul_semilinearParabolicOp_sub_le_of_continuousOn
    (Ω := allenCahnDomain) (A := A) (b := 0) (f := fun _ ↦ allenCahnReaction)
    (lam := ε_ac) (B := 0) (C_p := 4) (L_f := 3 / 2)
    isBounded_allenCahnDomain hε (by norm_num) (fun _ _ ξ ↦ by simp [A, real_inner_smul_right])
    contDiffOn_const MemLp.zero (by rw [hdiv0]; exact MemLp.zero) (fun _ _ ↦ by simp [hdiv0])
    hu.continuous.continuousOn hv.continuous.continuousOn hbc
    (hu.of_le one_le_two).contDiffOn (hv.of_le one_le_two).contDiffOn
    (memLp_two_allenCahnDomain_of_continuous (hgrad_cont hu).continuous)
    (memLp_two_allenCahnDomain_of_continuous (hgrad_cont hv).continuous)
    hAu.contDiffOn hAv.contDiffOn
    (memLp_two_allenCahnDomain_of_continuous hAu.continuous)
    (memLp_two_allenCahnDomain_of_continuous hAv.continuous)
    (memLp_two_allenCahnDomain_of_continuous (hdiv_cont hAu))
    (memLp_two_allenCahnDomain_of_continuous (hdiv_cont hAv))
    hpoinc (contDiff_allenCahnReaction.continuous.comp continuous_snd).continuousOn
    (fun _ _ ↦ allenCahnReaction_oneSided_mono)
  simpa only [allenCahnOp_def, zero_div, add_zero] using hmain

/-- Chebyshev tensor-product initial profile
`(1 - x_0^2)(1 - x_1^2) ∑_{k=1}^m c_k T_{i_k}(x_0) T_{j_k}(x_1)`. -/
def allenCahnChebyshevInit {m : ℕ} (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  allenCahnBdryFactor x * ∑ k : Fin m,
    c k * (Polynomial.Chebyshev.T ℝ (i_idx k : ℤ)).eval (x 0) *
      (Polynomial.Chebyshev.T ℝ (j_idx k : ℤ)).eval (x 1)

theorem allenCahnChebyshevInit_def {m : ℕ} (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7) :
    allenCahnChebyshevInit c i_idx j_idx = fun x ↦ allenCahnBdryFactor x * ∑ k : Fin m,
      c k * (Polynomial.Chebyshev.T ℝ (i_idx k : ℤ)).eval (x 0) *
        (Polynomial.Chebyshev.T ℝ (j_idx k : ℤ)).eval (x 1) := rfl

@[simp, grind =] theorem allenCahnChebyshevInit_apply {m : ℕ} (c : Fin m → ℝ)
    (i_idx j_idx : Fin m → Fin 7) (x : EuclideanSpace ℝ (Fin 2)) :
    allenCahnChebyshevInit c i_idx j_idx x = allenCahnBdryFactor x * ∑ k : Fin m,
      c k * (Polynomial.Chebyshev.T ℝ (i_idx k : ℤ)).eval (x 0) *
        (Polynomial.Chebyshev.T ℝ (j_idx k : ℤ)).eval (x 1) := rfl

/-- The 2D Allen–Cahn Chebyshev initial-condition class `𝒢_AC` (`m ≤ 36`, `i_k, j_k ∈ {0, ..., 6}`,
`|c_k| ≤ 1`). -/
def allenCahnInitialClass : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {g | ∃ m : ℕ, m ≤ 36 ∧ ∃ (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7),
    (∀ k : Fin m, |c k| ≤ 1) ∧ g = allenCahnChebyshevInit c i_idx j_idx}

theorem allenCahnInitialClass_def : allenCahnInitialClass =
    {g | ∃ m : ℕ, m ≤ 36 ∧ ∃ (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7),
      (∀ k : Fin m, |c k| ≤ 1) ∧ g = allenCahnChebyshevInit c i_idx j_idx} := rfl

@[simp, grind =] theorem mem_allenCahnInitialClass_iff {g : EuclideanSpace ℝ (Fin 2) → ℝ} :
    g ∈ allenCahnInitialClass ↔
      ∃ m : ℕ, m ≤ 36 ∧ ∃ (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7),
        (∀ k : Fin m, |c k| ≤ 1) ∧ g = allenCahnChebyshevInit c i_idx j_idx := Iff.rfl

private lemma contDiff_eval_coord (p : Polynomial ℝ) (i : Fin 2) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 2) ↦ p.eval (x i)) := by
  induction p using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f + g).eval (x i)) =
      fun x ↦ f.eval (x i) + g.eval (x i) from funext fun _ ↦ Polynomial.eval_add]
    exact hf.add hg
  | monomial n a =>
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (Polynomial.monomial n a).eval (x i)) =
      fun x ↦ a * (x i) ^ n from funext fun _ ↦ Polynomial.eval_monomial]
    exact contDiff_const.mul (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff (n := ⊤)).pow n)

/-- Every `allenCahnChebyshevInit c i_idx j_idx` is globally real-analytic (`ContDiff ℝ ⊤`). -/
theorem contDiff_allenCahnChebyshevInit {m : ℕ} (c : Fin m → ℝ) (i_idx j_idx : Fin m → Fin 7) :
    ContDiff ℝ ⊤ (allenCahnChebyshevInit c i_idx j_idx) := by
  rw [allenCahnChebyshevInit_def]
  exact contDiff_allenCahnBdryFactor.mul <| ContDiff.sum fun _ _ ↦
    (contDiff_const.mul (contDiff_eval_coord _ 0)).mul (contDiff_eval_coord _ 1)

/-- Every `g ∈ allenCahnInitialClass` is globally `ContDiff ℝ ⊤`. -/
theorem contDiff_of_mem_allenCahnInitialClass {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : g ∈ allenCahnInitialClass) : ContDiff ℝ ⊤ g := by
  obtain ⟨_, _, c, i_idx, j_idx, _, rfl⟩ := hg
  exact contDiff_allenCahnChebyshevInit c i_idx j_idx

/-- Every `g ∈ allenCahnInitialClass` vanishes identically on `frontier allenCahnDomain`. -/
theorem eq_zero_on_frontier_of_mem_allenCahnInitialClass {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : g ∈ allenCahnInitialClass) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2)))) : g x = 0 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hg
  rw [allenCahnChebyshevInit_apply, allenCahnBdryFactor_eq_zero_on_frontier hx, zero_mul]

/-- Non-vacuity and non-tautology witness for `allenCahnInitialClass`. -/
theorem exists_mem_allenCahnInitialClass_and_not :
    ∃ g_pos g_neg : EuclideanSpace ℝ (Fin 2) → ℝ,
      (∃ x ∈ allenCahnDomain, g_pos x ≠ 0) ∧
      g_pos ∈ allenCahnInitialClass ∧ g_neg ∉ allenCahnInitialClass := by
  refine ⟨allenCahnBdryFactor, fun _ ↦ 1, ⟨0, ?_, ?_⟩, ?_, ?_⟩
  · rw [allenCahnDomain_def, mem_openBox_iff]; intro _; norm_num
  · simp [allenCahnBdryFactor_apply]
  · refine ⟨1, by norm_num, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ by norm_num, ?_⟩
    ext x; simp [allenCahnChebyshevInit_apply, Polynomial.Chebyshev.T_zero]
  · intro hbad
    have hx_fr : ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (-1 : ℝ)) ∈
        frontier (allenCahnDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [allenCahnDomain_def]
      exact left_endpoint_mem_frontier_openBox (d := 2) (fun _ ↦ by norm_num)
    exact one_ne_zero (eq_zero_on_frontier_of_mem_allenCahnInitialClass hbad hx_fr)
end AllenCahnBenchmark

end Papers.arxiv_2302_00045

end
