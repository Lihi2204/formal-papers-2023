module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v3),
   https://arxiv.org/abs/2310.19809v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19809.Conv2D
public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Mathlib.Data.Nat.Log

/-!
# Multi-Channel Multigrid Convolutional Operators and Complexity (`arXiv:2310.19809v3`)

This module formalizes the multi-channel convolutional V-cycle and Backslash-cycle multigrid
operators, their exact linearity and residual-shift identities, and logarithmic parameter /
linear-in-pixels FLOP bounds for Juncai He, Xinliang Liu, and Jinchao Xu,
*MgNO: Efficient Parameterization of Linear Operators via Multigrid* (`arXiv:2310.19809v3`),
under standard Lean axioms.

## Main declarations

- **Multi-channel convolutional smoothing**:
  `Papers.arxiv_2310_19809.mgSmoothStep`, `Papers.arxiv_2310_19809.mgSmoothIter`,
  `Papers.arxiv_2310_19809.mgSmoothErrorIter`,
  `Papers.arxiv_2310_19809.mgSmoothIter_eq_add_zero_init`,
  `Papers.arxiv_2310_19809.sub_mgSmoothIter_eq_errorIter`.
- **Multi-channel V-cycle and Backslash-cycle hierarchy**:
  `Papers.arxiv_2310_19809.MgCycleLevels`, `Papers.arxiv_2310_19809.MgCycleLevels.eval`,
  `Papers.arxiv_2310_19809.MgCycleLevels.evalZeroInit`,
  `Papers.arxiv_2310_19809.MgCycleLevels.toLinearMap`,
  `Papers.arxiv_2310_19809.MgCycleLevels.eval_eq_add_evalZeroInit`,
  `Papers.arxiv_2310_19809.MgCycleLevels.iterSolve`, `Papers.arxiv_2310_19809.MgOperatorW`.
- **Parameter and FLOP complexity bounds**:
  `Papers.arxiv_2310_19809.MgCycleLevels.paramCount`,
  `Papers.arxiv_2310_19809.MgCycleLevels.flopCount`,
  `Papers.arxiv_2310_19809.MgCycleLevels.paramCount_le_log_two`,
  `Papers.arxiv_2310_19809.MgCycleLevels.flopCount_le_sq`,
  `Papers.arxiv_2310_19809.isGeometricCoarsening_gridSq`,
  `Papers.arxiv_2310_19809.dirichletPoissonTwoLevelVCycle`.

## Source correspondence

- `NOwNeuron.tex` (Sections 3.1--3.2) and
  `Appendix_Approx.tex` (Section B `\label{alg:mgnet}`).
-/

public section

namespace Papers.arxiv_2310_19809

/-! ### 1. Multi-Channel Convolutional Smoothing Step and Iteration -/

section Smoothing

private theorem conv2D_neg_grid (bc : BoundaryCond) {h w cout cin : ℕ}
    (K : Kernel2D 3 3 cout cin) (u : Grid2D h w cin) :
    conv2D bc K (-u) = -conv2D bc K u := by
  rw [← conv2DLM_apply, map_neg, conv2DLM_apply]

private theorem conv2D_sub_grid (bc : BoundaryCond) {h w cout cin : ℕ}
    (K : Kernel2D 3 3 cout cin) (u v : Grid2D h w cin) :
    conv2D bc K (u - v) = conv2D bc K u - conv2D bc K v := by
  rw [← conv2DLM_apply, map_sub, conv2DLM_apply, conv2DLM_apply]

private theorem conv2DStride2_zero (bc : BoundaryCond) (pad : ℕ) {kh kw hf wf : ℕ}
    (hc wc : ℕ) {cout cin : ℕ} (K : Kernel2D kh kw cout cin) :
    conv2DStride2 bc pad hc wc K (0 : Grid2D hf wf cin) = 0 := by
  simpa using conv2DStride2_smul bc pad hc wc K 0 (0 : Grid2D hf wf cin)

private theorem convTranspose2DStride2_zero (bc : BoundaryCond) (pad : ℕ) {kh kw : ℕ} (hf wf : ℕ)
    {hc wc cout cin : ℕ} (K : Kernel2D kh kw cout cin) :
    convTranspose2DStride2 bc pad hf wf K (0 : Grid2D hc wc cin) = 0 := by
  simpa using convTranspose2DStride2_smul bc pad hf wf K 0 (0 : Grid2D hc wc cin)

/-- One multi-channel convolutional smoothing step `u ↦ u + B * (f - A * u)` on `Grid2D h w c`. -/
def mgSmoothStep (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (f u : Grid2D h w c) : Grid2D h w c :=
  u + conv2D bc B (f - conv2D bc A u)

theorem mgSmoothStep_def (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (f u : Grid2D h w c) :
    mgSmoothStep bc A B f u = u + conv2D bc B (f - conv2D bc A u) := by rfl

@[simp]
theorem mgSmoothStep_apply (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (f u : Grid2D h w c) (p : Fin h × Fin w) (k : Fin c) :
    mgSmoothStep bc A B f u p k = u p k + conv2D bc B (f - conv2D bc A u) p k := by rfl

/-- Any exact solution `A * u_star = f` is a fixed point of `mgSmoothStep`. -/
theorem mgSmoothStep_fixed_point (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    {f u_star : Grid2D h w c} (hsol : conv2D bc A u_star = f) :
    mgSmoothStep bc A B f u_star = u_star := by
  rw [mgSmoothStep_def, hsol, sub_self, conv2D_zero_grid, add_zero]

/-- Residual-shift decomposition of a single convolutional smoothing step. -/
theorem mgSmoothStep_eq_add_zero_init (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (f u : Grid2D h w c) :
    mgSmoothStep bc A B f u = u + mgSmoothStep bc A B (f - conv2D bc A u) 0 := by
  rw [mgSmoothStep_def, mgSmoothStep_def, conv2D_zero_grid, sub_zero, zero_add]

@[simp]
theorem mgSmoothStep_zero_zero (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c) :
    mgSmoothStep bc A B (0 : Grid2D h w c) 0 = 0 := by
  rw [mgSmoothStep_def, conv2D_zero_grid, sub_zero, conv2D_zero_grid, add_zero]

theorem mgSmoothStep_zero_add (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (u v : Grid2D h w c) :
    mgSmoothStep bc A B 0 (u + v) = mgSmoothStep bc A B 0 u + mgSmoothStep bc A B 0 v := by
  simp only [mgSmoothStep_def, zero_sub, conv2D_add_grid, neg_add, conv2D_neg_grid]; abel

theorem mgSmoothStep_zero_smul (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (a : ℝ) (u : Grid2D h w c) :
    mgSmoothStep bc A B 0 (a • u) = a • mgSmoothStep bc A B 0 u := by
  simp only [mgSmoothStep_def, zero_sub, conv2D_smul_grid, conv2D_neg_grid, smul_neg, smul_add]

/-- Exact error recurrence for one convolutional smoothing step around `u_star`. -/
theorem sub_mgSmoothStep_eq (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (u_star u : Grid2D h w c) :
    u_star - mgSmoothStep bc A B (conv2D bc A u_star) u =
      (u_star - u) - conv2D bc B (conv2D bc A (u_star - u)) := by
  rw [mgSmoothStep_def, ← conv2D_sub_grid]; abel

theorem sub_mgSmoothStep_of_eq (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    {f u_star : Grid2D h w c} (hsol : conv2D bc A u_star = f) (u : Grid2D h w c) :
    u_star - mgSmoothStep bc A B f u =
      (u_star - u) - conv2D bc B (conv2D bc A (u_star - u)) := by
  rw [← hsol]; exact sub_mgSmoothStep_eq bc A B u_star u

/-- Multi-step convolutional smoothing with step-dependent kernels `Bs = [B^{ℓ,1}, …, B^{ℓ,ν}]`. -/
def mgSmoothIter (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) : Grid2D h w c :=
  Bs.foldl (fun u B ↦ mgSmoothStep bc A B f u) u₀

theorem mgSmoothIter_def (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) :
    mgSmoothIter bc A Bs f u₀ = Bs.foldl (fun u B ↦ mgSmoothStep bc A B f u) u₀ := by rfl

@[simp]
theorem mgSmoothIter_nil (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (f u₀ : Grid2D h w c) : mgSmoothIter bc A [] f u₀ = u₀ := by rfl

@[simp]
theorem mgSmoothIter_cons (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) :
    mgSmoothIter bc A (B :: Bs) f u₀ = mgSmoothIter bc A Bs f (mgSmoothStep bc A B f u₀) := by rfl

theorem mgSmoothIter_append (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs₁ Bs₂ : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) :
    mgSmoothIter bc A (Bs₁ ++ Bs₂) f u₀ =
      mgSmoothIter bc A Bs₂ f (mgSmoothIter bc A Bs₁ f u₀) := by
  simp only [mgSmoothIter_def, List.foldl_append]

/-- Any exact solution `A * u_star = f` is preserved by `mgSmoothIter` for every list `Bs`. -/
theorem mgSmoothIter_fixed_point (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) {f u_star : Grid2D h w c} (hsol : conv2D bc A u_star = f) :
    mgSmoothIter bc A Bs f u_star = u_star := by
  induction Bs with
  | nil => rfl
  | cons B Bs ih => rw [mgSmoothIter_cons, mgSmoothStep_fixed_point bc A B hsol, ih]

/-- Residual-shift identity for multi-step smoothing: running `mgSmoothIter` from `u₀` with
right-hand side `f` equals `u₀` plus zero-initialized smoothing on `f - A * u₀`. -/
theorem mgSmoothIter_eq_add_zero_init (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) :
    mgSmoothIter bc A Bs f u₀ = u₀ + mgSmoothIter bc A Bs (f - conv2D bc A u₀) 0 := by
  induction Bs generalizing f u₀ with
  | nil => simp
  | cons B Bs ih =>
    set r₀ : Grid2D h w c := f - conv2D bc A u₀
    set v₁ : Grid2D h w c := mgSmoothStep bc A B r₀ 0
    have hstep : mgSmoothStep bc A B f u₀ = u₀ + v₁ := mgSmoothStep_eq_add_zero_init bc A B f u₀
    have hres : f - conv2D bc A (u₀ + v₁) = r₀ - conv2D bc A v₁ := by
      dsimp only [r₀]; rw [conv2D_add_grid]; abel
    rw [mgSmoothIter_cons, hstep, ih f (u₀ + v₁), hres, add_assoc, ← ih r₀ v₁, ← mgSmoothIter_cons]

@[simp]
theorem mgSmoothIter_zero_zero (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) : mgSmoothIter bc A Bs (0 : Grid2D h w c) 0 = 0 :=
  mgSmoothIter_fixed_point bc A Bs (conv2D_zero_grid bc A)

theorem mgSmoothIter_zero_add (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (u v : Grid2D h w c) :
    mgSmoothIter bc A Bs 0 (u + v) = mgSmoothIter bc A Bs 0 u + mgSmoothIter bc A Bs 0 v := by
  induction Bs generalizing u v with
  | nil => rfl
  | cons B Bs ih =>
    rw [mgSmoothIter_cons, mgSmoothStep_zero_add, ih, mgSmoothIter_cons, mgSmoothIter_cons]

theorem mgSmoothIter_zero_smul (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (a : ℝ) (u : Grid2D h w c) :
    mgSmoothIter bc A Bs 0 (a • u) = a • mgSmoothIter bc A Bs 0 u := by
  induction Bs generalizing u with
  | nil => rfl
  | cons B Bs ih => rw [mgSmoothIter_cons, mgSmoothStep_zero_smul, ih, mgSmoothIter_cons]

/-- Homogeneous zero-RHS multi-step smoother packaged as an `ℝ`-linear map on `Grid2D h w c`. -/
def mgSmoothIterZeroLM (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) : Grid2D h w c →ₗ[ℝ] Grid2D h w c where
  toFun := mgSmoothIter bc A Bs 0
  map_add' := mgSmoothIter_zero_add bc A Bs
  map_smul' := mgSmoothIter_zero_smul bc A Bs

@[simp]
theorem mgSmoothIterZeroLM_apply (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (u : Grid2D h w c) :
    mgSmoothIterZeroLM bc A Bs u = mgSmoothIter bc A Bs 0 u := by rfl

theorem mgSmoothIter_init_zero_add (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (f₁ f₂ : Grid2D h w c) :
    mgSmoothIter bc A Bs (f₁ + f₂) 0 =
      mgSmoothIter bc A Bs f₁ 0 + mgSmoothIter bc A Bs f₂ 0 := by
  induction Bs generalizing f₁ f₂ with
  | nil => simp
  | cons B Bs ih =>
    have hstep : mgSmoothStep bc A B (f₁ + f₂) 0 =
        mgSmoothStep bc A B f₁ 0 + mgSmoothStep bc A B f₂ 0 := by
      simp only [mgSmoothStep_def, conv2D_zero_grid, sub_zero, zero_add, conv2D_add_grid]
    rw [mgSmoothIter_cons, hstep, mgSmoothIter_eq_add_zero_init]
    have hres : (f₁ + f₂) - conv2D bc A (mgSmoothStep bc A B f₁ 0 + mgSmoothStep bc A B f₂ 0) =
        (f₁ - conv2D bc A (mgSmoothStep bc A B f₁ 0)) +
          (f₂ - conv2D bc A (mgSmoothStep bc A B f₂ 0)) := by rw [conv2D_add_grid]; abel
    rw [hres, ih]
    simp only [mgSmoothIter_cons, mgSmoothIter_eq_add_zero_init bc A Bs f₁,
      mgSmoothIter_eq_add_zero_init bc A Bs f₂]
    abel

theorem mgSmoothIter_init_zero_smul (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (a : ℝ) (f : Grid2D h w c) :
    mgSmoothIter bc A Bs (a • f) 0 = a • mgSmoothIter bc A Bs f 0 := by
  induction Bs generalizing f with
  | nil => simp
  | cons B Bs ih =>
    have hstep : mgSmoothStep bc A B (a • f) 0 = a • mgSmoothStep bc A B f 0 := by
      simp only [mgSmoothStep_def, conv2D_zero_grid, sub_zero, zero_add, conv2D_smul_grid]
    rw [mgSmoothIter_cons, hstep, mgSmoothIter_eq_add_zero_init]
    have hres : a • f - conv2D bc A (a • mgSmoothStep bc A B f 0) =
        a • (f - conv2D bc A (mgSmoothStep bc A B f 0)) := by rw [conv2D_smul_grid, smul_sub]
    rw [hres, ih, ← smul_add, ← mgSmoothIter_eq_add_zero_init, ← mgSmoothIter_cons]

/-- Homogeneous multi-step error propagation `e ↦ ∏_i (I - B^{ℓ,i} * A) e`. -/
def mgSmoothErrorIter (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (e : Grid2D h w c) : Grid2D h w c :=
  Bs.foldl (fun v B ↦ v - conv2D bc B (conv2D bc A v)) e

theorem mgSmoothErrorIter_def (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (e : Grid2D h w c) :
    mgSmoothErrorIter bc A Bs e = Bs.foldl (fun v B ↦ v - conv2D bc B (conv2D bc A v)) e := by rfl

@[simp]
theorem mgSmoothErrorIter_nil (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (e : Grid2D h w c) : mgSmoothErrorIter bc A [] e = e := by rfl

@[simp]
theorem mgSmoothErrorIter_cons (bc : BoundaryCond) {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (e : Grid2D h w c) :
    mgSmoothErrorIter bc A (B :: Bs) e =
      mgSmoothErrorIter bc A Bs (e - conv2D bc B (conv2D bc A e)) := by rfl

/-- Exact multi-step smoothing error recurrence in product-of-propagators form. -/
theorem sub_mgSmoothIter_eq_errorIter (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (u_star u₀ : Grid2D h w c) :
    u_star - mgSmoothIter bc A Bs (conv2D bc A u_star) u₀ =
      mgSmoothErrorIter bc A Bs (u_star - u₀) := by
  induction Bs generalizing u₀ with
  | nil => rfl
  | cons B Bs ih => rw [mgSmoothIter_cons, ih, sub_mgSmoothStep_eq, mgSmoothErrorIter_cons]

/-- Exact multi-step smoothing error recurrence via zero-initialized residual smoothing. -/
theorem sub_mgSmoothIter_eq (bc : BoundaryCond) {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (u_star u₀ : Grid2D h w c) :
    u_star - mgSmoothIter bc A Bs (conv2D bc A u_star) u₀ =
      (u_star - u₀) - mgSmoothIter bc A Bs (conv2D bc A (u_star - u₀)) 0 := by
  rw [mgSmoothIter_eq_add_zero_init, ← conv2D_sub_grid]; abel

end Smoothing

/-! ### 2. Multi-Channel V-Cycle and Backslash-Cycle Hierarchy -/

section CycleHierarchy

/-- Inductive hierarchy of multi-channel 2D convolutional multigrid levels indexed by current
spatial grid dimensions `h × w` and channel count `c`. Setting `postB = []` at all fine levels
yields a Backslash-cycle; setting `postB.length = preB.length` yields a symmetric V-cycle. -/
inductive MgCycleLevels : ℕ → ℕ → ℕ → Type
  | coarsest {h w c : ℕ} (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
      (preB : List (Kernel2D 3 3 c c)) : MgCycleLevels h w c
  | fine {hf wf cf hc wc cc khR kwR khP kwP : ℕ} (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
      (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
      (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc)
      (coarse : MgCycleLevels hc wc cc) : MgCycleLevels hf wf cf

namespace MgCycleLevels

section Projections

variable {hf wf cf hc wc cc khR kwR khP kwP h w c : ℕ}

/-- Total number of grid levels `J ≥ 1` in a multigrid cycle hierarchy. -/
def numLevels : {h w c : ℕ} → MgCycleLevels h w c → ℕ
  | _, _, _, .coarsest _ _ _ => 1
  | _, _, _, .fine _ _ _ _ _ _ _ _ _ _ coarse => coarse.numLevels + 1

@[simp] theorem numLevels_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).numLevels = 1 := by rfl
@[simp] theorem numLevels_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc)
    (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).numLevels =
      coarse.numLevels + 1 := by rfl
theorem numLevels_pos (M : MgCycleLevels h w c) : 0 < M.numLevels := by cases M <;> simp

/-- Boundary condition of the finest-level operator `A¹`. -/
def topBcA : {h w c : ℕ} → MgCycleLevels h w c → BoundaryCond
  | _, _, _, .coarsest bcA _ _ => bcA
  | _, _, _, .fine bcA _ _ _ _ _ _ _ _ _ _ => bcA
@[simp] theorem topBcA_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).topBcA = bcA := by rfl
@[simp] theorem topBcA_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc)
    (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).topBcA =
      bcA := by rfl

/-- Finest-level `3 × 3` operator kernel `A¹`. -/
def topA : {h w c : ℕ} → MgCycleLevels h w c → Kernel2D 3 3 c c
  | _, _, _, .coarsest _ A _ => A
  | _, _, _, .fine _ _ _ _ _ A _ _ _ _ _ => A
@[simp] theorem topA_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) : (coarsest (h := h) (w := w) bcA A preB).topA = A := by rfl
@[simp] theorem topA_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc)
    (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).topA = A := by
  rfl

/-- Spatial height `h_J` of the coarsest grid in the hierarchy. -/
def coarsestHeight : {h w c : ℕ} → MgCycleLevels h w c → ℕ
  | h, _, _, .coarsest _ _ _ => h
  | _, _, _, .fine _ _ _ _ _ _ _ _ _ _ coarse => coarse.coarsestHeight
@[simp] theorem coarsestHeight_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).coarsestHeight = h := by rfl
@[simp] theorem coarsestHeight_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).coarsestHeight =
      coarse.coarsestHeight := by rfl

/-- Backslash-cycle predicate: all fine levels omit post-smoothing (`postB = []`). -/
def IsBackslashCycle : {h w c : ℕ} → MgCycleLevels h w c → Prop
  | _, _, _, .coarsest _ _ _ => True
  | _, _, _, .fine _ _ _ _ _ _ _ postB _ _ coarse => postB = [] ∧ coarse.IsBackslashCycle
@[simp] theorem isBackslashCycle_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).IsBackslashCycle := by trivial
@[simp] theorem isBackslashCycle_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P
        coarse).IsBackslashCycle ↔
      postB = [] ∧ coarse.IsBackslashCycle := by rfl

/-- Symmetric V-cycle predicate: every fine level performs equal numbers of pre- and
post-smoothing steps (`postB.length = preB.length`). -/
def IsSymmetricVCycle : {h w c : ℕ} → MgCycleLevels h w c → Prop
  | _, _, _, .coarsest _ _ _ => True
  | _, _, _, .fine _ _ _ _ _ _ preB postB _ _ coarse =>
      postB.length = preB.length ∧ coarse.IsSymmetricVCycle
@[simp] theorem isSymmetricVCycle_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).IsSymmetricVCycle := by trivial
@[simp] theorem isSymmetricVCycle_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ)
    (A : Kernel2D 3 3 cf cf) (preB postB : List (Kernel2D 3 3 cf cf))
    (R : Kernel2D khR kwR cc cf) (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P
        coarse).IsSymmetricVCycle ↔
      postB.length = preB.length ∧ coarse.IsSymmetricVCycle := by rfl

/-- Recursive evaluation of one multi-channel V-cycle or Backslash-cycle on right-hand side `f`
with initial iterate `u₀`, initializing coarse corrections at zero (`u^{ℓ+1,0} = 0`). -/
def eval : {h w c : ℕ} → MgCycleLevels h w c → Grid2D h w c → Grid2D h w c → Grid2D h w c
  | _, _, _, .coarsest bcA A preB, f, u₀ => mgSmoothIter bcA A preB f u₀
  | hf, wf, _, .fine (hc := hc) (wc := wc) bcA bcR bcP padR padP A preB postB R P coarse, f, u₀ =>
      let uPre := mgSmoothIter bcA A preB f u₀
      let fCoarse := conv2DStride2 bcR padR hc wc R (f - conv2D bcA A uPre)
      let uCoarse := coarse.eval fCoarse 0
      mgSmoothIter bcA A postB f (uPre + convTranspose2DStride2 bcP padP hf wf P uCoarse)
@[simp] theorem eval_coarsest (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) (f u₀ : Grid2D h w c) :
    (coarsest bcA A preB).eval f u₀ = mgSmoothIter bcA A preB f u₀ := by rfl
@[simp] theorem eval_fine (bcA bcR bcP : BoundaryCond) (padR padP : ℕ) (A : Kernel2D 3 3 cf cf)
    (preB postB : List (Kernel2D 3 3 cf cf)) (R : Kernel2D khR kwR cc cf)
    (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) (f u₀ : Grid2D hf wf cf) :
    (fine bcA bcR bcP padR padP A preB postB R P coarse).eval f u₀ =
      let uPre := mgSmoothIter bcA A preB f u₀
      let fCoarse := conv2DStride2 bcR padR hc wc R (f - conv2D bcA A uPre)
      let uCoarse := coarse.eval fCoarse 0
      mgSmoothIter bcA A postB f (uPre + convTranspose2DStride2 bcP padP hf wf P uCoarse) := by rfl
end Projections

/-- Zero-initialized multigrid operator `f ↦ M.eval f 0`. -/
def evalZeroInit {h w c : ℕ} (M : MgCycleLevels h w c) (f : Grid2D h w c) : Grid2D h w c :=
  M.eval f 0

theorem evalZeroInit_def {h w c : ℕ} (M : MgCycleLevels h w c) (f : Grid2D h w c) :
    M.evalZeroInit f = M.eval f 0 := by rfl

@[simp]
theorem evalZeroInit_apply {h w c : ℕ} (M : MgCycleLevels h w c) (f : Grid2D h w c)
    (p : Fin h × Fin w) (k : Fin c) : M.evalZeroInit f p k = M.eval f 0 p k := by rfl

@[simp]
theorem evalZeroInit_zero {h w c : ℕ} (M : MgCycleLevels h w c) :
    M.evalZeroInit (0 : Grid2D h w c) = 0 := by
  induction M with
  | coarsest bcA A preB => rw [evalZeroInit_def, eval_coarsest, mgSmoothIter_zero_zero]
  | fine bcA bcR bcP padR padP A preB postB R P coarse ih =>
    rw [evalZeroInit_def, eval_fine]; dsimp only
    rw [mgSmoothIter_zero_zero, conv2D_zero_grid, sub_self, conv2DStride2_zero,
      ← evalZeroInit_def, ih, convTranspose2DStride2_zero, add_zero, mgSmoothIter_zero_zero]

theorem evalZeroInit_add {h w c : ℕ} (M : MgCycleLevels h w c) (f₁ f₂ : Grid2D h w c) :
    M.evalZeroInit (f₁ + f₂) = M.evalZeroInit f₁ + M.evalZeroInit f₂ := by
  induction M with
  | coarsest bcA A preB =>
    rw [evalZeroInit_def, evalZeroInit_def, evalZeroInit_def, eval_coarsest, eval_coarsest,
      eval_coarsest, mgSmoothIter_init_zero_add]
  | @fine hf wf cf hc wc cc khR kwR khP kwP bcA bcR bcP padR padP A preB postB R P coarse ih =>
    simp only [evalZeroInit_def, eval_fine]
    set uPre₁ := mgSmoothIter bcA A preB f₁ 0
    set uPre₂ := mgSmoothIter bcA A preB f₂ 0
    have huPre : mgSmoothIter bcA A preB (f₁ + f₂) 0 = uPre₁ + uPre₂ :=
      mgSmoothIter_init_zero_add bcA A preB f₁ f₂
    have hresPre : (f₁ + f₂) - conv2D bcA A (uPre₁ + uPre₂) =
        (f₁ - conv2D bcA A uPre₁) + (f₂ - conv2D bcA A uPre₂) := by rw [conv2D_add_grid]; abel
    set fC₁ := conv2DStride2 bcR padR hc wc R (f₁ - conv2D bcA A uPre₁)
    set fC₂ := conv2DStride2 bcR padR hc wc R (f₂ - conv2D bcA A uPre₂)
    have hfC : conv2DStride2 bcR padR hc wc R ((f₁ + f₂) - conv2D bcA A (uPre₁ + uPre₂)) =
        fC₁ + fC₂ := by rw [hresPre, conv2DStride2_add]
    have huC : coarse.eval (fC₁ + fC₂) 0 = coarse.eval fC₁ 0 + coarse.eval fC₂ 0 := by
      simpa only [evalZeroInit_def] using ih fC₁ fC₂
    set uProl₁ := uPre₁ + convTranspose2DStride2 bcP padP hf wf P (coarse.eval fC₁ 0)
    set uProl₂ := uPre₂ + convTranspose2DStride2 bcP padP hf wf P (coarse.eval fC₂ 0)
    have huProl : (uPre₁ + uPre₂) +
        convTranspose2DStride2 bcP padP hf wf P (coarse.eval fC₁ 0 + coarse.eval fC₂ 0) =
        uProl₁ + uProl₂ := by dsimp only [uProl₁, uProl₂]; rw [convTranspose2DStride2_add]; abel
    rw [huPre, hfC, huC, huProl, mgSmoothIter_eq_add_zero_init]
    have hresProl : (f₁ + f₂) - conv2D bcA A (uProl₁ + uProl₂) =
        (f₁ - conv2D bcA A uProl₁) + (f₂ - conv2D bcA A uProl₂) := by rw [conv2D_add_grid]; abel
    rw [hresProl, mgSmoothIter_init_zero_add,
      mgSmoothIter_eq_add_zero_init bcA A postB f₁ uProl₁,
      mgSmoothIter_eq_add_zero_init bcA A postB f₂ uProl₂]
    abel

theorem evalZeroInit_smul {h w c : ℕ} (M : MgCycleLevels h w c) (a : ℝ) (f : Grid2D h w c) :
    M.evalZeroInit (a • f) = a • M.evalZeroInit f := by
  induction M with
  | coarsest bcA A preB =>
    rw [evalZeroInit_def, evalZeroInit_def, eval_coarsest, eval_coarsest,
      mgSmoothIter_init_zero_smul]
  | @fine hf wf cf hc wc cc khR kwR khP kwP bcA bcR bcP padR padP A preB postB R P coarse ih =>
    simp only [evalZeroInit_def, eval_fine]
    set uPre := mgSmoothIter bcA A preB f 0
    have huPre : mgSmoothIter bcA A preB (a • f) 0 = a • uPre :=
      mgSmoothIter_init_zero_smul bcA A preB a f
    have hresPre : a • f - conv2D bcA A (a • uPre) = a • (f - conv2D bcA A uPre) := by
      rw [conv2D_smul_grid, smul_sub]
    set fC := conv2DStride2 bcR padR hc wc R (f - conv2D bcA A uPre)
    have hfC : conv2DStride2 bcR padR hc wc R (a • f - conv2D bcA A (a • uPre)) = a • fC := by
      rw [hresPre, conv2DStride2_smul]
    have huC : coarse.eval (a • fC) 0 = a • coarse.eval fC 0 := by
      simpa only [evalZeroInit_def] using ih fC
    set uProl := uPre + convTranspose2DStride2 bcP padP hf wf P (coarse.eval fC 0)
    have huProl : a • uPre + convTranspose2DStride2 bcP padP hf wf P (a • coarse.eval fC 0) =
        a • uProl := by dsimp only [uProl]; rw [convTranspose2DStride2_smul, smul_add]
    rw [huPre, hfC, huC, huProl, mgSmoothIter_eq_add_zero_init]
    have hresProl : a • f - conv2D bcA A (a • uProl) = a • (f - conv2D bcA A uProl) := by
      rw [conv2D_smul_grid, smul_sub]
    rw [hresProl, mgSmoothIter_init_zero_smul, ← smul_add,
      ← mgSmoothIter_eq_add_zero_init bcA A postB f uProl]

/-- Exact `ℝ`-linearity of the zero-initialized multi-channel multigrid cycle operator
`W_{Mg} : Grid2D h w c →ₗ[ℝ] Grid2D h w c`. -/
def toLinearMap {h w c : ℕ} (M : MgCycleLevels h w c) : Grid2D h w c →ₗ[ℝ] Grid2D h w c where
  toFun := M.evalZeroInit
  map_add' := M.evalZeroInit_add
  map_smul' := M.evalZeroInit_smul

theorem toLinearMap_apply {h w c : ℕ} (M : MgCycleLevels h w c) (f : Grid2D h w c) :
    M.toLinearMap f = M.evalZeroInit f := by rfl

theorem evalZeroInit_neg {h w c : ℕ} (M : MgCycleLevels h w c) (f : Grid2D h w c) :
    M.evalZeroInit (-f) = -M.evalZeroInit f := by
  rw [← toLinearMap_apply, map_neg, toLinearMap_apply]

theorem evalZeroInit_sub {h w c : ℕ} (M : MgCycleLevels h w c) (f₁ f₂ : Grid2D h w c) :
    M.evalZeroInit (f₁ - f₂) = M.evalZeroInit f₁ - M.evalZeroInit f₂ := by
  rw [← toLinearMap_apply, map_sub, toLinearMap_apply, toLinearMap_apply]

/-- Exact residual-shift identity for every multi-channel V-cycle or Backslash-cycle:
evaluating `M` from any initial guess `u₀` equals `u₀` plus zero-initialized evaluation on the
finest-level residual `f - A¹ * u₀`. -/
theorem eval_eq_add_evalZeroInit {h w c : ℕ} (M : MgCycleLevels h w c) (f u₀ : Grid2D h w c) :
    M.eval f u₀ = u₀ + M.evalZeroInit (f - conv2D M.topBcA M.topA u₀) := by
  match M with
  | .coarsest bcA A preB =>
    rw [eval_coarsest, evalZeroInit_def, eval_coarsest, topBcA_coarsest, topA_coarsest,
      mgSmoothIter_eq_add_zero_init]
  | .fine (hc := hc) (wc := wc) (cc := cc) bcA bcR bcP padR padP A preB postB R P coarse =>
    simp only [eval_fine, evalZeroInit_def, topBcA_fine, topA_fine]
    set r₀ : Grid2D h w c := f - conv2D bcA A u₀
    set uPre₀ : Grid2D h w c := mgSmoothIter bcA A preB r₀ 0
    have huPre : mgSmoothIter bcA A preB f u₀ = u₀ + uPre₀ :=
      mgSmoothIter_eq_add_zero_init bcA A preB f u₀
    have hresPre : f - conv2D bcA A (u₀ + uPre₀) = r₀ - conv2D bcA A uPre₀ := by
      dsimp only [r₀]; rw [conv2D_add_grid]; abel
    set fC : Grid2D hc wc cc := conv2DStride2 bcR padR hc wc R (r₀ - conv2D bcA A uPre₀)
    set uProl₀ : Grid2D h w c := uPre₀ + convTranspose2DStride2 bcP padP h w P (coarse.eval fC 0)
    have huProl : (u₀ + uPre₀) + convTranspose2DStride2 bcP padP h w P (coarse.eval fC 0) =
        u₀ + uProl₀ := by dsimp only [uProl₀]; abel
    have hresProl : f - conv2D bcA A (u₀ + uProl₀) = r₀ - conv2D bcA A uProl₀ := by
      dsimp only [r₀]; rw [conv2D_add_grid]; abel
    rw [huPre, hresPre, huProl, mgSmoothIter_eq_add_zero_init bcA A postB f (u₀ + uProl₀),
      hresProl, add_assoc, ← mgSmoothIter_eq_add_zero_init bcA A postB r₀ uProl₀]

theorem eval_zero_left {h w c : ℕ} (M : MgCycleLevels h w c) (u₀ : Grid2D h w c) :
    M.eval 0 u₀ = u₀ - M.evalZeroInit (conv2D M.topBcA M.topA u₀) := by
  rw [M.eval_eq_add_evalZeroInit, zero_sub, M.evalZeroInit_neg, ← sub_eq_add_neg]

/-- Affine decomposition `M.eval f u₀ = M.eval f 0 + M.eval 0 u₀` separating the right-hand side
response from the initial-guess propagation. -/
theorem eval_eq_eval_zero_add_eval_zero_left {h w c : ℕ} (M : MgCycleLevels h w c)
    (f u₀ : Grid2D h w c) : M.eval f u₀ = M.eval f 0 + M.eval 0 u₀ := by
  rw [M.eval_eq_add_evalZeroInit, M.evalZeroInit_sub, ← M.evalZeroInit_def, M.eval_zero_left]; abel

/-- Any solution `A¹ * u_star = f` of the finest-grid equation is an exact fixed point of
`M.eval f`. -/
theorem eval_fixed_point {h w c : ℕ} (M : MgCycleLevels h w c) {f u_star : Grid2D h w c}
    (hsol : conv2D M.topBcA M.topA u_star = f) : M.eval f u_star = u_star := by
  rw [M.eval_eq_add_evalZeroInit, hsol, sub_self, M.evalZeroInit_zero, add_zero]

/-- Linear error propagation operator `e ↦ e - W_{Mg}(A¹ * e)` of one multigrid cycle. -/
noncomputable def errorOp {h w c : ℕ} (M : MgCycleLevels h w c) :
    Grid2D h w c →ₗ[ℝ] Grid2D h w c :=
  LinearMap.id - M.toLinearMap.comp (conv2DLM M.topBcA M.topA)

theorem errorOp_apply {h w c : ℕ} (M : MgCycleLevels h w c) (e : Grid2D h w c) :
    M.errorOp e = e - M.evalZeroInit (conv2D M.topBcA M.topA e) := by
  change e - M.toLinearMap (conv2DLM M.topBcA M.topA e) = _
  rw [conv2DLM_apply, toLinearMap_apply]

/-- Single-cycle error recurrence `u_star - M.eval f u₀ = M.errorOp (u_star - u₀)` whenever
`A¹ * u_star = f`. -/
theorem sub_eval_eq_errorOp {h w c : ℕ} (M : MgCycleLevels h w c)
    {f u_star : Grid2D h w c} (hsol : conv2D M.topBcA M.topA u_star = f) (u₀ : Grid2D h w c) :
    u_star - M.eval f u₀ = M.errorOp (u_star - u₀) := by
  rw [M.eval_eq_add_evalZeroInit, ← hsol, ← conv2D_sub_grid, M.errorOp_apply]; abel

/-- Iterative multigrid solver sequence `u^{(0)} = u₀`, `u^{(l+1)} = M.eval f u^{(l)}`. -/
def iterSolve {h w c : ℕ} (M : MgCycleLevels h w c) (f u₀ : Grid2D h w c) : ℕ → Grid2D h w c
  | 0 => u₀
  | l + 1 => M.eval f (M.iterSolve f u₀ l)

@[simp] theorem iterSolve_zero {h w c : ℕ} (M : MgCycleLevels h w c) (f u₀ : Grid2D h w c) :
    M.iterSolve f u₀ 0 = u₀ := by rfl

@[simp] theorem iterSolve_succ {h w c : ℕ} (M : MgCycleLevels h w c) (f u₀ : Grid2D h w c)
    (l : ℕ) : M.iterSolve f u₀ (l + 1) = M.eval f (M.iterSolve f u₀ l) := by rfl

/-- Exact `l`-cycle error power law `u_star - u^{(l)} = (M.errorOp ^ l) (u_star - u₀)` whenever
`A¹ * u_star = f`. -/
theorem sub_iterSolve_eq_errorOp_pow {h w c : ℕ} (M : MgCycleLevels h w c)
    {f u_star : Grid2D h w c} (hsol : conv2D M.topBcA M.topA u_star = f)
    (u₀ : Grid2D h w c) (l : ℕ) :
    u_star - M.iterSolve f u₀ l = (M.errorOp ^ l) (u_star - u₀) := by
  induction l with
  | zero => simp
  | succ k ih => rw [iterSolve_succ, M.sub_eval_eq_errorOp hsol, ih, pow_succ', mul_apply_eq_comp]

end MgCycleLevels

/-- Multi-channel linear multigrid operator mapping `Grid2D h w cin` to `Grid2D h w cout`,
supporting direct same-channel cycles (`f¹ = f`), input-lifting initialization (`f¹ = K⁰ * f`),
and combined input-lifting plus output channel projection. -/
inductive MgOperatorW (h w : ℕ) : ℕ → ℕ → Type
  | direct {c : ℕ} (cycle : MgCycleLevels h w c) : MgOperatorW h w c c
  | withInit {cin cout : ℕ} (bcInit : BoundaryCond) (initK : Kernel2D 3 3 cout cin)
      (cycle : MgCycleLevels h w cout) : MgOperatorW h w cin cout
  | withInitProj {cin cmg cout : ℕ} (bcInit : BoundaryCond) (initK : Kernel2D 3 3 cmg cin)
      (cycle : MgCycleLevels h w cmg) (bcOut : BoundaryCond)
      (outK : Kernel2D 3 3 cout cmg) : MgOperatorW h w cin cout

namespace MgOperatorW

/-- Zero-initialized evaluation of a multi-channel `MgOperatorW` on `f : Grid2D h w cin`. -/
def eval {h w cin cout : ℕ} : MgOperatorW h w cin cout → Grid2D h w cin → Grid2D h w cout
  | .direct cycle, f => cycle.evalZeroInit f
  | .withInit bcInit initK cycle, f => cycle.evalZeroInit (conv2D bcInit initK f)
  | .withInitProj bcInit initK cycle bcOut outK, f =>
      conv2D bcOut outK (cycle.evalZeroInit (conv2D bcInit initK f))

@[simp] theorem eval_direct {h w c : ℕ} (cycle : MgCycleLevels h w c) (f : Grid2D h w c) :
    (direct cycle).eval f = cycle.evalZeroInit f := by rfl

@[simp] theorem eval_withInit {h w cin cout : ℕ} (bcInit : BoundaryCond)
    (initK : Kernel2D 3 3 cout cin) (cycle : MgCycleLevels h w cout) (f : Grid2D h w cin) :
    (withInit bcInit initK cycle).eval f = cycle.evalZeroInit (conv2D bcInit initK f) := by rfl

@[simp] theorem eval_withInitProj {h w cin cmg cout : ℕ} (bcInit : BoundaryCond)
    (initK : Kernel2D 3 3 cmg cin) (cycle : MgCycleLevels h w cmg) (bcOut : BoundaryCond)
    (outK : Kernel2D 3 3 cout cmg) (f : Grid2D h w cin) :
    (withInitProj bcInit initK cycle bcOut outK).eval f =
      conv2D bcOut outK (cycle.evalZeroInit (conv2D bcInit initK f)) := by rfl

@[simp] theorem eval_zero {h w cin cout : ℕ} (W : MgOperatorW h w cin cout) :
    W.eval (0 : Grid2D h w cin) = 0 := by cases W <;> simp [conv2D_zero_grid]

theorem eval_add {h w cin cout : ℕ} (W : MgOperatorW h w cin cout) (f₁ f₂ : Grid2D h w cin) :
    W.eval (f₁ + f₂) = W.eval f₁ + W.eval f₂ := by
  cases W <;> simp [conv2D_add_grid, MgCycleLevels.evalZeroInit_add]

theorem eval_smul {h w cin cout : ℕ} (W : MgOperatorW h w cin cout) (a : ℝ)
    (f : Grid2D h w cin) : W.eval (a • f) = a • W.eval f := by
  cases W <;> simp [conv2D_smul_grid, MgCycleLevels.evalZeroInit_smul]

/-- Packaging `MgOperatorW` as an `ℝ`-linear map `Grid2D h w cin →ₗ[ℝ] Grid2D h w cout`. -/
def toLinearMap {h w cin cout : ℕ} (W : MgOperatorW h w cin cout) :
    Grid2D h w cin →ₗ[ℝ] Grid2D h w cout where
  toFun := W.eval
  map_add' := W.eval_add
  map_smul' := W.eval_smul

theorem toLinearMap_apply {h w cin cout : ℕ} (W : MgOperatorW h w cin cout)
    (f : Grid2D h w cin) : W.toLinearMap f = W.eval f := by rfl

end MgOperatorW

end CycleHierarchy

/-! ### 3. Parameter Count `O(log d · n²)` and FLOP Complexity `O(d² · n²)` -/

section Complexity

namespace MgCycleLevels

/-- Total number of learnable kernel parameters across all `A`, `B`, `R`, and `P` convolutions in
a multi-channel cycle hierarchy. -/
def paramCount : {h w c : ℕ} → MgCycleLevels h w c → ℕ
  | _, _, c, .coarsest _ _ preB => (1 + preB.length) * (9 * c * c)
  | _, _, cf, .fine (cc := cc) (khR := khR) (kwR := kwR) (khP := khP) (kwP := kwP)
      _ _ _ _ _ _ preB postB _ _ coarse =>
      (1 + preB.length + postB.length) * (9 * cf * cf) +
        khR * kwR * cc * cf + khP * kwP * cf * cc + coarse.paramCount

@[simp] theorem paramCount_coarsest {h w c : ℕ} (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).paramCount = (1 + preB.length) * (9 * c * c) := by rfl
@[simp] theorem paramCount_fine {hf wf cf hc wc cc khR kwR khP kwP : ℕ}
    (bcA bcR bcP : BoundaryCond) (padR padP : ℕ) (A : Kernel2D 3 3 cf cf)
    (preB postB : List (Kernel2D 3 3 cf cf)) (R : Kernel2D khR kwR cc cf)
    (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).paramCount =
      (1 + preB.length + postB.length) * (9 * cf * cf) +
        khR * kwR * cc * cf + khP * kwP * cf * cc + coarse.paramCount := by rfl

/-- Bridge connecting `paramCount` at a `c`-channel coarsest level to `kernel2DParams 3 3 c c`. -/
theorem paramCount_coarsest_eq_kernel2DParams {h w c : ℕ} (bcA : BoundaryCond)
    (A : Kernel2D 3 3 c c) (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).paramCount =
      (1 + preB.length) * kernel2DParams 3 3 c c := by
  rw [paramCount_coarsest, kernel2DParams_three]; ring

/-- Multiply-add operation count of one evaluation of `MgCycleLevels` across all pre-smoothers,
restriction residual, stride-2 restriction, coarse cycle, transposed-stride-2 prolongation, and
post-smoothers. -/
def flopCount : {h w c : ℕ} → MgCycleLevels h w c → ℕ
  | h, w, c, .coarsest _ _ preB => 2 * preB.length * (9 * h * w * c * c)
  | hf, wf, cf, .fine (hc := hc) (wc := wc) (cc := cc) (khR := khR) (kwR := kwR)
      (khP := khP) (kwP := kwP) _ _ _ _ _ _ preB postB _ _ coarse =>
      (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
        khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc + coarse.flopCount
@[simp] theorem flopCount_coarsest {h w c : ℕ} (bcA : BoundaryCond) (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).flopCount =
      2 * preB.length * (9 * h * w * c * c) := by rfl
@[simp] theorem flopCount_fine {hf wf cf hc wc cc khR kwR khP kwP : ℕ}
    (bcA bcR bcP : BoundaryCond) (padR padP : ℕ) (A : Kernel2D 3 3 cf cf)
    (preB postB : List (Kernel2D 3 3 cf cf)) (R : Kernel2D khR kwR cc cf)
    (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P coarse).flopCount =
      (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
        khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc + coarse.flopCount := by rfl

/-- Bridge connecting `flopCount` on a square `d × d` coarsest grid to `conv2DFlops d c c`. -/
theorem flopCount_coarsest_sq_eq_conv2DFlops {d c : ℕ} (bcA : BoundaryCond)
    (A : Kernel2D 3 3 c c) (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := d) (w := d) bcA A preB).flopCount = 2 * preB.length * conv2DFlops d c c := by
  rw [flopCount_coarsest, conv2DFlops_sq]; ring

/-- Uniformly bounded geometric coarsening predicate on `MgCycleLevels`: every level has at most
`n` channels, at most `ν_max` pre- and post-smoothing steps, transfer kernel dimensions at most
`K_max`, and spatial halving `2 * hc ≤ hf`, `2 * wc ≤ wf`. -/
def IsBoundedGeometric (ν_max K_max n : ℕ) : {h w c : ℕ} → MgCycleLevels h w c → Prop
  | _, _, c, .coarsest _ _ preB => c ≤ n ∧ preB.length ≤ ν_max
  | hf, wf, cf, .fine (hc := hc) (wc := wc) (cc := cc) (khR := khR) (kwR := kwR)
      (khP := khP) (kwP := kwP) _ _ _ _ _ _ preB postB _ _ coarse =>
      cf ≤ n ∧ cc ≤ n ∧ preB.length ≤ ν_max ∧ postB.length ≤ ν_max ∧
        khR ≤ K_max ∧ kwR ≤ K_max ∧ khP ≤ K_max ∧ kwP ≤ K_max ∧
        2 * hc ≤ hf ∧ 2 * wc ≤ wf ∧ coarse.IsBoundedGeometric ν_max K_max n
@[simp] theorem isBoundedGeometric_coarsest {h w c ν_max K_max n : ℕ} (bcA : BoundaryCond)
    (A : Kernel2D 3 3 c c) (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).IsBoundedGeometric ν_max K_max n ↔
      c ≤ n ∧ preB.length ≤ ν_max := by rfl
@[simp] theorem isBoundedGeometric_fine {hf wf cf hc wc cc khR kwR khP kwP ν_max K_max n : ℕ}
    (bcA bcR bcP : BoundaryCond) (padR padP : ℕ) (A : Kernel2D 3 3 cf cf)
    (preB postB : List (Kernel2D 3 3 cf cf)) (R : Kernel2D khR kwR cc cf)
    (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P
        coarse).IsBoundedGeometric ν_max K_max n ↔
      cf ≤ n ∧ cc ≤ n ∧ preB.length ≤ ν_max ∧ postB.length ≤ ν_max ∧
        khR ≤ K_max ∧ kwR ≤ K_max ∧ khP ≤ K_max ∧ kwP ≤ K_max ∧
        2 * hc ≤ hf ∧ 2 * wc ≤ wf ∧ coarse.IsBoundedGeometric ν_max K_max n := by rfl

/-- Per-level parameter constant `9 * (1 + 2 * ν_max) + 2 * K_max ^ 2`. -/
def levelParamConst (ν_max K_max : ℕ) : ℕ := 9 * (1 + 2 * ν_max) + 2 * K_max ^ 2
theorem levelParamConst_def (ν_max K_max : ℕ) :
    levelParamConst ν_max K_max = 9 * (1 + 2 * ν_max) + 2 * K_max ^ 2 := by rfl

/-- Per-level FLOP constant `9 * (1 + 4 * ν_max) + 2 * K_max ^ 2`. -/
def levelFlopConst (ν_max K_max : ℕ) : ℕ := 9 * (1 + 4 * ν_max) + 2 * K_max ^ 2
theorem levelFlopConst_def (ν_max K_max : ℕ) :
    levelFlopConst ν_max K_max = 9 * (1 + 4 * ν_max) + 2 * K_max ^ 2 := by rfl

/-- Linear-in-levels quadratic-in-channels parameter bound
`M.paramCount ≤ levelParamConst ν_max K_max * M.numLevels * n ^ 2`. -/
theorem paramCount_le_numLevels {h w c ν_max K_max n : ℕ} {M : MgCycleLevels h w c}
    (hM : M.IsBoundedGeometric ν_max K_max n) :
    M.paramCount ≤ levelParamConst ν_max K_max * M.numLevels * n ^ 2 := by
  induction M with
  | @coarsest h w c bcA A preB =>
    rcases hM with ⟨hc, hpre⟩
    rw [paramCount_coarsest, numLevels_coarsest, mul_one]
    have hcc : c * c ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    calc (1 + preB.length) * (9 * c * c)
      _ ≤ (1 + 2 * ν_max) * (9 * n ^ 2) := Nat.mul_le_mul (by omega) (by linarith)
      _ = (9 * (1 + 2 * ν_max)) * n ^ 2 := by ring
      _ ≤ levelParamConst ν_max K_max * n ^ 2 :=
            Nat.mul_le_mul_right (n ^ 2) (Nat.le_add_right _ _)
  | @fine hf wf cf hc wc cc khR kwR khP kwP bcA bcR bcP padR padP A preB postB R P coarse ih =>
    rcases hM with ⟨hcf, hcc, hpre, hpost, hkhR, hkwR, hkhP, hkwP, _, _, hcoarse⟩
    rw [paramCount_fine, numLevels_fine]
    have hcf2 : cf * cf ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcf hcf
    have hccf : cc * cf ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcc hcf
    have hcfc : cf * cc ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcf hcc
    have hKR : khR * kwR ≤ K_max ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkhR hkwR
    have hKP : khP * kwP ≤ K_max ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkhP hkwP
    have hsm : (1 + preB.length + postB.length) * (9 * cf * cf) ≤
        9 * (1 + 2 * ν_max) * n ^ 2 := by
      calc (1 + preB.length + postB.length) * (9 * cf * cf)
        _ ≤ (1 + 2 * ν_max) * (9 * n ^ 2) := Nat.mul_le_mul (by omega) (by linarith)
        _ = 9 * (1 + 2 * ν_max) * n ^ 2 := by ring
    have hR : khR * kwR * cc * cf ≤ K_max ^ 2 * n ^ 2 := by
      simpa only [mul_assoc] using Nat.mul_le_mul hKR hccf
    have hP : khP * kwP * cf * cc ≤ K_max ^ 2 * n ^ 2 := by
      simpa only [mul_assoc] using Nat.mul_le_mul hKP hcfc
    have hloc : (1 + preB.length + postB.length) * (9 * cf * cf) +
        khR * kwR * cc * cf + khP * kwP * cf * cc ≤ levelParamConst ν_max K_max * n ^ 2 := by
      unfold levelParamConst; linarith
    calc (1 + preB.length + postB.length) * (9 * cf * cf) +
          khR * kwR * cc * cf + khP * kwP * cf * cc + coarse.paramCount
      _ ≤ levelParamConst ν_max K_max * n ^ 2 +
            levelParamConst ν_max K_max * coarse.numLevels * n ^ 2 :=
            Nat.add_le_add hloc (ih hcoarse)
      _ = levelParamConst ν_max K_max * (coarse.numLevels + 1) * n ^ 2 := by ring

/-- Under spatial halving `2 * hc ≤ hf`, `2 ^ (M.numLevels - 1) * M.coarsestHeight ≤ h`. -/
theorem pow_two_mul_coarsestHeight_le {h w c ν_max K_max n : ℕ} {M : MgCycleLevels h w c}
    (hM : M.IsBoundedGeometric ν_max K_max n) :
    2 ^ (M.numLevels - 1) * M.coarsestHeight ≤ h := by
  induction M with
  | coarsest _ _ _ => simp
  | fine _ _ _ _ _ _ _ _ _ _ coarse ih =>
    rcases hM with ⟨_, _, _, _, _, _, _, _, hhf, _, hcoarse⟩
    rw [numLevels_fine, coarsestHeight_fine, Nat.add_sub_cancel]
    have hpos : 1 ≤ coarse.numLevels := coarse.numLevels_pos
    have hpow : 2 ^ coarse.numLevels = 2 * 2 ^ (coarse.numLevels - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
    rw [hpow, mul_assoc]
    exact le_trans (Nat.mul_le_mul_left 2 (ih hcoarse)) hhf

/-- Logarithmic depth bound `M.numLevels ≤ Nat.log 2 h + 1` whenever the coarsest grid has
positive height. -/
theorem numLevels_le_log_two_succ {h w c ν_max K_max n : ℕ} {M : MgCycleLevels h w c}
    (hM : M.IsBoundedGeometric ν_max K_max n) (hpos : 0 < M.coarsestHeight) :
    M.numLevels ≤ Nat.log 2 h + 1 := by
  have hpow : 2 ^ (M.numLevels - 1) ≤ h := by
    calc 2 ^ (M.numLevels - 1) = 2 ^ (M.numLevels - 1) * 1 := (mul_one _).symm
      _ ≤ 2 ^ (M.numLevels - 1) * M.coarsestHeight := Nat.mul_le_mul_left _ hpos
      _ ≤ h := M.pow_two_mul_coarsestHeight_le hM
  have hlog : M.numLevels - 1 ≤ Nat.log 2 h := Nat.le_log_of_pow_le (by decide) hpow
  have hge1 : 1 ≤ M.numLevels := M.numLevels_pos
  omega

/-- Logarithmic-in-resolution quadratic-in-channels parameter bound `O((log₂ d + 1) · n²)`. -/
theorem paramCount_le_log_two {d c ν_max K_max n : ℕ} {M : MgCycleLevels d d c}
    (hM : M.IsBoundedGeometric ν_max K_max n) (hpos : 0 < M.coarsestHeight) :
    M.paramCount ≤ levelParamConst ν_max K_max * (Nat.log 2 d + 1) * n ^ 2 := by
  calc M.paramCount
    _ ≤ levelParamConst ν_max K_max * M.numLevels * n ^ 2 := M.paramCount_le_numLevels hM
    _ ≤ levelParamConst ν_max K_max * (Nat.log 2 d + 1) * n ^ 2 :=
          Nat.mul_le_mul_right (n ^ 2)
            (Nat.mul_le_mul_left _ (M.numLevels_le_log_two_succ hM hpos))

/-- Sharp geometric-series FLOP bound `3 * M.flopCount ≤ 4 * levelFlopConst * (h * w) * n ^ 2`
across arbitrarily many coarsening levels (`1 + 1/4 + 1/16 + ⋯ ≤ 4/3`). -/
theorem three_mul_flopCount_le {h w c ν_max K_max n : ℕ} {M : MgCycleLevels h w c}
    (hM : M.IsBoundedGeometric ν_max K_max n) :
    3 * M.flopCount ≤ 4 * levelFlopConst ν_max K_max * (h * w) * n ^ 2 := by
  induction M with
  | @coarsest h w c bcA A preB =>
    rcases hM with ⟨hc, hpre⟩
    rw [flopCount_coarsest]
    have hcc : c * c ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hc hc
    have hhwc : 9 * h * w * c * c ≤ 9 * (h * w) * n ^ 2 := by
      calc 9 * h * w * c * c = (9 * (h * w)) * (c * c) := by ring
        _ ≤ (9 * (h * w)) * n ^ 2 := Nat.mul_le_mul_left _ hcc
        _ = 9 * (h * w) * n ^ 2 := by ring
    have h1 : 2 * preB.length * (9 * h * w * c * c) ≤
        levelFlopConst ν_max K_max * (h * w) * n ^ 2 := by
      calc 2 * preB.length * (9 * h * w * c * c)
        _ ≤ (1 + 4 * ν_max) * (9 * (h * w) * n ^ 2) := Nat.mul_le_mul (by omega) hhwc
        _ = (9 * (1 + 4 * ν_max)) * (h * w) * n ^ 2 := by ring
        _ ≤ levelFlopConst ν_max K_max * (h * w) * n ^ 2 :=
              Nat.mul_le_mul_right (n ^ 2) (Nat.mul_le_mul_right (h * w) (Nat.le_add_right _ _))
    calc 3 * (2 * preB.length * (9 * h * w * c * c))
      _ ≤ 3 * (levelFlopConst ν_max K_max * (h * w) * n ^ 2) := Nat.mul_le_mul_left 3 h1
      _ = 3 * (levelFlopConst ν_max K_max * (h * w) * n ^ 2) := rfl
      _ ≤ 4 * levelFlopConst ν_max K_max * (h * w) * n ^ 2 := by
            rw [show 4 * levelFlopConst ν_max K_max * (h * w) * n ^ 2 =
                4 * (levelFlopConst ν_max K_max * (h * w) * n ^ 2) by ring]
            exact Nat.mul_le_mul_right _ (by decide)
  | @fine hf wf cf hc wc cc khR kwR khP kwP bcA bcR bcP padR padP A preB postB R P coarse ih =>
    rcases hM with ⟨hcf, hcc, hpre, hpost, hkhR, hkwR, hkhP, hkwP, hhf, hwf, hcoarse⟩
    rw [flopCount_fine]
    have hcf2 : cf * cf ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcf hcf
    have hccf : cc * cf ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcc hcf
    have hcfc : cf * cc ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul hcf hcc
    have hKR : khR * kwR ≤ K_max ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkhR hkwR
    have hKP : khP * kwP ≤ K_max ^ 2 := by rw [sq]; exact Nat.mul_le_mul hkhP hkwP
    have harea4 : 4 * (hc * wc) ≤ hf * wf := by
      calc 4 * (hc * wc) = (2 * hc) * (2 * wc) := by ring
        _ ≤ hf * wf := Nat.mul_le_mul hhf hwf
    have harea1 : hc * wc ≤ hf * wf := by omega
    have hsm : (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) ≤
        9 * (1 + 4 * ν_max) * (hf * wf) * n ^ 2 := by
      have h9 : 9 * hf * wf * cf * cf ≤ 9 * (hf * wf) * n ^ 2 := by
        calc 9 * hf * wf * cf * cf = (9 * (hf * wf)) * (cf * cf) := by ring
          _ ≤ (9 * (hf * wf)) * n ^ 2 := Nat.mul_le_mul_left _ hcf2
          _ = 9 * (hf * wf) * n ^ 2 := by ring
      calc (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf)
        _ ≤ (1 + 4 * ν_max) * (9 * (hf * wf) * n ^ 2) := Nat.mul_le_mul (by omega) h9
        _ = 9 * (1 + 4 * ν_max) * (hf * wf) * n ^ 2 := by ring
    have hR : khR * kwR * hc * wc * cc * cf ≤ K_max ^ 2 * (hf * wf) * n ^ 2 := by
      calc khR * kwR * hc * wc * cc * cf = (khR * kwR) * ((hc * wc) * (cc * cf)) := by ring
        _ ≤ K_max ^ 2 * ((hf * wf) * n ^ 2) := Nat.mul_le_mul hKR (Nat.mul_le_mul harea1 hccf)
        _ = K_max ^ 2 * (hf * wf) * n ^ 2 := by ring
    have hP : khP * kwP * hc * wc * cf * cc ≤ K_max ^ 2 * (hf * wf) * n ^ 2 := by
      calc khP * kwP * hc * wc * cf * cc = (khP * kwP) * ((hc * wc) * (cf * cc)) := by ring
        _ ≤ K_max ^ 2 * ((hf * wf) * n ^ 2) := Nat.mul_le_mul hKP (Nat.mul_le_mul harea1 hcfc)
        _ = K_max ^ 2 * (hf * wf) * n ^ 2 := by ring
    have hloc : (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
        khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc ≤
        levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 := by
      have hsum := Nat.add_le_add (Nat.add_le_add hsm hR) hP
      calc (1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
            khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc
        _ ≤ 9 * (1 + 4 * ν_max) * (hf * wf) * n ^ 2 +
              K_max ^ 2 * (hf * wf) * n ^ 2 + K_max ^ 2 * (hf * wf) * n ^ 2 := hsum
        _ = levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 := by unfold levelFlopConst; ring
    have hcoarse3 : 3 * coarse.flopCount ≤ levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 := by
      calc 3 * coarse.flopCount
        _ ≤ 4 * levelFlopConst ν_max K_max * (hc * wc) * n ^ 2 := ih hcoarse
        _ = levelFlopConst ν_max K_max * n ^ 2 * (4 * (hc * wc)) := by ring
        _ ≤ levelFlopConst ν_max K_max * n ^ 2 * (hf * wf) := Nat.mul_le_mul_left _ harea4
        _ = levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 := by ring
    calc 3 * ((1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
            khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc + coarse.flopCount)
      _ = 3 * ((1 + 2 * preB.length + 2 * postB.length) * (9 * hf * wf * cf * cf) +
            khR * kwR * hc * wc * cc * cf + khP * kwP * hc * wc * cf * cc) +
          3 * coarse.flopCount := by ring
      _ ≤ 3 * (levelFlopConst ν_max K_max * (hf * wf) * n ^ 2) +
            levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 3 hloc) hcoarse3
      _ = 4 * levelFlopConst ν_max K_max * (hf * wf) * n ^ 2 := by ring

/-- Linear-in-pixels quadratic-in-channels FLOP complexity bound `O(d² · n²)` for a `d × d`
multi-channel multigrid cycle. -/
theorem flopCount_le_sq {d c ν_max K_max n : ℕ} {M : MgCycleLevels d d c}
    (hM : M.IsBoundedGeometric ν_max K_max n) :
    M.flopCount ≤ 2 * levelFlopConst ν_max K_max * d ^ 2 * n ^ 2 := by
  have h3 := M.three_mul_flopCount_le hM
  have hle : 4 * levelFlopConst ν_max K_max * (d * d) * n ^ 2 ≤
      3 * (2 * levelFlopConst ν_max K_max * d ^ 2 * n ^ 2) := by
    rw [show 4 * levelFlopConst ν_max K_max * (d * d) * n ^ 2 =
        4 * (levelFlopConst ν_max K_max * d ^ 2 * n ^ 2) by ring,
      show 3 * (2 * levelFlopConst ν_max K_max * d ^ 2 * n ^ 2) =
        6 * (levelFlopConst ν_max K_max * d ^ 2 * n ^ 2) by ring]
    exact Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_of_mul_le_mul_left (le_trans h3 hle) (by decide : 0 < 3)

end MgCycleLevels

/-- Any 1D spatial grid sequence `d_seq` with `0 < d_seq k` and `2 * d_seq (k + 1) ≤ d_seq k` for
`k < L` induces `Matrix.IsGeometricCoarsening 3 L` on 2D pixel counts `k ↦ d_seq k ^ 2`. -/
theorem isGeometricCoarsening_gridSq (L : ℕ) (d_seq : ℕ → ℕ)
    (hpos : ∀ k < L, 0 < d_seq k) (hcoarsen : ∀ k < L, 2 * d_seq (k + 1) ≤ d_seq k) :
    Matrix.IsGeometricCoarsening 3 L (fun k ↦ d_seq k ^ 2) := by
  refine ⟨by norm_num, fun k hk ↦ ?_⟩
  dsimp only
  have hdk : 0 < d_seq k ^ 2 := pow_pos (hpos k hk) 2
  have hsq : 4 * d_seq (k + 1) ^ 2 ≤ d_seq k ^ 2 := by
    calc 4 * d_seq (k + 1) ^ 2 = (2 * d_seq (k + 1)) ^ 2 := by ring
      _ ≤ d_seq k ^ 2 := Nat.pow_le_pow_left (hcoarsen k hk) 2
  rcases Nat.eq_zero_or_pos (d_seq (k + 1)) with h0 | h1
  · rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.cast_zero,
      mul_zero]
    exact Nat.cast_pos.mpr hdk
  · have h1sq : 0 < d_seq (k + 1) ^ 2 := pow_pos h1 2
    have hlt_nat : 3 * d_seq (k + 1) ^ 2 < d_seq k ^ 2 := by omega
    exact_mod_cast hlt_nat

/-- Scaling 2D pixel counts by `n ^ 2` (`0 < n`) preserves `Matrix.IsGeometricCoarsening 3 L` and
yields the `Matrix.vCycleWork` `O(d₀² · n²)` work bound. -/
theorem vCycleWork_channelGridSq_le (L n : ℕ) (hn : 0 < n) (d_seq : ℕ → ℕ)
    (hpos : ∀ k < L, 0 < d_seq k) (hcoarsen : ∀ k < L, 2 * d_seq (k + 1) ≤ d_seq k)
    {w_smooth w_coarse : ℝ} (hw : 0 ≤ max w_smooth w_coarse) :
    Matrix.vCycleWork L (fun k ↦ n ^ 2 * d_seq k ^ 2) w_smooth w_coarse ≤
      2 * max w_smooth w_coarse * ((n ^ 2 * d_seq 0 ^ 2 : ℕ) : ℝ) := by
  have hgeom : Matrix.IsGeometricCoarsening 3 L (fun k ↦ n ^ 2 * d_seq k ^ 2) :=
    (isGeometricCoarsening_gridSq L d_seq hpos hcoarsen).mul_const (pow_pos hn 2)
  exact hgeom.vCycleWork_le_two_mul (by norm_num) hw

/-- Concrete 2D Dirichlet 5-point Laplacian kernel `[[0, -1, 0], [-1, 4, -1], [0, -1, 0]]`. -/
def dirichletPoissonKernel2D : Kernel2D 3 3 1 1 := fun a b _ _ ↦
  match a.1, b.1 with
  | 1, 1 => 4
  | 0, 1 | 2, 1 | 1, 0 | 1, 2 => -1
  | _, _ => 0

@[simp] theorem dirichletPoissonKernel2D_apply (a b : Fin 3) (o i : Fin 1) :
    dirichletPoissonKernel2D a b o i =
      match a.1, b.1 with
      | 1, 1 => 4
      | 0, 1 | 2, 1 | 1, 0 | 1, 2 => -1
      | _, _ => 0 := by rfl

/-- Concrete damped Richardson smoother kernel `[[0, 1/64, 0], [1/64, 12/64, 1/64], [0, 1/64, 0]]`.
-/
noncomputable def richardsonPoissonKernel2D : Kernel2D 3 3 1 1 := fun a b _ _ ↦
  match a.1, b.1 with
  | 1, 1 => 12 / 64
  | 0, 1 | 2, 1 | 1, 0 | 1, 2 => 1 / 64
  | _, _ => 0

@[simp] theorem richardsonPoissonKernel2D_apply (a b : Fin 3) (o i : Fin 1) :
    richardsonPoissonKernel2D a b o i =
      match a.1, b.1 with
      | 1, 1 => 12 / 64
      | 0, 1 | 2, 1 | 1, 0 | 1, 2 => 1 / 64
      | _, _ => 0 := by rfl

/-- Concrete Courant piecewise-linear finite-element 7-point restriction/prolongation kernel. -/
noncomputable def bilinearTransferKernel2D : Kernel2D 3 3 1 1 := fun a b _ _ ↦
  match a.1, b.1 with
  | 1, 1 => 1
  | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => 1 / 2
  | _, _ => 0

@[simp] theorem bilinearTransferKernel2D_apply (a b : Fin 3) (o i : Fin 1) :
    bilinearTransferKernel2D a b o i =
      match a.1, b.1 with
      | 1, 1 => 1
      | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => 1 / 2
      | _, _ => 0 := by rfl

/-- Concrete 2-level Dirichlet Poisson V-cycle on a `3 × 3 → 1 × 1` grid hierarchy witnessing
joint satisfiability of `MgCycleLevels.IsSymmetricVCycle` and `MgCycleLevels.IsBoundedGeometric`. -/
noncomputable def dirichletPoissonTwoLevelVCycle : MgCycleLevels 3 3 1 :=
  .fine (hc := 1) (wc := 1) .dirichlet .dirichlet .dirichlet 0 0 dirichletPoissonKernel2D
    [richardsonPoissonKernel2D] [richardsonPoissonKernel2D]
    bilinearTransferKernel2D bilinearTransferKernel2D
    (.coarsest .dirichlet dirichletPoissonKernel2D
      [richardsonPoissonKernel2D, richardsonPoissonKernel2D])

theorem dirichletPoissonTwoLevelVCycle_def :
    dirichletPoissonTwoLevelVCycle =
      .fine (hc := 1) (wc := 1) .dirichlet .dirichlet .dirichlet 0 0 dirichletPoissonKernel2D
        [richardsonPoissonKernel2D] [richardsonPoissonKernel2D]
        bilinearTransferKernel2D bilinearTransferKernel2D
        (.coarsest .dirichlet dirichletPoissonKernel2D
          [richardsonPoissonKernel2D, richardsonPoissonKernel2D]) := by rfl

theorem dirichletPoissonTwoLevelVCycle_props :
    dirichletPoissonTwoLevelVCycle.IsSymmetricVCycle ∧
      dirichletPoissonTwoLevelVCycle.IsBoundedGeometric 2 3 1 ∧
      0 < dirichletPoissonTwoLevelVCycle.coarsestHeight := by
  unfold dirichletPoissonTwoLevelVCycle
  dsimp only [MgCycleLevels.IsBoundedGeometric]
  simp

end Complexity

end Papers.arxiv_2310_19809
