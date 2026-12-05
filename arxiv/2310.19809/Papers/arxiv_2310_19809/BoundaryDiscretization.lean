module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juncai He, Xinliang Liu, Jinchao Xu, "MgNO:
   Efficient Parameterization of Linear Operators via Multigrid", arXiv:2310.19809 (v1),
   https://arxiv.org/abs/2310.19809v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19809.MultigridConv
public import Papers.arxiv_2310_19809.MgNO

/-!
# Multigrid-Parameterized MgNO Complexity and Boundary Discretization (`arXiv:2310.19809v1`)

This module connects `MgCycleLevels` and `MgOperatorW` directly to `MgNOLayer` and `MgNOArch`
for Juncai He, Xinliang Liu, and Jinchao Xu, *MgNO: Efficient Parameterization of Linear Operators
via Multigrid* (`arXiv:2310.19809v1`), establishing callback-free complexity bounds alongside
homogeneous Dirichlet, homogeneous Neumann reflection, and periodic torus boundary discretizations
under standard Lean axioms.

## Main declarations

- **Complexity wiring**: `MgOperatorW.paramCount`, `MgOperatorW.flopCount`,
  `MgOperatorW.IsBoundedGeometricW`, `MgOperatorW.paramCount_le_log_two`,
  `MgOperatorW.flopCount_le_sq`, `ConcreteMgNOLayer`, `ConcreteMgNOArch`,
  `ConcreteMgNOArch.totalParamCount_le`, `ConcreteMgNOArch.totalFlopCount_le`.
- **Dirichlet wiring**: `restrictInteriorGrid`, `extendInteriorDirichlet`,
  `padGrid2D_dirichlet_sub_one_eq_extendInteriorDirichlet`, `dirichletMgOp`,
  `vanishesOnBoundary_dirichletMgOp`, `vanishesOnBoundary_eval_dirichletConcrete`,
  `exists_dirichletPoissonTwoLevel_mgno_pos_interior`.
- **Neumann reflection wiring**: `padGrid2D_neumann_eq_neumannReflectIdx`,
  `padGrid2D_neumann_neg_one_row`, `padGrid2D_neumann_height_row`,
  `padGrid2D_neumann_neg_one_col`, `padGrid2D_neumann_width_col`,
  `extendInteriorNeumannReflect`, `extendInteriorNeumannReflect_eq_padGrid2D`,
  `hasZeroNormalDiff_extendInteriorNeumannReflect`, `neumannReflectMgOp`,
  `hasZeroNormalDiff_eval_neumannReflectConcrete`, `exists_neumann_layerNorm_mgno_nonzero`.
- **Periodic torus wiring**: `mgSmoothStep_periodic_shiftGrid2D`,
  `mgSmoothIter_periodic_shiftGrid2D`, `isShiftEquivariant_coarsest_periodic`,
  `convTranspose2DStride2_periodic_even_shiftGrid2D`, `MgCycleLevels.IsDyadicPeriodic`,
  `MgCycleLevels.evalZeroInit_even_shiftGrid2D`,
  `eval_shiftGrid2D_periodicCoarsest`, `IsDyadicPeriodicW`,
  `eval_even_shiftGrid2D_dyadicPeriodic`, `exists_periodic_layerNorm_mgno_shiftEquivariant`,
  `exists_periodic_twoLevel_four_by_four_mgno_shiftEquivariant`.

## Source correspondence

- `NOwNeuron.tex` (Section 3.2, parameter and
  FLOP complexity discussion, and boundary-preserving discretization paragraph) and
  `Appendix_Approx.tex` (Sections B--C).
-/

public section

namespace Papers.arxiv_2310_19809

/-! ### 1. Concrete Multigrid-Parameterized `MgNO` Architecture and Complexity Bounds -/

section ConcreteComplexity

namespace MgOperatorW

/-- Total learnable kernel parameter count of a multi-channel `MgOperatorW`. -/
def paramCount {h w cin cout : ℕ} : MgOperatorW h w cin cout → ℕ
  | .direct cycle => cycle.paramCount
  | .withInit _ _ cycle => 9 * cout * cin + cycle.paramCount
  | .withInitProj (cmg := cmg) _ _ cycle _ _ =>
      9 * cmg * cin + cycle.paramCount + 9 * cout * cmg

@[simp] theorem paramCount_direct {h w c : ℕ} (cycle : MgCycleLevels h w c) :
    (direct cycle).paramCount = cycle.paramCount := by rfl

@[simp] theorem paramCount_withInit {h w cin cout : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 cout cin) (cycle : MgCycleLevels h w cout) :
    (withInit bc initK cycle).paramCount = 9 * cout * cin + cycle.paramCount := by rfl

@[simp] theorem paramCount_withInitProj {h w cin cmg cout : ℕ} (bcI : BoundaryCond)
    (initK : Kernel2D 3 3 cmg cin) (cycle : MgCycleLevels h w cmg) (bcO : BoundaryCond)
    (outK : Kernel2D 3 3 cout cmg) : (withInitProj bcI initK cycle bcO outK).paramCount =
      9 * cmg * cin + cycle.paramCount + 9 * cout * cmg := by rfl

theorem paramCount_withInit_same_eq {h w c : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 c c) (cycle : MgCycleLevels h w c) :
    (withInit bc initK cycle).paramCount = kernel2DParams 3 3 c c + cycle.paramCount := by
  rw [paramCount_withInit, kernel2DParams_three]; ring

/-- Total multiply-add operation count of one evaluation of `MgOperatorW` on `Grid2D h w cin`. -/
def flopCount {h w cin cout : ℕ} : MgOperatorW h w cin cout → ℕ
  | .direct cycle => cycle.flopCount
  | .withInit _ _ cycle => 9 * h * w * cout * cin + cycle.flopCount
  | .withInitProj (cmg := cmg) _ _ cycle _ _ =>
      9 * h * w * cmg * cin + cycle.flopCount + 9 * h * w * cout * cmg

@[simp] theorem flopCount_direct {h w c : ℕ} (cycle : MgCycleLevels h w c) :
    (direct cycle).flopCount = cycle.flopCount := by rfl

@[simp] theorem flopCount_withInit {h w cin cout : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 cout cin) (cycle : MgCycleLevels h w cout) :
    (withInit bc initK cycle).flopCount = 9 * h * w * cout * cin + cycle.flopCount := by rfl

@[simp] theorem flopCount_withInitProj {h w cin cmg cout : ℕ} (bcI : BoundaryCond)
    (initK : Kernel2D 3 3 cmg cin) (cycle : MgCycleLevels h w cmg) (bcO : BoundaryCond)
    (outK : Kernel2D 3 3 cout cmg) : (withInitProj bcI initK cycle bcO outK).flopCount =
      9 * h * w * cmg * cin + cycle.flopCount + 9 * h * w * cout * cmg := by rfl

theorem flopCount_withInit_sq_eq {d c : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 c c) (cycle : MgCycleLevels d d c) :
    (withInit bc initK cycle).flopCount = conv2DFlops d c c + cycle.flopCount := by
  rw [flopCount_withInit, conv2DFlops_sq]; ring

/-- Spatial height of the coarsest grid inside an `MgOperatorW`. -/
def coarsestHeight {h w cin cout : ℕ} : MgOperatorW h w cin cout → ℕ
  | .direct cycle | .withInit _ _ cycle | .withInitProj _ _ cycle _ _ => cycle.coarsestHeight

@[simp] theorem coarsestHeight_direct {h w c : ℕ} (cycle : MgCycleLevels h w c) :
    (direct cycle).coarsestHeight = cycle.coarsestHeight := by rfl

@[simp] theorem coarsestHeight_withInit {h w cin cout : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 cout cin) (cycle : MgCycleLevels h w cout) :
    (withInit bc initK cycle).coarsestHeight = cycle.coarsestHeight := by rfl

@[simp] theorem coarsestHeight_withInitProj {h w cin cmg cout : ℕ} (bcI : BoundaryCond)
    (initK : Kernel2D 3 3 cmg cin) (cycle : MgCycleLevels h w cmg) (bcO : BoundaryCond)
    (outK : Kernel2D 3 3 cout cmg) :
    (withInitProj bcI initK cycle bcO outK).coarsestHeight = cycle.coarsestHeight := by rfl

/-- Bounded geometric multigrid predicate on `MgOperatorW`. -/
def IsBoundedGeometricW (ν_max K_max n : ℕ) {h w cin cout : ℕ} :
    MgOperatorW h w cin cout → Prop
  | .direct cycle => cin ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n
  | .withInit _ _ cycle => cin ≤ n ∧ cout ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n
  | .withInitProj (cmg := cmg) _ _ cycle _ _ =>
      cin ≤ n ∧ cmg ≤ n ∧ cout ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n

@[simp] theorem isBoundedGeometricW_direct {h w c ν_max K_max n : ℕ}
    (cycle : MgCycleLevels h w c) : (direct cycle).IsBoundedGeometricW ν_max K_max n ↔
      c ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n := by rfl

@[simp] theorem isBoundedGeometricW_withInit {h w cin cout ν_max K_max n : ℕ} (bc : BoundaryCond)
    (initK : Kernel2D 3 3 cout cin) (cycle : MgCycleLevels h w cout) :
    (withInit bc initK cycle).IsBoundedGeometricW ν_max K_max n ↔
      cin ≤ n ∧ cout ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n := by rfl

@[simp] theorem isBoundedGeometricW_withInitProj {h w cin cmg cout ν_max K_max n : ℕ}
    (bcI : BoundaryCond) (initK : Kernel2D 3 3 cmg cin) (cycle : MgCycleLevels h w cmg)
    (bcO : BoundaryCond) (outK : Kernel2D 3 3 cout cmg) :
    (withInitProj bcI initK cycle bcO outK).IsBoundedGeometricW ν_max K_max n ↔
      cin ≤ n ∧ cmg ≤ n ∧ cout ≤ n ∧ cycle.IsBoundedGeometric ν_max K_max n := by rfl

/-- Parameter constant `(MgCycleLevels.levelParamConst ν_max K_max + 18)` bounding `MgOperatorW`.
-/
def opParamConst (ν_max K_max : ℕ) : ℕ := MgCycleLevels.levelParamConst ν_max K_max + 18

theorem opParamConst_def (ν_max K_max : ℕ) :
    opParamConst ν_max K_max = MgCycleLevels.levelParamConst ν_max K_max + 18 := by rfl

/-- FLOP constant `(2 * MgCycleLevels.levelFlopConst ν_max K_max + 18)` bounding `MgOperatorW`. -/
def opFlopConst (ν_max K_max : ℕ) : ℕ := 2 * MgCycleLevels.levelFlopConst ν_max K_max + 18

theorem opFlopConst_def (ν_max K_max : ℕ) :
    opFlopConst ν_max K_max = 2 * MgCycleLevels.levelFlopConst ν_max K_max + 18 := by rfl

/-- Logarithmic-in-resolution quadratic-in-channels parameter bound for `MgOperatorW`. -/
theorem paramCount_le_log_two {d cin cout ν_max K_max n : ℕ} {W : MgOperatorW d d cin cout}
    (hW : W.IsBoundedGeometricW ν_max K_max n) (hpos : 0 < W.coarsestHeight) :
    W.paramCount ≤ opParamConst ν_max K_max * (Nat.log 2 d + 1) * n ^ 2 := by
  have hlog : 1 ≤ Nat.log 2 d + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hmul : ∀ a b, a ≤ n → b ≤ n → 9 * a * b ≤ 9 * (Nat.log 2 d + 1) * n ^ 2 :=
    fun a b ha hb ↦ by
      have hab : a * b ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hb
      calc 9 * a * b = 9 * 1 * (a * b) := by ring
        _ ≤ 9 * (Nat.log 2 d + 1) * n ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul_left 9 hlog) hab
  match W with
  | .direct cycle =>
      have hc := cycle.paramCount_le_log_two hW.2 hpos
      rw [paramCount_direct, opParamConst_def]; nlinarith [Nat.zero_le (n ^ 2)]
  | .withInit _ _ cycle =>
      rcases hW with ⟨hcin, hcout, hcyc⟩
      have hc := cycle.paramCount_le_log_two hcyc hpos; have h1 := hmul _ _ hcout hcin
      rw [paramCount_withInit, opParamConst_def]; nlinarith [Nat.zero_le (n ^ 2)]
  | .withInitProj _ _ cycle _ _ =>
      rcases hW with ⟨hcin, hcmg, hcout, hcyc⟩
      have hc := cycle.paramCount_le_log_two hcyc hpos
      have h1 := hmul _ _ hcmg hcin; have h2 := hmul _ _ hcout hcmg
      rw [paramCount_withInitProj, opParamConst_def]; nlinarith

/-- Linear-in-pixels quadratic-in-channels FLOP bound for `MgOperatorW`. -/
theorem flopCount_le_sq {d cin cout ν_max K_max n : ℕ} {W : MgOperatorW d d cin cout}
    (hW : W.IsBoundedGeometricW ν_max K_max n) :
    W.flopCount ≤ opFlopConst ν_max K_max * d ^ 2 * n ^ 2 := by
  have hmul : ∀ a b, a ≤ n → b ≤ n → 9 * d * d * a * b ≤ 9 * d ^ 2 * n ^ 2 :=
    fun a b ha hb ↦ by
      have hab : a * b ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul ha hb
      calc 9 * d * d * a * b = 9 * d ^ 2 * (a * b) := by ring
        _ ≤ 9 * d ^ 2 * n ^ 2 := Nat.mul_le_mul_left _ hab
  match W with
  | .direct cycle =>
      have hc := cycle.flopCount_le_sq hW.2
      rw [flopCount_direct, opFlopConst_def]; nlinarith [sq_nonneg d, sq_nonneg n]
  | .withInit _ _ cycle =>
      rcases hW with ⟨hcin, hcout, hcyc⟩
      have hc := cycle.flopCount_le_sq hcyc; have h1 := hmul _ _ hcout hcin
      rw [flopCount_withInit, opFlopConst_def]; nlinarith [sq_nonneg d, sq_nonneg n]
  | .withInitProj _ _ cycle _ _ =>
      rcases hW with ⟨hcin, hcmg, hcout, hcyc⟩
      have hc := cycle.flopCount_le_sq hcyc
      have h1 := hmul _ _ hcmg hcin; have h2 := hmul _ _ hcout hcmg
      rw [flopCount_withInitProj, opFlopConst_def]; nlinarith

end MgOperatorW

/-- Concrete hidden layer of `MgNO` parameterized directly by an `MgOperatorW` operator. -/
structure ConcreteMgNOLayer (h w cin cout : ℕ) where
  /-- Concrete multi-channel convolutional multigrid operator `W^ℓ_{Mg}`. -/
  mgW : MgOperatorW h w cin cout
  /-- Pointwise local channel-mixing matrix `B^ℓ`. -/
  localMix : Matrix (Fin cout) (Fin cin) ℝ
  /-- Channelwise scalar bias vector `b^ℓ`. -/
  bias : Fin cout → ℝ
  /-- Whether channelwise layer normalization is enabled after `mgW`. -/
  useLayerNorm : Bool
  /-- Variance stabilization parameter `ε` for layer normalization. -/
  lnEps : ℝ
  /-- Channelwise affine scale `γ` for layer normalization. -/
  lnGamma : Fin cout → ℝ
  /-- Channelwise affine shift `β` for layer normalization. -/
  lnBeta : Fin cout → ℝ

/-- Convert a `ConcreteMgNOLayer` into an `MgNOLayer` via `mgW.toLinearMap`. -/
def ConcreteMgNOLayer.toMgNOLayer {h w cin cout : ℕ} (L : ConcreteMgNOLayer h w cin cout) :
    MgNOLayer h w cin cout :=
  { mgOp := L.mgW.toLinearMap, localMix := L.localMix, bias := L.bias,
    useLayerNorm := L.useLayerNorm, lnEps := L.lnEps, lnGamma := L.lnGamma, lnBeta := L.lnBeta }

@[simp] theorem ConcreteMgNOLayer.toMgNOLayer_mgOp {h w cin cout : ℕ}
    (L : ConcreteMgNOLayer h w cin cout) : L.toMgNOLayer.mgOp = L.mgW.toLinearMap := by rfl

/-- Complete multi-layer `MgNO` architecture on `d × d` parameterized by `MgOperatorW`s. -/
structure ConcreteMgNOArch (d cin n cout : ℕ) where
  /-- First concrete hidden layer `ℓ = 1` mapping `cin` channels to `n` channels. -/
  firstLayer : ConcreteMgNOLayer d d cin n
  /-- Subsequent concrete hidden layers `ℓ = 2, ..., L` of width `n`. -/
  hiddenLayers : List (ConcreteMgNOLayer d d n n)
  /-- Final concrete linear multigrid readout `W^{L+1}_{Mg}`. -/
  readoutW : MgOperatorW d d n cout

namespace ConcreteMgNOArch

/-- Canonical projection of `ConcreteMgNOArch` onto `MgNOArch d d cin n cout`. -/
def toMgNOArch {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    MgNOArch d d cin n cout :=
  { firstLayer := C.firstLayer.toMgNOLayer
    hiddenLayers := C.hiddenLayers.map ConcreteMgNOLayer.toMgNOLayer
    readoutOp := C.readoutW.toLinearMap }

theorem toMgNOArch_def {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    C.toMgNOArch =
      { firstLayer := C.firstLayer.toMgNOLayer
        hiddenLayers := C.hiddenLayers.map ConcreteMgNOLayer.toMgNOLayer
        readoutOp := C.readoutW.toLinearMap } := by rfl

@[simp] theorem toMgNOArch_hiddenLayers {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    C.toMgNOArch.hiddenLayers = C.hiddenLayers.map ConcreteMgNOLayer.toMgNOLayer := by rfl

theorem toMgNOArch_numHiddenLayers {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    C.toMgNOArch.numHiddenLayers = C.hiddenLayers.length + 1 := by
  simp [MgNOArch.numHiddenLayers_def]

/-- Total parameter count of `ConcreteMgNOArch` using `MgOperatorW.paramCount`. -/
def totalParamCount {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) : ℕ :=
  C.toMgNOArch.totalParamCount C.firstLayer.mgW.paramCount
    (C.hiddenLayers.map fun l ↦ l.mgW.paramCount) C.readoutW.paramCount

theorem totalParamCount_def {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    C.totalParamCount = C.toMgNOArch.totalParamCount C.firstLayer.mgW.paramCount
      (C.hiddenLayers.map fun l ↦ l.mgW.paramCount) C.readoutW.paramCount := by rfl

/-- Total multiply-add operation count of `ConcreteMgNOArch` using `MgOperatorW.flopCount`. -/
def totalFlopCount {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) : ℕ :=
  C.toMgNOArch.totalFlopCount d C.firstLayer.mgW.flopCount
    (C.hiddenLayers.map fun l ↦ l.mgW.flopCount) C.readoutW.flopCount

theorem totalFlopCount_def {d cin n cout : ℕ} (C : ConcreteMgNOArch d cin n cout) :
    C.totalFlopCount = C.toMgNOArch.totalFlopCount d C.firstLayer.mgW.flopCount
      (C.hiddenLayers.map fun l ↦ l.mgW.flopCount) C.readoutW.flopCount := by rfl

/-- Callback-free parameter complexity bound `O((log₂ d + 1) · n² · (L + 1))`. -/
theorem totalParamCount_le {d cin n cout ν_max K_max : ℕ} (C : ConcreteMgNOArch d cin n cout)
    (hcin : cin ≤ n) (hn : 1 ≤ n)
    (hfirst : C.firstLayer.mgW.IsBoundedGeometricW ν_max K_max n)
    (hfirstPos : 0 < C.firstLayer.mgW.coarsestHeight)
    (hhidden : ∀ l ∈ C.hiddenLayers, l.mgW.IsBoundedGeometricW ν_max K_max n ∧
      0 < l.mgW.coarsestHeight)
    (hreadout : C.readoutW.IsBoundedGeometricW ν_max K_max n)
    (hreadoutPos : 0 < C.readoutW.coarsestHeight) :
    C.totalParamCount ≤ (MgOperatorW.opParamConst ν_max K_max * (Nat.log 2 d + 1) + 4) *
      n ^ 2 * (C.toMgNOArch.numHiddenLayers + 1) := by
  rw [totalParamCount_def]
  refine C.toMgNOArch.totalParamCount_le hcin hn (MgOperatorW.opParamConst ν_max K_max)
    (Nat.log 2 d + 1) _ _ _ (by simp) (MgOperatorW.paramCount_le_log_two hfirst hfirstPos) ?_
    (MgOperatorW.paramCount_le_log_two hreadout hreadoutPos)
  rintro p hp; rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
  exact MgOperatorW.paramCount_le_log_two (hhidden l hl).1 (hhidden l hl).2

/-- Callback-free inference FLOP complexity bound `O(d² · n² · (L + 1))`. -/
theorem totalFlopCount_le {d cin n cout ν_max K_max : ℕ} (C : ConcreteMgNOArch d cin n cout)
    (hcin : cin ≤ n) (hn : 1 ≤ n)
    (hfirst : C.firstLayer.mgW.IsBoundedGeometricW ν_max K_max n)
    (hhidden : ∀ l ∈ C.hiddenLayers, l.mgW.IsBoundedGeometricW ν_max K_max n)
    (hreadout : C.readoutW.IsBoundedGeometricW ν_max K_max n) :
    C.totalFlopCount ≤ (MgOperatorW.opFlopConst ν_max K_max + 2) *
      d ^ 2 * n ^ 2 * (C.toMgNOArch.numHiddenLayers + 1) := by
  rw [totalFlopCount_def]
  refine C.toMgNOArch.totalFlopCount_le d hcin hn (MgOperatorW.opFlopConst ν_max K_max)
    _ _ _ (by simp) (MgOperatorW.flopCount_le_sq hfirst) ?_ (MgOperatorW.flopCount_le_sq hreadout)
  rintro f hf; rcases List.mem_map.mp hf with ⟨l, hl, rfl⟩
  exact MgOperatorW.flopCount_le_sq (hhidden l hl)

end ConcreteMgNOArch

end ConcreteComplexity

/-! ### 2. Homogeneous Dirichlet Discretization Wiring -/

section DirichletWiring

/-- Linear restriction mapping a full nodal grid `Grid2D (h + 2) (w + 2) c` onto its `h × w`
strict interior degrees of freedom `(i, j) ↦ (i.castSucc.succ, j.castSucc.succ)`. -/
def restrictInteriorGrid {h w c : ℕ} : Grid2D (h + 2) (w + 2) c →ₗ[ℝ] Grid2D h w c where
  toFun u p k := u (p.1.castSucc.succ, p.2.castSucc.succ) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictInteriorGrid_apply {h w c : ℕ} (u : Grid2D (h + 2) (w + 2) c)
    (p : Fin h × Fin w) (k : Fin c) :
    restrictInteriorGrid u p k = u (p.1.castSucc.succ, p.2.castSucc.succ) k := by rfl

/-- Linear zero-boundary extension embedding `Grid2D h w c` into `Grid2D (h + 2) (w + 2) c`. -/
def extendInteriorDirichlet {h w c : ℕ} : Grid2D h w c →ₗ[ℝ] Grid2D (h + 2) (w + 2) c where
  toFun u p k :=
    if hi : 0 < p.1.1 ∧ p.1.1 < h + 1 then
      if hj : 0 < p.2.1 ∧ p.2.1 < w + 1 then
        u (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩) k
      else 0
    else 0
  map_add' _ _ := by ext p k; dsimp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by
    ext p k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp

theorem extendInteriorDirichlet_apply {h w c : ℕ} (u : Grid2D h w c)
    (p : Fin (h + 2) × Fin (w + 2)) (k : Fin c) :
    extendInteriorDirichlet u p k =
      if hi : 0 < p.1.1 ∧ p.1.1 < h + 1 then
        if hj : 0 < p.2.1 ∧ p.2.1 < w + 1 then
          u (⟨p.1.1 - 1, by omega⟩, ⟨p.2.1 - 1, by omega⟩) k
        else 0
      else 0 := by rfl

@[simp] theorem extendInteriorDirichlet_castSucc_succ {h w c : ℕ} (u : Grid2D h w c)
    (i : Fin h) (j : Fin w) (k : Fin c) :
    extendInteriorDirichlet u (i.castSucc.succ, j.castSucc.succ) k = u (i, j) k := by
  rw [extendInteriorDirichlet_apply]
  have hi : 0 < i.castSucc.succ.1 ∧ i.castSucc.succ.1 < h + 1 :=
    ⟨Nat.succ_pos _, Nat.succ_lt_succ i.isLt⟩
  have hj : 0 < j.castSucc.succ.1 ∧ j.castSucc.succ.1 < w + 1 :=
    ⟨Nat.succ_pos _, Nat.succ_lt_succ j.isLt⟩
  rw [dite_eq_left hi, dite_eq_left hj]; rfl

@[simp] theorem restrictInteriorGrid_extendInteriorDirichlet {h w c : ℕ} (u : Grid2D h w c) :
    restrictInteriorGrid (extendInteriorDirichlet u) = u := by
  ext ⟨i, j⟩ k; simp [restrictInteriorGrid_apply]

theorem extendInteriorDirichlet_of_isBoundaryNode {h w c : ℕ} (u : Grid2D h w c)
    {p : Fin (h + 2) × Fin (w + 2)} (hp : IsBoundaryNode p) (k : Fin c) :
    extendInteriorDirichlet u p k = 0 := by
  rw [extendInteriorDirichlet_apply, isBoundaryNode_iff] at *
  split_ifs with hi hj
  · exfalso; omega
  · rfl
  · rfl

/-- Zero-boundary extension always satisfies `VanishesOnBoundary` on `(h + 2) × (w + 2)`. -/
theorem vanishesOnBoundary_extendInteriorDirichlet {h w c : ℕ} (u : Grid2D h w c) :
    VanishesOnBoundary (extendInteriorDirichlet u) :=
  (vanishesOnBoundary_iff _).mpr fun _ hp k ↦ extendInteriorDirichlet_of_isBoundaryNode u hp k

/-- Evaluating `padGrid2D .dirichlet u` at `(i - 1, j - 1)` equals `extendInteriorDirichlet`. -/
theorem padGrid2D_dirichlet_sub_one_eq_extendInteriorDirichlet {h w c : ℕ} (u : Grid2D h w c)
    (i : Fin (h + 2)) (j : Fin (w + 2)) (k : Fin c) :
    padGrid2D .dirichlet u ((i.1 : ℤ) - 1) ((j.1 : ℤ) - 1) k =
      extendInteriorDirichlet u (i, j) k := by
  rw [extendInteriorDirichlet_apply]; dsimp only
  have hi_lt := i.isLt; have hj_lt := j.isLt
  split_ifs with hi hj
  · let i' : Fin h := ⟨i.1 - 1, by omega⟩
    let j' : Fin w := ⟨j.1 - 1, by omega⟩
    rw [show (i.1 : ℤ) - 1 = (i'.1 : ℤ) by dsimp [i']; omega,
      show (j.1 : ℤ) - 1 = (j'.1 : ℤ) by dsimp [j']; omega, padGrid2D_interior]
  · exact padGrid2D_dirichlet_eq_zero_of_outside u _ _ k (by omega)
  · exact padGrid2D_dirichlet_eq_zero_of_outside u _ _ k (by omega)

/-- Wrap an interior multigrid operator `W` onto `Grid2D (h + 2) (w + 2)`. -/
noncomputable def dirichletMgOp {h w cin cout : ℕ} (W : MgOperatorW h w cin cout) :
    Grid2D (h + 2) (w + 2) cin →ₗ[ℝ] Grid2D (h + 2) (w + 2) cout :=
  extendInteriorDirichlet.comp (W.toLinearMap.comp restrictInteriorGrid)

@[simp] theorem dirichletMgOp_apply {h w cin cout : ℕ} (W : MgOperatorW h w cin cout)
    (u : Grid2D (h + 2) (w + 2) cin) :
    dirichletMgOp W u = extendInteriorDirichlet (W.eval (restrictInteriorGrid u)) := by
  change extendInteriorDirichlet (W.toLinearMap (restrictInteriorGrid u)) = _
  rw [W.toLinearMap_apply]

/-- Every `dirichletMgOp W` output vanishes identically on the boundary for every input `u`. -/
theorem vanishesOnBoundary_dirichletMgOp {h w cin cout : ℕ} (W : MgOperatorW h w cin cout)
    (u : Grid2D (h + 2) (w + 2) cin) : VanishesOnBoundary (dirichletMgOp W u) := by
  rw [dirichletMgOp_apply]; exact vanishesOnBoundary_extendInteriorDirichlet _

/-- Construct an `MgNOArch (h + 2) (w + 2) cin n cout` wired from interior multigrid operators. -/
noncomputable def mkDirichletMgNOArch {h w cin n cout : ℕ}
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (hiddenSpecs : List (MgOperatorW h w n n × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)))
    (readoutW : MgOperatorW h w n cout) : MgNOArch (h + 2) (w + 2) cin n cout :=
  { firstLayer :=
      { mgOp := dirichletMgOp firstW, localMix := 0, bias := firstBias,
        useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
    hiddenLayers := hiddenSpecs.map fun s ↦
      { mgOp := dirichletMgOp s.1, localMix := s.2.1, bias := s.2.2,
        useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
    readoutOp := dirichletMgOp readoutW }

theorem mkDirichletMgNOArch_def {h w cin n cout : ℕ}
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (hiddenSpecs : List (MgOperatorW h w n n × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)))
    (readoutW : MgOperatorW h w n cout) :
    mkDirichletMgNOArch firstW firstBias hiddenSpecs readoutW =
      { firstLayer :=
          { mgOp := dirichletMgOp firstW, localMix := 0, bias := firstBias,
            useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
        hiddenLayers := hiddenSpecs.map fun s ↦
          { mgOp := dirichletMgOp s.1, localMix := s.2.1, bias := s.2.2,
            useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
        readoutOp := dirichletMgOp readoutW } := by rfl

/-- **Callback-Free Dirichlet `MgNO` Boundary Theorem**: any `mkDirichletMgNOArch` satisfies
`VanishesOnBoundary (M.eval dirichletMask u)` for every input `u`. -/
theorem vanishesOnBoundary_eval_dirichletConcrete {h w cin n cout : ℕ}
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (hiddenSpecs : List (MgOperatorW h w n n × Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)))
    (readoutW : MgOperatorW h w n cout) (u : Grid2D (h + 2) (w + 2) cin) :
    VanishesOnBoundary
      ((mkDirichletMgNOArch firstW firstBias hiddenSpecs readoutW).eval dirichletMask u) := by
  refine MgNOArch.vanishesOnBoundary_eval_of_b1_zero _ rfl ?_ rfl ?_ ?_ ?_
    (fun _ hp ↦ dirichletMask_of_isBoundaryNode hp) u
  · intro l hl; rw [mkDirichletMgNOArch_def] at hl
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩; rfl
  · exact vanishesOnBoundary_dirichletMgOp firstW
  · intro l hl v _; rw [mkDirichletMgNOArch_def] at hl
    rcases List.mem_map.mp hl with ⟨s, _, rfl⟩
    exact vanishesOnBoundary_dirichletMgOp s.1 v
  · exact fun v _ ↦ vanishesOnBoundary_dirichletMgOp readoutW v

private def grid3 (vc ve vd vk : ℝ) : Grid2D 3 3 1 := fun p _ ↦
  match p.1.1, p.2.1 with
  | 1, 1 => vc
  | 0, 1 | 1, 0 | 1, 2 | 2, 1 => ve
  | 0, 0 | 2, 2 => vd
  | _, _ => vk

private theorem conv2D_fivePt_apply {h w : ℕ} {K : Kernel2D 3 3 1 1} {c0 c1 : ℝ}
    (h11 : K 1 1 0 0 = c0) (h01 : K 0 1 0 0 = c1) (h21 : K 2 1 0 0 = c1)
    (h10 : K 1 0 0 0 = c1) (h12 : K 1 2 0 0 = c1) (h00 : K 0 0 0 0 = 0)
    (h02 : K 0 2 0 0 = 0) (h20 : K 2 0 0 0 = 0) (h22 : K 2 2 0 0 = 0)
    (g : Grid2D h w 1) (i : Fin h) (j : Fin w) :
    conv2D .dirichlet K g (i, j) 0 =
      c0 * g (i, j) 0 + c1 * (
        padGrid2D .dirichlet g ((i.1 : ℤ) - 1) (j.1 : ℤ) 0 +
        padGrid2D .dirichlet g ((i.1 : ℤ) + 1) (j.1 : ℤ) 0 +
        padGrid2D .dirichlet g (i.1 : ℤ) ((j.1 : ℤ) - 1) 0 +
        padGrid2D .dirichlet g (i.1 : ℤ) ((j.1 : ℤ) + 1) 0) := by
  have h2 : ∀ z : ℤ, z + 2 - 1 = z + 1 := fun _ ↦ by ring
  rw [conv2D_apply]
  simp only [Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, add_sub_cancel_right, h2,
    h00, h01, h02, h10, h11, h12, h20, h21, h22, zero_mul, zero_add, add_zero,
    padGrid2D_interior .dirichlet g i j 0]
  ring

private theorem conv2D_fivePt_grid3 {K : Kernel2D 3 3 1 1} {c0 c1 : ℝ}
    (h11 : K 1 1 0 0 = c0) (h01 : K 0 1 0 0 = c1) (h21 : K 2 1 0 0 = c1)
    (h10 : K 1 0 0 0 = c1) (h12 : K 1 2 0 0 = c1) (h00 : K 0 0 0 0 = 0)
    (h02 : K 0 2 0 0 = 0) (h20 : K 2 0 0 0 = 0) (h22 : K 2 2 0 0 = 0)
    (vc ve vd vk : ℝ) :
    conv2D .dirichlet K (grid3 vc ve vd vk) =
      grid3 (c0 * vc + 4 * c1 * ve) (c0 * ve + c1 * (vc + vd + vk))
        (c0 * vd + 2 * c1 * ve) (c0 * vk + 2 * c1 * ve) := by
  let g := grid3 vc ve vd vk
  have hn1l : ∀ s, padGrid2D .dirichlet g (-1) s 0 = 0 := fun s ↦
    padGrid2D_dirichlet_eq_zero_of_outside g (-1) s 0 (by omega)
  have h3l : ∀ s, padGrid2D .dirichlet g 3 s 0 = 0 := fun s ↦
    padGrid2D_dirichlet_eq_zero_of_outside g 3 s 0 (by omega)
  have hn1r : ∀ r, padGrid2D .dirichlet g r (-1) 0 = 0 := fun r ↦
    padGrid2D_dirichlet_eq_zero_of_outside g r (-1) 0 (by omega)
  have h3r : ∀ r, padGrid2D .dirichlet g r 3 0 = 0 := fun r ↦
    padGrid2D_dirichlet_eq_zero_of_outside g r 3 0 (by omega)
  have hp00 : padGrid2D .dirichlet g 0 0 0 = vd := padGrid2D_interior .dirichlet g 0 0 0
  have hp01 : padGrid2D .dirichlet g 0 1 0 = ve := padGrid2D_interior .dirichlet g 0 1 0
  have hp02 : padGrid2D .dirichlet g 0 2 0 = vk := padGrid2D_interior .dirichlet g 0 2 0
  have hp10 : padGrid2D .dirichlet g 1 0 0 = ve := padGrid2D_interior .dirichlet g 1 0 0
  have hp11 : padGrid2D .dirichlet g 1 1 0 = vc := padGrid2D_interior .dirichlet g 1 1 0
  have hp12 : padGrid2D .dirichlet g 1 2 0 = ve := padGrid2D_interior .dirichlet g 1 2 0
  have hp20 : padGrid2D .dirichlet g 2 0 0 = vk := padGrid2D_interior .dirichlet g 2 0 0
  have hp21 : padGrid2D .dirichlet g 2 1 0 = ve := padGrid2D_interior .dirichlet g 2 1 0
  have hp22 : padGrid2D .dirichlet g 2 2 0 = vd := padGrid2D_interior .dirichlet g 2 2 0
  ext ⟨i, j⟩ k; rw [Fin.eq_zero k, conv2D_fivePt_apply h11 h01 h21 h10 h12 h00 h02 h20 h22 g i j]
  fin_cases i <;> fin_cases j <;>
    simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_sub, zero_add, sub_self,
      show (1 : ℤ) + 1 = 2 by rfl, show (2 : ℤ) - 1 = 1 by rfl, show (2 : ℤ) + 1 = 3 by rfl,
      hn1l, h3l, hn1r, h3r, hp00, hp01, hp02, hp10, hp11, hp12, hp20, hp21, hp22, g, grid3] <;>
    ring

private theorem dirichletPoissonTwoLevelVCycle_unit_eval :
    dirichletPoissonTwoLevelVCycle.evalZeroInit (fun _ _ ↦ 1) =
      grid3 (234484 / 262144) (176848 / 262144) (124682 / 262144) (147962 / 262144) := by
  have hRich := conv2D_fivePt_grid3 (K := richardsonPoissonKernel2D) (c0 := 12 / 64)
    (c1 := 1 / 64) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simp)
  have hLap := conv2D_fivePt_grid3 (K := dirichletPoissonKernel2D) (c0 := 4) (c1 := -1)
    (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  have hsub : ∀ vc ve vd vk vc' ve' vd' vk' : ℝ,
      grid3 vc ve vd vk - grid3 vc' ve' vd' vk' =
        grid3 (vc - vc') (ve - ve') (vd - vd') (vk - vk') := by
    intro _ _ _ _ _ _ _ _; ext ⟨i, j⟩ _; fin_cases i <;> fin_cases j <;> simp [grid3]
  have hf : (fun _ _ ↦ (1 : ℝ) : Grid2D 3 3 1) = grid3 1 1 1 1 := by
    ext ⟨i, j⟩ _; fin_cases i <;> fin_cases j <;> simp [grid3]
  rw [MgCycleLevels.evalZeroInit_def, dirichletPoissonTwoLevelVCycle_def, MgCycleLevels.eval_fine]
  dsimp only; simp only [MgCycleLevels.eval_coarsest, mgSmoothIter_cons, mgSmoothIter_nil]
  have huPre : mgSmoothStep .dirichlet dirichletPoissonKernel2D richardsonPoissonKernel2D
      (fun _ _ ↦ 1) 0 = grid3 (16 / 64) (15 / 64) (14 / 64) (14 / 64) := by
    rw [mgSmoothStep_def, conv2D_zero_grid, sub_zero, zero_add, hf, hRich]; norm_num
  have hrPre : (fun _ _ ↦ (1 : ℝ)) - conv2D .dirichlet dirichletPoissonKernel2D
      (grid3 (16 / 64) (15 / 64) (14 / 64) (14 / 64)) =
      grid3 (60 / 64) (48 / 64) (38 / 64) (38 / 64) := by rw [hf, hLap, hsub]; norm_num
  have hfC : conv2DStride2 .dirichlet 0 1 1 bilinearTransferKernel2D
      (grid3 (60 / 64) (48 / 64) (38 / 64) (38 / 64)) = fun _ _ ↦ (97 / 32 : ℝ) := by
    ext ⟨i, j⟩ k; rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, conv2DStride2_apply]
    simp only [Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, sub_zero,
      bilinearTransferKernel2D_apply, zero_mul, add_zero]
    simp only [show (0 : ℤ) = ((0 : Fin 3).1 : ℤ) by rfl,
      show (1 : ℤ) = ((1 : Fin 3).1 : ℤ) by rfl, show (2 : ℤ) = ((2 : Fin 3).1 : ℤ) by rfl,
      padGrid2D_interior]
    simp [grid3]; norm_num
  have h1step : ∀ v u : ℝ,
      mgSmoothStep .dirichlet dirichletPoissonKernel2D richardsonPoissonKernel2D
        (fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ v) (fun _ _ ↦ u) =
        fun _ _ ↦ u + (12 / 64 : ℝ) * (v - 4 * u) := by
    intro v u; ext ⟨i, j⟩ k; rw [Fin.eq_zero i, Fin.eq_zero j, Fin.eq_zero k, mgSmoothStep_apply]
    have hL1 : conv2D .dirichlet dirichletPoissonKernel2D
        (fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ u) (0, 0) 0 = 4 * u := by
      rw [conv2D_fivePt_apply (c0 := 4) (c1 := -1) (by simp) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, zero_add]
      repeat rw [padGrid2D_dirichlet_eq_zero_of_outside _ _ _ 0 (by omega)]
      ring
    have hR1 : conv2D .dirichlet richardsonPoissonKernel2D
        ((fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ v) -
          conv2D .dirichlet dirichletPoissonKernel2D (fun _ _ ↦ u)) (0, 0) 0 =
        (12 / 64 : ℝ) * (v - 4 * u) := by
      rw [conv2D_fivePt_apply (c0 := 12 / 64) (c1 := 1 / 64) (by simp) (by simp) (by simp)
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      simp only [Fin.val_zero, Nat.cast_zero, zero_sub, zero_add]
      repeat rw [padGrid2D_dirichlet_eq_zero_of_outside _ _ _ 0 (by omega)]
      change (12 / 64 : ℝ) *
        (v - conv2D .dirichlet dirichletPoissonKernel2D (fun _ _ ↦ u) (0, 0) 0) + _ = _
      rw [hL1]; ring
    rw [hR1]
  have huC2 :
      mgSmoothStep (h := 1) (w := 1) .dirichlet dirichletPoissonKernel2D
        richardsonPoissonKernel2D (fun _ _ ↦ (97 / 32 : ℝ))
        (mgSmoothStep (h := 1) (w := 1) .dirichlet dirichletPoissonKernel2D
          richardsonPoissonKernel2D (fun _ _ ↦ (97 / 32 : ℝ)) 0) =
        fun _ _ ↦ (1455 / 2048 : ℝ) := by
    have hz : (0 : Grid2D 1 1 1) = fun _ _ ↦ 0 := rfl
    rw [hz, h1step (97 / 32) 0, h1step (97 / 32)]; ext _ _; norm_num
  have huProl : grid3 (16 / 64) (15 / 64) (14 / 64) (14 / 64) +
      convTranspose2DStride2 .dirichlet 0 3 3 bilinearTransferKernel2D
        (fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (1455 / 2048 : ℝ)) =
      grid3 (1967 / 2048) (2415 / 4096) (896 / 4096) (2351 / 4096) := by
    ext ⟨i, j⟩ k; rw [Fin.eq_zero k]
    change grid3 (16 / 64) (15 / 64) (14 / 64) (14 / 64) (i, j) 0 +
      convTranspose2DStride2 .dirichlet 0 3 3 bilinearTransferKernel2D
        (fun _ _ ↦ 1455 / 2048) (i, j) 0 = _
    rw [convTranspose2DStride2_dirichlet_apply]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, sub_zero]
    fin_cases i <;> fin_cases j <;> simp [bilinearTransferKernel2D_apply, grid3] <;> norm_num
  have hfin : mgSmoothStep .dirichlet dirichletPoissonKernel2D richardsonPoissonKernel2D
      (fun _ _ ↦ 1) (grid3 (1967 / 2048) (2415 / 4096) (896 / 4096) (2351 / 4096)) =
      grid3 (234484 / 262144) (176848 / 262144) (124682 / 262144) (147962 / 262144) := by
    rw [mgSmoothStep_def, hf, hLap, hsub, hRich]
    ext ⟨i, j⟩ k; rw [Fin.eq_zero k]; dsimp only [Pi.add_apply]
    fin_cases i <;> fin_cases j <;> simp [grid3] <;> norm_num
  rw [huPre, hrPre, hfC, huC2, huProl, hfin]

/-- Concrete non-degenerate `5 × 5` multi-layer `MgNOArch` built from
`dirichletPoissonTwoLevelVCycle` (`3 × 3 → 1 × 1` interior V-cycle) whose output on `u = 1`
satisfies homogeneous Dirichlet boundary conditions while taking a strictly positive value at the
center node `(2, 2)`. -/
theorem exists_dirichletPoissonTwoLevel_mgno_pos_interior :
    ∃ M : MgNOArch 5 5 1 1 1,
      M.numHiddenLayers = 2 ∧
      (∀ v : Grid2D 5 5 1, VanishesOnBoundary (M.eval dirichletMask v)) ∧
      0 < M.eval dirichletMask (fun _ _ ↦ 1) (2, 2) 0 := by
  let W2 : MgOperatorW 3 3 1 1 := .direct dirichletPoissonTwoLevelVCycle
  let Wpos : MgOperatorW 3 3 1 1 := .direct (.coarsest .dirichlet 0 [richardsonPoissonKernel2D])
  let M : MgNOArch 5 5 1 1 1 := mkDirichletMgNOArch W2 0 [(Wpos, 1, 0)] Wpos
  refine ⟨M, ?_, vanishesOnBoundary_eval_dirichletConcrete W2 0 [(Wpos, 1, 0)] Wpos, ?_⟩
  · dsimp [M, mkDirichletMgNOArch]; rw [MgNOArch.numHiddenLayers_def]; rfl
  · have hWpos : ∀ g : Grid2D 3 3 1,
        Wpos.eval g = conv2D .dirichlet richardsonPoissonKernel2D g :=
      fun g ↦ by ext ⟨i, j⟩ k; simp [Wpos, mgSmoothStep_apply]
    have hRich_nn : ∀ {g : Grid2D 3 3 1}, (∀ p k, 0 ≤ g p k) →
        ∀ p k, 0 ≤ conv2D .dirichlet richardsonPoissonKernel2D g p k := by
      intro g hgnn ⟨i, j⟩ o; rw [conv2D_apply]
      refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun k _ ↦
        mul_nonneg (by rw [richardsonPoissonKernel2D_apply]; split <;> positivity) ?_
      by_cases hi : 0 ≤ (i.1 : ℤ) + (a.1 : ℤ) - 1 ∧ (i.1 : ℤ) + (a.1 : ℤ) - 1 < 3
      · by_cases hj : 0 ≤ (j.1 : ℤ) + (b.1 : ℤ) - 1 ∧ (j.1 : ℤ) + (b.1 : ℤ) - 1 < 3
        · let i' : Fin 3 := ⟨((i.1 : ℤ) + (a.1 : ℤ) - 1).toNat, by omega⟩
          let j' : Fin 3 := ⟨((j.1 : ℤ) + (b.1 : ℤ) - 1).toNat, by omega⟩
          rw [show (i.1 : ℤ) + (a.1 : ℤ) - 1 = (i'.1 : ℤ) by dsimp [i']; omega,
            show (j.1 : ℤ) + (b.1 : ℤ) - 1 = (j'.1 : ℤ) by dsimp [j']; omega, padGrid2D_interior]
          exact hgnn (i', j') k
        · rw [padGrid2D_dirichlet_eq_zero_of_outside g _ _ k (by omega)]
      · rw [padGrid2D_dirichlet_eq_zero_of_outside g _ _ k (by omega)]
    have hRich_pos : ∀ {g : Grid2D 3 3 1}, (∀ p k, 0 ≤ g p k) → 0 < g (1, 1) 0 →
        0 < conv2D .dirichlet richardsonPoissonKernel2D g (1, 1) 0 := by
      intro g hgnn hg11
      rw [conv2D_fivePt_apply (c0 := 12 / 64) (c1 := 1 / 64) (by simp) (by simp) (by simp)
          (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        show ((1 : Fin 3).1 : ℤ) - 1 = ((0 : Fin 3).1 : ℤ) by rfl,
        show ((1 : Fin 3).1 : ℤ) + 1 = ((2 : Fin 3).1 : ℤ) by rfl,
        padGrid2D_interior .dirichlet g 0 1 0, padGrid2D_interior .dirichlet g 2 1 0,
        padGrid2D_interior .dirichlet g 1 0 0, padGrid2D_interior .dirichlet g 1 2 0]
      linarith [hgnn (0, 1) 0, hgnn (2, 1) 0, hgnn (1, 0) 0, hgnn (1, 2) 0]
    have hgelu_nn : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ gelu x := fun hx ↦
      hx.eq_or_lt.elim (fun h ↦ by rw [← h, gelu_zero]) fun h ↦ (gelu_pos_of_pos h).le
    have hc_pos : 0 < W2.eval (fun _ _ ↦ 1) (1, 1) 0 := by
      rw [MgOperatorW.eval_direct, dirichletPoissonTwoLevelVCycle_unit_eval]; simp [grid3]
    have hW2_nn : ∀ p k, 0 ≤ W2.eval (fun _ _ ↦ 1) p k := by
      rintro ⟨i, j⟩ k
      rw [Fin.eq_zero k, MgOperatorW.eval_direct, dirichletPoissonTwoLevelVCycle_unit_eval]
      fin_cases i <;> fin_cases j <;> simp [grid3] <;> norm_num
    have hext22 : ∀ g : Grid2D 3 3 1, extendInteriorDirichlet g (2, 2) 0 = g (1, 1) 0 :=
      fun g ↦ extendInteriorDirichlet_castSucc_succ g 1 1 0
    dsimp [M, mkDirichletMgNOArch]
    rw [MgNOArch.eval_def, MgNOArch.evalWithAct_def, MgNOArch.finalHiddenWithAct_def]
    dsimp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    let l1 : MgNOLayer 5 5 1 1 :=
      { mgOp := dirichletMgOp W2, localMix := 0, bias := 0,
        useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
    let l2 : MgNOLayer 5 5 1 1 :=
      { mgOp := dirichletMgOp Wpos, localMix := 1, bias := 0,
        useLayerNorm := false, lnEps := 1, lnGamma := 1, lnBeta := 0 }
    set h1 := l1.eval gelu dirichletMask (fun _ _ ↦ 1)
    have hh1_nn : ∀ p k, 0 ≤ h1 p k := fun p k ↦ by
      dsimp [h1]; rw [l1.eval_of_useLayerNorm_false rfl, applyGridAct_apply]
      simp only [l1, channelMix_zero_matrix, biasGrid_zero_bias, add_zero, dirichletMgOp_apply]
      refine hgelu_nn ?_; rw [extendInteriorDirichlet_apply]; split_ifs
      exacts [hW2_nn _ k, le_rfl, le_rfl]
    have hh1_pos : 0 < h1 (2, 2) 0 := by
      dsimp [h1]; rw [l1.eval_of_useLayerNorm_false rfl, applyGridAct_apply]
      simp only [l1, channelMix_zero_matrix, biasGrid_zero_bias, add_zero, dirichletMgOp_apply]
      have hr : restrictInteriorGrid (fun (_ : Fin 5 × Fin 5) (_ : Fin 1) ↦ (1 : ℝ)) =
          fun _ _ ↦ 1 := rfl
      rw [hr, hext22]; exact gelu_pos_of_pos hc_pos
    set h2 := l2.eval gelu dirichletMask h1
    have hh2_nn : ∀ p k, 0 ≤ h2 p k := fun p k ↦ by
      dsimp [h2]; rw [l2.eval_of_useLayerNorm_false rfl, applyGridAct_apply]
      simp only [l2, biasGrid_zero_bias, Pi.add_apply, dirichletMgOp_apply]
      change 0 ≤ gelu (_ + channelMix 1 h1 p k + 0); rw [add_zero]
      refine hgelu_nn (add_nonneg ?_ ?_)
      · rw [extendInteriorDirichlet_apply]; split_ifs
        · rw [hWpos]
          exact hRich_nn (fun q l ↦ hh1_nn (q.1.castSucc.succ, q.2.castSucc.succ) l) _ k
        exacts [le_rfl, le_rfl]
      · rw [channelMix_apply, Fin.eq_zero k]
        simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul]; exact hh1_nn p 0
    have hh2_pos : 0 < h2 (2, 2) 0 := by
      dsimp [h2]; rw [l2.eval_of_useLayerNorm_false rfl, applyGridAct_apply]
      simp only [l2, biasGrid_zero_bias, Pi.add_apply, dirichletMgOp_apply]
      change 0 < gelu (extendInteriorDirichlet (Wpos.eval (restrictInteriorGrid h1)) (2, 2) 0 +
        channelMix 1 h1 (2, 2) 0 + 0)
      rw [hext22, hWpos, channelMix_apply]
      simp only [Fin.sum_univ_one, Matrix.one_apply_eq, one_mul, add_zero]
      exact gelu_pos_of_pos (add_pos (hRich_pos
        (fun q l ↦ hh1_nn (q.1.castSucc.succ, q.2.castSucc.succ) l) hh1_pos) hh1_pos)
    change 0 < dirichletMgOp Wpos h2 (2, 2) 0; rw [dirichletMgOp_apply, hext22, hWpos]
    exact hRich_pos (fun q l ↦ hh2_nn (q.1.castSucc.succ, q.2.castSucc.succ) l) hh2_pos

end DirichletWiring


/-! ### 3. Homogeneous Neumann Discretization Wiring -/

section NeumannWiring

/-- Exact identification between `padGrid2D .neumann` and symmetric reflection indexing
`neumannReflectIdx` on nonempty grids. -/
theorem padGrid2D_neumann_eq_neumannReflectIdx {h w c : ℕ} [NeZero h] [NeZero w]
    (u : Grid2D h w c) (r s : ℤ) (k : Fin c) :
    padGrid2D .neumann u r s k = u (neumannReflectIdx h r, neumannReflectIdx w s) k := by
  rw [padGrid2D_neumann_eq (NeZero.pos h) (NeZero.pos w)]
  refine congrArg (fun p ↦ u p k) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · exact (neumannReflectIdx_val h r).symm
  · exact (neumannReflectIdx_val w s).symm

/-- Top ghost-cell zero-flux law: `padGrid2D .neumann v (-1) s k = padGrid2D .neumann v 0 s k`. -/
theorem padGrid2D_neumann_neg_one_row {h w c : ℕ} [NeZero h] [NeZero w]
    (v : Grid2D h w c) (s : ℤ) (k : Fin c) :
    padGrid2D .neumann v (-1) s k = padGrid2D .neumann v 0 s k := by
  rw [padGrid2D_neumann_eq_neumannReflectIdx, padGrid2D_neumann_eq_neumannReflectIdx,
    neumannReflectIdx_neg_one]
  have h0 : (0 : ℤ) = ((⟨0, NeZero.pos h⟩ : Fin h).1 : ℤ) := rfl
  rw [h0, neumannReflectIdx_natCast_fin]

/-- Bottom ghost-cell zero-flux law:
`padGrid2D .neumann v h s k = padGrid2D .neumann v (h - 1) s k`. -/
theorem padGrid2D_neumann_height_row {h w c : ℕ} [NeZero h] [NeZero w]
    (v : Grid2D h w c) (s : ℤ) (k : Fin c) :
    padGrid2D .neumann v (h : ℤ) s k = padGrid2D .neumann v ((h : ℤ) - 1) s k := by
  rw [padGrid2D_neumann_eq_neumannReflectIdx, padGrid2D_neumann_eq_neumannReflectIdx,
    neumannReflectIdx_natCast_self]
  have hh1 : ((h : ℤ) - 1) =
      ((⟨h - 1, Nat.sub_lt (NeZero.pos h) zero_lt_one⟩ : Fin h).1 : ℤ) := by
    dsimp; have := NeZero.pos h; omega
  rw [hh1, neumannReflectIdx_natCast_fin]

/-- Left ghost-cell zero-flux law:
`padGrid2D .neumann v r (-1) k = padGrid2D .neumann v r 0 k`. -/
theorem padGrid2D_neumann_neg_one_col {h w c : ℕ} [NeZero h] [NeZero w]
    (v : Grid2D h w c) (r : ℤ) (k : Fin c) :
    padGrid2D .neumann v r (-1) k = padGrid2D .neumann v r 0 k := by
  rw [padGrid2D_neumann_eq_neumannReflectIdx, padGrid2D_neumann_eq_neumannReflectIdx,
    neumannReflectIdx_neg_one]
  have w0 : (0 : ℤ) = ((⟨0, NeZero.pos w⟩ : Fin w).1 : ℤ) := rfl
  rw [w0, neumannReflectIdx_natCast_fin]

/-- Right ghost-cell zero-flux law:
`padGrid2D .neumann v r w k = padGrid2D .neumann v r (w - 1) k`. -/
theorem padGrid2D_neumann_width_col {h w c : ℕ} [NeZero h] [NeZero w]
    (v : Grid2D h w c) (r : ℤ) (k : Fin c) :
    padGrid2D .neumann v r (w : ℤ) k = padGrid2D .neumann v r ((w : ℤ) - 1) k := by
  rw [padGrid2D_neumann_eq_neumannReflectIdx, padGrid2D_neumann_eq_neumannReflectIdx,
    neumannReflectIdx_natCast_self]
  have hw1 : ((w : ℤ) - 1) =
      ((⟨w - 1, Nat.sub_lt (NeZero.pos w) zero_lt_one⟩ : Fin w).1 : ℤ) := by
    dsimp; have := NeZero.pos w; omega
  rw [hw1, neumannReflectIdx_natCast_fin]

/-- Linear zero-flux ghost-cell extension mapping an `h × w` interior grid (`h, w ≥ 1`) onto
`Grid2D (h + 2) (w + 2) c` via symmetric reflection `neumannReflectIdx` at `(i - 1, j - 1)`. -/
def extendInteriorNeumannReflect {h w c : ℕ} [NeZero h] [NeZero w] :
    Grid2D h w c →ₗ[ℝ] Grid2D (h + 2) (w + 2) c where
  toFun u p k :=
    u (neumannReflectIdx h ((p.1.1 : ℤ) - 1), neumannReflectIdx w ((p.2.1 : ℤ) - 1)) k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem extendInteriorNeumannReflect_apply {h w c : ℕ} [NeZero h] [NeZero w]
    (u : Grid2D h w c) (p : Fin (h + 2) × Fin (w + 2)) (k : Fin c) :
    extendInteriorNeumannReflect u p k =
      u (neumannReflectIdx h ((p.1.1 : ℤ) - 1), neumannReflectIdx w ((p.2.1 : ℤ) - 1)) k := by rfl

/-- Exact identification between `extendInteriorNeumannReflect u (i, j) k` and
`padGrid2D .neumann u ((i.1 : ℤ) - 1) ((j.1 : ℤ) - 1) k`. -/
theorem extendInteriorNeumannReflect_eq_padGrid2D {h w c : ℕ} [NeZero h] [NeZero w]
    (u : Grid2D h w c) (i : Fin (h + 2)) (j : Fin (w + 2)) (k : Fin c) :
    extendInteriorNeumannReflect u (i, j) k =
      padGrid2D .neumann u ((i.1 : ℤ) - 1) ((j.1 : ℤ) - 1) k := by
  rw [extendInteriorNeumannReflect_apply, padGrid2D_neumann_eq_neumannReflectIdx]

@[simp] theorem extendInteriorNeumannReflect_castSucc_succ {h w c : ℕ} [NeZero h] [NeZero w]
    (u : Grid2D h w c) (i : Fin h) (j : Fin w) (k : Fin c) :
    extendInteriorNeumannReflect u (i.castSucc.succ, j.castSucc.succ) k = u (i, j) k := by
  rw [extendInteriorNeumannReflect_apply]
  have hi : ((i.castSucc.succ).1 : ℤ) - 1 = (i.1 : ℤ) := by simp
  have hj : ((j.castSucc.succ).1 : ℤ) - 1 = (j.1 : ℤ) := by simp
  rw [hi, hj, neumannReflectIdx_natCast_fin, neumannReflectIdx_natCast_fin]

@[simp] theorem restrictInteriorGrid_extendInteriorNeumannReflect {h w c : ℕ}
    [NeZero h] [NeZero w] (u : Grid2D h w c) :
    restrictInteriorGrid (extendInteriorNeumannReflect u) = u := by
  ext ⟨i, j⟩ k; simp [restrictInteriorGrid_apply]

/-- Every `extendInteriorNeumannReflect u` satisfies `HasZeroNormalDiff` on `(h + 2) × (w + 2)`.
-/
theorem hasZeroNormalDiff_extendInteriorNeumannReflect {h w c : ℕ} [NeZero h] [NeZero w]
    (u : Grid2D h w c) : HasZeroNormalDiff (extendInteriorNeumannReflect u) := by
  have hh0 : 0 < h := NeZero.pos h
  have hw0 : 0 < w := NeZero.pos w
  rw [hasZeroNormalDiff_iff_edges (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j k
    simp only [extendInteriorNeumannReflect_apply, Nat.cast_zero, zero_sub, Nat.cast_one,
      sub_self, neumannReflectIdx_neg_one]
    rw [show (0 : ℤ) = ((⟨0, hh0⟩ : Fin h).1 : ℤ) by rfl, neumannReflectIdx_natCast_fin]
  · intro j k
    simp only [extendInteriorNeumannReflect_apply]
    rw [show (((h + 2 - 1 : ℕ) : ℤ) - 1) = (h : ℤ) by omega,
      show (((h + 2 - 2 : ℕ) : ℤ) - 1) = ((⟨h - 1, by omega⟩ : Fin h).1 : ℤ) by dsimp; omega,
      neumannReflectIdx_natCast_self, neumannReflectIdx_natCast_fin]
  · intro i k
    simp only [extendInteriorNeumannReflect_apply, Nat.cast_zero, zero_sub, Nat.cast_one,
      sub_self, neumannReflectIdx_neg_one]
    rw [show (0 : ℤ) = ((⟨0, hw0⟩ : Fin w).1 : ℤ) by rfl, neumannReflectIdx_natCast_fin]
  · intro i k
    simp only [extendInteriorNeumannReflect_apply]
    rw [show (((w + 2 - 1 : ℕ) : ℤ) - 1) = (w : ℤ) by omega,
      show (((w + 2 - 2 : ℕ) : ℤ) - 1) = ((⟨w - 1, by omega⟩ : Fin w).1 : ℤ) by dsimp; omega,
      neumannReflectIdx_natCast_self, neumannReflectIdx_natCast_fin]

/-- Wrap an interior `.neumann` multigrid operator `W` onto `Grid2D (h + 2) (w + 2)`. -/
noncomputable def neumannReflectMgOp {h w cin cout : ℕ} [NeZero h] [NeZero w]
    (W : MgOperatorW h w cin cout) :
    Grid2D (h + 2) (w + 2) cin →ₗ[ℝ] Grid2D (h + 2) (w + 2) cout :=
  extendInteriorNeumannReflect.comp (W.toLinearMap.comp restrictInteriorGrid)

@[simp] theorem neumannReflectMgOp_apply {h w cin cout : ℕ} [NeZero h] [NeZero w]
    (W : MgOperatorW h w cin cout) (u : Grid2D (h + 2) (w + 2) cin) :
    neumannReflectMgOp W u = extendInteriorNeumannReflect (W.eval (restrictInteriorGrid u)) := by
  change extendInteriorNeumannReflect (W.toLinearMap (restrictInteriorGrid u)) = _
  rw [W.toLinearMap_apply]

theorem hasZeroNormalDiff_neumannReflectMgOp {h w cin cout : ℕ} [NeZero h] [NeZero w]
    (W : MgOperatorW h w cin cout) (u : Grid2D (h + 2) (w + 2) cin) :
    HasZeroNormalDiff (neumannReflectMgOp W u) := by
  rw [neumannReflectMgOp_apply]; exact hasZeroNormalDiff_extendInteriorNeumannReflect _

/-- Construct an `MgNOArch (h + 2) (w + 2) cin n cout` wired from `.neumann` multigrid ops. -/
noncomputable def mkNeumannMgNOArch {h w cin n cout : ℕ} [NeZero h] [NeZero w]
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (firstUseLN : Bool) (firstEps : ℝ) (firstGamma firstBeta : Fin n → ℝ)
    (hiddenLayers : List (ConcreteMgNOLayer h w n n))
    (readoutW : MgOperatorW h w n cout) : MgNOArch (h + 2) (w + 2) cin n cout :=
  { firstLayer :=
      { mgOp := neumannReflectMgOp firstW, localMix := 0, bias := firstBias,
        useLayerNorm := firstUseLN, lnEps := firstEps, lnGamma := firstGamma,
        lnBeta := firstBeta }
    hiddenLayers := hiddenLayers.map fun l ↦
      { mgOp := neumannReflectMgOp l.mgW, localMix := l.localMix, bias := l.bias,
        useLayerNorm := l.useLayerNorm, lnEps := l.lnEps, lnGamma := l.lnGamma,
        lnBeta := l.lnBeta }
    readoutOp := neumannReflectMgOp readoutW }

theorem mkNeumannMgNOArch_def {h w cin n cout : ℕ} [NeZero h] [NeZero w]
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (firstUseLN : Bool) (firstEps : ℝ) (firstGamma firstBeta : Fin n → ℝ)
    (hiddenLayers : List (ConcreteMgNOLayer h w n n))
    (readoutW : MgOperatorW h w n cout) :
    mkNeumannMgNOArch firstW firstBias firstUseLN firstEps firstGamma firstBeta
        hiddenLayers readoutW =
      { firstLayer :=
          { mgOp := neumannReflectMgOp firstW, localMix := 0, bias := firstBias,
            useLayerNorm := firstUseLN, lnEps := firstEps, lnGamma := firstGamma,
            lnBeta := firstBeta }
        hiddenLayers := hiddenLayers.map fun l ↦
          { mgOp := neumannReflectMgOp l.mgW, localMix := l.localMix, bias := l.bias,
            useLayerNorm := l.useLayerNorm, lnEps := l.lnEps, lnGamma := l.lnGamma,
            lnBeta := l.lnBeta }
        readoutOp := neumannReflectMgOp readoutW } := by rfl

/-- **Callback-Free Neumann `MgNO` Boundary Theorem**: any `mkNeumannMgNOArch` satisfies
`HasZeroNormalDiff (M.eval (fun _ ↦ 1) u)` for every input `u` with or without LayerNorm. -/
theorem hasZeroNormalDiff_eval_neumannReflectConcrete {h w cin n cout : ℕ} [NeZero h] [NeZero w]
    (firstW : MgOperatorW h w cin n) (firstBias : Fin n → ℝ)
    (firstUseLN : Bool) (firstEps : ℝ) (firstGamma firstBeta : Fin n → ℝ)
    (hiddenLayers : List (ConcreteMgNOLayer h w n n))
    (readoutW : MgOperatorW h w n cout) (u : Grid2D (h + 2) (w + 2) cin) :
    HasZeroNormalDiff
      ((mkNeumannMgNOArch firstW firstBias firstUseLN firstEps firstGamma firstBeta
        hiddenLayers readoutW).eval (fun _ ↦ 1) u) := by
  refine MgNOArch.hasZeroNormalDiff_eval_of_b1_zero _ rfl
    (fun v ↦ hasZeroNormalDiff_neumannReflectMgOp firstW v) ?_
    (fun v _ ↦ hasZeroNormalDiff_neumannReflectMgOp readoutW v) u
  intro l hl v _; rw [mkNeumannMgNOArch_def] at hl
  rcases List.mem_map.mp hl with ⟨cl, _, rfl⟩
  exact hasZeroNormalDiff_neumannReflectMgOp cl.mgW v

private theorem layerNormGrid2D_zero_grid (h w c : ℕ) (ε : ℝ) (γ : Fin c → ℝ) :
    layerNormGrid2D (h := h) (w := w) ε γ 0 0 = 0 := by
  ext p k
  rw [layerNormGrid2D_apply, NeuralNetwork.layerNormVec_apply]
  have hx : (WithLp.toLp 2 ((0 : Grid2D h w c) p)) = 0 := rfl
  have hmean : (∑ i : Fin c, (0 : EuclideanSpace ℝ (Fin c)) i) / (c : ℝ) = 0 := by simp
  rw [hx, PiLp.zero_apply, Pi.zero_apply, add_zero, sub_eq_add_neg]
  change γ k * ((0 + -NeuralNetwork.seqSampleMean (0 : EuclideanSpace ℝ (Fin c))) /
    Real.sqrt (NeuralNetwork.seqSampleVar (0 : EuclideanSpace ℝ (Fin c)) + ε)) = 0
  rw [NeuralNetwork.seqSampleMean_def, hmean, neg_zero, add_zero, zero_div, mul_zero]

private theorem conv2D_centerId_eq (bc : BoundaryCond) {h w c : ℕ} (v : Grid2D h w c) :
    conv2D bc (fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then (1 : ℝ) else 0) v = v := by
  ext ⟨i, j⟩ o
  rw [conv2D_apply, Finset.sum_eq_single 1, Finset.sum_eq_single 1, Finset.sum_eq_single o]
  · simp only [and_self, ↓reduceIte, one_mul, Fin.val_one, Nat.cast_one, add_sub_cancel_right]
    exact padGrid2D_interior bc v i j o
  · intro k _ hk; simp [Ne.symm hk]
  · intro ho; exact absurd (Finset.mem_univ o) ho
  · intro b _ hb; exact Finset.sum_eq_zero fun k _ ↦ by simp [hb]
  · intro hb; exact absurd (Finset.mem_univ (1 : Fin 3)) hb
  · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [ha]
  · intro ha; exact absurd (Finset.mem_univ (1 : Fin 3)) ha

private theorem coarsest_centerId_eval (bc : BoundaryCond) {h w c : ℕ} (v : Grid2D h w c) :
    (MgOperatorW.direct (.coarsest bc 0
      [fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then (1 : ℝ) else 0])).eval v = v := by
  simp only [MgOperatorW.eval_direct, MgCycleLevels.evalZeroInit_def,
    MgCycleLevels.eval_coarsest, mgSmoothIter_cons, mgSmoothIter_nil, mgSmoothStep_def,
    conv2D_zero_grid, sub_zero, zero_add]
  exact conv2D_centerId_eq bc v

/-- Concrete LayerNorm-enabled (`useLayerNorm = true`) multi-channel Neumann `MgNOArch` on `4 × 4`
satisfying `HasZeroNormalDiff` for every input with strictly positive output on `0`. -/
theorem exists_neumann_layerNorm_mgno_nonzero :
    ∃ M : MgNOArch 4 4 2 2 2,
      M.firstLayer.useLayerNorm = true ∧
      (∀ u : Grid2D 4 4 2, HasZeroNormalDiff (M.eval (fun _ ↦ 1) u)) ∧
      0 < M.eval (fun _ ↦ 1) 0 (1, 1) 0 := by
  let idK : Kernel2D 3 3 2 2 := fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then 1 else 0
  let W : MgOperatorW 2 2 2 2 := .direct (.coarsest .neumann 0 [idK])
  let M : MgNOArch 4 4 2 2 2 := mkNeumannMgNOArch W (fun _ ↦ 1) true 1 (fun _ ↦ 1) 0 [] W
  refine ⟨M, rfl, hasZeroNormalDiff_eval_neumannReflectConcrete W (fun _ ↦ 1) true 1
    (fun _ ↦ 1) 0 [] W, ?_⟩
  change 0 < (MgNOArch.mk M.firstLayer [] (neumannReflectMgOp W)).eval (fun _ ↦ 1) 0 (1, 1) 0
  rw [MgNOArch.eval_nil_hidden, M.firstLayer.eval_of_useLayerNorm_true rfl]
  have hmg0 : M.firstLayer.mgOp 0 = 0 := map_zero _
  have hfl : M.firstLayer.lnEps = 1 ∧ M.firstLayer.lnGamma = (fun _ ↦ 1) ∧
      M.firstLayer.lnBeta = 0 := ⟨rfl, rfl, rfl⟩
  rw [hmg0, hfl.1, hfl.2.1, hfl.2.2, layerNormGrid2D_zero_grid 4 4 2 1 (fun _ ↦ 1)]
  have hst : applyGridAct gelu ((0 : Grid2D 4 4 2) + channelMix M.firstLayer.localMix 0 +
      biasGrid M.firstLayer.bias (fun _ ↦ 1)) = fun _ _ ↦ gelu 1 := by
    ext p k; simp only [M, mkNeumannMgNOArch, applyGridAct_apply, channelMix_zero_matrix,
      biasGrid_apply, mul_one, zero_add]
  have hr : restrictInteriorGrid (fun (_ : Fin 4 × Fin 4) (_ : Fin 2) ↦ gelu 1) =
      fun _ _ ↦ gelu 1 := rfl
  rw [hst, neumannReflectMgOp_apply, hr, coarsest_centerId_eval .neumann,
    extendInteriorNeumannReflect_apply]
  exact gelu_pos_of_pos zero_lt_one

end NeumannWiring

/-! ### 4. Periodic Torus Discretization and Shift-Equivariance Wiring -/

section PeriodicWiring

private theorem shiftGrid2D_sub_grid {h w c : ℕ} (s : Fin h × Fin w) (u v : Grid2D h w c) :
    shiftGrid2D s (u - v) = shiftGrid2D s u - shiftGrid2D s v := by
  ext p k; simp [shiftGrid2D_apply]

private theorem shiftGrid2D_zero_grid {h w c : ℕ} (s : Fin h × Fin w) :
    shiftGrid2D s (0 : Grid2D h w c) = 0 := by
  ext p k; simp [shiftGrid2D_apply]

/-- Single periodic convolutional smoothing step commutes with every 2D circular translation. -/
theorem mgSmoothStep_periodic_shiftGrid2D {h w c : ℕ} (A B : Kernel2D 3 3 c c)
    (s : Fin h × Fin w) (f u : Grid2D h w c) :
    mgSmoothStep .periodic A B (shiftGrid2D s f) (shiftGrid2D s u) =
      shiftGrid2D s (mgSmoothStep .periodic A B f u) := by
  rw [mgSmoothStep_def, mgSmoothStep_def, conv2D_periodic_shiftGrid2D,
    ← shiftGrid2D_sub_grid, conv2D_periodic_shiftGrid2D, ← shiftGrid2D_add_grid]

/-- Multi-step periodic convolutional smoothing commutes with every 2D circular translation. -/
theorem mgSmoothIter_periodic_shiftGrid2D {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (Bs : List (Kernel2D 3 3 c c)) (s : Fin h × Fin w) (f u₀ : Grid2D h w c) :
    mgSmoothIter .periodic A Bs (shiftGrid2D s f) (shiftGrid2D s u₀) =
      shiftGrid2D s (mgSmoothIter .periodic A Bs f u₀) := by
  induction Bs generalizing u₀ with
  | nil => rw [mgSmoothIter_nil, mgSmoothIter_nil]
  | cons B Bs ih =>
      rw [mgSmoothIter_cons, mgSmoothIter_cons, mgSmoothStep_periodic_shiftGrid2D, ih]

/-- Every single-level periodic cycle `MgCycleLevels.coarsest .periodic A preB` is equivariant
under every 2D circular shift `s : Fin h × Fin w`. -/
theorem isShiftEquivariant_coarsest_periodic {h w c : ℕ} (A : Kernel2D 3 3 c c)
    (preB : List (Kernel2D 3 3 c c)) (s : Fin h × Fin w) :
    IsShiftEquivariant s
      (MgCycleLevels.coarsest (h := h) (w := w) .periodic A preB).toLinearMap := by
  rw [isShiftEquivariant_iff]; intro u
  rw [MgCycleLevels.toLinearMap_apply, MgCycleLevels.toLinearMap_apply,
    MgCycleLevels.evalZeroInit_def, MgCycleLevels.evalZeroInit_def,
    MgCycleLevels.eval_coarsest, MgCycleLevels.eval_coarsest,
    ← shiftGrid2D_zero_grid s, mgSmoothIter_periodic_shiftGrid2D, shiftGrid2D_zero_grid]

private theorem grid2DInner_shiftGrid2D_right {h w c : ℕ} (s : Fin h × Fin w)
    (u v : Grid2D h w c) :
    grid2DInner u (shiftGrid2D s v) = grid2DInner (shiftGrid2D (-s.1, -s.2) u) v := by
  have : NeZero h := ⟨Nat.ne_of_gt s.1.pos⟩
  have : NeZero w := ⟨Nat.ne_of_gt s.2.pos⟩
  rw [grid2DInner_def, grid2DInner_def]
  simp only [shiftGrid2D_apply, sub_neg_eq_add]
  let e1 : Fin h ≃ Fin h :=
    ⟨fun i ↦ i - s.1, fun i ↦ i + s.1, fun i ↦ sub_add_cancel i s.1,
      fun i ↦ add_sub_cancel_right i s.1⟩
  let e2 : Fin w ≃ Fin w :=
    ⟨fun j ↦ j - s.2, fun j ↦ j + s.2, fun j ↦ sub_add_cancel j s.2,
      fun j ↦ add_sub_cancel_right j s.2⟩
  refine Fintype.sum_equiv e1 _ _ fun i ↦ Fintype.sum_equiv e2 _ _ fun j ↦ ?_
  simp [e1, e2]

private theorem fin_neg_val_eq {m : ℕ} [NeZero m] (x : Fin m) :
    (-x).1 = if x.1 = 0 then 0 else m - x.1 := by
  rw [← zero_sub x]; simp only [Fin.sub_def, Fin.val_zero]
  split_ifs with hx
  · simp [hx]
  · have := x.isLt; rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

private theorem fin_neg_two_mul {n : ℕ} (k : Fin n) :
    (⟨2 * (-k).1, by omega⟩ : Fin (2 * n)) = -(⟨2 * k.1, by omega⟩ : Fin (2 * n)) := by
  have : NeZero n := ⟨Nat.ne_of_gt k.pos⟩
  have : NeZero (2 * n) := ⟨by have := k.pos; omega⟩
  ext; dsimp only
  rw [fin_neg_val_eq k, fin_neg_val_eq ⟨2 * k.1, by omega⟩]
  dsimp only
  by_cases hk0 : k.1 = 0 <;> simp [hk0]
  omega

/-- Periodic stride-2 transposed prolongation commutes with even fine shifts
`(2 • sc.1, 2 • sc.2)` across arbitrary kernel shapes `(kh, kw)` and padding `pad` when
`hf = 2 * hc` and `wf = 2 * wc`, derived by Frobenius adjointness from
`conv2DStride2_periodic_even_shiftGrid2D`. -/
theorem convTranspose2DStride2_periodic_even_shiftGrid2D {kh kw hc wc cout cin : ℕ}
    (hhc : 1 ≤ hc) (hwc : 1 ≤ wc) (pad : ℕ) (K : Kernel2D kh kw cout cin)
    (sc : Fin hc × Fin wc) (v : Grid2D hc wc cin) :
    convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K (shiftGrid2D sc v) =
      shiftGrid2D (⟨2 * sc.1.1, by omega⟩, ⟨2 * sc.2.1, by omega⟩)
        (convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K v) := by
  refine grid2D_eq_of_grid2DInner_eq fun u ↦ ?_
  let sf : Fin (2 * hc) × Fin (2 * wc) := (⟨2 * sc.1.1, by omega⟩, ⟨2 * sc.2.1, by omega⟩)
  have hneg : (-sf.1, -sf.2) =
      (⟨2 * (-sc.1).1, by omega⟩, ⟨2 * (-sc.2).1, by omega⟩) :=
    Prod.ext (fin_neg_two_mul sc.1).symm (fin_neg_two_mul sc.2).symm
  have hadj : ∀ (w : Grid2D (2 * hc) (2 * wc) cout) (z : Grid2D hc wc cin),
      grid2DInner w (convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K z) =
        grid2DInner (conv2DStride2 .periodic pad hc wc (kernelChannelTranspose K) w) z := by
    intro w z
    simpa only [kernelChannelTranspose_kernelChannelTranspose] using
      (grid2DInner_conv2DStride2_eq .periodic pad (kernelChannelTranspose K) w z).symm
  calc grid2DInner u
        (convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K (shiftGrid2D sc v))
    _ = grid2DInner (conv2DStride2 .periodic pad hc wc (kernelChannelTranspose K) u)
          (shiftGrid2D sc v) := hadj u (shiftGrid2D sc v)
    _ = grid2DInner (shiftGrid2D (-sc.1, -sc.2)
          (conv2DStride2 .periodic pad hc wc (kernelChannelTranspose K) u)) v :=
          grid2DInner_shiftGrid2D_right sc _ v
    _ = grid2DInner (conv2DStride2 .periodic pad hc wc (kernelChannelTranspose K)
          (shiftGrid2D (-sf.1, -sf.2) u)) v := by
          rw [hneg, conv2DStride2_periodic_even_shiftGrid2D hhc hwc pad _ (-sc.1, -sc.2) u]
    _ = grid2DInner (shiftGrid2D (-sf.1, -sf.2) u)
          (convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K v) :=
          (hadj (shiftGrid2D (-sf.1, -sf.2) u) v).symm
    _ = grid2DInner u
          (shiftGrid2D sf (convTranspose2DStride2 .periodic pad (2 * hc) (2 * wc) K v)) :=
          (grid2DInner_shiftGrid2D_right sf u _).symm

namespace MgCycleLevels

/-- Multi-level dyadic periodic hierarchy predicate: periodic smoothing, restriction, and
prolongation (`bcA = bcR = bcP = .periodic`) with exact dyadic coarsening `hf = 2 * hc`,
`wf = 2 * wc` (`hc, wc ≥ 1`). -/
def IsDyadicPeriodic : {h w c : ℕ} → MgCycleLevels h w c → Prop
  | h, w, _, .coarsest bcA _ _ => bcA = .periodic ∧ 1 ≤ h ∧ 1 ≤ w
  | hf, wf, _, .fine (hc := hc) (wc := wc) bcA bcR bcP _ _ _ _ _ _ _ coarse =>
      bcA = .periodic ∧ bcR = .periodic ∧ bcP = .periodic ∧
        hf = 2 * hc ∧ wf = 2 * wc ∧ 1 ≤ hc ∧ 1 ≤ wc ∧ coarse.IsDyadicPeriodic

@[simp] theorem isDyadicPeriodic_coarsest {h w c : ℕ} (bcA : BoundaryCond)
    (A : Kernel2D 3 3 c c) (preB : List (Kernel2D 3 3 c c)) :
    (coarsest (h := h) (w := w) bcA A preB).IsDyadicPeriodic ↔
      bcA = .periodic ∧ 1 ≤ h ∧ 1 ≤ w := by rfl

@[simp] theorem isDyadicPeriodic_fine {hf wf cf hc wc cc khR kwR khP kwP : ℕ}
    (bcA bcR bcP : BoundaryCond) (padR padP : ℕ) (A : Kernel2D 3 3 cf cf)
    (preB postB : List (Kernel2D 3 3 cf cf)) (R : Kernel2D khR kwR cc cf)
    (P : Kernel2D khP kwP cf cc) (coarse : MgCycleLevels hc wc cc) :
    (fine (hf := hf) (wf := wf) bcA bcR bcP padR padP A preB postB R P
        coarse).IsDyadicPeriodic ↔
      bcA = .periodic ∧ bcR = .periodic ∧ bcP = .periodic ∧
        hf = 2 * hc ∧ wf = 2 * wc ∧ 1 ≤ hc ∧ 1 ≤ wc ∧ coarse.IsDyadicPeriodic := by rfl

/-- Every multi-level `IsDyadicPeriodic` cycle commutes with all coarsest-grid aligned shifts
`sf : Fin h × Fin w` satisfying `2 ^ (M.numLevels - 1) ∣ sf.1.1` and
`2 ^ (M.numLevels - 1) ∣ sf.2.1`. -/
theorem evalZeroInit_even_shiftGrid2D {h w c : ℕ} {M : MgCycleLevels h w c}
    (hM : M.IsDyadicPeriodic) (sf : Fin h × Fin w)
    (hs1 : 2 ^ (M.numLevels - 1) ∣ sf.1.1) (hs2 : 2 ^ (M.numLevels - 1) ∣ sf.2.1)
    (f : Grid2D h w c) :
    M.evalZeroInit (shiftGrid2D sf f) = shiftGrid2D sf (M.evalZeroInit f) := by
  induction M with
  | coarsest bcA A preB =>
      rcases hM with ⟨rfl, _, _⟩
      rw [← toLinearMap_apply, ← toLinearMap_apply]
      exact (isShiftEquivariant_iff sf _).mp (isShiftEquivariant_coarsest_periodic A preB sf) f
  | @fine hf wf cf hc wc cc khR kwR khP kwP bcA bcR bcP padR padP A preB postB R P coarse ih =>
      rcases hM with ⟨rfl, rfl, rfl, rfl, rfl, hhc, hwc, hcoarse⟩
      have hpos : 1 ≤ coarse.numLevels := coarse.numLevels_pos
      have hpow : 2 ^ ((coarse.numLevels + 1) - 1) = 2 * 2 ^ (coarse.numLevels - 1) := by
        rw [Nat.add_sub_cancel]; conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
      rw [numLevels_fine, hpow] at hs1 hs2
      rcases hs1 with ⟨q1, hq1⟩; rcases hs2 with ⟨q2, hq2⟩
      set p := 2 ^ (coarse.numLevels - 1)
      have hdiv1 : sf.1.1 / 2 = p * q1 := by
        rw [hq1, mul_assoc]; exact Nat.mul_div_right _ (by decide)
      have hdiv2 : sf.2.1 / 2 = p * q2 := by
        rw [hq2, mul_assoc]; exact Nat.mul_div_right _ (by decide)
      have hsf1_lt : sf.1.1 < 2 * hc := sf.1.isLt; have hsf2_lt : sf.2.1 < 2 * wc := sf.2.isLt
      let sc : Fin hc × Fin wc := (⟨sf.1.1 / 2, by omega⟩, ⟨sf.2.1 / 2, by omega⟩)
      have hsf_eq : sf = (⟨2 * sc.1.1, by omega⟩, ⟨2 * sc.2.1, by omega⟩) := by
        ext <;> dsimp [sc]
        · rw [hdiv1, hq1]; ring
        · rw [hdiv2, hq2]; ring
      rw [evalZeroInit_def, evalZeroInit_def, eval_fine, eval_fine]; dsimp only
      have huPre : mgSmoothIter .periodic A preB (shiftGrid2D sf f) 0 =
          shiftGrid2D sf (mgSmoothIter .periodic A preB f 0) := by
        rw [← shiftGrid2D_zero_grid sf, mgSmoothIter_periodic_shiftGrid2D, shiftGrid2D_zero_grid]
      rw [huPre]
      set uPre := mgSmoothIter .periodic A preB f 0
      have hres : shiftGrid2D sf f - conv2D .periodic A (shiftGrid2D sf uPre) =
          shiftGrid2D sf (f - conv2D .periodic A uPre) := by
        rw [conv2D_periodic_shiftGrid2D, shiftGrid2D_sub_grid]
      rw [hres, hsf_eq, conv2DStride2_periodic_even_shiftGrid2D hhc hwc padR R sc]
      set fC := conv2DStride2 .periodic padR hc wc R (f - conv2D .periodic A uPre)
      have huC : coarse.eval (shiftGrid2D sc fC) 0 = shiftGrid2D sc (coarse.eval fC 0) := by
        simpa only [evalZeroInit_def] using ih hcoarse sc ⟨q1, hdiv1⟩ ⟨q2, hdiv2⟩ fC
      rw [huC, convTranspose2DStride2_periodic_even_shiftGrid2D hhc hwc padP P sc, ← hsf_eq,
        ← shiftGrid2D_add_grid, mgSmoothIter_periodic_shiftGrid2D]

end MgCycleLevels

/-- Every periodic `MgNOArch` output on a nontrivial 2D torus (`h, w ≥ 2`) satisfies exact
`(h, w)`-lattice periodicity under `padGrid2D .periodic`. -/
theorem padGrid2D_periodic_eval_add_mul {h w cin n cout : ℕ} (hh : 2 ≤ h) (hw : 2 ≤ w)
    (M : MgNOArch h w cin n cout) (u : Grid2D h w cin) (r t m l : ℤ) (k : Fin cout) :
    padGrid2D .periodic (M.eval (fun _ ↦ 1) u) (r + m * (h : ℤ)) (t + l * (w : ℤ)) k =
      padGrid2D .periodic (M.eval (fun _ ↦ 1) u) r t k :=
  padGrid2D_periodic_add_mul hh hw (M.eval (fun _ ↦ 1) u) r t m l k

/-- Predicate identifying single-level periodic `MgOperatorW` operators. -/
def IsPeriodicSingleLevelW {h w cin cout : ℕ} : MgOperatorW h w cin cout → Prop
  | .direct (.coarsest bcA _ _) => bcA = .periodic
  | .withInit bcInit _ (.coarsest bcA _ _) => bcInit = .periodic ∧ bcA = .periodic
  | .withInitProj bcInit _ (.coarsest bcA _ _) bcOut _ =>
      bcInit = .periodic ∧ bcA = .periodic ∧ bcOut = .periodic
  | _ => False

theorem isShiftEquivariant_of_isPeriodicSingleLevelW {h w cin cout : ℕ}
    {W : MgOperatorW h w cin cout} (hW : IsPeriodicSingleLevelW W) (s : Fin h × Fin w) :
    IsShiftEquivariant s W.toLinearMap := by
  rw [isShiftEquivariant_iff]
  match W with
  | .direct (.coarsest bcA A preB) =>
      subst hW; intro u
      simpa only [MgOperatorW.toLinearMap_apply, MgOperatorW.eval_direct,
        MgCycleLevels.toLinearMap_apply] using
        (isShiftEquivariant_iff s _).mp (isShiftEquivariant_coarsest_periodic A preB s) u
  | .withInit bcInit initK (.coarsest bcA A preB) =>
      rcases hW with ⟨rfl, rfl⟩; intro u
      rw [MgOperatorW.toLinearMap_apply, MgOperatorW.toLinearMap_apply,
        MgOperatorW.eval_withInit, MgOperatorW.eval_withInit, conv2D_periodic_shiftGrid2D]
      simpa only [MgCycleLevels.toLinearMap_apply] using
        (isShiftEquivariant_iff s _).mp (isShiftEquivariant_coarsest_periodic A preB s) _
  | .withInitProj bcInit initK (.coarsest bcA A preB) bcOut outK =>
      rcases hW with ⟨rfl, rfl, rfl⟩; intro u
      have hcyc := (isShiftEquivariant_iff s _).mp (isShiftEquivariant_coarsest_periodic A preB s)
        (conv2D .periodic initK u)
      simp only [MgCycleLevels.toLinearMap_apply] at hcyc
      rw [MgOperatorW.toLinearMap_apply, MgOperatorW.toLinearMap_apply,
        MgOperatorW.eval_withInitProj, MgOperatorW.eval_withInitProj,
        conv2D_periodic_shiftGrid2D, hcyc, conv2D_periodic_shiftGrid2D]
  | .direct (.fine _ _ _ _ _ _ _ _ _ _ _)
  | .withInit _ _ (.fine _ _ _ _ _ _ _ _ _ _ _)
  | .withInitProj _ _ (.fine _ _ _ _ _ _ _ _ _ _ _) _ _ => exact False.elim hW

/-- **Callback-Free Periodic `MgNO` Translation Equivariance Theorem**: any `ConcreteMgNOArch`
parameterized by periodic `MgOperatorW` layers commutes with every 2D circular shift `s`. -/
theorem eval_shiftGrid2D_periodicCoarsest {d cin n cout : ℕ}
    (C : ConcreteMgNOArch d cin n cout)
    (hfirst : IsPeriodicSingleLevelW C.firstLayer.mgW)
    (hhidden : ∀ l ∈ C.hiddenLayers, IsPeriodicSingleLevelW l.mgW)
    (hreadout : IsPeriodicSingleLevelW C.readoutW)
    (s : Fin d × Fin d) (u : Grid2D d d cin) :
    C.toMgNOArch.eval (fun _ ↦ 1) (shiftGrid2D s u) =
      shiftGrid2D s (C.toMgNOArch.eval (fun _ ↦ 1) u) := by
  refine C.toMgNOArch.eval_shiftGrid2D s
    (isShiftEquivariant_of_isPeriodicSingleLevelW hfirst s) ?_
    (isShiftEquivariant_of_isPeriodicSingleLevelW hreadout s) u
  intro layer hlayer; rw [ConcreteMgNOArch.toMgNOArch_def] at hlayer
  rcases List.mem_map.mp hlayer with ⟨cl, hcl, rfl⟩
  exact isShiftEquivariant_of_isPeriodicSingleLevelW (hhidden cl hcl) s

/-- Concrete LayerNorm-enabled (`useLayerNorm = true`) periodic `ConcreteMgNOArch` on `4 × 4`
commuting with every 2D circular shift while producing a nonzero output. -/
theorem exists_periodic_layerNorm_mgno_shiftEquivariant :
    ∃ C : ConcreteMgNOArch 4 2 2 2,
      C.firstLayer.useLayerNorm = true ∧
      (∀ s : Fin 4 × Fin 4, ∀ u : Grid2D 4 4 2,
        C.toMgNOArch.eval (fun _ ↦ 1) (shiftGrid2D s u) =
          shiftGrid2D s (C.toMgNOArch.eval (fun _ ↦ 1) u)) ∧
      0 < C.toMgNOArch.eval (fun _ ↦ 1) 0 (0, 0) 0 := by
  let idK : Kernel2D 3 3 2 2 := fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then 1 else 0
  let W : MgOperatorW 4 4 2 2 := .direct (.coarsest .periodic 0 [idK])
  let fl : ConcreteMgNOLayer 4 4 2 2 :=
    { mgW := W, localMix := 1, bias := fun _ ↦ 1,
      useLayerNorm := true, lnEps := 1, lnGamma := fun _ ↦ 1, lnBeta := 0 }
  let C : ConcreteMgNOArch 4 2 2 2 := { firstLayer := fl, hiddenLayers := [], readoutW := W }
  have hper : IsPeriodicSingleLevelW W := rfl
  refine ⟨C, rfl, fun s u ↦ eval_shiftGrid2D_periodicCoarsest C hper (by simp [C]) hper s u, ?_⟩
  change 0 < (MgNOArch.mk fl.toMgNOLayer [] W.toLinearMap).eval (fun _ ↦ 1) 0 (0, 0) 0
  rw [MgNOArch.eval_nil_hidden, fl.toMgNOLayer.eval_of_useLayerNorm_true rfl]
  have hmg0 : fl.toMgNOLayer.mgOp 0 = 0 := map_zero _
  have hfl : fl.toMgNOLayer.lnEps = 1 ∧ fl.toMgNOLayer.lnGamma = (fun _ ↦ 1) ∧
      fl.toMgNOLayer.lnBeta = 0 := ⟨rfl, rfl, rfl⟩
  rw [hmg0, hfl.1, hfl.2.1, hfl.2.2, layerNormGrid2D_zero_grid 4 4 2 1 (fun _ ↦ 1)]
  have hst : applyGridAct gelu ((0 : Grid2D 4 4 2) + channelMix fl.toMgNOLayer.localMix 0 +
      biasGrid fl.toMgNOLayer.bias (fun _ ↦ 1)) = fun _ _ ↦ gelu 1 := by
    ext p k; simp only [fl, ConcreteMgNOLayer.toMgNOLayer, applyGridAct_apply,
      channelMix_zero_grid, biasGrid_apply, mul_one, zero_add]
  rw [hst, MgOperatorW.toLinearMap_apply, coarsest_centerId_eval .periodic]
  exact gelu_pos_of_pos zero_lt_one

/-- Multigrid cycle depth `cycle.numLevels` inside an `MgOperatorW`. -/
def MgOperatorW.cycleNumLevels {h w cin cout : ℕ} : MgOperatorW h w cin cout → ℕ
  | .direct cycle | .withInit _ _ cycle | .withInitProj _ _ cycle _ _ => cycle.numLevels

/-- Predicate identifying multi-level dyadic periodic `MgOperatorW` operators. -/
def IsDyadicPeriodicW {h w cin cout : ℕ} : MgOperatorW h w cin cout → Prop
  | .direct cycle => cycle.IsDyadicPeriodic
  | .withInit bcInit _ cycle => bcInit = .periodic ∧ cycle.IsDyadicPeriodic
  | .withInitProj bcInit _ cycle bcOut _ =>
      bcInit = .periodic ∧ cycle.IsDyadicPeriodic ∧ bcOut = .periodic

theorem isShiftEquivariant_of_isDyadicPeriodicW {h w cin cout : ℕ}
    {W : MgOperatorW h w cin cout} (hW : IsDyadicPeriodicW W) (s : Fin h × Fin w)
    (hs1 : 2 ^ (W.cycleNumLevels - 1) ∣ s.1.1) (hs2 : 2 ^ (W.cycleNumLevels - 1) ∣ s.2.1) :
    IsShiftEquivariant s W.toLinearMap := by
  rw [isShiftEquivariant_iff]
  match W with
  | .direct cycle =>
      intro u
      simpa only [MgOperatorW.toLinearMap_apply, MgOperatorW.eval_direct] using
        cycle.evalZeroInit_even_shiftGrid2D hW s hs1 hs2 u
  | .withInit bcInit initK cycle =>
      rcases hW with ⟨rfl, hcyc⟩; intro u
      rw [MgOperatorW.toLinearMap_apply, MgOperatorW.toLinearMap_apply,
        MgOperatorW.eval_withInit, MgOperatorW.eval_withInit, conv2D_periodic_shiftGrid2D]
      exact cycle.evalZeroInit_even_shiftGrid2D hcyc s hs1 hs2 _
  | .withInitProj bcInit initK cycle bcOut outK =>
      rcases hW with ⟨rfl, hcyc, rfl⟩; intro u
      rw [MgOperatorW.toLinearMap_apply, MgOperatorW.toLinearMap_apply,
        MgOperatorW.eval_withInitProj, MgOperatorW.eval_withInitProj,
        conv2D_periodic_shiftGrid2D, cycle.evalZeroInit_even_shiftGrid2D hcyc s hs1 hs2 _,
        conv2D_periodic_shiftGrid2D]

/-- **Callback-Free Multi-Level Periodic `MgNO` Translation Equivariance Theorem**: any
`ConcreteMgNOArch` parameterized by multi-level `IsDyadicPeriodicW` operators commutes with every
coarsest-grid aligned shift `s` (`2 ^ (cycleNumLevels - 1) ∣ s.1.1, s.2.1`). -/
theorem eval_even_shiftGrid2D_dyadicPeriodic {d cin n cout : ℕ}
    (C : ConcreteMgNOArch d cin n cout)
    (hfirst : IsDyadicPeriodicW C.firstLayer.mgW)
    (hhidden : ∀ l ∈ C.hiddenLayers, IsDyadicPeriodicW l.mgW)
    (hreadout : IsDyadicPeriodicW C.readoutW)
    (s : Fin d × Fin d)
    (hf1 : 2 ^ (C.firstLayer.mgW.cycleNumLevels - 1) ∣ s.1.1)
    (hf2 : 2 ^ (C.firstLayer.mgW.cycleNumLevels - 1) ∣ s.2.1)
    (hh1 : ∀ l ∈ C.hiddenLayers,
      2 ^ (l.mgW.cycleNumLevels - 1) ∣ s.1.1 ∧ 2 ^ (l.mgW.cycleNumLevels - 1) ∣ s.2.1)
    (hr1 : 2 ^ (C.readoutW.cycleNumLevels - 1) ∣ s.1.1)
    (hr2 : 2 ^ (C.readoutW.cycleNumLevels - 1) ∣ s.2.1)
    (u : Grid2D d d cin) :
    C.toMgNOArch.eval (fun _ ↦ 1) (shiftGrid2D s u) =
      shiftGrid2D s (C.toMgNOArch.eval (fun _ ↦ 1) u) := by
  refine C.toMgNOArch.eval_shiftGrid2D s
    (isShiftEquivariant_of_isDyadicPeriodicW hfirst s hf1 hf2) ?_
    (isShiftEquivariant_of_isDyadicPeriodicW hreadout s hr1 hr2) u
  intro layer hlayer; rw [ConcreteMgNOArch.toMgNOArch_def] at hlayer
  rcases List.mem_map.mp hlayer with ⟨cl, hcl, rfl⟩
  exact isShiftEquivariant_of_isDyadicPeriodicW (hhidden cl hcl) s
    (hh1 cl hcl).1 (hh1 cl hcl).2

/-- Concrete non-degenerate two-level `4 × 4 → 2 × 2` periodic `ConcreteMgNOArch` with
`useLayerNorm = true` and `cycleNumLevels = 2`, commuting with every even shift (`2 ∣ s.1, s.2`)
and producing strictly positive output at `(0, 0)`. -/
theorem exists_periodic_twoLevel_four_by_four_mgno_shiftEquivariant :
    ∃ C : ConcreteMgNOArch 4 2 2 2,
      C.firstLayer.useLayerNorm = true ∧
      C.firstLayer.mgW.cycleNumLevels = 2 ∧
      IsDyadicPeriodicW C.firstLayer.mgW ∧
      (∀ s : Fin 4 × Fin 4, 2 ∣ s.1.1 → 2 ∣ s.2.1 → ∀ u : Grid2D 4 4 2,
        C.toMgNOArch.eval (fun _ ↦ 1) (shiftGrid2D s u) =
          shiftGrid2D s (C.toMgNOArch.eval (fun _ ↦ 1) u)) ∧
      0 < C.toMgNOArch.eval (fun _ ↦ 1) 0 (0, 0) 0 := by
  let idK : Kernel2D 3 3 2 2 := fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then 1 else 0
  let halfK : Kernel2D 3 3 2 2 := fun a b o i ↦ if a = 1 ∧ b = 1 ∧ o = i then 1 / 2 else 0
  let injK : Kernel2D 2 2 2 2 := fun a b o i ↦ if a = 0 ∧ b = 0 ∧ o = i then 1 else 0
  let upK : Kernel2D 2 2 2 2 := fun _ _ o i ↦ if o = i then 1 else 0
  let cyc : MgCycleLevels 4 4 2 :=
    .fine (hc := 2) (wc := 2) .periodic .periodic .periodic 0 0 halfK [idK] [idK] injK upK
      (.coarsest .periodic halfK [idK])
  let W : MgOperatorW 4 4 2 2 := .direct cyc
  let fl : ConcreteMgNOLayer 4 4 2 2 :=
    { mgW := W, localMix := 1, bias := fun _ ↦ 1,
      useLayerNorm := true, lnEps := 1, lnGamma := fun _ ↦ 1, lnBeta := 0 }
  let C : ConcreteMgNOArch 4 2 2 2 := { firstLayer := fl, hiddenLayers := [], readoutW := W }
  have hper : IsDyadicPeriodicW W := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, by decide, by decide⟩
  have hlev : W.cycleNumLevels = 2 := by simp [W, cyc, MgOperatorW.cycleNumLevels]
  refine ⟨C, rfl, hlev, hper, fun s hs1 hs2 u ↦ ?_, ?_⟩
  · have h1 : 2 ^ (W.cycleNumLevels - 1) ∣ s.1.1 := by simpa [hlev] using hs1
    have h2 : 2 ^ (W.cycleNumLevels - 1) ∣ s.2.1 := by simpa [hlev] using hs2
    exact eval_even_shiftGrid2D_dyadicPeriodic C hper (by simp [C]) hper s h1 h2
      (by simp [C]) h1 h2 u
  · change 0 < (MgNOArch.mk fl.toMgNOLayer [] W.toLinearMap).eval (fun _ ↦ 1) 0 (0, 0) 0
    rw [MgNOArch.eval_nil_hidden, fl.toMgNOLayer.eval_of_useLayerNorm_true rfl]
    have hmg0 : fl.toMgNOLayer.mgOp 0 = 0 := map_zero _
    have hfl : fl.toMgNOLayer.lnEps = 1 ∧ fl.toMgNOLayer.lnGamma = (fun _ ↦ 1) ∧
        fl.toMgNOLayer.lnBeta = 0 := ⟨rfl, rfl, rfl⟩
    rw [hmg0, hfl.1, hfl.2.1, hfl.2.2, layerNormGrid2D_zero_grid 4 4 2 1 (fun _ ↦ 1)]
    have hst : applyGridAct gelu ((0 : Grid2D 4 4 2) + channelMix fl.toMgNOLayer.localMix 0 +
        biasGrid fl.toMgNOLayer.bias (fun _ ↦ 1)) = fun _ _ ↦ gelu 1 := by
      ext p k; simp only [fl, ConcreteMgNOLayer.toMgNOLayer, applyGridAct_apply,
        channelMix_zero_grid, biasGrid_apply, mul_one, zero_add]
    rw [hst, MgOperatorW.toLinearMap_apply, MgOperatorW.eval_direct, MgCycleLevels.evalZeroInit_def,
      MgCycleLevels.eval_fine]
    dsimp only [cyc]
    have hhalf : ∀ {h w : ℕ} (v : Grid2D h w 2),
        conv2D .periodic halfK v = (1 / 2 : ℝ) • v := fun {h w} v ↦ by
      have hk : halfK = (1 / 2 : ℝ) • idK := by
        ext a b o i; simp only [halfK, idK, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
      rw [hk]; ext ⟨i, j⟩ o
      simp only [conv2D_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      rw [← conv2D_apply .periodic idK v i j o, conv2D_centerId_eq]
    have huPre : mgSmoothIter (h := 4) (w := 4) .periodic halfK [idK] (fun _ _ ↦ gelu 1) 0 =
        fun _ _ ↦ gelu 1 := by
      simp only [mgSmoothIter_cons, mgSmoothIter_nil, mgSmoothStep_def, conv2D_zero_grid,
        sub_zero, zero_add]
      dsimp only [idK]; exact conv2D_centerId_eq .periodic _
    have hinj : conv2DStride2 .periodic 0 2 2 injK
        ((fun (_ : Fin 4 × Fin 4) (_ : Fin 2) ↦ gelu 1) -
          (1 / 2 : ℝ) • (fun (_ : Fin 4 × Fin 4) (_ : Fin 2) ↦ gelu 1)) =
        fun _ _ ↦ (1 / 2 : ℝ) * gelu 1 := by
      ext ⟨i, j⟩ o
      rw [conv2DStride2_apply, Finset.sum_eq_single 0, Finset.sum_eq_single 0,
        Finset.sum_eq_single o]
      · have hi := i.isLt; have hj := j.isLt
        simp only [injK, Fin.val_zero, Nat.cast_zero, add_zero, sub_zero, and_self, ↓reduceIte,
          one_mul]
        rw [show (2 * i.1 : ℤ) = ((⟨2 * i.1, by omega⟩ : Fin 4).1 : ℤ) from rfl,
          show (2 * j.1 : ℤ) = ((⟨2 * j.1, by omega⟩ : Fin 4).1 : ℤ) from rfl,
          padGrid2D_interior]
        dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      · intro k _ hk; simp [injK, Ne.symm hk]
      · exact fun h ↦ absurd (Finset.mem_univ o) h
      · intro b _ hb; exact Finset.sum_eq_zero fun k _ ↦ by simp [injK, hb]
      · exact fun h ↦ absurd (Finset.mem_univ (0 : Fin 2)) h
      · intro a _ ha; exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦ by
          simp [injK, ha]
      · exact fun h ↦ absurd (Finset.mem_univ (0 : Fin 2)) h
    have hup_val : ∀ (c0 : ℝ),
        convTranspose2DStride2 .periodic 0 4 4 upK (fun (_ : Fin 2 × Fin 2) _ ↦ c0) =
          fun _ _ ↦ c0 := by
      intro c0; ext ⟨i, j⟩ o
      rw [convTranspose2DStride2_apply]
      have hterm : ∀ ic jc : Fin 2, ∀ a b : Fin 2, ∀ k : Fin 2,
          (if padCoord? .periodic 4 ((2 * ic.1 : ℤ) + (a.1 : ℤ) - (0 : ℕ)) = some i ∧
              padCoord? .periodic 4 ((2 * jc.1 : ℤ) + (b.1 : ℤ) - (0 : ℕ)) = some j then
            upK a b o k * c0
          else 0) =
          if ((2 * ic.1 + a.1 = i.1) ∧ (2 * jc.1 + b.1 = j.1)) ∧ o = k then c0 else 0 := by
        intro ic jc a b k
        have hic := ic.isLt; have hjc := jc.isLt; have ha := a.isLt; have hb := b.isLt
        have hi_eq : padCoord? .periodic 4 ((2 * ic.1 : ℤ) + (a.1 : ℤ) - (0 : ℕ)) =
            some ⟨2 * ic.1 + a.1, by omega⟩ := by
          simpa using padCoord?_interior .periodic (⟨2 * ic.1 + a.1, by omega⟩ : Fin 4)
        have hj_eq : padCoord? .periodic 4 ((2 * jc.1 : ℤ) + (b.1 : ℤ) - (0 : ℕ)) =
            some ⟨2 * jc.1 + b.1, by omega⟩ := by
          simpa using padCoord?_interior .periodic (⟨2 * jc.1 + b.1, by omega⟩ : Fin 4)
        have hi_iff : (some (⟨2 * ic.1 + a.1, by omega⟩ : Fin 4) = some i) ↔
            (2 * ic.1 + a.1 = i.1) := by simp [Fin.ext_iff]
        have hj_iff : (some (⟨2 * jc.1 + b.1, by omega⟩ : Fin 4) = some j) ↔
            (2 * jc.1 + b.1 = j.1) := by simp [Fin.ext_iff]
        rw [hi_eq, hj_eq]
        split_ifs with h1 h2 h3
        · simp [upK, h2.2]
        · by_cases hk : o = k
          · exact absurd ⟨⟨hi_iff.mp h1.1, hj_iff.mp h1.2⟩, hk⟩ h2
          · simp [upK, hk]
        · exfalso; exact h1 ⟨hi_iff.mpr h3.1.1, hj_iff.mpr h3.1.2⟩
        · rfl
      simp_rw [hterm]
      let ic0 : Fin 2 := ⟨i.1 / 2, by omega⟩
      let jc0 : Fin 2 := ⟨j.1 / 2, by omega⟩
      let a0 : Fin 2 := ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
      let b0 : Fin 2 := ⟨j.1 % 2, Nat.mod_lt _ (by decide)⟩
      rw [Finset.sum_eq_single ic0, Finset.sum_eq_single jc0, Finset.sum_eq_single a0,
        Finset.sum_eq_single b0, Finset.sum_eq_single o]
      · simp [ic0, jc0, a0, b0]; omega
      · intro k _ hk; simp [Ne.symm hk]
      · exact fun h ↦ absurd (Finset.mem_univ o) h
      · intro b _ hb; refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
        exfalso; apply hb; ext; dsimp [b0, jc0] at *; omega
      · exact fun h ↦ absurd (Finset.mem_univ b0) h
      · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦
          ite_eq_right_iff.mpr fun hc ↦ ?_
        exfalso; apply ha; ext; dsimp [a0, ic0] at *; omega
      · exact fun h ↦ absurd (Finset.mem_univ a0) h
      · intro jc _ hjc; refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
          Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun hc ↦ ?_
        exfalso; apply hjc; ext; dsimp [jc0] at *; omega
      · exact fun h ↦ absurd (Finset.mem_univ jc0) h
      · intro ic _ hic; refine Finset.sum_eq_zero fun jc _ ↦ Finset.sum_eq_zero fun a _ ↦
          Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun k _ ↦
          ite_eq_right_iff.mpr fun hc ↦ ?_
        exfalso; apply hic; ext; dsimp [ic0] at *; omega
      · exact fun h ↦ absurd (Finset.mem_univ ic0) h
    have hcoarse : (MgCycleLevels.coarsest (h := 2) (w := 2) .periodic halfK [idK]).eval
        (fun _ _ ↦ (1 / 2 : ℝ) * gelu 1) 0 = fun _ _ ↦ (1 / 2 : ℝ) * gelu 1 := by
      simp only [MgCycleLevels.eval_coarsest, mgSmoothIter_cons, mgSmoothIter_nil,
        mgSmoothStep_def, conv2D_zero_grid, sub_zero, zero_add]
      dsimp only [idK]; exact conv2D_centerId_eq .periodic _
    rw [huPre, hhalf, hinj, hcoarse, hup_val]
    simp only [mgSmoothIter_cons, mgSmoothIter_nil, mgSmoothStep_def, hhalf]
    dsimp only [idK]; rw [conv2D_centerId_eq]
    have hg1 : 0 < gelu 1 := gelu_pos_of_pos zero_lt_one
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linarith

end PeriodicWiring

end Papers.arxiv_2310_19809
