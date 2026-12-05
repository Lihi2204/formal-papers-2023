module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.MeshQuadrature

/-!
# Spatial and Space-Time Gauss–Legendre Nodal Spaces (§3.1)

Formalization of the discontinuous Gauss–Legendre nodal finite element spaces `M_h^{k-1}` on
`(0, 1)^d` and `W_h^{k-1}` on `Ω_T = (0, T) × (0, 1)^d` from `arXiv:2306.06287`, Section 3.1
(`\eqref{fes-W}`, `\eqref{fes-M}`), together with cell-supported Gauss–Legendre nodal Lagrange
bases, exact nodal quadrature reduction, and cellwise `𝒬_{k-1}` polynomial representation,
verified under standard Lean axioms.

## Main declarations

* **Spatial nodal basis and `M_h^{k-1}`**: `spatialCellPullback`, `spatialGLBasis`,
  `SpatialDGFun`, `SpatialDGFun.eval`, `SpatialDGFun.spatialGLQuad_reduction`,
  `SpatialDGFun.cell_eqOn_coordPoly`.
* **Space-time nodal basis and `W_h^{k-1}`**: `spaceTimeCellPullback`, `spaceTimeGLBasis`,
  `SpaceTimeDGFun`, `SpaceTimeDGFun.eval`, `SpaceTimeDGFun.spaceTimeGLQuad_reduction`,
  `SpaceTimeDGFun.cell_eqOn_coordPoly`.

## Source correspondence

* `arXiv:2306.06287`, Section 3.1 (`\eqref{fes-W}`, `\eqref{fes-M}`, nodal bases
  `φ_i(x)` and `ψ_j(t) φ_i(x)`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_06287

open MeasureTheory TopologicalSpace FiniteElement Quadrature
open scoped Polynomial InnerProductSpace

/-! ### Cell-supported spatial Gauss–Legendre nodal basis and `M_h^{k-1}` on `(0, 1)^d` -/

/-- Affine pullback of `x ∈ (0, 1)^d` onto the reference cube `[0, 1]^d` from spatial cell
`cartesianCellBox N_s α`. -/
noncomputable def spatialCellPullback {d : ℕ} (N_s : ℕ) (α : Fin d → Fin N_s)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun r : Fin d ↦ (N_s : ℝ) * x r - (α r : ℝ))

/-- Definitional expansion of `spatialCellPullback`. -/
theorem spatialCellPullback_def {d : ℕ} (N_s : ℕ) (α : Fin d → Fin N_s)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialCellPullback N_s α x =
      WithLp.toLp 2 (fun r : Fin d ↦ (N_s : ℝ) * x r - (α r : ℝ)) := rfl

@[simp, grind =] theorem spatialCellPullback_apply {d : ℕ} (N_s : ℕ) (α : Fin d → Fin N_s)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
    spatialCellPullback N_s α x r = (N_s : ℝ) * x r - (α r : ℝ) := rfl

/-- The affine pullback maps each composite spatial Gauss–Legendre node on cell `α` to the
corresponding reference unit-cube Gauss–Legendre node. -/
theorem spatialCellPullback_node {d N_s k : ℕ} (hN : 1 ≤ N_s) (α : Fin d → Fin N_s)
    (q : Fin d → Fin k) :
    spatialCellPullback N_s α (spatialGLNode N_s k (α, q)) = tensorGLUnitNode d k q := by
  ext r
  have hN0 : (N_s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [spatialCellPullback_apply, spatialGLNode_apply, compositeGLNode1D_apply,
    uniformMeshNode_def, zero_add, sub_zero, one_div, tensorGLUnitNode_apply]
  rw [mul_add, mul_comm ((α r : ℝ)) (N_s : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ hN0, one_mul,
    ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, add_sub_cancel_left]

/-- Pulling back a reference tensor-product Gauss–Legendre basis function yields a polynomial in
`𝒬_{k-1}`. -/
theorem spatialCellPullback_mem_coordPoly {d N_s k : ℕ} (hk : 1 ≤ k)
    (α : Fin d → Fin N_s) (q : Fin d → Fin k) :
    (fun x ↦ tensorGLBasis d k q (spatialCellPullback N_s α x)) ∈
      coordPolySubmodule (fun _ : Fin d ↦ k - 1) := by
  let c : Fin d → ℝ := fun r ↦ -((α r : ℝ))
  have hlin : ∀ x : EuclideanSpace ℝ (Fin d),
      spatialCellPullback N_s α x = boxAffineMap c (fun r ↦ c r + (N_s : ℝ)) x := by
    intro x; ext r; simp [c]; ring
  simp_rw [hlin]
  exact comp_boxAffineMap_mem_coordPolySubmodule c (fun r ↦ c r + (N_s : ℝ))
    (tensorGLBasis_mem_coordPolySubmodule d hk q)

/-- Cell-supported spatial Gauss–Legendre nodal basis function on `(0, 1)^d` for `M_h^{k-1}`. -/
noncomputable def spatialGLBasis {d : ℕ} (N_s k : ℕ)
    (idx : (Fin d → Fin N_s) × (Fin d → Fin k)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.1 r).val < x r ∧
      x r < uniformMeshNode 0 1 N_s ((idx.1 r).val + 1) then
    tensorGLBasis d k idx.2 (spatialCellPullback N_s idx.1 x) else 0

/-- Definitional expansion of `spatialGLBasis`. -/
theorem spatialGLBasis_def {d : ℕ} (N_s k : ℕ)
    (idx : (Fin d → Fin N_s) × (Fin d → Fin k)) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGLBasis N_s k idx x =
      if ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.1 r).val < x r ∧
          x r < uniformMeshNode 0 1 N_s ((idx.1 r).val + 1) then
        tensorGLBasis d k idx.2 (spatialCellPullback N_s idx.1 x) else 0 := rfl

/-- Evaluation of `spatialGLBasis` at a point inside its support cell. -/
theorem spatialGLBasis_of_mem {d : ℕ} (N_s k : ℕ)
    {idx : (Fin d → Fin N_s) × (Fin d → Fin k)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ cartesianCellBox N_s idx.1) :
    spatialGLBasis N_s k idx x =
      tensorGLBasis d k idx.2 (spatialCellPullback N_s idx.1 x) := by
  have hx' := (mem_cartesianCellBox_iff N_s idx.1 x).mp hx
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx' h

/-- Vanishing of `spatialGLBasis` outside its support cell. -/
theorem spatialGLBasis_of_notMem {d : ℕ} (N_s k : ℕ)
    {idx : (Fin d → Fin N_s) × (Fin d → Fin k)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∉ cartesianCellBox N_s idx.1) : spatialGLBasis N_s k idx x = 0 := by
  have hx' : ¬ ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.1 r).val < x r ∧
      x r < uniformMeshNode 0 1 N_s ((idx.1 r).val + 1) := by
    rwa [← mem_cartesianCellBox_iff N_s idx.1 x]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx'

/-- Kronecker-delta nodal interpolation property for `spatialGLBasis`. -/
@[simp] theorem spatialGLBasis_eval_node {d N_s k : ℕ} (hN : 1 ≤ N_s)
    (idx₁ idx₂ : (Fin d → Fin N_s) × (Fin d → Fin k)) :
    spatialGLBasis N_s k idx₁ (spatialGLNode N_s k idx₂) =
      if idx₁ = idx₂ then 1 else 0 := by
  have hmem := spatialGLNode_mem_cartesianCellBox hN k idx₂.1 idx₂.2
  by_cases hα : idx₁.1 = idx₂.1
  · have hmem1 : spatialGLNode N_s k idx₂ ∈ cartesianCellBox N_s idx₁.1 := by rwa [hα]
    rw [spatialGLBasis_of_mem N_s k hmem1]
    have hp : spatialCellPullback N_s idx₁.1 (spatialGLNode N_s k idx₂) =
        tensorGLUnitNode d k idx₂.2 := by
      rw [hα]; exact spatialCellPullback_node hN idx₂.1 idx₂.2
    rw [hp, tensorGLBasis_eval_node d k]
    by_cases hq : idx₁.2 = idx₂.2
    · simp [Prod.ext hα hq]
    · simp [hq, show idx₁ ≠ idx₂ from fun h ↦ hq (congrArg Prod.snd h)]
  · have hnm : spatialGLNode N_s k idx₂ ∉ cartesianCellBox N_s idx₁.1 :=
      fun h ↦ Set.disjoint_left.mp (pairwise_disjoint_cartesianCellBox N_s hα) h hmem
    rw [spatialGLBasis_of_notMem N_s k hnm]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (congrArg Prod.fst h) hα).symm

/-- Discontinuous nodal Gauss–Legendre space `M_h^{k-1}` on `(0, 1)^d`. -/
structure SpatialDGFun (d N_s k : ℕ) where
  /-- Nodal values at the composite `k`-point spatial Gauss–Legendre points. -/
  coeffs : (Fin d → Fin N_s) × (Fin d → Fin k) → ℝ

namespace SpatialDGFun

variable {d N_s k : ℕ}

@[ext] theorem ext {u v : SpatialDGFun d N_s k} (h : ∀ idx, u.coeffs idx = v.coeffs idx) :
    u = v := by
  cases u; cases v; congr; exact funext h

/-- Pointwise evaluation of `w ∈ M_h^{k-1}` on `ℝ^d`. -/
noncomputable def eval (w : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ idx, w.coeffs idx * spatialGLBasis N_s k idx x

noncomputable instance instCoeFun :
    CoeFun (SpatialDGFun d N_s k) (fun _ ↦ EuclideanSpace ℝ (Fin d) → ℝ) where
  coe := eval

/-- Definitional expansion of coercion of `SpatialDGFun` to a function on `ℝ^d`. -/
theorem coe_def (w : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) :
    w x = ∑ idx, w.coeffs idx * spatialGLBasis N_s k idx x := rfl

instance instZero : Zero (SpatialDGFun d N_s k) where zero := ⟨0⟩
instance instAdd : Add (SpatialDGFun d N_s k) where add u v := ⟨u.coeffs + v.coeffs⟩
instance instNeg : Neg (SpatialDGFun d N_s k) where neg u := ⟨-u.coeffs⟩
instance instSub : Sub (SpatialDGFun d N_s k) where sub u v := ⟨u.coeffs - v.coeffs⟩
instance instSMul : SMul ℝ (SpatialDGFun d N_s k) where smul c u := ⟨c • u.coeffs⟩

@[simp, grind =] theorem coeffs_zero : (0 : SpatialDGFun d N_s k).coeffs = 0 := rfl
@[simp, grind =] theorem coeffs_add (u v : SpatialDGFun d N_s k) :
    (u + v).coeffs = u.coeffs + v.coeffs := rfl
@[simp, grind =] theorem coeffs_neg (u : SpatialDGFun d N_s k) : (-u).coeffs = -u.coeffs := rfl
@[simp, grind =] theorem coeffs_sub (u v : SpatialDGFun d N_s k) :
    (u - v).coeffs = u.coeffs - v.coeffs := rfl
@[simp, grind =] theorem coeffs_smul (c : ℝ) (u : SpatialDGFun d N_s k) :
    (c • u).coeffs = c • u.coeffs := rfl

instance instAddCommGroup : AddCommGroup (SpatialDGFun d N_s k) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]

instance instModule : Module ℝ (SpatialDGFun d N_s k) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

@[simp] theorem zero_apply (x : EuclideanSpace ℝ (Fin d)) :
    (0 : SpatialDGFun d N_s k) x = 0 := by simp [coe_def]
@[simp] theorem add_apply (u v : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) :
    (u + v) x = u x + v x := by simp [coe_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem neg_apply (u : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) :
    (-u) x = -(u x) := by simp [coe_def, Finset.sum_neg_distrib]
@[simp] theorem sub_apply (u v : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) :
    (u - v) x = u x - v x := by simp [coe_def, sub_mul, Finset.sum_sub_distrib]
@[simp] theorem smul_apply (c : ℝ) (u : SpatialDGFun d N_s k) (x : EuclideanSpace ℝ (Fin d)) :
    (c • u) x = c * u x := by simp [coe_def, Finset.mul_sum, mul_assoc]

/-- Evaluation of `w ∈ M_h^{k-1}` at a spatial Gauss–Legendre node recovers its nodal value. -/
@[simp] theorem eval_node (hN : 1 ≤ N_s) (w : SpatialDGFun d N_s k)
    (idx : (Fin d → Fin N_s) × (Fin d → Fin k)) :
    w (spatialGLNode N_s k idx) = w.coeffs idx := by
  simp [coe_def, spatialGLBasis_eval_node hN]

/-- Exact nodal quadrature reduction for any function `F` applied to `w ∈ M_h^{k-1}`. -/
theorem spatialGLQuad_reduction (hN : 1 ≤ N_s) (F : ℝ → ℝ) (w : SpatialDGFun d N_s k) :
    spatialGLQuad N_s k (fun x ↦ F (w x)) =
      ∑ idx, spatialGLWeight N_s k idx * F (w.coeffs idx) :=
  Finset.sum_congr rfl fun idx _ ↦ by simp only [eval_node hN w idx]

/-- On each open spatial cell `T_α`, `w ∈ M_h^{k-1}` coincides with a `𝒬_{k-1}` polynomial. -/
theorem cell_eqOn_coordPoly (hk : 1 ≤ k) (w : SpatialDGFun d N_s k) (α : Fin d → Fin N_s) :
    ∃ p ∈ coordPolySubmodule (fun _ : Fin d ↦ k - 1),
      Set.EqOn w p (cartesianCellBox N_s α : Set (EuclideanSpace ℝ (Fin d))) := by
  have hmem : (fun x ↦ ∑ q : Fin d → Fin k, w.coeffs (α, q) *
      tensorGLBasis d k q (spatialCellPullback N_s α x)) ∈
      coordPolySubmodule (fun _ : Fin d ↦ k - 1) := by
    have heq : (fun x ↦ ∑ q : Fin d → Fin k, w.coeffs (α, q) *
        tensorGLBasis d k q (spatialCellPullback N_s α x)) = ∑ q : Fin d → Fin k,
        w.coeffs (α, q) • fun x ↦ tensorGLBasis d k q (spatialCellPullback N_s α x) := by
      ext; simp [Finset.sum_apply, smul_eq_mul]
    rw [heq]
    exact Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (spatialCellPullback_mem_coordPoly hk α q)
  refine ⟨_, hmem, fun x hx ↦ ?_⟩
  rw [coe_def, Fintype.sum_prod_type, Finset.sum_eq_single α (fun β _ hne ↦
    Finset.sum_eq_zero fun q _ ↦ by
      have hnm : x ∉ cartesianCellBox N_s β :=
        fun h ↦ Set.disjoint_left.mp (pairwise_disjoint_cartesianCellBox N_s hne) h hx
      rw [spatialGLBasis_of_notMem N_s k hnm, mul_zero]) (fun h ↦ absurd (Finset.mem_univ α) h)]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [spatialGLBasis_of_mem N_s k hx]

end SpatialDGFun

/-! ### Cell-supported space-time Gauss–Legendre nodal basis and `W_h^{k-1}` on `Ω_T` -/

/-- Affine pullback of `p ∈ Ω_T` onto the reference cube `[0, 1]^{d+1}` from space-time cell
`spaceTimeCellBox T N_T N_s j α`. -/
noncomputable def spaceTimeCellPullback (T : ℝ) {d : ℕ} (N_T N_s : ℕ) (j : Fin N_T)
    (α : Fin d → Fin N_s) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  spaceTimePair ((N_T : ℝ) / T * timeCoord p - (j : ℝ)) (spatialCellPullback N_s α (spaceCoord p))

/-- Definitional expansion of `spaceTimeCellPullback`. -/
theorem spaceTimeCellPullback_def (T : ℝ) {d : ℕ} (N_T N_s : ℕ) (j : Fin N_T)
    (α : Fin d → Fin N_s) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceTimeCellPullback T N_T N_s j α p =
      spaceTimePair ((N_T : ℝ) / T * timeCoord p - (j : ℝ))
        (spatialCellPullback N_s α (spaceCoord p)) := rfl

@[simp, grind =] theorem spaceTimeCellPullback_zero (T : ℝ) {d : ℕ} (N_T N_s : ℕ)
    (j : Fin N_T) (α : Fin d → Fin N_s) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceTimeCellPullback T N_T N_s j α p 0 = (N_T : ℝ) / T * timeCoord p - (j : ℝ) := rfl

@[simp, grind =] theorem spaceTimeCellPullback_succ (T : ℝ) {d : ℕ} (N_T N_s : ℕ)
    (j : Fin N_T) (α : Fin d → Fin N_s) (p : EuclideanSpace ℝ (Fin (d + 1))) (r : Fin d) :
    spaceTimeCellPullback T N_T N_s j α p r.succ = (N_s : ℝ) * p r.succ - (α r : ℝ) := rfl

/-- The affine pullback maps each composite space-time Gauss–Legendre node on cell `(j, α)` to
the corresponding reference cube Gauss–Legendre node. -/
theorem spaceTimeCellPullback_node {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ} (hNT : 1 ≤ N_T)
    (hNs : 1 ≤ N_s) (j : Fin N_T) (qt : Fin k) (α : Fin d → Fin N_s) (qx : Fin d → Fin k) :
    spaceTimeCellPullback T N_T N_s j α (spaceTimeGLNode T N_T N_s k ((j, qt), (α, qx))) =
      tensorGLUnitNode (d + 1) k (Fin.cons qt qx) := by
  have hNT0 : (N_T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htime : (N_T : ℝ) / T * compositeGLNode1D 0 T N_T k (j, qt) - (j : ℝ) =
      glUnitNode k qt := by
    simp only [compositeGLNode1D_apply, uniformMeshNode_def, zero_add, sub_zero]
    field_simp [hT.ne', hNT0]
    ring
  have hspace := spatialCellPullback_node hNs α qx
  ext r
  induction r using Fin.cases with
  | zero =>
    change (N_T : ℝ) / T * compositeGLNode1D 0 T N_T k (j, qt) - (j : ℝ) = _
    rw [htime]; rfl
  | succ i =>
    simpa [spaceTimeCellPullback_def] using
      congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hspace

/-- Pulling back a reference `(d + 1)`-dimensional Gauss–Legendre basis function yields a
space-time polynomial in `𝒬_{k-1}`. -/
theorem spaceTimeCellPullback_mem_coordPoly (T : ℝ) {d N_T N_s k : ℕ} (hk : 1 ≤ k)
    (j : Fin N_T) (α : Fin d → Fin N_s) (q : Fin (d + 1) → Fin k) :
    (fun p ↦ tensorGLBasis (d + 1) k q (spaceTimeCellPullback T N_T N_s j α p)) ∈
      coordPolySubmodule (fun _ : Fin (d + 1) ↦ k - 1) := by
  let c : Fin (d + 1) → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ) (-((j : ℝ))) (fun r ↦ -((α r : ℝ)))
  let s : Fin (d + 1) → ℝ :=
    Fin.cons (α := fun _ ↦ ℝ) ((N_T : ℝ) / T) (fun _ ↦ (N_s : ℝ))
  have hlin : ∀ p : EuclideanSpace ℝ (Fin (d + 1)),
      spaceTimeCellPullback T N_T N_s j α p = boxAffineMap c (fun r ↦ c r + s r) p := by
    intro p; ext r
    induction r using Fin.cases <;>
      simp [spaceTimeCellPullback_def, timeCoord_apply, c, s, boxAffineMap_apply] <;> ring
  simp_rw [hlin]
  exact comp_boxAffineMap_mem_coordPolySubmodule c (fun r ↦ c r + s r)
    (tensorGLBasis_mem_coordPolySubmodule (d + 1) hk q)

/-- Cell-supported space-time Gauss–Legendre nodal basis function on `Ω_T` for `W_h^{k-1}`. -/
noncomputable def spaceTimeGLBasis (T : ℝ) {d : ℕ} (N_T N_s k : ℕ)
    (idx : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k)))
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  if (uniformMeshNode 0 T N_T idx.1.1.val < timeCoord p ∧
      timeCoord p < uniformMeshNode 0 T N_T (idx.1.1.val + 1)) ∧
      ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.2.1 r).val < spaceCoord p r ∧
        spaceCoord p r < uniformMeshNode 0 1 N_s ((idx.2.1 r).val + 1) then
    tensorGLBasis (d + 1) k (Fin.cons idx.1.2 idx.2.2)
      (spaceTimeCellPullback T N_T N_s idx.1.1 idx.2.1 p) else 0

/-- Definitional expansion of `spaceTimeGLBasis`. -/
theorem spaceTimeGLBasis_def (T : ℝ) {d : ℕ} (N_T N_s k : ℕ)
    (idx : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k)))
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    spaceTimeGLBasis T N_T N_s k idx p =
      if (uniformMeshNode 0 T N_T idx.1.1.val < timeCoord p ∧
          timeCoord p < uniformMeshNode 0 T N_T (idx.1.1.val + 1)) ∧
          ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.2.1 r).val < spaceCoord p r ∧
            spaceCoord p r < uniformMeshNode 0 1 N_s ((idx.2.1 r).val + 1) then
        tensorGLBasis (d + 1) k (Fin.cons idx.1.2 idx.2.2)
          (spaceTimeCellPullback T N_T N_s idx.1.1 idx.2.1 p) else 0 := rfl

/-- Evaluation of `spaceTimeGLBasis` at a point inside its support space-time cell. -/
theorem spaceTimeGLBasis_of_mem (T : ℝ) {d : ℕ} (N_T N_s k : ℕ)
    {idx : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k))}
    {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ spaceTimeCellBox T N_T N_s idx.1.1 idx.2.1) :
    spaceTimeGLBasis T N_T N_s k idx p = tensorGLBasis (d + 1) k (Fin.cons idx.1.2 idx.2.2)
      (spaceTimeCellPullback T N_T N_s idx.1.1 idx.2.1 p) := by
  have hp' := (mem_spaceTimeCellBox_iff T N_T N_s idx.1.1 idx.2.1 p).mp hp
  rw [mem_cartesianCellBox_iff] at hp'
  exact ite_eq_left_iff.mpr fun h ↦ absurd hp' h

/-- Vanishing of `spaceTimeGLBasis` outside its support space-time cell. -/
theorem spaceTimeGLBasis_of_notMem (T : ℝ) {d : ℕ} (N_T N_s k : ℕ)
    {idx : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k))}
    {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∉ spaceTimeCellBox T N_T N_s idx.1.1 idx.2.1) :
    spaceTimeGLBasis T N_T N_s k idx p = 0 := by
  have hp' : ¬ ((uniformMeshNode 0 T N_T idx.1.1.val < timeCoord p ∧
      timeCoord p < uniformMeshNode 0 T N_T (idx.1.1.val + 1)) ∧
      ∀ r : Fin d, uniformMeshNode 0 1 N_s (idx.2.1 r).val < spaceCoord p r ∧
        spaceCoord p r < uniformMeshNode 0 1 N_s ((idx.2.1 r).val + 1)) := by
    rwa [← mem_cartesianCellBox_iff, ← mem_spaceTimeCellBox_iff T N_T N_s idx.1.1 idx.2.1 p]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hp'

/-- Kronecker-delta nodal interpolation property for `spaceTimeGLBasis`. -/
@[simp] theorem spaceTimeGLBasis_eval_node {T : ℝ} (hT : 0 < T) {d N_T N_s k : ℕ}
    (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (idx₁ idx₂ : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k))) :
    spaceTimeGLBasis T N_T N_s k idx₁ (spaceTimeGLNode T N_T N_s k idx₂) =
      if idx₁ = idx₂ then 1 else 0 := by
  have hmem := spaceTimeGLNode_mem_cell hT hNT hNs k idx₂.1.1 idx₂.1.2 idx₂.2.1 idx₂.2.2
  by_cases hcell : idx₁.1.1 = idx₂.1.1 ∧ idx₁.2.1 = idx₂.2.1
  · rcases hcell with ⟨hj, hα⟩
    have hmem1 : spaceTimeGLNode T N_T N_s k idx₂ ∈
        spaceTimeCellBox T N_T N_s idx₁.1.1 idx₁.2.1 := by rwa [hj, hα]
    rw [spaceTimeGLBasis_of_mem T N_T N_s k hmem1]
    have hp : spaceTimeCellPullback T N_T N_s idx₁.1.1 idx₁.2.1
        (spaceTimeGLNode T N_T N_s k idx₂) =
        tensorGLUnitNode (d + 1) k (Fin.cons idx₂.1.2 idx₂.2.2) := by
      rw [hj, hα]; exact spaceTimeCellPullback_node hT hNT hNs idx₂.1.1 idx₂.1.2 idx₂.2.1 idx₂.2.2
    rw [hp, tensorGLBasis_eval_node (d + 1) k]
    have hiff : Fin.cons (α := fun _ ↦ Fin k) idx₁.1.2 idx₁.2.2 =
        Fin.cons (α := fun _ ↦ Fin k) idx₂.1.2 idx₂.2.2 ↔ idx₁ = idx₂ := by
      refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
      have h0 : idx₁.1.2 = idx₂.1.2 := by
        simpa using congrArg (fun f : Fin (d + 1) → Fin k ↦ f 0) h
      have hs : idx₁.2.2 = idx₂.2.2 := funext fun r ↦ by
        simpa using congrArg (fun f : Fin (d + 1) → Fin k ↦ f r.succ) h
      exact Prod.ext (Prod.ext hj h0) (Prod.ext hα hs)
    by_cases hq : idx₁ = idx₂
    · simp [hq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hq,
        ite_eq_right_iff.mpr fun h ↦ absurd h hq]
  · have hne_cell : (idx₁.1.1, idx₁.2.1) ≠ (idx₂.1.1, idx₂.2.1) := fun h ↦
      hcell (Prod.mk.inj h)
    have hnm : spaceTimeGLNode T N_T N_s k idx₂ ∉
        spaceTimeCellBox T N_T N_s idx₁.1.1 idx₁.2.1 := fun h ↦
      Set.disjoint_left.mp (pairwise_disjoint_spaceTimeCellBox hT N_T N_s hne_cell) h hmem
    have hne : idx₁ ≠ idx₂ :=
      fun h ↦ hcell ⟨congrArg (fun x ↦ x.1.1) h, congrArg (fun x ↦ x.2.1) h⟩
    rw [spaceTimeGLBasis_of_notMem T N_T N_s k hnm]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm

/-- Discontinuous nodal Gauss–Legendre space `W_h^{k-1}` on `Ω_T`. -/
structure SpaceTimeDGFun (d : ℕ) (T : ℝ) (N_T N_s k : ℕ) where
  /-- Nodal values at the composite `k`-point space-time Gauss–Legendre points. -/
  coeffs : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k)) → ℝ

namespace SpaceTimeDGFun

variable {d : ℕ} {T : ℝ} {N_T N_s k : ℕ}

@[ext] theorem ext {u v : SpaceTimeDGFun d T N_T N_s k}
    (h : ∀ idx, u.coeffs idx = v.coeffs idx) : u = v := by
  cases u; cases v; congr; exact funext h

/-- Pointwise evaluation of `w ∈ W_h^{k-1}` on `ℝ^{d+1}`. -/
noncomputable def eval (w : SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  ∑ idx, w.coeffs idx * spaceTimeGLBasis T N_T N_s k idx p

noncomputable instance instCoeFun :
    CoeFun (SpaceTimeDGFun d T N_T N_s k) (fun _ ↦ EuclideanSpace ℝ (Fin (d + 1)) → ℝ) where
  coe := eval

/-- Definitional expansion of coercion of `SpaceTimeDGFun` to a function on `ℝ^{d+1}`. -/
theorem coe_def (w : SpaceTimeDGFun d T N_T N_s k) (p : EuclideanSpace ℝ (Fin (d + 1))) :
    w p = ∑ idx, w.coeffs idx * spaceTimeGLBasis T N_T N_s k idx p := rfl

instance instZero : Zero (SpaceTimeDGFun d T N_T N_s k) where zero := ⟨0⟩
instance instAdd : Add (SpaceTimeDGFun d T N_T N_s k) where add u v := ⟨u.coeffs + v.coeffs⟩
instance instNeg : Neg (SpaceTimeDGFun d T N_T N_s k) where neg u := ⟨-u.coeffs⟩
instance instSub : Sub (SpaceTimeDGFun d T N_T N_s k) where sub u v := ⟨u.coeffs - v.coeffs⟩
instance instSMul : SMul ℝ (SpaceTimeDGFun d T N_T N_s k) where smul c u := ⟨c • u.coeffs⟩

@[simp, grind =] theorem coeffs_zero : (0 : SpaceTimeDGFun d T N_T N_s k).coeffs = 0 := rfl
@[simp, grind =] theorem coeffs_add (u v : SpaceTimeDGFun d T N_T N_s k) :
    (u + v).coeffs = u.coeffs + v.coeffs := rfl
@[simp, grind =] theorem coeffs_neg (u : SpaceTimeDGFun d T N_T N_s k) :
    (-u).coeffs = -u.coeffs := rfl
@[simp, grind =] theorem coeffs_sub (u v : SpaceTimeDGFun d T N_T N_s k) :
    (u - v).coeffs = u.coeffs - v.coeffs := rfl
@[simp, grind =] theorem coeffs_smul (c : ℝ) (u : SpaceTimeDGFun d T N_T N_s k) :
    (c • u).coeffs = c • u.coeffs := rfl

instance instAddCommGroup : AddCommGroup (SpaceTimeDGFun d T N_T N_s k) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel _ := by ext; simp
  add_comm _ _ := by ext; simp [add_comm]
  sub_eq_add_neg _ _ := by ext; simp [sub_eq_add_neg]

instance instModule : Module ℝ (SpaceTimeDGFun d T N_T N_s k) where
  one_smul _ := by ext; simp
  mul_smul _ _ _ := by ext; simp [mul_assoc]
  smul_zero _ := by ext; simp
  smul_add _ _ _ := by ext; simp [mul_add]
  add_smul _ _ _ := by ext; simp [add_mul]
  zero_smul _ := by ext; simp

@[simp] theorem zero_apply (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (0 : SpaceTimeDGFun d T N_T N_s k) p = 0 := by simp [coe_def]
@[simp] theorem add_apply (u v : SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (u + v) p = u p + v p := by simp [coe_def, add_mul, Finset.sum_add_distrib]
@[simp] theorem neg_apply (u : SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (-u) p = -(u p) := by simp [coe_def, Finset.sum_neg_distrib]
@[simp] theorem sub_apply (u v : SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (u - v) p = u p - v p := by simp [coe_def, sub_mul, Finset.sum_sub_distrib]
@[simp] theorem smul_apply (c : ℝ) (u : SpaceTimeDGFun d T N_T N_s k)
    (p : EuclideanSpace ℝ (Fin (d + 1))) :
    (c • u) p = c * u p := by simp [coe_def, Finset.mul_sum, mul_assoc]

/-- Evaluation of `w ∈ W_h^{k-1}` at a space-time Gauss–Legendre node recovers its nodal value. -/
@[simp] theorem eval_node (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (w : SpaceTimeDGFun d T N_T N_s k)
    (idx : (Fin N_T × Fin k) × ((Fin d → Fin N_s) × (Fin d → Fin k))) :
    w (spaceTimeGLNode T N_T N_s k idx) = w.coeffs idx := by
  simp [coe_def, spaceTimeGLBasis_eval_node hT hNT hNs]

/-- Exact nodal quadrature reduction for any function `F` applied to `w ∈ W_h^{k-1}`. -/
theorem spaceTimeGLQuad_reduction (hT : 0 < T) (hNT : 1 ≤ N_T) (hNs : 1 ≤ N_s)
    (F : ℝ → ℝ) (w : SpaceTimeDGFun d T N_T N_s k) :
    spaceTimeGLQuad T N_T N_s k (fun p ↦ F (w p)) =
      ∑ idx, spaceTimeGLWeight T N_T N_s k idx * F (w.coeffs idx) :=
  Finset.sum_congr rfl fun idx _ ↦ by simp only [eval_node hT hNT hNs w idx]

private lemma spaceTimeGLBasis_eq_zero_of_ne_cell {d : ℕ} {T : ℝ} (hT : 0 < T)
    {N_T N_s k : ℕ} {j j' : Fin N_T} {α α' : Fin d → Fin N_s}
    (hne : (j', α') ≠ (j, α)) (qt : Fin k) (qx : Fin d → Fin k)
    {p : EuclideanSpace ℝ (Fin (d + 1))}
    (hp : p ∈ (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1))))) :
    spaceTimeGLBasis T N_T N_s k ((j', qt), (α', qx)) p = 0 := by
  refine spaceTimeGLBasis_of_notMem T N_T N_s k fun h ↦ ?_
  have h' : p ∈ (spaceTimeCellBox T N_T N_s j' α' : Set (EuclideanSpace ℝ (Fin (d + 1)))) := h
  exact Set.disjoint_left.mp (pairwise_disjoint_spaceTimeCellBox hT N_T N_s hne) h' hp

/-- On each open space-time cell `K_{j, α}`, `w ∈ W_h^{k-1}` coincides with a `𝒬_{k-1}`
polynomial. -/
theorem cell_eqOn_coordPoly (hT : 0 < T) (hk : 1 ≤ k) (w : SpaceTimeDGFun d T N_T N_s k)
    (j : Fin N_T) (α : Fin d → Fin N_s) :
    ∃ q ∈ coordPolySubmodule (fun _ : Fin (d + 1) ↦ k - 1),
      Set.EqOn w q (spaceTimeCellBox T N_T N_s j α : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hmem : (fun p ↦ ∑ qt : Fin k, ∑ qx : Fin d → Fin k, w.coeffs ((j, qt), (α, qx)) *
      tensorGLBasis (d + 1) k (Fin.cons qt qx) (spaceTimeCellPullback T N_T N_s j α p)) ∈
      coordPolySubmodule (fun _ : Fin (d + 1) ↦ k - 1) := by
    have heq : (fun p ↦ ∑ qt : Fin k, ∑ qx : Fin d → Fin k, w.coeffs ((j, qt), (α, qx)) *
        tensorGLBasis (d + 1) k (Fin.cons qt qx) (spaceTimeCellPullback T N_T N_s j α p)) =
        ∑ qt : Fin k, ∑ qx : Fin d → Fin k, w.coeffs ((j, qt), (α, qx)) •
          fun p ↦ tensorGLBasis (d + 1) k (Fin.cons qt qx)
            (spaceTimeCellPullback T N_T N_s j α p) := by
      ext; simp [Finset.sum_apply, smul_eq_mul]
    exact heq ▸ Submodule.sum_mem _ fun qt _ ↦ Submodule.sum_mem _ fun qx _ ↦
      Submodule.smul_mem _ _ (spaceTimeCellPullback_mem_coordPoly T hk j α (Fin.cons qt qx))
  refine ⟨_, hmem, fun p hp ↦ ?_⟩
  rw [coe_def, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j (fun j' _ hj ↦ Finset.sum_eq_zero fun qt _ ↦
      Finset.sum_eq_zero fun α' _ ↦ Finset.sum_eq_zero fun qx _ ↦ by
        rw [spaceTimeGLBasis_eq_zero_of_ne_cell hT (fun e ↦ hj (congrArg Prod.fst e)) qt qx hp,
          mul_zero]) (fun h ↦ absurd (Finset.mem_univ j) h)]
  refine Finset.sum_congr rfl fun qt _ ↦ ?_
  rw [Finset.sum_eq_single α (fun α' _ hα ↦ Finset.sum_eq_zero fun qx _ ↦ by
      rw [spaceTimeGLBasis_eq_zero_of_ne_cell hT (fun e ↦ hα (congrArg Prod.snd e)) qt qx hp,
        mul_zero]) (fun h ↦ absurd (Finset.mem_univ α) h)]
  have hp' : p ∈ spaceTimeCellBox T N_T N_s j α := hp
  exact Finset.sum_congr rfl fun qx _ ↦ by
    rw [spaceTimeGLBasis_of_mem T N_T N_s k (idx := ((j, qt), (α, qx))) hp']

end SpaceTimeDGFun

end Papers.arxiv_2306_06287
