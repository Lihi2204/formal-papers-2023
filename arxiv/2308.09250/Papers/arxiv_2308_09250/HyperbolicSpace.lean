module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Ruiyang Hong, Haitz
   Sáez de Ocáriz Borde, "Capacity Bounds for Hyperbolic Neural Network Representations of
   Latent Tree Structures", arXiv:2308.09250 (v1), https://arxiv.org/abs/2308.09250. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.LorentzParallelTransport
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hyperbolic Space Geometry and Hyperbolic Neural Networks

Formalization of the hyperboloid geometry, tangent space identifications, curvature-rescaled
hyperbolic metric, generalized hyperbolic neural network (HNN) layers, multi-layer perceptron
(MLP) wrapper, and the exact ReLU-MLP-to-HNN representation bridge from Kratsios, Hong, and
Sáez de Ocáriz Borde (`arXiv:2308.09250v1`), built under standard Lean axioms over
`TauCeti.HyperboloidSpace`, `TauCeti.ScaledHyperboloid`, and `TauCeti.Neuromanifold.MLPSpec`.

## Main declarations

- `Papers.arxiv_2308_09250.EuclideanVec`, `Papers.arxiv_2308_09250.Hyperboloid`,
  `Papers.arxiv_2308_09250.originPoint`, `Papers.arxiv_2308_09250.HyperboloidTangent`,
  `Papers.arxiv_2308_09250.piTangent`, `Papers.arxiv_2308_09250.iotaTangent`:
  Euclidean space `ℝ^n`, the unit upper hyperboloid model, its origin `(1, 0)`, tangent spaces,
  and continuous linear identifications at the origin.
- `Papers.arxiv_2308_09250.expMap`, `Papers.arxiv_2308_09250.logMap`,
  `Papers.arxiv_2308_09250.parallelTransport`, `Papers.arxiv_2308_09250.tangentNorm`:
  intrinsic Riemannian exponential, logarithmic, parallel transport, and tangent-norm maps.
- `Papers.arxiv_2308_09250.hyperbolicDist`, `Papers.arxiv_2308_09250.CurvedHyperboloid`,
  `Papers.arxiv_2308_09250.CurvedHyperbolicSpace`:
  curvature-`κ < 0` metric `(√(-κ))⁻¹ * dist x y` and isometric equivalence with
  `TauCeti.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹`.
- `Papers.arxiv_2308_09250.oplusUpper`, `Papers.arxiv_2308_09250.oplusLower`,
  `Papers.arxiv_2308_09250.relu`, `Papers.arxiv_2308_09250.reluVec`,
  `Papers.arxiv_2308_09250.vecZeroNorm`, `Papers.arxiv_2308_09250.matZeroNorm`,
  `Papers.arxiv_2308_09250.hyperboloidZeroNorm`, `Papers.arxiv_2308_09250.hnnLayer`,
  `Papers.arxiv_2308_09250.hnnReadoutLayer`:
  parallel-transported bias maps, ReLU activation, `ℓ₀` parameter counters, and HNN layers.
- `Papers.arxiv_2308_09250.HNN`, `Papers.arxiv_2308_09250.MLP`,
  `Papers.arxiv_2308_09250.HNN.ofReLUMLP`:
  hyperbolic neural network and Euclidean MLP architectures, evaluation, complexity tallies,
  and exact embedding of ReLU MLPs into HNNs with origin hyperbolic biases.
- `Papers.arxiv_2308_09250.not_mem_tangent_originPoint_one`,
  `Papers.arxiv_2308_09250.literalCoshDist_self_ne_zero`,
  `Papers.arxiv_2308_09250.literalExpFormula_notMem_hyperboloid`:
  counterexamples documenting the three Section 2.1 definitional typos in the source preprint.

## Source correspondence

Read against `main.tex` (`arXiv:2308.09250v1`):
- Section 2.1: `Hyperboloid`, `originPoint`,
  `HyperboloidTangent`, `piTangent`, `iotaTangent`, `expMap`, `logMap`, `parallelTransport`,
  `hyperbolicDist`, `CurvedHyperboloid`, `CurvedHyperbolicSpace`.
- Section 2.2, Equation `(5)`, Equation `(6)`,
  and Definition 2.1: `oplusUpper`, `oplusLower`, `relu`,
  `reluVec`, `vecZeroNorm`, `matZeroNorm`, `hyperboloidZeroNorm`, `hnnLayer`,
  `hnnReadoutLayer`, `HNN`, `HNN.evalPrefix`, `HNN.eval`, `HNN.depth`, `HNN.width`,
  `HNN.paramCount`.
- Section 4.1: `MLP`, `MLP.eval`, `MLP.depth`, `MLP.width`.
- Section 5.3 (`\label{lem:MemorizationInterpolation}`, Steps 3–4): `HNN.ofReLUMLP`,
  `HNN.ofReLUMLP_eval`, `HNN.ofReLUMLP_depth`, `HNN.ofReLUMLP_width`,
  `HNN.ofReLUMLP_paramCount`.

## Formalization Notes

Four definitional discrepancies in Section 2 of `arXiv:2308.09250v1` are resolved using the
standard Riemannian hyperboloid definitions and witnessed by formal counterexamples:
1. In the tangent space description at the origin, `main.tex` states that tangent vectors
   have time coordinate `1` rather than `0` (whereas the defining orthogonality condition
   `y_{d+1} x_{d+1} = ∑ y_i x_i` at `(0, …, 0, 1)` forces `y_{d+1} = 0`); see
   `not_mem_tangent_originPoint_one`.
2. In the curvature-`κ` distance display, `main.tex` writes `cosh` in place of `arcosh`,
   which yields `d_κ(x, x) = (√(-κ))⁻¹ * cosh 1 ≠ 0`; see `literalCoshDist_self_ne_zero`.
3. In the exponential map display, `main.tex` omits the basepoint factor `x` on the `cosh`
   term and divides the `sinh` term by `⟨v | v⟩_M` rather than `√⟨v | v⟩_M`, which lands
   off the hyperboloid whenever `⟨v | v⟩_M ∉ {0, 1}`; see
   `literalExpFormula_notMem_hyperboloid`.
4. In Definition 2.1, the prose index range writes
   `d_0, …, d_{I+2}` with `c^{(i)} ∈ H^{d_{i+1}}` and parenthesizes `A^{(I+1)}(u + b^{(I+1)})`
   in the readout layer, whereas the layer recursion uses `I + 2` widths `d_0, …, d_{I+1}`,
   `b^{(I+1)} ∈ ℝ^{d_{I+1}}`, and `I + 2` hyperbolic biases `c^{(0)}, …, c^{(I+1)}`
   (contributing `I + 2` rather than `I + 1` to the parameter count when `c^{(i)} = 1_{d_i}`).
-/

@[expose] public section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2308_09250

/-! ### Hyperboloid carrier, origin, and tangent space identifications -/

section CarrierAndOrigin

/-- Standard `n`-dimensional Euclidean space `ℝ^n` equipped with the `ℓ²` inner product. -/
abbrev EuclideanVec (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The `d`-dimensional hyperboloid model `ℍ^d` over `EuclideanVec d`. -/
abbrev Hyperboloid (d : ℕ) : Type :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace (EuclideanVec d)

/-- The canonical origin point `1_d = (1, 0)` on `Hyperboloid d`. -/
noncomputable def originPoint (d : ℕ) : Hyperboloid d :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin

/-- Definitional unfolding of `originPoint`. -/
lemma originPoint_def (d : ℕ) :
    originPoint d = (PaperLib.Geometry.Hyperbolic.HyperboloidSpace.origin : Hyperboloid d) :=
  rfl

@[simp, grind =]
theorem val_originPoint (d : ℕ) :
    ((originPoint d).toHyperboloid : ℝ × EuclideanVec d) = (1, 0) :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin

@[grind =]
theorem fst_originPoint (d : ℕ) :
    ((originPoint d).toHyperboloid : ℝ × EuclideanVec d).1 = 1 := by
  rw [val_originPoint]

@[grind =]
theorem snd_originPoint (d : ℕ) :
    ((originPoint d).toHyperboloid : ℝ × EuclideanVec d).2 = 0 := by
  rw [val_originPoint]

theorem nonempty_hyperboloid (d : ℕ) : Nonempty (Hyperboloid d) :=
  ⟨originPoint d⟩

/-- The tangent space `T_x(ℍ^d)` at `x : Hyperboloid d`. -/
abbrev HyperboloidTangent {d : ℕ} (x : Hyperboloid d) : Type :=
  TauCeti.Hyperboloid.tangent x.toHyperboloid

/-- The canonical continuous linear projection `π_n : T_{1_n}(ℍ^n) ≃L[ℝ] ℝ^n`. -/
noncomputable def piTangent (n : ℕ) :
    HyperboloidTangent (originPoint n) ≃L[ℝ] EuclideanVec n :=
  TauCeti.Hyperboloid.tangentEquiv (originPoint n).toHyperboloid

/-- The canonical continuous linear inclusion `ι_n : ℝ^n ≃L[ℝ] T_{1_n}(ℍ^n)`. -/
noncomputable def iotaTangent (n : ℕ) :
    EuclideanVec n ≃L[ℝ] HyperboloidTangent (originPoint n) :=
  (piTangent n).symm

/-- Definitional unfolding of `piTangent`. -/
lemma piTangent_def (n : ℕ) :
    piTangent n = TauCeti.Hyperboloid.tangentEquiv (originPoint n).toHyperboloid :=
  rfl

/-- Definitional unfolding of `iotaTangent`. -/
lemma iotaTangent_def (n : ℕ) :
    iotaTangent n = (piTangent n).symm :=
  rfl

@[grind =]
theorem piTangent_apply (n : ℕ) (v : HyperboloidTangent (originPoint n)) :
    piTangent n v = (v : ℝ × EuclideanVec n).2 :=
  TauCeti.Hyperboloid.tangentEquiv_apply _ v

@[simp, grind =]
theorem val_iotaTangent (n : ℕ) (v : EuclideanVec n) :
    ((iotaTangent n v : HyperboloidTangent (originPoint n)) : ℝ × EuclideanVec n) = (0, v) := by
  rw [iotaTangent_def, piTangent_def, TauCeti.Hyperboloid.coe_tangentEquiv_symm,
    TauCeti.Hyperboloid.tangentLift_apply, originPoint_def,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.val_origin]
  simp

@[grind =]
theorem fst_iotaTangent (n : ℕ) (v : EuclideanVec n) :
    ((iotaTangent n v : HyperboloidTangent (originPoint n)) : ℝ × EuclideanVec n).1 = 0 := by
  rw [val_iotaTangent]

@[grind =]
theorem snd_iotaTangent (n : ℕ) (v : EuclideanVec n) :
    ((iotaTangent n v : HyperboloidTangent (originPoint n)) : ℝ × EuclideanVec n).2 = v := by
  rw [val_iotaTangent]

@[simp, grind =]
theorem fst_tangent_originPoint {n : ℕ} (v : HyperboloidTangent (originPoint n)) :
    (v : ℝ × EuclideanVec n).1 = 0 := by
  have h := TauCeti.Hyperboloid.time_eq (originPoint n).toHyperboloid v
  simpa [originPoint_def] using h

@[simp, grind =]
theorem piTangent_iotaTangent (n : ℕ) (v : EuclideanVec n) :
    piTangent n (iotaTangent n v) = v :=
  (piTangent n).apply_symm_apply v

@[simp, grind =]
theorem iotaTangent_piTangent (n : ℕ) (v : HyperboloidTangent (originPoint n)) :
    iotaTangent n (piTangent n v) = v :=
  (piTangent n).symm_apply_apply v

@[simp, grind =]
theorem piTangent_symm (n : ℕ) :
    (piTangent n).symm = iotaTangent n :=
  rfl

@[simp, grind =]
theorem iotaTangent_symm (n : ℕ) :
    (iotaTangent n).symm = piTangent n :=
  rfl

/-- Coordinate reindexing `EuclideanVec a → EuclideanVec b` along an equality of dimensions. -/
def euclidReindex {a b : ℕ} (h : a = b) (x : EuclideanVec a) : EuclideanVec b :=
  WithLp.toLp 2 (fun i : Fin b => x (Fin.cast h.symm i))

/-- Definitional unfolding of `euclidReindex`. -/
lemma euclidReindex_def {a b : ℕ} (h : a = b) (x : EuclideanVec a) :
    euclidReindex h x = WithLp.toLp 2 (fun i : Fin b => x (Fin.cast h.symm i)) :=
  rfl

@[simp, grind =]
theorem euclidReindex_apply {a b : ℕ} (h : a = b) (x : EuclideanVec a) (i : Fin b) :
    euclidReindex h x i = x (Fin.cast h.symm i) :=
  rfl

@[simp, grind =]
theorem euclidReindex_rfl {a : ℕ} (x : EuclideanVec a) :
    euclidReindex rfl x = x := by
  ext i
  rfl

@[simp, grind =]
theorem euclidReindex_zero {a b : ℕ} (h : a = b) :
    euclidReindex h (0 : EuclideanVec a) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem euclidReindex_trans {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : EuclideanVec a) :
    euclidReindex h2 (euclidReindex h1 x) = euclidReindex (h1.trans h2) x := by
  ext i
  rfl

@[simp, grind =]
theorem norm_euclidReindex {a b : ℕ} (h : a = b) (x : EuclideanVec a) :
    ‖euclidReindex h x‖ = ‖x‖ := by
  subst h
  simp

/-- Reindexing `Hyperboloid a → Hyperboloid b` along an equality of dimensions. -/
noncomputable def hyperboloidReindex {a b : ℕ} (h : a = b) (x : Hyperboloid a) :
    Hyperboloid b :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
    ⟨((x.toHyperboloid : ℝ × EuclideanVec a).1,
        euclidReindex h (x.toHyperboloid : ℝ × EuclideanVec a).2), by
      rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_euclidReindex]
      have hx := TauCeti.mem_hyperboloid.mp x.toHyperboloid.2
      rw [TauCeti.minkowskiNormSq_def] at hx
      exact hx⟩

/-- Definitional unfolding of `hyperboloidReindex`. -/
lemma hyperboloidReindex_def {a b : ℕ} (h : a = b) (x : Hyperboloid a) :
    hyperboloidReindex h x =
      PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ofHyperboloid
        ⟨((x.toHyperboloid : ℝ × EuclideanVec a).1,
            euclidReindex h (x.toHyperboloid : ℝ × EuclideanVec a).2), by
          rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, norm_euclidReindex]
          have hx := TauCeti.mem_hyperboloid.mp x.toHyperboloid.2
          rw [TauCeti.minkowskiNormSq_def] at hx
          exact hx⟩ :=
  rfl

@[simp, grind =]
theorem val_hyperboloidReindex {a b : ℕ} (h : a = b) (x : Hyperboloid a) :
    ((hyperboloidReindex h x).toHyperboloid : ℝ × EuclideanVec b) =
      ((x.toHyperboloid : ℝ × EuclideanVec a).1,
        euclidReindex h (x.toHyperboloid : ℝ × EuclideanVec a).2) :=
  rfl

@[simp, grind =]
theorem hyperboloidReindex_rfl {a : ℕ} (x : Hyperboloid a) :
    hyperboloidReindex rfl x = x := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  simp

@[simp, grind =]
theorem hyperboloidReindex_originPoint {a b : ℕ} (h : a = b) :
    hyperboloidReindex h (originPoint a) = originPoint b := by
  apply PaperLib.Geometry.Hyperbolic.HyperboloidSpace.ext
  simp

@[simp, grind =]
theorem dist_hyperboloidReindex {a b : ℕ} (h : a = b) (x y : Hyperboloid a) :
    dist (hyperboloidReindex h x) (hyperboloidReindex h y) = dist x y := by
  subst h
  simp

end CarrierAndOrigin

/-! ### Exponential, logarithmic, and parallel transport maps -/

section ExpLogTransport

/-- The Riemannian norm `√(lorentzForm v v)` of a tangent vector `v : HyperboloidTangent x`. -/
noncomputable def tangentNorm {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) : ℝ :=
  PaperLib.HyperboloidSpace.tangentNorm x v

/-- The Riemannian exponential map `exp_x : T_x(ℍ^d) → ℍ^d`. -/
noncomputable def expMap {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    Hyperboloid d :=
  PaperLib.HyperboloidSpace.exp x v

/-- The Riemannian logarithmic map `log_x : ℍ^d → T_x(ℍ^d)`. -/
noncomputable def logMap {d : ℕ} (x y : Hyperboloid d) : HyperboloidTangent x :=
  PaperLib.HyperboloidSpace.log x y

/-- Lorentzian parallel transport `P_{x ↦ y} : T_x(ℍ^d) →ₗ[ℝ] T_y(ℍ^d)` along the unique
minimizing geodesic joining `x` to `y`. -/
noncomputable def parallelTransport {d : ℕ} (x y : Hyperboloid d) :
    HyperboloidTangent x →ₗ[ℝ] HyperboloidTangent y :=
  PaperLib.HyperboloidSpace.parallelTransport x y

/-- Definitional unfolding of `tangentNorm`. -/
lemma tangentNorm_def {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    tangentNorm x v = PaperLib.HyperboloidSpace.tangentNorm x v :=
  rfl

/-- Definitional unfolding of `expMap`. -/
lemma expMap_def {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    expMap x v = PaperLib.HyperboloidSpace.exp x v :=
  rfl

/-- Definitional unfolding of `logMap`. -/
lemma logMap_def {d : ℕ} (x y : Hyperboloid d) :
    logMap x y = PaperLib.HyperboloidSpace.log x y :=
  rfl

/-- Definitional unfolding of `parallelTransport`. -/
lemma parallelTransport_def {d : ℕ} (x y : Hyperboloid d) :
    parallelTransport x y = PaperLib.HyperboloidSpace.parallelTransport x y :=
  rfl

theorem tangentNorm_nonneg {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    0 ≤ tangentNorm x v :=
  PaperLib.HyperboloidSpace.tangentNorm_nonneg x v

theorem tangentNorm_sq {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    tangentNorm x v ^ 2 = TauCeti.lorentzForm (v : ℝ × EuclideanVec d) v :=
  PaperLib.HyperboloidSpace.tangentNorm_sq x v

theorem tangentNorm_eq_zero_iff {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    tangentNorm x v = 0 ↔ v = 0 :=
  PaperLib.HyperboloidSpace.tangentNorm_eq_zero_iff x v

@[simp, grind =]
theorem tangentNorm_zero {d : ℕ} (x : Hyperboloid d) :
    tangentNorm x 0 = 0 :=
  PaperLib.HyperboloidSpace.tangentNorm_zero x

@[simp, grind =]
theorem tangentNorm_originPoint {d : ℕ} (v : HyperboloidTangent (originPoint d)) :
    tangentNorm (originPoint d) v = ‖piTangent d v‖ := by
  rw [tangentNorm_def, PaperLib.HyperboloidSpace.tangentNorm_def, TauCeti.lorentzForm_apply,
    fst_tangent_originPoint, piTangent_apply, real_inner_self_eq_norm_sq]
  simp [Real.sqrt_sq (norm_nonneg _)]

@[grind =]
theorem tangentNorm_iotaTangent {d : ℕ} (v : EuclideanVec d) :
    tangentNorm (originPoint d) (iotaTangent d v) = ‖v‖ := by
  simp

@[simp, grind =]
theorem expMap_zero {d : ℕ} (x : Hyperboloid d) :
    expMap x 0 = x :=
  PaperLib.HyperboloidSpace.exp_zero x

@[simp, grind =]
theorem logMap_self {d : ℕ} (x : Hyperboloid d) :
    logMap x x = 0 :=
  PaperLib.HyperboloidSpace.log_self x

@[simp, grind =]
theorem expMap_logMap {d : ℕ} (x y : Hyperboloid d) :
    expMap x (logMap x y) = y :=
  PaperLib.HyperboloidSpace.exp_log x y

@[simp, grind =]
theorem logMap_expMap {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    logMap x (expMap x v) = v :=
  PaperLib.HyperboloidSpace.log_exp x v

@[simp, grind =]
theorem dist_self_expMap {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    dist x (expMap x v) = tangentNorm x v :=
  PaperLib.HyperboloidSpace.dist_self_exp x v

@[simp, grind =]
theorem tangentNorm_logMap {d : ℕ} (x y : Hyperboloid d) :
    tangentNorm x (logMap x y) = dist x y :=
  PaperLib.HyperboloidSpace.tangentNorm_log x y

@[simp]
theorem expMap_eq_self_iff {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    expMap x v = x ↔ v = 0 :=
  PaperLib.HyperboloidSpace.exp_eq_self_iff x v

@[simp, grind =]
theorem parallelTransport_self {d : ℕ} (x : Hyperboloid d) (v : HyperboloidTangent x) :
    parallelTransport x x v = v :=
  PaperLib.HyperboloidSpace.parallelTransport_self x v

@[simp, grind =]
theorem parallelTransport_comp_cancel {d : ℕ} (x y : Hyperboloid d)
    (v : HyperboloidTangent x) :
    parallelTransport y x (parallelTransport x y v) = v :=
  PaperLib.HyperboloidSpace.parallelTransport_comp_cancel x y v

theorem val_parallelTransport {d : ℕ} (x y : Hyperboloid d) (v : HyperboloidTangent x) :
    ((parallelTransport x y v : HyperboloidTangent y) : ℝ × EuclideanVec d) =
      (v : ℝ × EuclideanVec d) +
        (TauCeti.lorentzForm (y.toHyperboloid : ℝ × EuclideanVec d) v /
          (1 - TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) y.toHyperboloid)) •
          ((x.toHyperboloid : ℝ × EuclideanVec d) + y.toHyperboloid) :=
  PaperLib.HyperboloidSpace.val_parallelTransport x y v

theorem lorentzForm_parallelTransport {d : ℕ} (x y : Hyperboloid d)
    (u v : HyperboloidTangent x) :
    TauCeti.lorentzForm ((parallelTransport x y u : HyperboloidTangent y) : ℝ × EuclideanVec d)
        (parallelTransport x y v : HyperboloidTangent y) =
      TauCeti.lorentzForm (u : ℝ × EuclideanVec d) v :=
  PaperLib.HyperboloidSpace.lorentzForm_parallelTransport x y u v

@[simp, grind =]
theorem tangentNorm_parallelTransport {d : ℕ} (x y : Hyperboloid d)
    (v : HyperboloidTangent x) :
    tangentNorm y (parallelTransport x y v) = tangentNorm x v :=
  PaperLib.HyperboloidSpace.tangentNorm_parallelTransport x y v

theorem val_expMap_of_ne {d : ℕ} (x : Hyperboloid d) {v : HyperboloidTangent x} (hv : v ≠ 0) :
    ((expMap x v).toHyperboloid : ℝ × EuclideanVec d) =
      Real.cosh (tangentNorm x v) • (x.toHyperboloid : ℝ × EuclideanVec d) +
        (Real.sinh (tangentNorm x v) / tangentNorm x v) • (v : ℝ × EuclideanVec d) :=
  PaperLib.HyperboloidSpace.val_exp_of_ne x hv

theorem val_logMap_of_ne {d : ℕ} {x y : Hyperboloid d} (hy : y ≠ x) :
    ((logMap x y : HyperboloidTangent x) : ℝ × EuclideanVec d) =
      (dist x y / Real.sinh (dist x y)) •
        ((y.toHyperboloid : ℝ × EuclideanVec d) +
          TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) y.toHyperboloid •
            (x.toHyperboloid : ℝ × EuclideanVec d)) :=
  PaperLib.HyperboloidSpace.val_log_of_ne hy

theorem val_expMap_originPoint {d : ℕ} (v : HyperboloidTangent (originPoint d)) :
    ((expMap (originPoint d) v).toHyperboloid : ℝ × EuclideanVec d) =
      (Real.cosh ‖piTangent d v‖,
        (Real.sinh ‖piTangent d v‖ / ‖piTangent d v‖) • piTangent d v) := by
  rw [piTangent_apply d v]
  exact PaperLib.HyperboloidSpace.val_exp_origin v

theorem val_expMap_originPoint_iotaTangent {d : ℕ} (v : EuclideanVec d) :
    ((expMap (originPoint d) (iotaTangent d v)).toHyperboloid : ℝ × EuclideanVec d) =
      (Real.cosh ‖v‖, (Real.sinh ‖v‖ / ‖v‖) • v) := by
  rw [val_expMap_originPoint, piTangent_iotaTangent]

theorem val_logMap_originPoint {d : ℕ} (y : Hyperboloid d) :
    ((logMap (originPoint d) y : HyperboloidTangent (originPoint d)) : ℝ × EuclideanVec d) =
      (0,
        (Real.arcosh (y.toHyperboloid : ℝ × EuclideanVec d).1 /
            ‖(y.toHyperboloid : ℝ × EuclideanVec d).2‖) •
          (y.toHyperboloid : ℝ × EuclideanVec d).2) :=
  PaperLib.HyperboloidSpace.val_log_origin y

theorem piTangent_logMap_originPoint {d : ℕ} (y : Hyperboloid d) :
    piTangent d (logMap (originPoint d) y) =
      (Real.arcosh (y.toHyperboloid : ℝ × EuclideanVec d).1 /
          ‖(y.toHyperboloid : ℝ × EuclideanVec d).2‖) •
        (y.toHyperboloid : ℝ × EuclideanVec d).2 := by
  rw [piTangent_apply, val_logMap_originPoint]

theorem dist_originPoint_eq {d : ℕ} (y : Hyperboloid d) :
    dist (originPoint d) y = Real.arcosh (y.toHyperboloid : ℝ × EuclideanVec d).1 :=
  PaperLib.Geometry.Hyperbolic.HyperboloidSpace.dist_origin_left y

@[grind =]
theorem dist_originPoint_expMap_iotaTangent {d : ℕ} (v : EuclideanVec d) :
    dist (originPoint d) (expMap (originPoint d) (iotaTangent d v)) = ‖v‖ := by
  rw [dist_self_expMap, tangentNorm_iotaTangent]

@[simp, grind =]
theorem hyperboloidReindex_expMap_originPoint {a b : ℕ} (h : a = b) (v : EuclideanVec a) :
    hyperboloidReindex h (expMap (originPoint a) (iotaTangent a v)) =
      expMap (originPoint b) (iotaTangent b (euclidReindex h v)) := by
  subst h
  simp

end ExpLogTransport

/-! ### Curvature-`κ` hyperbolic metric and scaled hyperboloid equivalence -/

section CurvatureMetric

/-- Curvature-`κ` hyperbolic distance `d_κ(x, y) = (√(-κ))⁻¹ * dist x y` for `κ < 0`. -/
noncomputable def hyperbolicDist (κ : ℝ) {d : ℕ} (x y : Hyperboloid d) : ℝ :=
  (Real.sqrt (-κ))⁻¹ * dist x y

/-- Definitional unfolding of `hyperbolicDist`. -/
lemma hyperbolicDist_def (κ : ℝ) {d : ℕ} (x y : Hyperboloid d) :
    hyperbolicDist κ x y = (Real.sqrt (-κ))⁻¹ * dist x y :=
  rfl

@[simp, grind =]
theorem hyperbolicDist_neg_one {d : ℕ} (x y : Hyperboloid d) :
    hyperbolicDist (-1) x y = dist x y := by
  simp [hyperbolicDist_def]

theorem hyperbolicDist_nonneg (κ : ℝ) {d : ℕ} (x y : Hyperboloid d) :
    0 ≤ hyperbolicDist κ x y :=
  mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) dist_nonneg

@[simp, grind =]
theorem hyperbolicDist_self (κ : ℝ) {d : ℕ} (x : Hyperboloid d) :
    hyperbolicDist κ x x = 0 := by
  simp [hyperbolicDist_def]

theorem hyperbolicDist_comm (κ : ℝ) {d : ℕ} (x y : Hyperboloid d) :
    hyperbolicDist κ x y = hyperbolicDist κ y x := by
  simp only [hyperbolicDist_def, dist_comm]

theorem hyperbolicDist_triangle (κ : ℝ) {d : ℕ} (x y z : Hyperboloid d) :
    hyperbolicDist κ x z ≤ hyperbolicDist κ x y + hyperbolicDist κ y z := by
  rw [hyperbolicDist_def, hyperbolicDist_def, hyperbolicDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (dist_triangle x y z) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem hyperbolicDist_eq_zero_iff {κ : ℝ} (hκ : κ < 0) {d : ℕ} {x y : Hyperboloid d} :
    hyperbolicDist κ x y = 0 ↔ x = y := by
  have hpos : 0 < (Real.sqrt (-κ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))
  rw [hyperbolicDist_def, mul_eq_zero, or_iff_right hpos.ne', dist_eq_zero]

theorem hyperbolicDist_pos_of_ne {κ : ℝ} (hκ : κ < 0) {d : ℕ} {x y : Hyperboloid d}
    (hxy : x ≠ y) : 0 < hyperbolicDist κ x y :=
  mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))) (dist_pos.mpr hxy)

theorem cosh_hyperbolicDist_mul_sqrt {κ : ℝ} (hκ : κ < 0) {d : ℕ} (x y : Hyperboloid d) :
    Real.cosh (hyperbolicDist κ x y * Real.sqrt (-κ)) =
      -TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) y.toHyperboloid := by
  have hsqrt : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hκ)).ne'
  rw [hyperbolicDist_def, mul_right_comm, inv_mul_cancel₀ hsqrt, one_mul,
    PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist]

theorem cosh_sqrt_mul_hyperbolicDist {κ : ℝ} (hκ : κ < 0) {d : ℕ} (x y : Hyperboloid d) :
    Real.cosh (Real.sqrt (-κ) * hyperbolicDist κ x y) =
      -TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) y.toHyperboloid := by
  rw [mul_comm, cosh_hyperbolicDist_mul_sqrt hκ]

/-- Wrapper type for the `d`-dimensional hyperboloid model equipped with sectional curvature `κ`. -/
@[ext]
structure CurvedHyperboloid (d : ℕ) (κ : ℝ) where
  /-- The underlying point on the unit hyperboloid `ℍ^d`. -/
  toHyperboloid : Hyperboloid d

namespace CurvedHyperboloid

/-- Explicit `MetricSpace` structure on `CurvedHyperboloid d κ` for any `κ < 0`. -/
@[instance_reducible]
noncomputable def metricSpaceOfNeg {d : ℕ} {κ : ℝ} (hκ : κ < 0) :
    MetricSpace (CurvedHyperboloid d κ) where
  dist x y := hyperbolicDist κ x.toHyperboloid y.toHyperboloid
  dist_self x := hyperbolicDist_self κ x.toHyperboloid
  dist_comm x y := hyperbolicDist_comm κ x.toHyperboloid y.toHyperboloid
  dist_triangle x y z :=
    hyperbolicDist_triangle κ x.toHyperboloid y.toHyperboloid z.toHyperboloid
  eq_of_dist_eq_zero {x y} h :=
    CurvedHyperboloid.ext ((hyperbolicDist_eq_zero_iff hκ).mp h)

/-- Canonical `MetricSpace` instance on `CurvedHyperboloid d κ` when `[Fact (κ < 0)]`. -/
noncomputable instance instMetricSpace (d : ℕ) (κ : ℝ) [Fact (κ < 0)] :
    MetricSpace (CurvedHyperboloid d κ) :=
  metricSpaceOfNeg Fact.out

@[simp, grind =]
theorem dist_eq (d : ℕ) (κ : ℝ) [Fact (κ < 0)] (x y : CurvedHyperboloid d κ) :
    dist x y = hyperbolicDist κ x.toHyperboloid y.toHyperboloid :=
  rfl

/-- Canonical equivalence between `CurvedHyperboloid d κ` (`κ < 0`) and
`PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹`. -/
noncomputable def toScaled {d : ℕ} {κ : ℝ} (hκ : κ < 0) :
    CurvedHyperboloid d κ ≃
      PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹ where
  toFun x :=
    (PaperLib.ScaledHyperboloid.toUnit
      (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ)))).symm x.toHyperboloid
  invFun y :=
    ⟨PaperLib.ScaledHyperboloid.toUnit
      (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))) y⟩
  left_inv x := by simp
  right_inv y := by simp

@[simp, grind =]
theorem val_toScaled {d : ℕ} {κ : ℝ} (hκ : κ < 0) (x : CurvedHyperboloid d κ) :
    (toScaled hκ x : ℝ × EuclideanVec d) =
      (Real.sqrt (-κ))⁻¹ • (x.toHyperboloid.toHyperboloid : ℝ × EuclideanVec d) :=
  rfl

@[simp, grind =]
theorem toUnit_toScaled {d : ℕ} {κ : ℝ} (hκ : κ < 0) (x : CurvedHyperboloid d κ) :
    PaperLib.ScaledHyperboloid.toUnit
        (inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))) (toScaled hκ x) =
      x.toHyperboloid := by
  simp [toScaled]

/-- `toScaled hκ` preserves the curvature-`κ` hyperbolic distance against `lorentzDist`. -/
theorem lorentzDist_toScaled {d : ℕ} {κ : ℝ} (hκ : κ < 0) (x y : CurvedHyperboloid d κ) :
    PaperLib.ScaledHyperboloid.lorentzDist (Real.sqrt (-κ))⁻¹
        (toScaled hκ x) (toScaled hκ y) =
      hyperbolicDist κ x.toHyperboloid y.toHyperboloid := by
  have hpos : 0 < (Real.sqrt (-κ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))
  rw [PaperLib.ScaledHyperboloid.lorentzDist_eq_mul_dist_toUnit hpos,
    toUnit_toScaled, toUnit_toScaled, hyperbolicDist_def]

/-- Inverse distance preservation of `(toScaled hκ).symm`. -/
theorem lorentzDist_toScaled_symm {d : ℕ} {κ : ℝ} (hκ : κ < 0)
    (x y : PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹) :
    hyperbolicDist κ ((toScaled hκ).symm x).toHyperboloid
        ((toScaled hκ).symm y).toHyperboloid =
      PaperLib.ScaledHyperboloid.lorentzDist (Real.sqrt (-κ))⁻¹ x y := by
  simpa using (lorentzDist_toScaled hκ ((toScaled hκ).symm x) ((toScaled hκ).symm y)).symm

end CurvedHyperboloid

/-- Hyperbolic `d`-space `ℍ^d_κ` with explicit negative curvature witness `hκ : κ < 0`. -/
@[ext]
structure CurvedHyperbolicSpace (d : ℕ) (κ : ℝ) (hκ : κ < 0) where
  /-- The underlying point on the unit hyperboloid `ℍ^d`. -/
  toHyperboloid : Hyperboloid d

namespace CurvedHyperbolicSpace

noncomputable instance instMetricSpace {d : ℕ} {κ : ℝ} {hκ : κ < 0} :
    MetricSpace (CurvedHyperbolicSpace d κ hκ) where
  dist x y := hyperbolicDist κ x.toHyperboloid y.toHyperboloid
  dist_self x := hyperbolicDist_self κ x.toHyperboloid
  dist_comm x y := hyperbolicDist_comm κ x.toHyperboloid y.toHyperboloid
  dist_triangle x y z :=
    hyperbolicDist_triangle κ x.toHyperboloid y.toHyperboloid z.toHyperboloid
  eq_of_dist_eq_zero {x y} h :=
    CurvedHyperbolicSpace.ext ((hyperbolicDist_eq_zero_iff hκ).mp h)

@[simp, grind =]
theorem dist_eq {d : ℕ} {κ : ℝ} {hκ : κ < 0} (x y : CurvedHyperbolicSpace d κ hκ) :
    dist x y = hyperbolicDist κ x.toHyperboloid y.toHyperboloid :=
  rfl

/-- Canonical equivalence from `CurvedHyperbolicSpace d κ hκ` to
`PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹`. -/
noncomputable def toScaled {d : ℕ} {κ : ℝ} {hκ : κ < 0} :
    CurvedHyperbolicSpace d κ hκ ≃
      PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹ where
  toFun x := CurvedHyperboloid.toScaled hκ ⟨x.toHyperboloid⟩
  invFun y := ⟨((CurvedHyperboloid.toScaled hκ).symm y).toHyperboloid⟩
  left_inv x := by simp
  right_inv y := by
    apply Subtype.ext
    have h := congrArg
      (fun z : PaperLib.ScaledHyperboloid (EuclideanVec d) (Real.sqrt (-κ))⁻¹ =>
        (z : ℝ × EuclideanVec d))
      ((CurvedHyperboloid.toScaled hκ).apply_symm_apply y)
    simp [CurvedHyperboloid.toScaled]

theorem lorentzDist_toScaled {d : ℕ} {κ : ℝ} {hκ : κ < 0}
    (x y : CurvedHyperbolicSpace d κ hκ) :
    PaperLib.ScaledHyperboloid.lorentzDist (Real.sqrt (-κ))⁻¹ (toScaled x) (toScaled y) =
      dist x y :=
  CurvedHyperboloid.lorentzDist_toScaled hκ ⟨x.toHyperboloid⟩ ⟨y.toHyperboloid⟩

end CurvedHyperbolicSpace

end CurvatureMetric

/-! ### Hyperbolic bias identifications, ReLU, zero-norms, and HNN layers -/

section HNNLayers

/-- The upper hyperbolic bias identification
`overline{\oplus}^c = P_{1_m ↦ c} ∘ ι_m : ℝ^m →ₗ[ℝ] T_c(ℍ^m)`. -/
noncomputable def oplusUpper {m : ℕ} (c : Hyperboloid m) :
    EuclideanVec m →ₗ[ℝ] HyperboloidTangent c :=
  (parallelTransport (originPoint m) c).comp (iotaTangent m).toLinearMap

/-- The lower hyperbolic bias identification
`underline{\oplus}_a = π_n ∘ P_{a ↦ 1_n} : T_a(ℍ^n) →ₗ[ℝ] ℝ^n`. -/
noncomputable def oplusLower {n : ℕ} (a : Hyperboloid n) :
    HyperboloidTangent a →ₗ[ℝ] EuclideanVec n :=
  (piTangent n).toLinearMap.comp (parallelTransport a (originPoint n))

/-- Definitional unfolding of `oplusUpper`. -/
lemma oplusUpper_def {m : ℕ} (c : Hyperboloid m) :
    oplusUpper c = (parallelTransport (originPoint m) c).comp (iotaTangent m).toLinearMap :=
  rfl

/-- Definitional unfolding of `oplusLower`. -/
lemma oplusLower_def {n : ℕ} (a : Hyperboloid n) :
    oplusLower a = (piTangent n).toLinearMap.comp (parallelTransport a (originPoint n)) :=
  rfl

@[grind =]
theorem oplusUpper_apply {m : ℕ} (c : Hyperboloid m) (v : EuclideanVec m) :
    oplusUpper c v = parallelTransport (originPoint m) c (iotaTangent m v) :=
  rfl

@[grind =]
theorem oplusLower_apply {n : ℕ} (a : Hyperboloid n) (v : HyperboloidTangent a) :
    oplusLower a v = piTangent n (parallelTransport a (originPoint n) v) :=
  rfl

@[simp, grind =]
theorem oplusLower_comp_oplusUpper {m : ℕ} (c : Hyperboloid m) (v : EuclideanVec m) :
    oplusLower c (oplusUpper c v) = v := by
  rw [oplusLower_apply, oplusUpper_apply, parallelTransport_comp_cancel, piTangent_iotaTangent]

@[simp, grind =]
theorem oplusUpper_comp_oplusLower {m : ℕ} (c : Hyperboloid m) (w : HyperboloidTangent c) :
    oplusUpper c (oplusLower c w) = w := by
  rw [oplusUpper_apply, oplusLower_apply, iotaTangent_piTangent, parallelTransport_comp_cancel]

@[simp, grind =]
theorem oplusUpper_originPoint (m : ℕ) (v : EuclideanVec m) :
    oplusUpper (originPoint m) v = iotaTangent m v := by
  simp [oplusUpper_apply]

@[simp, grind =]
theorem oplusLower_originPoint (n : ℕ) (w : HyperboloidTangent (originPoint n)) :
    oplusLower (originPoint n) w = piTangent n w := by
  simp [oplusLower_apply]

@[simp, grind =]
theorem tangentNorm_oplusUpper {m : ℕ} (c : Hyperboloid m) (v : EuclideanVec m) :
    tangentNorm c (oplusUpper c v) = ‖v‖ := by
  simp [oplusUpper_apply]

@[simp, grind =]
theorem norm_oplusLower {n : ℕ} (a : Hyperboloid n) (w : HyperboloidTangent a) :
    ‖oplusLower a w‖ = tangentNorm a w := by
  have h := tangentNorm_parallelTransport a (originPoint n) w
  rw [tangentNorm_originPoint] at h
  exact h

/-- Scalar rectified linear unit `ReLU(t) = max 0 t`. -/
def relu (t : ℝ) : ℝ :=
  max 0 t

/-- Definitional unfolding of `relu`. -/
lemma relu_def (t : ℝ) : relu t = max 0 t :=
  rfl

@[simp, grind =]
theorem relu_zero : relu 0 = 0 := by
  simp [relu_def]

theorem relu_nonneg (t : ℝ) : 0 ≤ relu t :=
  le_max_left 0 t

theorem relu_of_nonneg {t : ℝ} (ht : 0 ≤ t) : relu t = t :=
  max_eq_right ht

theorem relu_of_nonpos {t : ℝ} (ht : t ≤ 0) : relu t = 0 :=
  max_eq_left ht

/-- Coordinatewise `ReLU` activation on `EuclideanVec m`. -/
def reluVec {m : ℕ} (v : EuclideanVec m) : EuclideanVec m :=
  WithLp.toLp 2 (fun i : Fin m => relu (v i))

/-- Definitional unfolding of `reluVec`. -/
lemma reluVec_def {m : ℕ} (v : EuclideanVec m) :
    reluVec v = WithLp.toLp 2 (fun i : Fin m => relu (v i)) :=
  rfl

@[simp, grind =]
theorem reluVec_apply {m : ℕ} (v : EuclideanVec m) (i : Fin m) :
    reluVec v i = relu (v i) :=
  rfl

@[simp, grind =]
theorem reluVec_zero (m : ℕ) : reluVec (0 : EuclideanVec m) = 0 := by
  ext i
  simp

/-- Matrix-vector product `A v` on Euclidean vectors `EuclideanVec n → EuclideanVec m`. -/
def matMulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanVec n) :
    EuclideanVec m :=
  WithLp.toLp 2 (A *ᵥ (v : Fin n → ℝ))

/-- Definitional unfolding of `matMulVec`. -/
lemma matMulVec_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanVec n) :
    matMulVec A v = WithLp.toLp 2 (A *ᵥ (v : Fin n → ℝ)) :=
  rfl

@[simp, grind =]
theorem matMulVec_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : EuclideanVec n)
    (i : Fin m) :
    matMulVec A v i = (A *ᵥ (v : Fin n → ℝ)) i :=
  rfl

/-- Number of nonzero entries `‖v‖₀` of a Euclidean vector `v : EuclideanVec n`. -/
noncomputable def vecZeroNorm {n : ℕ} (v : EuclideanVec n) : ℕ :=
  ((@Finset.univ (Fin n) _).filter (fun i => v i ≠ 0)).card

/-- Definitional unfolding of `vecZeroNorm`. -/
lemma vecZeroNorm_def {n : ℕ} (v : EuclideanVec n) :
    vecZeroNorm v = ((@Finset.univ (Fin n) _).filter (fun i => v i ≠ 0)).card :=
  rfl

@[simp, grind =]
theorem vecZeroNorm_zero (n : ℕ) :
    vecZeroNorm (0 : EuclideanVec n) = 0 := by
  rw [vecZeroNorm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ h
  exact h rfl

theorem vecZeroNorm_le {n : ℕ} (v : EuclideanVec n) :
    vecZeroNorm v ≤ n := by
  rw [vecZeroNorm_def]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)

/-- Number of nonzero entries `‖A‖₀` of a matrix `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def matZeroNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ((@Finset.univ (Fin m × Fin n) _).filter (fun p => A p.1 p.2 ≠ 0)).card

/-- Definitional unfolding of `matZeroNorm`. -/
lemma matZeroNorm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matZeroNorm A = ((@Finset.univ (Fin m × Fin n) _).filter (fun p => A p.1 p.2 ≠ 0)).card :=
  rfl

@[simp, grind =]
theorem matZeroNorm_zero (m n : ℕ) :
    matZeroNorm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  rw [matZeroNorm_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ h
  exact h rfl

theorem matZeroNorm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matZeroNorm A ≤ m * n := by
  rw [matZeroNorm_def]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Number of nonzero ambient coordinates `‖x‖₀` of `x : Hyperboloid d` in `ℝ × ℝ^d`. -/
noncomputable def hyperboloidZeroNorm {d : ℕ} (x : Hyperboloid d) : ℕ :=
  @ite ℕ ((x.toHyperboloid : ℝ × EuclideanVec d).1 ≠ 0) (Classical.propDecidable _) 1 0 +
    vecZeroNorm (x.toHyperboloid : ℝ × EuclideanVec d).2

/-- Definitional unfolding of `hyperboloidZeroNorm`. -/
lemma hyperboloidZeroNorm_def {d : ℕ} (x : Hyperboloid d) :
    hyperboloidZeroNorm x =
      @ite ℕ ((x.toHyperboloid : ℝ × EuclideanVec d).1 ≠ 0) (Classical.propDecidable _) 1 0 +
        vecZeroNorm (x.toHyperboloid : ℝ × EuclideanVec d).2 :=
  rfl

theorem hyperboloidZeroNorm_eq_one_add {d : ℕ} (x : Hyperboloid d) :
    hyperboloidZeroNorm x = 1 + vecZeroNorm (x.toHyperboloid : ℝ × EuclideanVec d).2 := by
  rw [hyperboloidZeroNorm_def]
  split_ifs with h
  · rfl
  · exact absurd x.time_pos.ne' h

theorem hyperboloidZeroNorm_pos {d : ℕ} (x : Hyperboloid d) :
    0 < hyperboloidZeroNorm x := by
  rw [hyperboloidZeroNorm_eq_one_add]
  omega

theorem hyperboloidZeroNorm_le {d : ℕ} (x : Hyperboloid d) :
    hyperboloidZeroNorm x ≤ d + 1 := by
  rw [hyperboloidZeroNorm_eq_one_add]
  linarith [vecZeroNorm_le (x.toHyperboloid : ℝ × EuclideanVec d).2]

@[simp, grind =]
theorem hyperboloidZeroNorm_originPoint (d : ℕ) :
    hyperboloidZeroNorm (originPoint d) = 1 := by
  rw [hyperboloidZeroNorm_eq_one_add, snd_originPoint, vecZeroNorm_zero, add_zero]

/-- Elementary generalized ReLU HNN hidden layer
`ℒ_{a,b,c,A}(x) = exp_c(overline{\oplus}^c(ReLU • (A underline{\oplus}_a(log_a(x)) + b)))`. -/
noncomputable def hnnLayer {n m : ℕ} (a : Hyperboloid n) (b : EuclideanVec m)
    (c : Hyperboloid m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Hyperboloid n) :
    Hyperboloid m :=
  expMap c (oplusUpper c (reluVec (matMulVec A (oplusLower a (logMap a x)) + b)))

/-- Definitional unfolding of `hnnLayer`. -/
lemma hnnLayer_def {n m : ℕ} (a : Hyperboloid n) (b : EuclideanVec m)
    (c : Hyperboloid m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Hyperboloid n) :
    hnnLayer a b c A x =
      expMap c (oplusUpper c (reluVec (matMulVec A (oplusLower a (logMap a x)) + b))) :=
  rfl

/-- Affine readout HNN layer
`x ↦ exp_c(overline{\oplus}^c(A underline{\oplus}_a(log_a(x)) + b))` without `ReLU`. -/
noncomputable def hnnReadoutLayer {n m : ℕ} (a : Hyperboloid n) (b : EuclideanVec m)
    (c : Hyperboloid m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Hyperboloid n) :
    Hyperboloid m :=
  expMap c (oplusUpper c (matMulVec A (oplusLower a (logMap a x)) + b))

/-- Definitional unfolding of `hnnReadoutLayer`. -/
lemma hnnReadoutLayer_def {n m : ℕ} (a : Hyperboloid n) (b : EuclideanVec m)
    (c : Hyperboloid m) (A : Matrix (Fin m) (Fin n) ℝ) (x : Hyperboloid n) :
    hnnReadoutLayer a b c A x =
      expMap c (oplusUpper c (matMulVec A (oplusLower a (logMap a x)) + b)) :=
  rfl

end HNNLayers

/-! ### Hyperbolic neural networks, MLPs, and ReLU-MLP bridge -/

section Architectures

/-- A Hyperbolic Neural Network (HNN) mapping `ℝ^n → ℍ^d` with `numHidden` hidden `ReLU`
layers, an initial hyperbolic feature map, and an affine hyperbolic readout layer. -/
structure HNN (n d : ℕ) where
  /-- Number of hidden layers `I ≥ 1`. -/
  numHidden : ℕ
  /-- Positivity of the hidden-layer count `0 < I`. -/
  numHidden_pos : 0 < numHidden
  /-- Layer widths `d_0, d_1, …, d_{I+1}`. -/
  layerWidth : Fin (numHidden + 2) → ℕ
  /-- Input width `d_0 = n`. -/
  width_zero : layerWidth 0 = n
  /-- Output width `d_{I+1} = d`. -/
  width_last : layerWidth (Fin.last (numHidden + 1)) = d
  /-- Every layer width is strictly positive. -/
  width_pos : ∀ i, 0 < layerWidth i
  /-- Weight matrices `A^{(i+1)}` of size `d_{i+1} × d_i` for `i = 0, …, I`. -/
  weight : (i : Fin (numHidden + 1)) →
    Matrix (Fin (layerWidth i.succ)) (Fin (layerWidth i.castSucc)) ℝ
  /-- Euclidean bias vectors `b^{(i+1)} ∈ ℝ^{d_{i+1}}` for `i = 0, …, I`. -/
  euclidBias : (i : Fin (numHidden + 1)) → EuclideanVec (layerWidth i.succ)
  /-- Hyperbolic bias points `c^{(i)} ∈ ℍ^{d_i}` for `i = 0, …, I+1`. -/
  hyperBias : (i : Fin (numHidden + 2)) → Hyperboloid (layerWidth i)

namespace HNN

/-- Single layer step of an HNN at layer index `i : Fin (f.numHidden + 1)`: hidden layers apply
`hnnLayer` and the final readout layer applies `hnnReadoutLayer`. -/
noncomputable def stepLayer {n d : ℕ} (f : HNN n d) (i : Fin (f.numHidden + 1))
    (h : Hyperboloid (f.layerWidth i.castSucc)) :
    Hyperboloid (f.layerWidth i.succ) :=
  if i.val < f.numHidden then
    hnnLayer (f.hyperBias i.castSucc) (f.euclidBias i) (f.hyperBias i.succ) (f.weight i) h
  else
    hnnReadoutLayer (f.hyperBias i.castSucc) (f.euclidBias i) (f.hyperBias i.succ) (f.weight i) h

/-- Prefix evaluation `x^{(i)} ∈ ℍ^{d_i}` of an HNN for `i = 0, …, I+1`. -/
noncomputable def evalPrefix {n d : ℕ} (f : HNN n d) (x : EuclideanVec n) :
    (i : Fin (f.numHidden + 2)) → Hyperboloid (f.layerWidth i) :=
  Fin.induction
    (expMap (f.hyperBias 0) (oplusUpper (f.hyperBias 0) (euclidReindex f.width_zero.symm x)))
    (fun i h => f.stepLayer i h)

@[simp]
theorem evalPrefix_zero {n d : ℕ} (f : HNN n d) (x : EuclideanVec n) :
    f.evalPrefix x 0 =
      expMap (f.hyperBias 0) (oplusUpper (f.hyperBias 0) (euclidReindex f.width_zero.symm x)) :=
  Fin.induction_zero ..

@[simp]
theorem evalPrefix_succ {n d : ℕ} (f : HNN n d) (x : EuclideanVec n)
    (i : Fin (f.numHidden + 1)) :
    f.evalPrefix x i.succ = f.stepLayer i (f.evalPrefix x i.castSucc) :=
  Fin.induction_succ ..

theorem evalPrefix_castSucc_succ {n d : ℕ} (f : HNN n d) (x : EuclideanVec n)
    (i : Fin f.numHidden) :
    f.evalPrefix x i.castSucc.succ =
      hnnLayer (f.hyperBias i.castSucc.castSucc) (f.euclidBias i.castSucc)
        (f.hyperBias i.castSucc.succ) (f.weight i.castSucc)
        (f.evalPrefix x i.castSucc.castSucc) := by
  rw [evalPrefix_succ, stepLayer]
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

@[simp]
theorem evalPrefix_last {n d : ℕ} (f : HNN n d) (x : EuclideanVec n) :
    f.evalPrefix x (Fin.last (f.numHidden + 1)) =
      hnnReadoutLayer (f.hyperBias (Fin.last f.numHidden).castSucc)
        (f.euclidBias (Fin.last f.numHidden)) (f.hyperBias (Fin.last (f.numHidden + 1)))
        (f.weight (Fin.last f.numHidden))
        (f.evalPrefix x (Fin.last f.numHidden).castSucc) := by
  change f.evalPrefix x (Fin.last f.numHidden).succ = _
  rw [evalPrefix_succ, stepLayer]
  split_ifs with h
  · simp at h
  · rfl

/-- Evaluation map `f : ℝ^n → ℍ^d` of an HNN. -/
noncomputable def eval {n d : ℕ} (f : HNN n d) (x : EuclideanVec n) : Hyperboloid d :=
  hyperboloidReindex f.width_last (f.evalPrefix x (Fin.last (f.numHidden + 1)))

/-- Definitional unfolding of `HNN.eval`. -/
lemma eval_def {n d : ℕ} (f : HNN n d) (x : EuclideanVec n) :
    f.eval x = hyperboloidReindex f.width_last (f.evalPrefix x (Fin.last (f.numHidden + 1))) :=
  rfl

/-- Depth `I + 1` of an HNN. -/
def depth {n d : ℕ} (f : HNN n d) : ℕ :=
  f.numHidden + 1

/-- Definitional unfolding of `HNN.depth`. -/
lemma depth_def {n d : ℕ} (f : HNN n d) : f.depth = f.numHidden + 1 :=
  rfl

/-- Width `max_{i=0,…,I+1} d_i` of an HNN. -/
def width {n d : ℕ} (f : HNN n d) : ℕ :=
  Finset.univ.sup f.layerWidth

/-- Definitional unfolding of `HNN.width`. -/
lemma width_def {n d : ℕ} (f : HNN n d) : f.width = Finset.univ.sup f.layerWidth :=
  rfl

theorem width_ge_input {n d : ℕ} (f : HNN n d) : n ≤ f.width := by
  calc
    n = f.layerWidth 0 := f.width_zero.symm
    _ ≤ f.width := Finset.le_sup (Finset.mem_univ 0)

theorem width_ge_output {n d : ℕ} (f : HNN n d) : d ≤ f.width := by
  calc
    d = f.layerWidth (Fin.last (f.numHidden + 1)) := f.width_last.symm
    _ ≤ f.width := Finset.le_sup (Finset.mem_univ _)

theorem width_pos' {n d : ℕ} (f : HNN n d) : 0 < f.width :=
  lt_of_lt_of_le (f.width_pos 0) (Finset.le_sup (Finset.mem_univ 0))

/-- Total number of nonzero trainable parameters `Par(f)` of an HNN. -/
noncomputable def paramCount {n d : ℕ} (f : HNN n d) : ℕ :=
  hyperboloidZeroNorm (f.hyperBias 0) +
    ∑ i : Fin (f.numHidden + 1),
      (matZeroNorm (f.weight i) + vecZeroNorm (f.euclidBias i) +
        hyperboloidZeroNorm (f.hyperBias i.succ))

/-- Definitional unfolding of `HNN.paramCount`. -/
lemma paramCount_def {n d : ℕ} (f : HNN n d) :
    f.paramCount =
      hyperboloidZeroNorm (f.hyperBias 0) +
        ∑ i : Fin (f.numHidden + 1),
          (matZeroNorm (f.weight i) + vecZeroNorm (f.euclidBias i) +
            hyperboloidZeroNorm (f.hyperBias i.succ)) :=
  rfl

end HNN

/-- A feedforward Multi-Layer Perceptron (MLP) mapping `ℝ^n → ℝ^d` with arbitrary (possibly
discontinuous) scalar activation `σ : ℝ → ℝ`, wrapping `TauCeti.Neuromanifold.MLPSpec ℝ`. -/
structure MLP (n d : ℕ) (σ : ℝ → ℝ) where
  /-- Number of affine-plus-activation layers `L`. -/
  depth : ℕ
  /-- Underlying `TauCeti.Neuromanifold.MLPSpec ℝ depth` specification. -/
  spec : TauCeti.Neuromanifold.MLPSpec ℝ depth
  /-- Every hidden layer applies the activation `σ`. -/
  activation_eq : ∀ j, spec.activation j = σ
  /-- Input layer width equals `n`. -/
  width_zero : spec.width 0 = n
  /-- Output layer width equals `d`. -/
  width_last : spec.width (Fin.last depth) = d
  /-- Layer weight matrices and bias vectors. -/
  params : spec.Parameters

namespace MLP

/-- Evaluation map `f : ℝ^n → ℝ^d` of an MLP. -/
def eval {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) (x : EuclideanVec n) : EuclideanVec d :=
  WithLp.toLp 2 fun j : Fin d =>
    f.spec.realize f.params (fun i => x (Fin.cast f.width_zero i)) (Fin.cast f.width_last.symm j)

/-- Definitional unfolding of `MLP.eval`. -/
lemma eval_def {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) (x : EuclideanVec n) :
    f.eval x =
      WithLp.toLp 2 fun j : Fin d =>
        f.spec.realize f.params (fun i => x (Fin.cast f.width_zero i))
          (Fin.cast f.width_last.symm j) :=
  rfl

/-- Width `max_i d_i` of an MLP. -/
def width {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) : ℕ :=
  Finset.univ.sup f.spec.width

/-- Definitional unfolding of `MLP.width`. -/
lemma width_def {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) :
    f.width = Finset.univ.sup f.spec.width :=
  rfl

theorem width_ge_input {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) : n ≤ f.width := by
  calc
    n = f.spec.width 0 := f.width_zero.symm
    _ ≤ f.width := Finset.le_sup (Finset.mem_univ 0)

theorem width_ge_output {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) : d ≤ f.width := by
  calc
    d = f.spec.width (Fin.last f.depth) := f.width_last.symm
    _ ≤ f.width := Finset.le_sup (Finset.mem_univ _)

/-- Total number of nonzero trainable parameters of an MLP. -/
noncomputable def paramCount {n d : ℕ} {σ : ℝ → ℝ} (f : MLP n d σ) : ℕ :=
  ∑ i : Fin f.depth, (matZeroNorm (f.params i).1 + vecZeroNorm (WithLp.toLp 2 (f.params i).2))

end MLP

namespace HNN

/-- Lift a `ReLU`-activated `TauCeti.Neuromanifold.MLPSpec ℝ (I + 1)` with positive widths
to an `HNN n d` by setting all hyperbolic biases `c^{(i)} = 1_{d_i}`. -/
noncomputable def ofReLUMLP {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1))
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters) : HNN n d where
  numHidden := I
  numHidden_pos := hI
  layerWidth := A.width
  width_zero := hw0
  width_last := hwd
  width_pos := hwpos
  weight := fun i => (θ i).1
  euclidBias := fun i => WithLp.toLp 2 (θ i).2
  hyperBias := fun i => originPoint (A.width i)

theorem ofReLUMLP_evalPrefix {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1)) (hact : ∀ j : Fin I, A.activation j = relu)
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters)
    (x : EuclideanVec n) (i : Fin (I + 2)) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x i =
      expMap (originPoint (A.width i))
        (iotaTangent (A.width i)
          (WithLp.toLp 2 (A.evalPrefix θ (fun k => x (Fin.cast hw0 k)) i))) := by
  induction i using Fin.induction with
  | zero =>
    have hz : (ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (0 : Fin (I + 2)) =
        expMap (originPoint (A.width 0))
          (oplusUpper (originPoint (A.width 0)) (euclidReindex hw0.symm x)) :=
      evalPrefix_zero (ofReLUMLP hI A hw0 hwd hwpos θ) x
    rw [hz, A.evalPrefix_zero, oplusUpper_originPoint]
    rfl
  | succ i ih =>
    by_cases hi : i.val < I
    · have hlayer : A.layerActivation i = relu :=
        (A.layerActivation_of_lt i (by omega)).trans (hact ⟨i.val, hi⟩)
      have hstep :
          (ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (i.succ : Fin (I + 2)) =
            hnnLayer (originPoint (A.width i.castSucc)) (WithLp.toLp 2 (θ i).2)
              (originPoint (A.width i.succ)) (θ i).1
              ((ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (i.castSucc : Fin (I + 2))) := by
        have hs := evalPrefix_succ (ofReLUMLP hI A hw0 hwd hwpos θ) x i
        dsimp only [stepLayer, ofReLUMLP] at hs
        split_ifs at hs
        exact hs
      rw [hstep, ih, A.evalPrefix_succ]
      simp only [hnnLayer_def, logMap_expMap, oplusLower_originPoint, piTangent_iotaTangent,
        oplusUpper_originPoint, hlayer]
      rfl
    · have hval : i.val + 1 = I + 1 := by omega
      have hlayer : A.layerActivation i = id := A.layerActivation_of_val_add_one_eq i hval
      have hstep :
          (ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (i.succ : Fin (I + 2)) =
            hnnReadoutLayer (originPoint (A.width i.castSucc)) (WithLp.toLp 2 (θ i).2)
              (originPoint (A.width i.succ)) (θ i).1
              ((ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (i.castSucc : Fin (I + 2))) := by
        have hs := evalPrefix_succ (ofReLUMLP hI A hw0 hwd hwpos θ) x i
        dsimp only [stepLayer, ofReLUMLP] at hs
        split_ifs at hs
        exact hs
      rw [hstep, ih, A.evalPrefix_succ]
      simp only [hnnReadoutLayer_def, logMap_expMap, oplusLower_originPoint, piTangent_iotaTangent,
        oplusUpper_originPoint, hlayer, id_eq]
      rfl

theorem ofReLUMLP_eval {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1)) (hact : ∀ j : Fin I, A.activation j = relu)
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters)
    (x : EuclideanVec n) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).eval x =
      expMap (originPoint d)
        (iotaTangent d
          (WithLp.toLp 2 fun j : Fin d =>
            A.realize θ (fun k => x (Fin.cast hw0 k)) (Fin.cast hwd.symm j))) := by
  have hcast :
      (ofReLUMLP hI A hw0 hwd hwpos θ).eval x =
        hyperboloidReindex hwd
          ((ofReLUMLP hI A hw0 hwd hwpos θ).evalPrefix x (Fin.last (I + 1))) := rfl
  have hlast := ofReLUMLP_evalPrefix hI A hact hw0 hwd hwpos θ x (Fin.last (I + 1))
  rw [hcast, hlast, hyperboloidReindex_expMap_originPoint]
  congr 2
  ext j
  rw [euclidReindex_apply, TauCeti.Neuromanifold.MLPSpec.realize_def]

theorem ofReLUMLP_eval_eq_of_realize_eq {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1)) (hact : ∀ j : Fin I, A.activation j = relu)
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters)
    {x : EuclideanVec n} {y : Hyperboloid d}
    (hy : (fun j : Fin d =>
        A.realize θ (fun k => x (Fin.cast hw0 k)) (Fin.cast hwd.symm j)) =
      piTangent d (logMap (originPoint d) y)) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).eval x = y := by
  rw [ofReLUMLP_eval hI A hact, hy]
  have hlp : WithLp.toLp 2 (⇑(piTangent d (logMap (originPoint d) y))) =
      piTangent d (logMap (originPoint d) y) := by
    ext j
    rfl
  rw [hlp, iotaTangent_piTangent, expMap_logMap]

@[simp, grind =]
theorem ofReLUMLP_depth {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1))
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).depth = I + 1 :=
  rfl

@[simp, grind =]
theorem ofReLUMLP_width {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1))
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).width = Finset.univ.sup A.width :=
  rfl

theorem ofReLUMLP_paramCount {n d I : ℕ} (hI : 0 < I)
    (A : TauCeti.Neuromanifold.MLPSpec ℝ (I + 1))
    (hw0 : A.width 0 = n) (hwd : A.width (Fin.last (I + 1)) = d)
    (hwpos : ∀ i : Fin (I + 2), 0 < A.width i) (θ : A.Parameters) :
    (ofReLUMLP hI A hw0 hwd hwpos θ).paramCount =
      (∑ i : Fin (I + 1), (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) +
        (I + 2) := by
  simp only [paramCount_def, ofReLUMLP, hyperboloidZeroNorm_originPoint, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  ring

/-- Convert an `MLP n d relu` with `1 < f.depth` and positive widths into an `HNN n d`. -/
noncomputable def ofMLP {n d : ℕ} (f : MLP n d relu) (hf : 1 < f.depth)
    (hfpos : ∀ i, 0 < f.spec.width i) : HNN n d where
  numHidden := f.depth - 1
  numHidden_pos := Nat.sub_pos_of_lt hf
  layerWidth i := f.spec.width (Fin.cast (by omega) i)
  width_zero := by simpa [Fin.cast] using f.width_zero
  width_last := by
    have hlast : (Fin.cast (by omega) (Fin.last (f.depth - 1 + 1)) : Fin (f.depth + 1)) =
        Fin.last f.depth := by
      ext
      simp
    rw [hlast, f.width_last]
  width_pos i := hfpos _
  weight i :=
    (f.params (Fin.cast (by omega) i)).1.reindex
      (Equiv.refl _) (Fin.castOrderIso (by simp)).toEquiv
  euclidBias i := WithLp.toLp 2 (f.params (Fin.cast (by omega) i)).2
  hyperBias i := originPoint (f.spec.width (Fin.cast (by omega) i))

end HNN

end Architectures

/-! ### Section 2 definitional counterexamples and non-vacuity witness -/

section CounterexamplesAndWitness

theorem matZeroNorm_one (m : ℕ) :
    matZeroNorm (1 : Matrix (Fin m) (Fin m) ℝ) = m := by
  classical
  rw [matZeroNorm_def]
  have hfilt :
      ((@Finset.univ (Fin m × Fin m) _).filter
        (fun p => (1 : Matrix (Fin m) (Fin m) ℝ) p.1 p.2 ≠ 0)) =
      (@Finset.univ (Fin m) _).image (fun i => (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Matrix.one_apply,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun hij => ⟨i, rfl, hij⟩, fun ⟨k, hk1, hk2⟩ => hk1 ▸ hk2⟩
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
    Finset.card_univ, Fintype.card_fin]

theorem not_mem_tangent_originPoint_of_fst_one (x : EuclideanVec 1) :
    ((1 : ℝ), x) ∉ TauCeti.Hyperboloid.tangent (originPoint 1).toHyperboloid := by
  rw [TauCeti.Hyperboloid.mem_tangent, val_originPoint]
  simp

/-- Counterexample to the source claim that `T_{1_1}(ℍ^1)` consists of vectors with time
coordinate `1`: in `ℝ × EuclideanVec 1`, `(1, 0)` does not lie in `T_{1_1}(ℍ^1)`. -/
theorem not_mem_tangent_originPoint_one :
    ((1 : ℝ), (0 : EuclideanVec 1)) ∉
      TauCeti.Hyperboloid.tangent (originPoint 1).toHyperboloid :=
  not_mem_tangent_originPoint_of_fst_one 0

/-- Counterexample to the literal `cosh` distance formula `(√(-κ))⁻¹ * cosh(-⟨x, y⟩_L)`:
on the diagonal `y = x`, it evaluates to `(√(-κ))⁻¹ * cosh 1 ≠ 0`. -/
theorem literalCoshDist_self_ne_zero {d : ℕ} {κ : ℝ} (hκ : κ < 0) (x : Hyperboloid d) :
    (Real.sqrt (-κ))⁻¹ *
      Real.cosh (-TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) x.toHyperboloid) ≠
      0 := by
  have h1 : 0 < (Real.sqrt (-κ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hκ))
  have h2 : 0 < Real.cosh
      (-TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) x.toHyperboloid) :=
    Real.cosh_pos _
  exact (mul_pos h1 h2).ne'

/-- Counterexample to the literal exponential map formula dividing by `⟨v, v⟩_L = 4` instead of
`√⟨v, v⟩_L = 2` at the unit hyperboloid basepoint `(1, 0)` and tangent vector `(0, 2)`: the
resulting point does not lie on `TauCeti.hyperboloid ℝ`. -/
theorem literalExpFormula_notMem_hyperboloid :
    Real.cosh 2 • ((1 : ℝ), (0 : ℝ)) + (Real.sinh 2 / 4) • ((0 : ℝ), (2 : ℝ)) ∉
      TauCeti.hyperboloid ℝ := by
  intro hmem
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def] at hmem
  have hsinh_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hnorm : Real.cosh 2 ^ 2 - (Real.sinh 2 / 4 * 2) ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, abs_of_pos hsinh_pos] using hmem.2
  have hsq : Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 2
  nlinarith [sq_pos_iff.mpr hsinh_pos.ne']

/-- Counterexample showing that the literal `(space, time)` tuple
`cosh 2 • (0, 1) + (sinh 2 / 4) • (2, 0)` also does not lie on `TauCeti.hyperboloid ℝ`. -/
theorem literalExpFormula_spaceTimeTuple_notMem_hyperboloid :
    Real.cosh 2 • ((0 : ℝ), (1 : ℝ)) + (Real.sinh 2 / 4) • ((2 : ℝ), (0 : ℝ)) ∉
      TauCeti.hyperboloid ℝ := by
  intro hmem
  rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def] at hmem
  have hsinh_pos : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hnorm : (Real.sinh 2 / 4 * 2) ^ 2 - Real.cosh 2 ^ 2 = 1 := by
    simpa [Real.norm_eq_abs, abs_of_pos hsinh_pos] using hmem.2
  have hsq : Real.cosh 2 ^ 2 - Real.sinh 2 ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq 2
  nlinarith [sq_nonneg (Real.sinh 2)]

/-- Closed-form logarithmic expression for Lorentzian parallel transport along the unique
geodesic joining distinct points `x ≠ b` (Equation (1) of `arXiv:2308.09250v1`). -/
theorem val_parallelTransport_eq_log {d : ℕ} {x b : Hyperboloid d} (hxb : x ≠ b)
    (u : HyperboloidTangent x) :
    ((parallelTransport x b u : HyperboloidTangent b) : ℝ × EuclideanVec d) =
      (u : ℝ × EuclideanVec d) -
        (TauCeti.lorentzForm (logMap x b : ℝ × EuclideanVec d) u / dist x b ^ 2) •
          ((logMap x b : ℝ × EuclideanVec d) + (logMap b x : ℝ × EuclideanVec d)) := by
  have hbx : b ≠ x := hxb.symm
  rw [val_parallelTransport, val_logMap_of_ne hbx, val_logMap_of_ne hxb]
  set D : ℝ := dist x b
  set c : ℝ := TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) b.toHyperboloid
  have hDpos : 0 < D := dist_pos.mpr hxb
  have hDne : D ≠ 0 := hDpos.ne'
  have hsinh : Real.sinh D ≠ 0 := (Real.sinh_pos_iff.mpr hDpos).ne'
  have hc : c = -Real.cosh D := by
    have hcosh := PaperLib.Geometry.Hyperbolic.HyperboloidSpace.cosh_dist x b
    linarith
  have h1c : 1 - c ≠ 0 := (PaperLib.HyperboloidSpace.one_sub_lorentzForm_pos x b).ne'
  have hxu : TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) u = 0 :=
    TauCeti.Hyperboloid.lorentzForm_eq_zero_of_mem_tangent x.toHyperboloid u.2
  have hsq : Real.sinh D ^ 2 = c ^ 2 - 1 := by
    rw [hc, neg_sq]
    linarith [Real.cosh_sq_sub_sinh_sq D]
  have hbx_comm :
      TauCeti.lorentzForm (b.toHyperboloid : ℝ × EuclideanVec d) x.toHyperboloid = c :=
    TauCeti.lorentzForm_comm _ _
  have hpair :
      TauCeti.lorentzForm
          ((D / Real.sinh D) •
            ((b.toHyperboloid : ℝ × EuclideanVec d) +
              c • (x.toHyperboloid : ℝ × EuclideanVec d)))
          (u : ℝ × EuclideanVec d) =
        (D / Real.sinh D) *
          TauCeti.lorentzForm (b.toHyperboloid : ℝ × EuclideanVec d) u := by
    have hlin :
        TauCeti.lorentzForm
            ((D / Real.sinh D) •
              ((b.toHyperboloid : ℝ × EuclideanVec d) +
                c • (x.toHyperboloid : ℝ × EuclideanVec d)))
            (u : ℝ × EuclideanVec d) =
          (D / Real.sinh D) *
            (TauCeti.lorentzForm (b.toHyperboloid : ℝ × EuclideanVec d) u +
              c * TauCeti.lorentzForm (x.toHyperboloid : ℝ × EuclideanVec d) u) := by
      simp
      ring
    rw [hxu, mul_zero, add_zero] at hlin
    exact hlin
  rw [dist_comm b x, hbx_comm, hpair]
  have hvec :
      ((D / Real.sinh D) •
          ((b.toHyperboloid : ℝ × EuclideanVec d) +
            c • (x.toHyperboloid : ℝ × EuclideanVec d)) +
        (D / Real.sinh D) •
          ((x.toHyperboloid : ℝ × EuclideanVec d) +
            c • (b.toHyperboloid : ℝ × EuclideanVec d))) =
        ((D / Real.sinh D) * (1 + c)) •
          ((x.toHyperboloid : ℝ × EuclideanVec d) + b.toHyperboloid) := by
    ext <;> simp <;> ring
  rw [hvec, smul_smul, sub_eq_add_neg (u : ℝ × EuclideanVec d), ← neg_smul]
  congr 2
  field_simp [hDne, hsinh, h1c]
  rw [hsq]
  ring

/-- Counterexample to the sign typo `y - ⟨x | y⟩_M x` in the Section 2.1 `log_x(y)` display
(`arXiv:2308.09250v1`): for `x = (1, 0)` and `y = (cosh 1, sinh 1)` on `ℍ^1`,
`y - ⟨x | y⟩_M x` has time coordinate `2 * cosh 1 ≠ 0` and thus does not lie in `T_{1_1}(ℍ^1)`. -/
theorem literalLogFormula_notMem_tangent :
    let x : ℝ × EuclideanVec 1 := (1, 0)
    let y : ℝ × EuclideanVec 1 := (Real.cosh 1, WithLp.toLp 2 ![Real.sinh 1])
    y - TauCeti.lorentzForm x y • x ∉
      TauCeti.Hyperboloid.tangent (originPoint 1).toHyperboloid := by
  intro x y hmem
  rw [TauCeti.Hyperboloid.mem_tangent, val_originPoint] at hmem
  have hxy : TauCeti.lorentzForm x y = -Real.cosh 1 := by
    simp [x, y, TauCeti.lorentzForm_apply]
  have hfst : (y - TauCeti.lorentzForm x y • x).1 = 2 * Real.cosh 1 := by
    simp [x, y, hxy]
    ring
  have hzero : (y - TauCeti.lorentzForm x y • x).1 = 0 := by
    simpa [eq_comm] using hmem
  linarith [Real.cosh_pos 1]

/-- Concrete non-degenerate witness on `ℝ^2 → ℍ^2` at curvature `κ = -4` exercising
`CurvedHyperbolicSpace`, `HNN`, `MLP`, `HNN.ofReLUMLP`, `hyperbolicDist`, and `paramCount`. -/
theorem exists_curvedHyperboloid_hnn_mlp_witness :
    ∃ (κ : ℝ) (hκ : κ < 0) (f : HNN 2 2) (x : EuclideanVec 2),
      f.depth = 2 ∧ f.width = 2 ∧ f.paramCount = 7 ∧
        dist (⟨originPoint 2⟩ : CurvedHyperbolicSpace 2 κ hκ) ⟨f.eval x⟩ = ‖x‖ / 2 := by
  have hκ : (-4 : ℝ) < 0 := by norm_num
  let A : TauCeti.Neuromanifold.MLPSpec ℝ 2 :=
    { width := fun _ => 2
      activation := fun _ => relu }
  have hact : ∀ j : Fin 1, A.activation j = relu := fun _ => rfl
  have hw0 : A.width 0 = 2 := rfl
  have hwd : A.width (Fin.last 2) = 2 := rfl
  have hwpos : ∀ i : Fin 3, 0 < A.width i := fun _ => Nat.zero_lt_two
  let θ : A.Parameters := fun _ => ((1 : Matrix (Fin 2) (Fin 2) ℝ), 0)
  let f : HNN 2 2 := HNN.ofReLUMLP Nat.one_pos A hw0 hwd hwpos θ
  let x : EuclideanVec 2 := WithLp.toLp 2 ![1, 2]
  have hwidth : f.width = 2 := by
    rw [HNN.ofReLUMLP_width]
    exact le_antisymm (Finset.sup_le fun _ _ => le_rfl)
      (Finset.le_sup (f := A.width) (Finset.mem_univ 0))
  have hpar : f.paramCount = 7 := by
    rw [HNN.ofReLUMLP_paramCount]
    have hsum :
        (∑ i : Fin 2, (matZeroNorm (θ i).1 + vecZeroNorm (WithLp.toLp 2 (θ i).2))) = 4 := by
      have h0 : matZeroNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) = 2 := matZeroNorm_one 2
      simp [θ, h0]
    rw [hsum]
  have hrealize :
      (WithLp.toLp 2 fun j : Fin 2 =>
        A.realize θ (fun k => x (Fin.cast hw0 k)) (Fin.cast hwd.symm j)) = x := by
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp = x.ofLp := Matrix.one_mulVec _
    have hpre1 : A.evalPrefix θ x.ofLp 1 = x.ofLp := by
      have hs0 := A.evalPrefix_succ θ x.ofLp 0
      have hz0 := A.evalPrefix_zero θ x.ofLp
      have hact0 : A.layerActivation 0 = relu := A.layerActivation_of_lt 0 (by decide)
      ext k
      rw [show (1 : Fin 3) = Fin.succ 0 from rfl, hs0,
        show Fin.castSucc (0 : Fin 2) = 0 from rfl, hz0, hact0]
      change relu (((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp) k + 0) = x.ofLp k
      rw [congrFun h01 k, add_zero]
      fin_cases k <;> exact relu_of_nonneg (by norm_num [x])
    have hreal : A.realize θ x.ofLp = x.ofLp := by
      rw [A.realize_succ θ x.ofLp,
        show A.evalPrefix θ x.ofLp (Fin.last 1).castSucc = x.ofLp from hpre1]
      ext j
      change ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x.ofLp + 0) j = x.ofLp j
      rw [Pi.add_apply, congrFun h01 j, Pi.zero_apply, add_zero]
    ext j
    exact congrFun hreal j
  have heval : f.eval x = expMap (originPoint 2) (iotaTangent 2 x) := by
    rw [HNN.ofReLUMLP_eval Nat.one_pos A hact, hrealize]
  have hdist : dist (⟨originPoint 2⟩ : CurvedHyperbolicSpace 2 (-4) hκ) ⟨f.eval x⟩ = ‖x‖ / 2 := by
    rw [CurvedHyperbolicSpace.dist_eq, hyperbolicDist_def, heval,
      dist_originPoint_expMap_iotaTangent]
    have hsqrt4 : Real.sqrt (-(-4 : ℝ)) = 2 := by
      rw [show (-(-4 : ℝ)) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4, inv_mul_eq_div]
  exact ⟨-4, hκ, f, x, rfl, hwidth, hpar, hdist⟩

end CounterexamplesAndWitness

end Papers.arxiv_2308_09250
