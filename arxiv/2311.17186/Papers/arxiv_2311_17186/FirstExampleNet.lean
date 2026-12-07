module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sören von der Gracht, Eddie Nijholt, Bob
   Rink, "Higher order interactions lead to "reluctant" synchrony breaking", arXiv:2311.17186,
   https://arxiv.org/abs/2311.17186, DOI: https://doi.org/10.1098/rspa.2023.0945. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2311_17186.Hypernetwork
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Five-Node Augmented Hypernetwork, Robust Synchrony Lattice & Spatial Jacobian

Formalization of the five-node augmented hypernetwork of Figure 1, its admissible scalar ODE
family, the complete classification of its robust synchrony subspaces, and the $5 \times 5$ spatial
Jacobian matrix and spectrum at the origin from Section 2 and Examples 3.1 and 3.3 of Sören von der
Gracht, Eddie Nijholt, and Bob Rink, *Higher order interactions lead to "reluctant" synchrony
breaking* (`arXiv:2311.17186v3`).

The companion bifurcation-branch analysis (implicit-function-theorem auxiliary branches, concrete
transcritical realization, and exact cubic $O(\lambda^3)$ reluctant synchrony breaking) is developed
in `Papers.arxiv-2311.17186.FirstExample`.

## Main declarations

- **Three-node feedforward core and five-node augmented hypernetwork**:
  `Hypernetwork.FirstExEdge`, `Hypernetwork.firstExCore`, `Hypernetwork.firstExHRel`,
  `Hypernetwork.isTypeConsistent_firstExCore`, `Hypernetwork.firstExNet`,
  `Hypernetwork.isTypeConsistent_firstExNet`, `Hypernetwork.firstExCoreResponse`,
  `Hypernetwork.firstExCoreParamResponse`, `Hypernetwork.firstExAuxResponse`,
  `Hypernetwork.firstExAuxParamResponse`, `Hypernetwork.IsFirstExPairSymmetric`,
  `Hypernetwork.firstExScalarField`, `Hypernetwork.firstExParamScalarField`,
  `Hypernetwork.isAdmissibleScalarField_firstExNet`,
  `Hypernetwork.isAdmissibleParamScalarField_firstExNet`,
  `Hypernetwork.firstExParamScalarField_components`.
- **Classification of robust synchrony subspaces**:
  `Hypernetwork.firstExPart01`, `Hypernetwork.firstExPart012`,
  `Hypernetwork.firstExPart01Aux`, `Hypernetwork.firstExPart012Aux`,
  `Hypernetwork.isRobustSynchrony_firstExNet_iff`.
- **Spatial Jacobian matrix and spectrum at the origin**:
  `Hypernetwork.firstExFin5Equiv`, `Hypernetwork.firstExVecField5`,
  `Hypernetwork.firstExJacobian`, `Hypernetwork.HasFirstExCoreLinearPart`,
  `Hypernetwork.HasFirstExAuxLinearPart`, `Hypernetwork.fderiv_F_sym_pairs`,
  `Hypernetwork.toMatrix_fderiv_firstExVecField5`, `Hypernetwork.charpoly_firstExJacobian`,
  `Hypernetwork.hasEigenvalue_firstExJacobian_iff`,
  `Hypernetwork.eigenspace_firstExJacobian_aux`,
  `Hypernetwork.finrank_eigenspace_firstExJacobian_aux`.

## Source correspondence

- Section 2,
  and the $5 \times 5$ Jacobian and eigenvalue analysis (lines 171–239):
  `Hypernetwork.firstExCore`, `Hypernetwork.firstExNet`, `Hypernetwork.IsFirstExPairSymmetric`,
  `Hypernetwork.firstExParamScalarField_components`, `Hypernetwork.firstExJacobian`,
  `Hypernetwork.toMatrix_fderiv_firstExVecField5`, `Hypernetwork.charpoly_firstExJacobian`,
  `Hypernetwork.finrank_eigenspace_firstExJacobian_aux`.
- Section 3 Examples 3.1 and 3.3 (lines 388–390, 412–416):
  `Hypernetwork.firstExPart01`, `Hypernetwork.firstExPart012`,
  `Hypernetwork.firstExPart01Aux`, `Hypernetwork.firstExPart012Aux`,
  `Hypernetwork.isRobustSynchrony_firstExNet_iff`.

## Formalization Notes

None.
-/

public section

open Filter Finset Asymptotics Polynomial
open scoped ContDiff Topology

namespace Papers.arxiv_2311_17186.Hypernetwork

/-! ### 1. Concrete 3-Node Feedforward Core & 5-Node Augmented Hypernetwork -/

/-- Directed dyadic edge carrier `Fin 3 × Fin 3` of the three-node feedforward core hypernetwork:
pair `(v, c)` represents the incoming arrow of color/slot `c : Fin 3` targeting core vertex
`v : Fin 3`. -/
abbrev FirstExEdge : Type := Fin 3 × Fin 3

/-- Source vertex map for the three incoming arrow slots of `firstExCore`:
slot `0` is the self-loop `v → v`; slot `1` sends `0 ↦ 0, 1 ↦ 1, 2 ↦ 1`; slot `2` sends
`0 ↦ 0, 1 ↦ 0, 2 ↦ 2`, matching `\label{vectorfieldex1}` and Figure 1. -/
def firstExCoreSource : FirstExEdge → Fin 3
  | (v, ⟨0, _⟩) => v | (⟨0, _⟩, ⟨1, _⟩) => 0 | (⟨1, _⟩, ⟨1, _⟩) => 1 | (⟨2, _⟩, ⟨1, _⟩) => 1
  | (⟨0, _⟩, ⟨2, _⟩) => 0 | (⟨1, _⟩, ⟨2, _⟩) => 0 | (⟨2, _⟩, ⟨2, _⟩) => 2

theorem firstExCoreSource_def (e : FirstExEdge) :
    firstExCoreSource e = match e with
      | (v, ⟨0, _⟩) => v | (⟨0, _⟩, ⟨1, _⟩) => 0 | (⟨1, _⟩, ⟨1, _⟩) => 1 | (⟨2, _⟩, ⟨1, _⟩) => 1
      | (⟨0, _⟩, ⟨2, _⟩) => 0 | (⟨1, _⟩, ⟨2, _⟩) => 0 | (⟨2, _⟩, ⟨2, _⟩) => 2 := by rfl

@[simp, grind =] theorem firstExCoreSource_zero (v : Fin 3) : firstExCoreSource (v, 0) = v := by rfl
@[simp, grind =] theorem firstExCoreSource_zero_one : firstExCoreSource (0, 1) = 0 := by rfl
@[simp, grind =] theorem firstExCoreSource_one_one : firstExCoreSource (1, 1) = 1 := by rfl
@[simp, grind =] theorem firstExCoreSource_two_one : firstExCoreSource (2, 1) = 1 := by rfl
@[simp, grind =] theorem firstExCoreSource_zero_two : firstExCoreSource (0, 2) = 0 := by rfl
@[simp, grind =] theorem firstExCoreSource_one_two : firstExCoreSource (1, 2) = 0 := by rfl
@[simp, grind =] theorem firstExCoreSource_two_two : firstExCoreSource (2, 2) = 2 := by rfl

/-- The three-node dyadic feedforward core hypernetwork of Figure 1 (Example 3.3). -/
@[expose]
def firstExCore : Hypernetwork (Fin 3) FirstExEdge where
  order _ := 1
  order_pos _ := Nat.zero_lt_one
  source e _ := firstExCoreSource e
  target e := e.1

theorem firstExCore_def :
    firstExCore =
      { order := fun _ ↦ 1
        order_pos := fun _ ↦ Nat.zero_lt_one
        source := fun e _ ↦ firstExCoreSource e
        target := Prod.fst } := by rfl

@[simp, grind =] theorem firstExCore_order (e : FirstExEdge) : firstExCore.order e = 1 := by rfl
@[simp, grind =] theorem firstExCore_source (e : FirstExEdge) (i : Fin 1) :
    firstExCore.source e i = firstExCoreSource e := by rfl
@[simp, grind =] theorem firstExCore_target (e : FirstExEdge) : firstExCore.target e = e.1 := by rfl

/-- Hyperedge-type equivalence relation on `FirstExEdge`: two dyadic core arrows have the same
color/type if and only if they occupy the same input slot `e₁.2 = e₂.2`. -/
def firstExHRel : Setoid FirstExEdge where
  r e₁ e₂ := e₁.2 = e₂.2
  iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem firstExHRel_def (e₁ e₂ : FirstExEdge) :
    (firstExHRel e₁ e₂) = (e₁.2 = e₂.2) := by rfl

@[simp, grind =] theorem firstExHRel_iff {e₁ e₂ : FirstExEdge} :
    firstExHRel e₁ e₂ ↔ e₁.2 = e₂.2 := Iff.rfl

/-- Canonical bijection identifying the three incoming edges at core node `v` with `Fin 3`. -/
def firstExCoreIncomingEquiv (v : Fin 3) : Fin 3 ≃ firstExCore.IncomingEdge v where
  toFun c := ⟨(v, c), rfl⟩
  invFun h := h.1.2
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl

@[simp, grind =] theorem firstExCoreIncomingEquiv_apply (v c : Fin 3) :
    (firstExCoreIncomingEquiv v c).1 = (v, c) := by rfl

@[simp, grind =] theorem firstExCoreIncomingEquiv_symm_apply (v : Fin 3)
    (h : firstExCore.IncomingEdge v) :
    (firstExCoreIncomingEquiv v).symm h = h.1.2 := by rfl

/-- Type consistency of `(firstExCore, ⊤, firstExHRel)`: all three core nodes share one vertex
type and each receives exactly one arrow of each slot color `0, 1, 2`. -/
theorem isTypeConsistent_firstExCore : firstExCore.IsTypeConsistent ⊤ firstExHRel where
  incoming_equiv {_ _} _ :=
    ⟨(firstExCoreIncomingEquiv _).symm.trans (firstExCoreIncomingEquiv _), fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩
  order_eq {_ _} _ := rfl
  source_rel {_ _} _ _ := trivial

/-- The five-node order-2 augmented hypernetwork $\mathbf{N}^\diamondsuit$ of Figure 1
(Example 3.3), obtained by augmenting `firstExCore` (`k = 2`). -/
@[expose]
def firstExNet : Hypernetwork (AugNode (Fin 3)) (AugEdge 2 FirstExEdge) :=
  firstExCore.augmented (Nat.le_succ 1)

theorem firstExNet_def : firstExNet = firstExCore.augmented (Nat.le_succ 1) := by rfl

/-- Type consistency of the augmented five-node hypernetwork `firstExNet`. -/
theorem isTypeConsistent_firstExNet :
    firstExNet.IsTypeConsistent (augVRel ⊤) (augHRel firstExHRel) :=
  isTypeConsistent_augmented_top isTypeConsistent_firstExCore (Nat.le_succ 1)

/-- Extraction of the 3-slot scalar input vector `(u₀, u₁, u₂) : Fin 3 → ℝ` at core vertex `v`. -/
def firstExCoreExtract (v : Fin 3) (U : firstExCore.ScalarInput v) : Fin 3 → ℝ :=
  fun c ↦ U (firstExCoreIncomingEquiv v c) ⟨0, Nat.zero_lt_one⟩

theorem firstExCoreExtract_def (v : Fin 3) (U : firstExCore.ScalarInput v) :
    firstExCoreExtract v U = fun c ↦ U (firstExCoreIncomingEquiv v c) ⟨0, Nat.zero_lt_one⟩ := by
  rfl

@[simp, grind =] theorem firstExCoreExtract_apply (v : Fin 3) (U : firstExCore.ScalarInput v)
    (c : Fin 3) :
    firstExCoreExtract v U c = U (firstExCoreIncomingEquiv v c) ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- Non-parametric core response family induced by `g : (Fin 3 → ℝ) → ℝ`. -/
def firstExCoreResponse (g : (Fin 3 → ℝ) → ℝ) : firstExCore.ScalarResponseFamily :=
  fun v U ↦ g (firstExCoreExtract v U)

theorem firstExCoreResponse_def (g : (Fin 3 → ℝ) → ℝ) :
    firstExCoreResponse g = fun v U ↦ g (firstExCoreExtract v U) := by rfl

@[simp, grind =] theorem firstExCoreResponse_apply (g : (Fin 3 → ℝ) → ℝ) (v : Fin 3)
    (U : firstExCore.ScalarInput v) :
    firstExCoreResponse g v U = g (firstExCoreExtract v U) := by rfl

/-- Parametric core response family induced by `G : (Fin 3 → ℝ) × ℝ → ℝ`. -/
def firstExCoreParamResponse (G : (Fin 3 → ℝ) × ℝ → ℝ) : firstExCore.ScalarParamResponseFamily :=
  fun v p ↦ G (firstExCoreExtract v p.1, p.2)

theorem firstExCoreParamResponse_def (G : (Fin 3 → ℝ) × ℝ → ℝ) :
    firstExCoreParamResponse G = fun v p ↦ G (firstExCoreExtract v p.1, p.2) := by rfl

@[simp, grind =] theorem firstExCoreParamResponse_apply (G : (Fin 3 → ℝ) × ℝ → ℝ) (v : Fin 3)
    (p : firstExCore.ScalarInput v × ℝ) :
    firstExCoreParamResponse G v p = G (firstExCoreExtract v p.1, p.2) := by rfl

private theorem firstExCore_incoming_unique {v w : Fin 3}
    (α : firstExCore.IncomingEdge v ≃ firstExCore.IncomingEdge w)
    (hα : ∀ h, firstExHRel h.1 (α h).1) (c : Fin 3) :
    α (firstExCoreIncomingEquiv v c) = firstExCoreIncomingEquiv w c := by
  have hc : (α (firstExCoreIncomingEquiv v c)).1.2 = c :=
    (firstExHRel_iff.mp (hα (firstExCoreIncomingEquiv v c))).symm
  rcases h : α (firstExCoreIncomingEquiv v c) with ⟨⟨w', c'⟩, hw'⟩
  obtain rfl : w' = w := hw'
  obtain rfl : c' = c := by simpa [h] using hc
  rfl

/-- Every core response `firstExCoreResponse g` is bijection-symmetric on `firstExCore`. -/
theorem isScalarSymmetricResponse_firstExCoreResponse (g : (Fin 3 → ℝ) → ℝ) :
    firstExCore.IsScalarSymmetricResponse ⊤ firstExHRel isTypeConsistent_firstExCore
      (firstExCoreResponse g) := by
  rw [isScalarSymmetricResponse_iff]
  intro v w _ α hα U
  simp only [firstExCoreResponse_apply]
  congr 1; ext c
  simp only [firstExCoreExtract_apply, pullbackScalarInput_apply]
  have hcast : ∀ (e₁ e₂ : firstExCore.IncomingEdge w) (_ : e₁ = e₂)
      (hm : 1 = firstExCore.order e₁.1),
      U e₁ (Fin.cast hm ⟨0, Nat.zero_lt_one⟩) = U e₂ ⟨0, Nat.zero_lt_one⟩ := by
    rintro _ _ rfl _; rfl
  exact (hcast _ _ (firstExCore_incoming_unique α hα c) _).symm

/-- Every parametric core response `firstExCoreParamResponse G` is bijection-symmetric on
`firstExCore`. -/
theorem isParamScalarSymmetricResponse_firstExCoreParamResponse (G : (Fin 3 → ℝ) × ℝ → ℝ) :
    firstExCore.IsParamScalarSymmetricResponse ⊤ firstExHRel isTypeConsistent_firstExCore
      (firstExCoreParamResponse G) := by
  rw [isParamScalarSymmetricResponse_iff]
  intro v w hvw α hα U lam
  exact isScalarSymmetricResponse_iff.mp
    (isScalarSymmetricResponse_firstExCoreResponse (fun u ↦ G (u, lam))) hvw α hα U

/-- Smoothness of `firstExCoreResponse g` from `ContDiff ℝ ∞ g`. -/
theorem isSmoothScalarResponse_firstExCoreResponse {g : (Fin 3 → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g) :
    firstExCore.IsSmoothScalarResponse (firstExCoreResponse g) := by
  classical
  rw [isSmoothScalarResponse_iff]
  intro v
  refine hg.comp (contDiff_pi.mpr fun c ↦ ?_)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
    (contDiff_apply ℝ (fun e : firstExCore.IncomingEdge v ↦ Fin (firstExCore.order e.1) → ℝ)
      (firstExCoreIncomingEquiv v c))

/-- Joint smoothness of `firstExCoreParamResponse G` from `ContDiff ℝ ∞ G`. -/
theorem isSmoothParamScalarResponse_firstExCoreParamResponse {G : (Fin 3 → ℝ) × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) :
    firstExCore.IsSmoothParamScalarResponse (firstExCoreParamResponse G) := by
  classical
  rw [isSmoothParamScalarResponse_iff]
  intro v
  refine hG.comp (ContDiff.prodMk (contDiff_pi.mpr fun c ↦ ?_) contDiff_snd)
  exact (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) ⟨0, Nat.zero_lt_one⟩).comp
    ((contDiff_apply ℝ (fun e : firstExCore.IncomingEdge v ↦ Fin (firstExCore.order e.1) → ℝ)
      (firstExCoreIncomingEquiv v c)).comp contDiff_fst)

private theorem firstExCore_extract_edgeState (x : Fin 3 → ℝ) (v : Fin 3) :
    firstExCoreExtract v (fun h ↦ firstExCore.scalarEdgeState x h.1) =
      ![x (firstExCoreSource (v, 0)), x (firstExCoreSource (v, 1)),
        x (firstExCoreSource (v, 2))] := by
  ext ⟨_ | _ | _ | n, hn⟩
  · exact scalarEdgeState_apply firstExCore x _ _
  · exact scalarEdgeState_apply firstExCore x _ _
  · exact scalarEdgeState_apply firstExCore x _ _
  · omega

theorem firstExCore_paramScalarField_zero (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) :
    firstExCore.paramScalarField (firstExCoreParamResponse G) x lam 0 =
      G (![x 0, x 0, x 0], lam) := by
  simp [paramScalarField_apply, firstExCore_extract_edgeState]

theorem firstExCore_paramScalarField_one (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) :
    firstExCore.paramScalarField (firstExCoreParamResponse G) x lam 1 =
      G (![x 1, x 1, x 0], lam) := by
  simp [paramScalarField_apply, firstExCore_extract_edgeState]

theorem firstExCore_paramScalarField_two (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (x : Fin 3 → ℝ) (lam : ℝ) :
    firstExCore.paramScalarField (firstExCoreParamResponse G) x lam 2 =
      G (![x 2, x 1, x 2], lam) := by
  simp [paramScalarField_apply, firstExCore_extract_edgeState]

theorem firstExCore_scalarField_zero (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    firstExCore.scalarField (firstExCoreResponse g) x 0 = g ![x 0, x 0, x 0] := by
  simpa using firstExCore_paramScalarField_zero (fun p ↦ g p.1) x 0

theorem firstExCore_scalarField_one (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    firstExCore.scalarField (firstExCoreResponse g) x 1 = g ![x 1, x 1, x 0] := by
  simpa using firstExCore_paramScalarField_one (fun p ↦ g p.1) x 0

theorem firstExCore_scalarField_two (g : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    firstExCore.scalarField (firstExCoreResponse g) x 2 = g ![x 2, x 1, x 2] := by
  simpa using firstExCore_paramScalarField_two (fun p ↦ g p.1) x 0

/-- Bijection indexing the three even permutations of `Fin 3` (`(0 2 1)`, `1`, `(0 1 2)`) so that
their omitted-zero slices `(x (σ 1), x (σ 2))` are `(x 0, x 1)`, `(x 1, x 2)`, `(x 2, x 0)`,
matching `\label{vectorfieldex1}`. -/
def firstExEvenPerm : Fin 3 ≃ EvenPerm 3 where
  toFun
    | ⟨0, _⟩ => ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide⟩
    | ⟨1, _⟩ => ⟨1, by decide⟩
    | ⟨2, _⟩ => ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide⟩
  invFun σ := if σ.1 0 = 2 then 0 else if σ.1 0 = 0 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv := fun ⟨σ, hσ⟩ ↦ by revert hσ; fin_cases σ <;> decide

@[simp, grind =] theorem firstExEvenPerm_zero_val :
    (firstExEvenPerm 0).1 = Equiv.swap 0 1 * Equiv.swap 0 2 := by rfl
@[simp, grind =] theorem firstExEvenPerm_one_val : (firstExEvenPerm 1).1 = 1 := by rfl
@[simp, grind =] theorem firstExEvenPerm_two_val :
    (firstExEvenPerm 2).1 = Equiv.swap 0 2 * Equiv.swap 0 1 := by rfl

/-- Pair-permutation invariance of an auxiliary response function
`F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ`. -/
def IsFirstExPairSymmetric (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) : Prop :=
  ∀ (Y : ℝ) (p₀ p₁ p₂ : ℝ × ℝ),
    F (Y, (p₁, p₀, p₂)) = F (Y, (p₀, p₁, p₂)) ∧
      F (Y, (p₀, p₂, p₁)) = F (Y, (p₀, p₁, p₂))

theorem isFirstExPairSymmetric_def (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    IsFirstExPairSymmetric F =
      ∀ (Y : ℝ) (p₀ p₁ p₂ : ℝ × ℝ),
        F (Y, (p₁, p₀, p₂)) = F (Y, (p₀, p₁, p₂)) ∧
          F (Y, (p₀, p₂, p₁)) = F (Y, (p₀, p₁, p₂)) := by rfl

@[simp, grind =] theorem isFirstExPairSymmetric_iff
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ} :
    IsFirstExPairSymmetric F ↔
      ∀ (Y : ℝ) (p₀ p₁ p₂ : ℝ × ℝ),
        F (Y, (p₁, p₀, p₂)) = F (Y, (p₀, p₁, p₂)) ∧
          F (Y, (p₀, p₂, p₁)) = F (Y, (p₀, p₁, p₂)) := Iff.rfl

/-- Extraction of the three ordered input pairs `((X_0, X_1), (X_2, X_3), (X_4, X_5))` from an
`EvenPerm 3`-indexed slice family `X : EvenPerm 3 → Fin 2 → ℝ`. -/
def firstExSliceToPairs (X : EvenPerm 3 → Fin 2 → ℝ) : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
  ((X (firstExEvenPerm 0) 0, X (firstExEvenPerm 0) 1),
   (X (firstExEvenPerm 1) 0, X (firstExEvenPerm 1) 1),
   (X (firstExEvenPerm 2) 0, X (firstExEvenPerm 2) 1))

theorem firstExSliceToPairs_def (X : EvenPerm 3 → Fin 2 → ℝ) :
    firstExSliceToPairs X =
      ((X (firstExEvenPerm 0) 0, X (firstExEvenPerm 0) 1),
       (X (firstExEvenPerm 1) 0, X (firstExEvenPerm 1) 1),
       (X (firstExEvenPerm 2) 0, X (firstExEvenPerm 2) 1)) := by rfl

@[simp, grind =] theorem firstExSliceToPairs_evenSlice (x : Fin 3 → ℝ) :
    firstExSliceToPairs (evenSlice x) = ((x 0, x 1), (x 1, x 2), (x 2, x 0)) := by
  rw [firstExSliceToPairs_def]
  simp only [evenSlice_apply, permSlice_apply, firstExEvenPerm_zero_val, firstExEvenPerm_one_val,
    firstExEvenPerm_two_val]
  exact Prod.ext (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide)))
    (Prod.ext (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide)))
      (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide))))

/-- Non-parametric auxiliary response on `EvenPerm 3 → Fin 2 → ℝ` induced by `F`. -/
def firstExAuxResponse (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    ℝ × (EvenPerm 3 → Fin 2 → ℝ) → ℝ :=
  fun q ↦ F (q.1, firstExSliceToPairs q.2)

theorem firstExAuxResponse_def (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    firstExAuxResponse F = fun q ↦ F (q.1, firstExSliceToPairs q.2) := by rfl

@[simp, grind =] theorem firstExAuxResponse_apply (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ)
    (y : ℝ) (X : EvenPerm 3 → Fin 2 → ℝ) :
    firstExAuxResponse F (y, X) = F (y, firstExSliceToPairs X) := by rfl

/-- Parametric auxiliary response on `EvenPerm 3 → Fin 2 → ℝ` induced by `F`. -/
def firstExAuxParamResponse (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ) :
    ℝ × (EvenPerm 3 → Fin 2 → ℝ) × ℝ → ℝ :=
  fun q ↦ F (q.1, firstExSliceToPairs q.2.1, q.2.2)

theorem firstExAuxParamResponse_def (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ) :
    firstExAuxParamResponse F = fun q ↦ F (q.1, firstExSliceToPairs q.2.1, q.2.2) := by rfl

@[simp, grind =] theorem firstExAuxParamResponse_apply
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (y : ℝ) (X : EvenPerm 3 → Fin 2 → ℝ) (lam : ℝ) :
    firstExAuxParamResponse F (y, X, lam) = F (y, firstExSliceToPairs X, lam) := by rfl

private theorem firstEx_perm_three_inv {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hF : IsFirstExPairSymmetric F) (Y : ℝ) (P : Fin 3 → ℝ × ℝ) (τ : Equiv.Perm (Fin 3)) :
    F (Y, (P (τ 0), P (τ 1), P (τ 2))) = F (Y, (P 0, P 1, P 2)) := by
  have h12 := fun a b c ↦ (isFirstExPairSymmetric_iff.mp hF Y a b c).1
  have h23 := fun a b c ↦ (isFirstExPairSymmetric_iff.mp hF Y a b c).2
  have h13 : ∀ a b c, F (Y, (c, b, a)) = F (Y, (a, b, c)) := fun a b c ↦
    (h12 b c a).trans ((h23 b a c).trans (h12 a b c))
  have h_vals : (τ 0 = 0 ∧ τ 1 = 1 ∧ τ 2 = 2) ∨ (τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2) ∨
      (τ 0 = 2 ∧ τ 1 = 1 ∧ τ 2 = 0) ∨ (τ 0 = 0 ∧ τ 1 = 2 ∧ τ 2 = 1) ∨
      (τ 0 = 1 ∧ τ 1 = 2 ∧ τ 2 = 0) ∨ (τ 0 = 2 ∧ τ 1 = 0 ∧ τ 2 = 1) := by
    fin_cases τ <;> decide
  rcases h_vals with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [h0, h1, h2]
  · rw [h0, h1, h2]; exact h12 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact h13 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact h23 (P 0) (P 1) (P 2)
  · rw [h0, h1, h2]; exact (h23 (P 1) (P 0) (P 2)).trans (h12 (P 0) (P 1) (P 2))
  · rw [h0, h1, h2]; exact (h12 (P 0) (P 2) (P 1)).trans (h23 (P 0) (P 1) (P 2))

/-- Pair-symmetry implies `IsHalfPermInvariant` on `EvenPerm 3`. -/
theorem IsFirstExPairSymmetric.isHalfPermInvariant
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hF : IsFirstExPairSymmetric F) (y : ℝ) :
    IsHalfPermInvariant (fun X ↦ firstExAuxResponse F (y, X)) := by
  rw [isHalfPermInvariant_iff]
  intro π X
  let P : Fin 3 → ℝ × ℝ := fun i ↦ (X (firstExEvenPerm i) 0, X (firstExEvenPerm i) 1)
  let τ : Equiv.Perm (Fin 3) := firstExEvenPerm.trans (π.trans firstExEvenPerm.symm)
  have hτ : ∀ i : Fin 3, π (firstExEvenPerm i) = firstExEvenPerm (τ i) := fun i ↦ by simp [τ]
  simp only [firstExAuxResponse_apply, firstExSliceToPairs_def, Function.comp_apply, hτ]
  exact firstEx_perm_three_inv hF y P τ

/-- Evaluation of `evalOdd` on `firstExAuxResponse F` for a pair-symmetric `F` gives the exact
formula `F(y, ((x 0, x 2), (x 1, x 0), (x 2, x 1)))` from `\label{vectorfieldex1}`! -/
theorem evalOdd_firstExAuxResponse {k_pf : 1 ≤ 2}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hF : IsFirstExPairSymmetric F) (y : ℝ) (x : Fin 3 → ℝ) :
    evalOdd k_pf (fun X ↦ firstExAuxResponse F (y, X)) (oddSlice x) =
      F (y, ((x 0, x 2), (x 1, x 0), (x 2, x 1))) := by
  rw [evalOdd_def, firstExAuxResponse_apply, firstExSliceToPairs_def]
  simp only [Function.comp_apply, oddSlice_apply, permSlice_apply, oddPermEquiv_apply,
    firstExEvenPerm_zero_val, firstExEvenPerm_one_val, firstExEvenPerm_two_val]
  let τ₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * (Equiv.swap 0 1 * Equiv.swap 0 2)
  let τ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * 1
  let τ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * (Equiv.swap 0 2 * Equiv.swap 0 1)
  have hpairs :
      ((x (τ₀ (0 : Fin 2).succ), x (τ₀ (1 : Fin 2).succ)),
       (x (τ₁ (0 : Fin 2).succ), x (τ₁ (1 : Fin 2).succ)),
       (x (τ₂ (0 : Fin 2).succ), x (τ₂ (1 : Fin 2).succ))) =
      ((x 1, x 0), (x 0, x 2), (x 2, x 1)) :=
    Prod.ext (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide)))
      (Prod.ext (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide)))
        (Prod.ext (congr_arg x (by decide)) (congr_arg x (by decide))))
  exact (congr_arg (fun p ↦ F (y, p)) hpairs).trans
    ((isFirstExPairSymmetric_iff.mp hF y (x 0, x 2) (x 1, x 0) (x 2, x 1)).1)

/-- Non-parametric scalar vector field on `firstExNet` induced by `(g, F)`. -/
def firstExScalarField (g : (Fin 3 → ℝ) → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    (AugNode (Fin 3) → ℝ) → (AugNode (Fin 3) → ℝ) :=
  augScalarField firstExCore (Nat.le_succ 1) id (firstExCoreResponse g) (firstExAuxResponse F)

theorem firstExScalarField_def (g : (Fin 3 → ℝ) → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    firstExScalarField g F =
      augScalarField firstExCore (Nat.le_succ 1) id
        (firstExCoreResponse g) (firstExAuxResponse F) := by rfl

/-- Parametric scalar vector field on `firstExNet` induced by `(G, F)`. -/
def firstExParamScalarField (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ) :
    (AugNode (Fin 3) → ℝ) → ℝ → (AugNode (Fin 3) → ℝ) :=
  augParamScalarField firstExCore (Nat.le_succ 1) id
    (firstExCoreParamResponse G) (firstExAuxParamResponse F)

theorem firstExParamScalarField_def (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ) :
    firstExParamScalarField G F =
      augParamScalarField firstExCore (Nat.le_succ 1) id
        (firstExCoreParamResponse G) (firstExAuxParamResponse F) := by rfl

private theorem contDiff_firstExSliceToPairs : ContDiff ℝ ∞ firstExSliceToPairs := by
  change ContDiff ℝ ∞ (fun X : EvenPerm 3 → Fin 2 → ℝ ↦
    ((X (firstExEvenPerm 0) 0, X (firstExEvenPerm 0) 1),
     (X (firstExEvenPerm 1) 0, X (firstExEvenPerm 1) 1),
     (X (firstExEvenPerm 2) 0, X (firstExEvenPerm 2) 1)))
  refine ContDiff.prodMk (ContDiff.prodMk ?_ ?_)
    (ContDiff.prodMk (ContDiff.prodMk ?_ ?_) (ContDiff.prodMk ?_ ?_)) <;>
    exact (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) _).comp
      (contDiff_apply ℝ (fun _ : EvenPerm 3 ↦ Fin 2 → ℝ) _)

/-- Admissibility of `firstExScalarField g F` on `firstExNet` for smooth `g` and smooth
pair-symmetric `F`. -/
theorem isAdmissibleScalarField_firstExNet {g : (Fin 3 → ℝ) → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hF_sym : IsFirstExPairSymmetric F) (hF_smooth : ContDiff ℝ ∞ F) :
    firstExNet.IsAdmissibleScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet (firstExScalarField g F) :=
  isAdmissibleScalarField_augScalarField isTypeConsistent_firstExCore (Nat.le_succ 1)
    (fun _ _ ↦ trivial) (isScalarSymmetricResponse_firstExCoreResponse g)
    (isSmoothScalarResponse_firstExCoreResponse hg) hF_sym.isHalfPermInvariant
    (hF_smooth.comp (contDiff_fst.prodMk (contDiff_firstExSliceToPairs.comp contDiff_snd)))

/-- Parametric admissibility of `firstExParamScalarField G F` on `firstExNet` for smooth `G` and
smooth pair-symmetric `F`. -/
theorem isAdmissibleParamScalarField_firstExNet {G : (Fin 3 → ℝ) × ℝ → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G)
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hF_smooth : ContDiff ℝ ∞ F) :
    firstExNet.IsAdmissibleParamScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet (firstExParamScalarField G F) :=
  isAdmissibleParamScalarField_augParamScalarField isTypeConsistent_firstExCore (Nat.le_succ 1)
    (fun _ _ ↦ trivial) (isParamScalarSymmetricResponse_firstExCoreParamResponse G)
    (isSmoothParamScalarResponse_firstExCoreParamResponse hG)
    (fun y lam ↦ (hF_sym lam).isHalfPermInvariant y)
    (hF_smooth.comp (contDiff_fst.prodMk
      ((contDiff_firstExSliceToPairs.comp (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))))

/-- Exact 5-component evaluation of `firstExParamScalarField G F`, matching
`\label{systembifwithpara}` identically on `(x_0, x_1, x_2, y_0, y_1)`. -/
theorem firstExParamScalarField_components {G : (Fin 3 → ℝ) × ℝ → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ}
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) (lam : ℝ) :
    firstExParamScalarField G F (Sum.elim x y) lam (Sum.inl 0) = G (![x 0, x 0, x 0], lam) ∧
    firstExParamScalarField G F (Sum.elim x y) lam (Sum.inl 1) = G (![x 1, x 1, x 0], lam) ∧
    firstExParamScalarField G F (Sum.elim x y) lam (Sum.inl 2) = G (![x 2, x 1, x 2], lam) ∧
    firstExParamScalarField G F (Sum.elim x y) lam (Sum.inr 0) =
      F (y 0, ((x 0, x 1), (x 1, x 2), (x 2, x 0)), lam) ∧
    firstExParamScalarField G F (Sum.elim x y) lam (Sum.inr 1) =
      F (y 1, ((x 0, x 2), (x 1, x 0), (x 2, x 1)), lam) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [firstExParamScalarField_def, augParamScalarField_inl, firstExCore_paramScalarField_zero]
  · rw [firstExParamScalarField_def, augParamScalarField_inl, firstExCore_paramScalarField_one]
  · rw [firstExParamScalarField_def, augParamScalarField_inl, firstExCore_paramScalarField_two]
  · rw [firstExParamScalarField_def, augParamScalarField_inr_zero, Function.comp_id,
      firstExAuxParamResponse_apply, firstExSliceToPairs_evenSlice]
  · rw [firstExParamScalarField_def, augParamScalarField_inr_one, Function.comp_id]
    exact evalOdd_firstExAuxResponse (hF_sym lam) (y 1) x

/-- Exact 5-component evaluation of `firstExScalarField g F`, matching `\label{vectorfieldex1}`
identically on `(x_0, x_1, x_2, y_0, y_1)`. -/
theorem firstExScalarField_components {g : (Fin 3 → ℝ) → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hF_sym : IsFirstExPairSymmetric F) (x : Fin 3 → ℝ) (y : Fin 2 → ℝ) :
    firstExScalarField g F (Sum.elim x y) (Sum.inl 0) = g ![x 0, x 0, x 0] ∧
    firstExScalarField g F (Sum.elim x y) (Sum.inl 1) = g ![x 1, x 1, x 0] ∧
    firstExScalarField g F (Sum.elim x y) (Sum.inl 2) = g ![x 2, x 1, x 2] ∧
    firstExScalarField g F (Sum.elim x y) (Sum.inr 0) =
      F (y 0, ((x 0, x 1), (x 1, x 2), (x 2, x 0))) ∧
    firstExScalarField g F (Sum.elim x y) (Sum.inr 1) =
      F (y 1, ((x 0, x 2), (x 1, x 0), (x 2, x 1))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [firstExScalarField_def, augScalarField_inl, firstExCore_scalarField_zero]
  · rw [firstExScalarField_def, augScalarField_inl, firstExCore_scalarField_one]
  · rw [firstExScalarField_def, augScalarField_inl, firstExCore_scalarField_two]
  · rw [firstExScalarField_def, augScalarField_inr_zero, Function.comp_id,
      firstExAuxResponse_apply, firstExSliceToPairs_evenSlice]
  · rw [firstExScalarField_def, augScalarField_inr_one, Function.comp_id]
    exact evalOdd_firstExAuxResponse hF_sym (y 1) x

/-! ### 2. Exact Classification of Robust Synchrony Subspaces (Example 3.1) -/

/-- Cluster tag map for `{x_0 = x_1}` on `AugNode (Fin 3)`. -/
@[expose]
def firstExTag01 : AugNode (Fin 3) → Fin 4
  | Sum.inl ⟨0, _⟩ => 0 | Sum.inl ⟨1, _⟩ => 0 | Sum.inl ⟨2, _⟩ => 1
  | Sum.inr ⟨0, _⟩ => 2 | Sum.inr ⟨1, _⟩ => 3

/-- Cluster tag map for `{x_0 = x_1 = x_2}` on `AugNode (Fin 3)`. -/
@[expose]
def firstExTag012 : AugNode (Fin 3) → Fin 3
  | Sum.inl _ => 0 | Sum.inr ⟨0, _⟩ => 1 | Sum.inr ⟨1, _⟩ => 2

/-- Cluster tag map for `{x_0 = x_1 ∧ y_0 = y_1}` on `AugNode (Fin 3)`. -/
@[expose]
def firstExTag01Aux : AugNode (Fin 3) → Fin 3
  | Sum.inl ⟨0, _⟩ => 0 | Sum.inl ⟨1, _⟩ => 0 | Sum.inl ⟨2, _⟩ => 1 | Sum.inr _ => 2

/-- Cluster tag map for `{x_0 = x_1 = x_2 ∧ y_0 = y_1}` on `AugNode (Fin 3)`. -/
@[expose]
def firstExTag012Aux : AugNode (Fin 3) → Fin 2
  | Sum.inl _ => 0 | Sum.inr _ => 1

/-- Partition of `AugNode (Fin 3)` corresponding to `{x_0 = x_1}` (Example 3.1). -/
def firstExPart01 : Setoid (AugNode (Fin 3)) := Setoid.ker firstExTag01
theorem firstExPart01_def : firstExPart01 = Setoid.ker firstExTag01 := by rfl

/-- Partition of `AugNode (Fin 3)` corresponding to `{x_0 = x_1 = x_2}` (Example 3.1). -/
def firstExPart012 : Setoid (AugNode (Fin 3)) := Setoid.ker firstExTag012
theorem firstExPart012_def : firstExPart012 = Setoid.ker firstExTag012 := by rfl

/-- Partition of `AugNode (Fin 3)` corresponding to `{x_0 = x_1 ∧ y_0 = y_1}` (Example 3.1). -/
def firstExPart01Aux : Setoid (AugNode (Fin 3)) := Setoid.ker firstExTag01Aux
theorem firstExPart01Aux_def : firstExPart01Aux = Setoid.ker firstExTag01Aux := by rfl

/-- Partition of `AugNode (Fin 3)` corresponding to `{x_0 = x_1 = x_2 ∧ y_0 = y_1}`
(Example 3.1). -/
def firstExPart012Aux : Setoid (AugNode (Fin 3)) := Setoid.ker firstExTag012Aux
theorem firstExPart012Aux_def : firstExPart012Aux = Setoid.ker firstExTag012Aux := by rfl

@[simp, grind =] theorem firstExPart01_iff {u w : AugNode (Fin 3)} :
    firstExPart01 u w ↔ firstExTag01 u = firstExTag01 w := Iff.rfl
@[simp, grind =] theorem firstExPart012_iff {u w : AugNode (Fin 3)} :
    firstExPart012 u w ↔ firstExTag012 u = firstExTag012 w := Iff.rfl
@[simp, grind =] theorem firstExPart01Aux_iff {u w : AugNode (Fin 3)} :
    firstExPart01Aux u w ↔ firstExTag01Aux u = firstExTag01Aux w := Iff.rfl
@[simp, grind =] theorem firstExPart012Aux_iff {u w : AugNode (Fin 3)} :
    firstExPart012Aux u w ↔ firstExTag012Aux u = firstExTag012Aux w := Iff.rfl

theorem mem_polysynchronySubspace_firstExPart01_iff {z : AugNode (Fin 3) → ℝ} :
    z ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart01 ↔
      z (Sum.inl 0) = z (Sum.inl 1) := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ h (firstExPart01_iff.mpr rfl), fun h u w huw ↦ ?_⟩
  rw [firstExPart01_iff] at huw
  rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    rcases w with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    first | rfl | exact h | exact h.symm | omega | nomatch huw

theorem mem_polysynchronySubspace_firstExPart012_iff {z : AugNode (Fin 3) → ℝ} :
    z ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart012 ↔
      z (Sum.inl 0) = z (Sum.inl 1) ∧ z (Sum.inl 1) = z (Sum.inl 2) := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ ⟨h (firstExPart012_iff.mpr rfl), h (firstExPart012_iff.mpr rfl)⟩, ?_⟩
  rintro ⟨h01, h12⟩ u w huw; rw [firstExPart012_iff] at huw
  rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    rcases w with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
      exact h01.trans h12 | exact (h01.trans h12).symm | omega | nomatch huw

theorem mem_polysynchronySubspace_firstExPart01Aux_iff {z : AugNode (Fin 3) → ℝ} :
    z ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart01Aux ↔
      z (Sum.inl 0) = z (Sum.inl 1) ∧ z (Sum.inr 0) = z (Sum.inr 1) := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ ⟨h (firstExPart01Aux_iff.mpr rfl), h (firstExPart01Aux_iff.mpr rfl)⟩, ?_⟩
  rintro ⟨h01, hy⟩ u w huw; rw [firstExPart01Aux_iff] at huw
  rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    rcases w with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    first | rfl | exact h01 | exact h01.symm | exact hy | exact hy.symm | omega | nomatch huw

theorem mem_polysynchronySubspace_firstExPart012Aux_iff {z : AugNode (Fin 3) → ℝ} :
    z ∈ polysynchronySubspace (AugNode (Fin 3)) firstExPart012Aux ↔
      z (Sum.inl 0) = z (Sum.inl 1) ∧ z (Sum.inl 1) = z (Sum.inl 2) ∧
        z (Sum.inr 0) = z (Sum.inr 1) := by
  rw [mem_polysynchronySubspace_iff]
  refine ⟨fun h ↦ ⟨h (firstExPart012Aux_iff.mpr rfl), h (firstExPart012Aux_iff.mpr rfl),
    h (firstExPart012Aux_iff.mpr rfl)⟩, ?_⟩
  rintro ⟨h01, h12, hy⟩ u w huw; rw [firstExPart012Aux_iff] at huw
  rcases u with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    rcases w with ⟨_ | _ | _ | _, _⟩ | ⟨_ | _ | _, _⟩ <;>
    first | rfl | exact h01 | exact h01.symm | exact h12 | exact h12.symm |
      exact h01.trans h12 | exact (h01.trans h12).symm | exact hy | exact hy.symm | omega |
      nomatch huw

private theorem isRobustSynchrony_bot_firstExNet :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet ⊥ := by
  rw [isRobustSynchrony_iff]
  refine ⟨bot_le, fun f _ x _ ↦ ?_⟩
  rw [mem_polysynchronySubspace_iff]; intro v w hvw; exact hvw ▸ rfl

private theorem firstExPart_le_augVRel {pRel : Setoid (AugNode (Fin 3))}
    (hcross : ∀ (v : Fin 3) (s : Fin 2), ¬ pRel (Sum.inl v) (Sum.inr s)) :
    pRel ≤ augVRel (⊤ : Setoid (Fin 3)) := by
  rintro (v₁ | s₁) (v₂ | s₂) h
  · exact augVRel_inl_inl.mpr trivial
  · exact False.elim (hcross v₁ s₂ h)
  · exact False.elim (hcross v₂ s₁ (pRel.symm' h))
  · exact augVRel_inr_inr ⊤ s₁ s₂

private theorem exists_augScalarField_of_firstExNet
    {f : (AugNode (Fin 3) → ℝ) → AugNode (Fin 3) → ℝ}
    (hf : firstExNet.IsAdmissibleScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet f) :
    ∃ (G : firstExCore.ScalarResponseFamily) (F : ℝ × (EvenPerm 3 → Fin 2 → ℝ) → ℝ),
      firstExCore.IsScalarSymmetricResponse ⊤ firstExHRel isTypeConsistent_firstExCore G ∧
        firstExCore.IsSmoothScalarResponse G ∧
        (∀ y : ℝ, IsHalfPermInvariant (fun X ↦ F (y, X))) ∧
        ContDiff ℝ ∞ F ∧ f = augScalarField firstExCore (Nat.le_succ 1) id G F :=
  (exists_eq_augScalarField_of_isAdmissibleScalarField isTypeConsistent_firstExCore
    (Nat.le_succ 1) (fun _ _ ↦ trivial)).mp hf

private theorem isRobustSynchrony_firstExPart01 :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExPart01 := by
  rw [isRobustSynchrony_iff]
  refine ⟨firstExPart_le_augVRel fun v s h ↦ by
      rw [firstExPart01_iff] at h; fin_cases v <;> fin_cases s <;> exact absurd h (by decide),
    fun f hf z hz ↦ ?_⟩
  rcases exists_augScalarField_of_firstExNet hf with ⟨G, F, hG_sym, _, _, _, rfl⟩
  rw [mem_polysynchronySubspace_firstExPart01_iff] at hz ⊢
  let x : Fin 3 → ℝ := fun v ↦ z (Sum.inl v)
  let y : Fin 2 → ℝ := fun s ↦ z (Sum.inr s)
  have hz_eq : z = Sum.elim x y := by ext (v | s) <;> rfl
  rw [hz_eq, augScalarField_inl, augScalarField_inl]
  let α : firstExCore.IncomingEdge 0 ≃ firstExCore.IncomingEdge 1 :=
    (firstExCoreIncomingEquiv 0).symm.trans (firstExCoreIncomingEquiv 1)
  have hα : ∀ h, firstExHRel h.1 (α h).1 := fun ⟨⟨_, _⟩, _⟩ ↦ firstExHRel_iff.mpr rfl
  rw [scalarField_apply, scalarField_apply, isScalarSymmetricResponse_iff.mp hG_sym trivial α hα]
  congr 1; ext e i; simp only [pullbackScalarInput_apply, scalarEdgeState_apply]
  obtain ⟨⟨_ | _ | _ | _, _⟩, rfl⟩ := (firstExCoreIncomingEquiv 0).surjective e <;>
    first | exact hz | rfl | omega

private theorem isRobustSynchrony_firstExPart012 :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExPart012 := by
  rw [isRobustSynchrony_iff]
  refine ⟨firstExPart_le_augVRel fun v s h ↦ by
      rw [firstExPart012_iff] at h; fin_cases v <;> fin_cases s <;> exact absurd h (by decide),
    fun f hf z hz ↦ ?_⟩
  rcases exists_augScalarField_of_firstExNet hf with ⟨G, F, hG_sym, _, _, _, rfl⟩
  rw [mem_polysynchronySubspace_firstExPart012_iff] at hz ⊢
  rcases hz with ⟨h01, h12⟩
  let x : Fin 3 → ℝ := fun v ↦ z (Sum.inl v)
  let y : Fin 2 → ℝ := fun s ↦ z (Sum.inr s)
  have hz_eq : z = Sum.elim x y := by ext (v | s) <;> rfl
  rw [hz_eq, augScalarField_inl, augScalarField_inl, augScalarField_inl]
  have hx_const : ∀ u w : Fin 3, x u = x w := fun u w ↦ by
    fin_cases u <;> fin_cases w <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, x] <;>
      linarith
  have hpair : ∀ v w : Fin 3, firstExCore.scalarField G x v = firstExCore.scalarField G x w := by
    intro v w
    let α : firstExCore.IncomingEdge v ≃ firstExCore.IncomingEdge w :=
      (firstExCoreIncomingEquiv v).symm.trans (firstExCoreIncomingEquiv w)
    have hα : ∀ h, firstExHRel h.1 (α h).1 := fun ⟨⟨_, _⟩, _⟩ ↦ firstExHRel_iff.mpr rfl
    rw [scalarField_apply, scalarField_apply, isScalarSymmetricResponse_iff.mp hG_sym trivial α hα]
    congr 1; ext e i; simp only [pullbackScalarInput_apply, scalarEdgeState_apply]
    exact hx_const _ _
  exact ⟨hpair 0 1, hpair 1 2⟩

private theorem isRobustSynchrony_firstExPart01Aux :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExPart01Aux := by
  rw [isRobustSynchrony_iff]
  refine ⟨firstExPart_le_augVRel fun v s h ↦ by
      rw [firstExPart01Aux_iff] at h; fin_cases v <;> fin_cases s <;> exact absurd h (by decide),
    fun f hf z hz ↦ ?_⟩
  have h01_f := (isRobustSynchrony_iff.mp isRobustSynchrony_firstExPart01).2 f hf z
  rw [mem_polysynchronySubspace_firstExPart01Aux_iff] at hz ⊢
  rcases hz with ⟨hx01, hy01⟩
  refine ⟨mem_polysynchronySubspace_firstExPart01_iff.mp
    (h01_f (mem_polysynchronySubspace_firstExPart01_iff.mpr hx01)), ?_⟩
  rcases exists_augScalarField_of_firstExNet hf with ⟨G, F, _, _, hF_sym, _, rfl⟩
  let x : Fin 3 → ℝ := fun v ↦ z (Sum.inl v)
  let y : Fin 2 → ℝ := fun s ↦ z (Sum.inr s)
  have hz_eq : z = Sum.elim x y := by ext (v | s) <;> rfl
  rw [hz_eq, augScalarField_inr_zero, augScalarField_inr_one, Function.comp_id]
  have hy_eq : y 0 = y 1 := hy01; rw [hy_eq]
  exact evenSlice_eq_evalOdd_of_eq (Nat.le_succ 1) (hF_sym (y 1)) ⟨0, 1, by decide, hx01⟩

private theorem isRobustSynchrony_firstExPart012Aux :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet firstExPart012Aux := by
  rw [isRobustSynchrony_iff]
  refine ⟨firstExPart_le_augVRel fun v s h ↦ by
      rw [firstExPart012Aux_iff] at h; fin_cases v <;> fin_cases s <;> exact absurd h (by decide),
    fun f hf z hz ↦ ?_⟩
  have h012_f := (isRobustSynchrony_iff.mp isRobustSynchrony_firstExPart012).2 f hf z
  have h01a_f := (isRobustSynchrony_iff.mp isRobustSynchrony_firstExPart01Aux).2 f hf z
  rw [mem_polysynchronySubspace_firstExPart012Aux_iff] at hz ⊢
  rcases hz with ⟨h01, h12, hy⟩
  have c1 := mem_polysynchronySubspace_firstExPart012_iff.mp
    (h012_f (mem_polysynchronySubspace_firstExPart012_iff.mpr ⟨h01, h12⟩))
  have c2 := mem_polysynchronySubspace_firstExPart01Aux_iff.mp
    (h01a_f (mem_polysynchronySubspace_firstExPart01Aux_iff.mpr ⟨h01, hy⟩))
  exact ⟨c1.1, c1.2, c2.2⟩

private theorem sumElim_mem_polysynchrony_of_core {pRel : Setoid (AugNode (Fin 3))}
    (hpv : pRel ≤ augVRel (⊤ : Setoid (Fin 3))) {x : Fin 3 → ℝ}
    (hx : (pRel (Sum.inl 0) (Sum.inl 1) → x 0 = x 1) ∧
          (pRel (Sum.inl 1) (Sum.inl 2) → x 1 = x 2) ∧
          (pRel (Sum.inl 0) (Sum.inl 2) → x 0 = x 2)) :
    Sum.elim x (0 : Fin 2 → ℝ) ∈ polysynchronySubspace (AugNode (Fin 3)) pRel := by
  rw [mem_polysynchronySubspace_iff]
  rintro (v₁ | s₁) (v₂ | s₂) huv
  · rcases v₁ with ⟨_ | _ | _ | _, _⟩ <;> rcases v₂ with ⟨_ | _ | _ | _, _⟩ <;>
      first | rfl | exact hx.1 huv | exact (hx.1 (pRel.symm' huv)).symm |
        exact hx.2.1 huv | exact (hx.2.1 (pRel.symm' huv)).symm |
        exact hx.2.2 huv | exact (hx.2.2 (pRel.symm' huv)).symm | omega
  · exact False.elim (not_augVRel_inl_inr ⊤ v₁ s₂ (hpv huv))
  · exact False.elim (not_augVRel_inr_inl ⊤ s₁ v₂ (hpv huv))
  · rfl

private theorem not_rel_12_of_robust {pRel : Setoid (AugNode (Fin 3))}
    (hrob : firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet pRel)
    (h12 : pRel (Sum.inl 1) (Sum.inl 2)) : pRel (Sum.inl 0) (Sum.inl 1) := by
  rcases isRobustSynchrony_iff.mp hrob with ⟨hpv, hinv_all⟩
  by_contra hnot01
  let g : (Fin 3 → ℝ) → ℝ := fun u ↦ u 2
  let F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun _ ↦ 0
  have hF_sym : IsFirstExPairSymmetric F := isFirstExPairSymmetric_iff.mpr fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  have hadm := isAdmissibleScalarField_firstExNet (contDiff_apply ℝ _ 2) hF_sym contDiff_const
  let x : Fin 3 → ℝ := ![0, 1, 1]
  have hnot02 : ¬ pRel (Sum.inl 0) (Sum.inl 2) := fun h ↦ hnot01 (pRel.trans' h (pRel.symm' h12))
  have hz := sumElim_mem_polysynchrony_of_core hpv (x := x)
    ⟨fun h ↦ False.elim (hnot01 h), fun _ ↦ rfl, fun h ↦ False.elim (hnot02 h)⟩
  have hinv := mem_polysynchronySubspace_iff.mp (hinv_all _ hadm _ hz) h12
  rcases firstExScalarField_components (g := g) (F := F) hF_sym x 0 with ⟨_, hf1, hf2, _, _⟩
  rw [hf1, hf2] at hinv; norm_num [g, x] at hinv

private theorem not_rel_02_of_robust {pRel : Setoid (AugNode (Fin 3))}
    (hrob : firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet pRel)
    (h02 : pRel (Sum.inl 0) (Sum.inl 2)) : pRel (Sum.inl 0) (Sum.inl 1) := by
  rcases isRobustSynchrony_iff.mp hrob with ⟨hpv, hinv_all⟩
  by_contra hnot01
  let g : (Fin 3 → ℝ) → ℝ := fun u ↦ u 1
  let F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun _ ↦ 0
  have hF_sym : IsFirstExPairSymmetric F := isFirstExPairSymmetric_iff.mpr fun _ _ _ _ ↦ ⟨rfl, rfl⟩
  have hadm := isAdmissibleScalarField_firstExNet (contDiff_apply ℝ _ 1) hF_sym contDiff_const
  let x : Fin 3 → ℝ := ![0, 1, 0]
  have hnot12 : ¬ pRel (Sum.inl 1) (Sum.inl 2) := fun h ↦ hnot01 (pRel.trans' h02 (pRel.symm' h))
  have hz := sumElim_mem_polysynchrony_of_core hpv (x := x)
    ⟨fun h ↦ False.elim (hnot01 h), fun h ↦ False.elim (hnot12 h), fun _ ↦ rfl⟩
  have hinv := mem_polysynchronySubspace_iff.mp (hinv_all _ hadm _ hz) h02
  rcases firstExScalarField_components (g := g) (F := F) hF_sym x 0 with ⟨hf0, _, hf2, _, _⟩
  rw [hf0, hf2] at hinv; norm_num [g, x] at hinv

private theorem rel_01_of_rel_aux_robust {pRel : Setoid (AugNode (Fin 3))}
    (hrob : firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet pRel)
    (hy : pRel (Sum.inr 0) (Sum.inr 1)) : pRel (Sum.inl 0) (Sum.inl 1) := by
  rcases isRobustSynchrony_iff.mp hrob with ⟨hpv, hinv_all⟩
  by_contra hnot01
  have hnot12 : ¬ pRel (Sum.inl 1) (Sum.inl 2) := fun h ↦ hnot01 (not_rel_12_of_robust hrob h)
  have hnot02 : ¬ pRel (Sum.inl 0) (Sum.inl 2) := fun h ↦ hnot01 (not_rel_02_of_robust hrob h)
  let G0 : firstExCore.ScalarResponseFamily := fun _ _ ↦ 0
  let F_stair : ℝ × (EvenPerm 3 → Fin 2 → ℝ) → ℝ := fun q ↦ staircaseFun 2 q.2
  have hF_smooth : ContDiff ℝ ∞ F_stair := by
    change ContDiff ℝ ∞ (fun q : ℝ × (EvenPerm 3 → Fin 2 → ℝ) ↦ staircaseFun 2 q.2)
    simp_rw [staircaseFun_def, Fin.prod_univ_two]
    refine ContDiff.sum fun σ _ ↦ ?_
    have hc0 : ContDiff ℝ ∞ (fun q : ℝ × (EvenPerm 3 → Fin 2 → ℝ) ↦ q.2 σ 0) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0).comp
        ((contDiff_apply ℝ (fun _ : EvenPerm 3 ↦ Fin 2 → ℝ) σ).comp contDiff_snd)
    have hc1 : ContDiff ℝ ∞ (fun q : ℝ × (EvenPerm 3 → Fin 2 → ℝ) ↦ q.2 σ 1) :=
      (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1).comp
        ((contDiff_apply ℝ (fun _ : EvenPerm 3 ↦ Fin 2 → ℝ) σ).comp contDiff_snd)
    exact (hc0.pow _).mul (hc1.pow _)
  have hadm : firstExNet.IsAdmissibleScalarField (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet
      (augScalarField firstExCore (Nat.le_succ 1) id G0 F_stair) :=
    isAdmissibleScalarField_augScalarField isTypeConsistent_firstExCore (Nat.le_succ 1)
      (fun _ _ ↦ trivial) (isScalarSymmetricResponse_iff.mpr fun _ _ _ _ _ _ ↦ rfl)
      (by classical exact isSmoothScalarResponse_iff.mpr fun _ ↦ contDiff_const)
      (fun _ ↦ isHalfPermInvariant_staircaseFun 2) hF_smooth
  let x : Fin 3 → ℝ := ![0, 1, 2]
  have hz := sumElim_mem_polysynchrony_of_core hpv (x := x)
    ⟨fun h ↦ False.elim (hnot01 h), fun h ↦ False.elim (hnot12 h), fun h ↦ False.elim (hnot02 h)⟩
  have hinv := mem_polysynchronySubspace_iff.mp (hinv_all _ hadm _ hz) hy
  rw [augScalarField_inr_zero, augScalarField_inr_one, Function.comp_id] at hinv
  have hdiff : staircaseFun 2 (evenSlice x) -
      evalOdd (Nat.le_succ 1) (staircaseFun 2) (oddSlice x) = 0 := sub_eq_zero.mpr hinv
  rw [staircaseFun_evenSlice_sub_oddSlice (Nat.le_succ 1) x] at hdiff
  have hprod : (∏ i : Fin 3, ∏ j ∈ Finset.Iio i, (x i - x j)) = 2 := by
    rw [Fin.prod_univ_three]
    have hI0 : Finset.Iio (0 : Fin 3) = ∅ := by decide
    have hI1 : Finset.Iio (1 : Fin 3) = {0} := by decide
    have hI2 : Finset.Iio (2 : Fin 3) = {0, 1} := by decide
    rw [hI0, hI1, hI2]; norm_num [x]
  linarith

private theorem setoid_ext_augNode {p q : Setoid (AugNode (Fin 3))}
    (hp : ∀ (v : Fin 3) (s : Fin 2), ¬ p (Sum.inl v) (Sum.inr s))
    (hq : ∀ (v : Fin 3) (s : Fin 2), ¬ q (Sum.inl v) (Sum.inr s))
    (h01 : p (Sum.inl 0) (Sum.inl 1) ↔ q (Sum.inl 0) (Sum.inl 1))
    (h12 : p (Sum.inl 1) (Sum.inl 2) ↔ q (Sum.inl 1) (Sum.inl 2))
    (h02 : p (Sum.inl 0) (Sum.inl 2) ↔ q (Sum.inl 0) (Sum.inl 2))
    (hy : p (Sum.inr 0) (Sum.inr 1) ↔ q (Sum.inr 0) (Sum.inr 1)) : p = q := by
  ext u w; rcases u with v₁ | s₁ <;> rcases w with v₂ | s₂
  · fin_cases v₁ <;> fin_cases v₂ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      first | exact ⟨fun _ ↦ q.refl' _, fun _ ↦ p.refl' _⟩ | exact h01 | exact h02 | exact h12 |
        exact ⟨fun h ↦ q.symm' (h01.mp (p.symm' h)), fun h ↦ p.symm' (h01.mpr (q.symm' h))⟩ |
        exact ⟨fun h ↦ q.symm' (h02.mp (p.symm' h)), fun h ↦ p.symm' (h02.mpr (q.symm' h))⟩ |
        exact ⟨fun h ↦ q.symm' (h12.mp (p.symm' h)), fun h ↦ p.symm' (h12.mpr (q.symm' h))⟩
  · exact ⟨fun h ↦ False.elim (hp v₁ s₂ h), fun h ↦ False.elim (hq v₁ s₂ h)⟩
  · exact ⟨fun h ↦ False.elim (hp v₂ s₁ (p.symm' h)), fun h ↦ False.elim (hq v₂ s₁ (q.symm' h))⟩
  · fin_cases s₁ <;> fin_cases s₂ <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      first | exact ⟨fun _ ↦ q.refl' _, fun _ ↦ p.refl' _⟩ | exact hy |
        exact ⟨fun h ↦ q.symm' (hy.mp (p.symm' h)), fun h ↦ p.symm' (hy.mpr (q.symm' h))⟩

/-- **Exact classification of robust synchrony subspaces of Figure 1 (Example 3.1)**:
a partition `pRel : Setoid (AugNode (Fin 3))` is a robust synchrony relation for `firstExNet`
if and only if it is either `⊥` or one of `{x_0 = x_1}`, `{x_0 = x_1 = x_2}`,
`{x_0 = x_1 ∧ y_0 = y_1}`, `{x_0 = x_1 = x_2 ∧ y_0 = y_1}`. -/
theorem isRobustSynchrony_firstExNet_iff (pRel : Setoid (AugNode (Fin 3))) :
    firstExNet.IsRobustSynchrony (augVRel ⊤) (augHRel firstExHRel)
      isTypeConsistent_firstExNet pRel ↔
      pRel = ⊥ ∨ pRel = firstExPart01 ∨ pRel = firstExPart012 ∨
        pRel = firstExPart01Aux ∨ pRel = firstExPart012Aux := by
  refine ⟨fun hrob ↦ ?_, ?_⟩
  · have hp_cross : ∀ (v : Fin 3) (s : Fin 2), ¬ pRel (Sum.inl v) (Sum.inr s) :=
      fun v s h ↦ not_augVRel_inl_inr ⊤ v s ((isRobustSynchrony_iff.mp hrob).1 h)
    by_cases h01 : pRel (Sum.inl 0) (Sum.inl 1)
    · by_cases h12 : pRel (Sum.inl 1) (Sum.inl 2)
      · have h02 := pRel.trans' h01 h12
        by_cases hy : pRel (Sum.inr 0) (Sum.inr 1)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (setoid_ext_augNode hp_cross
            (fun v s h ↦ by
              rw [firstExPart012Aux_iff] at h; fin_cases v <;> fin_cases s <;>
                exact absurd h (by decide))
            ⟨fun _ ↦ rfl, fun _ ↦ h01⟩ ⟨fun _ ↦ rfl, fun _ ↦ h12⟩ ⟨fun _ ↦ rfl, fun _ ↦ h02⟩
            ⟨fun _ ↦ rfl, fun _ ↦ hy⟩))))
        · exact Or.inr (Or.inr (Or.inl (setoid_ext_augNode hp_cross
            (fun v s h ↦ by
              rw [firstExPart012_iff] at h; fin_cases v <;> fin_cases s <;>
                exact absurd h (by decide))
            ⟨fun _ ↦ rfl, fun _ ↦ h01⟩ ⟨fun _ ↦ rfl, fun _ ↦ h12⟩ ⟨fun _ ↦ rfl, fun _ ↦ h02⟩
            (by
              rw [firstExPart012_iff]
              exact ⟨fun h ↦ False.elim (hy h), fun h ↦ absurd h (by decide)⟩))))
      · have hnot02 : ¬ pRel (Sum.inl 0) (Sum.inl 2) :=
          fun h02 ↦ h12 (pRel.trans' (pRel.symm' h01) h02)
        by_cases hy : pRel (Sum.inr 0) (Sum.inr 1)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (setoid_ext_augNode hp_cross
            (fun v s h ↦ by
              rw [firstExPart01Aux_iff] at h; fin_cases v <;> fin_cases s <;>
                exact absurd h (by decide))
            ⟨fun _ ↦ rfl, fun _ ↦ h01⟩
            (by
              rw [firstExPart01Aux_iff]
              exact ⟨fun h ↦ False.elim (h12 h), fun h ↦ absurd h (by decide)⟩)
            (by
              rw [firstExPart01Aux_iff]
              exact ⟨fun h ↦ False.elim (hnot02 h), fun h ↦ absurd h (by decide)⟩)
            ⟨fun _ ↦ rfl, fun _ ↦ hy⟩))))
        · exact Or.inr (Or.inl (setoid_ext_augNode hp_cross
            (fun v s h ↦ by
              rw [firstExPart01_iff] at h; fin_cases v <;> fin_cases s <;>
                exact absurd h (by decide))
            ⟨fun _ ↦ rfl, fun _ ↦ h01⟩
            (by
              rw [firstExPart01_iff]
              exact ⟨fun h ↦ False.elim (h12 h), fun h ↦ absurd h (by decide)⟩)
            (by
              rw [firstExPart01_iff]
              exact ⟨fun h ↦ False.elim (hnot02 h), fun h ↦ absurd h (by decide)⟩)
            (by
              rw [firstExPart01_iff]
              exact ⟨fun h ↦ False.elim (hy h), fun h ↦ absurd h (by decide)⟩)))
    · have hnot12 : ¬ pRel (Sum.inl 1) (Sum.inl 2) := fun h ↦ h01 (not_rel_12_of_robust hrob h)
      have hnot02 : ¬ pRel (Sum.inl 0) (Sum.inl 2) := fun h ↦ h01 (not_rel_02_of_robust hrob h)
      have hnoty : ¬ pRel (Sum.inr 0) (Sum.inr 1) := fun h ↦ h01 (rel_01_of_rel_aux_robust hrob h)
      exact Or.inl (setoid_ext_augNode hp_cross (fun _ _ h ↦ nomatch (h : Sum.inl _ = Sum.inr _))
        ⟨fun h ↦ False.elim (h01 h), fun h ↦ absurd (Sum.inl.inj h) (by decide)⟩
        ⟨fun h ↦ False.elim (hnot12 h), fun h ↦ absurd (Sum.inl.inj h) (by decide)⟩
        ⟨fun h ↦ False.elim (hnot02 h), fun h ↦ absurd (Sum.inl.inj h) (by decide)⟩
        ⟨fun h ↦ False.elim (hnoty h), fun h ↦ absurd (Sum.inr.inj h) (by decide)⟩)
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact isRobustSynchrony_bot_firstExNet
    · exact isRobustSynchrony_firstExPart01
    · exact isRobustSynchrony_firstExPart012
    · exact isRobustSynchrony_firstExPart01Aux
    · exact isRobustSynchrony_firstExPart012Aux

/-! ### 3. 5×5 Spatial Jacobian Matrix & Spectrum at `(0; 0)` -/

/-- Index bijection identifying `(x_0, x_1, x_2, y_0, y_1)` on `AugNode (Fin 3)` with `Fin 5`. -/
def firstExNodeEquivFin5 : AugNode (Fin 3) ≃ Fin 5 := finSumFinEquiv

/-- Continuous linear equivalence identifying `AugNode (Fin 3) → ℝ` with `Fin 5 → ℝ` in the order
`(x_0, x_1, x_2, y_0, y_1)`. -/
def firstExFin5Equiv : (AugNode (Fin 3) → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) firstExNodeEquivFin5

@[simp, grind =] theorem firstExFin5Equiv_apply_zero (z : AugNode (Fin 3) → ℝ) :
    firstExFin5Equiv z 0 = z (Sum.inl 0) := by rfl
@[simp, grind =] theorem firstExFin5Equiv_apply_one (z : AugNode (Fin 3) → ℝ) :
    firstExFin5Equiv z 1 = z (Sum.inl 1) := by rfl
@[simp, grind =] theorem firstExFin5Equiv_apply_two (z : AugNode (Fin 3) → ℝ) :
    firstExFin5Equiv z 2 = z (Sum.inl 2) := by rfl
@[simp, grind =] theorem firstExFin5Equiv_apply_three (z : AugNode (Fin 3) → ℝ) :
    firstExFin5Equiv z 3 = z (Sum.inr 0) := by rfl
@[simp, grind =] theorem firstExFin5Equiv_apply_four (z : AugNode (Fin 3) → ℝ) :
    firstExFin5Equiv z 4 = z (Sum.inr 1) := by rfl

@[simp, grind =] theorem firstExFin5Equiv_symm_inl (v : Fin 5 → ℝ) (i : Fin 3) :
    firstExFin5Equiv.symm v (Sum.inl i) = v (Fin.castAdd 2 i) := by
  fin_cases i <;> rfl

@[simp, grind =] theorem firstExFin5Equiv_symm_inr (v : Fin 5 → ℝ) (s : Fin 2) :
    firstExFin5Equiv.symm v (Sum.inr s) = v (Fin.natAdd 3 s) := by
  fin_cases s <;> rfl

/-- The 5-dimensional parametric vector field on `Fin 5 → ℝ` conjugate to
`firstExParamScalarField G F` under `firstExFin5Equiv`. -/
def firstExVecField5 (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (v : Fin 5 → ℝ) (lam : ℝ) : Fin 5 → ℝ :=
  firstExFin5Equiv (firstExParamScalarField G F (firstExFin5Equiv.symm v) lam)

theorem firstExVecField5_def (G : (Fin 3 → ℝ) × ℝ → ℝ)
    (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (v : Fin 5 → ℝ) (lam : ℝ) :
    firstExVecField5 G F v lam =
      firstExFin5Equiv (firstExParamScalarField G F (firstExFin5Equiv.symm v) lam) := by rfl

/-- Exact 5-coordinate formulas of `firstExVecField5 G F` on `(x_0, x_1, x_2, y_0, y_1)`
(`Fin 5 → ℝ`),
matching `\label{systembifwithpara}`. -/
theorem firstExVecField5_components {G : (Fin 3 → ℝ) × ℝ → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ}
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (v : Fin 5 → ℝ) (lam : ℝ) :
    firstExVecField5 G F v lam 0 = G (![v 0, v 0, v 0], lam) ∧
    firstExVecField5 G F v lam 1 = G (![v 1, v 1, v 0], lam) ∧
    firstExVecField5 G F v lam 2 = G (![v 2, v 1, v 2], lam) ∧
    firstExVecField5 G F v lam 3 = F (v 3, ((v 0, v 1), (v 1, v 2), (v 2, v 0)), lam) ∧
    firstExVecField5 G F v lam 4 = F (v 4, ((v 0, v 2), (v 1, v 0), (v 2, v 1)), lam) := by
  let x : Fin 3 → ℝ := fun i ↦ v (Fin.castAdd 2 i)
  let y : Fin 2 → ℝ := fun s ↦ v (Fin.natAdd 3 s)
  have hsymm : firstExFin5Equiv.symm v = Sum.elim x y := by ext (i | s) <;> simp [x, y]
  simp only [firstExVecField5_def, hsymm, firstExFin5Equiv_apply_zero, firstExFin5Equiv_apply_one,
    firstExFin5Equiv_apply_two, firstExFin5Equiv_apply_three, firstExFin5Equiv_apply_four]
  exact firstExParamScalarField_components hF_sym x y lam

/-- The 5×5 spatial Jacobian matrix at `(0; 0)` from Section 2 (lines 228–235). -/
@[expose]
def firstExJacobian (A B C a b c : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![A + B + C, 0,     0,     0, 0;
     C,         A + B, 0,     0, 0;
     0,         B,     A + C, 0, 0;
     b + c,     b + c, b + c, a, 0;
     b + c,     b + c, b + c, 0, a]

theorem firstExJacobian_def (A B C a b c : ℝ) :
    firstExJacobian A B C a b c =
      !![A + B + C, 0,     0,     0, 0;
         C,         A + B, 0,     0, 0;
         0,         B,     A + C, 0, 0;
         b + c,     b + c, b + c, a, 0;
         b + c,     b + c, b + c, 0, a] := by rfl

/-- First-order Taylor coefficients `(A, B, C)` of `G` at `(0; 0)`. -/
def HasFirstExCoreLinearPart (G : (Fin 3 → ℝ) × ℝ → ℝ) (A B C : ℝ) : Prop :=
  fderiv ℝ G (0, 0) (![1, 0, 0], 0) = A ∧
  fderiv ℝ G (0, 0) (![0, 1, 0], 0) = B ∧
  fderiv ℝ G (0, 0) (![0, 0, 1], 0) = C

theorem hasFirstExCoreLinearPart_def (G : (Fin 3 → ℝ) × ℝ → ℝ) (A B C : ℝ) :
    HasFirstExCoreLinearPart G A B C =
      (fderiv ℝ G (0, 0) (![1, 0, 0], 0) = A ∧
       fderiv ℝ G (0, 0) (![0, 1, 0], 0) = B ∧
       fderiv ℝ G (0, 0) (![0, 0, 1], 0) = C) := by rfl

@[simp, grind =] theorem hasFirstExCoreLinearPart_iff {G : (Fin 3 → ℝ) × ℝ → ℝ} {A B C : ℝ} :
    HasFirstExCoreLinearPart G A B C ↔
      fderiv ℝ G (0, 0) (![1, 0, 0], 0) = A ∧
      fderiv ℝ G (0, 0) (![0, 1, 0], 0) = B ∧
      fderiv ℝ G (0, 0) (![0, 0, 1], 0) = C := Iff.rfl

/-- First-order Taylor coefficients `(a, b, c, d)` of a pair-symmetric `F` at `(0; 0)`. -/
def HasFirstExAuxLinearPart (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (a b c d : ℝ) : Prop :=
  fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (1, ((0, 0), (0, 0), (0, 0)), 0) = a ∧
  fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((1, 0), (0, 0), (0, 0)), 0) = b ∧
  fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 1), (0, 0), (0, 0)), 0) = c ∧
  fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 0), (0, 0), (0, 0)), 1) = d

theorem hasFirstExAuxLinearPart_def (F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ)
    (a b c d : ℝ) :
    HasFirstExAuxLinearPart F a b c d =
      (fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (1, ((0, 0), (0, 0), (0, 0)), 0) = a ∧
       fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((1, 0), (0, 0), (0, 0)), 0) = b ∧
       fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 1), (0, 0), (0, 0)), 0) = c ∧
       fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 0), (0, 0), (0, 0)), 1) = d) := by rfl

@[simp, grind =] theorem hasFirstExAuxLinearPart_iff
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {a b c d : ℝ} :
    HasFirstExAuxLinearPart F a b c d ↔
      fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (1, ((0, 0), (0, 0), (0, 0)), 0) = a ∧
      fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((1, 0), (0, 0), (0, 0)), 0) = b ∧
      fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 1), (0, 0), (0, 0)), 0) = c ∧
      fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (0, ((0, 0), (0, 0), (0, 0)), 1) = d := Iff.rfl

private theorem fderiv_G_linear_comb {G : (Fin 3 → ℝ) × ℝ → ℝ} {A B C : ℝ}
    (hlin : HasFirstExCoreLinearPart G A B C) (u₀ u₁ u₂ : ℝ) :
    fderiv ℝ G (0, 0) (![u₀, u₁, u₂], 0) = A * u₀ + B * u₁ + C * u₂ := by
  rcases hasFirstExCoreLinearPart_iff.mp hlin with ⟨hA, hB, hC⟩
  have hdecomp : (![u₀, u₁, u₂], (0 : ℝ)) =
      u₀ • (![1, 0, 0], (0 : ℝ)) + u₁ • (![0, 1, 0], (0 : ℝ)) + u₂ • (![0, 0, 1], (0 : ℝ)) :=
    Prod.ext (by ext i; fin_cases i <;> simp) (by simp)
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, hA, hB, hC]; ring

/-- Linear expansion of `fderiv ℝ F (0; 0)` for a pair-symmetric auxiliary response `F`, showing why
all three input pairs share the same linear coefficients `(b, c)`. -/
theorem fderiv_F_sym_pairs {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ}
    {a b c d : ℝ} (hF : DifferentiableAt ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0))
    (hF_sym : IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, 0)))
    (hlin : HasFirstExAuxLinearPart F a b c d)
    (Y X₀ X₁ X₂ X₃ X₄ X₅ lam : ℝ) :
    fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0) (Y, ((X₀, X₁), (X₂, X₃), (X₄, X₅)), lam) =
      a * Y + b * X₀ + c * X₁ + b * X₂ + c * X₃ + b * X₄ + c * X₅ + d * lam := by
  rcases hasFirstExAuxLinearPart_iff.mp hlin with ⟨ha, hb, hc, hd⟩
  let z₀ : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ := (0, ((0, 0), (0, 0), (0, 0)), 0)
  let L := fderiv ℝ F z₀
  have hray : ∀ q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ),
      HasDerivAt (fun t : ℝ ↦ F (0, t • q, 0)) (L (0, q, 0)) 0 := fun q ↦ by
    let lq : ℝ →L[ℝ] ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0, q, 0)
    have hlq : HasDerivAt lq (0, q, 0) 0 := by
      simpa only [lq, ContinuousLinearMap.smulRight_apply, one_apply_eq_self,
        one_smul] using lq.hasDerivAt (x := (0 : ℝ))
    have hFz : HasFDerivAt F L (lq 0) := by
      have hz : lq 0 = z₀ := map_zero lq
      rw [hz]; exact hF.hasFDerivAt
    exact (hFz.comp_hasDerivAt 0 hlq).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by simp [lq])
  have hL_swap12 : ∀ p₀ p₁ p₂ : ℝ × ℝ, L (0, (p₁, p₀, p₂), 0) = L (0, (p₀, p₁, p₂), 0) :=
    fun p₀ p₁ p₂ ↦ (hray (p₁, p₀, p₂)).unique <|
      (show (fun t : ℝ ↦ F (0, t • (p₁, p₀, p₂), 0)) = (fun t ↦ F (0, t • (p₀, p₁, p₂), 0)) from
        funext fun t ↦ (isFirstExPairSymmetric_iff.mp hF_sym 0 (t • p₀) (t • p₁) (t • p₂)).1) ▸
      hray (p₀, p₁, p₂)
  have hL_swap23 : ∀ p₀ p₁ p₂ : ℝ × ℝ, L (0, (p₀, p₂, p₁), 0) = L (0, (p₀, p₁, p₂), 0) :=
    fun p₀ p₁ p₂ ↦ (hray (p₀, p₂, p₁)).unique <|
      (show (fun t : ℝ ↦ F (0, t • (p₀, p₂, p₁), 0)) = (fun t ↦ F (0, t • (p₀, p₁, p₂), 0)) from
        funext fun t ↦ (isFirstExPairSymmetric_iff.mp hF_sym 0 (t • p₀) (t • p₁) (t • p₂)).2) ▸
      hray (p₀, p₁, p₂)
  have hb2 : L (0, ((0, 0), (1, 0), (0, 0)), 0) = b := (hL_swap12 (1, 0) (0, 0) (0, 0)).trans hb
  have hc2 : L (0, ((0, 0), (0, 1), (0, 0)), 0) = c := (hL_swap12 (0, 1) (0, 0) (0, 0)).trans hc
  have hb3 : L (0, ((0, 0), (0, 0), (1, 0)), 0) = b := (hL_swap23 (0, 0) (1, 0) (0, 0)).trans hb2
  have hc3 : L (0, ((0, 0), (0, 0), (0, 1)), 0) = c := (hL_swap23 (0, 0) (0, 1) (0, 0)).trans hc2
  have hdecomp : (Y, ((X₀, X₁), (X₂, X₃), (X₄, X₅)), lam) =
      Y • ((1 : ℝ), (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₀ • ((0 : ℝ), (((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₁ • ((0 : ℝ), (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₂ • ((0 : ℝ), (((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₃ • ((0 : ℝ), (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₄ • ((0 : ℝ), (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((1 : ℝ), (0 : ℝ))), (0 : ℝ)) +
      X₅ • ((0 : ℝ), (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))), (0 : ℝ)) +
      lam • ((0 : ℝ), (((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ)), ((0 : ℝ), (0 : ℝ))), (1 : ℝ)) := by
    ext <;> simp
  change L (Y, ((X₀, X₁), (X₂, X₃), (X₄, X₅)), lam) = _
  rw [hdecomp]
  simp only [map_add, map_smul, smul_eq_mul, hb2, hc2, hb3, hc3]
  change Y * fderiv ℝ F z₀ (1, ((0, 0), (0, 0), (0, 0)), 0) +
      X₀ * fderiv ℝ F z₀ (0, ((1, 0), (0, 0), (0, 0)), 0) +
      X₁ * fderiv ℝ F z₀ (0, ((0, 1), (0, 0), (0, 0)), 0) +
      X₂ * b + X₃ * c + X₄ * b + X₅ * c +
      lam * fderiv ℝ F z₀ (0, ((0, 0), (0, 0), (0, 0)), 1) = _
  rw [ha, hb, hc, hd]; ring

/-- **Spatial Jacobian theorem at `(0; 0)`**: for differentiable `G, F` with linear parts
`(A, B, C)` and `(a, b, c, d)` and
pair-symmetric `F`, the matrix of `fderiv ℝ (fun v ↦ firstExVecField5 G F v 0) 0` is
`firstExJacobian A B C a b c` (Section 2, lines 228–235). -/
theorem toMatrix_fderiv_firstExVecField5 {G : (Fin 3 → ℝ) × ℝ → ℝ}
    {F : ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ → ℝ} {A B C a b c d : ℝ}
    (hG : DifferentiableAt ℝ G (0, 0))
    (hF : DifferentiableAt ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0))
    (hF_sym : ∀ lam : ℝ, IsFirstExPairSymmetric (fun p ↦ F (p.1, p.2, lam)))
    (hG_lin : HasFirstExCoreLinearPart G A B C)
    (hF_lin : HasFirstExAuxLinearPart F a b c d) :
    LinearMap.toMatrix' (fderiv ℝ (fun v ↦ firstExVecField5 G F v 0) 0).toLinearMap =
      firstExJacobian A B C a b c := by
  let L_G := fderiv ℝ G (0, 0)
  let L_F := fderiv ℝ F (0, ((0, 0), (0, 0), (0, 0)), 0)
  let map0 : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun _ : Fin 3 ↦ ContinuousLinearMap.proj (0 : Fin 5)).prod 0
  let map1 : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun
      | ⟨0, _⟩ => ContinuousLinearMap.proj (1 : Fin 5)
      | ⟨1, _⟩ => ContinuousLinearMap.proj (1 : Fin 5)
      | ⟨2, _⟩ => ContinuousLinearMap.proj (0 : Fin 5)).prod 0
  let map2 : (Fin 5 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℝ :=
    (ContinuousLinearMap.pi fun
      | ⟨0, _⟩ => ContinuousLinearMap.proj (2 : Fin 5)
      | ⟨1, _⟩ => ContinuousLinearMap.proj (1 : Fin 5)
      | ⟨2, _⟩ => ContinuousLinearMap.proj (2 : Fin 5)).prod 0
  let map3 : (Fin 5 → ℝ) →L[ℝ] ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
    (ContinuousLinearMap.proj (3 : Fin 5)).prod
      ((((ContinuousLinearMap.proj (0 : Fin 5)).prod (ContinuousLinearMap.proj (1 : Fin 5))).prod
        (((ContinuousLinearMap.proj (1 : Fin 5)).prod (ContinuousLinearMap.proj (2 : Fin 5))).prod
          ((ContinuousLinearMap.proj (2 : Fin 5)).prod
            (ContinuousLinearMap.proj (0 : Fin 5))))).prod 0)
  let map4 : (Fin 5 → ℝ) →L[ℝ] ℝ × ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) × ℝ :=
    (ContinuousLinearMap.proj (4 : Fin 5)).prod
      ((((ContinuousLinearMap.proj (0 : Fin 5)).prod (ContinuousLinearMap.proj (2 : Fin 5))).prod
        (((ContinuousLinearMap.proj (1 : Fin 5)).prod (ContinuousLinearMap.proj (0 : Fin 5))).prod
          ((ContinuousLinearMap.proj (2 : Fin 5)).prod
            (ContinuousLinearMap.proj (1 : Fin 5))))).prod 0)
  have hmap0_eq : ∀ v : Fin 5 → ℝ, map0 v = (![v 0, v 0, v 0], 0) := fun v ↦
    Prod.ext (by ext c; fin_cases c <;> rfl) rfl
  have hmap1_eq : ∀ v : Fin 5 → ℝ, map1 v = (![v 1, v 1, v 0], 0) := fun v ↦
    Prod.ext (by ext c; fin_cases c <;> rfl) rfl
  have hmap2_eq : ∀ v : Fin 5 → ℝ, map2 v = (![v 2, v 1, v 2], 0) := fun v ↦
    Prod.ext (by ext c; fin_cases c <;> rfl) rfl
  let J_clm : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi fun
      | ⟨0, _⟩ => L_G.comp map0 | ⟨1, _⟩ => L_G.comp map1 | ⟨2, _⟩ => L_G.comp map2
      | ⟨3, _⟩ => L_F.comp map3 | ⟨4, _⟩ => L_F.comp map4
  have hfd : HasFDerivAt (fun v ↦ firstExVecField5 G F v 0) J_clm 0 := by
    rw [hasFDerivAt_pi]; intro k
    fin_cases k
    · have hG0 : HasFDerivAt G L_G (map0 0) := by rw [map_zero]; exact hG.hasFDerivAt
      exact (hG0.comp 0 map0.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Function.comp_apply]; rw [hmap0_eq]
          exact (firstExVecField5_components hF_sym v 0).1)
    · have hG1 : HasFDerivAt G L_G (map1 0) := by rw [map_zero]; exact hG.hasFDerivAt
      exact (hG1.comp 0 map1.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Function.comp_apply]; rw [hmap1_eq]
          exact (firstExVecField5_components hF_sym v 0).2.1)
    · have hG2 : HasFDerivAt G L_G (map2 0) := by rw [map_zero]; exact hG.hasFDerivAt
      exact (hG2.comp 0 map2.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by
          dsimp only [Function.comp_apply]; rw [hmap2_eq]
          exact (firstExVecField5_components hF_sym v 0).2.2.1)
    · have hF3 : HasFDerivAt F L_F (map3 0) := hF.hasFDerivAt
      exact (hF3.comp 0 map3.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (firstExVecField5_components hF_sym v 0).2.2.2.1)
    · have hF4 : HasFDerivAt F L_F (map4 0) := hF.hasFDerivAt
      exact (hF4.comp 0 map4.hasFDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ (firstExVecField5_components hF_sym v 0).2.2.2.2)
  rw [hfd.fderiv]; ext i j; rw [LinearMap.toMatrix'_apply]
  change J_clm (Pi.single j 1) i = firstExJacobian A B C a b c i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, J_clm, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, hmap0_eq, hmap1_eq, hmap2_eq] <;>
    first
    | (rw [fderiv_G_linear_comb hG_lin]; simp [firstExJacobian])
    | (dsimp [map3, map4]; rw [fderiv_F_sym_pairs hF (hF_sym 0) hF_lin]
       simp [firstExJacobian]; ring)
    | (dsimp [map3, map4]; rw [fderiv_F_sym_pairs hF (hF_sym 0) hF_lin]; simp [firstExJacobian])

/-- Characteristic polynomial of `firstExJacobian A B C a b c` (Section 2, lines 237–238):
`(X - (A + B + C)) * (X - (A + B)) * (X - (A + C)) * (X - a)^2`. -/
theorem charpoly_firstExJacobian (A B C a b c : ℝ) :
    (firstExJacobian A B C a b c).charpoly =
      (X - Polynomial.C (A + B + C)) * (X - Polynomial.C (A + B)) *
        (X - Polynomial.C (A + C)) * (X - Polynomial.C a) ^ 2 := by
  have htri : (firstExJacobian A B C a b c).transpose.IsUpperTriangular := by
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    have hij_val : j < i := hij
    rcases i with _ | _ | _ | _ | _ | n₁ <;>
      rcases j with _ | _ | _ | _ | _ | n₂ <;>
      first | rfl | omega
  rw [← Matrix.charpoly_transpose, Matrix.charpoly_of_isUpperTriangular _ htri, Fin.prod_univ_five]
  simp [firstExJacobian]; ring

/-- Exact spectrum of `Matrix.toLin' (firstExJacobian A B C a b c)` on `ℝ⁵` (lines 237–238):
the eigenvalues are precisely `A + B + C`, `A + B`, `A + C`, and `a`. -/
theorem hasEigenvalue_firstExJacobian_iff (A B C a b c μ : ℝ) :
    Module.End.HasEigenvalue (Matrix.toLin' (firstExJacobian A B C a b c)) μ ↔
      μ = A + B + C ∨ μ = A + B ∨ μ = A + C ∨ μ = a := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    charpoly_firstExJacobian, Polynomial.IsRoot.def]
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero, sq_eq_zero_iff, sub_eq_zero]
  tauto

private theorem firstExJacobian_mulVec (A B C a b c : ℝ) (v : Fin 5 → ℝ) :
    (firstExJacobian A B C a b c).mulVec v =
      ![(A + B + C) * v 0, C * v 0 + (A + B) * v 1, B * v 1 + (A + C) * v 2,
        (b + c) * v 0 + (b + c) * v 1 + (b + c) * v 2 + a * v 3,
        (b + c) * v 0 + (b + c) * v 1 + (b + c) * v 2 + a * v 4] := by
  ext k; fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, firstExJacobian]

/-- When `a ∉ {A + B + C, A + B, A + C}`, the eigenspace of `firstExJacobian A B C a b c` at `a` is
exactly the two-dimensional auxiliary subspace `{(0, 0, 0, y_0, y_1)}` (Section 2, line 237). -/
theorem eigenspace_firstExJacobian_aux {A B C a b c : ℝ}
    (ha0 : a ≠ A + B + C) (ha1 : a ≠ A + B) (ha2 : a ≠ A + C) (v : Fin 5 → ℝ) :
    v ∈ Module.End.eigenspace (Matrix.toLin' (firstExJacobian A B C a b c)) a ↔
      v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, firstExJacobian_mulVec]
  constructor
  · intro hv
    have h0 := congr_fun hv 0; simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h0
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (show (A + B + C - a) * v 0 = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr ha0.symm)
    have h1 := congr_fun hv 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, hv0] at h1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (show (A + B - a) * v 1 = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr ha1.symm)
    have h2 := congr_fun hv 2
    have h2' : B * v 1 + (A + C) * v 2 = a * v 2 := h2
    rw [hv1] at h2'
    have hv2 : v 2 = 0 := (mul_eq_zero.mp (show (A + C - a) * v 2 = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr ha2.symm)
    exact ⟨hv0, hv1, hv2⟩
  · rintro ⟨hv0, hv1, hv2⟩
    ext k; fin_cases k <;> simp [hv0, hv1, hv2]

/-- Geometric multiplicity `2` of the auxiliary eigenvalue `a` of `firstExJacobian A B C a b c`
whenever `a ∉ {A + B + C, A + B, A + C}` (Section 2, line 237). -/
theorem finrank_eigenspace_firstExJacobian_aux {A B C a b c : ℝ}
    (ha0 : a ≠ A + B + C) (ha1 : a ≠ A + B) (ha2 : a ≠ A + C) :
    Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (firstExJacobian A B C a b c)) a) = 2 := by
  let E := Module.End.eigenspace (Matrix.toLin' (firstExJacobian A B C a b c)) a
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] E :=
    { toFun := fun y ↦ ⟨![0, 0, 0, y 0, y 1],
        (eigenspace_firstExJacobian_aux ha0 ha1 ha2 _).mpr ⟨rfl, rfl, rfl⟩⟩
      map_add' := fun y₁ y₂ ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun r y ↦ by ext k; fin_cases k <;> simp
      invFun := fun v ↦ ![v.1 3, v.1 4]
      left_inv := fun y ↦ by ext s; fin_cases s <;> rfl
      right_inv := fun ⟨v, hv⟩ ↦ by
        rcases (eigenspace_firstExJacobian_aux ha0 ha1 ha2 v).mp hv with ⟨h0, h1, h2⟩
        ext k; fin_cases k <;> simp [h0, h1, h2] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

end Papers.arxiv_2311_17186.Hypernetwork
