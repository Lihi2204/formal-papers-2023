module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Bruno Clerckx, "Pareto
   Frontier for the Performance-Complexity Trade-off in Beyond Diagonal Reconfigurable
   Intelligent Surfaces", arXiv:2305.19773 (v2), https://arxiv.org/abs/2305.19773. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Analysis.Matrix.Cayley

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# BD-RIS Scattering Matrix and Graph-Theoretic SISO System Model

This module formalizes the system model and graph-theoretic achievable received signal power
for Beyond Diagonal Reconfigurable Intelligent Surfaces (BD-RIS) in single-input single-output
(SISO) communication systems, following Sections II and III of Nerini and Clerckx
(arXiv:2305.19773v2).

## Main declarations

* `SupportedOnGraph`: off-diagonal sparsity constraint imposed on the susceptance matrix `B` by
  an interconnection graph `G : SimpleGraph V`.
* `scatteringMatrix`: the scattering matrix `\Theta = (I + i Z_0 B)^{-1}(I - i Z_0 B)` via
  `Matrix.cayley (-(Z₀ • B.map Complex.ofReal))`, together with unitarity
  (`scatteringMatrix_mem_unitaryGroup`), reciprocity (`scatteringMatrix_isSymm`), and
  block-decoupling across connected components (`scatteringMatrix_eq_zero_of_not_reachable`).
* `sisoChannel`, `receivedPower`: SISO channel `h_R \Theta h_T` and received signal power
  `P_T \|h_R \Theta h_T\|^2`.
* `componentNorm`, `maxReceivedPower`: component-wise Euclidean norms and the maximum achievable
  received power `P_T (\sum_g \|h_{R,g}\| \|h_{T,g}\|)^2`.
* `receivedPower_le_maxReceivedPower`, `exists_scatteringMatrix_near_maxReceivedPower`,
  `iSup_receivedPower_eq_maxReceivedPower`: upper bound and asymptotic achievability (via spanning
  trees and real symmetric matrix realization) showing the supremum over all symmetric
  `G`-supported susceptance matrices equals `maxReceivedPower`.
* `maxReceivedPower_bot`, `maxReceivedPower_of_connected`: single-connected and tree/fully-connected
  specializations.
* `circuitComplexity`: number of tunable impedance components `|V| + |E(G)|`, with evaluations on
  `⊥`, trees, and `⊤`.

## Source correspondence

* Section II inline channel model (`h = \mathbf{h}_R \boldsymbol{\Theta} \mathbf{h}_T`):
  `sisoChannel`.
* Equation (1): `receivedPower`.
* Equations (2)--(3): `maxReceivedPower_bot`, `maxReceivedPower_of_connected`.
* Equation (4) (`\eqref{eq:PR}`): `maxReceivedPower`, justified by
  `receivedPower_le_maxReceivedPower` and `iSup_receivedPower_eq_maxReceivedPower`.
* Section III and Appendix C: `circuitComplexity`, `circuitComplexity_bot`,
  `circuitComplexity_of_isTree`, `circuitComplexity_top`.
-/

@[expose] public section

namespace Papers.arxiv_2305_19773

open Complex Matrix SimpleGraph
open scoped InnerProductSpace

/-! ### Graph support and scattering matrices -/

section ScatteringMatrix

variable {V : Type*}

/-- A real susceptance matrix `B` is supported on a simple graph `G` when every nonzero
off-diagonal entry corresponds to an edge of `G`. -/
def SupportedOnGraph (G : SimpleGraph V) (B : Matrix V V ℝ) : Prop :=
  ∀ i j, i ≠ j → ¬ G.Adj i j → B i j = 0

theorem supportedOnGraph_def (G : SimpleGraph V) (B : Matrix V V ℝ) :
    SupportedOnGraph G B ↔ ∀ i j, i ≠ j → ¬ G.Adj i j → B i j = 0 :=
  .rfl

theorem supportedOnGraph_iff (G : SimpleGraph V) (B : Matrix V V ℝ) :
    SupportedOnGraph G B ↔ ∀ i j, B i j ≠ 0 → i = j ∨ G.Adj i j := by
  refine ⟨fun h i j hij => ?_, fun h i j hne hnadj => ?_⟩
  · by_contra hnot
    push Not at hnot
    exact hij (h i j hnot.1 hnot.2)
  · by_contra hij
    exact (h i j hij).elim hne hnadj

theorem SupportedOnGraph.zero (G : SimpleGraph V) : SupportedOnGraph G 0 :=
  fun _ _ _ _ => rfl

theorem SupportedOnGraph.one [DecidableEq V] (G : SimpleGraph V) : SupportedOnGraph G 1 :=
  fun _ _ hij _ => Matrix.one_apply_ne hij

theorem SupportedOnGraph.diagonal [DecidableEq V] (G : SimpleGraph V) (d : V → ℝ) :
    SupportedOnGraph G (Matrix.diagonal d) :=
  fun _ _ hij _ => Matrix.diagonal_apply_ne d hij

theorem SupportedOnGraph.smul {G : SimpleGraph V} {B : Matrix V V ℝ} (c : ℝ)
    (hB : SupportedOnGraph G B) : SupportedOnGraph G (c • B) := by
  intro i j hij hnadj
  simp [hB i j hij hnadj]

theorem SupportedOnGraph.add {G : SimpleGraph V} {B₁ B₂ : Matrix V V ℝ}
    (hB₁ : SupportedOnGraph G B₁) (hB₂ : SupportedOnGraph G B₂) :
    SupportedOnGraph G (B₁ + B₂) := by
  intro i j hij hnadj
  simp [hB₁ i j hij hnadj, hB₂ i j hij hnadj]

theorem SupportedOnGraph.mono {G G' : SimpleGraph V} (hGG' : G ≤ G') {B : Matrix V V ℝ}
    (hB : SupportedOnGraph G B) : SupportedOnGraph G' B :=
  fun i j hij hnadj => hB i j hij fun hadj => hnadj (hGG' hadj)

theorem supportedOnGraph_bot_iff (B : Matrix V V ℝ) :
    SupportedOnGraph (⊥ : SimpleGraph V) B ↔ ∀ i j, i ≠ j → B i j = 0 := by
  simp [SupportedOnGraph]

theorem supportedOnGraph_top (B : Matrix V V ℝ) : SupportedOnGraph (⊤ : SimpleGraph V) B :=
  fun _ _ hij hnadj => absurd hij hnadj

private lemma isHermitian_neg_smul_map_ofReal (Z₀ : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (-(Z₀ • B.map Complex.ofReal)).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, hB.apply i j]

variable [Fintype V] [DecidableEq V]

/-- The BD-RIS scattering matrix `(I + i Z_0 B)^{-1} (I - i Z_0 B)` associated to characteristic
impedance `Z₀` and real susceptance matrix `B`, represented via the Cayley transform. -/
noncomputable def scatteringMatrix (Z₀ : ℝ) (B : Matrix V V ℝ) : Matrix V V ℂ :=
  Matrix.cayley (-(Z₀ • B.map Complex.ofReal))

theorem scatteringMatrix_def (Z₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringMatrix Z₀ B = Matrix.cayley (-(Z₀ • B.map Complex.ofReal)) :=
  rfl

/-- Alternative factor ordering `(I + i Z_0 B)^{-1} (I - i Z_0 B)` for the scattering matrix. -/
theorem scatteringMatrix_eq_inv_mul (Z₀ : ℝ) (B : Matrix V V ℝ) :
    scatteringMatrix Z₀ B =
      (1 + I • (Z₀ • B.map Complex.ofReal))⁻¹ * (1 - I • (Z₀ • B.map Complex.ofReal)) := by
  rw [scatteringMatrix, Matrix.cayley_eq_inv_mul]
  simp [sub_eq_add_neg]

@[simp]
theorem scatteringMatrix_zero (Z₀ : ℝ) : scatteringMatrix Z₀ (0 : Matrix V V ℝ) = 1 := by
  simp [scatteringMatrix]

/-- The scattering matrix of a diagonal susceptance matrix is diagonal with unit-circle entries
`\exp(2 i \arctan(-Z_0 d_j))`. -/
theorem scatteringMatrix_diagonal (Z₀ : ℝ) (d : V → ℝ) :
    scatteringMatrix Z₀ (Matrix.diagonal d) =
      Matrix.diagonal fun j => Complex.exp (↑(2 * Real.arctan (-(Z₀ * d j))) * I) := by
  have hmat : -(Z₀ • (Matrix.diagonal d).map Complex.ofReal) =
      Matrix.diagonal fun j => ((-(Z₀ * d j) : ℝ) : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [scatteringMatrix, hmat, Matrix.cayley_diagonal_ofReal]

/-- For a real symmetric susceptance matrix `B`, the pencil `1 + i Z_0 B` is invertible. -/
theorem isUnit_det_one_add_I_smul_scattering (Z₀ : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    IsUnit (det (1 + I • (Z₀ • B.map Complex.ofReal))) := by
  have h := (isHermitian_neg_smul_map_ofReal Z₀ hB).isUnit_det_one_sub_I_smul
  simpa [sub_eq_add_neg] using h

/-- For a real symmetric susceptance matrix `B`, the scattering matrix satisfies the defining
linear relation `\Theta (I + i Z_0 B) = I - i Z_0 B`. -/
theorem scatteringMatrix_mul_one_add_I_smul (Z₀ : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    scatteringMatrix Z₀ B * (1 + I • (Z₀ • B.map Complex.ofReal)) =
      1 - I • (Z₀ • B.map Complex.ofReal) := by
  have h := (isHermitian_neg_smul_map_ofReal Z₀ hB).cayley_mul_one_sub_I_smul
  simpa [scatteringMatrix, sub_eq_add_neg] using h

/-- The scattering matrix of a real symmetric susceptance matrix is unitary (lossless network). -/
theorem scatteringMatrix_mem_unitaryGroup (Z₀ : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    scatteringMatrix Z₀ B ∈ Matrix.unitaryGroup V ℂ :=
  (isHermitian_neg_smul_map_ofReal Z₀ hB).cayley_mem_unitaryGroup

/-- The scattering matrix of a real symmetric susceptance matrix is complex symmetric
(reciprocal network). -/
theorem scatteringMatrix_isSymm (Z₀ : ℝ) {B : Matrix V V ℝ} (hB : B.IsSymm) :
    (scatteringMatrix Z₀ B).IsSymm := by
  let A : Matrix V V ℂ := -(Z₀ • B.map Complex.ofReal)
  have hA : A.IsSymm := (hB.map Complex.ofReal).smul Z₀ |>.neg
  have h1 : (1 + I • A)ᵀ = 1 + I • A := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, hA.eq]
  have h2 : (1 - I • A)ᵀ = 1 - I • A := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hA.eq]
  rw [Matrix.IsSymm, scatteringMatrix]
  change (Matrix.cayley A)ᵀ = Matrix.cayley A
  conv_lhs =>
    rw [Matrix.cayley_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h1, h2,
      ← Matrix.cayley_eq_inv_mul]

/-- The subspace of vectors supported on a single connected component `c` of `G`. -/
private def componentSubspace (G : SimpleGraph V) (c : G.ConnectedComponent) :
    Submodule ℂ (V → ℂ) where
  carrier := {x | ∀ k, G.connectedComponentMk k ≠ c → x k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' k _ := rfl
  smul_mem' r x hx k hk := by simp [hx k hk]

private lemma mulVec_mem_componentSubspace_of_supportedOnGraph {G : SimpleGraph V}
    {B : Matrix V V ℝ} (hB : SupportedOnGraph G B) (s : ℂ) (c : G.ConnectedComponent)
    {x : V → ℂ} (hx : x ∈ componentSubspace G c) :
    (1 + s • B.map Complex.ofReal) *ᵥ x ∈ componentSubspace G c := by
  intro i hi
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    hx i hi, smul_eq_mul, zero_add, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkc : G.connectedComponentMk k = c
  · have hne_comp : G.connectedComponentMk i ≠ G.connectedComponentMk k := by
      simpa [hkc] using hi
    have hne : i ≠ k := fun h => hne_comp (congrArg G.connectedComponentMk h)
    have hnadj : ¬ G.Adj i k := fun hadj =>
      hne_comp (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    simp [hB i k hne hnadj]
  · simp [hx k hkc]

/-- Entries of the scattering matrix between vertices in different connected components vanish. -/
theorem scatteringMatrix_eq_zero_of_connectedComponent_ne {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : SupportedOnGraph G B) (Z₀ : ℝ) {i j : V}
    (hcomp : G.connectedComponentMk i ≠ G.connectedComponentMk j) :
    scatteringMatrix Z₀ B i j = 0 := by
  let M : Matrix V V ℂ := 1 + (I * (Z₀ : ℂ)) • B.map Complex.ofReal
  let N : Matrix V V ℂ := 1 + (-I * (Z₀ : ℂ)) • B.map Complex.ofReal
  have hΘ : scatteringMatrix Z₀ B = M⁻¹ * N := by
    rw [scatteringMatrix_eq_inv_mul]
    congr 1
    · congr 1; ext a b; simp [M, mul_assoc]
    · ext a b; simp [N, sub_eq_add_neg, mul_assoc]
  by_cases hdet : IsUnit M.det
  · let c := G.connectedComponentMk j
    let W := componentSubspace G c
    have hM_inv : ∀ x ∈ W, M *ᵥ x ∈ W := fun x hx =>
      mulVec_mem_componentSubspace_of_supportedOnGraph hB (I * (Z₀ : ℂ)) c hx
    have hN_inv : ∀ x ∈ W, N *ᵥ x ∈ W := fun x hx =>
      mulVec_mem_componentSubspace_of_supportedOnGraph hB (-I * (Z₀ : ℂ)) c hx
    let e_j : V → ℂ := Pi.single j 1
    have hej_W : e_j ∈ W := fun k hk => Pi.single_eq_of_ne (fun h => hk (by subst h; rfl)) 1
    let f : Module.End ℂ W := M.mulVecLin.restrict hM_inv
    have hf_inj : Function.Injective f := by
      have hM_inj : Function.Injective M.mulVecLin := by
        intro x y hxy
        calc x = (M⁻¹ * M) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = M⁻¹ *ᵥ (M *ᵥ y) := by rw [show M *ᵥ x = M *ᵥ y from hxy]
          _ = (M⁻¹ * M) *ᵥ y := by rw [Matrix.mulVec_mulVec]
          _ = y := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      intro ⟨x, _⟩ ⟨y, _⟩ hxy
      exact Subtype.ext (hM_inj (congrArg Subtype.val hxy))
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hf_inj) ⟨N *ᵥ e_j, hN_inv e_j hej_W⟩
    have hy_eq : M *ᵥ y.1 = N *ᵥ e_j := congrArg Subtype.val hy
    have hinv_eq : M⁻¹ *ᵥ (N *ᵥ e_j) = y.1 := by
      calc M⁻¹ *ᵥ (N *ᵥ e_j) = M⁻¹ *ᵥ (M *ᵥ y.1) := by rw [hy_eq]
        _ = (M⁻¹ * M) *ᵥ y.1 := by rw [Matrix.mulVec_mulVec]
        _ = y.1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hcol : scatteringMatrix Z₀ B *ᵥ e_j = y.1 := by
      rw [hΘ, ← Matrix.mulVec_mulVec, hinv_eq]
    have hentry : scatteringMatrix Z₀ B i j = (scatteringMatrix Z₀ B *ᵥ e_j) i := by
      simp [e_j, Matrix.mulVec_single]
    rw [hentry, hcol]
    exact y.2 i hcomp
  · rw [hΘ, Matrix.nonsing_inv_apply_not_isUnit _ hdet, Matrix.zero_mul, Matrix.zero_apply]

/-- Entries of the scattering matrix between unreachable vertices vanish. -/
theorem scatteringMatrix_eq_zero_of_not_reachable {G : SimpleGraph V} {B : Matrix V V ℝ}
    (hB : SupportedOnGraph G B) (Z₀ : ℝ) {i j : V} (hnreach : ¬ G.Reachable i j) :
    scatteringMatrix Z₀ B i j = 0 :=
  scatteringMatrix_eq_zero_of_connectedComponent_ne hB Z₀ (by
    simpa [SimpleGraph.ConnectedComponent.eq] using hnreach)

end ScatteringMatrix

/-! ### SISO channel, received power, and upper bound -/

section SISO

variable {V : Type*} [Fintype V]

/-- The BD-RIS-aided SISO wireless channel `h = h_R \Theta h_T`. -/
def sisoChannel (hR : V → ℂ) (Θ : Matrix V V ℂ) (hT : V → ℂ) : ℂ :=
  hR ⬝ᵥ (Θ *ᵥ hT)

theorem sisoChannel_def (hR : V → ℂ) (Θ : Matrix V V ℂ) (hT : V → ℂ) :
    sisoChannel hR Θ hT = hR ⬝ᵥ (Θ *ᵥ hT) :=
  rfl

/-- The received signal power `P_R = P_T |h_R \Theta h_T|^2`. -/
noncomputable def receivedPower (PT : ℝ) (hR : V → ℂ) (Θ : Matrix V V ℂ) (hT : V → ℂ) : ℝ :=
  PT * ‖sisoChannel hR Θ hT‖ ^ 2

theorem receivedPower_def (PT : ℝ) (hR : V → ℂ) (Θ : Matrix V V ℂ) (hT : V → ℂ) :
    receivedPower PT hR Θ hT = PT * ‖sisoChannel hR Θ hT‖ ^ 2 :=
  rfl

theorem receivedPower_nonneg {PT : ℝ} (hPT : 0 ≤ PT) (hR : V → ℂ) (Θ : Matrix V V ℂ)
    (hT : V → ℂ) : 0 ≤ receivedPower PT hR Θ hT :=
  mul_nonneg hPT (sq_nonneg _)

/-- Restriction of a channel vector `z : V → ℂ` to a single connected component `g` of `G`,
extended by zero outside `g`. -/
private noncomputable def restrictToComponent (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) (v : V) : ℂ :=
  @ite _ (G.connectedComponentMk v = g) (Classical.propDecidable _) (z v) 0

omit [Fintype V] in
private lemma restrictToComponent_apply (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) (v : V) [Decidable (G.connectedComponentMk v = g)] :
    restrictToComponent G g z v = if G.connectedComponentMk v = g then z v else 0 := by
  classical
  simp only [restrictToComponent]
  congr 1

/-- The Euclidean norm of a channel vector restricted to a connected component `g` of `G`. -/
noncomputable def componentNorm (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) : ℝ :=
  Real.sqrt (∑ v : V, @ite _ (G.connectedComponentMk v = g) (Classical.propDecidable _)
    (‖z v‖ ^ 2) 0)

theorem componentNorm_def (G : SimpleGraph V) (g : G.ConnectedComponent) (z : V → ℂ)
    [∀ v, Decidable (G.connectedComponentMk v = g)] :
    componentNorm G g z =
      Real.sqrt (∑ v : V, if G.connectedComponentMk v = g then ‖z v‖ ^ 2 else 0) := by
  classical
  simp only [componentNorm]
  congr 2
  ext v
  congr 1

theorem componentNorm_nonneg (G : SimpleGraph V) (g : G.ConnectedComponent) (z : V → ℂ) :
    0 ≤ componentNorm G g z :=
  Real.sqrt_nonneg _

theorem componentNorm_sq (G : SimpleGraph V) (g : G.ConnectedComponent) (z : V → ℂ)
    [∀ v, Decidable (G.connectedComponentMk v = g)] :
    componentNorm G g z ^ 2 = ∑ v : V, if G.connectedComponentMk v = g then ‖z v‖ ^ 2 else 0 := by
  rw [componentNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun v _ => by split_ifs <;> positivity

private lemma norm_toLp_restrictToComponent (G : SimpleGraph V) (g : G.ConnectedComponent)
    (z : V → ℂ) : ‖WithLp.toLp 2 (restrictToComponent G g z)‖ = componentNorm G g z := by
  classical
  rw [← sq_eq_sq₀ (norm_nonneg _) (componentNorm_nonneg G g z), componentNorm_sq,
    PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PiLp.toLp_apply, restrictToComponent_apply]
  split_ifs <;> simp

/-- The maximum received signal power achievable by a BD-RIS architecture with graph `G`:
`P_T (\sum_g \|h_{R,g}\| \|h_{T,g}\|)^2`. -/
noncomputable def maxReceivedPower (PT : ℝ) (G : SimpleGraph V) (hR hT : V → ℂ) : ℝ :=
  PT * (@Finset.univ G.ConnectedComponent (Fintype.ofFinite _) |>.sum
    fun g => componentNorm G g hR * componentNorm G g hT) ^ 2

theorem maxReceivedPower_def (PT : ℝ) (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (hR hT : V → ℂ) :
    maxReceivedPower PT G hR hT =
      PT * (∑ g : G.ConnectedComponent, componentNorm G g hR * componentNorm G g hT) ^ 2 := by
  have hfin : (Fintype.ofFinite G.ConnectedComponent) = ‹_› := Subsingleton.elim _ _
  rw [maxReceivedPower, hfin]

theorem maxReceivedPower_nonneg {PT : ℝ} (hPT : 0 ≤ PT) (G : SimpleGraph V) (hR hT : V → ℂ) :
    0 ≤ maxReceivedPower PT G hR hT := by
  classical
  rw [maxReceivedPower_def]
  exact mul_nonneg hPT (sq_nonneg _)

private lemma sisoChannel_eq_sum_component {G : SimpleGraph V}
    [Fintype G.ConnectedComponent] {Θ : Matrix V V ℂ}
    (hΘ : ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j → Θ i j = 0)
    (hR hT : V → ℂ) :
    sisoChannel hR Θ hT =
      ∑ g : G.ConnectedComponent,
        restrictToComponent G g hR ⬝ᵥ (Θ *ᵥ restrictToComponent G g hT) := by
  classical
  simp only [sisoChannel, dotProduct, Matrix.mulVec]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : ∀ g : G.ConnectedComponent,
      restrictToComponent G g hR i * ∑ j : V, Θ i j * restrictToComponent G g hT j =
        if G.connectedComponentMk i = g then hR i * ∑ j : V, Θ i j * hT j else 0 := by
    intro g
    rw [restrictToComponent_apply]
    split_ifs with hig
    · congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [restrictToComponent_apply]
      split_ifs with hjg
      · rfl
      · have hne : G.connectedComponentMk i ≠ G.connectedComponentMk j := by
          rw [hig]; exact fun h => hjg h.symm
        simp [hΘ i j hne]
    · simp
  simp_rw [hrow]
  simp [Finset.sum_ite_eq]

private lemma dotProduct_norm_le_componentNorm [DecidableEq V] (G : SimpleGraph V)
    (g : G.ConnectedComponent) {Θ : Matrix V V ℂ} (hΘ : Θ ∈ Matrix.unitaryGroup V ℂ)
    (hR hT : V → ℂ) :
    ‖restrictToComponent G g hR ⬝ᵥ (Θ *ᵥ restrictToComponent G g hT)‖ ≤
      componentNorm G g hR * componentNorm G g hT := by
  let x : EuclideanSpace ℂ V := WithLp.toLp 2 (star (restrictToComponent G g hR))
  let y : EuclideanSpace ℂ V := WithLp.toLp 2 (Θ *ᵥ restrictToComponent G g hT)
  have hdot : restrictToComponent G g hR ⬝ᵥ (Θ *ᵥ restrictToComponent G g hT) = ⟪x, y⟫_ℂ := by
    simp [x, y, PiLp.inner_apply, dotProduct, mul_comm]
  have hcs : ‖⟪x, y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm x y
  have hx : ‖x‖ = componentNorm G g hR := by
    have hx_norm : ‖x‖ = ‖WithLp.toLp 2 (restrictToComponent G g hR)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [x]
    rw [hx_norm, norm_toLp_restrictToComponent]
  have hy : ‖y‖ = componentNorm G g hT := by
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Θ, hΘ⟩
    have hUy : U (WithLp.toLp 2 (restrictToComponent G g hT)) = y := by
      simp [U, y, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [← hUy, LinearIsometryEquiv.norm_map, norm_toLp_restrictToComponent]
  simpa [hdot, hx, hy] using hcs

/-- For any real symmetric susceptance matrix `B` supported on `G`, the received signal power
is bounded above by `maxReceivedPower PT G hR hT`. -/
theorem receivedPower_le_maxReceivedPower [DecidableEq V] {Z₀ PT : ℝ} (hPT : 0 ≤ PT)
    (G : SimpleGraph V) {B : Matrix V V ℝ} (hSymm : B.IsSymm) (hSupp : SupportedOnGraph G B)
    (hR hT : V → ℂ) :
    receivedPower PT hR (scatteringMatrix Z₀ B) hT ≤ maxReceivedPower PT G hR hT := by
  classical
  rw [receivedPower_def, maxReceivedPower_def]
  have hunit := scatteringMatrix_mem_unitaryGroup Z₀ hSymm
  have hdec : ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j →
      scatteringMatrix Z₀ B i j = 0 :=
    fun _ _ hne => scatteringMatrix_eq_zero_of_connectedComponent_ne hSupp Z₀ hne
  have hnorm : ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ ≤
      ∑ g : G.ConnectedComponent, componentNorm G g hR * componentNorm G g hT := by
    rw [sisoChannel_eq_sum_component hdec]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun g _ =>
      dotProduct_norm_le_componentNorm G g hunit hR hT
  have hsq : ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ ^ 2 ≤
      (∑ g : G.ConnectedComponent, componentNorm G g hR * componentNorm G g hT) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact mul_le_mul_of_nonneg_left hsq hPT

end SISO

/-! ### Achievability on trees and arbitrary graphs -/

section Achievability

private lemma sq_sum_norm_eq_mul_norm_sq {W : Type*} [Fintype W] (z : W → ℂ) :
    Real.sqrt (∑ w : W, ‖z w‖ ^ 2) ^ 2 = ∑ w : W, ‖z w‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma norm_toLp_eq_sqrt_sum {W : Type*} [Fintype W] (z : W → ℂ) :
    ‖WithLp.toLp 2 z‖ = Real.sqrt (∑ w : W, ‖z w‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]

private lemma finite_quadratic_roots {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    {t : ℝ | A * t ^ 2 + B * t + C = 0}.Finite := by
  have hle2 : ∀ t₁ t₂ t₃ : ℝ, t₁ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0} →
      t₂ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0} →
      t₃ ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0} →
      t₁ ≠ t₂ → t₁ ≠ t₃ → t₂ ≠ t₃ → False := fun t₁ t₂ t₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ => by
    simp only [Set.mem_ofPred_eq] at h₁ h₂ h₃
    have e₁₂ := (mul_eq_zero.mp (by linarith : (t₁ - t₂) * (A * (t₁ + t₂) + B) = 0)).resolve_left
      (sub_ne_zero.mpr h₁₂)
    have e₁₃ := (mul_eq_zero.mp (by linarith : (t₁ - t₃) * (A * (t₁ + t₃) + B) = 0)).resolve_left
      (sub_ne_zero.mpr h₁₃)
    have hA := (mul_eq_zero.mp (by linarith : A * (t₂ - t₃) = 0)).resolve_right
      (sub_ne_zero.mpr h₂₃)
    rw [hA, zero_mul, zero_add] at e₁₂
    exact hAB.elim (fun h => h hA) (fun h => h e₁₂)
  by_cases h1 : ∃ a, a ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0}
  · obtain ⟨a, ha⟩ := h1
    by_cases h2 : ∃ b, b ∈ {t : ℝ | A * t ^ 2 + B * t + C = 0} ∧ b ≠ a
    · obtain ⟨b, hb, hba⟩ := h2
      refine ((Set.finite_singleton b).insert a).subset fun c hc => ?_
      by_cases hca : c = a
      · simp [hca]
      · by_cases hcb : c = b
        · simp [hcb]
        · exact False.elim (hle2 a b c ha hb hc hba.symm (Ne.symm hca) (Ne.symm hcb))
    · push Not at h2; exact (Set.finite_singleton a).subset fun c hc => h2 c hc
  · push Not at h1; rw [Set.eq_empty_of_forall_notMem h1]; exact Set.finite_empty

private lemma exists_perturbed_complex_of_ne_zero (z₀ : ℂ) {η : ℝ} (hη : 0 < η)
    (prev : List ℂ) (hprev : ∀ a ∈ prev, a ≠ 0) :
    ∃ z : ℂ, ‖z - z₀‖ ≤ η ∧ z ≠ 0 ∧ ∀ a ∈ prev, (star a * z).im ≠ 0 := by
  let γ : ℝ → ℂ := fun t => z₀ + (η / 2 : ℝ) * ((t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I)
  have hγ_re : ∀ t : ℝ, (γ t).re = z₀.re + (η / 2) * t := fun t => by
    simp [γ, -Complex.ofReal_pow]
  have hγ_im : ∀ t : ℝ, (γ t).im = z₀.im + (η / 2) * t ^ 2 := fun t => by
    simp [γ, -Complex.ofReal_pow]
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h => by
    have hre := congrArg Complex.re h
    rw [hγ_re, hγ_re] at hre
    nlinarith
  have hbad0 : {t : ℝ | γ t = 0}.Finite := Set.Subsingleton.finite fun _ h₁ _ h₂ =>
    hγ_inj (h₁.trans h₂.symm)
  have hbad_prev : ∀ a ∈ prev, {t : ℝ | (star a * γ t).im = 0}.Finite := by
    intro a ha
    have hAB : (η / 2) * a.re ≠ 0 ∨ -((η / 2) * a.im) ≠ 0 := by
      by_contra h
      push Not at h
      have hare : a.re = 0 := by nlinarith [h.1]
      have haim : a.im = 0 := by nlinarith [h.2]
      exact hprev a ha (Complex.ext hare haim)
    have him_eq : ∀ t : ℝ, (star a * γ t).im =
        ((η / 2) * a.re) * t ^ 2 + (-((η / 2) * a.im)) * t + (star a * z₀).im := by
      intro t
      have hs : (star a * γ t).im = a.re * (γ t).im - a.im * (γ t).re := by
        simp [Complex.mul_im]; ring
      have hs0 : (star a * z₀).im = a.re * z₀.im - a.im * z₀.re := by
        simp [Complex.mul_im]; ring
      rw [hs, hs0, hγ_re, hγ_im]
      ring
    simp_rw [him_eq]
    exact finite_quadratic_roots hAB
  let bad : Set ℝ := {t : ℝ | γ t = 0} ∪ ⋃ a ∈ prev, {t : ℝ | (star a * γ t).im = 0}
  have hbad_fin : bad.Finite :=
    hbad0.union ((prev.finite_toSet).biUnion fun a ha => hbad_prev a ha)
  obtain ⟨t, htIcc, ht_not_bad⟩ := ((Set.Icc_infinite zero_lt_one).sdiff hbad_fin).nonempty
  refine ⟨γ t, ?_, fun h0 => ht_not_bad (Set.mem_union_left _ h0),
    fun a ha him => ht_not_bad (Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨a, ha, him⟩))⟩
  have hdiff : γ t - z₀ = ((η / 2 : ℝ) : ℂ) * ((t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I) := by simp [γ]
  rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hη)]
  have hnorm_sq : ‖(t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I‖ ≤ 2 := by
    have hsq : ‖(t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I‖ ^ 2 = t ^ 2 + (t ^ 2) ^ 2 := by
      rw [Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
    have ht0 : 0 ≤ t := htIcc.1
    have ht1 : t ≤ 1 := htIcc.2
    have ht2 : t ^ 2 ≤ 1 := by nlinarith
    nlinarith [norm_nonneg ((t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I)]
  calc (η / 2) * ‖(t : ℂ) + ((t ^ 2 : ℝ) : ℂ) * I‖ ≤ (η / 2) * 2 :=
        mul_le_mul_of_nonneg_left hnorm_sq (half_pos hη).le
    _ = η := by ring

private lemma exists_fin_perturbed_of_ne_zero {n : ℕ} (hn : 0 < n) (u : Fin n → ℂ)
    (hu0 : u ⟨0, hn⟩ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∃ w : Fin k → ℂ,
        (∀ i : Fin k, i.1 = 0 → w i = u ⟨0, hn⟩) ∧
        (∀ i : Fin k, ‖w i - u ⟨i.1, lt_of_lt_of_le i.2 hk⟩‖ ≤ η) ∧
        (∀ i : Fin k, w i ≠ 0) ∧
        (∀ i j : Fin k, i ≠ j → (star (w i) * w j).im ≠ 0)
  | 0, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | 1, hk =>
      ⟨fun _ => u ⟨0, hn⟩, fun _ _ => rfl, fun i => by
          have hi2 := i.2
          have hieq : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n) = ⟨0, hn⟩ :=
            Fin.ext (show i.1 = 0 by omega)
          rw [hieq]; simp [hη.le],
        fun _ => hu0, fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  | k + 2, hk => by
      obtain ⟨w', hw0', hdist', hnz', hind'⟩ :=
        exists_fin_perturbed_of_ne_zero hn u hu0 hη (k + 1) (Nat.le_of_succ_le hk)
      let prev : List ℂ := List.ofFn w'
      have hprev : ∀ a ∈ prev, a ≠ 0 := by
        intro a ha
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact hnz' i
      obtain ⟨z, hzdist, hznz, hzind⟩ :=
        exists_perturbed_complex_of_ne_zero (u ⟨k + 1, hk⟩) hη prev hprev
      let w : Fin (k + 2) → ℂ := fun i => if hi : i.1 < k + 1 then w' ⟨i.1, hi⟩ else z
      refine ⟨w, ?_, ?_, ?_, ?_⟩
      · intro i hi0
        dsimp only [w]
        split_ifs with hilt
        · exact hw0' ⟨i.1, hilt⟩ hi0
        · omega
      · intro i
        dsimp only [w]
        split_ifs with hilt
        · exact hdist' ⟨i.1, hilt⟩
        · have hi2 := i.2
          have hieq : (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n) = ⟨k + 1, hk⟩ :=
            Fin.ext (show i.1 = k + 1 by omega)
          rw [hieq]; exact hzdist
      · intro i
        dsimp only [w]
        split_ifs with hilt
        · exact hnz' ⟨i.1, hilt⟩
        · exact hznz
      · intro i j hij
        dsimp only [w]
        split_ifs with hi hj hj2
        · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
          exact hind' ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.ne_of_val_ne hne)
        · exact hzind _ (List.mem_ofFn.mpr ⟨⟨i.1, hi⟩, rfl⟩)
        · have h1 := hzind _ (List.mem_ofFn.mpr ⟨⟨j.1, hj2⟩, rfl⟩)
          have hswap : (star z * w' ⟨j.1, hj2⟩).im = -(star (w' ⟨j.1, hj2⟩) * z).im := by
            simp [Complex.mul_im]; ring
          rw [hswap]; exact neg_ne_zero.mpr h1
        · have hi2 := i.2; have hj2' := j.2
          exact False.elim (hij (Fin.ext (by omega)))

private lemma exists_perturbed_vector_of_ne_zero {W : Type*} [Finite W]
    (u : W → ℂ) {r : W} (hur : u r ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ u' : W → ℂ, u' r = u r ∧ (∀ w, ‖u' w - u w‖ ≤ η) ∧ (∀ w, u' w ≠ 0) ∧
      (∀ x y, x ≠ y → (star (u' x) * u' y).im ≠ 0) := by
  have := Fintype.ofFinite W
  classical
  let n := Fintype.card W
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨r⟩
  let e₀ : W ≃ Fin n := Fintype.equivFin W
  let e : W ≃ Fin n := e₀.trans (Equiv.swap (e₀ r) ⟨0, hn⟩)
  have her : e r = ⟨0, hn⟩ := by simp [e]
  have hu0 : (u ∘ e.symm) ⟨0, hn⟩ ≠ 0 := by
    rw [Function.comp_apply, ← her, Equiv.symm_apply_apply]; exact hur
  obtain ⟨w, hw0, hdist, hnz, hind⟩ :=
    exists_fin_perturbed_of_ne_zero hn (u ∘ e.symm) hu0 hη n le_rfl
  refine ⟨fun x => w (e x), ?_, fun x => by simpa [Function.comp_apply] using hdist (e x),
    fun x => hnz (e x), fun x y hxy => hind (e x) (e y) (e.injective.ne hxy)⟩
  dsimp only
  rw [hw0 (e r) (by simp [her])]
  simp [← her]

private lemma sum_subtype_compl_singleton_add {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (ℓ : α) (f : α → M) :
    (∑ w : α, f w) = f ℓ + ∑ w : ↥({ℓ}ᶜ : Set α), f w.1 := by
  classical
  have h := (Fintype.sum_equiv (Equiv.Set.sumCompl ({ℓ} : Set α))
    (fun s => Sum.elim (fun x : ↥({ℓ} : Set α) => f x.1) (fun y : ↥({ℓ}ᶜ : Set α) => f y.1) s)
    f (fun s => by rcases s with x | y <;> rfl)).symm
  rw [h, Fintype.sum_sum_type]
  congr 1
  have hu : Unique ↥({ℓ} : Set α) := ⟨⟨⟨ℓ, rfl⟩⟩, fun x => Subtype.ext x.2⟩
  rw [Fintype.sum_unique]
  exact congrArg f (default : ↥({ℓ} : Set α)).2

private lemma exists_symm_supportedOnGraph_mulVec_eq_of_isTree :
    ∀ (n : ℕ) {W : Type*} [Fintype W] (T : SimpleGraph W),
      Fintype.card W = n + 1 → T.IsTree → ∀ (u v : W → ℂ),
        (∀ w, u w ≠ 0) →
        (∀ x y, x ≠ y → (star (u x) * u y).im ≠ 0) →
        (star u ⬝ᵥ v).im = 0 →
        ∃ B : Matrix W W ℝ, B.IsSymm ∧ SupportedOnGraph T B ∧ B.map Complex.ofReal *ᵥ u = v
  | 0, W, _, T, hcard, hT, u, v, hu0, _, him0 => by
      classical
      obtain ⟨w₀⟩ := hT.connected.nonempty
      have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let r : ℝ := (star (u w₀) * v w₀).re / ‖u w₀‖ ^ 2
      let B : Matrix W W ℝ := Matrix.of fun _ _ => r
      refine ⟨B, Matrix.IsSymm.ext fun _ _ => rfl,
        fun i j hij _ => False.elim (hij (Subsingleton.elim i j)), ?_⟩
      ext w
      rw [Subsingleton.elim w w₀]
      have hsum : (B.map Complex.ofReal *ᵥ u) w₀ = (r : ℂ) * u w₀ := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, B, Matrix.of_apply]
        rw [Finset.sum_eq_single w₀]
        · intro j _ hj; exact False.elim (hj (Subsingleton.elim j w₀))
        · intro h; exact False.elim (h (Finset.mem_univ w₀))
      have him_w₀ : (star (u w₀) * v w₀).im = 0 := by
        rw [dotProduct, Finset.sum_eq_single w₀] at him0
        · exact him0
        · intro j _ hj; exact False.elim (hj (Subsingleton.elim j w₀))
        · intro h; exact False.elim (h (Finset.mem_univ w₀))
      have hprod_real : star (u w₀) * v w₀ = ((star (u w₀) * v w₀).re : ℂ) :=
        Complex.ext rfl (by rw [Complex.ofReal_im]; exact him_w₀)
      have hnorm_sq : u w₀ * star (u w₀) = ((‖u w₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnorm_ne : (‖u w₀‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hu0 w₀))
      rw [hsum]
      apply mul_left_cancel₀ (star_ne_zero.mpr (hu0 w₀))
      calc star (u w₀) * ((r : ℂ) * u w₀) = (r : ℂ) * (u w₀ * star (u w₀)) := by ring
        _ = ((star (u w₀) * v w₀).re : ℂ) / ((‖u w₀‖ ^ 2 : ℝ) : ℂ) *
              ((‖u w₀‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm_sq]; simp [r]
        _ = ((star (u w₀) * v w₀).re : ℂ) := div_mul_cancel₀ _ (by exact_mod_cast hnorm_ne)
        _ = star (u w₀) * v w₀ := hprod_real.symm
  | n + 1, W, _, T, hcard, hT, u, v, hu0, hind, him0 => by
      classical
      have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hp_adj, hp_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
      have hp_ne : p ≠ ℓ := hp_adj.ne'
      let D : ℝ := (u ℓ).re * (u p).im - (u ℓ).im * (u p).re
      have hD_ne : D ≠ 0 := by
        have him := hind ℓ p hp_ne.symm
        simpa [D, Complex.mul_im, Complex.conj_re, Complex.conj_im, sub_eq_add_neg] using him
      let a : ℝ := ((v ℓ).re * (u p).im - (v ℓ).im * (u p).re) / D
      let b : ℝ := ((u ℓ).re * (v ℓ).im - (u ℓ).im * (v ℓ).re) / D
      have hrow_l : (a : ℂ) * u ℓ + (b : ℂ) * u p = v ℓ := by
        apply Complex.ext
        · simp only [a, b, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          field_simp [hD_ne]; simp only [D]; ring
        · simp only [a, b, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, add_zero]
          field_simp [hD_ne]; simp only [D]; ring
      let W' := ↥({ℓ}ᶜ : Set W)
      let T' : SimpleGraph W' := T.induce ({ℓ}ᶜ : Set W)
      have hcard' : Fintype.card W' = n + 1 := by
        have hW' : W' ≃ {w : W // ¬ w = ℓ} := Equiv.refl _
        rw [Fintype.card_congr hW', Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        omega
      have hT' : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg, hT.isAcyclic.induce _⟩
      let u' : W' → ℂ := fun w => u w.1
      let v' : W' → ℂ := fun w => if w.1 = p then v p - (b : ℂ) * u ℓ else v w.1
      have him0' : (star u' ⬝ᵥ v').im = 0 := by
        let p' : W' := ⟨p, hp_ne⟩
        have hsum_v' : star u' ⬝ᵥ v' =
            (∑ w : W', star (u w.1) * v w.1) - (b : ℂ) * (star (u p) * u ℓ) := by
          simp only [dotProduct, Pi.star_apply, u', v']
          have hterm : ∀ w : W', star (u w.1) * (if w.1 = p then v p - (b : ℂ) * u ℓ else v w.1) =
              star (u w.1) * v w.1 - (if w = p' then (b : ℂ) * (star (u p) * u ℓ) else 0) := by
            intro w
            by_cases hwp : w.1 = p
            · have hwp' : w = p' := Subtype.ext hwp
              simp only [hwp', p', ite_true]
              ring
            · have hwp' : w ≠ p' := fun h => hwp (congrArg Subtype.val h)
              simp only [hwp, ite_false, hwp', sub_zero]
          have hsum_p' : (∑ w : W', if w = p' then (b : ℂ) * (star (u p) * u ℓ) else 0) =
              (b : ℂ) * (star (u p) * u ℓ) := by
            rw [Finset.sum_eq_single p' (fun w _ hw => by simp [hw])
              (fun h => absurd (Finset.mem_univ p') h)]
            simp
          simp_rw [hterm, Finset.sum_sub_distrib, hsum_p']
        have hsum_full : star u ⬝ᵥ v =
            star (u ℓ) * v ℓ + ∑ w : W', star (u w.1) * v w.1 :=
          sum_subtype_compl_singleton_add ℓ (fun w => star (u w) * v w)
        have hsplit : star u' ⬝ᵥ v' =
            star u ⬝ᵥ v - star (u ℓ) * v ℓ - (b : ℂ) * (star (u p) * u ℓ) := by
          rw [hsum_v', hsum_full]; ring
        have hl_term : star (u ℓ) * v ℓ =
            (a : ℂ) * (star (u ℓ) * u ℓ) + (b : ℂ) * (star (u ℓ) * u p) := by
          rw [← hrow_l]; ring
        have him_diag : (star (u ℓ) * u ℓ).im = 0 := by simp [Complex.mul_im]; ring
        have him_cross : (star (u ℓ) * u p + star (u p) * u ℓ).im = 0 := by
          simp [Complex.mul_im]; ring
        have hdiag_im : ((a : ℂ) * (star (u ℓ) * u ℓ)).im = 0 := by
          rw [Complex.mul_im, Complex.ofReal_im, him_diag]; ring
        have hcross_im : ((b : ℂ) * (star (u ℓ) * u p + star (u p) * u ℓ)).im = 0 := by
          rw [Complex.mul_im, Complex.ofReal_im, him_cross]; ring
        calc (star u' ⬝ᵥ v').im
            = (star u ⬝ᵥ v).im - (star (u ℓ) * v ℓ + (b : ℂ) * (star (u p) * u ℓ)).im := by
                rw [hsplit, sub_sub, Complex.sub_im]
          _ = -(((a : ℂ) * (star (u ℓ) * u ℓ)).im +
                ((b : ℂ) * (star (u ℓ) * u p + star (u p) * u ℓ)).im) := by
                rw [him0, hl_term, zero_sub, ← Complex.add_im]
                congr 2; ring
          _ = 0 := by rw [hdiag_im, hcross_im, add_zero, neg_zero]
      obtain ⟨B', hB'symm, hB'supp, hB'mul⟩ :=
        exists_symm_supportedOnGraph_mulVec_eq_of_isTree n T' hcard' hT' u' v'
          (fun w => hu0 w.1) (fun x y hxy => hind x.1 y.1 (Subtype.coe_ne_coe.mpr hxy)) him0'
      let B : Matrix W W ℝ := Matrix.of fun i j =>
        if hi : i = ℓ then
          if j = ℓ then a else if j = p then b else 0
        else if hj : j = ℓ then
          if i = p then b else 0
        else B' ⟨i, hi⟩ ⟨j, hj⟩
      refine ⟨B, ?_, ?_, ?_⟩
      · exact Matrix.IsSymm.ext fun i j => by
          by_cases hi : i = ℓ <;> by_cases hj : j = ℓ
          · simp [B, hi, hj]
          · simp [B, hi, hj]
          · simp [B, hi, hj]
          · calc B j i = B' ⟨j, hj⟩ ⟨i, hi⟩ := by simp [B, hi, hj]
              _ = B' ⟨i, hi⟩ ⟨j, hj⟩ := hB'symm.apply ⟨i, hi⟩ ⟨j, hj⟩
              _ = B i j := by simp [B, hi, hj]
      · intro i j hij hnadj
        simp only [B, Matrix.of_apply]
        split_ifs with hi hjℓ hjp hj' hip
        · exact False.elim (hij (hi.trans hjℓ.symm))
        · exact False.elim (hnadj (hi ▸ hjp ▸ hp_adj))
        · rfl
        · exact False.elim (hnadj (hj' ▸ hip ▸ hp_adj.symm))
        · rfl
        · refine hB'supp ⟨i, hi⟩ ⟨j, hj'⟩ (fun h => hij (congrArg Subtype.val h)) ?_
          simpa [T'] using hnadj
      · ext w
        have hsum_w : (B.map Complex.ofReal *ᵥ u) w =
            (B w ℓ : ℂ) * u ℓ + ∑ j : W', (B w j.1 : ℂ) * u j.1 := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
          exact sum_subtype_compl_singleton_add ℓ (fun j => (B w j : ℂ) * u j)
        rw [hsum_w]
        by_cases hw : w = ℓ
        · rcases hw with rfl
          have hBsum : ∑ j : W', (B w j.1 : ℂ) * u j.1 = (b : ℂ) * u p := by
            let p' : W' := ⟨p, hp_ne⟩
            rw [Finset.sum_eq_single p']
            · simp [B, p', hp_ne]
            · intro j _ hjp'
              have hjne : j.1 ≠ w := j.2
              have hjp : j.1 ≠ p := fun h => hjp' (Subtype.ext h)
              simp [B, hjne, hjp]
            · intro hp_mem
              exact False.elim (hp_mem (Finset.mem_univ p'))
          rw [show B w w = a by simp [B], hBsum, hrow_l]
        · have hBwsum : ∑ j : W', (B w j.1 : ℂ) * u j.1 =
              (B'.map Complex.ofReal *ᵥ u') ⟨w, hw⟩ := by
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, u']
            refine Finset.sum_congr rfl fun j _ => ?_
            rcases j with ⟨j, hjℓ⟩
            have hjne : j ≠ ℓ := hjℓ
            simp [B, hw, hjne]
          rw [show B w ℓ = if w = p then b else 0 by simp [B, hw], hBwsum, hB'mul]
          simp only [v']
          split_ifs with hwp
          · subst hwp; ring
          · simp

private lemma im_dotProduct_star_eq_zero_of_norm_eq {W : Type*} [Fintype W] (Z₀ : ℝ)
    {hTc y : W → ℂ} (hnorm : ∑ w : W, ‖y w‖ ^ 2 = ∑ w : W, ‖hTc w‖ ^ 2) :
    (star (hTc + y) ⬝ᵥ ((-Z₀⁻¹ * I) • (hTc - y))).im = 0 := by
  have hsq : ∀ z : W → ℂ, star z ⬝ᵥ z = ((∑ w : W, ‖z w‖ ^ 2 : ℝ) : ℂ) := fun z => by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  have hdot : star (hTc + y) ⬝ᵥ (hTc - y) = star y ⬝ᵥ hTc - star hTc ⬝ᵥ y := by
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.star_apply, star_add, mul_sub, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hyy : ∑ w : W, star (y w) * y w = ∑ w : W, star (hTc w) * hTc w := by
      simpa [dotProduct] using (hsq y).trans (congrArg Complex.ofReal hnorm) |>.trans (hsq hTc).symm
    rw [hyy]; ring
  have hre : (star y ⬝ᵥ hTc - star hTc ⬝ᵥ y).re = 0 := by
    have hconj : star (star hTc ⬝ᵥ y) = star y ⬝ᵥ hTc := by simp [dotProduct, mul_comm]
    rw [← hconj]; simp
  rw [dotProduct_smul, smul_eq_mul, hdot, Complex.mul_im]; simp [hre]

private lemma norm_toLp_le_card_mul_of_forall_le {W : Type*} [Fintype W] {z : W → ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hz : ∀ w, ‖z w‖ ≤ M) :
    ‖WithLp.toLp 2 z‖ ≤ (Fintype.card W : ℝ) * M := by
  rw [norm_toLp_eq_sqrt_sum]
  have hcard : (Fintype.card W : ℝ) ≤ (Fintype.card W : ℝ) ^ 2 := by
    exact_mod_cast (Nat.le_self_pow two_ne_zero (Fintype.card W))
  have hsum : ∑ w : W, ‖z w‖ ^ 2 ≤ ((Fintype.card W : ℝ) * M) ^ 2 :=
    calc ∑ w : W, ‖z w‖ ^ 2 ≤ ∑ _ : W, M ^ 2 :=
          Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (norm_nonneg _) (hz w) 2
      _ = (Fintype.card W : ℝ) * M ^ 2 := by simp
      _ ≤ (Fintype.card W : ℝ) ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
      _ = ((Fintype.card W : ℝ) * M) ^ 2 := by ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) hM))

private lemma exists_symm_supportedOnGraph_near_of_isTree {W : Type*} [Fintype W] [DecidableEq W]
    {Z₀ : ℝ} (hZ₀ : 0 < Z₀) {T : SimpleGraph W} (hT : T.IsTree) (hRc hTc : W → ℂ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : Matrix W W ℝ, B.IsSymm ∧ SupportedOnGraph T B ∧
      ‖hRc ⬝ᵥ (scatteringMatrix Z₀ B *ᵥ hTc) -
        ((Real.sqrt (∑ w, ‖hRc w‖ ^ 2) * Real.sqrt (∑ w, ‖hTc w‖ ^ 2) : ℝ) : ℂ)‖ < δ := by
  classical
  by_cases hzero : hRc = 0 ∨ hTc = 0
  · refine ⟨0, Matrix.isSymm_zero, SupportedOnGraph.zero T, ?_⟩
    rcases hzero with rfl | rfl <;> simpa using hδ
  push Not at hzero
  let α : ℝ := Real.sqrt (∑ w : W, ‖hRc w‖ ^ 2)
  let β : ℝ := Real.sqrt (∑ w : W, ‖hTc w‖ ^ 2)
  have hα_pos : 0 < α := by
    change 0 < Real.sqrt (∑ w : W, ‖hRc w‖ ^ 2)
    rw [← norm_toLp_eq_sqrt_sum]
    exact norm_pos_iff.mpr fun h => hzero.1 (funext fun w => congrFun (congrArg WithLp.ofLp h) w)
  have hβ_pos : 0 < β := by
    change 0 < Real.sqrt (∑ w : W, ‖hTc w‖ ^ 2)
    rw [← norm_toLp_eq_sqrt_sum]
    exact norm_pos_iff.mpr fun h => hzero.2 (funext fun w => congrFun (congrArg WithLp.ofLp h) w)
  let s : ℝ := β / α
  have hs_pos : 0 < s := div_pos hβ_pos hα_pos
  let y : W → ℂ := (s : ℂ) • star hRc
  have hy_norm : ∑ w : W, ‖y w‖ ^ 2 = ∑ w : W, ‖hTc w‖ ^ 2 := by
    have hs_eq : s ^ 2 * ∑ w : W, ‖hRc w‖ ^ 2 = ∑ w : W, ‖hTc w‖ ^ 2 := by
      rw [← sq_sum_norm_eq_mul_norm_sq hRc, ← sq_sum_norm_eq_mul_norm_sq hTc]
      change (β / α) ^ 2 * α ^ 2 = β ^ 2; field_simp [hα_pos.ne']
    calc ∑ w : W, ‖y w‖ ^ 2 = ∑ w : W, s ^ 2 * ‖hRc w‖ ^ 2 :=
          Finset.sum_congr rfl fun w _ => by
            simp [y, Complex.norm_real, abs_of_pos hs_pos, mul_pow]
      _ = s ^ 2 * ∑ w : W, ‖hRc w‖ ^ 2 := by rw [← Finset.mul_sum]
      _ = ∑ w : W, ‖hTc w‖ ^ 2 := hs_eq
  have hRy : hRc ⬝ᵥ y = ((α * β : ℝ) : ℂ) := by
    calc hRc ⬝ᵥ y = (s : ℂ) * ∑ w : W, hRc w * star (hRc w) := by
          simp only [y, dotProduct, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.mul_sum]
          congr 1; ext w; ring
      _ = (s : ℂ) * ((∑ w : W, ‖hRc w‖ ^ 2 : ℝ) : ℂ) := by
          congr 1; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((s * α ^ 2 : ℝ) : ℂ) := by
          rw [← sq_sum_norm_eq_mul_norm_sq hRc]; push_cast; rfl
      _ = ((α * β : ℝ) : ℂ) := by
          congr 1; change (β / α) * α ^ 2 = α * β; field_simp [hα_pos.ne']
  let u : W → ℂ := hTc + y
  by_cases hu : u = 0
  · have hdot_eq : hRc ⬝ᵥ hTc = -((α * β : ℝ) : ℂ) := by
      rw [eq_neg_of_add_eq_zero_left hu, dotProduct_neg, hRy]
    have htend : Filter.Tendsto
        (fun t : ℝ => Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I))
        Filter.atTop (nhds (-1)) := by
      have harctan : Filter.Tendsto (fun t : ℝ => Real.arctan (-(Z₀ * t)))
          Filter.atTop (nhds (-(Real.pi / 2))) :=
        (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (Filter.tendsto_neg_atTop_atBot.comp
            (Filter.Tendsto.const_mul_atTop hZ₀ Filter.tendsto_id))
      have hmul := (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (harctan.const_mul 2)).mul (tendsto_const_nhds (x := I))
      have hexp : Complex.exp (↑(2 * -(Real.pi / 2)) * I) = -1 := by
        rw [show (2 * -(Real.pi / 2) : ℝ) = -Real.pi by ring, Complex.ofReal_neg, neg_mul,
          Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      exact hexp ▸ Complex.continuous_exp.continuousAt.tendsto.comp hmul
    have hz : Filter.Tendsto
        (fun t : ℝ => (Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I) + 1) * ((α * β : ℝ) : ℂ))
        Filter.atTop (nhds (((-1 : ℂ) + 1) * ((α * β : ℝ) : ℂ))) :=
      (htend.add tendsto_const_nhds).mul tendsto_const_nhds
    have hz0 : Filter.Tendsto
        (fun t : ℝ => ‖(Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I) + 1) *
          ((α * β : ℝ) : ℂ)‖) Filter.atTop (nhds 0) := by simpa using hz.norm
    obtain ⟨t, ht⟩ := (hz0.eventually (gt_mem_nhds hδ)).exists
    refine ⟨Matrix.diagonal fun _ => t, Matrix.isSymm_diagonal _, SupportedOnGraph.diagonal T _, ?_⟩
    have hmul : scatteringMatrix Z₀ (Matrix.diagonal fun _ => t) *ᵥ hTc =
        Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I) • hTc := by
      ext w; rw [scatteringMatrix_diagonal, Matrix.mulVec_diagonal]; simp [smul_eq_mul]
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot_eq,
      show Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I) * -((α * β : ℝ) : ℂ) -
        ((α * β : ℝ) : ℂ) = -((Complex.exp (↑(2 * Real.arctan (-(Z₀ * t))) * I) + 1) *
          ((α * β : ℝ) : ℂ)) by ring, norm_neg]
    exact ht
  · obtain ⟨r, hur⟩ : ∃ r : W, u r ≠ 0 := by
      by_contra h; push Not at h; exact hu (funext h)
    let v : W → ℂ := (-Z₀⁻¹ * I) • (hTc - y)
    have him_uv : (star u ⬝ᵥ v).im = 0 := im_dotProduct_star_eq_zero_of_norm_eq Z₀ hy_norm
    let Vsum : ℝ := ∑ w : W, ‖v w‖
    let K : ℝ := 1 + Z₀ * Vsum / ‖u r‖
    have hK_pos : 0 < K := by
      have h1 : 0 ≤ Z₀ * Vsum / ‖u r‖ :=
        div_nonneg (mul_nonneg hZ₀.le (Finset.sum_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _)
      linarith
    let η : ℝ := δ / (2 * (α + 1) * ((Fintype.card W : ℝ) + 1) * K)
    have hη_pos : 0 < η := div_pos hδ
      (mul_pos (mul_pos (mul_pos zero_lt_two (by linarith [hα_pos])) (by positivity)) hK_pos)
    obtain ⟨u', hu'r, hu'dist, hu'nz, hu'ind⟩ := exists_perturbed_vector_of_ne_zero u hur hη_pos
    let c : ℝ := -(star u' ⬝ᵥ v).im / ‖u' r‖ ^ 2
    let v' : W → ℂ := fun w => if w = r then v r + ((c : ℂ) * I) * u' r else v w
    have him_uv' : (star u' ⬝ᵥ v').im = 0 := by
      have hdot : star u' ⬝ᵥ v' = star u' ⬝ᵥ v + ((c * ‖u' r‖ ^ 2 : ℝ) : ℂ) * I := by
        simp only [dotProduct, v', Pi.star_apply]
        have hterm : ∀ w : W,
            star (u' w) * (if w = r then v r + ((c : ℂ) * I) * u' r else v w) =
              star (u' w) * v w +
                (if w = r then ((c * ‖u' r‖ ^ 2 : ℝ) : ℂ) * I else 0) := fun w => by
          split_ifs with hwr
          · subst hwr
            have hnorm_r : star (u' w) * u' w = ((‖u' w‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            calc star (u' w) * (v w + ((c : ℂ) * I) * u' w) =
                  star (u' w) * v w + ((c : ℂ) * I) * (star (u' w) * u' w) := by ring
              _ = star (u' w) * v w + ((c * ‖u' w‖ ^ 2 : ℝ) : ℂ) * I := by
                  rw [hnorm_r]; push_cast; ring
          · simp
        simp_rw [hterm, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']
      rw [hdot, Complex.add_im]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, zero_mul, add_zero]
      have hurn : ‖u' r‖ ≠ 0 := norm_ne_zero_iff.mpr (hu'nz r)
      simp only [c]; field_simp [hurn]; ring
    have hc_bound : |c| ≤ η * Vsum / ‖u r‖ ^ 2 := by
      have hdiff_im : |(star u' ⬝ᵥ v).im| ≤ η * Vsum := by
        have him_sub : (star u' ⬝ᵥ v).im = (star (u' - u) ⬝ᵥ v).im := by
          have hsub : star u' ⬝ᵥ v - star u ⬝ᵥ v = star (u' - u) ⬝ᵥ v := by
            simp [dotProduct, sub_mul, Finset.sum_sub_distrib]
          rw [← sub_zero (star u' ⬝ᵥ v).im, ← him_uv, ← Complex.sub_im, hsub]
        rw [him_sub]
        calc |(star (u' - u) ⬝ᵥ v).im| ≤ ‖star (u' - u) ⬝ᵥ v‖ := Complex.abs_im_le_norm _
          _ ≤ ∑ w : W, ‖star (u' w - u w) * v w‖ := norm_sum_le _ _
          _ ≤ ∑ w : W, η * ‖v w‖ := Finset.sum_le_sum fun w _ => by
              rw [norm_mul, norm_star]; exact mul_le_mul_of_nonneg_right (hu'dist w) (norm_nonneg _)
          _ = η * Vsum := by rw [← Finset.mul_sum]
      rw [show c = -(star u' ⬝ᵥ v).im / ‖u r‖ ^ 2 by simp [c, hu'r], abs_div, abs_neg,
        abs_of_nonneg (sq_nonneg ‖u r‖)]
      exact div_le_div_of_nonneg_right hdiff_im (sq_nonneg _)
    have hv'_bound : ∀ w, ‖v' w - v w‖ ≤ η * Vsum / ‖u r‖ := fun w => by
      by_cases hwr : w = r
      · subst hwr
        have hur_pos : 0 < ‖u w‖ := norm_pos_iff.mpr hur
        calc ‖v' w - v w‖ = |c| * ‖u w‖ := by
              simp [v', Complex.norm_real, hu'r, Real.norm_eq_abs]
          _ ≤ (η * Vsum / ‖u w‖ ^ 2) * ‖u w‖ := mul_le_mul_of_nonneg_right hc_bound (norm_nonneg _)
          _ = η * Vsum / ‖u w‖ := by field_simp [hur_pos.ne']
      · simp only [v', hwr, ite_false, sub_self, norm_zero]
        exact div_nonneg (mul_nonneg hη_pos.le (Finset.sum_nonneg fun _ _ => norm_nonneg _))
          (norm_nonneg _)
    have hcard_pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
    obtain ⟨B, hBsymm, hBsupp, hBmul⟩ :=
      exists_symm_supportedOnGraph_mulVec_eq_of_isTree (Fintype.card W - 1) T
        (by omega) hT u' v' hu'nz hu'ind him_uv'
    refine ⟨B, hBsymm, hBsupp, ?_⟩
    let hTc' : W → ℂ := (2 : ℂ)⁻¹ • (u' + (I * (Z₀ : ℂ)) • v')
    let y' : W → ℂ := (2 : ℂ)⁻¹ • (u' - (I * (Z₀ : ℂ)) • v')
    have h_cayley_eq : scatteringMatrix Z₀ B *ᵥ hTc' = y' := by
      have hTc'_add_y' : hTc' + y' = u' := by ext w; simp [hTc', y']; ring
      have hTc'_sub_y' : hTc' - y' = (I * (Z₀ : ℂ)) • v' := by ext w; simp [hTc', y']; ring
      have hmul_rel : (1 - I • (Z₀ • B.map Complex.ofReal)) *ᵥ hTc' =
          (1 + I • (Z₀ • B.map Complex.ofReal)) *ᵥ y' := by
        have hI_Z₀ : (I • (Z₀ • B.map Complex.ofReal)) *ᵥ (hTc' + y') = hTc' - y' := by
          rw [hTc'_add_y', hTc'_sub_y']
          ext w
          simp only [Matrix.smul_mulVec, Pi.smul_apply, hBmul, Complex.real_smul, smul_eq_mul]
          ring
        ext w
        have hw := congrFun hI_Z₀ w
        rw [Matrix.mulVec_add] at hw
        simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Pi.sub_apply,
          Pi.add_apply] at hw ⊢
        linear_combination -hw
      have hdet := isUnit_det_one_add_I_smul_scattering Z₀ hBsymm
      calc scatteringMatrix Z₀ B *ᵥ hTc'
          = (1 + I • (Z₀ • B.map Complex.ofReal))⁻¹ *ᵥ
              ((1 - I • (Z₀ • B.map Complex.ofReal)) *ᵥ hTc') := by
                rw [scatteringMatrix_eq_inv_mul, Matrix.mulVec_mulVec]
        _ = (1 + I • (Z₀ • B.map Complex.ofReal))⁻¹ *ᵥ
              ((1 + I • (Z₀ • B.map Complex.ofReal)) *ᵥ y') := by rw [hmul_rel]
        _ = y' := by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hZ₀_ne : (Z₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ₀.ne'
    have hI_Z₀_v : ∀ w, (I * (Z₀ : ℂ)) * v w = hTc w - y w := fun w => by
      simp only [v, Pi.smul_apply, smul_eq_mul, Complex.ofReal_inv]
      calc (I * (Z₀ : ℂ)) * ((-((Z₀ : ℂ))⁻¹ * I) * (hTc w - y w))
          = (Z₀ : ℂ) * ((Z₀ : ℂ))⁻¹ * (-I * I) * (hTc w - y w) := by ring
        _ = hTc w - y w := by rw [mul_inv_cancel₀ hZ₀_ne, neg_mul, Complex.I_mul_I, neg_neg]; ring
    have hTc_eq : hTc = (2 : ℂ)⁻¹ • (u + (I * (Z₀ : ℂ)) • v) := by
      ext w; simp only [u, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hI_Z₀_v w]; ring
    have hy_eq : y = (2 : ℂ)⁻¹ • (u - (I * (Z₀ : ℂ)) • v) := by
      ext w; simp only [u, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, hI_Z₀_v w]; ring
    let M : ℝ := K * η / 2
    have hM_nonneg : 0 ≤ M := by positivity
    have hpt_bound : ∀ (s₂ : ℂ) (a₁ a₂ b₁ b₂ : W → ℂ),
        (∀ w, ‖a₁ w - a₂ w‖ ≤ η) → (∀ w, ‖b₁ w - b₂ w‖ ≤ η * Vsum / ‖u r‖) → ‖s₂‖ = 1 →
        ∀ w, ‖(2 : ℂ)⁻¹ * ((a₁ w - a₂ w) + s₂ * (I * (Z₀ : ℂ)) * (b₁ w - b₂ w))‖ ≤ M := by
      intro s₂ a₁ a₂ b₁ b₂ ha hb hs₂ w
      rw [norm_mul, norm_inv, show ‖(2 : ℂ)‖ = 2 by simp]
      calc 2⁻¹ * ‖(a₁ w - a₂ w) + s₂ * (I * (Z₀ : ℂ)) * (b₁ w - b₂ w)‖
          ≤ 2⁻¹ * (‖a₁ w - a₂ w‖ + ‖s₂ * (I * (Z₀ : ℂ)) * (b₁ w - b₂ w)‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
        _ ≤ 2⁻¹ * (η + Z₀ * (η * Vsum / ‖u r‖)) := by
            gcongr
            · exact ha w
            · rw [norm_mul, norm_mul, hs₂, one_mul, norm_mul, Complex.norm_I, one_mul,
                Complex.norm_real, Real.norm_eq_abs, abs_of_pos hZ₀]
              exact mul_le_mul_of_nonneg_left (hb w) hZ₀.le
        _ = M := by simp only [M, K]; ring
    have hTc_diff_pt : ∀ w, ‖hTc w - hTc' w‖ ≤ M := fun w => by
      rw [show hTc w - hTc' w = (2 : ℂ)⁻¹ * ((u w - u' w) + 1 * (I * (Z₀ : ℂ)) * (v w - v' w)) by
        rw [hTc_eq]; simp only [hTc', Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring]
      exact hpt_bound 1 u u' v v' (fun x => by rw [norm_sub_rev]; exact hu'dist x)
        (fun x => by rw [norm_sub_rev]; exact hv'_bound x) (by simp) w
    have hy_diff_pt : ∀ w, ‖y' w - y w‖ ≤ M := fun w => by
      rw [show y' w - y w = (2 : ℂ)⁻¹ * ((u' w - u w) + (-1) * (I * (Z₀ : ℂ)) * (v' w - v w)) by
        rw [hy_eq]; simp only [y', Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring]
      exact hpt_bound (-1) u' u v' v hu'dist hv'_bound (by simp) w
    have hdot_le : ∀ z : W → ℂ, ‖hRc ⬝ᵥ z‖ ≤ α * ‖WithLp.toLp 2 z‖ := fun z => by
      let x₀ : EuclideanSpace ℂ W := WithLp.toLp 2 (star hRc)
      have hdot : hRc ⬝ᵥ z = ⟪x₀, WithLp.toLp 2 z⟫_ℂ := by
        simp [x₀, PiLp.inner_apply, dotProduct, mul_comm]
      have hx₀ : ‖x₀‖ = α := by
        rw [← sq_eq_sq₀ (norm_nonneg _) hα_pos.le, PiLp.norm_sq_eq_of_L2]
        simp [x₀, α, sq_sum_norm_eq_mul_norm_sq]
      rw [hdot, ← hx₀]; exact norm_inner_le_norm x₀ (WithLp.toLp 2 z)
    let U := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨scatteringMatrix Z₀ B, scatteringMatrix_mem_unitaryGroup Z₀ hBsymm⟩
    have hU_norm : ‖WithLp.toLp 2 (scatteringMatrix Z₀ B *ᵥ (hTc - hTc'))‖ =
        ‖WithLp.toLp 2 (hTc - hTc')‖ := by
      have hU_eq : U (WithLp.toLp 2 (hTc - hTc')) =
          WithLp.toLp 2 (scatteringMatrix Z₀ B *ᵥ (hTc - hTc')) := by
        simp [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
      rw [← hU_eq, LinearIsometryEquiv.norm_map]
    have hsplit_dot : hRc ⬝ᵥ (scatteringMatrix Z₀ B *ᵥ hTc) - ((α * β : ℝ) : ℂ) =
        hRc ⬝ᵥ (scatteringMatrix Z₀ B *ᵥ (hTc - hTc')) + hRc ⬝ᵥ (y' - y) := by
      rw [← hRy, ← h_cayley_eq]; simp only [Matrix.mulVec_sub, dotProduct_sub]; ring
    rw [hsplit_dot]
    calc ‖hRc ⬝ᵥ (scatteringMatrix Z₀ B *ᵥ (hTc - hTc')) + hRc ⬝ᵥ (y' - y)‖
        ≤ ‖hRc ⬝ᵥ (scatteringMatrix Z₀ B *ᵥ (hTc - hTc'))‖ + ‖hRc ⬝ᵥ (y' - y)‖ := norm_add_le _ _
      _ ≤ α * ‖WithLp.toLp 2 (hTc - hTc')‖ + α * ‖WithLp.toLp 2 (y' - y)‖ :=
          add_le_add (by rw [← hU_norm]; exact hdot_le _) (hdot_le _)
      _ ≤ α * ((Fintype.card W : ℝ) * M) + α * ((Fintype.card W : ℝ) * M) := by
          gcongr
          · exact norm_toLp_le_card_mul_of_forall_le hM_nonneg hTc_diff_pt
          · exact norm_toLp_le_card_mul_of_forall_le hM_nonneg hy_diff_pt
      _ = α * (Fintype.card W : ℝ) * K * η := by simp only [M]; ring
      _ < (α + 1) * ((Fintype.card W : ℝ) + 1) * K * η := by
          have h1 : α * (Fintype.card W : ℝ) < (α + 1) * ((Fintype.card W : ℝ) + 1) := by
            nlinarith [hα_pos, show (0 : ℝ) ≤ Fintype.card W by positivity]
          have h2 : 0 < K * η := mul_pos hK_pos hη_pos
          nlinarith
      _ = δ / 2 := by
          simp only [η]
          have hdenom : (2 * (α + 1) * ((Fintype.card W : ℝ) + 1) * K) ≠ 0 := by positivity
          field_simp [hdenom]
      _ < δ := half_lt_self hδ

private lemma sum_subtype_component_eq {V M : Type*} [Fintype V] [AddCommMonoid M]
    (G : SimpleGraph V) (g : G.ConnectedComponent) [inst : Fintype g] (f : g → M) :
    (∑ v : g, f v) = ∑ v : V,
      @dite M (v ∈ g.supp) (Classical.propDecidable _) (fun hv => f ⟨v, hv⟩) (fun _ => 0) := by
  classical
  have hfin : inst = @Subtype.fintype V (· ∈ g) (fun _ => Classical.propDecidable _) _ :=
    Subsingleton.elim _ _
  subst hfin
  have hsub : (∑ v : V, @dite M (v ∈ g.supp) (Classical.propDecidable _)
        (fun hv => f ⟨v, hv⟩) (fun _ => 0)) =
      ∑ v ∈ Finset.univ.filter (· ∈ g.supp),
        @dite M (v ∈ g.supp) (Classical.propDecidable _) (fun hv => f ⟨v, hv⟩) (fun _ => 0) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    simp [hv]
  rw [hsub]
  refine Finset.sum_bij (fun v _ => v.1)
    (fun v _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact v.2)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun v hv => ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
    (fun v _ => by have hv : v.1 ∈ g.supp := v.2; simp [hv])

private noncomputable def extendComponentVec {V : Type*} (G : SimpleGraph V)
    (g : G.ConnectedComponent) (x : g → ℂ) (v : V) : ℂ :=
  @dite _ (v ∈ g.supp) (Classical.propDecidable _) (fun hv => x ⟨v, hv⟩) (fun _ => 0)

private lemma mulVec_extendComponentVec {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.ConnectedComponent]
    (Bcomp : (g : G.ConnectedComponent) → Matrix g g ℝ)
    (s : ℂ) (g : G.ConnectedComponent) [Fintype g] (x : g → ℂ) :
    let B : Matrix V V ℝ := Matrix.of fun i j =>
      ∑ c : G.ConnectedComponent,
        @dite _ (i ∈ c.supp) (Classical.propDecidable _)
          (fun hi => @dite _ (j ∈ c.supp) (Classical.propDecidable _)
            (fun hj => Bcomp c ⟨i, hi⟩ ⟨j, hj⟩) (fun _ => 0))
          (fun _ => 0)
    (1 + s • B.map Complex.ofReal) *ᵥ extendComponentVec G g x =
      extendComponentVec G g ((1 + s • (Bcomp g).map Complex.ofReal) *ᵥ x) := by
  classical
  intro B
  ext i
  by_cases hi : i ∈ g.supp
  · have hgi : G.connectedComponentMk i = g := (g.mem_supp_iff i).mp hi
    have hsum_j : ((B.map Complex.ofReal) *ᵥ extendComponentVec G g x) i =
        ((Bcomp g).map Complex.ofReal *ᵥ x) ⟨i, hi⟩ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      have hterm : ∀ j : V, ((B i j : ℝ) : ℂ) * extendComponentVec G g x j =
          @dite ℂ (j ∈ g.supp) (Classical.propDecidable _)
            (fun hj => ((Bcomp g ⟨i, hi⟩ ⟨j, hj⟩ : ℝ) : ℂ) * x ⟨j, hj⟩) (fun _ => 0) := by
        intro j
        by_cases hj : j ∈ g.supp
        · have hBij : B i j = Bcomp g ⟨i, hi⟩ ⟨j, hj⟩ := by
            simp only [B, Matrix.of_apply]
            rw [Finset.sum_eq_single g]
            · simp [hi, hj]
            · intro c _ hcg
              have hic : i ∉ c.supp := fun hic => hcg (by rw [← hgi, (c.mem_supp_iff i).mp hic])
              simp [hic]
            · intro hmem; exact False.elim (hmem (Finset.mem_univ g))
          simp [extendComponentVec, hj, hBij]
        · simp [extendComponentVec, hj]
      simp_rw [hterm]
      exact (sum_subtype_component_eq G g
        (fun j => ((Bcomp g ⟨i, hi⟩ j : ℝ) : ℂ) * x j)).symm
    have hex_i : extendComponentVec G g x i = x ⟨i, hi⟩ := by simp [extendComponentVec, hi]
    have hres_i : extendComponentVec G g
        ((1 + s • (Bcomp g).map Complex.ofReal) *ᵥ x) i =
        ((1 + s • (Bcomp g).map Complex.ofReal) *ᵥ x) ⟨i, hi⟩ := by
      simp [extendComponentVec, hi]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hex_i, hsum_j, hres_i, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · have hsum_j : ((B.map Complex.ofReal) *ᵥ extendComponentVec G g x) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j ∈ g.supp
      · have hBij : B i j = 0 := by
          simp only [B, Matrix.of_apply]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hic : i ∈ c.supp
          · have hcg : c ≠ g := fun h => hi (h ▸ hic)
            have hjc : j ∉ c.supp := fun hjc =>
              hcg (SimpleGraph.ConnectedComponent.eq_of_common_vertex hjc hj)
            simp [hic, hjc]
          · simp [hic]
        simp [hBij]
      · simp [extendComponentVec, hj]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, hsum_j]
    simp [extendComponentVec, hi]

private lemma componentNorm_eq_sqrt_sum_subtype {V : Type*} [Fintype V] (G : SimpleGraph V)
    (g : G.ConnectedComponent) [Fintype g] (z : V → ℂ) :
    componentNorm G g z = Real.sqrt (∑ v : g, ‖z v.1‖ ^ 2) := by
  classical
  rw [componentNorm_def]
  congr 1
  conv_rhs => rw [sum_subtype_component_eq G g]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : G.connectedComponentMk v = g
  · have hv' : v ∈ g.supp := (g.mem_supp_iff v).mpr hv; simp [hv, hv']
  · have hv' : v ∉ g.supp := by simpa [g.mem_supp_iff] using hv
    simp [hv, hv']

/-- For any positive characteristic impedance `Z₀`, nonnegative transmit power `PT`, and tolerance
`ε > 0`, there exists a real symmetric susceptance matrix `B` supported on `G` whose received power
is within `ε` of `maxReceivedPower PT G hR hT`. -/
theorem exists_scatteringMatrix_near_maxReceivedPower {V : Type*} [Fintype V] [DecidableEq V]
    {Z₀ PT : ℝ} (hZ₀ : 0 < Z₀) (hPT : 0 ≤ PT) (G : SimpleGraph V) (hR hT : V → ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Matrix V V ℝ, B.IsSymm ∧ SupportedOnGraph G B ∧
      maxReceivedPower PT G hR hT - ε < receivedPower PT hR (scatteringMatrix Z₀ B) hT := by
  classical
  let S := ∑ g : G.ConnectedComponent, componentNorm G g hR * componentNorm G g hT
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun g _ =>
    mul_nonneg (componentNorm_nonneg G g hR) (componentNorm_nonneg G g hT)
  by_cases hzero : PT = 0 ∨ S = 0
  · refine ⟨0, Matrix.isSymm_zero, SupportedOnGraph.zero G, ?_⟩
    have hmax0 : maxReceivedPower PT G hR hT = 0 := by
      rw [maxReceivedPower_def]; rcases hzero with hPT0 | hS0 <;> simp [S, *]
    linarith [hmax0, receivedPower_nonneg hPT hR (scatteringMatrix Z₀ 0) hT]
  push Not at hzero
  have hPT_pos : 0 < PT := lt_of_le_of_ne hPT (Ne.symm hzero.1)
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hzero.2)
  have hne_comp : Nonempty G.ConnectedComponent := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hzero.2 (by simp [S])
  have hm_pos : 0 < (Fintype.card G.ConnectedComponent : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let δ_S : ℝ := min (S / 2) (ε / (2 * PT * (2 * S)))
  have hδS_pos : 0 < δ_S := lt_min (half_pos hS_pos)
    (div_pos hε (mul_pos (mul_pos zero_lt_two hPT_pos) (mul_pos zero_lt_two hS_pos)))
  let δ : ℝ := δ_S / (Fintype.card G.ConnectedComponent : ℝ)
  have hδ_pos : 0 < δ := div_pos hδS_pos hm_pos
  have hcomp_ex : ∀ g : G.ConnectedComponent,
      ∃ Bg : Matrix g g ℝ, Bg.IsSymm ∧ SupportedOnGraph g.toSimpleGraph Bg ∧
        ‖(fun v : g => hR v.1) ⬝ᵥ (scatteringMatrix Z₀ Bg *ᵥ (fun v : g => hT v.1)) -
          ((componentNorm G g hR * componentNorm G g hT : ℝ) : ℂ)‖ < δ := fun g => by
    obtain ⟨Tg, hTg_le, hTg_tree⟩ := g.connected_toSimpleGraph.exists_isTree_le
    obtain ⟨Bg, hBgsymm, hBgsupp, hBgerr⟩ := exists_symm_supportedOnGraph_near_of_isTree hZ₀
      hTg_tree (fun v : g => hR v.1) (fun v : g => hT v.1) hδ_pos
    refine ⟨Bg, hBgsymm, SupportedOnGraph.mono hTg_le hBgsupp, ?_⟩
    simpa only [componentNorm_eq_sqrt_sum_subtype] using hBgerr
  choose Bcomp hBcomp_symm hBcomp_supp hBcomp_err using hcomp_ex
  let B : Matrix V V ℝ := Matrix.of fun i j =>
    ∑ g : G.ConnectedComponent,
      if hi : i ∈ g.supp then
        if hj : j ∈ g.supp then Bcomp g ⟨i, hi⟩ ⟨j, hj⟩ else 0
      else 0
  have hBsymm : B.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [B, Matrix.of_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    let f : V → V → ℝ := fun a b =>
      if ha : a ∈ g.supp then if hb : b ∈ g.supp then Bcomp g ⟨a, ha⟩ ⟨b, hb⟩ else 0 else 0
    change f j i = f i j
    by_cases hi : i ∈ g.supp <;> by_cases hj : j ∈ g.supp
    · calc f j i = Bcomp g ⟨j, hj⟩ ⟨i, hi⟩ := by
            simp [-SimpleGraph.ConnectedComponent.mem_supp_iff, f, hi, hj]
        _ = Bcomp g ⟨i, hi⟩ ⟨j, hj⟩ := (hBcomp_symm g).apply ⟨i, hi⟩ ⟨j, hj⟩
        _ = f i j := by simp [-SimpleGraph.ConnectedComponent.mem_supp_iff, f, hi, hj]
    · simp [-SimpleGraph.ConnectedComponent.mem_supp_iff, f, hi, hj]
    · simp [-SimpleGraph.ConnectedComponent.mem_supp_iff, f, hi, hj]
    · simp [-SimpleGraph.ConnectedComponent.mem_supp_iff, f, hi, hj]
  have hBsupp : SupportedOnGraph G B := fun i j hij hnadj => by
    simp only [B, Matrix.of_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    split_ifs with hi hj <;> try rfl
    refine hBcomp_supp g ⟨i, hi⟩ ⟨j, hj⟩ (fun h => hij (congrArg Subtype.val h)) ?_
    simpa [SimpleGraph.ConnectedComponent.toSimpleGraph_adj] using hnadj
  refine ⟨B, hBsymm, hBsupp, ?_⟩
  have hblock_mulVec : ∀ (g : G.ConnectedComponent) (x : g → ℂ),
      scatteringMatrix Z₀ B *ᵥ extendComponentVec G g x =
        extendComponentVec G g (scatteringMatrix Z₀ (Bcomp g) *ᵥ x) := fun g x => by
    let M : Matrix V V ℂ := 1 + (I * (Z₀ : ℂ)) • B.map Complex.ofReal
    let Mg : Matrix g g ℂ := 1 + (I * (Z₀ : ℂ)) • (Bcomp g).map Complex.ofReal
    have hM_mul : ∀ y : g → ℂ, M *ᵥ extendComponentVec G g y =
        extendComponentVec G g (Mg *ᵥ y) := fun y => by
      simpa [M, Mg, B] using mulVec_extendComponentVec Bcomp (I * (Z₀ : ℂ)) g y
    have hN_eq : 1 - I • (Z₀ • B.map Complex.ofReal) =
        1 + (-I * (Z₀ : ℂ)) • B.map Complex.ofReal := by ext a b; simp [sub_eq_add_neg, mul_assoc]
    have hNg_eq : 1 - I • (Z₀ • (Bcomp g).map Complex.ofReal) =
        1 + (-I * (Z₀ : ℂ)) • (Bcomp g).map Complex.ofReal := by
      ext a b; simp [sub_eq_add_neg, mul_assoc]
    have hN_mul : (1 - I • (Z₀ • B.map Complex.ofReal)) *ᵥ extendComponentVec G g x =
        extendComponentVec G g ((1 - I • (Z₀ • (Bcomp g).map Complex.ofReal)) *ᵥ x) := by
      rw [hN_eq, hNg_eq]; simpa [B] using mulVec_extendComponentVec Bcomp (-I * (Z₀ : ℂ)) g x
    have hM_eq : 1 + I • (Z₀ • B.map Complex.ofReal) = M := by ext a b; simp [M, mul_assoc]
    have hMg_eq : 1 + I • (Z₀ • (Bcomp g).map Complex.ofReal) = Mg := by
      ext a b; simp [Mg, mul_assoc]
    have hdetM : IsUnit M.det := by
      rw [← hM_eq]; exact isUnit_det_one_add_I_smul_scattering Z₀ hBsymm
    have hdetMg : IsUnit Mg.det := by
      rw [← hMg_eq]; exact isUnit_det_one_add_I_smul_scattering Z₀ (hBcomp_symm g)
    let w : g → ℂ := scatteringMatrix Z₀ (Bcomp g) *ᵥ x
    have hw_eq : Mg *ᵥ w = (1 - I • (Z₀ • (Bcomp g).map Complex.ofReal)) *ᵥ x := by
      dsimp only [w]; rw [scatteringMatrix_eq_inv_mul, hMg_eq, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec (M := Mg) (N := Mg⁻¹), Matrix.mul_nonsing_inv _ hdetMg,
        Matrix.one_mulVec]
    calc scatteringMatrix Z₀ B *ᵥ extendComponentVec G g x
        = M⁻¹ *ᵥ ((1 - I • (Z₀ • B.map Complex.ofReal)) *ᵥ extendComponentVec G g x) := by
            rw [scatteringMatrix_eq_inv_mul, hM_eq, Matrix.mulVec_mulVec]
      _ = M⁻¹ *ᵥ extendComponentVec G g (Mg *ᵥ w) := by rw [hN_mul, hw_eq]
      _ = M⁻¹ *ᵥ (M *ᵥ extendComponentVec G g w) := by rw [← hM_mul w]
      _ = extendComponentVec G g w := by
            rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetM, Matrix.one_mulVec]
  have hchan_eq : sisoChannel hR (scatteringMatrix Z₀ B) hT =
      ∑ g : G.ConnectedComponent,
        (fun v : g => hR v.1) ⬝ᵥ (scatteringMatrix Z₀ (Bcomp g) *ᵥ (fun v : g => hT v.1)) := by
    have hdec : ∀ i j, G.connectedComponentMk i ≠ G.connectedComponentMk j →
        scatteringMatrix Z₀ B i j = 0 :=
      fun _ _ hne => scatteringMatrix_eq_zero_of_connectedComponent_ne hBsupp Z₀ hne
    rw [sisoChannel_eq_sum_component hdec]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hrest : restrictToComponent G g hT = extendComponentVec G g (fun v : g => hT v.1) := by
      ext v
      simp only [restrictToComponent_apply, extendComponentVec,
        SimpleGraph.ConnectedComponent.mem_supp_iff]
      split_ifs <;> rfl
    rw [hrest, hblock_mulVec]
    simp only [dotProduct]
    have hterm : ∀ v : V,
        restrictToComponent G g hR v *
            extendComponentVec G g (scatteringMatrix Z₀ (Bcomp g) *ᵥ fun w : g => hT w.1) v =
          @dite ℂ (v ∈ g.supp) (Classical.propDecidable _)
            (fun hv => hR v * (scatteringMatrix Z₀ (Bcomp g) *ᵥ fun w : g => hT w.1) ⟨v, hv⟩)
            (fun _ => 0) := fun v => by
      by_cases hv : v ∈ g.supp
      · have hvg : G.connectedComponentMk v = g := (g.mem_supp_iff v).mp hv
        simp [restrictToComponent_apply, extendComponentVec, hv, hvg]
      · have hvg : G.connectedComponentMk v ≠ g := by simpa [g.mem_supp_iff] using hv
        simp [restrictToComponent_apply, extendComponentVec, hv, hvg]
    simp_rw [hterm]
    exact (sum_subtype_component_eq G g
      (fun v => hR v.1 * (scatteringMatrix Z₀ (Bcomp g) *ᵥ fun w : g => hT w.1) v)).symm
  have hdiff_chan : ‖sisoChannel hR (scatteringMatrix Z₀ B) hT - (S : ℂ)‖ < δ_S := by
    rw [hchan_eq, show (S : ℂ) = ∑ g : G.ConnectedComponent,
        ((componentNorm G g hR * componentNorm G g hT : ℝ) : ℂ) by simp [S],
      ← Finset.sum_sub_distrib]
    calc ‖∑ g : G.ConnectedComponent,
          ((fun v : g => hR v.1) ⬝ᵥ (scatteringMatrix Z₀ (Bcomp g) *ᵥ (fun v : g => hT v.1)) -
            ((componentNorm G g hR * componentNorm G g hT : ℝ) : ℂ))‖
        ≤ ∑ g : G.ConnectedComponent,
          ‖(fun v : g => hR v.1) ⬝ᵥ (scatteringMatrix Z₀ (Bcomp g) *ᵥ (fun v : g => hT v.1)) -
            ((componentNorm G g hR * componentNorm G g hT : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ < ∑ _ : G.ConnectedComponent, δ :=
          Finset.sum_lt_sum (fun g _ => (hBcomp_err g).le)
            ⟨hne_comp.some, Finset.mem_univ _, hBcomp_err _⟩
      _ = δ_S := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_div_cancel₀ _ hm_pos.ne'
  have hnorm_ge : S - δ_S < ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ := by
    have hrev : S - ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ ≤
        ‖sisoChannel hR (scatteringMatrix Z₀ B) hT - (S : ℂ)‖ :=
      calc S - ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖
          ≤ |‖(S : ℂ)‖ - ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖| := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hS_pos]; exact le_abs_self _
        _ ≤ ‖(S : ℂ) - sisoChannel hR (scatteringMatrix Z₀ B) hT‖ := abs_norm_sub_norm_le _ _
        _ = ‖sisoChannel hR (scatteringMatrix Z₀ B) hT - (S : ℂ)‖ := norm_sub_rev _ _
    linarith [hrev, hdiff_chan]
  have hS_sub_nonneg : 0 ≤ S - δ_S := by have h1 : δ_S ≤ S / 2 := min_le_left _ _; linarith
  have hsq_lt : (S - δ_S) ^ 2 < ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ ^ 2 :=
    pow_lt_pow_left₀ hnorm_ge hS_sub_nonneg two_ne_zero
  have hpow_est : S ^ 2 - ε / PT < (S - δ_S) ^ 2 := by
    have h2S : 2 * S * δ_S < ε / PT :=
      calc 2 * S * δ_S ≤ 2 * S * (ε / (2 * PT * (2 * S))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ε / (2 * PT) := by field_simp [hS_pos.ne', hPT_pos.ne']
        _ < ε / PT := div_lt_div_of_pos_left hε (by positivity) (by linarith)
    nlinarith [sq_nonneg δ_S]
  rw [maxReceivedPower_def, receivedPower_def]
  change PT * S ^ 2 - ε < PT * ‖sisoChannel hR (scatteringMatrix Z₀ B) hT‖ ^ 2
  have hfinal := mul_lt_mul_of_pos_left (hpow_est.trans hsq_lt) hPT_pos
  have hPT_cancel : PT * (S ^ 2 - ε / PT) = PT * S ^ 2 - ε := by field_simp [hPT_pos.ne']
  linarith

/-- The supremum of the received signal power over all real symmetric susceptance matrices
supported on `G` equals `maxReceivedPower PT G hR hT`. -/
theorem iSup_receivedPower_eq_maxReceivedPower {V : Type*} [Fintype V] [DecidableEq V]
    {Z₀ PT : ℝ} (hZ₀ : 0 < Z₀) (hPT : 0 ≤ PT) (G : SimpleGraph V) (hR hT : V → ℂ) :
    (⨆ B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph G B},
      receivedPower PT hR (scatteringMatrix Z₀ B.1) hT) = maxReceivedPower PT G hR hT := by
  have hne : Nonempty {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph G B} :=
    ⟨⟨0, Matrix.isSymm_zero, SupportedOnGraph.zero G⟩⟩
  have hbdd : BddAbove (Set.range fun B : {B : Matrix V V ℝ // B.IsSymm ∧ SupportedOnGraph G B} =>
      receivedPower PT hR (scatteringMatrix Z₀ B.1) hT) := ⟨maxReceivedPower PT G hR hT, by
    rintro r ⟨B', rfl⟩; exact receivedPower_le_maxReceivedPower hPT G B'.2.1 B'.2.2 hR hT⟩
  refine le_antisymm (ciSup_le fun B => receivedPower_le_maxReceivedPower hPT G B.2.1 B.2.2 hR hT)
    (le_of_forall_pos_lt_add fun ε hε => ?_)
  obtain ⟨B, hSymm, hSupp, hlt⟩ := exists_scatteringMatrix_near_maxReceivedPower hZ₀ hPT G hR hT hε
  linarith [le_ciSup hbdd ⟨B, hSymm, hSupp⟩]

/-- Adding edges to the BD-RIS interconnection graph cannot decrease the maximum achievable
received signal power. -/
theorem maxReceivedPower_mono {V : Type*} [Fintype V] {PT : ℝ} (hPT : 0 ≤ PT)
    {G G' : SimpleGraph V} (hGG' : G ≤ G') (hR hT : V → ℂ) :
    maxReceivedPower PT G hR hT ≤ maxReceivedPower PT G' hR hT := by
  classical
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨B, hSymm, hSupp, hlt⟩ :=
    exists_scatteringMatrix_near_maxReceivedPower (Z₀ := 1) zero_lt_one hPT G hR hT hε
  linarith [receivedPower_le_maxReceivedPower (Z₀ := 1) hPT G' hSymm (hSupp.mono hGG') hR hT]

end Achievability

/-! ### Specializations and circuit complexity -/

section SpecializationsAndComplexity

/-- For the single-connected (edgeless) RIS `⊥`, the maximum received signal power is
`P_T (\sum_v |[h_R]_v [h_T]_v|)^2`. -/
theorem maxReceivedPower_bot {V : Type*} [Fintype V] (PT : ℝ) (hR hT : V → ℂ) :
    maxReceivedPower PT (⊥ : SimpleGraph V) hR hT = PT * (∑ v : V, ‖hR v * hT v‖) ^ 2 := by
  classical
  rw [maxReceivedPower_def]
  congr 2
  let e : V ≃ (⊥ : SimpleGraph V).ConnectedComponent :=
    Equiv.ofBijective (⊥ : SimpleGraph V).connectedComponentMk
      ⟨fun u v h => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact h),
        Quot.mk_surjective⟩
  rw [← Fintype.sum_equiv e (fun v => ‖hR v * hT v‖)
    (fun g => componentNorm (⊥ : SimpleGraph V) g hR * componentNorm (⊥ : SimpleGraph V) g hT)
    fun v => ?_]
  have hcomp : ∀ z : V → ℂ, componentNorm (⊥ : SimpleGraph V) (e v) z = ‖z v‖ := fun z => by
    rw [componentNorm_def]
    have hite : ∀ u : V, (if (⊥ : SimpleGraph V).connectedComponentMk u = e v then
        ‖z u‖ ^ 2 else 0) = if u = v then ‖z u‖ ^ 2 else 0 := fun u => by
      have heq : ((⊥ : SimpleGraph V).connectedComponentMk u = e v) ↔ u = v := e.injective.eq_iff
      simp [heq]
    simp_rw [hite]; simp [Real.sqrt_sq (norm_nonneg _)]
  rw [hcomp hR, hcomp hT, norm_mul]

/-- For any connected BD-RIS graph `G`, the maximum received signal power achieves the upper bound
`P_T \|h_R\|^2 \|h_T\|^2`. -/
theorem maxReceivedPower_of_connected {V : Type*} [Fintype V] (PT : ℝ) {G : SimpleGraph V}
    (hG : G.Connected) (hR hT : V → ℂ) :
    maxReceivedPower PT G hR hT = PT * (∑ v : V, ‖hR v‖ ^ 2) * (∑ v : V, ‖hT v‖ ^ 2) := by
  classical
  have hsub : Subsingleton G.ConnectedComponent := hG.preconnected.subsingleton_connectedComponent
  obtain ⟨g₀⟩ := SimpleGraph.nonempty_connectedComponent_iff.mpr hG.nonempty
  rw [maxReceivedPower_def, Finset.sum_eq_single g₀
    (fun g _ hg => absurd (Subsingleton.elim g g₀) hg) (fun h => absurd (Finset.mem_univ g₀) h)]
  have hcomp : ∀ z : V → ℂ, componentNorm G g₀ z = Real.sqrt (∑ v : V, ‖z v‖ ^ 2) := fun z => by
    rw [componentNorm_def]
    simp only [Subsingleton.elim (G.connectedComponentMk _) g₀, ite_true]
  rw [hcomp hR, hcomp hT, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]

/-- For the fully-connected RIS `⊤` on a nonempty surface, the maximum received signal power is
`P_T \|h_R\|^2 \|h_T\|^2`. -/
theorem maxReceivedPower_top {V : Type*} [Fintype V] [Nonempty V] (PT : ℝ) (hR hT : V → ℂ) :
    maxReceivedPower PT (⊤ : SimpleGraph V) hR hT =
      PT * (∑ v : V, ‖hR v‖ ^ 2) * (∑ v : V, ‖hT v‖ ^ 2) :=
  maxReceivedPower_of_connected PT SimpleGraph.connected_top hR hT

/-- The circuit complexity (number of tunable impedance components) of a BD-RIS architecture with
graph `G`: `|V| + |E(G)|`, counting `|V|` ground connections and `|E(G)|` inter-element edges. -/
def circuitComplexity {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] : ℕ :=
  Fintype.card V + G.edgeFinset.card

theorem circuitComplexity_def {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    circuitComplexity G = Fintype.card V + G.edgeFinset.card := rfl

/-- Adding edges cannot decrease circuit complexity. -/
theorem circuitComplexity_le_of_le {V : Type*} [Fintype V] {G G' : SimpleGraph V}
    [Fintype G.edgeSet] [Fintype G'.edgeSet] (hGG' : G ≤ G') :
    circuitComplexity G ≤ circuitComplexity G' :=
  Nat.add_le_add_left (Finset.card_le_card (SimpleGraph.edgeFinset_mono hGG')) _

/-- A single-connected RIS (`G = ⊥`) has circuit complexity `|V|`. -/
@[simp]
theorem circuitComplexity_bot {V : Type*} [Fintype V] [Fintype (⊥ : SimpleGraph V).edgeSet] :
    circuitComplexity (⊥ : SimpleGraph V) = Fintype.card V := by simp [circuitComplexity]

/-- A tree-connected RIS has circuit complexity `2 |V| - 1`. -/
theorem circuitComplexity_of_isTree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.IsTree) :
    circuitComplexity G = 2 * Fintype.card V - 1 := by
  have hpos := Fintype.card_pos_iff.mpr hG.connected.nonempty
  have hedge := hG.card_edgeFinset
  simp only [circuitComplexity]; omega

/-- A fully-connected RIS (`G = ⊤`) has circuit complexity `|V| (|V| + 1) / 2`. -/
@[simp]
theorem circuitComplexity_top {V : Type*} [Fintype V] [Fintype (⊤ : SimpleGraph V).edgeSet] :
    circuitComplexity (⊤ : SimpleGraph V) = Fintype.card V * (Fintype.card V + 1) / 2 := by
  classical
  have hcard : (⊤ : SimpleGraph V).edgeFinset.card = (Fintype.card V).choose 2 := by
    convert @SimpleGraph.card_edgeFinset_top_eq_card_choose_two V _ (Classical.decEq V)
  rw [circuitComplexity, hcard, Nat.choose_two_right]
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hpos
  · simp [h0]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk]
    have hmul : (k + 1) + (k + 1) * k / 2 = (k + 1) * (k + 1 + 1) / 2 := by
      rw [show (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) by ring,
        Nat.add_mul_div_left _ _ two_pos]
      ring
    simpa [Nat.succ_eq_add_one] using hmul

end SpecializationsAndComplexity

end Papers.arxiv_2305_19773
