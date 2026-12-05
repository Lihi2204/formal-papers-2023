module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Amorim, Miriam Manoel, "Synchrony
   patterns in Laplacian networks", arXiv:2308.09097, https://arxiv.org/abs/2308.09097, DOI:
   https://doi.org/10.1007/s40687-024-00428-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2308_09097.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.ZMod.Defs
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Synchrony Subspaces, Network Symmetries, Regular Rings, and `G_n` Graphs

Formalization of Sections 3.1 and 3.2 of Tiago Amorim and Miriam Manoel, *Synchrony patterns in
Laplacian networks* (`arXiv:2308.09097`, `Laplacian_network.tex`,
lines 250–338), proved under standard Lean axioms.

## Main declarations

- **Total-synchrony Jacobian & invariant polydiagonals**: `CoupledCellNetwork.syncDiagDeriv`,
  `CoupledCellNetwork.syncCouplingDeriv`, `jacobianMatrix_mulVec_eq_fderiv`,
  `CoupledCellNetwork.mapsTo_jacobianMatrix_mulVec_polydiagonal`,
  `CoupledCellNetwork.jacobianMatrix_const_eq_smul_one_add_smul_totalAdjMatrix`,
  `CoupledCellNetwork.isSynchronySubspace_of_mapsTo_of_syncCouplingDeriv_ne_zero`,
  `CoupledCellNetwork.isSynchronySubspace_polydiagonal_of_mapsTo`,
  `CoupledCellNetwork.isOpen_dense_linearAdmissible_syncCouplingDeriv_ne_zero`,
  `not_isSynchronySubspace_zero_map_witness`.
- **Network automorphisms, fixed-point subspaces, and exotic synchronies**:
  `CoupledCellNetwork.IsAut`, `CoupledCellNetwork.autSubgroup`, `CoupledCellNetwork.orbitSetoid`,
  `CoupledCellNetwork.fixedPointSet`,
  `CoupledCellNetwork.polydiagonal_orbitSetoid_eq_fixedPointSet`,
  `CoupledCellNetwork.isBalanced_orbitSetoid`,
  `CoupledCellNetwork.isSynchronySubspace_fixedPointSet`, `CoupledCellNetwork.IsExotic`,
  `CoupledCellNetwork.not_isExotic_iff_forall_exists_aut`.
- **Dihedral symmetries and regular nearest-neighbor rings**: `rotPerm`, `reflPerm`,
  `IsDihedralPerm`, `dihedralSubgroup`, `ringNetwork`, `isRegular_ringNetwork`,
  `isAut_ringNetwork_iff`, `card_autSubgroup_ringNetwork`, `isBalanced_ringNetwork_step`,
  `not_isExotic_ringNetwork`.
- **Nearest and next-nearest neighbor graphs `G_n`**: `gnSimpleGraph`, `gnNetwork`,
  `isRegular_gnNetwork`, `isAut_gnNetwork_six_iff`, `not_isExotic_gnNetwork`, `g10ExoticSetoid`,
  `exists_isExotic_gnNetwork_ten`.

## Source correspondence

- `Laplacian_network.tex`:
  - Section 3.1 (lines 250–266, eq. `(3.2)` / `\label{eq:inv polydiagonal}`, Proposition 3.3 /
    `\label{prop:inv polydiagonal}`):
    `CoupledCellNetwork.jacobianMatrix_const_eq_smul_one_add_smul_totalAdjMatrix`,
    `CoupledCellNetwork.isSynchronySubspace_of_mapsTo_of_syncCouplingDeriv_ne_zero`,
    `CoupledCellNetwork.isSynchronySubspace_polydiagonal_of_mapsTo`,
    `CoupledCellNetwork.isOpen_dense_linearAdmissible_syncCouplingDeriv_ne_zero`,
    `not_isSynchronySubspace_zero_map_witness`.
  - Section 3.2 (lines 267–281, Antoneli–Stewart Proposition 3.3, exotic synchrony):
    `CoupledCellNetwork.IsAut`, `CoupledCellNetwork.autSubgroup`, `CoupledCellNetwork.orbitSetoid`,
    `CoupledCellNetwork.fixedPointSet`,
    `CoupledCellNetwork.polydiagonal_orbitSetoid_eq_fixedPointSet`,
    `CoupledCellNetwork.isBalanced_orbitSetoid`, `CoupledCellNetwork.IsExotic`.
  - Section 3.2 (lines 294–316, eq. `(3.3)` / `\label{eq: balanced on ring}`, Proposition 3.4 /
    `\label{prop:ring}`): `ringNetwork`, `isBalanced_ringNetwork_step`,
    `eq_top_of_three_consecutive_ringNetwork`, `not_isExotic_ringNetwork`.
  - Section 3.2 (lines 331–338, Proposition 3.6 / `\label{prop:Gm}`, `G_{10}` exotic synchrony):
    `gnSimpleGraph`, `gnNetwork`, `not_isExotic_gnNetwork`, `exists_isExotic_gnNetwork_ten`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09097

universe u

section JacobianAndPolydiagonal

/-- Matrix-vector multiplication by `jacobianMatrix f x` agrees with `fderiv ℝ f x`. -/
theorem jacobianMatrix_mulVec_eq_fderiv {C : Type*} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} {x : C → ℝ} (hf : DifferentiableAt ℝ f x) (v : C → ℝ) :
    (jacobianMatrix f x).mulVec v = fderiv ℝ f x v := by
  ext i
  have hv : v = ∑ j : C, v j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have happ : fderiv ℝ f x v i = fderiv ℝ (fun y ↦ f y i) x v := by rw [fderiv_apply hf i]; rfl
  rw [happ]; conv_rhs => rw [hv]
  rw [map_sum]
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, map_smul, smul_eq_mul, mul_comm]

namespace CoupledCellNetwork

variable {C : Type u}

/-- The identity map on `C → P` is admissible for every coupled cell network `G`. -/
theorem isAdmissible_id (G : CoupledCellNetwork C) {P : Type*} :
    G.IsAdmissible (id : (C → P) → (C → P)) :=
  ⟨fun _ _ _ hc _ ↦ hc, fun _ _ _ _ _ hcd _ ↦ hcd⟩

/-- Common diagonal Jacobian entry of `f` at total synchrony `fun _ ↦ t`, or `0` if `C` is
empty. -/
noncomputable def syncDiagDeriv [DecidableEq C]
    (_G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) (t : ℝ) : ℝ := by
  classical
  exact if h : Nonempty C then
    jacobianMatrix f (fun _ ↦ t) (Classical.choice h) (Classical.choice h) else 0

theorem syncDiagDeriv_def [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) (t : ℝ) :
    G.syncDiagDeriv f t = by
      classical exact if h : Nonempty C then
        jacobianMatrix f (fun _ ↦ t) (Classical.choice h) (Classical.choice h) else 0 := rfl

/-- Common off-diagonal edge Jacobian entry of `f` at total synchrony `fun _ ↦ t`, or `0` if
`G.Edge` is empty. -/
noncomputable def syncCouplingDeriv [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) (t : ℝ) : ℝ := by
  classical
  exact if h : Nonempty G.Edge then
    jacobianMatrix f (fun _ ↦ t) (Classical.choice h).head (Classical.choice h).tail else 0

theorem syncCouplingDeriv_def [DecidableEq C]
    (G : CoupledCellNetwork C) (f : (C → ℝ) → (C → ℝ)) (t : ℝ) :
    G.syncCouplingDeriv f t = by
      classical exact if h : Nonempty G.Edge then
        jacobianMatrix f (fun _ ↦ t) (Classical.choice h).head (Classical.choice h).tail
      else 0 := rfl

@[simp]
theorem syncCouplingDeriv_of_isEmpty [DecidableEq C]
    (G : CoupledCellNetwork C) [IsEmpty G.Edge] (f : (C → ℝ) → (C → ℝ)) (t : ℝ) :
    G.syncCouplingDeriv f t = 0 := by
  classical simp [syncCouplingDeriv, not_nonempty_iff.mpr ‹IsEmpty G.Edge›]

private lemma hasDerivAt_update_jacobian_entry {C : Type*} [Finite C] [DecidableEq C]
    {f : (C → ℝ) → (C → ℝ)} {x : C → ℝ} {i : C}
    (hi : DifferentiableAt ℝ (fun y ↦ f y i) x) (j : C) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x j s) i) (jacobianMatrix f x i j) (x j) := by
  let _ := Fintype.ofFinite C
  exact hi.hasFDerivAt.comp_hasDerivAt_of_eq (x j)
    (hasDerivAt_update x j (x j)) (Function.update_eq_self j x).symm

/-- Off-diagonal Jacobian entries `(i, j)` at total synchrony vanish when `j ≠ i` and
`¬ G.edge j i`. -/
theorem jacobianMatrix_const_apply_of_ne_of_not_edge [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} {f : (C → ℝ) → (C → ℝ)} (hf : G.IsAdmissible f) {t : ℝ}
    {i j : C} (hne : j ≠ i) (hnedge : ¬ G.edge j i)
    (hi : DifferentiableAt ℝ (fun y ↦ f y i) (fun _ ↦ t)) :
    jacobianMatrix f (fun _ ↦ t) i j = 0 := by
  have hd : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) j s) i)
      (jacobianMatrix f (fun _ ↦ t) i j) t := hasDerivAt_update_jacobian_entry hi j
  have hconst : (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) j s) i) =
      fun _ ↦ f (fun _ ↦ t) i := by
    ext s
    refine hf.domain (by simp [Function.update_of_ne hne.symm]) fun e ↦ ?_
    have hej : e.1.1.1 ≠ j := fun h ↦ by
      have he := (G.inputSetEquiv i e).2; rw [inputSetEquiv_apply, h] at he; exact hnedge he
    simp [Function.update_of_ne hej]
  have hd0 : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) j s) i) 0 t := by
    rw [hconst]; exact hasDerivAt_const t (f (fun _ ↦ t) i)
  exact hd.unique hd0

/-- On a homogeneous network, all diagonal entries of `jacobianMatrix f (fun _ ↦ t)` equal
`G.syncDiagDeriv f t`. -/
theorem jacobianMatrix_const_diag_eq_syncDiagDeriv [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} (hhom : G.IsHomogeneous) {f : (C → ℝ) → (C → ℝ)}
    (hf : G.IsAdmissible f) {t : ℝ}
    (hd : ∀ k : C, DifferentiableAt ℝ (fun y ↦ f y k) (fun _ ↦ t)) (i : C) :
    jacobianMatrix f (fun _ ↦ t) i i = G.syncDiagDeriv f t := by
  have hne : Nonempty C := ⟨i⟩
  let c₀ : C := Classical.choice hne
  have hsub : G.syncDiagDeriv f t = jacobianMatrix f (fun _ ↦ t) c₀ c₀ := by
    classical simp [syncDiagDeriv, hne, c₀]
  rw [hsub]; obtain ⟨β⟩ := hhom i c₀
  have hcurve : (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) i s) i) =
      fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) c₀ s) c₀ := by
    ext s; refine hf.pullback β (by simp) fun e ↦ ?_
    have hi_ne : e.1.1.1 ≠ i := fun h ↦ by
      have he := (G.inputSetEquiv i e).2; rw [inputSetEquiv_apply, h] at he; exact G.loopless i he
    have hc_ne : (β e).1.1.1 ≠ c₀ := fun h ↦ by
      have he := (G.inputSetEquiv c₀ (β e)).2
      rw [inputSetEquiv_apply, h] at he; exact G.loopless c₀ he
    simp [Function.update_of_ne hi_ne, Function.update_of_ne hc_ne]
  have hd₁ : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) i s) i)
      (jacobianMatrix f (fun _ ↦ t) i i) t := hasDerivAt_update_jacobian_entry (hd i) i
  have hd₂ : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) c₀ s) c₀)
      (jacobianMatrix f (fun _ ↦ t) c₀ c₀) t := hasDerivAt_update_jacobian_entry (hd c₀) c₀
  rw [hcurve] at hd₁; exact hd₁.unique hd₂

/-- On a regular network, all edge entries `(i, j)` (`G.edge j i`) of
`jacobianMatrix f (fun _ ↦ t)` equal `G.syncCouplingDeriv f t`. -/
theorem jacobianMatrix_const_apply_of_edge [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} (hreg : G.IsRegular) {f : (C → ℝ) → (C → ℝ)}
    (hf : G.IsAdmissible f) {t : ℝ}
    (hd : ∀ k : C, DifferentiableAt ℝ (fun y ↦ f y k) (fun _ ↦ t))
    {i j : C} (hedge : G.edge j i) :
    jacobianMatrix f (fun _ ↦ t) i j = G.syncCouplingDeriv f t := by
  have hne : Nonempty G.Edge := ⟨⟨(j, i), hedge⟩⟩
  let e₀ : G.Edge := Classical.choice hne
  have hsub : G.syncCouplingDeriv f t = jacobianMatrix f (fun _ ↦ t) e₀.head e₀.tail := by
    classical simp [syncCouplingDeriv, hne, e₀]
  rw [hsub]
  let ein₁ : G.InputSet i := ⟨⟨(j, i), hedge⟩, rfl⟩
  let ein₂ : G.InputSet e₀.head := ⟨⟨(e₀.tail, e₀.head), e₀.2⟩, rfl⟩
  obtain ⟨β, hβ⟩ :=
    hreg.isHomogeneous.exists_inputEquiv_eq_of_edgeRel ein₁ ein₂ (hreg.edgeRel_all _ _)
  have hcurve : (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) j s) i) =
      fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) e₀.tail s) e₀.head := by
    ext s
    have hji : i ≠ j := fun h ↦ G.loopless i (h ▸ hedge)
    have he₀ : e₀.head ≠ e₀.tail := e₀.tail_ne_head.symm
    refine hf.pullback β (by simp [Function.update_of_ne hji, Function.update_of_ne he₀]) fun e ↦ ?_
    by_cases he : e = ein₁
    · subst he; rw [hβ]; simp [ein₁, ein₂]
    · have htail₁ : e.1.1.1 ≠ j := fun h ↦ he <|
        Subtype.ext (Edge.ext h (by rw [Edge.head_def, e.2]; rfl))
      have hβne : β e ≠ ein₂ := fun h ↦ he (β.toEquiv.injective (h.trans hβ.symm))
      have htail₂ : (β e).1.1.1 ≠ e₀.tail := fun h ↦ hβne <|
        Subtype.ext (Edge.ext h (by rw [Edge.head_def, (β e).2]; rfl))
      simp [Function.update_of_ne htail₁, Function.update_of_ne htail₂]
  have hd₁ : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) j s) i)
      (jacobianMatrix f (fun _ ↦ t) i j) t := hasDerivAt_update_jacobian_entry (hd i) j
  have hd₂ : HasDerivAt (fun s : ℝ ↦ f (Function.update (fun _ : C ↦ t) e₀.tail s) e₀.head)
      (jacobianMatrix f (fun _ ↦ t) e₀.head e₀.tail) t :=
    hasDerivAt_update_jacobian_entry (hd e₀.head) e₀.tail
  rw [hcurve] at hd₁; exact hd₁.unique hd₂

/-- At any total-synchrony point `fun _ ↦ t`, the Jacobian matrix of a differentiable admissible
map on a finite regular network has the form `α • 1 + β • G.totalAdjMatrix`. -/
theorem jacobianMatrix_const_eq_smul_one_add_smul_totalAdjMatrix [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} (hreg : G.IsRegular) {f : (C → ℝ) → (C → ℝ)}
    (hf : G.IsAdmissible f) {t : ℝ} (hdiff : DifferentiableAt ℝ f (fun _ ↦ t)) :
    jacobianMatrix f (fun _ ↦ t) =
      G.syncDiagDeriv f t • (1 : Matrix C C ℝ) + G.syncCouplingDeriv f t • G.totalAdjMatrix := by
  let _ := Fintype.ofFinite C
  have hd : ∀ k : C, DifferentiableAt ℝ (fun y ↦ f y k) (fun _ ↦ t) :=
    differentiableAt_pi.mp hdiff
  ext i j; by_cases hij : j = i
  · subst hij
    rw [jacobianMatrix_const_diag_eq_syncDiagDeriv hreg.isHomogeneous hf hd j]
    simp
  · by_cases hedge : G.edge j i
    · rw [jacobianMatrix_const_apply_of_edge hreg hf hd hedge]
      simp [Matrix.one_apply_ne' hij, totalAdjMatrix_apply_of_edge G hedge]
    · rw [jacobianMatrix_const_apply_of_ne_of_not_edge hf hij hedge (hd i)]
      simp [Matrix.one_apply_ne' hij, totalAdjMatrix_apply_of_not_edge G hedge]

/-- If `f` leaves `polydiagonal R ℝ` invariant and is differentiable at `x ∈ polydiagonal R ℝ`,
then `(jacobianMatrix f x).mulVec` leaves `polydiagonal R ℝ` invariant. -/
theorem mapsTo_jacobianMatrix_mulVec_polydiagonal [Fintype C] [DecidableEq C]
    {R : Setoid C} {f : (C → ℝ) → (C → ℝ)} {x : C → ℝ}
    (hinv : Set.MapsTo f (polydiagonal R ℝ) (polydiagonal R ℝ))
    (hx : x ∈ polydiagonal R ℝ) (hf : DifferentiableAt ℝ f x) :
    Set.MapsTo (jacobianMatrix f x).mulVec (polydiagonal R ℝ) (polydiagonal R ℝ) := by
  intro v hv c d hcd
  rw [jacobianMatrix_mulVec_eq_fderiv hf v]
  let g : ℝ → (C → ℝ) := fun s ↦ x + s • v
  have hg : HasDerivAt g v 0 := by
    simpa [g, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hfg : HasDerivAt (f ∘ g) (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by simp [g])
  have hcoord : ∀ i : C, HasDerivAt (fun s ↦ f (g s) i) (fderiv ℝ f x v i) 0 := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : C ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hfg
  have heq : (fun s ↦ f (g s) c) = fun s ↦ f (g s) d := by
    ext s
    have hgs : g s ∈ polydiagonal R ℝ :=
      (polydiagonalSubmodule R ℝ).add_mem hx ((polydiagonalSubmodule R ℝ).smul_mem s hv)
    exact hinv hgs c d hcd
  have hc := hcoord c; rw [heq] at hc; exact hc.unique (hcoord d)

/-- On an edgeless coupled cell network, every equivalence relation on cells is balanced. -/
theorem isBalanced_of_isEmpty_edge (G : CoupledCellNetwork C) [IsEmpty G.Edge] (R : Setoid C) :
    G.IsBalanced R := by
  intro c d _
  have : IsEmpty (G.InputSet c) := ⟨fun e ↦ IsEmpty.false e.1⟩
  have : IsEmpty (G.InputSet d) := ⟨fun e ↦ IsEmpty.false e.1⟩
  exact ⟨⟨Equiv.equivOfIsEmpty _ _, fun e ↦ (IsEmpty.false e).elim⟩,
    fun e ↦ (IsEmpty.false e).elim⟩

/-- Equal polydiagonal sets over a nontrivial phase space `P` come from equal setoids. -/
theorem polydiagonal_inj {R₁ R₂ : Setoid C} {P : Type*} [Nontrivial P] :
    polydiagonal R₁ P = polydiagonal R₂ P ↔ R₁ = R₂ := by
  refine ⟨fun h ↦ Setoid.ext fun c d ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  classical
  have imp_of_sub : ∀ {S₁ S₂ : Setoid C},
      polydiagonal S₂ P ⊆ polydiagonal S₁ P → S₁.r c d → S₂.r c d := by
    intro S₁ S₂ hsub h₁
    let x : C → P := fun j ↦ if S₂.r c j then p else q
    have hx₂ : x ∈ polydiagonal S₂ P := fun u v huv ↦ by
      have : S₂.r c u ↔ S₂.r c v :=
        ⟨fun hcu ↦ S₂.iseqv.trans hcu huv, fun hcv ↦ S₂.iseqv.trans hcv (S₂.iseqv.symm huv)⟩
      simp [x, this]
    have heq : x c = x d := hsub hx₂ c d h₁
    by_contra h₂
    have hc : x c = p := ite_eq_left_iff.mpr fun hc ↦ (hc (S₂.iseqv.refl c)).elim
    have hd : x d = q := ite_eq_right_iff.mpr fun hd ↦ (h₂ hd).elim
    exact hpq (hc.symm.trans (heq.trans hd))
  exact ⟨imp_of_sub h.symm.subset, imp_of_sub h.subset⟩

/-- Over a nontrivial phase space `P`, `polydiagonal R P` is a synchrony subspace iff `R` is
balanced. -/
theorem isSynchronySubspace_polydiagonal_iff (G : CoupledCellNetwork C) {R : Setoid C}
    {P : Type*} [Nontrivial P] :
    G.IsSynchronySubspace (polydiagonal R P) ↔ G.IsBalanced R := by
  refine ⟨?_, fun h ↦ ⟨R, h, rfl⟩⟩
  rintro ⟨R', hbal, heq⟩; rwa [(polydiagonal_inj (P := P)).mp heq]

/-- On a finite regular network over `ℝ`, any `f`-invariant polydiagonal `polydiagonal R ℝ` of an
admissible map `f` is balanced and a synchrony subspace whenever `G` is edgeless or
`G.syncCouplingDeriv f t ≠ 0` at some total-synchrony point `fun _ ↦ t` where `f` is
differentiable. -/
theorem isSynchronySubspace_of_mapsTo_of_syncCouplingDeriv_ne_zero [Finite C] [DecidableEq C]
    {G : CoupledCellNetwork C} (hreg : G.IsRegular) {R : Setoid C}
    {f : (C → ℝ) → (C → ℝ)} (hf : G.IsAdmissible f)
    (hinv : Set.MapsTo f (polydiagonal R ℝ) (polydiagonal R ℝ))
    (hgen : IsEmpty G.Edge ∨
      ∃ t : ℝ, DifferentiableAt ℝ f (fun _ ↦ t) ∧ G.syncCouplingDeriv f t ≠ 0) :
    G.IsBalanced R ∧ G.IsSynchronySubspace (polydiagonal R ℝ) := by
  let _ := Fintype.ofFinite C
  suffices hbal : G.IsBalanced R from ⟨hbal, ⟨R, hbal, rfl⟩⟩
  rcases hgen with hempty | ⟨t, hdiff, hβ⟩
  · exact G.isBalanced_of_isEmpty_edge R
  · have hJ := jacobianMatrix_const_eq_smul_one_add_smul_totalAdjMatrix hreg hf hdiff
    have hmap := mapsTo_jacobianMatrix_mulVec_polydiagonal hinv (const_mem_polydiagonal R t) hdiff
    rw [G.isBalanced_iff_adjMatrix_invariant R]
    intro ξ; obtain ⟨e₀, rfl⟩ := Quotient.exists_rep ξ
    rw [← totalAdjMatrix_eq_adjMatrix_of_edgeRel_all hreg.edgeRel_all e₀]
    intro v hv
    have hjv : (jacobianMatrix f (fun _ ↦ t)).mulVec v ∈ polydiagonal R ℝ := hmap hv
    rw [hJ, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hjv
    have hsub : G.syncCouplingDeriv f t • G.totalAdjMatrix.mulVec v ∈
        polydiagonalSubmodule R ℝ := by
      have h1 : G.syncDiagDeriv f t • v + G.syncCouplingDeriv f t • G.totalAdjMatrix.mulVec v ∈
          polydiagonalSubmodule R ℝ := hjv
      have h2 : G.syncDiagDeriv f t • v ∈ polydiagonalSubmodule R ℝ :=
        (polydiagonalSubmodule R ℝ).smul_mem _ hv
      simpa using (polydiagonalSubmodule R ℝ).sub_mem h1 h2
    simpa [smul_smul, inv_mul_cancel₀ hβ] using
      (polydiagonalSubmodule R ℝ).smul_mem (G.syncCouplingDeriv f t)⁻¹ hsub

/-- General phase-space form on any real normed vector space `P`: an `f`-invariant polydiagonal
`polydiagonal R P` of a `G`-admissible map on a finite regular network `G` is a synchrony
subspace whenever `G` is edgeless or `f` has a nonzero directional coupling derivative at some
total-synchrony point `fun _ ↦ t • v₀`. -/
theorem isSynchronySubspace_polydiagonal_of_mapsTo [Finite C] [DecidableEq C]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : CoupledCellNetwork C} (hreg : G.IsRegular) {R : Setoid C}
    {f : (C → P) → (C → P)} (hf : G.IsAdmissible f)
    (hinv : Set.MapsTo f (polydiagonal R P) (polydiagonal R P))
    (hgen : IsEmpty G.Edge ∨
      ∃ (t : ℝ) (v₀ : P) (e : G.Edge),
        DifferentiableAt ℝ f (fun _ ↦ t • v₀) ∧
        fderiv ℝ (fun y ↦ f y e.head) (fun _ ↦ t • v₀) (Pi.single e.tail v₀) ≠ 0) :
    G.IsBalanced R ∧ G.IsSynchronySubspace (polydiagonal R P) := by
  let _ := Fintype.ofFinite C
  suffices hbal : G.IsBalanced R from ⟨hbal, ⟨R, hbal, rfl⟩⟩
  rcases hgen with hempty | ⟨t, v₀, e, hdiff, hderiv_ne⟩
  · exact G.isBalanced_of_isEmpty_edge R
  · let w : P := fderiv ℝ (fun y ↦ f y e.head) (fun _ ↦ t • v₀) (Pi.single e.tail v₀)
    obtain ⟨φ, -, hφw⟩ := exists_dual_vector ℝ w (norm_ne_zero_iff.mpr hderiv_ne)
    let emb : (C → ℝ) →L[ℝ] (C → P) :=
      ContinuousLinearMap.pi fun j ↦ (ContinuousLinearMap.proj j).smulRight v₀
    let prj : (C → P) →L[ℝ] (C → ℝ) :=
      ContinuousLinearMap.pi fun j ↦ φ.comp (ContinuousLinearMap.proj j)
    let g : (C → ℝ) → (C → ℝ) := fun x ↦ prj (f (emb x))
    have hg_adm : G.IsAdmissible g :=
      ⟨fun c x y hc hin ↦ by
        simp only [g, prj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply]
        exact congrArg φ (hf.domain (by simp [emb, hc]) fun a ↦ by simp [emb, hin a]),
       fun c d β x y hcd hin ↦ by
        simp only [g, prj, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply]
        exact congrArg φ (hf.pullback β (by simp [emb, hcd]) fun a ↦ by simp [emb, hin a])⟩
    have hg_inv : Set.MapsTo g (polydiagonal R ℝ) (polydiagonal R ℝ) := fun x hx c d hcd ↦ by
      have hemb : emb x ∈ polydiagonal R P := fun u v huv ↦ by simp [emb, hx u v huv]
      simp [g, prj, hinv hemb c d hcd]
    have hemb_const : emb (fun _ ↦ t) = fun _ ↦ t • v₀ := by ext j; simp [emb]
    have hg_diff : DifferentiableAt ℝ g (fun _ ↦ t) :=
      prj.differentiableAt.comp (fun _ ↦ t)
        (DifferentiableAt.comp (fun _ ↦ t) (by simpa [hemb_const] using hdiff) emb.differentiableAt)
    have hg_entry : jacobianMatrix g (fun _ ↦ t) e.head e.tail = φ w := by
      have he_single : emb (Pi.single e.tail (1 : ℝ)) = Pi.single e.tail v₀ := by
        ext j; by_cases hj : j = e.tail <;> simp [emb, hj]
      have hd_head : DifferentiableAt ℝ (fun y : C → P ↦ f y e.head) (emb (fun _ ↦ t)) := by
        rw [hemb_const]; exact differentiableAt_pi.mp hdiff e.head
      have hfd : HasFDerivAt (fun x : C → ℝ ↦ g x e.head)
          (φ.comp ((fderiv ℝ (fun y : C → P ↦ f y e.head) (emb (fun _ ↦ t))).comp emb))
          (fun _ ↦ t) :=
        φ.hasFDerivAt.comp (fun _ ↦ t) (hd_head.hasFDerivAt.comp (fun _ ↦ t) emb.hasFDerivAt)
      rw [jacobianMatrix_apply, hfd.fderiv]
      simp [ContinuousLinearMap.comp_apply, he_single, hemb_const, w]
    have hg_sync : G.syncCouplingDeriv g t ≠ 0 := by
      have h1 := jacobianMatrix_const_apply_of_edge hreg hg_adm
        (differentiableAt_pi.mp hg_diff) e.2
      rw [Edge.tail_def, Edge.head_def] at hg_entry
      rw [← h1, hg_entry, hφw]
      exact RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hderiv_ne)
    exact (isSynchronySubspace_of_mapsTo_of_syncCouplingDeriv_ne_zero hreg hg_adm hg_inv
      (Or.inr ⟨t, hg_diff, hg_sync⟩)).1

/-- Any linear combination `a • id + b • G.totalAdjMatrix.mulVec` is `G`-admissible. -/
theorem isAdmissible_smul_id_add_smul_totalAdjMatrix [Fintype C]
    (G : CoupledCellNetwork C) (a b : ℝ) :
    G.IsAdmissible (fun x : C → ℝ ↦ a • x + b • G.totalAdjMatrix.mulVec x) :=
  (G.admissibleSubmodule ℝ).add_mem
    ((G.admissibleSubmodule ℝ).smul_mem a G.isAdmissible_id)
    ((G.admissibleSubmodule ℝ).smul_mem b G.isAdmissible_totalAdjMatrix_mulVec)

/-- On a finite network with at least one edge, the coupling derivative of
`x ↦ a • x + b • G.totalAdjMatrix.mulVec x` equals `b`. -/
theorem syncCouplingDeriv_smul_id_add_smul_totalAdjMatrix [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) [hne : Nonempty G.Edge] (a b t : ℝ) :
    G.syncCouplingDeriv (fun x : C → ℝ ↦ a • x + b • G.totalAdjMatrix.mulVec x) t = b := by
  let e₀ : G.Edge := Classical.choice hne
  have hsub : G.syncCouplingDeriv (fun x : C → ℝ ↦ a • x + b • G.totalAdjMatrix.mulVec x) t =
      jacobianMatrix (fun x : C → ℝ ↦ a • x + b • G.totalAdjMatrix.mulVec x)
        (fun _ ↦ t) e₀.head e₀.tail := by
    classical simp [syncCouplingDeriv, hne, e₀]
  rw [hsub, jacobianMatrix_apply]
  let L : (C → ℝ) →L[ℝ] ℝ :=
    a • ContinuousLinearMap.proj e₀.head +
      b • ∑ k : C, G.totalAdjMatrix e₀.head k • ContinuousLinearMap.proj k
  have hL : (fun y : C → ℝ ↦ (a • y + b • G.totalAdjMatrix.mulVec y) e₀.head) = L := by
    ext y; simp [L, Matrix.mulVec, dotProduct]
  rw [hL, L.fderiv]
  have hne_ht : e₀.tail ≠ e₀.head := e₀.tail_ne_head
  have hedge₀ : G.edge e₀.tail e₀.head := e₀.2
  simp [L, Pi.single_apply, hne_ht.symm, totalAdjMatrix_apply_of_edge G hedge₀]

/-- Topological genericity on linear admissible maps `(a, b) ↦ a • id + b • A`: when `G.Edge`
is nonempty, the locus `syncCouplingDeriv ≠ 0` is open and dense in `ℝ × ℝ`. -/
theorem isOpen_dense_linearAdmissible_syncCouplingDeriv_ne_zero [Fintype C] [DecidableEq C]
    (G : CoupledCellNetwork C) [Nonempty G.Edge] (t : ℝ) :
    IsOpen {p : ℝ × ℝ |
      G.syncCouplingDeriv (fun x : C → ℝ ↦ p.1 • x + p.2 • G.totalAdjMatrix.mulVec x) t ≠ 0} ∧
    Dense {p : ℝ × ℝ |
      G.syncCouplingDeriv (fun x : C → ℝ ↦ p.1 • x + p.2 • G.totalAdjMatrix.mulVec x) t ≠ 0} := by
  have hset : {p : ℝ × ℝ |
      G.syncCouplingDeriv (fun x : C → ℝ ↦ p.1 • x + p.2 • G.totalAdjMatrix.mulVec x) t ≠ 0} =
      {p : ℝ × ℝ | p.2 ≠ 0} := by
    ext ⟨a, b⟩; simp [syncCouplingDeriv_smul_id_add_smul_totalAdjMatrix]
  rw [hset]
  refine ⟨isOpen_ne.preimage continuous_snd, fun ⟨a, b⟩ ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  by_cases hb : b = 0
  · subst hb
    refine ⟨(a, ε / 2), (half_pos hε).ne', ?_⟩
    rw [Prod.dist_eq]; simp [abs_of_pos hε, half_lt_self hε, hε]
  · exact ⟨(a, b), hb, by simp [hε]⟩

end CoupledCellNetwork

end JacobianAndPolydiagonal

namespace CoupledCellNetwork

section SymmetriesAndExotic

variable {C : Type u}

/-- A permutation `γ : Equiv.Perm C` is a network automorphism of `G` if it preserves directed
edges, cell equivalence classes, and edge equivalence classes. -/
def IsAut (G : CoupledCellNetwork C) (γ : Equiv.Perm C) : Prop :=
  (∀ c d, G.edge c d ↔ G.edge (γ c) (γ d)) ∧
  (∀ c, G.cellRel.r c (γ c)) ∧
  (∀ (c d : C) (h₁ : G.edge c d) (h₂ : G.edge (γ c) (γ d)),
    G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(γ c, γ d), h₂⟩)

@[grind =]
theorem isAut_iff (G : CoupledCellNetwork C) (γ : Equiv.Perm C) :
    G.IsAut γ ↔
      (∀ c d, G.edge c d ↔ G.edge (γ c) (γ d)) ∧
      (∀ c, G.cellRel.r c (γ c)) ∧
      (∀ (c d : C) (h₁ : G.edge c d) (h₂ : G.edge (γ c) (γ d)),
        G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(γ c, γ d), h₂⟩) := Iff.rfl

theorem isAut_one (G : CoupledCellNetwork C) : G.IsAut 1 :=
  ⟨fun _ _ ↦ Iff.rfl, fun c ↦ G.cellRel.iseqv.refl c, fun _ _ h₁ _ ↦ G.edgeRel.iseqv.refl ⟨_, h₁⟩⟩

theorem IsAut.mul {G : CoupledCellNetwork C} {γ₁ γ₂ : Equiv.Perm C}
    (h₁ : G.IsAut γ₁) (h₂ : G.IsAut γ₂) : G.IsAut (γ₁ * γ₂) :=
  ⟨fun c d ↦ (h₂.1 c d).trans (h₁.1 (γ₂ c) (γ₂ d)),
   fun c ↦ G.cellRel.iseqv.trans (h₂.2.1 c) (h₁.2.1 (γ₂ c)),
   fun c d hc hc' ↦ G.edgeRel.iseqv.trans (h₂.2.2 c d hc ((h₂.1 c d).mp hc))
     (h₁.2.2 (γ₂ c) (γ₂ d) ((h₂.1 c d).mp hc) hc')⟩

theorem IsAut.inv {G : CoupledCellNetwork C} {γ : Equiv.Perm C} (h : G.IsAut γ) :
    G.IsAut γ⁻¹ := by
  refine ⟨fun c d ↦ ?_, fun c ↦ ?_, fun c d hc hc' ↦ ?_⟩
  · conv_lhs => rw [← (by simp : γ (γ⁻¹ c) = c), ← (by simp : γ (γ⁻¹ d) = d)]
    exact (h.1 (γ⁻¹ c) (γ⁻¹ d)).symm
  · have hc : G.cellRel.r (γ⁻¹ c) c := by simpa using h.2.1 (γ⁻¹ c)
    exact G.cellRel.iseqv.symm hc
  · have h' : G.edge (γ (γ⁻¹ c)) (γ (γ⁻¹ d)) := by simpa using hc
    have her := h.2.2 (γ⁻¹ c) (γ⁻¹ d) hc' h'
    have heq : (⟨(γ (γ⁻¹ c), γ (γ⁻¹ d)), h'⟩ : G.Edge) = ⟨(c, d), hc⟩ :=
      Edge.ext (by simp) (by simp)
    rw [heq] at her; exact G.edgeRel.iseqv.symm her

/-- Input-set bijection `B(c, γ c)` induced by a network automorphism `γ`. -/
def IsAut.inputEquiv {G : CoupledCellNetwork C} {γ : Equiv.Perm C} (hγ : G.IsAut γ) (c : C) :
    G.InputEquiv c (γ c) where
  toEquiv :=
    { toFun := fun e ↦ ⟨⟨(γ e.1.1.1, γ c), (hγ.1 e.1.1.1 c).mp (G.inputSetEquiv c e).2⟩, rfl⟩
      invFun := fun e ↦
        ⟨⟨(γ⁻¹ e.1.1.1, c), by
          simpa using (hγ.inv.1 e.1.1.1 (γ c)).mp (G.inputSetEquiv (γ c) e).2⟩, rfl⟩
      left_inv := fun e ↦ Subtype.ext (Edge.ext (by simp [Edge.tail_def]) e.2.symm)
      right_inv := fun e ↦ Subtype.ext (Edge.ext (by simp [Edge.tail_def]) e.2.symm) }
  rel_edge a := by
    have ha : G.edge a.1.1.1 c := (G.inputSetEquiv c a).2
    have hrel := G.edgeRel.iseqv.symm (hγ.2.2 a.1.1.1 c ha ((hγ.1 a.1.1.1 c).mp ha))
    have heq : (⟨(a.1.1.1, c), ha⟩ : G.Edge) = a.1 := Edge.ext rfl a.2.symm
    rwa [heq] at hrel

@[simp] theorem IsAut.inputEquiv_tail {G : CoupledCellNetwork C} {γ : Equiv.Perm C} (hγ : G.IsAut γ)
    (c : C) (e : G.InputSet c) : (hγ.inputEquiv c e).1.1.1 = γ e.1.1.1 := rfl

@[simp] theorem isAut_ofSimpleGraph_iff (S : SimpleGraph C) (γ : Equiv.Perm C) :
    (ofSimpleGraph S).IsAut γ ↔ ∀ c d, S.Adj c d ↔ S.Adj (γ c) (γ d) := by simp [IsAut]

@[simp] theorem isAut_ofEdgeColoring_iff {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) (γ : Equiv.Perm C) :
    (ofEdgeColoring color loopless).IsAut γ ↔ ∀ c d, color c d = color (γ c) (γ d) := by
  refine ⟨fun ⟨hedge, _, hrel⟩ c d ↦ ?_,
    fun h ↦ ⟨fun c d ↦ by simp [h c d], fun _ ↦ trivial, fun c d _ _ ↦ by simp [h c d]⟩⟩
  by_cases h : (color c d).isSome
  · exact hrel c d h ((hedge c d).mp h)
  · have h' : ¬ (color (γ c) (γ d)).isSome := fun hc ↦ h ((hedge c d).mpr hc)
    rw [Option.not_isSome_iff_eq_none.mp h, Option.not_isSome_iff_eq_none.mp h']

/-- The symmetry group `Aut(G)` of all network automorphisms of `G`. -/
def autSubgroup (G : CoupledCellNetwork C) : Subgroup (Equiv.Perm C) where
  carrier := {γ | G.IsAut γ}
  one_mem' := G.isAut_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' h := h.inv

@[simp, grind =] theorem mem_autSubgroup_iff (G : CoupledCellNetwork C) (γ : Equiv.Perm C) :
    γ ∈ G.autSubgroup ↔ G.IsAut γ := Iff.rfl

/-- The orbit equivalence relation `⋈_H` on cells induced by `H : Subgroup (Equiv.Perm C)`. -/
def orbitSetoid (H : Subgroup (Equiv.Perm C)) : Setoid C where
  r c d := ∃ γ ∈ H, γ c = d
  iseqv :=
    ⟨fun c ↦ ⟨1, H.one_mem, rfl⟩,
     fun {_ _} ⟨γ, hγ, hcd⟩ ↦ ⟨γ⁻¹, H.inv_mem hγ, by simp [← hcd]⟩,
     fun ⟨γ₁, h₁, hcd⟩ ⟨γ₂, h₂, hde⟩ ↦ ⟨γ₂ * γ₁, H.mul_mem h₂ h₁, by simp [hcd, hde]⟩⟩

theorem orbitSetoid_def (H : Subgroup (Equiv.Perm C)) :
    (orbitSetoid H).r = fun c d ↦ ∃ γ ∈ H, γ c = d := rfl

@[simp] theorem orbitSetoid_rel_iff (H : Subgroup (Equiv.Perm C)) (c d : C) :
    (orbitSetoid H).r c d ↔ ∃ γ ∈ H, γ c = d := Iff.rfl

/-- The fixed-point subspace `Fix(H) = {x : C → P | ∀ γ ∈ H, ∀ c, x (γ c) = x c}`. -/
def fixedPointSet (H : Subgroup (Equiv.Perm C)) (P : Type*) : Set (C → P) :=
  {x | ∀ γ ∈ H, ∀ c, x (γ c) = x c}

theorem fixedPointSet_def (H : Subgroup (Equiv.Perm C)) (P : Type*) :
    fixedPointSet H P = {x | ∀ γ ∈ H, ∀ c, x (γ c) = x c} := rfl

@[simp, grind =] theorem mem_fixedPointSet_iff (H : Subgroup (Equiv.Perm C)) {P : Type*}
    (x : C → P) : x ∈ fixedPointSet H P ↔ ∀ γ ∈ H, ∀ c, x (γ c) = x c := Iff.rfl

theorem mem_fixedPointSet_iff_comp_inv (H : Subgroup (Equiv.Perm C)) {P : Type*} (x : C → P) :
    x ∈ fixedPointSet H P ↔ ∀ γ ∈ H, (fun c ↦ x (γ⁻¹ c)) = x := by
  refine ⟨fun h γ hγ ↦ funext fun c ↦ h γ⁻¹ (H.inv_mem hγ) c, fun h γ hγ c ↦ ?_⟩
  simpa using congrFun (h γ⁻¹ (H.inv_mem hγ)) c

/-- `polydiagonal (orbitSetoid H) P` coincides with `fixedPointSet H P`. -/
theorem polydiagonal_orbitSetoid_eq_fixedPointSet (H : Subgroup (Equiv.Perm C)) (P : Type*) :
    polydiagonal (orbitSetoid H) P = fixedPointSet H P := by
  ext x
  refine ⟨fun hx γ hγ c ↦ (hx c (γ c) ⟨γ, hγ, rfl⟩).symm, fun hx c d ↦ ?_⟩
  rintro ⟨γ, hγ, rfl⟩; exact (hx γ hγ c).symm

/-- Every subgroup `H` of network automorphisms of `G` induces a balanced orbit relation. -/
theorem isBalanced_orbitSetoid (G : CoupledCellNetwork C) {H : Subgroup (Equiv.Perm C)}
    (hH : ∀ γ ∈ H, G.IsAut γ) : G.IsBalanced (orbitSetoid H) := by
  rintro c _ ⟨γ, hγ, rfl⟩; exact ⟨(hH γ hγ).inputEquiv c, fun _ ↦ ⟨γ, hγ, rfl⟩⟩

/-- For every subgroup `H` of automorphisms of `G`, `fixedPointSet H P` is a synchrony
subspace. -/
theorem isSynchronySubspace_fixedPointSet (G : CoupledCellNetwork C)
    {H : Subgroup (Equiv.Perm C)} (hH : ∀ γ ∈ H, G.IsAut γ) (P : Type*) :
    G.IsSynchronySubspace (fixedPointSet H P) :=
  ⟨orbitSetoid H, G.isBalanced_orbitSetoid hH,
    (polydiagonal_orbitSetoid_eq_fixedPointSet H P).symm⟩

/-- Every subgroup `H` of `G.autSubgroup` induces a balanced orbit relation. -/
theorem isBalanced_orbitSetoid_autSubgroup (G : CoupledCellNetwork C)
    (H : Subgroup G.autSubgroup) : G.IsBalanced (orbitSetoid (H.map G.autSubgroup.subtype)) := by
  refine G.isBalanced_orbitSetoid ?_; rintro _ ⟨⟨γ, hγ⟩, -, rfl⟩; exact hγ

/-- A balanced equivalence relation `R` on `G` is exotic if `R ≠ orbitSetoid H` for every
subgroup `H` of network automorphisms of `G`. -/
def IsExotic (G : CoupledCellNetwork C) (R : Setoid C) : Prop :=
  G.IsBalanced R ∧ ¬ ∃ H : Subgroup (Equiv.Perm C), (∀ γ ∈ H, G.IsAut γ) ∧ R = orbitSetoid H

@[simp, grind =] theorem isExotic_iff (G : CoupledCellNetwork C) (R : Setoid C) :
    G.IsExotic R ↔
      G.IsBalanced R ∧ ¬ ∃ H : Subgroup (Equiv.Perm C), (∀ γ ∈ H, G.IsAut γ) ∧ R = orbitSetoid H :=
  Iff.rfl

theorem isExotic_iff_autSubgroup (G : CoupledCellNetwork C) (R : Setoid C) :
    G.IsExotic R ↔ G.IsBalanced R ∧
      ¬ ∃ H : Subgroup G.autSubgroup, R = orbitSetoid (H.map G.autSubgroup.subtype) := by
  refine and_congr_right fun _ ↦ not_congr ⟨?_, ?_⟩
  · rintro ⟨H, hH, hR⟩
    refine ⟨H.comap G.autSubgroup.subtype, hR.trans (Setoid.ext fun c d ↦ ⟨?_, ?_⟩)⟩
    · rintro ⟨γ, hγ, hcd⟩; exact ⟨γ, ⟨⟨γ, hH γ hγ⟩, hγ, rfl⟩, hcd⟩
    · rintro ⟨_, ⟨⟨γ, _⟩, hγ, rfl⟩, hcd⟩; exact ⟨γ, hγ, hcd⟩
  · rintro ⟨H, hR⟩
    refine ⟨H.map G.autSubgroup.subtype, ?_, hR⟩; rintro _ ⟨⟨γ, hγ⟩, -, rfl⟩; exact hγ

/-- A balanced relation `R` is non-exotic iff every `R`-equivalent pair `(c, d)` is linked by an
automorphism of `G` preserving all `R`-classes. -/
theorem not_isExotic_iff_forall_exists_aut {G : CoupledCellNetwork C} {R : Setoid C}
    (hbal : G.IsBalanced R) :
    ¬ G.IsExotic R ↔
      ∀ c d, R.r c d → ∃ γ : Equiv.Perm C, G.IsAut γ ∧ (∀ x, R.r x (γ x)) ∧ γ c = d := by
  rw [isExotic_iff, not_and, Classical.not_not]
  constructor
  · intro h c d hcd
    obtain ⟨H, hH, hR⟩ := h hbal; rw [hR] at hcd; obtain ⟨γ, hγ, hγcd⟩ := hcd
    exact ⟨γ, hH γ hγ, fun x ↦ by rw [hR]; exact ⟨γ, hγ, rfl⟩, hγcd⟩
  · intro h _
    let H : Subgroup (Equiv.Perm C) :=
      { carrier := {γ | G.IsAut γ ∧ ∀ x, R.r x (γ x)}
        one_mem' := ⟨G.isAut_one, fun x ↦ R.iseqv.refl x⟩
        mul_mem' := fun {γ₁ γ₂} h₁ h₂ ↦
          ⟨h₁.1.mul h₂.1, fun x ↦ R.iseqv.trans (h₂.2 x) (h₁.2 (γ₂ x))⟩
        inv_mem' := fun {γ} hγ ↦ ⟨hγ.1.inv, fun x ↦
          R.iseqv.symm (by simpa using hγ.2 (γ⁻¹ x))⟩ }
    refine ⟨H, fun _ hγ ↦ hγ.1, Setoid.ext fun c d ↦ ⟨fun hcd ↦ ?_, ?_⟩⟩
    · obtain ⟨γ, hAut, hpres, hγcd⟩ := h c d hcd; exact ⟨γ, ⟨hAut, hpres⟩, hγcd⟩
    · rintro ⟨γ, ⟨-, hpres⟩, rfl⟩; exact hpres c

/-- Balancedness criterion for finite `ofSimpleGraph` networks via per-class neighbor counts. -/
theorem isBalanced_ofSimpleGraph_iff [Fintype C] (S : SimpleGraph C) [DecidableRel S.Adj]
    (R : Setoid C) [DecidableRel R.r] :
    (ofSimpleGraph S).IsBalanced R ↔
      ∀ c d, R.r c d → ∀ u : C,
        (Finset.univ.filter fun v : C ↦ S.Adj v c ∧ R.r v u).card =
        (Finset.univ.filter fun v : C ↦ S.Adj v d ∧ R.r v u).card := by
  let color : C → C → Option Unit := fun u v ↦ if S.Adj u v then some () else none
  have hloop : ∀ c, color c c = none := fun c ↦ by simp [color]
  have heqG : ofSimpleGraph S = ofEdgeColoring color hloop := by
    refine ext (fun c d ↦ by simp [color]) (fun _ _ ↦ by simp) fun c₁ d₁ c₂ d₂ h₁ h₂ _ _ ↦ ?_
    change S.Adj c₁ d₁ at h₁; change S.Adj c₂ d₂ at h₂; simp [color, h₁, h₂]
  rw [heqG, isBalanced_ofEdgeColoring_iff]; simp [color]

end SymmetriesAndExotic

end CoupledCellNetwork

section RingNetwork

open scoped Fin.CommRing Fin.NatCast Fin.IntCast

/-- Cyclic rotation `x ↦ x + s` on `Fin n`. -/
def rotPerm {n : ℕ} (s : Fin n) : Equiv.Perm (Fin n) where
  toFun x := x + s
  invFun x := x - s
  left_inv x := by have : NeZero n := ⟨s.pos.ne'⟩; exact add_sub_cancel_right x s
  right_inv x := by have : NeZero n := ⟨s.pos.ne'⟩; exact sub_add_cancel x s

@[simp, grind =] theorem rotPerm_apply {n : ℕ} (s x : Fin n) : rotPerm s x = x + s := rfl

@[simp] theorem rotPerm_zero {n : ℕ} [NeZero n] : rotPerm (0 : Fin n) = 1 :=
  Equiv.ext fun x ↦ by simp

theorem rotPerm_mul {n : ℕ} (s₁ s₂ : Fin n) : rotPerm s₁ * rotPerm s₂ = rotPerm (s₂ + s₁) := by
  have : NeZero n := ⟨s₁.pos.ne'⟩; exact Equiv.ext fun x ↦ by simp [add_assoc]

@[simp] theorem rotPerm_inv {n : ℕ} [NeZero n] (s : Fin n) : (rotPerm s)⁻¹ = rotPerm (-s) :=
  Equiv.ext fun x ↦ sub_eq_add_neg x s

/-- Dihedral reflection `x ↦ a - x` on `Fin n`. -/
def reflPerm {n : ℕ} (a : Fin n) : Equiv.Perm (Fin n) where
  toFun x := a - x
  invFun x := a - x
  left_inv x := by have : NeZero n := ⟨a.pos.ne'⟩; exact sub_sub_cancel a x
  right_inv x := by have : NeZero n := ⟨a.pos.ne'⟩; exact sub_sub_cancel a x

@[simp, grind =] theorem reflPerm_apply {n : ℕ} (a x : Fin n) : reflPerm a x = a - x := rfl

@[simp] theorem reflPerm_inv {n : ℕ} (a : Fin n) : (reflPerm a)⁻¹ = reflPerm a := rfl

/-- A permutation of `Fin n` is dihedral if it is `rotPerm s` or `reflPerm a`. -/
def IsDihedralPerm {n : ℕ} (γ : Equiv.Perm (Fin n)) : Prop :=
  (∃ s : Fin n, γ = rotPerm s) ∨ (∃ a : Fin n, γ = reflPerm a)

@[simp, grind =] theorem isDihedralPerm_iff {n : ℕ} (γ : Equiv.Perm (Fin n)) :
    IsDihedralPerm γ ↔ (∃ s : Fin n, γ = rotPerm s) ∨ (∃ a : Fin n, γ = reflPerm a) := Iff.rfl

/-- The dihedral permutation subgroup `D_n ≤ Equiv.Perm (Fin n)`. -/
def dihedralSubgroup (n : ℕ) [NeZero n] : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {γ | IsDihedralPerm γ}
  one_mem' := Or.inl ⟨0, rotPerm_zero.symm⟩
  mul_mem' {γ₁ γ₂} h₁ h₂ := by
    rcases h₁ with ⟨s₁, rfl⟩ | ⟨a₁, rfl⟩ <;> rcases h₂ with ⟨s₂, rfl⟩ | ⟨a₂, rfl⟩
    · exact Or.inl ⟨s₂ + s₁, rotPerm_mul s₁ s₂⟩
    · exact Or.inr ⟨a₂ + s₁, Equiv.ext fun x ↦ by simp; ring⟩
    · exact Or.inr ⟨a₁ - s₂, Equiv.ext fun x ↦ by simp; ring⟩
    · exact Or.inl ⟨a₁ - a₂, Equiv.ext fun x ↦ by simp; ring⟩
  inv_mem' {γ} h := by
    rcases h with ⟨s, rfl⟩ | ⟨a, rfl⟩
    · exact Or.inl ⟨-s, rotPerm_inv s⟩
    · exact Or.inr ⟨a, rfl⟩

@[simp, grind =] theorem mem_dihedralSubgroup_iff {n : ℕ} [NeZero n] (γ : Equiv.Perm (Fin n)) :
    γ ∈ dihedralSubgroup n ↔ IsDihedralPerm γ := Iff.rfl

private lemma rotPerm_one_pow {n : ℕ} [NeZero n] (k : ℕ) :
    (rotPerm (1 : Fin n)) ^ k = rotPerm (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, rotPerm_mul]; congr 1; push_cast; ring

/-- `dihedralSubgroup n` is generated by `rotPerm 1` and `reflPerm 0`. -/
theorem dihedralSubgroup_eq_closure (n : ℕ) [NeZero n] :
    dihedralSubgroup n = Subgroup.closure {rotPerm (1 : Fin n), reflPerm (0 : Fin n)} := by
  refine le_antisymm ?_ ((Subgroup.closure_le (dihedralSubgroup n)).mpr ?_)
  · intro γ hγ; rcases hγ with ⟨s, rfl⟩ | ⟨a, rfl⟩
    · have hs : rotPerm s = (rotPerm (1 : Fin n)) ^ s.val := by
        rw [rotPerm_one_pow, Fin.cast_val_eq_self]
      rw [hs]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) s.val
    · have ha : reflPerm a = (rotPerm (1 : Fin n)) ^ a.val * reflPerm (0 : Fin n) := by
        rw [rotPerm_one_pow, Fin.cast_val_eq_self]; exact Equiv.ext fun x ↦ by simp; ring
      rw [ha]; exact Subgroup.mul_mem _
        (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) a.val)
        (Subgroup.subset_closure (by simp))
  · intro γ hγ; rcases Set.mem_insert_iff.mp hγ with rfl | hγ
    · exact Or.inl ⟨1, rfl⟩
    · rw [Set.mem_singleton_iff.mp hγ]; exact Or.inr ⟨0, rfl⟩

/-- The regular nearest-neighbor ring coupled cell network on `Fin n`. -/
def ringNetwork (n : ℕ) : CoupledCellNetwork (Fin n) :=
  CoupledCellNetwork.ofSimpleGraph (SimpleGraph.cycleGraph n)

theorem ringNetwork_def (n : ℕ) :
    ringNetwork n = CoupledCellNetwork.ofSimpleGraph (SimpleGraph.cycleGraph n) := rfl

theorem isBidirected_ringNetwork (n : ℕ) : (ringNetwork n).IsBidirected :=
  CoupledCellNetwork.isBidirected_ofSimpleGraph _

/-- For `3 ≤ n`, `ringNetwork n` is a regular coupled cell network of degree `2`. -/
theorem isRegular_ringNetwork {n : ℕ} (hn : 3 ≤ n) : (ringNetwork n).IsRegular := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn; rw [Nat.add_comm] at hm; subst hm
  rw [ringNetwork, CoupledCellNetwork.isRegular_ofSimpleGraph_iff]; intro c d
  rw [SimpleGraph.cycleGraph_degree_three_le, SimpleGraph.cycleGraph_degree_three_le]

/-- Three-class coloring on `Fin 4` with fibers `{0, 1}`, `{2}`, and `{3}`. -/
def unbalancedRing4Color (i : Fin 4) : Fin 3 :=
  if i = 0 ∨ i = 1 then 0 else if i = 2 then 1 else 2

/-- Equivalence relation `{{0, 1}, {2}, {3}}` on `Fin 4`. -/
def unbalancedRing4Setoid : Setoid (Fin 4) := Setoid.ker unbalancedRing4Color

/-- Decidability of `unbalancedRing4Setoid`. -/
instance instDecidableRelUnbalancedRing4Setoid : DecidableRel unbalancedRing4Setoid.r :=
  fun i j ↦ inferInstanceAs (Decidable (unbalancedRing4Color i = unbalancedRing4Color j))

/-- Sharpness witness for `syncCouplingDeriv ≠ 0`: at `b = 0`, `0` is `(ringNetwork 4)`-admissible
and leaves `polydiagonal unbalancedRing4Setoid ℝ` invariant, yet that polydiagonal is not a
synchrony subspace of `ringNetwork 4`. -/
theorem not_isSynchronySubspace_zero_map_witness :
    (ringNetwork 4).IsRegular ∧
    (ringNetwork 4).IsAdmissible (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ)) ∧
    Set.MapsTo (0 : (Fin 4 → ℝ) → (Fin 4 → ℝ))
      (CoupledCellNetwork.polydiagonal unbalancedRing4Setoid ℝ)
      (CoupledCellNetwork.polydiagonal unbalancedRing4Setoid ℝ) ∧
    ¬ (ringNetwork 4).IsSynchronySubspace
      (CoupledCellNetwork.polydiagonal unbalancedRing4Setoid ℝ) := by
  refine ⟨isRegular_ringNetwork (by omega), ((ringNetwork 4).admissibleSubmodule ℝ).zero_mem,
    fun _ _ _ _ _ ↦ rfl, ?_⟩
  rw [CoupledCellNetwork.isSynchronySubspace_polydiagonal_iff, ringNetwork,
    CoupledCellNetwork.isBalanced_ofSimpleGraph_iff]
  intro hbal
  exact absurd (hbal 0 1 rfl 2) (by decide)

private lemma fin_val_one_of_two_le {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < n)

private lemma fin_val_two_of_three_le {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (2 : Fin n).val = 2 := by change 2 % n = 2; exact Nat.mod_eq_of_lt (by omega : (2 : ℕ) < n)

private lemma two_ne_zero_fin {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n) ≠ 0 := by
  intro h; have hv := congrArg Fin.val h; rw [fin_val_two_of_three_le hn] at hv; simp at hv

private lemma ringNetwork_edge_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) (u v : Fin n) :
    (ringNetwork n).edge u v ↔ u - v = 1 ∨ v - u = 1 := by
  rw [ringNetwork, CoupledCellNetwork.ofSimpleGraph_edge, SimpleGraph.cycleGraph_adj']
  have h1 : ∀ w : Fin n, w.val = 1 ↔ w = 1 := fun w ↦ by
    rw [Fin.ext_iff, fin_val_one_of_two_le hn]
  simp [h1]

/-- Every cyclic rotation `rotPerm s` is an automorphism of `ringNetwork n`. -/
theorem isAut_ringNetwork_rotPerm {n : ℕ} (s : Fin n) : (ringNetwork n).IsAut (rotPerm s) := by
  have : NeZero n := ⟨s.pos.ne'⟩
  rw [ringNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff]; intro c d
  simp only [SimpleGraph.cycleGraph_adj', rotPerm_apply]
  have h1 : c + s - (d + s) = c - d := by ring
  have h2 : d + s - (c + s) = d - c := by ring
  rw [h1, h2]

/-- Every dihedral reflection `reflPerm a` is an automorphism of `ringNetwork n`. -/
theorem isAut_ringNetwork_reflPerm {n : ℕ} (a : Fin n) : (ringNetwork n).IsAut (reflPerm a) := by
  have : NeZero n := ⟨a.pos.ne'⟩
  rw [ringNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff]; intro c d
  simp only [SimpleGraph.cycleGraph_adj', reflPerm_apply]
  have h1 : a - c - (a - d) = d - c := by ring
  have h2 : a - d - (a - c) = c - d := by ring
  rw [h1, h2, or_comm]

/-- For `3 ≤ n`, the automorphisms of `ringNetwork n` are precisely the dihedral permutations. -/
theorem isAut_ringNetwork_iff {n : ℕ} (hn : 3 ≤ n) (γ : Equiv.Perm (Fin n)) :
    (ringNetwork n).IsAut γ ↔ IsDihedralPerm γ := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hAut ↦ ?_, fun hD ↦ ?_⟩
  · have hadj : ∀ u v : Fin n, (u - v = 1 ∨ v - u = 1) ↔
        (γ u - γ v = 1 ∨ γ v - γ u = 1) := fun u v ↦ by
      rw [← ringNetwork_edge_iff (by omega), ← ringNetwork_edge_iff (by omega)]; exact hAut.1 u v
    have hkne : ∀ k : ℕ, ((k + 2 : ℕ) : Fin n) ≠ (k : Fin n) := fun k hk ↦
      two_ne_zero_fin hn <|
        calc (2 : Fin n) = ((k + 2 : ℕ) : Fin n) - (k : Fin n) := by push_cast; ring
          _ = 0 := sub_eq_zero.mpr hk
    rcases (hadj 1 0).mp (Or.inl (by ring)) with hrot | hrefl
    · refine Or.inl ⟨γ 0, ?_⟩
      have hstep : ∀ k : ℕ, γ (k : Fin n) = (k : Fin n) + γ 0 ∧
          γ ((k + 1 : ℕ) : Fin n) = ((k + 1 : ℕ) : Fin n) + γ 0 := by
        intro k; induction k with
        | zero => exact ⟨by simp, by simpa [add_comm] using eq_add_of_sub_eq hrot⟩
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          rcases (hadj ((k + 2 : ℕ) : Fin n) ((k + 1 : ℕ) : Fin n)).mp
              (Or.inl (by push_cast; ring)) with hp | hm
          · rw [eq_add_of_sub_eq hp, ih.2]; push_cast; ring
          · refine False.elim (hkne k (γ.injective ?_))
            have hsub : γ ((k + 2 : ℕ) : Fin n) = γ ((k + 1 : ℕ) : Fin n) - 1 := by
              have := eq_add_of_sub_eq hm
              calc γ ((k + 2 : ℕ) : Fin n) = (1 + γ ((k + 2 : ℕ) : Fin n)) - 1 := by ring
                _ = γ ((k + 1 : ℕ) : Fin n) - 1 := by rw [← this]
            rw [hsub, ih.2, ih.1]; push_cast; ring
      exact Equiv.ext fun x ↦ by simpa [Fin.cast_val_eq_self] using (hstep x.val).1
    · refine Or.inr ⟨γ 0, ?_⟩
      have hstep : ∀ k : ℕ, γ (k : Fin n) = γ 0 - (k : Fin n) ∧
          γ ((k + 1 : ℕ) : Fin n) = γ 0 - ((k + 1 : ℕ) : Fin n) := by
        intro k; induction k with
        | zero =>
          refine ⟨by simp, ?_⟩
          have : γ 1 = γ 0 - 1 := by
            have := eq_add_of_sub_eq hrefl
            calc γ 1 = (1 + γ 1) - 1 := by ring
              _ = γ 0 - 1 := by rw [← this]
          simpa using this
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          rcases (hadj ((k + 2 : ℕ) : Fin n) ((k + 1 : ℕ) : Fin n)).mp
              (Or.inl (by push_cast; ring)) with hp | hm
          · refine False.elim (hkne k (γ.injective ?_))
            rw [eq_add_of_sub_eq hp, ih.2, ih.1]; push_cast; ring
          · have hsub : γ ((k + 2 : ℕ) : Fin n) = γ ((k + 1 : ℕ) : Fin n) - 1 := by
              have := eq_add_of_sub_eq hm
              calc γ ((k + 2 : ℕ) : Fin n) = (1 + γ ((k + 2 : ℕ) : Fin n)) - 1 := by ring
                _ = γ ((k + 1 : ℕ) : Fin n) - 1 := by rw [← this]
            rw [hsub, ih.2]; push_cast; ring
      exact Equiv.ext fun x ↦ by simpa [Fin.cast_val_eq_self] using (hstep x.val).1
  · rcases hD with ⟨s, rfl⟩ | ⟨a, rfl⟩
    · exact isAut_ringNetwork_rotPerm s
    · exact isAut_ringNetwork_reflPerm a

theorem autSubgroup_ringNetwork_eq_dihedralSubgroup {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (ringNetwork n).autSubgroup = dihedralSubgroup n := by ext γ; exact isAut_ringNetwork_iff hn γ

/-- For `3 ≤ n`, `(ringNetwork n).autSubgroup` has cardinality `2 * n`. -/
theorem card_autSubgroup_ringNetwork {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (ringNetwork n).autSubgroup = 2 * n := by
  have : NeZero n := ⟨by omega⟩
  have hdisj : ∀ s a : Fin n, rotPerm s ≠ reflPerm a := fun s a h ↦ by
    have h0 : s = a := by simpa using congrArg (fun γ : Equiv.Perm (Fin n) ↦ γ 0) h
    have h1 : 1 + s = a - 1 := by simpa using congrArg (fun γ : Equiv.Perm (Fin n) ↦ γ 1) h
    subst h0
    exact two_ne_zero_fin hn <|
      calc (2 : Fin n) = (1 + s) - (s - 1) := by ring
        _ = 0 := sub_eq_zero.mpr h1
  let e : Fin n ⊕ Fin n ≃ (ringNetwork n).autSubgroup :=
    { toFun := fun x ↦ x.elim (fun s ↦ ⟨rotPerm s, isAut_ringNetwork_rotPerm s⟩)
        (fun a ↦ ⟨reflPerm a, isAut_ringNetwork_reflPerm a⟩)
      invFun := fun ⟨γ, hγ⟩ ↦ by
        classical
        exact if h : ∃ s : Fin n, γ = rotPerm s then Sum.inl h.choose
        else Sum.inr (((isAut_ringNetwork_iff hn γ).mp hγ).resolve_left h).choose
      left_inv := fun x ↦ by
        classical
        rcases x with s | a
        · have hex : ∃ s' : Fin n, rotPerm s = rotPerm s' := ⟨s, rfl⟩
          simp only [Sum.elim_inl, hex, ↓reduceDIte, Sum.inl.injEq]
          simpa using (congrArg (fun γ : Equiv.Perm (Fin n) ↦ γ 0) hex.choose_spec).symm
        · have hnex : ¬ ∃ s : Fin n, reflPerm a = rotPerm s := fun ⟨s, hs⟩ ↦ hdisj s a hs.symm
          simp only [Sum.elim_inr, hnex, ↓reduceDIte, Sum.inr.injEq]
          let ha := ((isAut_ringNetwork_iff hn (reflPerm a)).mp
            (isAut_ringNetwork_reflPerm a)).resolve_left hnex
          simpa using (congrArg (fun γ : Equiv.Perm (Fin n) ↦ γ 0) ha.choose_spec).symm
      right_inv := fun ⟨γ, hγ⟩ ↦ by
        classical
        by_cases h : ∃ s : Fin n, γ = rotPerm s
        · simp only [h, ↓reduceDIte, Sum.elim_inl]; exact Subtype.ext h.choose_spec.symm
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          exact Subtype.ext (((isAut_ringNetwork_iff hn γ).mp hγ).resolve_left h).choose_spec.symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card]; simp [two_mul]

/-- Neighbor-matching condition for a balanced relation `R` on `ringNetwork n` (`3 ≤ n`). -/
theorem isBalanced_ringNetwork_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) {R : Setoid (Fin n)}
    (hbal : (ringNetwork n).IsBalanced R) {c d : Fin n} (hcd : R.r c d) :
    (R.r (c - 1) (d - 1) ∧ R.r (c + 1) (d + 1)) ∨
    (R.r (c - 1) (d + 1) ∧ R.r (c + 1) (d - 1)) := by
  obtain ⟨β, hβ⟩ := hbal c d hcd
  have hcm : (ringNetwork n).edge (c - 1) c :=
    (ringNetwork_edge_iff (by omega) (c - 1) c).mpr (Or.inr (by ring))
  have hcp : (ringNetwork n).edge (c + 1) c :=
    (ringNetwork_edge_iff (by omega) (c + 1) c).mpr (Or.inl (by ring))
  let em : (ringNetwork n).InputSet c := ⟨⟨(c - 1, c), hcm⟩, rfl⟩
  let ep : (ringNetwork n).InputSet c := ⟨⟨(c + 1, c), hcp⟩, rfl⟩
  have hne_mp : em ≠ ep := fun h ↦ two_ne_zero_fin hn <|
    calc (2 : Fin n) = (c + 1) - (c - 1) := by ring
      _ = 0 := sub_eq_zero.mpr (congrArg (fun e : (ringNetwork n).InputSet c ↦ e.1.1.1) h).symm
  have hβ_ne : (β em).1.1.1 ≠ (β ep).1.1.1 := fun htail ↦ hne_mp <|
    β.toEquiv.injective (Subtype.ext (CoupledCellNetwork.Edge.ext htail
      (by rw [CoupledCellNetwork.Edge.head_def, CoupledCellNetwork.Edge.head_def,
        (β em).2, (β ep).2])))
  have hmem : ∀ e : (ringNetwork n).InputSet d, e.1.1.1 = d - 1 ∨ e.1.1.1 = d + 1 := fun e ↦ by
    let u : Fin n := e.1.1.1; change u = d - 1 ∨ u = d + 1
    rcases (ringNetwork_edge_iff (by omega) u d).mp
        (((ringNetwork n).inputSetEquiv d e).2) with h1 | h2
    · right; have := eq_add_of_sub_eq h1; rw [this, add_comm]
    · left; have hd : d = 1 + u := eq_add_of_sub_eq h2
      calc u = (1 + u) - 1 := by ring
        _ = d - 1 := by rw [← hd]
  have hrm : R.r (c - 1) (β em).1.1.1 := hβ em
  have hrp : R.r (c + 1) (β ep).1.1.1 := hβ ep
  rcases hmem (β em) with hm1 | hm2 <;> rcases hmem (β ep) with hp1 | hp2
  · exact absurd (hm1.trans hp1.symm) hβ_ne
  · rw [hm1] at hrm; rw [hp2] at hrp; exact Or.inl ⟨hrm, hrp⟩
  · rw [hm2] at hrm; rw [hp1] at hrp; exact Or.inr ⟨hrm, hrp⟩
  · exact absurd (hm2.trans hp2.symm) hβ_ne

private lemma rotPerm_preserves_of_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) {R : Setoid (Fin n)}
    (hbal : (ringNetwork n).IsBalanced R) {c s : Fin n}
    (h0 : R.r c (c + s)) (h1 : R.r (c + 1) (c + s + 1)) :
    ∀ x : Fin n, R.r x (rotPerm s x) := by
  have hind : ∀ j : ℕ, R.r (c + (j : Fin n)) (c + (j : Fin n) + s) ∧
      R.r (c + (j : Fin n) + 1) (c + (j : Fin n) + s + 1) := by
    intro j; induction j with
    | zero => simpa using ⟨h0, h1⟩
    | succ j ih =>
      let u : Fin n := c + ((j + 1 : ℕ) : Fin n)
      let v : Fin n := u + s
      have hu_prev : u - 1 = c + (j : Fin n) := by simp [u]; ring
      have hv_prev : v - 1 = c + (j : Fin n) + s := by simp [v, u]; ring
      have hprev : R.r (u - 1) (v - 1) := by rw [hu_prev, hv_prev]; exact ih.1
      have hcurr : R.r u v := by
        have hu1 : u = c + (j : Fin n) + 1 := by simp [u]; ring
        have hv1 : v = c + (j : Fin n) + s + 1 := by simp [v, u]; ring
        rw [hu1, hv1]; exact ih.2
      refine ⟨hcurr, ?_⟩
      rcases isBalanced_ringNetwork_step hn hbal hcurr with ⟨-, hnext⟩ | ⟨hc1, hc2⟩
      · exact hnext
      · exact R.iseqv.trans hc2 (R.iseqv.trans (R.iseqv.symm hprev) hc1)
  intro x; have hx := (hind (x - c).val).1; rwa [Fin.cast_val_eq_self, add_sub_cancel] at hx

private lemma reflPerm_preserves_of_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) {R : Setoid (Fin n)}
    (hbal : (ringNetwork n).IsBalanced R) {c a : Fin n}
    (h0 : R.r c (a - c)) (h1 : R.r (c + 1) (a - (c + 1))) :
    ∀ x : Fin n, R.r x (reflPerm a x) := by
  have hind : ∀ j : ℕ, R.r (c + (j : Fin n)) (a - (c + (j : Fin n))) ∧
      R.r (c + (j : Fin n) + 1) (a - (c + (j : Fin n) + 1)) := by
    intro j; induction j with
    | zero => simpa using ⟨h0, h1⟩
    | succ j ih =>
      let u : Fin n := c + ((j + 1 : ℕ) : Fin n)
      let v : Fin n := a - u
      have hu_prev : u - 1 = c + (j : Fin n) := by simp [u]; ring
      have hv_next : v + 1 = a - (c + (j : Fin n)) := by simp [v, u]; ring
      have hv_prev : v - 1 = a - (u + 1) := by simp [v]; ring
      have hprev : R.r (u - 1) (v + 1) := by rw [hu_prev, hv_next]; exact ih.1
      have hcurr : R.r u v := by
        have hu1 : u = c + (j : Fin n) + 1 := by simp [u]; ring
        have hv1 : v = a - (c + (j : Fin n) + 1) := by simp [v, hu1]
        rw [hu1, hv1]; exact ih.2
      refine ⟨hcurr, ?_⟩; rw [← hv_prev]
      rcases isBalanced_ringNetwork_step hn hbal hcurr with ⟨hd1, hd2⟩ | ⟨-, hc2⟩
      · exact R.iseqv.trans hd2 (R.iseqv.trans (R.iseqv.symm hprev) hd1)
      · exact hc2
  intro x; have hx := (hind (x - c).val).1; rwa [Fin.cast_val_eq_self, add_sub_cancel] at hx

/-- Three consecutive `R`-equivalent cells on `ringNetwork n` (`3 ≤ n`) force `R = ⊤`. -/
theorem eq_top_of_three_consecutive_ringNetwork {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {R : Setoid (Fin n)} (hbal : (ringNetwork n).IsBalanced R) {c : Fin n}
    (h1 : R.r (c - 1) c) (h2 : R.r c (c + 1)) : R = ⊤ := by
  have hstep : ∀ x : Fin n, R.r x (x + 1) :=
    rotPerm_preserves_of_step hn hbal (c := c - 1) (s := 1) (by simpa using h1) (by simpa using h2)
  have hall : ∀ k : ℕ, R.r 0 (k : Fin n) := by
    intro k; induction k with
    | zero => exact R.iseqv.refl 0
    | succ k ih =>
      have hk : ((k + 1 : ℕ) : Fin n) = (k : Fin n) + 1 := by push_cast; rfl
      rw [hk]; exact R.iseqv.trans ih (hstep (k : Fin n))
  refine Setoid.ext fun x y ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  have hx : R.r 0 x := by simpa [Fin.cast_val_eq_self] using hall x.val
  have hy : R.r 0 y := by simpa [Fin.cast_val_eq_self] using hall y.val
  exact R.iseqv.trans (R.iseqv.symm hx) hy

/-- Every `R`-equivalent pair `(c, d)` of a balanced relation `R` on `ringNetwork n` (`3 ≤ n`)
is linked `c ↦ d` by a dihedral permutation preserving all `R`-classes. -/
theorem exists_dihedralPerm_of_isBalanced_ringNetwork {n : ℕ} (hn : 3 ≤ n)
    {R : Setoid (Fin n)} (hbal : (ringNetwork n).IsBalanced R) {c d : Fin n} (hcd : R.r c d) :
    ∃ γ : Equiv.Perm (Fin n), IsDihedralPerm γ ∧ (∀ x, R.r x (γ x)) ∧ γ c = d := by
  have : NeZero n := ⟨by omega⟩
  rcases isBalanced_ringNetwork_step hn hbal hcd with ⟨_, hplus⟩ | ⟨_, hcross⟩
  · refine ⟨rotPerm (d - c), Or.inl ⟨d - c, rfl⟩, ?_, by simp⟩
    refine rotPerm_preserves_of_step hn hbal (c := c) (s := d - c) (by simpa using hcd) ?_
    have : c + (d - c) + 1 = d + 1 := by ring
    rwa [this]
  · refine ⟨reflPerm (c + d), Or.inr ⟨c + d, rfl⟩, ?_, by simp⟩
    refine reflPerm_preserves_of_step hn hbal (c := c) (a := c + d) (by simpa using hcd) ?_
    have : c + d - (c + 1) = d - 1 := by ring
    rwa [this]

/-- There are no exotic synchrony patterns on `ringNetwork n` for `3 ≤ n`. -/
theorem not_isExotic_ringNetwork {n : ℕ} (hn : 3 ≤ n) (R : Setoid (Fin n)) :
    ¬ (ringNetwork n).IsExotic R := by
  by_cases hbal : (ringNetwork n).IsBalanced R
  · rw [CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal]; intro c d hcd
    obtain ⟨γ, hD, hpres, hγcd⟩ := exists_dihedralPerm_of_isBalanced_ringNetwork hn hbal hcd
    exact ⟨γ, (isAut_ringNetwork_iff hn γ).mpr hD, hpres, hγcd⟩
  · intro hex; exact hbal hex.1

end RingNetwork

section GnNetwork

open scoped Fin.CommRing Fin.NatCast Fin.IntCast

/-- The nearest and next-nearest neighbor graph `G_n` on `Fin n`. -/
def gnSimpleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧
    ((u - v).val = 1 ∨ (v - u).val = 1 ∨ (u - v).val = 2 ∨ (v - u).val = 2)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidability of adjacency in `gnSimpleGraph n`. -/
instance instDecidableRelGnSimpleGraphAdj (n : ℕ) : DecidableRel (gnSimpleGraph n).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ ((u - v).val = 1 ∨ (v - u).val = 1 ∨ (u - v).val = 2 ∨ (v - u).val = 2)))

@[simp, grind =] theorem gnSimpleGraph_adj (n : ℕ) (u v : Fin n) :
    (gnSimpleGraph n).Adj u v ↔
      u ≠ v ∧ ((u - v).val = 1 ∨ (v - u).val = 1 ∨ (u - v).val = 2 ∨ (v - u).val = 2) :=
  Iff.rfl

/-- Algebraic difference characterization of adjacency in `gnSimpleGraph n` for `3 ≤ n`. -/
theorem gnSimpleGraph_adj_iff {n : ℕ} [NeZero n] (hn : 3 ≤ n) (u v : Fin n) :
    (gnSimpleGraph n).Adj u v ↔ u - v = 1 ∨ v - u = 1 ∨ u - v = 2 ∨ v - u = 2 := by
  rw [gnSimpleGraph_adj]
  have h1 : ∀ x : Fin n, x.val = 1 ↔ x = 1 := fun x ↦ by
    rw [Fin.ext_iff, fin_val_one_of_two_le (by omega)]
  have h2 : ∀ x : Fin n, x.val = 2 ↔ x = 2 := fun x ↦ by
    rw [Fin.ext_iff, fin_val_two_of_three_le hn]
  simp only [h1, h2]; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩; rintro rfl
  rcases h with h | h | h | h
  · have hv := congrArg Fin.val h; rw [sub_self, fin_val_one_of_two_le (by omega)] at hv; simp at hv
  · have hv := congrArg Fin.val h; rw [sub_self, fin_val_one_of_two_le (by omega)] at hv; simp at hv
  · exact two_ne_zero_fin hn (by simpa using h.symm)
  · exact two_ne_zero_fin hn (by simpa using h.symm)

private lemma fin_neg_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (-1 : Fin n).val = n - 1 := by
  have heq : (-1 : Fin n) = ⟨n - 1, by omega⟩ := by
    apply add_left_cancel (a := (1 : Fin n)); rw [add_neg_cancel]; ext
    have hn1 : 1 + (n - 1) = n := by omega
    simp [Fin.add_def, hn1]
  rw [heq]

private lemma fin_neg_two_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (-2 : Fin n).val = n - 2 := by
  have heq : (-2 : Fin n) = ⟨n - 2, by omega⟩ := by
    apply add_left_cancel (a := (2 : Fin n)); rw [add_neg_cancel]; ext
    have hn2 : 2 + (n - 2) = n := by omega
    simp [Fin.add_def, hn2]
  rw [heq]

/-- For `5 ≤ n`, the neighbor finset of `i` in `gnSimpleGraph n` is
`{i - 2, i - 1, i + 1, i + 2}`. -/
theorem gnSimpleGraph_neighborFinset {n : ℕ} [NeZero n] (hn : 5 ≤ n) (i : Fin n) :
    (gnSimpleGraph n).neighborFinset i = {i - 2, i - 1, i + 1, i + 2} := by
  ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  rw [SimpleGraph.adj_comm, gnSimpleGraph_adj_iff (by omega)]
  constructor
  · rintro (h | h | h | h)
    · right; right; left; have := eq_add_of_sub_eq h; rw [this, add_comm]
    · right; left; have hi : i = 1 + j := eq_add_of_sub_eq h
      calc j = (1 + j) - 1 := by ring
        _ = i - 1 := by rw [← hi]
    · right; right; right; have := eq_add_of_sub_eq h; rw [this, add_comm]
    · left; have hi : i = 2 + j := eq_add_of_sub_eq h
      calc j = (2 + j) - 2 := by ring
        _ = i - 2 := by rw [← hi]
  · rintro (rfl | rfl | rfl | rfl)
    · right; right; right; ring
    · right; left; ring
    · left; ring
    · right; right; left; ring

/-- For `5 ≤ n`, every vertex in `gnSimpleGraph n` has degree `4`. -/
theorem gnSimpleGraph_degree {n : ℕ} (hn : 5 ≤ n) (i : Fin n) :
    (gnSimpleGraph n).degree i = 4 := by
  have : NeZero n := ⟨by omega⟩
  rw [SimpleGraph.degree, gnSimpleGraph_neighborFinset hn i]
  have hval : ∀ a b : Fin n, (a - i).val ≠ (b - i).val → a ≠ b :=
    fun a b hne h ↦ hne (by rw [h])
  have vm2 : ((i - 2) - i).val = n - 2 := by
    rw [show (i - 2) - i = -2 by ring, fin_neg_two_val (by omega)]
  have vm1 : ((i - 1) - i).val = n - 1 := by
    rw [show (i - 1) - i = -1 by ring, fin_neg_one_val (by omega)]
  have vp1 : ((i + 1) - i).val = 1 := by
    rw [show (i + 1) - i = 1 by ring, fin_val_one_of_two_le (by omega)]
  have vp2 : ((i + 2) - i).val = 2 := by
    rw [show (i + 2) - i = 2 by ring, fin_val_two_of_three_le (by omega)]
  simp [hval (i - 2) (i - 1) (by omega), hval (i - 2) (i + 1) (by omega),
    hval (i - 2) (i + 2) (by omega), hval (i - 1) (i + 1) (by omega),
    hval (i - 1) (i + 2) (by omega), hval (i + 1) (i + 2) (by omega)]

/-- The coupled cell network `G_n` on `Fin n` with nearest and next-nearest neighbor couplings. -/
def gnNetwork (n : ℕ) : CoupledCellNetwork (Fin n) :=
  CoupledCellNetwork.ofSimpleGraph (gnSimpleGraph n)

theorem gnNetwork_def (n : ℕ) :
    gnNetwork n = CoupledCellNetwork.ofSimpleGraph (gnSimpleGraph n) := rfl

theorem isBidirected_gnNetwork (n : ℕ) : (gnNetwork n).IsBidirected :=
  CoupledCellNetwork.isBidirected_ofSimpleGraph _

/-- For `5 ≤ n`, `gnNetwork n` is a regular coupled cell network of degree `4`. -/
theorem isRegular_gnNetwork {n : ℕ} (hn : 5 ≤ n) : (gnNetwork n).IsRegular := by
  rw [gnNetwork, CoupledCellNetwork.isRegular_ofSimpleGraph_iff]; intro c d
  rw [gnSimpleGraph_degree hn c, gnSimpleGraph_degree hn d]

theorem isAut_gnNetwork_rotPerm {n : ℕ} (s : Fin n) : (gnNetwork n).IsAut (rotPerm s) := by
  have : NeZero n := ⟨s.pos.ne'⟩
  rw [gnNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff]; intro c d
  rw [gnSimpleGraph_adj, gnSimpleGraph_adj, (rotPerm s).injective.ne_iff.symm]
  have h1 : rotPerm s c - rotPerm s d = c - d := by simp
  have h2 : rotPerm s d - rotPerm s c = d - c := by simp
  rw [h1, h2]

theorem isAut_gnNetwork_reflPerm {n : ℕ} (a : Fin n) : (gnNetwork n).IsAut (reflPerm a) := by
  have : NeZero n := ⟨a.pos.ne'⟩
  rw [gnNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff]; intro c d
  rw [gnSimpleGraph_adj, gnSimpleGraph_adj, (reflPerm a).injective.ne_iff.symm]
  have h1 : reflPerm a c - reflPerm a d = d - c := by simp
  have h2 : reflPerm a d - reflPerm a c = c - d := by simp
  rw [h1, h2]; tauto

theorem autSubgroup_ringNetwork_le_gnNetwork {n : ℕ} (hn : 3 ≤ n) :
    (ringNetwork n).autSubgroup ≤ (gnNetwork n).autSubgroup := by
  intro γ hγ; rcases (isAut_ringNetwork_iff hn γ).mp hγ with ⟨s, rfl⟩ | ⟨a, rfl⟩
  · exact isAut_gnNetwork_rotPerm s
  · exact isAut_gnNetwork_reflPerm a

theorem gnSimpleGraph_five_eq_top : gnSimpleGraph 5 = ⊤ := by ext u v; revert u v; decide

private lemma not_isExotic_gnNetwork_five (R : Setoid (Fin 5)) : ¬ (gnNetwork 5).IsExotic R := by
  by_cases hbal : (gnNetwork 5).IsBalanced R
  · rw [CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal]; intro c d hcd
    refine ⟨Equiv.swap c d, ?_, ?_, Equiv.swap_apply_left c d⟩
    · rw [gnNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff, gnSimpleGraph_five_eq_top]
      intro u v; simp [(Equiv.swap c d).injective.ne_iff]
    · intro x
      by_cases hxc : x = c
      · subst hxc; rw [Equiv.swap_apply_left]; exact hcd
      · by_cases hxd : x = d
        · subst hxd; rw [Equiv.swap_apply_right]; exact R.iseqv.symm hcd
        · rw [Equiv.swap_apply_of_ne_of_ne hxc hxd]
  · intro hex; exact hbal hex.1

/-- On `Fin 6`, adjacency in `gnSimpleGraph 6` means `u ≠ v ∧ v ≠ u + 3`. -/
theorem gnSimpleGraph_six_adj_iff (u v : Fin 6) :
    (gnSimpleGraph 6).Adj u v ↔ u ≠ v ∧ v ≠ u + 3 := by revert u v; decide

/-- `γ` is an automorphism of `gnNetwork 6` iff `γ` commutes with the antipodal shift `+ 3`. -/
theorem isAut_gnNetwork_six_iff (γ : Equiv.Perm (Fin 6)) :
    (gnNetwork 6).IsAut γ ↔ ∀ x : Fin 6, γ (x + 3) = γ x + 3 := by
  rw [gnNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff]
  refine ⟨fun h x ↦ ?_, fun h u v ↦ ?_⟩
  · have hne : x ≠ x + 3 := by revert x; decide
    have hnadj : ¬ (gnSimpleGraph 6).Adj x (x + 3) := by rw [gnSimpleGraph_six_adj_iff]; simp
    have hnadj' : ¬ (gnSimpleGraph 6).Adj (γ x) (γ (x + 3)) := fun hc ↦ hnadj ((h x _).mpr hc)
    rw [gnSimpleGraph_six_adj_iff, not_and, Classical.not_not] at hnadj'
    exact hnadj' (γ.injective.ne hne)
  · rw [gnSimpleGraph_six_adj_iff, gnSimpleGraph_six_adj_iff, ← h u]
    exact and_congr γ.injective.ne_iff.symm γ.injective.ne_iff.symm

private def g6LinkPerm (c d : Fin 6) : Equiv.Perm (Fin 6) :=
  if d = c then 1
  else if d = c + 3 then Equiv.swap c (c + 3)
  else Equiv.swap c d * Equiv.swap (c + 3) (d + 3)

private lemma g6LinkPerm_props (c d : Fin 6) :
    (∀ x : Fin 6, g6LinkPerm c d (x + 3) = g6LinkPerm c d x + 3) ∧
    g6LinkPerm c d c = d ∧
    (∀ x : Fin 6, g6LinkPerm c d x = x ∨
      (x = c ∧ g6LinkPerm c d x = d) ∨ (x = d ∧ g6LinkPerm c d x = c) ∨
      (x = c + 3 ∧ g6LinkPerm c d x = d + 3) ∨ (x = d + 3 ∧ g6LinkPerm c d x = c + 3)) := by
  revert c d; decide

private lemma not_isExotic_gnNetwork_six (R : Setoid (Fin 6)) : ¬ (gnNetwork 6).IsExotic R := by
  by_cases hbal : (gnNetwork 6).IsBalanced R
  · have hanti : ∀ u v : Fin 6, R.r u v → R.r (u + 3) (v + 3) := by
      intro u v huv
      have hmap := hbal.mapsTo_of_isAdmissible (gnNetwork 6).isAdmissible_totalAdjMatrix_mulVec
      have hmul : ∀ (z : Fin 6 → ℝ) (i : Fin 6),
          ((gnNetwork 6).totalAdjMatrix.mulVec z) i = (∑ j : Fin 6, z j) - z i - z (i + 3) := by
        intro z i
        have hstep : ∀ j : Fin 6, (gnNetwork 6).totalAdjMatrix i j * z j =
            if j ≠ i ∧ i ≠ j + 3 then z j else 0 := fun j ↦ by
          by_cases hj : (gnSimpleGraph 6).Adj j i
          · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_edge _ hj]
            rw [gnSimpleGraph_six_adj_iff] at hj; simp [hj]
          · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_not_edge _ hj]
            rw [gnSimpleGraph_six_adj_iff] at hj
            simp [show ¬ (j ≠ i ∧ i ≠ j + 3) from hj]
        simp only [Matrix.mulVec, dotProduct, hstep]
        fin_cases i <;> simp [Fin.sum_univ_six, -add_sub_cancel_right] <;> ring
      classical
      let z : Fin 6 → ℝ := fun j ↦ if R.r (u + 3) j then 1 else 0
      have hz : z ∈ CoupledCellNetwork.polydiagonal R ℝ := fun a b hab ↦ by
        have : R.r (u + 3) a ↔ R.r (u + 3) b :=
          ⟨fun h ↦ R.iseqv.trans h hab, fun h ↦ R.iseqv.trans h (R.iseqv.symm hab)⟩
        simp [z, this]
      have heq := hmap hz u v huv; rw [hmul z u, hmul z v, hz u v huv] at heq
      have hzu : z (u + 3) = 1 := ite_eq_left_iff.mpr fun h ↦ (h (R.iseqv.refl _)).elim
      have hzv : z (v + 3) = 1 := by linarith
      by_contra hnv
      have hzv0 : z (v + 3) = 0 := ite_eq_right_iff.mpr fun h ↦ (hnv h).elim
      linarith
    rw [CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal]; intro c d hcd
    obtain ⟨hcomm, hcd_eq, hcases⟩ := g6LinkPerm_props c d
    refine ⟨g6LinkPerm c d, (isAut_gnNetwork_six_iff _).mpr hcomm, fun x ↦ ?_, hcd_eq⟩
    rcases hcases x with hfix | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hfix]
    · subst hx; rw [hy]; exact hcd
    · subst hx; rw [hy]; exact R.iseqv.symm hcd
    · subst hx; rw [hy]; exact hanti c d hcd
    · subst hx; rw [hy]; exact R.iseqv.symm (hanti c d hcd)
  · intro hex; exact hbal hex.1

private def gnIntAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if (gnSimpleGraph n).Adj j i then 1 else 0

private def ringIntAdj (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if (SimpleGraph.cycleGraph n).Adj j i then 1 else 0

private def evalIntPolyZ {n : ℕ} (coeffs : List ℤ) (A : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  match coeffs with
  | [] => 0
  | c :: cs => c • 1 + A * evalIntPolyZ cs A

private def evalIntPoly {C : Type*} [Fintype C] [DecidableEq C]
    (coeffs : List ℤ) (A : Matrix C C ℝ) : Matrix C C ℝ :=
  match coeffs with
  | [] => 0
  | c :: cs => (c : ℝ) • 1 + A * evalIntPoly cs A

private def IsShiftInv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j k : Fin n, M (i + k) (j + k) = M i j

private lemma isShiftInv_gnIntAdj {n : ℕ} [NeZero n] : IsShiftInv (gnIntAdj n) := by
  intro i j k
  have h1 : j + k - (i + k) = j - i := by ring
  have h2 : i + k - (j + k) = i - j := by ring
  simp [gnIntAdj, gnSimpleGraph_adj, h1, h2]

private lemma isShiftInv_ringIntAdj {n : ℕ} [NeZero n] : IsShiftInv (ringIntAdj n) := by
  intro i j k
  have h1 : j + k - (i + k) = j - i := by ring
  have h2 : i + k - (j + k) = i - j := by ring
  simp [ringIntAdj, SimpleGraph.cycleGraph_adj', h1, h2]

private lemma isShiftInv_evalIntPolyZ {n : ℕ} [NeZero n] (coeffs : List ℤ) :
    IsShiftInv (evalIntPolyZ coeffs (gnIntAdj n)) := by
  induction coeffs with
  | nil => intro i j k; rfl
  | cons c cs ih =>
    intro i j k; simp only [evalIntPolyZ, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, add_right_cancel_iff]
    congr 1
    exact (Fintype.sum_equiv (rotPerm k) _ _ fun l ↦ by
      simp [rotPerm_apply, isShiftInv_gnIntAdj i l k, ih l j k]).symm

private lemma map_intCast_zsmul {n : ℕ} (k : ℤ) (M : Matrix (Fin n) (Fin n) ℤ) :
    (k • M).map (Int.cast : ℤ → ℝ) = (k : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
  ext i j
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, zsmul_eq_mul,
    Int.cast_id, smul_eq_mul, Int.cast_mul]

private lemma map_evalIntPolyZ {n : ℕ} (coeffs : List ℤ) :
    (evalIntPolyZ coeffs (gnIntAdj n)).map (Int.cast : ℤ → ℝ) =
      evalIntPoly coeffs (gnNetwork n).totalAdjMatrix := by
  have hgn : (gnIntAdj n).map (Int.cast : ℤ → ℝ) = (gnNetwork n).totalAdjMatrix := by
    ext i j; simp only [gnIntAdj, Matrix.map_apply, Matrix.of_apply]; split_ifs with h
    · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_edge _ h]; exact Int.cast_one
    · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_not_edge _ h]; exact Int.cast_zero
  induction coeffs with
  | nil => ext i j; simp [evalIntPolyZ, evalIntPoly]
  | cons c cs ih =>
    ext i j
    rw [evalIntPolyZ, evalIntPoly, Matrix.map_apply, Matrix.add_apply, Matrix.add_apply,
      Int.cast_add, Matrix.smul_apply, Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, Int.cast_mul,
      Matrix.mul_apply, Matrix.mul_apply, Int.cast_sum]
    congr 1
    · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := congrFun₂ hgn i l; have h2 := congrFun₂ ih l j
      simp only [Matrix.map_apply] at h1 h2; rw [Int.cast_mul, h1, h2]

private lemma mapsTo_evalIntPoly_mulVec {C : Type*} [Fintype C] [DecidableEq C]
    {R : Setoid C} {A : Matrix C C ℝ}
    (hA : Set.MapsTo A.mulVec (CoupledCellNetwork.polydiagonal R ℝ)
      (CoupledCellNetwork.polydiagonal R ℝ))
    (coeffs : List ℤ) :
    Set.MapsTo (evalIntPoly coeffs A).mulVec
      (CoupledCellNetwork.polydiagonal R ℝ) (CoupledCellNetwork.polydiagonal R ℝ) := by
  induction coeffs with
  | nil =>
    intro x _; simp only [evalIntPoly, Matrix.zero_mulVec]
    exact (CoupledCellNetwork.polydiagonalSubmodule R ℝ).zero_mem
  | cons c cs ih =>
    intro x hx
    simp only [evalIntPoly, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec]
    exact (CoupledCellNetwork.polydiagonalSubmodule R ℝ).add_mem
      ((CoupledCellNetwork.polydiagonalSubmodule R ℝ).smul_mem (c : ℝ) hx) (hA (ih hx))

private lemma not_isExotic_gnNetwork_of_poly {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    (m : ℤ) (hm : (m : ℝ) ≠ 0) (coeffs : List ℤ)
    (hrow0 : ∀ j : Fin n,
      (m • ringIntAdj n) 0 j = (evalIntPolyZ coeffs (gnIntAdj n)) 0 j)
    (R : Setoid (Fin n)) : ¬ (gnNetwork n).IsExotic R := by
  have hZ : m • ringIntAdj n = evalIntPolyZ coeffs (gnIntAdj n) := by
    ext i j
    have hi : i = 0 + i := (zero_add i).symm
    have hj : j = (j - i) + i := (sub_add_cancel j i).symm
    conv_lhs => rw [hi, hj]
    conv_rhs => rw [hi, hj]
    simp only [Matrix.smul_apply, isShiftInv_ringIntAdj 0 (j - i) i,
      isShiftInv_evalIntPolyZ coeffs 0 (j - i) i]
    exact hrow0 (j - i)
  have hring : (ringIntAdj n).map (Int.cast : ℤ → ℝ) = (ringNetwork n).totalAdjMatrix := by
    ext i j; simp only [ringIntAdj, Matrix.map_apply, Matrix.of_apply]; split_ifs with h
    · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_edge _ h]; exact Int.cast_one
    · rw [CoupledCellNetwork.totalAdjMatrix_apply_of_not_edge _ h]; exact Int.cast_zero
  have hR : (m : ℝ) • (ringNetwork n).totalAdjMatrix =
      evalIntPoly coeffs (gnNetwork n).totalAdjMatrix := by
    rw [← hring, ← map_intCast_zsmul, hZ, map_evalIntPolyZ]
  by_cases hbal : (gnNetwork n).IsBalanced R
  · have hA : Set.MapsTo (gnNetwork n).totalAdjMatrix.mulVec
        (CoupledCellNetwork.polydiagonal R ℝ) (CoupledCellNetwork.polydiagonal R ℝ) :=
      hbal.mapsTo_of_isAdmissible (gnNetwork n).isAdmissible_totalAdjMatrix_mulVec
    have hbal_ring : (ringNetwork n).IsBalanced R := by
      rw [(ringNetwork n).isBalanced_iff_adjMatrix_invariant R]
      intro ξ; obtain ⟨e₀, rfl⟩ := Quotient.exists_rep ξ
      rw [← CoupledCellNetwork.totalAdjMatrix_eq_adjMatrix_of_edgeRel_all
        (isRegular_ringNetwork (by omega)).edgeRel_all e₀]
      intro x hx
      have hmB : ((m : ℝ) • (ringNetwork n).totalAdjMatrix).mulVec x ∈
          CoupledCellNetwork.polydiagonalSubmodule R ℝ := by
        rw [hR]; exact mapsTo_evalIntPoly_mulVec hA coeffs hx
      rw [Matrix.smul_mulVec] at hmB
      have hx' := (CoupledCellNetwork.polydiagonalSubmodule R ℝ).smul_mem (m : ℝ)⁻¹ hmB
      rwa [smul_smul, inv_mul_cancel₀ hm, one_smul] at hx'
    have hnex := (CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal_ring).mp
      (not_isExotic_ringNetwork (by omega) R)
    rw [CoupledCellNetwork.not_isExotic_iff_forall_exists_aut hbal]
    intro c d hcd
    obtain ⟨γ, hAutR, hpres, hγcd⟩ := hnex c d hcd
    exact ⟨γ, autSubgroup_ringNetwork_le_gnNetwork (by omega) hAutR, hpres, hγcd⟩
  · intro hex; exact hbal hex.1

/-- There are no exotic synchrony patterns on the nearest and next-nearest neighbor network
`gnNetwork n` for `5 ≤ n ≤ 9` and `n = 11`. -/
theorem not_isExotic_gnNetwork {n : ℕ} (hn : (5 ≤ n ∧ n ≤ 9) ∨ n = 11) (R : Setoid (Fin n)) :
    ¬ (gnNetwork n).IsExotic R := by
  have hn' : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 11 := by omega
  rcases hn' with rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_isExotic_gnNetwork_five R
  · exact not_isExotic_gnNetwork_six R
  · exact not_isExotic_gnNetwork_of_poly (by omega) 13 (by norm_num)
      [-10, 29, 7, -3] (by decide) R
  · exact not_isExotic_gnNetwork_of_poly (by omega) 21 (by norm_num)
      [-42, 25, 23, -2, -1] (by decide) R
  · exact not_isExotic_gnNetwork_of_poly (by omega) 34 (by norm_num)
      [-88, -53, 55, 20, -7] (by decide) R
  · exact not_isExotic_gnNetwork_of_poly (by omega) 89 (by norm_num)
      [-494, -1500, -459, 467, 98, -40] (by decide) R

/-- Three-class coloring on `Fin 10` defining an exotic synchrony pattern on `G_{10}`, with fibers
`{0, 1, 2, 5, 6, 7}`, `{3, 8}`, and `{4, 9}`. -/
def g10ExoticColor (i : Fin 10) : Fin 3 :=
  if i = 3 ∨ i = 8 then 1 else if i = 4 ∨ i = 9 then 2 else 0

/-- Equivalence relation on `Fin 10` induced by `g10ExoticColor`. -/
def g10ExoticSetoid : Setoid (Fin 10) := Setoid.ker g10ExoticColor

/-- Decidability of `g10ExoticSetoid`. -/
instance instDecidableRelG10ExoticSetoid : DecidableRel g10ExoticSetoid.r :=
  fun i j ↦ inferInstanceAs (Decidable (g10ExoticColor i = g10ExoticColor j))

/-- `g10ExoticSetoid` is a balanced equivalence relation on `gnNetwork 10`. -/
theorem isBalanced_g10ExoticSetoid : (gnNetwork 10).IsBalanced g10ExoticSetoid := by
  rw [gnNetwork, CoupledCellNetwork.isBalanced_ofSimpleGraph_iff]
  change ∀ c d : Fin 10, g10ExoticColor c = g10ExoticColor d → ∀ u : Fin 10,
    (Finset.univ.filter fun v : Fin 10 ↦
      (gnSimpleGraph 10).Adj v c ∧ g10ExoticColor v = g10ExoticColor u).card =
    (Finset.univ.filter fun v : Fin 10 ↦
      (gnSimpleGraph 10).Adj v d ∧ g10ExoticColor v = g10ExoticColor u).card
  decide

/-- `g10ExoticSetoid` is an exotic balanced equivalence relation on `gnNetwork 10`. -/
theorem isExotic_g10ExoticSetoid : (gnNetwork 10).IsExotic g10ExoticSetoid := by
  by_contra hnot
  have hex := (CoupledCellNetwork.not_isExotic_iff_forall_exists_aut
    isBalanced_g10ExoticSetoid).mp hnot
  obtain ⟨γ, hAut, hpres, h01⟩ := hex 0 1 rfl
  rw [gnNetwork, CoupledCellNetwork.isAut_ofSimpleGraph_iff] at hAut
  have hcol : ∀ x : Fin 10, g10ExoticColor (γ x) = g10ExoticColor x := fun x ↦ (hpres x).symm
  have hadj_g8 : (gnSimpleGraph 10).Adj (γ 8) 1 :=
    h01 ▸ (hAut 8 0).mp (by decide : (gnSimpleGraph 10).Adj 8 0)
  have hadj_g9 : (gnSimpleGraph 10).Adj (γ 9) 1 :=
    h01 ▸ (hAut 9 0).mp (by decide : (gnSimpleGraph 10).Adj 9 0)
  have hg8_eq : γ 8 = 3 :=
    (by decide : ∀ v : Fin 10, (gnSimpleGraph 10).Adj v 1 → g10ExoticColor v = 1 → v = 3)
      (γ 8) hadj_g8 ((hcol 8).trans (by decide))
  have hg9_eq : γ 9 = 9 :=
    (by decide : ∀ v : Fin 10, (gnSimpleGraph 10).Adj v 1 → g10ExoticColor v = 2 → v = 9)
      (γ 9) hadj_g9 ((hcol 9).trans (by decide))
  have hadj39 : (gnSimpleGraph 10).Adj 3 9 := by
    have h := (hAut 8 9).mp (by decide : (gnSimpleGraph 10).Adj 8 9)
    rwa [hg8_eq, hg9_eq] at h
  exact (by decide : ¬ (gnSimpleGraph 10).Adj 3 9) hadj39

/-- The regular network `G_{10}` (`gnNetwork 10`) admits an exotic synchrony pattern, showing
that the exclusion of `n = 10` in `not_isExotic_gnNetwork` is sharp. -/
theorem exists_isExotic_gnNetwork_ten :
    ∃ R : Setoid (Fin 10), (gnNetwork 10).IsExotic R :=
  ⟨g10ExoticSetoid, isExotic_g10ExoticSetoid⟩

end GnNetwork

end Papers.arxiv_2308_09097
