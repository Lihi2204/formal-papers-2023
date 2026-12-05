module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Balan, Efstratios Tsoukanis,
   "Relationships between the Phase Retrieval Problem and Permutation Invariant Embeddings",
   arXiv:2306.13111 (v1), https://arxiv.org/abs/2306.13111. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Topology.Homeomorph.Defs
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Analysis.InnerProductSpace.Frame
public import TauCeti.Analysis.Matrix.Frobenius
public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.Analysis.FrameRetrieval.Basic
public import PaperLib.Analysis.InnerProductSpace.FiniteFrame
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import PaperLib.Topology.Algebra.OrbitSpaceCompact.OrbitalMetric

/-!
# Phase Retrieval and Permutation-Invariant Embedding Foundations

Canonical orbit quotient metric spaces (`PhaseQuotient`, `PermQuotient`), group isomorphisms
$O(1) \cong \{\pm 1\} \cong S_2 \cong \mathrm{permMatrixSubgroup}(2)$, bi-Lipschitz maps
(`IsBiLipschitzMap`), frame analysis and phaseless encoders (`analysisOp`, `alphaRaw`, `alphaMap`,
`IsSpanningFrame`, `IsPhaseRetrievableFrame`, `HasComplementProperty`), and column-sorting
universal keys (`sortDescVec`, `colSortDesc`, `betaRaw`, `betaMap`, `IsUniversalKey`) for
`main.tex` (`arXiv:2306.13111v1`, §1–§2 Remark 4), built on
canonical `PaperLib`, `TauCeti`, and `Mathlib` carriers under standard Lean axioms.
-/

public section

noncomputable section

open PaperLib
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2306_13111

variable {n d D : ℕ}

/-! ### Real $O(1)$ action, $\widehat{\mathbb{R}^d}$, and phase-retrieval quotient metric -/

private lemma unitary_real_eq_one_or_neg_one (u : unitary ℝ) : u = 1 ∨ u = (-1 : unitary ℝ) :=
  (Unitary.mem_iff_eq_one_or_eq_neg_one.mp u.2).imp Subtype.ext Subtype.ext
private lemma coe_neg_one_unitary : ((-1 : unitary ℝ) : ℝ) = -1 := rfl
private lemma neg_one_unitary_smul {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) :
    (-1 : unitary ℝ) • x = -x := by
  change ((-1 : unitary ℝ) : ℝ) • x = -x; rw [coe_neg_one_unitary, neg_one_smul]
private lemma perm_fin_two_eq_one_or_swap (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide

/-- Multiplicative isomorphism between $O(1)$ and `unitary ℝ`. -/
def orthogonalOneEquivUnitary : Matrix.orthogonalGroup (Fin 1) ℝ ≃* unitary ℝ where
  toFun M := ⟨M.1 0 0, Unitary.mem_iff_eq_one_or_eq_neg_one.mpr <| mul_self_eq_one_iff.mp <| by
    simpa [Matrix.mul_apply] using congrFun (congrFun (M.2.2 : M.1 * M.1ᵀ = 1) 0) 0⟩
  invFun u := ⟨Matrix.of fun _ _ ↦ (u : ℝ), by
    rw [Matrix.mem_orthogonalGroup_iff]; ext i j; fin_cases i; fin_cases j
    rcases unitary_real_eq_one_or_neg_one u with rfl | rfl <;>
      simp [Matrix.mul_apply, coe_neg_one_unitary]⟩
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv u := by ext; rfl
  map_mul' M N := by ext; simp [Matrix.mul_apply]

@[simp] theorem orthogonalOneEquivUnitary_apply_coe (M : Matrix.orthogonalGroup (Fin 1) ℝ) :
    ((orthogonalOneEquivUnitary M : unitary ℝ) : ℝ) = M.1 0 0 := by rfl

/-- Multiplicative isomorphism between `unitary ℝ` and `Equiv.Perm (Fin 2)`. -/
def unitaryRealEquivPermTwo : unitary ℝ ≃* Equiv.Perm (Fin 2) :=
  MulEquiv.symm
    { toFun := fun σ ↦ ⟨((Equiv.Perm.sign σ : ℤ) : ℝ), Unitary.mem_iff_eq_one_or_eq_neg_one.mpr <|
        by rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]⟩
      invFun := fun u ↦ if (u : ℝ) = 1 then 1 else Equiv.swap 0 1
      left_inv := fun σ ↦ by
        rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
        · simp
        · simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]; norm_num
      right_inv := fun u ↦ by
        rcases unitary_real_eq_one_or_neg_one u with rfl | rfl
        · ext; simp
        · ext; dsimp only [coe_neg_one_unitary]
          rw [ite_eq_right_iff.mpr fun h ↦ by norm_num at h]; simp
      map_mul' := fun σ τ ↦ by ext; simp }

theorem unitaryRealEquivPermTwo_one :
    unitaryRealEquivPermTwo (1 : unitary ℝ) = 1 := map_one _

@[simp] theorem unitaryRealEquivPermTwo_neg_one :
    unitaryRealEquivPermTwo (-1 : unitary ℝ) = Equiv.swap 0 1 := by
  rw [← MulEquiv.eq_symm_apply]
  ext
  change ((-1 : unitary ℝ) : ℝ) = ((Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) : ℤ) : ℝ)
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), coe_neg_one_unitary]

/-- Finite enumeration of `unitary ℝ` transferred from `Equiv.Perm (Fin 2)`. -/
scoped instance instFintypeUnitaryReal : Fintype (unitary ℝ) :=
  Fintype.ofEquiv (Equiv.Perm (Fin 2)) unitaryRealEquivPermTwo.symm.toEquiv
/-- The scalar action of `unitary ℝ` on `EuclideanSpace ℝ (Fin d)` is isometric. -/
scoped instance instIsIsometricSMulUnitaryReal (d : ℕ) :
    IsIsometricSMul (unitary ℝ) (EuclideanSpace ℝ (Fin d)) where
  isometry_smul u := Isometry.of_dist_eq fun x y ↦ by
    rcases unitary_real_eq_one_or_neg_one u with rfl | rfl
    · simp
    · rw [neg_one_unitary_smul, neg_one_unitary_smul, dist_neg_neg]
/-- Multiplicative isomorphism between $O(1)$ and `Equiv.Perm (Fin 2)`. -/
def orthogonalOneEquivPermTwo : Matrix.orthogonalGroup (Fin 1) ℝ ≃* Equiv.Perm (Fin 2) :=
  orthogonalOneEquivUnitary.trans unitaryRealEquivPermTwo

private lemma orbit_unitary_real_eq (x : EuclideanSpace ℝ (Fin d)) :
    MulAction.orbit (unitary ℝ) x = {x, -x} := by
  ext y; simp only [MulAction.mem_orbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hu; rcases unitary_real_eq_one_or_neg_one u with rfl | rfl <;> simp [neg_one_unitary_smul]
  · rcases h with rfl | rfl <;> [exact ⟨1, one_smul _ _⟩; exact ⟨-1, neg_one_unitary_smul _⟩]

/-- The phase-retrieval quotient space $\widehat{\mathbb{R}^d} = \mathbb{R}^d / O(1)$. -/
@[expose] def PhaseQuotient (d : ℕ) : Type :=
  MulAction.orbitRel.Quotient (unitary ℝ) (EuclideanSpace ℝ (Fin d))
/-- Canonical equivalence between `PhaseQuotient d` and `MulAction.orbitRel.Quotient`. -/
def PhaseQuotient.toOrbitQuotient :
    PhaseQuotient d ≃ MulAction.orbitRel.Quotient (unitary ℝ) (EuclideanSpace ℝ (Fin d)) :=
  Equiv.refl _
/-- Orbit projection from `EuclideanSpace ℝ (Fin d)` onto `PhaseQuotient d`. -/
def phaseQuotientMk (x : EuclideanSpace ℝ (Fin d)) : PhaseQuotient d :=
  PhaseQuotient.toOrbitQuotient.symm (Quotient.mk'' x)
theorem phaseQuotientMk_def (x : EuclideanSpace ℝ (Fin d)) :
    phaseQuotientMk x = PhaseQuotient.toOrbitQuotient.symm (Quotient.mk'' x) := by rfl
@[simp] theorem toOrbitQuotient_phaseQuotientMk (x : EuclideanSpace ℝ (Fin d)) :
    PhaseQuotient.toOrbitQuotient (phaseQuotientMk x) = Quotient.mk'' x := by rfl
theorem phaseQuotientMk_surjective : Function.Surjective (phaseQuotientMk (d := d)) := fun q ↦
  let ⟨x, hx⟩ := Quotient.mk''_surjective (PhaseQuotient.toOrbitQuotient q)
  ⟨x, PhaseQuotient.toOrbitQuotient.injective hx⟩
@[simp] theorem phaseQuotientMk_smul (u : unitary ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    phaseQuotientMk (u • x) = phaseQuotientMk x :=
  PhaseQuotient.toOrbitQuotient.injective MulAction.orbitRel.Quotient.quotient_smul_eq
@[simp] theorem phaseQuotientMk_neg (x : EuclideanSpace ℝ (Fin d)) :
    phaseQuotientMk (-x) = phaseQuotientMk x := by
  rw [← neg_one_unitary_smul x, phaseQuotientMk_smul]
@[simp] theorem phaseQuotientMk_eq_iff {x y : EuclideanSpace ℝ (Fin d)} :
    phaseQuotientMk x = phaseQuotientMk y ↔ x = y ∨ x = -y := by
  change (Quotient.mk'' x : MulAction.orbitRel.Quotient (unitary ℝ) _) = Quotient.mk'' y ↔ _
  rw [Quotient.eq'', MulAction.orbitRel_apply, orbit_unitary_real_eq]; simp
/-- Metric space structure on `PhaseQuotient d` via the canonical orbital metric. -/
instance instMetricSpacePhaseQuotient (d : ℕ) : MetricSpace (PhaseQuotient d) :=
  MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit (unitary ℝ) (EuclideanSpace ℝ (Fin d))
    fun x ↦ (Set.finite_range (· • x)).isClosed
theorem dist_phaseQuotientMk_eq_iInf (x y : EuclideanSpace ℝ (Fin d)) :
    dist (phaseQuotientMk x) (phaseQuotientMk y) = ⨅ u : unitary ℝ, ‖x - u • y‖ := by
  change MulAction.orbitDist (unitary ℝ) (Quotient.mk _ x) (Quotient.mk _ y) = _
  rw [MulAction.orbitDist_comm, MulAction.orbitDist_mk]; simp [iInf, dist_comm, dist_eq_norm]
@[simp] theorem dist_phaseQuotientMk (x y : EuclideanSpace ℝ (Fin d)) :
    dist (phaseQuotientMk x) (phaseQuotientMk y) = min ‖x - y‖ ‖x + y‖ := by
  rw [dist_phaseQuotientMk_eq_iInf]
  refine le_antisymm (le_min ?_ ?_) (le_ciInf fun u ↦ ?_)
  · simpa using ciInf_le (Finite.bddBelow_range fun u : unitary ℝ ↦ ‖x - u • y‖) 1
  · simpa [neg_one_unitary_smul, sub_neg_eq_add] using
      ciInf_le (Finite.bddBelow_range fun u : unitary ℝ ↦ ‖x - u • y‖) (-1)
  · rcases unitary_real_eq_one_or_neg_one u with rfl | rfl <;>
      simp [neg_one_unitary_smul, sub_neg_eq_add]
theorem lipschitzWith_phaseQuotientMk (d : ℕ) : LipschitzWith 1 (phaseQuotientMk (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [dist_eq_norm]
/-- Homeomorphism between `PhaseQuotient d` and the topological orbit quotient. -/
def phaseQuotientHomeomorph (d : ℕ) :
    PhaseQuotient d ≃ₜ MulAction.orbitRel.Quotient (unitary ℝ) (EuclideanSpace ℝ (Fin d)) :=
  have _ := MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_toTopologicalSpace
    (G := unitary ℝ) (X := EuclideanSpace ℝ (Fin d)) fun x ↦ (Set.finite_range (· • x)).isClosed
  ⟨PhaseQuotient.toOrbitQuotient, continuous_id, continuous_id⟩
theorem phaseQuotientHomeomorph_apply (d : ℕ) (q : PhaseQuotient d) :
    phaseQuotientHomeomorph d q = PhaseQuotient.toOrbitQuotient q := by rfl
@[simp] theorem phaseQuotientHomeomorph_symm_mk (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (phaseQuotientHomeomorph d).symm (Quotient.mk'' x) = phaseQuotientMk x := by rfl
/-- Equivalence between `PhaseQuotient d` and `Quotient (InnerProductSpace.phaseSetoid ℝ _)`. -/
def phaseQuotientEquivPhaseSetoid :
    PhaseQuotient d ≃ Quotient (InnerProductSpace.phaseSetoid ℝ (EuclideanSpace ℝ (Fin d))) where
  toFun := Quotient.lift (Quotient.mk _) fun _ _ hxy ↦
    Quotient.sound (InnerProductSpace.phaseSetoid_real_iff.mpr
      (phaseQuotientMk_eq_iff.mp (Quotient.sound hxy)))
  invFun := Quotient.lift phaseQuotientMk fun _ _ hxy ↦
    phaseQuotientMk_eq_iff.mpr (InnerProductSpace.phaseSetoid_real_iff.mp hxy)
  left_inv q := Quotient.inductionOn' q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn' q fun _ ↦ rfl
@[simp] theorem phaseQuotientEquivPhaseSetoid_mk (x : EuclideanSpace ℝ (Fin d)) :
    phaseQuotientEquivPhaseSetoid (phaseQuotientMk x) =
      Quotient.mk (InnerProductSpace.phaseSetoid ℝ _) x := by rfl

/-! ### $S_n$ permutation-matrix action, $\widehat{\mathbb{R}^{n \times d}}$, and orbit metric -/

/-- The $n \times n$ permutation matrix `Matrix.permMatrixHom σ` in $O(n)$. -/
def permMatrixOrthogonal (σ : Equiv.Perm (Fin n)) : Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.permMatrixHom σ, by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.permMatrixHom_apply, Matrix.transpose_permMatrix,
      inv_inv, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]⟩
private def permMatrixOrthogonalHom (n : ℕ) :
    Equiv.Perm (Fin n) →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun := permMatrixOrthogonal
  map_one' := by ext i j; simp [permMatrixOrthogonal]
  map_mul' σ τ := by ext i j; simp [permMatrixOrthogonal, mul_inv_rev]
private lemma permMatrixOrthogonal_injective (n : ℕ) :
    Function.Injective (permMatrixOrthogonalHom n) := by
  intro σ τ h
  have hv := congrArg (· *ᵥ fun k : Fin n ↦ (k : ℝ)) (congrArg Subtype.val h)
  simp only [permMatrixOrthogonalHom, permMatrixOrthogonal, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec] at hv
  ext j
  have hj : ((σ.symm (σ j) : Fin n) : ℝ) = ((τ.symm (σ j) : Fin n) : ℝ) := congrFun hv (σ j)
  rw [Equiv.symm_apply_apply] at hj
  have hτ := congrArg τ (Fin.ext (Nat.cast_injective hj.symm) : τ.symm (σ j) = j)
  rw [Equiv.apply_symm_apply] at hτ; exact congrArg Fin.val hτ
/-- Subgroup of $n \times n$ permutation matrices inside `Matrix.orthogonalGroup (Fin n) ℝ`. -/
def permMatrixSubgroup (n : ℕ) : Subgroup (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (permMatrixOrthogonalHom n).range
/-- Group isomorphism `Equiv.Perm (Fin n) ≃* permMatrixSubgroup n`. -/
def permEquivPermMatrixSubgroup (n : ℕ) : Equiv.Perm (Fin n) ≃* permMatrixSubgroup n :=
  MonoidHom.ofInjective (permMatrixOrthogonal_injective n)
@[simp] theorem coe_permEquivPermMatrixSubgroup (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    ((permEquivPermMatrixSubgroup n σ : Matrix.orthogonalGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.permMatrixHom σ := by rfl
/-- Multiplicative isomorphism between $O(1)$ and `permMatrixSubgroup 2`. -/
def orthogonalOneEquivPermMatrixTwo : Matrix.orthogonalGroup (Fin 1) ℝ ≃* permMatrixSubgroup 2 :=
  orthogonalOneEquivPermTwo.trans (permEquivPermMatrixSubgroup 2)
/-- Finite enumeration of `permMatrixSubgroup n`. -/
instance instFintypePermMatrixSubgroup (n : ℕ) : Fintype (permMatrixSubgroup n) :=
  Fintype.ofEquiv (Equiv.Perm (Fin n)) (permEquivPermMatrixSubgroup n).toEquiv
/-- Left-multiplication action of `permMatrixSubgroup n` on $n \times d$ real matrices. -/
instance instMulActionPermMatrixSubgroup (n d : ℕ) :
    MulAction (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) where
  smul P X := (P.1.1 : Matrix (Fin n) (Fin n) ℝ) * X
  one_smul X := Matrix.one_mul X
  mul_smul P Q X := Matrix.mul_assoc P.1.1 Q.1.1 X
theorem permMatrixSubgroup_smul_def (P : permMatrixSubgroup n) (X : Matrix (Fin n) (Fin d) ℝ) :
    P • X = (P.1.1 : Matrix (Fin n) (Fin n) ℝ) * X := by rfl
theorem permMatrixHom_mul_eq_submatrix (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin d) ℝ) :
    Matrix.permMatrixHom σ * X = X.submatrix (σ⁻¹ : Equiv.Perm (Fin n)) id := by
  ext i j
  simp [Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Matrix.mul_apply]
theorem frobenius_norm_permMatrixHom_mul (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin d) ℝ) :
    ‖Matrix.permMatrixHom σ * X‖ = ‖X‖ := by
  rw [permMatrixHom_mul_eq_submatrix, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1; exact Equiv.sum_comp (σ⁻¹ : Equiv.Perm (Fin n)) fun i ↦ ∑ j, ‖X i j‖ ^ (2 : ℝ)
@[simp] theorem frobenius_norm_permMatrix_smul (P : permMatrixSubgroup n)
    (X : Matrix (Fin n) (Fin d) ℝ) : ‖P • X‖ = ‖X‖ := by
  obtain ⟨σ, rfl⟩ := (permEquivPermMatrixSubgroup n).surjective P
  exact frobenius_norm_permMatrixHom_mul σ X
/-- Left multiplication by `permMatrixSubgroup n` is isometric for the Frobenius metric. -/
instance instIsIsometricSMulPermMatrixSubgroup (n d : ℕ) :
    IsIsometricSMul (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) where
  isometry_smul P := Isometry.of_dist_eq fun X Y ↦ by
    rw [dist_eq_norm, dist_eq_norm, permMatrixSubgroup_smul_def, permMatrixSubgroup_smul_def,
      ← Matrix.mul_sub, ← permMatrixSubgroup_smul_def, frobenius_norm_permMatrix_smul]

/-- The permutation-orbit quotient space $\widehat{\mathbb{R}^{n \times d}} =
\mathbb{R}^{n \times d} / S_n$. -/
@[expose] def PermQuotient (n d : ℕ) : Type :=
  MulAction.orbitRel.Quotient (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ)
/-- Canonical equivalence between `PermQuotient n d` and `MulAction.orbitRel.Quotient`. -/
def PermQuotient.toOrbitQuotient :
    PermQuotient n d ≃
      MulAction.orbitRel.Quotient (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) :=
  Equiv.refl _
/-- Orbit projection from `Matrix (Fin n) (Fin d) ℝ` onto `PermQuotient n d`. -/
def permQuotientMk (X : Matrix (Fin n) (Fin d) ℝ) : PermQuotient n d :=
  PermQuotient.toOrbitQuotient.symm (Quotient.mk'' X)
theorem permQuotientMk_surjective : Function.Surjective (permQuotientMk (n := n) (d := d)) :=
  fun q ↦ let ⟨X, hX⟩ := Quotient.mk''_surjective (PermQuotient.toOrbitQuotient q)
    ⟨X, PermQuotient.toOrbitQuotient.injective hX⟩
@[simp] theorem permQuotientMk_smul (P : permMatrixSubgroup n) (X : Matrix (Fin n) (Fin d) ℝ) :
    permQuotientMk (P • X) = permQuotientMk X :=
  PermQuotient.toOrbitQuotient.injective MulAction.orbitRel.Quotient.quotient_smul_eq
theorem permQuotientMk_permMatrixHom_mul (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin d) ℝ) :
    permQuotientMk (Matrix.permMatrixHom σ * X) = permQuotientMk X :=
  permQuotientMk_smul (permEquivPermMatrixSubgroup n σ) X
theorem permQuotientMk_eq_iff {X Y : Matrix (Fin n) (Fin d) ℝ} :
    permQuotientMk X = permQuotientMk Y ↔
      ∃ σ : Equiv.Perm (Fin n), X = Matrix.permMatrixHom σ * Y := by
  rw [show permQuotientMk X = permQuotientMk Y ↔ ∃ P : permMatrixSubgroup n, P • Y = X from
    Quotient.eq''.trans MulAction.orbitRel_apply]
  refine (permEquivPermMatrixSubgroup n).symm.toEquiv.exists_congr fun P ↦ ?_
  obtain ⟨σ, rfl⟩ := (permEquivPermMatrixSubgroup n).surjective P
  simp [permMatrixSubgroup_smul_def, eq_comm]
/-- Natural quotient metric space structure on `PermQuotient n d` via the orbital metric. -/
instance instMetricSpacePermQuotient (n d : ℕ) : MetricSpace (PermQuotient n d) :=
  MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit (permMatrixSubgroup n)
    (Matrix (Fin n) (Fin d) ℝ) fun X ↦ (Set.finite_range (· • X)).isClosed
section PermDist
variable (X Y : Matrix (Fin n) (Fin d) ℝ)
theorem dist_permQuotientMk :
    dist (permQuotientMk X) (permQuotientMk Y) = ⨅ P : permMatrixSubgroup n, ‖X - P • Y‖ := by
  change MulAction.orbitDist (permMatrixSubgroup n) (Quotient.mk _ X) (Quotient.mk _ Y) = _
  rw [MulAction.orbitDist_comm, MulAction.orbitDist_mk]; simp [iInf, dist_comm, dist_eq_norm]
theorem dist_permQuotientMk_le_permMatrixHom_mul (σ : Equiv.Perm (Fin n)) :
    dist (permQuotientMk X) (permQuotientMk Y) ≤ ‖X - Matrix.permMatrixHom σ * Y‖ := by
  rw [dist_permQuotientMk]
  exact ciInf_le (Finite.bddBelow_range fun Q : permMatrixSubgroup n ↦ ‖X - Q • Y‖)
    (permEquivPermMatrixSubgroup n σ)
theorem dist_permQuotientMk_eq_inf' : dist (permQuotientMk X) (permQuotientMk Y) =
    Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin n) ↦ ‖X - Matrix.permMatrixHom σ * Y‖) := by
  rw [dist_permQuotientMk, ← (permEquivPermMatrixSubgroup n).toEquiv.iInf_congr fun _ ↦ rfl]
  exact le_antisymm (Finset.le_inf' _ _ fun σ _ ↦ ciInf_le (Finite.bddBelow_range _) σ)
    (le_ciInf fun σ ↦ Finset.inf'_le _ (Finset.mem_univ σ))
theorem exists_perm_dist_permQuotientMk_eq : ∃ σ : Equiv.Perm (Fin n),
    dist (permQuotientMk X) (permQuotientMk Y) = ‖X - Matrix.permMatrixHom σ * Y‖ := by
  have : DiscreteTopology (permMatrixSubgroup n) := Finite.instDiscreteTopology
  have hc : ContinuousSMul (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) :=
    ⟨continuous_prod_of_discrete_left.mpr fun P ↦ (isometry_smul _ P).continuous⟩
  obtain ⟨P, hP⟩ := @MulAction.exists_dist_smul_eq_orbitDist
    (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) _ _ _ _ _ hc _ Y X
  obtain ⟨σ, rfl⟩ := (permEquivPermMatrixSubgroup n).surjective P; refine ⟨σ, ?_⟩
  change MulAction.orbitDist (permMatrixSubgroup n) (Quotient.mk _ X) (Quotient.mk _ Y) = _
  rw [MulAction.orbitDist_comm, ← hP, dist_comm, dist_eq_norm]; rfl
end PermDist

/-- The $2 \times 2$ row-swap permutation matrix $\begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
theorem swapMatrix_def : swapMatrix = Matrix.of ![![0, 1], ![1, 0]] := by rfl
@[simp, grind =] theorem swapMatrix_apply (i j : Fin 2) :
    swapMatrix i j = (![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℝ) i j := by rfl
theorem permMatrixHom_swap_zero_one :
    Matrix.permMatrixHom (Equiv.swap (0 : Fin 2) 1) = swapMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.permMatrixHom_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
@[simp] theorem swapMatrix_mul_swapMatrix : swapMatrix * swapMatrix = 1 := by
  rw [← permMatrixHom_swap_zero_one, ← map_mul, Equiv.swap_mul_self, map_one]
@[simp] theorem frobenius_norm_swapMatrix_mul (X : Matrix (Fin 2) (Fin d) ℝ) :
    ‖swapMatrix * X‖ = ‖X‖ := by
      rw [← permMatrixHom_swap_zero_one, frobenius_norm_permMatrixHom_mul]
@[simp] theorem permQuotientMk_two_swapMatrix_mul (X : Matrix (Fin 2) (Fin d) ℝ) :
    permQuotientMk (swapMatrix * X) = permQuotientMk X := by
  rw [← permMatrixHom_swap_zero_one, permQuotientMk_permMatrixHom_mul]
@[simp] theorem permQuotientMk_two_eq_iff {X Y : Matrix (Fin 2) (Fin d) ℝ} :
    permQuotientMk X = permQuotientMk Y ↔ X = Y ∨ X = swapMatrix * Y := by
  rw [permQuotientMk_eq_iff]; refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hσ; rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl <;>
      [exact Or.inl (by simp); exact Or.inr (by rw [permMatrixHom_swap_zero_one])]
  · rcases h with rfl | rfl <;>
      [exact ⟨1, by simp⟩; exact ⟨Equiv.swap 0 1, by rw [permMatrixHom_swap_zero_one]⟩]
@[simp] theorem dist_permQuotientMk_two (X Y : Matrix (Fin 2) (Fin d) ℝ) :
    dist (permQuotientMk X) (permQuotientMk Y) = min ‖X - Y‖ ‖X - swapMatrix * Y‖ := by
  refine le_antisymm (le_min ?_ ?_) ?_
  · simpa only [map_one, Matrix.one_mul] using dist_permQuotientMk_le_permMatrixHom_mul X Y 1
  · simpa only [permMatrixHom_swap_zero_one] using
      dist_permQuotientMk_le_permMatrixHom_mul X Y (Equiv.swap 0 1)
  · obtain ⟨σ, hσ⟩ := exists_perm_dist_permQuotientMk_eq X Y; rw [hσ]
    rcases perm_fin_two_eq_one_or_swap σ with rfl | rfl
    · rw [map_one, Matrix.one_mul]; exact min_le_left _ _
    · rw [permMatrixHom_swap_zero_one]; exact min_le_right _ _
theorem lipschitzWith_permQuotientMk (n d : ℕ) :
    LipschitzWith 1 (permQuotientMk (n := n) (d := d)) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro X Y
  have h := dist_permQuotientMk_le_permMatrixHom_mul X Y 1
  rw [map_one, Matrix.one_mul, ← dist_eq_norm] at h; simpa using h
/-- Homeomorphism between `PermQuotient n d` and the topological orbit quotient. -/
def permQuotientHomeomorph (n d : ℕ) :
    PermQuotient n d ≃ₜ
      MulAction.orbitRel.Quotient (permMatrixSubgroup n) (Matrix (Fin n) (Fin d) ℝ) :=
  have _ := MulAction.orbitRelQuotientMetricSpaceOfIsClosedOrbit_toTopologicalSpace
    (G := permMatrixSubgroup n) (X := Matrix (Fin n) (Fin d) ℝ)
    fun X ↦ (Set.finite_range (· • X)).isClosed
  ⟨PermQuotient.toOrbitQuotient, continuous_id, continuous_id⟩
theorem permQuotientHomeomorph_apply (n d : ℕ) (q : PermQuotient n d) :
    permQuotientHomeomorph n d q = PermQuotient.toOrbitQuotient q := by rfl
@[simp] theorem permQuotientHomeomorph_symm_mk (n d : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) :
    (permQuotientHomeomorph n d).symm (Quotient.mk'' X) = permQuotientMk X := by rfl

/-! ### Bi-Lipschitz maps -/

section BiLipschitz
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
/-- A map `f : X → Y` is $(A, B)$-bi-Lipschitz via `BiLipschitzWith`. -/
abbrev IsBiLipschitzMap (f : X → Y) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ BiLipschitzWith (Real.toNNReal A)⁻¹ (Real.toNNReal B) f
theorem isBiLipschitzMap_def {f : X → Y} {A B : ℝ} : IsBiLipschitzMap f A B =
    (0 < A ∧ A ≤ B ∧ BiLipschitzWith (Real.toNNReal A)⁻¹ (Real.toNNReal B) f) := rfl
theorem isBiLipschitzMap_iff {f : X → Y} {A B : ℝ} : IsBiLipschitzMap f A B ↔
    0 < A ∧ A ≤ B ∧ ∀ x₁ x₂ : X,
      A * dist x₁ x₂ ≤ dist (f x₁) (f x₂) ∧ dist (f x₁) (f x₂) ≤ B * dist x₁ x₂ := by
  refine ⟨fun ⟨hA, hAB, hbi⟩ ↦ ⟨hA, hAB, fun x₁ x₂ ↦ ?_⟩,
    fun ⟨hA, hAB, hdist⟩ ↦ ⟨hA, hAB, biLipschitzWith_iff_dist.mpr fun x₁ x₂ ↦ ?_⟩⟩
  · have h := biLipschitzWith_iff_dist.mp hbi x₁ x₂
    simp only [NNReal.coe_inv, Real.coe_toNNReal A hA.le,
      Real.coe_toNNReal B (hA.le.trans hAB)] at h
    exact ⟨by linarith [(le_inv_mul_iff₀ hA).mp h.1], h.2⟩
  · simp only [NNReal.coe_inv, Real.coe_toNNReal A hA.le, Real.coe_toNNReal B (hA.le.trans hAB)]
    exact ⟨(le_inv_mul_iff₀ hA).mpr (by linarith [(hdist x₁ x₂).1]), (hdist x₁ x₂).2⟩
theorem isBiLipschitzMap_iff_lipschitzWith_and_antilipschitzWith {f : X → Y} {A B : ℝ} :
    IsBiLipschitzMap f A B ↔
      0 < A ∧ A ≤ B ∧ LipschitzWith (Real.toNNReal B) f ∧
        AntilipschitzWith (Real.toNNReal A)⁻¹ f :=
  ⟨fun ⟨hA, hAB, h⟩ ↦ ⟨hA, hAB, h.lipschitzWith, h.antilipschitzWith⟩,
    fun ⟨hA, hAB, hl, ha⟩ ↦ ⟨hA, hAB, biLipschitzWith_iff.mpr ⟨ha, hl⟩⟩⟩
theorem IsBiLipschitzMap.lipschitzWith {f : X → Y} {A B : ℝ} (hf : IsBiLipschitzMap f A B) :
    LipschitzWith (Real.toNNReal B) f := hf.2.2.lipschitzWith
theorem IsBiLipschitzMap.antilipschitzWith {f : X → Y} {A B : ℝ} (hf : IsBiLipschitzMap f A B) :
    AntilipschitzWith (Real.toNNReal A)⁻¹ f := hf.2.2.antilipschitzWith
theorem IsBiLipschitzMap.injective {X' : Type*} [MetricSpace X'] {f : X' → Y} {A B : ℝ}
    (hf : IsBiLipschitzMap f A B) : Function.Injective f := hf.2.2.injective
end BiLipschitz

/-! ### Analysis operator $T_A$, phaseless encoder $\alpha_A$, and complement property -/

section FrameEncoders
variable (A : Matrix (Fin d) (Fin D) ℝ)
/-- Frame analysis operator $T_A : \mathbb{R}^d \to \mathbb{R}^D$. -/
def analysisOp : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin D) where
  toFun x := WithLp.toLp 2 fun k ↦ ⟪x, Matrix.frameCol A k⟫_ℝ
  map_add' x y := by ext k; simp [inner_add_left]
  map_smul' c x := by ext k; simp [inner_smul_left]
@[simp, grind =] theorem analysisOp_apply (x : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    analysisOp A x k = ⟪x, Matrix.frameCol A k⟫_ℝ := by rfl
theorem analysisOp_eq_tauCeti_analysisMap :
    analysisOp A = TauCeti.analysisMap ℝ (Matrix.frameCol A) := by ext x k; simp [real_inner_comm]
theorem analysisOp_eq_toEuclideanLin_transpose : analysisOp A = Matrix.toEuclideanLin Aᵀ := by
  ext x k; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
theorem norm_analysisOp_sq (x : EuclideanSpace ℝ (Fin d)) :
    ‖analysisOp A x‖ ^ 2 = ∑ k : Fin D, ⟪x, Matrix.frameCol A k⟫_ℝ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- Raw phaseless measurement map $\alpha_A(x) = (|\langle x, a_k \rangle|)_{k = 1}^D$. -/
def alphaRaw (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun k ↦ |⟪x, Matrix.frameCol A k⟫_ℝ|
theorem alphaRaw_def (x : EuclideanSpace ℝ (Fin d)) :
    alphaRaw A x = WithLp.toLp 2 fun k ↦ |⟪x, Matrix.frameCol A k⟫_ℝ| := by rfl
@[simp, grind =] theorem alphaRaw_apply (x : EuclideanSpace ℝ (Fin d)) (k : Fin D) :
    alphaRaw A x k = |⟪x, Matrix.frameCol A k⟫_ℝ| := by rfl
@[simp] theorem alphaRaw_zero : alphaRaw A 0 = 0 := by ext k; simp
@[simp] theorem alphaRaw_neg (x : EuclideanSpace ℝ (Fin d)) : alphaRaw A (-x) = alphaRaw A x := by
  ext k; simp
theorem alphaRaw_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alphaRaw A (c • x) = |c| • alphaRaw A x := by ext k; simp [inner_smul_left, abs_mul]
@[simp] theorem alphaRaw_unitary_smul (u : unitary ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    alphaRaw A (u • x) = alphaRaw A x := by
  rcases unitary_real_eq_one_or_neg_one u with rfl | rfl <;> simp [neg_one_unitary_smul]
theorem norm_alphaRaw_sub_sq (x y : EuclideanSpace ℝ (Fin d)) :
    ‖alphaRaw A x - alphaRaw A y‖ ^ 2 =
      ∑ k : Fin D, (|⟪x, Matrix.frameCol A k⟫_ℝ| - |⟪y, Matrix.frameCol A k⟫_ℝ|) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
/-- Quotient phaseless encoder $\alpha_A : \widehat{\mathbb{R}^d} \to \mathbb{R}^D$. -/
def alphaMap : PhaseQuotient d → EuclideanSpace ℝ (Fin D) :=
  TauCeti.MulAction.orbitRelQuotientLift (alphaRaw A) (alphaRaw_unitary_smul A) ∘
    PhaseQuotient.toOrbitQuotient
theorem alphaMap_def : alphaMap A =
    TauCeti.MulAction.orbitRelQuotientLift (alphaRaw A) (alphaRaw_unitary_smul A) ∘
      PhaseQuotient.toOrbitQuotient := by rfl
@[simp, grind =] theorem alphaMap_mk (x : EuclideanSpace ℝ (Fin d)) :
    alphaMap A (phaseQuotientMk x) = alphaRaw A x := by
  exact TauCeti.MulAction.orbitRelQuotientLift_mk x
theorem alphaMap_eq_modulusQuotientMap (q : PhaseQuotient d) :
    alphaMap A q = WithLp.toLp 2 (InnerProductSpace.modulusQuotientMap ℝ (Matrix.frameCol A)
      (phaseQuotientEquivPhaseSetoid q)) := by
  obtain ⟨x, rfl⟩ := phaseQuotientMk_surjective q
  ext k; simp [InnerProductSpace.modulusQuotientMap_mk, real_inner_comm]
end FrameEncoders

/-- A matrix `A` is a spanning frame in $\mathbb{R}^d$ if its columns span $\mathbb{R}^d$. -/
abbrev IsSpanningFrame (A : Matrix (Fin d) (Fin D) ℝ) : Prop :=
  Submodule.span ℝ (Set.range (Matrix.frameCol A)) = ⊤
theorem isSpanningFrame_iff {A : Matrix (Fin d) (Fin D) ℝ} :
    IsSpanningFrame A ↔ Submodule.span ℝ (Set.range (Matrix.frameCol A)) = ⊤ := Iff.rfl
theorem isSpanningFrame_iff_isFrame {A : Matrix (Fin d) (Fin D) ℝ} :
    IsSpanningFrame A ↔ FiniteFrame.IsFrame ℝ (Matrix.frameCol A) :=
  (FiniteFrame.isFrame_iff_span_range_eq_top (𝕜 := ℝ)).symm
theorem IsSpanningFrame.isFrame {A : Matrix (Fin d) (Fin D) ℝ} (h : IsSpanningFrame A) :
    FiniteFrame.IsFrame ℝ (Matrix.frameCol A) :=
  isSpanningFrame_iff_isFrame.mp h
theorem isSpanningFrame_iff_injective_analysisOp {A : Matrix (Fin d) (Fin D) ℝ} :
    IsSpanningFrame A ↔ Function.Injective (analysisOp A) := by
  dsimp only [IsSpanningFrame]
  rw [analysisOp_eq_tauCeti_analysisMap, ← LinearMap.ker_eq_bot,
    ← TauCeti.range_synthesisMap (𝕜 := ℝ) (Matrix.frameCol A), ← Submodule.orthogonal_eq_bot_iff]
  have hker : (LinearMap.range (TauCeti.synthesisMap ℝ (Matrix.frameCol A)))ᗮ =
      LinearMap.ker (TauCeti.analysisMap ℝ (Matrix.frameCol A)) := by
    ext x; simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker,
      forall_exists_index, forall_apply_eq_imp_iff, TauCeti.inner_synthesisMap_left]
    exact ⟨fun h ↦ inner_self_eq_zero.mp (h _), fun h a ↦ by rw [h, inner_zero_right]⟩
  rw [hker]
/-- Phase retrievable frame via `InnerProductSpace.DoesSignRetrieval (Matrix.frameCol A)`. -/
abbrev IsPhaseRetrievableFrame (A : Matrix (Fin d) (Fin D) ℝ) : Prop :=
  InnerProductSpace.DoesSignRetrieval (Matrix.frameCol A)
theorem isPhaseRetrievableFrame_iff_injective_alphaMap {A : Matrix (Fin d) (Fin D) ℝ} :
    IsPhaseRetrievableFrame A ↔ Function.Injective (alphaMap A) := by
  have h : alphaMap A = (WithLp.equiv 2 (Fin D → ℝ)).symm ∘
      InnerProductSpace.modulusQuotientMap ℝ (Matrix.frameCol A) ∘
      phaseQuotientEquivPhaseSetoid := funext (alphaMap_eq_modulusQuotientMap A)
  rw [show IsPhaseRetrievableFrame A ↔ _ from
      InnerProductSpace.doesSignRetrieval_iff_injective_quotient _, h,
    (WithLp.equiv 2 _).symm.injective.of_comp_iff, Equiv.injective_comp]
theorem isPhaseRetrievableFrame_iff {A : Matrix (Fin d) (Fin D) ℝ} :
    IsPhaseRetrievableFrame A ↔ Function.Injective (alphaMap A) :=
  isPhaseRetrievableFrame_iff_injective_alphaMap
theorem isPhaseRetrievableFrame_iff_forall {A : Matrix (Fin d) (Fin D) ℝ} :
    IsPhaseRetrievableFrame A ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), alphaRaw A x = alphaRaw A y → x = y ∨ x = -y := by
  dsimp only [IsPhaseRetrievableFrame]; rw [InnerProductSpace.doesSignRetrieval_iff]
  refine forall₂_congr fun x y ↦ imp_congr ?_ Iff.rfl
  simp only [PiLp.ext_iff, alphaRaw_apply, real_inner_comm]
theorem isPhaseRetrievableFrame_iff_doesPhaseRetrieval {A : Matrix (Fin d) (Fin D) ℝ} :
    IsPhaseRetrievableFrame A ↔ InnerProductSpace.DoesPhaseRetrieval ℝ (Matrix.frameCol A) :=
  InnerProductSpace.doesSignRetrieval_iff_doesPhaseRetrieval (Matrix.frameCol A)
theorem IsPhaseRetrievableFrame.injective_analysisOp {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsPhaseRetrievableFrame A) : Function.Injective (analysisOp A) :=
  analysisOp_eq_tauCeti_analysisMap A ▸ h.injective_analysisMap
theorem IsPhaseRetrievableFrame.isSpanningFrame {A : Matrix (Fin d) (Fin D) ℝ}
    (h : IsPhaseRetrievableFrame A) : IsSpanningFrame A := h.span_range_eq_top
/-- Complement property via `InnerProductSpace.HasComplementProperty ℝ (Matrix.frameCol A)`. -/
abbrev HasComplementProperty (A : Matrix (Fin d) (Fin D) ℝ) : Prop :=
  InnerProductSpace.HasComplementProperty ℝ (Matrix.frameCol A)
theorem hasComplementProperty_iff {A : Matrix (Fin d) (Fin D) ℝ} : HasComplementProperty A ↔
    ∀ I : Finset (Fin D), Submodule.span ℝ (Matrix.frameCol A '' (I : Set (Fin D))) = ⊤ ∨
      Submodule.span ℝ (Matrix.frameCol A '' ((Iᶜ : Finset (Fin D)) : Set (Fin D))) = ⊤ :=
  InnerProductSpace.hasComplementProperty_iff_finset ℝ (Matrix.frameCol A)
/-- **Balan–Casazza–Edidin complement-property theorem** over $\mathbb{R}$. -/
theorem isPhaseRetrievableFrame_iff_hasComplementProperty {A : Matrix (Fin d) (Fin D) ℝ} :
    IsPhaseRetrievableFrame A ↔ HasComplementProperty A :=
  InnerProductSpace.doesSignRetrieval_iff_hasComplementProperty (Matrix.frameCol A)

/-! ### Sorting encoder $\beta_A$ and universal keys -/

/-- Decreasing rearrangement of `v : Fin n → ℝ`, given by `v ∘ Tuple.sortDesc v`. -/
def sortDescVec (v : Fin n → ℝ) : Fin n → ℝ := v ∘ Tuple.sortDesc v
theorem sortDescVec_def (v : Fin n → ℝ) : sortDescVec v = v ∘ Tuple.sortDesc v := by rfl
theorem sortDescVec_eq_comp_sort_rev (v : Fin n → ℝ) :
    sortDescVec v = v ∘ Tuple.sort v ∘ Fin.revPerm := Tuple.comp_sort_comp_rev_eq_comp_sortDesc.symm
theorem antitone_sortDescVec (v : Fin n → ℝ) : Antitone (sortDescVec v) := Tuple.antitone_sortDesc v
theorem exists_perm_sortDescVec (v : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), sortDescVec v = Matrix.permMatrixHom σ *ᵥ v :=
  ⟨(Tuple.sortDesc v)⁻¹, by
    rw [Matrix.permMatrixHom_apply, inv_inv, Matrix.permMatrix_mulVec, sortDescVec_def]⟩
theorem sortDescVec_eq_of_antitone_comp_perm {v : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (h : Antitone (v ∘ σ)) : v ∘ σ = sortDescVec v :=
  Tuple.unique_antitone h (Tuple.antitone_sortDesc v)
@[simp] theorem sortDescVec_comp_perm (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortDescVec (v ∘ σ) = sortDescVec v := Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc
theorem sortDescVec_permMatrixHom_mulVec (v : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sortDescVec (Matrix.permMatrixHom σ *ᵥ v) = sortDescVec v := by
  rw [Matrix.permMatrixHom_apply, Matrix.permMatrix_mulVec, sortDescVec_comp_perm]
theorem sum_sq_sortDescVec (v : Fin n → ℝ) : (∑ i, sortDescVec v i ^ 2) = ∑ i, v i ^ 2 :=
  Equiv.sum_comp (Tuple.sortDesc v) fun i ↦ v i ^ 2
@[simp] theorem sortDescVec_zero : sortDescVec (0 : Fin n → ℝ) = 0 := by rfl
private lemma sortDescVec_two_eq (v : Fin 2 → ℝ) :
    sortDescVec v = ![max (v 0) (v 1), min (v 0) (v 1)] := by
  have ha : Antitone (![max (v 0) (v 1), min (v 0) (v 1)] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 2), v ∘ σ = ![max (v 0) (v 1), min (v 0) (v 1)] := by
    rcases le_total (v 1) (v 0) with h | h
    · exact ⟨1, by ext i; fin_cases i <;> simp [max_eq_left h, min_eq_right h]⟩
    · exact ⟨Equiv.swap 0 1, by ext i; fin_cases i <;> simp [max_eq_right h, min_eq_left h]⟩
  exact (sortDescVec_eq_of_antitone_comp_perm (hσ.symm ▸ ha)).symm.trans hσ
@[simp] theorem sortDescVec_two_zero (v : Fin 2 → ℝ) : sortDescVec v 0 = max (v 0) (v 1) := by
  rw [sortDescVec_two_eq]; simp
@[simp] theorem sortDescVec_two_one (v : Fin 2 → ℝ) : sortDescVec v 1 = min (v 0) (v 1) := by
  rw [sortDescVec_two_eq]; simp

/-- Column-wise decreasing-sort operator $\downarrow M$ on `Matrix (Fin n) (Fin D) ℝ`. -/
def colSortDesc (M : Matrix (Fin n) (Fin D) ℝ) : Matrix (Fin n) (Fin D) ℝ :=
  fun i k ↦ sortDescVec (fun r ↦ M r k) i
theorem colSortDesc_def (M : Matrix (Fin n) (Fin D) ℝ) :
    colSortDesc M = fun i k ↦ sortDescVec (fun r ↦ M r k) i := by rfl
@[simp, grind =] theorem colSortDesc_apply (M : Matrix (Fin n) (Fin D) ℝ) (i : Fin n) (k : Fin D) :
    colSortDesc M i k = sortDescVec (fun r ↦ M r k) i := by rfl
@[simp] theorem colSortDesc_zero : colSortDesc (0 : Matrix (Fin n) (Fin D) ℝ) = 0 := by
  ext i k; change sortDescVec (0 : Fin n → ℝ) i = 0; simp
@[simp] theorem colSortDesc_permMatrix_smul (P : permMatrixSubgroup n)
    (M : Matrix (Fin n) (Fin D) ℝ) : colSortDesc (P • M) = colSortDesc M := by
  obtain ⟨σ, rfl⟩ := (permEquivPermMatrixSubgroup n).surjective P
  ext i k; rw [permMatrixSubgroup_smul_def, coe_permEquivPermMatrixSubgroup,
    permMatrixHom_mul_eq_submatrix]
  exact congrFun (sortDescVec_comp_perm (fun r ↦ M r k) (σ⁻¹ : Equiv.Perm (Fin n))) i
@[simp] theorem frobenius_norm_colSortDesc (M : Matrix (Fin n) (Fin D) ℝ) :
    ‖colSortDesc M‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]; congr 1
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun i k ↦ ‖M i k‖ ^ (2 : ℝ))]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using sum_sq_sortDescVec fun r ↦ M r k

section BetaEncoder
variable (A : Matrix (Fin d) (Fin D) ℝ)
/-- Raw column-sorting encoder $\beta_A(X) = \downarrow(X A)$. -/
def betaRaw (X : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin D) ℝ := colSortDesc (X * A)
theorem betaRaw_def (X : Matrix (Fin n) (Fin d) ℝ) : betaRaw A X = colSortDesc (X * A) := by rfl
@[simp, grind =] theorem betaRaw_apply (X : Matrix (Fin n) (Fin d) ℝ) (i : Fin n) (k : Fin D) :
    betaRaw A X i k = sortDescVec (fun r ↦ (X * A) r k) i := by rfl
theorem antitone_col_betaRaw (X : Matrix (Fin n) (Fin d) ℝ) (k : Fin D) :
    Antitone fun i : Fin n ↦ betaRaw A X i k := antitone_sortDescVec fun r ↦ (X * A) r k
theorem exists_perm_col_betaRaw (X : Matrix (Fin n) (Fin d) ℝ) (k : Fin D) :
    ∃ P : permMatrixSubgroup n,
      (fun i ↦ betaRaw A X i k) = (P • X) *ᵥ (Matrix.frameCol A k).ofLp := by
  have hcol : (fun r ↦ (X * A) r k) = X *ᵥ (Matrix.frameCol A k).ofLp := by
    ext r; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  obtain ⟨σ, hσ⟩ := exists_perm_sortDescVec (X *ᵥ (Matrix.frameCol A k).ofLp)
  refine ⟨permEquivPermMatrixSubgroup n σ, ?_⟩
  rw [permMatrixSubgroup_smul_def, coe_permEquivPermMatrixSubgroup, ← Matrix.mulVec_mulVec, ← hσ]
  ext i; rw [betaRaw_apply, hcol]
@[simp] theorem betaRaw_zero : betaRaw A (0 : Matrix (Fin n) (Fin d) ℝ) = 0 := by simp [betaRaw]
@[simp] theorem betaRaw_permMatrix_smul (P : permMatrixSubgroup n) (X : Matrix (Fin n) (Fin d) ℝ) :
    betaRaw A (P • X) = betaRaw A X := by
  have hmul : (P • X) * A = P • (X * A) := by simp [permMatrixSubgroup_smul_def, Matrix.mul_assoc]
  rw [betaRaw, hmul, colSortDesc_permMatrix_smul, ← betaRaw]
theorem betaRaw_permMatrixHom_mul (σ : Equiv.Perm (Fin n)) (X : Matrix (Fin n) (Fin d) ℝ) :
    betaRaw A (Matrix.permMatrixHom σ * X) = betaRaw A X :=
  betaRaw_permMatrix_smul A (permEquivPermMatrixSubgroup n σ) X
/-- Quotient sorting encoder $\beta_A : \widehat{\mathbb{R}^{n \times d}} \to
\mathbb{R}^{n \times D}$. -/
def betaMap : PermQuotient n d → Matrix (Fin n) (Fin D) ℝ :=
  TauCeti.MulAction.orbitRelQuotientLift (betaRaw A) (betaRaw_permMatrix_smul A) ∘
    PermQuotient.toOrbitQuotient
theorem betaMap_def : betaMap (n := n) A = TauCeti.MulAction.orbitRelQuotientLift (betaRaw A)
    (betaRaw_permMatrix_smul A) ∘ PermQuotient.toOrbitQuotient := by rfl
@[simp, grind =] theorem betaMap_mk (X : Matrix (Fin n) (Fin d) ℝ) :
    betaMap A (permQuotientMk X) = betaRaw A X := by
  exact TauCeti.MulAction.orbitRelQuotientLift_mk X
end BetaEncoder

/-- A matrix `A` is a universal key for $\mathbb{R}^{n \times d}$ if `betaMap (n := n) A` is
injective on `PermQuotient n d`. -/
abbrev IsUniversalKey (n : ℕ) (A : Matrix (Fin d) (Fin D) ℝ) : Prop :=
  Function.Injective (betaMap (n := n) A)
theorem isUniversalKey_iff {A : Matrix (Fin d) (Fin D) ℝ} :
    IsUniversalKey n A ↔ Function.Injective (betaMap (n := n) A) := Iff.rfl
theorem isUniversalKey_iff_forall {A : Matrix (Fin d) (Fin D) ℝ} :
    IsUniversalKey n A ↔ ∀ X Y : Matrix (Fin n) (Fin d) ℝ,
      betaRaw A X = betaRaw A Y → ∃ σ : Equiv.Perm (Fin n), X = Matrix.permMatrixHom σ * Y := by
  refine ⟨fun hinj X Y hXY ↦ permQuotientMk_eq_iff.mp (hinj (by simpa using hXY)),
    fun h p q hpq ↦ ?_⟩
  obtain ⟨X, rfl⟩ := permQuotientMk_surjective p; obtain ⟨Y, rfl⟩ := permQuotientMk_surjective q
  exact permQuotientMk_eq_iff.mpr (h X Y (by simpa using hpq))

end Papers.arxiv_2306_13111
