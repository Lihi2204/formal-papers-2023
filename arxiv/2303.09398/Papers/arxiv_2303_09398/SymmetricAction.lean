module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2303_09398.Basic

/-!
# Symmetric Group Action on Cycle Matrices and Solution Orbits

Formalization of Section 3 Part 1 (`sec_Sn_action.tex`,
lines 1--133) of Arpan Kanrar and Saikat Panja, *Cycle matrices: A combinatorial approach to the
solutions of Quantum Yang-Baxter Equations* (`arXiv:2303.09398v2`), scoped inside
`Papers.arxiv_2303_09398`: the left $\mathrm{Sym}_n$-action on `CycleMatrix n`, $3 \times 3$ and
$6 \times 6$ benchmarks, orbit--isomorphism and stabilizer--automorphism theorems, QYBE twist
dictionary and quotient bijections `orbitCycleMatrixEquivIsoCycleSet`,
`orbitCycleMatrixEquivIsoYBE`, `orbitCycleMatrixEquivIsoQYBE`, and untwisted QYBE and unquotiented
braid counterexamples.
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Cycle Set Permutation Transport and Symmetric Group Action on `CycleMatrix n` -/

/-- Two cycle set structures `c₁` and `c₂` on `X` are isomorphic iff `c₂` arises from `c₁` by
conjugation along some permutation $\sigma \in \mathrm{Sym}(X)$. -/
theorem nonempty_cycleSetEquiv_iff_exists_mapEquiv {X : Type*} (c₁ c₂ : CycleSet X) :
    Nonempty (@CycleSetEquiv X X c₁ c₂) ↔
      ∃ σ : Equiv.Perm X, c₂ = @CycleSet.mapEquiv X X c₁ σ :=
  ⟨fun ⟨e⟩ ↦ ⟨@CycleSetEquiv.toEquiv X X c₁ c₂ e, @CycleSetEquiv.eq_mapEquiv X X c₁ c₂ e⟩,
    fun ⟨σ, hσ⟩ ↦ hσ ▸ ⟨@CycleSet.equivMapEquiv X X c₁ σ⟩⟩

/-- Conjugation transport of a bundled `NondegenerateCycleSet X` along $e : X \simeq Y$. -/
@[expose, nolint defsWithUnderscore]
def mapNondegenerateCycleSet {X Y : Type*} (cs : NondegenerateCycleSet X)
    (e : X ≃ Y) : NondegenerateCycleSet Y where
  toCycleSet := @CycleSet.mapEquiv X Y cs.toCycleSet e
  bijective_sqMap :=
    (@CycleSet.isNondegenerate_mapEquiv X Y cs.toCycleSet cs.instIsNondegenerate e).bijective_sqMap
lemma mapNondegenerateCycleSet_def {X Y : Type*} (cs : NondegenerateCycleSet X) (e : X ≃ Y) :
    (mapNondegenerateCycleSet cs e).toCycleSet = @CycleSet.mapEquiv X Y cs.toCycleSet e := rfl
@[simp, grind =] lemma mapNondegenerateCycleSet_toCycleSet {X Y : Type*}
    (cs : NondegenerateCycleSet X) (e : X ≃ Y) :
    (mapNondegenerateCycleSet cs e).toCycleSet = @CycleSet.mapEquiv X Y cs.toCycleSet e := rfl
lemma mapNondegenerateCycleSet_sigma_apply {X Y : Type*} (cs : NondegenerateCycleSet X)
    (e : X ≃ Y) (y₁ y₂ : Y) :
    (mapNondegenerateCycleSet cs e).sigma y₁ y₂ = e (cs.sigma (e.symm y₁) (e.symm y₂)) := rfl

namespace CycleMatrix

section Action

/-- Computable left action of `Equiv.Perm (Fin n)` on `CycleMatrix n` given by
$(\sigma \bullet M)_{i,j} = \sigma(M_{\sigma^{-1}(i), \sigma^{-1}(j)})$. -/
@[nolint defsWithUnderscore]
instance instMulActionPerm (n : ℕ) : MulAction (Equiv.Perm (Fin n)) (CycleMatrix n) where
  smul σ M :=
    { toMatrix := Matrix.of fun i j ↦ σ (M (σ⁻¹ i) (σ⁻¹ j))
      isCycleMatrix' := (isCycleMatrix_iff_explicit _).mpr
        ⟨fun i ↦ σ.bijective.comp ((M.bijective_row (σ⁻¹ i)).comp σ⁻¹.bijective),
          fun i j k ↦ by
            simp only [Matrix.of_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
            exact congr_arg σ (M.cycle_eq (σ.symm i) (σ.symm j) (σ.symm k)),
          σ.bijective.comp (M.bijective_diag.comp σ⁻¹.bijective)⟩ }
  one_smul _ := ext fun _ _ ↦ rfl
  mul_smul α β M := ext fun i j ↦ by
    change (α * β) (M ((α * β)⁻¹ i) ((α * β)⁻¹ j)) = α (β (M (β⁻¹ (α⁻¹ i)) (β⁻¹ (α⁻¹ j))))
    simp only [Equiv.Perm.mul_apply, mul_inv_rev]

variable {n : ℕ}

lemma smul_def (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) :
    (σ • M).toMatrix = Matrix.of fun i j ↦ σ (M (σ⁻¹ i) (σ⁻¹ j)) := by rfl
@[simp, grind =] lemma smul_apply (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) (i j : Fin n) :
    (σ • M) i j = σ (M (σ⁻¹ i) (σ⁻¹ j)) := by rfl

/-- Acting on `M` by $\sigma \in \mathrm{Sym}_n$ transports `M.toCycleSet` via
`CycleSet.mapEquiv σ`. -/
@[simp, grind =] theorem toCycleSet_smul (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) :
    (σ • M).toCycleSet = @CycleSet.mapEquiv (Fin n) (Fin n) M.toCycleSet σ :=
  CycleSet.ext fun _ _ ↦ rfl

@[simp, grind =] theorem toNondegenerateCycleSet_smul (σ : Equiv.Perm (Fin n))
    (M : CycleMatrix n) :
    (σ • M).toNondegenerateCycleSet = mapNondegenerateCycleSet M.toNondegenerateCycleSet σ :=
  NondegenerateCycleSet.ext (funext fun _ ↦ Equiv.ext fun _ ↦ rfl)

/-- Row permutation conjugation formula $(\sigma \bullet M)_i = \sigma \psi_{\sigma^{-1}(i)}
\sigma^{-1}$. -/
@[simp, grind =] theorem rowPerm_smul (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) (i : Fin n) :
    (σ • M).rowPerm i = σ * M.rowPerm (σ⁻¹ i) * σ⁻¹ :=
  Equiv.ext fun _ ↦ rfl

/-- Diagonal permutation conjugation formula for $\sigma \bullet M$. -/
@[simp, grind =] theorem diagPerm_smul (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) :
    (σ • M).diagPerm = σ * M.diagPerm * σ⁻¹ :=
  Equiv.ext fun _ ↦ rfl

/-- A permutation $\sigma \in \mathrm{Sym}_n$ fixes `M` under the left action iff $\sigma$ is an
automorphism of `M`. -/
theorem smul_eq_self_iff_isAutPerm (σ : Equiv.Perm (Fin n)) (M : CycleMatrix n) :
    σ • M = M ↔ M.IsAutPerm σ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcs : (σ • M).toCycleSet = M.toCycleSet := congr_arg CycleMatrix.toCycleSet h
    rw [toCycleSet_smul] at hcs
    exact (@CycleSet.mapEquiv_eq_self_iff (Fin n) M.toCycleSet σ).mp hcs
  · have hcs := (@CycleSet.mapEquiv_eq_self_iff (Fin n) M.toCycleSet σ).mpr h
    refine ext fun i j ↦ ?_
    change @CycleSet.sigma (Fin n) (@CycleSet.mapEquiv (Fin n) (Fin n) M.toCycleSet σ) i j = M i j
    rw [hcs]; rfl

end Action

end CycleMatrix

/-! ### Concrete $3 \times 3$ and $6 \times 6$ Symmetric-Action Benchmarks -/

section BenchmarkSix

/-- Introductory $3 \times 3$ cycle matrix $A$ on `Fin 3` with constant rows $[2, 3, 1]$
($0$-indexed `![1, 2, 0]`). -/
@[expose, nolint defsWithUnderscore]
def exampleThreeActionA : CycleMatrix 3 where
  toMatrix := Matrix.of ![![1, 2, 0], ![1, 2, 0], ![1, 2, 0]]
  isCycleMatrix' := by decide
lemma exampleThreeActionA_def :
    exampleThreeActionA.toMatrix = Matrix.of ![![1, 2, 0], ![1, 2, 0], ![1, 2, 0]] := rfl

/-- Introductory $3 \times 3$ cycle matrix $B$ on `Fin 3` with constant rows $[3, 1, 2]$
($0$-indexed `![2, 0, 1]`). -/
@[expose, nolint defsWithUnderscore]
def exampleThreeActionB : CycleMatrix 3 where
  toMatrix := Matrix.of ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1]]
  isCycleMatrix' := by decide
lemma exampleThreeActionB_def :
    exampleThreeActionB.toMatrix = Matrix.of ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1]] := rfl

/-- Acting on `exampleThreeActionA` by $\sigma = (0\;1)$ yields `exampleThreeActionB`. -/
theorem swap_zero_one_smul_exampleThreeActionA :
    Equiv.swap (0 : Fin 3) 1 • exampleThreeActionA = exampleThreeActionB := by decide

/-- Concrete $6 \times 6$ cycle matrix $A$ on `Fin 6` ($0$-indexed counterpart of the benchmark
matrix on $U_6 = \{1, \ldots, 6\}$). -/
@[expose, nolint defsWithUnderscore]
def exampleSixA : CycleMatrix 6 where
  toMatrix := Matrix.of ![![0, 1, 2, 4, 3, 5], ![0, 1, 5, 4, 3, 2], ![3, 4, 2, 0, 1, 5],
    ![1, 0, 2, 3, 4, 5], ![1, 0, 5, 3, 4, 2], ![3, 4, 2, 0, 1, 5]]
  isCycleMatrix' := (isCycleMatrix_iff_explicit _).mpr
    ⟨fun i ↦ Finite.injective_iff_bijective.mp (by fin_cases i <;> decide),
      fun i ↦ by fin_cases i <;> decide, Finite.injective_iff_bijective.mp (by decide)⟩
lemma exampleSixA_def :
    exampleSixA.toMatrix = Matrix.of ![![0, 1, 2, 4, 3, 5], ![0, 1, 5, 4, 3, 2],
      ![3, 4, 2, 0, 1, 5], ![1, 0, 2, 3, 4, 5], ![1, 0, 5, 3, 4, 2], ![3, 4, 2, 0, 1, 5]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleSixA`. -/
theorem exampleSixA_intMatrix_eq :
    exampleSixA.intMatrix = Matrix.of ![![1, 2, 3, 5, 4, 6], ![1, 2, 6, 5, 4, 3],
      ![4, 5, 3, 1, 2, 6], ![2, 1, 3, 4, 5, 6], ![2, 1, 6, 4, 5, 3], ![4, 5, 3, 1, 2, 6]] := by
  refine Matrix.ext fun i j ↦ ?_; revert j; fin_cases i <;> decide

/-- Concrete $6 \times 6$ cycle matrix $C$ on `Fin 6` obtained by transporting `exampleSixA` along
`exampleSixSigma`. -/
@[expose, nolint defsWithUnderscore]
def exampleSixC : CycleMatrix 6 where
  toMatrix := Matrix.of ![![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 4, 5], ![1, 0, 2, 3, 4, 5],
    ![1, 0, 2, 3, 5, 4], ![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 4, 5]]
  isCycleMatrix' := (isCycleMatrix_iff_explicit _).mpr
    ⟨fun i ↦ Finite.injective_iff_bijective.mp (by fin_cases i <;> decide),
      fun i ↦ by fin_cases i <;> decide, Finite.injective_iff_bijective.mp (by decide)⟩
lemma exampleSixC_def :
    exampleSixC.toMatrix = Matrix.of ![![0, 1, 3, 2, 5, 4], ![0, 1, 3, 2, 4, 5],
      ![1, 0, 2, 3, 4, 5], ![1, 0, 2, 3, 5, 4], ![3, 2, 1, 0, 4, 5], ![3, 2, 1, 0, 4, 5]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleSixC`. -/
theorem exampleSixC_intMatrix_eq :
    exampleSixC.intMatrix = Matrix.of ![![1, 2, 4, 3, 6, 5], ![1, 2, 4, 3, 5, 6],
      ![2, 1, 3, 4, 5, 6], ![2, 1, 3, 4, 6, 5], ![4, 3, 2, 1, 5, 6], ![4, 3, 2, 1, 5, 6]] := by
  refine Matrix.ext fun i j ↦ ?_; revert j; fin_cases i <;> decide

/-- The permutation $\sigma = (0\;2\;4)(1\;3) \in \mathrm{Sym}(\mathrm{Fin}\,6)$ ($1$-indexed
$(1, 3, 5)(2, 4)$ on $U_6$). -/
@[expose, nolint defsWithUnderscore]
def exampleSixSigma : Equiv.Perm (Fin 6) :=
  Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 1 3
lemma exampleSixSigma_def :
    exampleSixSigma = Equiv.swap 0 2 * Equiv.swap 2 4 * Equiv.swap 1 3 := rfl

/-- Concrete verification that acting on `exampleSixA` by `exampleSixSigma` yields
`exampleSixC`. -/
theorem exampleSixSigma_smul_exampleSixA : exampleSixSigma • exampleSixA = exampleSixC := by
  refine CycleMatrix.ext fun i j ↦ ?_; revert j; fin_cases i <;> decide

end BenchmarkSix

/-! ### Orbits, Isomorphism Setoid, and Stabilizer--Automorphism Isomorphism -/

namespace CycleMatrix

section OrbitStabilizer

variable {n : ℕ}

/-- Computable `DecidableRel` instance for `CycleMatrix.IsIsomorphic`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelIsIsomorphic : DecidableRel (@CycleMatrix.IsIsomorphic n) :=
  fun M₁ M₂ ↦ @decidable_of_iff _ _ (isIsomorphic_iff_exists_perm M₁ M₂).symm
    (@Fintype.decidableExistsFintype (Equiv.Perm (Fin n)) _ inferInstance inferInstance)

/-- Computable `DecidableRel` instance for `CycleMatrix.isoSetoid`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelIsoSetoid : DecidableRel (CycleMatrix.isoSetoid n).r :=
  instDecidableRelIsIsomorphic

/-- Computable `DecidableRel` instance for the `Equiv.Perm (Fin n)` orbit relation on
`CycleMatrix n`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelOrbitRel :
    DecidableRel (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)).r :=
  fun _ _ ↦ @decidable_of_iff _ _ Iff.rfl
    (@Fintype.decidableExistsFintype (Equiv.Perm (Fin n)) _ inferInstance inferInstance)

/-- Two $n \times n$ cycle matrices `M₁` and `M₂` are isomorphic iff `M₂` lies in the
$\mathrm{Sym}_n$-orbit of `M₁`. -/
theorem isIsomorphic_iff_mem_orbit (M₁ M₂ : CycleMatrix n) :
    M₁.IsIsomorphic M₂ ↔ M₂ ∈ MulAction.orbit (Equiv.Perm (Fin n)) M₁ := by
  rw [isIsomorphic_iff, nonempty_cycleSetEquiv_iff_exists_mapEquiv, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, ext fun i j ↦ ?_⟩, fun ⟨σ, hσ⟩ ↦ ⟨σ, ?_⟩⟩
  · change @CycleSet.sigma (Fin n) (@CycleSet.mapEquiv (Fin n) (Fin n) M₁.toCycleSet σ) i j =
      @CycleSet.sigma (Fin n) M₂.toCycleSet i j
    rw [← hσ]
  · rw [← hσ, toCycleSet_smul]

/-- Two $n \times n$ cycle matrices are isomorphic iff they are related by
`MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)`. -/
theorem isIsomorphic_iff_orbitRel (M₁ M₂ : CycleMatrix n) :
    M₁.IsIsomorphic M₂ ↔ MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n) M₁ M₂ := by
  change M₁.IsIsomorphic M₂ ↔ M₁ ∈ MulAction.orbit (Equiv.Perm (Fin n)) M₂
  exact ⟨fun h ↦ (isIsomorphic_iff_mem_orbit M₂ M₁).mp h.symm,
    fun h ↦ ((isIsomorphic_iff_mem_orbit M₂ M₁).mpr h).symm⟩

variable (n) in
/-- Equality of `CycleMatrix.isoSetoid n` and `MulAction.orbitRel (Equiv.Perm (Fin n))
(CycleMatrix n)`. -/
theorem isoSetoid_eq_orbitRel :
    CycleMatrix.isoSetoid n = MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n) :=
  Setoid.ext isIsomorphic_iff_orbitRel

/-- A permutation $\sigma \in \mathrm{Sym}_n$ belongs to the stabilizer of `M` iff $\sigma$ is an
automorphism of `M`. -/
theorem mem_stabilizer_iff_isAutPerm (M : CycleMatrix n) (σ : Equiv.Perm (Fin n)) :
    σ ∈ MulAction.stabilizer (Equiv.Perm (Fin n)) M ↔ M.IsAutPerm σ :=
  MulAction.mem_stabilizer_iff.trans (smul_eq_self_iff_isAutPerm σ M)

/-- Canonical group isomorphism between the stabilizer of `M` in `Equiv.Perm (Fin n)` and
`M.Aut`. -/
@[nolint defsWithUnderscore]
noncomputable def stabilizerMulEquivAut (M : CycleMatrix n) :
    MulAction.stabilizer (Equiv.Perm (Fin n)) M ≃* M.Aut :=
  let _ : CycleSet (Fin n) := M.toCycleSet
  { toFun σ := CycleSetAut.ofIsAutPerm ((M.mem_stabilizer_iff_isAutPerm σ.1).mp σ.2)
    invFun e := ⟨e.toEquiv, (M.mem_stabilizer_iff_isAutPerm e.toEquiv).mpr e.map_sigma'⟩
    left_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
    right_inv _ := CycleSetEquiv.ext fun _ ↦ rfl
    map_mul' _ _ := CycleSetEquiv.ext fun _ ↦ rfl }
lemma stabilizerMulEquivAut_def (M : CycleMatrix n)
    (σ : MulAction.stabilizer (Equiv.Perm (Fin n)) M) :
    @CycleSetEquiv.toEquiv (Fin n) (Fin n) M.toCycleSet M.toCycleSet
      (M.stabilizerMulEquivAut σ) = σ.1 := by rfl
@[simp, grind =] lemma stabilizerMulEquivAut_apply (M : CycleMatrix n)
    (σ : MulAction.stabilizer (Equiv.Perm (Fin n)) M) (i : Fin n) :
    M.stabilizerMulEquivAut σ i = (σ : Equiv.Perm (Fin n)) i := by rfl
@[simp, grind =] lemma coe_stabilizerMulEquivAut_symm_apply (M : CycleMatrix n) (e : M.Aut) :
    ((M.stabilizerMulEquivAut.symm e : MulAction.stabilizer (Equiv.Perm (Fin n)) M) :
      Equiv.Perm (Fin n)) =
      @CycleSetEquiv.toEquiv (Fin n) (Fin n) M.toCycleSet M.toCycleSet e := by rfl

end OrbitStabilizer

end CycleMatrix

/-! ### Orbit Classification and Quantum Yang--Baxter Twist Dictionary -/

section OrbitClassification

/-- Isomorphism equivalence relation on bundled non-degenerate cycle sets on `X`. -/
@[expose, nolint defsWithUnderscore]
def nondegenerateCycleSetIsoSetoid (X : Type*) :
    Setoid (NondegenerateCycleSet X) where
  r c₁ c₂ := Nonempty (@CycleSetEquiv X X c₁.toCycleSet c₂.toCycleSet)
  iseqv := ⟨fun c ↦ ⟨@CycleSetEquiv.refl X c.toCycleSet⟩,
    @fun c₁ c₂ h ↦ h.map fun e ↦ @CycleSetEquiv.symm X X c₁.toCycleSet c₂.toCycleSet e,
    @fun c₁ c₂ c₃ h₁ h₂ ↦
      let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂
      ⟨@CycleSetEquiv.trans X X X c₁.toCycleSet c₂.toCycleSet c₃.toCycleSet e₁ e₂⟩⟩
lemma nondegenerateCycleSetIsoSetoid_def (X : Type*) (c₁ c₂ : NondegenerateCycleSet X) :
    (nondegenerateCycleSetIsoSetoid X).r c₁ c₂ =
      Nonempty (@CycleSetEquiv X X c₁.toCycleSet c₂.toCycleSet) := rfl
@[simp, grind =] lemma nondegenerateCycleSetIsoSetoid_rel {X : Type*}
    (c₁ c₂ : NondegenerateCycleSet X) :
    nondegenerateCycleSetIsoSetoid X c₁ c₂ ↔
      Nonempty (@CycleSetEquiv X X c₁.toCycleSet c₂.toCycleSet) := Iff.rfl

/-- Isomorphism equivalence relation on bundled involutive non-degenerate braid solutions on `X`
via `YangBaxter.SolEquiv`. -/
@[expose, nolint defsWithUnderscore]
def ybeSolutionIsoSetoid (X : Type*) :
    Setoid (InvolutiveNondegenerateYBESolution X) where
  r r₁ r₂ := Nonempty (SolEquiv r₁ r₂)
  iseqv := ⟨fun r ↦ ⟨SolEquiv.refl r⟩, fun h ↦ h.map SolEquiv.symm,
    fun h₁ h₂ ↦ let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩⟩
lemma ybeSolutionIsoSetoid_def (X : Type*) (r₁ r₂ : InvolutiveNondegenerateYBESolution X) :
    (ybeSolutionIsoSetoid X).r r₁ r₂ = Nonempty (SolEquiv r₁ r₂) := rfl
@[simp, grind =] lemma ybeSolutionIsoSetoid_rel {X : Type*}
    (r₁ r₂ : InvolutiveNondegenerateYBESolution X) :
    ybeSolutionIsoSetoid X r₁ r₂ ↔ Nonempty (SolEquiv r₁ r₂) := Iff.rfl

/-- Every cycle set equivalence $e : X \simeq Y$ induces `SolEquiv (CycleSet.toYBE X)
(CycleSet.toYBE Y)`. -/
@[expose, nolint defsWithUnderscore]
def cycleSetEquivToSolEquiv {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) : SolEquiv (CycleSet.toYBE X) (CycleSet.toYBE Y) where
  toEquiv := e.toEquiv
  map_sol x y := by
    simp only [Equiv.toFun_as_coe, CycleSetEquiv.toEquiv_apply, CycleSet.toYBE_apply,
      e.map_sigma_symm, e.map_sigma]
lemma cycleSetEquivToSolEquiv_def {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) : (cycleSetEquivToSolEquiv e).toEquiv = e.toEquiv := rfl
@[simp, grind =] lemma cycleSetEquivToSolEquiv_apply {X Y : Type*} [CycleSet X] [CycleSet Y]
    (e : CycleSetEquiv X Y) (x : X) : cycleSetEquivToSolEquiv e x = e x := rfl

/-- Rump's correspondence induces a canonical bijection between `CycleSetEquiv` and `SolEquiv`. -/
@[expose, nolint defsWithUnderscore]
def cycleSetEquivEquivSolEquiv {X Y : Type*}
    (c₁ : NondegenerateCycleSet X) (c₂ : NondegenerateCycleSet Y) :
    @CycleSetEquiv X Y c₁.toCycleSet c₂.toCycleSet ≃
      SolEquiv c₁.toInvolutiveNondegenerateYBESolution c₂.toInvolutiveNondegenerateYBESolution :=
  let _ : CycleSet X := c₁.toCycleSet
  let _ : CycleSet Y := c₂.toCycleSet
  { toFun e := cycleSetEquivToSolEquiv e
    invFun f :=
      { toEquiv := f.toEquiv
        map_sigma' x y := by
          have hf : (c₂.sigma (f.toFun x)).symm (f.toFun (c₁.sigma x y)) =
              f.toFun ((c₁.sigma x).symm (c₁.sigma x y)) :=
            congr_arg Prod.fst (f.map_sol x (c₁.sigma x y))
          rw [(c₁.sigma x).symm_apply_apply] at hf
          exact (c₂.sigma (f.toFun x)).symm.injective
            (hf.trans ((c₂.sigma (f.toFun x)).symm_apply_apply (f.toFun y)).symm) }
    left_inv _ := CycleSetEquiv.ext fun _ ↦ rfl
    right_inv _ := SolEquiv.ext fun _ ↦ rfl }
lemma cycleSetEquivEquivSolEquiv_def {X Y : Type*}
    (c₁ : NondegenerateCycleSet X) (c₂ : NondegenerateCycleSet Y)
    (e : @CycleSetEquiv X Y c₁.toCycleSet c₂.toCycleSet) :
    (cycleSetEquivEquivSolEquiv c₁ c₂ e).toEquiv =
      @CycleSetEquiv.toEquiv X Y c₁.toCycleSet c₂.toCycleSet e := rfl
@[simp, grind =] lemma cycleSetEquivEquivSolEquiv_apply {X Y : Type*}
    (c₁ : NondegenerateCycleSet X) (c₂ : NondegenerateCycleSet Y)
    (e : @CycleSetEquiv X Y c₁.toCycleSet c₂.toCycleSet) (x : X) :
    cycleSetEquivEquivSolEquiv c₁ c₂ e x = e x := rfl
@[simp, grind =] lemma cycleSetEquivEquivSolEquiv_symm_apply {X Y : Type*}
    (c₁ : NondegenerateCycleSet X) (c₂ : NondegenerateCycleSet Y)
    (f : SolEquiv c₁.toInvolutiveNondegenerateYBESolution
      c₂.toInvolutiveNondegenerateYBESolution) (x : X) :
    (cycleSetEquivEquivSolEquiv c₁ c₂).symm f x = f x := rfl

/-- Rump's bijection `equivInvolutiveNondegenerateYBE` preserves and reflects isomorphism. -/
theorem nondegenerateCycleSet_isoSetoid_iff_ybe {X : Type*} (c₁ c₂ : NondegenerateCycleSet X) :
    nondegenerateCycleSetIsoSetoid X c₁ c₂ ↔
      ybeSolutionIsoSetoid X
        (NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X c₁)
        (NondegenerateCycleSet.equivInvolutiveNondegenerateYBE X c₂) :=
  (cycleSetEquivEquivSolEquiv c₁ c₂).nonempty_congr

/-- Isomorphism equivalence relation on `UnitaryNondegenerateQYBESolution X` via `SolEquiv`. -/
@[expose, nolint defsWithUnderscore]
def qybeSolutionIsoSetoid (X : Type*) :
    Setoid (UnitaryNondegenerateQYBESolution X) where
  r q₁ q₂ := Nonempty (SolEquiv q₁ q₂)
  iseqv := ⟨fun r ↦ ⟨SolEquiv.refl r⟩, fun h ↦ h.map SolEquiv.symm,
    fun h₁ h₂ ↦ let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩⟩
lemma qybeSolutionIsoSetoid_def (X : Type*) (q₁ q₂ : UnitaryNondegenerateQYBESolution X) :
    (qybeSolutionIsoSetoid X).r q₁ q₂ = Nonempty (SolEquiv q₁ q₂) := rfl
@[simp, grind =] lemma qybeSolutionIsoSetoid_rel {X : Type*}
    (q₁ q₂ : UnitaryNondegenerateQYBESolution X) :
    qybeSolutionIsoSetoid X q₁ q₂ ↔ Nonempty (SolEquiv q₁ q₂) := Iff.rfl

/-- Coordinate twist $R \mapsto \tau_X \circ R$ sending an involutive left-right non-degenerate
braid solution to a unitary right-left non-degenerate QYBE solution. -/
@[expose, nolint defsWithUnderscore]
def ybeToQYBESolution {X : Type*} (R : InvolutiveNondegenerateYBESolution X) :
    UnitaryNondegenerateQYBESolution X where
  toFun := Prod.swap ∘ R
  isQYBESolution' := (isYBESolution_iff_isQYBESolution_swap_comp R).mp R.isYBESolution
  isUnitary' := (isUnitary_swap_comp_iff_involutive R).mpr R.involutive'
  isRightLeftNondegenerate' :=
    (isLeftRightNondegenerate_iff_swap_comp_rightLeft R).mp ⟨R.bijective_left', R.bijective_right'⟩
lemma ybeToQYBESolution_def {X : Type*} (R : InvolutiveNondegenerateYBESolution X) :
    (ybeToQYBESolution R : X × X → X × X) = Prod.swap ∘ R := rfl
@[simp, grind =] lemma ybeToQYBESolution_apply {X : Type*}
    (R : InvolutiveNondegenerateYBESolution X) (p : X × X) :
    ybeToQYBESolution R p = Prod.swap (R p) := rfl

/-- Coordinate twist $q \mapsto \tau_X \circ q$ sending a unitary right-left non-degenerate QYBE
solution back to an involutive left-right non-degenerate braid solution. -/
@[expose, nolint defsWithUnderscore]
def qybeToYBESolution {X : Type*} (q : UnitaryNondegenerateQYBESolution X) :
    InvolutiveNondegenerateYBESolution X :=
  have hs : Prod.swap ∘ (Prod.swap ∘ q) = (q : X × X → X × X) :=
    funext fun p ↦ Prod.swap_swap (q p)
  have hlr : IsLeftRightNondegenerate (Prod.swap ∘ q) :=
    (isLeftRightNondegenerate_iff_swap_comp_rightLeft (Prod.swap ∘ q)).mpr
      (hs.symm ▸ q.isRightLeftNondegenerate)
  { toFun := Prod.swap ∘ q
    isYBESolution' := (isQYBESolution_iff_isYBESolution_swap_comp q).mp q.isQYBESolution
    involutive' := (isUnitary_swap_comp_iff_involutive (Prod.swap ∘ q)).mp (hs.symm ▸ q.isUnitary)
    bijective_left' := (isLeftRightNondegenerate_iff _).mp hlr |>.1
    bijective_right' := (isLeftRightNondegenerate_iff _).mp hlr |>.2 }
lemma qybeToYBESolution_def {X : Type*} (q : UnitaryNondegenerateQYBESolution X) :
    (qybeToYBESolution q : X × X → X × X) = Prod.swap ∘ q := rfl
@[simp, grind =] lemma qybeToYBESolution_apply {X : Type*}
    (q : UnitaryNondegenerateQYBESolution X) (p : X × X) :
    qybeToYBESolution q p = Prod.swap (q p) := rfl

/-- Canonical coordinate-twist bijection $R \mapsto \tau_X \circ R$ between involutive left-right
non-degenerate braid solutions and unitary right-left non-degenerate QYBE solutions on `X`. -/
@[expose, nolint defsWithUnderscore]
def equivYBEQYBE (X : Type*) :
    InvolutiveNondegenerateYBESolution X ≃ UnitaryNondegenerateQYBESolution X where
  toFun := ybeToQYBESolution
  invFun := qybeToYBESolution
  left_inv R := InvolutiveNondegenerateYBESolution.ext fun p ↦ Prod.swap_swap (R p)
  right_inv q := UnitaryNondegenerateQYBESolution.ext fun p ↦ Prod.swap_swap (q p)
lemma equivYBEQYBE_def (X : Type*) :
    (equivYBEQYBE X : InvolutiveNondegenerateYBESolution X → UnitaryNondegenerateQYBESolution X) =
      ybeToQYBESolution := rfl
@[simp, grind =] lemma equivYBEQYBE_apply {X : Type*} (R : InvolutiveNondegenerateYBESolution X) :
    equivYBEQYBE X R = ybeToQYBESolution R := rfl
@[simp, grind =] lemma equivYBEQYBE_symm_apply {X : Type*}
    (q : UnitaryNondegenerateQYBESolution X) :
    (equivYBEQYBE X).symm q = qybeToYBESolution q := rfl

/-- Coordinate twist `equivYBEQYBE` preserves and reflects `SolEquiv` isomorphism. -/
theorem ybe_isoSetoid_iff_qybe {X : Type*} (R₁ R₂ : InvolutiveNondegenerateYBESolution X) :
    ybeSolutionIsoSetoid X R₁ R₂ ↔
      qybeSolutionIsoSetoid X (equivYBEQYBE X R₁) (equivYBEQYBE X R₂) :=
  SolEquiv.toSwapComp.nonempty_congr

/-- Bundled unitary right-left non-degenerate QYBE solution on `Fin n` associated to `M` via
coordinate twist $\tau \circ R_M$. -/
@[nolint defsWithUnderscore]
noncomputable def CycleMatrix.toQYBESolution {n : ℕ} (M : CycleMatrix n) :
    UnitaryNondegenerateQYBESolution (Fin n) :=
  ybeToQYBESolution M.toYBESolution
lemma CycleMatrix.toQYBESolution_def {n : ℕ} (M : CycleMatrix n) :
    M.toQYBESolution = ybeToQYBESolution M.toYBESolution := by rfl
@[simp, grind =] lemma CycleMatrix.toQYBESolution_apply {n : ℕ} (M : CycleMatrix n)
    (i j : Fin n) :
    M.toQYBESolution (i, j) = (M ((M.rowPerm i).symm j) i, (M.rowPerm i).symm j) := by rfl

/-- Non-vacuity witness: `exampleFourSwap.toQYBESolution` gives a nontrivial unitary right-left
non-degenerate QYBE solution on `Fin 4` (distinct from `id` and `Prod.swap`). -/
theorem exists_nontrivial_unitaryNondegenerateQYBESolution :
    ∃ (X : Type) (q : UnitaryNondegenerateQYBESolution X),
      Nontrivial X ∧ (q : X × X → X × X) ≠ id ∧ (q : X × X → X × X) ≠ Prod.swap := by
  have hu : (CycleMatrix.exampleFourSwap.rowPerm 3).symm 1 = 2 :=
    (CycleMatrix.exampleFourSwap.rowPerm 3).symm_apply_eq.mpr (by decide)
  refine ⟨Fin 4, CycleMatrix.exampleFourSwap.toQYBESolution, inferInstance, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h31 := congr_arg Prod.snd (congr_fun h (3, 1))
    rw [CycleMatrix.toQYBESolution_apply, hu] at h31; exact absurd h31 (by decide)
  · have h31 := congr_arg Prod.fst (congr_fun h (3, 1))
    rw [CycleMatrix.toQYBESolution_apply, hu] at h31; exact absurd h31 (by decide)

/-- Canonical bijection between $\mathrm{Sym}_n$-orbits of $n \times n$ cycle matrices and
isomorphism classes of non-degenerate cycle sets on `Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def orbitCycleMatrixEquivIsoCycleSet (n : ℕ) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) ≃
      Quotient (nondegenerateCycleSetIsoSetoid (Fin n)) :=
  Quotient.congr (CycleMatrix.equivNondegenerateCycleSet n) fun M₁ M₂ ↦
    (CycleMatrix.isIsomorphic_iff_orbitRel M₁ M₂).symm
lemma orbitCycleMatrixEquivIsoCycleSet_def (n : ℕ) (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoCycleSet n (Quotient.mk _ M) =
      Quotient.mk (nondegenerateCycleSetIsoSetoid (Fin n)) M.toNondegenerateCycleSet := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoCycleSet_mk {n : ℕ} (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoCycleSet n
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) M) =
      Quotient.mk (nondegenerateCycleSetIsoSetoid (Fin n)) M.toNondegenerateCycleSet := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoCycleSet_symm_mk {n : ℕ}
    (cs : NondegenerateCycleSet (Fin n)) :
    (orbitCycleMatrixEquivIsoCycleSet n).symm
      (Quotient.mk (nondegenerateCycleSetIsoSetoid (Fin n)) cs) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n))
        (CycleMatrix.ofNondegenerateCycleSet cs) := by rfl

/-- Canonical bijection between $\mathrm{Sym}_n$-orbits of $n \times n$ cycle matrices and
isomorphism classes of involutive left-right non-degenerate braid-equation solutions on `Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def orbitCycleMatrixEquivIsoYBE (n : ℕ) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) ≃
      Quotient (ybeSolutionIsoSetoid (Fin n)) :=
  Quotient.congr (CycleMatrix.equivYBESolution n) fun M₁ M₂ ↦
    (CycleMatrix.isIsomorphic_iff_orbitRel M₁ M₂).symm.trans
      (nondegenerateCycleSet_isoSetoid_iff_ybe
        M₁.toNondegenerateCycleSet M₂.toNondegenerateCycleSet)
lemma orbitCycleMatrixEquivIsoYBE_def (n : ℕ) (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoYBE n (Quotient.mk _ M) =
      Quotient.mk (ybeSolutionIsoSetoid (Fin n)) M.toYBESolution := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoYBE_mk {n : ℕ} (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoYBE n
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) M) =
      Quotient.mk (ybeSolutionIsoSetoid (Fin n)) M.toYBESolution := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoYBE_symm_mk {n : ℕ}
    (R : InvolutiveNondegenerateYBESolution (Fin n)) :
    (orbitCycleMatrixEquivIsoYBE n).symm
      (Quotient.mk (ybeSolutionIsoSetoid (Fin n)) R) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n))
        (CycleMatrix.ofNondegenerateCycleSet R.toNondegenerateCycleSet) := by rfl

/-- Canonical bijection between $\mathrm{Sym}_n$-orbits of $n \times n$ cycle matrices and
isomorphism classes of unitary right-left non-degenerate quantum Yang--Baxter solutions on
`Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def orbitCycleMatrixEquivIsoQYBE (n : ℕ) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) ≃
      Quotient (qybeSolutionIsoSetoid (Fin n)) :=
  (orbitCycleMatrixEquivIsoYBE n).trans <|
    Quotient.congr (equivYBEQYBE (Fin n)) ybe_isoSetoid_iff_qybe
lemma orbitCycleMatrixEquivIsoQYBE_def (n : ℕ) (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoQYBE n (Quotient.mk _ M) =
      Quotient.mk (qybeSolutionIsoSetoid (Fin n)) M.toQYBESolution := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoQYBE_mk {n : ℕ} (M : CycleMatrix n) :
    orbitCycleMatrixEquivIsoQYBE n
      (Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n)) M) =
      Quotient.mk (qybeSolutionIsoSetoid (Fin n)) M.toQYBESolution := by rfl
@[simp, grind =] lemma orbitCycleMatrixEquivIsoQYBE_symm_mk {n : ℕ}
    (q : UnitaryNondegenerateQYBESolution (Fin n)) :
    (orbitCycleMatrixEquivIsoQYBE n).symm
      (Quotient.mk (qybeSolutionIsoSetoid (Fin n)) q) =
      Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) (CycleMatrix n))
        (CycleMatrix.ofNondegenerateCycleSet
          (qybeToYBESolution q).toNondegenerateCycleSet) := by rfl

end OrbitClassification

/-! ### QYBE Twist and Orbit-Quotient Disproofs -/

section ErratumDisproofs

private lemma fin_two_bijective_apply {f : Fin 2 → Fin 2} (hf : Function.Bijective f) (x : Fin 2) :
    f x = x + f 0 := by
  have hne : f 0 ≠ f 1 := fun h ↦ absurd (hf.1 h) (by decide)
  have hd : ∀ a b : Fin 2, a ≠ b → ∀ y : Fin 2, (if y = 0 then a else b) = y + a := by decide
  have hx : f x = if x = 0 then f 0 else f 1 := by fin_cases x <;> rfl
  rw [hx]; exact hd (f 0) (f 1) hne x

private def affinePairMap (a₀ a₁ b₀ b₁ : Fin 2) (p : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
  (p.2 + if p.1 = 0 then a₀ else a₁, p.1 + if p.2 = 0 then b₀ else b₁)

/-- On `Fin 2`, `Prod.swap` is the unique map satisfying the untwisted quantum Yang--Baxter
equation $R^{12} R^{13} R^{23} = R^{23} R^{13} R^{12}$ together with involutivity $R^2 =
\mathrm{id}$ and left-right non-degeneracy. -/
theorem eq_swap_of_isQYBESolution_involutive_leftRight_fin_two
    (R : Fin 2 × Fin 2 → Fin 2 × Fin 2) (hq : IsQYBESolution R) (hinv : Function.Involutive R)
    (hlr : IsLeftRightNondegenerate R) : R = Prod.swap := by
  obtain ⟨hl, hr⟩ := (isLeftRightNondegenerate_iff R).mp hlr
  have hR : R =
      affinePairMap (ybeLeft R 0 0) (ybeLeft R 1 0) (ybeRight R 0 0) (ybeRight R 1 0) := by
    funext ⟨x, y⟩
    refine Prod.ext ?_ ?_
    · change ybeLeft R x y = y + if x = 0 then ybeLeft R 0 0 else ybeLeft R 1 0
      rw [fin_two_bijective_apply (hl x) y]; fin_cases x <;> rfl
    · change ybeRight R y x = x + if y = 0 then ybeRight R 0 0 else ybeRight R 1 0
      rw [fin_two_bijective_apply (hr y) x]; fin_cases y <;> rfl
  have hq0 := (isQYBESolution_iff_forall R).mp hq 0 0 0
  have hi00 : R (R (0, 0)) = (0, 0) := hinv (0, 0)
  have hi01 : R (R (0, 1)) = (0, 1) := hinv (0, 1)
  rw [hR] at hq0 hi00 hi01 ⊢
  generalize ybeLeft R 0 0 = a₀ at hq0 hi00 hi01 ⊢
  generalize ybeLeft R 1 0 = a₁ at hq0 hi00 hi01 ⊢
  generalize ybeRight R 0 0 = b₀ at hq0 hi00 hi01 ⊢
  generalize ybeRight R 1 0 = b₁ at hq0 hi00 hi01 ⊢
  fin_cases a₀ <;> fin_cases a₁ <;> fin_cases b₀ <;> fin_cases b₁
  · funext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl
  all_goals first | exact absurd hi00 (by decide) | exact absurd hi01 (by decide) |
    exact absurd hq0 (by decide)

/-- The subtype of untwisted involutive left-right non-degenerate QYBE solutions on `Fin 2` is a
`Subsingleton` (inhabited solely by `Prod.swap`). -/
theorem subsingleton_untwistedQYBEFinTwo :
    Subsingleton {R : Fin 2 × Fin 2 → Fin 2 × Fin 2 //
      IsQYBESolution R ∧ Function.Involutive R ∧ IsLeftRightNondegenerate R} where
  allEq R₁ R₂ := Subtype.ext <|
    (eq_swap_of_isQYBESolution_involutive_leftRight_fin_two R₁.1 R₁.2.1 R₁.2.2.1 R₁.2.2.2).trans
      (eq_swap_of_isQYBESolution_involutive_leftRight_fin_two R₂.1 R₂.2.1 R₂.2.2.1 R₂.2.2.2).symm

/-- There are exactly $2$ $\mathrm{Sym}_2$-orbits of $2 \times 2$ cycle matrices (represented by
`CycleMatrix.trivial 2` and `CycleMatrix.ofPerm (Equiv.swap 0 1)`). -/
theorem card_orbitCycleMatrix_two :
    Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2))) = 2 := by
  let q₀ : Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2)) :=
    Quotient.mk _ (CycleMatrix.trivial 2)
  let q₁ : Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2)) :=
    Quotient.mk _ (CycleMatrix.ofPerm (Equiv.swap 0 1))
  have hne : q₀ ≠ q₁ := fun h ↦ by
    have hiso := (CycleMatrix.isIsomorphic_iff_orbitRel _ _).mpr (Quotient.exact h)
    have hsf := hiso.isSquareFree_iff.mp ((CycleMatrix.isSquareFree_iff_diag_eq _).mpr fun _ ↦ rfl)
    exact absurd ((CycleMatrix.isSquareFree_iff_diag_eq _).mp hsf 0) (by decide)
  have hcov : ∀ M : CycleMatrix 2,
      M = CycleMatrix.trivial 2 ∨ M = CycleMatrix.ofPerm (Equiv.swap 0 1) := by
    intro M
    have h01 : M 0 0 ≠ M 0 1 := fun h ↦ absurd ((M.bijective_row 0).1 h) (by decide)
    have h10 : M 1 0 ≠ M 1 1 := fun h ↦ absurd ((M.bijective_row 1).1 h) (by decide)
    have hdd : M 0 0 ≠ M 1 1 := fun h ↦ absurd (M.bijective_diag.1 h) (by decide)
    have htup : (M 0 0, M 0 1, M 1 0, M 1 1) = (0, 1, 0, 1) ∨
        (M 0 0, M 0 1, M 1 0, M 1 1) = (1, 0, 1, 0) := by
      revert h01 h10 hdd
      exact (by decide : ∀ t : Fin 2 × Fin 2 × Fin 2 × Fin 2, t.1 ≠ t.2.1 → t.2.2.1 ≠ t.2.2.2 →
        t.1 ≠ t.2.2.2 → t = (0, 1, 0, 1) ∨ t = (1, 0, 1, 0)) (M 0 0, M 0 1, M 1 0, M 1 1)
    rcases htup with h | h
    · left; rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h00, h01, h10, h11⟩
      refine CycleMatrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> assumption
    · right; rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      rcases h with ⟨h00, h01, h10, h11⟩
      refine CycleMatrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> assumption
  have eqv : Bool ≃ Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2)) :=
    Equiv.ofBijective (fun b : Bool ↦ if b then q₁ else q₀)
      ⟨fun b₁ b₂ hb ↦ by
          dsimp only at hb; cases b₁ <;> cases b₂ <;>
            first | rfl | exact absurd hb hne | exact absurd hb hne.symm,
        fun q ↦ Quotient.inductionOn q fun M ↦ by
          rcases hcov M with rfl | rfl <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩]⟩
  simpa only [Fintype.card_bool] using (Fintype.card_congr eqv).symm

/-- Disproof of the untwisted QYBE formulation on `Fin 2`: no bijection exists between
$\mathcal{C}_2 / \mathrm{Sym}_2$ (cardinality $2$) and untwisted involutive left-right
non-degenerate QYBE solutions on `Fin 2` (cardinality $1$). -/
theorem isEmpty_orbitCycleMatrix_two_equiv_untwistedQYBE :
    IsEmpty (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2)) ≃
      {R : Fin 2 × Fin 2 → Fin 2 × Fin 2 //
        IsQYBESolution R ∧ Function.Involutive R ∧ IsLeftRightNondegenerate R}) := by
  refine ⟨fun e ↦ ?_⟩
  have hle := (@Fintype.card_le_one_iff_subsingleton _ _).mpr
    (@Equiv.subsingleton _ _ e subsingleton_untwistedQYBEFinTwo)
  rw [card_orbitCycleMatrix_two] at hle; omega

/-- Isomorphism equivalence relation (`SolEquiv`) on untwisted involutive left-right
non-degenerate QYBE solutions on `Fin 2`. -/
@[expose, nolint defsWithUnderscore]
def untwistedQYBEFinTwoIsoSetoid :
    Setoid {R : Fin 2 × Fin 2 → Fin 2 × Fin 2 //
      IsQYBESolution R ∧ Function.Involutive R ∧ IsLeftRightNondegenerate R} where
  r R₁ R₂ := Nonempty (SolEquiv R₁.1 R₂.1)
  iseqv := ⟨fun R ↦ ⟨SolEquiv.refl R.1⟩, fun h ↦ h.map SolEquiv.symm,
    fun h₁ h₂ ↦ let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂; ⟨e₁.trans e₂⟩⟩
lemma untwistedQYBEFinTwoIsoSetoid_def
    (R₁ R₂ : {R : Fin 2 × Fin 2 → Fin 2 × Fin 2 //
      IsQYBESolution R ∧ Function.Involutive R ∧ IsLeftRightNondegenerate R}) :
    untwistedQYBEFinTwoIsoSetoid.r R₁ R₂ = Nonempty (SolEquiv R₁.1 R₂.1) := rfl
@[simp, grind =] lemma untwistedQYBEFinTwoIsoSetoid_rel
    (R₁ R₂ : {R : Fin 2 × Fin 2 → Fin 2 × Fin 2 //
      IsQYBESolution R ∧ Function.Involutive R ∧ IsLeftRightNondegenerate R}) :
    untwistedQYBEFinTwoIsoSetoid R₁ R₂ ↔ Nonempty (SolEquiv R₁.1 R₂.1) := Iff.rfl

/-- Disproof of the untwisted QYBE formulation on `Fin 2` even after quotienting by `SolEquiv`:
no bijection exists between $\mathcal{C}_2 / \mathrm{Sym}_2$ (cardinality $2$) and isomorphism
classes of untwisted involutive left-right non-degenerate QYBE solutions on `Fin 2` (which form a
`Subsingleton`). -/
theorem isEmpty_orbitCycleMatrix_two_equiv_isoUntwistedQYBE :
    IsEmpty (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 2)) (CycleMatrix 2)) ≃
      Quotient untwistedQYBEFinTwoIsoSetoid) := by
  refine ⟨fun e ↦ ?_⟩
  have hsubQ : Subsingleton (Quotient untwistedQYBEFinTwoIsoSetoid) :=
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun R₁ R₂ ↦
      congr_arg (Quotient.mk untwistedQYBEFinTwoIsoSetoid)
        (@Subsingleton.elim _ subsingleton_untwistedQYBEFinTwo R₁ R₂)⟩
  have hle := (@Fintype.card_le_one_iff_subsingleton _ _).mpr (@Equiv.subsingleton _ _ e hsubQ)
  rw [card_orbitCycleMatrix_two] at hle; omega

/-- Disproof of the unquotiented braid-solution correspondence on `Fin 3`: no bijection exists
between the orbit quotient $\mathcal{C}_3 / \mathrm{Sym}_3$ and raw (unquotiented) involutive
non-degenerate Yang--Baxter solutions on `Fin 3`. -/
theorem isEmpty_orbitCycleMatrix_three_equiv_rawYBE :
    IsEmpty (Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (CycleMatrix 3)) ≃
      InvolutiveNondegenerateYBESolution (Fin 3)) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (CycleMatrix 3)) ≃ CycleMatrix 3 :=
    e.trans (CycleMatrix.equivYBESolution 3).symm
  let mkQ : CycleMatrix 3 → Quotient (MulAction.orbitRel (Equiv.Perm (Fin 3)) (CycleMatrix 3)) :=
    Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (CycleMatrix 3))
  have hbij : Function.Bijective mkQ :=
    (Fintype.bijective_iff_surjective_and_card mkQ).mpr
      ⟨Quotient.mk_surjective, Fintype.card_congr e'.symm⟩
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 3) := τ * c₁ * τ⁻¹
  have horb : mkQ (CycleMatrix.ofPerm c₂) = mkQ (CycleMatrix.ofPerm c₁) :=
    Quotient.sound ⟨τ, CycleMatrix.ext fun _ _ ↦ rfl⟩
  have h00 : CycleMatrix.ofPerm c₂ 0 0 = CycleMatrix.ofPerm c₁ 0 0 :=
    congr_arg (fun M : CycleMatrix 3 ↦ M 0 0) (hbij.1 horb)
  exact absurd h00 (by decide)

end ErratumDisproofs

end Papers.arxiv_2303_09398
