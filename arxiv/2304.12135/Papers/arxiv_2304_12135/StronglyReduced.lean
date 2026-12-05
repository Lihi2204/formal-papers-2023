module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter,
   "Strongly Reduced Lattice Bases", arXiv:2304.12135 (v1),
   https://arxiv.org/abs/2304.12135v1 (2023). Original paper copyright (c) 2023
   Christian Porter, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.OrthogonalityDefect

import TauCeti.Algebra.Module.ZLattice.AdaptedBasis
import TauCeti.Topology.MetricSpace.DiscreteAddSubgroup

/-!
# Strongly Reduced Lattice Bases: Existence and Successive-Minima Length Bounds

Definition, unconditional existence, unimodular basis transformation, successive-minima norm bounds,
and four-vector exactness for strongly reduced lattice bases from Christian Porter, *Strongly
Reduced Lattice Bases* (`arXiv:2304.12135v1`), inside `namespace Papers.arxiv_2304_12135`.

Given a full discrete `ℤ`-lattice `L` in a finite-dimensional real inner product space `E` of
dimension `n = finrank ℝ E`, a `ℤ`-basis `b` of `L` is *strongly reduced* (`IsStronglyReduced`) if:
1. `L` admits an `ℝ`-linearly independent tuple `v` attaining all Euclidean successive minima
   `‖v i‖ = λᵢ(L)` whose integer coordinate matrix `x` in `b` is upper-triangular (`x i j = 0` for
   `i < j`) with nonzero diagonal entries (`x i i ≠ 0`); and
2. each basis vector `b i` has minimal Euclidean norm in its coset modulo the `ℤ`-span of the
   preceding basis vectors `b 0, ..., b (i - 1)`.

## Main declarations

- **Definition and invariance**:
  `IsStronglyReduced`, `isStronglyReduced_def`, `isStronglyReduced_iff`,
  `isStronglyReduced_iff_repr`, `equivMapLinearIsometryEquiv`,
  `basisMapLinearIsometryEquiv`, `isStronglyReduced_mapLinearIsometryEquiv_iff`.
- **Existence and unimodular construction**:
  `exists_isStronglyReduced`, `exists_gl_isStronglyReduced`.
- **Successive-minima length bounds and four-vector exactness**:
  `IsStronglyReduced.euclideanSuccessiveMin_le_norm`,
  `IsStronglyReduced.gsoVec_norm_sq_le_quarter_of_lt`,
  `strongExcessCount`, `strongExcessCount_def`,
  `strongExcessCount_zero`, `strongExcessCount_le_val`,
  `IsStronglyReduced.norm_sq_le_of_lt`,
  `IsStronglyReduced.norm_sq_le_max_mul_successiveMin_sq`,
  `IsStronglyReduced.norm_eq_successiveMin_of_lt_four`,
  `IsStronglyReduced.strongExcessCount_eq_zero_of_le_four`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.12135v1`):
- Definition of strongly reduced lattice bases and full-rank reduction (lines 58–62, 99–103):
  `IsStronglyReduced`, `isStronglyReduced_iff_repr`,
  `isStronglyReduced_mapLinearIsometryEquiv_iff`.
- Unconditional existence and unimodular basis transformation (lines 58–59, 104–109):
  `exists_isStronglyReduced`, `exists_gl_isStronglyReduced`.
- `\label{successiveminima}` and `\label{1}` (lines 88–90, 111–129):
  `IsStronglyReduced.euclideanSuccessiveMin_le_norm`,
  `IsStronglyReduced.gsoVec_norm_sq_le_quarter_of_lt`,
  `strongExcessCount`, `IsStronglyReduced.norm_sq_le_of_lt`,
  `IsStronglyReduced.norm_sq_le_max_mul_successiveMin_sq`.
- Four-vector exactness remark `‖bᵢ‖ = λᵢ` for `1 ≤ i ≤ 4` (line 130):
  `IsStronglyReduced.norm_eq_successiveMin_of_lt_four`,
  `IsStronglyReduced.strongExcessCount_eq_zero_of_le_four`.

## Formalization Notes

See `Papers/arxiv_2304_12135/SharpnessWitnesses.lean` and `README.md#formalization-notes` for
the counterexamples to the transposed Gram–Schmidt subscripts (lines 76, 114) and universal reading
of Condition 1 (line 101).
-/

public section

open Module Set Submodule ZLattice
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2304_12135

/-! ## Strongly Reduced Lattice Bases and Isometric Invariance -/

section SubmoduleCoeHelper

private lemma coe_finset_sum_zsmul {E α : Type*} [AddCommGroup E] {L : Submodule ℤ E}
    (s : Finset α) (c : α → ℤ) (u : α → L) :
    ((∑ j ∈ s, c j • u j : L) : E) = ∑ j ∈ s, c j • (u j : E) := by
  simp

/-- Unitriangular shear of a `ℤ`-basis `b` adding `∑_{j < i₀} z j • b j` to `b i₀`. -/
private noncomputable def shearBasisAt {E : Type*} [AddCommGroup E] {n : ℕ} {L : Submodule ℤ E}
    (b : Module.Basis (Fin n) ℤ L) (i₀ : Fin n) (z : Fin n → ℤ) :
    Module.Basis (Fin n) ℤ L :=
  let fPos : Fin n → L := fun r ↦
    if r = i₀ then b i₀ + ∑ j ∈ Finset.Iio i₀, z j • b j else b r
  let fNeg : Fin n → L := fun r ↦
    if r = i₀ then b i₀ - ∑ j ∈ Finset.Iio i₀, z j • b j else b r
  let T : L →ₗ[ℤ] L := b.constr ℤ fPos
  let Tinv : L →ₗ[ℤ] L := b.constr ℤ fNeg
  have hleft : Tinv.comp T = LinearMap.id := b.ext fun r ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv]
    rw [b.constr_basis]
    by_cases hr : r = i₀
    · subst hr
      simp only [fPos, ↓reduceIte, map_add, map_sum, map_zsmul, b.constr_basis]
      have hsum : ∑ j ∈ Finset.Iio r, z j • fNeg j = ∑ j ∈ Finset.Iio r, z j • b j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [fNeg, (Finset.mem_Iio.mp hj).ne]
      rw [hsum]
      simp [fNeg]
    · simp only [fPos, hr, ↓reduceIte, b.constr_basis]
      simp [fNeg, hr]
  have hright : T.comp Tinv = LinearMap.id := b.ext fun r ↦ by
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply, T, Tinv]
    rw [b.constr_basis]
    by_cases hr : r = i₀
    · subst hr
      simp only [fNeg, ↓reduceIte, map_sub, map_sum, map_zsmul, b.constr_basis]
      have hsum : ∑ j ∈ Finset.Iio r, z j • fPos j = ∑ j ∈ Finset.Iio r, z j • b j :=
        Finset.sum_congr rfl fun j hj ↦ by simp [fPos, (Finset.mem_Iio.mp hj).ne]
      rw [hsum]
      simp [fPos]
    · simp only [fNeg, hr, ↓reduceIte, b.constr_basis]
      simp [fPos, hr]
  b.map (LinearEquiv.ofLinearMap T Tinv hright hleft)

private lemma shearBasisAt_apply {E : Type*} [AddCommGroup E] {n : ℕ} {L : Submodule ℤ E}
    (b : Module.Basis (Fin n) ℤ L) (i₀ : Fin n) (z : Fin n → ℤ) (r : Fin n) :
    shearBasisAt b i₀ z r =
      if r = i₀ then b i₀ + ∑ j ∈ Finset.Iio i₀, z j • b j else b r := by
  dsimp only [shearBasisAt]
  rw [Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap, b.constr_basis]

/-- Canonical `ℤ`-linear equivalence `L ≃ₗ[ℤ] mapLinearIsometryEquiv e L` induced by a real linear
isometric equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
def equivMapLinearIsometryEquiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) :
    L ≃ₗ[ℤ] mapLinearIsometryEquiv e L where
  toFun x := ⟨e x, by simp [x.2]⟩
  invFun y := ⟨e.symm y, (mem_mapLinearIsometryEquiv e L).mp y.2⟩
  map_add' x₁ x₂ := Subtype.ext (map_add e (x₁ : E) (x₂ : E))
  map_smul' r x := Subtype.ext (map_zsmul e r (x : E))
  left_inv x := Subtype.ext (e.symm_apply_apply x)
  right_inv y := Subtype.ext (e.apply_symm_apply y)

/-- Evaluation of `equivMapLinearIsometryEquiv` in the target ambient space `F`. -/
@[simp, grind =]
theorem coe_equivMapLinearIsometryEquiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E) (x : L) :
    ((equivMapLinearIsometryEquiv e L x : mapLinearIsometryEquiv e L) : F) = e x := (rfl)

/-- Transport of a `Fin (finrank ℝ E)`-indexed `ℤ`-basis of `L` along a real linear isometric
equivalence `e : E ≃ₗᵢ[ℝ] F`. -/
noncomputable def basisMapLinearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {L : Submodule ℤ E}
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    Module.Basis (Fin (Module.finrank ℝ F)) ℤ (mapLinearIsometryEquiv e L) :=
  (b.map (equivMapLinearIsometryEquiv e L)).reindex (finCongr e.toLinearEquiv.finrank_eq)

/-- Definitional unfolding of `basisMapLinearIsometryEquiv`. -/
theorem basisMapLinearIsometryEquiv_def {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {L : Submodule ℤ E}
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    basisMapLinearIsometryEquiv e b =
      (b.map (equivMapLinearIsometryEquiv e L)).reindex (finCongr e.toLinearEquiv.finrank_eq) :=
  (rfl)

/-- Evaluation of `basisMapLinearIsometryEquiv` in the target ambient space `F`. -/
@[simp, grind =]
theorem coe_basisMapLinearIsometryEquiv_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {L : Submodule ℤ E}
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) (j : Fin (Module.finrank ℝ F)) :
    ((basisMapLinearIsometryEquiv e b j : mapLinearIsometryEquiv e L) : F) =
      e (b (Fin.cast e.toLinearEquiv.finrank_eq.symm j)) := by
  simp [basisMapLinearIsometryEquiv]

end SubmoduleCoeHelper

section DefinitionAndInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A `ℤ`-basis `b` of `L` (indexed by `Fin (finrank ℝ E)`) is *strongly reduced* if `L` admits an
`ℝ`-linearly independent family `v` attaining all Euclidean successive minima whose integer
representation in `b` is upper-triangular with nonzero diagonal, and each `b i` has minimal norm
in its coset modulo `span ℤ {b j | j < i}`. -/
def IsStronglyReduced (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) : Prop :=
  (∃ (v : Fin (Module.finrank ℝ E) → E)
      (x : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℤ),
    LinearIndependent ℝ v ∧
    (∀ i, v i = ∑ j : Fin (Module.finrank ℝ E), x i j • (b j : E)) ∧
    (∀ i, ‖v i‖ = euclideanSuccessiveMin L i) ∧
    (∀ i, x i i ≠ 0) ∧
    (∀ i j, i < j → x i j = 0)) ∧
  (∀ (i : Fin (Module.finrank ℝ E)) (x : Fin (Module.finrank ℝ E) → ℤ),
    ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖)

/-- Definitional unfolding of `IsStronglyReduced`. -/
theorem isStronglyReduced_def (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    IsStronglyReduced L b =
      ((∃ (v : Fin (Module.finrank ℝ E) → E)
          (x : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℤ),
        LinearIndependent ℝ v ∧
        (∀ i, v i = ∑ j : Fin (Module.finrank ℝ E), x i j • (b j : E)) ∧
        (∀ i, ‖v i‖ = euclideanSuccessiveMin L i) ∧
        (∀ i, x i i ≠ 0) ∧
        (∀ i j, i < j → x i j = 0)) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (x : Fin (Module.finrank ℝ E) → ℤ),
        ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖)) := (rfl)

/-- Equivalence characterization of `IsStronglyReduced`. -/
@[simp, grind =]
theorem isStronglyReduced_iff (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    IsStronglyReduced L b ↔
      (∃ (v : Fin (Module.finrank ℝ E) → E)
          (x : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℤ),
        LinearIndependent ℝ v ∧
        (∀ i, v i = ∑ j : Fin (Module.finrank ℝ E), x i j • (b j : E)) ∧
        (∀ i, ‖v i‖ = euclideanSuccessiveMin L i) ∧
        (∀ i, x i i ≠ 0) ∧
        (∀ i j, i < j → x i j = 0)) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (x : Fin (Module.finrank ℝ E) → ℤ),
        ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖) := Iff.rfl

/-- Coordinate-representation characterization of `IsStronglyReduced` in terms of
`b.repr`. -/
theorem isStronglyReduced_iff_repr (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    IsStronglyReduced L b ↔
      (∃ (v : Fin (Module.finrank ℝ E) → E) (hv : ∀ i, v i ∈ L),
        LinearIndependent ℝ v ∧
        (∀ i, ‖v i‖ = euclideanSuccessiveMin L i) ∧
        (∀ i, b.repr ⟨v i, hv i⟩ i ≠ 0) ∧
        (∀ i j, i < j → b.repr ⟨v i, hv i⟩ j = 0)) ∧
      (∀ (i : Fin (Module.finrank ℝ E)) (x : Fin (Module.finrank ℝ E) → ℤ),
        ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖) := by
  rw [isStronglyReduced_iff]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨v, x, hli, hv_eq, hv_norm, hx_diag, hx_tri⟩
    have hv : ∀ i, v i ∈ L := fun i ↦ by
      rw [hv_eq i]
      exact L.sum_mem fun j _ ↦ L.smul_mem (x i j) (b j).2
    have hrepr : ∀ i j, b.repr ⟨v i, hv i⟩ j = x i j := fun i j ↦ by
      have hsub : (⟨v i, hv i⟩ : L) = ∑ k, x i k • b k :=
        Subtype.ext (by rw [coe_finset_sum_zsmul]; exact hv_eq i)
      rw [hsub, map_sum]
      simp [Finsupp.single_apply]
    exact ⟨v, hv, hli, hv_norm, fun i ↦ by rw [hrepr]; exact hx_diag i,
      fun i j hij ↦ by rw [hrepr]; exact hx_tri i j hij⟩
  · rintro ⟨v, hv, hli, hv_norm, hdiag, htri⟩
    refine ⟨v, fun i j ↦ b.repr ⟨v i, hv i⟩ j, hli, fun i ↦ ?_, hv_norm, hdiag, htri⟩
    have hsum := congrArg Subtype.val (b.sum_repr ⟨v i, hv i⟩)
    rw [coe_finset_sum_zsmul] at hsum
    exact hsum.symm

/-- Linear isometric equivalences preserve `IsStronglyReduced`, justifying the reduction
from a rank-`n` discrete lattice in an ambient inner product space to a full-rank lattice on its
`n`-dimensional real span. -/
theorem isStronglyReduced_mapLinearIsometryEquiv_iff {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    IsStronglyReduced (mapLinearIsometryEquiv e L) (basisMapLinearIsometryEquiv e b) ↔
      IsStronglyReduced L b := by
  set hdim := e.toLinearEquiv.finrank_eq
  refine ⟨fun h ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨⟨v', x', hli', hv'_eq, hv'_norm, hx'_diag, hx'_tri⟩, hcoset'⟩ := h
    refine ⟨⟨fun i ↦ e.symm (v' (Fin.cast hdim i)),
        fun i j ↦ x' (Fin.cast hdim i) (Fin.cast hdim j), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (hli'.comp _ (Fin.cast_injective hdim)).map' e.symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.symm.injective)
    · intro i
      dsimp only
      rw [hv'_eq (Fin.cast hdim i), map_sum]
      simp only [map_zsmul, coe_basisMapLinearIsometryEquiv_apply, e.symm_apply_apply]
      rw [← Equiv.sum_comp (finCongr hdim) fun k ↦
        x' (Fin.cast hdim i) k • (b (Fin.cast hdim.symm k) : E)]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    · intro i
      dsimp only
      rw [e.symm.norm_map, hv'_norm (Fin.cast hdim i)]
      exact euclideanSuccessiveMin_mapLinearIsometryEquiv e L (by simp)
    · exact fun i ↦ hx'_diag (Fin.cast hdim i)
    · exact fun i j hij ↦ hx'_tri _ _ hij
    · intro i x
      let iF : Fin (Module.finrank ℝ F) := Fin.cast hdim i
      let xF : Fin (Module.finrank ℝ F) → ℤ := fun j ↦ x (Fin.cast hdim.symm j)
      have hsum : e (∑ k ∈ Finset.Iio i, x k • (b k : E)) =
          ∑ j ∈ Finset.Iio iF, xF j • ((basisMapLinearIsometryEquiv e b j : _) : F) := by
        rw [map_sum]
        refine Finset.sum_bij (fun k _ ↦ Fin.cast hdim k)
          (fun k hk ↦ by
            have hk' : k < i := Finset.mem_Iio.mp hk
            exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hk'))
          (fun _ _ _ _ h ↦ Fin.cast_injective hdim h)
          (fun j hj ↦ by
            have hj' : j < iF := Finset.mem_Iio.mp hj
            exact ⟨Fin.cast hdim.symm j, Finset.mem_Iio.mpr (Fin.lt_def.mpr hj'), by simp⟩)
          fun k _ ↦ ?_
        simp [xF, map_zsmul]
      have hle := hcoset' iF xF
      have hbiF : ((basisMapLinearIsometryEquiv e b iF : _) : F) = e (b i) := by simp [iF]
      rw [hbiF, ← hsum, ← map_add, e.norm_map, e.norm_map] at hle
      exact hle
  · obtain ⟨⟨v, x, hli, hv_eq, hv_norm, hx_diag, hx_tri⟩, hcoset⟩ := hb
    refine ⟨⟨fun i ↦ e (v (Fin.cast hdim.symm i)),
        fun i j ↦ x (Fin.cast hdim.symm i) (Fin.cast hdim.symm j), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact (hli.comp _ (Fin.cast_injective hdim.symm)).map' e.toLinearMap
        (LinearMap.ker_eq_bot.mpr e.injective)
    · intro i
      dsimp only
      rw [hv_eq (Fin.cast hdim.symm i), map_sum]
      simp only [map_zsmul, coe_basisMapLinearIsometryEquiv_apply]
      exact (Equiv.sum_comp (finCongr hdim).symm fun k ↦
        x (Fin.cast hdim.symm i) k • e (b k)).symm
    · intro i
      dsimp only
      rw [e.norm_map, hv_norm (Fin.cast hdim.symm i)]
      exact (euclideanSuccessiveMin_mapLinearIsometryEquiv e L (by simp)).symm
    · exact fun i ↦ hx_diag (Fin.cast hdim.symm i)
    · exact fun i j hij ↦ hx_tri _ _ hij
    · intro i x'
      let iE : Fin (Module.finrank ℝ E) := Fin.cast hdim.symm i
      let xE : Fin (Module.finrank ℝ E) → ℤ := fun k ↦ x' (Fin.cast hdim k)
      have hsum : ∑ j ∈ Finset.Iio i, x' j • ((basisMapLinearIsometryEquiv e b j : _) : F) =
          e (∑ k ∈ Finset.Iio iE, xE k • (b k : E)) := by
        rw [map_sum]
        refine Finset.sum_bij (fun j _ ↦ Fin.cast hdim.symm j)
          (fun j hj ↦ by
            have hj' : j < i := Finset.mem_Iio.mp hj
            exact Finset.mem_Iio.mpr (Fin.lt_def.mpr hj'))
          (fun _ _ _ _ h ↦ Fin.cast_injective hdim.symm h)
          (fun k hk ↦ by
            have hk' : k < iE := Finset.mem_Iio.mp hk
            exact ⟨Fin.cast hdim k, Finset.mem_Iio.mpr (Fin.lt_def.mpr hk'), by simp⟩)
          fun j _ ↦ ?_
        simp [xE, map_zsmul]
      rw [coe_basisMapLinearIsometryEquiv_apply, hsum, ← map_add, e.norm_map, e.norm_map]
      exact hcoset iE xE

end DefinitionAndInvariance

/-! ## Existence of Strongly Reduced Lattice Bases and Unimodular Transformation -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private lemma span_image_shearBasisAt_eq {n : ℕ} {L : Submodule ℤ E}
    (b : Module.Basis (Fin n) ℤ L) (i₀ : Fin n) (z : Fin n → ℤ) (k : Fin (n + 1)) :
    Submodule.span ℝ ((fun j ↦ (shearBasisAt b i₀ z j : E)) '' {j | j.castSucc < k}) =
      Submodule.span ℝ ((fun j ↦ (b j : E)) '' {j | j.castSucc < k}) := by
  by_cases hik : i₀.castSucc < k
  · refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨j, hj, rfl⟩
      dsimp only
      rw [shearBasisAt_apply]
      split_ifs with hji
      · subst hji
        rw [Submodule.coe_add, coe_finset_sum_zsmul]
        refine add_mem (Submodule.subset_span ⟨j, hj, rfl⟩) (sum_mem fun r hr ↦ ?_)
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨r, (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hr)).trans hj, rfl⟩)
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      dsimp only
      by_cases hji : j = i₀
      · subst hji
        have hsub : (b j : E) = (shearBasisAt b j z j : E) -
            ∑ r ∈ Finset.Iio j, z r • (shearBasisAt b j z r : E) := by
          rw [shearBasisAt_apply, ite_eq_left rfl, Submodule.coe_add, coe_finset_sum_zsmul]
          have hsum : ∑ r ∈ Finset.Iio j, z r • (shearBasisAt b j z r : E) =
              ∑ r ∈ Finset.Iio j, z r • (b r : E) :=
            Finset.sum_congr rfl fun r hr ↦ by
              rw [shearBasisAt_apply, ite_eq_right (Finset.mem_Iio.mp hr).ne]
          rw [hsum, add_sub_cancel_right]
        rw [hsub]
        refine sub_mem (Submodule.subset_span ⟨j, hj, rfl⟩) (sum_mem fun r hr ↦ ?_)
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨r, (Fin.castSucc_lt_castSucc_iff.mpr (Finset.mem_Iio.mp hr)).trans hj, rfl⟩)
      · have heq : (b j : E) = (shearBasisAt b i₀ z j : E) := by
          rw [shearBasisAt_apply, ite_eq_right hji]
        rw [heq]
        exact Submodule.subset_span ⟨j, hj, rfl⟩
  · congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine exists_congr fun j ↦ and_congr_right fun hj ↦ ?_
    have hne : j ≠ i₀ := fun h ↦ hik (h ▸ hj)
    rw [shearBasisAt_apply, ite_eq_right hne]

/-- Every vector in `E` admits a closest shift in any sub-`ℤ`-span of a discrete `ℤ`-submodule `L`.
-/
private lemma exists_coset_norm_min {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis (Fin n) ℤ L) (i₀ : Fin n) :
    ∃ z : Fin n → ℤ, ∀ x : Fin n → ℤ,
      ‖(b i₀ : E) + ∑ j ∈ Finset.Iio i₀, z j • (b j : E)‖ ≤
        ‖(b i₀ : E) + ∑ j ∈ Finset.Iio i₀, z j • (b j : E) +
          ∑ j ∈ Finset.Iio i₀, x j • (b j : E)‖ := by
  let M : Submodule ℤ E := Submodule.span ℤ ((fun j ↦ (b j : E)) '' Set.Iio i₀)
  have hML : M ≤ L := Submodule.span_le.mpr (by rintro _ ⟨j, _, rfl⟩; exact (b j).2)
  set R := ‖(b i₀ : E)‖
  let S : Set E := {u : E | u ∈ M ∧ ‖(b i₀ : E) + u‖ ≤ R}
  have h0S : (0 : E) ∈ S := ⟨M.zero_mem, by simp [R]⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_sub : S ⊆ Metric.closedBall (0 : E) (2 * R) ∩ (L : Set E) := by
    rintro u ⟨huM, huR⟩
    refine ⟨?_, hML huM⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖u‖ = ‖((b i₀ : E) + u) - (b i₀ : E)‖ := by abel_nf
      _ ≤ ‖(b i₀ : E) + u‖ + ‖(b i₀ : E)‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add huR le_rfl
      _ = 2 * R := (two_mul R).symm
  have hS_fin : S.Finite :=
    (L.toAddSubgroup.finite_inter Metric.isBounded_closedBall).subset hS_sub
  obtain ⟨u₀, hu₀S, hmin⟩ :=
    Set.exists_min_image S (fun u ↦ ‖(b i₀ : E) + u‖) hS_fin hS_ne
  have hu₀M : u₀ ∈ M := hu₀S.1
  have hu₀R : ‖(b i₀ : E) + u₀‖ ≤ R := hu₀S.2
  have hu₀_sum : ∃ z : Fin n → ℤ, u₀ = ∑ j ∈ Finset.Iio i₀, z j • (b j : E) := by
    have himg : ((fun j ↦ (b j : E)) '' Set.Iio i₀) =
        Set.range (fun j : Finset.Iio i₀ ↦ (b j.1 : E)) := by
      ext w; simp [Set.mem_image]
    have hu₀_rng : u₀ ∈ Submodule.span ℤ (Set.range fun j : Finset.Iio i₀ ↦ (b j.1 : E)) := by
      rwa [← himg]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hu₀_rng
    refine ⟨fun j ↦ if hj : j ∈ Finset.Iio i₀ then c ⟨j, hj⟩ else 0, ?_⟩
    rw [← hc, ← Finset.sum_attach (Finset.Iio i₀)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  obtain ⟨z, rfl⟩ := hu₀_sum
  refine ⟨z, fun x ↦ ?_⟩
  let u' : E := ∑ j ∈ Finset.Iio i₀, (z j + x j) • (b j : E)
  have hu'_M : u' ∈ M :=
    M.sum_mem fun j hj ↦ M.smul_mem (z j + x j)
      (Submodule.subset_span ⟨j, Finset.mem_Iio.mp hj, rfl⟩)
  have hu'_eq : (b i₀ : E) + ∑ j ∈ Finset.Iio i₀, z j • (b j : E) +
      ∑ j ∈ Finset.Iio i₀, x j • (b j : E) = (b i₀ : E) + u' := by
    rw [add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (add_zsmul _ _ _).symm
  rw [hu'_eq]
  by_cases hu'R : ‖(b i₀ : E) + u'‖ ≤ R
  · exact hmin u' ⟨hu'_M, hu'R⟩
  · exact hu₀R.trans (not_le.mp hu'R).le

private lemma exists_coset_reduced_with_flag {n : ℕ} (L : Submodule ℤ E) [DiscreteTopology L]
    (e : Module.Basis (Fin n) ℝ E) (b' : Module.Basis (Fin n) ℤ L)
    (hflag' : ∀ k : Fin (n + 1),
      Submodule.span ℝ ((fun j ↦ (b' j : E)) '' {j | j.castSucc < k}) = e.flag k) :
    ∃ b : Module.Basis (Fin n) ℤ L,
      (∀ k : Fin (n + 1),
        Submodule.span ℝ ((fun j ↦ (b j : E)) '' {j | j.castSucc < k}) = e.flag k) ∧
      (∀ (i : Fin n) (x : Fin n → ℤ),
        ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖) := by
  suffices hstep : ∀ m ≤ n,
      ∃ b : Module.Basis (Fin n) ℤ L,
        (∀ k : Fin (n + 1),
          Submodule.span ℝ ((fun j ↦ (b j : E)) '' {j | j.castSucc < k}) = e.flag k) ∧
        (∀ (i : Fin n), i.1 < m → ∀ (x : Fin n → ℤ),
          ‖(b i : E)‖ ≤ ‖(b i : E) + ∑ j ∈ Finset.Iio i, x j • (b j : E)‖) by
    obtain ⟨b, hfl, hcos⟩ := hstep n le_rfl
    exact ⟨b, hfl, fun i x ↦ hcos i i.2 x⟩
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨b', hflag', fun _ hi _ ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨b, hfl, hcos⟩ := ih (Nat.le_of_succ_le hm)
    let i₀ : Fin n := ⟨m, hm⟩
    obtain ⟨z, hz⟩ := exists_coset_norm_min L b i₀
    let b₁ := shearBasisAt b i₀ z
    refine ⟨b₁, fun k ↦ (span_image_shearBasisAt_eq b i₀ z k).trans (hfl k), fun i hi x ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hi_lt : i < i₀ := hlt
      have hbi : (b₁ i : E) = (b i : E) := by
        dsimp only [b₁]; rw [shearBasisAt_apply, ite_eq_right hi_lt.ne]
      have hsum : ∑ j ∈ Finset.Iio i, x j • (b₁ j : E) =
          ∑ j ∈ Finset.Iio i, x j • (b j : E) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj_lt : j < i₀ := (Finset.mem_Iio.mp hj).trans hi_lt
          dsimp only [b₁]; rw [shearBasisAt_apply, ite_eq_right hj_lt.ne]
      rw [hbi, hsum]
      exact hcos i hlt x
    · have hi_eq : i = i₀ := Fin.ext heq
      subst hi_eq
      have hbi : (b₁ i₀ : E) = (b i₀ : E) + ∑ j ∈ Finset.Iio i₀, z j • (b j : E) := by
        dsimp only [b₁]
        rw [shearBasisAt_apply, ite_eq_left rfl, Submodule.coe_add, coe_finset_sum_zsmul]
      have hsum : ∑ j ∈ Finset.Iio i₀, x j • (b₁ j : E) =
          ∑ j ∈ Finset.Iio i₀, x j • (b j : E) :=
        Finset.sum_congr rfl fun j hj ↦ by
          dsimp only [b₁]; rw [shearBasisAt_apply, ite_eq_right (Finset.mem_Iio.mp hj).ne]
      rw [hbi, hsum]
      exact hz x

/-- **Unconditional existence of strongly reduced lattice bases**: every full discrete `ℤ`-lattice
`L` in a finite-dimensional real inner product space `E` admits a strongly reduced `ℤ`-basis. -/
theorem exists_isStronglyReduced (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L, IsStronglyReduced L b := by
  obtain ⟨v, hv_li, hvL⟩ := exists_linearIndependent_norm_eq_euclideanSuccessiveMin L
  let e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_li (Fintype.card_fin _)
  have he_apply : ⇑e = v := coe_basisOfLinearIndependentOfCardEqFinrank' v hv_li _
  have heL : ∀ i, e i ∈ L := fun i ↦ he_apply ▸ (hvL i).1
  obtain ⟨b', hflag'⟩ := exists_basis_span_image_eq_flag e heL
  obtain ⟨b, hflag, hcoset⟩ := exists_coset_reduced_with_flag L e b' hflag'
  let B := b.ofZLatticeBasis ℝ L
  have hB_flag : ∀ k, B.flag k = e.flag k := fun k ↦ by
    rw [Module.Basis.flag, ← hflag k]
    simp [B, Module.Basis.ofZLatticeBasis_apply]
  have hB_repr : ∀ (w : L) (j : Fin (Module.finrank ℝ E)),
      B.repr (w : E) j = (b.repr w j : ℝ) := fun w j ↦ by
    have hw : (w : E) = ∑ k, (b.repr w k : ℝ) • B k := by
      have hsum := congrArg Subtype.val (b.sum_repr w)
      rw [coe_finset_sum_zsmul] at hsum
      rw [← hsum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [b.ofZLatticeBasis_apply ℝ L, Int.cast_smul_eq_zsmul ℝ]
    rw [hw]
    simp [Finsupp.single_apply]
  have htri : ∀ i j : Fin (Module.finrank ℝ E), i < j →
      b.repr ⟨v i, (hvL i).1⟩ j = 0 := fun i j hij ↦ by
    have hmem_succ : v i ∈ B.flag i.succ := by
      rw [hB_flag, ← he_apply]
      exact e.self_mem_flag Fin.castSucc_lt_succ
    have h0 := (B.mem_flag_iff_repr_eq_zero.mp hmem_succ) j (Fin.succ_le_castSucc_iff.mpr hij)
    change B.repr (⟨v i, (hvL i).1⟩ : L) j = 0 at h0
    rw [hB_repr] at h0
    exact_mod_cast h0
  refine ⟨b, (isStronglyReduced_iff_repr L b).mpr ⟨⟨v, fun i ↦ (hvL i).1, hv_li,
    fun i ↦ (hvL i).2, ?_, htri⟩, hcoset⟩⟩
  intro i hzero
  have hmem_cast : v i ∈ B.flag i.castSucc := by
    rw [B.mem_flag_iff_repr_eq_zero]
    intro j hj
    have hij : i ≤ j := Fin.castSucc_le_castSucc_iff.mp hj
    rcases hij.eq_or_lt with rfl | hlt
    · change B.repr (⟨v i, (hvL i).1⟩ : L) i = 0
      rw [hB_repr, hzero, Int.cast_zero]
    · change B.repr (⟨v i, (hvL i).1⟩ : L) j = 0
      rw [hB_repr, htri i j hlt, Int.cast_zero]
  rw [hB_flag, ← he_apply, e.self_mem_flag_iff] at hmem_cast
  exact hmem_cast.false

/-- **Unimodular transformation to a strongly reduced basis**: any `ℤ`-basis `b₀` of a full
discrete `ℤ`-lattice `L` can be transformed into a strongly reduced `ℤ`-basis `b` by an invertible
integer matrix `U ∈ GL_n(ℤ)`. -/
theorem exists_gl_isStronglyReduced (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b₀ : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) :
    ∃ (U : GL (Fin (Module.finrank ℝ E)) ℤ)
      (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L),
      (∀ j, (b j : E) = ∑ k, (U : Matrix _ _ ℤ) k j • (b₀ k : E)) ∧ IsStronglyReduced L b := by
  obtain ⟨b, hb⟩ := exists_isStronglyReduced L
  let U : GL (Fin (Module.finrank ℝ E)) ℤ :=
    { val := b₀.toMatrix b
      inv := b.toMatrix b₀
      val_inv := b₀.toMatrix_mul_toMatrix_flip b
      inv_val := b.toMatrix_mul_toMatrix_flip b₀ }
  refine ⟨U, b, fun j ↦ ?_, hb⟩
  have hsum := congrArg Subtype.val (b₀.sum_repr (b j))
  rw [coe_finset_sum_zsmul] at hsum
  exact hsum.symm.trans (Finset.sum_congr rfl fun k _ ↦ by rw [← b₀.toMatrix_apply])

end Existence

/-! ## Successive-Minima Length Bounds and Four-Vector Exactness -/

section LengthBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Every vector of a strongly reduced basis has norm at least the corresponding Euclidean
successive minimum: `λᵢ(L) ≤ ‖b i‖`. -/
theorem IsStronglyReduced.euclideanSuccessiveMin_le_norm {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    (i : Fin (Module.finrank ℝ E)) :
    euclideanSuccessiveMin L i ≤ ‖(b i : E)‖ := by
  by_contra! hlt
  obtain ⟨⟨v, x, hv_li, hv_eq, hv_norm, -, hx_tri⟩, -⟩ := hb
  have hvL : ∀ r, v r ∈ L := fun r ↦ by
    rw [hv_eq r]
    exact L.sum_mem fun j _ ↦ L.smul_mem (x r j) (b j).2
  have hmem : (b i : E) ∈ Submodule.span ℝ (v '' Set.Iio i) :=
    mem_span_image_Iio_of_norm_lt_euclideanSuccessiveMin hv_li hvL
      (fun r ↦ (hv_norm r).le) (b i).2 hlt
  let B := b.ofZLatticeBasis ℝ L
  have hB_eq : ∀ j, B j = (b j : E) := b.ofZLatticeBasis_apply ℝ L
  have hspan_le : Submodule.span ℝ (v '' Set.Iio i) ≤ B.flag i.castSucc := by
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [hv_eq r, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic r))]
    · refine sum_mem fun j hj ↦ zsmul_mem ?_ _
      rw [← hB_eq j]
      exact B.self_mem_flag (Fin.castSucc_lt_castSucc_iff.mpr ((Finset.mem_Iic.mp hj).trans_lt hr))
    · intro j _ hj
      have hrj : r < j := not_le.mp (Finset.mem_Iic.not.mp hj)
      simp [hx_tri r j hrj]
  have hself : B i ∈ B.flag i.castSucc := by
    rw [hB_eq i]
    exact hspan_le hmem
  have hzero := (B.mem_flag_iff_repr_eq_zero.mp hself) i le_rfl
  simp at hzero

/-- When `λᵢ(L) < ‖b i‖` in a strongly reduced basis, the `i`-th Gram–Schmidt vector satisfies
`‖bᵢ*‖² ≤ (1 / 4) λᵢ(L)²`. -/
theorem IsStronglyReduced.gsoVec_norm_sq_le_quarter_of_lt {L : Submodule ℤ E}
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    {i : Fin (Module.finrank ℝ E)} (hi : euclideanSuccessiveMin L i < ‖(b i : E)‖) :
    ‖gsoVec (fun j ↦ (b j : E)) i‖ ^ 2 ≤ (1 / 4 : ℝ) * euclideanSuccessiveMin L i ^ 2 := by
  obtain ⟨⟨v, x, -, hv_eq, hv_norm, hx_diag, hx_tri⟩, hcoset⟩ := hb
  have hvi_Iic : v i = ∑ j ∈ Finset.Iic i, x i j • (b j : E) := by
    rw [hv_eq i, ← Finset.sum_subset (Finset.subset_univ (Finset.Iic i))]
    intro j _ hj
    rw [hx_tri i j (not_le.mp (Finset.mem_Iic.not.mp hj)), zero_smul]
  have hIic_split : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]; exact le_iff_eq_or_lt
  have hx_two : 2 ≤ |x i i| := by
    by_contra! hlt2
    obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt2
    have hne := hx_diag i
    have hcases : x i i = 1 ∨ x i i = -1 := by omega
    rcases hcases with hpos | hneg
    · have hvi_split : v i = (b i : E) + ∑ j ∈ Finset.Iio i, x i j • (b j : E) := by
        rw [hvi_Iic, hIic_split, Finset.sum_insert (by simp), hpos, one_smul]
      have hle := hcoset i (x i)
      rw [← hvi_split, hv_norm i] at hle
      exact hi.not_ge hle
    · have hvi_split : -v i = (b i : E) + ∑ j ∈ Finset.Iio i, (-x i j) • (b j : E) := by
        rw [hvi_Iic, hIic_split, Finset.sum_insert (by simp), hneg, neg_one_smul, neg_add_rev,
          neg_neg, add_comm]
        congr 1
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ (neg_zsmul (b j : E) (x i j)).symm
      have hle := hcoset i (fun j ↦ -x i j)
      rw [← hvi_split, norm_neg, hv_norm i] at hle
      exact hi.not_ge hle
  have hx_sq : (4 : ℝ) ≤ (x i i : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ |(x i i : ℝ)| := by exact_mod_cast hx_two
    rw [← sq_abs]
    nlinarith
  set bE : Fin (Module.finrank ℝ E) → E := fun j ↦ (b j : E)
  have hexp : euclideanSuccessiveMin L i ^ 2 =
      ∑ j ∈ Finset.Iic i,
        ((x i j : ℝ) + ∑ k ∈ Finset.Ioc j i, (x i k : ℝ) * gsoMu bE k j) ^ 2 *
          ‖gsoVec bE j‖ ^ 2 := by
    rw [← hv_norm i, hvi_Iic, norm_sq_sum_Iic_zsmul_eq_sum_gsoVec bE i (x i)]
  have hsingle :
      ((x i i : ℝ) + ∑ k ∈ Finset.Ioc i i, (x i k : ℝ) * gsoMu bE k i) ^ 2 * ‖gsoVec bE i‖ ^ 2 ≤
        euclideanSuccessiveMin L i ^ 2 := by
    rw [hexp]
    exact Finset.single_le_sum
      (f := fun j ↦ ((x i j : ℝ) + ∑ k ∈ Finset.Ioc j i, (x i k : ℝ) * gsoMu bE k j) ^ 2 *
        ‖gsoVec bE j‖ ^ 2)
      (fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_Iic.mpr le_rfl)
  simp only [Finset.Ioc_self, Finset.sum_empty, add_zero] at hsingle
  have h4 : 4 * ‖gsoVec bE i‖ ^ 2 ≤ euclideanSuccessiveMin L i ^ 2 :=
    (mul_le_mul_of_nonneg_right hx_sq (sq_nonneg _)).trans hsingle
  linarith

/-- The count `kᵢ` of strict-excess preceding indices `j < i` satisfying
`euclideanSuccessiveMin L j < ‖b j‖`. -/
noncomputable def strongExcessCount (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L)
    (i : Fin (Module.finrank ℝ E)) : ℕ :=
  ((Finset.Iio i).filter fun j ↦ euclideanSuccessiveMin L j < ‖(b j : E)‖).card

/-- Definitional unfolding of `strongExcessCount`. -/
theorem strongExcessCount_def (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L)
    (i : Fin (Module.finrank ℝ E)) :
    strongExcessCount L b i =
      ((Finset.Iio i).filter fun j ↦ euclideanSuccessiveMin L j < ‖(b j : E)‖).card := (rfl)

/-- At index `0`, there are no preceding indices, so `strongExcessCount L b 0 = 0`. -/
@[simp]
theorem strongExcessCount_zero (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) (hE : 0 < Module.finrank ℝ E) :
    strongExcessCount L b ⟨0, hE⟩ = 0 := by
  rw [strongExcessCount_def, show Finset.Iio (⟨0, hE⟩ : Fin _) = ∅ by ext j; simp [Fin.lt_def]]
  simp

/-- The strict-excess count below `i` is at most `(i : ℕ)`. -/
theorem strongExcessCount_le_val (L : Submodule ℤ E)
    (b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L) (i : Fin (Module.finrank ℝ E)) :
    strongExcessCount L b i ≤ (i : ℕ) := by
  rw [strongExcessCount_def]
  exact (Finset.card_filter_le _ _).trans_eq (Fin.card_Iio i)

/-- Strict-excess case of the successive-minima length bound: if `λᵢ(L) < ‖b i‖`, then
`‖b i‖² ≤ (((i + 1 - kᵢ) / 4 + kᵢ / 16) * λᵢ(L)²)`. -/
theorem IsStronglyReduced.norm_sq_le_of_lt {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    {i : Fin (Module.finrank ℝ E)} (hi : euclideanSuccessiveMin L i < ‖(b i : E)‖) :
    ‖(b i : E)‖ ^ 2 ≤
      ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
        (strongExcessCount L b i : ℝ) / 16) * euclideanSuccessiveMin L i ^ 2 := by
  set bE : Fin (Module.finrank ℝ E) → E := fun j ↦ (b j : E)
  set lam := euclideanSuccessiveMin L i
  obtain ⟨x, -, -, hbabai⟩ := exists_int_prefix_gso_coeff_abs_le_half bE i
  have hcoset := hb.2 i x
  have hnorm_sq : ‖bE i‖ ^ 2 ≤ ‖bE i + ∑ j ∈ Finset.Iio i, x j • bE j‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcoset 2
  have hgso_i : ‖gsoVec bE i‖ ^ 2 ≤ (1 / 4 : ℝ) * lam ^ 2 :=
    hb.gsoVec_norm_sq_le_quarter_of_lt hi
  let p : Fin (Module.finrank ℝ E) → Prop := fun j ↦ euclideanSuccessiveMin L j < ‖bE j‖
  let T := (Finset.Iio i).filter p
  let S := (Finset.Iio i).filter (fun j ↦ ¬ p j)
  have hsplit : ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2 =
      (∑ j ∈ T, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2) +
        ∑ j ∈ S, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2 :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Iio i) p _).symm
  have hT_bound : ∑ j ∈ T, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2 ≤
      (T.card : ℝ) * ((1 / 16 : ℝ) * lam ^ 2) := by
    calc ∑ j ∈ T, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2
        ≤ ∑ _j ∈ T, (1 / 16 : ℝ) * lam ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hji, hjp⟩ := Finset.mem_filter.mp hj
          have hj_gso := hb.gsoVec_norm_sq_le_quarter_of_lt hjp
          have hj_mono : euclideanSuccessiveMin L j ^ 2 ≤ lam ^ 2 :=
            pow_le_pow_left₀ (euclideanSuccessiveMin_nonneg L j)
              (monotone_euclideanSuccessiveMin L (Finset.mem_Iio.mp hji).le) 2
          linarith
      _ = (T.card : ℝ) * ((1 / 16 : ℝ) * lam ^ 2) := by simp
  have hS_bound : ∑ j ∈ S, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2 ≤
      (S.card : ℝ) * ((1 / 4 : ℝ) * lam ^ 2) := by
    calc ∑ j ∈ S, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2
        ≤ ∑ _j ∈ S, (1 / 4 : ℝ) * lam ^ 2 := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          obtain ⟨hji, hjnp⟩ := Finset.mem_filter.mp hj
          have hj_le : ‖bE j‖ ≤ euclideanSuccessiveMin L j := not_lt.mp hjnp
          have hj_gso : ‖gsoVec bE j‖ ^ 2 ≤ euclideanSuccessiveMin L j ^ 2 :=
            (gsoVec_norm_sq_le_norm_sq bE j).trans
              (pow_le_pow_left₀ (norm_nonneg _) hj_le 2)
          have hj_mono : euclideanSuccessiveMin L j ^ 2 ≤ lam ^ 2 :=
            pow_le_pow_left₀ (euclideanSuccessiveMin_nonneg L j)
              (monotone_euclideanSuccessiveMin L (Finset.mem_Iio.mp hji).le) 2
          linarith
      _ = (S.card : ℝ) * ((1 / 4 : ℝ) * lam ^ 2) := by simp
  have hcard_add : (T.card : ℝ) + (S.card : ℝ) = ((i : ℕ) : ℝ) := by
    have hnat : (∑ _j ∈ T, (1 : ℕ)) + ∑ _j ∈ S, (1 : ℕ) = ∑ _j ∈ Finset.Iio i, (1 : ℕ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Iio i) p _
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Fin.card_Iio] at hnat
    exact_mod_cast hnat
  have hT_eq : T.card = strongExcessCount L b i := rfl
  calc ‖bE i‖ ^ 2
      ≤ ‖gsoVec bE i‖ ^ 2 + ∑ j ∈ Finset.Iio i, (1 / 4 : ℝ) * ‖gsoVec bE j‖ ^ 2 :=
        hnorm_sq.trans hbabai
    _ ≤ (1 / 4 : ℝ) * lam ^ 2 + ((T.card : ℝ) * ((1 / 16 : ℝ) * lam ^ 2) +
          (S.card : ℝ) * ((1 / 4 : ℝ) * lam ^ 2)) := by
        rw [hsplit]
        exact add_le_add hgso_i (add_le_add hT_bound hS_bound)
    _ = ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
          (strongExcessCount L b i : ℝ) / 16) * lam ^ 2 := by
        rw [← hT_eq]
        have hS_eq : (S.card : ℝ) = ((i : ℕ) : ℝ) - (T.card : ℝ) := by linarith
        rw [hS_eq]
        ring

/-- **Successive-minima length bound for strongly reduced bases**: for every strongly reduced
basis `b` of a full discrete `ℤ`-lattice `L` and every index `i`,
`‖b i‖² ≤ max 1 (((i + 1 - kᵢ) / 4 + kᵢ / 16)) * λᵢ(L)²`. -/
theorem IsStronglyReduced.norm_sq_le_max_mul_successiveMin_sq {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    (i : Fin (Module.finrank ℝ E)) :
    ‖(b i : E)‖ ^ 2 ≤
      max 1 ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
        (strongExcessCount L b i : ℝ) / 16) * euclideanSuccessiveMin L i ^ 2 := by
  by_cases hi : euclideanSuccessiveMin L i < ‖(b i : E)‖
  · exact (hb.norm_sq_le_of_lt hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · have hle : ‖(b i : E)‖ ≤ euclideanSuccessiveMin L i := not_lt.mp hi
    calc ‖(b i : E)‖ ^ 2
        ≤ 1 * euclideanSuccessiveMin L i ^ 2 := by
          rw [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ ≤ max 1 ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
            (strongExcessCount L b i : ℝ) / 16) * euclideanSuccessiveMin L i ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)

/-- **Four-vector exactness**: the first four vectors (`(i : ℕ) < 4`) of any strongly reduced
lattice basis attain their corresponding Euclidean successive minima with equality. -/
theorem IsStronglyReduced.norm_eq_successiveMin_of_lt_four {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    {i : Fin (Module.finrank ℝ E)} (hi : (i : ℕ) < 4) :
    ‖(b i : E)‖ = euclideanSuccessiveMin L i := by
  have hge := hb.euclideanSuccessiveMin_le_norm i
  by_contra hne
  have hlt : euclideanSuccessiveMin L i < ‖(b i : E)‖ := lt_of_le_of_ne hge (Ne.symm hne)
  have hpos : 0 < euclideanSuccessiveMin L i := euclideanSuccessiveMin_pos L i
  have hstrict_sq : euclideanSuccessiveMin L i ^ 2 < ‖(b i : E)‖ ^ 2 :=
    pow_lt_pow_left₀ hlt hpos.le two_ne_zero
  have hub := hb.norm_sq_le_of_lt hlt
  have hi3 : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.le_sub_one_of_lt hi
  have hk0 : (0 : ℝ) ≤ (strongExcessCount L b i : ℝ) := Nat.cast_nonneg _
  have hcoef_le : ((((i : ℕ) : ℝ) + 1 - (strongExcessCount L b i : ℝ)) / 4 +
      (strongExcessCount L b i : ℝ) / 16) ≤ 1 := by linarith
  have hle_sq : ‖(b i : E)‖ ^ 2 ≤ 1 * euclideanSuccessiveMin L i ^ 2 :=
    hub.trans (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg _))
  linarith

/-- For every index `i` with `(i : ℕ) ≤ 4`, the strict-excess count `strongExcessCount L b i` of a
strongly reduced basis vanishes. -/
theorem IsStronglyReduced.strongExcessCount_eq_zero_of_le_four {L : Submodule ℤ E}
    [DiscreteTopology L] [IsZLattice ℝ L]
    {b : Module.Basis (Fin (Module.finrank ℝ E)) ℤ L} (hb : IsStronglyReduced L b)
    {i : Fin (Module.finrank ℝ E)} (hi : (i : ℕ) ≤ 4) :
    strongExcessCount L b i = 0 := by
  rw [strongExcessCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j hj
  have hj4 : (j : ℕ) < 4 := lt_of_lt_of_le (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) hi
  rw [hb.norm_eq_successiveMin_of_lt_four hj4]
  exact lt_irrefl _

end LengthBounds

end Papers.arxiv_2304_12135
