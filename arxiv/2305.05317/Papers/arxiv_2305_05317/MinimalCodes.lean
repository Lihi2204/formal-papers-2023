module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Wu, W. Lu, X. P. Qin, X. W. Cao,
   "Minimal Linear Codes Constructed from hierarchical posets with two levels", arXiv:2305.05317
   (v1), https://arxiv.org/abs/2305.05317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.MinimalCode
public import PaperLib.InformationTheory.Cryptography.SecretSharing.MasseyScheme

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.TFAE

/-!
# Minimal Linear Codes via Defining Sets and Orthogonal Hyperplane Sections

This module formalizes the geometric framework for minimal linear codes from Sections 1, 2.3, and
3 of X. Wu, W. Lu, X. P. Qin, and X. W. Cao, *"Minimal Linear Codes Constructed from hierarchical
posets with two levels"* (`arXiv:2305.05317v1`), formalized under standard Lean axioms inside
`namespace Papers.arxiv_2305_05317`:

1. **Minimal codewords and minimal linear codes**: `Covers` ($\mathbf{u} \preceq \mathbf{v}$),
   `IsMinimalCodeword`, `IsMinimalLinearCode`, `isMinimalCodeword_iff_tauCeti` (bridging nonzero
   codewords to `TauCeti.IsMinimalCodeword`), and `isMinimalLinearCode_iff_tauCeti` (bridging to
   `C.IsMinimalCode 1`).
2. **Defining codes and orthogonal sections**: `codewordLin`, `codeword`, `definingCode`,
   `setDefiningCode`, `multisetDefiningCode`, `orthHyperplane` ($H(\mathbf{y})$), `orthSection`
   ($H(\mathbf{y}, D)$), `orthSectionSpan` ($V(\mathbf{y}, D)$),
   $H(\mathbf{y}, D) \subseteq V(\mathbf{y}, D) \subseteq H(\mathbf{y})$, `codeword_covers_iff`,
   and `codeword_support_subset_iff`.
3. **Geometric minimality criterion and full-rank repair**: unconditional implications, full-rank
   equivalence `tfae_isMinimalCodeword_of_rank_eq`, and the $\mathbb{F}_2^3$ counterexample
   `exists_rank_deficient_minimal_code_not_hyperplane` when $\mathrm{rank}(D) < k$.
4. **Monotonicity and zero-column invariance**: `isMinimalLinearCode_mono_of_rank_eq`,
   `isMinimalLinearCode_set_mono_of_rank_eq`, `isMinimalLinearCode_multiset_mono_of_rank_eq`, and
   `isMinimalLinearCode_insert_zero_iff`.

## Main declarations

* `Papers.arxiv_2305_05317.Covers`, `Papers.arxiv_2305_05317.IsMinimalCodeword`,
  `Papers.arxiv_2305_05317.isMinimalCodeword_iff_tauCeti`,
  `Papers.arxiv_2305_05317.IsMinimalLinearCode`,
  `Papers.arxiv_2305_05317.isMinimalLinearCode_iff_tauCeti`.
* `Papers.arxiv_2305_05317.codewordLin`, `Papers.arxiv_2305_05317.codeword`,
  `Papers.arxiv_2305_05317.definingCode`, `Papers.arxiv_2305_05317.setDefiningCode`,
  `Papers.arxiv_2305_05317.multisetDefiningCode`, `Papers.arxiv_2305_05317.orthHyperplane`,
  `Papers.arxiv_2305_05317.orthSection`, `Papers.arxiv_2305_05317.orthSectionSpan`,
  `Papers.arxiv_2305_05317.codeword_covers_iff`.
* `Papers.arxiv_2305_05317.tfae_isMinimalCodeword_of_rank_eq`,
  `Papers.arxiv_2305_05317.exists_rank_deficient_minimal_code_not_hyperplane`,
  `Papers.arxiv_2305_05317.isMinimalLinearCode_mono_of_rank_eq`,
  `Papers.arxiv_2305_05317.isMinimalLinearCode_multiset_mono_of_rank_eq`,
  `Papers.arxiv_2305_05317.isMinimalLinearCode_insert_zero_iff`.

## Source correspondence

* `main.tex` (`arXiv:2305.05317v1`): Section 1 (`Covers`,
  `IsMinimalCodeword`, `IsMinimalLinearCode`); Section 2.3, `\label{21}` (`definingCode`,
  `orthHyperplane`, `orthSection`, `orthSectionSpan`, `codeword_covers_iff`); Section 2.3,
  `\label{sn}` (`tfae_isMinimalCodeword_of_rank_eq`,
  `exists_rank_deficient_minimal_code_not_hyperplane`); Section 3, `\label{31}`
  (`isMinimalLinearCode_mono_of_rank_eq`, `isMinimalLinearCode_multiset_mono_of_rank_eq`).

## Formalization Notes

In Section 2.3 of `arXiv:2305.05317v1`, the equivalence between `(1)`, `(2)`, and
`(3)` omits $\mathrm{rank}(D) = k$: `(2) ↔ (3)` and `(3) → (1)` hold unconditionally, whereas
`(1) → (2),(3)` fail when $\mathrm{rank}(D) < k$
(`exists_rank_deficient_minimal_code_not_hyperplane`).
-/

public section

namespace TauCeti
export PaperLib.InformationTheory.Cryptography (IsMinimalCodeword)
end TauCeti

namespace Papers.arxiv_2305_05317

open Matrix Set
open TauCeti (LinearCode)

/-! ### 1. Minimal codewords and minimal linear codes -/

section MinimalCodewords

/-- A vector `v` *covers* `u` (`u ⪯ v`) if `Function.support u ⊆ Function.support v`. -/
def Covers {F ι : Type*} [Zero F] (u v : ι → F) : Prop :=
  Function.support u ⊆ Function.support v

/-- Definitional expansion of `Covers`. -/
theorem covers_def {F ι : Type*} [Zero F] (u v : ι → F) :
    Covers u v = (Function.support u ⊆ Function.support v) := by rfl

/-- Unfolding characterization of `Covers`. -/
@[simp, grind =]
theorem covers_iff {F ι : Type*} [Zero F] {u v : ι → F} :
    Covers u v ↔ Function.support u ⊆ Function.support v := by rfl

/-- Every scalar multiple `a • v` is covered by `v`. -/
theorem smul_covers {F ι : Type*} [Ring F] (a : F) (v : ι → F) : Covers (a • v) v := by
  rw [covers_iff]
  exact fun i hi hvi ↦ hi (by simp [hvi])

/-- A codeword `c ∈ C` is *minimal* in `C` if every codeword `b ∈ C` covered by `c` is a scalar
multiple of `c`. -/
def IsMinimalCodeword {F ι : Type*} [Field F] (C : LinearCode F ι) (c : ι → F) : Prop :=
  ∀ b ∈ C, Function.support b ⊆ Function.support c → ∃ a : F, b = a • c

/-- Definitional expansion of `IsMinimalCodeword`. -/
theorem isMinimalCodeword_def {F ι : Type*} [Field F] (C : LinearCode F ι) (c : ι → F) :
    IsMinimalCodeword C c =
      ∀ b ∈ C, Function.support b ⊆ Function.support c → ∃ a : F, b = a • c := by rfl

/-- Unfolding characterization of `IsMinimalCodeword`. -/
@[simp, grind =]
theorem isMinimalCodeword_iff {F ι : Type*} [Field F] {C : LinearCode F ι} {c : ι → F} :
    IsMinimalCodeword C c ↔
      ∀ b ∈ C, Function.support b ⊆ Function.support c → ∃ a : F, b = a • c := by rfl

/-- On nonzero codewords `c ∈ C`, `IsMinimalCodeword C c` coincides with the canonical upstream
predicate `TauCeti.IsMinimalCodeword C c`. -/
theorem isMinimalCodeword_iff_tauCeti {F ι : Type*} [Fintype ι] [Field F] [DecidableEq F]
    {C : LinearCode F ι} {c : ι → F} (hc : c ∈ C) (hc0 : c ≠ 0) :
    IsMinimalCodeword C c ↔ TauCeti.IsMinimalCodeword C c := by
  rw [isMinimalCodeword_iff, PaperLib.InformationTheory.Cryptography.isMinimalCodeword_def]
  constructor
  · intro hmin
    refine ⟨hc, hc0, fun y hyC hy0 hcov ↦ ?_⟩
    rw [PaperLib.InformationTheory.Cryptography.strictlyCoversWord_iff,
      Finset.ssubset_iff_subset_ne] at hcov
    have hsupp : Function.support y ⊆ Function.support c := fun i hi ↦ by
      simpa using hcov.1 (by simpa using hi)
    obtain ⟨a, rfl⟩ := hmin y hyC hsupp
    have ha : a ≠ 0 := fun h ↦ hy0 (by simp [h])
    refine hcov.2 (Finset.ext fun i ↦ ?_)
    simp [ha]
  · rintro ⟨_, _, hmin⟩ b hbC hsupp
    by_cases hb0 : b = 0
    · exact ⟨0, by simp [hb0]⟩
    · obtain ⟨i₀, hi₀⟩ := Function.support_nonempty_iff.mpr hb0
      have hci₀ : c i₀ ≠ 0 := hsupp hi₀
      let a : F := b i₀ * (c i₀)⁻¹
      refine ⟨a, sub_eq_zero.mp ?_⟩
      by_contra hzne
      refine hmin (b - a • c) (C.sub_mem hbC (C.smul_mem a hc)) hzne ?_
      rw [PaperLib.InformationTheory.Cryptography.strictlyCoversWord_iff, Finset.ssubset_def]
      refine ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
      · have hjne : (b - a • c) j ≠ 0 := by simpa using hj
        by_contra hcj_mem
        have hcj : c j = 0 := by simpa using hcj_mem
        have hbj : b j = 0 := Function.notMem_support.mp fun h ↦ (hsupp h) hcj
        simp [hbj, hcj] at hjne
      · have hi₀_ne : (b - a • c) i₀ ≠ 0 := by
          simpa using hsub (by simpa using hci₀)
        simp [a, inv_mul_cancel_right₀ hci₀] at hi₀_ne

/-- A linear code `C` is *minimal* if every codeword in `C` is minimal in `C`. -/
def IsMinimalLinearCode {F ι : Type*} [Field F] (C : LinearCode F ι) : Prop :=
  ∀ c ∈ C, IsMinimalCodeword C c

/-- Definitional expansion of `IsMinimalLinearCode`. -/
theorem isMinimalLinearCode_def {F ι : Type*} [Field F] (C : LinearCode F ι) :
    IsMinimalLinearCode C = ∀ c ∈ C, IsMinimalCodeword C c := by rfl

/-- Unfolding characterization of `IsMinimalLinearCode`. -/
@[simp, grind =]
theorem isMinimalLinearCode_iff {F ι : Type*} [Field F] {C : LinearCode F ι} :
    IsMinimalLinearCode C ↔ ∀ c ∈ C, IsMinimalCodeword C c := by rfl

private lemma coordSupport_span_singleton {F ι : Type*} [Field F] (v : ι → F) :
    (Submodule.span F {v}).coordSupport = Function.support v := by
  simp [Submodule.coordSupport_span]

private lemma span_singleton_eq_of_finrank_one {F ι : Type*} [Field F]
    {X : Submodule F (ι → F)} (hX : Module.finrank F X = 1) :
    ∃ v ∈ X, v ≠ 0 ∧ X = Submodule.span F {v} := by
  obtain ⟨v, hvne, hvspan⟩ := finrank_eq_one_iff'.mp hX
  have hv0 : (v : ι → F) ≠ 0 := fun h ↦ hvne (Subtype.ext h)
  refine ⟨v, v.2, hv0, le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2))⟩
  intro x hx
  obtain ⟨a, ha⟩ := hvspan ⟨x, hx⟩
  have hxeq : x = a • (v : ι → F) := (congrArg Subtype.val ha).symm
  rw [hxeq]
  exact Submodule.smul_mem _ a (Submodule.subset_span rfl)

/-- A linear code `C` is minimal in the codeword-covering sense if and only if it is $1$-minimal
in the sense of `TauCeti.LinearCode.IsMinimalCode C 1`. -/
theorem isMinimalLinearCode_iff_tauCeti {F ι : Type*} [Field F] (C : LinearCode F ι) :
    IsMinimalLinearCode C ↔ C.IsMinimalCode 1 := by
  rw [isMinimalLinearCode_iff, TauCeti.LinearCode.isMinimalCode_iff]
  constructor
  · intro hmin X Y hXC hYC hX hY hsupp
    obtain ⟨b, hbX, hb0, rfl⟩ := span_singleton_eq_of_finrank_one hX
    obtain ⟨c, hcY, _, rfl⟩ := span_singleton_eq_of_finrank_one hY
    rw [coordSupport_span_singleton, coordSupport_span_singleton] at hsupp
    obtain ⟨a, rfl⟩ := hmin c (hYC hcY) b (hXC hbX) hsupp
    have ha : a ≠ 0 := fun h ↦ hb0 (by simp [h])
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha) c
  · intro hmin c hcC b hbC hsupp
    by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    · have hc : c ≠ 0 := fun hc0 ↦
        hb (Function.support_eq_empty_iff.mp (Set.eq_empty_of_subset (by simpa [hc0] using hsupp)
          rfl))
      have hXC : Submodule.span F {b} ≤ C :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hbC)
      have hYC : Submodule.span F {c} ≤ C :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hcC)
      have hXY : Submodule.span F {b} = Submodule.span F {c} :=
        hmin hXC hYC (finrank_span_singleton hb) (finrank_span_singleton hc)
          (by simpa [coordSupport_span_singleton] using hsupp)
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hXY ▸ Submodule.subset_span rfl)
      exact ⟨a, rfl⟩

end MinimalCodewords

/-! ### 2. Codes from defining families and orthogonal sections -/

section DefiningCodes

variable {F κ : Type*} [Field F] [Fintype κ]

/-- Encoding linear map `(κ → F) →ₗ[F] (ι → F)` attached to an indexed family
`d : ι → (κ → F)`, sending `x` to `i ↦ x ⬝ᵥ d i`. -/
def codewordLin {ι : Type*} (d : ι → (κ → F)) : (κ → F) →ₗ[F] (ι → F) where
  toFun x i := x ⬝ᵥ d i
  map_add' x y := by ext i; exact add_dotProduct x y (d i)
  map_smul' a x := by ext i; exact smul_dotProduct a x (d i)

/-- Coordinate evaluation of `codewordLin d x`. -/
@[simp]
theorem codewordLin_apply {ι : Type*} (d : ι → (κ → F)) (x : κ → F) (i : ι) :
    codewordLin d x i = x ⬝ᵥ d i := by rfl

/-- Codeword `c(x; d) = (x ⬝ᵥ d i)_i` associated with `x : κ → F`. -/
def codeword {ι : Type*} (d : ι → (κ → F)) (x : κ → F) : ι → F := codewordLin d x

/-- Definitional expansion of `codeword`. -/
theorem codeword_def {ι : Type*} (d : ι → (κ → F)) (x : κ → F) :
    codeword d x = fun i ↦ x ⬝ᵥ d i := by rfl

/-- Coordinate evaluation of `codeword d x`. -/
@[simp, grind =]
theorem codeword_apply {ι : Type*} (d : ι → (κ → F)) (x : κ → F) (i : ι) :
    codeword d x i = x ⬝ᵥ d i := by rfl

/-- Encoding `0` produces the zero codeword. -/
@[simp]
theorem codeword_zero {ι : Type*} (d : ι → (κ → F)) :
    codeword d 0 = 0 := by exact (codewordLin d).map_zero

/-- Encoding preserves addition. -/
@[simp]
theorem codeword_add {ι : Type*} (d : ι → (κ → F)) (x y : κ → F) :
    codeword d (x + y) = codeword d x + codeword d y := by exact (codewordLin d).map_add x y

/-- Encoding commutes with scalar multiplication. -/
@[simp]
theorem codeword_smul {ι : Type*} (d : ι → (κ → F)) (a : F) (x : κ → F) :
    codeword d (a • x) = a • codeword d x := by exact (codewordLin d).map_smul a x

/-- Linear code $\mathcal{C}(D) = \{\mathbf{c}(\mathbf{x}) \mid \mathbf{x} \in F^\kappa\}$
generated by a defining family `d : ι → (κ → F)`. -/
def definingCode {ι : Type*} (d : ι → (κ → F)) : LinearCode F ι :=
  LinearMap.range (codewordLin d)

/-- Definitional expansion of `definingCode`. -/
theorem definingCode_def {ι : Type*} (d : ι → (κ → F)) :
    definingCode d = LinearMap.range (codewordLin d) := by rfl

/-- Membership characterization for `definingCode d`. -/
@[simp, grind =]
theorem mem_definingCode_iff {ι : Type*} {d : ι → (κ → F)} {c : ι → F} :
    c ∈ definingCode d ↔ ∃ x : κ → F, codeword d x = c := by exact LinearMap.mem_range

/-- Every `codeword d x` belongs to `definingCode d`. -/
theorem codeword_mem_definingCode {ι : Type*} (d : ι → (κ → F)) (x : κ → F) :
    codeword d x ∈ definingCode d := by exact ⟨x, rfl⟩

/-- Linear code $\mathcal{C}(D)$ associated with a defining subset `D : Set (κ → F)`. -/
def setDefiningCode (D : Set (κ → F)) : LinearCode F D :=
  definingCode (Subtype.val : D → (κ → F))

/-- Definitional expansion of `setDefiningCode`. -/
theorem setDefiningCode_def (D : Set (κ → F)) :
    setDefiningCode D = definingCode (Subtype.val : D → (κ → F)) := by rfl

/-- Membership characterization for `setDefiningCode D`. -/
@[simp, grind =]
theorem mem_setDefiningCode_iff {D : Set (κ → F)} {c : D → F} :
    c ∈ setDefiningCode D ↔ ∃ x : κ → F, codeword (Subtype.val : D → (κ → F)) x = c := by
  exact LinearMap.mem_range

/-- Every `codeword Subtype.val x` belongs to `setDefiningCode D`. -/
theorem codeword_mem_setDefiningCode (D : Set (κ → F)) (x : κ → F) :
    codeword (Subtype.val : D → (κ → F)) x ∈ setDefiningCode D := by exact ⟨x, rfl⟩

/-- Linear code $\mathcal{C}(D)$ associated with a defining multiset `D : Multiset (κ → F)`,
indexed over `Fin D.card` via `D.toList`. -/
noncomputable def multisetDefiningCode (D : Multiset (κ → F)) : LinearCode F (Fin D.card) :=
  definingCode fun i : Fin D.card ↦ D.toList[i]

/-- Definitional expansion of `multisetDefiningCode`. -/
theorem multisetDefiningCode_def (D : Multiset (κ → F)) :
    multisetDefiningCode D = definingCode fun i : Fin D.card ↦ D.toList[i] := by rfl

/-- Matrix presentation of `definingCode d`: `definingCode d` equals `G.generatedBy` where the
columns of `G` are `d i`. -/
theorem definingCode_eq_generatedBy {ι : Type*} (d : ι → (κ → F)) :
    definingCode d = (Matrix.of fun j i ↦ d i j).generatedBy := by
  ext c
  rw [mem_definingCode_iff, Matrix.mem_generatedBy_iff]
  refine exists_congr fun x ↦ ?_
  have hx : codeword d x = x ᵥ* Matrix.of fun j i ↦ d i j := by
    ext i; simp [Matrix.vecMul, dotProduct]
  rw [hx]

/-- Minimality of `definingCode d` depends only on `Set.range d`. -/
theorem isMinimalLinearCode_definingCode_iff_setDefiningCode {ι : Type*} (d : ι → (κ → F)) :
    IsMinimalLinearCode (definingCode d) ↔ IsMinimalLinearCode (setDefiningCode (Set.range d)) := by
  simp only [isMinimalLinearCode_iff, isMinimalCodeword_iff, mem_definingCode_iff,
    mem_setDefiningCode_iff, forall_exists_index, forall_apply_eq_imp_iff]
  have hsupp : ∀ x y : κ → F,
      Function.support (codeword d x) ⊆ Function.support (codeword d y) ↔
        Function.support (codeword (Subtype.val : Set.range d → (κ → F)) x) ⊆
          Function.support (codeword (Subtype.val : Set.range d → (κ → F)) y) := fun x y ↦ by
    simp only [Set.subset_def, Function.mem_support, codeword_apply, Subtype.forall,
      Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
  have hsmul : ∀ (x y : κ → F) (a : F),
      codeword d x = a • codeword d y ↔
        codeword (Subtype.val : Set.range d → (κ → F)) x =
          a • codeword (Subtype.val : Set.range d → (κ → F)) y := fun x y a ↦
    ⟨fun h ↦ funext fun ⟨_, i, rfl⟩ ↦ congrFun h i,
      fun h ↦ funext fun i ↦ congrFun h ⟨d i, i, rfl⟩⟩
  refine forall_congr' fun y ↦ forall_congr' fun x ↦ ?_
  rw [hsupp x y]
  exact imp_congr_right fun _ ↦ exists_congr fun a ↦ hsmul x y a

/-- Minimality of `multisetDefiningCode D` coincides with minimality of `setDefiningCode` on the
underlying set `{x | x ∈ D}`. -/
theorem isMinimalLinearCode_multisetDefiningCode_iff (D : Multiset (κ → F)) :
    IsMinimalLinearCode (multisetDefiningCode D) ↔
      IsMinimalLinearCode (setDefiningCode {x | x ∈ D}) := by
  have hrange : Set.range (fun i : Fin D.card ↦ D.toList[i]) = {x | x ∈ D} := by
    ext x
    simp only [Set.mem_range, Fin.exists_iff, Set.mem_ofPred_eq, ← Multiset.mem_toList,
      List.mem_iff_getElem, Multiset.length_toList]
    rfl
  rw [multisetDefiningCode_def, isMinimalLinearCode_definingCode_iff_setDefiningCode, hrange]

/-- The orthogonal hyperplane $H(\mathbf{y}) = \mathbf{y}^\perp = \{\mathbf{x} \mid
\mathbf{x} \cdot \mathbf{y} = 0\}$. -/
def orthHyperplane (y : κ → F) : Submodule F (κ → F) where
  carrier := {x | x ⬝ᵥ y = 0}
  zero_mem' := zero_dotProduct y
  add_mem' {u v} hu hv := by change (u + v) ⬝ᵥ y = 0; rw [add_dotProduct, hu, hv, add_zero]
  smul_mem' a u hu := by change (a • u) ⬝ᵥ y = 0; rw [smul_dotProduct, hu, smul_zero]

/-- Membership characterization for `orthHyperplane y`. -/
@[simp, grind =]
theorem mem_orthHyperplane_iff {y x : κ → F} :
    x ∈ orthHyperplane y ↔ x ⬝ᵥ y = 0 := by rfl

private lemma single_one_dotProduct [DecidableEq κ] (j : κ) (y : κ → F) :
    Pi.single j (1 : F) ⬝ᵥ y = y j := by
  simp [dotProduct, Pi.single_apply]

/-- For any nonzero vector `y : κ → F`, `orthHyperplane y` has dimension `Fintype.card κ - 1`. -/
theorem finrank_orthHyperplane {y : κ → F} (hy : y ≠ 0) :
    Module.finrank F (orthHyperplane y) = Fintype.card κ - 1 := by
  classical
  let φ : (κ → F) →ₗ[F] F :=
    { toFun := fun x ↦ x ⬝ᵥ y
      map_add' := fun u v ↦ add_dotProduct u v y
      map_smul' := fun a u ↦ smul_dotProduct a u y }
  have hker : orthHyperplane y = LinearMap.ker φ := rfl
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨j⟩
  have hsurj : Function.Surjective φ := fun a ↦
    ⟨(a * (y j)⁻¹) • Pi.single j (1 : F), by
      change ((a * (y j)⁻¹) • Pi.single j (1 : F)) ⬝ᵥ y = a
      rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hj,
        mul_one]⟩
  have hrank := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, ← hker] at hrank
  omega

/-- The intersection $H(\mathbf{y}, D) = D \cap H(\mathbf{y})$ of a defining set `D` with the
orthogonal hyperplane of `y`. -/
def orthSection (y : κ → F) (D : Set (κ → F)) : Set (κ → F) :=
  D ∩ (orthHyperplane y : Set (κ → F))

/-- Definitional expansion of `orthSection`. -/
theorem orthSection_def (y : κ → F) (D : Set (κ → F)) :
    orthSection y D = D ∩ (orthHyperplane y : Set (κ → F)) := by rfl

/-- Membership characterization for `orthSection y D`. -/
@[simp, grind =]
theorem mem_orthSection_iff {y : κ → F} {D : Set (κ → F)} {x : κ → F} :
    x ∈ orthSection y D ↔ x ∈ D ∧ x ⬝ᵥ y = 0 := by rfl

/-- The linear span $V(\mathbf{y}, D) = \mathrm{Span}_F(H(\mathbf{y}, D))$. -/
def orthSectionSpan (y : κ → F) (D : Set (κ → F)) : Submodule F (κ → F) :=
  Submodule.span F (orthSection y D)

/-- Definitional expansion of `orthSectionSpan`. -/
theorem orthSectionSpan_def (y : κ → F) (D : Set (κ → F)) :
    orthSectionSpan y D = Submodule.span F (orthSection y D) := by rfl

/-- $H(\mathbf{y}, D)$ is contained in its linear span $V(\mathbf{y}, D)$. -/
theorem orthSection_subset_orthSectionSpan (y : κ → F) (D : Set (κ → F)) :
    orthSection y D ⊆ (orthSectionSpan y D : Set (κ → F)) := by exact Submodule.subset_span

/-- $V(\mathbf{y}, D)$ is contained in the orthogonal hyperplane $H(\mathbf{y})$. -/
theorem orthSectionSpan_le_orthHyperplane (y : κ → F) (D : Set (κ → F)) :
    orthSectionSpan y D ≤ orthHyperplane y := by exact Submodule.span_le.mpr Set.inter_subset_right

/-- Support-inclusion form of codeword covering: `Function.support (codeword d x)` is contained in
`Function.support (codeword d y)` if and only if $H(\mathbf{y}, D) \subseteq H(\mathbf{x}, D)$. -/
theorem codeword_support_subset_iff {ι : Type*} (d : ι → (κ → F)) (x y : κ → F) :
    Function.support (codeword d x) ⊆ Function.support (codeword d y) ↔
      orthSection y (Set.range d) ⊆ orthSection x (Set.range d) := by
  simp only [Set.subset_def, Function.mem_support, codeword_apply, mem_orthSection_iff]
  constructor
  · rintro h _ ⟨⟨i, rfl⟩, hiy⟩
    refine ⟨⟨i, rfl⟩, ?_⟩
    rw [dotProduct_comm] at hiy ⊢
    exact not_not.mp fun hix ↦ h i hix hiy
  · intro h i hix hiy
    rw [dotProduct_comm] at hix hiy
    exact hix (h (d i) ⟨⟨i, rfl⟩, hiy⟩).2

/-- Codeword covering characterization: $\mathbf{c}(\mathbf{x}) \preceq \mathbf{c}(\mathbf{y})$ in
$\mathcal{C}(D)$ if and only if $H(\mathbf{y}, D) \subseteq H(\mathbf{x}, D)$. -/
theorem codeword_covers_iff {ι : Type*} (d : ι → (κ → F)) (x y : κ → F) :
    Covers (codeword d x) (codeword d y) ↔
      orthSection y (Set.range d) ⊆ orthSection x (Set.range d) := by
  rw [covers_iff, codeword_support_subset_iff]

/-- Set-indexed support-inclusion specialization of `codeword_support_subset_iff`. -/
theorem setCodeword_support_subset_iff (D : Set (κ → F)) (x y : κ → F) :
    Function.support (codeword (Subtype.val : D → (κ → F)) x) ⊆
        Function.support (codeword (Subtype.val : D → (κ → F)) y) ↔
      orthSection y D ⊆ orthSection x D := by
  simpa [Subtype.range_val] using codeword_support_subset_iff (Subtype.val : D → (κ → F)) x y

/-- Set-indexed codeword covering characterization: `Covers` on `setDefiningCode D` coincides with
reverse inclusion of orthogonal sections `orthSection y D ⊆ orthSection x D`. -/
theorem setCodeword_covers_iff (D : Set (κ → F)) (x y : κ → F) :
    Covers (codeword (Subtype.val : D → (κ → F)) x)
        (codeword (Subtype.val : D → (κ → F)) y) ↔
      orthSection y D ⊆ orthSection x D := by
  rw [covers_iff, setCodeword_support_subset_iff]

end DefiningCodes

/-! ### 3. Geometric minimality criterion and full-rank repair -/

section GeometricCriterion

variable {F κ : Type*} [Field F] [Fintype κ]

/-- For any nonzero `y : κ → F` and any `D : Set (κ → F)`, $\dim V(\mathbf{y}, D) = k - 1$ holds
if and only if $V(\mathbf{y}, D) = H(\mathbf{y})$. -/
theorem finrank_orthSectionSpan_eq_iff_eq_orthHyperplane {y : κ → F} (hy : y ≠ 0)
    (D : Set (κ → F)) :
    Module.finrank F (orthSectionSpan y D) = Fintype.card κ - 1 ↔
      orthSectionSpan y D = orthHyperplane y := by
  rw [← finrank_orthHyperplane hy]
  exact ⟨Submodule.eq_of_le_of_finrank_eq (orthSectionSpan_le_orthHyperplane y D),
    fun heq ↦ by rw [heq]⟩

/-- If `y ≠ 0` and `H(y) ≤ H(x)`, then `x` is a scalar multiple of `y`. -/
theorem exists_smul_of_orthHyperplane_le {x y : κ → F} (hy : y ≠ 0)
    (hle : orthHyperplane y ≤ orthHyperplane x) : ∃ a : F, x = a • y := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
  refine ⟨x j * (y j)⁻¹, funext fun i ↦ ?_⟩
  have hv : Pi.single i (1 : F) - (y i * (y j)⁻¹) • Pi.single j (1 : F) ∈ orthHyperplane y := by
    rw [mem_orthHyperplane_iff, sub_dotProduct, smul_dotProduct, single_one_dotProduct,
      single_one_dotProduct]
    simp [mul_assoc, inv_mul_cancel₀ hj]
  have hvx := mem_orthHyperplane_iff.mp (hle hv)
  rw [sub_dotProduct, smul_dotProduct, single_one_dotProduct, single_one_dotProduct] at hvx
  rw [Pi.smul_apply, smul_eq_mul, sub_eq_zero.mp hvx]
  ring

/-- Unconditional sufficient condition for codeword minimality: if
$V(\mathbf{y}, D) = H(\mathbf{y})$, then $\mathbf{c}(\mathbf{y})$ is minimal in
$\mathcal{C}(D)$. -/
theorem isMinimalCodeword_of_orthSectionSpan_eq {ι : Type*} (d : ι → (κ → F)) {y : κ → F}
    (hspan : orthSectionSpan y (Set.range d) = orthHyperplane y) :
    IsMinimalCodeword (definingCode d) (codeword d y) := by
  by_cases hy : y = 0
  · subst hy
    intro b _ hsupp
    have hempty : Function.support b = ∅ := Set.eq_empty_of_subset (by simpa using hsupp) rfl
    exact ⟨0, by simp [Function.support_eq_empty_iff.mp hempty]⟩
  · rintro b ⟨x, rfl⟩ hsupp
    have hsec := (codeword_support_subset_iff d x y).mp hsupp
    have hle : orthHyperplane y ≤ orthHyperplane x := by
      rw [← hspan, orthSectionSpan_def]
      exact Submodule.span_le.mpr (hsec.trans Set.inter_subset_right)
    obtain ⟨a, rfl⟩ := exists_smul_of_orthHyperplane_le hy hle
    exact ⟨a, codeword_smul d a y⟩

/-- Unconditional dimension criterion for codeword minimality: if $\mathbf{y} \neq \mathbf{0}$ and
$\dim V(\mathbf{y}, D) = k - 1$, then $\mathbf{c}(\mathbf{y})$ is minimal in $\mathcal{C}(D)$. -/
theorem isMinimalCodeword_of_finrank_orthSectionSpan {ι : Type*} (d : ι → (κ → F))
    {y : κ → F} (hy : y ≠ 0)
    (hdim : Module.finrank F (orthSectionSpan y (Set.range d)) = Fintype.card κ - 1) :
    IsMinimalCodeword (definingCode d) (codeword d y) :=
  isMinimalCodeword_of_orthSectionSpan_eq d
    ((finrank_orthSectionSpan_eq_iff_eq_orthHyperplane hy (Set.range d)).mp hdim)

private lemma eq_zero_of_forall_dotProduct_eq_zero {ι : Type*} {d : ι → (κ → F)}
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ)
    {u : κ → F} (hu : ∀ i, u ⬝ᵥ d i = 0) : u = 0 := by
  classical
  have htop : Submodule.span F (Set.range d) = ⊤ :=
    Submodule.eq_top_of_finrank_eq
      (hrank.trans (Module.finrank_fintype_fun_eq_card (R := F) (η := κ)).symm)
  have hle : (⊤ : Submodule F (κ → F)) ≤ orthHyperplane u := by
    rw [← htop, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change d i ∈ orthHyperplane u
    rw [mem_orthHyperplane_iff, dotProduct_comm]
    exact hu i
  ext j
  have hj := hle (Submodule.mem_top : Pi.single j (1 : F) ∈ ⊤)
  rwa [mem_orthHyperplane_iff, single_one_dotProduct] at hj

private lemma codewordLin_injective_of_rank_eq {ι : Type*} {d : ι → (κ → F)}
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ) :
    Function.Injective (codewordLin d) :=
  injective_iff_map_eq_zero _ |>.mpr fun _ hu ↦
    eq_zero_of_forall_dotProduct_eq_zero hrank fun i ↦ congrFun hu i

/-- Full-rank geometric characterization of minimal codewords: when $\mathrm{rank}(D) = k$ and
$\mathbf{y} \neq \mathbf{0}$, the following three conditions are equivalent:
1. $\mathbf{c}(\mathbf{y})$ is a minimal codeword in $\mathcal{C}(D)$;
2. $\dim V(\mathbf{y}, D) = k - 1$;
3. $V(\mathbf{y}, D) = H(\mathbf{y})$. -/
theorem tfae_isMinimalCodeword_of_rank_eq {ι : Type*} (d : ι → (κ → F))
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ)
    {y : κ → F} (hy : y ≠ 0) :
    List.TFAE
      [IsMinimalCodeword (definingCode d) (codeword d y),
       Module.finrank F (orthSectionSpan y (Set.range d)) = Fintype.card κ - 1,
       orthSectionSpan y (Set.range d) = orthHyperplane y] := by
  tfae_have 2 ↔ 3 := finrank_orthSectionSpan_eq_iff_eq_orthHyperplane hy (Set.range d)
  tfae_have 3 → 1 := isMinimalCodeword_of_orthSectionSpan_eq d
  tfae_have 1 → 3 := by
    classical
    intro hmin
    set V := orthSectionSpan y (Set.range d)
    have hVH : V ≤ orthHyperplane y := orthSectionSpan_le_orthHyperplane y (Set.range d)
    by_contra hne
    have hdimV : Module.finrank F V < Fintype.card κ - 1 := by
      have h := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hVH hne)
      rwa [finrank_orthHyperplane hy] at h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have hpos : 0 < Fintype.card κ := Fintype.card_pos_iff.mpr ⟨j⟩
    let z : κ → F := (y j)⁻¹ • Pi.single j (1 : F)
    have hzy : z ⬝ᵥ y = 1 := by
      rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, inv_mul_cancel₀ hj]
    have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, zero_dotProduct] at hzy; exact zero_ne_one hzy
    let U : Submodule F (κ → F) := V ⊔ Submodule.span F {z}
    have hdimU : Module.finrank F U < Fintype.card κ := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span F {z})
      rw [finrank_span_singleton hz0] at hsup
      dsimp only [U]
      omega
    have hUne : U ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hdimU
      exact Nat.lt_irrefl _ hdimU
    have hdual_ne : U.euclideanDual ≠ ⊥ := fun hbot ↦ hUne (by
      rw [← Submodule.euclideanDual_euclideanDual U, hbot, Submodule.euclideanDual_bot_eq_top])
    obtain ⟨x, hxdual, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdual_ne
    have hsec : orthSection y (Set.range d) ⊆ orthSection x (Set.range d) := fun v ⟨hvD, hvy⟩ ↦
      ⟨hvD, Submodule.mem_euclideanDual.mp hxdual v
        (Submodule.mem_sup_left (orthSection_subset_orthSectionSpan y (Set.range d) ⟨hvD, hvy⟩))⟩
    obtain ⟨a, ha⟩ := hmin (codeword d x) (codeword_mem_definingCode d x)
      ((codeword_support_subset_iff d x y).mpr hsec)
    have hxeq : x = a • y := codewordLin_injective_of_rank_eq hrank (by rw [map_smul]; exact ha)
    have hzx : z ⬝ᵥ x = 0 :=
      Submodule.mem_euclideanDual.mp hxdual z (Submodule.mem_sup_right (Submodule.subset_span rfl))
    rw [hxeq, dotProduct_smul, hzy, smul_eq_mul, mul_one] at hzx
    exact hx0 (by rw [hxeq, hzx, zero_smul])
  tfae_finish

/-- Equivalence between codeword minimality and $\dim V(\mathbf{y}, D) = k - 1$ when
$\mathrm{rank}(D) = k$ and $\mathbf{y} \neq \mathbf{0}$. -/
theorem isMinimalCodeword_iff_finrank_orthSectionSpan_of_rank_eq {ι : Type*}
    (d : ι → (κ → F))
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ)
    {y : κ → F} (hy : y ≠ 0) :
    IsMinimalCodeword (definingCode d) (codeword d y) ↔
      Module.finrank F (orthSectionSpan y (Set.range d)) = Fintype.card κ - 1 :=
  (tfae_isMinimalCodeword_of_rank_eq d hrank hy).out 1 2

/-- Equivalence between codeword minimality and $V(\mathbf{y}, D) = H(\mathbf{y})$ when
$\mathrm{rank}(D) = k$ and $\mathbf{y} \neq \mathbf{0}$. -/
theorem isMinimalCodeword_iff_orthSectionSpan_eq_of_rank_eq {ι : Type*}
    (d : ι → (κ → F))
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ)
    {y : κ → F} (hy : y ≠ 0) :
    IsMinimalCodeword (definingCode d) (codeword d y) ↔
      orthSectionSpan y (Set.range d) = orthHyperplane y :=
  (tfae_isMinimalCodeword_of_rank_eq d hrank hy).out 1 3

private lemma zmod2_fin3_simplex_support :
    ∀ b c : Fin 3 → ZMod 2,
      ((b ⬝ᵥ ![1, 0, 0] ≠ 0 → c ⬝ᵥ ![1, 0, 0] ≠ 0) ∧
       (b ⬝ᵥ ![0, 1, 0] ≠ 0 → c ⬝ᵥ ![0, 1, 0] ≠ 0) ∧
       (b ⬝ᵥ ![1, 1, 0] ≠ 0 → c ⬝ᵥ ![1, 1, 0] ≠ 0)) →
      (b ⬝ᵥ ![1, 0, 0] = 0 ∧ b ⬝ᵥ ![0, 1, 0] = 0 ∧ b ⬝ᵥ ![1, 1, 0] = 0) ∨
      (b ⬝ᵥ ![1, 0, 0] = c ⬝ᵥ ![1, 0, 0] ∧ b ⬝ᵥ ![0, 1, 0] = c ⬝ᵥ ![0, 1, 0] ∧
       b ⬝ᵥ ![1, 1, 0] = c ⬝ᵥ ![1, 1, 0]) := by decide

/-- Counterexample showing that the full-rank hypothesis $\mathrm{rank}(D) = k$ is essential for
minimality of $\mathbf{c}(\mathbf{y})$ to imply $\dim V(\mathbf{y}, D) = k - 1$ or
$V(\mathbf{y}, D) = H(\mathbf{y})$: over `ZMod 2` in dimension `3`, the defining set
`D = {![1, 0, 0], ![0, 1, 0], ![1, 1, 0]}` of cardinality `3` generates a minimal linear code, yet
for `y = ![1, 0, 1] ≠ 0` one has $\dim V(\mathbf{y}, D) = 1 \neq 2$ and
$V(\mathbf{y}, D) \neq H(\mathbf{y})$. -/
theorem exists_rank_deficient_minimal_code_not_hyperplane :
    ∃ (D : Finset (Fin 3 → ZMod 2)) (y : Fin 3 → ZMod 2),
      D.card = 3 ∧ y ≠ 0 ∧
      IsMinimalLinearCode (setDefiningCode (D : Set (Fin 3 → ZMod 2))) ∧
      IsMinimalCodeword (setDefiningCode (D : Set (Fin 3 → ZMod 2)))
        (codeword (Subtype.val : ↥(D : Set (Fin 3 → ZMod 2)) → (Fin 3 → ZMod 2)) y) ∧
      Module.finrank (ZMod 2) (orthSectionSpan y (D : Set (Fin 3 → ZMod 2))) ≠
        Fintype.card (Fin 3) - 1 ∧
      orthSectionSpan y (D : Set (Fin 3 → ZMod 2)) ≠ orthHyperplane y := by
  let d1 : Fin 3 → ZMod 2 := ![0, 1, 0]
  let D : Finset (Fin 3 → ZMod 2) := {![1, 0, 0], d1, ![1, 1, 0]}
  let y : Fin 3 → ZMod 2 := ![1, 0, 1]
  have hcard : D.card = 3 := by decide
  have hy0 : y ≠ 0 := fun h ↦ by simpa [y] using congrFun h 0
  have hcode_min : IsMinimalLinearCode (setDefiningCode (D : Set (Fin 3 → ZMod 2))) := by
    rintro _ ⟨c, rfl⟩ _ ⟨b, rfl⟩ hsupp
    have hcov := zmod2_fin3_simplex_support b c
      ⟨@hsupp ⟨![1, 0, 0], by simp [D]⟩, @hsupp ⟨d1, by simp [D]⟩,
       @hsupp ⟨![1, 1, 0], by simp [D]⟩⟩
    rcases hcov with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · refine ⟨0, funext fun ⟨v, hv⟩ ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, D] at hv
      simp only [Pi.smul_apply, codewordLin_apply, zero_smul]
      rcases hv with rfl | rfl | rfl <;> assumption
    · refine ⟨1, funext fun ⟨v, hv⟩ ↦ ?_⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, D] at hv
      simp only [Pi.smul_apply, codewordLin_apply, one_smul]
      rcases hv with rfl | rfl | rfl <;> assumption
  have hcw_min := hcode_min _ (codeword_mem_setDefiningCode (D : Set (Fin 3 → ZMod 2)) y)
  have hsec_eq : orthSection y (D : Set (Fin 3 → ZMod 2)) = {d1} := by
    ext v
    simp only [mem_orthSection_iff, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_singleton_iff, D]
    constructor
    · rintro ⟨rfl | rfl | rfl, hdot⟩
      · simp [y, dotProduct, Fin.sum_univ_three] at hdot
      · rfl
      · simp [y, dotProduct, Fin.sum_univ_three] at hdot
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), by simp [d1, y, dotProduct, Fin.sum_univ_three]⟩
  have hd10 : d1 ≠ 0 := fun h ↦ by simpa [d1] using congrFun h 1
  have hdim_ne : Module.finrank (ZMod 2) (orthSectionSpan y (D : Set (Fin 3 → ZMod 2))) ≠
      Fintype.card (Fin 3) - 1 := by
    rw [orthSectionSpan_def, hsec_eq, finrank_span_singleton hd10]
    decide
  have hspan_ne : orthSectionSpan y (D : Set (Fin 3 → ZMod 2)) ≠ orthHyperplane y := fun h ↦
    hdim_ne ((finrank_orthSectionSpan_eq_iff_eq_orthHyperplane hy0 _).mpr h)
  exact ⟨D, y, hcard, hy0, hcode_min, hcw_min, hdim_ne, hspan_ne⟩

end GeometricCriterion

/-! ### 4. Monotonicity of minimality under defining-set enlargement -/

section Monotonicity

variable {F κ : Type*} [Field F] [Fintype κ]

private lemma linearIndependent_row_of_span_range_eq_top {ι : Type*} (d : ι → (κ → F))
    (hrank : Module.finrank F (Submodule.span F (Set.range d)) = Fintype.card κ) :
    LinearIndependent F (Matrix.of fun j i ↦ d i j).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h0 : c = 0 := eq_zero_of_forall_dotProduct_eq_zero hrank fun i ↦ by
    simpa [dotProduct, mul_comm] using congrFun hc i
  exact fun j ↦ congrFun h0 j

/-- Monotonicity of minimal linear codes under defining-family enlargement: if
`Set.range m ⊆ Set.range n` and both defining families span the full ambient space
(`rank(m) = rank(n) = card κ`), then minimality of `definingCode m` implies minimality of
`definingCode n`. -/
theorem isMinimalLinearCode_mono_of_rank_eq {ι₁ ι₂ : Type*}
    {m : ι₁ → (κ → F)} {n : ι₂ → (κ → F)}
    (hsub : Set.range m ⊆ Set.range n)
    (hrankM : Module.finrank F (Submodule.span F (Set.range m)) = Fintype.card κ)
    (hrankN : Module.finrank F (Submodule.span F (Set.range n)) = Fintype.card κ)
    (hmin : IsMinimalLinearCode (definingCode m)) :
    IsMinimalLinearCode (definingCode n) := by
  let Gm : Matrix κ ι₁ F := Matrix.of fun j i ↦ m i j
  let Gn : Matrix κ ι₂ F := Matrix.of fun j i ↦ n i j
  have hrowM : LinearIndependent F Gm.row := linearIndependent_row_of_span_range_eq_top m hrankM
  have hrowN : LinearIndependent F Gn.row := linearIndependent_row_of_span_range_eq_top n hrankN
  rw [isMinimalLinearCode_iff_tauCeti, definingCode_eq_generatedBy] at hmin ⊢
  rw [Matrix.generatedBy_isMinimalCode_iff_isStrongBlockingSet_cols hrowM 1] at hmin
  rw [Matrix.generatedBy_isMinimalCode_iff_isStrongBlockingSet_cols hrowN 1]
  exact hmin.mono hsub

/-- Set-indexed specialization of `isMinimalLinearCode_mono_of_rank_eq`. -/
theorem isMinimalLinearCode_set_mono_of_rank_eq {M N : Set (κ → F)}
    (hsub : M ⊆ N)
    (hrankM : Module.finrank F (Submodule.span F M) = Fintype.card κ)
    (hrankN : Module.finrank F (Submodule.span F N) = Fintype.card κ)
    (hmin : IsMinimalLinearCode (setDefiningCode M)) :
    IsMinimalLinearCode (setDefiningCode N) := by
  have hrM : Set.range (Subtype.val : M → (κ → F)) = M := Subtype.range_val
  have hrN : Set.range (Subtype.val : N → (κ → F)) = N := Subtype.range_val
  rw [setDefiningCode_def] at hmin ⊢
  exact isMinimalLinearCode_mono_of_rank_eq
    (by rw [hrM, hrN]; exact hsub) (by rw [hrM]; exact hrankM) (by rw [hrN]; exact hrankN) hmin

/-- Multiset-indexed specialization of `isMinimalLinearCode_mono_of_rank_eq` for multisets
`M ≤ N` in `κ → F` via `multisetDefiningCode`. -/
theorem isMinimalLinearCode_multiset_mono_of_rank_eq {M N : Multiset (κ → F)}
    (hsub : M ≤ N)
    (hrankM : Module.finrank F (Submodule.span F {x | x ∈ M}) = Fintype.card κ)
    (hrankN : Module.finrank F (Submodule.span F {x | x ∈ N}) = Fintype.card κ)
    (hmin : IsMinimalLinearCode (multisetDefiningCode M)) :
    IsMinimalLinearCode (multisetDefiningCode N) := by
  rw [isMinimalLinearCode_multisetDefiningCode_iff] at hmin ⊢
  exact isMinimalLinearCode_set_mono_of_rank_eq
    (fun _ hx ↦ Multiset.mem_of_le hsub hx) hrankM hrankN hmin

/-- Inserting the zero vector `0` into a defining set `D` does not change whether
`setDefiningCode D` is minimal. -/
theorem isMinimalLinearCode_insert_zero_iff (D : Set (κ → F)) :
    IsMinimalLinearCode (setDefiningCode (insert 0 D)) ↔
      IsMinimalLinearCode (setDefiningCode D) := by
  let d0 : D → (κ → F) := Subtype.val
  let d1 : (insert (0 : κ → F) D : Set (κ → F)) → (κ → F) := Subtype.val
  rw [setDefiningCode_def, setDefiningCode_def]
  simp only [isMinimalLinearCode_iff, isMinimalCodeword_iff, mem_definingCode_iff,
    forall_exists_index, forall_apply_eq_imp_iff]
  have hsupp : ∀ x y : κ → F,
      Function.support (codeword d1 x) ⊆ Function.support (codeword d1 y) ↔
        Function.support (codeword d0 x) ⊆ Function.support (codeword d0 y) := fun x y ↦ by
    simp only [Set.subset_def, Function.mem_support, codeword_apply, Subtype.forall,
      Set.mem_insert_iff, d1, d0]
    refine forall_congr' fun v ↦ ⟨fun hv hvD ↦ hv (Or.inr hvD), ?_⟩
    rintro hv (rfl | hvD) hvx hvy
    · simp at hvx
    · exact hv hvD hvx hvy
  have hsmul : ∀ (x y : κ → F) (a : F),
      codeword d1 x = a • codeword d1 y ↔ codeword d0 x = a • codeword d0 y := fun x y a ↦ by
    refine ⟨fun h ↦ funext fun ⟨v, hvD⟩ ↦ congrFun h ⟨v, Or.inr hvD⟩, fun h ↦ ?_⟩
    ext ⟨v, rfl | hvD⟩
    · simp [d1]
    · exact congrFun h ⟨v, hvD⟩
  refine forall_congr' fun y ↦ forall_congr' fun x ↦ ?_
  rw [hsupp x y]
  exact imp_congr_right fun _ ↦ exists_congr fun a ↦ hsmul x y a

end Monotonicity

end Papers.arxiv_2305_05317
