module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "Periodicity of joint co-tiles in $\mathbb{Z}^d$", arXiv:2301.11255v4,
   https://arxiv.org/abs/2301.11255 (Discrete Analysis 2024:13, DOI: 10.19086/da.125855).
   Original paper copyright (c) 2023 Tom Meyerovitch, Shrey Sanadhya, and Yaar Solomon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Topology.Instances.Int

import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Topology.Order.Bornology

/-!
# Translational Tilings, Joint Co-Tiles, Periodicity, and Property $(\star)$

Core definitions and algebraic lemmas from Sections 1, 2, 4, and 8 of Tom Meyerovitch,
Shrey Sanadhya, and Yaar Solomon, *Periodicity of joint co-tiles in $\mathbb{Z}^d$*
(`arXiv:2301.11255v4`, Discrete Analysis 2024:13): translational tilings $F \oplus A = \Gamma$,
convolutions, integer-valued and higher-level co-tiles, stabilizers, $k$-periodicity,
piecewise $k$-periodicity, rank-index and sum-intersection dichotomies, torsion splits,
independent tuples of tiles, and property $(\star)$.

## Main declarations

- `IsCoTile`, `Tiles`, `IsJointCoTile`, `finsetIndConv`, `finitelySupportedConv`,
  `IsIntCoTile`, `IsJointIntCoTile`, `IsLevelCoTile`.
- `funcStabilizer`, `IsSubgroupPeriodic`, `IsKPeriodicFunc`, `IsKPeriodicSet`,
  `TilesPeriodically`, `IsAperiodicTile`, `IsPiecewiseKPeriodic`.
- `rank_int_pi_fin`, `finiteIndex_iff_rank_eq_of_fg`, `rank_inf_ge_pred_or_sup_finiteIndex_of_fg`,
  `finiteIndex_iff_rank_eq`, `rank_inf_ge_pred_or_sup_finiteIndex`.
- `puncturedTile`, `torsionPart`, `nonTorsionPart`, `IsIndependentTileTuple`,
  `HasPropertyStar`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.11255v4`):
- **Section 1**: Eq. (1) (`main.tex:182`), Eq. (2) (`main.tex:204`),
  Definition 1.4 (`main.tex:287-291`).
- **Section 2**: periodicity and piecewise periodicity.
- **Sections 4 and 8**: torsion split `F^Tor`, integer-valued and level-$\ell$ co-tiles.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11255

open Set Function Filter
open scoped Pointwise Cardinal

/-! ### 1. Translational tilings, co-tiles, convolutions, and generalized co-tiles -/

section Tilings

variable {Γ ι : Type*} [AddCommGroup Γ]

/-- A subset `A` of an additive abelian group `Γ` is a **co-tile** for `F ⊆ Γ` (`F ⊕ A = Γ`) if
every element of `Γ` admits a unique representation `f + a` with `f ∈ F` and `a ∈ A`. -/
@[expose] def IsCoTile (F A : Set Γ) : Prop := AddSubgroup.IsComplement F A
theorem isCoTile_def (F A : Set Γ) : IsCoTile F A = AddSubgroup.IsComplement F A := by rfl
@[simp, grind =]
theorem isCoTile_iff {F A : Set Γ} : IsCoTile F A ↔ AddSubgroup.IsComplement F A := by exact Iff.rfl

/-- Characterization of `IsCoTile F A` by unique additive decomposition `f + a = g`. -/
theorem isCoTile_iff_existsUnique {F A : Set Γ} :
    IsCoTile F A ↔ ∀ g : Γ, ∃! x : F × A, x.1.1 + x.2.1 = g :=
  AddSubgroup.isComplement_iff_existsUnique

/-- Symmetry of translational complementarity `F ⊕ A = Γ` in an abelian group. -/
theorem IsCoTile.symm {F A : Set Γ} (h : IsCoTile F A) : IsCoTile A F := by
  rw [isCoTile_iff, AddSubgroup.IsComplement] at h ⊢
  have heq : (fun x : A × F ↦ x.1.1 + x.2.1) =
      (fun y : F × A ↦ y.1.1 + y.2.1) ∘ Equiv.prodComm A F :=
    funext fun x ↦ add_comm x.1.1 x.2.1
  exact heq ▸ h.comp (Equiv.prodComm A F).bijective

theorem isCoTile_comm {F A : Set Γ} : IsCoTile F A ↔ IsCoTile A F :=
  ⟨IsCoTile.symm, IsCoTile.symm⟩

/-- A subset `F ⊆ Γ` **tiles** `Γ` if it admits at least one co-tile `A ⊆ Γ`. -/
@[expose] def Tiles (F : Set Γ) : Prop := ∃ A : Set Γ, IsCoTile F A
theorem tiles_def (F : Set Γ) : Tiles F = ∃ A : Set Γ, IsCoTile F A := by rfl
@[simp, grind =]
theorem tiles_iff {F : Set Γ} : Tiles F ↔ ∃ A : Set Γ, IsCoTile F A := by exact Iff.rfl

/-- A subset `A ⊆ Γ` is a **joint co-tile** for an indexed family of tiles `F : ι → Set Γ` if
`F i ⊕ A = Γ` holds for every index `i : ι`. -/
@[expose] def IsJointCoTile (F : ι → Set Γ) (A : Set Γ) : Prop := ∀ i : ι, IsCoTile (F i) A
theorem isJointCoTile_def (F : ι → Set Γ) (A : Set Γ) :
    IsJointCoTile F A = ∀ i : ι, IsCoTile (F i) A := by rfl
@[simp, grind =]
theorem isJointCoTile_iff {F : ι → Set Γ} {A : Set Γ} :
    IsJointCoTile F A ↔ ∀ i : ι, IsCoTile (F i) A := by exact Iff.rfl

end Tilings

section Convolution

variable {Γ R : Type*} [AddCommGroup Γ] [Semiring R]

/-- Convolution `1_F * f` of the indicator of a finite subset `F : Finset Γ` with `f : Γ → R`,
evaluated at `x : Γ` as `∑ y ∈ F, f (x - y)`. -/
@[expose] def finsetIndConv (F : Finset Γ) (f : Γ → R) (x : Γ) : R := ∑ y ∈ F, f (x - y)
theorem finsetIndConv_def (F : Finset Γ) (f : Γ → R) :
    finsetIndConv F f = fun x ↦ ∑ y ∈ F, f (x - y) := by rfl
@[simp, grind =]
theorem finsetIndConv_apply (F : Finset Γ) (f : Γ → R) (x : Γ) :
    finsetIndConv F f x = ∑ y ∈ F, f (x - y) := by rfl

/-- Convolution of two functions `g, h : Γ → R` defined via the finite-support sum
`∑ᶠ y : Γ, g y * h (x - y)`, well-defined whenever `y ↦ g y * h (x - y)` is finitely supported. -/
noncomputable def finitelySupportedConv (g h : Γ → R) (x : Γ) : R :=
  ∑ᶠ y : Γ, g y * h (x - y)
theorem finitelySupportedConv_def (g h : Γ → R) :
    finitelySupportedConv g h = fun x ↦ ∑ᶠ y : Γ, g y * h (x - y) := by rfl
@[simp, grind =]
theorem finitelySupportedConv_apply (g h : Γ → R) (x : Γ) :
    finitelySupportedConv g h x = ∑ᶠ y : Γ, g y * h (x - y) := by rfl

/-- When `g` is supported in a finite set `F`, `finitelySupportedConv g h` reduces to the finite
sum over `F`. -/
theorem finitelySupportedConv_eq_sum_of_support_subset {g h : Γ → R} {F : Finset Γ}
    (hg : Function.support g ⊆ (F : Set Γ)) (x : Γ) :
    finitelySupportedConv g h x = ∑ y ∈ F, g y * h (x - y) :=
  finsum_eq_sum_of_support_subset _ fun _ hy ↦ hg fun hgy ↦ hy (by simp [hgy])

/-- Convolving the indicator function of `F : Finset Γ` with `f` via `finitelySupportedConv`
coincides with `finsetIndConv F f`. -/
@[simp]
theorem finitelySupportedConv_indicator_one (F : Finset Γ) (f : Γ → R) :
    finitelySupportedConv (Set.indicator (F : Set Γ) (1 : Γ → R)) f = finsetIndConv F f := by
  ext x
  rw [finitelySupportedConv_eq_sum_of_support_subset Set.support_indicator_subset,
    finsetIndConv_apply]
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr hy), Pi.one_apply, one_mul]

/-- Characterization of `IsCoTile (F : Set Γ) A` by unique witness `y ∈ F` with `x - y ∈ A`. -/
theorem isCoTile_coe_iff_existsUnique_mem {F : Finset Γ} {A : Set Γ} :
    IsCoTile (F : Set Γ) A ↔ ∀ x : Γ, ∃! y : Γ, y ∈ F ∧ x - y ∈ A := by
  rw [isCoTile_iff_existsUnique]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨⟨y, hyF⟩, ⟨a, haA⟩⟩, hya, huniq⟩ := h x
    refine ⟨y, ⟨Finset.mem_coe.mp hyF, eq_sub_of_add_eq' hya ▸ haA⟩, fun y' ⟨hy'F, hx'A⟩ ↦
      congrArg (fun p ↦ p.1.1)
        (huniq ⟨⟨y', Finset.mem_coe.mpr hy'F⟩, ⟨x - y', hx'A⟩⟩ (add_sub_cancel y' x))⟩
  · obtain ⟨y, ⟨hyF, hxA⟩, huniq⟩ := h x
    refine ⟨⟨⟨y, Finset.mem_coe.mpr hyF⟩, ⟨x - y, hxA⟩⟩, add_sub_cancel y x, ?_⟩
    rintro ⟨⟨y', hy'F⟩, ⟨a', ha'A⟩⟩ hsum
    have ha'_eq : a' = x - y' := eq_sub_of_add_eq' hsum
    have hy'_eq : y' = y := huniq y' ⟨Finset.mem_coe.mp hy'F, ha'_eq ▸ ha'A⟩
    subst hy'_eq ha'_eq; rfl

/-- Over any characteristic-zero semiring `R`, `F ⊕ A = Γ` holds if and only if `1_F * 1_A = 1`. -/
theorem isCoTile_coe_iff_finsetIndConv_eq_one [CharZero R] (F : Finset Γ) (A : Set Γ) :
    IsCoTile (F : Set Γ) A ↔ finsetIndConv F (Set.indicator A (1 : Γ → R)) = 1 := by
  classical
  rw [isCoTile_coe_iff_existsUnique_mem, funext_iff]; refine forall_congr' fun x ↦ ?_
  have hsum : finsetIndConv F (Set.indicator A (1 : Γ → R)) x =
      ((F.filter fun y ↦ x - y ∈ A).card : R) := by
    rw [finsetIndConv_apply, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases hxy : x - y ∈ A <;> simp [hxy]
  rw [hsum, Pi.one_apply, Nat.cast_eq_one, Finset.card_eq_one]
  refine ⟨fun ⟨y, hy, huniq⟩ ↦ ⟨y, Finset.ext fun z ↦ by
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hz ↦ huniq z hz, fun hzy ↦ hzy ▸ hy⟩⟩, fun ⟨y, hflt⟩ ↦ ?_⟩
  have hy : y ∈ F.filter fun z ↦ x - z ∈ A := by simp [hflt]
  exact ⟨y, Finset.mem_filter.mp hy, fun z hz ↦
    Finset.mem_singleton.mp (hflt ▸ Finset.mem_filter.mpr hz)⟩

/-- Equivalence between `F ⊕ A = Γ` and the real indicator convolution `1_F * 1_A = 1`. -/
theorem isCoTile_coe_iff_finsetIndConv_real_eq_one (F : Finset Γ) (A : Set Γ) :
    IsCoTile (F : Set Γ) A ↔ finsetIndConv F (Set.indicator A (1 : Γ → ℝ)) = 1 :=
  isCoTile_coe_iff_finsetIndConv_eq_one F A

/-- Equivalence between `F ⊕ A = Γ` and the integer indicator convolution `1_F * 1_A = 1`. -/
theorem isCoTile_coe_iff_finsetIndConv_int_eq_one (F : Finset Γ) (A : Set Γ) :
    IsCoTile (F : Set Γ) A ↔ finsetIndConv F (Set.indicator A (1 : Γ → ℤ)) = 1 :=
  isCoTile_coe_iff_finsetIndConv_eq_one F A

end Convolution

section GeneralizedCoTiles

variable {Γ ι : Type*} [AddCommGroup Γ]

/-- A bounded function `f : Γ → ℤ` is an **integer-valued co-tile** for `F` if `1_F * f = 1`. -/
@[expose] def IsIntCoTile (F : Finset Γ) (f : Γ → ℤ) : Prop :=
  Bornology.IsBounded (Set.range f) ∧ finsetIndConv F f = 1
theorem isIntCoTile_def (F : Finset Γ) (f : Γ → ℤ) :
    IsIntCoTile F f = (Bornology.IsBounded (Set.range f) ∧ finsetIndConv F f = 1) := by rfl
@[simp, grind =]
theorem isIntCoTile_iff {F : Finset Γ} {f : Γ → ℤ} :
    IsIntCoTile F f ↔ Bornology.IsBounded (Set.range f) ∧ finsetIndConv F f = 1 := by exact Iff.rfl

/-- A bounded `f : Γ → ℤ` is an **integer-valued joint co-tile** if `∀ i, 1_{F i} * f = 1`. -/
@[expose] def IsJointIntCoTile (F : ι → Finset Γ) (f : Γ → ℤ) : Prop :=
  Bornology.IsBounded (Set.range f) ∧ ∀ i : ι, finsetIndConv (F i) f = 1
theorem isJointIntCoTile_def (F : ι → Finset Γ) (f : Γ → ℤ) :
    IsJointIntCoTile F f = (Bornology.IsBounded (Set.range f) ∧
      ∀ i : ι, finsetIndConv (F i) f = 1) := by rfl
@[simp, grind =]
theorem isJointIntCoTile_iff {F : ι → Finset Γ} {f : Γ → ℤ} :
    IsJointIntCoTile F f ↔ Bornology.IsBounded (Set.range f) ∧
      ∀ i : ι, finsetIndConv (F i) f = 1 := by exact Iff.rfl

/-- A subset `A ⊆ Γ` is a **level-`ℓ` co-tile** for `F : Finset Γ` if `1_F * 1_A = ℓ`. -/
@[expose] def IsLevelCoTile (F : Finset Γ) (ℓ : ℕ) (A : Set Γ) : Prop :=
  finsetIndConv F (Set.indicator A (1 : Γ → ℤ)) = fun _ ↦ (ℓ : ℤ)
theorem isLevelCoTile_def (F : Finset Γ) (ℓ : ℕ) (A : Set Γ) :
    IsLevelCoTile F ℓ A =
      (finsetIndConv F (Set.indicator A (1 : Γ → ℤ)) = fun _ ↦ (ℓ : ℤ)) := by rfl
@[simp, grind =]
theorem isLevelCoTile_iff {F : Finset Γ} {ℓ : ℕ} {A : Set Γ} :
    IsLevelCoTile F ℓ A ↔
      finsetIndConv F (Set.indicator A (1 : Γ → ℤ)) = fun _ ↦ (ℓ : ℤ) := by exact Iff.rfl
theorem isLevelCoTile_one_iff {F : Finset Γ} {A : Set Γ} :
    IsLevelCoTile F 1 A ↔ IsCoTile (F : Set Γ) A := by
  rw [isLevelCoTile_iff, isCoTile_coe_iff_finsetIndConv_int_eq_one]; rfl

end GeneralizedCoTiles

/-! ### 2. Stabilizer, periodicity, rank-index equivalences, and piecewise `k`-periodicity -/

section StabilizerAndPeriodicity

variable {Γ α : Type*} [AddCommGroup Γ]

/-- The translation stabilizer subgroup `{v : Γ | ∀ x : Γ, f (x + v) = f x}` of `f : Γ → α`. -/
@[expose] def funcStabilizer (f : Γ → α) : AddSubgroup Γ where
  carrier := {v : Γ | ∀ x : Γ, f (x + v) = f x}
  zero_mem' x := by rw [add_zero]
  add_mem' {u v} hu hv x := by rw [← add_assoc, hv (x + u), hu x]
  neg_mem' {v} hv x := by
    have h := (hv (x + -v)).symm; rwa [add_assoc, neg_add_cancel, add_zero] at h
theorem funcStabilizer_def (f : Γ → α) :
    (funcStabilizer f : Set Γ) = {v : Γ | ∀ x : Γ, f (x + v) = f x} := by rfl
@[simp, grind =]
theorem mem_funcStabilizer_iff {f : Γ → α} {v : Γ} :
    v ∈ funcStabilizer f ↔ ∀ x : Γ, f (x + v) = f x := by exact Iff.rfl

theorem funcStabilizer_le_finsetIndConv {R : Type*} [Semiring R] (F : Finset Γ) (f : Γ → R) :
    funcStabilizer f ≤ funcStabilizer (finsetIndConv F f) :=
  fun _ hv x ↦ Finset.sum_congr rfl fun y _ ↦ by rw [add_sub_right_comm, hv (x - y)]

/-- A function `f : Γ → α` is **`L`-periodic** for `L : AddSubgroup Γ` if
`L ≤ funcStabilizer f`. -/
@[expose] def IsSubgroupPeriodic (L : AddSubgroup Γ) (f : Γ → α) : Prop := L ≤ funcStabilizer f
theorem isSubgroupPeriodic_def (L : AddSubgroup Γ) (f : Γ → α) :
    IsSubgroupPeriodic L f = (L ≤ funcStabilizer f) := by rfl
@[simp, grind =]
theorem isSubgroupPeriodic_iff {L : AddSubgroup Γ} {f : Γ → α} :
    IsSubgroupPeriodic L f ↔ L ≤ funcStabilizer f := by exact Iff.rfl
theorem isSubgroupPeriodic_iff_forall {L : AddSubgroup Γ} {f : Γ → α} :
    IsSubgroupPeriodic L f ↔ ∀ x : Γ, ∀ v ∈ L, f (x + v) = f x :=
  ⟨fun h x v hv ↦ (@h v hv) x, fun h v hv x ↦ h x v hv⟩

/-- A function `f : Γ → α` is **`k`-periodic** if `k ≤ Module.rank ℤ (funcStabilizer f)`. -/
@[expose] def IsKPeriodicFunc (k : ℕ) (f : Γ → α) : Prop :=
  (k : Cardinal) ≤ Module.rank ℤ (funcStabilizer f)
theorem isKPeriodicFunc_def (k : ℕ) (f : Γ → α) :
    IsKPeriodicFunc k f = ((k : Cardinal) ≤ Module.rank ℤ (funcStabilizer f)) := by rfl
@[simp, grind =]
theorem isKPeriodicFunc_iff {k : ℕ} {f : Γ → α} :
    IsKPeriodicFunc k f ↔ (k : Cardinal) ≤ Module.rank ℤ (funcStabilizer f) := by exact Iff.rfl

/-- A function `f` is `k`-periodic iff it is `L`-periodic for some `L ≤ Γ` of `ℤ`-rank `≥ k`. -/
theorem isKPeriodicFunc_iff_exists_subgroup {k : ℕ} {f : Γ → α} :
    IsKPeriodicFunc k f ↔
      ∃ L : AddSubgroup Γ, (k : Cardinal) ≤ Module.rank ℤ L ∧ IsSubgroupPeriodic L f :=
  ⟨fun h ↦ ⟨funcStabilizer f, h, le_rfl⟩, fun ⟨L, hrank, hper⟩ ↦ hrank.trans
    (Submodule.rank_mono (show L.toIntSubmodule ≤ (funcStabilizer f).toIntSubmodule from hper))⟩

/-- A subset `C ⊆ Γ` is **`k`-periodic** if `C + L = C` for some `L ≤ Γ` of `ℤ`-rank `≥ k`. -/
@[expose] def IsKPeriodicSet (k : ℕ) (C : Set Γ) : Prop :=
  ∃ L : AddSubgroup Γ, (k : Cardinal) ≤ Module.rank ℤ L ∧ C + (L : Set Γ) = C
theorem isKPeriodicSet_def (k : ℕ) (C : Set Γ) : IsKPeriodicSet k C =
    ∃ L : AddSubgroup Γ, (k : Cardinal) ≤ Module.rank ℤ L ∧ C + (L : Set Γ) = C := by rfl
@[simp, grind =]
theorem isKPeriodicSet_iff {k : ℕ} {C : Set Γ} : IsKPeriodicSet k C ↔
    ∃ L : AddSubgroup Γ, (k : Cardinal) ≤ Module.rank ℤ L ∧ C + (L : Set Γ) = C := by exact Iff.rfl

/-- `C + L = C` holds iff membership in `C` is invariant under translation by elements of `L`. -/
theorem add_coe_eq_self_iff {C : Set Γ} {L : AddSubgroup Γ} :
    C + (L : Set Γ) = C ↔ ∀ c : Γ, ∀ l ∈ L, c + l ∈ C ↔ c ∈ C := by
  refine ⟨fun h c l hl ↦ ⟨fun hcl ↦ ?_, fun hc ↦ h ▸ Set.add_mem_add hc hl⟩,
    fun h ↦ Subset.antisymm (by rintro _ ⟨c, hc, l, hl, rfl⟩; exact (h c l hl).mpr hc)
      fun c hc ↦ by simpa using Set.add_mem_add hc L.zero_mem⟩
  have hmem : (c + l) + -l ∈ C + (L : Set Γ) := Set.add_mem_add hcl (L.neg_mem hl)
  rwa [add_neg_cancel_right, h] at hmem

theorem add_coe_eq_self_iff_le_funcStabilizer_indicator {C : Set Γ} {L : AddSubgroup Γ} :
    C + (L : Set Γ) = C ↔ L ≤ funcStabilizer (Set.indicator C (1 : Γ → ℤ)) := by
  rw [add_coe_eq_self_iff]
  refine ⟨fun h l hl c ↦ ?_, fun h c l hl ↦ ?_⟩
  · by_cases hc : c ∈ C
    · simp [hc, (h c l hl).mpr hc]
    · have hcl : c + l ∉ C := fun h' ↦ hc ((h c l hl).mp h'); simp [hc, hcl]
  · have hcl := (@h l hl) c
    by_cases hc : c ∈ C
    · simp only [hc, Set.indicator_of_mem, Pi.one_apply] at hcl
      exact ⟨fun _ ↦ hc, fun _ ↦ by_contra fun hnot ↦ by
        rw [Set.indicator_of_notMem hnot] at hcl; omega⟩
    · simp only [hc, not_false_eq_true, Set.indicator_of_notMem] at hcl
      exact ⟨fun hmem ↦ by rw [Set.indicator_of_mem hmem, Pi.one_apply] at hcl; omega,
        fun hmem ↦ (hc hmem).elim⟩

/-- A set `C ⊆ Γ` is `k`-periodic iff its `{0, 1}`-valued integer indicator is `k`-periodic. -/
theorem isKPeriodicSet_iff_isKPeriodicFunc_indicator {k : ℕ} {C : Set Γ} :
    IsKPeriodicSet k C ↔ IsKPeriodicFunc k (Set.indicator C (1 : Γ → ℤ)) :=
  isKPeriodicSet_iff.trans <| (exists_congr fun _ ↦ and_congr_right fun _ ↦
    add_coe_eq_self_iff_le_funcStabilizer_indicator).trans
      isKPeriodicFunc_iff_exists_subgroup.symm

end StabilizerAndPeriodicity

section RankAndFiniteIndex

/-- The `ℤ`-rank of the free abelian group `Fin d → ℤ` is `d`. -/
theorem rank_int_pi_fin (d : ℕ) : Module.rank ℤ (Fin d → ℤ) = (d : Cardinal) := by
  rw [← (Pi.basisFun ℤ (Fin d)).mk_eq_rank'', Cardinal.mk_fintype, Fintype.card_fin]

/-- In an abelian group `Γ` of `ℤ`-rank `d`, every subgroup has `ℤ`-rank at most `d`. -/
theorem rank_addSubgroup_le {Γ : Type*} [AddCommGroup Γ] {d : ℕ}
    (hΓ : Module.rank ℤ Γ = (d : Cardinal)) (L : AddSubgroup Γ) :
    Module.rank ℤ L ≤ (d : Cardinal) :=
  ((Submodule.rank_quotient_add_rank L.toIntSubmodule).trans hΓ) ▸ self_le_add_left _ _

section FGGroup

variable {Γ : Type*} [AddCommGroup Γ] [AddGroup.FG Γ]

private theorem quotient_intSubmodule_rank_eq_zero_iff_finiteIndex (L : AddSubgroup Γ) :
    Module.rank ℤ (Γ ⧸ L.toIntSubmodule) = 0 ↔ L.FiniteIndex := by
  have _ : Module.Finite ℤ Γ := Module.Finite.iff_addGroup_fg.mpr ‹_›
  have _ : AddGroup.FG (Γ ⧸ L.toIntSubmodule) := Module.Finite.iff_addGroup_fg.mp inferInstance
  let e : (Γ ⧸ L.toIntSubmodule) ≃+ (Γ ⧸ L) :=
    QuotientAddGroup.congr L.toIntSubmodule.toAddSubgroup L (AddEquiv.refl Γ) (by simp)
  rw [Module.rank_eq_zero_iff_isTorsion, ← isAddTorsion_iff_isTorsion_int,
    AddSubgroup.finiteIndex_iff_finite_quotient, ← e.toEquiv.finite_iff]
  exact ⟨fun h ↦ AddCommGroup.finite_of_fg_isAddTorsion _ h, fun _ ↦ isAddTorsion_of_finite⟩

/-- In a finitely generated abelian group `Γ` of `ℤ`-rank `d`, a subgroup `L ≤ Γ` has finite index
if and only if `Module.rank ℤ L = d`. -/
theorem finiteIndex_iff_rank_eq_of_fg {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal))
    (L : AddSubgroup Γ) : L.FiniteIndex ↔ Module.rank ℤ L = (d : Cardinal) := by
  rw [← quotient_intSubmodule_rank_eq_zero_iff_finiteIndex L]
  have h := (Submodule.rank_quotient_add_rank L.toIntSubmodule).trans hΓ
  obtain ⟨q, hq⟩ := Cardinal.lt_aleph0.mp
    ((self_le_add_right _ _).trans_lt (h.trans_lt Cardinal.natCast_lt_aleph0))
  obtain ⟨l, hl⟩ := Cardinal.lt_aleph0.mp
    ((self_le_add_left _ _).trans_lt (h.trans_lt Cardinal.natCast_lt_aleph0))
  change _ ↔ Module.rank ℤ L.toIntSubmodule = (d : Cardinal)
  rw [hq, hl] at h ⊢; norm_cast at h ⊢; omega

/-- In a finitely generated abelian group `Γ` of `ℤ`-rank `d`, a subgroup `L ≤ Γ` has finite index
if and only if `(d : Cardinal) ≤ Module.rank ℤ L`. -/
theorem finiteIndex_iff_le_rank_of_fg {d : ℕ} (hΓ : Module.rank ℤ Γ = (d : Cardinal))
    (L : AddSubgroup Γ) : L.FiniteIndex ↔ (d : Cardinal) ≤ Module.rank ℤ L :=
  (finiteIndex_iff_rank_eq_of_fg hΓ L).trans
    ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (rank_addSubgroup_le hΓ L) h⟩

/-- In a finitely generated abelian group `Γ` of `ℤ`-rank `d`, if two subgroups `L₁, L₂ ≤ Γ` each
have `ℤ`-rank at least `d - 1`, then either `L₁ ⊓ L₂` has `ℤ`-rank at least `d - 1` or `L₁ ⊔ L₂`
has finite index in `Γ`. -/
theorem rank_inf_ge_pred_or_sup_finiteIndex_of_fg {d : ℕ}
    (hΓ : Module.rank ℤ Γ = (d : Cardinal)) {L₁ L₂ : AddSubgroup Γ}
    (h₁ : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ L₁)
    (h₂ : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ L₂) :
    ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (L₁ ⊓ L₂ : AddSubgroup Γ) ∨
      (L₁ ⊔ L₂ : AddSubgroup Γ).FiniteIndex := by
  by_cases hinf : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (L₁ ⊓ L₂ : AddSubgroup Γ)
  · exact Or.inl hinf
  · refine Or.inr ((finiteIndex_iff_le_rank_of_fg hΓ (L₁ ⊔ L₂)).mpr ?_)
    have hgrass := Submodule.rank_sup_add_rank_inf_eq L₁.toIntSubmodule L₂.toIntSubmodule
    have hsup_eq : Module.rank ℤ (L₁.toIntSubmodule ⊔ L₂.toIntSubmodule : Submodule ℤ Γ) =
        Module.rank ℤ (L₁ ⊔ L₂ : AddSubgroup Γ) :=
      (LinearEquiv.ofEq (L₁.toIntSubmodule ⊔ L₂.toIntSubmodule) (L₁ ⊔ L₂).toIntSubmodule
        (by ext x; simp [Submodule.mem_sup])).rank_eq
    have hinf_eq : Module.rank ℤ (L₁.toIntSubmodule ⊓ L₂.toIntSubmodule : Submodule ℤ Γ) =
        Module.rank ℤ (L₁ ⊓ L₂ : AddSubgroup Γ) := rfl
    rw [hsup_eq, hinf_eq] at hgrass
    obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.mp
      ((rank_addSubgroup_le hΓ (L₁ ⊔ L₂)).trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.mp
      ((rank_addSubgroup_le hΓ (L₁ ⊓ L₂)).trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨r₁, hr₁⟩ := Cardinal.lt_aleph0.mp
      ((rank_addSubgroup_le hΓ L₁).trans_lt Cardinal.natCast_lt_aleph0)
    obtain ⟨r₂, hr₂⟩ := Cardinal.lt_aleph0.mp
      ((rank_addSubgroup_le hΓ L₂).trans_lt Cardinal.natCast_lt_aleph0)
    change _ = Module.rank ℤ L₁ + Module.rank ℤ L₂ at hgrass
    rw [ha, hb, hr₁, hr₂] at hgrass
    rw [hb] at hinf; rw [hr₁] at h₁; rw [hr₂] at h₂; rw [ha]
    norm_cast at hgrass hinf h₁ h₂ ⊢; omega

end FGGroup

/-- A subgroup `L ≤ Fin d → ℤ` has finite index if and only if `Module.rank ℤ L = d`. -/
theorem finiteIndex_iff_rank_eq {d : ℕ} (L : AddSubgroup (Fin d → ℤ)) :
    L.FiniteIndex ↔ Module.rank ℤ L = (d : Cardinal) :=
  finiteIndex_iff_rank_eq_of_fg (rank_int_pi_fin d) L

/-- A subgroup `L ≤ Fin d → ℤ` has finite index if and only if
`(d : Cardinal) ≤ Module.rank ℤ L`. -/
theorem finiteIndex_iff_le_rank {d : ℕ} (L : AddSubgroup (Fin d → ℤ)) :
    L.FiniteIndex ↔ (d : Cardinal) ≤ Module.rank ℤ L :=
  finiteIndex_iff_le_rank_of_fg (rank_int_pi_fin d) L

/-- **Sum-intersection rank dichotomy in `ℤ^d`**: if `L₁, L₂ ≤ Fin d → ℤ` each have `ℤ`-rank at
least `d - 1`, then either `L₁ ⊓ L₂` has `ℤ`-rank at least `d - 1` or `L₁ ⊔ L₂` has finite index
in `Fin d → ℤ`. -/
theorem rank_inf_ge_pred_or_sup_finiteIndex {d : ℕ} {L₁ L₂ : AddSubgroup (Fin d → ℤ)}
    (h₁ : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ L₁)
    (h₂ : ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ L₂) :
    ((d - 1 : ℕ) : Cardinal) ≤ Module.rank ℤ (L₁ ⊓ L₂ : AddSubgroup (Fin d → ℤ)) ∨
      (L₁ ⊔ L₂ : AddSubgroup (Fin d → ℤ)).FiniteIndex :=
  rank_inf_ge_pred_or_sup_finiteIndex_of_fg (rank_int_pi_fin d) h₁ h₂

end RankAndFiniteIndex

section PeriodicTilingsAndPiecewise

variable {Γ : Type*} [AddCommGroup Γ]

/-- A subset `F ⊆ Γ` **tiles periodically** (at rank `d`) if it admits a `d`-periodic co-tile. -/
@[expose] def TilesPeriodically (d : ℕ) (F : Set Γ) : Prop :=
  ∃ A : Set Γ, IsCoTile F A ∧ IsKPeriodicSet d A
theorem tilesPeriodically_def (d : ℕ) (F : Set Γ) :
    TilesPeriodically d F = ∃ A : Set Γ, IsCoTile F A ∧ IsKPeriodicSet d A := by rfl
@[simp, grind =]
theorem tilesPeriodically_iff {d : ℕ} {F : Set Γ} :
    TilesPeriodically d F ↔ ∃ A : Set Γ, IsCoTile F A ∧ IsKPeriodicSet d A := by exact Iff.rfl

/-- A subset `F ⊆ Γ` is an **aperiodic tile** (at rank `d`) if it tiles `Γ` yet admits no
`d`-periodic co-tile. -/
@[expose] def IsAperiodicTile (d : ℕ) (F : Set Γ) : Prop := Tiles F ∧ ¬ TilesPeriodically d F
theorem isAperiodicTile_def (d : ℕ) (F : Set Γ) :
    IsAperiodicTile d F = (Tiles F ∧ ¬ TilesPeriodically d F) := by rfl
@[simp, grind =]
theorem isAperiodicTile_iff {d : ℕ} {F : Set Γ} :
    IsAperiodicTile d F ↔ Tiles F ∧ ¬ TilesPeriodically d F := by exact Iff.rfl

/-- A subset `A ⊆ Γ` is **piecewise `k`-periodic** if it decomposes as a finite pairwise-disjoint
union `A = ⋃ j : Fin r, B j` of `k`-periodic subsets `B j ⊆ Γ`. -/
@[expose] def IsPiecewiseKPeriodic (k : ℕ) (A : Set Γ) : Prop :=
  ∃ (r : ℕ) (B : Fin r → Set Γ), Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
    (⋃ j : Fin r, B j) = A ∧ ∀ j : Fin r, IsKPeriodicSet k (B j)
theorem isPiecewiseKPeriodic_def (k : ℕ) (A : Set Γ) :
    IsPiecewiseKPeriodic k A =
      ∃ (r : ℕ) (B : Fin r → Set Γ), Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        (⋃ j : Fin r, B j) = A ∧ ∀ j : Fin r, IsKPeriodicSet k (B j) := by rfl
@[simp, grind =]
theorem isPiecewiseKPeriodic_iff {k : ℕ} {A : Set Γ} :
    IsPiecewiseKPeriodic k A ↔
      ∃ (r : ℕ) (B : Fin r → Set Γ), Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
        (⋃ j : Fin r, B j) = A ∧ ∀ j : Fin r, IsKPeriodicSet k (B j) := by exact Iff.rfl

/-- A set `A ⊆ Γ` is piecewise `k`-periodic if and only if its `{0, 1}`-valued integer indicator
function is a finite sum of `{0, 1}`-valued `k`-periodic functions. -/
theorem isPiecewiseKPeriodic_iff_exists_sum_indicator {k : ℕ} {A : Set Γ} :
    IsPiecewiseKPeriodic k A ↔
      ∃ (r : ℕ) (f : Fin r → Γ → ℤ), (∀ j x, f j x = 0 ∨ f j x = 1) ∧
        (∀ j, IsKPeriodicFunc k (f j)) ∧ Set.indicator A (1 : Γ → ℤ) = ∑ j : Fin r, f j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨r, B, hdisj, hU, hper⟩
    refine ⟨r, fun j ↦ Set.indicator (B j) (1 : Γ → ℤ),
      fun j x ↦ by by_cases hx : x ∈ B j <;> [exact Or.inr (by simp [hx]);
        exact Or.inl (by simp [hx])],
      fun j ↦ isKPeriodicSet_iff_isKPeriodicFunc_indicator.mp (hper j), ?_⟩
    ext x; simp only [Finset.sum_apply]
    by_cases hxA : x ∈ A
    · obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hU.symm ▸ hxA)
      rw [Set.indicator_of_mem hxA, Pi.one_apply, Finset.sum_eq_single j₀]
      · simp [hj₀]
      · intro j _ hjne; simp [Set.disjoint_left.mp (hdisj hjne.symm) hj₀]
      · intro hmem; exact (hmem (Finset.mem_univ j₀)).elim
    · rw [Set.indicator_of_notMem hxA, Finset.sum_eq_zero]
      intro j _
      exact Set.indicator_of_notMem (f := (1 : Γ → ℤ)) fun hxj ↦
        (hU.symm ▸ hxA) (Set.mem_iUnion.mpr ⟨j, hxj⟩)
  · rintro ⟨r, f, h01, hper, hsum⟩
    let B : Fin r → Set Γ := fun j ↦ {x : Γ | f j x = 1}
    have hf_eq : ∀ j : Fin r, f j = Set.indicator (B j) (1 : Γ → ℤ) := fun j ↦ by
      ext x; rcases h01 j x with h0 | h1 <;> [simp [B, h0]; simp [B, h1]]
    have hnonneg : ∀ j x, 0 ≤ f j x := fun j x ↦ by rcases h01 j x with h0 | h1 <;> omega
    refine ⟨r, B, fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ ?_, ?_, fun j ↦ ?_⟩
    · have hsum_x := congrFun hsum x; simp only [Finset.sum_apply] at hsum_x
      have hle1 : Set.indicator A (1 : Γ → ℤ) x ≤ 1 := by by_cases hxA : x ∈ A <;> simp [hxA]
      have hpair := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i, j} : Finset (Fin r))) fun l _ _ ↦ hnonneg l x
      rw [Finset.sum_pair hij, hxi, hxj] at hpair; omega
    · ext x; simp only [Set.mem_iUnion]
      refine ⟨fun ⟨j, hxj⟩ ↦ ?_, fun hxA ↦ ?_⟩
      · have hsum_x := congrFun hsum x; simp only [Finset.sum_apply] at hsum_x
        have hjle := Finset.single_le_sum (fun l _ ↦ hnonneg l x) (Finset.mem_univ j)
        by_contra hxnot; rw [Set.indicator_of_notMem hxnot] at hsum_x
        have h1 : f j x = 1 := hxj; omega
      · have hsum_x := congrFun hsum x
        simp only [Set.indicator_of_mem hxA, Pi.one_apply, Finset.sum_apply] at hsum_x
        by_contra hall; push Not at hall
        have hzero : ∑ l : Fin r, f l x = 0 := Finset.sum_eq_zero fun l _ ↦
          (h01 l x).resolve_right (hall l)
        omega
    · rw [isKPeriodicSet_iff_isKPeriodicFunc_indicator, ← hf_eq j]; exact hper j

end PeriodicTilingsAndPiecewise

/-! ### 3. Punctured tiles, torsion split, independent tiles, and property `(⋆)` -/

section PuncturedAndTorsion

/-- The punctured finite tile `F^* = F \ {0}` obtained by removing `0` from `F`. -/
@[expose] noncomputable def puncturedTile {Γ : Type*} [Zero Γ] (F : Finset Γ) : Finset Γ :=
  @Finset.erase Γ (Classical.decEq Γ) F 0
theorem puncturedTile_def {Γ : Type*} [Zero Γ] (F : Finset Γ) :
    puncturedTile F = @Finset.erase Γ (Classical.decEq Γ) F 0 := by rfl
@[simp, grind =]
theorem mem_puncturedTile_iff {Γ : Type*} [Zero Γ] {F : Finset Γ} {x : Γ} :
    x ∈ puncturedTile F ↔ x ∈ F ∧ x ≠ 0 := by
  classical change x ∈ F.erase 0 ↔ x ∈ F ∧ x ≠ 0; rw [Finset.mem_erase, and_comm]
@[simp, norm_cast]
theorem coe_puncturedTile {Γ : Type*} [Zero Γ] (F : Finset Γ) :
    (puncturedTile F : Set Γ) = (F : Set Γ) \ {0} := by ext; simp
theorem zero_notMem_puncturedTile {Γ : Type*} [Zero Γ] (F : Finset Γ) :
    (0 : Γ) ∉ puncturedTile F := by simp
theorem card_puncturedTile_of_zero_mem {Γ : Type*} [Zero Γ] {F : Finset Γ} (h0 : (0 : Γ) ∈ F) :
    (puncturedTile F).card = F.card - 1 := by classical exact Finset.card_erase_of_mem h0

variable {Γ : Type*} [AddCommGroup Γ]

/-- The torsion part `F^Tor = {x ∈ F | IsOfFinAddOrder x}` of a finite subset `F : Finset Γ`. -/
@[expose] noncomputable def torsionPart (F : Finset Γ) : Finset Γ :=
  @Finset.filter Γ IsOfFinAddOrder (Classical.decPred _) F
theorem torsionPart_def (F : Finset Γ) :
    torsionPart F = @Finset.filter Γ IsOfFinAddOrder (Classical.decPred _) F := by rfl
@[simp, grind =]
theorem mem_torsionPart_iff {F : Finset Γ} {x : Γ} :
    x ∈ torsionPart F ↔ x ∈ F ∧ IsOfFinAddOrder x :=
  @Finset.mem_filter Γ IsOfFinAddOrder (Classical.decPred _) F x

/-- The non-torsion part `{x ∈ F | ¬ IsOfFinAddOrder x}` of a finite subset `F : Finset Γ`. -/
@[expose] noncomputable def nonTorsionPart (F : Finset Γ) : Finset Γ :=
  @Finset.filter Γ (fun x ↦ ¬ IsOfFinAddOrder x) (Classical.decPred _) F
theorem nonTorsionPart_def (F : Finset Γ) :
    nonTorsionPart F = @Finset.filter Γ (fun x ↦ ¬ IsOfFinAddOrder x) (Classical.decPred _) F :=
  by rfl
@[simp, grind =]
theorem mem_nonTorsionPart_iff {F : Finset Γ} {x : Γ} :
    x ∈ nonTorsionPart F ↔ x ∈ F ∧ ¬ IsOfFinAddOrder x :=
  @Finset.mem_filter Γ (fun x ↦ ¬ IsOfFinAddOrder x) (Classical.decPred _) F x

theorem disjoint_torsionPart_nonTorsionPart (F : Finset Γ) :
    Disjoint (torsionPart F) (nonTorsionPart F) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    (mem_nonTorsionPart_iff.mp hx₂).2 (mem_torsionPart_iff.mp hx₁).2

theorem finsetIndConv_torsionPart_add_nonTorsionPart {R : Type*} [Semiring R] (F : Finset Γ)
    (f : Γ → R) :
    finsetIndConv F f =
      finsetIndConv (torsionPart F) f + finsetIndConv (nonTorsionPart F) f := by
  classical
  ext x; simp only [finsetIndConv_apply, Pi.add_apply]
  have hunion : torsionPart F ∪ nonTorsionPart F = F := by
    ext y; simp only [Finset.mem_union, mem_torsionPart_iff, mem_nonTorsionPart_iff]; tauto
  rw [← Finset.sum_union (disjoint_torsionPart_nonTorsionPart F), hunion]

private theorem isOfFinAddOrder_iff_eq_zero [NoZeroSMulDivisors ℤ Γ] {x : Γ} :
    IsOfFinAddOrder x ↔ x = 0 := ⟨fun hx ↦ by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have hzx : (n : ℤ) • x = 0 := by simpa [natCast_zsmul] using hnx
  exact (eq_zero_or_eq_zero_of_smul_eq_zero hzx).resolve_left (by omega),
  fun hx ↦ hx ▸ IsOfFinAddOrder.zero⟩

/-- In a `ℤ`-torsion-free abelian group, `nonTorsionPart F` coincides with `puncturedTile F`. -/
theorem nonTorsionPart_eq_puncturedTile [NoZeroSMulDivisors ℤ Γ] (F : Finset Γ) :
    nonTorsionPart F = puncturedTile F := by ext x; simp [isOfFinAddOrder_iff_eq_zero]

/-- In a `ℤ`-torsion-free abelian group, `torsionPart F = {0}` whenever `0 ∈ F`. -/
theorem torsionPart_eq_singleton_zero [NoZeroSMulDivisors ℤ Γ] {F : Finset Γ} (h0 : (0 : Γ) ∈ F) :
    torsionPart F = {0} := by
  ext x; rw [mem_torsionPart_iff, Finset.mem_singleton, isOfFinAddOrder_iff_eq_zero]
  exact ⟨And.right, fun hx ↦ ⟨hx.symm ▸ h0, hx⟩⟩

end PuncturedAndTorsion

section IndependentTilesAndPropertyStar

/-- A `k`-tuple `F : Fin k → Finset Γ` of finite subsets of an abelian group `Γ` is an
**independent tuple of tiles** if `0 ∈ F j` for every `j` and every choice of nonzero elements
`v j ∈ (F j)^*` is `ℤ`-linearly independent. -/
@[expose] def IsIndependentTileTuple {Γ : Type*} [AddCommGroup Γ] {k : ℕ}
    (F : Fin k → Finset Γ) : Prop :=
  (∀ j : Fin k, (0 : Γ) ∈ F j) ∧
    ∀ v : Fin k → Γ, (∀ j : Fin k, v j ∈ puncturedTile (F j)) → LinearIndependent ℤ v
theorem isIndependentTileTuple_def {Γ : Type*} [AddCommGroup Γ] {k : ℕ} (F : Fin k → Finset Γ) :
    IsIndependentTileTuple F = ((∀ j : Fin k, (0 : Γ) ∈ F j) ∧
      ∀ v : Fin k → Γ, (∀ j : Fin k, v j ∈ puncturedTile (F j)) → LinearIndependent ℤ v) := by rfl
@[simp, grind =]
theorem isIndependentTileTuple_iff {Γ : Type*} [AddCommGroup Γ] {k : ℕ} {F : Fin k → Finset Γ} :
    IsIndependentTileTuple F ↔ (∀ j : Fin k, (0 : Γ) ∈ F j) ∧
      ∀ v : Fin k → Γ, (∀ j : Fin k, v j ∈ puncturedTile (F j)) → LinearIndependent ℤ v := by
  exact Iff.rfl

/-- For integer vectors `v : ι → (Fin d → ℤ)`, `ℤ`-linear independence is equivalent to `ℝ`-linear
independence after casting coordinates to `ℝ`. -/
theorem linearIndependent_int_iff_real {ι : Type*} {d : ℕ} (v : ι → (Fin d → ℤ)) :
    LinearIndependent ℤ v ↔ LinearIndependent ℝ (fun j i ↦ (v j i : ℝ)) := by
  simpa only [Function.comp_def, eq_intCast] using
    (linearIndependent_algebraMap_comp_iff (R := ℤ) (S := ℝ) (v := v)).symm

/-- On `Fin d → ℤ`, `IsIndependentTileTuple F` is equivalent to `ℝ`-linear independence of all
punctured selections `v j ∈ (F j)^*`. -/
theorem isIndependentTileTuple_iff_real {k d : ℕ} {F : Fin k → Finset (Fin d → ℤ)} :
    IsIndependentTileTuple F ↔ (∀ j : Fin k, (0 : Fin d → ℤ) ∈ F j) ∧
      ∀ v : Fin k → (Fin d → ℤ), (∀ j : Fin k, v j ∈ puncturedTile (F j)) →
        LinearIndependent ℝ (fun j i ↦ (v j i : ℝ)) :=
  isIndependentTileTuple_iff.trans <| and_congr_right fun _ ↦
    forall_congr' fun v ↦ imp_congr_right fun _ ↦ linearIndependent_int_iff_real v

/-- A `(d - 1)`-tuple of tiles `F : Fin (d - 1) → Finset (Fin d → ℤ)` has **property `(⋆)`** if it
is an independent tuple of tiles and whenever two punctured selections `v, w` span the same
`(d - 1)`-dimensional real subspace of `ℝ^d`, they agree in their first `d - 2` coordinates
(`v i = w i` for `i.val < d - 2`). -/
@[expose] def HasPropertyStar {d : ℕ} (F : Fin (d - 1) → Finset (Fin d → ℤ)) : Prop :=
  IsIndependentTileTuple F ∧
    ∀ v w : Fin (d - 1) → (Fin d → ℤ),
      (∀ j, v j ∈ puncturedTile (F j)) → (∀ j, w j ∈ puncturedTile (F j)) →
      Submodule.span ℝ (Set.range (fun j i ↦ (v j i : ℝ))) =
        Submodule.span ℝ (Set.range (fun j i ↦ (w j i : ℝ))) →
      ∀ i : Fin (d - 1), i.val < d - 2 → v i = w i
theorem hasPropertyStar_def {d : ℕ} (F : Fin (d - 1) → Finset (Fin d → ℤ)) :
    HasPropertyStar F = (IsIndependentTileTuple F ∧
      ∀ v w : Fin (d - 1) → (Fin d → ℤ),
        (∀ j, v j ∈ puncturedTile (F j)) → (∀ j, w j ∈ puncturedTile (F j)) →
        Submodule.span ℝ (Set.range (fun j i ↦ (v j i : ℝ))) =
          Submodule.span ℝ (Set.range (fun j i ↦ (w j i : ℝ))) →
        ∀ i : Fin (d - 1), i.val < d - 2 → v i = w i) := by rfl
@[simp, grind =]
theorem hasPropertyStar_iff {d : ℕ} {F : Fin (d - 1) → Finset (Fin d → ℤ)} :
    HasPropertyStar F ↔ IsIndependentTileTuple F ∧
      ∀ v w : Fin (d - 1) → (Fin d → ℤ),
        (∀ j, v j ∈ puncturedTile (F j)) → (∀ j, w j ∈ puncturedTile (F j)) →
        Submodule.span ℝ (Set.range (fun j i ↦ (v j i : ℝ))) =
          Submodule.span ℝ (Set.range (fun j i ↦ (w j i : ℝ))) →
        ∀ i : Fin (d - 1), i.val < d - 2 → v i = w i := by exact Iff.rfl

end IndependentTilesAndPropertyStar

end Papers.arxiv_2301_11255
