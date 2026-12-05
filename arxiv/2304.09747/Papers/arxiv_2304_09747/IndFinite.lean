module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. J. Amsberry, J. A. Bergquist, T. A.
   Horstkamp, M. H. Lee, D. N. Yetter, "Complementation of Subquandles", arXiv:2304.09747 (v1),
   https://arxiv.org/abs/2304.09747, DOI: https://doi.org/10.2140/involve.2025.18.417. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quandle.Constructions
public import Mathlib.Order.Atoms
public import Papers.arxiv_2304_09747.SemiDisjoint

import Mathlib.Data.Finset.Order
import Mathlib.Data.SetLike.Fintype
import Mathlib.Order.Atoms.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Infinite and Ind-Finite Subquandle Lattices (`arXiv:2304.09747v1`, §§3, 3.3, 3.4)

Formalization of the Section 3 lattice preliminaries, Section 3.3 (Infinite Quandles: finite rack
complementation and infinite Takasaki counterexamples), and Section 3.4 (Ind-finite Quandles:
ind-finite quandles and the non-complemented ind-finite Takasaki quandle on
$\mathbb{Q} / \mathbb{Z}$) of K. J. Amsberry, J. A. Bergquist, T. A. Horstkamp, M. H. Lee, and
D. N. Yetter, *Complementation of Subquandles* (`main.tex`), isolated in
`namespace Papers.arxiv_2304_09747`.

Subsets closed under right actions $(x, y) \mapsto x \triangleright^{\pm 1} y$ coincide with those
closed under transposed left actions $(y, x) \mapsto y \triangleleft^{\pm 1} x$, so subrack and
subquandle lattices, joins, meets, maximal elements, complements, finite generation, and
ind-finiteness on `Rack`/`Quandle` coincide identically with the paper, and `Quandle.AddCore A`
($x \triangleleft y = 2x - y$) models $(A, \triangleright_{\mathrm{dih}})$.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (all inside `namespace Papers.arxiv_2304_09747`)

- **Subrack Complementation & Finite Racks**: `Subrack.sup_eq_closure_union`, `Subrack.isCompl_iff`,
  `Subrack.isComplemented_iff`, `Subrack.complementedLattice_iff`, `Subrack.mapOrderIso`,
  `Subrack.exists_le_isCoatom_of_lt_top`, `Subrack.sInf_isCoatom_eq_bot`,
  `Subrack.exists_le_inf_eq_bot_and_sup_eq`, `Subrack.exists_le_isCompl_comap_sup`,
  `Subrack.complementedLattice_of_finite`, `Subrack.complementedLattice_trivial`.
- **Singletons, Maximal Subquandles & Subgroups**:
  `Quandle.singleton_sup_singleton_dihedral_three`, `Subrack.isCoatom_iff`,
  `Subrack.isCoatom_iff_not_exists_lt_lt`, `Subrack.isCompl_singleton_of_isCoatom`,
  `Rack.FinTwoShift`, `Rack.FinTwoShift.not_exists_subrack_coe_eq_singleton`,
  `Rack.exists_finite_rack_not_subrack_singleton`, `Subgroup.isCoatom_iff_closure_union_singleton`,
  `AddSubgroup.isCoatom_iff_closure_union_singleton`.
- **Locally Cyclic & Divisible Takasaki Quandles**: `Quandle.AddCore.addSubgroupSubquandle`,
  `Quandle.AddCore.cosetSubquandle`, `Quandle.AddCore.translateEquiv`,
  `Quandle.AddCore.addSubgroupSubquandle_zmultiples_eq_closure`,
  `Quandle.AddCore.add_mem_of_zero_mem_int`,
  `Quandle.AddCore.exists_eq_addSubgroupSubquandle_of_zero_mem_of_locallyCyclic`,
  `Quandle.AddCore.exists_eq_cosetSubquandle_of_nonempty_of_locallyCyclic`,
  `AddSubgroup.sup_zmultiples_ne_top_of_lt_top_of_divisible`,
  `AddSubgroup.not_isCoatom_of_divisible`,
  `Quandle.AddCore.not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible`,
  `Quandle.AddCore.not_complementedLattice_of_locallyCyclic_of_divisible`,
  `Quandle.AddCore.not_isCoatom_of_locallyCyclic_of_divisible`,
  `Quandle.nonempty_subquandle_addCore_rat_iff_exists_coset`,
  `Quandle.not_isComplemented_singleton_zero_addCore_rat`,
  `Quandle.not_complementedLattice_subrack_addCore_rat`,
  `Quandle.not_isCoatom_subquandle_addCore_rat`,
  `Quandle.nonempty_subquandle_addCore_ratModInt_iff_exists_coset`,
  `Quandle.not_isComplemented_singleton_zero_addCore_ratModInt`,
  `Quandle.not_complementedLattice_subrack_addCore_ratModInt`,
  `Quandle.not_isCoatom_subquandle_addCore_ratModInt`.
- **Ind-Finite Quandles & Factorial Chain**: `Subrack.FG`, `Quandle.IsIndFinite`,
  `Quandle.IsIndFinite.of_directed_family`, `Quandle.IsIndFinite.of_finite`,
  `Quandle.isIndFinite_iff_forall_fg_finite`, `Quandle.infinite_closure_pair_addCore_rat`,
  `Quandle.not_isIndFinite_addCore_rat`, `Quandle.ratModIntFactorialSubquandle`,
  `Quandle.closure_ratModIntFactorial_eq`, `Quandle.finite_ratModIntFactorialSubquandle`,
  `Quandle.monotone_ratModIntFactorialSubquandle`, `Quandle.iUnion_ratModIntFactorialSubquandle`,
  `Quandle.isIndFinite_addCore_ratModInt`, `Quandle.exists_isIndFinite_not_complementedLattice`.

## Source correspondence

`main.tex` (`arXiv:2304.09747v1`):
- §3 intro & Def. 3.1 (ll. 265–272): `Subrack.sup_eq_closure_union`,
  `Quandle.singleton_sup_singleton_dihedral_three`, `Subrack.isCompl_iff`,
  `Subrack.complementedLattice_iff`.
- Thm. 3.2 (ll. 276–279), §3.3 (Infinite Quandles) Thm. 3.18 (ll. 476–483), Cor. 3.19 & l. 489:
  `Subrack.sInf_isCoatom_eq_bot`, `Subrack.exists_le_inf_eq_bot_and_sup_eq`,
  `Subrack.exists_le_isCompl_comap_sup`, `Subrack.complementedLattice_of_finite`,
  `Subrack.complementedLattice_trivial`.
- §3.3 (Infinite Quandles) Thm. 3.20 (ll. 491–493), Def. 3.21, ll. 499–501, Prop. 3.22,
  Lem. 3.23: `Quandle.not_isComplemented_singleton_zero_addCore_rat`,
  `Quandle.not_complementedLattice_subrack_addCore_rat`, `Subrack.isCoatom_iff`,
  `Subrack.isCompl_singleton_of_isCoatom`, `Rack.exists_finite_rack_not_subrack_singleton`,
  `Subgroup.isCoatom_iff_closure_union_singleton`, `Quandle.not_isCoatom_subquandle_addCore_rat`.
- §3.4 (Ind-finite Quandles) Defs. 3.24–3.25, Lem. 3.26, Cor. 3.27, Prop. 3.28 & Prop. 3.29
  (ll. 506–586): `Quandle.IsIndFinite`, `Quandle.isIndFinite_iff_forall_fg_finite`,
  `Quandle.not_isIndFinite_addCore_rat`, `Quandle.isIndFinite_addCore_ratModInt`,
  `Quandle.nonempty_subquandle_addCore_ratModInt_iff_exists_coset`,
  `Quandle.not_complementedLattice_subrack_addCore_ratModInt`,
  `Quandle.not_isCoatom_subquandle_addCore_ratModInt`,
  `Quandle.exists_isIndFinite_not_complementedLattice`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_09747

open scoped Quandles Pointwise

universe u v

/-! ### Complemented Subrack Lattices and Saki--Kiani Finite Rack Theorems (§3, §3.3) -/

namespace Subrack
section LatticeAPI
variable {R R₁ R₂ : Type*} [Rack R] [Rack R₁] [Rack R₂]

/-- Join of two subracks `U` and `V` equals the subrack closure of their set-theoretic union. -/
theorem sup_eq_closure_union (U V : Subrack R) :
    U ⊔ V = _root_.Subrack.closure ((U : Set R) ∪ V) := by
  rw [(_root_.Subrack.gi R).gc.l_sup, _root_.Subrack.closure_eq, _root_.Subrack.closure_eq]
/-- Two subracks `U` and `V` are lattice complements iff `U ⊔ V = ⊤` and `U ⊓ V = ⊥`. -/
theorem isCompl_iff {U V : Subrack R} : IsCompl U V ↔ U ⊔ V = ⊤ ∧ U ⊓ V = ⊥ := by
  rw [_root_.isCompl_iff, disjoint_iff, codisjoint_iff, and_comm]
/-- A subrack `U` is complemented in `Subrack R` iff some `V` satisfies `U ⊔ V = ⊤` and
`U ⊓ V = ⊥`. -/
theorem isComplemented_iff {U : Subrack R} :
    IsComplemented U ↔ ∃ V : Subrack R, U ⊔ V = ⊤ ∧ U ⊓ V = ⊥ :=
  exists_congr fun _ ↦ isCompl_iff
/-- The subrack lattice `Subrack R` is complemented iff every `U : Subrack R` admits `V : Subrack R`
with `U ⊔ V = ⊤` and `U ⊓ V = ⊥`. -/
theorem complementedLattice_iff :
    ComplementedLattice (Subrack R) ↔ ∀ U : Subrack R, ∃ V : Subrack R, U ⊔ V = ⊤ ∧ U ⊓ V = ⊥ :=
  (_root_.complementedLattice_iff (Subrack R)).trans (forall_congr' fun _ ↦ isComplemented_iff)

/-- Every rack isomorphism `e : R₁ ≃◃ R₂` induces an order isomorphism `Subrack R₁ ≃o Subrack R₂`
by direct image. -/
@[expose] def mapOrderIso (e : R₁ ≃◃ R₂) : Subrack R₁ ≃o Subrack R₂ where
  toFun U := U.map e.toShelfHom
  invFun V := V.map e.symm.toShelfHom
  left_inv U := by
    ext x; simp only [_root_.Subrack.mem_map, ShelfEquiv.coe_toShelfHom, exists_exists_and_eq_and,
      ShelfEquiv.symm_apply_apply, exists_eq_right]
  right_inv V := by
    ext y; simp only [_root_.Subrack.mem_map, ShelfEquiv.coe_toShelfHom, exists_exists_and_eq_and,
      ShelfEquiv.apply_symm_apply, exists_eq_right]
  map_rel_iff' {U V} :=
    ⟨fun h x hx ↦ by obtain ⟨z, hz, hzeq⟩ := h ⟨x, hx, rfl⟩; rwa [← e.injective hzeq],
     fun h y hy ↦ by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, h hx, rfl⟩⟩

@[simp, grind =] theorem mapOrderIso_apply (e : R₁ ≃◃ R₂) (U : Subrack R₁) :
    mapOrderIso e U = U.map e.toShelfHom := rfl
@[simp, grind =] theorem mapOrderIso_symm_apply (e : R₁ ≃◃ R₂) (V : Subrack R₂) :
    (mapOrderIso e).symm V = V.map e.symm.toShelfHom := rfl

private lemma mem_sInf_isCoatom_iff_apply (e : R ≃◃ R) (x : R) :
    e x ∈ sInf {M : Subrack R | IsCoatom M} ↔ x ∈ sInf {M : Subrack R | IsCoatom M} := by
  simp only [_root_.Subrack.mem_sInf, Set.mem_ofPred_eq]
  refine ⟨fun h M hM ↦ ?_, fun h M hM ↦ ?_⟩
  · obtain ⟨z, hz, hzeq⟩ := h (mapOrderIso e M) ((OrderIso.isCoatom_iff (mapOrderIso e) M).mpr hM)
    rwa [← e.injective hzeq]
  · obtain ⟨y, hy, hyeq⟩ := h ((mapOrderIso e).symm M)
      ((OrderIso.isCoatom_iff (mapOrderIso e).symm M).mpr hM)
    exact (e.symm_apply_eq.mp hyeq) ▸ hy
end LatticeAPI

section FiniteRack
variable {R : Type*} [Rack R] [Finite R]

/-- Every proper subrack `U < ⊤` of a finite rack `R` is contained in a maximal subrack of `R`. -/
theorem exists_le_isCoatom_of_lt_top {U : Subrack R} (hU : U < ⊤) :
    ∃ M : Subrack R, IsCoatom M ∧ U ≤ M :=
  (eq_top_or_exists_le_coatom U).resolve_left hU.ne

/-- The intersection of all maximal subracks of a finite rack `R` is empty (`⊥`). -/
theorem sInf_isCoatom_eq_bot : sInf {M : Subrack R | IsCoatom M} = ⊥ := by
  let Φ : Subrack R := sInf {M : Subrack R | IsCoatom M}
  change Φ = ⊥; rw [eq_bot_iff]; intro y₀ hy₀
  have hact (x y : R) : x ◃ y ∈ Φ ↔ y ∈ Φ :=
    mem_sInf_isCoatom_iff_apply (_root_.Rack.innerAut x) y
  have hinvAct (x y : R) : x ◃⁻¹ y ∈ Φ ↔ y ∈ Φ :=
    mem_sInf_isCoatom_iff_apply (_root_.Rack.innerAut x)⁻¹ y
  let C : Subrack R :=
    ⟨⟨(Φ : Set R)ᶜ, fun _ hy hxy ↦ hy ((hact _ _).mp hxy)⟩,
      fun _ hy hxy ↦ hy ((hinvAct _ _).mp hxy)⟩
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ (htop ▸ _root_.Subrack.mem_top y₀ : y₀ ∈ C) hy₀
  obtain ⟨M, hM, hCM⟩ := (eq_top_or_exists_le_coatom C).resolve_left hC_ne_top
  refine hM.1 (top_le_iff.mp fun z _ ↦ ?_)
  by_cases hz : z ∈ Φ
  · exact (sInf_le hM : Φ ≤ M) hz
  · exact hCM hz

/-- For any two subracks `R₁` and `R₂` of a finite rack `R`, there exists a subrack `K ≤ R₂`
such that `R₁ ⊓ K = ⊥` and `R₁ ⊔ K = R₁ ⊔ R₂`. -/
theorem exists_le_inf_eq_bot_and_sup_eq (R₁ R₂ : Subrack R) :
    ∃ K : Subrack R, K ≤ R₂ ∧ R₁ ⊓ K = ⊥ ∧ R₁ ⊔ K = R₁ ⊔ R₂ := by
  let 𝒮 : Set (Subrack R) := {K : Subrack R | K ≤ R₂ ∧ R₁ ⊔ K = R₁ ⊔ R₂}
  obtain ⟨K, ⟨hKR₂, hsupK⟩, hminK⟩ := 𝒮.toFinite.exists_minimal ⟨R₂, le_rfl, rfl⟩
  refine ⟨K, hKR₂, eq_bot_iff.mpr fun x hx ↦ ?_, hsupK⟩
  obtain ⟨hx₁, hxK⟩ := _root_.Subrack.mem_inf.mp hx
  have hx_not_sInf : (⟨x, hxK⟩ : K) ∉ sInf {M₀ : Subrack K | IsCoatom M₀} := by
    rw [sInf_isCoatom_eq_bot]; exact _root_.Subrack.notMem_bot _
  rw [_root_.Subrack.mem_sInf] at hx_not_sInf; push Not at hx_not_sInf
  obtain ⟨M₀, hM₀, hxM₀⟩ := hx_not_sInf
  let M : Subrack R := M₀.map K.subtype
  have hMK : M ≤ K := by rintro y ⟨u, _, rfl⟩; exact u.2
  have hx_not_M : x ∉ M := by
    rintro ⟨u, huM₀, hueq⟩; exact hxM₀ ((Subtype.ext hueq : u = ⟨x, hxK⟩) ▸ huM₀)
  let N₀ : Subrack K := (R₁ ⊔ M).comap K.subtype
  have hM₀N₀ : M₀ ≤ N₀ := fun u hu ↦ (le_sup_right : M ≤ R₁ ⊔ M) ⟨u, hu, rfl⟩
  have hxN₀ : (⟨x, hxK⟩ : K) ∈ N₀ := (le_sup_left : R₁ ≤ R₁ ⊔ M) hx₁
  have hN₀_top : N₀ = ⊤ := hM₀.2 N₀ (lt_of_le_of_ne hM₀N₀ fun hEq ↦ hxM₀ (hEq ▸ hxN₀))
  have hK_le : K ≤ R₁ ⊔ M := fun y hy ↦
    (hN₀_top ▸ _root_.Subrack.mem_top (⟨y, hy⟩ : K) : (⟨y, hy⟩ : K) ∈ N₀)
  have hsupM : R₁ ⊔ M = R₁ ⊔ R₂ :=
    le_antisymm ((sup_le_sup_left hMK R₁).trans_eq hsupK) (hsupK ▸ sup_le le_sup_left hK_le)
  exact hx_not_M (hminK ⟨hMK.trans hKR₂, hsupM⟩ hMK hxK)

/-- For any two subracks `R₁` and `R₂` of a finite rack `R`, the pullback of `R₁` to `R₁ ⊔ R₂` is
complemented in `Subrack (R₁ ⊔ R₂)` by the pullback of a subrack `K ≤ R₂`. -/
theorem exists_le_isCompl_comap_sup (R₁ R₂ : Subrack R) :
    ∃ K : Subrack R,
      K ≤ R₂ ∧ IsCompl (R₁.comap (R₁ ⊔ R₂).subtype) (K.comap (R₁ ⊔ R₂).subtype) := by
  obtain ⟨K, hKR₂, hinf, hsup⟩ := exists_le_inf_eq_bot_and_sup_eq R₁ R₂
  refine ⟨K, hKR₂, isCompl_iff.mpr ⟨?_, eq_bot_iff.mpr fun u hu ↦ ?_⟩⟩
  · let J : Subrack R := R₁ ⊔ R₂
    let U' : Subrack J := R₁.comap J.subtype ⊔ K.comap J.subtype
    have hR₁_le : R₁ ≤ U'.map J.subtype := fun x hx ↦
      ⟨⟨x, (le_sup_left : R₁ ≤ J) hx⟩, (le_sup_left : R₁.comap J.subtype ≤ U') hx, rfl⟩
    have hK_le : K ≤ U'.map J.subtype := fun x hx ↦
      ⟨⟨x, (hKR₂.trans le_sup_right) hx⟩, (le_sup_right : K.comap J.subtype ≤ U') hx, rfl⟩
    have hJ_le : J ≤ U'.map J.subtype := by
      change R₁ ⊔ R₂ ≤ U'.map J.subtype; rw [← hsup]; exact sup_le hR₁_le hK_le
    refine eq_top_iff.mpr fun u _ ↦ ?_
    obtain ⟨v, hv, hveq⟩ := hJ_le u.2; exact (Subtype.ext hveq : v = u) ▸ hv
  · obtain ⟨hu₁, huK⟩ := _root_.Subrack.mem_inf.mp hu
    have hmem : (u : R) ∈ R₁ ⊓ K := _root_.Subrack.mem_inf.mpr ⟨hu₁, huK⟩
    rw [hinf] at hmem; exact False.elim hmem

variable (R) in
/-- The subrack lattice `Subrack R` of every finite rack `R` is complemented. -/
theorem complementedLattice_of_finite : ComplementedLattice (Subrack R) := by
  rw [complementedLattice_iff]; intro U
  obtain ⟨K, _, hinf, hsup⟩ := exists_le_inf_eq_bot_and_sup_eq U ⊤
  rw [sup_top_eq] at hsup; exact ⟨K, hsup, hinf⟩
end FiniteRack

/-- Every trivial rack `Shelf.Trivial X` (including infinite carriers `X`) has a complemented
subrack lattice, as every set-theoretic complement of a subrack is again a subrack. -/
theorem complementedLattice_trivial {X : Type*} :
    ComplementedLattice (Subrack (Shelf.Trivial X)) := by
  rw [complementedLattice_iff]; intro U
  let C : Subrack (Shelf.Trivial X) :=
    ⟨⟨(U : Set (Shelf.Trivial X))ᶜ, fun _ hy ↦ hy⟩, fun _ hy ↦ hy⟩
  refine ⟨C, eq_top_iff.mpr fun x _ ↦ ?_,
    eq_bot_iff.mpr fun x hx ↦ (_root_.Subrack.mem_inf.mp hx).2 (_root_.Subrack.mem_inf.mp hx).1⟩
  by_cases hx : x ∈ U
  · exact (le_sup_left : U ≤ U ⊔ C) hx
  · exact (le_sup_right : C ≤ U ⊔ C) hx

/-! ### Singletons, Maximal Subquandles, and Maximal Subgroups (§3, §3.3) -/

section SingletonAndCoatom
variable {Q R : Type*} [Quandle Q] [Rack R]

/-- A subrack `M` of `R` is maximal (`IsCoatom M`) iff `M < ⊤` and `⊤` is the unique proper
extension of `M`. -/
theorem isCoatom_iff {M : Subrack R} : IsCoatom M ↔ M < ⊤ ∧ ∀ N : Subrack R, M < N → N = ⊤ := by
  rw [IsCoatom, lt_top_iff_ne_top]

/-- A subrack `M` of `R` is maximal (`IsCoatom M`) iff `M < ⊤` and there is no subrack `N` strictly
between `M` and `⊤`. -/
theorem isCoatom_iff_not_exists_lt_lt {M : Subrack R} :
    IsCoatom M ↔ M < ⊤ ∧ ¬ ∃ N : Subrack R, M < N ∧ N < ⊤ := by
  rw [isCoatom_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ⟨N, hMN, hN⟩ ↦ hN.ne (h N hMN), fun h N hMN ↦ ?_⟩
  by_contra hN; exact h ⟨N, hMN, lt_top_iff_ne_top.mpr hN⟩

/-- Every maximal subquandle `M` of a quandle `Q` is complemented by `Subrack.singleton x` for each
`x ∉ M`. -/
theorem isCompl_singleton_of_isCoatom {M : Subquandle Q} (hM : IsCoatom M) {x : Q} (hx : x ∉ M) :
    IsCompl M (singleton x) := by
  refine isCompl_iff.mpr ⟨hM.2 (M ⊔ singleton x) (lt_of_le_of_ne le_sup_left fun hEq ↦ hx ?_),
    eq_bot_iff.mpr fun y hy ↦ ?_⟩
  · rw [hEq]; exact (le_sup_right : singleton x ≤ M ⊔ singleton x) (mem_singleton.mpr rfl)
  · obtain ⟨hyM, hyx⟩ := _root_.Subrack.mem_inf.mp hy
    exact False.elim (hx (mem_singleton.mp hyx ▸ hyM))
end SingletonAndCoatom
end Subrack

namespace Quandle
/-- In the three-element dihedral (Tait) quandle `Quandle.Dihedral 3`, the join of the singleton
subquandles `{0}` and `{1}` is `⊤`, whereas their set-theoretic union `{0} ∪ {1}` is not a
subquandle. -/
theorem singleton_sup_singleton_dihedral_three :
    Subrack.singleton (_root_.Quandle.Dihedral.ofZMod (0 : ZMod 3)) ⊔
        Subrack.singleton (_root_.Quandle.Dihedral.ofZMod (1 : ZMod 3)) = ⊤ ∧
      ¬ ∃ U : Subquandle (_root_.Quandle.Dihedral 3),
        (U : Set (_root_.Quandle.Dihedral 3)) =
          ({_root_.Quandle.Dihedral.ofZMod (0 : ZMod 3)} : Set (_root_.Quandle.Dihedral 3)) ∪
            {_root_.Quandle.Dihedral.ofZMod 1} := by
  let J := Subrack.singleton (_root_.Quandle.Dihedral.ofZMod (0 : ZMod 3)) ⊔
    Subrack.singleton (_root_.Quandle.Dihedral.ofZMod (1 : ZMod 3))
  refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, ?_⟩
  · have h0 : _root_.Quandle.Dihedral.ofZMod (0 : ZMod 3) ∈ J :=
      (le_sup_left : Subrack.singleton _ ≤ J) (Subrack.mem_singleton.mpr rfl)
    have h1 : _root_.Quandle.Dihedral.ofZMod (1 : ZMod 3) ∈ J :=
      (le_sup_right : Subrack.singleton _ ≤ J) (Subrack.mem_singleton.mpr rfl)
    have h2 : _root_.Quandle.Dihedral.ofZMod (2 : ZMod 3) ∈ J := by
      have hact := J.act_mem h0 h1
      rwa [_root_.Quandle.Dihedral.ofZMod_act, (by decide : (2 : ZMod 3) * 0 - 1 = 2)] at hact
    rcases (by decide : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2)
        (_root_.Quandle.Dihedral.toZMod x) with h | h | h <;>
      rwa [← _root_.Quandle.Dihedral.ofZMod_toZMod x, h]
  · rintro ⟨U, hU⟩
    have h0 : _root_.Quandle.Dihedral.ofZMod (0 : ZMod 3) ∈ U := by
      change _root_.Quandle.Dihedral.ofZMod (0 : ZMod 3) ∈ (U : Set (_root_.Quandle.Dihedral 3))
      rw [hU]; exact Or.inl rfl
    have h1 : _root_.Quandle.Dihedral.ofZMod (1 : ZMod 3) ∈ U := by
      change _root_.Quandle.Dihedral.ofZMod (1 : ZMod 3) ∈ (U : Set (_root_.Quandle.Dihedral 3))
      rw [hU]; exact Or.inr rfl
    have h2 : _root_.Quandle.Dihedral.ofZMod (0 : ZMod 3) ◃
        _root_.Quandle.Dihedral.ofZMod (1 : ZMod 3) ∈
        (U : Set (_root_.Quandle.Dihedral 3)) := U.act_mem h0 h1
    rw [hU, _root_.Quandle.Dihedral.ofZMod_act] at h2
    rcases h2 with h20 | h21 <;>
      exact absurd (congrArg _root_.Quandle.Dihedral.toZMod ‹_›) (by decide)
end Quandle

namespace Rack
/-- Two-element shift rack on `Fin 2` with `x ◃ y = y + 1` and `x ◃⁻¹ y = y - 1`, witnessing that
finite racks need not admit singleton subracks. -/
@[ext] structure FinTwoShift where
  /-- Wraps an element of `Fin 2` into `Rack.FinTwoShift`. -/
  ofFin ::
  /-- Extracts the underlying `Fin 2` coordinate of `Rack.FinTwoShift`. -/
  val : Fin 2

namespace FinTwoShift
/-- Canonical bijection between `Rack.FinTwoShift` and `Fin 2`. -/
def equiv : FinTwoShift ≃ Fin 2 := ⟨val, ofFin, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Canonical `Fintype` structure on `Rack.FinTwoShift`. -/
instance instFintype : Fintype FinTwoShift := Fintype.ofEquiv (Fin 2) equiv.symm
/-- Shift rack structure on `Rack.FinTwoShift` with `x ◃ y = y + 1`. -/
instance instRack : Rack FinTwoShift where
  act _ y := ⟨y.val + 1⟩; self_distrib := rfl; invAct _ y := ⟨y.val - 1⟩
  left_inv _ y := FinTwoShift.ext (add_sub_cancel_right y.val 1)
  right_inv _ y := FinTwoShift.ext (sub_add_cancel y.val 1)

@[simp, grind =] theorem val_act (x y : FinTwoShift) : (x ◃ y).val = y.val + 1 := rfl
@[simp, grind =] theorem val_invAct (x y : FinTwoShift) : (x ◃⁻¹ y).val = y.val - 1 := rfl
/-- No singleton `{x}` in `Rack.FinTwoShift` is the underlying set of a subrack. -/
theorem not_exists_subrack_coe_eq_singleton (x : FinTwoShift) :
    ¬ ∃ U : Subrack FinTwoShift, (U : Set FinTwoShift) = {x} := by
  rintro ⟨U, hU⟩
  have hx : x ∈ U := by change x ∈ (U : Set FinTwoShift); rw [hU]; rfl
  have hxx : x ◃ x ∈ (U : Set FinTwoShift) := U.act_mem hx hx
  rw [hU, Set.mem_singleton_iff] at hxx
  have hval : x.val + 1 = x.val := congrArg FinTwoShift.val hxx
  revert hval; generalize x.val = a; revert a; decide
end FinTwoShift

/-- There exists a finite rack `R` and an element `x : R` such that `{x}` is not a subrack of
`R`. -/
theorem exists_finite_rack_not_subrack_singleton :
    ∃ (R : Type) (_ : Rack R) (_ : Finite R) (x : R), ¬ ∃ U : Subrack R, (U : Set R) = {x} :=
  ⟨FinTwoShift, inferInstance, inferInstance, ⟨0⟩,
    FinTwoShift.not_exists_subrack_coe_eq_singleton ⟨0⟩⟩
end Rack

/-- A proper subgroup `M < ⊤` of a group `G` is maximal (`IsCoatom M`) iff `Subgroup.closure` of
`(M : Set G) ∪ {x}` equals `⊤` for every `x ∉ M`. -/
@[to_additive AddSubgroup.isCoatom_iff_closure_union_singleton /-- A proper additive subgroup
`M < ⊤` of an additive group `G` is maximal (`IsCoatom M`) iff `AddSubgroup.closure` of
`(M : Set G) ∪ {x}` equals `⊤` for every `x ∉ M`. -/]
theorem Subgroup.isCoatom_iff_closure_union_singleton {G : Type*} [Group G] {M : Subgroup G}
    (hM : M < ⊤) : IsCoatom M ↔ ∀ x : G, x ∉ M → Subgroup.closure ((M : Set G) ∪ {x}) = ⊤ := by
  refine ⟨fun hmax x hx ↦ ?_, fun hgen ↦ ⟨hM.ne, fun N hMN ↦ ?_⟩⟩
  · have hle : M ≤ Subgroup.closure ((M : Set G) ∪ {x}) :=
      fun m hm ↦ Subgroup.subset_closure (Or.inl hm)
    exact hmax.2 _ (lt_of_le_of_ne hle fun hEq ↦ hx (hEq ▸ Subgroup.subset_closure (Or.inr rfl)))
  · obtain ⟨x, hxN, hxM⟩ := Set.not_subset.mp (not_le_of_gt hMN)
    have hsub : ((M : Set G) ∪ {x}) ⊆ N :=
      Set.union_subset hMN.le (Set.singleton_subset_iff.mpr hxN)
    exact top_le_iff.mp (hgen x hxM ▸ (Subgroup.closure_le N).mpr hsub)

/-! ### Locally Cyclic and Divisible Takasaki Quandles (`AddCore ℚ` and `AddCore (ℚ / ℤ)`) -/

/-- No proper additive subgroup `H < ⊤` of a divisible additive commutative group `A`
can satisfy `H ⊔ AddSubgroup.zmultiples x₀ = ⊤`. -/
theorem AddSubgroup.sup_zmultiples_ne_top_of_lt_top_of_divisible {A : Type*} [AddCommGroup A]
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y)
    {H : AddSubgroup A} (hH : H < ⊤) (x₀ : A) : H ⊔ AddSubgroup.zmultiples x₀ ≠ ⊤ := by
  intro hsup; obtain ⟨w, _, hwH⟩ := Set.not_subset.mp (not_le_of_gt hH)
  let π : A →+ A ⧸ H := QuotientAddGroup.mk' H; let g : A ⧸ H := π x₀
  have hH_le : H ≤ (AddSubgroup.zmultiples g).comap π := fun h hh ↦ by
    change π h ∈ AddSubgroup.zmultiples g
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff h).mpr hh]
    exact (AddSubgroup.zmultiples g).zero_mem
  have hz_le : AddSubgroup.zmultiples x₀ ≤ (AddSubgroup.zmultiples g).comap π :=
    AddSubgroup.zmultiples_le.mpr (AddSubgroup.mem_zmultiples g)
  have hcomap_top : (⊤ : AddSubgroup A) ≤ (AddSubgroup.zmultiples g).comap π :=
    hsup ▸ sup_le hH_le hz_le
  have hcyc (b : A ⧸ H) : b ∈ AddSubgroup.zmultiples g := by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H b; exact hcomap_top trivial
  have hπw_ne : π w ≠ 0 := fun h0 ↦ hwH ((QuotientAddGroup.eq_zero_iff w).mp h0)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc (π w))
    rw [hg0, zsmul_zero] at hk; exact hπw_ne hk.symm
  obtain ⟨z₂, hz₂⟩ := hdiv x₀ 2 (by decide)
  have h2u : (2 : ℕ) • π z₂ = g := by rw [← map_nsmul, hz₂]
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc (π z₂))
  have h2kg : (2 * k - 1 : ℤ) • g = 0 := by
    rw [sub_zsmul, one_zsmul, mul_zsmul, hk, two_zsmul, ← two_nsmul, h2u]; abel
  let m : ℕ := (2 * k - 1).natAbs
  have hm_ne : m ≠ 0 := Int.natAbs_ne_zero.mpr (by omega)
  have hmg : m • g = 0 := by
    rcases Int.natAbs_eq (2 * k - 1) with hm_eq | hm_eq
    · have hcast : (m : ℤ) • g = 0 := hm_eq ▸ h2kg; rwa [natCast_zsmul] at hcast
    · have hcast : (-(m : ℤ)) • g = 0 := hm_eq ▸ h2kg
      rwa [neg_zsmul, natCast_zsmul, neg_eq_zero] at hcast
  obtain ⟨zm, hzm⟩ := hdiv x₀ m hm_ne
  have hmv : m • π zm = g := by rw [← map_nsmul, hzm]
  obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp (hcyc (π zm))
  have hmv0 : m • π zm = 0 := by
    rw [← hr, ← natCast_zsmul, ← mul_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hmg, zsmul_zero]
  exact hg_ne (hmv.symm.trans hmv0)

/-- A divisible additive commutative group `A` has no maximal additive subgroups. -/
theorem AddSubgroup.not_isCoatom_of_divisible {A : Type*} [AddCommGroup A]
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y) (H : AddSubgroup A) : ¬ IsCoatom H := by
  intro hH; have hlt : H < ⊤ := hH.lt_top
  obtain ⟨x₀, _, hx₀H⟩ := Set.not_subset.mp (not_le_of_gt hlt)
  have hcl := (AddSubgroup.isCoatom_iff_closure_union_singleton hlt).mp hH x₀ hx₀H
  have hsub : ((H : Set A) ∪ {x₀}) ⊆ (H ⊔ AddSubgroup.zmultiples x₀ : AddSubgroup A) :=
    Set.union_subset (le_sup_left : H ≤ H ⊔ AddSubgroup.zmultiples x₀)
      (Set.singleton_subset_iff.mpr ((le_sup_right : AddSubgroup.zmultiples x₀ ≤ _)
        (AddSubgroup.mem_zmultiples x₀)))
  have hsup_top : H ⊔ AddSubgroup.zmultiples x₀ = ⊤ :=
    top_le_iff.mp (hcl ▸ (AddSubgroup.closure_le (H ⊔ AddSubgroup.zmultiples x₀)).mpr hsub)
  exact AddSubgroup.sup_zmultiples_ne_top_of_lt_top_of_divisible hdiv hlt x₀ hsup_top

namespace Quandle.AddCore
section CosetSubquandles
variable {A : Type*} [AddCommGroup A]

/-- Every additive subgroup `H : AddSubgroup A` defines a subquandle of `Quandle.AddCore A`. -/
def addSubgroupSubquandle (H : AddSubgroup A) : Subquandle (_root_.Quandle.AddCore A) where
  carrier := {x : _root_.Quandle.AddCore A | x.val ∈ H}
  act_mem' hx hy := H.add_mem (H.sub_mem hx hy) hx
  invAct_mem' hx hy := H.add_mem (H.sub_mem hx hy) hx

@[simp, grind =] theorem mem_addSubgroupSubquandle {H : AddSubgroup A}
    {x : _root_.Quandle.AddCore A} :
    x ∈ addSubgroupSubquandle H ↔ x.val ∈ H := Iff.rfl

/-- Every additive coset `x₀ +ᵥ (H : Set A)` defines a subquandle of `Quandle.AddCore A`. -/
def cosetSubquandle (x₀ : A) (H : AddSubgroup A) : Subquandle (_root_.Quandle.AddCore A) where
  carrier := {x : _root_.Quandle.AddCore A | x.val ∈ x₀ +ᵥ (H : Set A)}
  act_mem' {x y} := fun ⟨h₁, hh₁, h₁eq⟩ ⟨h₂, hh₂, h₂eq⟩ ↦
    ⟨h₁ - h₂ + h₁, H.add_mem (H.sub_mem hh₁ hh₂) hh₁, by
      change x₀ + (h₁ - h₂ + h₁) = (x ◃ y).val
      rw [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal, ← h₁eq, ← h₂eq]
      dsimp [VAdd.vadd]; abel⟩
  invAct_mem' {x y} := fun ⟨h₁, hh₁, h₁eq⟩ ⟨h₂, hh₂, h₂eq⟩ ↦
    ⟨h₁ - h₂ + h₁, H.add_mem (H.sub_mem hh₁ hh₂) hh₁, by
      change x₀ + (h₁ - h₂ + h₁) = (x ◃⁻¹ y).val
      rw [_root_.Quandle.AddCore.invAct_eq, _root_.Quandle.AddCore.val_ofVal, ← h₁eq, ← h₂eq]
      dsimp [VAdd.vadd]; abel⟩

@[simp, grind =] theorem mem_cosetSubquandle {x₀ : A} {H : AddSubgroup A}
    {x : _root_.Quandle.AddCore A} :
    x ∈ cosetSubquandle x₀ H ↔ x.val ∈ x₀ +ᵥ (H : Set A) := Iff.rfl
/-- Membership in `Quandle.AddCore.cosetSubquandle x₀ H` is equivalent to `x.val - x₀ ∈ H`. -/
theorem mem_cosetSubquandle_iff_sub_mem {x₀ : A} {H : AddSubgroup A}
    {x : _root_.Quandle.AddCore A} :
    x ∈ cosetSubquandle x₀ H ↔ x.val - x₀ ∈ H := by
  rw [mem_cosetSubquandle, Set.mem_vadd_set]
  refine ⟨?_, fun h ↦ ⟨x.val - x₀, h, add_sub_cancel x₀ x.val⟩⟩
  rintro ⟨u, hu, hueq⟩; change x₀ + u = x.val at hueq; rwa [← hueq, add_sub_cancel_left]
@[simp] theorem cosetSubquandle_zero (H : AddSubgroup A) :
    cosetSubquandle (0 : A) H = addSubgroupSubquandle H := by ext x; simp

/-- Translation by `-x₀` as a quandle automorphism of `Quandle.AddCore A`. -/
@[expose] def translateEquiv (x₀ : A) : _root_.Quandle.AddCore A ≃◃ _root_.Quandle.AddCore A where
  toFun x := _root_.Quandle.AddCore.ofVal (x.val - x₀)
  invFun y := _root_.Quandle.AddCore.ofVal (y.val + x₀)
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_act' := by
    intro x y; ext
    simp only [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal]; abel

@[simp, grind =] theorem translateEquiv_apply (x₀ : A) (x : _root_.Quandle.AddCore A) :
    translateEquiv x₀ x = _root_.Quandle.AddCore.ofVal (x.val - x₀) := rfl
@[simp, grind =] theorem translateEquiv_symm_apply (x₀ : A) (y : _root_.Quandle.AddCore A) :
    (translateEquiv x₀).symm y = _root_.Quandle.AddCore.ofVal (y.val + x₀) := rfl

private lemma zsmul_mem_of_zero_and_mem {U : Subquandle (_root_.Quandle.AddCore A)}
    (h0 : _root_.Quandle.AddCore.ofVal 0 ∈ U)
    {g : A} (hg : _root_.Quandle.AddCore.ofVal g ∈ U) (k : ℤ) :
    _root_.Quandle.AddCore.ofVal (k • g) ∈ U := by
  have hnat (m : ℕ) : _root_.Quandle.AddCore.ofVal (m • g) ∈ U ∧
      _root_.Quandle.AddCore.ofVal ((m + 1) • g) ∈ U := by
    induction m with
    | zero => simpa using ⟨h0, hg⟩
    | succ m ih =>
      refine ⟨ih.2, ?_⟩; have hstep := U.act_mem ih.2 ih.1
      have heq : (m + 1) • g - m • g + (m + 1) • g = (m + 2) • g := by
        simp only [add_nsmul, one_nsmul]; abel
      rwa [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal,
        _root_.Quandle.AddCore.val_ofVal, heq] at hstep
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · simpa only [natCast_zsmul] using (hnat m).1
  · have hneg := U.act_mem h0 (hnat m).1
    rw [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal,
      _root_.Quandle.AddCore.val_ofVal, zero_sub, add_zero] at hneg
    rwa [neg_zsmul, natCast_zsmul]

/-- In any additive commutative group `A`, the subquandle of `Quandle.AddCore A` corresponding to
`AddSubgroup.zmultiples g` coincides with the subquandle generated by `{ofVal 0, ofVal g}`. -/
theorem addSubgroupSubquandle_zmultiples_eq_closure (g : A) :
    addSubgroupSubquandle (AddSubgroup.zmultiples g) =
      _root_.Subrack.closure
        ({_root_.Quandle.AddCore.ofVal 0, _root_.Quandle.AddCore.ofVal g} :
          Set (_root_.Quandle.AddCore A)) := by
  refine le_antisymm (fun x hx ↦ ?_) (_root_.Subrack.closure_le.mpr ?_)
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact _root_.Quandle.AddCore.ext hk ▸ zsmul_mem_of_zero_and_mem
      (_root_.Subrack.subset_closure (Or.inl rfl))
      (_root_.Subrack.subset_closure (Or.inr rfl)) k
  · rintro x (rfl | rfl)
    · exact (AddSubgroup.zmultiples g).zero_mem
    · exact AddSubgroup.mem_zmultiples g
end CosetSubquandles

/-- Every subquandle `V` of `Quandle.AddCore ℤ` containing `ofVal 0` is closed under integer
addition. -/
theorem add_mem_of_zero_mem_int {V : Subquandle (_root_.Quandle.AddCore ℤ)}
    (h0 : _root_.Quandle.AddCore.ofVal 0 ∈ V)
    {a b : ℤ} (ha : _root_.Quandle.AddCore.ofVal a ∈ V) (hb : _root_.Quandle.AddCore.ofVal b ∈ V) :
    _root_.Quandle.AddCore.ofVal (a + b) ∈ V := by
  classical
  have hneg {x : ℤ} (hx : _root_.Quandle.AddCore.ofVal x ∈ V) :
      _root_.Quandle.AddCore.ofVal (-x) ∈ V := by
    simpa [_root_.Quandle.AddCore.act_eq] using V.act_mem h0 hx
  by_cases hpos : ∃ m : ℕ, 0 < m ∧ _root_.Quandle.AddCore.ofVal (m : ℤ) ∈ V
  · let d : ℕ := Nat.find hpos; obtain ⟨hd_pos, hd_mem⟩ := Nat.find_spec hpos
    have hd_min {m : ℕ} (hm_lt : m < d) (hm_pos : 0 < m)
      : _root_.Quandle.AddCore.ofVal (m : ℤ) ∉ V :=
      fun hm_mem ↦ Nat.find_min hpos hm_lt ⟨hm_pos, hm_mem⟩
    have hdvd (n : ℤ) (hn : _root_.Quandle.AddCore.ofVal n ∈ V) : ∃ q : ℤ, n = q * (d : ℤ) := by
      let q : ℤ := n / (d : ℤ); let r : ℤ := n % (d : ℤ)
      have hdiv_eq : (d : ℤ) * q + r = n := Int.mul_ediv_add_emod n (d : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg n (by positivity)
      have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos n (by positivity)
      have hr_zero : r = 0 := by
        by_contra hr_ne; let k : ℤ := q / 2
        rcases (by omega : q = 2 * k ∨ q = 2 * k + 1) with hq_even | hq_odd
        · have hact := V.act_mem (zsmul_mem_of_zero_and_mem h0 hd_mem k) hn
          have hval : (_root_.Quandle.AddCore.ofVal (k • (d : ℤ)) ◃
              _root_.Quandle.AddCore.ofVal n) = _root_.Quandle.AddCore.ofVal (-r) := by
            ext
            simp only [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal,
              zsmul_eq_mul, Int.cast_id]
            rw [← hdiv_eq, hq_even]; ring
          rw [hval] at hact
          have hr_mem : _root_.Quandle.AddCore.ofVal r ∈ V := by
            simpa only [neg_neg] using hneg hact
          exact hd_min (by omega) (by omega) ((Int.toNat_of_nonneg hr_nonneg).symm ▸ hr_mem)
        · have hact := V.act_mem (zsmul_mem_of_zero_and_mem h0 hd_mem (k + 1)) hn
          have hval : (_root_.Quandle.AddCore.ofVal ((k + 1) • (d : ℤ)) ◃
              _root_.Quandle.AddCore.ofVal n) = _root_.Quandle.AddCore.ofVal ((d : ℤ) - r) := by
            ext
            simp only [_root_.Quandle.AddCore.act_eq, _root_.Quandle.AddCore.val_ofVal,
              zsmul_eq_mul, Int.cast_id]
            rw [← hdiv_eq, hq_odd]; ring
          rw [hval] at hact
          have hm_eq : (((d : ℤ) - r).toNat : ℤ) = (d : ℤ) - r := Int.toNat_of_nonneg (by omega)
          exact hd_min (by omega) (by omega) (hm_eq.symm ▸ hact)
      exact ⟨q, by rw [← hdiv_eq, hr_zero]; ring⟩
    obtain ⟨q₁, rfl⟩ := hdvd a ha; obtain ⟨q₂, rfl⟩ := hdvd b hb
    have hsum : q₁ * (d : ℤ) + q₂ * (d : ℤ) = (q₁ + q₂) • (d : ℤ) := by
      rw [zsmul_eq_mul, Int.cast_id, add_mul]
    exact hsum ▸ zsmul_mem_of_zero_and_mem h0 hd_mem (q₁ + q₂)
  · push Not at hpos
    have hzero (n : ℤ) (hn : _root_.Quandle.AddCore.ofVal n ∈ V) : n = 0 := by
      by_contra hne; have hpos_abs : 0 < n.natAbs := Int.natAbs_pos.mpr hne
      rcases Int.natAbs_eq n with heq | heq
      · exact hpos n.natAbs hpos_abs (heq ▸ hn)
      · exact hpos n.natAbs hpos_abs
          (congrArg _root_.Quandle.AddCore.ofVal (neg_eq_iff_eq_neg.mpr heq) ▸ hneg hn)
    rw [hzero a ha, hzero b hb, add_zero]; exact h0

section LocallyCyclicAndDivisible
variable {A : Type*} [AddCommGroup A]

/-- In a locally cyclic additive commutative group `A`, every subquandle `U` of `Quandle.AddCore A`
containing `ofVal 0` has the form `Quandle.AddCore.addSubgroupSubquandle H`. -/
theorem exists_eq_addSubgroupSubquandle_of_zero_mem_of_locallyCyclic
    (hloc : ∀ a b : A, ∃ c : A, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c)
    {U : Subquandle (_root_.Quandle.AddCore A)} (h0 : _root_.Quandle.AddCore.ofVal 0 ∈ U) :
    ∃ H : AddSubgroup A, U = addSubgroupSubquandle H := by
  refine ⟨{
    carrier := {a : A | _root_.Quandle.AddCore.ofVal a ∈ U}, zero_mem' := h0
    neg_mem' := fun {a} ha ↦ by simpa [_root_.Quandle.AddCore.act_eq] using U.act_mem h0 ha
    add_mem' := fun {a b} ha hb ↦ by
      obtain ⟨c, hac, hbc⟩ := hloc a b
      obtain ⟨k₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hac
      obtain ⟨k₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hbc
      let φ : ℤ →+ A := zmultiplesHom A c
      let V : Subquandle (_root_.Quandle.AddCore ℤ) := U.comap (_root_.Quandle.AddCore.map φ)
      simpa [V, φ, add_zsmul] using add_mem_of_zero_mem_int (V := V)
        (by simp [V, φ, h0]) (by simpa [V, φ] using ha) (by simpa [V, φ] using hb)
  }, by ext; rfl⟩

/-- In a locally cyclic additive commutative group `A`, every nonempty subquandle `U` of
`Quandle.AddCore A` is a coset `Quandle.AddCore.cosetSubquandle x₀ H`. -/
theorem exists_eq_cosetSubquandle_of_nonempty_of_locallyCyclic
    (hloc : ∀ a b : A, ∃ c : A, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c)
    {U : Subquandle (_root_.Quandle.AddCore A)}
    (hne : (U : Set (_root_.Quandle.AddCore A)).Nonempty) :
    ∃ (x₀ : A) (H : AddSubgroup A), U = cosetSubquandle x₀ H := by
  obtain ⟨u₀, hu₀⟩ := hne
  let x₀ : A := u₀.val
  let U₀ : Subquandle (_root_.Quandle.AddCore A) := U.map (translateEquiv x₀).toShelfHom
  obtain ⟨H, hH⟩ := exists_eq_addSubgroupSubquandle_of_zero_mem_of_locallyCyclic hloc
    (show _root_.Quandle.AddCore.ofVal 0 ∈ U₀ from ⟨u₀, hu₀, by simp [x₀]⟩)
  refine ⟨x₀, H, _root_.Subrack.ext fun x ↦ ?_⟩; rw [mem_cosetSubquandle_iff_sub_mem]
  have hmem : translateEquiv x₀ x ∈ U₀ ↔ x ∈ U := by
    simp only [U₀, _root_.Subrack.mem_map, ShelfEquiv.coe_toShelfHom]
    exact ⟨fun ⟨z, hz, hzeq⟩ ↦ (translateEquiv x₀).injective hzeq ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [← hmem, hH]; rfl

/-- In a nontrivial locally cyclic and divisible additive commutative group `A`, the singleton
subquandle `{ofVal 0}` of `Quandle.AddCore A` has no lattice complement. -/
theorem not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible [Nontrivial A]
    (hloc : ∀ a b : A, ∃ c : A, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c)
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y) :
    ¬ IsComplemented (Subrack.singleton (_root_.Quandle.AddCore.ofVal (0 : A))) := by
  rw [Subrack.isComplemented_iff]; rintro ⟨K, hsup, hinf⟩
  have hK_nonempty : (K : Set (_root_.Quandle.AddCore A)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]; intro hK_empty
    have hK_bot : K = ⊥ := SetLike.coe_injective hK_empty; rw [hK_bot, sup_bot_eq] at hsup
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    exact ha (congrArg _root_.Quandle.AddCore.val
      (Subrack.mem_singleton.mp (hsup ▸ _root_.Subrack.mem_top (_root_.Quandle.AddCore.ofVal a))))
  obtain ⟨x₀, H, rfl⟩ := exists_eq_cosetSubquandle_of_nonempty_of_locallyCyclic hloc hK_nonempty
  have h0_not_K : _root_.Quandle.AddCore.ofVal (0 : A) ∉ cosetSubquandle x₀ H := fun h0K ↦ by
    have hbot : _root_.Quandle.AddCore.ofVal (0 : A) ∈
        Subrack.singleton (_root_.Quandle.AddCore.ofVal (0 : A)) ⊓ cosetSubquandle x₀ H :=
      _root_.Subrack.mem_inf.mpr ⟨Subrack.mem_singleton.mpr rfl, h0K⟩
    rw [hinf] at hbot; exact hbot
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    h0_not_K (mem_cosetSubquandle_iff_sub_mem.mpr (htop ▸ AddSubgroup.mem_top _))
  let L : AddSubgroup A := H ⊔ AddSubgroup.zmultiples x₀
  have h0_le : Subrack.singleton (_root_.Quandle.AddCore.ofVal (0 : A)) ≤ addSubgroupSubquandle L :=
    fun x hx ↦ Subrack.mem_singleton.mp hx ▸ L.zero_mem
  have hK_le : cosetSubquandle x₀ H ≤ addSubgroupSubquandle L := by
    rintro x ⟨h, hh, hxeq⟩; change (x₀ + h : A) = x.val at hxeq
    rw [mem_addSubgroupSubquandle, ← hxeq]
    exact L.add_mem ((le_sup_right : AddSubgroup.zmultiples x₀ ≤ L) (AddSubgroup.mem_zmultiples x₀))
      ((le_sup_left : H ≤ L) hh)
  have hL_top : L = ⊤ :=
    eq_top_iff.mpr fun a _ ↦
      (hsup ▸ sup_le h0_le hK_le) (_root_.Subrack.mem_top (_root_.Quandle.AddCore.ofVal a))
  exact AddSubgroup.sup_zmultiples_ne_top_of_lt_top_of_divisible hdiv hH_lt x₀ hL_top

/-- In a nontrivial locally cyclic and divisible additive commutative group `A`, the subquandle
lattice of `Quandle.AddCore A` is not complemented. -/
theorem not_complementedLattice_of_locallyCyclic_of_divisible [Nontrivial A]
    (hloc : ∀ a b : A, ∃ c : A, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c)
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y) :
    ¬ ComplementedLattice (Subquandle (_root_.Quandle.AddCore A)) :=
  fun hcomp ↦ not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible hloc hdiv
    (hcomp.exists_isCompl _)

/-- In a nontrivial locally cyclic and divisible additive commutative group `A`, the Takasaki
quandle `Quandle.AddCore A` has no maximal subquandles. -/
theorem not_isCoatom_of_locallyCyclic_of_divisible [Nontrivial A]
    (hloc : ∀ a b : A, ∃ c : A, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c)
    (hdiv : ∀ y : A, ∀ n : ℕ, n ≠ 0 → ∃ z : A, n • z = y)
    (M : Subquandle (_root_.Quandle.AddCore A)) : ¬ IsCoatom M := by
  intro hM
  by_cases h0M : _root_.Quandle.AddCore.ofVal (0 : A) ∈ M
  · obtain ⟨H, rfl⟩ := exists_eq_addSubgroupSubquandle_of_zero_mem_of_locallyCyclic hloc h0M
    have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ hM.1 <|
      eq_top_iff.mpr fun x _ ↦ by rw [mem_addSubgroupSubquandle, htop]; exact AddSubgroup.mem_top _
    have hnot_maxH : ¬ IsCoatom H := AddSubgroup.not_isCoatom_of_divisible hdiv H
    rw [AddSubgroup.isCoatom_iff_closure_union_singleton hH_lt] at hnot_maxH; push Not at hnot_maxH
    obtain ⟨q, hqH, hcl_ne⟩ := hnot_maxH
    have hsup_top :
        addSubgroupSubquandle H ⊔ Subrack.singleton (_root_.Quandle.AddCore.ofVal q) = ⊤ :=
      (Subrack.isCompl_iff.mp (Subrack.isCompl_singleton_of_isCoatom hM hqH)).1
    let N : AddSubgroup A := AddSubgroup.closure ((H : Set A) ∪ {q})
    have hle_N :
        addSubgroupSubquandle H ⊔ Subrack.singleton (_root_.Quandle.AddCore.ofVal q) ≤
          addSubgroupSubquandle N :=
      sup_le (fun _ hx ↦ AddSubgroup.subset_closure (Or.inl hx)) fun _ hx ↦
        Subrack.mem_singleton.mp hx ▸ AddSubgroup.subset_closure (Or.inr rfl)
    exact hcl_ne (eq_top_iff.mpr fun a _ ↦
      (hsup_top ▸ hle_N) (_root_.Subrack.mem_top (_root_.Quandle.AddCore.ofVal a)))
  · exact not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible hloc hdiv
      ⟨M, (Subrack.isCompl_singleton_of_isCoatom hM h0M).symm⟩
end LocallyCyclicAndDivisible
end Quandle.AddCore

namespace Quandle
private lemma locallyCyclic_rat (a b : ℚ) :
    ∃ c : ℚ, a ∈ AddSubgroup.zmultiples c ∧ b ∈ AddSubgroup.zmultiples c := by
  let c : ℚ := 1 / ((a.den : ℚ) * (b.den : ℚ))
  have haden : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
  have hbden : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
  refine ⟨c, AddSubgroup.mem_zmultiples_iff.mpr ⟨a.num * (b.den : ℤ), ?_⟩,
    AddSubgroup.mem_zmultiples_iff.mpr ⟨b.num * (a.den : ℤ), ?_⟩⟩
  · conv_rhs => rw [← a.num_div_den]
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; dsimp only [c]; field_simp
  · conv_rhs => rw [← b.num_div_den]
    rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]; dsimp only [c]; field_simp

private lemma divisible_rat (y : ℚ) (n : ℕ) (hn : n ≠ 0) : ∃ z : ℚ, n • z = y :=
  ⟨y / (n : ℚ), by rw [nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]⟩

private local instance instNontrivialRatModInt :
    Nontrivial (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
  refine ⟨⟨0, QuotientAddGroup.mk (1 / 2 : ℚ), fun h ↦ ?_⟩⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_zero_iff (1 / 2 : ℚ)).mp h.symm)
  rw [zsmul_eq_mul, mul_one] at hk
  have hint : 2 * k = 1 :=
    Int.cast_inj.mp (show ((2 * k : ℤ) : ℚ) = (1 : ℤ) by push_cast; linarith)
  omega

private lemma locallyCyclic_ratModInt (x y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) :
    ∃ c : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ),
      x ∈ AddSubgroup.zmultiples c ∧ y ∈ AddSubgroup.zmultiples c := by
  let π : ℚ →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk' _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨c, hac, hbc⟩ := locallyCyclic_rat a b
  obtain ⟨k₁, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hac
  obtain ⟨k₂, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hbc
  exact ⟨π c, AddSubgroup.mem_zmultiples_iff.mpr ⟨k₁, map_zsmul π k₁ c⟩,
    AddSubgroup.mem_zmultiples_iff.mpr ⟨k₂, map_zsmul π k₂ c⟩⟩

private lemma divisible_ratModInt (y : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) (n : ℕ) (hn : n ≠ 0) :
    ∃ z : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ), n • z = y := by
  let π : ℚ →+ ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk' _
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
  obtain ⟨z, hz⟩ := divisible_rat a n hn; exact ⟨π z, by rw [← map_nsmul, hz]⟩

/-- A subquandle of `Quandle.AddCore ℚ` is nonempty iff it equals a coset subquandle
`Quandle.AddCore.cosetSubquandle x₀ H` of an additive subgroup `H : AddSubgroup ℚ`. -/
theorem nonempty_subquandle_addCore_rat_iff_exists_coset {U : Subquandle (_root_.Quandle.AddCore ℚ)}
    :
    (U : Set (_root_.Quandle.AddCore ℚ)).Nonempty ↔
      ∃ (x₀ : ℚ) (H : AddSubgroup ℚ), U = AddCore.cosetSubquandle x₀ H :=
  ⟨AddCore.exists_eq_cosetSubquandle_of_nonempty_of_locallyCyclic locallyCyclic_rat,
   fun ⟨x₀, _, h⟩ ↦
     h ▸ ⟨_root_.Quandle.AddCore.ofVal x₀, AddCore.mem_cosetSubquandle_iff_sub_mem.mpr (by simp)⟩⟩
/-- In the rational Takasaki quandle `Quandle.AddCore ℚ`, the singleton subquandle `{ofVal 0}` lacks
a lattice complement. -/
theorem not_isComplemented_singleton_zero_addCore_rat :
    ¬ IsComplemented (Subrack.singleton (_root_.Quandle.AddCore.ofVal (0 : ℚ))) :=
  AddCore.not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible
    locallyCyclic_rat divisible_rat
/-- The subrack (and subquandle) lattice of `Quandle.AddCore ℚ` is not complemented. -/
theorem not_complementedLattice_subrack_addCore_rat :
    ¬ ComplementedLattice (Subrack (_root_.Quandle.AddCore ℚ)) :=
  AddCore.not_complementedLattice_of_locallyCyclic_of_divisible locallyCyclic_rat divisible_rat
/-- The rational Takasaki quandle `Quandle.AddCore ℚ` has no maximal subquandles. -/
theorem not_isCoatom_subquandle_addCore_rat (M : Subquandle (_root_.Quandle.AddCore ℚ)) :
    ¬ IsCoatom M :=
  AddCore.not_isCoatom_of_locallyCyclic_of_divisible locallyCyclic_rat divisible_rat M

/-- A subquandle of `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` is nonempty iff it equals
a coset subquandle `Quandle.AddCore.cosetSubquandle x₀ H` of an additive subgroup `H`. -/
theorem nonempty_subquandle_addCore_ratModInt_iff_exists_coset
    {U : Subquandle (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))} :
    (U : Set (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))).Nonempty ↔
      ∃ (x₀ : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))
        (H : AddSubgroup (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))),
        U = AddCore.cosetSubquandle x₀ H :=
  ⟨AddCore.exists_eq_cosetSubquandle_of_nonempty_of_locallyCyclic locallyCyclic_ratModInt,
   fun ⟨x₀, _, h⟩ ↦
     h ▸ ⟨_root_.Quandle.AddCore.ofVal x₀, AddCore.mem_cosetSubquandle_iff_sub_mem.mpr (by simp)⟩⟩
/-- In the Takasaki quandle `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`, the singleton
subquandle `{ofVal 0}` lacks a lattice complement. -/
theorem not_isComplemented_singleton_zero_addCore_ratModInt :
    ¬ IsComplemented
      (Subrack.singleton
        (_root_.Quandle.AddCore.ofVal (0 : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) :=
  AddCore.not_isComplemented_singleton_zero_of_locallyCyclic_of_divisible
    locallyCyclic_ratModInt divisible_ratModInt
/-- The subquandle lattice of `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` is not
complemented. -/
theorem not_complementedLattice_subrack_addCore_ratModInt :
    ¬ ComplementedLattice (Subrack (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) :=
  AddCore.not_complementedLattice_of_locallyCyclic_of_divisible
    locallyCyclic_ratModInt divisible_ratModInt
/-- The Takasaki quandle `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` has no maximal
subquandles. -/
theorem not_isCoatom_subquandle_addCore_ratModInt
    (M : Subquandle (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) :
    ¬ IsCoatom M :=
  AddCore.not_isCoatom_of_locallyCyclic_of_divisible locallyCyclic_ratModInt divisible_ratModInt M
end Quandle

/-! ### Ind-Finite Quandles and the Factorial Chain on $\mathbb{Q} / \mathbb{Z}$ (§3.4) -/

namespace Subrack
variable {R : Type*} [Rack R]
/-- A subrack `U : Subrack R` is finitely generated if `U = Subrack.closure S` for some finite set
`S : Finset R`. -/
@[expose] def FG (U : Subrack R) : Prop := ∃ S : Finset R, _root_.Subrack.closure (S : Set R) = U
theorem fg_def (U : Subrack R) :
    FG U = ∃ S : Finset R, _root_.Subrack.closure (S : Set R) = U := rfl
@[grind =] theorem fg_iff {U : Subrack R} :
    FG U ↔ ∃ S : Finset R, _root_.Subrack.closure (S : Set R) = U := Iff.rfl
/-- `Subrack.FG` is equivalent to generation by a `Set.Finite` subset of `R`. -/
theorem fg_iff_exists_finite_set {U : Subrack R} :
    FG U ↔ ∃ S : Set R, S.Finite ∧ _root_.Subrack.closure S = U :=
  ⟨fun ⟨S, hS⟩ ↦ ⟨S, S.finite_toSet, hS⟩,
   fun ⟨_, hfin, hS⟩ ↦ ⟨hfin.toFinset, by rwa [Set.Finite.coe_toFinset]⟩⟩
@[simp] theorem fg_bot : FG (⊥ : Subrack R) := ⟨∅, by simp⟩
/-- The subrack closure of any `S : Finset R` is finitely generated. -/
theorem fg_closure_finset (S : Finset R) : FG (_root_.Subrack.closure (S : Set R)) := ⟨S, rfl⟩
/-- Every finite subrack is finitely generated. -/
theorem FG.of_finite {U : Subrack R} [Finite U] : FG U :=
  fg_iff_exists_finite_set.mpr ⟨U, Set.toFinite (U : Set R), _root_.Subrack.closure_eq U⟩
end Subrack

namespace Quandle
/-- A nonempty quandle `Q` is ind-finite if `Q` is the ascending union of a monotone family of
finite subquandles indexed by a directed preordered type. -/
@[expose] def IsIndFinite (Q : Type u) [Quandle Q] : Prop :=
  Nonempty Q ∧ ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (U : ι → Subquandle Q),
    (∀ i, Finite (U i)) ∧ Monotone U ∧ (⋃ i, (U i : Set Q)) = Set.univ

theorem isIndFinite_def (Q : Type u) [Quandle Q] :
    IsIndFinite Q = (Nonempty Q ∧
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (U : ι → Subquandle Q),
        (∀ i, Finite (U i)) ∧ Monotone U ∧ (⋃ i, (U i : Set Q)) = Set.univ) := rfl
@[simp, grind =] theorem isIndFinite_iff {Q : Type u} [Quandle Q] :
    IsIndFinite Q ↔ Nonempty Q ∧
      ∃ (ι : Type u) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (U : ι → Subquandle Q),
        (∀ i, Finite (U i)) ∧ Monotone U ∧ (⋃ i, (U i : Set Q)) = Set.univ := Iff.rfl
/-- Every ind-finite quandle is nonempty. -/
theorem IsIndFinite.nonempty {Q : Type u} [Quandle Q] (h : IsIndFinite Q) : Nonempty Q := h.1

/-- Universe-polymorphic constructor for `Quandle.IsIndFinite`: any directed index type `ι : Type v`
indexing an exhausting monotone family of finite subquandles of a nonempty quandle `Q : Type u`
witnesses `Quandle.IsIndFinite Q` (reindexed over `Set.range U : Type u`). -/
theorem IsIndFinite.of_directed_family {Q : Type u} [Quandle Q] [Nonempty Q]
    {ι : Type v} [Preorder ι] [IsDirected ι (· ≤ ·)] (U : ι → Subquandle Q)
    (hfin : ∀ i, Finite (U i)) (hmono : Monotone U)
    (hunion : (⋃ i, (U i : Set Q)) = Set.univ) : IsIndFinite Q := by
  have hdir : IsDirected (Set.range U) (· ≤ ·) := ⟨fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ ↦ by
    obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j; exact ⟨⟨U k, k, rfl⟩, hmono hik, hmono hjk⟩⟩
  have hfin_range : ∀ x : Set.range U, Finite (x.1 : Subquandle Q) := fun ⟨_, i, rfl⟩ ↦ hfin i
  refine ⟨inferInstance, Set.range U, inferInstance, hdir, Subtype.val, hfin_range,
    fun _ _ h ↦ h, Set.eq_univ_of_forall fun q ↦ ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ q)
  exact Set.mem_iUnion.mpr ⟨⟨U i, i, rfl⟩, hi⟩

/-- Every nonempty finite quandle is ind-finite. -/
theorem IsIndFinite.of_finite {Q : Type u} [Quandle Q] [Nonempty Q] [Finite Q] : IsIndFinite Q :=
  IsIndFinite.of_directed_family (ι := PUnit.{1}) (fun _ ↦ ⊤) (fun _ ↦ inferInstance)
    (fun _ _ _ ↦ le_rfl) (by ext x; simp)

/-- A nonempty quandle `Q` is ind-finite iff every finitely generated subquandle of `Q` is
finite. -/
theorem isIndFinite_iff_forall_fg_finite {Q : Type u} [Quandle Q] [Nonempty Q] :
    IsIndFinite Q ↔ ∀ U : Subquandle Q, Subrack.FG U → Finite U := by
  refine ⟨fun ⟨hne, ι, instPre, instDir, V, hfin, hmono, hunion⟩ U ⟨S, hS⟩ ↦ ?_, fun h ↦ ?_⟩
  · classical
    obtain ⟨x₀⟩ := hne; obtain ⟨i₀, _⟩ := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ x₀)
    have hne_ι : Nonempty ι := ⟨i₀⟩
    have hcov (q : Q) : ∃ i : ι, q ∈ V i := Set.mem_iUnion.mp (hunion ▸ Set.mem_univ q)
    choose idx hidx using hcov
    obtain ⟨m, hm⟩ := @Finset.exists_le ι hne_ι instPre instDir (S.image idx)
    have hU_le : U ≤ V m := hS ▸ _root_.Subrack.closure_le.mpr fun s hs ↦
      hmono (hm (idx s) (Finset.mem_image_of_mem idx hs)) (hidx s)
    have hfinVm : Finite (V m) := hfin m
    exact Finite.of_injective (fun u : U ↦ (⟨u.1, hU_le u.2⟩ : V m))
      fun _ _ heq ↦ Subtype.ext (Subtype.mk.inj heq)
  · classical
    exact ⟨inferInstance, Finset Q, inferInstance, inferInstance,
      fun S ↦ _root_.Subrack.closure (S : Set Q), fun S ↦ h _ ⟨S, rfl⟩,
      fun _ _ hsub ↦ _root_.Subrack.closure_mono (Finset.coe_subset.mpr hsub),
      Set.eq_univ_of_forall fun q ↦
        Set.mem_iUnion.mpr ⟨{q}, _root_.Subrack.subset_closure (by simp)⟩⟩

/-- For any rational numbers `x < y`, the two-generator subquandle
`Subrack.closure {ofVal x, ofVal y}` of `Quandle.AddCore ℚ` is infinite. -/
theorem infinite_closure_pair_addCore_rat {x y : ℚ} (hxy : x < y) :
    Infinite (_root_.Subrack.closure
      ({_root_.Quandle.AddCore.ofVal x, _root_.Quandle.AddCore.ofVal y} :
        Set (_root_.Quandle.AddCore ℚ))) := by
  let U : Subquandle (_root_.Quandle.AddCore ℚ) :=
    _root_.Subrack.closure {_root_.Quandle.AddCore.ofVal x, _root_.Quandle.AddCore.ofVal y}
  let W : Subquandle (_root_.Quandle.AddCore ℚ) := U.map (AddCore.translateEquiv x).toShelfHom
  have hsub : AddCore.addSubgroupSubquandle (AddSubgroup.zmultiples (y - x)) ≤ W := by
    rw [AddCore.addSubgroupSubquandle_zmultiples_eq_closure, _root_.Subrack.closure_le]
    rintro z (rfl | rfl)
    · exact ⟨_root_.Quandle.AddCore.ofVal x, _root_.Subrack.subset_closure (Or.inl rfl), by simp⟩
    · exact ⟨_root_.Quandle.AddCore.ofVal y, _root_.Subrack.subset_closure (Or.inr rfl), by simp⟩
  have hne : y - x ≠ 0 := sub_ne_zero.mpr hxy.ne'
  let f : ℕ → U := fun n ↦ ⟨_root_.Quandle.AddCore.ofVal (x + (n : ℚ) * (y - x)), by
    obtain ⟨u, huU, hueq⟩ := hsub (AddCore.mem_addSubgroupSubquandle.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(n : ℤ), by rw [zsmul_eq_mul, Int.cast_natCast]⟩))
    have hu_val : u = _root_.Quandle.AddCore.ofVal (x + (n : ℚ) * (y - x)) := by
      simpa [add_comm] using congrArg (AddCore.translateEquiv x).symm hueq
    exact hu_val ▸ huU⟩
  refine Infinite.of_injective f fun m n hmn ↦ ?_
  have hval : x + (m : ℚ) * (y - x) = x + (n : ℚ) * (y - x) :=
    congrArg (_root_.Quandle.AddCore.val ∘ Subtype.val) hmn
  exact Nat.cast_injective (mul_right_cancel₀ hne (add_left_cancel hval))

/-- The rational Takasaki quandle `Quandle.AddCore ℚ` is not ind-finite. -/
theorem not_isIndFinite_addCore_rat : ¬ IsIndFinite (_root_.Quandle.AddCore ℚ) := by
  classical
  rw [isIndFinite_iff_forall_fg_finite]; intro h
  let S : Finset (_root_.Quandle.AddCore ℚ) :=
    {_root_.Quandle.AddCore.ofVal 0, _root_.Quandle.AddCore.ofVal 1}
  have hfin : Finite (_root_.Subrack.closure (S : Set (_root_.Quandle.AddCore ℚ))) := h _ ⟨S, rfl⟩
  have hcoe : (S : Set (_root_.Quandle.AddCore ℚ)) =
      {_root_.Quandle.AddCore.ofVal 0, _root_.Quandle.AddCore.ofVal 1} := by simp [S]
  rw [hcoe] at hfin
  exact (infinite_closure_pair_addCore_rat (zero_lt_one : (0 : ℚ) < 1)).not_finite hfin

/-- The `n`-th factorial cyclic subquandle $\langle \frac{1}{n!} + \mathbb{Z} \rangle$ of
`Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`. -/
def ratModIntFactorialSubquandle (n : ℕ) :
    Subquandle (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
  AddCore.addSubgroupSubquandle
    (AddSubgroup.zmultiples (QuotientAddGroup.mk ((1 : ℚ) / (n.factorial : ℚ))))

/-- The subquandle of `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` generated by
`[1 / n!]` and `[0]` equals `Quandle.ratModIntFactorialSubquandle n`. -/
theorem closure_ratModIntFactorial_eq (n : ℕ) :
    _root_.Subrack.closure
        ({_root_.Quandle.AddCore.ofVal (QuotientAddGroup.mk ((1 : ℚ) / (n.factorial : ℚ))),
          _root_.Quandle.AddCore.ofVal (0 : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))} :
          Set (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)))) =
      ratModIntFactorialSubquandle n := by
  rw [Set.pair_comm, ratModIntFactorialSubquandle,
    AddCore.addSubgroupSubquandle_zmultiples_eq_closure]

/-- For every `n : ℕ`, `Quandle.ratModIntFactorialSubquandle n` is finite. -/
theorem finite_ratModIntFactorialSubquandle (n : ℕ) : Finite (ratModIntFactorialSubquandle n) := by
  let N : ℕ := n.factorial
  have hN_pos : 0 < N := Nat.factorial_pos n
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  let g : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ) := QuotientAddGroup.mk ((1 : ℚ) / (N : ℚ))
  have hNg : (N : ℤ) • g = 0 := by
    change (N : ℤ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (1 / (N : ℚ))) = 0
    rw [← map_zsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, zsmul_eq_mul,
      Int.cast_natCast, mul_one_div_cancel hN_ne]
    exact AddSubgroup.mem_zmultiples (1 : ℚ)
  let φ : Fin N → ratModIntFactorialSubquandle n := fun i ↦
    ⟨_root_.Quandle.AddCore.ofVal ((i.1 : ℕ) • g), AddCore.mem_addSubgroupSubquandle.mpr
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(i.1 : ℤ), natCast_zsmul g i.1⟩)⟩
  refine Finite.of_surjective φ fun ⟨x, hx⟩ ↦ ?_
  rw [ratModIntFactorialSubquandle, AddCore.mem_addSubgroupSubquandle] at hx
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  let r : ℤ := k % (N : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by positivity)
  have hr_lt : r < (N : ℤ) := Int.emod_lt_of_pos k (by positivity)
  have hdiv_eq : (N : ℤ) * (k / (N : ℤ)) + r = k := Int.mul_ediv_add_emod k (N : ℤ)
  let m : ℕ := r.toNat; have hm_eq : (m : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
  refine ⟨⟨m, by omega⟩, Subtype.ext <| _root_.Quandle.AddCore.ext ?_⟩
  change (m : ℕ) • g = x.val
  rw [← hk, ← hdiv_eq, add_zsmul, mul_comm (N : ℤ), mul_zsmul, hNg, zsmul_zero, zero_add,
    ← hm_eq, natCast_zsmul]

/-- The factorial subquandle chain `Quandle.ratModIntFactorialSubquandle` is monotone (`m ≤ n`
implies `S m ≤ S n`). -/
theorem monotone_ratModIntFactorialSubquandle : Monotone ratModIntFactorialSubquandle := by
  intro m n hmn x hx; rw [ratModIntFactorialSubquandle, AddCore.mem_addSubgroupSubquandle] at hx ⊢
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial hmn
  have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hd_ne : (d : ℚ) ≠ 0 := fun hd0 ↦
    (Nat.factorial_ne_zero n) (by rw [hd, Nat.cast_eq_zero.mp hd0, mul_zero])
  have hq : (d : ℕ) • ((1 : ℚ) / (n.factorial : ℚ)) = (1 : ℚ) / (m.factorial : ℚ) := by
    rw [nsmul_eq_mul, hd, Nat.cast_mul]; field_simp
  have hgen : QuotientAddGroup.mk ((1 : ℚ) / (m.factorial : ℚ)) ∈
      AddSubgroup.zmultiples (QuotientAddGroup.mk ((1 : ℚ) / (n.factorial : ℚ)) :
        ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) := by
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(d : ℤ), ?_⟩; rw [natCast_zsmul]
    change (d : ℕ) • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) _) = _
    rw [← map_nsmul, hq, QuotientAddGroup.mk'_apply]
  exact AddSubgroup.zmultiples_le.mpr hgen hx

/-- The ascending union of `Quandle.ratModIntFactorialSubquandle n` over `n : ℕ` exhausts
`Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`. -/
theorem iUnion_ratModIntFactorialSubquandle :
    (⋃ n : ℕ, (ratModIntFactorialSubquandle n :
      Set (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))))) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) x.val
  let n : ℕ := q.den; have hn_pos : 0 < n := q.den_pos
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn_pos le_rfl
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have hc_ne : (c : ℚ) ≠ 0 := fun hc0 ↦
    (Nat.factorial_ne_zero n) (by rw [hc, Nat.cast_eq_zero.mp hc0, mul_zero])
  refine ⟨n, ?_⟩
  rw [SetLike.mem_coe, ratModIntFactorialSubquandle, AddCore.mem_addSubgroupSubquandle, ← hq]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨q.num * (c : ℤ), ?_⟩
  change (q.num * (c : ℤ)) •
      (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) ((1 : ℚ) / (n.factorial : ℚ))) =
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) q
  rw [← map_zsmul]; congr 1
  conv_rhs => rw [← q.num_div_den]
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, hc, Nat.cast_mul]; dsimp only [n]; field_simp

/-- The Takasaki quandle `Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))` is ind-finite. -/
theorem isIndFinite_addCore_ratModInt :
    IsIndFinite (_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))) :=
  IsIndFinite.of_directed_family ratModIntFactorialSubquandle
    finite_ratModIntFactorialSubquandle monotone_ratModIntFactorialSubquandle
    iUnion_ratModIntFactorialSubquandle

/-- There exists an ind-finite quandle (`Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ))`)
whose subquandle lattice is not complemented and which possesses no maximal subquandles. -/
theorem exists_isIndFinite_not_complementedLattice :
    ∃ (Q : Type) (inst : Quandle Q),
      @IsIndFinite Q inst ∧ ¬ @ComplementedLattice (@Subquandle Q inst) _ _ ∧
        ∀ M : @Subquandle Q inst, ¬ IsCoatom M :=
  ⟨_root_.Quandle.AddCore (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)), inferInstance,
    isIndFinite_addCore_ratModInt, not_complementedLattice_subrack_addCore_ratModInt,
    not_isCoatom_subquandle_addCore_ratModInt⟩
end Quandle

end Papers.arxiv_2304_09747

end
