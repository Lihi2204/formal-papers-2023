module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Mo, "The structure of simply colored
   coalgebras", arXiv:2301.08462, https://arxiv.org/abs/2301.08462. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Coalgebra.CoradicalFiltration
public import PaperLib.Algebra.Coalgebra.Pointed
public import PaperLib.Algebra.Coalgebra.PointedCategory
public import Papers.arxiv_2301_08462.SimplyColored

import Mathlib.LinearAlgebra.Projection

/-!
# Equivalence of Simply Colored Coalgebras and Pointed Coalgebras with a Splitting

Section 2.2.2 and Introduction Theorem `\ref{11}` / Remark of Yang Mo, *The structure of simply
colored coalgebras* (`arXiv:2301.08462`), formalized over an arbitrary field `K` using canonical
`Mathlib`, `TauCeti`, and `PaperLib` coalgebra carriers.

## Main declarations

- `CoradicalSplitting`: a pointed `K`-coalgebra `C` equipped with a coalgebra retraction
  `δ : C →ₗc[K] Coalgebra.coradical K C` onto its coradical (`C = C_0 ⊕ ker δ`).
- `wedgePow`, `ker_iterTensorMap_coidealProj_comp_iterComul`,
  `mem_wedgePow_of_iterReducedComul_eq_zero`, `iSup_wedgePow_eq_top_of_isConilpotent`:
  identification of the kernel of `π^{\otimes (n+1)} ∘ Δ^{(n)}` with the iterated wedge filtration
  `∧^n(range ι)` and exhaustiveness for conilpotent retractions.
- `SimplyColoredCoalgebra.coradical_eq_map_top_ι`, `SimplyColoredCoalgebra.isPointed`,
  `SimplyColoredCoalgebra.colorEquiv`, `SimplyColoredCoalgebra.coradicalRetraction`,
  `SimplyColoredCoalgebra.toCoradicalSplitting`: Theorem `\label{11}`(1) (`main.tex` L583, L589,
  L97) — every simply colored coalgebra over a field `K` is pointed and carries a canonical
  coradical splitting with the same coideal and reduced comultiplication.
- `CoradicalSplitting.reducedComul_mem_coidealFiltration_tensor`,
  `CoradicalSplitting.toRetraction_isConilpotent`, `CoradicalSplitting.toSimplyColored`,
  `simplyColoredOfPointedSplitting`, `simplyColoredEquivCoradicalSplitting`:
  Theorem `\label{11}`(2) (`main.tex` L584, L590, L98) — every pointed coalgebra with a coradical
  splitting is conilpotent (`Δ̄(I_{n+1}) ⊆ I_n ⊗ I_n`) and yields a simply colored coalgebra
  indexed by `GroupLike K C`, giving a canonical bijection between coradical splittings and
  simply colored structures on `GroupLike K C`.
- `IsCoaugmentedConilpotent`, `isCoaugmentedConilpotent_iff_coradicalSplitting_subsingleton`,
  `exists_coaugmentedConilpotent_iff_coradicalSplitting_unique_groupLike`:
  Introduction Remark (`main.tex` L102) — characterization of coaugmented conilpotent coalgebras
  over a field as pointed coalgebras with a splitting having a unique group-like element.
- `CoradicalSplitting.restrict`, `SimplyColoredCoalgebra.subcoalgebra`,
  `SimplyColoredCoalgebra.sSup_finiteDimensional_simplyColoredSubcoalgebras_eq_top`,
  `SimplyColoredCoalgebra.directedOn_finiteDimensional_simplyColoredSubcoalgebras`,
  `SimplyColoredCoalgebra.descFiniteDimensionalSubcoalgebras`:
  Corollary (`main.tex` L596–L606) parts (1)–(2) — subcoalgebras inherit simply colored structures
  via restriction of `δ`, and every simply colored coalgebra over a field is the directed union
  (filtered colimit) of its finite-dimensional simply colored subcoalgebras.

## Source correspondence

- `main.tex` (Introduction L94–L102, Section 2.2.2 L578–L609):
  - Intro Theorem `\ref{11}` & Theorem `\label{11}`(1) (L97, L583, L589):
    `SimplyColoredCoalgebra.isPointed`, `SimplyColoredCoalgebra.coradical_eq_map_top_ι`,
    `SimplyColoredCoalgebra.toCoradicalSplitting`.
  - Intro Theorem `\ref{11}` & Theorem `\label{11}`(2) (L98, L584, L590):
    `CoradicalSplitting.reducedComul_mem_coidealFiltration_tensor`,
    `CoradicalSplitting.toRetraction_isConilpotent`, `CoradicalSplitting.toSimplyColored`,
    `simplyColoredOfPointedSplitting`, `simplyColoredEquivCoradicalSplitting`.
  - Intro Remark (L102): `isCoaugmentedConilpotent_iff_coradicalSplitting_subsingleton`,
    `exists_coaugmentedConilpotent_iff_coradicalSplitting_unique_groupLike`.
  - Corollary (L596–L606) part (1): `CoradicalSplitting.restrict`,
    `SimplyColoredCoalgebra.subcoalgebra`.
  - Corollary (L596–L606) part (2):
    `SimplyColoredCoalgebra.sSup_finiteDimensional_simplyColoredSubcoalgebras_eq_top`,
    `SimplyColoredCoalgebra.directedOn_finiteDimensional_simplyColoredSubcoalgebras`,
    `SimplyColoredCoalgebra.descFiniteDimensionalSubcoalgebras`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08462

open scoped TensorProduct

universe u v w z

private lemma retraction_eq {R : Type u} {C : Type v} {S : Type w} [CommRing R] [AddCommGroup C]
    [Module R C] [Coalgebra R C] [AddCommGroup S] [Module R S] [Coalgebra R S]
    {r₁ r₂ : CoalgebraRetraction R C S} (hι : r₁.ι = r₂.ι) (hδ : r₁.δ = r₂.δ) : r₁ = r₂ := by
  cases r₁; cases r₂; cases hι; cases hδ; rfl

private lemma simplyColored_eq {R : Type u} {C : Type v} {G : Type w} [CommRing R] [AddCommGroup C]
    [Module R C] [Coalgebra R C] {s₁ s₂ : SimplyColoredCoalgebra R C G}
    (hc : s₁.color = s₂.color) (hδ : s₁.δ = s₂.δ) : s₁ = s₂ := by
  cases s₁; cases s₂; cases hc; cases hδ; rfl

/-! ### 1. Coradical splittings and iterated wedge filtration -/

/-- A **pointed coalgebra with a splitting** `(C, δ)` over a field `K` (`main.tex` L92, L580–L590):
`C` is pointed and equipped with a coalgebra retraction `δ : C →ₗc[K] Coalgebra.coradical K C`
onto its coradical `C_0`, yielding the direct-sum decomposition `C = C_0 ⊕ ker δ`. -/
@[ext]
structure CoradicalSplitting (K : Type u) (C : Type v) [Field K] [AddCommGroup C] [Module K C]
    [Coalgebra K C] where
  /-- `C` is a pointed `K`-coalgebra. -/
  isPointed : Coalgebra.IsPointed K C
  /-- Coalgebra retraction `δ : C →ₗc[K] Coalgebra.coradical K C`. -/
  δ : C →ₗc[K] Coalgebra.coradical K C
  /-- `δ` restricts to the identity on the coradical `C_0`. -/
  δ_coe : ∀ x : Coalgebra.coradical K C, δ (x : C) = x

namespace CoradicalSplitting

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
variable (sp : CoradicalSplitting K C)

/-- The underlying `CoalgebraRetraction K C (Coalgebra.coradical K C)` of a coradical splitting. -/
noncomputable def toRetraction : CoalgebraRetraction K C (Coalgebra.coradical K C) where
  ι := PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)
  δ := sp.δ
  retract := by
    apply CoalgHom.ext
    intro x
    rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply, CoalgHom.id_apply]
    exact sp.δ_coe x

@[simp] theorem toRetraction_ι :
    sp.toRetraction.ι = PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C) :=
  (rfl)
@[simp] theorem toRetraction_δ : sp.toRetraction.δ = sp.δ := (rfl)
theorem toRetraction_idem_apply (c : C) : sp.toRetraction.idem c = (sp.δ c : C) := by
  rw [CoalgebraRetraction.idem_apply, toRetraction_ι, toRetraction_δ,
    PaperLib.Subcoalgebra.subtypeCoalgHom_apply]

/-- The splitting coideal `I = ker δ` of a pointed coalgebra with a splitting. -/
noncomputable def coideal : Submodule K C := sp.toRetraction.coideal

theorem coideal_def : sp.coideal = LinearMap.ker sp.δ.toLinearMap := sp.toRetraction.coideal_def
@[simp] theorem mem_coideal_iff {c : C} : c ∈ sp.coideal ↔ sp.δ c = 0 :=
  sp.toRetraction.mem_coideal_iff
instance isCoideal_coideal : sp.coideal.IsCoideal := sp.toRetraction.isCoideal_coideal

/-- Direct-sum decomposition `C = C_0 ⊕ ker δ` (`main.tex` L92, L590). -/
theorem isCompl_coradical_coideal :
    IsCompl (Coalgebra.coradical K C).toSubmodule sp.coideal := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    intro x ⟨hx0, hxI⟩
    have hx1 : sp.δ x = ⟨x, hx0⟩ := sp.δ_coe ⟨x, hx0⟩
    have hx2 : sp.δ x = 0 := sp.mem_coideal_iff.mp hxI
    exact congrArg Subtype.val (hx1.symm.trans hx2)
  · rw [eq_top_iff]
    intro c _
    rw [Submodule.mem_sup]
    refine ⟨(sp.δ c : C), (sp.δ c).2, c - (sp.δ c : C), ?_, add_sub_cancel _ _⟩
    rw [sp.mem_coideal_iff, map_sub, sp.δ_coe, sub_self]

end CoradicalSplitting

section WedgePow

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]

/-- The iterated wedge power `∧^n U` of a submodule `U ≤ C`, with `wedgePow U 0 = U` and
`wedgePow U (n + 1) = wedge (wedgePow U n) U`. -/
noncomputable def wedgePow (U : Submodule K C) : ℕ → Submodule K C
  | 0 => U
  | n + 1 => Coalgebra.wedge (wedgePow U n) U

@[simp] theorem wedgePow_zero (U : Submodule K C) : wedgePow U 0 = U := (rfl)

@[simp] theorem wedgePow_succ (U : Submodule K C) (n : ℕ) :
    wedgePow U (n + 1) = Coalgebra.wedge (wedgePow U n) U := (rfl)

/-- Associativity of Sweedler's wedge yields `∧^{n+1} U = U ∧ (∧^n U)`. -/
theorem wedgePow_succ_left (U : Submodule K C) :
    ∀ n : ℕ, wedgePow U (n + 1) = Coalgebra.wedge U (wedgePow U n)
  | 0 => rfl
  | n + 1 => by
      conv_lhs => rw [wedgePow_succ, wedgePow_succ_left U n, Coalgebra.wedge_assoc, ← wedgePow_succ]

/-- The iterated wedge power of the coradical coincides with the coradical filtration. -/
theorem wedgePow_coradical_eq_coradicalFiltration :
    ∀ n : ℕ, wedgePow (Coalgebra.coradical K C).toSubmodule n =
      (Coalgebra.coradicalFiltration K C n).toSubmodule
  | 0 => by rw [wedgePow_zero, Coalgebra.coradicalFiltration_zero]
  | n + 1 => by
      rw [wedgePow_succ, wedgePow_coradical_eq_coradicalFiltration n,
        Coalgebra.coradicalFiltration_succ, TauCeti.Subcoalgebra.wedge_toSubmodule]

/-- For any coalgebra retraction `r : CoalgebraRetraction K C S` over a field `K`,
`ker (π^{\otimes (n + 1)} ∘ Δ^{(n)}) = ∧^n (range ι)`. -/
theorem ker_iterTensorMap_coidealProj_comp_iterComul {S : Type w} [AddCommGroup S] [Module K S]
    [Coalgebra K S] (r : CoalgebraRetraction K C S) :
    ∀ n : ℕ,
      LinearMap.ker (iterTensorMap r.coidealProj n ∘ₗ iterComul K (C := C) n) =
        wedgePow (LinearMap.range r.ι.toLinearMap) n
  | 0 => by
      ext x
      simp only [iterTensorMap_zero, iterComul_zero, LinearMap.comp_id, LinearMap.mem_ker,
        wedgePow_zero, LinearMap.mem_range]
      constructor
      · intro hx
        refine ⟨r.δ x, ?_⟩
        have h := r.eq_ι_δ_add_coidealProj x
        rw [hx, ZeroMemClass.coe_zero, add_zero] at h
        exact h.symm
      · rintro ⟨s, rfl⟩
        exact r.coidealProj_ι s
  | n + 1 => by
      have hcomp : iterTensorMap r.coidealProj (n + 1) ∘ₗ iterComul K (C := C) (n + 1) =
          TensorProduct.map r.coidealProj
            (iterTensorMap r.coidealProj n ∘ₗ iterComul K (C := C) n) ∘ₗ
            Coalgebra.comul (R := K) := by
        rw [iterTensorMap_succ, iterComul_succ, ← LinearMap.comp_assoc]
        congr 1
        apply TensorProduct.ext'; intro _ _; rfl
      rw [hcomp, LinearMap.ker_comp, Coalgebra.ker_tensorProduct_map,
        ← Coalgebra.wedge_eq_comap_comul,
        ker_iterTensorMap_coidealProj_comp_iterComul r n]
      have h0 : LinearMap.ker r.coidealProj = LinearMap.range r.ι.toLinearMap := by
        simpa [iterTensorMap_zero, iterComul_zero] using
          ker_iterTensorMap_coidealProj_comp_iterComul r 0
      rw [h0, ← wedgePow_succ_left]

/-- **Application of Proposition `\label{3}`** (`main.tex` L589): for a coalgebra retraction `r`
over a field `K`, if `Δ̄^{(n)}(x) = 0`, then `x ∈ ∧^n(range ι)`. -/
theorem mem_wedgePow_of_iterReducedComul_eq_zero {S : Type w} [AddCommGroup S] [Module K S]
    [Coalgebra K S] (r : CoalgebraRetraction K C S) {n : ℕ} {x : C}
    (hx : r.iterReducedComul n x = 0) :
    x ∈ wedgePow (LinearMap.range r.ι.toLinearMap) n := by
  rw [← ker_iterTensorMap_coidealProj_comp_iterComul r n, LinearMap.mem_ker, LinearMap.comp_apply,
    ← r.tensorPowMap_coidealProj_iterReducedComul n x, hx, map_zero]

/-- For a conilpotent coalgebra retraction `r` over a field `K`, the iterated wedge filtration
`{∧^n(range ι)}_{n ≥ 0}` is exhaustive (`main.tex` L589). -/
theorem iSup_wedgePow_eq_top_of_isConilpotent {S : Type w} [AddCommGroup S] [Module K S]
    [Coalgebra K S] (r : CoalgebraRetraction K C S) (hconil : r.IsConilpotent) :
    ⨆ n : ℕ, wedgePow (LinearMap.range r.ι.toLinearMap) n = ⊤ := by
  rw [eq_top_iff]
  intro c _
  obtain ⟨n, hn⟩ := r.isConilpotent_iff_forall_iterComul.mp hconil c
  refine Submodule.mem_iSup_of_mem n ?_
  rw [← ker_iterTensorMap_coidealProj_comp_iterComul r n, LinearMap.mem_ker, LinearMap.comp_apply]
  exact hn

end WedgePow

/-! ### 2. Theorem `\label{11}` Part (1): Simply colored coalgebras are pointed with a splitting -/

private lemma isAtom_groupLikeSpan {K : Type u} {C : Type v} [Field K] [AddCommGroup C]
    [Module K C] [Coalgebra K C] (g : GroupLike K C) :
    IsAtom (TauCeti.Subcoalgebra.groupLikeSpan (R := K) (C := C) g) := by
  refine ⟨fun hbot ↦ g.isGroupLikeElem_val.ne_zero ?_, fun D hD ↦ ?_⟩
  · exact TauCeti.Subcoalgebra.mem_bot.mp
      (hbot ▸ TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g)
  · ext x
    rw [TauCeti.Subcoalgebra.mem_bot]
    refine ⟨fun hxD ↦ ?_, fun hx0 ↦ hx0 ▸ zero_mem D⟩
    by_contra hx0
    obtain ⟨r, rfl⟩ := TauCeti.Subcoalgebra.mem_groupLikeSpan.mp (hD.le hxD)
    have hr0 : r ≠ 0 := fun hr ↦ hx0 (by simp [hr])
    have hgD : (g : C) ∈ D := by
      simpa [smul_smul, inv_mul_cancel₀ hr0] using SMulMemClass.smul_mem r⁻¹ hxD
    exact hD.ne (le_antisymm hD.le (TauCeti.Subcoalgebra.groupLikeSpan_le.mpr hgD))

private lemma groupLikeSetSpan_univ_le_coradical {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] :
    TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := C) Set.univ ≤ Coalgebra.coradical K C := by
  rw [TauCeti.Subcoalgebra.groupLikeSetSpan_le]
  intro g _
  let S : Coalgebra.SimpleSubcoalgebra K C := ⟨_, isAtom_groupLikeSpan g⟩
  exact S.le_coradical (TauCeti.Subcoalgebra.groupLike_mem_groupLikeSpan g)

namespace SimplyColoredCoalgebra

variable {K : Type u} {C : Type v} {G : Type w} [Field K] [AddCommGroup C] [Module K C]
variable [Coalgebra K C] (sc : SimplyColoredCoalgebra K C G)

private lemma map_top_ι_le_groupLikeSetSpan :
    (⊤ : TauCeti.Subcoalgebra K (G →₀ K)).map sc.ι ≤
      TauCeti.Subcoalgebra.groupLikeSetSpan (R := K) (C := C) Set.univ := by
  intro x hx
  obtain ⟨f, _, rfl⟩ := TauCeti.Subcoalgebra.mem_map.mp hx
  rw [TauCeti.Subcoalgebra.mem_groupLikeSetSpan]
  refine Finsupp.induction_linear f (by rw [map_zero]; exact zero_mem _)
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact add_mem h₁ h₂) fun g r ↦ ?_
  rw [sc.ι_single]
  exact Submodule.smul_mem _ r (Submodule.subset_span ⟨sc.color g, trivial, rfl⟩)

/-- The image of `sc.ι : (G →₀ K) →ₗc[K] C` as a subcoalgebra of `C` equals the coradical
`Coalgebra.coradical K C` (`main.tex` L589). -/
theorem coradical_eq_map_top_ι :
    Coalgebra.coradical K C = (⊤ : TauCeti.Subcoalgebra K (G →₀ K)).map sc.ι := by
  set D : TauCeti.Subcoalgebra K C := (⊤ : TauCeti.Subcoalgebra K (G →₀ K)).map sc.ι
  have hDsub : D.toSubmodule = LinearMap.range sc.ι.toLinearMap := by
    rw [TauCeti.Subcoalgebra.map_toSubmodule, TauCeti.Subcoalgebra.top_toSubmodule,
      Submodule.map_top]
  have hle₁ : Coalgebra.coradical K C ≤ D :=
    Coalgebra.coradical_le_of_iSup_wedge_eq_top D (wedgePow D.toSubmodule) le_rfl (fun _ ↦ le_rfl)
      (by
        rw [hDsub, ← sc.toRetraction_ι]
        exact iSup_wedgePow_eq_top_of_isConilpotent sc.toRetraction sc.toRetraction_isConilpotent)
  exact le_antisymm hle₁ (sc.map_top_ι_le_groupLikeSetSpan.trans groupLikeSetSpan_univ_le_coradical)

/-- `LinearMap.range sc.ι.toLinearMap` equals the underlying submodule of `Coalgebra.coradical K C`.
-/
theorem range_ι_eq_coradical :
    LinearMap.range sc.ι.toLinearMap = (Coalgebra.coradical K C).toSubmodule := by
  rw [sc.coradical_eq_map_top_ι, TauCeti.Subcoalgebra.map_toSubmodule,
    TauCeti.Subcoalgebra.top_toSubmodule, Submodule.map_top]

/-- **Theorem `\label{11}` Part (1a)** (`main.tex` L583, L589, L97): every simply colored coalgebra
over a field `K` is pointed. -/
theorem isPointed (sc : SimplyColoredCoalgebra K C G) : Coalgebra.IsPointed K C := by
  rw [Coalgebra.isPointed_iff_coradical_eq_groupLikeSetSpan]
  refine le_antisymm ?_ groupLikeSetSpan_univ_le_coradical
  rw [sc.coradical_eq_map_top_ι]
  exact sc.map_top_ι_le_groupLikeSetSpan

/-- Canonical bijection `G ≃ GroupLike K C` induced by `sc.color` over a field `K` (from
Corollary `\label{14}`(1), `cor14_part1_field`). -/
noncomputable def colorEquiv : G ≃ GroupLike K C :=
  Equiv.ofBijective sc.color
    ⟨fun g₁ g₂ h ↦ by
        have h1 : Finsupp.single g₁ (1 : K) = Finsupp.single g₂ 1 := by
          rw [← sc.δ_color g₁, ← sc.δ_color g₂, h]
        have h2 := congrArg (fun f : G →₀ K ↦ f g₁) h1
        by_contra hne
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h2
        exact one_ne_zero h2,
     fun t ↦ by
        obtain ⟨g, hg, _⟩ := cor14_part1_field sc t.2
        exact ⟨g, GroupLike.val_injective hg.symm⟩⟩

@[simp] theorem colorEquiv_apply (g : G) : sc.colorEquiv g = sc.color g := (rfl)
@[simp] theorem color_colorEquiv_symm (t : GroupLike K C) : sc.color (sc.colorEquiv.symm t) = t :=
  sc.colorEquiv.apply_symm_apply t

/-- The coalgebra retraction `C →ₗc[K] Coalgebra.coradical K C` induced by a simply colored
coalgebra over a field `K` (`c ↦ sc.ι (sc.δ c)`). -/
noncomputable def coradicalRetraction : C →ₗc[K] Coalgebra.coradical K C :=
  PaperLib.CoalgHom.codRestrict (sc.ι.comp sc.δ) (Coalgebra.coradical K C) fun c ↦ by
    rw [sc.coradical_eq_map_top_ι]
    exact TauCeti.Subcoalgebra.mem_map_of_mem sc.ι (TauCeti.Subcoalgebra.mem_top (sc.δ c))

@[simp] theorem coe_coradicalRetraction_apply (c : C) :
    (sc.coradicalRetraction c : C) = sc.ι (sc.δ c) := by
  rw [coradicalRetraction, PaperLib.CoalgHom.coe_codRestrict_apply, CoalgHom.comp_apply]

theorem coradicalRetraction_coe (x : Coalgebra.coradical K C) :
    sc.coradicalRetraction (x : C) = x := by
  apply Subtype.ext
  rw [coe_coradicalRetraction_apply]
  have hx : (x : C) ∈ LinearMap.range sc.ι.toLinearMap := by
    rw [sc.range_ι_eq_coradical]; exact x.2
  obtain ⟨f, hf⟩ := hx
  change sc.ι f = (x : C) at hf
  have hδι : sc.δ (sc.ι f) = f := by
    simpa only [toRetraction_δ, toRetraction_ι] using sc.toRetraction.δ_ι f
  rw [← hf, hδι]

theorem ker_coradicalRetraction_eq_coideal :
    LinearMap.ker sc.coradicalRetraction.toLinearMap = sc.coideal := by
  ext c
  rw [LinearMap.mem_ker, sc.mem_coideal_iff]
  constructor
  · intro h
    have hc : sc.ι (sc.δ c) = 0 := by
      rw [← sc.coe_coradicalRetraction_apply]
      exact congrArg Subtype.val h
    have hδ : sc.δ (sc.ι (sc.δ c)) = sc.δ c := by
      simpa only [toRetraction_δ, toRetraction_ι] using sc.toRetraction.δ_ι (sc.δ c)
    rw [hc, map_zero] at hδ
    exact hδ.symm
  · intro h
    apply Subtype.ext
    change (sc.coradicalRetraction c : C) = 0
    rw [sc.coe_coradicalRetraction_apply, h, map_zero]

/-- **Theorem `\label{11}` Part (1)** (`main.tex` L583, L589, L97): every simply colored coalgebra
`(C, G, δ)` over a field `K` canonically yields a pointed coalgebra with a coradical splitting
`(C, coradicalRetraction)`. -/
noncomputable def toCoradicalSplitting : CoradicalSplitting K C where
  isPointed := sc.isPointed
  δ := sc.coradicalRetraction
  δ_coe := sc.coradicalRetraction_coe

@[simp] theorem toCoradicalSplitting_δ : sc.toCoradicalSplitting.δ = sc.coradicalRetraction := (rfl)

@[simp] theorem toCoradicalSplitting_coideal : sc.toCoradicalSplitting.coideal = sc.coideal := by
  rw [CoradicalSplitting.coideal_def, toCoradicalSplitting_δ, sc.ker_coradicalRetraction_eq_coideal]

@[simp] theorem toCoradicalSplitting_reducedComul :
    sc.toCoradicalSplitting.toRetraction.reducedComul = sc.toRetraction.reducedComul := by
  have hidem : sc.toCoradicalSplitting.toRetraction.idem = sc.toRetraction.idem := by
    ext x
    rw [CoradicalSplitting.toRetraction_idem_apply, toCoradicalSplitting_δ,
      sc.coe_coradicalRetraction_apply, CoalgebraRetraction.idem_apply, toRetraction_ι,
      toRetraction_δ]
  ext c
  rw [CoalgebraRetraction.reducedComul_apply, CoalgebraRetraction.reducedComul_apply, hidem]

end SimplyColoredCoalgebra

/-! ### 3. Theorem `\label{11}` Part (2) and canonical bijection with coradical splittings -/

private lemma inf_range_rTensor_lTensor_eq_range_map {K : Type u} {V₁ V₂ : Type v} [Field K]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (U₁ : Submodule K V₁) (U₂ : Submodule K V₂) :
    LinearMap.range (U₁.subtype.rTensor V₂) ⊓ LinearMap.range (U₂.subtype.lTensor V₁) =
      LinearMap.range (TensorProduct.map U₁.subtype U₂.subtype) := by
  refine le_antisymm ?_ (le_inf ?_ ?_)
  · intro t ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl U₁
    obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl U₂
    let p₁ : V₁ →ₗ[K] U₁ := U₁.projectionOnto W₁ hW₁
    let p₂ : V₂ →ₗ[K] U₂ := U₂.projectionOnto W₂ hW₂
    have hp₁ : p₁ ∘ₗ U₁.subtype = LinearMap.id := by
      ext ⟨u, hu⟩; exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₁ ⟨u, hu⟩)
    have hp₂ : p₂ ∘ₗ U₂.subtype = LinearMap.id := by
      ext ⟨u, hu⟩; exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hW₂ ⟨u, hu⟩)
    have h1 : (U₁.subtype ∘ₗ p₁).rTensor V₂ t = t := by
      rw [← ht₁, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, LinearMap.comp_assoc, hp₁,
        LinearMap.comp_id]
    have h2 : (U₂.subtype ∘ₗ p₂).lTensor V₁ t = t := by
      rw [← ht₂, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.comp_assoc, hp₂,
        LinearMap.comp_id]
    refine ⟨TensorProduct.map p₁ p₂ t, ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    have hsplit : TensorProduct.map (U₁.subtype ∘ₗ p₁) (U₂.subtype ∘ₗ p₂) =
        (U₁.subtype ∘ₗ p₁).rTensor V₂ ∘ₗ (U₂.subtype ∘ₗ p₂).lTensor V₁ := by
      apply TensorProduct.ext'; intro _ _; rfl
    rw [hsplit, LinearMap.comp_apply, h2, h1]
  · rintro _ ⟨z, rfl⟩
    refine ⟨U₂.subtype.lTensor U₁ z, ?_⟩
    rw [← LinearMap.comp_apply]
    have h : U₁.subtype.rTensor V₂ ∘ₗ U₂.subtype.lTensor U₁ =
        TensorProduct.map U₁.subtype U₂.subtype := by
      apply TensorProduct.ext'; intro _ _; rfl
    rw [h]
  · rintro _ ⟨z, rfl⟩
    refine ⟨U₁.subtype.rTensor U₂ z, ?_⟩
    rw [← LinearMap.comp_apply]
    have h : U₂.subtype.lTensor V₁ ∘ₗ U₁.subtype.rTensor U₂ =
        TensorProduct.map U₁.subtype U₂.subtype := by
      apply TensorProduct.ext'; intro _ _; rfl
    rw [h]

namespace CoradicalSplitting

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
variable (sp : CoradicalSplitting K C)

/-- The filtered coideal `I_n = C_n ∩ ker δ` (`main.tex` L590). -/
noncomputable def coidealFiltration (n : ℕ) : Submodule K C :=
  (Coalgebra.coradicalFiltration K C n).toSubmodule ⊓ sp.coideal

theorem coidealFiltration_def (n : ℕ) :
    sp.coidealFiltration n = (Coalgebra.coradicalFiltration K C n).toSubmodule ⊓ sp.coideal := (rfl)

@[simp] theorem mem_coidealFiltration_iff {n : ℕ} {x : C} :
    x ∈ sp.coidealFiltration n ↔ x ∈ Coalgebra.coradicalFiltration K C n ∧ x ∈ sp.coideal :=
  Iff.rfl

/-- `I_0 = C_0 ∩ ker δ = ⊥` (`main.tex` L590). -/
@[simp] theorem coidealFiltration_zero : sp.coidealFiltration 0 = ⊥ := by
  rw [coidealFiltration_def, Coalgebra.coradicalFiltration_zero,
    sp.isCompl_coradical_coideal.inf_eq_bot]

/-- Projection onto `I = ker δ` preserves each coradical filtration layer `C_n`, mapping `C_n` into
`I_n = C_n ∩ I`. -/
private lemma coidealProjEnd_mem_coidealFiltration {n : ℕ} {y : C}
    (hy : y ∈ Coalgebra.coradicalFiltration K C n) :
    sp.toRetraction.coidealProjEnd y ∈ sp.coidealFiltration n := by
  refine ⟨?_, sp.toRetraction.coidealProjEnd_mem_coideal y⟩
  rw [CoalgebraRetraction.coidealProjEnd_apply, toRetraction_ι, toRetraction_δ,
    PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  have hδ : (sp.δ y : C) ∈ (Coalgebra.coradicalFiltration K C n).toSubmodule :=
    Coalgebra.coradicalFiltration_mono K C (Nat.zero_le n)
      (by rw [Coalgebra.coradicalFiltration_zero]; exact (sp.δ y).2)
  exact sub_mem hy hδ

/-- **Montgomery Theorem 5.4.1 step** (`main.tex` L590): for any pointed coalgebra with a
coradical splitting `(C, δ)` over a field `K`, the reduced comultiplication satisfies
`Δ̄(I_{n+1}) ⊆ I_n ⊗ I_n` where `I_n = C_n ∩ ker δ`. -/
theorem reducedComul_mem_coidealFiltration_tensor (n : ℕ) {x : C}
    (hx : x ∈ sp.coidealFiltration (n + 1)) :
    sp.toRetraction.reducedComul x ∈
      LinearMap.range
        (TensorProduct.map (sp.coidealFiltration n).subtype (sp.coidealFiltration n).subtype) := by
  rw [← inf_range_rTensor_lTensor_eq_range_map, Submodule.mem_inf]
  rw [sp.toRetraction.reducedComul_eq_map_coidealProjEnd hx.2]
  have hcomul_left : Coalgebra.comul (R := K) x ∈
      LinearMap.range ((Coalgebra.coradicalFiltration K C n).toSubmodule.subtype.rTensor C) ⊔
        LinearMap.range ((Coalgebra.coradical K C).toSubmodule.subtype.lTensor C) := by
    have hmem : x ∈ Coalgebra.wedge (Coalgebra.coradicalFiltration K C n).toSubmodule
        (Coalgebra.coradical K C).toSubmodule := by
      have hx' : x ∈ (Coalgebra.coradicalFiltration K C (n + 1)).toSubmodule := hx.1
      rw [Coalgebra.coradicalFiltration_succ, TauCeti.Subcoalgebra.wedge_toSubmodule] at hx'
      exact hx'
    rw [Coalgebra.wedge_eq_comap_comul, Submodule.mem_comap] at hmem
    exact hmem
  have hcomul_right : Coalgebra.comul (R := K) x ∈
      LinearMap.range ((Coalgebra.coradical K C).toSubmodule.subtype.rTensor C) ⊔
        LinearMap.range ((Coalgebra.coradicalFiltration K C n).toSubmodule.subtype.lTensor C) := by
    have hmem : x ∈ Coalgebra.wedge (Coalgebra.coradical K C).toSubmodule
        (Coalgebra.coradicalFiltration K C n).toSubmodule := by
      have hx' : x ∈ (Coalgebra.coradicalFiltration K C (n + 1)).toSubmodule := hx.1
      rw [← wedgePow_coradical_eq_coradicalFiltration, wedgePow_succ_left,
        wedgePow_coradical_eq_coradicalFiltration] at hx'
      exact hx'
    rw [Coalgebra.wedge_eq_comap_comul, Submodule.mem_comap] at hmem
    exact hmem
  have hkill : sp.toRetraction.coidealProjEnd ∘ₗ (Coalgebra.coradical K C).toSubmodule.subtype =
      0 := by
    ext ⟨y, hy⟩
    simp [PaperLib.Subcoalgebra.subtypeCoalgHom_apply, sp.δ_coe ⟨y, hy⟩]
  let pIn : (Coalgebra.coradicalFiltration K C n).toSubmodule →ₗ[K] sp.coidealFiltration n :=
    (sp.toRetraction.coidealProjEnd ∘ₗ
      (Coalgebra.coradicalFiltration K C n).toSubmodule.subtype).codRestrict
      (sp.coidealFiltration n) fun y ↦ sp.coidealProjEnd_mem_coidealFiltration y.2
  constructor
  · rw [Submodule.mem_sup] at hcomul_left
    obtain ⟨t₁, ⟨u₁, rfl⟩, t₂, ⟨u₂, rfl⟩, hsum⟩ := hcomul_left
    rw [← hsum, map_add]
    have ht₂ : TensorProduct.map sp.toRetraction.coidealProjEnd sp.toRetraction.coidealProjEnd
        ((Coalgebra.coradical K C).toSubmodule.subtype.lTensor C u₂) = 0 := by
      rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hkill,
        TensorProduct.map_zero_right, LinearMap.zero_apply]
    rw [ht₂, add_zero]
    refine ⟨TensorProduct.map pIn sp.toRetraction.coidealProjEnd u₁, ?_⟩
    have hlin : (sp.coidealFiltration n).subtype.rTensor C ∘ₗ
          TensorProduct.map pIn sp.toRetraction.coidealProjEnd =
        TensorProduct.map sp.toRetraction.coidealProjEnd sp.toRetraction.coidealProjEnd ∘ₗ
          (Coalgebra.coradicalFiltration K C n).toSubmodule.subtype.rTensor C := by
      apply TensorProduct.ext'; intro _ _; rfl
    exact LinearMap.congr_fun hlin u₁
  · rw [Submodule.mem_sup] at hcomul_right
    obtain ⟨t₁, ⟨u₁, rfl⟩, t₂, ⟨u₂, rfl⟩, hsum⟩ := hcomul_right
    rw [← hsum, map_add]
    have ht₁ : TensorProduct.map sp.toRetraction.coidealProjEnd sp.toRetraction.coidealProjEnd
        ((Coalgebra.coradical K C).toSubmodule.subtype.rTensor C u₁) = 0 := by
      rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hkill,
        TensorProduct.map_zero_left, LinearMap.zero_apply]
    rw [ht₁, zero_add]
    refine ⟨TensorProduct.map sp.toRetraction.coidealProjEnd pIn u₂, ?_⟩
    have hlin : (sp.coidealFiltration n).subtype.lTensor C ∘ₗ
          TensorProduct.map sp.toRetraction.coidealProjEnd pIn =
        TensorProduct.map sp.toRetraction.coidealProjEnd sp.toRetraction.coidealProjEnd ∘ₗ
          (Coalgebra.coradicalFiltration K C n).toSubmodule.subtype.lTensor C := by
      apply TensorProduct.ext'; intro _ _; rfl
    exact LinearMap.congr_fun hlin u₂

/-- Every element of `I_n = C_n ∩ ker δ` is annihilated by `Δ̄^{(n)}` (`main.tex` L590). -/
theorem iterReducedComul_eq_zero_of_mem_coidealFiltration :
    ∀ (n : ℕ) {x : C}, x ∈ sp.coidealFiltration n → sp.toRetraction.iterReducedComul n x = 0
  | 0, x, hx => by
      rw [coidealFiltration_zero, Submodule.mem_bot] at hx
      simp [hx]
  | n + 1, x, hx => by
      obtain ⟨t, ht⟩ := sp.reducedComul_mem_coidealFiltration_tensor n hx
      rw [CoalgebraRetraction.iterReducedComul_succ, LinearMap.comp_apply, ← ht]
      have hzero : sp.toRetraction.iterReducedComul n ∘ₗ (sp.coidealFiltration n).subtype = 0 := by
        ext ⟨y, hy⟩
        exact iterReducedComul_eq_zero_of_mem_coidealFiltration n hy
      rw [LinearMap.lTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hzero,
        TensorProduct.map_zero_right, LinearMap.zero_apply]

/-- Every coradical splitting on a pointed coalgebra over a field `K` is conilpotent
(`main.tex` L590). -/
theorem toRetraction_isConilpotent : sp.toRetraction.IsConilpotent := by
  rw [CoalgebraRetraction.isConilpotent_def]
  intro x hx
  have hmem : x ∈ ⨆ n : ℕ, Coalgebra.coradicalFiltration K C n :=
    (Coalgebra.iSup_coradicalFiltration_eq_top K C).symm ▸ trivial
  obtain ⟨n, hn⟩ := (TauCeti.Subcoalgebra.mem_iSup_of_directed
    (fun m k ↦ ⟨max m k, Coalgebra.coradicalFiltration_mono K C (le_max_left m k),
      Coalgebra.coradicalFiltration_mono K C (le_max_right m k)⟩)).mp hmem
  exact ⟨n, iterReducedComul_eq_zero_of_mem_coidealFiltration sp n ⟨hn, hx⟩⟩

/-- **Theorem `\label{11}` Part (2)** (`main.tex` L584, L590, L98): a pointed coalgebra with a
coradical splitting `(C, δ)` canonically gives rise to a simply colored coalgebra structure
`(C, GroupLike K C, e⁻¹ ∘ δ)` indexed by all set-like elements of `C`. -/
noncomputable def toSimplyColored : SimplyColoredCoalgebra K C (GroupLike K C) where
  color := id
  δ := sp.isPointed.groupLikeFinsuppEquivCoradical.symm.toCoalgHom.comp sp.δ
  δ_color g := by
    let e := sp.isPointed.groupLikeFinsuppEquivCoradical
    have hge : (e (Finsupp.single g 1) : C) = (g : C) := by simp [e]
    have hδg : sp.δ (g : C) = e (Finsupp.single g 1) := by rw [← hge, sp.δ_coe]
    change e.symm (sp.δ (g : C)) = Finsupp.single g 1
    rw [hδg, e.symm_apply_apply]
  conilpotent := by
    let e := sp.isPointed.groupLikeFinsuppEquivCoradical
    have hι : (sp.toRetraction.mapTarget e.symm).ι = Finsupp.liftGroupLikeCoalgHom id := by
      apply Finsupp.coalgHom_ext_single
      intro g
      rw [CoalgebraRetraction.mapTarget_ι, CoalgHom.comp_apply, toRetraction_ι,
        PaperLib.Subcoalgebra.subtypeCoalgHom_apply, Finsupp.liftGroupLikeCoalgHom_single]
      exact Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single sp.isPointed g 1
    have hreq :
        ({ ι := Finsupp.liftGroupLikeCoalgHom id
           δ := e.symm.toCoalgHom.comp sp.δ
           retract := by
             apply Finsupp.coalgHom_ext_single
             intro g
             have hge : (e (Finsupp.single g 1) : C) = (g : C) := by simp [e]
             have hδg : sp.δ (g : C) = e (Finsupp.single g 1) := by rw [← hge, sp.δ_coe]
             simp [CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single, hδg] } :
          CoalgebraRetraction K C (GroupLike K C →₀ K)) = sp.toRetraction.mapTarget e.symm :=
      retraction_eq hι.symm (CoalgebraRetraction.mapTarget_δ sp.toRetraction e.symm).symm
    rw [hreq, CoalgebraRetraction.mapTarget_isConilpotent_iff]
    exact sp.toRetraction_isConilpotent

@[simp] theorem toSimplyColored_color : sp.toSimplyColored.color = id := (rfl)

@[simp] theorem toSimplyColored_δ :
    sp.toSimplyColored.δ =
      sp.isPointed.groupLikeFinsuppEquivCoradical.symm.toCoalgHom.comp sp.δ := (rfl)

@[simp] theorem toSimplyColored_coideal : sp.toSimplyColored.coideal = sp.coideal := by
  ext c
  simp [SimplyColoredCoalgebra.mem_coideal_iff, CoalgHom.comp_apply]

/-- First round-trip identity for Theorem `\label{11}`: converting a coradical splitting to a simply
colored coalgebra and back recovers the exact same coradical splitting. -/
@[simp] theorem toSimplyColored_toCoradicalSplitting :
    sp.toSimplyColored.toCoradicalSplitting = sp := by
  apply CoradicalSplitting.ext
  apply CoalgHom.ext
  intro c
  apply Subtype.ext
  have hι : sp.toSimplyColored.ι =
      (PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)).comp
        sp.isPointed.groupLikeFinsuppEquivCoradical.toCoalgHom := by
    apply Finsupp.coalgHom_ext_single
    intro g
    rw [SimplyColoredCoalgebra.ι_single, CoalgHom.comp_apply,
      PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
    exact (Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single sp.isPointed g 1).symm
  rw [SimplyColoredCoalgebra.toCoradicalSplitting_δ,
    SimplyColoredCoalgebra.coe_coradicalRetraction_apply, hι, toSimplyColored_δ,
    CoalgHom.comp_apply, CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  change (sp.isPointed.groupLikeFinsuppEquivCoradical
    (sp.isPointed.groupLikeFinsuppEquivCoradical.symm (sp.δ c)) : C) = (sp.δ c : C)
  rw [CoalgEquiv.apply_symm_apply]

end CoradicalSplitting

/-- Explicit-binder form of **Theorem `\label{11}` Part (2)** (`main.tex` L584, L590, L98):
given a pointed `K`-coalgebra `C` and a coalgebra retraction `δ : C →ₗc[K] Coalgebra.coradical K C`,
construct the canonical simply colored coalgebra structure indexed by `GroupLike K C`. -/
noncomputable def simplyColoredOfPointedSplitting {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : Coalgebra.IsPointed K C)
    (δ : C →ₗc[K] Coalgebra.coradical K C)
    (hδ : ∀ x : Coalgebra.coradical K C, δ (x : C) = x) :
    SimplyColoredCoalgebra K C (GroupLike K C) :=
  (⟨hC, δ, hδ⟩ : CoradicalSplitting K C).toSimplyColored

/-- Compatibility of the round trip for a general index type `G`: for any
`sc : SimplyColoredCoalgebra K C G` over a field `K`, transporting `sc.δ` along the canonical
bijection `sc.colorEquiv : G ≃ GroupLike K C` yields `sc.toCoradicalSplitting.toSimplyColored.δ`. -/
theorem SimplyColoredCoalgebra.domCongr_comp_δ_eq_toCoradicalSplitting_toSimplyColored_δ
    {K : Type u} {C : Type v} {G : Type w} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
    (sc : SimplyColoredCoalgebra K C G) :
    (Finsupp.domCongrCoalgEquiv K sc.colorEquiv).toCoalgHom.comp sc.δ =
      sc.toCoradicalSplitting.toSimplyColored.δ := by
  let e := sc.isPointed.groupLikeFinsuppEquivCoradical
  have hcomp : (PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)).comp
        (e.toCoalgHom.comp (Finsupp.domCongrCoalgEquiv K sc.colorEquiv).toCoalgHom) = sc.ι := by
    apply Finsupp.coalgHom_ext_single
    intro g
    rw [CoalgHom.comp_apply, CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
      SimplyColoredCoalgebra.ι_single]
    change (e (Finsupp.domCongrCoalgEquiv K sc.colorEquiv (Finsupp.single g 1)) : C) =
      (1 : K) • (sc.color g : C)
    rw [Finsupp.domCongrCoalgEquiv_apply, Finsupp.mapDomain_single, colorEquiv_apply]
    exact Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single sc.isPointed (sc.color g) 1
  apply CoalgHom.ext
  intro c
  apply e.injective
  apply Subtype.ext
  have hL : (e ((Finsupp.domCongrCoalgEquiv K sc.colorEquiv) (sc.δ c)) : C) = sc.ι (sc.δ c) := by
    have := CoalgHom.congr_fun hcomp (sc.δ c)
    simpa [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using this
  have hR : (e (sc.toCoradicalSplitting.toSimplyColored.δ c) : C) = sc.ι (sc.δ c) := by
    rw [CoradicalSplitting.toSimplyColored_δ, CoalgHom.comp_apply]
    change (e (e.symm (sc.toCoradicalSplitting.δ c)) : C) = sc.ι (sc.δ c)
    rw [e.apply_symm_apply, toCoradicalSplitting_δ, coe_coradicalRetraction_apply]
  exact hL.trans hR.symm

/-- Second round-trip identity for Theorem `\label{11}`: when `sc` is already indexed by
`GroupLike K C` via `sc.color = id`, converting to a coradical splitting and back recovers `sc`. -/
theorem SimplyColoredCoalgebra.toCoradicalSplitting_toSimplyColored {K : Type u} {C : Type v}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
    (sc : SimplyColoredCoalgebra K C (GroupLike K C)) (hcolor : sc.color = id) :
    sc.toCoradicalSplitting.toSimplyColored = sc := by
  have heq : sc.colorEquiv = Equiv.refl (GroupLike K C) := by
    ext g; simp [hcolor]
  have hδ : sc.toCoradicalSplitting.toSimplyColored.δ = sc.δ := by
    rw [← sc.domCongr_comp_δ_eq_toCoradicalSplitting_toSimplyColored_δ, heq,
      Finsupp.domCongrCoalgEquiv_refl]
    apply CoalgHom.ext; intro c; rfl
  exact simplyColored_eq hcolor.symm hδ

/-- **Theorem `\label{11}` (Bijection form)** (`main.tex` L580–L595, L94–L100): over a field `K`,
simply colored coalgebra structures on `C` indexed by `GroupLike K C` (with `color = id`) are in
canonical bijection with pointed coradical splittings `CoradicalSplitting K C`. -/
noncomputable def simplyColoredEquivCoradicalSplitting (K : Type u) (C : Type v) [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] :
    {sc : SimplyColoredCoalgebra K C (GroupLike K C) // sc.color = id} ≃
      CoradicalSplitting K C where
  toFun sc := sc.1.toCoradicalSplitting
  invFun sp := ⟨sp.toSimplyColored, rfl⟩
  left_inv sc := Subtype.ext (sc.1.toCoradicalSplitting_toSimplyColored sc.2)
  right_inv sp := sp.toSimplyColored_toCoradicalSplitting

@[simp] theorem simplyColoredEquivCoradicalSplitting_apply {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C]
    (sc : {sc : SimplyColoredCoalgebra K C (GroupLike K C) // sc.color = id}) :
    simplyColoredEquivCoradicalSplitting K C sc = sc.1.toCoradicalSplitting := (rfl)

@[simp] theorem simplyColoredEquivCoradicalSplitting_symm_apply {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] (sp : CoradicalSplitting K C) :
    ((simplyColoredEquivCoradicalSplitting K C).symm sp).1 = sp.toSimplyColored := (rfl)

/-! ### 4. Introduction Remark (`main.tex` L102): Coaugmented conilpotent coalgebras -/

/-- A coaugmented coalgebra `C` over `R` is **conilpotent** if every element of the augmentation
coideal `ker ε` is annihilated by some iterated reduced comultiplication
`iterMap (Coalgebra.reducedComul R C) n`. -/
def IsCoaugmentedConilpotent (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] [Coalgebra.Coaugmented R C] : Prop :=
  ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := R) (A := C)),
    ∃ n : ℕ, iterMap (Coalgebra.reducedComul R C) n x = 0

theorem isCoaugmentedConilpotent_def (R : Type u) (C : Type v) [CommRing R] [AddCommGroup C]
    [Module R C] [Coalgebra R C] [Coalgebra.Coaugmented R C] :
    IsCoaugmentedConilpotent R C ↔
      ∀ x ∈ LinearMap.ker (Coalgebra.counit (R := R) (A := C)),
        ∃ n : ℕ, iterMap (Coalgebra.reducedComul R C) n x = 0 :=
  Iff.rfl

/-- When a pointed coalgebra with a splitting `(C, δ)` has a unique group-like element `g₀`, the
splitting `δ` is uniquely determined by the counit: `(δ c : C) = ε(c) • g₀`. -/
theorem CoradicalSplitting.coe_δ_eq_counit_smul_of_subsingleton_groupLike {K : Type u} {C : Type v}
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C] (sp : CoradicalSplitting K C)
    [Subsingleton (GroupLike K C)] (g₀ : GroupLike K C) (c : C) :
    (sp.δ c : C) = Coalgebra.counit (R := K) c • (g₀ : C) := by
  let e := sp.isPointed.groupLikeFinsuppEquivCoradical
  set f : GroupLike K C →₀ K := e.symm (sp.δ c)
  have hf : f = Finsupp.single g₀ (f g₀) := by
    ext g
    rw [Subsingleton.elim g g₀, Finsupp.single_eq_same]
  have hval : (sp.δ c : C) = f g₀ • (g₀ : C) := by
    calc (sp.δ c : C) = (e f : C) := by simp [f]
      _ = (e (Finsupp.single g₀ (f g₀)) : C) := congrArg (fun v ↦ (e v : C)) hf
      _ = f g₀ • (g₀ : C) := Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single _ g₀ _
  have hε : f g₀ = Coalgebra.counit (R := K) c := by
    have h1 := CoalgHomClass.counit_comp_apply
      ((PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)).comp sp.δ) c
    rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1
    rw [hval, map_smul, g₀.2.counit_eq_one, smul_eq_mul, mul_one] at h1
    exact h1
  rw [hval, hε]

/-- **Introduction Remark** (`main.tex` L102, fixed coaugmentation): a coaugmented coalgebra `C`
over a field `K` is conilpotent if and only if `C` admits a pointed coradical splitting and has a
unique group-like element (`Subsingleton (GroupLike K C)`). -/
theorem isCoaugmentedConilpotent_iff_coradicalSplitting_subsingleton (K : Type u) (C : Type v)
    [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C] [Coalgebra.Coaugmented K C] :
    IsCoaugmentedConilpotent K C ↔
      Nonempty (CoradicalSplitting K C) ∧ Subsingleton (GroupLike K C) := by
  constructor
  · intro hconil
    let sc : SimplyColoredCoalgebra K C Unit := SimplyColoredCoalgebra.ofCoaugmented hconil
    refine ⟨⟨sc.toCoradicalSplitting⟩, sc.colorEquiv.symm.injective.subsingleton⟩
  · rintro ⟨⟨sp⟩, hsub⟩
    have hidem : sp.toRetraction.idem.toLinearMap =
        LinearMap.toSpanSingleton K C (Coalgebra.coaugUnit K C) ∘ₗ
          Coalgebra.counit (R := K) (A := C) := by
      ext c
      change sp.toRetraction.idem c = Coalgebra.counit (R := K) c • Coalgebra.coaugUnit K C
      rw [sp.toRetraction_idem_apply]
      simpa [Coalgebra.val_coaugGroupLike] using
        sp.coe_δ_eq_counit_smul_of_subsingleton_groupLike (Coalgebra.coaugGroupLike K C) c
    have hred : sp.toRetraction.reducedComul = Coalgebra.reducedComul K C := by
      ext c
      rw [CoalgebraRetraction.reducedComul_apply, Coalgebra.reducedComul_apply, hidem,
        LinearMap.lTensor_comp, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        Coalgebra.lTensor_counit_comul, Coalgebra.rTensor_counit_comul]
      simp [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]; abel
    intro x hx
    have hxI : x ∈ sp.coideal := by
      rw [sp.mem_coideal_iff]
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero,
        sp.coe_δ_eq_counit_smul_of_subsingleton_groupLike (Coalgebra.coaugGroupLike K C) x,
        LinearMap.mem_ker.mp hx, zero_smul]
    obtain ⟨n, hn⟩ := sp.toRetraction.isConilpotent_def.mp sp.toRetraction_isConilpotent x hxI
    exact ⟨n, by rw [← hred, ← CoalgebraRetraction.iterReducedComul_def]; exact hn⟩

/-- **Introduction Remark** (`main.tex` L102, existential form): a coalgebra `C` over a field `K`
admits a coaugmented conilpotent structure if and only if it is a pointed coalgebra with a
splitting whose set of set-like elements has cardinality `1` (`Nonempty` and `Subsingleton`). -/
theorem exists_coaugmentedConilpotent_iff_coradicalSplitting_unique_groupLike (K : Type u)
    (C : Type v) [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C] :
    (∃ h : Coalgebra.Coaugmented K C, @IsCoaugmentedConilpotent K C _ _ _ _ h) ↔
      Nonempty (CoradicalSplitting K C) ∧ Nonempty (GroupLike K C) ∧
        Subsingleton (GroupLike K C) := by
  constructor
  · rintro ⟨h, hconil⟩
    let _ := h
    have ⟨hsp, hsub⟩ :=
      (isCoaugmentedConilpotent_iff_coradicalSplitting_subsingleton K C).mp hconil
    exact ⟨hsp, ⟨Coalgebra.coaugGroupLike K C⟩, hsub⟩
  · rintro ⟨hsp, ⟨g₀⟩, hsub⟩
    let h : Coalgebra.Coaugmented K C := ⟨g₀.toCoalgHom⟩
    refine ⟨h, ?_⟩
    let _ := h
    exact (isCoaugmentedConilpotent_iff_coradicalSplitting_subsingleton K C).mpr ⟨hsp, hsub⟩

/-! ### 5. Corollary (`main.tex` L596–L606): Subcoalgebras and directed union -/

private lemma coradical_coradical_eq_top {K : Type u} {C : Type v} [Field K] [AddCommGroup C]
    [Module K C] [Coalgebra K C] (hC : Coalgebra.IsPointed K C) :
    Coalgebra.coradical K (Coalgebra.coradical K C) = ⊤ := by
  let e := hC.groupLikeFinsuppEquivCoradical
  rw [Coalgebra.coradical_eq_map_of_surjective_of_isPointed (Coalgebra.isPointed_finsupp K _)
      e.surjective,
    (Coalgebra.isCosemisimple_iff K (GroupLike K C →₀ K)).mp
      (Coalgebra.isCosemisimple_finsupp K _)]
  ext x
  simp only [TauCeti.Subcoalgebra.mem_map, TauCeti.Subcoalgebra.mem_top, true_and, iff_true]
  exact ⟨e.symm x, e.apply_symm_apply x⟩

private lemma coradical_subcoalgebra_coradical_eq_top {K : Type u} {C : Type v} [Field K]
    [AddCommGroup C] [Module K C] [Coalgebra K C] (hC : Coalgebra.IsPointed K C)
    (E : TauCeti.Subcoalgebra K (Coalgebra.coradical K C)) :
    Coalgebra.coradical K E = ⊤ := by
  have hinf := Coalgebra.coradical_inf_eq K (Coalgebra.coradical K C) E
  rw [coradical_coradical_eq_top hC, inf_top_eq] at hinf
  ext x
  simp only [TauCeti.Subcoalgebra.mem_top, iff_true]
  have hx : PaperLib.Subcoalgebra.subtypeCoalgHom E x ∈
      (Coalgebra.coradical K E).map (PaperLib.Subcoalgebra.subtypeCoalgHom E) := by
    rw [hinf, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]; exact x.2
  obtain ⟨y, hy, hyx⟩ := TauCeti.Subcoalgebra.mem_map.mp hx
  exact PaperLib.Subcoalgebra.subtypeCoalgHom_injective E hyx ▸ hy

namespace CoradicalSplitting

variable {K : Type u} {C : Type v} [Field K] [AddCommGroup C] [Module K C] [Coalgebra K C]
variable (sp : CoradicalSplitting K C)

private lemma exists_coradical_eq_δ (D : TauCeti.Subcoalgebra K C) (d : D) :
    ∃ z : Coalgebra.coradical K D, (z.1 : C) = (sp.δ d.1 : C) := by
  have hD : Coalgebra.IsPointed K D := sp.isPointed.subcoalgebra D
  set E : TauCeti.Subcoalgebra K (Coalgebra.coradical K C) := D.map sp.δ
  let f : D →ₗc[K] E :=
    PaperLib.CoalgHom.codRestrict (sp.δ.comp (PaperLib.Subcoalgebra.subtypeCoalgHom D)) E
      fun y ↦ by
        rw [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
        exact TauCeti.Subcoalgebra.mem_map_of_mem sp.δ y.2
  have hf : Function.Surjective f := fun ⟨y, hy⟩ ↦ by
    obtain ⟨c, hcD, rfl⟩ := TauCeti.Subcoalgebra.mem_map.mp hy
    refine ⟨⟨c, hcD⟩, Subtype.ext ?_⟩
    rw [PaperLib.CoalgHom.coe_codRestrict_apply, CoalgHom.comp_apply,
      PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  have hcorE : Coalgebra.coradical K E = (Coalgebra.coradical K D).map f :=
    Coalgebra.coradical_eq_map_of_surjective_of_isPointed hD hf
  rw [coradical_subcoalgebra_coradical_eq_top sp.isPointed E] at hcorE
  have hmem : f d ∈ (Coalgebra.coradical K D).map f := by
    rw [← hcorE]; exact TauCeti.Subcoalgebra.mem_top _
  obtain ⟨z, hz, hfz⟩ := TauCeti.Subcoalgebra.mem_map.mp hmem
  have hzC : (z : C) ∈ D ⊓ Coalgebra.coradical K C := by
    rw [← Coalgebra.coradical_inf_eq K C D]
    have hm := TauCeti.Subcoalgebra.mem_map_of_mem (PaperLib.Subcoalgebra.subtypeCoalgHom D) hz
    rwa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
  have hδz : sp.δ (z : C) = ⟨(z : C), hzC.2⟩ := sp.δ_coe ⟨(z : C), hzC.2⟩
  have hδeq : sp.δ (z : C) = sp.δ d.1 := by
    have hval := congrArg Subtype.val hfz
    simpa [f, PaperLib.CoalgHom.coe_codRestrict_apply, CoalgHom.comp_apply,
      PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using hval
  exact ⟨⟨z, hz⟩, by rw [← hδeq, hδz]⟩

/-- Key invariance for **Corollary part (1)** (`main.tex` L603): for every subcoalgebra `D` of a
pointed coalgebra with a splitting `(C, δ)` over a field `K`, the splitting maps `D` into `D`. -/
theorem δ_mem_subcoalgebra (D : TauCeti.Subcoalgebra K C) (d : D) : (sp.δ d.1 : C) ∈ D := by
  obtain ⟨z, hz⟩ := sp.exists_coradical_eq_δ D d
  exact hz ▸ z.1.2

/-- Key invariance for **Corollary part (1)** (`main.tex` L603): for every subcoalgebra `D ≤ C`
and `d : D`, `sp.δ d` lies in the coradical `Coalgebra.coradical K D`. -/
theorem δ_mem_coradical_subcoalgebra (D : TauCeti.Subcoalgebra K C) (d : D) :
    (⟨(sp.δ d.1 : C), sp.δ_mem_subcoalgebra D d⟩ : D) ∈ Coalgebra.coradical K D := by
  obtain ⟨z, hz⟩ := sp.exists_coradical_eq_δ D d
  have hsub : (⟨(sp.δ d.1 : C), sp.δ_mem_subcoalgebra D d⟩ : D) = z.1 := Subtype.ext hz.symm
  exact hsub ▸ z.2

/-- **Corollary part (1) (coradical splitting form)** (`main.tex` L598, L603): a coradical
splitting `sp` on `C` restricts to a coradical splitting `sp.restrict D` on every subcoalgebra
`D ≤ C`, with `(sp.restrict D).δ d = sp.δ d` inside `C`. -/
noncomputable def restrict (D : TauCeti.Subcoalgebra K C) : CoradicalSplitting K D :=
  let δLin : D →ₗ[K] Coalgebra.coradical K D :=
    { toFun := fun d ↦
        ⟨⟨(sp.δ d.1 : C), sp.δ_mem_subcoalgebra D d⟩, sp.δ_mem_coradical_subcoalgebra D d⟩
      map_add' := fun x y ↦ Subtype.ext (Subtype.ext (by simp))
      map_smul' := fun r x ↦ Subtype.ext (Subtype.ext (by simp)) }
  { isPointed := sp.isPointed.subcoalgebra D
    δ :=
      { toLinearMap := δLin
        counit_comp := by
          ext d
          let inc : Coalgebra.coradical K D →ₗc[K] C :=
            (PaperLib.Subcoalgebra.subtypeCoalgHom D).comp
              (PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K D))
          have hL := CoalgHomClass.counit_comp_apply inc (δLin d)
          have hR := CoalgHomClass.counit_comp_apply
            ((PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)).comp sp.δ) d.1
          have hD := CoalgHomClass.counit_comp_apply
            (PaperLib.Subcoalgebra.subtypeCoalgHom D) d
          simp only [inc, δLin, CoalgHom.comp_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hL hR hD
          change Coalgebra.counit (R := K) (δLin d) = Coalgebra.counit (R := K) d
          rw [← hL, ← hD]
          exact hR
        map_comp_comul := by
          ext d
          let inc : Coalgebra.coradical K D →ₗc[K] C :=
            (PaperLib.Subcoalgebra.subtypeCoalgHom D).comp
              (PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K D))
          have hinj : Function.Injective inc.toLinearMap :=
            (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D).comp
              (PaperLib.Subcoalgebra.subtypeCoalgHom_injective (Coalgebra.coradical K D))
          apply TensorProduct.map_injective_of_flat_flat inc.toLinearMap inc.toLinearMap hinj hinj
          have hL : TensorProduct.map inc.toLinearMap inc.toLinearMap
              (Coalgebra.comul (R := K) (δLin d)) = Coalgebra.comul (R := K) (sp.δ d.1 : C) := by
            have := CoalgHomClass.map_comp_comul_apply inc (δLin d)
            simpa [inc, CoalgHom.comp_apply,
              PaperLib.Subcoalgebra.subtypeCoalgHom_apply, δLin] using this
          have hcomp : inc.toLinearMap ∘ₗ δLin =
              ((PaperLib.Subcoalgebra.subtypeCoalgHom
                  (Coalgebra.coradical K C)).comp sp.δ).toLinearMap ∘ₗ
                (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap := by
            ext y
            simp [inc, δLin, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          have hR : TensorProduct.map inc.toLinearMap inc.toLinearMap
              (TensorProduct.map δLin δLin (Coalgebra.comul (R := K) d)) =
              Coalgebra.comul (R := K) (sp.δ d.1 : C) := by
            rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, TensorProduct.map_comp,
              LinearMap.comp_apply]
            have h1 := CoalgHomClass.map_comp_comul_apply
              (PaperLib.Subcoalgebra.subtypeCoalgHom D) d
            rw [← CoalgHom.toLinearMap_eq_ofClass,
              PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h1
            rw [h1]
            have h2 := CoalgHomClass.map_comp_comul_apply
              ((PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K C)).comp sp.δ) d.1
            rw [← CoalgHom.toLinearMap_eq_ofClass] at h2
            simpa [CoalgHom.comp_apply, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using h2
          exact hR.trans hL.symm }
    δ_coe := fun x ↦ by
      apply Subtype.ext; apply Subtype.ext
      have hxC : (x.1 : C) ∈ Coalgebra.coradical K C := by
        have hmem : (x.1 : C) ∈ D ⊓ Coalgebra.coradical K C := by
          rw [← Coalgebra.coradical_inf_eq K C D]
          have hm := TauCeti.Subcoalgebra.mem_map_of_mem
            (PaperLib.Subcoalgebra.subtypeCoalgHom D) x.2
          rwa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
        exact hmem.2
      change (sp.δ (x.1 : C) : C) = (x.1 : C)
      exact congrArg Subtype.val (sp.δ_coe ⟨(x.1 : C), hxC⟩) }

@[simp] theorem coe_restrict_δ_apply (D : TauCeti.Subcoalgebra K C) (d : D) :
    (((sp.restrict D).δ d : D) : C) = (sp.δ d.1 : C) := (rfl)

@[simp] theorem restrict_coideal (D : TauCeti.Subcoalgebra K C) :
    (sp.restrict D).coideal =
      sp.coideal.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap := by
  ext d
  simp only [mem_coideal_iff, Submodule.mem_comap, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
  constructor
  · intro h
    apply Subtype.ext
    simpa [coe_restrict_δ_apply] using congrArg (fun x : Coalgebra.coradical K D ↦ (x.1 : C)) h
  · intro h
    apply Subtype.ext; apply Subtype.ext
    rw [coe_restrict_δ_apply, h]; rfl

/-- Restricted coradical splittings are compatible with every subcoalgebra inclusion `E₁ ≤ E₂`. -/
theorem restrict_compat_of_le {E₁ E₂ : TauCeti.Subcoalgebra K C} (hle : E₁ ≤ E₂) (x : E₁) :
    (((sp.restrict E₁).δ x : E₁) : C) = (((sp.restrict E₂).δ ⟨x.1, hle x.2⟩ : E₂) : C) := by
  rw [coe_restrict_δ_apply, coe_restrict_δ_apply]

end CoradicalSplitting

namespace SimplyColoredCoalgebra

variable {K : Type u} {C : Type v} {G : Type w} [Field K] [AddCommGroup C] [Module K C]
variable [Coalgebra K C] (sc : SimplyColoredCoalgebra K C G)

/-- Canonical bijection between colors of `sc` lying in a subcoalgebra `D` and `GroupLike K D`. -/
noncomputable def subcoalgebraColorEquiv (D : TauCeti.Subcoalgebra K C) :
    {g : G // (sc.color g : C) ∈ D} ≃ GroupLike K D where
  toFun g := ⟨⟨(sc.color g.1 : C), g.2⟩, by
    refine ⟨?_, ?_⟩
    · have hc := CoalgHomClass.counit_comp_apply
        (PaperLib.Subcoalgebra.subtypeCoalgHom D) ⟨(sc.color g.1 : C), g.2⟩
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hc
      rw [← hc]
      exact (sc.color g.1).2.counit_eq_one
    · apply TensorProduct.map_injective_of_flat_flat
        (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
        (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap
        (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
        (PaperLib.Subcoalgebra.subtypeCoalgHom_injective D)
      have hm := CoalgHomClass.map_comp_comul_apply
        (PaperLib.Subcoalgebra.subtypeCoalgHom D) ⟨(sc.color g.1 : C), g.2⟩
      rw [← CoalgHom.toLinearMap_eq_ofClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hm
      rw [hm, TensorProduct.map_tmul]
      change Coalgebra.comul (R := K) (sc.color g.1 : C) =
        PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨(sc.color g.1 : C), g.2⟩ ⊗ₜ[K]
          PaperLib.Subcoalgebra.subtypeCoalgHom D ⟨(sc.color g.1 : C), g.2⟩
      rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
      exact (sc.color g.1).2.comul_eq_tmul_self⟩
  invFun t :=
    have htC : IsGroupLikeElem K (t.1 : C) := by
      simpa [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] using
        t.2.map (PaperLib.Subcoalgebra.subtypeCoalgHom D)
    let g := sc.colorEquiv.symm ⟨(t.1 : C), htC⟩
    ⟨g, by
      have hg : (sc.color g : C) = (t.1 : C) :=
        congrArg GroupLike.val (sc.color_colorEquiv_symm _)
      exact hg ▸ t.1.2⟩
  left_inv g := by
    apply Subtype.ext
    apply sc.colorEquiv.injective
    apply GroupLike.val_injective
    exact congrArg GroupLike.val (sc.color_colorEquiv_symm _)
  right_inv t := by
    apply GroupLike.val_injective; apply Subtype.ext
    exact congrArg GroupLike.val (sc.color_colorEquiv_symm _)

@[simp] theorem coe_subcoalgebraColorEquiv_apply (D : TauCeti.Subcoalgebra K C)
    (g : {g : G // (sc.color g : C) ∈ D}) :
    ((sc.subcoalgebraColorEquiv D g : D) : C) = (sc.color g.1 : C) := (rfl)

/-- **Corollary part (1) (`GroupLike K D`-indexed form)** (`main.tex` L598, L603): every
subcoalgebra `D` of a simply colored coalgebra over a field `K` is simply colored (indexed by
`GroupLike K D`). -/
noncomputable def subcoalgebraGroupLike (D : TauCeti.Subcoalgebra K C) :
    SimplyColoredCoalgebra K D (GroupLike K D) :=
  (sc.toCoradicalSplitting.restrict D).toSimplyColored

@[simp] theorem subcoalgebraGroupLike_color (D : TauCeti.Subcoalgebra K C) :
    (sc.subcoalgebraGroupLike D).color = id := (rfl)

/-- Reindex a simply colored coalgebra along an equivalence `e : G₁ ≃ G₂` of color sets. -/
noncomputable def reindex {R : Type u} {A : Type v} {G₁ : Type w} {G₂ : Type z}
    [CommRing R] [AddCommGroup A] [Module R A] [Coalgebra R A]
    (s : SimplyColoredCoalgebra R A G₁) (e : G₁ ≃ G₂) :
    SimplyColoredCoalgebra R A G₂ where
  color := s.color ∘ e.symm
  δ := (Finsupp.domCongrCoalgEquiv R e).toCoalgHom.comp s.δ
  δ_color g := by
    rw [CoalgHom.comp_apply, Function.comp_apply, s.δ_color]
    change (Finsupp.domCongrCoalgEquiv R e) (Finsupp.single (e.symm g) 1) = Finsupp.single g 1
    rw [Finsupp.domCongrCoalgEquiv_apply, Finsupp.mapDomain_single, Equiv.apply_symm_apply]
  conilpotent := by
    let φ := Finsupp.domCongrCoalgEquiv R e
    have hι : (s.toRetraction.mapTarget φ).ι =
        Finsupp.liftGroupLikeCoalgHom (s.color ∘ e.symm) := by
      apply Finsupp.coalgHom_ext_single
      intro g
      rw [CoalgebraRetraction.mapTarget_ι, CoalgHom.comp_apply, toRetraction_ι,
        Finsupp.liftGroupLikeCoalgHom_single]
      change s.ι (φ.symm (Finsupp.single g 1)) = _
      rw [Finsupp.domCongrCoalgEquiv_symm_apply, Finsupp.mapDomain_single, ι_single]
      rfl
    have hδ : φ.toCoalgHom.comp s.δ = (s.toRetraction.mapTarget φ).δ := by
      rw [CoalgebraRetraction.mapTarget_δ, toRetraction_δ]
    have hreq :
        ({ ι := Finsupp.liftGroupLikeCoalgHom (s.color ∘ e.symm)
           δ := φ.toCoalgHom.comp s.δ
           retract := by
             apply Finsupp.coalgHom_ext_single
             intro g
             rw [CoalgHom.comp_apply, CoalgHom.comp_apply, Finsupp.liftGroupLikeCoalgHom_single,
               one_smul, Function.comp_apply, s.δ_color]
             change φ (Finsupp.single (e.symm g) 1) = Finsupp.single g 1
             rw [Finsupp.domCongrCoalgEquiv_apply, Finsupp.mapDomain_single,
               Equiv.apply_symm_apply] } :
          CoalgebraRetraction R A (G₂ →₀ R)) = s.toRetraction.mapTarget φ :=
      retraction_eq hι.symm hδ
    rw [hreq, CoalgebraRetraction.mapTarget_isConilpotent_iff]
    exact s.toRetraction_isConilpotent

/-- **Corollary part (1)** (`main.tex` L598, L603): every subcoalgebra `D` of a simply colored
coalgebra `(C, G, δ)` over a field `K` inherits a simply colored coalgebra structure indexed by
`{g : G // (sc.color g : C) ∈ D}` whose splitting `δ_D` is the restriction of `sc.δ`. -/
noncomputable def subcoalgebra (D : TauCeti.Subcoalgebra K C) :
    SimplyColoredCoalgebra K D {g : G // (sc.color g : C) ∈ D} :=
  (sc.subcoalgebraGroupLike D).reindex (sc.subcoalgebraColorEquiv D).symm

@[simp] theorem subcoalgebra_color (D : TauCeti.Subcoalgebra K C)
    (g : {g : G // (sc.color g : C) ∈ D}) :
    (((sc.subcoalgebra D).color g : D) : C) = (sc.color g.1 : C) := (rfl)

/-- The restricted splitting `(sc.subcoalgebra D).δ` agrees pointwise with `sc.δ` on `D`. -/
theorem subcoalgebra_δ_apply (D : TauCeti.Subcoalgebra K C) (d : D)
    (g : {g : G // (sc.color g : C) ∈ D}) :
    (sc.subcoalgebra D).δ d g = sc.δ d.1 g.1 := by
  have hpush :
      sc.ι (Finsupp.mapDomain Subtype.val ((sc.subcoalgebra D).δ d)) = sc.ι (sc.δ d.1) := by
    have h1 : PaperLib.Subcoalgebra.subtypeCoalgHom D
          ((sc.subcoalgebra D).ι ((sc.subcoalgebra D).δ d)) =
        sc.ι (Finsupp.mapDomain Subtype.val ((sc.subcoalgebra D).δ d)) := by
      have hmap : (PaperLib.Subcoalgebra.subtypeCoalgHom D).comp (sc.subcoalgebra D).ι =
          sc.ι.comp (Finsupp.mapDomainCoalgHom K Subtype.val) := by
        apply Finsupp.coalgHom_ext_single
        intro x
        rw [CoalgHom.comp_apply, CoalgHom.comp_apply, ι_single, Finsupp.mapDomainCoalgHom_single,
          ι_single, map_smul, PaperLib.Subcoalgebra.subtypeCoalgHom_apply, subcoalgebra_color]
      have h := CoalgHom.congr_fun hmap ((sc.subcoalgebra D).δ d)
      simpa [CoalgHom.comp_apply, Finsupp.mapDomainCoalgHom_apply] using h
    have h2 : PaperLib.Subcoalgebra.subtypeCoalgHom D
          ((sc.subcoalgebra D).ι ((sc.subcoalgebra D).δ d)) =
        sc.ι (sc.δ d.1) := by
      have hsc : (sc.subcoalgebra D).ι ((sc.subcoalgebra D).δ d) =
          (((sc.toCoradicalSplitting.restrict D).δ d : D)) := by
        let spD := sc.toCoradicalSplitting.restrict D
        let eD := spD.isPointed.groupLikeFinsuppEquivCoradical
        have hιD : (sc.subcoalgebra D).ι =
            (PaperLib.Subcoalgebra.subtypeCoalgHom (Coalgebra.coradical K D)).comp
              (eD.toCoalgHom.comp
                (Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D)).toCoalgHom) := by
          apply Finsupp.coalgHom_ext_single
          intro x
          rw [ι_single, CoalgHom.comp_apply, CoalgHom.comp_apply,
            PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          change (1 : K) • (sc.subcoalgebraColorEquiv D x : D) =
            (eD (Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D)
              (Finsupp.single x 1)) : D)
          rw [Finsupp.domCongrCoalgEquiv_apply, Finsupp.mapDomain_single]
          exact
            (Coalgebra.IsPointed.coe_groupLikeFinsuppEquivCoradical_single spD.isPointed _ 1).symm
        rw [hιD, CoalgHom.comp_apply, CoalgHom.comp_apply,
          PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
        have hdom : (Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D))
            ((Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D).symm)
              (eD.symm (spD.δ d))) = eD.symm (spD.δ d) := by
          rw [Finsupp.domCongrCoalgEquiv_apply, Finsupp.domCongrCoalgEquiv_apply,
            ← Finsupp.mapDomain_comp]
          have hid : (sc.subcoalgebraColorEquiv D : _ → _) ∘ (sc.subcoalgebraColorEquiv D).symm =
              id := Equiv.self_comp_symm _
          rw [hid, Finsupp.mapDomain_id]
        change (eD ((Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D))
          ((Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D).symm)
            (eD.symm (spD.δ d)))) : D) = (spD.δ d : D)
        rw [hdom, eD.apply_symm_apply]
      rw [hsc, PaperLib.Subcoalgebra.subtypeCoalgHom_apply,
        sc.toCoradicalSplitting.coe_restrict_δ_apply D d, toCoradicalSplitting_δ,
        sc.coe_coradicalRetraction_apply]
    exact h1.symm.trans h2
  have hfeq : Finsupp.mapDomain Subtype.val ((sc.subcoalgebra D).δ d) = sc.δ d.1 := by
    have h1 := congrArg sc.δ hpush
    have hL : sc.δ (sc.ι (Finsupp.mapDomain Subtype.val ((sc.subcoalgebra D).δ d))) =
        Finsupp.mapDomain Subtype.val ((sc.subcoalgebra D).δ d) := by
      simpa only [toRetraction_δ, toRetraction_ι] using sc.toRetraction.δ_ι _
    have hR : sc.δ (sc.ι (sc.δ d.1)) = sc.δ d.1 := by
      simpa only [toRetraction_δ, toRetraction_ι] using sc.toRetraction.δ_ι _
    rw [hL, hR] at h1
    exact h1
  have hval := congrArg (fun f : G →₀ K ↦ f (Subtype.val g)) hfeq
  have hmap := Finsupp.mapDomain_apply' Set.univ ((sc.subcoalgebra D).δ d) (Set.subset_univ _)
    Subtype.val_injective.injOn (Set.mem_univ g)
  exact hmap.symm.trans hval

@[simp] theorem subcoalgebra_coideal (D : TauCeti.Subcoalgebra K C) :
    (sc.subcoalgebra D).coideal =
      sc.coideal.comap (PaperLib.Subcoalgebra.subtypeCoalgHom D).toLinearMap := by
  ext d
  have hdom : d ∈ (sc.subcoalgebra D).coideal ↔ d ∈ (sc.subcoalgebraGroupLike D).coideal := by
    rw [mem_coideal_iff, mem_coideal_iff]
    let e := Finsupp.domCongrCoalgEquiv K (sc.subcoalgebraColorEquiv D).symm
    change e ((sc.subcoalgebraGroupLike D).δ d) = 0 ↔ _
    exact ⟨fun h ↦ e.injective (h.trans (map_zero e).symm), fun h ↦ by rw [h, map_zero]⟩
  rw [hdom, subcoalgebraGroupLike, CoradicalSplitting.toSimplyColored_coideal,
    CoradicalSplitting.restrict_coideal, toCoradicalSplitting_coideal]

/-- **Corollary part (2a)** (`main.tex` L599, L605): every element `x` of a simply colored
coalgebra over a field `K` lies in a finite-dimensional simply colored subcoalgebra `D` (with
inherited simply colored structure `sc.subcoalgebra D`). -/
theorem exists_finiteDimensional_subcoalgebra_mem (x : C) :
    ∃ D : TauCeti.Subcoalgebra K C,
      FiniteDimensional K D.toSubmodule ∧ x ∈ D ∧
        Nonempty (SimplyColoredCoalgebra K D {g : G // (sc.color g : C) ∈ D}) := by
  obtain ⟨D, hDfin, hxD⟩ :=
    TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) x
  exact ⟨D, hDfin, hxD, ⟨sc.subcoalgebra D⟩⟩

/-- **Corollary part (2b)** (`main.tex` L599, L605): every simply colored coalgebra over a field `K`
is the supremum (sum) of its finite-dimensional simply colored subcoalgebras. -/
theorem sSup_finiteDimensional_simplyColoredSubcoalgebras_eq_top :
    sSup {E : TauCeti.Subcoalgebra K C |
      FiniteDimensional K E.toSubmodule ∧
        Nonempty (SimplyColoredCoalgebra K E {g : G // (sc.color g : C) ∈ E})} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨D, hDfin, hxD, hscD⟩ := sc.exists_finiteDimensional_subcoalgebra_mem x
  have hle : D ≤ sSup {E : TauCeti.Subcoalgebra K C |
      FiniteDimensional K E.toSubmodule ∧
        Nonempty (SimplyColoredCoalgebra K E {g : G // (sc.color g : C) ∈ E})} :=
    le_sSup ⟨hDfin, hscD⟩
  exact hle hxD

/-- **Corollary part (2c)** (`main.tex` L599, L605): the finite-dimensional simply colored
subcoalgebras of `C` form a directed family under inclusion. -/
theorem directedOn_finiteDimensional_simplyColoredSubcoalgebras :
    DirectedOn (· ≤ ·) {E : TauCeti.Subcoalgebra K C |
      FiniteDimensional K E.toSubmodule ∧
        Nonempty (SimplyColoredCoalgebra K E {g : G // (sc.color g : C) ∈ E})} := by
  rintro E₁ ⟨hE₁, _⟩ E₂ ⟨hE₂, _⟩
  refine ⟨E₁ ⊔ E₂, ⟨?_, ⟨sc.subcoalgebra (E₁ ⊔ E₂)⟩⟩, le_sup_left, le_sup_right⟩
  rw [TauCeti.Subcoalgebra.sup_toSubmodule]
  have _ : FiniteDimensional K E₁.toSubmodule := hE₁
  have _ : FiniteDimensional K E₂.toSubmodule := hE₂
  infer_instance

/-- **Corollary part (2d)** (`main.tex` L599, filtered colimit universal property): a compatible
family of coalgebra homomorphisms `f_E : E →ₗc[K] D` on all finite-dimensional simply colored
subcoalgebras of `C` descends uniquely to a coalgebra homomorphism `C →ₗc[K] D`. -/
theorem descFiniteDimensionalSubcoalgebras {D : Type z} [AddCommGroup D] [Module K D]
    [Coalgebra K D]
    (f : ∀ E : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule}, E.1 →ₗc[K] D)
    (hcompat : ∀ (E₁ E₂ : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule})
      (hle : E₁.1 ≤ E₂.1) (x : E₁.1), f E₁ x = f E₂ ⟨x.1, hle x.2⟩) :
    ∃! g : C →ₗc[K] D,
      ∀ (E : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule}) (x : E.1),
        g x.1 = f E x := by
  classical
  have hmem : ∀ c : C, ∃ E : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule},
      c ∈ E.1 := fun c ↦ by
    obtain ⟨E, hEfin, hcE⟩ :=
      TauCeti.Subcoalgebra.exists_finiteDimensional_subcoalgebra_mem (k := K) c
    exact ⟨⟨E, hEfin⟩, hcE⟩
  choose subOf hsubOf using hmem
  have hval_eq : ∀ (E : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule})
      (c : C) (hc : c ∈ E.1), f (subOf c) ⟨c, hsubOf c⟩ = f E ⟨c, hc⟩ := by
    intro E c hc
    have hsupFin : FiniteDimensional K ((subOf c).1 ⊔ E.1).toSubmodule := by
      rw [TauCeti.Subcoalgebra.sup_toSubmodule]
      have _ := (subOf c).2
      have _ := E.2
      infer_instance
    let U : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule} :=
      ⟨(subOf c).1 ⊔ E.1, hsupFin⟩
    exact (hcompat (subOf c) U le_sup_left ⟨c, hsubOf c⟩).trans
      (hcompat E U le_sup_right ⟨c, hc⟩).symm
  let gFun : C → D := fun c ↦ f (subOf c) ⟨c, hsubOf c⟩
  have hg_on :
      ∀ (E : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule}) (x : E.1),
        gFun x.1 = f E x := fun E x ↦ hval_eq E x.1 x.2
  let gLin : C →ₗ[K] D :=
    { toFun := gFun
      map_add' := fun x y ↦ by
        have hfin : FiniteDimensional K ((subOf x).1 ⊔ (subOf y).1).toSubmodule := by
          rw [TauCeti.Subcoalgebra.sup_toSubmodule]
          have _ := (subOf x).2
          have _ := (subOf y).2
          infer_instance
        let U : {E : TauCeti.Subcoalgebra K C // FiniteDimensional K E.toSubmodule} :=
          ⟨(subOf x).1 ⊔ (subOf y).1, hfin⟩
        have hxU : x ∈ U.1 := (le_sup_left : (subOf x).1 ≤ U.1) (hsubOf x)
        have hyU : y ∈ U.1 := (le_sup_right : (subOf y).1 ≤ U.1) (hsubOf y)
        rw [hg_on U ⟨x + y, add_mem hxU hyU⟩, hg_on U ⟨x, hxU⟩, hg_on U ⟨y, hyU⟩]
        exact map_add (f U) ⟨x, hxU⟩ ⟨y, hyU⟩
      map_smul' := fun r x ↦ by
        let E := subOf x
        have hxE : x ∈ E.1 := hsubOf x
        rw [hg_on E ⟨r • x, SMulMemClass.smul_mem r hxE⟩, hg_on E ⟨x, hxE⟩]
        exact map_smul (f E) r ⟨x, hxE⟩ }
  let g : C →ₗc[K] D :=
    { toLinearMap := gLin
      counit_comp := by
        ext c
        let E := subOf c
        have hE := CoalgHomClass.counit_comp_apply
          (PaperLib.Subcoalgebra.subtypeCoalgHom E.1) ⟨c, hsubOf c⟩
        rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at hE
        change Coalgebra.counit (R := K) (f E ⟨c, hsubOf c⟩) = Coalgebra.counit (R := K) c
        rw [hE]
        exact CoalgHomClass.counit_comp_apply (f E) ⟨c, hsubOf c⟩
      map_comp_comul := by
        ext c
        let E := subOf c
        have hgE : gLin ∘ₗ (PaperLib.Subcoalgebra.subtypeCoalgHom E.1).toLinearMap =
            (f E).toLinearMap := by
          ext x
          change gFun (PaperLib.Subcoalgebra.subtypeCoalgHom E.1 x) = f E x
          rw [PaperLib.Subcoalgebra.subtypeCoalgHom_apply]
          exact hg_on E x
        have hcomul : Coalgebra.comul (R := K) c =
            TensorProduct.map (PaperLib.Subcoalgebra.subtypeCoalgHom E.1).toLinearMap
              (PaperLib.Subcoalgebra.subtypeCoalgHom E.1).toLinearMap
              (Coalgebra.comul (R := K) (⟨c, hsubOf c⟩ : E.1)) := by
          have h := CoalgHomClass.map_comp_comul_apply
            (PaperLib.Subcoalgebra.subtypeCoalgHom E.1) ⟨c, hsubOf c⟩
          rw [← CoalgHom.toLinearMap_eq_ofClass, PaperLib.Subcoalgebra.subtypeCoalgHom_apply] at h
          exact h.symm
        change TensorProduct.map gLin gLin (Coalgebra.comul (R := K) c) =
          Coalgebra.comul (R := K) (f E ⟨c, hsubOf c⟩)
        rw [hcomul, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hgE]
        have hf := CoalgHomClass.map_comp_comul_apply (f E) ⟨c, hsubOf c⟩
        rwa [← CoalgHom.toLinearMap_eq_ofClass] at hf }
  refine ⟨g, fun E x ↦ hg_on E x, fun g' hg' ↦ ?_⟩
  apply CoalgHom.ext
  intro c
  exact (hg' (subOf c) ⟨c, hsubOf c⟩).trans (hg_on (subOf c) ⟨c, hsubOf c⟩).symm

end SimplyColoredCoalgebra

end Papers.arxiv_2301_08462
