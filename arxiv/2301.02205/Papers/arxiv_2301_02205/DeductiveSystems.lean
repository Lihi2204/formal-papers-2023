module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic with
   unsharp implication and negation", arXiv:2301.02205, https://arxiv.org/abs/2301.02205.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Order.Semilattice.InfCongruence
public import Mathlib.Order.PFilter
public import Papers.arxiv_2301_02205.UnsharpImplication
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
# Deductive Systems, Filters, and Meet-Semilattice Congruences

This module formalizes Section 5 of Ivan Chajda and Helmut Länger, *The logic with unsharp
implication and negation* (`arXiv:2301.02205v1`), under standard Lean axioms.

We connect the paper's semilattice filters (`(F1)`–`(F2)`) to Mathlib's `Order.IsPFilter` and
`Order.PFilter`, formalize the finite-semilattice duality between filters `Order.PFilter S` and
`Sᵒᵈ` together with the supremum law `[x) ⊔ [y) = [x ⊓ y)`, prove that the `⊤`-class `[⊤]Φ` of
any meet-semilattice congruence `Φ : Order.InfCon S` is a filter satisfying `Θ([⊤]Φ) ≤ Φ`,
establish the three-way equivalence between nonempty deductive systems, filters, and congruences
`Φ = Θ(D)` with `D = [⊤]Φ`, characterize `(a, b) ∈ Θ(F)` by `(a → b) ∩ F ≠ ∅` and
`(b → a) ∩ F ≠ ∅`, and instantiate a proper nontrivial deductive system on `ModularM (Fin 3)`.

## Main declarations

- Filter equivalence and finite filter duality (`main.tex:560-565`):
  - `Papers.arxiv_2301_02205.isPFilter_iff_semilatticeFilter`,
  - `Papers.arxiv_2301_02205.exists_eq_principal_of_finite`,
  - `Papers.arxiv_2301_02205.pfilterOrderIsoDual`,
  - `Papers.arxiv_2301_02205.pfilterSemilatticeSup`,
  - `Papers.arxiv_2301_02205.isLUB_principal_inf`.
- Congruence kernel filter (`main.tex:573-596`):
  - `Papers.arxiv_2301_02205.isPFilter_congrClass_top`,
  - `Papers.arxiv_2301_02205.filterRel_congrClass_top_le`.
- Equivalence of deductive systems, filters, and filter congruences (`main.tex:600-637`):
  - `Papers.arxiv_2301_02205.isInfCon_filterRel_of_isPFilter`,
  - `Papers.arxiv_2301_02205.filterInfCon`,
  - `Papers.arxiv_2301_02205.isDeductiveSystem_iff_isPFilter`,
  - `Papers.arxiv_2301_02205.isDeductiveSystem_iff_isInfCon_filterRel`,
  - `Papers.arxiv_2301_02205.isDeductiveSystem_iff_exists_infCon_filterRel`.
- Implication characterization of `Θ(F)` (`main.tex:641-659`):
  - `Papers.arxiv_2301_02205.filterRel_iff_unsharpImp_inter_nonempty`,
  - `Papers.arxiv_2301_02205.pfilter_filterRel_iff_unsharpImp_inter_nonempty`.
- Intended-domain non-vacuity witness on `ModularM (Fin 3)`:
  - `Papers.arxiv_2301_02205.modularMFinThreeZeroFilter`,
  - `Papers.arxiv_2301_02205.isDeductiveSystem_modularMFinThreeZeroFilter`,
  - `Papers.arxiv_2301_02205.filterInfCon_modularMFinThree_ne_bot`,
  - `Papers.arxiv_2301_02205.filterInfCon_modularMFinThree_ne_top`.

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 548–660 (Section 5).
-/

public section

namespace Papers.arxiv_2301_02205

/-! ### Semilattice Filters and Finite Filter Duality -/

section FilterTheory

/-- In any meet-semilattice `S`, `Order.IsPFilter F` coincides with the paper's conditions: `F` is
nonempty, closed under binary meets (`F1`), and upward closed (`F2`). -/
theorem isPFilter_iff_semilatticeFilter {S : Type*} [SemilatticeInf S] {F : Set S} :
    Order.IsPFilter F ↔
      F.Nonempty ∧ (∀ ⦃x y : S⦄, x ∈ F → y ∈ F → x ⊓ y ∈ F) ∧
        (∀ ⦃x y : S⦄, x ∈ F → x ≤ y → y ∈ F) := by
  constructor
  · intro hF
    let P : Order.PFilter S := hF.toPFilter
    refine ⟨P.nonempty, fun _ _ hx hy ↦ P.inf_mem hx hy, fun _ _ hx hle ↦ P.mem_of_le hle hx⟩
  · rintro ⟨hne, hinf, hup⟩
    exact Order.IsPFilter.of_def hne
      (fun x hx y hy ↦ ⟨x ⊓ y, hinf hx hy, inf_le_left, inf_le_right⟩)
      (fun {_ _} hxy hx ↦ hup hx hxy)

/-- Every filter of a finite meet-semilattice `S` is principal, i.e., of the form
`Order.PFilter.principal x`. -/
theorem exists_eq_principal_of_finite {S : Type*} [SemilatticeInf S] [Finite S]
    (F : Order.PFilter S) : ∃ x : S, F = Order.PFilter.principal x := by
  classical
  have : Fintype S := Fintype.ofFinite S
  let A : Finset S := Finset.univ.filter fun y ↦ y ∈ F
  have hAne : A.Nonempty := by
    obtain ⟨y, hy⟩ := F.nonempty
    exact ⟨y, by simpa [A] using hy⟩
  let x : S := A.inf' hAne id
  have hxF : x ∈ F := by
    change A.inf' hAne id ∈ F
    refine Finset.inf'_induction hAne id (fun a ha b hb ↦ F.inf_mem ha hb) (fun a ha ↦ ?_)
    simpa [A] using ha
  refine ⟨x, ?_⟩
  ext y
  change y ∈ F ↔ y ∈ Order.PFilter.principal x
  rw [Order.PFilter.mem_principal]
  constructor
  · intro hy
    exact Finset.inf'_le id (by simp [A, hy])
  · intro hxy
    exact F.mem_of_le hxy hxF

/-- In a finite meet-semilattice `S`, the poset `Order.PFilter S` of all filters (ordered by
inclusion) is order-isomorphic to `Sᵒᵈ` (dually isomorphic to `S`). -/
noncomputable def pfilterOrderIsoDual (S : Type*) [SemilatticeInf S] [Finite S] :
    Order.PFilter S ≃o Sᵒᵈ :=
  let e : Sᵒᵈ ≃o Order.PFilter S := RelIso.ofSurjective
    { toFun := fun x : Sᵒᵈ ↦ Order.PFilter.principal (OrderDual.ofDual x)
      inj' := fun x y h ↦ by
        have hle1 : Order.PFilter.principal (OrderDual.ofDual x) ≤
            Order.PFilter.principal (OrderDual.ofDual y) := h.le
        have hle2 : Order.PFilter.principal (OrderDual.ofDual y) ≤
            Order.PFilter.principal (OrderDual.ofDual x) := h.symm.le
        rw [Order.PFilter.principal_le_principal_iff] at hle1 hle2
        exact OrderDual.ofDual.injective (le_antisymm hle2 hle1)
      map_rel_iff' := by
        intro x y
        exact Order.PFilter.principal_le_principal_iff }
    (fun F ↦ by
      obtain ⟨x, rfl⟩ := exists_eq_principal_of_finite F
      exact ⟨OrderDual.toDual x, rfl⟩)
  e.symm

@[simp]
lemma pfilterOrderIsoDual_symm_apply {S : Type*} [SemilatticeInf S] [Finite S] (x : Sᵒᵈ) :
    (pfilterOrderIsoDual S).symm x = Order.PFilter.principal (OrderDual.ofDual x) := by
  rfl

@[simp]
lemma pfilterOrderIsoDual_principal {S : Type*} [SemilatticeInf S] [Finite S] (x : S) :
    pfilterOrderIsoDual S (Order.PFilter.principal x) = OrderDual.toDual x := by
  change pfilterOrderIsoDual S ((pfilterOrderIsoDual S).symm (OrderDual.toDual x)) =
    OrderDual.toDual x
  exact (pfilterOrderIsoDual S).apply_symm_apply (OrderDual.toDual x)

/-- Induced join-semilattice structure on `Order.PFilter S` for a finite meet-semilattice `S`,
transported along `pfilterOrderIsoDual S`. -/
@[instance_reducible]
noncomputable def pfilterSemilatticeSup (S : Type*) [SemilatticeInf S] [Finite S] :
    SemilatticeSup (Order.PFilter S) where
  sup F G := (pfilterOrderIsoDual S).symm (pfilterOrderIsoDual S F ⊔ pfilterOrderIsoDual S G)
  le_sup_left F G := by
    rw [OrderIso.le_symm_apply]
    exact le_sup_left
  le_sup_right F G := by
    rw [OrderIso.le_symm_apply]
    exact le_sup_right
  sup_le F G H hFH hGH := by
    rw [OrderIso.symm_apply_le]
    exact sup_le ((pfilterOrderIsoDual S).map_rel_iff.mpr hFH)
      ((pfilterOrderIsoDual S).map_rel_iff.mpr hGH)

/-- For all elements `x, y` of a meet-semilattice `S`, `[x ⊓ y)` is the least upper bound of
`{[x), [y)}` in `Order.PFilter S`, matching `[x) ∨ [y) = [x ⊓ y)`. -/
theorem isLUB_principal_inf {S : Type*} [SemilatticeInf S] (x y : S) :
    IsLUB ({Order.PFilter.principal x, Order.PFilter.principal y} : Set (Order.PFilter S))
      (Order.PFilter.principal (x ⊓ y)) := by
  refine ⟨?_, ?_⟩
  · rintro F (rfl | rfl)
    · exact Order.PFilter.principal_le_principal_iff.mpr inf_le_left
    · exact Order.PFilter.principal_le_principal_iff.mpr inf_le_right
  · intro F hF
    rw [Order.PFilter.principal_le_iff]
    have hx : x ∈ F := Order.PFilter.principal_le_iff.mp (hF (Set.mem_insert _ _))
    have hy : y ∈ F := Order.PFilter.principal_le_iff.mp
      (hF (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact F.inf_mem hx hy

/-- Under `pfilterSemilatticeSup S` on a finite meet-semilattice `S`, the join of two principal
filters `[x)` and `[y)` equals `[x ⊓ y)`. -/
theorem pfilterSemilatticeSup_principal {S : Type*} [SemilatticeInf S] [Finite S] (x y : S) :
    let _ := pfilterSemilatticeSup S
    (pfilterSemilatticeSup S).sup (Order.PFilter.principal x) (Order.PFilter.principal y) =
      Order.PFilter.principal (x ⊓ y) := by
  change (pfilterOrderIsoDual S).symm
      (pfilterOrderIsoDual S (Order.PFilter.principal x) ⊔
        pfilterOrderIsoDual S (Order.PFilter.principal y)) = Order.PFilter.principal (x ⊓ y)
  rw [pfilterOrderIsoDual_principal, pfilterOrderIsoDual_principal]
  have hsup : OrderDual.toDual x ⊔ OrderDual.toDual y = OrderDual.toDual (x ⊓ y) := rfl
  rw [hsup, pfilterOrderIsoDual_symm_apply]
  rfl

end FilterTheory

/-! ### Congruence Top-Classes and Filter Congruences -/

section CongruenceAndDeductiveSystems

/-- In a meet-semilattice `S` with greatest element `⊤`, the congruence class `[⊤]Φ` of any
meet-semilattice congruence `Φ : Order.InfCon S` is a filter (`Order.IsPFilter`). -/
theorem isPFilter_congrClass_top {S : Type*} [SemilatticeInf S] [OrderTop S]
    (Φ : Order.InfCon S) : Order.IsPFilter (congrClass Φ ⊤) := by
  rw [isPFilter_iff_semilatticeFilter]
  refine ⟨⟨⊤, mem_congrClass_iff.mpr (Φ.refl ⊤)⟩, ?_, ?_⟩
  · intro a b ha hb
    rw [mem_congrClass_iff] at ha hb ⊢
    rw [← inf_top_eq (⊤ : S)]
    exact Φ.inf_congr ha hb
  · intro a b ha hab
    rw [mem_congrClass_iff] at ha ⊢
    have h1 : Φ b (b ⊓ ⊤) := by rw [inf_top_eq]
    have h2 : Φ (b ⊓ ⊤) (b ⊓ a) := Φ.inf_congr (Φ.refl b) (Φ.symm ha)
    have h3 : Φ (b ⊓ a) a := by rw [inf_comm, inf_eq_left.mpr hab]
    exact Φ.trans (Φ.trans h1 (Φ.trans h2 h3)) ha

/-- In a meet-semilattice `S` with greatest element `⊤`, the congruence determined by `[⊤]Φ`
is contained in `Φ`: `Θ([⊤]Φ) ≤ Φ`. -/
theorem filterRel_congrClass_top_le {S : Type*} [SemilatticeInf S] [OrderTop S]
    (Φ : Order.InfCon S) ⦃x y : S⦄ (h : filterRel (congrClass Φ ⊤) x y) : Φ x y := by
  rcases (filterRel_iff.mp h) with ⟨c, hc, hxy⟩
  rw [mem_congrClass_iff] at hc
  have h1 : Φ x (x ⊓ ⊤) := by rw [inf_top_eq]
  have h2 : Φ (x ⊓ ⊤) (x ⊓ c) := Φ.inf_congr (Φ.refl x) (Φ.symm hc)
  have h3 : Φ (x ⊓ c) (y ⊓ c) := by rw [hxy]
  have h4 : Φ (y ⊓ c) (y ⊓ ⊤) := Φ.inf_congr (Φ.refl y) hc
  have h5 : Φ (y ⊓ ⊤) y := by rw [inf_top_eq]
  exact Φ.trans h1 (Φ.trans h2 (Φ.trans h3 (Φ.trans h4 h5)))

/-- For any filter `F` (`Order.IsPFilter F`) of a meet-semilattice `S`, `Θ(F)` is a
meet-semilattice congruence (`Order.IsInfCon (filterRel F)`). -/
theorem isInfCon_filterRel_of_isPFilter {S : Type*} [SemilatticeInf S] {F : Set S}
    (hF : Order.IsPFilter F) : Order.IsInfCon (filterRel F) := by
  rw [isPFilter_iff_semilatticeFilter] at hF
  rcases hF with ⟨⟨a₀, ha₀⟩, hinf, _⟩
  rw [Order.isInfCon_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    exact filterRel_iff.mpr ⟨a₀, ha₀, rfl⟩
  · intro x y hxy
    rcases filterRel_iff.mp hxy with ⟨a, ha, heq⟩
    exact filterRel_iff.mpr ⟨a, ha, heq.symm⟩
  · intro x y z hxy hyz
    rcases filterRel_iff.mp hxy with ⟨d, hd, h1⟩
    rcases filterRel_iff.mp hyz with ⟨e, he, h2⟩
    refine filterRel_iff.mpr ⟨d ⊓ e, hinf hd he, ?_⟩
    rw [← inf_assoc, h1, inf_assoc, inf_comm d e, ← inf_assoc, h2, inf_assoc, inf_comm e d,
      ← inf_assoc]
  · intro a₁ b₁ a₂ b₂ h₁ h₂
    rcases filterRel_iff.mp h₁ with ⟨d, hd, h1⟩
    rcases filterRel_iff.mp h₂ with ⟨e, he, h2⟩
    refine filterRel_iff.mpr ⟨d ⊓ e, hinf hd he, ?_⟩
    have hl : (a₁ ⊓ a₂) ⊓ (d ⊓ e) = (a₁ ⊓ d) ⊓ (a₂ ⊓ e) := by
      rw [inf_assoc a₁ a₂ (d ⊓ e), ← inf_assoc a₂ d e, inf_comm a₂ d, inf_assoc d a₂ e,
        ← inf_assoc a₁ d (a₂ ⊓ e)]
    have hr : (b₁ ⊓ b₂) ⊓ (d ⊓ e) = (b₁ ⊓ d) ⊓ (b₂ ⊓ e) := by
      rw [inf_assoc b₁ b₂ (d ⊓ e), ← inf_assoc b₂ d e, inf_comm b₂ d, inf_assoc d b₂ e,
        ← inf_assoc b₁ d (b₂ ⊓ e)]
    rw [hl, hr, h1, h2]

/-- Bundled congruence `Order.InfCon S` determined by a filter `F : Order.PFilter S`. -/
def filterInfCon {S : Type*} [SemilatticeInf S] (F : Order.PFilter S) : Order.InfCon S :=
  (isInfCon_filterRel_of_isPFilter F.isPFilter).toInfCon

@[simp, grind =]
lemma filterInfCon_apply {S : Type*} [SemilatticeInf S] (F : Order.PFilter S) (x y : S) :
    filterInfCon F x y ↔ filterRel (F : Set S) x y := by
  change (isInfCon_filterRel_of_isPFilter F.isPFilter).toInfCon x y ↔ _
  rw [Order.IsInfCon.toInfCon_apply]

/-- In a bounded-above meet-semilattice satisfying the Ascending Chain Condition, a subset `D` is
a deductive system if and only if it is a filter (`Order.IsPFilter D`). -/
theorem isDeductiveSystem_iff_isPFilter {S : Type*} [SemilatticeInf S] [OrderTop S]
    [WellFoundedGT S] {D : Set S} :
    IsDeductiveSystem D ↔ Order.IsPFilter D := by
  rw [isDeductiveSystem_iff, isPFilter_iff_semilatticeFilter]
  constructor
  · rintro ⟨⟨m, hmMax, hmD⟩, hdet⟩
    have hDne : D.Nonempty := ⟨m, hmD⟩
    have hup : ∀ ⦃a b : S⦄, a ∈ D → a ≤ b → b ∈ D := by
      intro a b ha hab
      have himp : unsharpImp a b = Order.maxElements S := unsharpImp_eq_maxElements_of_le hab
      exact hdet ha ⟨m, himp ▸ hmMax, hmD⟩
    have hinf : ∀ ⦃a b : S⦄, a ∈ D → b ∈ D → a ⊓ b ∈ D := by
      intro a b ha hb
      obtain ⟨c, hcimp, hbc⟩ := isCofinalFor_unsharpImp_inf a b (Set.mem_singleton b)
      exact hdet ha ⟨c, hcimp, hup hb hbc⟩
    exact ⟨hDne, hinf, hup⟩
  · rintro ⟨⟨a, ha⟩, hinf, hup⟩
    have hmax : (Order.maxElements S ∩ D).Nonempty := by
      rw [maxElements_eq_singleton_top]
      exact ⟨⊤, rfl, hup ha le_top⟩
    refine ⟨hmax, fun x y hx ⟨c, hcimp, hcD⟩ ↦ ?_⟩
    have hle : x ⊓ c ≤ y := inf_le_of_mem_unsharpImp hcimp
    exact hup (hinf hx hcD) hle

/-- In a meet-semilattice with greatest element `⊤`, `D` is a filter (`Order.IsPFilter D`) if
and only if `Θ(D)` is a meet-semilattice congruence with `D = [⊤]Θ(D)` (nonemptiness of `D` follows
automatically from either side). -/
theorem isPFilter_iff_isInfCon_filterRel {S : Type*} [SemilatticeInf S] [OrderTop S]
    {D : Set S} :
    Order.IsPFilter D ↔
      Order.IsInfCon (filterRel D) ∧ D = congrClass (filterRel D) ⊤ := by
  constructor
  · intro hF
    refine ⟨isInfCon_filterRel_of_isPFilter hF, ?_⟩
    ext a
    rw [mem_congrClass_iff, filterRel_iff]
    constructor
    · intro ha
      exact ⟨a, ha, by rw [inf_idem, top_inf_eq]⟩
    · rintro ⟨b, hb, hba⟩
      rw [top_inf_eq] at hba
      have hle : b ≤ a := inf_eq_right.mp hba
      exact (isPFilter_iff_semilatticeFilter.mp hF).2.2 hb hle
  · rintro ⟨hcon, htop⟩
    let Φ : Order.InfCon S := hcon.toInfCon
    have hD_eq : D = congrClass Φ ⊤ := by
      rw [htop]
      ext x
      simp only [mem_congrClass_iff, Φ, Order.IsInfCon.toInfCon_apply]
    rw [hD_eq]
    exact isPFilter_congrClass_top Φ

/-- Main three-way equivalence theorem: in a meet-semilattice with `⊤` satisfying the Ascending
Chain Condition, for any subset `D ⊆ S`, `IsDeductiveSystem D`, `Order.IsPFilter D`, and
`Order.IsInfCon (filterRel D) ∧ D = congrClass (filterRel D) ⊤` are pairwise equivalent
(nonemptiness of `D` holds automatically under `[OrderTop S]`). -/
theorem isDeductiveSystem_iff_isInfCon_filterRel {S : Type*} [SemilatticeInf S] [OrderTop S]
    [WellFoundedGT S] {D : Set S} :
    IsDeductiveSystem D ↔
      Order.IsInfCon (filterRel D) ∧ D = congrClass (filterRel D) ⊤ :=
  isDeductiveSystem_iff_isPFilter.trans isPFilter_iff_isInfCon_filterRel

/-- Bundled-congruence version of the equivalence between deductive systems and congruence classes
`D = [⊤]Φ` for `Φ = Θ(D)`. -/
theorem isDeductiveSystem_iff_exists_infCon_filterRel {S : Type*} [SemilatticeInf S] [OrderTop S]
    [WellFoundedGT S] {D : Set S} :
    IsDeductiveSystem D ↔
      ∃ Φ : Order.InfCon S, (Φ : S → S → Prop) = filterRel D ∧ D = congrClass Φ ⊤ := by
  rw [isDeductiveSystem_iff_isInfCon_filterRel]
  constructor
  · rintro ⟨hcon, htop⟩
    refine ⟨hcon.toInfCon, ?_, ?_⟩
    · funext x y
      exact propext (Order.IsInfCon.toInfCon_apply hcon x y)
    · ext x
      have hx := Set.ext_iff.mp htop x
      simpa only [mem_congrClass_iff, Order.IsInfCon.toInfCon_apply] using hx
  · rintro ⟨Φ, hΦ, htop⟩
    refine ⟨hΦ ▸ Φ.isInfCon, ?_⟩
    ext x
    have hx := Set.ext_iff.mp htop x
    simpa only [mem_congrClass_iff, hΦ] using hx

/-- In a meet-semilattice satisfying the Ascending Chain Condition, for any filter `F` and elements
`a, b : S`, `(a, b) ∈ Θ(F)` holds if and only if `(a → b) ∩ F ≠ ∅` and `(b → a) ∩ F ≠ ∅`. -/
theorem filterRel_iff_unsharpImp_inter_nonempty {S : Type*} [SemilatticeInf S] [WellFoundedGT S]
    {F : Set S} (hF : Order.IsPFilter F) {a b : S} :
    filterRel F a b ↔ (unsharpImp a b ∩ F).Nonempty ∧ (unsharpImp b a ∩ F).Nonempty := by
  rcases isPFilter_iff_semilatticeFilter.mp hF with ⟨_, hinf, hup⟩
  constructor
  · intro hab'
    rcases filterRel_iff.mp hab' with ⟨c, hc, hab⟩
    have h1 : a ⊓ c ≤ b := hab.symm ▸ inf_le_left
    have h2 : b ⊓ c ≤ a := hab ▸ inf_le_left
    obtain ⟨d, hd, hcd⟩ := exists_le_mem_unsharpImp h1
    obtain ⟨e, he, hce⟩ := exists_le_mem_unsharpImp h2
    exact ⟨⟨d, hd, hup hc hcd⟩, ⟨e, he, hup hc hce⟩⟩
  · rintro ⟨⟨c, hcimp, hcF⟩, ⟨d, hdimp, hdF⟩⟩
    have hac : a ⊓ c ≤ b := inf_le_of_mem_unsharpImp hcimp
    have hbd : b ⊓ d ≤ a := inf_le_of_mem_unsharpImp hdimp
    refine filterRel_iff.mpr ⟨c ⊓ d, hinf hcF hdF, ?_⟩
    apply le_antisymm
    · have hleft : a ⊓ (c ⊓ d) = (a ⊓ c) ⊓ (c ⊓ d) := by
        rw [← inf_assoc (a ⊓ c) c d, inf_assoc a c c, inf_idem, inf_assoc a c d]
      rw [hleft]
      exact inf_le_inf_right (c ⊓ d) hac
    · have hright : b ⊓ (c ⊓ d) = (b ⊓ d) ⊓ (c ⊓ d) := by
        rw [inf_comm c d, ← inf_assoc (b ⊓ d) d c, inf_assoc b d d, inf_idem, inf_assoc b d c]
      rw [hright]
      exact inf_le_inf_right (c ⊓ d) hbd

/-- Bundled `Order.PFilter S` version characterizing `filterInfCon F a b`. -/
theorem pfilter_filterRel_iff_unsharpImp_inter_nonempty {S : Type*} [SemilatticeInf S]
    [WellFoundedGT S] (F : Order.PFilter S) (a b : S) :
    filterInfCon F a b ↔
      (unsharpImp a b ∩ (F : Set S)).Nonempty ∧ (unsharpImp b a ∩ (F : Set S)).Nonempty := by
  rw [filterInfCon_apply]
  exact filterRel_iff_unsharpImp_inter_nonempty F.isPFilter

end CongruenceAndDeductiveSystems

/-! ### Intended-Domain Non-Vacuity Witness on `ModularM (Fin 3)` -/

section ModularMFinThreeWitness

private instance instFiniteModularMFinThree : Finite (ModularM (Fin 3)) :=
  Finite.of_equiv (Unit ⊕ Fin 3 ⊕ Unit)
    { toFun := fun
        | .inl _ => .bot
        | .inr (.inl i) => .atom i
        | .inr (.inr _) => .top
      invFun := fun
        | .bot => .inl ()
        | .atom i => .inr (.inl i)
        | .top => .inr (.inr ())
      left_inv := fun
        | .inl () => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr ()) => rfl
      right_inv := fun
        | .bot => rfl
        | .atom _ => rfl
        | .top => rfl }

private lemma wellFoundedGT_modularM_fin_three : WellFoundedGT (ModularM (Fin 3)) :=
  Finite.to_wellFoundedGT

/-- Proper nontrivial principal filter `[atom 0)` in the non-distributive bounded modular lattice
`ModularM (Fin 3)`. -/
def modularMFinThreeZeroFilter : Order.PFilter (ModularM (Fin 3)) :=
  Order.PFilter.principal (.atom 0)

/-- The filter `modularMFinThreeZeroFilter` is a proper subset of `ModularM (Fin 3)` strictly
containing `{⊤}`. -/
theorem modularMFinThreeZeroFilter_proper :
    (modularMFinThreeZeroFilter : Set (ModularM (Fin 3))) ≠ {⊤} ∧
      (modularMFinThreeZeroFilter : Set (ModularM (Fin 3))) ≠ Set.univ := by
  refine ⟨?_, ?_⟩
  · intro h
    have h0 : ModularM.atom (0 : Fin 3) ∈ (modularMFinThreeZeroFilter : Set (ModularM (Fin 3))) :=
      Order.PFilter.mem_principal.mpr le_rfl
    rw [h, Set.mem_singleton_iff, ModularM.top_eq] at h0
    cases h0
  · intro h
    have hbot : (⊥ : ModularM (Fin 3)) ∈ (modularMFinThreeZeroFilter : Set (ModularM (Fin 3))) := by
      rw [h]
      exact Set.mem_univ _
    rw [modularMFinThreeZeroFilter, SetLike.mem_coe, Order.PFilter.mem_principal,
      ModularM.bot_eq, ModularM.le_def] at hbot
    rcases hbot with h | h | h <;> cases h

/-- `modularMFinThreeZeroFilter` is a deductive system of `ModularM (Fin 3)`. -/
theorem isDeductiveSystem_modularMFinThreeZeroFilter :
    IsDeductiveSystem (modularMFinThreeZeroFilter : Set (ModularM (Fin 3))) := by
  have : WellFoundedGT (ModularM (Fin 3)) := wellFoundedGT_modularM_fin_three
  exact isDeductiveSystem_iff_isPFilter.mpr modularMFinThreeZeroFilter.isPFilter

/-- In `ModularM (Fin 3)`, `atom 1 → atom 2 = {atom 0, atom 2}` is multi-valued and meets
`[atom 0)`, witnessing `(atom 1, atom 2) ∈ Θ([atom 0))`. -/
theorem modularMFinThree_atom_imp_eq :
    unsharpImp (ModularM.atom (1 : Fin 3)) (ModularM.atom 2) = {.atom 0, .atom 2} ∧
      filterInfCon modularMFinThreeZeroFilter (.atom 1) (.atom 2) := by
  refine ⟨?_, ?_⟩
  · ext x
    rw [mem_unsharpImp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmax⟩
      rcases x with _ | j | _
      · have h2 : ModularM.atom (1 : Fin 3) ⊓ .atom 2 ≤ .atom 2 := inf_le_right
        have heq := hmax (.atom 2) h2 bot_le
        cases heq
      · fin_cases j
        · exact Or.inl rfl
        · change ModularM.atom (1 : Fin 3) ⊓ .atom 1 ≤ .atom 2 at hx
          rw [inf_idem, ModularM.le_def] at hx
          rcases hx with h | h | h
          · cases h
          · cases h
          · exact absurd (ModularM.atom.inj h) (by decide)
        · exact Or.inr rfl
      · rw [ModularM.inf_top, ModularM.le_def] at hx
        rcases hx with h | h | h
        · cases h
        · cases h
        · exact absurd (ModularM.atom.inj h) (by decide)
    · rintro (rfl | rfl)
      · refine ⟨?_, fun y hy hle ↦ ?_⟩
        · rw [ModularM.atom_inf_atom_of_ne (by decide)]; exact bot_le
        · rcases y with _ | k | _
          · rw [ModularM.le_def] at hle
            rcases hle with h | h | h <;> cases h
          · rw [ModularM.le_def] at hle
            rcases hle with h | h | h
            · cases h
            · cases h
            · exact h.symm
          · rw [ModularM.inf_top, ModularM.le_def] at hy
            rcases hy with h | h | h
            · cases h
            · cases h
            · exact absurd (ModularM.atom.inj h) (by decide)
      · refine ⟨inf_le_right, fun y hy hle ↦ ?_⟩
        rcases y with _ | k | _
        · rw [ModularM.le_def] at hle
          rcases hle with h | h | h <;> cases h
        · rw [ModularM.le_def] at hle
          rcases hle with h | h | h
          · cases h
          · cases h
          · exact h.symm
        · rw [ModularM.inf_top, ModularM.le_def] at hy
          rcases hy with h | h | h
          · cases h
          · cases h
          · exact absurd (ModularM.atom.inj h) (by decide)
  · rw [filterInfCon_apply, filterRel_iff]
    exact ⟨.atom 0, Order.PFilter.mem_principal.mpr le_rfl,
      by rw [ModularM.atom_inf_atom_of_ne (by decide), ModularM.atom_inf_atom_of_ne (by decide)]⟩

/-- The congruence `filterInfCon modularMFinThreeZeroFilter` is strictly above `⊥`. -/
theorem filterInfCon_modularMFinThree_ne_bot :
    filterInfCon modularMFinThreeZeroFilter ≠ ⊥ := by
  intro h
  have h12 : filterInfCon modularMFinThreeZeroFilter (.atom 1) (.atom 2) :=
    modularMFinThree_atom_imp_eq.2
  rw [h, Order.InfCon.bot_apply] at h12
  exact absurd (ModularM.atom.inj h12) (by decide)

/-- The congruence `filterInfCon modularMFinThreeZeroFilter` is strictly below `⊤`. -/
theorem filterInfCon_modularMFinThree_ne_top :
    filterInfCon modularMFinThreeZeroFilter ≠ ⊤ := by
  intro h
  have h01 : (⊤ : Order.InfCon (ModularM (Fin 3))) (.atom 0) ⊥ := trivial
  rw [← h, filterInfCon_apply, filterRel_iff] at h01
  rcases h01 with ⟨c, hc, heq⟩
  change c ∈ modularMFinThreeZeroFilter at hc
  rw [modularMFinThreeZeroFilter, Order.PFilter.mem_principal] at hc
  rw [inf_eq_left.mpr hc, bot_inf_eq, ModularM.bot_eq] at heq
  cases heq

end ModularMFinThreeWitness

end Papers.arxiv_2301_02205
