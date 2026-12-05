module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Ultraposet, Distributive Lattice,
and Coherent Locale", arXiv:2304.10956 (v1), https://arxiv.org/abs/2304.10956v1. Original paper
copyright (c) 2023 Lingyuan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2304_10956/README.md. -/

public import PaperLib.Order.Frame.Regular
public import PaperLib.Order.Lattice.FilterIdeal
public import Papers.arxiv_2304_10956.Models
public import Papers.arxiv_2304_10956.Topology

/-!
# Reconstruction of Ideals, Filters, and Distributive Lattices from Models and Points

Section 5 (`\label{sec:reconstruct}`, lines 629–770) of Lingyuan Ye, *Ultraposet, Distributive
Lattice, and Coherent Locale* (`arXiv:2304.10956v1`), reconstructing $\mathrm{Idl}(D)$,
$\mathrm{Fil}(D)$, and $D$ from $\mathrm{Mod}(D)$ and $\mathrm{pt}(\mathrm{Idl}(D))$ under standard
Lean axioms.

## Main declarations & source correspondence

- $K_I$, $(B_p, O_p)$, `\label{lem:primitivestr}` (lines 641–666, 749): `modClosedIdeal`,
  `modPrimB`, `modPrimO`, `modPrimClopenPair`, `modPrimB_sup`, `modPrimB_inf`, `modPrimO_sup`,
  `modPrimO_inf`, `coe_modClosedIdeal_principal`.
- $I_P$, $I_{K_I} = I$,
  $K_{I_K} = K$ (lines 668–733): `idealOfModSet`, `idealOfModSet_modClosedIdeal`,
  `presheaf_Iic_eq_biInter_presheafPrimC`, `presheaf_Ici_eq_biInter_presheafPrimD`,
  `exists_modPrim_sep_of_notMem`, `coe_eq_biInter_modPrimB`, `modClosedIdeal_idealOfModSet`.
- `\label{thm:recidl}` & dual filter remark (lines 737–746): `modClLowerDualOrderIsoIdeal`,
  `modLeftUltrafunctorTwoOrderIsoIdeal`, `ptLeftUltrafunctorTwoOrderIsoIdeal`,
  `modClosedPFilter`, `pfilterOfModSet`, `modClUpperOrderIsoPFilterDual`,
  `modRightUltrafunctorTwoOrderIsoPFilterDual`.
- `\label{lem:clcomclfinite}` & `\label{cor:reul}` (lines 748–769):
  `UltraClopenPair.isCompactElement_toDual_toUltraClLowerSet`, `exists_modPrimClopenPair_eq`,
  `modClopenPairOrderIso`, `modUltrafunctorTwoOrderIso`,
  `modLeftUltrafunctorTwoOrderIsoIdeal_toLeftUltrafunctor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_10956

universe u

/-! ### 1. Closed Lower Set $K_I$ of an Ideal and Primitive Clopen Subsets $(B_p, O_p)$ -/

section ClosedIdealAndPrimitives
variable {D : Type u} [DistribLattice D] [BoundedOrder D]

/-- Downward closedness of $\{x \in \mathrm{Mod}(D) \mid I \subseteq x^{-1}(\{\bot\})\}$. -/
theorem isLowerSet_modClosedIdeal_set (I : Order.Ideal D) :
    IsLowerSet {x : BoundedLatticeHom D TwoPoset.{u} | I ≤ kerTwoIdeal x} :=
  fun _ _ hxy hy _ hp ↦
    TwoPoset.le_bot_iff.mp ((boundedLatticeHom_le_def.mp hxy _).trans_eq (hy hp))

/-- Ultra-closedness of $\{x \in \mathrm{Mod}(D) \mid I \subseteq x^{-1}(\{\bot\})\}$. -/
theorem isUltraClosed_modClosedIdeal_set (I : Order.Ideal D) :
    IsUltraClosed {x : BoundedLatticeHom D TwoPoset.{u} | I ≤ kerTwoIdeal x} :=
  fun f μ hf p hp ↦ (boundedLatticeHomTwo_ultraprod_eq_bot_iff f μ p).mpr <|
    Filter.mem_of_superset hf fun _ hs ↦ hs hp

/-- Closed lower set $K_I := \{x \in \mathrm{Mod}(D) \mid I \subseteq x\} \in
\mathrm{Cl}_\downarrow(\mathrm{Mod}(D))$ associated with an ideal $I$ of $D$. -/
def modClosedIdeal (I : Order.Ideal D) : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u}) :=
  ⟨{x | I ≤ kerTwoIdeal x}, isUltraClosed_modClosedIdeal_set I, isLowerSet_modClosedIdeal_set I⟩
@[grind =] theorem coe_modClosedIdeal (I : Order.Ideal D) :
    (modClosedIdeal I : Set (BoundedLatticeHom D TwoPoset.{u})) = {x | I ≤ kerTwoIdeal x} := by rfl
@[simp, grind =] theorem mem_modClosedIdeal_iff {I : Order.Ideal D}
    {x : BoundedLatticeHom D TwoPoset.{u}} : x ∈ modClosedIdeal I ↔ I ≤ kerTwoIdeal x := by rfl
theorem mem_modClosedIdeal_iff_forall_eq_bot {I : Order.Ideal D}
    {x : BoundedLatticeHom D TwoPoset.{u}} : x ∈ modClosedIdeal I ↔ ∀ p ∈ I, x p = ⊥ := by rfl
theorem modClosedIdeal_antitone : Antitone (modClosedIdeal (D := D)) :=
  fun _ _ hIJ _ hx ↦ hIJ.trans hx

/-- Primitive downward-closed subset $B_p := \{x \in \mathrm{Mod}(D) \mid x(p) = \bot\}$. -/
def modPrimB (p : D) : Set (BoundedLatticeHom D TwoPoset.{u}) := {x | x p = ⊥}
theorem modPrimB_def (p : D) :
    modPrimB p = {x : BoundedLatticeHom D TwoPoset.{u} | x p = ⊥} := by rfl
@[simp, grind =] theorem mem_modPrimB_iff {p : D} {x : BoundedLatticeHom D TwoPoset.{u}} :
    x ∈ modPrimB p ↔ x p = ⊥ := by rfl

/-- Primitive upward-closed subset $O_p := \{x \in \mathrm{Mod}(D) \mid x(p) = \top\}$. -/
def modPrimO (p : D) : Set (BoundedLatticeHom D TwoPoset.{u}) := {x | x p = ⊤}
theorem modPrimO_def (p : D) :
    modPrimO p = {x : BoundedLatticeHom D TwoPoset.{u} | x p = ⊤} := by rfl
@[simp, grind =] theorem mem_modPrimO_iff {p : D} {x : BoundedLatticeHom D TwoPoset.{u}} :
    x ∈ modPrimO p ↔ x p = ⊤ := by rfl

theorem modPrimB_eq_preimage_presheafPrimC (p : D) :
    modPrimB p = modInclusionUltrafunctor D ⁻¹' presheafPrimC p := by rfl
theorem modPrimO_eq_preimage_presheafPrimD (p : D) :
    modPrimO p = modInclusionUltrafunctor D ⁻¹' presheafPrimD p := by rfl
theorem modPrimO_eq_compl (p : D) : modPrimO p = (modPrimB p)ᶜ := by
  ext x; rw [mem_modPrimO_iff, Set.mem_compl_iff, mem_modPrimB_iff, TwoPoset.eq_top_iff_ne_bot]
theorem modPrimB_eq_compl (p : D) : modPrimB p = (modPrimO p)ᶜ := by
  ext x; rw [mem_modPrimB_iff, Set.mem_compl_iff, mem_modPrimO_iff, TwoPoset.eq_bot_iff_ne_top]
theorem isLowerSet_modPrimB (p : D) : IsLowerSet (modPrimB p) :=
  (isLowerSet_presheafPrimC p).preimage (modInclusionUltrafunctor D).monotone
theorem isUltraClosed_modPrimB (p : D) : IsUltraClosed (modPrimB p) :=
  (modInclusionUltrafunctor D).isUltraClosed_preimage (isUltraClosed_presheafPrimC p)
theorem isUpperSet_modPrimO (p : D) : IsUpperSet (modPrimO p) :=
  (isUpperSet_presheafPrimD p).preimage (modInclusionUltrafunctor D).monotone
theorem isUltraClosed_modPrimO (p : D) : IsUltraClosed (modPrimO p) :=
  (modInclusionUltrafunctor D).isUltraClosed_preimage (isUltraClosed_presheafPrimD p)

/-- Bundled primitive clopen pair $(B_p, O_p) \in \mathrm{Cl}_\updownarrow(\mathrm{Mod}(D))$. -/
def modPrimClopenPair (p : D) : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u}) :=
  ⟨modPrimB p, isUltraClosed_modPrimB p, isLowerSet_modPrimB p,
    modPrimO_eq_compl p ▸ isUltraClosed_modPrimO p⟩
@[simp, grind =] theorem downSet_modPrimClopenPair (p : D) :
    (modPrimClopenPair p).downSet = modPrimB p := by rfl
@[simp, grind =] theorem upSet_modPrimClopenPair (p : D) :
    (modPrimClopenPair p).upSet = modPrimO p := (modPrimO_eq_compl p).symm

theorem boundedLatticeHomTwo_ultraprod_eq_bot_iff_preimage_modPrimB {S : Type u}
    (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ f ⁻¹' modPrimB p ∈ μ :=
  boundedLatticeHomTwo_ultraprod_eq_bot_iff f μ p
theorem boundedLatticeHomTwo_ultraprod_eq_top_iff_preimage_modPrimO {S : Type u}
    (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = ⊤ ↔ f ⁻¹' modPrimO p ∈ μ :=
  boundedLatticeHomTwo_ultraprod_eq_top_iff f μ p
theorem boundedLatticeHomTwo_ultraprod_eq_bot_iff_notMem_preimage_modPrimO {S : Type u}
    (f : S → BoundedLatticeHom D TwoPoset.{u}) (μ : Ultrafilter S) (p : D) :
    Ultraposet.ultraprod f μ p = ⊥ ↔ f ⁻¹' modPrimO p ∉ μ := by
  rw [boundedLatticeHomTwo_ultraprod_eq_bot_iff_preimage_modPrimB, modPrimB_eq_compl,
    Set.preimage_compl, Ultrafilter.compl_mem_iff_notMem]

theorem modPrimB_antitone : Antitone (modPrimB (D := D)) :=
  fun _ _ hpq x hx ↦ TwoPoset.le_bot_iff.mp ((OrderHomClass.mono x hpq).trans_eq hx)
theorem modPrimO_monotone : Monotone (modPrimO (D := D)) :=
  fun _ _ hpq x hx ↦ top_le_iff.mp (hx ▸ OrderHomClass.mono x hpq)
@[simp, grind =] theorem modPrimB_sup (p q : D) : modPrimB (p ⊔ q) = modPrimB p ∩ modPrimB q := by
  ext x; simp [map_sup]
@[simp, grind =] theorem modPrimB_inf (p q : D) : modPrimB (p ⊓ q) = modPrimB p ∪ modPrimB q := by
  ext x; simp [map_inf]
@[simp, grind =] theorem modPrimB_bot : modPrimB (⊥ : D) = Set.univ := by ext x; simp
@[simp, grind =] theorem modPrimB_top : modPrimB (⊤ : D) = ∅ := by ext x; simp
@[simp, grind =] theorem modPrimO_sup (p q : D) : modPrimO (p ⊔ q) = modPrimO p ∪ modPrimO q := by
  ext x; simp [map_sup]
@[simp, grind =] theorem modPrimO_inf (p q : D) : modPrimO (p ⊓ q) = modPrimO p ∩ modPrimO q := by
  rw [modPrimO_eq_compl, modPrimB_inf, Set.compl_union, ← modPrimO_eq_compl, ← modPrimO_eq_compl]
@[simp, grind =] theorem modPrimO_bot : modPrimO (⊥ : D) = ∅ := by ext x; simp
@[simp, grind =] theorem modPrimO_top : modPrimO (⊤ : D) = Set.univ := by ext x; simp
@[simp, grind =] theorem coe_modClosedIdeal_principal (p : D) :
    (modClosedIdeal (Order.Ideal.principal p) : Set (BoundedLatticeHom D TwoPoset.{u})) =
      modPrimB p := by rw [coe_modClosedIdeal]; ext x; simp [Order.Ideal.principal_le_iff]
theorem modClosedIdeal_principal (p : D) :
    modClosedIdeal (Order.Ideal.principal p) = (modPrimClopenPair p).toUltraClLowerSet :=
  UltraClLowerSet.ext (coe_modClosedIdeal_principal p)

private lemma modPrimO_finset_inf {ι : Type*} (t : Finset ι) (g : ι → D) :
    modPrimO (t.inf g) = ⋂ i ∈ t, modPrimO (g i) := by
  classical
  induction t using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

private lemma modPrimB_finset_sup {ι : Type*} (t : Finset ι) (g : ι → D) :
    modPrimB (t.sup g) = ⋂ i ∈ t, modPrimB (g i) := by
  classical
  induction t using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

end ClosedIdealAndPrimitives

/-! ### 2. Ideal $I_P$ of a Subset of Models and Point Separation by Primitive Sets -/

section IdealOfModSetAndSeparation
variable {D : Type u} [DistribLattice D] [BoundedOrder D]

/-- Ideal $I_S := \{p \in D \mid S \subseteq B_p\}$ cut out by $S \subseteq \mathrm{Mod}(D)$. -/
def idealOfModSet (S : Set (BoundedLatticeHom D TwoPoset.{u})) : Order.Ideal D where
  carrier := {p : D | S ⊆ modPrimB p}
  lower' _ _ hpq hq := hq.trans (modPrimB_antitone hpq)
  nonempty' := ⟨⊥, by rw [Set.mem_ofPred_eq, modPrimB_bot]; exact Set.subset_univ S⟩
  directed' p hp q hq :=
    ⟨p ⊔ q, by rw [Set.mem_ofPred_eq, modPrimB_sup]; exact Set.subset_inter hp hq,
      le_sup_left, le_sup_right⟩
@[grind =] theorem coe_idealOfModSet (S : Set (BoundedLatticeHom D TwoPoset.{u})) :
    (idealOfModSet S : Set D) = {p : D | S ⊆ modPrimB p} := by rfl
@[simp, grind =] theorem mem_idealOfModSet_iff {S : Set (BoundedLatticeHom D TwoPoset.{u})}
    {p : D} : p ∈ idealOfModSet S ↔ S ⊆ modPrimB p := by rfl
theorem idealOfModSet_antitone : Antitone (idealOfModSet (D := D)) :=
  fun _ _ hST _ hp ↦ hST.trans hp
theorem le_idealOfModSet_iff_subset_modClosedIdeal {I : Order.Ideal D}
    {S : Set (BoundedLatticeHom D TwoPoset.{u})} :
    I ≤ idealOfModSet S ↔ S ⊆ (modClosedIdeal I : Set (BoundedLatticeHom D TwoPoset.{u})) :=
  ⟨fun h _ hxS _ hpI ↦ h hpI hxS, fun h _ hpI _ hxS ↦ h hxS hpI⟩

/-- Every ideal $I \subseteq D$ is recovered from its closed model locus $K_I$: $I_{K_I} = I$. -/
@[simp, grind =] theorem idealOfModSet_modClosedIdeal (I : Order.Ideal D) :
    idealOfModSet (modClosedIdeal I : Set (BoundedLatticeHom D TwoPoset.{u})) = I :=
  SetLike.ext fun p ↦ by
    rw [mem_idealOfModSet_iff]; refine ⟨fun hp ↦ ?_, fun hp x hx ↦ hx hp⟩
    change p ∈ (I : Set D); rw [coe_eq_biInter_isPrime I, Set.mem_iInter₂]
    rintro J ⟨hJ, hIJ⟩
    let x : BoundedLatticeHom D TwoPoset.{u} := @toBoundedLatticeHomTwo D _ _ J hJ
    have hxK : x ∈ modClosedIdeal I := by
      rw [mem_modClosedIdeal_iff, @kerTwoIdeal_toBoundedLatticeHomTwo D _ _ J hJ]; exact hIJ
    exact (@toBoundedLatticeHomTwo_apply_eq_bot_iff D _ _ J hJ p).mp (hp hxK)

theorem presheaf_Iic_eq_biInter_presheafPrimC {P : Type u} [PartialOrder P]
    (x : P →o TwoPoset.{u}) : Set.Iic x = ⋂ p ∈ x ⁻¹' {⊥}, presheafPrimC p := by
  ext y; simp only [Set.mem_Iic, OrderHom.le_def, TwoPoset.le_iff_eq_bot_imp, Set.mem_iInter,
    Set.mem_preimage, Set.mem_singleton_iff, mem_presheafPrimC_iff]

theorem presheaf_Ici_eq_biInter_presheafPrimD {P : Type u} [PartialOrder P]
    (x : P →o TwoPoset.{u}) : Set.Ici x = ⋂ p ∈ (x ⁻¹' {⊥})ᶜ, presheafPrimD p := by
  ext y; simp only [Set.mem_Ici, OrderHom.le_def, Set.mem_iInter, Set.mem_compl_iff,
    Set.mem_preimage, Set.mem_singleton_iff, TwoPoset.ne_bot_iff, mem_presheafPrimD_iff]
  exact ⟨fun h p hxp ↦ top_le_iff.mp (hxp ▸ h p), fun h p ↦
    (TwoPoset.eq_bot_or_eq_top (x p)).elim (fun hp ↦ hp ▸ bot_le) (fun hp ↦ h p hp ▸ le_top)⟩

theorem presheaf_Ici_eq_biInter_presheafPrimD_top {P : Type u} [PartialOrder P]
    (x : P →o TwoPoset.{u}) : Set.Ici x = ⋂ p ∈ x ⁻¹' {⊤}, presheafPrimD p := by
  rw [presheaf_Ici_eq_biInter_presheafPrimD]; congr 1; ext p; simp [TwoPoset.ne_bot_iff]

theorem mod_Iic_eq_biInter_modPrimB (x : BoundedLatticeHom D TwoPoset.{u}) :
    Set.Iic x = ⋂ p ∈ kerTwoIdeal x, modPrimB p := by
  ext y; simp only [Set.mem_Iic, boundedLatticeHom_le_def, TwoPoset.le_iff_eq_bot_imp,
    Set.mem_iInter, mem_kerTwoIdeal_iff, mem_modPrimB_iff]

theorem mod_Ici_eq_biInter_modPrimO (x : BoundedLatticeHom D TwoPoset.{u}) :
    Set.Ici x = ⋂ p ∈ (kerTwoIdeal x : Set D)ᶜ, modPrimO p := by
  ext y; simp only [Set.mem_Ici, boundedLatticeHom_le_def, Set.mem_iInter, Set.mem_compl_iff,
    SetLike.mem_coe, mem_kerTwoIdeal_iff, TwoPoset.ne_bot_iff, mem_modPrimO_iff]
  exact ⟨fun h p hxp ↦ top_le_iff.mp (hxp ▸ h p), fun h p ↦
    (TwoPoset.eq_bot_or_eq_top (x p)).elim (fun hp ↦ hp ▸ bot_le) (fun hp ↦ h p hp ▸ le_top)⟩

theorem mod_Ici_eq_biInter_modPrimO_top (x : BoundedLatticeHom D TwoPoset.{u}) :
    Set.Ici x = ⋂ p ∈ x ⁻¹' {⊤}, modPrimO p := by
  rw [mod_Ici_eq_biInter_modPrimO]; congr 1; ext p; simp [TwoPoset.ne_bot_iff]

/-- Separation of $x \notin K$ from $K \in \mathrm{Cl}_\downarrow(\mathrm{Mod}(D))$ by a primitive
clopen pair $(B_p, O_p)$. -/
theorem exists_modPrim_sep_of_notMem (K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u}))
    {x : BoundedLatticeHom D TwoPoset.{u}} (hx : x ∉ K) :
    ∃ p : D, (K : Set (BoundedLatticeHom D TwoPoset.{u})) ⊆ modPrimB p ∧ x ∈ modPrimO p := by
  let Q := {q : D // x q = ⊤}
  let C₀ : Set (UltraClTop (BoundedLatticeHom D TwoPoset.{u})) := UltraClTop.val ⁻¹' (K : Set _)
  let Z : Q → Set (UltraClTop (BoundedLatticeHom D TwoPoset.{u})) :=
    fun q ↦ UltraClTop.val ⁻¹' modPrimO q.1
  have hC₀ : IsCompact C₀ := (UltraClTop.isClosed_val_preimage_iff.mpr K.isUltraClosed).isCompact
  have hZc : ∀ q : Q, IsClosed (Z q) :=
    fun q ↦ UltraClTop.isClosed_val_preimage_iff.mpr (isUltraClosed_modPrimO q.1)
  have hDisj : Disjoint C₀ (⋂ q : Q, Z q) := Set.disjoint_left.mpr fun w hwK hwO ↦ hx <|
    K.isLowerSet (show w.val ∈ Set.Ici x by
      rw [mod_Ici_eq_biInter_modPrimO_top]
      exact Set.mem_iInter₂.mpr fun q hq ↦ Set.mem_iInter.mp hwO ⟨q, hq⟩) hwK
  obtain ⟨t, ht⟩ := hC₀.elim_finite_subfamily_closed Z hZc hDisj
  refine ⟨t.inf Subtype.val, fun y hyK ↦ ?_, ?_⟩
  · rw [modPrimB_eq_compl, Set.mem_compl_iff, modPrimO_finset_inf, Set.mem_iInter₂]
    exact fun hmem ↦ Set.disjoint_left.mp ht (hyK : UltraClTop.ofVal y ∈ C₀)
      (Set.mem_iInter₂.mpr fun q hq ↦ hmem q hq)
  · rw [modPrimO_finset_inf, Set.mem_iInter₂]; exact fun q _ ↦ q.2

theorem coe_eq_biInter_modPrimB (K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
    (K : Set (BoundedLatticeHom D TwoPoset.{u})) =
      ⋂ (p : D) (_ : (K : Set (BoundedLatticeHom D TwoPoset.{u})) ⊆ modPrimB p), modPrimB p := by
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mpr fun _ hp ↦ hp hx) (fun x hx ↦ ?_)
  by_contra hxK; obtain ⟨p, hKp, hxp⟩ := exists_modPrim_sep_of_notMem K hxK
  rw [modPrimO_eq_compl] at hxp; exact hxp (Set.mem_iInter₂.mp hx p hKp)

@[simp, grind =] theorem modClosedIdeal_idealOfModSet
    (K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
    modClosedIdeal (idealOfModSet (K : Set (BoundedLatticeHom D TwoPoset.{u}))) = K :=
  SetLike.ext fun x ↦ by
    rw [mem_modClosedIdeal_iff_forall_eq_bot]; simp only [mem_idealOfModSet_iff, ← mem_modPrimB_iff]
    rw [← Set.mem_iInter₂, ← coe_eq_biInter_modPrimB K, SetLike.mem_coe]

end IdealOfModSetAndSeparation

/-! ### 3. Ideal and Filter Reconstruction Isomorphisms -/

section IdealAndFilterReconstruction

/-- Precomposition along an ultraposet isomorphism induces an order isomorphism on left
ultrafunctors. -/
def UltraposetIso.leftUltrafunctorCongrLeft {P Q : Type u} (R : Type u) [PartialOrder P]
    [Ultraposet P] [PartialOrder Q] [Ultraposet Q] [PartialOrder R] [Ultraposet R]
    (e : UltraposetIso P Q) : LeftUltrafunctor P R ≃o LeftUltrafunctor Q R where
  toFun φ := φ.comp e.symm.toUltrafunctor.toLeftUltrafunctor
  invFun ψ := ψ.comp e.toUltrafunctor.toLeftUltrafunctor
  left_inv φ := LeftUltrafunctor.ext fun p ↦ congrArg φ (e.toOrderIso.symm_apply_apply p)
  right_inv ψ := LeftUltrafunctor.ext fun q ↦ congrArg ψ (e.toOrderIso.apply_symm_apply q)
  map_rel_iff' := ⟨fun h p ↦ by simpa using h (e p), fun h q ↦ h (e.symm q)⟩
@[simp, grind =] theorem UltraposetIso.leftUltrafunctorCongrLeft_apply {P Q R : Type u}
    [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q] [PartialOrder R]
    [Ultraposet R] (e : UltraposetIso P Q) (φ : LeftUltrafunctor P R) (q : Q) :
    e.leftUltrafunctorCongrLeft R φ q = φ (e.symm q) := by rfl
@[simp, grind =] theorem UltraposetIso.leftUltrafunctorCongrLeft_symm_apply {P Q R : Type u}
    [PartialOrder P] [Ultraposet P] [PartialOrder Q] [Ultraposet Q] [PartialOrder R]
    [Ultraposet R] (e : UltraposetIso P Q) (ψ : LeftUltrafunctor Q R) (p : P) :
    (e.leftUltrafunctorCongrLeft R).symm ψ p = ψ (e p) := by rfl

variable (D : Type u) [DistribLattice D] [BoundedOrder D]

/-- Lattice isomorphism $\mathrm{Cl}_\downarrow(\mathrm{Mod}(D))^{\mathrm{op}} \simeq_{\mathrm{o}}
\mathrm{Idl}(D)$ sending $K$ to $I_K$ and $I$ to $K_I$. -/
noncomputable def modClLowerDualOrderIsoIdeal :
    (UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u}))ᵒᵈ ≃o Order.Ideal D where
  toFun K := idealOfModSet
    ((OrderDual.ofDual K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
      Set (BoundedLatticeHom D TwoPoset.{u}))
  invFun I := OrderDual.toDual (modClosedIdeal I)
  left_inv K := congrArg OrderDual.toDual (modClosedIdeal_idealOfModSet (OrderDual.ofDual K))
  right_inv I := idealOfModSet_modClosedIdeal I
  map_rel_iff' {K L} := by
    change idealOfModSet
        ((OrderDual.ofDual K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
          Set (BoundedLatticeHom D TwoPoset.{u})) ≤
      idealOfModSet
        ((OrderDual.ofDual L : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
          Set (BoundedLatticeHom D TwoPoset.{u})) ↔ K ≤ L
    refine ⟨fun h ↦ ?_, fun h ↦ idealOfModSet_antitone h⟩
    have h' := modClosedIdeal_antitone h
    rwa [modClosedIdeal_idealOfModSet, modClosedIdeal_idealOfModSet] at h'
@[simp, grind =] theorem modClLowerDualOrderIsoIdeal_apply
    (K : (UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u}))ᵒᵈ) :
    modClLowerDualOrderIsoIdeal D K = idealOfModSet
      ((OrderDual.ofDual K : UltraClLowerSet (BoundedLatticeHom D TwoPoset.{u})) :
        Set (BoundedLatticeHom D TwoPoset.{u})) := by rfl
@[simp, grind =] theorem modClLowerDualOrderIsoIdeal_symm_apply (I : Order.Ideal D) :
    (modClLowerDualOrderIsoIdeal D).symm I = OrderDual.toDual (modClosedIdeal I) := by rfl

/-- Lattice reconstruction $\mathbf{UltLPos}(\mathrm{Mod}(D), \mathbf{2}) \simeq_{\mathrm{o}}
\mathrm{Idl}(D)$ for any bounded distributive lattice $D$. -/
noncomputable def modLeftUltrafunctorTwoOrderIsoIdeal :
    LeftUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u} ≃o Order.Ideal D :=
  (leftUltrafunctorTwoOrderIsoClLowerDual (BoundedLatticeHom D TwoPoset.{u})).trans
    (modClLowerDualOrderIsoIdeal D)
@[simp, grind =] theorem mem_modLeftUltrafunctorTwoOrderIsoIdeal_iff
    (φ : LeftUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u}) (p : D) :
    p ∈ modLeftUltrafunctorTwoOrderIsoIdeal D φ ↔
      ∀ x : BoundedLatticeHom D TwoPoset.{u}, φ x = ⊥ → x p = ⊥ := by rfl
@[simp, grind =] theorem modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff
    (I : Order.Ideal D) (x : BoundedLatticeHom D TwoPoset.{u}) :
    (modLeftUltrafunctorTwoOrderIsoIdeal D).symm I x = ⊥ ↔ I ≤ kerTwoIdeal x :=
  (modClosedIdeal I).toLeftUltrafunctorTwo_apply_eq_bot_iff x
@[simp, grind =] theorem modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_top_iff
    (I : Order.Ideal D) (x : BoundedLatticeHom D TwoPoset.{u}) :
    (modLeftUltrafunctorTwoOrderIsoIdeal D).symm I x = ⊤ ↔ ¬ I ≤ kerTwoIdeal x :=
  (modClosedIdeal I).toLeftUltrafunctorTwo_apply_eq_top_iff x

/-- Locale reconstruction $\mathbf{UltLPos}(\mathrm{pt}(\mathrm{Idl}(D)), \mathbf{2})
\simeq_{\mathrm{o}} \mathrm{Idl}(D)$ transported across `ptIdealUltraposetIso D`. -/
noncomputable def ptLeftUltrafunctorTwoOrderIsoIdeal :
    LeftUltrafunctor (FrameHom (Order.Ideal D) TwoPoset.{u}) TwoPoset.{u} ≃o Order.Ideal D :=
  ((ptIdealUltraposetIso D).leftUltrafunctorCongrLeft TwoPoset.{u}).trans
    (modLeftUltrafunctorTwoOrderIsoIdeal D)
@[simp, grind =] theorem mem_ptLeftUltrafunctorTwoOrderIsoIdeal_iff
    (φ : LeftUltrafunctor (FrameHom (Order.Ideal D) TwoPoset.{u}) TwoPoset.{u}) (p : D) :
    p ∈ ptLeftUltrafunctorTwoOrderIsoIdeal D φ ↔
      ∀ x : FrameHom (Order.Ideal D) TwoPoset.{u}, φ x = ⊥ → x (Order.Ideal.principal p) = ⊥ := by
  dsimp [ptLeftUltrafunctorTwoOrderIsoIdeal]; rw [mem_modLeftUltrafunctorTwoOrderIsoIdeal_iff]
  refine ⟨fun h x hx ↦ h (ptIdealUltraposetIso D x) (by simpa using hx), fun h m hm ↦ ?_⟩
  have h1 := h ((ptIdealUltraposetIso D).symm m) hm
  have heq : ptIdealUltraposetIso D ((ptIdealUltraposetIso D).symm m) = m :=
    (ptIdealUltraposetIso D).toOrderIso.apply_symm_apply m
  rwa [← ptIdealUltraposetIso_apply, heq] at h1
@[simp, grind =] theorem ptLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_apply (I : Order.Ideal D)
    (x : FrameHom (Order.Ideal D) TwoPoset.{u}) :
    (ptLeftUltrafunctorTwoOrderIsoIdeal D).symm I x = x I := by
  rw [TwoPoset.eq_iff_eq_bot_iff]
  change (modLeftUltrafunctorTwoOrderIsoIdeal D).symm I (ptIdealUltraposetIso D x) = ⊥ ↔ x I = ⊥
  rw [modLeftUltrafunctorTwoOrderIsoIdeal_symm_apply_eq_bot_iff]
  have hI : I = ⨆ p ∈ I, Order.Ideal.principal p :=
    le_antisymm (fun _ hp ↦ Order.Ideal.mem_of_mem_of_le Order.Ideal.mem_principal_self
      (le_biSup (fun q ↦ Order.Ideal.principal q) hp))
      (iSup₂_le fun _ hp ↦ Order.Ideal.principal_le_iff.mpr hp)
  conv_rhs => rw [hI, map_iSup₂]
  simp only [iSup_eq_bot]; rfl

variable {D}

/-- Closed upper set $U_F := \{x \in \mathrm{Mod}(D) \mid \forall p \in F,\, x(p) = \top\} \in
\mathrm{Cl}_\uparrow(\mathrm{Mod}(D))$ associated with a filter $F$ on $D$. -/
def modClosedPFilter (F : Order.PFilter D) :
    UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u}) :=
  ⟨{x | ∀ p ∈ F, x p = ⊤},
    fun f μ hf p hp ↦ (boundedLatticeHomTwo_ultraprod_eq_top_iff f μ p).mpr <|
      Filter.mem_of_superset hf fun _ hs ↦ hs p hp,
    fun _ _ hxy hx p hp ↦ top_le_iff.mp (hx p hp ▸ boundedLatticeHom_le_def.mp hxy p)⟩
@[grind =] theorem coe_modClosedPFilter (F : Order.PFilter D) :
    (modClosedPFilter F : Set (BoundedLatticeHom D TwoPoset.{u})) =
      {x | ∀ p ∈ F, x p = ⊤} := by rfl
@[simp, grind =] theorem mem_modClosedPFilter_iff {F : Order.PFilter D}
    {x : BoundedLatticeHom D TwoPoset.{u}} : x ∈ modClosedPFilter F ↔ ∀ p ∈ F, x p = ⊤ := by rfl

/-- Filter $F_S := \{p \in D \mid S \subseteq O_p\}$ cut out by $S \subseteq \mathrm{Mod}(D)$. -/
def pfilterOfModSet (S : Set (BoundedLatticeHom D TwoPoset.{u})) : Order.PFilter D :=
  (Order.IsPFilter.of_def (F := {p : D | S ⊆ modPrimO p})
    ⟨⊤, by rw [Set.mem_ofPred_eq, modPrimO_top]; exact Set.subset_univ S⟩
    (fun p hp q hq ↦
      ⟨p ⊓ q, by rw [Set.mem_ofPred_eq, modPrimO_inf]; exact Set.subset_inter hp hq,
        inf_le_left, inf_le_right⟩)
    (fun {_ _} hpq hp ↦ hp.trans (modPrimO_monotone hpq))).toPFilter
@[grind =] theorem coe_pfilterOfModSet (S : Set (BoundedLatticeHom D TwoPoset.{u})) :
    (pfilterOfModSet S : Set D) = {p : D | S ⊆ modPrimO p} := by rfl
@[simp, grind =] theorem mem_pfilterOfModSet_iff {S : Set (BoundedLatticeHom D TwoPoset.{u})}
    {p : D} : p ∈ pfilterOfModSet S ↔ S ⊆ modPrimO p := by rfl

@[simp, grind =] theorem pfilterOfModSet_modClosedPFilter (F : Order.PFilter D) :
    pfilterOfModSet (modClosedPFilter F : Set (BoundedLatticeHom D TwoPoset.{u})) = F :=
  SetLike.ext fun p ↦ by
    rw [mem_pfilterOfModSet_iff]; refine ⟨fun hp ↦ ?_, fun hp x hx ↦ hx p hp⟩
    by_contra hpF
    have hDisj : Disjoint (Order.Ideal.principal p : Set D) (F : Set D) :=
      Set.disjoint_left.mpr fun _ hqp hqF ↦ hpF (F.mem_of_le (Order.Ideal.mem_principal.mp hqp) hqF)
    obtain ⟨J, hpJ, hMax⟩ := exists_maximal_ideal_disjoint_pfilter hDisj
    have hJprime : J.IsPrime := isPrime_of_maximal_ideal_disjoint_pfilter hMax
    let x : BoundedLatticeHom D TwoPoset.{u} := @toBoundedLatticeHomTwo D _ _ J hJprime
    have hxU : x ∈ modClosedPFilter F := fun q hqF ↦
      (@toBoundedLatticeHomTwo_apply_eq_top_iff D _ _ J hJprime q).mpr
        (fun hqJ ↦ Set.disjoint_left.mp hMax.prop hqJ hqF)
    have hxp : x p = ⊥ := (@toBoundedLatticeHomTwo_apply_eq_bot_iff D _ _ J hJprime p).mpr
      (hpJ Order.Ideal.mem_principal_self)
    exact bot_ne_top (hxp.symm.trans (hp hxU))

/-- Dual point separation of $x \notin U$ from $U \in \mathrm{Cl}_\uparrow(\mathrm{Mod}(D))$. -/
theorem exists_modPrim_sep_of_notMem_upper
    (U : UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u}))
    {x : BoundedLatticeHom D TwoPoset.{u}} (hx : x ∉ U) :
    ∃ p : D, (U : Set (BoundedLatticeHom D TwoPoset.{u})) ⊆ modPrimO p ∧ x ∈ modPrimB p := by
  let Q := {q : D // x q = ⊥}
  let C₀ : Set (UltraClTop (BoundedLatticeHom D TwoPoset.{u})) := UltraClTop.val ⁻¹' (U : Set _)
  let Z : Q → Set (UltraClTop (BoundedLatticeHom D TwoPoset.{u})) :=
    fun q ↦ UltraClTop.val ⁻¹' modPrimB q.1
  have hC₀ : IsCompact C₀ := (UltraClTop.isClosed_val_preimage_iff.mpr U.isUltraClosed).isCompact
  have hZc : ∀ q : Q, IsClosed (Z q) :=
    fun q ↦ UltraClTop.isClosed_val_preimage_iff.mpr (isUltraClosed_modPrimB q.1)
  have hDisj : Disjoint C₀ (⋂ q : Q, Z q) := Set.disjoint_left.mpr fun w hwU hwB ↦ hx <|
    U.isUpperSet (show w.val ∈ Set.Iic x by
      rw [mod_Iic_eq_biInter_modPrimB]
      exact Set.mem_iInter₂.mpr fun q hq ↦ Set.mem_iInter.mp hwB ⟨q, hq⟩) hwU
  obtain ⟨t, ht⟩ := hC₀.elim_finite_subfamily_closed Z hZc hDisj
  refine ⟨t.sup Subtype.val, fun y hyU ↦ ?_, ?_⟩
  · rw [modPrimO_eq_compl, Set.mem_compl_iff, modPrimB_finset_sup, Set.mem_iInter₂]
    exact fun hmem ↦ Set.disjoint_left.mp ht (hyU : UltraClTop.ofVal y ∈ C₀)
      (Set.mem_iInter₂.mpr fun q hq ↦ hmem q hq)
  · rw [modPrimB_finset_sup, Set.mem_iInter₂]; exact fun q _ ↦ q.2

theorem coe_eq_biInter_modPrimO (U : UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u})) :
    (U : Set (BoundedLatticeHom D TwoPoset.{u})) =
      ⋂ (p : D) (_ : (U : Set (BoundedLatticeHom D TwoPoset.{u})) ⊆ modPrimO p), modPrimO p := by
  refine Set.Subset.antisymm (fun x hx ↦ Set.mem_iInter₂.mpr fun _ hp ↦ hp hx) (fun x hx ↦ ?_)
  by_contra hxU; obtain ⟨p, hUp, hxp⟩ := exists_modPrim_sep_of_notMem_upper U hxU
  rw [modPrimB_eq_compl] at hxp; exact hxp (Set.mem_iInter₂.mp hx p hUp)

@[simp, grind =] theorem modClosedPFilter_pfilterOfModSet
    (U : UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u})) :
    modClosedPFilter (pfilterOfModSet (U : Set (BoundedLatticeHom D TwoPoset.{u}))) = U :=
  SetLike.ext fun x ↦ by
    rw [mem_modClosedPFilter_iff]; simp only [mem_pfilterOfModSet_iff, ← mem_modPrimO_iff]
    rw [← Set.mem_iInter₂, ← coe_eq_biInter_modPrimO U, SetLike.mem_coe]

variable (D)

/-- Dual lattice isomorphism $\mathrm{Cl}_\uparrow(\mathrm{Mod}(D)) \simeq_{\mathrm{o}}
\mathrm{Fil}(D)$ with filters ordered by refinement `(Order.PFilter D)ᵒᵈ`. -/
noncomputable def modClUpperOrderIsoPFilterDual :
    UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u}) ≃o (Order.PFilter D)ᵒᵈ where
  toFun U := OrderDual.toDual (pfilterOfModSet (U : Set (BoundedLatticeHom D TwoPoset.{u})))
  invFun F := modClosedPFilter (OrderDual.ofDual F)
  left_inv U := modClosedPFilter_pfilterOfModSet U
  right_inv F := congrArg OrderDual.toDual (pfilterOfModSet_modClosedPFilter (OrderDual.ofDual F))
  map_rel_iff' {U V} := by
    change pfilterOfModSet (V : Set (BoundedLatticeHom D TwoPoset.{u})) ≤
      pfilterOfModSet (U : Set (BoundedLatticeHom D TwoPoset.{u})) ↔ U ≤ V
    refine ⟨fun h ↦ ?_, fun h _ hp ↦
      mem_pfilterOfModSet_iff.mpr ((UltraClUpperSet.le_iff_subset.mp h).trans
        (mem_pfilterOfModSet_iff.mp hp))⟩
    have h' : modClosedPFilter (pfilterOfModSet (U : Set (BoundedLatticeHom D TwoPoset.{u}))) ≤
        modClosedPFilter (pfilterOfModSet (V : Set (BoundedLatticeHom D TwoPoset.{u}))) :=
      fun _ hx p hp ↦ hx p (h hp)
    rwa [modClosedPFilter_pfilterOfModSet, modClosedPFilter_pfilterOfModSet] at h'
@[simp, grind =] theorem modClUpperOrderIsoPFilterDual_apply
    (U : UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u})) :
    modClUpperOrderIsoPFilterDual D U =
      OrderDual.toDual (pfilterOfModSet (U : Set (BoundedLatticeHom D TwoPoset.{u}))) := by rfl
@[simp, grind =] theorem modClUpperOrderIsoPFilterDual_symm_apply (F : (Order.PFilter D)ᵒᵈ) :
    (modClUpperOrderIsoPFilterDual D).symm F = modClosedPFilter (OrderDual.ofDual F) := by rfl

/-- Inclusion-ordered counterpart $\mathrm{Cl}_\uparrow(\mathrm{Mod}(D))^{\mathrm{op}}
\simeq_{\mathrm{o}} \mathrm{PFilter}(D)$. -/
noncomputable def modClUpperDualOrderIsoPFilter :
    (UltraClUpperSet (BoundedLatticeHom D TwoPoset.{u}))ᵒᵈ ≃o Order.PFilter D :=
  (modClUpperOrderIsoPFilterDual D).dual

/-- Dual filter reconstruction $\mathbf{UltRPos}(\mathrm{Mod}(D), \mathbf{2}) \simeq_{\mathrm{o}}
\mathrm{Fil}(D)$ with filters ordered by refinement `(Order.PFilter D)ᵒᵈ`. -/
noncomputable def modRightUltrafunctorTwoOrderIsoPFilterDual :
    RightUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u} ≃o (Order.PFilter D)ᵒᵈ :=
  (rightUltrafunctorTwoOrderIsoClUpper (BoundedLatticeHom D TwoPoset.{u})).trans
    (modClUpperOrderIsoPFilterDual D)
/-- Inclusion-ordered counterpart $\mathbf{UltRPos}(\mathrm{Mod}(D), \mathbf{2})^{\mathrm{op}}
\simeq_{\mathrm{o}} \mathrm{PFilter}(D)$. -/
noncomputable def modRightUltrafunctorTwoDualOrderIsoPFilter :
    (RightUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u})ᵒᵈ ≃o Order.PFilter D :=
  (modRightUltrafunctorTwoOrderIsoPFilterDual D).dual
@[simp, grind =] theorem mem_ofDual_modRightUltrafunctorTwoOrderIsoPFilterDual_iff
    (φ : RightUltrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u}) (p : D) :
    p ∈ OrderDual.ofDual (modRightUltrafunctorTwoOrderIsoPFilterDual D φ) ↔
      ∀ x : BoundedLatticeHom D TwoPoset.{u}, φ x = ⊤ → x p = ⊤ := by rfl
@[simp, grind =] theorem modRightUltrafunctorTwoOrderIsoPFilterDual_symm_apply_eq_top_iff
    (F : (Order.PFilter D)ᵒᵈ) (x : BoundedLatticeHom D TwoPoset.{u}) :
    (modRightUltrafunctorTwoOrderIsoPFilterDual D).symm F x = ⊤ ↔
      ∀ p ∈ OrderDual.ofDual F, x p = ⊤ :=
  (modClosedPFilter (OrderDual.ofDual F)).toRightUltrafunctorTwo_apply_eq_top_iff x

end IdealAndFilterReconstruction

/-! ### 4. Compactness of Clopen Pairs and Lattice Reconstruction -/

section LatticeReconstruction

private lemma UltraClLowerSet.coe_finset_inf {P : Type u} [PartialOrder P] [Ultraposet P]
    {ι : Type*} (t : Finset ι) (g : ι → UltraClLowerSet P) :
    ((t.inf g : UltraClLowerSet P) : Set P) = ⋂ i ∈ t, (g i : Set P) := by
  classical
  induction t using Finset.induction_on with | empty => simp | insert _ _ _ ih => simp [ih]

/-- In any ultraposet $P$, every clopen pair $(K, \overline{K}) \in \mathrm{Cl}_\updownarrow(P)$
defines a compact (finite) element $K$ of $\mathrm{Cl}_\downarrow(P)^{\mathrm{op}}$. -/
theorem UltraClopenPair.isCompactElement_toDual_toUltraClLowerSet {P : Type u}
    [PartialOrder P] [Ultraposet P] (K : UltraClopenPair P) :
    IsCompactElement (OrderDual.toDual K.toUltraClLowerSet) := by
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]; intro S hK
  have hSub : ((sInf (OrderDual.ofDual ⁻¹' S) : UltraClLowerSet P) : Set P) ⊆ K.downSet := hK
  let C₀ : Set (UltraClTop P) := UltraClTop.val ⁻¹' K.upSet
  let Z : S → Set (UltraClTop P) :=
    fun L ↦ UltraClTop.val ⁻¹' ((OrderDual.ofDual L.1 : UltraClLowerSet P) : Set P)
  have hC₀ : IsCompact C₀ :=
    (UltraClTop.isClosed_val_preimage_iff.mpr K.isUltraClosed_upSet).isCompact
  have hZc : ∀ L : S, IsClosed (Z L) :=
    fun L ↦ UltraClTop.isClosed_val_preimage_iff.mpr (OrderDual.ofDual L.1).isUltraClosed
  have hDisj : Disjoint C₀ (⋂ L : S, Z L) := Set.disjoint_left.mpr fun w hwUp hwZ ↦ hwUp <|
    hSub <| by
      rw [UltraClLowerSet.coe_sInf, Set.mem_sInter]
      rintro _ ⟨L, hL, rfl⟩; exact Set.mem_iInter.mp hwZ ⟨OrderDual.toDual L, hL⟩
  have hSup : ∀ u : Finset S, OrderDual.ofDual ((u.map ⟨Subtype.val, Subtype.val_injective⟩).sup id)
      = u.inf (fun L : S ↦ OrderDual.ofDual L.1) := fun u ↦ by
    classical
    induction u using Finset.induction_on with
    | empty => rfl
    | insert a s _ ih => rw [Finset.map_insert, Finset.sup_insert, Finset.inf_insert, ← ih]; rfl
  obtain ⟨t, ht⟩ := hC₀.elim_finite_subfamily_closed Z hZc hDisj
  refine ⟨t.map ⟨Subtype.val, Subtype.val_injective⟩, fun L hL ↦ ?_, ?_⟩
  · rcases Finset.mem_map.mp hL with ⟨M, _, rfl⟩; exact M.2
  · change ((OrderDual.ofDual ((t.map ⟨Subtype.val, Subtype.val_injective⟩).sup id) :
        UltraClLowerSet P) : Set P) ⊆ K.downSet
    rw [hSup t, UltraClLowerSet.coe_finset_inf]; intro p hp; by_contra hpK
    exact Set.disjoint_left.mp ht (hpK : UltraClTop.ofVal p ∈ C₀)
      (Set.mem_iInter₂.mpr fun L hL ↦ Set.mem_iInter₂.mp hp L hL)

private lemma isCompactElement_map_orderIso {α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) {k : α} (hk : IsCompactElement k) : IsCompactElement (e k) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hk ⊢; intro s hs hdir hle
  have hdir' : DirectedOn (· ≤ ·) (e.symm '' s) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; obtain ⟨c, hc, hac, hbc⟩ := hdir a ha b hb
    exact ⟨e.symm c, ⟨c, hc, rfl⟩, e.symm.monotone hac, e.symm.monotone hbc⟩
  have hle' : k ≤ sSup (e.symm '' s) := by
    rw [← map_sSup e.symm]; exact (e.symm_apply_apply k).symm.le.trans (e.symm.monotone hle)
  obtain ⟨_, ⟨x, hx, rfl⟩, hkx⟩ := hk (e.symm '' s) (hs.image e.symm) hdir' hle'
  exact ⟨x, hx, (e.monotone hkx).trans_eq (e.apply_symm_apply x)⟩

variable {D : Type u} [DistribLattice D] [BoundedOrder D]

theorem isCompactElement_toDual_toUltraClLowerSet
    (K : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u})) :
    IsCompactElement (OrderDual.toDual K.toUltraClLowerSet) :=
  K.isCompactElement_toDual_toUltraClLowerSet

theorem isCompactElement_idealOfModSet_downSet
    (K : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u})) :
    IsCompactElement (idealOfModSet K.downSet) := by
  simpa using isCompactElement_map_orderIso (modClLowerDualOrderIsoIdeal D)
    K.isCompactElement_toDual_toUltraClLowerSet

/-- Every clopen pair $(K, \overline{K}) \in \mathrm{Cl}_\updownarrow(\mathrm{Mod}(D))$ equals
$(B_p, O_p)$ for some $p \in D$. -/
theorem exists_modPrimClopenPair_eq (K : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u})) :
    ∃ p : D, modPrimClopenPair p = K := by
  obtain ⟨p, hp⟩ :=
    Order.Ideal.isCompactElement_iff_exists_principal.mp (isCompactElement_idealOfModSet_downSet K)
  refine ⟨p, UltraClopenPair.ext ?_⟩
  rw [downSet_modPrimClopenPair, ← coe_modClosedIdeal_principal, ← hp]
  exact congrArg SetLike.coe (modClosedIdeal_idealOfModSet K.toUltraClLowerSet)

@[simp, grind =] theorem modPrimB_subset_modPrimB_iff {p q : D} :
    modPrimB q ⊆ modPrimB p ↔ p ≤ q := by
  rw [← coe_modClosedIdeal_principal, ← coe_modClosedIdeal_principal,
    ← UltraClLowerSet.le_iff_subset, ← OrderDual.toDual_le_toDual,
    ← modClLowerDualOrderIsoIdeal_symm_apply, ← modClLowerDualOrderIsoIdeal_symm_apply,
    (modClLowerDualOrderIsoIdeal D).symm.le_iff_le, Order.Ideal.principal_le_iff,
    Order.Ideal.mem_principal]

@[grind =] theorem modPrimClopenPair_le_iff {p q : D} :
    modPrimClopenPair p ≤ modPrimClopenPair q ↔ p ≤ q := by
  rw [UltraClopenPair.le_iff_downSet_superset, downSet_modPrimClopenPair,
    downSet_modPrimClopenPair, modPrimB_subset_modPrimB_iff]

theorem modPrimClopenPair_injective : Function.Injective (modPrimClopenPair (D := D)) :=
  fun _ _ h ↦ le_antisymm (modPrimClopenPair_le_iff.mp h.le) (modPrimClopenPair_le_iff.mp h.ge)

variable (D)

/-- Distributive-lattice reconstruction $\mathrm{Cl}_\updownarrow(\mathrm{Mod}(D))
\simeq_{\mathrm{o}} D$ inverse to $p \mapsto (B_p, O_p)$. -/
noncomputable def modClopenPairOrderIso :
    UltraClopenPair (BoundedLatticeHom D TwoPoset.{u}) ≃o D where
  toFun K := (exists_modPrimClopenPair_eq K).choose
  invFun := modPrimClopenPair
  left_inv K := (exists_modPrimClopenPair_eq K).choose_spec
  right_inv p := modPrimClopenPair_injective
    (exists_modPrimClopenPair_eq (modPrimClopenPair p)).choose_spec
  map_rel_iff' {K L} := by
    conv_rhs =>
      rw [← (exists_modPrimClopenPair_eq K).choose_spec,
        ← (exists_modPrimClopenPair_eq L).choose_spec]
    exact modPrimClopenPair_le_iff.symm
@[simp, grind =] theorem modClopenPairOrderIso_symm_apply (p : D) :
    (modClopenPairOrderIso D).symm p = modPrimClopenPair p := by rfl
@[simp, grind =] theorem modClopenPairOrderIso_modPrimClopenPair (p : D) :
    modClopenPairOrderIso D (modPrimClopenPair p) = p :=
  (modClopenPairOrderIso D).apply_symm_apply p
@[simp, grind =] theorem principal_modClopenPairOrderIso
    (K : UltraClopenPair (BoundedLatticeHom D TwoPoset.{u})) :
    Order.Ideal.principal (modClopenPairOrderIso D K) = idealOfModSet K.downSet := by
  apply (modClLowerDualOrderIsoIdeal D).symm.injective; rw [modClLowerDualOrderIsoIdeal_symm_apply]
  apply OrderDual.ofDual.injective
  rw [OrderDual.ofDual_toDual, modClosedIdeal_principal, ← modClopenPairOrderIso_symm_apply,
    OrderIso.symm_apply_apply]
  exact (modClosedIdeal_idealOfModSet K.toUltraClLowerSet).symm

/-- Distributive-lattice reconstruction $\mathbf{UltPos}(\mathrm{Mod}(D), \mathbf{2})
\simeq_{\mathrm{o}} D$ for any bounded distributive lattice $D$. -/
noncomputable def modUltrafunctorTwoOrderIso :
    Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u} ≃o D :=
  (ultrafunctorTwoOrderIsoClopenPair (BoundedLatticeHom D TwoPoset.{u})).trans
    (modClopenPairOrderIso D)
@[simp, grind =] theorem modUltrafunctorTwoOrderIso_symm_apply_apply (p : D)
    (x : BoundedLatticeHom D TwoPoset.{u}) :
    (modUltrafunctorTwoOrderIso D).symm p x = x p := by
  change (modPrimClopenPair p).toUltrafunctorTwo x = x p
  rw [TwoPoset.eq_iff_eq_bot_iff, UltraClopenPair.toUltrafunctorTwo_apply_eq_bot_iff,
    downSet_modPrimClopenPair, mem_modPrimB_iff]
@[simp, grind =] theorem apply_modUltrafunctorTwoOrderIso
    (φ : Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u})
    (x : BoundedLatticeHom D TwoPoset.{u}) :
    x (modUltrafunctorTwoOrderIso D φ) = φ x := by
  rw [← modUltrafunctorTwoOrderIso_symm_apply_apply D (modUltrafunctorTwoOrderIso D φ) x,
    OrderIso.symm_apply_apply]

@[simp, grind =] theorem modLeftUltrafunctorTwoOrderIsoIdeal_toLeftUltrafunctor
    (φ : Ultrafunctor (BoundedLatticeHom D TwoPoset.{u}) TwoPoset.{u}) :
    modLeftUltrafunctorTwoOrderIsoIdeal D φ.toLeftUltrafunctor =
      Order.Ideal.principal (modUltrafunctorTwoOrderIso D φ) :=
  SetLike.ext fun p ↦ by
    rw [mem_modLeftUltrafunctorTwoOrderIsoIdeal_iff, Order.Ideal.mem_principal,
      ← modPrimClopenPair_le_iff, UltraClopenPair.le_iff_downSet_superset,
      downSet_modPrimClopenPair, downSet_modPrimClopenPair]
    refine ⟨fun h x hx ↦ h x ?_, fun h x hx ↦ h ?_⟩
    · rw [Ultrafunctor.coe_toLeftUltrafunctor, ← apply_modUltrafunctorTwoOrderIso]; exact hx
    · rw [mem_modPrimB_iff, apply_modUltrafunctorTwoOrderIso]; exact hx

@[simp, grind =] theorem modLeftUltrafunctorTwoOrderIsoIdeal_symm_principal (p : D) :
    (modLeftUltrafunctorTwoOrderIsoIdeal D).symm (Order.Ideal.principal p) =
      ((modUltrafunctorTwoOrderIso D).symm p).toLeftUltrafunctor := by
  apply (modLeftUltrafunctorTwoOrderIsoIdeal D).injective
  rw [OrderIso.apply_symm_apply, modLeftUltrafunctorTwoOrderIsoIdeal_toLeftUltrafunctor,
    OrderIso.apply_symm_apply]

end LatticeReconstruction

end Papers.arxiv_2304_10956
