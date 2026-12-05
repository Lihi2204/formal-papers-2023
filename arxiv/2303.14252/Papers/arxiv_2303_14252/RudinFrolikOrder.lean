module

/- Source paper attribution (adapted work):
Klaas Pieter Hart, "Long chains in the Rudin-Frolík order for uncountable cardinals",
arXiv:2303.14252 (2023-03-24), https://arxiv.org/abs/2303.14252v1.
Original paper copyright (c) 2023 Klaas Pieter Hart.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the author or licensor is implied. -/

public import PaperLib.Order.Filter.RudinFrolik

/-!
# Section 1.1: The Rudin--Frolík Order

This module formalizes Section 1.1 ("The Rudin-Frolík order", lines 86--110) of
Klaas Pieter Hart, *Long chains in the Rudin--Frolík order for uncountable cardinals*
(`arXiv:2303.14252`, dated 2023-03-24), built on the general library theory in
`PaperLib.Order.Filter.RudinFrolik`.

## Main declarations

* `IsKappaDiscrete`, `StoneCechIsKappaDiscrete`, `isKappaDiscrete_implies_discreteTopology`,
  `stoneCechIsKappaDiscrete_implies_discreteTopology`: $\kappa$-discrete families in
  `Ultrafilter α` and `StoneCech α`, injectivity, and discrete subspace topology on the range.
* `not_isKappaDiscrete_pure_nat`, `not_stoneCechIsKappaDiscrete_stoneCechUnit`,
  `not_exists_enum_stoneCechIsKappaDiscrete_range_stoneCechUnit`,
  `isKappaDiscrete_nat_iff_discreteTopology_of_isFree`,
  `stoneCechIsKappaDiscrete_nat_iff_discreteTopology_of_isFree`: failure of $\omega_0$-discreteness
  for principal points in $\beta\omega_0$, and equivalence with relative discreteness for free
  countable families.
* `frolikSum`, `frolikSumHomeomorphClosure`, `stoneCech_frolikSumHomeomorphClosure`,
  `stoneCechFrolikSumHomeomorphClosure`, `coe_stoneCechFrolikSumHomeomorphClosure_apply`,
  `stoneCechFrolikSumHomeomorphClosure_stoneCechUnit`: Frolík sums and homeomorphisms onto
  closures of $\kappa$-discrete families.
* `RudinFrolikLe`, `RudinFrolikLt`, `rudinKeislerEquiv_rudinFrolikLe_congr_left`,
  `rudinKeislerEquiv_rudinFrolikLe_congr_right`, `rudinKeislerSetoid`,
  `rudinFrolikPartialOrderOnTypes`, `rudinFrolikPartialOrderOnTypes_le_iff`,
  `rudinFrolikPartialOrderOnTypes_lt_iff`, `rudinFrolikLe_partialOrder_on_types`,
  `rudinFrolikLe_stoneCech_partialOrder`: Rudin--Frolík order, Rudin--Keisler congruence for
  arbitrary types, and partial order on Rudin--Keisler types.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2303.14252`, dated 2023-03-24),
  Section 1.1 ("The Rudin-Frolík order", lines 86--110):
  * Lines 88--91: `IsKappaDiscrete`, `StoneCechIsKappaDiscrete`.
  * Lines 93--96: `isKappaDiscrete_implies_discreteTopology`,
    `stoneCechIsKappaDiscrete_implies_discreteTopology`,
    `not_isKappaDiscrete_pure_nat`, `not_stoneCechIsKappaDiscrete_stoneCechUnit`,
    `not_exists_enum_stoneCechIsKappaDiscrete_range_stoneCechUnit`,
    `isKappaDiscrete_nat_iff_discreteTopology_of_isFree`,
    `stoneCechIsKappaDiscrete_nat_iff_discreteTopology_of_isFree`.
  * Lines 98--104: `frolikSum`, `frolikSumHomeomorphClosure`,
    `stoneCech_frolikSumHomeomorphClosure`, `stoneCechFrolikSumHomeomorphClosure`.
  * Lines 106--110: `RudinFrolikLe`, `RudinFrolikLt`,
    `rudinKeislerEquiv_rudinFrolikLe_congr_left`,
    `rudinKeislerEquiv_rudinFrolikLe_congr_right`, `rudinKeislerSetoid`,
    `rudinFrolikPartialOrderOnTypes`, `rudinFrolikLe_partialOrder_on_types`,
    `rudinFrolikLe_stoneCech_partialOrder`.
-/

public section

namespace Papers.arxiv_2303_14252

open Cardinal Function Set Topology

universe u

section KappaDiscrete

/-- An indexed family `X : α → Ultrafilter α` is `κ`-discrete (with `κ = #α`) if there is a
partition of `α` into `#α`-sized sets `U i ∈ X i` (Section 1.1, lines 89--91). -/
abbrev IsKappaDiscrete {α : Type*} (X : α → Ultrafilter α) : Prop :=
  Ultrafilter.IsKappaDiscrete X

/-- Stone--Čech formulation of `κ`-discreteness for `X : α → StoneCech α`
(Section 1.1, lines 89--91). -/
abbrev StoneCechIsKappaDiscrete {α : Type*} [TopologicalSpace α] (X : α → StoneCech α) : Prop :=
  StoneCech.IsKappaDiscrete X

private lemma discreteTopology_range_comp_homeomorph {α β γ : Type*}
    [TopologicalSpace β] [TopologicalSpace γ] (e : β ≃ₜ γ) (f : α → β) :
    DiscreteTopology (Set.range (e ∘ f)) ↔ DiscreteTopology (Set.range f) := by
  let h : Set.range f ≃ₜ Set.range (e ∘ f) :=
    { toFun := fun x ↦ ⟨e x.1, let ⟨a, ha⟩ := x.2; ⟨a, congrArg e ha⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, let ⟨a, ha⟩ := y.2; ⟨a, by simp [← ha]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  refine ⟨fun _ ↦ discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_,
    fun _ ↦ discreteTopology_iff_isOpen_singleton.mpr fun y ↦ ?_⟩
  · have hopen : IsOpen ({h x} : Set (Set.range (e ∘ f))) := isOpen_discrete {h x}
    have hpre : h ⁻¹' {h x} = {x} := by
      ext z
      simp [h.injective.eq_iff]
    rw [← hpre]
    exact hopen.preimage h.continuous
  · have hopen : IsOpen ({h.symm y} : Set (Set.range f)) := isOpen_discrete {h.symm y}
    have hpre : h.symm ⁻¹' {h.symm y} = {y} := by
      ext z
      simp [h.symm.injective.eq_iff]
    rw [← hpre]
    exact hopen.preimage h.symm.continuous

/-- Every `κ`-discrete family `X : α → Ultrafilter α` is injective and has discrete range in
`Ultrafilter α`. -/
theorem isKappaDiscrete_implies_discreteTopology {α : Type*} {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) : Function.Injective X ∧ DiscreteTopology (Set.range X) := by
  refine ⟨hX.injective, discreteTopology_iff_isOpen_singleton.mpr ?_⟩
  rcases hX with ⟨U, hdisj, -, -, hmem⟩
  rintro ⟨_, i, rfl⟩
  let O : Set (Ultrafilter α) := {u : Ultrafilter α | U i ∈ u}
  have hO : IsOpen O := ultrafilter_isOpen_basic (U i)
  have hpre : Subtype.val ⁻¹' O = ({⟨X i, i, rfl⟩} : Set (Set.range X)) := by
    ext ⟨_, j, rfl⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, O]
    refine ⟨fun hj ↦ Subtype.ext ?_, fun hEq ↦ ?_⟩
    · by_contra hne
      have hij : j ≠ i := fun h ↦ hne (congrArg X h)
      have hinter : (U j ∩ U i).Nonempty :=
        Filter.nonempty_of_mem (Filter.inter_mem (hmem j) hj)
      exact (Set.not_disjoint_iff_nonempty_inter.mpr hinter) (hdisj hij)
    · have hEq' : X j = X i := congrArg Subtype.val hEq
      change U i ∈ X j
      rw [hEq']
      exact hmem i
  rw [← hpre]
  exact hO.preimage continuous_subtype_val

/-- Every `κ`-discrete family `X : α → StoneCech α` in the Stone--Čech compactification of a
discrete space `α` is injective and has discrete range in `StoneCech α`. -/
theorem stoneCechIsKappaDiscrete_implies_discreteTopology {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : α → StoneCech α} (hX : StoneCechIsKappaDiscrete X) :
    Function.Injective X ∧ DiscreteTopology (Set.range X) := by
  have hX₀ : IsKappaDiscrete (StoneCech.ultrafilterHomeomorph.symm ∘ X) :=
    (StoneCech.isKappaDiscrete_symm_comp_iff X).mpr hX
  obtain ⟨hinj, hdisc⟩ := isKappaDiscrete_implies_discreteTopology hX₀
  refine ⟨fun i j hEq ↦ hinj (congrArg StoneCech.ultrafilterHomeomorph.symm hEq), ?_⟩
  have hcomp : StoneCech.ultrafilterHomeomorph ∘ (StoneCech.ultrafilterHomeomorph.symm ∘ X) =
    X := by
    funext i
    simp
  rw [← hcomp]
  exact (discreteTopology_range_comp_homeomorph StoneCech.ultrafilterHomeomorph _).mpr hdisc

/-- The sequence `pure : ℕ → Ultrafilter ℕ` is injective with discrete range, yet fails
`IsKappaDiscrete` (Section 1.1, lines 93--96). -/
theorem not_isKappaDiscrete_pure_nat :
    Function.Injective (pure : ℕ → Ultrafilter ℕ) ∧
      DiscreteTopology (Set.range (pure : ℕ → Ultrafilter ℕ)) ∧
      ¬ IsKappaDiscrete (pure : ℕ → Ultrafilter ℕ) := by
  refine ⟨Ultrafilter.pure_injective, discreteTopology_iff_isOpen_singleton.mpr ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    let O : Set (Ultrafilter ℕ) := {u : Ultrafilter ℕ | ({n} : Set ℕ) ∈ u}
    have hO : IsOpen O := ultrafilter_isOpen_basic {n}
    have hpre : Subtype.val ⁻¹' O =
        ({⟨pure n, n, rfl⟩} : Set (Set.range (pure : ℕ → Ultrafilter ℕ))) := by
      ext ⟨_, m, rfl⟩
      simp [O, Ultrafilter.mem_pure, Subtype.ext_iff, Ultrafilter.pure_injective.eq_iff]
    rw [← hpre]
    exact hO.preimage continuous_subtype_val
  · rintro ⟨U, hdisj, -, hcard, hmem⟩
    have h0 : 0 ∈ U 0 := Ultrafilter.mem_pure.mp (hmem 0)
    have hinf : (U 0).Infinite := by
      rw [← Cardinal.aleph0_le_mk_set, hcard 0, Cardinal.mk_nat]
    obtain ⟨m, hmU, hm0⟩ := (hinf.sdiff (Set.finite_singleton 0)).nonempty
    have hm : m ∈ U m := Ultrafilter.mem_pure.mp (hmem m)
    exact Set.disjoint_left.mp (hdisj (Ne.symm (Set.mem_singleton_iff.not.mp hm0))) hmU hm

/-- The sequence `stoneCechUnit : ℕ → StoneCech ℕ` is injective with discrete range, yet fails
`StoneCechIsKappaDiscrete` (Section 1.1, lines 93--96). -/
theorem not_stoneCechIsKappaDiscrete_stoneCechUnit :
    Function.Injective (stoneCechUnit : ℕ → StoneCech ℕ) ∧
      DiscreteTopology (Set.range (stoneCechUnit : ℕ → StoneCech ℕ)) ∧
      ¬ StoneCechIsKappaDiscrete (stoneCechUnit : ℕ → StoneCech ℕ) := by
  obtain ⟨hinj, hdisc, hnot⟩ := not_isKappaDiscrete_pure_nat
  have hcomp :
      StoneCech.ultrafilterHomeomorph ∘ (pure : ℕ → Ultrafilter ℕ) = stoneCechUnit := by
    funext n
    exact StoneCech.ultrafilterHomeomorph_pure n
  have hcomp_symm :
      StoneCech.ultrafilterHomeomorph.symm ∘ (stoneCechUnit : ℕ → StoneCech ℕ) = pure := by
    funext n
    exact StoneCech.ultrafilterHomeomorph_symm_stoneCechUnit n
  refine ⟨?_, ?_, fun hkd ↦ ?_⟩
  · rw [← hcomp]
    exact StoneCech.ultrafilterHomeomorph.injective.comp hinj
  · rw [← hcomp]
    exact (discreteTopology_range_comp_homeomorph StoneCech.ultrafilterHomeomorph _).mpr hdisc
  · have hkd' := (StoneCech.isKappaDiscrete_symm_comp_iff stoneCechUnit).mpr hkd
    rw [hcomp_symm] at hkd'
    exact hnot hkd'

/-- No reindexing `f : ℕ → StoneCech ℕ` of `Set.range (stoneCechUnit : ℕ → StoneCech ℕ)` can be
`ω₀`-discrete. -/
theorem not_exists_enum_stoneCechIsKappaDiscrete_range_stoneCechUnit :
    ¬ ∃ f : ℕ → StoneCech ℕ,
      Set.range f = Set.range (stoneCechUnit : ℕ → StoneCech ℕ) ∧ StoneCechIsKappaDiscrete f := by
  rintro ⟨f, hrange, hkd⟩
  have hkd' : IsKappaDiscrete (StoneCech.ultrafilterHomeomorph.symm ∘ f) :=
    (StoneCech.isKappaDiscrete_symm_comp_iff f).mpr hkd
  rcases hkd' with ⟨U, hdisj, -, hcard, hmem⟩
  have hf0 : f 0 ∈ Set.range (stoneCechUnit : ℕ → StoneCech ℕ) := hrange ▸ ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := hf0
  have ha0 : a ∈ U 0 := by
    have h0 := hmem 0
    simp only [Function.comp_apply, ← ha, StoneCech.ultrafilterHomeomorph_symm_stoneCechUnit,
      Ultrafilter.mem_pure] at h0
    exact h0
  have hinf : (U 0).Infinite := by
    rw [← Cardinal.aleph0_le_mk_set, hcard 0, Cardinal.mk_nat]
  obtain ⟨b, hbU, hba⟩ := (hinf.sdiff (Set.finite_singleton a)).nonempty
  have hba' : b ≠ a := Set.mem_singleton_iff.not.mp hba
  have hfb : stoneCechUnit b ∈ Set.range f := hrange.symm ▸ ⟨b, rfl⟩
  obtain ⟨m, hm⟩ := hfb
  have hm0 : 0 ≠ m := by
    intro h0m
    have hEq : stoneCechUnit b = stoneCechUnit a := by
      rw [← hm, ← h0m, ha]
    exact hba' (not_stoneCechIsKappaDiscrete_stoneCechUnit.1 hEq)
  have hbm : b ∈ U m := by
    have hmem_m := hmem m
    simp only [Function.comp_apply, hm, StoneCech.ultrafilterHomeomorph_symm_stoneCechUnit,
      Ultrafilter.mem_pure] at hmem_m
    exact hmem_m
  exact Set.disjoint_left.mp (hdisj hm0) hbU hbm

/-- On `ℕ`, a countable family `X : ℕ → Ultrafilter ℕ` of free ultrafilters is `ω₀`-discrete if
and only if `X` is injective and `Set.range X` carries the discrete subspace topology. -/
theorem isKappaDiscrete_nat_iff_discreteTopology_of_isFree {X : ℕ → Ultrafilter ℕ}
    (hfree : ∀ n, (X n).IsFree) :
    IsKappaDiscrete X ↔ Function.Injective X ∧ DiscreteTopology (Set.range X) := by
  classical
  refine ⟨isKappaDiscrete_implies_discreteTopology, ?_⟩
  rintro ⟨hinj, _⟩
  have hsep : ∀ n : ℕ, ∃ V : Set ℕ, V ∈ X n ∧ ∀ m : ℕ, V ∈ X m → m = n := by
    intro n
    have hopen : IsOpen ({⟨X n, n, rfl⟩} : Set (Set.range X)) := isOpen_discrete _
    rcases isOpen_induced_iff.mp hopen with ⟨O, hOopen, hOeq⟩
    have hXO : X n ∈ O := by
      have hx : (⟨X n, n, rfl⟩ : Set.range X) ∈ ({⟨X n, n, rfl⟩} : Set (Set.range X)) := rfl
      rw [← hOeq] at hx
      exact hx
    rcases (TopologicalSpace.IsTopologicalBasis.mem_nhds_iff ultrafilterBasis_is_basis).mp
        (hOopen.mem_nhds hXO) with ⟨_, ⟨V, rfl⟩, hVXn, hVsub⟩
    refine ⟨V, hVXn, fun m hVXm ↦ ?_⟩
    have hmO : (⟨X m, m, rfl⟩ : Set.range X) ∈ Subtype.val ⁻¹' O := hVsub hVXm
    rw [hOeq, Set.mem_singleton_iff] at hmO
    exact hinj (congrArg Subtype.val hmO)
  choose V hVmem hVuniq using hsep
  let U₀ : ℕ → Set ℕ := fun n ↦ V n \ ⋃ k ∈ Finset.range n, V k
  have hU₀_lt : ∀ {m n : ℕ}, m < n → Disjoint (U₀ m) (U₀ n) := fun hmn ↦ by
    rw [Set.disjoint_left]
    intro x hxm hxn
    exact hxn.2 (Set.mem_biUnion (Finset.mem_range.mpr hmn) hxm.1)
  have hU₀_disj : Pairwise (Disjoint on U₀) := fun m n hne ↦ by
    rcases lt_trichotomy m n with hmn | rfl | hnm
    · exact hU₀_lt hmn
    · exact (hne rfl).elim
    · exact (hU₀_lt hnm).symm
  have hU₀_mem : ∀ n, U₀ n ∈ X n := fun n ↦ by
    refine Filter.sdiff_mem (hVmem n) ?_
    change (⋃ k ∈ Finset.range n, V k)ᶜ ∈ (X n : Filter ℕ)
    rw [Set.compl_iUnion₂]
    exact (Filter.biInter_mem (Finset.finite_toSet (Finset.range n))).mpr fun k hk ↦
      (X n).compl_mem_iff_notMem.mpr fun hmem ↦
        (Finset.mem_range.mp hk).ne' (hVuniq k n hmem)
  have hU₀_card : ∀ n, #(U₀ n : Set ℕ) = #ℕ := fun n ↦
    ((Ultrafilter.isUniform_iff_isFree_of_card_eq_aleph0 Cardinal.mk_nat (X n)).mpr (hfree n))
      (U₀ n) (hU₀_mem n)
  let U : ℕ → Set ℕ := fun n ↦ if n = 0 then U₀ 0 ∪ (⋃ k, U₀ k)ᶜ else U₀ n
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · intro m n hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    by_cases hm0 : m = 0 <;> by_cases hn0 : n = 0
    · exact hne (hm0.trans hn0.symm)
    · simp only [U, hm0, ↓reduceIte, hn0] at hxm hxn
      rcases hxm with hx0 | hxc
      · exact Set.disjoint_left.mp (hU₀_disj (hm0 ▸ hne)) hx0 hxn
      · exact hxc (Set.mem_iUnion.mpr ⟨n, hxn⟩)
    · simp only [U, hm0, ↓reduceIte, hn0] at hxm hxn
      rcases hxn with hx0 | hxc
      · exact Set.disjoint_left.mp (hU₀_disj (hn0 ▸ hne)) hxm hx0
      · exact hxc (Set.mem_iUnion.mpr ⟨m, hxm⟩)
    · simp only [U, hm0, ↓reduceIte, hn0] at hxm hxn
      exact Set.disjoint_left.mp (hU₀_disj hne) hxm hxn
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hx : x ∈ ⋃ k, U₀ k
    · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
      refine ⟨k, ?_⟩
      by_cases hk0 : k = 0
      · subst hk0
        simp [U, hxk]
      · simp [U, hk0, hxk]
    · refine ⟨0, ?_⟩
      simp only [U, ↓reduceIte, Set.mem_union]
      exact Or.inr hx
  · intro n
    refine le_antisymm (Cardinal.mk_set_le (U n)) ?_
    rw [← hU₀_card n]
    refine Cardinal.mk_le_mk_of_subset ?_
    by_cases hn0 : n = 0 <;> simp [U, hn0]
  · intro n
    refine Filter.mem_of_superset (hU₀_mem n) ?_
    by_cases hn0 : n = 0 <;> simp [U, hn0]

/-- Stone--Čech counterpart of `isKappaDiscrete_nat_iff_discreteTopology_of_isFree`: a countable
family `X : ℕ → StoneCech ℕ` of points in `βℕ \ ℕ` is `ω₀`-discrete if and only if `X` is
injective and `Set.range X` carries the discrete subspace topology. -/
theorem stoneCechIsKappaDiscrete_nat_iff_discreteTopology_of_isFree {X : ℕ → StoneCech ℕ}
    (hfree : ∀ n, (StoneCech.ultrafilterHomeomorph.symm (X n)).IsFree) :
    StoneCechIsKappaDiscrete X ↔ Function.Injective X ∧ DiscreteTopology (Set.range X) := by
  let e : Ultrafilter ℕ ≃ₜ StoneCech ℕ := StoneCech.ultrafilterHomeomorph
  have hcomp : e ∘ (e.symm ∘ X) = X := by
    funext n
    exact e.apply_symm_apply (X n)
  have hfree' : ∀ n, ((e.symm ∘ X) n).IsFree := hfree
  rw [show StoneCechIsKappaDiscrete X ↔ StoneCech.IsKappaDiscrete X from Iff.rfl,
    ← StoneCech.isKappaDiscrete_symm_comp_iff X,
    show Ultrafilter.IsKappaDiscrete (e.symm ∘ X) ↔ IsKappaDiscrete (e.symm ∘ X) from Iff.rfl,
    isKappaDiscrete_nat_iff_discreteTopology_of_isFree hfree']
  refine and_congr ?_ ?_
  · refine ⟨fun h i j hEq ↦ h (congrArg e.symm hEq),
      fun h i j hEq ↦ h (e.symm.injective hEq)⟩
  · have hdisc : DiscreteTopology (Set.range (e ∘ (e.symm ∘ X))) ↔
        DiscreteTopology (Set.range (e.symm ∘ X)) :=
      discreteTopology_range_comp_homeomorph e (e.symm ∘ X)
    rw [hcomp] at hdisc
    exact hdisc.symm

end KappaDiscrete

section FrolikSums

/-- The Frolík sum `∑(X, u)` of `X : α → Ultrafilter β` along `u : Ultrafilter α`
(Section 1.1, lines 103--104). -/
abbrev frolikSum {α β : Type*} (X : α → Ultrafilter β) (u : Ultrafilter α) : Ultrafilter β :=
  Ultrafilter.frolikSum X u

/-- If `X : α → Ultrafilter α` is `κ`-discrete, then `frolikSum X` induces a homeomorphism from
`Ultrafilter α` onto `closure (Set.range X)` (Section 1.1, lines 98--102). -/
noncomputable def frolikSumHomeomorphClosure {α : Type*} {X : α → Ultrafilter α}
    (hX : IsKappaDiscrete X) : Ultrafilter α ≃ₜ closure (Set.range X) :=
  hX.frolikSumHomeomorphClosure

/-- In `StoneCech α`, if `X : α → StoneCech α` is `κ`-discrete, then `StoneCech.frolikSum X` is a
closed embedding onto `closure (Set.range X)` (Section 1.1, lines 98--102). -/
theorem stoneCech_frolikSumHomeomorphClosure {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    {X : α → StoneCech α} (hX : StoneCechIsKappaDiscrete X) :
    Topology.IsClosedEmbedding (StoneCech.frolikSum X) ∧
      Set.range (StoneCech.frolikSum X) = closure (Set.range X) :=
  ⟨StoneCech.isClosedEmbedding_frolikSum_of_isKappaDiscrete hX,
    StoneCech.range_frolikSum_eq_closure X⟩

/-- Explicit homeomorphism `StoneCech α ≃ₜ closure (Set.range X)` induced by `StoneCech.frolikSum`
for any `κ`-discrete family `X : α → StoneCech α` (Section 1.1, lines 98--102). -/
noncomputable def stoneCechFrolikSumHomeomorphClosure {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : α → StoneCech α} (hX : StoneCechIsKappaDiscrete X) :
    StoneCech α ≃ₜ closure (Set.range X) :=
  (StoneCech.isClosedEmbedding_frolikSum_of_isKappaDiscrete hX).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (StoneCech.range_frolikSum_eq_closure X))

/-- Unfolding the coercion of `stoneCechFrolikSumHomeomorphClosure` to `StoneCech α`. -/
@[simp]
theorem coe_stoneCechFrolikSumHomeomorphClosure_apply {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : α → StoneCech α} (hX : StoneCechIsKappaDiscrete X)
    (u : StoneCech α) :
    (stoneCechFrolikSumHomeomorphClosure hX u : StoneCech α) = StoneCech.frolikSum X u := by
  rfl

/-- Evaluating `stoneCechFrolikSumHomeomorphClosure` at `stoneCechUnit a` returns `X a` in
`closure (Set.range X)`. -/
@[simp]
theorem stoneCechFrolikSumHomeomorphClosure_stoneCechUnit {α : Type*} [TopologicalSpace α]
    [DiscreteTopology α] {X : α → StoneCech α} (hX : StoneCechIsKappaDiscrete X) (a : α) :
    stoneCechFrolikSumHomeomorphClosure hX (stoneCechUnit a) =
      ⟨X a, subset_closure ⟨a, rfl⟩⟩ := by
  ext
  rw [coe_stoneCechFrolikSumHomeomorphClosure_apply, StoneCech.frolikSum_stoneCechUnit]

end FrolikSums

section RudinFrolikOrder

/-- The Rudin--Frolík preorder `u ≤_RF v` on `Ultrafilter α` (Section 1.1, lines 106--107). -/
abbrev RudinFrolikLe {α : Type*} (u v : Ultrafilter α) : Prop :=
  Ultrafilter.RudinFrolikLe u v

/-- The strict Rudin--Frolík order `u <_RF v` on `Ultrafilter α`. -/
abbrev RudinFrolikLt {α : Type*} (u v : Ultrafilter α) : Prop :=
  Ultrafilter.RudinFrolikLt u v

private lemma exists_mem_compl_card_eq {α : Type*} [Infinite α] (u : Ultrafilter α) :
    ∃ S : Set α, S ∈ u ∧ #S = #α ∧ #(Sᶜ : Set α) = #α := by
  classical
  have hsum : #(α ⊕ α) = #α := Cardinal.add_mk_eq_self
  obtain ⟨eSum⟩ := Cardinal.eq.mp hsum
  let A : Set α := Set.range (eSum ∘ Sum.inl)
  let B : Set α := Set.range (eSum ∘ Sum.inr)
  have hdisjAB : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hEq⟩
    exact Sum.inl_ne_inr (eSum.injective hEq.symm)
  have hunionAB : A ∪ B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true, A, B, Function.comp_apply]
    cases h : eSum.symm x with
    | inl a => exact Or.inl ⟨a, by rw [← h, eSum.apply_symm_apply]⟩
    | inr b => exact Or.inr ⟨b, by rw [← h, eSum.apply_symm_apply]⟩
  have hAcard : #A = #α := by
    simpa [A] using Cardinal.mk_range_eq_of_injective (eSum.injective.comp Sum.inl_injective)
  have hBcard : #B = #α := by
    simpa [B] using Cardinal.mk_range_eq_of_injective (eSum.injective.comp Sum.inr_injective)
  rcases Ultrafilter.union_mem_iff.mp (hunionAB ▸ Filter.univ_mem : A ∪ B ∈ u) with hAu | hBu
  · have hAc : Aᶜ = B := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx hxA ↦ Set.disjoint_left.mp hdisjAB hxA hx⟩
      rcases (Set.mem_union x A B).mp (hunionAB ▸ Set.mem_univ x) with hxA | hxB
      · exact (hx hxA).elim
      · exact hxB
    exact ⟨A, hAu, hAcard, hAc ▸ hBcard⟩
  · have hBc : Bᶜ = A := by
      ext x
      refine ⟨fun hx ↦ ?_, fun hx hxB ↦ Set.disjoint_right.mp hdisjAB hxB hx⟩
      rcases (Set.mem_union x A B).mp (hunionAB ▸ Set.mem_univ x) with hxA | hxB
      · exact hxA
      · exact (hx hxB).elim
    exact ⟨B, hBu, hBcard, hBc ▸ hAcard⟩

private lemma exists_equiv_of_rudinKeislerEquiv {α : Type*} [Infinite α]
    {u v : Ultrafilter α} (h : u.RudinKeislerEquiv v) :
    ∃ e : α ≃ α, Ultrafilter.map e v = u := by
  classical
  rcases Ultrafilter.rudinKeislerEquiv_iff.mp h with ⟨f, Y, hYv, hinj, hmap⟩
  obtain ⟨M, hMu, -, hMc⟩ := exists_mem_compl_card_eq u
  obtain ⟨N, hNv, -, hNc⟩ := exists_mem_compl_card_eq v
  let Y₁ : Set α := Y ∩ N ∩ f ⁻¹' M
  have hfM : f ⁻¹' M ∈ v := Ultrafilter.mem_map.mp (hmap ▸ hMu)
  have hY₁v : Y₁ ∈ v := Filter.inter_mem (Filter.inter_mem hYv hNv) hfM
  have hinj₁ : Set.InjOn f Y₁ :=
    hinj.mono (Set.inter_subset_left.trans Set.inter_subset_left)
  let S₁ : Set α := f '' Y₁
  have hY₁c : #(Y₁ᶜ : Set α) = #α := by
    refine le_antisymm (Cardinal.mk_set_le Y₁ᶜ) ?_
    rw [← hNc]
    exact Cardinal.mk_le_mk_of_subset
      (Set.compl_subset_compl.mpr (Set.inter_subset_left.trans Set.inter_subset_right))
  have hS₁c : #(S₁ᶜ : Set α) = #α := by
    refine le_antisymm (Cardinal.mk_set_le S₁ᶜ) ?_
    rw [← hMc]
    refine Cardinal.mk_le_mk_of_subset (Set.compl_subset_compl.mpr ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2
  let e₀ : Y₁ ≃ S₁ := hinj₁.bijOn_image.equiv
  obtain ⟨e₁⟩ := Cardinal.eq.mp (hY₁c.trans hS₁c.symm)
  let epair := (Equiv.Set.compl e₀).symm e₁
  refine ⟨epair.1, ?_⟩
  rw [← hmap]
  apply Ultrafilter.coe_injective
  simp only [Ultrafilter.coe_map]
  refine Filter.map_congr ?_
  filter_upwards [hY₁v] with y hy
  exact epair.2 ⟨y, hy⟩

private lemma not_rudinFrolikLe_of_finite_nontrivial {α : Type*} [Finite α] [Nontrivial α]
    (u v : Ultrafilter α) : ¬ u.RudinFrolikLe v := by
  rintro ⟨X, ⟨U, hdisj, -, hcard, -⟩, -⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hle : #(U a ∪ U b : Set α) ≤ #α := Cardinal.mk_set_le _
  rw [Cardinal.mk_union_of_disjoint (hdisj hab), hcard a, hcard b] at hle
  have hfin : Fintype α := Fintype.ofFinite α
  simp only [Cardinal.mk_fintype] at hle
  norm_cast at hle
  have h2 : 2 ≤ Fintype.card α := Fintype.one_lt_card_iff.mpr ⟨a, b, hab⟩
  omega

private lemma subsingleton_ultrafilter_of_subsingleton {α : Type*} [Subsingleton α] :
    Subsingleton (Ultrafilter α) := by
  refine ⟨fun u v ↦ ?_⟩
  ext s
  rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
  · simp
  · have huniv : s = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y x]
      exact hx
    rw [huniv]
    exact ⟨fun _ ↦ Filter.univ_mem, fun _ ↦ Filter.univ_mem⟩

private lemma rudinFrolikLe_of_rudinKeislerEquiv_left {α : Type*} [Infinite α]
    {u₁ u₂ v : Ultrafilter α} (hu : u₁.RudinKeislerEquiv u₂) (h : u₁.RudinFrolikLe v) :
    u₂.RudinFrolikLe v := by
  obtain ⟨e, he⟩ := exists_equiv_of_rudinKeislerEquiv hu.symm
  rcases h with ⟨X, ⟨U, hdisj, hcov, hcard, hmem⟩, rfl⟩
  refine ⟨X ∘ e.symm, ⟨U ∘ e.symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact hdisj (fun hEq ↦ hij (e.symm.injective hEq))
  · ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Function.comp_apply]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ x)
    exact ⟨e i, by simpa using hi⟩
  · intro i
    exact hcard (e.symm i)
  · intro i
    exact hmem (e.symm i)
  · rw [← he]
    ext s
    simp only [Ultrafilter.mem_frolikSum_iff, Function.comp_apply, Ultrafilter.mem_map]
    simp only [Set.preimage_ofPred_eq, Equiv.symm_apply_apply]

private lemma rudinFrolikLe_of_rudinKeislerEquiv_right {α : Type*} [Infinite α]
    {u v₁ v₂ : Ultrafilter α} (hv : v₁.RudinKeislerEquiv v₂) (h : u.RudinFrolikLe v₁) :
    u.RudinFrolikLe v₂ := by
  obtain ⟨e, he⟩ := exists_equiv_of_rudinKeislerEquiv hv.symm
  rcases h with ⟨X, ⟨U, hdisj, hcov, hcard, hmem⟩, rfl⟩
  refine ⟨fun i ↦ Ultrafilter.map e (X i), ⟨fun i ↦ e '' U i, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact Set.disjoint_image_of_injective e.injective (hdisj hij)
  · rw [← Set.image_iUnion, hcov, Set.image_univ_of_surjective e.surjective]
  · intro i
    rw [Cardinal.mk_image_eq e.injective, hcard i]
  · intro i
    rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset (hmem i) (Set.subset_preimage_image e (U i))
  · rw [← he]
    ext s
    rfl

/-- Left invariance of `Ultrafilter.RudinFrolikLe` under Rudin--Keisler equivalence, valid for
every type `α` (finite or arbitrary infinite, including singular cardinals). -/
theorem rudinKeislerEquiv_rudinFrolikLe_congr_left {α : Type*} {u₁ u₂ v : Ultrafilter α}
    (hu : u₁.RudinKeislerEquiv u₂) :
    u₁.RudinFrolikLe v ↔ u₂.RudinFrolikLe v := by
  rcases finite_or_infinite α with hfin | hinf
  · rcases subsingleton_or_nontrivial α with hsub | hnt
    · have := subsingleton_ultrafilter_of_subsingleton (α := α)
      rw [Subsingleton.elim u₁ u₂]
    · exact ⟨fun h ↦ (not_rudinFrolikLe_of_finite_nontrivial u₁ v h).elim,
        fun h ↦ (not_rudinFrolikLe_of_finite_nontrivial u₂ v h).elim⟩
  · exact ⟨rudinFrolikLe_of_rudinKeislerEquiv_left hu,
      rudinFrolikLe_of_rudinKeislerEquiv_left hu.symm⟩

/-- Right invariance of `Ultrafilter.RudinFrolikLe` under Rudin--Keisler equivalence, valid for
every type `α` (finite or arbitrary infinite, including singular cardinals). -/
theorem rudinKeislerEquiv_rudinFrolikLe_congr_right {α : Type*} {u v₁ v₂ : Ultrafilter α}
    (hv : v₁.RudinKeislerEquiv v₂) :
    u.RudinFrolikLe v₁ ↔ u.RudinFrolikLe v₂ := by
  rcases finite_or_infinite α with hfin | hinf
  · rcases subsingleton_or_nontrivial α with hsub | hnt
    · have := subsingleton_ultrafilter_of_subsingleton (α := α)
      rw [Subsingleton.elim v₁ v₂]
    · exact ⟨fun h ↦ (not_rudinFrolikLe_of_finite_nontrivial u v₁ h).elim,
        fun h ↦ (not_rudinFrolikLe_of_finite_nontrivial u v₂ h).elim⟩
  · exact ⟨rudinFrolikLe_of_rudinKeislerEquiv_right hv,
      rudinFrolikLe_of_rudinKeislerEquiv_right hv.symm⟩

/-- Setoid on `Ultrafilter α` given by Rudin--Keisler equivalence (`Ultrafilter.RudinKeislerEquiv`).
-/
@[expose] def rudinKeislerSetoid (α : Type*) : Setoid (Ultrafilter α) where
  r := Ultrafilter.RudinKeislerEquiv
  iseqv := ⟨Ultrafilter.rudinKeislerEquiv_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The induced partial order of the Rudin--Frolík order on the quotient
`Quotient (rudinKeislerSetoid α)` of Rudin--Keisler types on any infinite type `α`
(Section 1.1, lines 108--110). -/
@[instance_reducible] def rudinFrolikPartialOrderOnTypes (α : Type*) [Infinite α] :
    PartialOrder (Quotient (rudinKeislerSetoid α)) where
  le := Quotient.lift₂ Ultrafilter.RudinFrolikLe fun _ _ _ _ hu hv ↦
    propext ((rudinKeislerEquiv_rudinFrolikLe_congr_left hu).trans
      (rudinKeislerEquiv_rudinFrolikLe_congr_right hv))
  le_refl := Quotient.ind Ultrafilter.rudinFrolikLe_refl
  le_trans := Quotient.ind fun _ ↦ Quotient.ind fun _ ↦ Quotient.ind fun _ huv hvw ↦
    huv.trans hvw
  le_antisymm := Quotient.ind fun _ ↦ Quotient.ind fun _ huv hvu ↦
    Quotient.sound (huv.rudinKeislerEquiv hvu)

/-- Characterization of `(rudinFrolikPartialOrderOnTypes α).le` on quotient representatives. -/
theorem rudinFrolikPartialOrderOnTypes_le_iff {α : Type*} [Infinite α] (u v : Ultrafilter α) :
    (rudinFrolikPartialOrderOnTypes α).le
        (Quotient.mk (rudinKeislerSetoid α) u) (Quotient.mk (rudinKeislerSetoid α) v) ↔
      u.RudinFrolikLe v := by
  exact Iff.rfl

/-- Characterization of `(rudinFrolikPartialOrderOnTypes α).lt` on quotient representatives. -/
theorem rudinFrolikPartialOrderOnTypes_lt_iff {α : Type*} [Infinite α] (u v : Ultrafilter α) :
    (rudinFrolikPartialOrderOnTypes α).lt
        (Quotient.mk (rudinKeislerSetoid α) u) (Quotient.mk (rudinKeislerSetoid α) v) ↔
      u.RudinFrolikLt v := by
  exact Iff.rfl

/-- On any infinite type `K`, `Ultrafilter.RudinFrolikLe` is reflexive, transitive, and
antisymmetric up to `Ultrafilter.RudinKeislerEquiv` (so `≤_RF` induces a partial order on
Rudin--Keisler types of ultrafilters on `K`). -/
theorem rudinFrolikLe_partialOrder_on_types (K : Type u) [Infinite K] :
    (∀ u : Ultrafilter K, u.RudinFrolikLe u) ∧
      (∀ u v w : Ultrafilter K,
        u.RudinFrolikLe v → v.RudinFrolikLe w → u.RudinFrolikLe w) ∧
      (∀ u v : Ultrafilter K,
        u.RudinFrolikLe v → v.RudinFrolikLe u → u.RudinKeislerEquiv v) :=
  ⟨Ultrafilter.rudinFrolikLe_refl,
    fun _ _ _ huv hvw ↦ huv.trans hvw,
    fun _ _ huv hvu ↦ huv.rudinKeislerEquiv hvu⟩

/-- Stone--Čech counterpart of `rudinFrolikLe_partialOrder_on_types`: on `StoneCech K` for any
infinite discrete space `K`, `StoneCech.RudinFrolikLe` is reflexive, transitive, and antisymmetric
up to Rudin--Keisler equivalence of the underlying ultrafilters (Section 1.1, lines 108--110). -/
theorem rudinFrolikLe_stoneCech_partialOrder (K : Type u) [Infinite K]
    [TopologicalSpace K] [DiscreteTopology K] :
    (∀ u : StoneCech K, u.RudinFrolikLe u) ∧
      (∀ u v w : StoneCech K,
        u.RudinFrolikLe v → v.RudinFrolikLe w → u.RudinFrolikLe w) ∧
      (∀ u v : StoneCech K,
        u.RudinFrolikLe v → v.RudinFrolikLe u →
          (StoneCech.ultrafilterHomeomorph.symm u).RudinKeislerEquiv
            (StoneCech.ultrafilterHomeomorph.symm v)) :=
  ⟨StoneCech.rudinFrolikLe_refl,
    fun _ _ _ huv hvw ↦ huv.trans hvw,
    fun _ _ huv hvu ↦
      ((StoneCech.rudinFrolikLe_ultrafilterHomeomorph_iff _ _).mp
          (by simpa using huv)).rudinKeislerEquiv
        ((StoneCech.rudinFrolikLe_ultrafilterHomeomorph_iff _ _).mp
          (by simpa using hvu))⟩

end RudinFrolikOrder

end Papers.arxiv_2303_14252
