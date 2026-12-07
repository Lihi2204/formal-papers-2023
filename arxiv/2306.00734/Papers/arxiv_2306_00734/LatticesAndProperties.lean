module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron J. Gutknecht, Abdullah Makkeh,
   Michael Wibral, "From Babel to Boole: The Logical Organization of Information
   Decompositions", arXiv:2306.00734 (v2), https://arxiv.org/abs/2306.00734v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00734.Parthood
public import Papers.arxiv_2306_00734.Synergy
public import Papers.arxiv_2306_00734.LogicalScheme
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base-Concept Domains, Boundary Conditions, and Inclusion-Exclusion

Formalization of Section 5 (`sec:babel_to_boole:lattices_axioms`, lines 373–453, Equations 40–50
and unnumbered inclusion-exclusion align at lines 443–448) of Gutknecht, Makkeh, and Wibral
(`arXiv:2306.00734v2`) under standard Lean axioms:

1. **Redundancy partner `I̲_∩`** (Eqs. 40–41): `underlineRedundancyDomainEquiv`, upwards Möbius
   inversion on `(𝒮, ⪰')`, symmetry, subset invariance, and boundary `I̲_∩([n]\{iⱼ}) = I(s : T)`.
2. **Weak synergy partner `Ī_ws = I_res`** (Eqs. 42–43): `overlineSynergyDomainEquiv`, upwards
   Möbius inversion on `(𝒜, ⪰)`, symmetry, superset invariance, and `Ī_ws({iⱼ}) = I(s : T | sᶜ)`.
3. **Union information `I_∪` and `Ī_∪`** (Eqs. 44–46): complementarity, symmetry, invariance,
   `I_∪({a}) = I(a : T)`, `OverlineRedundancyAntichain ι`, and `Ī_∪({iⱼ}) = I(sᶜ : T)`.
4. **Vulnerable information `I_vul` and `I̲_vul`** (Eqs. 47–50): complementarity, symmetry,
   invariance, `I_vul({a}) = I(aᶜ : T | a)`, `UnderlineSynergyAntichain ι`, and
   `I̲_vul([n]\{iⱼ}) = I(sᶜ : T | s)`.
5. **Inclusion-exclusion** (lines 443–448): `∑_{i=1}^k (-1)^{i+1} C(k,i) = 1` and
   `I_∪(C : T) = ∑_{∅ ≠ J ⊆ C} (-1)^{|J|+1} I_∩(J : T)`.

## Formalization Notes

- `main.tex` L403 writes `{{1},{2}}` instead of `singletonsAntichain ι`
  (`singletonsAntichain_fin2_eq`, `singletonsAntichain_fin3_not_mem_image_overline`).
- `main.tex` Eq. 46 (L404–405) omits the complement on the RHS; the exact identity is
  `I(sᶜ : T)` (`measureOfCondition_unnecSupersetTrue_singletons`, disproved without complement in
  `not_measureOfCondition_unnecSupersetTrue_singletons_eq_self_fin2`).
- `main.tex` Eq. 49 (L425–426) writes `{{1},...,{n}}` instead of `complementSingletonsUniv ι`
  (`complementSingletonsUniv_fin2_eq`, `singletonsAntichain_fin3_mem_image_underline`).
-/

namespace Papers.arxiv_2306_00734

open Finset

public section

/-! ### Special Antichains and Domain Equivalences -/

section DomainEquivs

/-- The antichain `{{i} | i : ι}` of all singleton subsets of `ι`. -/
def singletonsAntichain (ι : Type*) : Order.Antichain (Finset ι) where
  carrier := { a : Finset ι | ∃ i : ι, a = {i} }
  isAntichain' := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hsub
    exact hne ((Finset.singleton_subset_singleton.mp hsub) ▸ rfl)

/-- Membership criterion for `singletonsAntichain ι`. -/
@[simp] lemma mem_singletonsAntichain_iff {ι : Type*} {a : Finset ι} :
    a ∈ singletonsAntichain ι ↔ ∃ i : ι, a = {i} := Iff.rfl

/-- For `ι = Fin 2`, `singletonsAntichain (Fin 2)` equals `twoSingletonsFin2 = {{0}, {1}}`. -/
theorem singletonsAntichain_fin2_eq :
    singletonsAntichain (Fin 2) = twoSingletonsFin2 := by
  ext a
  change (∃ i : Fin 2, a = {i}) ↔ a ∈ ({({0} : Finset (Fin 2)), {1}} : Set (Finset (Fin 2)))
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ match i with | 0 => Or.inl hi | 1 => Or.inr hi,
    fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩)⟩

/-- `overlineAntichain {∅} = {{i} | i : ι}` for any index type `ι`. -/
@[simp] theorem overlineAntichain_singleton_empty (ι : Type*) :
    overlineAntichain (Order.Antichain.singleton (∅ : Finset ι)) = singletonsAntichain ι := by
  ext b
  rw [mem_overlineAntichain_iff, Minimal, mem_singletonsAntichain_iff]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left, Finset.subset_empty]
  refine ⟨fun ⟨hb0, hmin⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hb0
    exact ⟨i, Finset.Subset.antisymm (hmin (Finset.singleton_ne_empty i)
      (Finset.singleton_subset_iff.mpr hi)) (Finset.singleton_subset_iff.mpr hi)⟩
  · subst hi
    refine ⟨Finset.singleton_ne_empty i, fun y hy0 hyi ↦ ?_⟩
    rcases Finset.subset_singleton_iff.mp hyi with rfl | rfl
    · exact False.elim (hy0 rfl)
    · exact Finset.Subset.refl {i}

/-- `underlineAntichain {{i} | i : ι} = {∅}` for any index type `ι`. -/
@[simp] theorem underlineAntichain_singletons (ι : Type*) :
    underlineAntichain (singletonsAntichain ι) = Order.Antichain.singleton ∅ := by
  rw [← overlineAntichain_singleton_empty, underline_overlineAntichain]

/-- The antichain `{{i} | i ∈ s}` of singletons drawn from `s : Finset ι`. -/
def singletonsAntichainOfSet {ι : Type*} (s : Finset ι) : Order.Antichain (Finset ι) where
  carrier := { a : Finset ι | ∃ i ∈ s, a = {i} }
  isAntichain' := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne hsub
    exact hne ((Finset.singleton_subset_singleton.mp hsub) ▸ rfl)

/-- Membership criterion for `singletonsAntichainOfSet s`. -/
@[simp] lemma mem_singletonsAntichainOfSet_iff {ι : Type*} {s : Finset ι} {a : Finset ι} :
    a ∈ singletonsAntichainOfSet s ↔ ∃ i ∈ s, a = {i} := Iff.rfl

/-- `singletonsAntichainOfSet Finset.univ` coincides with `singletonsAntichain ι`. -/
@[simp] lemma singletonsAntichainOfSet_univ (ι : Type*) [Fintype ι] :
    singletonsAntichainOfSet (Finset.univ : Finset ι) = singletonsAntichain ι := by ext a; simp

/-- The antichain `{ Finset.univ \ {i} | i ∈ s }` of complements of singletons in `s`. -/
def complementSingletonsAntichain {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) :
    Order.Antichain (Finset ι) where
  carrier := { a : Finset ι | ∃ i ∈ s, a = Finset.univ \ {i} }
  isAntichain' := by
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩ hne hsub
    have hj : j ∉ Finset.univ \ {i} := fun hj' ↦ by have hj'' := hsub hj'; simp at hj''
    have hij : j = i := by
      by_contra hji; exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, by simp [hji]⟩)
    exact hne (hij ▸ rfl)

/-- Membership criterion for `complementSingletonsAntichain s`. -/
@[simp] lemma mem_complementSingletonsAntichain_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset ι} {a : Finset ι} :
    a ∈ complementSingletonsAntichain s ↔ ∃ i ∈ s, a = Finset.univ \ {i} := Iff.rfl

/-- `complementSingletonsAntichain Finset.univ` is the domain boundary `{[n] \ {i} | i : ι}`. -/
abbrev complementSingletonsUniv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Order.Antichain (Finset ι) :=
  complementSingletonsAntichain (Finset.univ : Finset ι)

/-- `underlineAntichain {Finset.univ} = {[n] \ {i} | i : ι}`. -/
@[simp] theorem underlineAntichain_singleton_univ (ι : Type*) [Fintype ι] [DecidableEq ι] :
    underlineAntichain (Order.Antichain.singleton (Finset.univ : Finset ι)) =
      complementSingletonsUniv ι := by
  ext b
  rw [mem_underlineAntichain_iff, Maximal, mem_complementSingletonsAntichain_iff]
  simp only [Order.Antichain.mem_singleton_iff, exists_eq_left, Finset.univ_subset_iff,
    Finset.mem_univ, true_and]
  refine ⟨fun ⟨hbu, hmax⟩ ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Finset.sdiff_nonempty.mpr fun huniv ↦
      hbu (Finset.eq_univ_iff_forall.mpr fun x ↦ huniv (Finset.mem_univ x))
    rw [Finset.mem_sdiff] at hi
    have hb_sub : b ⊆ Finset.univ \ {i} := fun x hxb ↦
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr fun hxi ↦
        hi.2 (hxi ▸ hxb)⟩
    have hcomp_ne : Finset.univ \ {i} ≠ Finset.univ := fun huniv ↦ by
      have hi' : i ∈ Finset.univ \ {i} := by rw [huniv]; exact Finset.mem_univ i
      simp at hi'
    exact ⟨i, Finset.Subset.antisymm hb_sub (hmax hcomp_ne hb_sub)⟩
  · subst hi
    refine ⟨fun huniv ↦ by
        have hi' : i ∈ Finset.univ \ {i} := by rw [huniv]; exact Finset.mem_univ i
        simp at hi',
      fun y hyu hsub x hxy ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        Finset.notMem_singleton.mpr fun hxi ↦ hyu (Finset.eq_univ_iff_forall.mpr fun z ↦ ?_)⟩⟩
    by_cases hzx : z = x
    · exact hzx ▸ hxy
    · exact hsub (Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ z, Finset.notMem_singleton.mpr (hxi ▸ hzx)⟩)

/-- `overlineAntichain {[n] \ {i} | i : ι} = {Finset.univ}`. -/
@[simp] theorem overlineAntichain_complementSingletonsUniv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    overlineAntichain (complementSingletonsUniv ι) =
      Order.Antichain.singleton (Finset.univ : Finset ι) := by
  rw [← underlineAntichain_singleton_univ, overline_underlineAntichain]

private lemma eq_underline_of_overline_eq {ι : Type*}
    {α β : Order.Antichain (Finset ι)} (h : overlineAntichain α = β) :
    α = underlineAntichain β := by
  simpa [underline_overlineAntichain] using congrArg underlineAntichain h

private lemma eq_overline_of_underline_eq {ι : Type*} [Finite ι]
    {α β : Order.Antichain (Finset ι)} (h : underlineAntichain α = β) :
    α = overlineAntichain β := by
  simpa [overline_underlineAntichain] using congrArg overlineAntichain h

/-- Domain bijection `𝒜 ≃ 𝒮` via `underlineAntichain` / `overlineAntichain` (Section 5, L376). -/
def underlineRedundancyDomainEquiv (ι : Type*) [Fintype ι] :
    RedundancyAntichain ι ≃ SynergyAntichain ι where
  toFun α := ⟨underlineAntichain α.toAntichain,
    fun h ↦ α.ne_singleton_empty (by simpa using eq_overline_of_underline_eq h),
    fun h ↦ α.ne_bot (by simpa using eq_overline_of_underline_eq h)⟩
  invFun β := ⟨overlineAntichain β.toAntichain,
    fun h ↦ β.ne_singleton_univ (by simpa using eq_underline_of_overline_eq h),
    fun h ↦ β.ne_bot (by simpa using eq_underline_of_overline_eq h)⟩
  left_inv α := RedundancyAntichain.ext (overline_underlineAntichain α.toAntichain)
  right_inv β := SynergyAntichain.ext (underline_overlineAntichain β.toAntichain)

/-- Evaluation of `underlineRedundancyDomainEquiv` at `α`. -/
@[simp] lemma underlineRedundancyDomainEquiv_apply {ι : Type*} [Fintype ι]
    (α : RedundancyAntichain ι) :
    (underlineRedundancyDomainEquiv ι α).toAntichain = underlineAntichain α.toAntichain := by rfl

/-- Evaluation of `(underlineRedundancyDomainEquiv ι).symm` at `β`. -/
@[simp] lemma underlineRedundancyDomainEquiv_symm_apply {ι : Type*} [Fintype ι]
    (β : SynergyAntichain ι) :
    ((underlineRedundancyDomainEquiv ι).symm β).toAntichain =
      overlineAntichain β.toAntichain := by rfl

/-- Domain bijection `𝒮 ≃ 𝒜` via `overlineAntichain` / `underlineAntichain` (Section 5, L386). -/
def overlineSynergyDomainEquiv (ι : Type*) [Fintype ι] :
    SynergyAntichain ι ≃ RedundancyAntichain ι := (underlineRedundancyDomainEquiv ι).symm

/-- Evaluation of `overlineSynergyDomainEquiv` at `β`. -/
@[simp] lemma overlineSynergyDomainEquiv_apply {ι : Type*} [Fintype ι] (β : SynergyAntichain ι) :
    (overlineSynergyDomainEquiv ι β).toAntichain = overlineAntichain β.toAntichain := by rfl

/-- Evaluation of `(overlineSynergyDomainEquiv ι).symm` at `α`. -/
@[simp] lemma overlineSynergyDomainEquiv_symm_apply {ι : Type*} [Fintype ι]
    (α : RedundancyAntichain ι) :
    ((overlineSynergyDomainEquiv ι).symm α).toAntichain =
      underlineAntichain α.toAntichain := by rfl

/-- The domain `𝒜̄ = 𝔸 \ {{∅}, {{i} | i : ι}}` of `Ī_∪` (Section 5, line 403). -/
@[ext] structure OverlineRedundancyAntichain (ι : Type*) where
  /-- Underlying antichain in `(Finset ι, ⊆)`. -/
  toAntichain : Order.Antichain (Finset ι)
  /-- Excludes the singleton empty antichain `{∅}`. -/
  ne_singleton_empty : toAntichain ≠ Order.Antichain.singleton ∅
  /-- Excludes the antichain of all singletons `{{i} | i : ι}`. -/
  ne_singletons : toAntichain ≠ singletonsAntichain ι

/-- Domain bijection `𝒜 ≃ 𝒜̄` via `overlineAntichain` / `underlineAntichain` (Section 5, L403). -/
def overlineRedundancyDomainEquiv (ι : Type*) [Fintype ι] :
    RedundancyAntichain ι ≃ OverlineRedundancyAntichain ι where
  toFun α := ⟨overlineAntichain α.toAntichain,
    fun h ↦ α.ne_bot (by simpa using eq_underline_of_overline_eq h),
    fun h ↦ α.ne_singleton_empty (by simpa using eq_underline_of_overline_eq h)⟩
  invFun β := ⟨underlineAntichain β.toAntichain,
    fun h ↦ β.ne_singleton_empty (by simpa using eq_overline_of_underline_eq h),
    fun h ↦ β.ne_singletons (by simpa using eq_overline_of_underline_eq h)⟩
  left_inv α := RedundancyAntichain.ext (underline_overlineAntichain α.toAntichain)
  right_inv β := OverlineRedundancyAntichain.ext (overline_underlineAntichain β.toAntichain)

/-- Evaluation of `overlineRedundancyDomainEquiv` at `α`. -/
@[simp] lemma overlineRedundancyDomainEquiv_apply {ι : Type*} [Fintype ι]
    (α : RedundancyAntichain ι) :
    (overlineRedundancyDomainEquiv ι α).toAntichain = overlineAntichain α.toAntichain := by rfl

/-- Evaluation of `(overlineRedundancyDomainEquiv ι).symm` at `β`. -/
@[simp] lemma overlineRedundancyDomainEquiv_symm_apply {ι : Type*} [Fintype ι]
    (β : OverlineRedundancyAntichain ι) :
    ((overlineRedundancyDomainEquiv ι).symm β).toAntichain =
      underlineAntichain β.toAntichain := by rfl

/-- The domain `𝒮̲ = 𝔸 \ {{[n] \ {i} | i : ι}, {[n]}}` of `I̲_vul` (Section 5, Eq. 49 / L426). -/
@[ext] structure UnderlineSynergyAntichain (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Underlying antichain in `(Finset ι, ⊆)`. -/
  toAntichain : Order.Antichain (Finset ι)
  /-- Excludes the co-singleton antichain `{[n] \ {i} | i : ι}`. -/
  ne_complement_singletons : toAntichain ≠ complementSingletonsUniv ι
  /-- Excludes the singleton universal antichain `{[n]}`. -/
  ne_singleton_univ : toAntichain ≠ Order.Antichain.singleton Finset.univ

/-- Domain bijection `𝒮 ≃ 𝒮̲` via `underlineAntichain` / `overlineAntichain` (Eq. 49 / L426). -/
def underlineSynergyDomainEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SynergyAntichain ι ≃ UnderlineSynergyAntichain ι where
  toFun α := ⟨underlineAntichain α.toAntichain,
    fun h ↦ α.ne_singleton_univ (by simpa using eq_overline_of_underline_eq h),
    fun h ↦ α.ne_bot (by simpa using eq_overline_of_underline_eq h)⟩
  invFun β := ⟨overlineAntichain β.toAntichain,
    fun h ↦ β.ne_singleton_univ (by simpa using eq_underline_of_overline_eq h),
    fun h ↦ β.ne_complement_singletons (by simpa using eq_underline_of_overline_eq h)⟩
  left_inv α := SynergyAntichain.ext (overline_underlineAntichain α.toAntichain)
  right_inv β := UnderlineSynergyAntichain.ext (underline_overlineAntichain β.toAntichain)

/-- Evaluation of `underlineSynergyDomainEquiv` at `α`. -/
@[simp] lemma underlineSynergyDomainEquiv_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : SynergyAntichain ι) :
    (underlineSynergyDomainEquiv ι α).toAntichain = underlineAntichain α.toAntichain := by rfl

/-- Evaluation of `(underlineSynergyDomainEquiv ι).symm` at `β`. -/
@[simp] lemma underlineSynergyDomainEquiv_symm_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : UnderlineSynergyAntichain ι) :
    ((underlineSynergyDomainEquiv ι).symm β).toAntichain =
      overlineAntichain β.toAntichain := by rfl

/-- Exact subtype characterization of `OverlineRedundancyAntichain ι` (`𝒜̄`, Section 5 L403). -/
def overlineRedundancySubtypeEquiv (ι : Type*) [Fintype ι] :
    RedundancyAntichain ι ≃ { α : Order.Antichain (Finset ι) //
      α ≠ Order.Antichain.singleton ∅ ∧ α ≠ singletonsAntichain ι } where
  toFun α := ⟨(overlineRedundancyDomainEquiv ι α).toAntichain,
    (overlineRedundancyDomainEquiv ι α).ne_singleton_empty,
    (overlineRedundancyDomainEquiv ι α).ne_singletons⟩
  invFun β := (overlineRedundancyDomainEquiv ι).symm ⟨β.1, β.2.1, β.2.2⟩
  left_inv α := (overlineRedundancyDomainEquiv ι).left_inv α
  right_inv β := Subtype.ext <| congrArg OverlineRedundancyAntichain.toAntichain
    ((overlineRedundancyDomainEquiv ι).right_inv ⟨β.1, β.2.1, β.2.2⟩)

/-- Exact subtype characterization of `UnderlineSynergyAntichain ι` (`𝒮̲`, Eq. 49 / L426). -/
def underlineSynergySubtypeEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    SynergyAntichain ι ≃ { α : Order.Antichain (Finset ι) //
      α ≠ complementSingletonsUniv ι ∧ α ≠ Order.Antichain.singleton Finset.univ } where
  toFun α := ⟨(underlineSynergyDomainEquiv ι α).toAntichain,
    (underlineSynergyDomainEquiv ι α).ne_complement_singletons,
    (underlineSynergyDomainEquiv ι α).ne_singleton_univ⟩
  invFun β := (underlineSynergyDomainEquiv ι).symm ⟨β.1, β.2.1, β.2.2⟩
  left_inv α := (underlineSynergyDomainEquiv ι).left_inv α
  right_inv β := Subtype.ext <| congrArg UnderlineSynergyAntichain.toAntichain
    ((underlineSynergyDomainEquiv ι).right_inv ⟨β.1, β.2.1, β.2.2⟩)

/-- For `n = 3`, `{{0}, {1}, {2}}` is not in the image of `𝒜` under `overlineAntichain`
and differs from `{{0}, {1}}`, documenting the `main.tex` line 403 erratum. -/
theorem singletonsAntichain_fin3_not_mem_image_overline :
    (¬ ∃ α : RedundancyAntichain (Fin 3),
      overlineAntichain α.toAntichain = singletonsAntichain (Fin 3)) ∧
    singletonsAntichain (Fin 3) ≠
      ⟨{({0} : Finset (Fin 3)), {1}}, by
        rintro x (rfl | rfl) y (rfl | rfl) hne hsub <;> simp at hne hsub⟩ := by
  refine ⟨fun ⟨α, hα⟩ ↦ α.ne_singleton_empty (by simpa using eq_underline_of_overline_eq hα),
    fun h ↦ ?_⟩
  have hm : ({2} : Finset (Fin 3)) ∈ singletonsAntichain (Fin 3) := ⟨2, rfl⟩
  rw [h] at hm
  change ({2} : Finset (Fin 3)) ∈ ({({0} : Finset (Fin 3)), {1}} : Set (Finset (Fin 3))) at hm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm; revert hm; decide

/-- For `n = 2`, the co-singleton antichain `complementSingletonsUniv (Fin 2)` agrees with
`singletonsAntichain (Fin 2) = {{0}, {1}}` (`main.tex` Equation 49 / line 426). -/
theorem complementSingletonsUniv_fin2_eq :
    complementSingletonsUniv (Fin 2) = singletonsAntichain (Fin 2) := by
  ext a
  simp only [complementSingletonsUniv, mem_complementSingletonsAntichain_iff,
    mem_singletonsAntichain_iff, mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ match i with | 0 => ⟨1, by rw [hi]; decide⟩ | 1 => ⟨0, by rw [hi]; decide⟩,
    fun ⟨i, hi⟩ ↦ match i with | 0 => ⟨1, by rw [hi]; decide⟩ | 1 => ⟨0, by rw [hi]; decide⟩⟩

private def pairsAntichainFin3 : Order.Antichain (Finset (Fin 3)) :=
  ⟨{({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}}, by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hne hsub <;> revert hne hsub <;> decide⟩

/-- For `n = 3`, `{{0}, {1}, {2}}` lies in the image of `𝒮` under `underlineAntichain` (and
differs from `complementSingletonsUniv (Fin 3)`), documenting the Equation 49 / line 426
erratum. -/
theorem singletonsAntichain_fin3_mem_image_underline :
    ∃ α : SynergyAntichain (Fin 3),
      underlineAntichain α.toAntichain = singletonsAntichain (Fin 3) ∧
      complementSingletonsUniv (Fin 3) ≠ singletonsAntichain (Fin 3) := by
  let α : SynergyAntichain (Fin 3) := ⟨pairsAntichainFin3,
    fun h ↦ (h ▸ (Or.inl rfl : ({0, 1} : Finset (Fin 3)) ∈ pairsAntichainFin3) :
      ({0, 1} : Finset (Fin 3)) ∈ (⊥ : Order.Antichain (Finset (Fin 3)))),
    fun h ↦ by
      have hm : ({0, 1} : Finset (Fin 3)) ∈
          Order.Antichain.singleton (Finset.univ : Finset (Fin 3)) :=
        h ▸ (Or.inl rfl : ({0, 1} : Finset (Fin 3)) ∈ pairsAntichainFin3)
      rw [Order.Antichain.mem_singleton_iff] at hm; revert hm; decide⟩
  refine ⟨α, ?_, fun h ↦ ?_⟩
  · ext b; rw [mem_underlineAntichain_iff, Maximal, mem_singletonsAntichain_iff]
    change (¬ ∃ a ∈ ({({0, 1} : Finset (Fin 3)), {0, 2}, {1, 2}} : Set (Finset (Fin 3))),
      a ⊆ b) ∧ (∀ ⦃y : Finset (Fin 3)⦄, (¬ ∃ a ∈ ({({0, 1} : Finset (Fin 3)), {0, 2},
      {1, 2}} : Set (Finset (Fin 3))), a ⊆ y) → b ⊆ y → y ⊆ b) ↔ ∃ i : Fin 3, b = {i}
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
    revert b; decide
  · have hm : ({0, 1} : Finset (Fin 3)) ∈ singletonsAntichain (Fin 3) :=
      h ▸ (mem_complementSingletonsAntichain_iff.mpr ⟨2, mem_univ 2, by decide⟩)
    rcases hm with ⟨i, hi⟩; revert i hi; decide

end DomainEquivs

/-! ### Upwards Möbius Inversion and Boundary Conditions for `I̲_∩` and `Ī_ws` (Eqs. 40–43) -/

section PartnerMoebiusAndBoundaries

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma sum_atoms_eq_mi_univ {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) : I_mi Finset.univ = ∑ f : ParthoodDist ι, atom f := by
  rw [h Finset.univ]; congr 1; ext f; simp

/-- Under PID consistency and the mutual-information chain rule
`I(a : T) + I(aᶜ : T | a) = I([n] : T)`, conditional mutual information equals the sum of atoms
with `f(a) = false`. -/
theorem cmi_eq_sum_false_of_consistent {I_mi I_cmi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (a : Finset ι) :
    I_cmi a = ∑ f : ParthoodDist ι with f a = false, atom f := by
  have htot := sum_atoms_eq_mi_univ h
  have hpart : (∑ f : ParthoodDist ι with f a = true, atom f) +
      (∑ f : ParthoodDist ι with f a = false, atom f) = ∑ f : ParthoodDist ι, atom f := by
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ by cases f a <;> simp
  linarith [h a, hchain a]

section IntervalSums

variable [Nonempty ι]

/-- Upwards Möbius inversion on `(𝒮, ⪰')` (Section 5, Equation 40 / line 377):
`I̲_∩(α : T) = ∑_{g ⊑ f̃_α} atom(g)`. -/
theorem measureOfCondition_necSubsetFalse_eq_sum_Iic (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) :
    measureOfCondition .necSubsetFalse atom α.toAntichain =
      ∑ g ∈ Finset.Iic (parthoodOfWeakSynergy α), atom g := by
  classical
  rw [measureOfCondition_eq]; congr 1; ext g; rw [Finset.mem_filter]
  change (g ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ α.toAntichain, b ⊆ a) → g b = true) ↔
    g ∈ Finset.Iic (parthoodOfWeakSynergy α)
  simp only [mem_univ, true_and, mem_Iic, ParthoodDist.le_iff, parthoodOfWeakSynergy_apply]

/-- Upwards Möbius inversion on `(𝒮, ⪰')` indexed by synergy antichains `β ⪰' α` (`α ≤ β`,
Equation 40). -/
theorem measureOfCondition_necSubsetFalse_eq_sum_ge (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) :
    measureOfCondition .necSubsetFalse atom α.toAntichain =
      ∑ β : SynergyAntichain ι with α ≤ β, atom (parthoodOfWeakSynergy β) := by
  rw [measureOfCondition_necSubsetFalse_eq_sum_Iic]
  refine Finset.sum_bij (fun g _ ↦ maximalZeroAntichainOfParthood g)
    (fun g hg ↦ by rw [mem_Iic] at hg; simpa [synergyAntichain_le_def] using hg)
    (fun g₁ _ g₂ _ h ↦ by simpa using congrArg parthoodOfWeakSynergy h)
    (fun β hβ ↦ by
      simp only [mem_filter, mem_univ, true_and, synergyAntichain_le_def] at hβ
      exact ⟨parthoodOfWeakSynergy β, mem_Iic.mpr hβ,
        maximalZeroAntichainOfParthood_parthoodOfWeakSynergy β⟩)
    (fun g _ ↦ by rw [parthoodOfWeakSynergy_maximalZeroAntichainOfParthood])

/-- Upwards Möbius inversion on `(𝒜, ⪰)` (Section 5, Equation 42 / line 387):
`Ī_ws(α : T) = ∑_{g ⊒ f_α} atom(g)`. -/
theorem measureOfCondition_necSupersetTrue_eq_sum_Ici (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) :
    measureOfCondition .necSupersetTrue atom α.toAntichain =
      ∑ g ∈ Finset.Ici (parthoodOfRedundancy α), atom g := by
  classical
  rw [measureOfCondition_eq]; congr 1; ext g; rw [Finset.mem_filter]
  change (g ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ α.toAntichain, a ⊆ b) → g b = false) ↔
    g ∈ Finset.Ici (parthoodOfRedundancy α)
  simp only [mem_univ, true_and, mem_Ici, ParthoodDist.le_iff, parthoodOfRedundancy_apply]
  refine ⟨fun h b hgb ↦ by_contra fun hnb ↦ (by have := h b hnb; rw [hgb] at this; cases this),
    fun h b hnb ↦ ?_⟩
  cases hgb : g b with
  | false => rfl
  | true => exact absurd (h b hgb) hnb

/-- Upwards Möbius inversion on `(𝒜, ⪰)` indexed by redundancy antichains `β ⪰ α` (`α ≤ β`,
Equation 42). -/
theorem measureOfCondition_necSupersetTrue_eq_sum_ge (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) :
    measureOfCondition .necSupersetTrue atom α.toAntichain =
      ∑ β : RedundancyAntichain ι with α ≤ β, atom (parthoodOfRedundancy β) := by
  rw [measureOfCondition_necSupersetTrue_eq_sum_Ici]
  refine Finset.sum_bij (fun g _ ↦ minimalAntichainOfParthood g)
    (fun g hg ↦ by rw [mem_Ici] at hg; simpa [redundancyAntichain_le_def] using hg)
    (fun g₁ _ g₂ _ h ↦ by simpa using congrArg parthoodOfRedundancy h)
    (fun β hβ ↦ by
      simp only [mem_filter, mem_univ, true_and, redundancyAntichain_le_def] at hβ
      exact ⟨parthoodOfRedundancy β, mem_Ici.mpr hβ,
        minimalAntichainOfParthood_parthoodOfRedundancy β⟩)
    (fun g _ ↦ by rw [parthoodOfRedundancy_minimalAntichainOfParthood])

end IntervalSums

/-- Redundancy partner `I̲_∩(C : T)` evaluated on an arbitrary finite family `C` of subsets. -/
def underlineRedundancyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∀ b : Finset ι, (¬ ∃ a ∈ C, b ⊆ a) → f b = true, atom f

/-- Definitional unfolding of `underlineRedundancyOfSet`. -/
lemma underlineRedundancyOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    underlineRedundancyOfSet atom C =
      ∑ f : ParthoodDist ι with ∀ b : Finset ι, (¬ ∃ a ∈ C, b ⊆ a) → f b = true, atom f := by rfl

omit [Fintype ι] in
private lemma image_comp_perm_eq {m : ℕ} (a : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)) :
    Finset.univ.image (a ∘ σ) = Finset.univ.image a := by
  ext b; simp only [mem_image, mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by simpa using hi⟩⟩

/-- Symmetry of `I̲_∩` under tuple permutations (Section 5, line 380). -/
theorem underlineRedundancyTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ)
    (a : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)) :
    underlineRedundancyOfSet atom (Finset.univ.image (a ∘ σ)) =
      underlineRedundancyOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Subset invariance of `I̲_∩` (Section 5, line 380): removing a smaller member `a ⊆ b` leaves
`underlineRedundancyOfSet atom C` unchanged. -/
theorem underlineRedundancyOfSet_erase_subset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (_ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    underlineRedundancyOfSet atom (C.erase a) = underlineRedundancyOfSet atom C := by
  rw [underlineRedundancyOfSet_def, underlineRedundancyOfSet_def]
  congr 1; ext f; simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h x hx ↦ h x fun ⟨c, hc, hxc⟩ ↦ hx ⟨c, Finset.mem_of_mem_erase hc, hxc⟩,
    fun h x hx ↦ h x fun ⟨c, hc, hxc⟩ ↦ ?_⟩
  by_cases hca : c = a
  · exact hx ⟨b, Finset.mem_erase.mpr ⟨hab_ne.symm, hb⟩, (hca ▸ hxc).trans hab⟩
  · exact hx ⟨c, Finset.mem_erase.mpr ⟨hca, hc⟩, hxc⟩

/-- Boundary condition for `I̲_∩` on `complementSingletonsAntichain s`
(Section 5, Equation 41 / lines 381–382):
`I̲_∩([n] \ {i₁}, ..., [n] \ {iₘ} : T) = I({i₁, ..., iₘ} : T)`. -/
theorem measureOfCondition_necSubsetFalse_complementSingletons
    {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (s : Finset ι) :
    measureOfCondition .necSubsetFalse atom (complementSingletonsAntichain s) = I_mi s := by
  classical
  rw [measureOfCondition_eq, h s]; congr 1; ext f; rw [Finset.mem_filter, Finset.mem_filter]
  change (f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ complementSingletonsAntichain s, b ⊆ a) → f b = true) ↔
    f ∈ Finset.univ ∧ f s = true
  simp only [mem_univ, true_and, mem_complementSingletonsAntichain_iff]
  have hiff (b : Finset ι) :
      (¬ ∃ a : Finset ι, (∃ i ∈ s, a = Finset.univ \ {i}) ∧ b ⊆ a) ↔ s ⊆ b := by
    refine ⟨fun hnb i his ↦ by_contra fun hib ↦
        hnb ⟨Finset.univ \ {i}, ⟨i, his, rfl⟩, fun x hxb ↦ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ x, Finset.notMem_singleton.mpr fun hxi ↦ hib (hxi ▸ hxb)⟩⟩,
      fun hsb ⟨_, ⟨i, his, rfl⟩, hba⟩ ↦ ?_⟩
    have hi : i ∈ Finset.univ \ {i} := hba (hsb his); simp at hi
  simp_rw [hiff]
  exact ⟨fun hf ↦ hf s (Finset.Subset.refl s), fun hf b hsb ↦ f.of_subset hsb hf⟩

/-- Set-level boundary condition for `I̲_∩` at `C = s.image (fun i ↦ Finset.univ \ {i})`
(Equation 41). -/
theorem underlineRedundancyOfSet_image_sdiff {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (s : Finset ι) :
    underlineRedundancyOfSet atom (s.image fun i ↦ Finset.univ \ {i}) = I_mi s := by
  classical
  rw [← measureOfCondition_necSubsetFalse_complementSingletons h s, underlineRedundancyOfSet_def,
    measureOfCondition_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f; rw [Finset.mem_filter, Finset.mem_filter]
  change (f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ s.image fun i ↦ Finset.univ \ {i}, b ⊆ a) → f b = true) ↔
    f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ complementSingletonsAntichain s, b ⊆ a) → f b = true
  simp [mem_image]

/-- Weak synergy partner `Ī_ws(C : T)` evaluated on an arbitrary finite family `C` of subsets. -/
def overlineWeakSynergyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∀ b : Finset ι, (¬ ∃ a ∈ C, a ⊆ b) → f b = false, atom f

/-- Definitional unfolding of `overlineWeakSynergyOfSet`. -/
lemma overlineWeakSynergyOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    overlineWeakSynergyOfSet atom C =
      ∑ f : ParthoodDist ι with ∀ b : Finset ι, (¬ ∃ a ∈ C, a ⊆ b) → f b = false, atom f := by rfl

/-- Symmetry of `Ī_ws` under tuple permutations (Section 5, line 390). -/
theorem overlineWeakSynergyTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ)
    (a : Fin m → Finset ι) (σ : Equiv.Perm (Fin m)) :
    overlineWeakSynergyOfSet atom (Finset.univ.image (a ∘ σ)) =
      overlineWeakSynergyOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Superset invariance of `Ī_ws` (Section 5, line 390): removing a larger member `b ⊇ a` leaves
`overlineWeakSynergyOfSet atom C` unchanged. -/
theorem overlineWeakSynergyOfSet_erase_superset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (_hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    overlineWeakSynergyOfSet atom (C.erase b) = overlineWeakSynergyOfSet atom C := by
  rw [overlineWeakSynergyOfSet_def, overlineWeakSynergyOfSet_def]
  congr 1; ext f; simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun h x hx ↦ h x fun ⟨c, hc, hcx⟩ ↦ hx ⟨c, Finset.mem_of_mem_erase hc, hcx⟩,
    fun h x hx ↦ h x fun ⟨c, hc, hcx⟩ ↦ ?_⟩
  by_cases hcb : c = b
  · exact hx ⟨a, Finset.mem_erase.mpr ⟨hab_ne, ha⟩, hab.trans (hcb ▸ hcx)⟩
  · exact hx ⟨c, Finset.mem_erase.mpr ⟨hcb, hc⟩, hcx⟩

/-- Boundary condition for `Ī_ws = I_res` on `singletonsAntichainOfSet s`
(Section 5, Equation 43 / lines 391–392):
`Ī_ws({i₁}, ..., {iₘ} : T) = I({i₁, ..., iₘ} : T | {i₁, ..., iₘ}ᶜ)`. -/
theorem measureOfCondition_necSupersetTrue_singletons
    {I_mi I_cmi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (s : Finset ι) :
    measureOfCondition .necSupersetTrue atom (singletonsAntichainOfSet s) = I_cmi sᶜ := by
  classical
  rw [measureOfCondition_eq, cmi_eq_sum_false_of_consistent h hchain sᶜ]
  congr 1; ext f; rw [Finset.mem_filter, Finset.mem_filter]
  change (f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ singletonsAntichainOfSet s, a ⊆ b) → f b = false) ↔
    f ∈ Finset.univ ∧ f sᶜ = false
  simp only [mem_univ, true_and, mem_singletonsAntichainOfSet_iff]
  have hiff (b : Finset ι) :
      (¬ ∃ a : Finset ι, (∃ i ∈ s, a = {i}) ∧ a ⊆ b) ↔ b ⊆ sᶜ := by
    refine ⟨fun hnb x hxb ↦ Finset.mem_compl.mpr fun hxs ↦
        hnb ⟨{x}, ⟨x, hxs, rfl⟩, Finset.singleton_subset_iff.mpr hxb⟩,
      fun hbc ⟨_, ⟨i, his, rfl⟩, hib⟩ ↦
        (Finset.mem_compl.mp (hbc (hib (Finset.mem_singleton_self i)))) his⟩
  simp_rw [hiff]
  exact ⟨fun hf ↦ hf sᶜ (Finset.Subset.refl sᶜ), fun hf b hbc ↦ f.of_subset_false hbc hf⟩

/-- Set-level boundary condition for `Ī_ws = I_res` at `C = s.image (fun i ↦ {i})`
(Equation 43). -/
theorem overlineWeakSynergyOfSet_image_singleton
    {I_mi I_cmi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (s : Finset ι) :
    overlineWeakSynergyOfSet atom (s.image fun i ↦ ({i} : Finset ι)) = I_cmi sᶜ := by
  classical
  rw [← measureOfCondition_necSupersetTrue_singletons h hchain s, overlineWeakSynergyOfSet_def,
    measureOfCondition_eq]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f; rw [Finset.mem_filter, Finset.mem_filter]
  change (f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ s.image fun i ↦ ({i} : Finset ι), a ⊆ b) →
      f b = false) ↔
    f ∈ Finset.univ ∧ ∀ b, (¬ ∃ a ∈ singletonsAntichainOfSet s, a ⊆ b) → f b = false
  simp [mem_image]

end PartnerMoebiusAndBoundaries

/-! ### Union Information `I_∪` and Vulnerable Information `I_vul` (Equations 44–50) -/

section UnionAndVulnerable

/-- Characterization of `satisfiesCondition .insuffSubsetFalse`: `∃ a ∈ α, f a = true`. -/
theorem satisfiesCondition_insuffSubsetFalse_iff_exists {ι : Type*} [Fintype ι]
    (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) :
    satisfiesCondition .insuffSubsetFalse α f ↔ ∃ a ∈ α, f a = true := by
  change (¬ ∀ b, (∃ a ∈ α, b ⊆ a) → f b = false) ↔ ∃ a ∈ α, f a = true
  simp only [not_forall, Bool.not_eq_false]
  exact ⟨fun ⟨_, ⟨a, ha, hba⟩, hfb⟩ ↦ ⟨a, ha, f.of_subset hba hfb⟩,
    fun ⟨a, ha, hfa⟩ ↦ ⟨a, ⟨a, ha, Finset.Subset.refl a⟩, hfa⟩⟩

/-- Characterization of `satisfiesCondition .insuffSupersetTrue`: `∃ a ∈ α, f a = false`. -/
theorem satisfiesCondition_insuffSupersetTrue_iff_exists {ι : Type*} [Fintype ι]
    (α : Order.Antichain (Finset ι)) (f : ParthoodDist ι) :
    satisfiesCondition .insuffSupersetTrue α f ↔ ∃ a ∈ α, f a = false := by
  change (¬ ∀ b, (∃ a ∈ α, a ⊆ b) → f b = true) ↔ ∃ a ∈ α, f a = false
  simp only [not_forall, Bool.not_eq_true]
  exact ⟨fun ⟨_, ⟨a, ha, hab⟩, hfb⟩ ↦ ⟨a, ha, f.of_subset_false hab hfb⟩,
    fun ⟨a, ha, hfa⟩ ↦ ⟨a, ⟨a, ha, Finset.Subset.refl a⟩, hfa⟩⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Union information `I_∪(C : T)` of a finite family `C` of source subsets: sums `atom(f)`
over parthood distributions `f` assigning `1` (`true`) to at least one `a ∈ C`. -/
def unionOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∃ a ∈ C, f a = true, atom f

/-- Definitional unfolding of `unionOfSet`. -/
lemma unionOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    unionOfSet atom C = ∑ f : ParthoodDist ι with ∃ a ∈ C, f a = true, atom f := by rfl

/-- Complementarity `I_∪(C : T) + I_ws(C : T) = ∑ f, atom(f)` (Equation 44). -/
theorem unionOfSet_add_weakSynergyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    unionOfSet atom C + weakSynergyOfSet atom C = ∑ f : ParthoodDist ι, atom f := by
  rw [unionOfSet_def, weakSynergyOfSet_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : ∃ a ∈ C, f a = true
  · have hnot : ¬ ∀ a ∈ C, f a = false := fun hall ↦ by
      obtain ⟨a, ha, hfa⟩ := h; rw [hall a ha] at hfa; cases hfa
    simp [h, hnot]
  · simp [h]

/-- Complementarity and invertibility for `I_∪` on `RedundancyAntichain ι`
(Section 5, Equation 44 / lines 396–397). -/
theorem measureOfCondition_insuffSubsetFalse_eq_sub_weakSynergy (atom : ParthoodDist ι → ℝ)
    (α : RedundancyAntichain ι) [DecidablePred (· ∈ α.toAntichain)] :
    measureOfCondition .insuffSubsetFalse atom α.toAntichain =
      (∑ f : ParthoodDist ι, atom f) -
        weakSynergyOfSet atom (Finset.univ.filter (· ∈ α.toAntichain)) := by
  classical
  rw [measureOfCondition_eq]
  have hu :
      (∑ f : ParthoodDist ι with satisfiesCondition .insuffSubsetFalse α.toAntichain f, atom f) =
        unionOfSet atom (Finset.univ.filter (· ∈ α.toAntichain)) := by
    rw [unionOfSet_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext f; rw [Finset.mem_filter, Finset.mem_filter]
    simp [satisfiesCondition_insuffSubsetFalse_iff_exists]
  rw [hu]; linarith [unionOfSet_add_weakSynergyOfSet atom (Finset.univ.filter (· ∈ α.toAntichain))]

/-- Direct expression of `I_∪` via `weakSynergyOfAntichain` when `α ≠ {Finset.univ}`
(Section 5, Equation 44 / lines 395–397). -/
theorem measureOfCondition_insuffSubsetFalse_eq_sub_weakSynergyOfAntichain [Nonempty ι]
    (atom : ParthoodDist ι → ℝ) (α : RedundancyAntichain ι)
    (hne : α.toAntichain ≠ Order.Antichain.singleton Finset.univ) :
    measureOfCondition .insuffSubsetFalse atom α.toAntichain =
      (∑ f : ParthoodDist ι, atom f) -
        weakSynergyOfAntichain atom ⟨α.toAntichain, α.ne_bot, hne⟩ := by
  classical
  rw [measureOfCondition_insuffSubsetFalse_eq_sub_weakSynergy]
  congr 1; rw [weakSynergyOfAntichain_eq_sum_mem, weakSynergyOfSet_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext f; simp

/-- Symmetry of union information under tuple permutations (Section 5, line 399). -/
theorem unionOfTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    unionOfSet atom (Finset.univ.image (a ∘ σ)) =
      unionOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Subset invariance of union information (Section 5, line 399). -/
theorem unionOfSet_erase_subset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    unionOfSet atom (C.erase a) = unionOfSet atom C := by
  have h1 := unionOfSet_add_weakSynergyOfSet atom (C.erase a)
  have h2 := unionOfSet_add_weakSynergyOfSet atom C
  rw [weakSynergyOfSet_erase_subset atom ha hb hab_ne hab] at h1; linarith

/-- Self-union (Section 5, Equation 45 / lines 400–401): `I_∪({a} : T) = I(a : T)`. -/
theorem measureOfCondition_insuffSubsetFalse_singleton
    {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (a : Finset ι) :
    measureOfCondition .insuffSubsetFalse atom (Order.Antichain.singleton a) = I_mi a := by
  classical
  rw [measureOfCondition_eq, h a]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f; rw [Finset.mem_filter, Finset.mem_filter]
  simp [satisfiesCondition_insuffSubsetFalse_iff_exists]

/-- Boundary condition for the union partner `Ī_∪` (Section 5, corrected Equation 46 / line 405):
`Ī_∪({i₁}, ..., {iₘ} : T) = I({i₁, ..., iₘ}ᶜ : T)`. -/
theorem measureOfCondition_unnecSupersetTrue_singletons
    {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (s : Finset ι) :
    measureOfCondition .unnecSupersetTrue atom (singletonsAntichainOfSet s) = I_mi sᶜ := by
  have hcomp := measureOfCondition_unnecSupersetTrue_add_necSupersetTrue atom
    (singletonsAntichainOfSet s)
  have hws := measureOfCondition_necSupersetTrue_singletons
    (I_cmi := fun a ↦ I_mi Finset.univ - I_mi a) h (fun a ↦ add_sub_cancel _ _) s
  linarith [sum_atoms_eq_mi_univ h]

private def distOnlySource1Fin2 : ParthoodDist (Fin 2) where
  toFun s := decide (1 ∈ s)
  map_empty' := by decide
  map_univ' := by decide
  monotone' _ _ hab h := by simp only [decide_eq_true_eq] at h ⊢; exact hab h

private def atomOnlySource1Fin2 (f : ParthoodDist (Fin 2)) : ℝ :=
  if f = distOnlySource1Fin2 then 1 else 0

private def miOnlySource1Fin2 (s : Finset (Fin 2)) : ℝ :=
  ∑ f : ParthoodDist (Fin 2) with f s = true, atomOnlySource1Fin2 f

/-- Counterexample showing that `Ī_∪({0} : T)` on `Fin 2` equals `I({1} : T)` and need not equal
`I({0} : T)` (documenting the omitted complement in Equation 46 / lines 404–405). -/
theorem not_measureOfCondition_unnecSupersetTrue_singletons_eq_self_fin2 :
    ∃ (I_mi : Finset (Fin 2) → ℝ) (atom : ParthoodDist (Fin 2) → ℝ),
      IsConsistentAtoms I_mi atom ∧
      measureOfCondition .unnecSupersetTrue atom
          (singletonsAntichainOfSet ({0} : Finset (Fin 2))) ≠ I_mi {0} := by
  have hcons : IsConsistentAtoms miOnlySource1Fin2 atomOnlySource1Fin2 := fun _ ↦ rfl
  refine ⟨miOnlySource1Fin2, atomOnlySource1Fin2, hcons, ?_⟩
  rw [measureOfCondition_unnecSupersetTrue_singletons hcons ({0} : Finset (Fin 2))]
  have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have heval (s : Finset (Fin 2)) :
      miOnlySource1Fin2 s = if distOnlySource1Fin2 s = true then 1 else 0 := by
    rw [miOnlySource1Fin2, Finset.sum_filter]
    have hr : (∑ f : ParthoodDist (Fin 2), if f s = true then atomOnlySource1Fin2 f else 0) =
        ∑ f : ParthoodDist (Fin 2),
          if f = distOnlySource1Fin2 then (if f s = true then (1 : ℝ) else 0) else 0 :=
      Finset.sum_congr rfl fun f _ ↦ by simp only [atomOnlySource1Fin2]; split_ifs <;> rfl
    rw [hr, Finset.sum_ite_eq']; simp
  have hf1 : distOnlySource1Fin2 {1} = true := by decide
  have hf0 : distOnlySource1Fin2 {0} = false := by decide
  rw [hc, heval {1}, heval {0}, hf1, hf0]; norm_num

/-- Union partner `Ī_∪(C : T)` evaluated on an arbitrary finite family `C` (Section 5, L404). -/
def overlineUnionOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ¬ ∀ b : Finset ι, (¬ ∃ a ∈ C, a ⊆ b) → f b = false, atom f

/-- Definitional unfolding of `overlineUnionOfSet`. -/
lemma overlineUnionOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    overlineUnionOfSet atom C =
      ∑ f : ParthoodDist ι with ¬ ∀ b : Finset ι, (¬ ∃ a ∈ C, a ⊆ b) → f b = false, atom f := by
  rfl

/-- Complementarity `Ī_∪(C : T) + Ī_ws(C : T) = ∑ f, atom(f)` (Section 5, line 403). -/
theorem overlineUnionOfSet_add_overlineWeakSynergyOfSet (atom : ParthoodDist ι → ℝ)
    (C : Finset (Finset ι)) :
    overlineUnionOfSet atom C + overlineWeakSynergyOfSet atom C = ∑ f : ParthoodDist ι, atom f := by
  rw [overlineUnionOfSet_def, overlineWeakSynergyOfSet_def, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ _ atom

/-- Symmetry of `Ī_∪` under tuple permutations (Section 5, line 403). -/
theorem overlineUnionTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    overlineUnionOfSet atom (Finset.univ.image (a ∘ σ)) =
      overlineUnionOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Superset invariance of `Ī_∪` (Section 5, line 403). -/
theorem overlineUnionOfSet_erase_superset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    overlineUnionOfSet atom (C.erase b) = overlineUnionOfSet atom C := by
  have h1 := overlineUnionOfSet_add_overlineWeakSynergyOfSet atom (C.erase b)
  have h2 := overlineUnionOfSet_add_overlineWeakSynergyOfSet atom C
  rw [overlineWeakSynergyOfSet_erase_superset atom ha hb hab_ne hab] at h1; linarith

/-- Set-level boundary condition for `Ī_∪` at `C = s.image (fun i ↦ {i})`
(Section 5, corrected Equation 46 / lines 404–405): `Ī_∪({i₁}, ..., {iₘ} : T) = I(sᶜ : T)`. -/
theorem overlineUnionOfSet_image_singleton {I_mi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom) (s : Finset ι) :
    overlineUnionOfSet atom (s.image fun i ↦ ({i} : Finset ι)) = I_mi sᶜ := by
  have hcomp := overlineUnionOfSet_add_overlineWeakSynergyOfSet atom
    (s.image fun i ↦ ({i} : Finset ι))
  have hws := overlineWeakSynergyOfSet_image_singleton
    (I_cmi := fun a ↦ I_mi Finset.univ - I_mi a) h (fun a ↦ add_sub_cancel _ _) s
  linarith [sum_atoms_eq_mi_univ h]

/-- Vulnerable information `I_vul(C : T)` evaluated on an arbitrary finite family `C`. -/
def vulnerableOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ∃ a ∈ C, f a = false, atom f

/-- Definitional unfolding of `vulnerableOfSet`. -/
lemma vulnerableOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    vulnerableOfSet atom C = ∑ f : ParthoodDist ι with ∃ a ∈ C, f a = false, atom f := by rfl

/-- Complementarity `I_vul(C : T) + I_∩(C : T) = ∑ f, atom(f)` (Equation 47). -/
theorem vulnerableOfSet_add_redundancyOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    vulnerableOfSet atom C + redundancyOfSet atom C = ∑ f : ParthoodDist ι, atom f := by
  rw [vulnerableOfSet_def, redundancyOfSet_def, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases h : ∃ a ∈ C, f a = false
  · have hnot : ¬ ∀ a ∈ C, f a = true := fun hall ↦ by
      obtain ⟨a, ha, hfa⟩ := h; rw [hall a ha] at hfa; cases hfa
    simp [h, hnot]
  · simp [h]

/-- Symmetry of vulnerable information under tuple permutations (Section 5, line 420). -/
theorem vulnerableTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    vulnerableOfSet atom (Finset.univ.image (a ∘ σ)) =
      vulnerableOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Superset invariance of vulnerable information (Section 5, line 420). -/
theorem vulnerableOfSet_erase_superset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    vulnerableOfSet atom (C.erase b) = vulnerableOfSet atom C := by
  have h1 := vulnerableOfSet_add_redundancyOfSet atom (C.erase b)
  have h2 := vulnerableOfSet_add_redundancyOfSet atom C
  rw [redundancyOfSet_erase_superset atom ha hb hab_ne hab] at h1; linarith

/-- Complementarity and invertibility for vulnerable information `I_vul` on `SynergyAntichain ι`
(Section 5, Equation 47 / lines 417–418). -/
theorem measureOfCondition_insuffSupersetTrue_eq_sub_redundancy (atom : ParthoodDist ι → ℝ)
    (α : SynergyAntichain ι) [DecidablePred (· ∈ α.toAntichain)] :
    measureOfCondition .insuffSupersetTrue atom α.toAntichain =
      (∑ f : ParthoodDist ι, atom f) -
        redundancyOfSet atom (Finset.univ.filter (· ∈ α.toAntichain)) := by
  have hcomp := measureOfCondition_insuffSupersetTrue_add_suffSupersetTrue atom α.toAntichain
  have hred : measureOfCondition .suffSupersetTrue atom α.toAntichain =
      redundancyOfSet atom (Finset.univ.filter (· ∈ α.toAntichain)) := by
    classical
    rw [measureOfCondition_eq, redundancyOfSet_def]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext f; rw [Finset.mem_filter, Finset.mem_filter]
    change (f ∈ Finset.univ ∧ ∀ b, (∃ a ∈ α.toAntichain, a ⊆ b) → f b = true) ↔
      f ∈ Finset.univ ∧ ∀ a ∈ Finset.univ.filter (· ∈ α.toAntichain), f a = true
    simp only [mem_univ, true_and]
    exact ⟨fun h a ha ↦ h a ⟨a, (Finset.mem_filter.mp ha).2, Finset.Subset.refl a⟩,
      fun h b ⟨a, ha, hab⟩ ↦ f.of_subset hab (h a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩))⟩
  linarith

/-- Direct expression of `I_vul` via `redundancyOfAntichain` when `α ≠ {∅}`
(Section 5, Equation 47 / lines 416–418). -/
theorem measureOfCondition_insuffSupersetTrue_eq_sub_redundancyOfAntichain [Nonempty ι]
    (atom : ParthoodDist ι → ℝ) (α : SynergyAntichain ι)
    (hne : α.toAntichain ≠ Order.Antichain.singleton ∅) :
    measureOfCondition .insuffSupersetTrue atom α.toAntichain =
      (∑ f : ParthoodDist ι, atom f) -
        redundancyOfAntichain atom ⟨α.toAntichain, α.ne_bot, hne⟩ := by
  classical
  rw [measureOfCondition_insuffSupersetTrue_eq_sub_redundancy]
  congr 1; rw [redundancyOfAntichain_eq_sum_mem, redundancyOfSet_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext f; simp

/-- Self-vulnerability (Section 5, Equation 48 / lines 421–422):
`I_vul({a} : T) = I(aᶜ : T | a)`. -/
theorem measureOfCondition_insuffSupersetTrue_singleton
    {I_mi I_cmi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ}
    (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (a : Finset ι) :
    measureOfCondition .insuffSupersetTrue atom (Order.Antichain.singleton a) = I_cmi a := by
  classical
  rw [measureOfCondition_eq, cmi_eq_sum_false_of_consistent h hchain a]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext f; rw [Finset.mem_filter, Finset.mem_filter]
  simp [satisfiesCondition_insuffSupersetTrue_iff_exists]

/-- Boundary condition for `I̲_vul` (Section 5, Eq. 50 / L429–430):
`I̲_vul([n] \ {i₁}, ..., [n] \ {iₘ} : T) = I(sᶜ : T | s)`. -/
theorem measureOfCondition_unnecSubsetFalse_complementSingletons
    {I_mi I_cmi : Finset ι → ℝ} {atom : ParthoodDist ι → ℝ} (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (s : Finset ι) :
    measureOfCondition .unnecSubsetFalse atom (complementSingletonsAntichain s) = I_cmi s := by
  have hcomp := measureOfCondition_unnecSubsetFalse_add_necSubsetFalse atom
    (complementSingletonsAntichain s)
  linarith [measureOfCondition_necSubsetFalse_complementSingletons h s, sum_atoms_eq_mi_univ h,
    hchain s]

/-- Vulnerable partner `I̲_vul(C : T)` on an arbitrary finite family `C` (Section 5, L428). -/
def underlineVulnerableOfSet (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) : ℝ :=
  ∑ f : ParthoodDist ι with ¬ ∀ b : Finset ι, (¬ ∃ a ∈ C, b ⊆ a) → f b = true, atom f

/-- Definitional unfolding of `underlineVulnerableOfSet`. -/
lemma underlineVulnerableOfSet_def (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    underlineVulnerableOfSet atom C =
      ∑ f : ParthoodDist ι with ¬ ∀ b : Finset ι, (¬ ∃ a ∈ C, b ⊆ a) → f b = true, atom f := by
  rfl

/-- Complementarity `I̲_vul(C : T) + I̲_∩(C : T) = ∑ f, atom(f)` (Section 5, line 428). -/
theorem underlineVulnerableOfSet_add_underlineRedundancyOfSet (atom : ParthoodDist ι → ℝ)
    (C : Finset (Finset ι)) :
    underlineVulnerableOfSet atom C + underlineRedundancyOfSet atom C =
      ∑ f : ParthoodDist ι, atom f := by
  rw [underlineVulnerableOfSet_def, underlineRedundancyOfSet_def, add_comm]
  exact Finset.sum_filter_add_sum_filter_not Finset.univ _ atom

/-- Symmetry of `I̲_vul` under tuple permutations (Section 5, line 428). -/
theorem underlineVulnerableTuple_perm {m : ℕ} (atom : ParthoodDist ι → ℝ) (a : Fin m → Finset ι)
    (σ : Equiv.Perm (Fin m)) :
    underlineVulnerableOfSet atom (Finset.univ.image (a ∘ σ)) =
      underlineVulnerableOfSet atom (Finset.univ.image a) := by rw [image_comp_perm_eq]

/-- Subset invariance of `I̲_vul` (Section 5, line 428). -/
theorem underlineVulnerableOfSet_erase_subset (atom : ParthoodDist ι → ℝ)
    {C : Finset (Finset ι)} {a b : Finset ι} (ha : a ∈ C) (hb : b ∈ C) (hab_ne : a ≠ b)
    (hab : a ⊆ b) :
    underlineVulnerableOfSet atom (C.erase a) = underlineVulnerableOfSet atom C := by
  have h1 := underlineVulnerableOfSet_add_underlineRedundancyOfSet atom (C.erase a)
  rw [underlineRedundancyOfSet_erase_subset atom ha hb hab_ne hab] at h1
  linarith [underlineVulnerableOfSet_add_underlineRedundancyOfSet atom C]

/-- Set-level boundary condition for `I̲_vul` at `C = s.image (fun i ↦ Finset.univ \ {i})`
(Section 5, Equation 50 / L429–430): `I̲_vul([n] \ {i₁}, ..., [n] \ {iₘ} : T) = I(sᶜ : T | s)`. -/
theorem underlineVulnerableOfSet_image_sdiff {I_mi I_cmi : Finset ι → ℝ}
    {atom : ParthoodDist ι → ℝ} (h : IsConsistentAtoms I_mi atom)
    (hchain : ∀ a : Finset ι, I_mi a + I_cmi a = I_mi Finset.univ) (s : Finset ι) :
    underlineVulnerableOfSet atom (s.image fun i ↦ Finset.univ \ {i}) = I_cmi s := by
  have hcomp := underlineVulnerableOfSet_add_underlineRedundancyOfSet atom
    (s.image fun i ↦ Finset.univ \ {i})
  linarith [underlineRedundancyOfSet_image_sdiff h s, sum_atoms_eq_mi_univ h, hchain s]

end UnionAndVulnerable

/-! ### Inclusion-Exclusion Between `I_∪` and `I_∩` (Section 5, lines 443–448) -/

section InclusionExclusion

/-- Alternating binomial identity (Section 5, line 448): for `k ≥ 1`,
`∑_{i=1}^k (-1)^{i+1} C(k, i) = 1`. -/
theorem alternating_sum_choose_eq_one {k : ℕ} (hk : 1 ≤ k) :
    ∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (Nat.choose k i : ℝ) = 1 := by
  have hpow : ((-1 : ℝ) + 1) ^ k = 0 := by simp [show k ≠ 0 by omega]
  rw [add_pow (-1 : ℝ) 1 k] at hpow; simp only [one_pow, mul_one] at hpow
  rw [Finset.sum_range_succ'] at hpow
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hpow
  have hbij : (∑ i ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (i + 1) * (Nat.choose k i : ℝ)) =
      - ∑ j ∈ Finset.range k, (-1 : ℝ) ^ (j + 1) * (Nat.choose k (j + 1) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun i _ ↦ i - 1)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
      (fun j hj ↦ by rw [Finset.mem_range] at hj
                     exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun i hi ↦ by rw [Finset.mem_Icc] at hi; rw [Nat.sub_add_cancel hi.1, pow_succ]; ring)
  rw [hbij]; linarith

/-- Inclusion-exclusion between union information and redundancy (Section 5, unnumbered align,
lines 443–448): `I_∪(C : T) = ∑_{∅ ≠ J ⊆ C} (-1)^{|J|+1} I_∩(J : T)`. -/
theorem unionOfSet_eq_alternating_sum_redundancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (atom : ParthoodDist ι → ℝ) (C : Finset (Finset ι)) :
    unionOfSet atom C =
      ∑ J ∈ C.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card + 1) * redundancyOfSet atom J := by
  classical
  simp only [redundancyOfSet_def, Finset.mul_sum]
  have hinner :
      (∑ J ∈ C.powerset.filter Finset.Nonempty,
        ∑ f : ParthoodDist ι with ∀ a ∈ J, f a = true, (-1 : ℝ) ^ (J.card + 1) * atom f) =
      ∑ J ∈ C.powerset.filter Finset.Nonempty, ∑ f : ParthoodDist ι,
        if ∀ a ∈ J, f a = true then (-1 : ℝ) ^ (J.card + 1) * atom f else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _
  rw [hinner, Finset.sum_comm, unionOfSet_def]
  have hrewrite :
      (∑ f : ParthoodDist ι, ∑ J ∈ C.powerset.filter Finset.Nonempty,
        if ∀ a ∈ J, f a = true then (-1 : ℝ) ^ (J.card + 1) * atom f else 0) =
      ∑ f : ParthoodDist ι,
        (∑ J ∈ (C.filter fun a ↦ f a = true).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (J.card + 1)) * atom f := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.sum_filter (p := fun J ↦ ∀ a ∈ J, f a = true), ← Finset.sum_mul]
    congr 2; ext J; simp only [mem_filter, mem_powerset, Finset.subset_iff]
    exact ⟨fun ⟨⟨hJC, hJne⟩, hfJ⟩ ↦ ⟨fun a haJ ↦ ⟨hJC haJ, hfJ a haJ⟩, hJne⟩,
      fun ⟨hJS, hJne⟩ ↦ ⟨⟨fun a haJ ↦ (hJS haJ).1, hJne⟩, fun a haJ ↦ (hJS haJ).2⟩⟩
  rw [hrewrite, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  set S : Finset (Finset ι) := C.filter fun a ↦ f a = true
  by_cases hS : ∃ a ∈ C, f a = true
  · obtain ⟨a₀, ha₀C, hfa₀⟩ := hS
    have hcard : 1 ≤ S.card := Finset.one_le_card.mpr ⟨a₀, mem_filter.mpr ⟨ha₀C, hfa₀⟩⟩
    have hfib : (∑ J ∈ S.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (J.card + 1)) =
        ∑ i ∈ Finset.Icc 1 S.card, ∑ J ∈ S.powersetCard i, (-1 : ℝ) ^ (i + 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 S.card)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpc : (S.powerset.filter Finset.Nonempty).filter (fun J ↦ J.card = i) =
            S.powersetCard i := by
          ext J
          simp only [mem_filter, mem_powerset, mem_powersetCard, Finset.nonempty_iff_ne_empty]
          refine ⟨fun ⟨⟨hJS, _⟩, hJi⟩ ↦ ⟨hJS, hJi⟩, fun ⟨hJS, hJi⟩ ↦ ⟨⟨hJS, ?_⟩, hJi⟩⟩
          rintro rfl; simp at hJi; have := (Finset.mem_Icc.mp hi).1; omega
        rw [hpc]; exact Finset.sum_congr rfl fun J hJ ↦ by rw [(mem_powersetCard.mp hJ).2]
      · intro J hJ; simp only [mem_filter, mem_powerset] at hJ
        exact Finset.mem_Icc.mpr ⟨Finset.one_le_card.mpr hJ.2, Finset.card_le_card hJ.1⟩
    simp only [show ∃ a ∈ C, f a = true from ⟨a₀, ha₀C, hfa₀⟩, ↓reduceIte]; rw [hfib]
    simp_rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul,
      mul_comm (Nat.choose S.card _ : ℝ)]
    rw [alternating_sum_choose_eq_one hcard, one_mul]
  · have hSempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun a ha ↦
      hS ⟨a, (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩
    simp only [hS, ↓reduceIte, hSempty]
    have hzero : (∑ x ∈ (∅ : Finset (Finset ι)).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (x.card + 1)) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [mem_filter, mem_powerset, subset_empty] at hx
        exact False.elim (hx.2.ne_empty hx.1)
    rw [hzero, zero_mul]

end InclusionExclusion

end

end Papers.arxiv_2306_00734
