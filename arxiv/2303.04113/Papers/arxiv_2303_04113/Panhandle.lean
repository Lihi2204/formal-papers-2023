module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"Ehrhart positivity for a certain class of panhandle matroids",
arXiv:2303.04113 (2023-03-07 preprint), https://arxiv.org/abs/2303.04113.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See Papers/arxiv_2303_04113/README.md.
-/

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.Representable
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Panhandle Matroids, Positroid Realization, and Base Polytopes

This module constructs panhandle matroids `Matroid.panhandleMatroid k r n` on `Fin n` as interval
transversal matroids and establishes their independence, rank function, bases, positroid
realization over any linearly ordered field, base polytope inequality description, hypersimplex
specialization at `r = n - 1`, connectedness and affine dimension `n - 1` for `1 ≤ k ≤ r < n`,
boundary-rank Ehrhart positivity at `(k, r) = (n - 1, n - 2)`, and concrete verification on
`\mathrm{Pan}_{2, 2, 4}`.

## Main declarations

- `Matroid.panhandleFamily`, `Matroid.panhandleMatroid`, `Matroid.panhandleMatroid_indep_iff`,
  `Matroid.panhandleMatroid_rk_eq`, `Matroid.panhandleMatroid_rank`,
  `Matroid.panhandleMatroid_isBase_iff`, `Matroid.isPositroid_panhandleMatroid`:
  interval transversal construction of `\mathrm{Pan}_{k, r, n}` and positroid realization.
- `Matroid.basePolytope_panhandleMatroid`, `Matroid.panhandleMatroid_sub_one_eq_unif`,
  `Matroid.basePolytope_panhandleMatroid_sub_one`, `Matroid.panhandleMatroid_connected`,
  `Matroid.basePolytopeDim_panhandleMatroid`, `Matroid.panhandleMatroid_sub_two_connected`,
  `Matroid.basePolytopeDim_panhandleMatroid_sub_two`,
  `Matroid.basePolytopeDim_panhandleMatroid_sub_one_sub_two`,
  `Matroid.ehrhartCount_panhandleMatroid_sub_one_sub_two`,
  `Matroid.isEhrhartPoly_panhandleMatroid_sub_one_sub_two`,
  `Matroid.isEhrhartPositive_panhandleMatroid_sub_one_sub_two`:
  base polytope, hypersimplex specialization, connectedness, affine dimension, and boundary-rank
  Ehrhart positivity.

## Source correspondence

In `main.tex`:

- Section 1 (`lines 133–159, 500–509`): `Matroid.panhandleMatroid`,
  `Matroid.isPositroid_panhandleMatroid`, `Matroid.basePolytope_panhandleMatroid`,
  `Matroid.panhandleMatroid_sub_one_eq_unif`, `Matroid.basePolytope_panhandleMatroid_sub_one`,
  `Matroid.panhandleMatroid_sub_two_connected`,
  `Matroid.basePolytopeDim_panhandleMatroid_sub_two`,
  `Matroid.isEhrhartPositive_panhandleMatroid_sub_one_sub_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Set Function Polynomial Matroid

namespace Matroid

section TransversalAndPositroid

/-- A subset `I` is a partial transversal of a set family `A : ι → Set α` if there is an injection
`f : I → ι` with `x ∈ A (f x)` for all `x ∈ I`. -/
def IsPartialTransversal {α ι : Type*} (A : ι → Set α) (I : Set α) : Prop :=
  ∃ f : I → ι, Function.Injective f ∧ ∀ x : I, (x : α) ∈ A (f x)

/-- Definitional unfolding of `IsPartialTransversal`. -/
theorem isPartialTransversal_def {α ι : Type*} (A : ι → Set α) (I : Set α) :
    IsPartialTransversal A I ↔ ∃ f : I → ι, Function.Injective f ∧ ∀ x : I, (x : α) ∈ A (f x) :=
  Iff.rfl

private inductive AltChain {α ι : Type*} {I J : Set α}
    (fI : I → ι) (fJ : J → ι) : List α → Prop
  | base (x : J) (hx : fJ x ∉ Set.range fI) : AltChain fI fJ [x.1]
  | step {y : α} {l : List α} (hl : AltChain fI fJ (y :: l))
      (hyI : y ∈ I) (x : J) (hxy : fJ x = fI ⟨y, hyI⟩) :
      AltChain fI fJ (x.1 :: y :: l)

private lemma altChain_mem_J {α ι : Type*} {I J : Set α} {fI : I → ι} {fJ : J → ι}
    {l : List α} (hl : AltChain fI fJ l) : ∀ z ∈ l, z ∈ J := by
  induction hl with
  | base x _ => intro z hz; rw [List.mem_singleton.mp hz]; exact x.2
  | step _ _ x _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact x.2
    · exact ih z hz'

private lemma altChain_next {α ι : Type*} {I J : Set α} {fI : I → ι} {fJ : J → ι}
    {l : List α} (hl : AltChain fI fJ l) :
    ∀ z ∈ l, ∀ hzJ : z ∈ J,
      fJ ⟨z, hzJ⟩ ∉ Set.range fI ∨
        ∃ w ∈ l, ∃ hwI : w ∈ I, fJ ⟨z, hzJ⟩ = fI ⟨w, hwI⟩ := by
  induction hl with
  | base x hx =>
    intro z hz hzJ
    rcases List.mem_singleton.mp hz with rfl
    exact Or.inl hx
  | step hl hyI x hxy ih =>
    intro z hz hzJ
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact Or.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hyI, hxy⟩
    · rcases ih z hz' hzJ with h1 | ⟨w, hw, hwI, heq⟩
      · exact Or.inl h1
      · exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, hwI, heq⟩

private lemma isPartialTransversal_augment {α ι : Type*} [Finite ι]
    {A : ι → Set α} {I J : Set α}
    (hI : IsPartialTransversal A I) (hJ : IsPartialTransversal A J)
    (hcard : I.encard < J.encard) :
    ∃ e ∈ J, e ∉ I ∧ IsPartialTransversal A (insert e I) := by
  classical
  obtain ⟨fI, hfI_inj, hfI_mem⟩ := hI
  obtain ⟨fJ, hfJ_inj, hfJ_mem⟩ := hJ
  have hIfin : I.Finite := Set.finite_coe_iff.mp (Finite.of_injective fI hfI_inj)
  have hJfin : J.Finite := Set.finite_coe_iff.mp (Finite.of_injective fJ hfJ_inj)
  have hncard : I.ncard < J.ncard := by
    rw [← hIfin.cast_ncard_eq, ← hJfin.cast_ncard_eq] at hcard
    exact Nat.cast_lt.mp hcard
  let R : Set α := {z | ∃ l, AltChain fI fJ (z :: l)}
  have hex : ∃ e ∈ J, e ∉ I ∧ e ∈ R := by
    by_contra hno
    push Not at hno
    have hRI : ∀ x : J, x.1 ∈ R → x.1 ∈ I := fun x hxR ↦
      by_contra fun hxI ↦ hno x.1 x.2 hxI hxR
    have hnotR_range : ∀ x : J, x.1 ∉ R → fJ x ∈ Set.range fI := fun x hxR ↦
      by_contra fun hnr ↦ hxR ⟨[], AltChain.base x hnr⟩
    let φ : J → I := fun x ↦
      if hxR : x.1 ∈ R then ⟨x.1, hRI x hxR⟩
      else Classical.choose (hnotR_range x hxR)
    have hφ_notR : ∀ x : J, (hxR : x.1 ∉ R) → (φ x).1 ∉ R := fun x hxR hmem ↦ by
      obtain ⟨l, hl⟩ := hmem
      have hchoose : fI (φ x) = fJ x := by
        simpa [φ, hxR] using Classical.choose_spec (hnotR_range x hxR)
      exact hxR ⟨(φ x).1 :: l, AltChain.step hl (φ x).2 x hchoose.symm⟩
    have hφ_inj : Function.Injective φ := fun x₁ x₂ hφ ↦ by
      by_cases h1 : x₁.1 ∈ R <;> by_cases h2 : x₂.1 ∈ R
      · have hval : (φ x₁).1 = (φ x₂).1 := congr_arg Subtype.val hφ
        simp only [φ, h1, h2, ↓reduceDIte] at hval
        exact Subtype.ext hval
      · exfalso
        have h1' : (φ x₁).1 ∈ R := by simp [φ, h1]
        exact hφ_notR x₂ h2 (hφ ▸ h1')
      · exfalso
        have h2' : (φ x₂).1 ∈ R := by simp [φ, h2]
        exact hφ_notR x₁ h1 (hφ.symm ▸ h2')
      · have heq1 : fI (φ x₁) = fJ x₁ := by
          simpa [φ, h1] using Classical.choose_spec (hnotR_range x₁ h1)
        have heq2 : fI (φ x₂) = fJ x₂ := by
          simpa [φ, h2] using Classical.choose_spec (hnotR_range x₂ h2)
        exact hfJ_inj (heq1.symm.trans ((congr_arg fI hφ).trans heq2))
    have : Finite ↑I := hIfin.to_subtype
    have hle := Nat.card_le_card_of_injective φ hφ_inj
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
    exact not_lt_of_ge hle hncard
  obtain ⟨e, heJ, heI, l, hl⟩ := hex
  refine ⟨e, heJ, heI, ?_⟩
  let f' : ↑(insert e I) → ι := fun u ↦
    if hu : u.1 ∈ e :: l then fJ ⟨u.1, altChain_mem_J hl u.1 hu⟩
    else fI ⟨u.1, (Set.mem_insert_iff.mp u.2).resolve_left fun h ↦
      hu (by rw [h]; exact List.mem_cons_self)⟩
  refine ⟨f', fun u₁ u₂ heq ↦ ?_, fun u ↦ ?_⟩
  · dsimp only [f'] at heq
    split_ifs at heq with h1 h2 h2
    · exact Subtype.ext (congr_arg (Subtype.val : J → α) (hfJ_inj heq))
    · exfalso
      rcases altChain_next hl u₁.1 h1 (altChain_mem_J hl u₁.1 h1) with hnr | ⟨w, hw, hwI, hfw⟩
      · exact hnr ⟨_, heq.symm⟩
      · have hwu : w = u₂.1 :=
          congr_arg (Subtype.val : I → α) (hfI_inj (hfw.symm.trans heq))
        exact h2 (hwu ▸ hw)
    · exfalso
      rcases altChain_next hl u₂.1 h2 (altChain_mem_J hl u₂.1 h2) with hnr | ⟨w, hw, hwI, hfw⟩
      · exact hnr ⟨_, heq⟩
      · have hwu : w = u₁.1 :=
          congr_arg (Subtype.val : I → α) (hfI_inj (hfw.symm.trans heq.symm))
        exact h1 (hwu ▸ hw)
    · exact Subtype.ext (congr_arg (Subtype.val : I → α) (hfI_inj heq))
  · dsimp only [f']
    split_ifs with hu
    · exact hfJ_mem ⟨u.1, altChain_mem_J hl u.1 hu⟩
    · exact hfI_mem ⟨u.1, _⟩

/-- The **transversal matroid** on ground set `E : Set α` induced by a finite family
`A : ι → Set α` of subsets of `α`. -/
def transversalMatroid {α ι : Type*} [Finite ι] (E : Set α) (A : ι → Set α) : _root_.Matroid α :=
  (IndepMatroid.ofBddAugment E (fun I ↦ I ⊆ E ∧ IsPartialTransversal A I)
    ⟨Set.empty_subset E, ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩⟩
    (fun _ _ ⟨hJE, f, hf_inj, hf_mem⟩ hIJ ↦
      ⟨hIJ.trans hJE, ⟨f ∘ Set.inclusion hIJ, hf_inj.comp (Set.inclusion_injective hIJ),
        fun x ↦ hf_mem ⟨x.1, hIJ x.2⟩⟩⟩)
    (fun _ _ ⟨hIE, hI⟩ ⟨hJE, hJ⟩ hcard ↦ by
      obtain ⟨e, heJ, heI, hins⟩ := isPartialTransversal_augment hI hJ hcard
      exact ⟨e, heJ, heI, Set.insert_subset (hJE heJ) hIE, hins⟩)
    ⟨Nat.card ι, fun I ⟨_, f, hf_inj, _⟩ ↦ by
      have hIfin : I.Finite := Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
      rw [← hIfin.cast_ncard_eq, Nat.cast_le]
      have hle := Nat.card_le_card_of_injective f hf_inj
      rwa [Nat.card_coe_set_eq] at hle⟩
    (fun _ h ↦ h.1)).matroid

/-- Independence characterization of `transversalMatroid`. -/
theorem transversalMatroid_indep_iff {α ι : Type*} [Finite ι] {E : Set α} {A : ι → Set α}
    {I : Set α} :
    (transversalMatroid E A).Indep I ↔ I ⊆ E ∧ IsPartialTransversal A I := Iff.rfl

/-- A matroid `M` on `Fin n` is a **positroid** over a linearly ordered field `K` if `M.E = univ`
and `M` is represented by a `M.rank × n` matrix over `K` whose ordered maximal minors are all
nonnegative. -/
def IsPositroid {n : ℕ} (M : _root_.Matroid (Fin n)) (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : Prop :=
  M.E = Set.univ ∧
  ∃ (A : Matrix (Fin M.rank) (Fin n) K),
    M = vectorMatroid K (fun j i ↦ A i j) Set.univ ∧
    ∀ (c : Fin M.rank → Fin n), StrictMono c → 0 ≤ (A.submatrix id c).det

scoped macro:max m:term:max noWs ".IsPositroid" : term =>
  `(Papers.arxiv_2303_04113.Matroid.IsPositroid $m)

end TransversalAndPositroid

section PanhandleMatroid

/-- Interval set family on `Fin n` indexed by `Fin k` defining `Matroid.panhandleMatroid k r n`:
the first `k - 1` sets equal `{j : Fin n | j.val < r}` and the last set equals `Set.univ`. -/
def panhandleFamily (k r n : ℕ) (i : Fin k) : Set (Fin n) :=
  if i.val + 1 < k then {j : Fin n | j.val < r} else Set.univ

/-- Definitional unfolding of `Matroid.panhandleFamily`. -/
theorem panhandleFamily_def (k r n : ℕ) (i : Fin k) :
    panhandleFamily k r n i =
      if i.val + 1 < k then {j : Fin n | j.val < r} else Set.univ := rfl

lemma panhandleFamily_of_lt {k r n : ℕ} {i : Fin k} (hi : i.val + 1 < k) :
    panhandleFamily k r n i = {j : Fin n | j.val < r} := ite_eq_left hi

lemma panhandleFamily_of_not_lt {k r n : ℕ} {i : Fin k} (hi : ¬ i.val + 1 < k) :
    panhandleFamily k r n i = Set.univ := ite_eq_right hi

@[simp, grind =]
theorem mem_panhandleFamily_iff {k r n : ℕ} {i : Fin k} {j : Fin n} :
    j ∈ panhandleFamily k r n i ↔ (i.val + 1 < k → j.val < r) := by
  by_cases hi : i.val + 1 < k <;> simp [panhandleFamily_def, hi]

/-- Decidable membership in `Matroid.panhandleFamily k r n i`. -/
instance instDecidablePredPanhandleFamily (k r n : ℕ) (i : Fin k) :
    DecidablePred (· ∈ panhandleFamily k r n i) := fun _ ↦
  decidable_of_iff (i.val + 1 < k → _) mem_panhandleFamily_iff.symm

/-- Every set in `Matroid.panhandleFamily k r n` is order-connected in `Fin n`. -/
theorem ordConnected_panhandleFamily (k r n : ℕ) (i : Fin k) :
    (panhandleFamily k r n i).OrdConnected := by
  by_cases hi : i.val + 1 < k
  · rw [panhandleFamily_of_lt hi]
    exact ⟨fun _ _ _ hb _ hc ↦ lt_of_le_of_lt (Fin.le_def.mp hc.2) hb⟩
  · rw [panhandleFamily_of_not_lt hi]; exact Set.ordConnected_univ

/-- **Panhandle matroid** `\mathrm{Pan}_{k, r, n}` on `Fin n`, realized as the transversal matroid
of `Matroid.panhandleFamily k r n` on ground set `Set.univ`. -/
def panhandleMatroid (k r n : ℕ) : Matroid (Fin n) :=
  transversalMatroid Set.univ (panhandleFamily k r n)

/-- Definitional unfolding of `Matroid.panhandleMatroid`. -/
theorem panhandleMatroid_def (k r n : ℕ) :
    panhandleMatroid k r n = transversalMatroid Set.univ (panhandleFamily k r n) := rfl

@[simp, grind =]
theorem panhandleMatroid_ground (k r n : ℕ) : (panhandleMatroid k r n).E = Set.univ := rfl

/-- Every panhandle matroid `Matroid.panhandleMatroid k r n` is finite. -/
instance instFinitePanhandleMatroid (k r n : ℕ) : (panhandleMatroid k r n).Finite :=
  ⟨Set.finite_univ⟩

private lemma ncard_inter_lt_add_ge_eq {n : ℕ} (S : Set (Fin n)) (r : ℕ) :
    (S ∩ {j : Fin n | j.val < r}).ncard + (S ∩ {j : Fin n | r ≤ j.val}).ncard = S.ncard := by
  have hdj : Disjoint (S ∩ {j : Fin n | j.val < r}) (S ∩ {j : Fin n | r ≤ j.val}) :=
    Set.disjoint_left.mpr fun j hj₁ hj₂ ↦
      not_lt_of_ge (Set.mem_ofPred_eq.mp hj₂.2) (Set.mem_ofPred_eq.mp hj₁.2)
  have hun : (S ∩ {j : Fin n | j.val < r}) ∪ (S ∩ {j : Fin n | r ≤ j.val}) = S := by
    ext j; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hj ↦
      (lt_or_ge j.val r).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩)⟩
  rw [← Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), hun]

private lemma ncard_fin_lt_eq_min (r n : ℕ) :
    ({j : Fin n | j.val < r} : Set (Fin n)).ncard = min r n := by
  have hcoe : ({j : Fin n | j.val < r} : Set (Fin n)) =
      ((Finset.univ.filter fun j : Fin n ↦ j.val < r) : Set (Fin n)) := by ext j; simp
  rw [hcoe, Set.ncard_coe_finset]
  exact Finset.card_bij (fun j _ ↦ j.val)
    (fun j hj ↦ Finset.mem_range.mpr (lt_min (Finset.mem_filter.mp hj).2 j.isLt))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans_le (min_le_right r n)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_range.mp hm).trans_le (min_le_left r n)⟩, rfl⟩) |>.trans (Finset.card_range _)

private lemma ncard_fin_ge_eq_sub (r n : ℕ) :
    ({j : Fin n | r ≤ j.val} : Set (Fin n)).ncard = n - r := by
  have htot := ncard_inter_lt_add_ge_eq (Set.univ : Set (Fin n)) r
  simp only [Set.univ_inter, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
    ncard_fin_lt_eq_min] at htot; omega

/-- Independence characterization for `Matroid.panhandleMatroid k r n`: a subset `I : Set (Fin n)`
is independent if and only if `I.ncard ≤ k` and `I` contains at most one element with index at
least `r`. -/
@[simp, grind =]
theorem panhandleMatroid_indep_iff {k r n : ℕ} {I : Set (Fin n)} :
    (panhandleMatroid k r n).Indep I ↔
      I.ncard ≤ k ∧ (I ∩ {j : Fin n | r ≤ j.val}).ncard ≤ 1 := by
  classical
  rw [panhandleMatroid_def, transversalMatroid_indep_iff, and_iff_right (subset_univ I),
    isPartialTransversal_def]
  constructor
  · rintro ⟨f, hf_inj, hf_mem⟩
    have hcard : I.ncard ≤ k := by
      have hle := Nat.card_le_card_of_injective f hf_inj
      rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hsub : (I ∩ {j : Fin n | r ≤ j.val}).Subsingleton := fun a ha b hb ↦ by
      have ha' := mem_panhandleFamily_iff.mp (hf_mem ⟨a, ha.1⟩)
      have hb' := mem_panhandleFamily_iff.mp (hf_mem ⟨b, hb.1⟩)
      have hfa : ¬ (f ⟨a, ha.1⟩).val + 1 < k := fun hlt ↦
        not_lt_of_ge (Set.mem_ofPred_eq.mp ha.2) (ha' hlt)
      have hfb : ¬ (f ⟨b, hb.1⟩).val + 1 < k := fun hlt ↦
        not_lt_of_ge (Set.mem_ofPred_eq.mp hb.2) (hb' hlt)
      have heq : f ⟨a, ha.1⟩ = f ⟨b, hb.1⟩ := Fin.ext (by
        have := (f ⟨a, ha.1⟩).isLt; have := (f ⟨b, hb.1⟩).isLt; omega)
      exact congr_arg Subtype.val (hf_inj heq)
    exact ⟨hcard, (Set.ncard_le_one (Set.toFinite _)).mpr hsub⟩
  · rintro ⟨hcard, htail⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hI0 : I = ∅ := (Set.ncard_eq_zero (Set.toFinite I)).mp (Nat.le_zero.mp hcard)
      subst hI0; exact ⟨fun x ↦ x.2.elim, fun x ↦ x.2.elim, fun x ↦ x.2.elim⟩
    · let IL : Finset (Fin n) := (Set.toFinite (I ∩ {j : Fin n | j.val < r})).toFinset
      have hIL_mem : ∀ x : Fin n, x ∈ IL ↔ x ∈ I ∧ x.val < r := fun x ↦ by simp [IL]
      have hIL_card : IL.card = (I ∩ {j : Fin n | j.val < r}).ncard := by
        rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      have hsum := ncard_inter_lt_add_ge_eq I r
      let eL : IL ≃ Fin IL.card := IL.equivFin
      by_cases htail0 : (I ∩ {j : Fin n | r ≤ j.val}).ncard = 0
      · have hIL_le : IL.card ≤ k := by omega
        have hI_sub : ∀ x ∈ I, x.val < r := fun x hx ↦ by_contra fun hge ↦ by
          have hemp := (Set.ncard_eq_zero (Set.toFinite _)).mp htail0
          exact Set.notMem_empty x (hemp ▸ ⟨hx, le_of_not_gt hge⟩)
        let gL : I → Fin IL.card := fun x ↦ eL ⟨x.1, (hIL_mem x.1).mpr ⟨x.2, hI_sub x.1 x.2⟩⟩
        refine ⟨fun x ↦ ⟨(gL x).val, lt_of_lt_of_le (gL x).isLt hIL_le⟩, fun x y hxy ↦ ?_,
          fun x ↦ mem_panhandleFamily_iff.mpr fun _ ↦ hI_sub x.1 x.2⟩
        have hv : (gL x).val = (gL y).val := congr_arg (Fin.val : Fin k → ℕ) hxy
        exact Subtype.ext (congr_arg (Subtype.val : IL → Fin n) (eL.injective (Fin.ext hv)))
      · have htail1 : (I ∩ {j : Fin n | r ≤ j.val}).ncard = 1 := by omega
        have hIL_lt : IL.card ≤ k - 1 := by omega
        obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp htail1
        let f : I → Fin k := fun x ↦
          if hlt : x.1.val < r then
            ⟨(eL ⟨x.1, (hIL_mem x.1).mpr ⟨x.2, hlt⟩⟩).val, by
              have := (eL ⟨x.1, (hIL_mem x.1).mpr ⟨x.2, hlt⟩⟩).isLt; omega⟩
          else ⟨k - 1, by omega⟩
        refine ⟨f, fun x y hxy ↦ ?_, fun x ↦ ?_⟩
        · dsimp only [f] at hxy
          split_ifs at hxy with hx hy hy
          · have hv : (eL ⟨x.1, (hIL_mem x.1).mpr ⟨x.2, hx⟩⟩).val =
                (eL ⟨y.1, (hIL_mem y.1).mpr ⟨y.2, hy⟩⟩).val :=
              congr_arg (Fin.val : Fin k → ℕ) hxy
            exact Subtype.ext (congr_arg (Subtype.val : IL → Fin n) (eL.injective (Fin.ext hv)))
          · have hlt := (eL ⟨x.1, (hIL_mem x.1).mpr ⟨x.2, hx⟩⟩).isLt
            have hv := congr_arg Fin.val hxy; dsimp only at hv; omega
          · have hlt := (eL ⟨y.1, (hIL_mem y.1).mpr ⟨y.2, hy⟩⟩).isLt
            have hv := congr_arg Fin.val hxy; dsimp only at hv; omega
          · have hxu : x.1 = u₀ := Set.mem_singleton_iff.mp (hu₀_eq ▸ ⟨x.2, le_of_not_gt hx⟩)
            have hyu : y.1 = u₀ := Set.mem_singleton_iff.mp (hu₀_eq ▸ ⟨y.2, le_of_not_gt hy⟩)
            exact Subtype.ext (hxu.trans hyu.symm)
        · rw [mem_panhandleFamily_iff]; dsimp only [f]
          split_ifs with hx
          · exact fun _ ↦ hx
          · intro hlt; dsimp only at hlt; omega

/-- Subset rank formula for `Matroid.panhandleMatroid k r n`. -/
theorem panhandleMatroid_rk_eq (k r n : ℕ) (S : Set (Fin n)) :
    (panhandleMatroid k r n).rk S =
      min ((S ∩ {j : Fin n | j.val < r}).ncard + min (S ∩ {j : Fin n | r ≤ j.val}).ncard 1) k := by
  obtain ⟨I, hI⟩ := (panhandleMatroid k r n).exists_isBasis S
  obtain ⟨hIcard, hItail⟩ := panhandleMatroid_indep_iff.mp hI.indep
  refine le_antisymm ?_ ?_
  · rw [hI.rk_eq_ncard]
    refine le_min ?_ hIcard
    rw [← ncard_inter_lt_add_ge_eq I r]
    exact Nat.add_le_add
      (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hI.subset) (Set.toFinite _))
      (le_min (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hI.subset) (Set.toFinite _))
        hItail)
  · set m := min ((S ∩ {j : Fin n | j.val < r}).ncard +
      min (S ∩ {j : Fin n | r ≤ j.val}).ncard 1) k
    by_cases hmL : m ≤ (S ∩ {j : Fin n | j.val < r}).ncard
    · obtain ⟨J, hJsub, hJcard⟩ := Set.exists_subset_card_eq (s := S ∩ {j : Fin n | j.val < r}) hmL
      have hJind : (panhandleMatroid k r n).Indep J := by
        refine panhandleMatroid_indep_iff.mpr ⟨hJcard.trans_le (min_le_right _ k), ?_⟩
        rw [show J ∩ {j : Fin n | r ≤ j.val} = ∅ by
          ext x; exact ⟨fun ⟨hxJ, hge⟩ ↦
            absurd (Set.mem_ofPred_eq.mp (hJsub hxJ).2) (not_lt_of_ge (Set.mem_ofPred_eq.mp hge)),
            False.elim⟩, Set.ncard_empty]
        exact Nat.zero_le 1
      have hle := hJind.rk_eq_ncard.symm.trans_le
        ((panhandleMatroid k r n).rk_mono (hJsub.trans Set.inter_subset_left))
      rwa [hJcard] at hle
    · have hm_eq : m = (S ∩ {j : Fin n | j.val < r}).ncard + 1 := by omega
      have htail_pos : 1 ≤ (S ∩ {j : Fin n | r ≤ j.val}).ncard := by omega
      obtain ⟨u, hu⟩ := (Set.ncard_pos (Set.toFinite _)).mp htail_pos
      let J : Set (Fin n) := insert u (S ∩ {j : Fin n | j.val < r})
      have hu_not : u ∉ S ∩ {j : Fin n | j.val < r} := fun h ↦
        not_lt_of_ge (Set.mem_ofPred_eq.mp hu.2) (Set.mem_ofPred_eq.mp h.2)
      have hJcard : J.ncard = m := by
        rw [Set.ncard_insert_of_notMem hu_not (Set.toFinite _), hm_eq]
      have hJind : (panhandleMatroid k r n).Indep J := by
        refine panhandleMatroid_indep_iff.mpr ⟨hJcard.trans_le (min_le_right _ k), ?_⟩
        rw [show J ∩ {j : Fin n | r ≤ j.val} = {u} by
          ext x; simp only [J, mem_inter_iff, mem_insert_iff, mem_ofPred_eq, mem_singleton_iff]
          exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right fun h ↦ not_lt_of_ge h2 h.2,
            fun h ↦ by subst h; exact ⟨Or.inl rfl, hu.2⟩⟩, Set.ncard_singleton]
      have hJS : J ⊆ S := Set.insert_subset hu.1 Set.inter_subset_left
      have hle := hJind.rk_eq_ncard.symm.trans_le ((panhandleMatroid k r n).rk_mono hJS)
      rwa [hJcard] at hle

/-- For `k ≤ r + 1` and `r < n`, the rank of `Matroid.panhandleMatroid k r n` equals `k`. -/
@[simp, grind =]
theorem panhandleMatroid_rank {k r n : ℕ} (hk : k ≤ r + 1) (hr : r < n) :
    (panhandleMatroid k r n).rank = k := by
  rw [← rk_ground, panhandleMatroid_ground, panhandleMatroid_rk_eq, Set.univ_inter,
    Set.univ_inter, ncard_fin_lt_eq_min, ncard_fin_ge_eq_sub, min_eq_left hr.le]
  omega

/-- Basis characterization for `Matroid.panhandleMatroid k r n` when `k ≤ r + 1` and `r < n`:
`B : Set (Fin n)` is a base if and only if `B.ncard = k` and `B` contains at most one element in
`{j : Fin n | r ≤ j.val}`. -/
theorem panhandleMatroid_isBase_iff {k r n : ℕ} (hk : k ≤ r + 1) (hr : r < n)
    {B : Set (Fin n)} :
    (panhandleMatroid k r n).IsBase B ↔
      B.ncard = k ∧ (B ∩ {j : Fin n | r ≤ j.val}).ncard ≤ 1 := by
  constructor
  · intro hB
    exact ⟨hB.ncard_eq_rank.trans (panhandleMatroid_rank hk hr),
      (panhandleMatroid_indep_iff.mp hB.indep).2⟩
  · rintro ⟨hcard, htail⟩
    have hind : (panhandleMatroid k r n).Indep B :=
      panhandleMatroid_indep_iff.mpr ⟨hcard.le, htail⟩
    obtain ⟨B', hB', hBB'⟩ := hind.exists_isBase_superset
    have hEq := Set.eq_of_subset_of_ncard_le hBB'
      (by rw [hB'.ncard_eq_rank, panhandleMatroid_rank hk hr, hcard]) (Set.toFinite B')
    exact hEq ▸ hB'

private lemma isPositroid_of_matrix {n k : ℕ} {M : _root_.Matroid (Fin n)}
    (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hE : M.E = Set.univ) (hrk : M.rank = k)
    (A : Matrix (Fin k) (Fin n) K)
    (hM : M = vectorMatroid K (fun j i ↦ A i j) Set.univ)
    (hdet : ∀ (c : Fin k → Fin n), StrictMono c → 0 ≤ (A.submatrix id c).det) :
    IsPositroid M K := by
  subst hrk
  exact ⟨hE, A, hM, hdet⟩

/-- Every panhandle matroid `Matroid.panhandleMatroid k r n` with `k ≤ r + 1` and `r < n` is a
positroid over every linearly ordered field `K`. -/
theorem isPositroid_panhandleMatroid (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {k r n : ℕ} (hk : k ≤ r + 1) (hr : r < n) :
    (panhandleMatroid k r n).IsPositroid K := by
  classical
  let v : Fin n → K := fun j ↦ if j.val < r then (j.val : K) else 1
  let w : Fin n → K := fun j ↦ if j.val < r then 1 else 0
  let A : Matrix (Fin k) (Fin n) K := Matrix.transpose (Matrix.rectVandermonde v w k)
  have hdet_eq : ∀ c : Fin k → Fin n, (A.submatrix id c).det =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (v (c j) * w (c i) - v (c i) * w (c j)) := by
    intro c
    rw [← Matrix.det_transpose]
    have htr : Matrix.transpose (A.submatrix id c) = Matrix.projVandermonde (v ∘ c) (w ∘ c) := by
      ext i j
      simp [A, Matrix.projVandermonde, Matrix.rectVandermonde]
    rw [htr, Matrix.det_projVandermonde]
    rfl
  have hfac_pos : ∀ {a b : Fin n}, a < b → a.val < r → 0 < v b * w a - v a * w b := by
    intro a b hab ha
    by_cases hb : b.val < r
    · simp only [v, w, ha, hb, ↓reduceIte, mul_one, sub_pos]
      exact Nat.cast_lt.mpr hab
    · simp only [v, w, ha, hb, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_lt_one]
  have hfac_nonneg : ∀ {a b : Fin n}, a < b → 0 ≤ v b * w a - v a * w b := by
    intro a b hab
    by_cases ha : a.val < r
    · exact (hfac_pos hab ha).le
    · have hb : ¬ b.val < r := fun h ↦ ha (lt_trans hab h)
      simp [v, w, ha, hb]
  refine isPositroid_of_matrix K (panhandleMatroid_ground k r n)
    (panhandleMatroid_rank hk hr) A ?_ fun c hc ↦ ?_
  · refine Matroid.ext_indep rfl fun I _ ↦ ?_
    rw [panhandleMatroid_indep_iff, vectorMatroid_indep_iff, and_iff_right (subset_univ I)]
    constructor
    · intro hI
      obtain ⟨B, hB, hIB⟩ := (panhandleMatroid_indep_iff.mpr hI).exists_isBase_superset
      obtain ⟨hBcard, hBtail⟩ := (panhandleMatroid_isBase_iff hk hr).mp hB
      let Bf : Finset (Fin n) := (Set.toFinite B).toFinset
      have hBf_card : Bf.card = k := by
        rw [← Set.ncard_eq_toFinset_card B (Set.toFinite B), hBcard]
      let c : Fin k ↪o Fin n := Bf.orderEmbOfFin hBf_card
      have hc_mem : ∀ t : Fin k, c t ∈ B := fun t ↦
        (Set.Finite.mem_toFinset _).mp (Finset.orderEmbOfFin_mem Bf hBf_card t)
      have hdet_pos : 0 < (A.submatrix id c).det := by
        rw [hdet_eq c]
        refine Finset.prod_pos fun i _ ↦ Finset.prod_pos fun j hj ↦ ?_
        have hij : i < j := Finset.mem_Ioi.mp hj
        have hlt : c i < c j := c.strictMono hij
        have hci : (c i).val < r := by
          by_contra hge
          have hge_i : r ≤ (c i).val := Nat.le_of_not_lt hge
          have hge_j : r ≤ (c j).val := le_trans hge_i hlt.le
          have hsub := (Set.ncard_le_one (Set.toFinite _)).mp hBtail
          have heq := hsub (c i) ⟨hc_mem i, hge_i⟩ (c j) ⟨hc_mem j, hge_j⟩
          exact hlt.ne heq
        exact hfac_pos hlt hci
      have hli_c : LinearIndependent K (fun t : Fin k ↦ fun i : Fin k ↦ A i (c t)) :=
        Matrix.linearIndependent_cols_of_det_ne_zero hdet_pos.ne'
      have hmem_range : ∀ x : I, x.1 ∈ Set.range c := fun x ↦ by
        have hxBf : x.1 ∈ Bf := (Set.Finite.mem_toFinset _).mpr (hIB x.2)
        have hrange := Finset.range_orderEmbOfFin Bf hBf_card
        exact hrange.symm ▸ hxBf
      let g : I → Fin k := fun x ↦ Classical.choose (hmem_range x)
      have hg_spec : ∀ x : I, c (g x) = x.1 := fun x ↦ Classical.choose_spec (hmem_range x)
      have hg_inj : Function.Injective g := fun x₁ x₂ h ↦
        Subtype.ext ((hg_spec x₁).symm.trans ((congr_arg c h).trans (hg_spec x₂)))
      have hfun : (fun x : I ↦ fun i : Fin k ↦ A i x.1) =
          (fun t : Fin k ↦ fun i : Fin k ↦ A i (c t)) ∘ g :=
        funext fun x ↦ funext fun i ↦ by simp [hg_spec x]
      rw [hfun]
      exact hli_c.comp g hg_inj
    · intro hli
      have hcard : I.ncard ≤ k := by
        have h := hli.fintype_card_le_finrank
        rw [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at h
        exact h
      refine ⟨hcard, (Set.ncard_le_one (Set.toFinite _)).mpr fun a ha b hb ↦ ?_⟩
      have hna : ¬ a.val < r := not_lt_of_ge (Set.mem_ofPred_eq.mp ha.2)
      have hnb : ¬ b.val < r := not_lt_of_ge (Set.mem_ofPred_eq.mp hb.2)
      have hcol : (fun i : Fin k ↦ A i a) = (fun i : Fin k ↦ A i b) := by
        funext i
        simp [A, Matrix.transpose_apply, Matrix.rectVandermonde_apply, v, w, hna, hnb]
      exact congr_arg Subtype.val (hli.injective (a₁ := ⟨a, ha.1⟩) (a₂ := ⟨b, hb.1⟩) hcol)
  · rw [hdet_eq c]
    exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j hj ↦
      hfac_nonneg (hc (Finset.mem_Ioi.mp hj))

/-- **Panhandle matroid base polytope characterization**: for `k ≤ r + 1` and `r < n`, the base
polytope of `Matroid.panhandleMatroid k r n` consists of all `x ∈ [0, 1]^n` with total sum `k`
whose last `n - r` coordinates sum to at most `1`. -/
theorem basePolytope_panhandleMatroid {k r n : ℕ} (hk : k ≤ r + 1) (hr : r < n) :
    (panhandleMatroid k r n).basePolytope =
      {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧
        ∑ i : Fin n, x i = (k : ℝ) ∧ ∑ i : Fin n with r ≤ i.val, x i ≤ 1} := by
  ext x; rw [mem_basePolytope_iff, panhandleMatroid_rank hk hr]; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, hsum, hrk⟩; refine ⟨h0, fun i ↦ ?_, hsum, ?_⟩
    · have h1 := hrk {i}
      rw [Finset.sum_singleton, Finset.coe_singleton, panhandleMatroid_rk_eq] at h1
      have hle1 : min (({i} ∩ {j : Fin n | j.val < r}).ncard +
          min ({i} ∩ {j : Fin n | r ≤ j.val}).ncard 1) k ≤ 1 := by
        have htot := ncard_inter_lt_add_ge_eq ({i} : Set (Fin n)) r
        rw [Set.ncard_singleton] at htot; omega
      exact h1.trans (by exact_mod_cast hle1)
    · let Uf : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ r ≤ i.val
      have hrkU : (panhandleMatroid k r n).rk (Uf : Set (Fin n)) ≤ 1 := by
        rw [panhandleMatroid_rk_eq, show (Uf : Set (Fin n)) ∩ {j : Fin n | j.val < r} = ∅ by
          ext j; simp only [Uf, Finset.coe_filter, Finset.mem_univ, true_and, mem_inter_iff,
            mem_ofPred_eq, mem_empty_iff_false, iff_false]; omega, Set.ncard_empty, zero_add]
        omega
      exact (hrk Uf).trans (by exact_mod_cast hrkU)
  · rintro ⟨h0, h1, hsum, htail⟩; refine ⟨h0, hsum, fun S ↦ ?_⟩
    rw [panhandleMatroid_rk_eq, Nat.cast_min, Nat.cast_add, Nat.cast_min, Nat.cast_one]
    refine le_min ?_ ((Finset.sum_le_univ_sum_of_nonneg h0).trans_eq hsum)
    let SL : Finset (Fin n) := S.filter fun i ↦ i.val < r
    let SU : Finset (Fin n) := S.filter fun i ↦ r ≤ i.val
    have hsplit : ∑ i ∈ S, x i = ∑ i ∈ SL, x i + ∑ i ∈ SU, x i := by
      have hdj : Disjoint SL SU := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        not_lt_of_ge (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₁).2
      have hun : SL ∪ SU = S := by
        ext i; simp only [SL, SU, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h ↦ h.elim And.left And.left, fun hi ↦
          (lt_or_ge i.val r).elim (fun h ↦ Or.inl ⟨hi, h⟩) (fun h ↦ Or.inr ⟨hi, h⟩)⟩
      rw [← Finset.sum_union hdj, hun]
    rw [hsplit]; refine add_le_add ?_ ?_
    · rw [show (S : Set (Fin n)) ∩ {j : Fin n | j.val < r} = (SL : Set (Fin n)) by ext i; simp [SL],
        Set.ncard_coe_finset]
      exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by simp)
    · rw [show (S : Set (Fin n)) ∩ {j : Fin n | r ≤ j.val} = (SU : Set (Fin n)) by ext i; simp [SU],
        Set.ncard_coe_finset]
      by_cases hSU : SU.Nonempty
      · rw [min_eq_right (by exact_mod_cast hSU.card_pos : (1 : ℝ) ≤ SU.card)]
        exact (Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩)
          fun i _ _ ↦ h0 i).trans htail
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSU]; simp

/-- At `r = n - 1`, `Matroid.panhandleMatroid k (n - 1) n` coincides unconditionally with the
uniform matroid `Matroid.unif k n`. -/
theorem panhandleMatroid_sub_one_eq_unif (k n : ℕ) :
    panhandleMatroid k (n - 1) n = Matroid.unif k n := by
  refine Matroid.ext_indep (by simp) fun I _ ↦ ?_
  rw [panhandleMatroid_indep_iff, unif_def, unifOn_indep_iff, and_iff_right (subset_univ I),
    ← (Set.toFinite I).cast_ncard_eq, Nat.cast_le]
  have hsub : (I ∩ {j : Fin n | n - 1 ≤ j.val}).Subsingleton := fun a ha b hb ↦ Fin.ext (by
    have := a.isLt; have := b.isLt
    have := Set.mem_ofPred_eq.mp ha.2; have := Set.mem_ofPred_eq.mp hb.2; omega)
  exact and_iff_left ((Set.ncard_le_one (Set.toFinite _)).mpr hsub)

/-- At `r = n - 1` and `k ≤ n`, the base polytope of `Matroid.panhandleMatroid k (n - 1) n` equals
the hypersimplex `Matroid.hypersimplex (Fin n) k`. -/
theorem basePolytope_panhandleMatroid_sub_one {k n : ℕ} (hk : k ≤ n) :
    (panhandleMatroid k (n - 1) n).basePolytope = Matroid.hypersimplex (Fin n) k := by
  rw [panhandleMatroid_sub_one_eq_unif, basePolytope_unif_eq_hypersimplex hk]

/-- Every panhandle matroid `Matroid.panhandleMatroid k r n` with `1 ≤ k`, `k ≤ r`, and `r < n`
is `2`-connected (`Matroid.Connected`). -/
theorem panhandleMatroid_connected {k r n : ℕ} (hk_pos : 1 ≤ k) (hkr : k ≤ r) (hr : r < n) :
    (panhandleMatroid k r n).Connected := by
  classical
  rw [connected_iff_forall_tutteConn_pos]
  intro X _ hXne hXcne
  rw [tutteConn_def, panhandleMatroid_ground, panhandleMatroid_rank (by omega) hr,
    panhandleMatroid_rk_eq, panhandleMatroid_rk_eq]
  have hX_pos : 1 ≤ X.ncard := (Set.ncard_pos (Set.toFinite X)).mpr hXne
  have hXc_pos : 1 ≤ (Set.univ \ X).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hXcne
  have hX_sum := ncard_inter_lt_add_ge_eq X r
  have hXc_sum := ncard_inter_lt_add_ge_eq (Set.univ \ X) r
  have hsplit_tot : ∀ P : Set (Fin n),
      (X ∩ P).ncard + ((Set.univ \ X) ∩ P).ncard = P.ncard := fun P ↦ by
    have hdj : Disjoint (X ∩ P) ((Set.univ \ X) ∩ P) :=
      Set.disjoint_left.mpr fun j hj₁ hj₂ ↦ hj₂.1.2 hj₁.1
    have hun : (X ∩ P) ∪ ((Set.univ \ X) ∩ P) = P := by
      ext j; simp only [mem_union, mem_inter_iff, mem_sdiff, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim And.right And.right, fun hj ↦
        if hjX : j ∈ X then Or.inl ⟨hjX, hj⟩ else Or.inr ⟨hjX, hj⟩⟩
    rw [← Set.ncard_union_eq hdj (Set.toFinite _) (Set.toFinite _), hun]
  have hL_tot := hsplit_tot {j : Fin n | j.val < r}
  have hU_tot := hsplit_tot {j : Fin n | r ≤ j.val}
  rw [ncard_fin_lt_eq_min, min_eq_left hr.le] at hL_tot; rw [ncard_fin_ge_eq_sub] at hU_tot
  omega

/-- For `1 ≤ k`, `k ≤ r`, and `r < n`, the affine dimension of the base polytope of
`Matroid.panhandleMatroid k r n` equals `n - 1`. -/
theorem basePolytopeDim_panhandleMatroid {k r n : ℕ} (hk_pos : 1 ≤ k) (hkr : k ≤ r)
    (hr : r < n) :
    (panhandleMatroid k r n).basePolytopeDim = n - 1 := by
  have hconn := panhandleMatroid_connected hk_pos hkr hr
  simpa [panhandleMatroid_ground, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] using
    @basePolytopeDim_eq_card_sub_one_of_connected (Fin n) (panhandleMatroid k r n) _ hconn

/-- Connectedness of `Matroid.panhandleMatroid k (n - 2) n` for `3 ≤ n` and `1 ≤ k ≤ n - 2`. -/
theorem panhandleMatroid_sub_two_connected {k n : ℕ} (hn : 3 ≤ n) (hk_pos : 1 ≤ k)
    (hk : k ≤ n - 2) : (panhandleMatroid k (n - 2) n).Connected :=
  panhandleMatroid_connected hk_pos hk (by omega)

/-- For `3 ≤ n` and `1 ≤ k ≤ n - 2`, the base polytope of `Matroid.panhandleMatroid k (n - 2) n`
has affine dimension `n - 1`. -/
theorem basePolytopeDim_panhandleMatroid_sub_two {k n : ℕ} (hn : 3 ≤ n) (hk_pos : 1 ≤ k)
    (hk : k ≤ n - 2) : (panhandleMatroid k (n - 2) n).basePolytopeDim = n - 1 :=
  basePolytopeDim_panhandleMatroid hk_pos hk (by omega)

private lemma mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff {n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → ℝ} :
    x ∈ (panhandleMatroid (n - 1) (n - 2) n).basePolytope ↔
      (∀ i : Fin n, i.val < n - 2 → x i = 1) ∧
      0 ≤ x ⟨n - 2, by omega⟩ ∧ 0 ≤ x ⟨n - 1, by omega⟩ ∧
      x ⟨n - 2, by omega⟩ + x ⟨n - 1, by omega⟩ = 1 := by
  rw [basePolytope_panhandleMatroid (by omega) (by omega)]; simp only [Set.mem_ofPred_eq]
  let e₁ : Fin n := ⟨n - 2, by omega⟩; let e₂ : Fin n := ⟨n - 1, by omega⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp only [e₁, e₂] at this; omega
  have hfilter_ge : (Finset.univ.filter fun i : Fin n ↦ n - 2 ≤ i.val) = {e₁, e₂} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff, e₁, e₂]; have := i.isLt; omega
  have hsum_split : ∀ y : Fin n → ℝ,
      ∑ i : Fin n, y i = (∑ i : Fin n with i.val < n - 2, y i) + (y e₁ + y e₂) := fun y ↦ by
    have hdj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < n - 2)
        (Finset.univ.filter fun i : Fin n ↦ n - 2 ≤ i.val) :=
      Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
        not_lt_of_ge (Finset.mem_filter.mp hi₂).2 (Finset.mem_filter.mp hi₁).2
    have hun : (Finset.univ.filter fun i : Fin n ↦ i.val < n - 2) ∪
        (Finset.univ.filter fun i : Fin n ↦ n - 2 ≤ i.val) = Finset.univ := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_or_ge i.val (n - 2)
    conv_lhs => rw [← hun]
    rw [Finset.sum_union hdj, hfilter_ge, Finset.sum_pair he12]
  have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.val < n - 2).card = n - 2 := by
    have h := ncard_fin_lt_eq_min (n - 2) n
    rw [show ({j : Fin n | j.val < n - 2} : Set (Fin n)) =
      ((Finset.univ.filter fun i : Fin n ↦ i.val < n - 2) : Set (Fin n)) by ext j; simp,
      Set.ncard_coe_finset, min_eq_left (by omega)] at h
    exact h
  constructor
  · rintro ⟨h0, h1, hsum, htail⟩
    rw [hfilter_ge, Finset.sum_pair he12] at htail; rw [hsum_split x] at hsum
    have hlt_le : ∑ i : Fin n with i.val < n - 2, x i ≤ ((n - 2 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by simp [hcard_lt])
    have hn1_cast : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
      rw [show n - 1 = (n - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
    have hlt_eq : ∑ i : Fin n with i.val < n - 2, x i = ((n - 2 : ℕ) : ℝ) := by linarith
    refine ⟨fun i hi ↦ ?_, h0 e₁, h0 e₂, by linarith⟩
    by_contra hne
    have hlt_sum : ∑ j : Fin n with j.val < n - 2, x j <
        ∑ _j : Fin n with _j.val < n - 2, (1 : ℝ) :=
      Finset.sum_lt_sum (fun j _ ↦ h1 j)
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, lt_of_le_of_ne (h1 i) hne⟩
    simp only [Finset.sum_const, hcard_lt, nsmul_eq_mul, mul_one] at hlt_sum; linarith
  · rintro ⟨hones, he1, he2, hpair⟩
    have hsum_lt : ∑ i : Fin n with i.val < n - 2, x i = ((n - 2 : ℕ) : ℝ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ hones i (Finset.mem_filter.mp hi).2]; simp [hcard_lt]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
    · by_cases hi : i.val < n - 2
      · rw [hones i hi]; exact zero_le_one
      · rcases (by have := i.isLt; simp only [Fin.ext_iff, e₁, e₂]; omega :
          i = e₁ ∨ i = e₂) with rfl | rfl <;> assumption
    · by_cases hi : i.val < n - 2
      · rw [hones i hi]
      · rcases (by have := i.isLt; simp only [Fin.ext_iff, e₁, e₂]; omega :
          i = e₁ ∨ i = e₂) with rfl | rfl <;> linarith
    · rw [hsum_split x, hsum_lt]
      change ((n - 2 : ℕ) : ℝ) + (x ⟨n - 2, _⟩ + x ⟨n - 1, _⟩) = ((n - 1 : ℕ) : ℝ)
      rw [hpair, show n - 1 = (n - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]
    · rw [hfilter_ge, Finset.sum_pair he12]; exact hpair.le

/-- At the boundary rank `k = n - 1` (`2 ≤ n`), the base polytope of
`Matroid.panhandleMatroid (n - 1) (n - 2) n` has affine dimension `1`. -/
theorem basePolytopeDim_panhandleMatroid_sub_one_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (panhandleMatroid (n - 1) (n - 2) n).basePolytopeDim = 1 := by
  let e₁ : Fin n := ⟨n - 2, by omega⟩; let e₂ : Fin n := ⟨n - 1, by omega⟩
  have he12 : e₁ ≠ e₂ := fun h ↦ by have := congr_arg Fin.val h; dsimp only [e₁, e₂] at this; omega
  let v₀ : Fin n → ℝ := Pi.single e₁ 1 - Pi.single e₂ 1
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have h1 := congr_fun h e₁; simp [v₀, Pi.single_eq_of_ne he12] at h1
  suffices hspan : vectorSpan ℝ (panhandleMatroid (n - 1) (n - 2) n).basePolytope = ℝ ∙ v₀ by
    rw [basePolytopeDim_def, hspan, finrank_span_singleton hv₀_ne]
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨x, hx, y, hy, rfl⟩
    obtain ⟨hx1, _, _, hxp⟩ := (mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn).mp hx
    obtain ⟨hy1, _, _, hyp⟩ := (mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn).mp hy
    refine Submodule.mem_span_singleton.mpr ⟨x e₁ - y e₁, ?_⟩
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, vsub_eq_sub, smul_eq_mul, v₀, Pi.single_apply,
      mul_sub, mul_ite, mul_one, mul_zero]
    by_cases hi : i.val < n - 2
    · have hne1 : i ≠ e₁ := fun h ↦ by subst h; dsimp only [e₁] at hi; omega
      have hne2 : i ≠ e₂ := fun h ↦ by subst h; dsimp only [e₂] at hi; omega
      simp [hx1 i hi, hy1 i hi, hne1, hne2]
    · rcases (by have := i.isLt; simp only [Fin.ext_iff, e₁, e₂]; omega :
        i = e₁ ∨ i = e₂) with rfl | rfl
      · simp [he12]
      · simp only [he12.symm, ↓reduceIte, zero_sub]
        have hxp' : x e₁ + x e₂ = 1 := hxp; have hyp' : y e₁ + y e₂ = 1 := hyp; linarith
  · rw [Submodule.span_singleton_le_iff_mem]
    let x₁ : Fin n → ℝ := fun i ↦ if i = e₂ then 0 else 1
    let x₂ : Fin n → ℝ := fun i ↦ if i = e₁ then 0 else 1
    have hx₁ : x₁ ∈ (panhandleMatroid (n - 1) (n - 2) n).basePolytope := by
      rw [mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn]
      change (∀ i : Fin n, i.val < n - 2 → x₁ i = 1) ∧ 0 ≤ x₁ e₁ ∧ 0 ≤ x₁ e₂ ∧ x₁ e₁ + x₁ e₂ = 1
      exact ⟨fun i hi ↦ ite_eq_right fun h ↦ by subst h; dsimp only [e₂] at hi; omega,
        by simp [x₁, he12], by simp [x₁], by simp [x₁, he12]⟩
    have hx₂ : x₂ ∈ (panhandleMatroid (n - 1) (n - 2) n).basePolytope := by
      rw [mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn]
      change (∀ i : Fin n, i.val < n - 2 → x₂ i = 1) ∧ 0 ≤ x₂ e₁ ∧ 0 ≤ x₂ e₂ ∧ x₂ e₁ + x₂ e₂ = 1
      exact ⟨fun i hi ↦ ite_eq_right fun h ↦ by subst h; dsimp only [e₁] at hi; omega,
        by simp [x₂], by simp [x₂, he12.symm], by simp [x₂, he12.symm]⟩
    have hdiff : x₁ -ᵥ x₂ = v₀ := by
      ext i; simp only [vsub_eq_sub, Pi.sub_apply, x₁, x₂, v₀, Pi.single_apply]
      by_cases h1 : i = e₁
      · subst h1; simp [he12]
      · by_cases h2 : i = e₂
        · subst h2; simp [he12.symm]
        · simp [h1, h2]
    exact hdiff ▸ vsub_mem_vectorSpan ℝ hx₁ hx₂

/-- At the boundary rank `k = n - 1` (`2 ≤ n`), the Ehrhart counting function of
`Matroid.panhandleMatroid (n - 1) (n - 2) n` equals `t + 1` for every `t : ℕ`. -/
theorem ehrhartCount_panhandleMatroid_sub_one_sub_two {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (panhandleMatroid (n - 1) (n - 2) n).ehrhartCount t = t + 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [ehrhartCount_def]
    let e₁ : Fin n := ⟨n - 2, by omega⟩; let e₂ : Fin n := ⟨n - 1, by omega⟩
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    let S : Set (Fin n → ℤ) :=
      {z | ∃ x ∈ (panhandleMatroid (n - 1) (n - 2) n).basePolytope,
        ∀ i, (z i : ℝ) = (t : ℝ) * x i}
    let xOf : Fin (t + 1) → (Fin n → ℝ) := fun m i ↦
      if i.val < n - 2 then 1
      else if i = e₁ then (m.val : ℝ) / (t : ℝ) else ((t - m.val : ℕ) : ℝ) / (t : ℝ)
    let zOf : Fin (t + 1) → (Fin n → ℤ) := fun m i ↦
      if i.val < n - 2 then (t : ℤ)
      else if i = e₁ then (m.val : ℤ) else ((t - m.val : ℕ) : ℤ)
    have he1_nlt : ¬ e₁.val < n - 2 := by dsimp only [e₁]; omega
    have he2_nlt : ¬ e₂.val < n - 2 := by dsimp only [e₂]; omega
    have he21 : e₂ ≠ e₁ := fun h ↦ by
      have := congr_arg Fin.val h; dsimp only [e₁, e₂] at this; omega
    have hsumZ : ∀ z ∈ S, 0 ≤ z e₁ ∧ 0 ≤ z e₂ ∧ z e₁ + z e₂ = (t : ℤ) := by
      rintro z ⟨x, hx, hzx⟩
      obtain ⟨_, hx1, hx2, hxp⟩ :=
        (mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn).mp hx
      refine ⟨by exact_mod_cast (hzx e₁ ▸ mul_nonneg ht_pos.le hx1),
        by exact_mod_cast (hzx e₂ ▸ mul_nonneg ht_pos.le hx2),
        Int.cast_injective (α := ℝ) (by
          push_cast; rw [hzx e₁, hzx e₂, ← mul_add]
          change (t : ℝ) * (x e₁ + x e₂) = t; rw [hxp, mul_one])⟩
    let φ : Fin (t + 1) ≃ S :=
      { toFun := fun m ↦ ⟨zOf m, xOf m, by
          rw [mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn]
          change (∀ i : Fin n, i.val < n - 2 → xOf m i = 1) ∧
            0 ≤ xOf m e₁ ∧ 0 ≤ xOf m e₂ ∧ xOf m e₁ + xOf m e₂ = 1
          have hx1 : xOf m e₁ = (m.val : ℝ) / (t : ℝ) := by simp [xOf, he1_nlt]
          have hx2 : xOf m e₂ = ((t - m.val : ℕ) : ℝ) / (t : ℝ) := by simp [xOf, he2_nlt, he21]
          refine ⟨fun i hi ↦ ite_eq_left hi, hx1 ▸ by positivity, hx2 ▸ by positivity, ?_⟩
          rw [hx1, hx2, ← add_div, div_eq_one_iff_eq ht_pos.ne', ← Nat.cast_add,
            Nat.add_sub_of_le (Nat.le_of_lt_succ m.isLt)],
          fun i ↦ by dsimp only [zOf, xOf]; split_ifs <;> simp [mul_div_cancel₀ _ ht_pos.ne']⟩
        invFun := fun z ↦ ⟨(z.1 e₁).toNat, by obtain ⟨hz1, hz2, hzsum⟩ := hsumZ z.1 z.2; omega⟩
        left_inv := fun m ↦ Fin.ext (by simp [zOf, he1_nlt])
        right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
          obtain ⟨hz1, _, hzsum⟩ := hsumZ z.1 z.2
          obtain ⟨x, hx, hzx⟩ := z.2
          obtain ⟨hx_lt, _⟩ := (mem_basePolytope_panhandleMatroid_sub_one_sub_two_iff hn).mp hx
          dsimp only [zOf]
          by_cases hi : i.val < n - 2
          · simp only [hi, ↓reduceIte]
            exact Int.cast_injective (α := ℝ) (by simp [hzx i, hx_lt i hi])
          · simp only [hi, ↓reduceIte]
            by_cases hi1 : i = e₁
            · subst hi1; simp [Int.toNat_of_nonneg hz1]
            · have hi2 : i = e₂ := by
                have := i.isLt; simp only [Fin.ext_iff, e₁, e₂] at hi1 ⊢; omega
              subst hi2; simp only [hi1, ↓reduceIte]; omega }
    change Set.ncard S = t + 1
    rw [← Nat.card_coe_set_eq, Nat.card_congr φ.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Ehrhart polynomial of `Matroid.panhandleMatroid (n - 1) (n - 2) n` (`2 ≤ n`) is `X + 1`. -/
theorem isEhrhartPoly_panhandleMatroid_sub_one_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (panhandleMatroid (n - 1) (n - 2) n).IsEhrhartPoly (Polynomial.X + 1) := by
  rw [isEhrhartPoly_iff]; intro t
  simp [ehrhartCount_panhandleMatroid_sub_one_sub_two hn t]

/-- Every boundary-rank panhandle matroid `Matroid.panhandleMatroid (n - 1) (n - 2) n` (`2 ≤ n`)
is Ehrhart positive. -/
theorem isEhrhartPositive_panhandleMatroid_sub_one_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (panhandleMatroid (n - 1) (n - 2) n).IsEhrhartPositive := by
  rw [isEhrhartPositive_iff]
  refine ⟨Polynomial.X + 1, fun t ↦ (isEhrhartPoly_panhandleMatroid_sub_one_sub_two hn) t, ?_, ?_⟩
  · rw [basePolytopeDim_panhandleMatroid_sub_one_sub_two hn]
    have h1 : ((1 : ℝ[X]) : ℝ[X]) = Polynomial.C 1 := rfl
    rw [h1, Polynomial.natDegree_X_add_C]
  · rw [basePolytopeDim_panhandleMatroid_sub_one_sub_two hn]
    intro k hk; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;>
      simp [Polynomial.coeff_one]

end PanhandleMatroid

end Matroid

end Papers.arxiv_2303_04113
