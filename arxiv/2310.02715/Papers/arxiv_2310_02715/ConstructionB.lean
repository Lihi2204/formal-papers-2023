module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v1), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2310_02715.SaturatingCodes

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Construction B Step Geometry and Leading-Point Selection in `PG(R, q)`

This module formalizes Subsections 2.1–2.3 of Davydov, Marcugini, and Pambianco
(`arXiv:2310.02715v1`) under standard Lean axioms, developing projective hyperplanes, skew
hyperplane avoidance, the standard starting set, step-level general-position preservation,
candidate-set cardinality bounds, and leading-point double counting in $\mathrm{PG}(R, q)$.

## Main declarations

* `Papers.arxiv_2310_02715.IsProjectiveHyperplane`,
  `Papers.arxiv_2310_02715.exists_hyperplane_disjoint`,
  `Papers.arxiv_2310_02715.stdStartingSet`.
* `Papers.arxiv_2310_02715.bCount`, `Papers.arxiv_2310_02715.subspaceV`,
  `Papers.arxiv_2310_02715.subspaceT`, `Papers.arxiv_2310_02715.forbiddenUnion`,
  `Papers.arxiv_2310_02715.candidateSet`, `Papers.arxiv_2310_02715.uncoveredSet`,
  `Papers.arxiv_2310_02715.newlyCoveredOutside`, `Papers.arxiv_2310_02715.deltaCount`,
  `Papers.arxiv_2310_02715.sumDelta`.
* `Papers.arxiv_2310_02715.subspaceSigma`, `Papers.arxiv_2310_02715.subspaceGamma`,
  `Papers.arxiv_2310_02715.affineGamma`, `Papers.arxiv_2310_02715.affineGammaUnion`,
  `Papers.arxiv_2310_02715.exists_leading_point_ge_avg`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v1`, Section 2, lines 252–510):
  Subsections 2.1–2.3, hyperplane intersection and skew avoidance, step-level general-position and
  cardinality bounds, and leading-point selection.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

/-! ### 1. Hyperplanes, Grassmann intersection, skew avoidance, and `stdStartingSet` -/

private lemma two_le_card_field (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card
private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (f : α → Set β) :
    (⋃ x ∈ s, f x).ncard ≤ ∑ x ∈ s, (f x).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
private lemma inGeneralPosition_mono_finset {F : Type*} [Field F] {N m : ℕ}
    {U₁ U₂ : Finset (PG F N)} (hsub : U₁ ⊆ U₂)
    (hgp : Projectivization.InGeneralPosition m (fun x : U₂ ↦ x.1)) :
    Projectivization.InGeneralPosition m (fun x : U₁ ↦ x.1) :=
  hgp.comp_injective (h := fun x : U₁ ↦ ⟨x.1, hsub x.2⟩)
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U₂ → PG F N) h))
private lemma independent_of_subset_of_card_le {F : Type*} [Field F] {N m : ℕ}
    {D U : Finset (PG F N)} (hsub : D ⊆ U) (hcard : D.card ≤ m)
    (hgp : Projectivization.InGeneralPosition m (fun x : U ↦ x.1)) :
    Projectivization.Independent (fun x : D ↦ x.1) :=
  ((inGeneralPosition_mono_finset hsub hgp) Finset.univ (by simp [hcard])).comp_injective
    (h := fun x : D ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)
private lemma linearIndepOn_insert_of_notMem_span {F : Type*} [Field F] {N : ℕ}
    {D : Finset (PG F N)} {P : PG F N} (hind : Projectivization.Independent (fun x : D ↦ x.1))
    (hP : P ∉ Projectivization.Subspace.span (D : Set (PG F N))) :
    LinearIndepOn F Projectivization.rep (insert P (D : Set (PG F N))) := by
  have hPD : P ∉ (D : Set (PG F N)) := fun hm ↦
    hP (Projectivization.Subspace.subset_span (D : Set (PG F N)) hm)
  have hrep_not : P.rep ∉ Submodule.span F (Projectivization.rep '' (D : Set (PG F N))) := by
    intro hmem; apply hP; rw [← Projectivization.Subspace.submodule_span_eq_span_rep] at hmem
    have := (Projectivization.Subspace.mem_submodule_iff _ P.rep_ne_zero).mp hmem
    rwa [P.mk_rep] at this
  exact (linearIndepOn_insert hPD).mpr ⟨Projectivization.independent_iff.mp hind, hrep_not⟩

/-- Abbreviation for the lattice of projective subspaces of `PG F N`. -/
abbrev PGSubspace (F : Type*) [Field F] (N : ℕ) := Projectivization.Subspace F (Fin (N + 1) → F)

/-- A projective subspace `H` of `PG F N` is a **projective hyperplane** if `finrank H = N`. -/
def IsProjectiveHyperplane {F : Type*} [Field F] {N : ℕ} (H : PGSubspace F N) : Prop :=
  Module.finrank F H.submodule = N
theorem isProjectiveHyperplane_def {F : Type*} [Field F] {N : ℕ} (H : PGSubspace F N) :
    IsProjectiveHyperplane H = (Module.finrank F H.submodule = N) := by rfl
@[simp, grind =]
theorem isProjectiveHyperplane_iff {F : Type*} [Field F] {N : ℕ} {H : PGSubspace F N} :
    IsProjectiveHyperplane H ↔ Module.finrank F H.submodule = N := by rfl

/-- Point count `theta (R - 1) q` of a projective hyperplane in `PG F R` (`1 ≤ R`). -/
theorem ncard_of_isProjectiveHyperplane {F : Type*} [Field F] [Fintype F] {R : ℕ} (hR : 1 ≤ R)
    {H : PGSubspace F R} (hH : IsProjectiveHyperplane H) :
    (H : Set (PG F R)).ncard = theta (R - 1) (Fintype.card F) :=
  ncard_subspace_eq_theta (by rw [isProjectiveHyperplane_iff.mp hH]; omega)

/-- **Grassmann hyperplane intersection**: if `L` is not in `H`, `L ⊓ H` has codimension `1`. -/
theorem finrank_inf_hyperplane_add_one {F : Type*} [Field F] {R : ℕ} {L H : PGSubspace F R}
    (hH : IsProjectiveHyperplane H) (hLH : ¬ ((L : Set (PG F R)) ⊆ (H : Set (PG F R)))) :
    Module.finrank F (L ⊓ H).submodule + 1 = Module.finrank F L.submodule := by
  have hnot_le : ¬ (L ≤ H) := hLH
  have hlt_dim := Submodule.finrank_lt_finrank_of_lt <|
    Projectivization.Subspace.submodule.strictMono <|
      lt_of_le_of_ne le_sup_right fun heq ↦ hnot_le (le_sup_left.trans heq.symm.le)
  have hle_amb : Module.finrank F (L ⊔ H).submodule ≤ R + 1 := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (L ⊔ H).submodule
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq L H
  rw [isProjectiveHyperplane_iff] at hH; omega

/-- Distinct projective hyperplanes `H₁ ≠ H₂` in `PG F R` meet in linear dimension `R - 1`. -/
theorem finrank_inf_of_isProjectiveHyperplane_ne {F : Type*} [Field F] {R : ℕ}
    {H₁ H₂ : PGSubspace F R} (hH₁ : IsProjectiveHyperplane H₁) (hH₂ : IsProjectiveHyperplane H₂)
    (hne : H₁ ≠ H₂) : Module.finrank F (H₁ ⊓ H₂).submodule = R - 1 := by
  have h := finrank_inf_hyperplane_add_one hH₂ fun hsub ↦ hne <|
    Projectivization.Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.map_rel_iff.mpr hsub) (hH₁.trans hH₂.symm)
  rw [isProjectiveHyperplane_iff.mp hH₁] at h; omega

/-- Over a finite field `F` (`2 ≤ R`), distinct hyperplanes meet in `theta (R - 2) q` points. -/
theorem ncard_inf_of_isProjectiveHyperplane_ne {F : Type*} [Field F] [Fintype F] {R : ℕ}
    (hR : 2 ≤ R) {H₁ H₂ : PGSubspace F R} (hH₁ : IsProjectiveHyperplane H₁)
    (hH₂ : IsProjectiveHyperplane H₂) (hne : H₁ ≠ H₂) :
    ((H₁ ⊓ H₂ : PGSubspace F R) : Set (PG F R)).ncard = theta (R - 2) (Fintype.card F) :=
  ncard_subspace_eq_theta (by rw [finrank_inf_of_isProjectiveHyperplane_ne hH₁ hH₂ hne]; omega)

/-- **Skew hyperplane existence**: if `K.card < q + 1`, some hyperplane in `PG F R` avoids `K`. -/
theorem exists_hyperplane_disjoint {F : Type*} [Field F] [Fintype F] {R : ℕ} (hR : 1 ≤ R)
    {K : Finset (PG F R)} (hK : K.card < Fintype.card F + 1) :
    ∃ H : PGSubspace F R,
      IsProjectiveHyperplane H ∧ Disjoint (H : Set (PG F R)) (K : Set (PG F R)) := by
  have hlt : (K : Set (PG F R)).ncard < (Nat.card F ^ (1 + 1) - 1) / (Nat.card F - 1) := by
    rwa [Set.ncard_coe_finset, Nat.card_eq_fintype_card, ← theta_def,
      theta_one (two_le_card_field F)]
  obtain ⟨H, hdim, hdisj⟩ := Projectivization.exists_subspace_disjoint_of_ncard_lt
    (N := R) (n := 1) (Module.finrank_fin_fun F) hR hlt
  exact ⟨H, by rw [isProjectiveHyperplane_iff, hdim]; omega, hdisj⟩

theorem exists_hyperplane_disjoint_of_card_lt_theta_one {F : Type*} [Field F] [Fintype F] {R : ℕ}
    (hR : 1 ≤ R) {K : Finset (PG F R)} (hK : K.card < theta 1 (Fintype.card F)) :
    ∃ H : PGSubspace F R,
      IsProjectiveHyperplane H ∧ Disjoint (H : Set (PG F R)) (K : Set (PG F R)) :=
  exists_hyperplane_disjoint hR (by rwa [theta_one (two_le_card_field F)] at hK)

private lemma stdBasisCastSucc_ne_zero (F : Type*) [Field F] {R : ℕ} (i : Fin R) :
    (Pi.single i.castSucc (1 : F) : Fin (R + 1) → F) ≠ 0 := by
  intro h; have hi := congrFun h i.castSucc; simp at hi

/-- Embedding of `Fin R` into `PG F R` sending `i` to the `i`-th coordinate point `[e_i]`. -/
def stdStartingPt (F : Type*) [Field F] (R : ℕ) : Fin R ↪ PG F R where
  toFun i := Projectivization.mk F (Pi.single i.castSucc 1) (stdBasisCastSucc_ne_zero F i)
  inj' i₁ i₂ heq := by
    by_contra hne
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _
      (stdBasisCastSucc_ne_zero F i₁) (stdBasisCastSucc_ne_zero F i₂)).mp heq
    have hval := congrFun hc i₁.castSucc
    simp [Pi.single_eq_of_ne (fun h ↦ hne (Fin.castSucc_injective R h))] at hval

/-- Standard starting `R`-set $\mathcal{P}_{0, R} = \{A_1, \dots, A_R\}$ in $\mathrm{PG}(R, F)$. -/
def stdStartingSet (F : Type*) [Field F] (R : ℕ) : Finset (PG F R) :=
  Finset.univ.map (stdStartingPt F R)
theorem stdStartingSet_def (F : Type*) [Field F] (R : ℕ) :
    stdStartingSet F R = Finset.univ.map (stdStartingPt F R) := by rfl
@[simp, grind =]
theorem card_stdStartingSet (F : Type*) [Field F] (R : ℕ) : (stdStartingSet F R).card = R := by
  rw [stdStartingSet_def, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Projective independence of `stdStartingPt F R`. -/
theorem independent_stdStartingPt (F : Type*) [Field F] (R : ℕ) :
    Projectivization.Independent (fun i : Fin R ↦ stdStartingPt F R i) := by
  refine Projectivization.Independent.mk (fun i : Fin R ↦ Pi.single i.castSucc 1)
    (fun i ↦ stdBasisCastSucc_ne_zero F i) (Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_)
  have hi := congrFun hg i.castSucc
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Pi.zero_apply] at hi
  have hterm : ∀ j : Fin R,
      (if i.castSucc = j.castSucc then g j else 0) = if j = i then g j else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, show i.castSucc ≠ j.castSucc from fun h ↦ hji (Fin.castSucc_injective R h.symm)]
  simpa [hterm] using hi

/-- The standard starting set `stdStartingSet F R` is in `R`-general position in `PG F R`. -/
theorem inGeneralPosition_stdStartingSet (F : Type*) [Field F] (R : ℕ) :
    Projectivization.InGeneralPosition R (fun x : stdStartingSet F R ↦ x.1) := by
  have hgp_pt : Projectivization.InGeneralPosition R (stdStartingPt F R) := fun _ _ ↦
    (independent_stdStartingPt F R).comp_injective Subtype.val_injective
  have hmem : ∀ x : stdStartingSet F R, ∃ i : Fin R, stdStartingPt F R i = x.1 := fun x ↦ by
    have hx : x.1 ∈ Finset.univ.map (stdStartingPt F R) := (stdStartingSet_def F R) ▸ x.2
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hx; exact ⟨i, hi⟩
  choose g hg using hmem
  have hg_inj : Function.Injective g := fun x₁ x₂ h ↦ Subtype.ext (by rw [← hg x₁, ← hg x₂, h])
  convert hgp_pt.comp_injective hg_inj using 1; ext x; exact (hg x).symm

/-! ### 2. Step-level Construction B sets, subspaces, and newly covered counts -/

/-- Number $\mathfrak{B}_{w, i} = \binom{wR + i - 1}{R - 1}$ of `(R - 1)`-subsets at `(w, i)`. -/
def bCount (R w i : ℕ) : ℕ := Nat.choose (w * R + i - 1) (R - 1)
theorem bCount_def (R w i : ℕ) : bCount R w i = Nat.choose (w * R + i - 1) (R - 1) := by rfl
theorem bCount_mono {R w₁ i₁ w₂ i₂ : ℕ} (h : w₁ * R + i₁ - 1 ≤ w₂ * R + i₂ - 1) :
    bCount R w₁ i₁ ≤ bCount R w₂ i₂ := Nat.choose_le_choose (R - 1) h

section StepDefs

variable {F : Type*} [Field F] {R : ℕ}

/-- Projective subspace $\mathcal{V}_{w, i}^j = \langle D \rangle$ spanned by `D`. -/
def subspaceV (D : Finset (PG F R)) : PGSubspace F R :=
  Projectivization.Subspace.span (D : Set (PG F R))
theorem subspaceV_def (D : Finset (PG F R)) :
    subspaceV D = Projectivization.Subspace.span (D : Set (PG F R)) := by rfl

/-- Intersection subspace $\mathcal{T}_{w, i}^j = \mathcal{V}_{w, i}^j \cap \Pi_w$. -/
def subspaceT (H : PGSubspace F R) (D : Finset (PG F R)) : PGSubspace F R := subspaceV D ⊓ H
theorem subspaceT_def (H : PGSubspace F R) (D : Finset (PG F R)) :
    subspaceT H D = subspaceV D ⊓ H := by rfl
@[simp, grind =]
theorem mem_subspaceT_iff {H : PGSubspace F R} {D : Finset (PG F R)} {P : PG F R} :
    P ∈ subspaceT H D ↔ P ∈ subspaceV D ∧ P ∈ H := by rfl

/-- Forbidden union $\mathfrak{T}_{w, i} = \bigcup_{D} \mathcal{T}_{w, i}(D)$. -/
noncomputable def forbiddenUnion (H : PGSubspace F R) (K_prev P_prev : Finset (PG F R)) :
    Set (PG F R) := by
  classical exact ⋃ D ∈ (K_prev ∪ P_prev).powersetCard (R - 1), (subspaceT H D : Set (PG F R))

theorem forbiddenUnion_def [DecidableEq (PG F R)] (H : PGSubspace F R)
    (K_prev P_prev : Finset (PG F R)) :
    forbiddenUnion H K_prev P_prev =
      ⋃ D ∈ (K_prev ∪ P_prev).powersetCard (R - 1), (subspaceT H D : Set (PG F R)) := by
  unfold forbiddenUnion; ext P
  simp only [Set.mem_iUnion, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_union]

@[simp, grind =]
theorem mem_forbiddenUnion_iff {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} {Q : PG F R} :
    Q ∈ forbiddenUnion H K_prev P_prev ↔
      ∃ D : Finset (PG F R), (D : Set (PG F R)) ⊆ (K_prev : Set (PG F R)) ∪ P_prev ∧
        D.card = R - 1 ∧ Q ∈ subspaceT H D := by
  classical
  rw [forbiddenUnion_def]
  simp only [Set.mem_iUnion, SetLike.mem_coe, Finset.mem_powersetCard]
  exact ⟨fun ⟨D, ⟨hsub, hcard⟩, hQ⟩ ↦ ⟨D, fun x hx ↦ by simpa using hsub hx, hcard, hQ⟩,
    fun ⟨D, hsub, hcard, hQ⟩ ↦ ⟨D, ⟨fun x hx ↦ by simpa using hsub hx, hcard⟩, hQ⟩⟩

/-- Candidate set $\Pi_{w, i} = \Pi_w \setminus \mathfrak{T}_{w, i}$. -/
noncomputable def candidateSet (H : PGSubspace F R) (K_prev P_prev : Finset (PG F R)) :
    Set (PG F R) := (H : Set (PG F R)) \ forbiddenUnion H K_prev P_prev
theorem candidateSet_def (H : PGSubspace F R) (K_prev P_prev : Finset (PG F R)) :
    candidateSet H K_prev P_prev = (H : Set (PG F R)) \ forbiddenUnion H K_prev P_prev := by rfl
@[simp, grind =]
theorem mem_candidateSet_iff {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} {Q : PG F R} :
    Q ∈ candidateSet H K_prev P_prev ↔ Q ∈ H ∧ Q ∉ forbiddenUnion H K_prev P_prev := by rfl

/-- Uncovered point set $\mathscr{U}_w$ relative to `(R - 1)`-coverage by `K`. -/
def uncoveredSet (K : Set (PG F R)) : Set (PG F R) :=
  {P : PG F R | P ∉ K ∧ ¬ IsRhoCovered K (R - 1) P}
theorem uncoveredSet_def (K : Set (PG F R)) :
    uncoveredSet K = {P : PG F R | P ∉ K ∧ ¬ IsRhoCovered K (R - 1) P} := by rfl
@[simp, grind =]
theorem mem_uncoveredSet_iff {K : Set (PG F R)} {P : PG F R} :
    P ∈ uncoveredSet K ↔ P ∉ K ∧ ¬ IsRhoCovered K (R - 1) P := by rfl

theorem uncoveredSet_anti {K₁ K₂ : Set (PG F R)} (hK : K₁ ⊆ K₂) :
    uncoveredSet K₂ ⊆ uncoveredSet K₁ := fun _ ⟨hnotK₂, hnotCov₂⟩ ↦
  ⟨fun h₁ ↦ hnotK₂ (hK h₁), fun hcov₁ ↦ hnotCov₂ (hcov₁.mono hK)⟩

/-- Whenever `K ⊆ PG F R` (`1 ≤ R`) contains an `R`-element independent subset `K₀`, every `P ∈ K`
is `(R - 1)`-covered by `K`. -/
theorem isRhoCovered_of_mem_of_exists_independent_subset (hR : 1 ≤ R) {K : Set (PG F R)}
    {K₀ : Finset (PG F R)} (hK₀K : (K₀ : Set (PG F R)) ⊆ K) (hcard : K₀.card = R)
    (hind : Projectivization.Independent (fun x : K₀ ↦ x.1)) {P : PG F R} (hP : P ∈ K) :
    IsRhoCovered K (R - 1) P := by
  classical
  rw [isRhoCovered_iff]
  by_cases hP_span : P ∈ Projectivization.Subspace.span (K₀ : Set (PG F R))
  · exact ⟨K₀, hK₀K, by omega, hind, hP_span⟩
  · have hPK₀ : P ∉ K₀ := fun hm ↦
      hP_span (Projectivization.Subspace.subset_span (K₀ : Set (PG F R)) hm)
    have hli_ins := linearIndepOn_insert_of_notMem_span hind hP_span
    obtain ⟨Q₀, hQ₀K₀⟩ := Finset.card_pos.mp (by omega : 0 < K₀.card)
    let T : Finset (PG F R) := insert P (K₀.erase Q₀)
    have hP_not_er : P ∉ K₀.erase Q₀ := fun h ↦ hPK₀ (Finset.mem_of_mem_erase h)
    have hT_sub_ins : (T : Set (PG F R)) ⊆ insert P (K₀ : Set (PG F R)) := fun x hx ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with hxP | hxer
      · rw [hxP]; exact Set.mem_insert P _
      · exact Set.mem_insert_of_mem P (Finset.mem_of_mem_erase hxer)
    refine ⟨T, fun x hx ↦ ?_, ?_, Projectivization.independent_iff.mpr (hli_ins.mono hT_sub_ins),
      Projectivization.Subspace.subset_span (T : Set (PG F R)) (Finset.mem_insert_self P _)⟩
    · rcases hT_sub_ins hx with hxP | hxK₀
      · rw [hxP]; exact hP
      · exact hK₀K hxK₀
    · rw [Finset.card_insert_of_notMem hP_not_er, Finset.card_erase_of_mem hQ₀K₀]; omega

theorem mem_uncoveredSet_iff_not_isRhoCovered (hR : 1 ≤ R) {K : Set (PG F R)}
    {K₀ : Finset (PG F R)} (hK₀K : (K₀ : Set (PG F R)) ⊆ K) (hcard : K₀.card = R)
    (hind : Projectivization.Independent (fun x : K₀ ↦ x.1)) {P : PG F R} :
    P ∈ uncoveredSet K ↔ ¬ IsRhoCovered K (R - 1) P :=
  ⟨fun h ↦ h.2, fun hnot ↦ ⟨fun hPK ↦
    hnot (isRhoCovered_of_mem_of_exists_independent_subset hR hK₀K hcard hind hPK), hnot⟩⟩

private lemma finrank_subspaceV_of_independent {D : Finset (PG F R)}
    (hind : Projectivization.Independent (fun x : D ↦ x.1)) :
    Module.finrank F (subspaceV D).submodule = D.card := by
  rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
  have himg : Projectivization.rep '' (D : Set (PG F R)) = Set.range (fun x : D ↦ x.1.rep) := by
    ext v; simp
  rw [himg]
  exact (linearIndependent_iff_card_eq_finrank_span.mp
    (Projectivization.independent_iff.mp hind)).symm.trans (Fintype.card_coe D)

/-- Over a finite field `F` (`1 ≤ R`), any `R`-element set `K₀` in `R`-general position leaves
exactly `q ^ R` uncovered points (`#mathscr{U}_0 = q^R`). -/
theorem ncard_uncoveredSet_of_card_eq [Fintype F] (hR : 1 ≤ R) {K₀ : Finset (PG F R)}
    (hcard : K₀.card = R) (hgp : Projectivization.InGeneralPosition R (fun x : K₀ ↦ x.1)) :
    (uncoveredSet (K₀ : Set (PG F R))).ncard = Fintype.card F ^ R := by
  have hind := independent_of_subset_of_card_le Finset.Subset.rfl hcard.le hgp
  have heq : uncoveredSet (K₀ : Set (PG F R)) = (subspaceV K₀ : Set (PG F R))ᶜ := by
    ext P
    rw [mem_uncoveredSet_iff_not_isRhoCovered hR Set.Subset.rfl hcard hind, Set.mem_compl_iff,
      SetLike.mem_coe, isRhoCovered_iff]
    exact not_congr ⟨fun ⟨T, hTK₀, _, _, hPT⟩ ↦ Projectivization.Subspace.span_le_span hTK₀ hPT,
      fun hP ↦ ⟨K₀, Set.Subset.rfl, by omega, hind, hP⟩⟩
  have hhyp : IsProjectiveHyperplane (subspaceV K₀) := by
    rw [isProjectiveHyperplane_iff, finrank_subspaceV_of_independent hind, hcard]
  have hncard_H := ncard_of_isProjectiveHyperplane hR hhyp
  have hrec := theta_succ (R - 1) (two_le_card_field F)
  rw [Nat.sub_add_cancel hR] at hrec
  rw [heq, Set.ncard_compl (subspaceV K₀ : Set (PG F R)), Nat.card_eq_fintype_card,
    card_PG_eq_theta, hncard_H]; omega

/-- Set of points in `uncoveredSet K_prev \ H` newly `(R - 1)`-covered upon adding `P`. -/
def newlyCoveredOutside (H : PGSubspace F R) (K_prev : Set (PG F R)) (P : PG F R) :
    Set (PG F R) :=
  {B ∈ uncoveredSet K_prev \ (H : Set (PG F R)) | IsRhoCovered (insert P K_prev) (R - 1) B}
theorem newlyCoveredOutside_def (H : PGSubspace F R) (K_prev : Set (PG F R)) (P : PG F R) :
    newlyCoveredOutside H K_prev P = {B ∈ uncoveredSet K_prev \ (H : Set (PG F R)) |
      IsRhoCovered (insert P K_prev) (R - 1) B} := by rfl
@[simp, grind =]
theorem mem_newlyCoveredOutside_iff {H : PGSubspace F R} {K_prev : Set (PG F R)} {P B : PG F R} :
    B ∈ newlyCoveredOutside H K_prev P ↔
      (B ∈ uncoveredSet K_prev ∧ B ∉ H) ∧ IsRhoCovered (insert P K_prev) (R - 1) B := by rfl

/-- Number $\delta_w(P)$ of newly `(R - 1)`-covered points in `uncoveredSet K_prev \ H`. -/
noncomputable def deltaCount (H : PGSubspace F R) (K_prev : Set (PG F R)) (P : PG F R) : ℕ :=
  (newlyCoveredOutside H K_prev P).ncard
theorem deltaCount_def (H : PGSubspace F R) (K_prev : Set (PG F R)) (P : PG F R) :
    deltaCount H K_prev P = (newlyCoveredOutside H K_prev P).ncard := by rfl

/-- Total count $\mathbb{S}_w = \sum_{P \in \Pi_{w, 1}} \delta_w(P)$. -/
noncomputable def sumDelta (H : PGSubspace F R) (K_prev : Finset (PG F R)) : ℕ :=
  ∑ᶠ P ∈ candidateSet H K_prev ∅, deltaCount H (K_prev : Set (PG F R)) P
theorem sumDelta_def (H : PGSubspace F R) (K_prev : Finset (PG F R)) :
    sumDelta H K_prev =
      ∑ᶠ P ∈ candidateSet H K_prev ∅, deltaCount H (K_prev : Set (PG F R)) P := by rfl

theorem sumDelta_eq_sum_toFinset [Finite F] (H : PGSubspace F R) (K_prev : Finset (PG F R)) :
    sumDelta H K_prev =
      ∑ P ∈ (Set.toFinite (candidateSet H K_prev ∅)).toFinset,
        deltaCount H (K_prev : Set (PG F R)) P := by
  rw [sumDelta_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]

end StepDefs

/-! ### 3. Step-level properties of $\mathcal{P}_{w, R}$ (Subsection 2.2) -/

private lemma theta_sub_one_eq_theta_sub_three_mul_div {R q : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) :
    (theta (R - 1) q : ℝ) =
      (theta (R - 3) q : ℝ) * (((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1)) := by
  have h1 := sub_one_mul_theta (R - 1) (q := q) (by omega)
  have h2 := sub_one_mul_theta (R - 3) (q := q) (by omega)
  rw [show R - 1 + 1 = R by omega] at h1; rw [show R - 3 + 1 = R - 2 by omega] at h2
  have h1R : ((q : ℝ) - 1) * (theta (R - 1) q : ℝ) = (q : ℝ) ^ R - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) h1
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_one] at this
  have h2R : ((q : ℝ) - 1) * (theta (R - 3) q : ℝ) = (q : ℝ) ^ (R - 2) - 1 := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    rwa [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (Nat.one_le_pow _ _ (by omega)),
      Nat.cast_pow, Nat.cast_one] at this
  have hqR : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have hth3_ne : (theta (R - 3) q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (theta_pos (R - 3) hq).ne'
  have hden : (q : ℝ) ^ (R - 2) - 1 ≠ 0 := by rw [← h2R]; exact mul_ne_zero hq1 hth3_ne
  rw [← h1R, ← h2R]; field_simp

/-- Split form of the lower bound in `ncard_candidateSet_bounds_top`. -/
theorem candidateSet_top_lower_bound_split {R q w : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) :
    (theta (R - 3) q : ℝ) * (((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) - (bCount R w R : ℝ)) -
        (q : ℝ) ^ (R - 2) =
      (q : ℝ) ^ (R - 3) *
        (((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) - (bCount R w R : ℝ) - (q : ℝ)) +
      if R = 3 then 0 else (theta (R - 4) q : ℝ) *
        (((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) - (bCount R w R : ℝ)) := by
  have hpow : (q : ℝ) ^ (R - 2) = (q : ℝ) ^ (R - 3) * (q : ℝ) := by
    rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
  by_cases hR3 : R = 3
  · subst hR3; simp [theta_zero hq]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR3]
    have hrec := theta_succ (R - 4) hq; rw [show R - 4 + 1 = R - 3 by omega] at hrec
    have hrecR : (theta (R - 3) q : ℝ) = (theta (R - 4) q : ℝ) + (q : ℝ) ^ (R - 3) := by
      exact_mod_cast hrec
    rw [hrecR, hpow]; ring

/-- For `3 ≤ R` and `2 ≤ q`, `q + 1 < (q ^ R - 1) / (q ^ (R - 2) - 1)` in `ℝ`. -/
theorem add_one_lt_pow_sub_one_div {R q : ℕ} (hR : 3 ≤ R) (hq : 2 ≤ q) :
    ((q : ℝ) + 1) < ((q : ℝ) ^ R - 1) / ((q : ℝ) ^ (R - 2) - 1) := by
  have hqR : (2 : ℝ) ≤ q := Nat.ofNat_le_cast.mpr hq
  have hpow_ge : (2 : ℝ) ≤ (q : ℝ) ^ (R - 2) := by
    exact_mod_cast (Nat.pow_le_pow_left hq 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  rw [lt_div_iff₀ (by linarith), show (q : ℝ) ^ R = (q : ℝ) ^ (R - 2) * (q : ℝ) ^ 2 by
    rw [← pow_add, show R - 2 + 2 = R by omega]]
  have hsq : 2 * (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  have hprod : 0 ≤ ((q : ℝ) ^ (R - 2) - 2) * ((q : ℝ) ^ 2 - (q : ℝ) - 1) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

section StepProperties
variable {F : Type*} [Field F] {R : ℕ}

theorem disjoint_prev_of_skew {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R))) : Disjoint K_prev P_prev :=
  Finset.disjoint_coe.mp (hdisj.symm.mono_right hP_sub)
theorem card_union_prev_eq {w i : ℕ} [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev : Finset (PG F R)} (hi : 1 ≤ i)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1) :
    (K_prev ∪ P_prev).card = w * R + i - 1 := by
  rw [Finset.card_union_of_disjoint (disjoint_prev_of_skew hdisj hP_sub), hK_card, hP_card]; omega
theorem card_powersetCard_union_prev_eq {w i : ℕ} [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev : Finset (PG F R)} (hi : 1 ≤ i)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1) :
    ((K_prev ∪ P_prev).powersetCard (R - 1)).card = bCount R w i := by
  rw [Finset.card_powersetCard, card_union_prev_eq hi hdisj hP_sub hK_card hP_card, bCount_def]
theorem independent_of_mem_powersetCard {U D : Finset (PG F R)}
    (hgp : Projectivization.InGeneralPosition R (fun x : U ↦ x.1))
    (hD : D ∈ U.powersetCard (R - 1)) : Projectivization.Independent (fun x : D ↦ x.1) :=
  independent_of_subset_of_card_le (Finset.mem_powersetCard.mp hD).1
    (by have := (Finset.mem_powersetCard.mp hD).2; omega) hgp
theorem finrank_subspaceV_of_mem_powersetCard {U D : Finset (PG F R)}
    (hgp : Projectivization.InGeneralPosition R (fun x : U ↦ x.1))
    (hD : D ∈ U.powersetCard (R - 1)) : Module.finrank F (subspaceV D).submodule = R - 1 := by
  rw [finrank_subspaceV_of_independent (independent_of_mem_powersetCard hgp hD),
    (Finset.mem_powersetCard.mp hD).2]
theorem ncard_subspaceV_of_mem_powersetCard [Fintype F] (hR : 2 ≤ R) {U D : Finset (PG F R)}
    (hgp : Projectivization.InGeneralPosition R (fun x : U ↦ x.1))
    (hD : D ∈ U.powersetCard (R - 1)) :
    (subspaceV D : Set (PG F R)).ncard = theta (R - 2) (Fintype.card F) :=
  ncard_subspace_eq_theta (by rw [finrank_subspaceV_of_mem_powersetCard hgp hD]; omega)

/-- Distinct `(R - 1)`-subsets `D₁ ≠ D₂` of an `R`-general-position set `U` (`1 ≤ R`) span distinct
subspaces `subspaceV D₁ ≠ subspaceV D₂`. -/
theorem subspaceV_ne_of_ne (hR : 1 ≤ R) {U D₁ D₂ : Finset (PG F R)}
    (hgp : Projectivization.InGeneralPosition R (fun x : U ↦ x.1))
    (hD₁ : D₁ ∈ U.powersetCard (R - 1)) (hD₂ : D₂ ∈ U.powersetCard (R - 1)) (hne : D₁ ≠ D₂) :
    subspaceV D₁ ≠ subspaceV D₂ := by
  classical
  obtain ⟨hD₁U, hcard₁⟩ := Finset.mem_powersetCard.mp hD₁
  obtain ⟨hD₂U, hcard₂⟩ := Finset.mem_powersetCard.mp hD₂; intro heq
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp
    (fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega)))
  let E : Finset (PG F R) := insert x D₂
  have hEU : E ⊆ U := Finset.insert_subset (hD₁U hx₁) hD₂U
  have hE_card : E.card = R := by rw [Finset.card_insert_of_notMem hx₂, hcard₂]; omega
  have hdimE := (finrank_subspaceV_of_independent
    (independent_of_subset_of_card_le hEU hE_card.le hgp)).trans hE_card
  have hle : subspaceV E ≤ subspaceV D₁ := by
    rw [subspaceV_def, Projectivization.Subspace.span_le_subspace_iff]; intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyx | hy₂
    · exact hyx ▸ Projectivization.Subspace.subset_span (D₁ : Set (PG F R)) hx₁
    · rw [heq]; exact Projectivization.Subspace.subset_span (D₂ : Set (PG F R)) hy₂
  have hdim_le := Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hle)
  have hdim₁ := finrank_subspaceV_of_mem_powersetCard hgp hD₁; omega

theorem subspaceT_eq_subspaceV_of_subset {H : PGSubspace F R} {P_prev : Finset (PG F R)}
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R))) :
    subspaceT H P_prev = subspaceV P_prev := by
  apply SetLike.ext; intro x; rw [mem_subspaceT_iff, and_iff_left_iff_imp, subspaceV_def]
  exact fun hx ↦ Projectivization.Subspace.span_le_subspace_iff.mpr hP_sub hx
theorem ncard_subspaceT_self_of_card_eq [Fintype F] (hR : 2 ≤ R) [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R))) (hP_card : P_prev.card = R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) :
    (subspaceT H P_prev : Set (PG F R)).ncard = theta (R - 2) (Fintype.card F) := by
  rw [subspaceT_eq_subspaceV_of_subset hP_sub]
  exact ncard_subspaceV_of_mem_powersetCard hR hgp
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hP_card⟩)
theorem finrank_subspaceT_of_ne (hR : 2 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev D : Finset (PG F R)} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hP_card : P_prev.card ≤ R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hD : D ∈ (K_prev ∪ P_prev).powersetCard (R - 1)) (hne : D ≠ P_prev) :
    Module.finrank F (subspaceT H D).submodule = R - 2 := by
  obtain ⟨hDU, hD_card⟩ := Finset.mem_powersetCard.mp hD
  obtain ⟨x, hxD, hxP⟩ := Finset.not_subset.mp
    (fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega)))
  have hxK : x ∈ K_prev := (Finset.mem_union.mp (hDU hxD)).resolve_right hxP
  have hgrass := finrank_inf_hyperplane_add_one (L := subspaceV D) hH fun hsub ↦
    Set.disjoint_left.mp hdisj
      (hsub (Projectivization.Subspace.subset_span (D : Set (PG F R)) hxD)) hxK
  rw [← subspaceT_def, finrank_subspaceV_of_mem_powersetCard hgp hD] at hgrass; omega
theorem ncard_subspaceT_of_ne [Fintype F] (hR : 3 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev D : Finset (PG F R)} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hP_card : P_prev.card ≤ R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hD : D ∈ (K_prev ∪ P_prev).powersetCard (R - 1)) (hne : D ≠ P_prev) :
    (subspaceT H D : Set (PG F R)).ncard = theta (R - 3) (Fintype.card F) :=
  ncard_subspace_eq_theta (by
    rw [finrank_subspaceT_of_ne (by omega) hH hdisj hP_card hgp hD hne]; omega)
theorem ne_prev_of_mem_powersetCard_of_le_sub_one {i : ℕ} [DecidableEq (PG F R)]
    {K_prev P_prev D : Finset (PG F R)} (hi₁ : 1 ≤ i) (hi₂ : i ≤ R - 1)
    (hP_card : P_prev.card = i - 1) (hD : D ∈ (K_prev ∪ P_prev).powersetCard (R - 1)) :
    D ≠ P_prev := by intro rfl; have := (Finset.mem_powersetCard.mp hD).2; omega
theorem forbiddenUnion_subset_hyperplane (H : PGSubspace F R) (K_prev P_prev : Finset (PG F R)) :
    forbiddenUnion H K_prev P_prev ⊆ (H : Set (PG F R)) :=
  fun _ hQ ↦ let ⟨_, _, _, hQT⟩ := mem_forbiddenUnion_iff.mp hQ; hQT.2
theorem ncard_candidateSet_add_ncard_forbiddenUnion [Finite F] (H : PGSubspace F R)
    (K_prev P_prev : Finset (PG F R)) :
    (candidateSet H K_prev P_prev).ncard + (forbiddenUnion H K_prev P_prev).ncard =
      (H : Set (PG F R)).ncard := by
  rw [candidateSet_def, Set.ncard_sdiff (forbiddenUnion_subset_hyperplane H K_prev P_prev)
    (Set.toFinite _)]
  have := Set.ncard_le_ncard (forbiddenUnion_subset_hyperplane H K_prev P_prev) (Set.toFinite _)
  omega

/-- Upper and lower cardinality bounds on `forbiddenUnion` for `1 ≤ i ≤ R - 1`. -/
theorem ncard_forbiddenUnion_bounds_of_le_sub_one [Fintype F] {w i : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (hi₁ : 1 ≤ i) (hi₂ : i ≤ R - 1)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) :
    theta (R - 3) (Fintype.card F) ≤ (forbiddenUnion H K_prev P_prev).ncard ∧
      (forbiddenUnion H K_prev P_prev).ncard ≤ bCount R w i * theta (R - 3) (Fintype.card F) := by
  have hB_card := card_powersetCard_union_prev_eq hi₁ hdisj hP_sub hK_card hP_card
  obtain ⟨D₀, hD₀⟩ := Finset.card_pos.mp (by
    rw [hB_card, bCount_def]; exact Nat.choose_pos (by have := Nat.mul_le_mul_right R hw; omega))
  have hncard_D : ∀ D ∈ (K_prev ∪ P_prev).powersetCard (R - 1),
      (subspaceT H D : Set (PG F R)).ncard = theta (R - 3) (Fintype.card F) := fun D hD ↦
    ncard_subspaceT_of_ne hR hH hdisj (by omega) hgp hD
      (ne_prev_of_mem_powersetCard_of_le_sub_one hi₁ hi₂ hP_card hD)
  refine ⟨by rw [← hncard_D D₀ hD₀, forbiddenUnion_def]
             exact Set.ncard_le_ncard (fun _ hx ↦ Set.mem_biUnion hD₀ hx) (Set.toFinite _), ?_⟩
  rw [forbiddenUnion_def]; exact (ncard_biUnion_finset_le _ _).trans_eq
    (by rw [Finset.sum_congr rfl hncard_D, Finset.sum_const, hB_card, smul_eq_mul])

/-- Upper and lower cardinality bounds on `forbiddenUnion` at `i = R`. -/
theorem ncard_forbiddenUnion_bounds_top [Fintype F] {w : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} (hR : 3 ≤ R)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) :
    theta (R - 2) (Fintype.card F) ≤ (forbiddenUnion H K_prev P_prev).ncard ∧
      (forbiddenUnion H K_prev P_prev).ncard ≤
        bCount R w R * theta (R - 3) (Fintype.card F) + Fintype.card F ^ (R - 2) := by
  have hB_card := card_powersetCard_union_prev_eq (i := R) (by omega) hdisj hP_sub hK_card hP_card
  have hP_mem : P_prev ∈ (K_prev ∪ P_prev).powersetCard (R - 1) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_union_right, hP_card⟩
  have hncard_P := ncard_subspaceT_self_of_card_eq (by omega) hP_sub hP_card hgp
  refine ⟨by rw [← hncard_P, forbiddenUnion_def]
             exact Set.ncard_le_ncard (fun _ hx ↦ Set.mem_biUnion hP_mem hx) (Set.toFinite _), ?_⟩
  rw [forbiddenUnion_def]; refine (ncard_biUnion_finset_le _ _).trans_eq ?_
  rw [← Finset.add_sum_erase _ _ hP_mem, hncard_P,
    Finset.sum_congr rfl fun D hD ↦ ncard_subspaceT_of_ne hR hH hdisj hP_card.le hgp
      (Finset.mem_of_mem_erase hD) (Finset.ne_of_mem_erase hD),
    Finset.sum_const, Finset.card_erase_of_mem hP_mem, hB_card, smul_eq_mul]
  have hrec := theta_succ (R - 3) (two_le_card_field F)
  rw [show R - 3 + 1 = R - 2 by omega] at hrec
  have hB_pos : 1 ≤ bCount R w R := hB_card ▸ Finset.card_pos.mpr ⟨P_prev, hP_mem⟩
  calc theta (R - 2) (Fintype.card F) + (bCount R w R - 1) * theta (R - 3) (Fintype.card F)
    _ = (1 + (bCount R w R - 1)) * theta (R - 3) (Fintype.card F) + Fintype.card F ^ (R - 2) := by
        rw [hrec]; ring
    _ = bCount R w R * theta (R - 3) (Fintype.card F) + Fintype.card F ^ (R - 2) := by
        rw [show 1 + (bCount R w R - 1) = bCount R w R by omega]

/-- Upper and lower cardinality bounds on `candidateSet` for `1 ≤ i ≤ R - 1`. -/
theorem ncard_candidateSet_bounds_of_le_sub_one [Fintype F] {w i : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (hi₁ : 1 ≤ i) (hi₂ : i ≤ R - 1)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) :
    (candidateSet H K_prev P_prev).ncard ≤ Fintype.card F ^ (R - 2) * (Fintype.card F + 1) ∧
      (theta (R - 3) (Fintype.card F) : ℝ) *
          (((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) -
            (bCount R w i : ℝ)) ≤
        ((candidateSet H K_prev P_prev).ncard : ℝ) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_field F
  obtain ⟨hforb_lo, hforb_hi⟩ := ncard_forbiddenUnion_bounds_of_le_sub_one hR hw hi₁ hi₂ hH hdisj
    hP_sub hK_card hP_card hgp
  have hpart := ncard_candidateSet_add_ncard_forbiddenUnion H K_prev P_prev
  rw [ncard_of_isProjectiveHyperplane (by omega) hH] at hpart
  refine ⟨?_, ?_⟩
  · have hrec₁ := theta_succ (R - 2) hq; have hrec₂ := theta_succ (R - 3) hq
    rw [show R - 2 + 1 = R - 1 by omega] at hrec₁; rw [show R - 3 + 1 = R - 2 by omega] at hrec₂
    have hpow : Fintype.card F ^ (R - 1) = Fintype.card F ^ (R - 2) * Fintype.card F := by
      rw [← pow_succ, show R - 2 + 1 = R - 1 by omega]
    have hth : theta (R - 1) (Fintype.card F) =
        theta (R - 3) (Fintype.card F) + Fintype.card F ^ (R - 2) * (Fintype.card F + 1) := by
      rw [hrec₁, hrec₂, hpow]; ring
    omega
  · have hpartR : ((candidateSet H K_prev P_prev).ncard : ℝ) +
        ((forbiddenUnion H K_prev P_prev).ncard : ℝ) =
        (theta (R - 1) (Fintype.card F) : ℝ) := by exact_mod_cast hpart
    have hhiR : ((forbiddenUnion H K_prev P_prev).ncard : ℝ) ≤
        (bCount R w i : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ) := by exact_mod_cast hforb_hi
    have hthR := theta_sub_one_eq_theta_sub_three_mul_div hR hq; linarith

/-- Upper and lower cardinality bounds on `candidateSet` at `i = R`. -/
theorem ncard_candidateSet_bounds_top [Fintype F] {w : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} (hR : 3 ≤ R)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) :
    (candidateSet H K_prev P_prev).ncard ≤ Fintype.card F ^ (R - 1) ∧
      (theta (R - 3) (Fintype.card F) : ℝ) *
          (((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) -
            (bCount R w R : ℝ)) - (Fintype.card F : ℝ) ^ (R - 2) ≤
        ((candidateSet H K_prev P_prev).ncard : ℝ) := by
  have hq : 2 ≤ Fintype.card F := two_le_card_field F
  obtain ⟨hforb_lo, hforb_hi⟩ := ncard_forbiddenUnion_bounds_top hR hH hdisj hP_sub hK_card
    hP_card hgp
  have hpart := ncard_candidateSet_add_ncard_forbiddenUnion H K_prev P_prev
  rw [ncard_of_isProjectiveHyperplane (by omega) hH] at hpart
  refine ⟨by have hrec := theta_succ (R - 2) hq
             rw [show R - 2 + 1 = R - 1 by omega] at hrec; omega, ?_⟩
  have hpartR : ((candidateSet H K_prev P_prev).ncard : ℝ) +
      ((forbiddenUnion H K_prev P_prev).ncard : ℝ) =
      (theta (R - 1) (Fintype.card F) : ℝ) := by exact_mod_cast hpart
  have hhiR : ((forbiddenUnion H K_prev P_prev).ncard : ℝ) ≤
      (bCount R w R : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ) +
        (Fintype.card F : ℝ) ^ (R - 2) := by exact_mod_cast hforb_hi
  have hthR := theta_sub_one_eq_theta_sub_three_mul_div hR hq; linarith

theorem forbiddenUnion_mono_right (H : PGSubspace F R) (K_prev : Finset (PG F R))
    {P₁ P₂ : Finset (PG F R)} (hP : P₁ ⊆ P₂) :
    forbiddenUnion H K_prev P₁ ⊆ forbiddenUnion H K_prev P₂ := fun _ hQ ↦
  let ⟨D, hDU, hcard, hQT⟩ := mem_forbiddenUnion_iff.mp hQ
  mem_forbiddenUnion_iff.mpr
    ⟨D, hDU.trans (Set.union_subset_union_right _ (Finset.coe_subset.mpr hP)), hcard, hQT⟩
theorem candidateSet_anti_right (H : PGSubspace F R) (K_prev : Finset (PG F R))
    {P₁ P₂ : Finset (PG F R)} (hP : P₁ ⊆ P₂) :
    candidateSet H K_prev P₂ ⊆ candidateSet H K_prev P₁ :=
  Set.sdiff_subset_sdiff_right (forbiddenUnion_mono_right H K_prev hP)
theorem notMem_union_of_mem_candidateSet (hR : 2 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev : Finset (PG F R)} {A : PG F R}
    (hcard : R - 1 ≤ (K_prev ∪ P_prev).card) (hA : A ∈ candidateSet H K_prev P_prev) :
    A ∉ K_prev ∪ P_prev := by
  intro hAU; obtain ⟨hAH, hA_not_forb⟩ := mem_candidateSet_iff.mp hA
  obtain ⟨D, hAD, hDU, hD_card⟩ := Finset.exists_subsuperset_card_eq
    (Finset.singleton_subset_iff.mpr hAU) (by simp; omega : ({A} : Finset (PG F R)).card ≤ R - 1)
    hcard
  exact hA_not_forb <| (forbiddenUnion_def H K_prev P_prev) ▸ Set.mem_biUnion
    (Finset.mem_powersetCard.mpr ⟨hDU, hD_card⟩)
    ⟨Projectivization.Subspace.subset_span (D : Set (PG F R))
      (hAD (Finset.mem_singleton_self A)), hAH⟩

/-- **General position with `(R - 1)`-subsets**. -/
theorem independent_insert_of_mem_candidateSet [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_prev D : Finset (PG F R)} {A : PG F R}
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hD : D ∈ (K_prev ∪ P_prev).powersetCard (R - 1)) (hA : A ∈ candidateSet H K_prev P_prev) :
    Projectivization.Independent (fun x : (insert A D : Finset (PG F R)) ↦ x.1) := by
  obtain ⟨hAH, hA_not_forb⟩ := mem_candidateSet_iff.mp hA
  have hli_ins : LinearIndepOn F Projectivization.rep
      ((insert A D : Finset (PG F R)) : Set (PG F R)) := by
    rw [Finset.coe_insert]
    exact linearIndepOn_insert_of_notMem_span (independent_of_mem_powersetCard hgp hD) fun hAV ↦
      hA_not_forb ((forbiddenUnion_def H K_prev P_prev) ▸ Set.mem_biUnion hD ⟨hAV, hAH⟩)
  exact Projectivization.independent_iff.mpr hli_ins

/-- **Preservation of `R`-general position**. -/
theorem inGeneralPosition_union_insert_of_mem_candidateSet (hR : 2 ≤ R) [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} {A : PG F R}
    (hcard : R - 1 ≤ (K_prev ∪ P_prev).card)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1)) (hA : A ∈ candidateSet H K_prev P_prev) :
    Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ insert A P_prev : Finset (PG F R)) ↦ x.1) := by
  intro s hs
  let embS : (K_prev ∪ insert A P_prev : Finset (PG F R)) ↪ PG F R :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let S : Finset (PG F R) := s.map embS
  have hS_card : S.card ≤ R := by simpa [S] using hs
  have hS_sub : S ⊆ insert A (K_prev ∪ P_prev) := fun x hx ↦ by
    obtain ⟨y, _, hyx⟩ := Finset.mem_map.mp hx; rw [← hyx]; change y.1 ∈ insert A (K_prev ∪ P_prev)
    rcases Finset.mem_union.mp y.2 with hyK | hyP
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hyK)
    · exact (Finset.mem_insert.mp hyP).elim (fun hyA ↦ by rw [hyA]; simp)
        (fun hyP' ↦ Finset.mem_insert_of_mem (Finset.mem_union_right _ hyP'))
  suffices hindS : Projectivization.Independent (fun x : S ↦ x.1) by
    exact hindS.comp_injective (h := fun y : s ↦ ⟨embS y.1, Finset.mem_map_of_mem embS y.2⟩)
      (fun _ _ h ↦ Subtype.ext (embS.injective (congrArg (Subtype.val : S → PG F R) h)))
  by_cases hAS : A ∈ S
  · let S' : Finset (PG F R) := S.erase A
    have hS'_sub : S' ⊆ K_prev ∪ P_prev := fun x hx ↦
      (Finset.mem_insert.mp (hS_sub (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx)
    obtain ⟨D, hS'D, hDU, hD_card⟩ := Finset.exists_subsuperset_card_eq hS'_sub
      (by rw [Finset.card_erase_of_mem hAS]; omega) hcard
    have hind_ins := independent_insert_of_mem_candidateSet hgp
      (Finset.mem_powersetCard.mpr ⟨hDU, hD_card⟩) hA
    have hS_insD : S ⊆ insert A D := fun x hx ↦ by
      by_cases hxA : x = A
      · rw [hxA]; exact Finset.mem_insert_self A D
      · exact Finset.mem_insert_of_mem (hS'D (Finset.mem_erase.mpr ⟨hxA, hx⟩))
    exact hind_ins.comp_injective (h := fun x : S ↦ ⟨x.1, hS_insD x.2⟩)
      (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
  · exact independent_of_subset_of_card_le
      (fun x hx ↦ (Finset.mem_insert.mp (hS_sub hx)).resolve_left (fun hEq ↦ hAS (hEq ▸ hx)))
      hS_card hgp

/-- Prefix finset $\mathcal{P}_{w, m} = \{P_{\mathrm{step}}(j) \mid j < m\}$. -/
noncomputable def stepPrefix (P_step : Fin R → PG F R) (m : ℕ) : Finset (PG F R) := by
  classical exact (Finset.univ.filter fun j : Fin R ↦ j.1 < m).image P_step
theorem stepPrefix_def [DecidableEq (PG F R)] (P_step : Fin R → PG F R) (m : ℕ) :
    stepPrefix P_step m = (Finset.univ.filter fun j : Fin R ↦ j.1 < m).image P_step := by
  unfold stepPrefix; ext x; simp
@[simp, grind =]
theorem stepPrefix_zero (P_step : Fin R → PG F R) : stepPrefix P_step 0 = ∅ := by
  classical rw [stepPrefix_def]; simp

private lemma stepPrefix_succ {m : ℕ} [DecidableEq (PG F R)]
    (P_step : Fin R → PG F R) (hm : m < R) :
    stepPrefix P_step (m + 1) = insert (P_step ⟨m, hm⟩) (stepPrefix P_step m) := by
  rw [stepPrefix_def, stepPrefix_def]; ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun ⟨j, hj, hx⟩ ↦ ?_, fun h ↦ h.elim (fun hx ↦ ⟨⟨m, hm⟩, Nat.lt_succ_self m, hx.symm⟩)
    (fun ⟨j, hj, hx⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, hx⟩)⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
  · exact Or.inr ⟨j, hlt, hx⟩
  · exact Or.inl (hx.symm.trans (congrArg P_step (Fin.ext heq)))

/-- **Sequential general-position preservation**. -/
theorem stepPrefix_properties (hR : 2 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev : Finset (PG F R)} {P_step : Fin R → PG F R} (hK_card : R - 1 ≤ K_prev.card)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hgp₀ : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1)) {m : ℕ} (hm : m ≤ R)
    (hstep : ∀ k : Fin R, k.1 < m → P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1)) :
    (stepPrefix P_step m : Set (PG F R)) ⊆ candidateSet H K_prev ∅ ∧
      (stepPrefix P_step m).card = m ∧ (K_prev ∪ stepPrefix P_step m).card = K_prev.card + m ∧
      Projectivization.InGeneralPosition R
        (fun x : (K_prev ∪ stepPrefix P_step m : Finset (PG F R)) ↦ x.1) := by
  induction m with
  | zero =>
    rw [stepPrefix_zero, Finset.union_empty]
    exact ⟨by simp, Finset.card_empty, (Nat.add_zero _).symm, hgp₀⟩
  | succ m ih =>
    obtain ⟨hsub_cand, hcard_m, hcard_U, hgp_m⟩ :=
      ih (by omega) (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk))
    have hm_lt : m < R := by omega
    have hk_mem : P_step ⟨m, hm_lt⟩ ∈ candidateSet H K_prev (stepPrefix P_step m) :=
      hstep ⟨m, hm_lt⟩ (Nat.lt_succ_self m)
    have hk_cand0 := candidateSet_anti_right H K_prev (Finset.empty_subset _) hk_mem
    have hk_not_P : P_step ⟨m, hm_lt⟩ ∉ stepPrefix P_step m := fun h ↦
      notMem_union_of_mem_candidateSet hR (by omega) hk_mem (Finset.mem_union_right _ h)
    rw [stepPrefix_succ P_step hm_lt]
    have hsub' : ((insert (P_step ⟨m, hm_lt⟩) (stepPrefix P_step m) : Finset (PG F R)) :
        Set (PG F R)) ⊆ candidateSet H K_prev ∅ := fun x hx ↦
      (Finset.mem_insert.mp (Finset.mem_coe.mp hx)).elim (fun hxk ↦ hxk ▸ hk_cand0)
        (fun hxP ↦ hsub_cand hxP)
    have hcard_succ : (insert (P_step ⟨m, hm_lt⟩) (stepPrefix P_step m)).card = m + 1 := by
      rw [Finset.card_insert_of_notMem hk_not_P, hcard_m]
    refine ⟨hsub', hcard_succ, ?_,
      inGeneralPosition_union_insert_of_mem_candidateSet hR (by omega) hgp_m hk_mem⟩
    rw [Finset.card_union_of_disjoint (disjoint_prev_of_skew hdisj (hsub'.trans Set.sdiff_subset)),
      hcard_succ]

/-- Full-step specialization of `stepPrefix_properties` at `m = R`. -/
theorem stepSet_properties (hR : 2 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev : Finset (PG F R)} {P_step : Fin R → PG F R} (hK_card : R - 1 ≤ K_prev.card)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hgp₀ : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hstep : ∀ k : Fin R, P_step k ∈ candidateSet H K_prev (stepPrefix P_step k.1)) :
    let P_w := Finset.univ.image P_step
    (P_w : Set (PG F R)) ⊆ candidateSet H K_prev ∅ ∧ P_w.card = R ∧
      (K_prev ∪ P_w).card = K_prev.card + R ∧
      Projectivization.InGeneralPosition R (fun x : (K_prev ∪ P_w : Finset (PG F R)) ↦ x.1) := by
  have heq : stepPrefix P_step R = Finset.univ.image P_step := by
    rw [stepPrefix_def]; congr 1; ext j; simp
  have h := stepPrefix_properties hR hK_card hdisj hgp₀ le_rfl (fun k _ ↦ hstep k)
  rwa [heq] at h

/-- **Hyperplane coverage by $\mathcal{P}_{w, R}$**. -/
theorem isRhoCovered_of_mem_hyperplane (hR : 1 ≤ R) {H : PGSubspace F R} {P_w : Finset (PG F R)}
    (hH : IsProjectiveHyperplane H) (hP_sub : (P_w : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hP_card : P_w.card = R) (hgp : Projectivization.InGeneralPosition R (fun x : P_w ↦ x.1))
    {Q : PG F R} (hQ : Q ∈ H) : IsRhoCovered (P_w : Set (PG F R)) (R - 1) Q := by
  have hind := independent_of_subset_of_card_le Finset.Subset.rfl hP_card.le hgp
  have hle := Projectivization.Subspace.submodule.monotone
    (Projectivization.Subspace.span_le_subspace_iff.mpr hP_sub)
  have hdimV := (finrank_subspaceV_of_independent hind).trans hP_card
  have heq_sub : Projectivization.Subspace.span (P_w : Set (PG F R)) = H :=
    Projectivization.Subspace.submodule.injective
      (Submodule.eq_of_le_of_finrank_eq hle (hdimV.trans (isProjectiveHyperplane_iff.mp hH).symm))
  exact isRhoCovered_iff.mpr ⟨P_w, Set.Subset.rfl, by omega, hind, by rwa [heq_sub]⟩

theorem disjoint_uncoveredSet_hyperplane (hR : 1 ≤ R) [DecidableEq (PG F R)] {H : PGSubspace F R}
    {K_prev P_w : Finset (PG F R)} (hH : IsProjectiveHyperplane H)
    (hP_sub : (P_w : Set (PG F R)) ⊆ (H : Set (PG F R))) (hP_card : P_w.card = R)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_w : Finset (PG F R)) ↦ x.1)) :
    Disjoint (uncoveredSet ((K_prev ∪ P_w : Finset (PG F R)) : Set (PG F R)))
      (H : Set (PG F R)) :=
  Set.disjoint_right.mpr fun _ hQ hunc ↦ hunc.2 <|
    (isRhoCovered_of_mem_hyperplane hR hH hP_sub hP_card
      (inGeneralPosition_mono_finset Finset.subset_union_right hgp) hQ).mono
      (Finset.coe_subset.mpr Finset.subset_union_right)

/-- **Uncovered-point drop inequality**. -/
theorem ncard_uncoveredSet_union_add_deltaCount_le [Finite F] (hR : 1 ≤ R) [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_w : Finset (PG F R)} {P₀ : PG F R}
    (hH : IsProjectiveHyperplane H) (hP_sub : (P_w : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hP_card : P_w.card = R)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_w : Finset (PG F R)) ↦ x.1)) (hP₀ : P₀ ∈ P_w) :
    (uncoveredSet ((K_prev ∪ P_w : Finset (PG F R)) : Set (PG F R))).ncard +
        deltaCount H (K_prev : Set (PG F R)) P₀ +
        (uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard ≤
      (uncoveredSet (K_prev : Set (PG F R))).ncard := by
  set U₀ := uncoveredSet (K_prev : Set (PG F R))
  set U₁ := uncoveredSet ((K_prev ∪ P_w : Finset (PG F R)) : Set (PG F R))
  set N₀ := newlyCoveredOutside H (K_prev : Set (PG F R)) P₀
  set I₀ := U₀ ∩ (H : Set (PG F R))
  have hU₁_sub_U₀ : U₁ ⊆ U₀ := uncoveredSet_anti (Finset.coe_subset.mpr Finset.subset_union_left)
  have hdisj_U₁_H := disjoint_uncoveredSet_hyperplane hR hH hP_sub hP_card hgp
  have hdisj_U₁_N₀ : Disjoint U₁ N₀ := Set.disjoint_left.mpr fun B hBU₁ hBN₀ ↦ hBU₁.2 <|
    hBN₀.2.mono fun x hx ↦ (Set.mem_insert_iff.mp hx).elim
      (fun hxP ↦ by rw [hxP]; exact Finset.mem_coe.mpr (Finset.mem_union_right _ hP₀))
      (fun hxK ↦ Finset.mem_coe.mpr (Finset.mem_union_left _ hxK))
  have hdisj_12_3 : Disjoint (U₁ ∪ N₀) I₀ := Set.disjoint_left.mpr fun B hB hBI₀ ↦
    hB.elim (fun h₁ ↦ Set.disjoint_left.mp hdisj_U₁_H h₁ hBI₀.2) (fun h₂ ↦ h₂.1.2 hBI₀.2)
  have hle := Set.ncard_le_ncard (t := U₀) (s := U₁ ∪ N₀ ∪ I₀) (fun B hB ↦
    hB.elim (fun h12 ↦ h12.elim (fun h₁ ↦ hU₁_sub_U₀ h₁) (fun h₂ ↦ h₂.1.1)) (fun h₃ ↦ h₃.1))
    (Set.toFinite U₀)
  rwa [Set.ncard_union_eq hdisj_12_3 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj_U₁_N₀ (Set.toFinite _) (Set.toFinite _), ← deltaCount_def] at hle

/-- **Sufficient numerical criterion for candidate nonemptiness** (`1 ≤ i ≤ R - 1`). -/
theorem candidateSet_nonempty_of_lt_of_le_sub_one [Fintype F] {w i : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (hi₁ : 1 ≤ i) (hi₂ : i ≤ R - 1)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hsuff : (bCount R w i : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    (candidateSet H K_prev P_prev).Nonempty := by
  obtain ⟨_, hlo⟩ := ncard_candidateSet_bounds_of_le_sub_one hR hw hi₁ hi₂ hH hdisj hP_sub
    hK_card hP_card hgp
  have hth_pos : (0 : ℝ) < theta (R - 3) (Fintype.card F) :=
    Nat.cast_pos.mpr (theta_pos (R - 3) (two_le_card_field F))
  exact Set.nonempty_of_ncard_ne_zero
    (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hth_pos (sub_pos.mpr hsuff)) hlo)).ne'

theorem candidateSet_nonempty_of_bCount_le_card_add_one [Fintype F] {w i : ℕ}
    [DecidableEq (PG F R)] {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)}
    (hR : 3 ≤ R) (hw : 1 ≤ w) (hi₁ : 1 ≤ i) (hi₂ : i ≤ R - 1)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = i - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hle : bCount R w i ≤ Fintype.card F + 1) : (candidateSet H K_prev P_prev).Nonempty :=
  candidateSet_nonempty_of_lt_of_le_sub_one hR hw hi₁ hi₂ hH hdisj hP_sub hK_card hP_card hgp <|
    lt_of_le_of_lt (by exact_mod_cast hle) (add_one_lt_pow_sub_one_div hR (two_le_card_field F))

/-- **Sufficient numerical criterion for candidate nonemptiness at `i = R`**. -/
theorem candidateSet_nonempty_top_of_lt [Fintype F] {w : ℕ} [DecidableEq (PG F R)]
    {H : PGSubspace F R} {K_prev P_prev : Finset (PG F R)} (hR : 3 ≤ R)
    (hH : IsProjectiveHyperplane H) (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_prev : Set (PG F R)) ⊆ (H : Set (PG F R)))
    (hK_card : K_prev.card = w * R) (hP_card : P_prev.card = R - 1)
    (hgp : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_prev : Finset (PG F R)) ↦ x.1))
    (hsuff : (bCount R w R : ℝ) + (Fintype.card F : ℝ) <
      ((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1)) :
    (candidateSet H K_prev P_prev).Nonempty := by
  have hq : 2 ≤ Fintype.card F := two_le_card_field F
  obtain ⟨_, hlo⟩ := ncard_candidateSet_bounds_top hR hH hdisj hP_sub hK_card hP_card hgp
  rw [candidateSet_top_lower_bound_split hR hq] at hlo
  have hterm1 : 0 < (Fintype.card F : ℝ) ^ (R - 3) *
      (((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) -
        (bCount R w R : ℝ) - (Fintype.card F : ℝ)) :=
    mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (by linarith)
  have hterm2 : 0 ≤ if R = 3 then (0 : ℝ) else (theta (R - 4) (Fintype.card F) : ℝ) *
      (((Fintype.card F : ℝ) ^ R - 1) / ((Fintype.card F : ℝ) ^ (R - 2) - 1) -
        (bCount R w R : ℝ)) := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hposR := lt_of_lt_of_le (add_pos_of_pos_of_nonneg hterm1 hterm2) hlo
  have hncard_pos : 0 < (candidateSet H K_prev P_prev).ncard := by exact_mod_cast hposR
  exact Set.nonempty_of_ncard_ne_zero hncard_pos.ne'

/-! ### 4. Choice of the leading point -/

/-- Auxiliary subspace $\Sigma_w^j(B) = \langle D \cup \{B\} \rangle$. -/
def subspaceSigma (D : Finset (PG F R)) (B : PG F R) : PGSubspace F R :=
  Projectivization.Subspace.span (insert B (D : Set (PG F R)))
theorem subspaceSigma_def (D : Finset (PG F R)) (B : PG F R) :
    subspaceSigma D B = Projectivization.Subspace.span (insert B (D : Set (PG F R))) := by rfl

/-- Intersection subspace $\Gamma_w^j(B) = \Sigma_w^j(B) \cap \Pi_w$. -/
def subspaceGamma (H : PGSubspace F R) (D : Finset (PG F R)) (B : PG F R) : PGSubspace F R :=
  subspaceSigma D B ⊓ H
theorem subspaceGamma_def (H : PGSubspace F R) (D : Finset (PG F R)) (B : PG F R) :
    subspaceGamma H D B = subspaceSigma D B ⊓ H := by rfl
@[simp, grind =]
theorem mem_subspaceGamma_iff {H : PGSubspace F R} {D : Finset (PG F R)} {B P : PG F R} :
    P ∈ subspaceGamma H D B ↔ P ∈ subspaceSigma D B ∧ P ∈ H := by rfl

/-- Affine-like candidate trace $\Gamma_w^{j*}(B) = \Gamma_w^j(B) \setminus \mathfrak{T}_{w, 1}$. -/
noncomputable def affineGamma (H : PGSubspace F R) (K_prev D : Finset (PG F R)) (B : PG F R) :
    Set (PG F R) := (subspaceGamma H D B : Set (PG F R)) \ forbiddenUnion H K_prev ∅
theorem affineGamma_def (H : PGSubspace F R) (K_prev D : Finset (PG F R)) (B : PG F R) :
    affineGamma H K_prev D B =
      (subspaceGamma H D B : Set (PG F R)) \ forbiddenUnion H K_prev ∅ := by rfl
@[simp, grind =]
theorem mem_affineGamma_iff {H : PGSubspace F R} {K_prev D : Finset (PG F R)} {B P : PG F R} :
    P ∈ affineGamma H K_prev D B ↔
      P ∈ subspaceGamma H D B ∧ P ∉ forbiddenUnion H K_prev ∅ := by rfl

theorem affineGamma_subset_candidateSet (H : PGSubspace F R) (K_prev D : Finset (PG F R))
    (B : PG F R) : affineGamma H K_prev D B ⊆ candidateSet H K_prev ∅ := fun _ hP ↦ ⟨hP.1.2, hP.2⟩
theorem notMem_subspaceV_of_mem_uncoveredSet (hR : 1 ≤ R) {K_prev D : Finset (PG F R)}
    {B : PG F R} (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD : D ∈ K_prev.powersetCard (R - 1)) (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) :
    B ∉ subspaceV D := by
  classical
  intro hBD; obtain ⟨hDK, hD_card⟩ := Finset.mem_powersetCard.mp hD
  obtain ⟨Q₀, hQ₀⟩ := Finset.nonempty_of_ne_empty (s := K_prev \ D) fun he ↦ by
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp he); omega
  obtain ⟨hQ₀K, hQ₀D⟩ := Finset.mem_sdiff.mp hQ₀
  let T : Finset (PG F R) := insert Q₀ D
  have hTK : T ⊆ K_prev := Finset.insert_subset hQ₀K hDK
  have hT_card : T.card = R := by rw [Finset.card_insert_of_notMem hQ₀D, hD_card]; omega
  exact hB.2 <| isRhoCovered_iff.mpr ⟨T, Finset.coe_subset.mpr hTK, by omega,
    independent_of_subset_of_card_le hTK hT_card.le hgp,
    Projectivization.Subspace.span_le_span (Finset.coe_subset.mpr (Finset.subset_insert Q₀ D)) hBD⟩
theorem isProjectiveHyperplane_subspaceSigma (hR : 1 ≤ R) {K_prev D : Finset (PG F R)}
    {B : PG F R} (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD : D ∈ K_prev.powersetCard (R - 1)) (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) :
    IsProjectiveHyperplane (subspaceSigma D B) := by
  classical
  have hB_notV := notMem_subspaceV_of_mem_uncoveredSet hR hK_card hgp hD hB
  have hBD : B ∉ D := fun hm ↦
    hB_notV (Projectivization.Subspace.subset_span (D : Set (PG F R)) hm)
  have hli_ins : LinearIndepOn F Projectivization.rep
      ((insert B D : Finset (PG F R)) : Set (PG F R)) := by
    rw [Finset.coe_insert]
    exact linearIndepOn_insert_of_notMem_span (independent_of_mem_powersetCard hgp hD) hB_notV
  have hdim := finrank_subspaceV_of_independent (Projectivization.independent_iff.mpr hli_ins)
  rw [isProjectiveHyperplane_iff, subspaceSigma_def, ← Finset.coe_insert, ← subspaceV_def, hdim,
    Finset.card_insert_of_notMem hBD, (Finset.mem_powersetCard.mp hD).2]; omega
theorem ncard_subspaceGamma_eq_theta [Fintype F] (hR : 2 ≤ R) {H : PGSubspace F R}
    {K_prev D : Finset (PG F R)} {B : PG F R} (hH : IsProjectiveHyperplane H)
    (hK_card : R ≤ K_prev.card) (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD : D ∈ K_prev.powersetCard (R - 1))
    (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    (subspaceGamma H D B : Set (PG F R)).ncard = theta (R - 2) (Fintype.card F) :=
  ncard_inf_of_isProjectiveHyperplane_ne hR
    (isProjectiveHyperplane_subspaceSigma (by omega) hK_card hgp hD hB) hH fun heq ↦ hBH <|
      heq ▸ Projectivization.Subspace.subset_span (insert B (D : Set (PG F R))) (Set.mem_insert B _)

/-- Upper bound `(affineGamma H K_prev D B).ncard ≤ q ^ (R - 2)`. -/
theorem ncard_affineGamma_le [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w) {H : PGSubspace F R}
    {K_prev D : Finset (PG F R)} {B : PG F R} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD : D ∈ K_prev.powersetCard (R - 1))
    (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    (affineGamma H K_prev D B).ncard ≤ Fintype.card F ^ (R - 2) := by
  classical
  have hK_ge : R ≤ K_prev.card := by have := Nat.mul_le_mul_right R hw; omega
  have hncard_G := ncard_subspaceGamma_eq_theta (by omega) hH hK_ge hgp hD hB hBH
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp
  have hDU : D ∈ (K_prev ∪ ∅ : Finset (PG F R)).powersetCard (R - 1) := by simpa using hD
  have hncard_T := ncard_subspaceT_of_ne hR hH hdisj (by simp) hgpU hDU
    (ne_prev_of_mem_powersetCard_of_le_sub_one (i := 1) le_rfl (by omega) (by simp) hDU)
  have hT_sub_G : (subspaceT H D : Set (PG F R)) ⊆ (subspaceGamma H D B : Set (PG F R)) :=
    fun x hx ↦ ⟨Projectivization.Subspace.span_le_span (Set.subset_insert B _) hx.1, hx.2⟩
  have hsub : affineGamma H K_prev D B ⊆
      (subspaceGamma H D B : Set (PG F R)) \ (subspaceT H D : Set (PG F R)) :=
    Set.sdiff_subset_sdiff_right fun x hx ↦ by rw [forbiddenUnion_def]; exact Set.mem_biUnion hDU hx
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_sdiff hT_sub_G (Set.toFinite _), hncard_G, hncard_T] at hle
  have hrec := theta_succ (R - 3) (two_le_card_field F)
  rw [show R - 3 + 1 = R - 2 by omega] at hrec; omega

/-- **Incidence characterization of `newlyCoveredOutside`**. -/
theorem mem_newlyCoveredOutside_iff_exists_affineGamma (hR : 2 ≤ R) {H : PGSubspace F R}
    {K_prev : Finset (PG F R)} {P B : PG F R} (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hP : P ∈ candidateSet H K_prev ∅)
    (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    B ∈ newlyCoveredOutside H (K_prev : Set (PG F R)) P ↔
      ∃ D ∈ K_prev.powersetCard (R - 1), P ∈ affineGamma H K_prev D B := by
  classical
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp
  rw [mem_newlyCoveredOutside_iff]
  refine ⟨fun ⟨_, hcov⟩ ↦ ?_, fun ⟨D, hD, hPG⟩ ↦ ⟨⟨hB, hBH⟩, ?_⟩⟩
  · obtain ⟨T, hT_sub, hT_card, hindT, hBT⟩ := isRhoCovered_iff.mp hcov
    have hPT : P ∈ T := by
      by_contra hPT
      exact hB.2 (isRhoCovered_iff.mpr ⟨T, fun x hx ↦
        (Set.mem_insert_iff.mp (hT_sub hx)).resolve_left (fun hxP ↦ hPT (hxP ▸ hx)),
        hT_card, hindT, hBT⟩)
    let D : Finset (PG F R) := T.erase P
    have hDK : D ⊆ K_prev := fun x hx ↦ Finset.mem_coe.mp
      ((Set.mem_insert_iff.mp (hT_sub (Finset.mem_of_mem_erase hx))).resolve_left
        (Finset.ne_of_mem_erase hx))
    have hD_mem : D ∈ K_prev.powersetCard (R - 1) :=
      Finset.mem_powersetCard.mpr ⟨hDK, by rw [Finset.card_erase_of_mem hPT]; omega⟩
    have hSig := isProjectiveHyperplane_subspaceSigma (by omega) hK_card hgp hD_mem hB
    have hle_sub : (subspaceSigma D B).submodule ≤ (subspaceV T).submodule := by
      apply Projectivization.Subspace.submodule.monotone
      rw [subspaceSigma_def, Projectivization.Subspace.span_le_subspace_iff]; intro x hx
      exact (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hBT) (fun hxD ↦
        Projectivization.Subspace.subset_span (T : Set (PG F R)) (Finset.mem_of_mem_erase hxD))
    have hdimT : Module.finrank F (subspaceV T).submodule = R := by
      rw [finrank_subspaceV_of_independent hindT]; omega
    have heq : subspaceSigma D B = subspaceV T := Projectivization.Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq hle_sub
        ((isProjectiveHyperplane_iff.mp hSig).trans hdimT.symm)
    exact ⟨D, hD_mem, ⟨⟨heq.symm ▸ Projectivization.Subspace.subset_span (T : Set (PG F R)) hPT,
      hP.1⟩, hP.2⟩⟩
  · have hDU : D ∈ (K_prev ∪ ∅ : Finset (PG F R)).powersetCard (R - 1) := by simpa using hD
    have hind_ins := independent_insert_of_mem_candidateSet hgpU hDU hP
    have hPD : P ∉ D := fun hm ↦ notMem_union_of_mem_candidateSet hR (by simp; omega) hP
      (Finset.mem_union_left _ ((Finset.mem_powersetCard.mp hD).1 hm))
    have hcard_ins : (insert P D).card = R := by
      rw [Finset.card_insert_of_notMem hPD, (Finset.mem_powersetCard.mp hD).2]; omega
    have hSig := isProjectiveHyperplane_subspaceSigma (by omega) hK_card hgp hD hB
    have hle_sub : (subspaceV (insert P D)).submodule ≤ (subspaceSigma D B).submodule := by
      apply Projectivization.Subspace.submodule.monotone
      rw [subspaceV_def, Projectivization.Subspace.span_le_subspace_iff]; intro x hx
      exact (Finset.mem_insert.mp (Finset.mem_coe.mp hx)).elim (fun hxP ↦ hxP ▸ hPG.1.1)
        (fun hxD ↦ Projectivization.Subspace.subset_span (insert B (D : Set (PG F R)))
          (Set.mem_insert_of_mem B hxD))
    have hdim_ins := (finrank_subspaceV_of_independent hind_ins).trans hcard_ins
    have heq : subspaceV (insert P D) = subspaceSigma D B :=
      Projectivization.Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq hle_sub
        (hdim_ins.trans (isProjectiveHyperplane_iff.mp hSig).symm)
    have hB_mem : B ∈ Projectivization.Subspace.span
        ((insert P D : Finset (PG F R)) : Set (PG F R)) := by
      rw [← subspaceV_def, heq]
      exact Projectivization.Subspace.subset_span (insert B (D : Set (PG F R))) (Set.mem_insert B _)
    refine isRhoCovered_iff.mpr ⟨insert P D, fun x hx ↦ ?_, by omega, hind_ins, hB_mem⟩
    exact (Finset.mem_insert.mp (Finset.mem_coe.mp hx)).elim (fun hxP ↦ by rw [hxP]; simp)
      (fun hxD ↦ Set.mem_insert_of_mem P ((Finset.mem_powersetCard.mp hD).1 hxD))

/-- Union $\bigcup_{D} \Gamma_w^{j*}(B)$ of candidate traces covering an uncovered point `B`. -/
noncomputable def affineGammaUnion (H : PGSubspace F R) (K_prev : Finset (PG F R))
    (B : PG F R) : Set (PG F R) := ⋃ D ∈ K_prev.powersetCard (R - 1), affineGamma H K_prev D B
theorem affineGammaUnion_def (H : PGSubspace F R) (K_prev : Finset (PG F R)) (B : PG F R) :
    affineGammaUnion H K_prev B =
      ⋃ D ∈ K_prev.powersetCard (R - 1), affineGamma H K_prev D B := by rfl

/-- **Double-counting identity for `sumDelta`**. -/
theorem sumDelta_eq_sum_ncard_affineGammaUnion [Finite F] (hR : 2 ≤ R) {H : PGSubspace F R}
    {K_prev : Finset (PG F R)} (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1)) :
    sumDelta H K_prev =
      ∑ B ∈ (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset,
        (affineGammaUnion H K_prev B).ncard := by
  classical
  let C := (Set.toFinite (candidateSet H K_prev ∅)).toFinset
  let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  rw [sumDelta_eq_sum_toFinset]
  have hLHS : ∀ P ∈ C, deltaCount H (K_prev : Set (PG F R)) P =
      (U.filter (fun B ↦ B ∈ newlyCoveredOutside H (K_prev : Set (PG F R)) P)).card := fun P _ ↦ by
    rw [deltaCount_def, ← Set.ncard_coe_finset]; congr 1; ext B
    simp only [Finset.mem_filter, U, Set.Finite.mem_toFinset, Set.mem_sdiff, SetLike.mem_coe,
      mem_newlyCoveredOutside_iff, and_self_left]
  have hRHS : ∀ B ∈ U, (affineGammaUnion H K_prev B).ncard =
      (C.filter (fun P ↦ B ∈ newlyCoveredOutside H (K_prev : Set (PG F R)) P)).card :=
      fun B hBU ↦ by
    obtain ⟨hB_unc, hBH⟩ := (Set.Finite.mem_toFinset _).mp hBU
    rw [← Set.ncard_coe_finset]; congr 1; ext P
    simp only [SetLike.mem_coe, Finset.mem_filter, C, Set.Finite.mem_toFinset]
    exact ⟨fun hP_un ↦ let ⟨D, hD, hPG⟩ := Set.mem_iUnion₂.mp hP_un
        have hPC := affineGamma_subset_candidateSet H K_prev D B hPG
        ⟨hPC, (mem_newlyCoveredOutside_iff_exists_affineGamma hR hK_card hgp hPC hB_unc hBH).mpr
          ⟨D, hD, hPG⟩⟩,
      fun ⟨hPC, hB_new⟩ ↦ let ⟨D, hD, hPG⟩ :=
          (mem_newlyCoveredOutside_iff_exists_affineGamma hR hK_card hgp hPC hB_unc hBH).mp hB_new
        Set.mem_iUnion₂.mpr ⟨D, hD, hPG⟩⟩
  rw [Finset.sum_congr rfl hLHS, Finset.sum_congr rfl hRHS]
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm

/-- **Leading-point existence exceeding the average gain**. -/
theorem exists_leading_point_ge_avg [Finite F] {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    (hne : (candidateSet H K_prev ∅).Nonempty) :
    ∃ A₁ ∈ candidateSet H K_prev ∅,
      sumDelta H K_prev ≤
        (candidateSet H K_prev ∅).ncard * deltaCount H (K_prev : Set (PG F R)) A₁ ∧
      (sumDelta H K_prev : ℝ) / ((candidateSet H K_prev ∅).ncard : ℝ) ≤
        (deltaCount H (K_prev : Set (PG F R)) A₁ : ℝ) := by
  let C := (Set.toFinite (candidateSet H K_prev ∅)).toFinset
  obtain ⟨A₁, hA₁C, hmax⟩ := Finset.exists_max_image C (deltaCount H (K_prev : Set (PG F R)))
    ((Set.Finite.toFinset_nonempty _).mpr hne)
  have hC_card : C.card = (candidateSet H K_prev ∅).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hnat : sumDelta H K_prev ≤
      (candidateSet H K_prev ∅).ncard * deltaCount H (K_prev : Set (PG F R)) A₁ := by
    rw [sumDelta_eq_sum_toFinset]
    exact (Finset.sum_le_sum hmax).trans_eq (by rw [Finset.sum_const, hC_card, smul_eq_mul])
  refine ⟨A₁, (Set.Finite.mem_toFinset _).mp hA₁C, hnat, ?_⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne)), mul_comm]
  exact_mod_cast hnat

end StepProperties

end Papers.arxiv_2310_02715
