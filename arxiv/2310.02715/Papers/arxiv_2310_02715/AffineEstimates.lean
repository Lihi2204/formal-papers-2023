module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Davydov, Stefano Marcugini,
   Fernanda Pambianco, "Further results on covering codes with radius R and codimension tR + 1",
   arXiv:2310.02715 (v2), https://arxiv.org/abs/2310.02715. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02715.ConstructionBTrace

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Trace Lower Bounds and Stepwise Product Estimates for Construction B

This module formalizes Subsection 3.1 and the combinatorial/projective-geometric part of
Subsection 3.2 (through Eq. (3.9)) of Davydov, Marcugini, and Pambianco (`arXiv:2310.02715v2`)
under standard Lean axioms:

1. **Affine trace sets and pairwise intersection bound**: `wideGamma` ($\widehat{\Gamma}_{w, B}^j$),
   `wideGammaUnion`, the repaired double-counting bridge
   `affineGammaUnion = candidateSet ∩ wideGammaUnion` (`wideGammaUnion \ forbiddenUnion`),
   exact cardinality `(wideGamma H D B).ncard = q ^ (R - 2)`, distinctness of `subspaceSigma` and
   `subspaceGamma`, and `(wideGamma H D₁ B ∩ wideGamma H D₂ B).ncard ≤ q ^ (R - 3)`.
2. **Bonferroni inclusion-exclusion and Lemma 3.1**: `le_ncard_biUnion_sub_half_offDiag`, `gMin`,
   `wideGammaUnion_ncard_ge`, `gMin_ge`, and `wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard`.
3. **Stepwise uncovered-point product bound (Lemma 3.2)**: `ncard_uncoveredSet_union_le_mul` and
   `ncard_uncoveredSet_trace_le`.

## Main declarations

* `Papers.arxiv_2310_02715.wideGamma`, `Papers.arxiv_2310_02715.wideGammaUnion`,
  `Papers.arxiv_2310_02715.gMin`,
  `Papers.arxiv_2310_02715.gMin_eq_zero_of_not_nonempty`.
* `Papers.arxiv_2310_02715.ncard_wideGamma`,
  `Papers.arxiv_2310_02715.ncard_inter_wideGamma_le`,
  `Papers.arxiv_2310_02715.le_ncard_biUnion_sub_half_offDiag`.
* `Papers.arxiv_2310_02715.wideGammaUnion_ncard_ge`, `Papers.arxiv_2310_02715.gMin_ge`,
  `Papers.arxiv_2310_02715.wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard`.
* `Papers.arxiv_2310_02715.ncard_uncoveredSet_union_le_mul`,
  `Papers.arxiv_2310_02715.ncard_uncoveredSet_trace_le`.

## Source correspondence

* `main.tex` (`arXiv:2310.02715v2`, Section 3, lines 568–680):
  * Lines 573–639: `wideGamma`, `wideGammaUnion`,
    `ncard_wideGamma`, `ncard_inter_wideGamma_le`, `wideGammaUnion_ncard_ge`, `gMin_ge`.
  * Lines 644–680:
    `ncard_uncoveredSet_union_le_mul`, `ncard_uncoveredSet_trace_le`.

## Formalization notes

* In Section 3.1 of `arXiv:2310.02715v2`, Eq. (3.2) writes
  $\mathbb{S}_w = \sum_{B \in \mathscr{U}_{w-1} \setminus \Pi_w}
  \#\bigcup_{j=1}^{\mathfrak{B}_{w, 1}} \widehat{\Gamma}_{w, B}^j$ without intersecting
  $\bigcup_j \widehat{\Gamma}_{w, B}^j$ with $\Pi_{w, 1} = \Pi_w \setminus \mathfrak{T}_{w, 1}$
  for $w \ge 2$ (`affineGammaUnion = candidateSet ∩ wideGammaUnion`). Lemma
  `wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard` accounts explicitly for the deleted
  forbidden points (`≤ bCount R w 1 * theta (R - 3) q`).
-/

public section

namespace Papers.arxiv_2310_02715

open Finset Function Set

private lemma two_le_card_field' (F : Type*) [Field F] [Fintype F] : 2 ≤ Fintype.card F :=
  Fintype.one_lt_card

private lemma independent_of_subset_of_card_le' {F : Type*} [Field F] {N m : ℕ}
    {D U : Finset (PG F N)} (hsub : D ⊆ U) (hcard : D.card ≤ m)
    (hgp : Projectivization.InGeneralPosition m (fun x : U ↦ x.1)) :
    Projectivization.Independent (fun x : D ↦ x.1) :=
  (hgp.comp_injective (h := fun x : D ↦ (⟨x.1, hsub x.2⟩ : U))
    (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → PG F N) h)) Finset.univ
    (by simp [hcard])).comp_injective
    (h := fun x : D ↦ ⟨x, Finset.mem_univ x⟩) (fun _ _ h ↦ Subtype.mk.inj h)

private lemma finrank_subspaceV_of_independent' {F : Type*} [Field F] {R : ℕ}
    {D : Finset (PG F R)} (hind : Projectivization.Independent (fun x : D ↦ x.1)) :
    Module.finrank F (subspaceV D).submodule = D.card := by
  rw [subspaceV_def, Projectivization.Subspace.submodule_span_eq_span_rep]
  have himg : Projectivization.rep '' (D : Set (PG F R)) = Set.range (fun x : D ↦ x.1.rep) := by
    ext v; simp
  rw [himg]
  exact (linearIndependent_iff_card_eq_finrank_span.mp
    (Projectivization.independent_iff.mp hind)).symm.trans (Fintype.card_coe D)

section AffineSets

variable {F : Type*} [Field F] {R : ℕ}

/-- Affine point set $\widehat{\Gamma}_{w, B}^j = \Gamma_{w, B}^j \setminus \mathcal{T}_{w, 1}^j$
giving `q^(R - 2)` candidate points in `PG F R` covering `B`. -/
def wideGamma (H : PGSubspace F R) (D : Finset (PG F R)) (B : PG F R) : Set (PG F R) :=
  (subspaceGamma H D B : Set (PG F R)) \ (subspaceT H D : Set (PG F R))

/-- Definitional unfolding of `wideGamma`. -/
theorem wideGamma_def (H : PGSubspace F R) (D : Finset (PG F R)) (B : PG F R) :
    wideGamma H D B = (subspaceGamma H D B : Set (PG F R)) \ (subspaceT H D : Set (PG F R)) := by
  rfl

/-- Membership characterization for `wideGamma`. -/
@[simp, grind =]
theorem mem_wideGamma_iff {H : PGSubspace F R} {D : Finset (PG F R)} {B P : PG F R} :
    P ∈ wideGamma H D B ↔ P ∈ subspaceGamma H D B ∧ P ∉ subspaceT H D := by
  rfl

/-- Union $\bigcup_{D \in \binom{K_{w-1}}{R - 1}} \widehat{\Gamma}_{w, B}^D$ of affine sets
covering `B`. -/
noncomputable def wideGammaUnion (H : PGSubspace F R) (K_prev : Finset (PG F R)) (B : PG F R) :
    Set (PG F R) := by
  classical exact ⋃ D ∈ K_prev.powersetCard (R - 1), wideGamma H D B

/-- Definitional unfolding of `wideGammaUnion`. -/
theorem wideGammaUnion_def (H : PGSubspace F R) (K_prev : Finset (PG F R)) (B : PG F R) :
    wideGammaUnion H K_prev B = by
      classical exact ⋃ D ∈ K_prev.powersetCard (R - 1), wideGamma H D B := by
  rfl

/-- Membership characterization for `wideGammaUnion`. -/
@[simp, grind =]
theorem mem_wideGammaUnion_iff {H : PGSubspace F R} {K_prev : Finset (PG F R)} {B P : PG F R} :
    P ∈ wideGammaUnion H K_prev B ↔
      ∃ D : Finset (PG F R), D ⊆ K_prev ∧ D.card = R - 1 ∧ P ∈ wideGamma H D B := by
  classical
  rw [wideGammaUnion_def]
  simp only [Set.mem_iUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨D, ⟨hDK, hcard⟩, hP⟩ ↦ ⟨D, hDK, hcard, hP⟩,
    fun ⟨D, hDK, hcard, hP⟩ ↦ ⟨D, ⟨hDK, hcard⟩, hP⟩⟩

/-- Every `affineGamma` trace equals `candidateSet ∩ wideGamma`. -/
theorem affineGamma_eq_candidateSet_inter_wideGamma (H : PGSubspace F R)
    (K_prev D : Finset (PG F R)) (B : PG F R) (hDK : D ⊆ K_prev)
    (hcard : D.card = R - 1) :
    affineGamma H K_prev D B = candidateSet H K_prev ∅ ∩ wideGamma H D B := by
  classical
  have hDU : D ∈ (K_prev ∪ ∅ : Finset (PG F R)).powersetCard (R - 1) := by
    simpa [Finset.mem_powersetCard] using ⟨hDK, hcard⟩
  ext P
  simp only [affineGamma_def, candidateSet_def, wideGamma_def, Set.mem_inter_iff, Set.mem_sdiff,
    SetLike.mem_coe, mem_subspaceGamma_iff]
  refine ⟨fun ⟨⟨hPS, hPH⟩, hP_not⟩ ↦ ?_,
    fun ⟨⟨_, hP_not⟩, ⟨hPS, hPH⟩, _⟩ ↦ ⟨⟨hPS, hPH⟩, hP_not⟩⟩
  refine ⟨⟨hPH, hP_not⟩, ⟨⟨hPS, hPH⟩, fun hPT ↦ hP_not ?_⟩⟩
  rw [forbiddenUnion_def]
  exact Set.mem_biUnion hDU hPT

private lemma mem_affineGammaUnion_iff' {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    {B P : PG F R} :
    P ∈ affineGammaUnion H K_prev B ↔
      ∃ D : Finset (PG F R), D ⊆ K_prev ∧ D.card = R - 1 ∧ P ∈ affineGamma H K_prev D B := by
  classical
  rw [affineGammaUnion_def]
  simp only [Set.mem_iUnion, Finset.mem_powersetCard]
  exact ⟨fun ⟨D, ⟨hDK, hDc⟩, hP⟩ ↦ ⟨D, hDK, hDc, hP⟩,
    fun ⟨D, hDK, hDc, hP⟩ ↦ ⟨D, ⟨hDK, hDc⟩, hP⟩⟩

/-- Identity for the filtered candidate trace:
`affineGammaUnion` equals `candidateSet ∩ wideGammaUnion`. -/
theorem affineGammaUnion_eq_candidateSet_inter_wideGammaUnion (H : PGSubspace F R)
    (K_prev : Finset (PG F R)) (B : PG F R) :
    affineGammaUnion H K_prev B = candidateSet H K_prev ∅ ∩ wideGammaUnion H K_prev B := by
  classical
  ext P
  simp only [Set.mem_inter_iff, mem_affineGammaUnion_iff', mem_wideGammaUnion_iff]
  constructor
  · rintro ⟨D, hDK, hDc, hPD⟩
    rw [affineGamma_eq_candidateSet_inter_wideGamma H K_prev D B hDK hDc] at hPD
    exact ⟨hPD.1, D, hDK, hDc, hPD.2⟩
  · rintro ⟨hPC, D, hDK, hDc, hPW⟩
    refine ⟨D, hDK, hDc, ?_⟩
    rw [affineGamma_eq_candidateSet_inter_wideGamma H K_prev D B hDK hDc]
    exact ⟨hPC, hPW⟩

/-- `affineGammaUnion H K_prev B` equals `wideGammaUnion H K_prev B \ forbiddenUnion H K_prev ∅`. -/
theorem affineGammaUnion_eq_wideGammaUnion_sdiff (H : PGSubspace F R)
    (K_prev : Finset (PG F R)) (B : PG F R) :
    affineGammaUnion H K_prev B = wideGammaUnion H K_prev B \ forbiddenUnion H K_prev ∅ := by
  rw [affineGammaUnion_eq_candidateSet_inter_wideGammaUnion]
  ext P
  simp only [Set.mem_inter_iff, mem_candidateSet_iff, Set.mem_sdiff, mem_wideGammaUnion_iff]
  refine ⟨fun ⟨⟨_, hnf⟩, hW⟩ ↦ ⟨hW, hnf⟩, fun ⟨⟨D, hDK, hDc, hPW⟩, hnf⟩ ↦ ?_⟩
  have hmem : P ∈ subspaceGamma H D B := (mem_wideGamma_iff.mp hPW).1
  exact ⟨⟨(mem_subspaceGamma_iff.mp hmem).2, hnf⟩, D, hDK, hDc, hPW⟩

/-- Exact affine point count `#widehat{Γ}_{w, B}^j = q^(R - 2)`. -/
theorem ncard_wideGamma [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w) {H : PGSubspace F R}
    {K_prev D : Finset (PG F R)} {B : PG F R} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD : D ∈ K_prev.powersetCard (R - 1))
    (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    (wideGamma H D B).ncard = Fintype.card F ^ (R - 2) := by
  classical
  have hK_ge : R ≤ K_prev.card := by have := Nat.mul_le_mul_right R hw; omega
  have hncard_G := ncard_subspaceGamma_eq_theta (by omega) hH hK_ge hgp hD hB hBH
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp
  have hDU : D ∈ (K_prev ∪ ∅ : Finset (PG F R)).powersetCard (R - 1) := by simpa using hD
  have hncard_T := ncard_subspaceT_of_ne hR hH hdisj (by simp) hgpU hDU
    (ne_prev_of_mem_powersetCard_of_le_sub_one (i := 1) le_rfl (by omega) (by simp) hDU)
  have hT_sub_G : (subspaceT H D : Set (PG F R)) ⊆ (subspaceGamma H D B : Set (PG F R)) := by
    intro x hx
    rw [SetLike.mem_coe, mem_subspaceT_iff, subspaceV_def] at hx
    rw [SetLike.mem_coe, mem_subspaceGamma_iff, subspaceSigma_def]
    exact ⟨Projectivization.Subspace.span_le_span (Set.subset_insert B _) hx.1, hx.2⟩
  rw [wideGamma_def, Set.ncard_sdiff hT_sub_G (Set.toFinite _), hncard_G, hncard_T]
  have hrec := theta_succ_sub_theta (R - 3) (two_le_card_field' F)
  rwa [show R - 3 + 1 = R - 2 by omega] at hrec

/-- Distinct `(R - 1)`-subsets `D₁ ≠ D₂` produce distinct hyperplanes
`subspaceSigma D₁ B ≠ subspaceSigma D₂ B`. -/
theorem subspaceSigma_ne_of_ne (hR : 1 ≤ R) {K_prev D₁ D₂ : Finset (PG F R)} {B : PG F R}
    (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD₁ : D₁ ∈ K_prev.powersetCard (R - 1)) (hD₂ : D₂ ∈ K_prev.powersetCard (R - 1))
    (hne : D₁ ≠ D₂) (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) :
    subspaceSigma D₁ B ≠ subspaceSigma D₂ B := by
  classical
  obtain ⟨hD₁K, hcard₁⟩ := Finset.mem_powersetCard.mp hD₁
  obtain ⟨hD₂K, _⟩ := Finset.mem_powersetCard.mp hD₂
  intro heq
  obtain ⟨x, hx₂, hx₁⟩ := Finset.not_subset.mp
    (fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  let E : Finset (PG F R) := insert x D₁
  have hEK : E ⊆ K_prev := Finset.insert_subset (hD₂K hx₂) hD₁K
  have hE_card : E.card = R := by rw [Finset.card_insert_of_notMem hx₁, hcard₁]; omega
  have hindE := independent_of_subset_of_card_le' hEK hE_card.le hgp
  have hdimE := (finrank_subspaceV_of_independent' hindE).trans hE_card
  have hle : subspaceV E ≤ subspaceSigma D₁ B := by
    rw [subspaceV_def, Projectivization.Subspace.span_le_subspace_iff]; intro y hy
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with hyx | hy₁
    · rw [hyx, heq]
      change x ∈ subspaceSigma D₂ B
      rw [subspaceSigma_def]
      exact Projectivization.Subspace.subset_span (insert B (D₂ : Set (PG F R)))
        (Set.mem_insert_of_mem B hx₂)
    · change y ∈ subspaceSigma D₁ B
      rw [subspaceSigma_def]
      exact Projectivization.Subspace.subset_span (insert B (D₁ : Set (PG F R)))
        (Set.mem_insert_of_mem B hy₁)
  have hSig₁ := isProjectiveHyperplane_subspaceSigma hR hK_card hgp hD₁ hB
  have hVeq : subspaceV E = subspaceSigma D₁ B :=
    Projectivization.Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
        (hdimE.trans (isProjectiveHyperplane_iff.mp hSig₁).symm)
  have hB_mem : B ∈ Projectivization.Subspace.span (E : Set (PG F R)) := by
    rw [← subspaceV_def, hVeq, subspaceSigma_def]
    exact Projectivization.Subspace.subset_span _ (Set.mem_insert B _)
  exact (mem_uncoveredSet_iff.mp hB).2 <|
    isRhoCovered_iff.mpr ⟨E, Finset.coe_subset.mpr hEK, by omega, hindE, hB_mem⟩

/-- Distinct `(R - 1)`-subsets produce distinct `(R - 2)`-subspaces `subspaceGamma`. -/
theorem subspaceGamma_ne_of_ne (hR : 1 ≤ R) {H : PGSubspace F R}
    {K_prev D₁ D₂ : Finset (PG F R)} {B : PG F R} (hH : IsProjectiveHyperplane H)
    (hK_card : R ≤ K_prev.card)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD₁ : D₁ ∈ K_prev.powersetCard (R - 1)) (hD₂ : D₂ ∈ K_prev.powersetCard (R - 1))
    (hne : D₁ ≠ D₂) (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    subspaceGamma H D₁ B ≠ subspaceGamma H D₂ B := by
  intro heq
  have hSig₁ := isProjectiveHyperplane_subspaceSigma hR hK_card hgp hD₁ hB
  have hSig₂ := isProjectiveHyperplane_subspaceSigma hR hK_card hgp hD₂ hB
  have hne_Sig := subspaceSigma_ne_of_ne hR hK_card hgp hD₁ hD₂ hne hB
  have hdim_inf := finrank_inf_of_isProjectiveHyperplane_ne hSig₁ hSig₂ hne_Sig
  have hB_S₁ : B ∈ subspaceSigma D₁ B := by
    rw [subspaceSigma_def]; exact Projectivization.Subspace.subset_span _ (Set.mem_insert B _)
  have hB_S₂ : B ∈ subspaceSigma D₂ B := by
    rw [subspaceSigma_def]; exact Projectivization.Subspace.subset_span _ (Set.mem_insert B _)
  have hdim_G₁ : Module.finrank F (subspaceGamma H D₁ B).submodule = R - 1 := by
    have hgr := finrank_inf_hyperplane_add_one (L := subspaceSigma D₁ B) hH fun hsub ↦
      hBH (hsub hB_S₁)
    rw [isProjectiveHyperplane_iff.mp hSig₁, ← subspaceGamma_def] at hgr; omega
  have hG₁_le_S₁ : subspaceGamma H D₁ B ≤ subspaceSigma D₁ B := fun _ hx ↦
    (mem_subspaceGamma_iff.mp hx).1
  have hG₁_le_S₂ : subspaceGamma H D₁ B ≤ subspaceSigma D₂ B := by
    intro x hx
    have hx' : x ∈ subspaceGamma H D₂ B := heq ▸ hx
    exact (mem_subspaceGamma_iff.mp hx').1
  have hle_inf : subspaceGamma H D₁ B ≤ subspaceSigma D₁ B ⊓ subspaceSigma D₂ B :=
    fun _ hx ↦ ⟨hG₁_le_S₁ hx, hG₁_le_S₂ hx⟩
  have hG_eq : subspaceGamma H D₁ B = subspaceSigma D₁ B ⊓ subspaceSigma D₂ B :=
    Projectivization.Subspace.submodule.injective <|
      Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle_inf)
        (hdim_G₁.trans hdim_inf.symm)
  have hB_inf : B ∈ subspaceSigma D₁ B ⊓ subspaceSigma D₂ B := ⟨hB_S₁, hB_S₂⟩
  rw [← hG_eq] at hB_inf
  exact hBH (mem_subspaceGamma_iff.mp hB_inf).2

/-- Pairwise affine intersection bound:
`#(wideGamma H D₁ B ∩ wideGamma H D₂ B) ≤ q ^ (R - 3)` for `D₁ ≠ D₂`. -/
theorem ncard_inter_wideGamma_le [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w)
    {H : PGSubspace F R} {K_prev D₁ D₂ : Finset (PG F R)} {B : PG F R}
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hD₁ : D₁ ∈ K_prev.powersetCard (R - 1)) (hD₂ : D₂ ∈ K_prev.powersetCard (R - 1))
    (hne : D₁ ≠ D₂) (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    (wideGamma H D₁ B ∩ wideGamma H D₂ B).ncard ≤ Fintype.card F ^ (R - 3) := by
  classical
  have hK_ge : R ≤ K_prev.card := by have := Nat.mul_le_mul_right R hw; omega
  have hq : 2 ≤ Fintype.card F := two_le_card_field' F
  have hSig₁ := isProjectiveHyperplane_subspaceSigma (by omega) hK_ge hgp hD₁ hB
  have hSig₂ := isProjectiveHyperplane_subspaceSigma (by omega) hK_ge hgp hD₂ hB
  have hG_ne := subspaceGamma_ne_of_ne (by omega) hH hK_ge hgp hD₁ hD₂ hne hB hBH
  have hB_S₁ : B ∈ subspaceSigma D₁ B := by
    rw [subspaceSigma_def]; exact Projectivization.Subspace.subset_span _ (Set.mem_insert B _)
  have hB_S₂ : B ∈ subspaceSigma D₂ B := by
    rw [subspaceSigma_def]; exact Projectivization.Subspace.subset_span _ (Set.mem_insert B _)
  have hG₁_dim : Module.finrank F (subspaceGamma H D₁ B).submodule = R - 1 := by
    have h := finrank_inf_hyperplane_add_one (L := subspaceSigma D₁ B) hH fun hsub ↦
      hBH (hsub hB_S₁)
    rw [isProjectiveHyperplane_iff.mp hSig₁, ← subspaceGamma_def] at h; omega
  have hG₂_dim : Module.finrank F (subspaceGamma H D₂ B).submodule = R - 1 := by
    have h := finrank_inf_hyperplane_add_one (L := subspaceSigma D₂ B) hH fun hsub ↦
      hBH (hsub hB_S₂)
    rw [isProjectiveHyperplane_iff.mp hSig₂, ← subspaceGamma_def] at h; omega
  have hnot_le' : ¬ (subspaceGamma H D₂ B ≤ subspaceGamma H D₁ B) := fun hle ↦ hG_ne <|
    (Projectivization.Subspace.submodule.injective <| Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone hle) (hG₂_dim.trans hG₁_dim.symm)).symm
  have hG₁₂_gt : subspaceGamma H D₁ B < subspaceGamma H D₁ B ⊔ subspaceGamma H D₂ B :=
    lt_of_le_of_ne le_sup_left fun heq ↦ hnot_le' <|
      (le_sup_right : subspaceGamma H D₂ B ≤
        subspaceGamma H D₁ B ⊔ subspaceGamma H D₂ B).trans_eq heq.symm
  have hsup_dim_lt := Submodule.finrank_lt_finrank_of_lt
    (Projectivization.Subspace.submodule.strictMono hG₁₂_gt)
  have hG₁_H : subspaceGamma H D₁ B ≤ H := fun _ hx ↦ (mem_subspaceGamma_iff.mp hx).2
  have hG₂_H : subspaceGamma H D₂ B ≤ H := fun _ hx ↦ (mem_subspaceGamma_iff.mp hx).2
  have hsup_dim_le :
      Module.finrank F (subspaceGamma H D₁ B ⊔ subspaceGamma H D₂ B).submodule ≤ R :=
    (Submodule.finrank_mono
      (Projectivization.Subspace.submodule.monotone (sup_le hG₁_H hG₂_H))).trans_eq
      (isProjectiveHyperplane_iff.mp hH)
  have hsup_dim :
      Module.finrank F (subspaceGamma H D₁ B ⊔ subspaceGamma H D₂ B).submodule = R := by omega
  have hgrass := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
    (subspaceGamma H D₁ B) (subspaceGamma H D₂ B)
  have hG₁₂_dim :
      Module.finrank F (subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B).submodule = R - 2 := by
    omega
  have hG₁₂_ncard :
      ((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B : PGSubspace F R) : Set (PG F R)).ncard =
        theta (R - 3) (Fintype.card F) :=
    ncard_subspace_eq_theta (by omega)
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp
  have hDU : D₁ ∈ (K_prev ∪ ∅ : Finset (PG F R)).powersetCard (R - 1) := by simpa using hD₁
  have hT_dim : Module.finrank F (subspaceT H D₁).submodule = R - 2 :=
    finrank_subspaceT_of_ne (by omega) hH hdisj (by simp) hgpU hDU
      (ne_prev_of_mem_powersetCard_of_le_sub_one (i := 1) le_rfl (by omega) (by simp) hDU)
  by_cases heqT : subspaceT H D₁ = subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B
  · have hemp : wideGamma H D₁ B ∩ wideGamma H D₂ B = ∅ := by
      ext P
      simp only [Set.mem_inter_iff, mem_wideGamma_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hPG₁, hPT₁⟩, ⟨hPG₂, _⟩⟩
      exact hPT₁ (heqT ▸ ⟨hPG₁, hPG₂⟩)
    rw [hemp, Set.ncard_empty]; exact Nat.zero_le _
  · have hT_le : subspaceT H D₁ ≤ subspaceGamma H D₁ B := by
      intro x hx
      rw [mem_subspaceT_iff, subspaceV_def] at hx
      rw [mem_subspaceGamma_iff, subspaceSigma_def]
      exact ⟨Projectivization.Subspace.span_le_span (Set.subset_insert B _) hx.1, hx.2⟩
    have hnot_le_T : ¬ (subspaceT H D₁ ≤ subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) :=
      fun hle ↦ heqT <| Projectivization.Subspace.submodule.injective <|
        Submodule.eq_of_le_of_finrank_eq (Projectivization.Subspace.submodule.monotone hle)
          (hT_dim.trans hG₁₂_dim.symm)
    have hsupT_gt : subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B <
        (subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊔ subspaceT H D₁ :=
      lt_of_le_of_ne le_sup_left fun heq ↦ hnot_le_T (le_sup_right.trans heq.symm.le)
    have hsupT_le : (subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊔ subspaceT H D₁ ≤
        subspaceGamma H D₁ B :=
      sup_le (fun _ (hx : _ ∈ _ ⊓ _) ↦ hx.1) hT_le
    have hsupT_dim_lt := Submodule.finrank_lt_finrank_of_lt
      (Projectivization.Subspace.submodule.strictMono hsupT_gt)
    have hsupT_dim_le :=
      (Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hsupT_le)).trans_eq
        hG₁_dim
    have hsupT_dim :
        Module.finrank F
          (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊔ subspaceT H D₁).submodule) =
          R - 1 := by omega
    have hgrassT := Projectivization.Subspace.finrank_sup_add_finrank_inf_eq
      (subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) (subspaceT H D₁)
    have htriple_dim :
        Module.finrank F
          (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁).submodule) =
          R - 3 := by omega
    have hsub : wideGamma H D₁ B ∩ wideGamma H D₂ B ⊆
        ((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B : PGSubspace F R) : Set (PG F R)) \
          ((subspaceT H D₁ : PGSubspace F R) : Set (PG F R)) :=
      fun _ ⟨⟨hPG₁, hPT₁⟩, ⟨hPG₂, _⟩⟩ ↦ ⟨⟨hPG₁, hPG₂⟩, hPT₁⟩
    have hle_sdiff := Set.ncard_le_ncard hsub (Set.toFinite _)
    have hinter_eq :
        ((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B : PGSubspace F R) : Set (PG F R)) \
          ((subspaceT H D₁ : PGSubspace F R) : Set (PG F R)) =
          ((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B : PGSubspace F R) : Set (PG F R)) \
            (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁ :
              PGSubspace F R) : Set (PG F R)) := by
      ext P
      simp only [Set.mem_sdiff, SetLike.mem_coe]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 h3.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨h1, h3⟩⟩⟩
    have htriple_sub :
        (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁ :
            PGSubspace F R) : Set (PG F R)) ⊆
          ((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B : PGSubspace F R) : Set (PG F R)) :=
      fun _ hx ↦ hx.1
    rw [hinter_eq, Set.ncard_sdiff htriple_sub (Set.toFinite _), hG₁₂_ncard] at hle_sdiff
    by_cases hR3 : R = 3
    · subst hR3
      have htriple0 :
          Module.finrank F
            (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁).submodule) = 0 :=
        htriple_dim
      have hbot : (subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁ = ⊥ :=
        Projectivization.Subspace.submodule.injective
          ((Submodule.finrank_eq_zero.mp htriple0).trans
            Projectivization.Subspace.submodule.map_bot.symm)
      have hemp3 : (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁ :
          PGSubspace F 3) : Set (PG F 3)) = ∅ := by
        rw [hbot, Projectivization.Subspace.bot_coe]
      rw [hemp3, Set.ncard_empty, theta_zero hq] at hle_sdiff
      simpa using hle_sdiff
    · have htriple_ncard :
          (((subspaceGamma H D₁ B ⊓ subspaceGamma H D₂ B) ⊓ subspaceT H D₁ :
            PGSubspace F R) : Set (PG F R)).ncard = theta (R - 4) (Fintype.card F) :=
        ncard_subspace_eq_theta (by omega)
      rw [htriple_ncard] at hle_sdiff
      have hrec := theta_succ_sub_theta (R - 4) hq
      rw [show R - 4 + 1 = R - 3 by omega] at hrec
      omega

/-- **Bonferroni second-order inclusion-exclusion inequality**:
`∑ i ∈ s, #(E i) - (∑ p ∈ s.offDiag, #(E p.1 ∩ E p.2)) / 2 ≤ #(⋃ i ∈ s, E i)`. -/
theorem le_ncard_biUnion_sub_half_offDiag {α β : Type*} [Finite β]
    (s : Finset α) (E : α → Set β) :
    (∑ i ∈ s, ((E i).ncard : ℝ)) -
        (∑ p ∈ s.offDiag, ((E p.1 ∩ E p.2).ncard : ℝ)) / 2 ≤
      ((⋃ i ∈ s, E i).ncard : ℝ) := by
  classical
  let U := (Set.toFinite (⋃ i ∈ s, E i)).toFinset
  have hU_card : (U.card : ℝ) = ((⋃ i ∈ s, E i).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum1 :
      ∑ i ∈ s, ((E i).ncard : ℝ) =
        ∑ x ∈ U, ((s.filter (fun i ↦ x ∈ E i)).card : ℝ) := by
    have hE : ∀ i ∈ s, ((E i).ncard : ℝ) =
        ((U.filter (fun x ↦ x ∈ E i)).card : ℝ) := fun i hi ↦ by
      rw [← Set.ncard_coe_finset]; congr 2; ext x
      simp only [Finset.mem_filter, U, Set.Finite.mem_toFinset, SetLike.mem_coe]
      exact ⟨fun hx ↦ ⟨Set.mem_biUnion hi hx, hx⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hE]
    norm_cast
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hsum2 :
      ∑ p ∈ s.offDiag, ((E p.1 ∩ E p.2).ncard : ℝ) =
        ∑ x ∈ U, (((s.filter (fun i ↦ x ∈ E i)).offDiag).card : ℝ) := by
    have hE2 : ∀ p ∈ s.offDiag, ((E p.1 ∩ E p.2).ncard : ℝ) =
        ((U.filter (fun x ↦ x ∈ E p.1 ∧ x ∈ E p.2)).card : ℝ) := fun p hp ↦ by
      rw [← Set.ncard_coe_finset]; congr 2; ext x
      simp only [Finset.mem_filter, U, Set.Finite.mem_toFinset, SetLike.mem_coe, Set.mem_inter_iff]
      exact ⟨fun hx ↦ ⟨Set.mem_biUnion (Finset.mem_offDiag.mp hp).1 hx.1, hx⟩, fun h ↦ h.2⟩
    rw [Finset.sum_congr rfl hE2]
    norm_cast
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hfil :
        (s.offDiag.filter fun p ↦ x ∈ E p.1 ∧ x ∈ E p.2) =
          (s.filter (fun i ↦ x ∈ E i)).offDiag := by
      ext ⟨i₁, i₂⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      tauto
    rw [← Finset.sum_filter, ← hfil, Finset.sum_filter]
  rw [← hU_card, hsum1, hsum2, Finset.sum_div, ← Finset.sum_sub_distrib,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun x hxU ↦ ?_
  have hx_ne : (s.filter (fun i ↦ x ∈ E i)).Nonempty := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp ((Set.Finite.mem_toFinset _).mp hxU)
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hxi⟩⟩
  set m : ℕ := (s.filter (fun i ↦ x ∈ E i)).card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hx_ne
  have hoff : (s.filter (fun i ↦ x ∈ E i)).offDiag.card = m * (m - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  rw [hoff, Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one]
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hsq : 0 ≤ ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
    rcases eq_or_lt_of_le hm1 with hm_eq | hm2
    · have : (m : ℝ) = 1 := by exact_mod_cast hm_eq.symm
      rw [this]; norm_num
    · have hm2R : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      nlinarith
  linarith

/-- Minimum affine trace count $\mathfrak{G}^{\min}_w$ over
$B \in \mathscr{U}_{w-1} \setminus \Pi_w$ (`0` if the set is empty). -/
noncomputable def gMin [Finite F] (H : PGSubspace F R) (K_prev : Finset (PG F R)) : ℕ := by
  classical exact
    let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
    if hU : U.Nonempty then
      ((U.image fun B ↦ (wideGammaUnion H K_prev B).ncard).min' (hU.image _))
    else 0

/-- If `uncoveredSet K_prev \ H` is empty, `gMin H K_prev = 0`. -/
theorem gMin_eq_zero_of_not_nonempty [Finite F] {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    (hne : ¬ (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).Nonempty) :
    gMin H K_prev = 0 := by
  classical
  unfold gMin
  let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  have hU : ¬ U.Nonempty := fun h ↦ hne ((Set.Finite.toFinset_nonempty _).mp h)
  simp only [U, hU, ↓reduceDIte]

/-- Every `B ∈ uncoveredSet K_prev \ H` has `(wideGammaUnion H K_prev B).ncard ≥ gMin H K_prev`. -/
theorem gMin_le_ncard_wideGammaUnion [Finite F] {H : PGSubspace F R} {K_prev : Finset (PG F R)}
    {B : PG F R} (hB : B ∈ uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))) :
    gMin H K_prev ≤ (wideGammaUnion H K_prev B).ncard := by
  classical
  unfold gMin
  let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  have hBU : B ∈ U := (Set.Finite.mem_toFinset _).mpr hB
  have hU : U.Nonempty := ⟨B, hBU⟩
  simp only [U, hU, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hBU)

/-- Pointwise Bonferroni lower bound on `wideGammaUnion`: for every
`B ∈ uncoveredSet K_prev \ H`,
`q ^ (R - 3) * bCount R w 1 * (q + 1 / 2 - bCount R w 1 / 2) ≤ #(wideGammaUnion H K_prev B)`. -/
theorem wideGammaUnion_ncard_ge [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w)
    {H : PGSubspace F R} {K_prev : Finset (PG F R)} {B : PG F R}
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hB : B ∈ uncoveredSet (K_prev : Set (PG F R))) (hBH : B ∉ H) :
    (Fintype.card F : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) *
        ((Fintype.card F : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) ≤
      ((wideGammaUnion H K_prev B).ncard : ℝ) := by
  classical
  let s := K_prev.powersetCard (R - 1)
  have hs_card : s.card = bCount R w 1 := by
    simp [s, Finset.card_powersetCard, hK_card, bCount_def]
  have hwide_eq : ∀ D ∈ s, ((wideGamma H D B).ncard : ℝ) = (Fintype.card F : ℝ) ^ (R - 2) :=
    fun D hD ↦ by exact_mod_cast ncard_wideGamma hR hw hH hdisj hK_card hgp hD hB hBH
  have hinter_le : ∀ p ∈ s.offDiag,
      ((wideGamma H p.1 B ∩ wideGamma H p.2 B).ncard : ℝ) ≤ (Fintype.card F : ℝ) ^ (R - 3) := by
    intro p hp
    obtain ⟨hp1, hp2, hpne⟩ := Finset.mem_offDiag.mp hp
    exact_mod_cast ncard_inter_wideGamma_le hR hw hH hdisj hK_card hgp hp1 hp2 hpne hB hBH
  have hbon := le_ncard_biUnion_sub_half_offDiag s (fun D ↦ wideGamma H D B)
  have hbi_eq : (⋃ D ∈ s, wideGamma H D B) = wideGammaUnion H K_prev B := by
    rw [wideGammaUnion_def]
  rw [hbi_eq] at hbon
  have hsum_single :
      ∑ D ∈ s, ((wideGamma H D B).ncard : ℝ) =
        (bCount R w 1 : ℝ) * (Fintype.card F : ℝ) ^ (R - 2) := by
    rw [Finset.sum_congr rfl hwide_eq, Finset.sum_const, hs_card, nsmul_eq_mul]
  have hsum_pair :
      ∑ p ∈ s.offDiag, ((wideGamma H p.1 B ∩ wideGamma H p.2 B).ncard : ℝ) ≤
        (bCount R w 1 : ℝ) * ((bCount R w 1 : ℝ) - 1) * (Fintype.card F : ℝ) ^ (R - 3) := by
    refine (Finset.sum_le_sum hinter_le).trans_eq ?_
    rw [Finset.sum_const, Finset.offDiag_card, hs_card, nsmul_eq_mul,
      Nat.cast_sub (Nat.le_mul_self (bCount R w 1)), Nat.cast_mul]
    ring
  have hpow : (Fintype.card F : ℝ) ^ (R - 2) =
      (Fintype.card F : ℝ) ^ (R - 3) * (Fintype.card F : ℝ) := by
    rw [← pow_succ, show R - 3 + 1 = R - 2 by omega]
  rw [hsum_single] at hbon
  have hbound :
      (Fintype.card F : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) *
          ((Fintype.card F : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) ≤
        (bCount R w 1 : ℝ) * (Fintype.card F : ℝ) ^ (R - 2) -
          (∑ p ∈ s.offDiag, ((wideGamma H p.1 B ∩ wideGamma H p.2 B).ncard : ℝ)) / 2 := by
    rw [hpow]; linarith
  exact hbound.trans hbon

/-- Bonferroni lower bound for `gMin`:
when `uncoveredSet K_prev \ H` is nonempty,
`q ^ (R - 3) * bCount R w 1 * (q + 1 / 2 - bCount R w 1 / 2) ≤ gMin H K_prev`. -/
theorem gMin_ge [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w) {H : PGSubspace F R}
    {K_prev : Finset (PG F R)} (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hne : (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).Nonempty) :
    (Fintype.card F : ℝ) ^ (R - 3) * (bCount R w 1 : ℝ) *
        ((Fintype.card F : ℝ) + 1 / 2 - (bCount R w 1 : ℝ) / 2) ≤
      (gMin H K_prev : ℝ) := by
  classical
  unfold gMin
  let U := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  have hU : U.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hne
  simp only [U, hU, ↓reduceDIte]
  obtain ⟨y, hy, hymin⟩ := Finset.exists_min_image
    (U.image fun B ↦ (wideGammaUnion H K_prev B).ncard) id (hU.image _)
  have hmin_eq :
      (U.image fun B ↦ (wideGammaUnion H K_prev B).ncard).min' (hU.image _) = y :=
    le_antisymm (Finset.min'_le _ _ hy) (Finset.le_min' _ _ _ hymin)
  rw [hmin_eq]
  obtain ⟨B, hBU, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hB, hBH⟩ := (Set.Finite.mem_toFinset _).mp hBU
  exact wideGammaUnion_ncard_ge hR hw hH hdisj hK_card hgp hB hBH

/-- Double-counting bridge correcting forbidden-locus overlaps:
removing `forbiddenUnion H K_prev ∅` deletes at most `bCount R w 1 * theta (R - 3) q` points
from `wideGammaUnion H K_prev B`. -/
theorem wideGammaUnion_ncard_sub_le_affineGammaUnion_ncard [Fintype F] (hR : 3 ≤ R) {w : ℕ}
    (hw : 1 ≤ w) {H : PGSubspace F R} {K_prev : Finset (PG F R)} (B : PG F R)
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hgp : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1)) :
    ((wideGammaUnion H K_prev B).ncard : ℝ) -
        ((bCount R w 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ)) ≤
      ((affineGammaUnion H K_prev B).ncard : ℝ) := by
  classical
  rw [affineGammaUnion_eq_wideGammaUnion_sdiff]
  have hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp
  obtain ⟨_, hforb_hi⟩ := ncard_forbiddenUnion_bounds_of_le_sub_one (i := 1) hR hw le_rfl (by omega)
    hH hdisj (by simp) hK_card (by simp) hgpU
  have hsub_le : (wideGammaUnion H K_prev B).ncard - (forbiddenUnion H K_prev ∅).ncard ≤
      (wideGammaUnion H K_prev B \ forbiddenUnion H K_prev ∅).ncard := by
    have hdiff := Set.ncard_inter_add_ncard_sdiff_eq_ncard (wideGammaUnion H K_prev B)
      (forbiddenUnion H K_prev ∅) (Set.toFinite _)
    have hinter_le : (wideGammaUnion H K_prev B ∩ forbiddenUnion H K_prev ∅).ncard ≤
        (forbiddenUnion H K_prev ∅).ncard :=
      Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
    omega
  have hle_real :
      ((wideGammaUnion H K_prev B).ncard : ℝ) - ((forbiddenUnion H K_prev ∅).ncard : ℝ) ≤
        ((wideGammaUnion H K_prev B \ forbiddenUnion H K_prev ∅).ncard : ℝ) := by
    have h1 : ((wideGammaUnion H K_prev B).ncard : ℝ) - ((forbiddenUnion H K_prev ∅).ncard : ℝ) ≤
        (((wideGammaUnion H K_prev B).ncard - (forbiddenUnion H K_prev ∅).ncard : ℕ) : ℝ) := by
      by_cases hle : (forbiddenUnion H K_prev ∅).ncard ≤ (wideGammaUnion H K_prev B).ncard
      · rw [Nat.cast_sub hle]
      · have hzero : (wideGammaUnion H K_prev B).ncard - (forbiddenUnion H K_prev ∅).ncard = 0 :=
          by omega
        rw [hzero, Nat.cast_zero]
        have hlt : ((wideGammaUnion H K_prev B).ncard : ℝ) <
            ((forbiddenUnion H K_prev ∅).ncard : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hle
        linarith
    exact h1.trans (Nat.cast_le.mpr hsub_le)
  have hforb_real :
      ((forbiddenUnion H K_prev ∅).ncard : ℝ) ≤
        (bCount R w 1 : ℝ) * (theta (R - 3) (Fintype.card F) : ℝ) := by
    exact_mod_cast hforb_hi
  linarith

end AffineSets

section StepwiseProduct

variable {F : Type*} [Field F] {R : ℕ}

/-- Stepwise uncovered-point drop:
if every `B ∈ uncoveredSet K_prev \ H` satisfies `g ≤ (affineGammaUnion H K_prev B).ncard` and
`g ≤ q^(R - 2) * (q + 1)`, then a greedy step averaging at least `sumDelta / #candidateSet` gives
`#uncoveredSet(K_prev ∪ P_w) ≤ #uncoveredSet(K_prev) * (1 - g / (q ^ (R - 2) * (q + 1)))`. -/
theorem ncard_uncoveredSet_union_le_mul [Fintype F] (hR : 3 ≤ R) {w : ℕ} (hw : 1 ≤ w)
    [DecidableEq (PG F R)] {H : PGSubspace F R} {K_prev P_w : Finset (PG F R)} {P₀ : PG F R}
    (hH : IsProjectiveHyperplane H)
    (hdisj : Disjoint (H : Set (PG F R)) (K_prev : Set (PG F R)))
    (hP_sub : (P_w : Set (PG F R)) ⊆ (H : Set (PG F R))) (hK_card : K_prev.card = w * R)
    (hP_card : P_w.card = R)
    (hgp_prev : Projectivization.InGeneralPosition R (fun x : K_prev ↦ x.1))
    (hgpU : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ P_w : Finset (PG F R)) ↦ x.1))
    (hP₀ : P₀ ∈ P_w) (hne_cand : (candidateSet H K_prev ∅).Nonempty)
    (havg : (sumDelta H K_prev : ℝ) / ((candidateSet H K_prev ∅).ncard : ℝ) ≤
      (deltaCount H (K_prev : Set (PG F R)) P₀ : ℝ))
    {g : ℝ} (hg_le_den : g ≤ (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))
    (hg_le : ∀ B ∈ uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)),
      g ≤ ((affineGammaUnion H K_prev B).ncard : ℝ)) :
    ((uncoveredSet ((K_prev ∪ P_w : Finset (PG F R)) : Set (PG F R))).ncard : ℝ) ≤
      ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) *
        (1 - g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  classical
  have hq : 2 ≤ Fintype.card F := two_le_card_field' F
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (by omega : 0 < Fintype.card F)
  have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
    positivity
  have hK_ge : R ≤ K_prev.card := by have := Nat.mul_le_mul_right R hw; omega
  have hdrop :
      ((uncoveredSet ((K_prev ∪ P_w : Finset (PG F R)) : Set (PG F R))).ncard : ℝ) +
          (deltaCount H (K_prev : Set (PG F R)) P₀ : ℝ) +
          ((uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard : ℝ) ≤
        ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) := by
    exact_mod_cast ncard_uncoveredSet_union_add_deltaCount_le (by omega) hH hP_sub hP_card hgpU hP₀
  have hgp_cand : Projectivization.InGeneralPosition R
      (fun x : (K_prev ∪ ∅ : Finset (PG F R)) ↦ x.1) := by rw [Finset.union_empty]; exact hgp_prev
  obtain ⟨hcand_le, _⟩ := ncard_candidateSet_bounds_of_le_sub_one (i := 1) hR hw le_rfl (by omega)
    hH hdisj (by simp) hK_card (by simp) hgp_cand
  have hcand_pos : (0 : ℝ) < ((candidateSet H K_prev ∅).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr hne_cand
  have hcand_leR :
      ((candidateSet H K_prev ∅).ncard : ℝ) ≤
        (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
    exact_mod_cast hcand_le
  have hsum_eq := sumDelta_eq_sum_ncard_affineGammaUnion (H := H) (by omega) hK_ge hgp_prev
  set Uout := (Set.toFinite (uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R)))).toFinset
  have hUout_card : (Uout.card : ℝ) =
      ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsum_ge :
      g * ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) ≤
        (sumDelta H K_prev : ℝ) := by
    rw [hsum_eq, Nat.cast_sum, ← hUout_card]
    calc
      g * (Uout.card : ℝ) = ∑ _B ∈ Uout, g := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ B ∈ Uout, ((affineGammaUnion H K_prev B).ncard : ℝ) := by
        refine Finset.sum_le_sum fun B hBU ↦ ?_
        exact hg_le B ((Set.Finite.mem_toFinset _).mp hBU)
  have hdiv_ge :
      g * ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤
        (deltaCount H (K_prev : Set (PG F R)) P₀ : ℝ) := by
    have h1 :
        g * ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) /
            ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤
          (sumDelta H K_prev : ℝ) /
            ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) :=
      div_le_div_of_nonneg_right hsum_ge hden_pos.le
    have h2 :
        (sumDelta H K_prev : ℝ) / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤
          (sumDelta H K_prev : ℝ) / ((candidateSet H K_prev ∅).ncard : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hcand_pos hcand_leR
    exact h1.trans (h2.trans havg)
  have hpart :
      ((uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard : ℝ) +
          ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) =
        ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) := by
    exact_mod_cast Set.ncard_inter_add_ncard_sdiff_eq_ncard (uncoveredSet (K_prev : Set (PG F R)))
      (H : Set (PG F R)) (Set.toFinite _)
  have halpha_le :
      g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) ≤ 1 :=
    (div_le_one hden_pos).mpr hg_le_den
  have hI_le :
      g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) *
          ((uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard : ℝ) ≤
        ((uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard : ℝ) :=
    mul_le_of_le_one_left (Nat.cast_nonneg _) halpha_le
  have hdiv_ge' :
      g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) *
          ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) ≤
        (deltaCount H (K_prev : Set (PG F R)) P₀ : ℝ) := by
    have hr : g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) *
          ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) =
        g * ((uncoveredSet (K_prev : Set (PG F R)) \ (H : Set (PG F R))).ncard : ℝ) /
          ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) := by ring
    rwa [hr]
  have hsum_alpha :
      g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) *
          ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) ≤
        (deltaCount H (K_prev : Set (PG F R)) P₀ : ℝ) +
          ((uncoveredSet (K_prev : Set (PG F R)) ∩ (H : Set (PG F R))).ncard : ℝ) := by
    rw [← hpart, mul_add]
    exact add_le_add hI_le hdiv_ge' |>.trans_eq (add_comm _ _)
  have hrhs :
      ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) *
          (1 - g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) =
        ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) -
          g / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) *
            ((uncoveredSet (K_prev : Set (PG F R))).ncard : ℝ) := by ring
  linarith

/-- Inductive product bound on the number of uncovered points along any `ConstructionBTrace`
whose leading points meet the average gain threshold and whose step bounds `g m` satisfy
`g m ≤ (affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard` and `g m ≤ q ^ (R - 2) * (q + 1)`. -/
theorem ncard_uncoveredSet_trace_le [Fintype F] {R w : ℕ} (hR : 3 ≤ R)
    (T : ConstructionBTrace F R w)
    (havg : ∀ m : Fin w,
      (sumDelta (T.hyp m) (T.K m.castSucc) : ℝ) /
          ((candidateSet (T.hyp m) (T.K m.castSucc) ∅).ncard : ℝ) ≤
        (deltaCount (T.hyp m) (T.K m.castSucc : Set (PG F R))
          (T.stepPts m ⟨0, by omega⟩) : ℝ))
    {g : Fin w → ℝ}
    (hg_le_den : ∀ m : Fin w,
      g m ≤ (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))
    (hg_le : ∀ m : Fin w, ∀ B ∈ uncoveredSet (T.K m.castSucc : Set (PG F R)) \
        (T.hyp m : Set (PG F R)),
      g m ≤ ((affineGammaUnion (T.hyp m) (T.K m.castSucc) B).ncard : ℝ)) :
    ((uncoveredSet (T.K (Fin.last w) : Set (PG F R))).ncard : ℝ) ≤
      (Fintype.card F : ℝ) ^ R *
        ∏ m : Fin w,
          (1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := by
  classical
  have hprefix : ∀ (n : ℕ) (hn : n ≤ w),
      ((uncoveredSet (T.K ⟨n, Nat.lt_succ_of_le hn⟩ : Set (PG F R))).ncard : ℝ) ≤
        (Fintype.card F : ℝ) ^ R *
          ∏ m : Fin w, if m.1 < n then
            1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))
          else 1 := by
    intro n hn
    induction n with
    | zero =>
      have h0 : (⟨0, Nat.lt_succ_of_le hn⟩ : Fin (w + 1)) = 0 := rfl
      rw [h0]
      have hU0 := ncard_uncoveredSet_of_card_eq (by omega) T.card_zero T.gp_zero
      have hU0R : ((uncoveredSet (T.K 0 : Set (PG F R))).ncard : ℝ) = (Fintype.card F : ℝ) ^ R := by
        exact_mod_cast hU0
      rw [hU0R]
      simp
    | succ n ih =>
      have hn' : n ≤ w := by omega
      have hih := ih hn'
      let m : Fin w := ⟨n, hn⟩
      have hm_cast : m.castSucc = ⟨n, Nat.lt_succ_of_le hn'⟩ := rfl
      have hm_succ : m.succ = ⟨n + 1, Nat.lt_succ_of_le hn⟩ := rfl
      have hm_le_den := hg_le_den m
      have hden_pos : (0 : ℝ) < (Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1) := by
        have hq : 2 ≤ Fintype.card F := two_le_card_field' F
        have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
          exact_mod_cast (by omega : 0 < Fintype.card F)
        positivity
      have hfac_nonneg :
          0 ≤ 1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) := by
        rw [sub_nonneg, div_le_one hden_pos]
        exact hm_le_den
      have hK_card : (T.K m.castSucc).card = (n + 1) * R := by
        rw [T.card_K (by omega) m.castSucc, Fin.val_castSucc]
      have hgp_prev := T.inGeneralPosition_K (by omega) m.castSucc
      have hK_ge : R - 1 ≤ (T.K m.castSucc).card := by
        rw [hK_card]; have := Nat.mul_le_mul_right R (by omega : 1 ≤ n + 1); omega
      obtain ⟨hP_cand, hP_card, _, hgpU⟩ :=
        stepSet_properties (by omega) hK_ge (T.hyp_disjoint m) hgp_prev (T.stepPts_mem m)
      have hP_sub_H : (Finset.univ.image (T.stepPts m) : Set (PG F R)) ⊆ (T.hyp m : Set (PG F R)) :=
        fun _ hx ↦ (mem_candidateSet_iff.mp (hP_cand hx)).1
      have hcand_ne : (candidateSet (T.hyp m) (T.K m.castSucc) ∅).Nonempty := by
        have h0 := T.stepPts_mem m ⟨0, by omega⟩
        rw [Fin.val_mk, stepPrefix_zero] at h0
        exact ⟨T.stepPts m ⟨0, by omega⟩, h0⟩
      have hstep := ncard_uncoveredSet_union_le_mul (w := n + 1) hR (by omega)
        (T.hyp_isHyperplane m) (T.hyp_disjoint m) hP_sub_H
        hK_card hP_card hgp_prev hgpU
        (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
        hcand_ne (havg m) hm_le_den (hg_le m)
      rw [← T.K_succ_eq_union m, hm_succ] at hstep
      have hmul := mul_le_mul_of_nonneg_right hih hfac_nonneg
      rw [← hm_cast] at hmul
      have hprod_eq :
          (∏ j : Fin w, if j.1 < n then
              1 - g j / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1) *
            (1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) =
          ∏ j : Fin w, if j.1 < n + 1 then
            1 - g j / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1 := by
        have hm_cond : (if m.1 < n then
            1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))
            else 1) = 1 := by
          simp [m]
        rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ m), hm_cond, mul_one]
        have hm_cond' : (if m.1 < n + 1 then
            1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1) =
            1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) := by
          simp [m]
        rw [← Finset.prod_erase_mul Finset.univ
          (fun j : Fin w ↦ if j.1 < n + 1 then
            1 - g j / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1)
          (Finset.mem_univ m), hm_cond']
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hj_ne : j.1 ≠ n := fun hjn ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hjn)
        have hiff : j.1 < n ↔ j.1 < n + 1 := by omega
        simp [hiff]
      calc
        ((uncoveredSet (T.K ⟨n + 1, Nat.lt_succ_of_le hn⟩ : Set (PG F R))).ncard : ℝ) ≤
            ((uncoveredSet (T.K m.castSucc : Set (PG F R))).ncard : ℝ) *
              (1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := hstep
        _ ≤ (Fintype.card F : ℝ) ^ R *
              (∏ j : Fin w, if j.1 < n then
                1 - g j / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1) *
              (1 - g m / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1))) := hmul
        _ = (Fintype.card F : ℝ) ^ R *
              ∏ j : Fin w, if j.1 < n + 1 then
                1 - g j / ((Fintype.card F : ℝ) ^ (R - 2) * ((Fintype.card F : ℝ) + 1)) else 1 := by
            rw [mul_assoc, hprod_eq]
  have hfin := hprefix w le_rfl
  have hlast : (⟨w, Nat.lt_succ_of_le le_rfl⟩ : Fin (w + 1)) = Fin.last w := rfl
  rw [hlast] at hfin
  refine hfin.trans_eq ?_
  congr 1
  refine Finset.prod_congr rfl fun m _ ↦ by simp [m.isLt]

end StepwiseProduct

end Papers.arxiv_2310_02715
